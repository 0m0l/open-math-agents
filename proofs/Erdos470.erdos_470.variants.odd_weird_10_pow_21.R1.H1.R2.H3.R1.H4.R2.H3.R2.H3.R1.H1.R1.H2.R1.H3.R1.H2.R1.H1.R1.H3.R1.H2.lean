import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R1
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  have blk0 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 615 0x1f7dae29bbbefd131c5ad9f8bfcdd0202accf97c7ecb08fce05d682ee84baef9e0704008904070000040700000407000003b19ae1d905a9dff3c50237ccaaa7ffcd07040089000003a5020000040703a40402e70203000005a5b29cb903b1848fa50244d0a89d899207040089000001eb020000040701ea0401df0203000004070490f78ac969e4cef5025891a7bdf9dd070400890407080000000407018d0401000005a0b2a0c10186bda08d0268aee8ba998a070400890000018702000004070186047f020300007702000004077604710203000004f0d487e904bba1c395020186bbacfde8990704008904070800019d9990a103dde2c4ed02019aacf1b98e9807040089040700800000000004076504010000000000000000000000000000000000000000000000000000000000000000000000000395020000040703940402e702030000000002e3020000040702e20401b3020100040701b1043b0205000001e3020000040701e20401df02030000000001d5020000040701d4046b02010004076a0404000001c9020000040701c804020000000001bf020000040701be046102010004075f0443020500000eeafcef09a5e5e30241dab3c8a89dd60704008904070407080004070800000004070185040100000000040701810401000000007f02000004077e044f02030000730200000407720402000000007102000004077004530203000002fa96af4bd1a3020199ebb1e7bdd2ba070400890407040708000407080063020000040762040200000407008000000000040761040100000000000000000000000000000000000000000000000000000000000000000000000004e400
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk1 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 531 0x1fff87f6e2b8def71bbac2fdfad7accb02068cecfcf6dbfb87b50eddea9ab284de97070400890407000003efc787abef09a990a6c0e30276ec9af5fc9e82029f82f6939fe80704008900003d94dec4933ec48caab702048cc7c5b9b8b009f2edfed5b807040089000001deceb789028ac4b1b50206d2f584b4aeed108784f4f4d4070400895baec8c2bb01128ba4f0c29d2bd7d1e988070500890000000003f493e10103faac9e8ae5819f09c6efd4ddd6f7070500890407000057f6bfe9855589f08d81021dabbab4e2ba46ede481da07040089000000000298a3bb8302cbd2cbe70222ad91dffdff0704008900000000040704d50401000034e4f5a366b5f187022ab3e5a0a6cd070400890407008000000000040702990401000001ceb2f8d30398dde4f7022da3b8c5f3e607040089000001f5020000040701f40401bf02030000040702c7d4b5db41c48adf023d86b8fb939e0704008904070080000000000407019d0401000001e598a4fb02c1b6e0ff0240beb2d19fb5070400890000019502000004070194047f0203000001c7c39ccb27f3ec8f024baec68482f707040089000001810200000407018004710203000002f086f5d701538af2f8f9f007050089040708000293fbbe9b01eef5d99f025fafe6a4fade07040089040700800000000004076d04010000000000000000000000000000000000000000000000000000000000000000000000000000049000
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk2 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 428 0x1898cafd757d8f6ab020cec85bfc28ea407040089000004ad020000040704ac0403e70203000000000000040703e10401f1020100040701f00401df0204000054c8afdd0189bbaff9021de0a6ace48c0704008900000000040702fd0401bf0202000001f1c9a9f90123e4ccfdf98807050089040708000299ead3d501b0f5b79102288f8883add407040089000001cd020000040701cc0401890203000002a5f5b8b57787c4f1022ab095f7ba860704008900000000040701bd0401000001f6bb8c8b02a2b2b5cf021ec8afe0f8e19307040089040700000000040701a304010000000000000407019f0401000058eac7f511e28eb10216fabca5e6b685fd070400890407040708000407080001dd91d395029daa90d1023ed68eb9ce940704008900000183020000040701820402000049a5878501879adb81024aa790f0f8ed0704008904070800029facaecd39bc89a90250bf93d296ae070400890407080001be91aa95019ec9fbd10253d785b497940704008900006d02000004076c046b0203000000000000000000000000000000000000000000000000000000000000000000000000000003a900
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk3 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨29,2,false⟩,⟨47,1,false⟩],57,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 502 0x40767d0d1e5deb501ede8f8d0baf10213df99c4ceb0829a2aeadeb9de8cf407040089000003a793e3d28106a3a4d4dacd025792c4b7e781fd01bd87d5c795ca0704008900001784fedaf31590baea9702018daea7a084979002b2d7b8f9c7eb070400890ab2d2b9d89d0596d0af9eb9020380d1d5f693d006c2bc8495f0070400890000000001a6fe97a96aa892d50201e58bbaa2f6cda003f180feb689eb07040089059c80b18687159185eedd9b0204eff28bca89df0ac9c3b9d4d0070400890000000001d0d2c4cb1bd5dc948f020ddc95d9dd9c0704008937af848ffd0b89b48399020e95dbba92900704008904070bf981b7ef1ddde5c4e30210b5b89c9ad60704008901a8d0de810df7dcafcd0210eefdfccfca0704008907a391d1e738929ae9fb02129bcf9deea7070400891cab9c9cf305d5b8ec9702138edaded88f0704008905d899e0f12a93d09cfd0214bbabfff6ec0704008926abe9afe907d5c8a3950216a1c381cabd07040089208b82c69521e1b2c7d1021794cec2b4a6070400893dff83d9cf27deffcbc30217ce94a2e99a0704008921bdccb89b14af8edb9f0218c19fe3d383070400891cbd84e1cd13af80b0a90218fae5c487f70704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f300
      (by decide) ⟨28, rfl⟩ (by decide +kernel)
  have blk4 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,3,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],53,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 494 0x2d6e49b01aaaf9f020cf89be3b9e0dace1c899385a8d8950704008902e8aff7b28f049efde2aa8302398e96f2f1d3877bf3afc0ebc807040089000004aa9899bd16c285fed9025cd1a2aed5a09401c8fc9f94fc870704008904909f82cdb304f1a082c2d70201fc87828cdbd004a2eaabcdab0704008900000000000058cce3e77195d3fb020195e4b5b693eee402c4fab2e8bca7070400890595dbbca2e90e97b0e3fa95020397f59eddd7f306f4fc97a486070400890000000008fcdbd9cf01088bb2bbcda10705008911bdddb5df1eabdbf193020491ca8ecafbc1070400890000000004070483040100000beccce1d314a28cf9f70209a1f28e969d070400891c9397cfad20bce7c389020a92e1ec8d850704008921bfbb9c8106d9bf85cd020ade81d5b1ca0704008907b9bedc8f13b1bdac83020b83d1ca83ec070400891ed5e491890f8ac683b5020bf4c1a7fad4070400891abfcbcfbd2092bedcd9020cbfe1919f99070400890fd4d7c79f1dfd8df4d3020db0d0ef9681070400890cfe9d87a702ccb981bb020ec790c1df8b0704008917c5fadebb04dae5acbf020f92b0ab83d0070400891fabeec6a1189593daed020fb8809fd5f307040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eb00
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk5 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 428 0x7a99db9b0118fba8eb97a807050089000005b5020000040705b40402db020100040702da0401df02050000028980ebf701d6f2d5cb021ad3e1c0f6f207040089000003f7020000040703f60402810202d59b9bf8b130fea7f88501ae80cfc305ecb09b01c2a7150b0308030100040701fb0401bf0206000001c4dbacff0193a2efb30208e4adb9d4d28d8f070400890407040708000407080040e5f9df78f1e5930223f8b1f4fc8a07040089000001eb020000040701ea040189020300006df9d6b30125fbb380ebb00705008900000000040701d7040100006deb8f83012caefedac8b207050089000001b1020000040701b004710203000001f1f6aebf66ace2f30214c8c2b2c8b0b386070400890407040708000407080000000407018d040100001ea6a7ef01ddf5d4e30242c8edceead607040089040708000191e18cc701898ab5db02488eb5da8ed9070400890407080075020000040774046b020300004cbbd6a77b9cc4bb0250ebfcaed88b07040089000071020000040770040200000000000000000000000000000000000000000000000000000000000000000000000000000000000003a900
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk6 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨47,1,false⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 463 0x40740d3fdf38bff0cf7999782b30211d88cf981bfaaee26aff9afe0c3ea07040089000006aba7c7bde307fc938ff7c7024e89a2f998f6f601a9b0a98db88d0704008900000bedeaedb709e299d18b0202d8cc8efd8fcf05ebcc97e8a007040089000029ece9db2981b8df0201d4999a94858ea903bda280aa86b00704008911a5c6b4a0b515b8f7fa94f10204c1f1c2d982f209bccedde4cf07040089000000002f81dcf78109b3c5e4cd020ca5a797f3930704008932bec5f4d70a8cc197ab020cd8ee8eef8007040089040703dceca7ed0cfe9381c9020edad0e1daa0070400892a989aede308b885afc7020f8e97d8d68d070400891288d4b7d528aaefab910210a8ecbdc9d4070400891bc2cb85f911dfa5fae502118ffaabc1ad0704008974abdab30cb6868bd70212aacf90b4f4070400893aa089999b3cceaab89f0213f8eaeca4a70704008909a4b3f19f01edd796d30214dff8da9c8107040089069185c58d019d818de9021593bfd197ee070400893b8cccadf11887d9b5fd0215facdbf8fc8070400890aecd595c73390eceadb0216ae94b68bb4070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cc00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk7 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨19,2,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],65,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 476 0x295c9fd010e82d1f2fcc2a9f119a3b48cc985fb0705008903e28ed98ecd04878a9ddfa9023df192e7e2d58a6fc8b0aaed9c0704008900000ed7e9a5b911c1b4cfe50202918fbfaab3a103ecb1c8dadb07040089000000001dc7f4d51baa999102019994beb2f5d5e202a4cdacd9d1af0704008901bc9bdedf9b25d2acc69f0203a18df688b6f0069ceed497cc07040089000000000c9cb7a6e702b8f1bafb020991adabaab9070400891a9ecda7e325afebe1c70209d58ea1deb2070400891298eaabe523e1f1c8e10205d590d8ece1e80704008900000000040703ef0401fb020100040701f70401df0204000024a58fd4fb0fa58780ff020adcd08ec6a3070400891cde8dd39715e7d7a3eb020ba0b184fa9b0704008919f2d1a9fd159efeb599020c8682b6c890070400890be0c298950ab0f7c1d1020d8dc4a3b0810704008907a880e8d111c3a1c1dd020dd1a599e3fa07040089128b93dec31bdb8fc9a7020df395d4fdf6070400891fd68aaa9f1eb6f48bd3020eb6f6cbb1ef070400892284f9f9a916efb9ded5020ed8e786cbeb0704008905bc92abc5018c83d5c1020f9cc7fcffe4070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d900
      (by decide) ⟨32, rfl⟩ (by decide +kernel)
  have blk8 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,6,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 695 0x1b90201000001b302010000000000000000019b02010000018702010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e10201000002a30201000000000001c30201000001b50201000001af0201000000000000000000000001850201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480300850000000c9b02010000000000000000000000000000000000000000000000018f02010000018b0201000001850201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e70201000002950201000001fb0201000000000001b3020100000000000189020100000000007f0201000079020100007702010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000893020100000000000000059102010000000000000002cd020100000000000000000000000001f702010000000000000000000000000000000000000000000000000181020100007b020100000000007302010000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b400
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
  have blk9 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,7,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 426 0x1f7020100000000000000000000000000000181020100007b02010000000000730201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c30201000001b50201000001af02010000000000000000000000018502010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018502010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f7020100000000000000000000000000000181020100007b020100000000007302010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a700
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
  have blk10 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk5 (.cons blk6 (.cons blk7 (.cons blk8 (.cons blk9 (.nil))))))
      400 487 0x407000004070299928fe58d0e8abfc9e3a90238c089b0da82878c6bf8bfe2e3afdc07040089000065b8cbe5f7018eeacad7cb0202fcd0cef2e4a6be05d79698d1de84070400890000039af2cbd502a0c59dd1021483c381c7e4e226a1bd9496af07040089000000001293afd72efafeab02068aacfcd7bef2a60d98d09bc29392070400891d8a82acdb01999eeee1df021aeb9aa196eaa13a9cd380b1b007040089000000000afef3ebe10299b0e2ad022bb7b4d2e0a0b85e9d8ca080b30704008904c4898294cf7481e6eac3027696eee0bdec0280b1cdc8bf07040089000000000000000004070000040710edd0d2cae51a8bafb4a1e10246c68fbaea89f0f20186e3c9bce7a7df0704008900000407000005abd5b0ad0188ddf089021981e88991c4bf2fe4f2e1d8e007040089000008edde9f2abc93d30209988ffea4b680f410c8ab9f94cbca0704008901debabdad830188e782f9e70228c6e0d0dcb2fa498dfdc480c8070400890000000002baadc7d90d9ae7e1c5023df7a5928cc98676a8d69ee0bb0704008904f094a7a9d703ae898188ab0201a8c1e596cde702c1f7facdb707040089000000000000000000000000040704070000040700002e94f7dbcd01139da49aaaf929dbddddfd07050089000000000000000000000000000003e400
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
  have blk11 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 433 0x2899a5f7188fe7cb0243fcd3f096c6bb6e91a1e9ccf20704008904d49df6c6d905aebad8b4c50201b98ef9bcfc8002abf7e8bbe0070400890000000009b6bba0f90af7abb9e5020484cfaca59b070400890ccdb38ced0ecadf82c902049e8fe6c9e90704008901bdd591c709abfdb6db020393d2d1bbe1d907040089000003db020000040703da0402e7020300000a8186a1b705829ced8b0204f7b1b2c9fb0704008908c8c5fa8b0de3afcbcf020590f1eceeca070400890accaadb910b95a8929d02059dd28a80f1070400890ccab09dc10105b792c4a5ce0705008907c2f8f4d30ac6d1b0f70205c3f2e1b7e6070400890aa9daacc70b8eb1d5db0205ddb39bdcb40704008903a090fea906d7a0ffd50206b6d4e7dcc60704008901abe49adf0caab5d2930206e492d894bec1070400890407080004b8f3dddf09f7e9f9930206f6b5f9b88a070400890583eec6cf0482e4f4c30207d0c680f08b8807040089040708000782decebb0ab9e5dcbf0207c2f7a8a5f5070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae00
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
  have blk12 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk11 (.nil))
      400 424 0x6ddbda7f6e3cedd0c87b2cad6e782f90205dea9e59b8491e7fe07c98185c7a6b9d507040089040700002febf7e2a534e48e83a1020284afb4cff39ae402d7cab89fc4df07040089000002e0909b8b0288c0d8cf02038ea9cbeeafb3c5048dcffac58dca0704008922a5a2d1bf06ededa9f3020dda869ac5a8dc128acfb9baaa070400890000000002cd8bc514f99dc102059ec1ddabcedeec06a28e83ffc4f6070400894ffdddaad1789fa1bddd02178fa2ddbc90861bd48886c5b10704008900000000059198b4e3029cd1d6c70221f5d1d283bdf62ce195fae0e80704008974bdfedc89015ca5b9b5b78679e4f0dbca0705008900000000000000000392abafcae1afa702d593afd29989bb0201b2f48efff9bdf28c0293f3ebf9e0adf90704008901a6a1fe93eb21a0b2eaaf020695d4afa8c8c8c209c1e4e7e899b30704008900000ee3bb879f01a1d4aed4d3021b9db0f9d1e1c829ff868be3dc0704008900001ea6a6ed01efc5ecc9022c95abbdeb8098448eb3d1bdc50704008903aed5e7b28302859fe6d6e7027896c38785de01b9aab992b6070400890000000000000000000003a500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
  have blk13 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,4,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 425 0x3d10238c8d1e9fef2b90ed7f68bb5fd0afac2f69103e4fac701d5f301e73303080303cf0210a0c8e0e8b3c4df09b9f5f3a3add303a286a89ddb0591db809d6cf2e70180d9018d150b030a03040000000003c3020fbc80c396cd890ce7f6f5bb9b028ed4e393328c8701bff3210301080302000003910201000000000389020100000381020c8fae84acf5a5d11de5c198b7a8810cc28381b2db01af8acfa50180e5cf0196f903010803020000000002f90201000002bf0201000002bb0201000004fdd1adeeaca1dd04aeb2e8d1a7a71bdae1f9e50ad3d797049f890bc74d0108000000000000000002b70201000002a1020100000291020100000000028f020896fae7e78b9935ed8ec3c8af6dbec2e9cf50d291b71885b314f71511080302000002850201000001f70201000000000001eb0204f4acffc590d4a902cce485b79faf0abed6a681dd05e2f1e5ab04d5849703e0d305bb210b010a03020000000001e90201000000000001d702010000008401d3020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a600
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
  have blk14 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,4,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk13 (.nil))
      400 443 0xbaf0203c1c680e6d0dd02d8f8c898df0588edc199748b994ac50b030108030bad0207d0f1c7d2ece302a795b6a1a309fa8689cd07b3f089058cc114f701851508030bab020f9be5c8d1bfb154e9bbf09bcf4fb5b3d2dd01d99f92e3029fb0f902f99712dd4d0b010a030ba70220abb9ffd790ab01e0e1c899c921dde28f178bbd0cf579070108030b9f022cbcc6e0f0e8b51d9e9183a6e13297c199eb0c809b9304d0db0cf501851108030b99020b000008b3020ab7f0deadd0e8d110d69fe1a19fb901eefdebb1e91ee4fadd16ccfd22a5038f3315010a0308ad0218f9e2e088d9f28d7786ce86f5acbf5486b280cff501c7f9af948706f78dff24d0cf0fe721080308a7021e91b5bd90f493956dd4b5f2babaa7078ec18186d905a9dafb01ff9104f3018d1503010a03060000000007df0217a4e0b7b3fbf12cc68fadfcb519ffb18bb5089c9da502e8f904f37101080307d702030000048b0204cb9db3d6e2f0b506d9d2cbbbf2d346e3def8fd06878bbf058cc118eb7f130803048902030000000003fb02109fe8b8a0a1ed4cbeb18be6fb03dfbdf8c1a502eaa2ef8101cfc49d02c90b03080302000000000000000000000000000003b800
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
  have blk15 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,4,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩,⟨103,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1749 0x31c3025093e7c6e7cd6984bfe8cb02bd90f6b702c7cd8f02d1bd01bb0701080331c10204928bfbcee789089483ed9397138e9fe3fb03c6aebb0bc74d0301080331b90206e8a4aafabb83098782d4c4e90ecf8edf8b50d4a30489c701d10701080331b30209a8fbb68ebfdf1f8fdcdde9ed35b2fd908523c8a1bd10f0dd17ab571503010a0331ad020c97c5fde285ab08819af1dcfb3cd5cfd929a791309b1d0703080331a70210b3e1ee9addd126f5ceb4f5994ffdc7c1ad77cdec9d02d7b7a90788d507db1503010a03319d0210e5c8a4b5e9e768879185929305f7b4968f018488c135f104a707010803319b0216ccc5abb8d7852efeafbb95811ef7b7d28533af8fb53889cb01c5c9038f1507030a03318f021bb5a9f7cfb0eb0296f387b0ff02f6a0b9b9048d88a735f104f3210708033185021cdcd38ecbc4c901b0dbf097faeb019ba0f49cfd31a7b98115e8c7069f0703080330ff021ecd98b7abd8f933d2eb96dbed0c819ee587268ec1fd55b28902eb0701080330fd0220e8ee86f5a6d76dd1c48a86ad01bdbdafc7f301acd0e78901d3b1d702a8c91101080330f7022498bf8d94a3cf16a5ccddd8e12094e4f7f333af8fb55fd48f04851101080330f10226bab187da979902a9cb81f6dab106e6b6b6c4d903c0efd9c75ea0d761af07db790b030a0330e70230e9a7a8bcea8506bdf7a59abf1590c7a48d15cfd6ef0e84ef06fd0703080330d50233ddee89ccab8f5ab781caeee901889fdda6cb018091f1d9418af733060330cd0235afdb8799ccfb6dd1c48a86ad5b81d1aff150dcaac155ba9b6b83038f390b030a0330c90237c2d69fbdfc8701b1d0d4a4def766f996ede1019cd8f0d16595eb2cb7390b03010a0330c3023ae3f3e0b89dcf01d5fbe0cbea9f04d1c5bb8db301e6f6889b02c0dde702b1ab01d10b080330bb023dcd8bdcf4d58355d8ebb6909137f7c5ddfb2299fbf54db5c5529f3911080330b7023ebfe4b49ae4a155d5a6b8d8a30ffeffe2e102afc1c105e6e90c8f1503080330b5024997bfe4938acf59ddd9ebd9f947c7f5f0af06d3f0a101a3ad01cb15010803309d024ccfcdf7d396b901d9c8d4c6f8a104a2e1b3f6a30cb1b783c10ca798f50e84ef02c90b03010a0330930253a4caccc9d3813782c3bbe39b06ab99858b08a9b69112eef712dd01850108033087025792bdcee5c2f112beb488f6ff0b91a9f6c114ff8cb103e8dd570b0108032fff025ba9edaac2f1fd36edf5c396b10ce4dcf1c903a88ed15ab301e7130108032ff5025ba685b0e7f2ab01ace2f1d4ebef2c9bf3fdf14387879f0489c704b1150308032ff3026186908ecef99508e1ff98f7ab03d2a38eb12198dd17ab018d070108032fe902639ae9f8ccb2e901bdafdea8d0e50fe3a094dd0bd1e8f905d9a307c90b0308032fe10268fba4c0dcdb8d018ab9bec09085599bfb91db02f0e8cd04c6f5790b0308032fd50268e5a1e1a9e29305d790f1e4f19f05dfede2fbc105afe0ef9f0ca798f50492a902c91108032fcb026efbe8ebcf93bb38a08faf8c913b8aebcc97708986bf3af1c113ed770708032fc90273adbd9792fd9341fcc0a48aa96be7e6aac715f8ebe707e5ab30eb038f1308032fbf0274d7ef98e6d4f101edc8c9efe7f501f4c7e7be9916dd8d9b13bad118eb018d0b08032fb90274c98eb184df9b04cb8af39ba1f30a84ecc6d4d91590c7a48d0c82ede90e8bff0dd7790b030a032fb3027ea0b496d5d6ed019cf2eb8c828b01c5ecbeaf91019090d1e35ea0d75ab304f3210b010a032fa5020180dbb98dcef4d301b7cefbdf848302e799bbe5dd05c7f2b6f543819561af07db1307010a032f9f020182becbf6bdd8eb01bb83c6fac7897dd7cbe6d901c8a6edf35599dd0ab3130708032f9b020184ada49194eba102a185bf8eedeb03abc597f0db34abf09328c6db35f107db1508032f95020188ba9de2f6eb8101ddcd8089bdb9039dffbef5f54cfcd88913fe8d76cd04f33907010a032f8d02019188e0a181cf810195f5ed89bb8d01c5ecbeaf9101f8f9eaab3df2d54ac5331308032efb02019398a497d1bbd16bdcbdc3ae9f75f6f28cfb019a8dae9f4db5c51f99391108032ef702019ced858abfc8e90fab9ce0edbd08fac79ef102d3dfdd07a5831ca3018d3308032ee302019f839ce3c79b8f5093e7c6e7cd0fb7d387e90de79ba50af68f018d1d0308032edd0201a5fe9bdf87f2c30690c5e29685c705cf97e389e304da9ae5dd55ba9b03a69b04b1210b010a032ec10201ae95ebeb99cb95049bfed08dbbb30384efdbd89d5ab6c2970c80e302c9110108032eb30201ade8e5ffa4c98109e8f3b9c3b6df119bceb29ecf08cedfce9d07e989d102f9971d0108032ea70201b891bd99dcdeb501b3b7ebb1d4ad02e1e4d6a6f16599a6ad01c798d56b8304f30b03010a032ea3026100000dd200
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
  have blk16 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,4,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,2,true⟩],113,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 494 0xde70204eec4859485a1d50bf9f2ffff8abf06f990e7bdf923add6c7178bbd2bd9390b03010a030ddf0208e3e488faa6bd8306aadcc3c6e5d703c8eab1a783039ae1b4ab01f1f58d029199038f2108030dd9020c91a985d4e584d747c1f9b38cbec174caa292defb2895cc8f8d01e4f79901e883069f2f08030dd30210b8aa8ccbbccbb510fde6f7bffcbd05b9a2b0a7ad04d6e2c9af01eadded0fe7130108030dcd0215da82ffe9b495db048fa8bf9ec9c702b3e59ced9f63a7cf70bf7706030a0000058d020992f28bedb5ead3058ccee08dcee30ce6b5caff8d01d792b9db10f0dd11fb0701080302000004b502028295b7a5ccf6a90187e5ab90f1a902dcc085fabd01ebcbdcb36b86d54ee73907080304b30203000003db0201000003c50201000002f50201000002e90202fced9bfcade9ff1afabce3fb85e51782b4b39cbd109cb3cee503e7ccdb02e3e704f333080302000002cb0201000002b30201000002a70231c2b5e6bf95fb02bfdacebbadcb01e3c2b08ad733b1eb8f0ea4fb44d503f51503010a0302000002950201000002870201000002830201000001f10201000001ef0201000001e902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eb00
      (by decide) ⟨56, rfl⟩ (by decide +kernel)
  have blk17 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,4,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨47,1,true⟩],127,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 433 0x9b90204a89af79afdcae903b5dcf1bfb2874ad5ffedf160e6fabd34ca815ab30ad311080309b10209a7f693abf6f48d21eef697ab8fa706e59beffdd90eace4b7a909c5e1c302c6b702c313080309a90205000007ab0223d8fb9cdcd4e73cf79da2b923d2c79b1ff6cb0cf5571507080307a90207949685b6caaba909ebb7c2c0d7cd149cdaecdd9120d3e2c3b70782e3cb0489c7069f0b03010a0307a10205000005cb02010000059b0205a5ddcc89d6e19703eac1c9e7c7ff22eaa4aae713b28ccf12a9cd1ff901e7210b010a0302000003f90201eeb6bb83e5f9b50bada1a4e0a4a12399cdfaae870d8690adf30be0fd9b01838b390b03010a0303f70203000003e30201000003af0201000003870201000002f30201000002d90201000002c30201000002bd0201000002a30201000000000002950201000000000001ff0201000001ef0201000001eb0202b6cdfc8198f18120e488c8abc30a9cb3a7957cfedd01e69d57030108030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae00
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
  have blk18 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,4,true⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],179,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 444 0x4e9020499aee9f2f6c8d906cecbc9ff8ccb118bf58aa1eb7dff92930ffdf514f73903080302000004d30201a9fcfbadb1d4bb028acbb9eaf301fd91b28503bbc09702adc702a11507080304d10203000003fd0201000003ef02049fb8ced7e3ddd101e3ada180a88901b8d6cab397358187f34484b13b9d018d13080302000003d70203f1d8d2a690d59d14f7fdbfa7b5e91898ce8ca6f704dc8fa38103bbc09701aded02a11d07030a0302000003cb0202c2aab8ffcedff3228ae392e3a30de0a3d9c765e5eb34ff390703080302000003970201000002f10201a392c2bce1b2ff36f2bfddfce533e6a088c10c849ed744d501bb0703080302ef0203000002e70201000002e10201000002d90201000002cd0211b188a2c1d5bf4adfbe84f71ee790a71bc4d10d8901ef2107080302cb0203000002c90201000002b70201000002af0201000002a70203a0efb9d486b3890cebdea0e9c4c131e7da9abca105ee9bedf905cee3cd01caa90185030803020000029f02010000029d020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b900
      (by decide) ⟨89, rfl⟩ (by decide +kernel)
  have blk19 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,4,true⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],149,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk18 (.nil))
      400 482 0xfc7025abdc7b59ebce346b184f4abe536928983cd2c8f8acb20cb9f1ca3571108030fc302038aedffc5e3e6d30980e4bab5bcc958daa9decf74e2e2e37893a501aa8901e73303010a030fbb0204e0b1c597a6d6e71dddaaecc5f6fd30abfe909c9d4c9cd2bceb339fa6c70fa5c304f31d08030fb5020bd3cda5d485949b0796c3dcb498a702c5d7bdbe8f01fa8091a9018abfb902919908bb7911010a030f9f020ca7fb88c5c8cbdb0185f3ddbc87ef18b5ea8fd909dc8707db1d130108030f9d020b00000d9d02089c989495b7ea8b10eac49acfa6b11283abbdfcbb4edc8b12dd150b0308030d850208e0ce9d98f5b0cb29cb9fd4a8c8a312b9e9a1c1df02b4e9ca8d029efcad4cdf03c5150b030a030d83020ac0d9eb8ee1ffa903ef91a5c6bc8711b6c08cafad779fbbc504dca6f701aded01d10b03010a030cff0207000009a302038285f6c998958f07c8f3a28880b50fc5ceca86ed04eeefabad02d0acaf0d87e72cb77703010a03099d0203000007a30228848cf5ca959901f0fdead983d902e5efa4e0a10199858fa522f4bf1ff901e70b080307a10203000006b30205fd9aa1afe7e29b06c4c5b2c8ecc90398fca99ab72c8f8acb03d28513060302000005bd020100000000000000000000000000000000000000000000000003df00
      (by decide) ⟨74, rfl⟩ (by decide +kernel)
  have blk20 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,5,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 478 0x31df021f86d6d6ded5a536f7faf5bff979d39ed1eb0e819bbd16ab8726b101e72107010a0331d9022ec79a8d8c99ed0791e79584cf038eeeeba304caeb9501b583018d0b03080331d7025ba0b9c790f9c35ccdc8b59cfd5b81d1aff174b898b501caa901850703080331d10201a696eecbfbc79501b5b3efceb1eb41a1bdf3a54fdff0b901e8c70dd73303080331c7020900000f910238c7a0bdd8ec9108c38dfb86bb01b8addce903a397ed02bead06e3150708030200000bb10201000007e1020ab488e781e9ed4bcfefe8f102dcca9d0bba97369904f32f01080302000003fb0201000003c50201000000000000000000000000000002a102010000028f0201000002850201000000000000000001e90201000001db0201000000000001d302010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003db00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk21 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,4,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk14 (.cons blk15 (.cons blk16 (.cons blk17 (.cons blk19 (.cons blk20 (.nil)))))))
      400 540 0x2a102010000028f0201000002850201000000000000000001e90201000001db0201000000000001d30201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8d0202c896daf8dfdd0591e5c8c0a13cd5cfd91d9495309b13070108030f8b021dcbf29fc9f9fd32b5d7d6b1f916efabe576cd069f2f06030ef902268898d4aafa8f0185b9f3b18dc37ef7f588bf7cec85b901efcbef02d1bd01e72113010a030ef3022fd4bece83bafb4aaed281d6d90fcaade9a30487e7bd139be514f701e73303010a030eed020900000000000000000000000000000000049900
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk22 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x8402930217ecfab5fddec11bebaa8fc5ab1fe7faa8dd1df2ef9955ba9b53a31d110803028f022cafecde92b2bf6afbc0f2e0d352bffb91c745e0fbb9018abfb90297c108f52107010a03040000028b021fd5f9a3bff1ffb77b8fadfde9b48903b8d7de92fabb08b3c888f6f903bf96a3f303f5a5eb44d5570b010a0302000010d0e9d7a7f0868d5999f887cbd4fd0191c8adf3cc9317a8f4a58d23e2e59d4890991ed71308000000000000000002870201000001fd0204afbea7d9c5bccd05fedaa2f1fac108da9aafc9b30c8686da9d02dad29125a121010803020000000001fb0201000001f102098981bcb0aca4c10bfca3d89498bb13edf9aecfe10682cbb7d702f0f3a702e3e70c8f4d0b010a03020000000001ef0201000001eb0211b59798b8a5e31999c0cccddb09fe9bfd8906c2a8a322cb39060301e90203000001dd0201000001d90201000001d50210ced3c1e7a7cf0caaefd7a8c727bbf5b5bf05be99a15dfb331501080301d302030000008400000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
  have blk23 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],137,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk22 (.nil))
      400 450 0x3990231ca818c8e959dc909ffcedaebbeff02e6f988fed331b4d1ab2aa3fd019fe30cf52107030a0302000002afd185c3c7a0cd039de0fd9e88c101fda38da4f707ceaa915d8f04f3570708000000000000000003910212f18695baa5bb0fab9dcee9ad28c3a3b0b110edff8540f58b0185a507db150803038d0203000003890212d7dadbf99e9fa747e5bd93f2ebd15491febc9de733fe81fabb2c8f8acb13e4bf02eb1507030a03038502030000000003810206e7f7d1e1a29902a7ccaefb9125d9decd2ed5e337b1018d1511080302ff022080c88ea5dbf540b4dbb6e4ed018c9bb4eff50debd79f05f3a720c94d03080302fb0205000002c50201000002c102198197f3a280bec30fb9c1d89bb9c73d81c7f9b4f1069689ccc103e9a5e501f6c714f75715030a03020000000002bd021292a2d9c582a106b2efd69da307bc95aea509e4d0d90ba1f907db2103080302b9021fe5ebe2cad3dd03aeeecfecf1d5039796dde1a158949fcf019f8b9b0192c104a701080302b70205000002a9021bccefc4bbe4b6df2df0e9cef480db22fd93f9f99102e9aaf18951b68d02c2e102eb210803020000000002a502010000000000000000000000000000000003bf00
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
  have blk24 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩,⟨113,2,false⟩],1045,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 527 0x8f10209b6d2a993beb0ff0e99fcc19ac0f90fdaf9befca907e2d7d7fd01d684fb5ab35713080308e90212f0bf86c8bcb5f3048ae6eab7acbb0295f0f58aff01c6a5acd723b7ef12dd330b03010a0308e3021bbfb1f2cdce89a7648293d9f1bef567c08d95ebd73ae6eccce506d3ccf707a58330eb1d13010a0308dd022887ea80d0cbdd9b5bafcbd0a487e741f883c4a8f1389b97cdf902aef7e30794810fe707080308d5022ed9d1eec7bdf18f03b7e1b3fbb4899101f7e6a1c6e6d76faa87dba16a8983d501a2f1b101838b01e707030a0308cf023b8bb3cebcaa90cd379bb1e7a2e5f52cecb8a8d8a308d4bce6f901a59cf70192c10f815707010a0308c90240d7dab8cdb0c3c101868bd4b1d4c0d304f3b3f8ade8df02b1d9cdfd9730bf8fef0ba1f902eb01080308c502439dbf89cdaf9ea901d0b880d6bc86bf04cfecebd2aeaf04f6eeabdabb03ebb0e8d529ffff1d911307010a0308c30247dcf9969aa59c8503b1b0f0aeffe5a10480b1e9b4c29b01b6b1ebfaa354b9a19f3581a102f99703ed11010a0308bf0265e79bcee5da96a501b9e7a9e2ebb09518ba98dbe6d531e093b6a31fb0aff513e4bf1ff901e707010a0308ad0270c59fe4c4f787c70bcbb3e39cb58548ca98b08326aaec830df9f704f3571303010a0308a70270aa92ccef97ea8503b3d9e3a6a3d0e502ed97cacbaa9d0295f0f58aff02afd09eeb11d9f504b1070803180000048c00
      (by decide) ⟨522, rfl⟩ (by decide +kernel)
  have blk25 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],113,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk23 (.cons blk24 (.nil)))
      400 739 0x8950207c7a6fd8282c92dd6dcbac4db15e2e1c8ff02a7fbeb13ed330b010803088f02139b8cbb9586cf209c88aab4f536cc98e4c1479593fb4484b16ae9038f210b010a030889021784f6b2c1d09923c6a1a897af11d7dd908b09adeeed0c80e314f701d11507030a0308870229e3cd9d83aea364bae9afeb936faa87dba158c7bca707e2b11f993313080307fd022e8393efc79ffb32d0d69e8a8102a0ed92b306cced018d150301080307fb0237ffad8dddf0e701f8ebe999a3c9049698f6aead03ebb0e8d504a09b9106be9b0bc739080307f5023fd399e6ceeee101f8ebe999a3c909fe9d98d08f0ccc89d9cf01d684fb01e69d17d33913070a0307f10256cd8b95dae9fb0295ccb1fce0d950b6bcd7936de3b49b41e6f5018e877907080307e502609ad3ffa7c8a30488ebfbfebffd06b4c6aebba343bff6d911d9f5369907df11080307df0271c6bc94fb91a70291d9b8aae1d305968eadefcb049eb1f38b01d9d1b501ff9107db01e711010a0307d70215000004990235fee18f8eb7cdc702d7dd9fe59aa90ad3c6fee0fb0aabacfaa301c0e4d920df79030803048b023eabb598c8a1bba302eab0fb8dcc8d0285e3b2c8f115e9ecd52ce98d38c704e10b080304890205000000000487022aaaa588968ed922c4e2e3a5fb12dae1bff132c4f1971d949518eb3303080303fd0243e5ed92b7968970d9c2dde7ad318bc6d9a302c9cb83e555ba9b03d3d1018507080304000003db022491bb8cccb5f18519ed8798c6e39301a3f7d384912cf7b48b0bafdd07db01e72f080303d302389acb93cc819ff51a8dd3edd5f2ad0e80d3d1f9a506dce2988901a4ac8507db79010803040000000003cf0202e2efacb0bedf03c3969fa0ff049c8389a70fe4bd199b018d060303cd0216ecb3eccdc1ed0dbdb1c4e5f303fba5e9af04a09b91049f890fe71101080303c9023eb69af3e2ecc368869ba0f38d02ccd1e28a9f04b3f9dae706e1f4f90ef8af10890b080306000000000000000000000000000005e000
      (by decide) ⟨56, rfl⟩ (by decide +kernel)
  have blk26 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩,⟨109,2,false⟩],1571,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1003 0xe9102069ac7f7f092d9811287e2ba9bced706a9d4a8df9b05ac8c8bbb04a09b9104defb0ad31503010a030e890210fae4a3d8f7f2cb2beaffe1a3f89b0cf0aec9bbb1028ae9b6a740f4ad14f702a11307010a030dfd0212fedafcabc48f8511b7dfdcabdfb91fd2ddc1c6f313ebb4b4870487e7bd0e8bff038f2f08030dfb0216b9d1e6a0bfbaf329cbacaddbccf941c9aea4e8ef3fe8f29fb930bf8fef6287972883018d2f010a030df7021ba6c8d3b48debed79f1d295be88f727a1929eada15bafabe9c52de5bceb1badef41c9018d15070a030df1022bb9f7c79182ef87019da6bcd7a28b934daaacd5a6eb078691c5df05cf9af507e2b10ebd0308030ddf02318ea7fcbbe1a9a10184a89582c9e187029cc0a993cafb01e8cac2fdbf018fa8978101fcc6952af31307010a030dd90236d9eaae829dafe176abb2c4b9a0a901d9b09bffc2a102b0fcb6e5bf06d3ccf709f3950bb71508030dd3023ac2a188dec190bb02cba39adabf95bb01aecdafb4a09901d6d9bde9c14585c19301b5b3db0185a501e733010a030dcd0240d4d5a9c1e58ab703dee8aff1e9a4c9028ccd9cc4e2e303d3c5c89bfb75f883c50aa8e330eb01d10b010a030dc5024bedb7d6e9ebdbe701d6adafb3839cf9029896c5e391c33dfbf8949310ecc9d341f8810185a50308030dbb024e9297aaedb28cbb019cc4e09a9594db77e0c393fd831be8f28cc51cf3e88524c3f706cf1d08030db90257d6af84e5f2f2d502d19fd0d0a7a8d50288f18adb81bb02cdc58aa8d30fe4bbc5098fa51e910b08030dad0261b5a0c69293bc91028397bab5b0859b01cff4bb86cadf01fdf5e1e4cd018198c3a14484b14cdf01e72f030a030da30261a6c9dc9189dd9b03f9d0d7f5f4cff503c39f80de989102cba0b8cdf102b295e09348c5e701c5c95707030a030da10266f3d596eeaba9df0282a2a68c99f9a501959aeeccf58522a9cf808f09e0c5cb0b889f09af210b010a030d9d02778ae6fbd8d7f88307d9c7b7dcecfdd706d2f9cc90a1b917c291d5abc9248aa9c8c10984cac103b8a1038f39070a030d85027ee1e1fed4e0f2b701f1a0e6a29285c101e6c8bbcba98f0692b89cd2911cc5ffa925eaeb019f9f0d8313010a030d83020182b6a0dd82dfe0a501f0d6d9cac3929501a4def897d0ef03ffded3a70484eedf01e69d0ebd0108030cff02018491cb95f0fec7ad05cfb6d3d5a6afb90499feb5dab5a303b7d3a193c91cb6d4ab0ccbcb02eb1308030cf9020199e2f0d5a0a3c49502a380a0e9f6f8d10dc883c0d59f21a08d9ad506a3abc70fa5df14f7018d07030a030ce50201a0a2fdddfce9bbd304edd5a1f0b1def305da83eadc86df01bba3a6feb91cf3e88524c3f71ff9018d11010a030cdb022d000007e800
      (by decide) ⟨785, rfl⟩ (by decide +kernel)
  have blk27 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩,⟨109,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk26 (.nil))
      400 786 0xca30204e9cfedadc89b058dadaad8b33a86c3e52fa0d74cdf01bb0b0308030c9f020ed5d3ece3a08b0896abb5b6dd03a3a5d5ab1add8b07db01bb0b0308030c97021683f8d9af92ff0d9fe5a1cfef69fdfdbd02989507db01cb070108030c91021ad38fd2e0968533e2e8a7dacd01eea09af89740a9f19729a7911ff9210b08030c8d0222b2e78383f4a50991b88780f714c28dccaf0bc592e50ff99941c901bb1508030c87022f8fabb5fcdfef0292a288d9f19f0196b28ab5d5718d9be76edd896a8f04f3570b030a030bfb023add82ca80f9fd33e2e8a7dacd018ee6c3838930b5c0dd07949701e7150708030bf30247efb2c7abf1f10283fd92f49dcd058cbf8ee9ff0ffdb295d90ca5b7e311b4bb11d51503010a030be702589cc5e5e2c9bb42acd68592c93180a2cbc740a892a951d9ef03d7f1151108030bdb025facc8b697aae165a782a5e2e360a8a0d6db099dfec703e8dd0ebd018d1503010a030bd50264a0f4f9a188f76899d6dea0c10187bcfddff901cfaaad9b7ce1ad5ab307db4d13070a030bd102648fd6cefcc9e903b4b99ee9d8c101ea80cdc8d101e5ecb7f102d0acaf06f9db01d10b08030bcf0269ed84b997e2dd02b7abe698b5d118efe0a8dec723b8809b9712b2b6c9118be914f7570b030a030bcb026ed99693d3d9831fccf8989eaf43d2f9e8b365889ce501b58307db391d08030bc9027ba0a49aedea9d03f5c3a287c501c4b6ebd701c486d901dfcf04f31d0108030bbf020188d0bd82ffdacb01b5c5a4acddc104ebcff28ca504fda586ff09b682b302d79302c90b08030bb302018fb4a29dc8f3db0288d1d89581eb01aa959df9b35fbccc813abcb1019f9f210b08030bad020193c0dc8991859338b8a386a1d56dbec2e9cf79e380ab09d5b539070308030bab020196c9a2999eb0c302a6c6bfabf2c301dea3aac5ef03dae5f4d9018abfb906e6bb02c91303010a030ba702019ede93d1dfc28b03dade9bff97b927a1929eada146ec9c979551f99cdd248a83570108030b9f0201a5e2b78cd49ba504ade898e8bb8103e5dff0fefd01a5e99efb17bd93038f1d0108030b99022b0000068f00
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
  have blk28 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩,⟨107,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1277 0x10e10228f39e99d38706d4e486f7148cc1d10fe9e701e721060310df020285cfe9d6f8f506bfbfa6c5bf09a1febef703efd6e502f99705ed1511080310dd0205c181b6a5b28f1189e3d1fac949ccf2f3a575ffd38d01adcdbb2ad11507080310d9020af89e8abace9904919181a0cb0299958ba54484b14cdf04850701080310d3020cdcdc9382a39902f3e2e593c507809cc102bead0999390301080310d1021ac0eef4ddbfed38858ca3afbf508ac69ba32df1c7a755ba9b6a8f04e101080310c1021ba1ebe29391a901b7d6c1e687d303a0a9ee91c533deed871d94951afb1511080310bf0225efa9a68d97e301b6d0ef9295b70a9fa399e3bf75e2b8e901c2dd87659302eb1507030a0310b3022eee91b2d4be9501af8cb895c7eb039596ecea9d148cc1d12198dd01bff31301080310a90231f2bd8ac7b5d910d6d1c796b73dd7b8d0cf29f089ed2198dd02959701e71d07030a0310a702349cc5d7978ef501a4d9cb9da3e908e3bc97d0c70c8bc3bddd02ed8fff07948109992107030a0310a30234969093c890e70388eaaea9f1f70eaee7f185c70489d299db01a2b6cd5ab306fd390b010a0310a1023fd6e3c88dbfe102a6f6f2c3b8930389fdc5ecd32aafada50dc1c72cb702bf010803109502469fa5a389bcdf018b8ed2a094b30cbdf583c106a3abc70fe09d04f3571d0803108f024fc5eff2f188d95492f4a0d5e156b198aab707ac80a92198dd01bff31d03080310850259abc89bd2dab103a5c389e5ad9f23dbaef0eb148cc1d155ba9b01bb0b0108030ff70260c19085eb86db04fea7aca1f7b30289e4f7d5fd06e3cff693019b83f522a5018d1508030fed0266efbfb7aebcd5358bf7acb1f91af6bca2a71eaaaea302f99704f3330108030feb0269c9a2f689c5a9069f95838c92d32abef6819da70287d997dcad5ee9fddf02d0acaf02b78106e308030fe1027497d4fb92e2ad01a2d2b9a2a99b04adefa9e9b105d5a6a1c107cfe3f713e4bf35f107db79010a030fdb0276baa28d97c0910686fe8aa8aea90aa09bf096e714d6c9d3d915adfa8113e4bf14f76b07030a030fd3027ef297cebcf4a1019e87b8cb8ded01efa5b8a6dd03fa9bac9307fec7d30a98cf2fd32107030a030fcf020181e88583b6c4a30d8b868a8f8b20e8b795a104bde2a303e0d304f3570b08030fcd020185a4c1c7fbfde116bbacd4b9b16faa87dba101e5f4deff0193e2e101f1cb038f2103010a030fc9020187faf5efd8b9c902e9f2e5d08ca560e3d7d98723ac89bf32f7e90185a507bd0708030fc3020191bcde92fcacc7358dc1a1fcbd5894c3f3a912b2b6c91dd9bf309b151108030fbb020193bca4c1e298a703dfe2c599919718ca86d5ef01ada2bf019ca902c90b0108030fb50201a0bca5888af79b0a9fd0f6868bfb03f8a0b1ff9d01c7e9fb9f25fea107db571503010a030f9f0201aaecd4c9b684eb01d6aa9798e6f90fc7b1d0cb06a6f1e322a50306030f9d0201b1d8ff9cfbe9a308f5c4a2a3caf90df2bfd489d54bcbc9a99d01a18b88c904bfd9571308030f8d0201bb8bb2e9e3e2ab01b38891cee9d501e5db8294e75cc7e6c324a4a91089390108030f8b0201c3ca8ded9bbbb308f2c190f0a0bd658dace4b12cd5f29f0bba9735f104f33303010a030ef90201cec08ae8ddafd903a5c389e5ad9f01c1dfb9b5b13d80e1a31af1c526b1210308030ef30201cdecf5f4b589c70999a4e4b289910ac7f9fa8d8909918dcfaf02a6e9e914f701e70308030eed0245000009fa00
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
  have blk29 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩,⟨103,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 14855 0x4989023c90a688c1cf269ea482e94584df8d5ac2d926b102c3060349850201d1ced1cfd2a101a3d2d6d8d310ddffcd11b1c31101060348ff020284fdefb7dd8d08a7c2dec101f2d491018e8702c913060348fd0202e8dd83aabe994ffdc7c1ad5f8afbed228be91ff901e71d01080348f90205c3f9e6c9fe8f04b9d2a0cedb04da9ae5dd06ffd9bb05f3a707db3911080348eb02068d8dca84f1c51f91e4e699a13fe2c4dba34fb1c6af5ac2d91ff9018d0b03010a0348e70207eeffccb0d3fd06a0b4c7e5cb0eeaf8ede304a784cd05f3a702a11501080348df020bb3b9adc5c48505a7b6f8ffc90cd6b7ab268d9b4d01060348cd020db0d3bff6d2d502efbfb2c3c964949be937a0b30185a5069f3907080348c3020dcfadfeaf8a9116a9b7c5fbcf11d5f3d903a69b038f07060348c1020ec19add9dbabf08e0e1a8ded703d0a1d7db178bbd2def018d1503080348bd021295ffb7e38beb29acdcc8afa518bfdcd38f1fd8fecf13bad10fa51501080348a90215bf86deeeaba111d9abb395ed0385d58d8f01bfc18902e3e7069f1d1108034899021680cadfcbddaf02a7ccaefb9104bec5f2a90ac7d6db0999a1038f1101080348970217e486c8e0f0ad4bcdd8cce3c5199ff6c79309f9aaa70788d508ed018d130803488b0217e28999caf4c301e2e989e6aacf01b6b1ebfaa320d0f39d3feb832cb701850108034885021be1c3c498c6ab11d1bfa798cd0ac68fb9dd02f0e8cd01b9f103ed1307080347f9021d88f581bfe58d65f2d4f7e103b5809f01aded018d130301080347f3021dcae68e9dcbd723908298e9bf0c9795bfb317ab98f90582f904b10703080347ef022094a4c0ffe59306bca3f3c78f18a881c4850899e7c954e902a10301080347e302218082e6a2819f318da0c2998d24afd9bfd909d4cfd506cc9505d1330b03010a0347dd0222aab8cfe0e2894fa4e8ccae9d268dc3ddc90988a8af01e8c70dd7670b03010a0347d50224bee5b7a0a38d67c08d95ebd753eff895c56fd9f7b3018488c10280d902c301080347c90224bce0b1a8d5f901cdb8bfa7e09b0187cfbce49501ac9dfefd13fe8d17ab018d1d07030a0347c50224b9d8e8b5a29b02e6d3fca8f9e501af80f8fbdd01b1e7d3930a88bb08ed7707080347bf0229ecfbf080f88713e0d5e783fd0b84a8b58f0799ebe50ab2930c8f2f01080347b1022ac4cef0dcee8520b3cac5bcf90cd9ebf4c303d5889302b78104f35703080347ad022bd08ed8efdc9f2af0ceebe9df4b85ebc2b71681f4a92693d31ff97903080347a7022fb595c9d9bae709e09cc8d4a506d6b3859f089c9da51add8b08ed67030803479502309bf5a5cca9a93998f5befbc129c3ed9ae91185ed99178bbd2cb7391d0803478f0232c08596bbe6d341acaee9c9bb79fdc8eaad03838ebfff2c82eb1ff901e739080347830237cc9b8dadc6e50fffbfdada9701a49ecaa501a8a5e522a5150b03080346eb0237c5f7b5eabfed01dcc58eb28e8902acf3e0a49301c7e9fb9f01c8dae101e8c713ed3907010a0346e3023b86cca6f1fed718d68499b1c72bbd8c85d30bc7d0df0cf79f1ca3390b03010a0346d9023b81cae5f6a4bd01b1a281abe3ef03989a9ca3f9049ae8e8bf02cc979b02b78104b1210b010a0346d3023cb5bd8e8684ff31f384d8bac76bba8edbb701b584c1c15c85b749977707080346d1023dad81f2889ee501e6c1a898b1f701ced5a1ddcf01e8d6aec748df8508ed018d21080346c50240efecd0aad0f701b4f6b8c8bd9901cea6b1bd9f46e5faed1aefb930eb02a111080346b50240ee80e2c6b78101e9c8fdf1fd9d78f495f0fd0382aee0cb02fbdbf705b9d511d51303010a0346b30240eaa986fe839502d188ecbd89a501bae38d819349a396cb01c2dd8701b0e303ed07080346af0240e4e5bdd1b5b303e7e7ed84e58306cdb4fcccd10debf9dea36ba0e30196bd069f11080346a90245849992a0fb8f01a398b1b7c105be99a176cd04e107060346a7024895c38cf0e3bb02abfea7c6a89b028fb487d8d73b9fa6f90af68f02c315010803468b024893bbbfadfb9902e1f08da5dd9939acf8ab910de0c1bf13fe8d01838b01e73908034689024bffa0ace9e2dd0ceaf898c8d914efd1ecf91dbd87d338acb501c5c9038f2f08034683024e95c5d6f599b723b894dae4cb199ca8f3d56595eb26b101cb0701080345f7024ff6ae95ff9ae93cfaccf995b74ffdc7c1ad019a8dae9f48df8502f9970cf52103010a0345ed0250c0a0ced99e8301bc9898fed3c31098d6c9db09ca93a902c18906e31507080345e50251fafbc8e9beb56398b2c58eab02dbbdbafde70197ade0890191d5b5038cdb11fb3915010a0345e10253a4caccc9d38152b7a2a893b329d288b5d33b9fa6f91be3a146810b01080345db0258c9f5a2bdbefd019bdde1c9969501ffed8ff4a101e1e7f0b766a3bb018e8701e72f080345bd0258c2a29094f1f702b7d2c6d49ccf049981f2b6e502a5e7ef992c82eb038f0701080345b7025d8edcbcbbeff901e2e989e6aacf028ca1a996cf03f8f9dee9039c9ac703a69b14f72103010a0345a3025d89aca197eaad02cbd788c090f502f986e3b48b78fbdf9101dbeb8f02e3e710f32f0803459f025d86d493c5e7c70381f4898186f301c7bbf99ab901b680ef8b2ce98d50f10185010803459d025cf6c3c1d9d6e305bbd6e5dfd0b304e7c1fefd8905f7b4968f04958a8b07db670b03010a0345910262b2ebf5e8c6f501fce4fff997ab0298b79ac5ab01aa8cfd8132f7e90a9d1301080345870262afff9290d2af02b0e2bdd2f2e3039afcf5f6d101ee94d38d2693d341bd038f03080345850262a7b8e788f4dd03c8b0dfc1e69d0ab6e0b2acfb19bc9fd2a902fbdbf705f6f506fd0b03010a0344ff02629998f4d1adff05b9bbb4eef3df22c084b1f99d08a7c2dec103a3d89135f102a113080344f50267ffadb7adb48327b2a5e2d8874ffdc7c1ad61b89dd92198dd4997018515080344f3026aacebb79cfad727abb7c7adab109de4bab705f9fadd0288df01e73911080344e7026aa6d485a3be930191e0d9fc9baf19cfffa6ab2accbad70ab29304a7060344e3026d98ffc4cfcbed0287b59adde0bb0dd1a18181b70eb3e588970ad38bb104d0db0ab301080344cf026d92d0e0d2c3e102feaafac6d0a501bf86bff5d501a49ecaa524a4a92cb71d11080344cb0273bbc6daa29b9b1a98d8dfa2f50ed0c6b2b703efd6e501c4b7330301080344b90274cfc5dac9f6d34ec0f2d0b3a736b2e5e7eb1681f4a9198dff08ed4d03080344b1027686d9ad86a1b12e9394eadad70bfddaa7d301d89a8101a89704b1151103010a0344ab0275fcaace8292bf01ce90c2e9e1d775f6f28cfb02e2c0f4eb028be3ed03d7f105d11d07030a0344a5027887acf08484c527fbc1b9dd9d3381acd3ef72a7d102dfb3038f3313080344a10277fce686f4d8e701c7b897aeb38301f7ecabf98550e483c303b5809f01838b01d1010803449b027bd7fef2edc0e11aeb9edaee89239bf8fc9707ac80a90ef8af038f4d010803448f027bcd8cae8cf28701bbde90ed9cd95dfad2e1f326aaec830e8bff0bc71d0108034489027bc299e9aca3ad02daaa9ad4919903befbb8e189018bb6e0d91ef1b754e904f30308034483027fb2dea0e387dd35eacbe1f8890aaab1deeb02f7828303ea8707db211303010a0343fb027fa7beccdbefb301d7c7e6a4a6fd0887dbb6b50a93e7f90bba9730eb1101080343f5020181b1dec589a6d931bae599dba11ca1e4aba73fac8ced7893a55ab34d1303010a0343f1020182f0ac8acf94dd3b97daa2d1eb41a1bdf3a514c18e951d949535f107db1303010a0343e9020183ce8bb8f0afc7428f888d90fd12878ba4ed1a8ad0cb2c82eb08ed7707080343e502018591ccd8e0a6b346f8c2d1e5ff36b2e5e7eb22d2c0a936bfeb5ab304f32107030a0343dd02018585e6f9eda2d901e8bbeceecf8101949e8e8ed717befeb1029fa302eb1501080343d70201898cbaede38adb71dcd1b7b7bd02bbbc82b1f902bdf9f8b755ba9b038cdb10891507030a0343c702018980a4a0f78d8d0283948ac9d29513d1ccdcb8d106e9a1868503b8c6dd02a8c9038f3903010a0343c102018ba5e090b7d0f7029dd4d9f3b4c752acbfb8a52494f6990cdbf11afb0703080343b502018ba1cf95a09d8102d4b0f3c5abe31aefd5dcd32683a6812693d310890703080343b302018b99ad9ef1b59503bdd0eadbc5ad03c3969fa0ff01c497bfb502908ceb028cd7038f2f080343af02018afcb6c0cdc9db06a5f1d784d5b31797a2b6feab0de4eabff9018bf2db0283f502a107080343a1020191e2dddcff83c701d1abd888cca52696e8d8f345faa8d350ceab0185a506fd0708034397020191deb29ecee6a50281eb95e5d4f906a0b4c7e5cb0681aacae30bc592e528c6db2af33308034395020193d0cdabb787bd03a5d0b2c7cbbb01c4b4dad38f7dfffd01e8c704b1150108034385020193befeabf4d9f504f38bf5b984f10e97c7d6eab70fa3f1fffd15c0f3ed03e0d306cf1503010a0342fd020193a8fbccc1e0fb0784ecd99cc6c10dabe9febedf0593e4e105a9c905d10701080342f302019a90e1f2ac93cf0496f4c8dbb78508dcf1c7b493268dc3ddc93fac8ced2c82eb35f1038f4d010a0342df02019a87c3c0f0a78b0588b5bc88d2bf0587e5ffb6d95da1adb17dfffd04c6f508ed7703010a0342db02019a82f4a892b0e905a3818e9c918b2180e4a591e51eecbcf6b51d999cff49bc8501cdff01bb0b030a0342d9020199ebe8acbce1bf07cde8b790ade508a785dcdb9b2cd5f29f01afdbe90fe70701080342cf0201a1d8f7868aefd57df8f7dda39b01c384f5d9db3fac8ced2ed5e346811d01080342c90201a1c5bfe98d8ced02dae0c4a6fc9361dde1f1cf45a0e1e564a8971ff901e7330b010a0342c10201a1a8acfdd0b8d105a094e1d4ac9f05b6d2ca87937591fd9b2dc9c30dd73901080342b50201acbad0b3e8d9eb67c08d95ebd738fdd7d49107ac80a90cf79f35f1038f3907030a0342930201acaafe8feabcb501fde189f6bad1109a90cf98f10bc4bbfddb02acf8c511b911010803428d0201b097f9e7d79dd77ee1b5e9b3b901af94da9aa304f7c3a6f501a6c3bd1ff9211303010a0341ff0201b08da2eebfccb301edf6b4dcb797019cb3f5fabb019adfacc744c4e70fa51501080341fb0201b2e7c5a084b3a901c0cb83a7e1b7019c97bbe8af018ccacdd70194dbcf01e8c708ed018d080341ef0201b2e28ea58eb7db01f8cfb1aa8dbf63ce86f3ab07ac80a934fedb01a3ad02a10b080341ed0201b5f0e7eb98d5f70194b1dcece53ab095f105d09f018d210b01080341e70201b5e5e0d8bfbab36edce893e5b101e59bfff59b01c1e8b3e520b4fd34ff1d01080341e30201bb819c90b2aeff01c0c790a794eb04e5ab828de104a4b2f2d905f9fadd03ea870ad33303010a0341c50201bcc7f1f884bc8530d6abd197871898aaa4c51d999cff48df8502f9970bc70b080341c30201bcab8eb1c6bc9f02c8a98499b3c30c80c0f0bb15f7c09b07a58307db790b080341b90201bc948bc5fba2e704a6a5bceba5e101e191c2c7a54584df8d01d3b1d73dfb7707080341b10201c0bb8de0ec8ad90195fcb9ae86b301c1e99fa7fd02828bbdf145a2b70192c14d0b03010a0341ab0201c09dd39d8a81eb03afd6e5c884c306e9a186850cc2abc710bef10bb70701080341a10201c6c2dcbb97d7e701e2e989e6aacf01d7f7aabcf3689ddff32693d3038f3903080341890201c8dca495c99de701f6acf09f9bd501c199f6ecb102d9fe8ca501a1f7c326b13903080340fd0201cbd2c2d28c99d11882dcc1c7b90adda4bbf31a8ad0cb0c9acd14f73901080340f70201cba6ce9dfb96cf03a1bce793e2f701cefd94e49b5da1adb12fa0d74cdf038f150b030a0340e90201cecf9aeaa4eebd5c90869d93d702d5dea5f4a901d7bdacdb7dfffd02dfb301e7150b030a0340e50201cec8eab5eca6cb0196f29daa998339acf8ab910adab3db13fe8d01a89704851307010a0340e30201cebc89ccfb96e701f8c58dc8978b0ee4cb838fb10189adcc80957cec85b902afc1c101caa902e515010a0340df0201ce8fb6ddef9fc9058e919ce382f305e9f093b1f5169da3a5db0487e7bd0acda5018d0b03010a0340d10201ce82d5f4fe8fe505fcbce3f3e78308d188ac99c50becd9a4b705d4f5a90dd77707080340cd0201cdefc4d7d4b88f079ebab4df9daf10a0bba7eca70bb6c189ab37a0b302919908ed1d080340c70201d7fab2fce5b5d90198c59281f4dd7888babbed4c9a86d30f98c12bd90b03080340b30201d7e6a3c4a8dcc702c38691eafae1018295eaf3a522c2d1f113bad126b1570b080340ad0201d7d8eec9aaf6bb03a9bcffdbe7db0ca5f0ddfdcb0297e4889304b9aaf503ea870dd733080340a90201dba287c2f39c9b1ebda5f7e48f22a585b3992bd1fefb1bcbe34cdf1511080340a70201dafffafdaf91d902b8fab7a5d79502d4ecacee870adab3db3cefdb26b115110803409d0201daf9928987f5ff02f495b697e38936d0afdbdd228be922a502a113070803409b0201ddf7ad9593c1a501ef90fcb1aca702819bf7e7d101d4e7e4b707e2b11ed71d11080340910201e1c7ccbaa09f8101e3818a849fe501a5afe5db9f0fbbaea303d7f101e7150108033fff0201e486e5ecc0c4d901d183fcbdd6fb7ee5a9d6ed0189d9df8d01d9d1b50196bd02c91508033ff30201e3ea9f99b68cc103b3c1a0ccc19703d4e5f8b9a303c689a09b02b9aae376cd04f31508033feb0201e3dbfbeff0f0b504a5d8b6b89cab048ba6dfa2df62bdf4df29a7910ad3210308033fe70201e3c6c6f1c986a305d4ccccb0a0810187a2a385ab75e2b8e904dfe4b11a9ed935f105d115110a033fe10201e394cba096e3f908ddf4eca7d68908dcb381d3c309ccdda1b108bd9bb30ab29304f32f08033fd30201e2bef7a6f7bbb10e81d3fac893fd14a98eccd5851f899c91bb07caa18718d88106e31508033fbb0201e2a9c2a8cfd19f0fa494f3c18ef91df2dd84daa704efda9fd903a3d89101cdff02c90108033fb50201e2948daaa7e78d10c9fbd0e098cb23e4888cce8f1d93bed5ef48df8502cbbb01d10b03010a033faf0201e1f0b582bae0ef12ebd69fd0fd8d20b3cac5bcf92debd5fff731a7b9810ab2931f993908033fa50201e1d3eeafb0a8d714edf7f5a984eb03d0a990a0a505c9c5b2cf018bf2db41bd02a11308033f9d0201e1c5cb85eb8ccb14eccf80c587cf77c7d0eef18b0286f192d301dbeb8f35f106cf1308033f990201e1beb9b188bec514ebfac693898101b196bfdfe1a92cd78be4ff34e9dac550ceab03caab02eb11010a033f970201f8daf4f4a195ed17add0f8cdbf0ffeb0c7cd2accbad737a0b34ac5330b03010a033f910201faed8b88b5eae331f7c7e1e8f726e2b381b71295a2bd01e8c70ad3151103010a033f850201fac5a5c5ca879d02d189b4ce9c9b03ceafb895b30f86b5d29106ffd9bb16ab8730eb390b010a033efb0201faadb5b789b1f304828cbf9686fb0185bd929c872cd5f29f029ea7f11ed7150108033ef50201f9f5dabff2c09107968ae6f5ebed03eb989bfe9701d9c6c2b703c6aebb50f11d1108033ee7020285af9ad8e38fbf0889c58eb4f107c3f499db02f7828302f99702e506033ed1020286c9c9c4cb8397049d80a7e1ad49c9dbdf01ab8feb01cdff0ad31d1108033ecb020286c197c0e695cd3d83c4a0dbc101dfa699edd147cf858950ceab01b9f1018d2107010a033ec9020285fe87a2bfa8fd048dc8f0e0a5e905c4dca080b3049f83fce502c0dde701e69d150308033eb90202858098e9d6bda70afdb8e9f2c0cb03efcad8e9a14997ce9d7bf5b361af04f32107010a033e9b020284cdecd2f9abeb0ddbd6c7ddfbc904e38afde68911fe9cf8d31a93869f4484b11ac70b03010a033e8f020284c5bacf94bea10ddb9e8495a4fb3fc2b8bcb5bd318aed85ef0bc592e509a69117ab7908033e8d020293e3c7d9baeaf501a8f2efa3e6e50187e7feeb8146fcd0c15acbbb30eb210708033e81020293d1e2cc9297a1029698b1de978509c8ced4ebeb26e9b1b89d09e9b3fb068bdf390108033dfd020293b78af89599e303c9ededceb3ef07ac99dbce976aa2eca7018bf2db01dfcf04f31503010a033df702029892d9af9282bd3cabe0a4f1b701efca9ab2cb1fd8fecf27b1d918eb018d1303010a033def020297dcae89dbc4d90398d0c2c0bbc908e297f0de970ae3e5d1b507e989d109a6912af33307010a033de3020297c198b780a5e704d0c598d5cdcd02c8aae380ab7fd5d0835fd48f3dfb01e72f08033ddd02029f9e929bd8d28f39818ad6d1f344b8b887e7019cd8f0d148df8502c18902c30308033dcb02029f8bbea199bfdb01afe9d1cec1eb58aaa48ac926aaec8305cecb0185030108033dc702029f8294a3f9f6c101e9a8d5f6f7dd02d7a2e9e9eb0aba9dbb14f701cb0b0108033dc502029eefc0a9bae48d02e2b8c7b0fb9542c6c8b0f936fbb7f116caef01e7070108033dc10202a1e4e5bfe9bfcf0183f990dd99f718bacaa2b30ebbfeeb02e3e7038f130108033dbb0202a4f388e7ef9695549199fab8bb67d0b3cfad019e88a118eb018d0b0108033dad0202a4b9e3e489cda903a8f8f8d7a5ab1299affba3a1029cbdf99d3494c935f1570708033da10202a480bee0a484bd069bc9fe97c79f05dfaae7879d06f4808ac102bf82d513ed330308033d950202a3e3ec9eb1a08707c992b5c0f0a30ba9eaafbdbb01e9fee1e902cae4e12cb74d0308033d8f0202a3c799dcbebbd108f2c190f0a0bd1586a58dbea304bec5f2a904f0c58502b78104f36708033d890202ac88d3f2fec28b058d99b9a2e4c312e19dd7b0e104b68ad181029490a50489c71d1108033cf10202b1b0e6ee8e85d95bdce0a8badf36eee0f2970c9cdca7189fd71ca32f0308033ced0202b2e3cfd7a4bcf7058aacd5caeffd0fa1c8b89aaf05aaeed5d766a3bb0bc7390108033ccf0202b2d9c08ba5cfc505cd91f79bab8308dad9f585f50aa2e18f9905bc9ddb01dfcf038f3913070a033ccd0202b2c5a0f3a7f4e106c6bfd0cf95fb07fab2ade0a903d4c985bd0196f9f701aded018d0708033cc90202b9b6b4cdfca29502868d85d0cdf90493c7808ea507cbf0a544d51506033cbd0202be8ef2bd94d7f910dab9edace312c9e0fbd71b8ddfc313fe8d30eb02eb1d08033caf0202bdf9e8b2e1a59d0187a0d889e5b902fad6a4f4ed03bbb4d9fb06e1f4f90fc7a104f30308033cab0202bdda99a394999302bee2e898faa901c5ecbeaf915683e9fb5097a122a5018d3303010a033ca50202bd90b5fee0a7d105d189f5e883f517ef9789a0fb1dfb8fd8d701c2dd8707a5831e913913070a033c970202bcfbabf4acf4f506df9c95c5859b03a4f2f1f7e107cfffa4ef02f7bacd01e8c713ed7903010a033c930202bcd197dfc68fbd08caf0a7f9c3ff0aaae4d89bc310e498deeb0e819bbd0cdbf11ac72f08033c8b0202bcbc8dd592dce109cd91def582e901cbd8ffa28318d4d7ef13fe8d10f3151103010a033c870202c6f1c7f4e9b3ad2fc49ca191cb1a878fb68538d9d4ab05d9a30cf5151103010a033c810202c6c5fde1e6f8c5029f92e5b5ee9304e38afde689028cabf4950191d5b503a69b0ad30108033bf90202c6b098d8a5db910398e0b8fee9c905a2c2ccecd701cfe8a19703b1a2d301daaf210708033bf50202c5c39fa8dfc88d07deeafac7e6a921b5ccf0cabf238efd94fd0ce69a9506cc9506fd1108033be10202c5a2c7dabddbff09b0a8e5decfe307a98bae84f904e591e0eb06a3abc70c80e30ab30b08033bdb0202cedada99adc8d1639cbdeaceb14ebbe79ed36babecdb118be922a5390b03010a033bd70202cdf5e0b3cd9db304fee48ca2a5ff0dabe9febedf07d48de8d501dbeb8f01dfcf02c30b08033bc50202cda79e8f90c2f108acf4ca868cd50ce687caceeb09ccdda1b10c82ede903e8dd1d0108033bb70202cd90e6cdecf29509aa84dad89ffb0aafd486b28f0eeaf8ede31980c7832fe68501bff32108033bb30202cccdc08a8280810c899ca3cde2c31bb9bdbed1ef0adda4bbf30ed2bafb0489c704a71303010a033ba70202ccc2a4a9b097d30cb99ee5be84ff28cbb0e29bd525e49d8ced16dd8d9b178bbd1f994d08033ba50202cca0d187badec90e85a1fbf6c7e514fbddb4be830184fadabd0b889f038f390108033b9f0202cbfefde5c5a5bf0fbea1d5ac9e9d1488b3c2eefd03a2afefcd10f0dd04b1151108033b990202cbe8c6a4a1d4e310bcc8bddbc5c910afeac5f5911485a4b1c306a9aca313fe8d01b1bf038f33010a033b950202cba59fe0b6e2cf1395998e85a4b127d9e88e92d336c483c6e313e6838b05d09f06cf0b08033b890202cb9a83ffe4faa113bf83ebe5d4e539fbdccdabbd01d8b4b49a850195b5e7990ffcdb069f0b08033b870202cae1f99ccbf0bb15fbce99b5d2f331e4f4a4a0a513d2f1ccb507b3e2e501bff301d11108033afd0202cad6ddbbfa888d16beb8fc94e1f52cacd1f6aee310dba9bdb302f0e8cd05d9a3570b03010a033afb0202cab58a9a84cf8318a0a3b699fded02deda8ba98102e6f9f3bf028adcbd1ff90b0108033af50202ca9ed2d8e0fea7198384fcf793bb1adbf7ecf7ef038cdea8893bfdc33dfb018d2103010a033af10202c9f1e3d699dcef1b87fbbef882a30b9af4cdb7f70bdb8ff8db04caeb9507e7f91ca3570b030a033ae90202e5ea93979bdfd530f684cfe68737f19bd1df07b0c0fb13e4bf108906033ae30202e5c5cfb0d7e6eb01e2e989e6aacf09c3c0e8809d4497a7d117bd9322a5018d1508033add0202e588deb0bbf2e504a0cffc95e1d903aed9d6e4cb02aa979ae101cfc49d54e902eb0308033ad30202e4d883fd8bfcad0694f4faa1d88908a8a48aebdf0da38d989502a7fbeb049f890dd71503010a033acb0202e49b92fcf088a708bbb7b8c6aaa919bd9bfee4e109dc91b1ed05e18ce704defb1ff901e707030a033ac10202e48efcb0848ad90988e2da9184970ac285bcf39103fcd3dfb30adab3db0583b502c30b03010a033abf0202edbc9ff8809cb37beef4e5d6dd51a9cf95a32bd1fefb07a5833ab9018d150b030a033ab90202eda39ea5e1868701f7c398e7d1c702a6848098b54584df8d01f1d1e34cdf038f1108033ab50202ecb2d6f3d4e1c106a6d9d780d1c907859099c1c904aadfa6ed0588ce8305e6e907bd1508033aa30202eca6968ac596ab06e0a4aaf394c30bf887a0aad51ba6abdca30bacddcb0489c7038f150b030a033aa10202ec80d3cf96b4e90896fedee387c111a5c1f5bc9b10caacdcc95f8afbed1885b312dd150b030a033a9b0202f6c193b7a2c2c501a9e582a7ef8101c1cd869cf70193e6f3a923e0a12def390b08033a890202f5d9fbb3b796f505a2afdce980f901ac86e981b3029ef4f6b902a0d1d3018e87038f57080339f90202f5b3a2b1fef6c706daf9f3bbdaf905ddf0a5eed11ac589af8f08bd9bb302b1ab04851307010a0339f30202f4bf97add695bd0aecdbb384ffb12bd09f87d88303e3a4efe501bc8c8f02bead1503080339e10202f3a4b3a7f5948510ff978fa8ef950dabe9febedf3da8fbace54584df8d01cfc49d49971307010a0339c90202f2b0a8a3ccb2fb15b1eeefe2c89912b1f49285891cd28ba9a538b4b7fb08d98d07db21080339b70202f2a3b5a38efdc115f2f6da8987db10b9c6fee1b9148daea7b12488c9bb13fe8d30eb39080339b5020389e2adc3c09d8b01d5cecfdad7f31bd9f9ffc92683a6810e8bff02eb1d03080339a5020389d4cdf99affad0292acc7fd90a103ad9edfb9c30495b6aec501cfc49d01b0e3018d1307010a0339a30203898ff085e0ead704c2ee9eeab4cb12a8a6c1c0a70895f8d2af08af89950582f905d1030803399902038f89dca4d39b8d0187a0e3fbd9e30187b2ffcccd0182f5fcf10186a4cf01e8c711fb150b030a03398d02038efbdf9185c78b01c5e0c9cbc0c902d9c496cff104b4a4ad09a6910b0603398b02038eb5edaf81a3810488d1e9c2acad3ce5f9a8e11781caaf2198dd1ca3210b0803398102039585c2dab0afd918aafda9d2b518c7e8b5e92fc9bbd93ed6d70185a506cf03080338f3020398b7b0feb9b38302d0978fa99ffb06dca19bedb50af6f2f0d50188e59901bff3018d11080338d50203988c91a2bea5b9048de1c5aedecd0af4a2dae5c103c689a09b01b3f8c91ff901e72107030a0338cf02039caaa1f0acb38d5e8a8cdff49d64baf8b0ef01df85e8b702a7fbeb03ea87069f210b010a0338cb02039bfec5cf91b4e3029fedfa869fbf0198a3bb8d8101d7bdacdb2fa0d74ac57701080338c502039bc49ff8988cab049e92af86acad05cdf0a8f4971ca1e4aba719eeadf707e2b122a55707010a0338bd02039afbb0ebc0b9e506dde596b4d6e709d9cdd3a4ab0fe0ade59315cfd6ef16e095108907080338b302039acfd4caa5bbbb0893c0c5b5ebf51699f191be9b0beadb968f059dcce961af04852107030a0338ad02039ac18b94c791ad08ddfdc1e6a3e30cc2b8f7ecad03bbb4d9fb09d4cfd50ffcdb2aaf3303010a0338ab02039aa3f8a98abd9109e0e8a2a69bdd0b91eefaee9503dda395b704a09b9101838b4d03080338a7020399bdf6b0f696af0da8eaa7a3f783089b83b0fcef04f986c8d10187d4ad02b1ab018d0308033899020399929a8fdb98850ed89de78acdbf1afecbcaefad05b8e58daf05cbf89d03caab01e70b03010a033893020398c9ab8383c5bf11b0decdcaf69f0691c28dcfa503e0b9a78d0ab29317ab571508033889020397c6969fb2cac115aabaff96b2b95093e7c6e7cd02e1e4d6a6f109fa8689cd0fbbaea314c4d95ab3791503010c0337f70203978bf0c8b9a28917f995d78af2f90797b9af9fed02aa979ae113fe8d26b16701080337ef0203ae9ca9cdc3b59f05938aaff2e9b704c3cde4c59301fdd1caad02fbdbf704d0db08ed0185080337d90203b3bf98ecdc8ced26e18cecfc8913b1c6b1ed04b4a4ad01c5c904852107080337d70203b390a280e1b4cb01ebded683c6fb47e7feb8a71bc887ed2394cf22a5038f210b010a0337d10203b2b2b4a8ec848704f38bf5b984f103fea389adcb6fb0cefd0384e305d11d01080337c50203b283bdbcf1abe506b7a0c8d3c8dd059b92cc95d701c0f8b6fb02dab2a107e2b106fd33080337bf0203bafaf687cc96bd029ee7839ff6cf0aeca4b8c910ddffcd2394cf37a70b03080337a70203bdf6edecfec4cd019aefda9f9ea302ed9e99a6f3158ed9cf06f9db08ed0185030803379d0203c180d6c2d5f38540adfbbeb9a93ce5f9a8e12c8f8acb4381951ff92101080337910203c08ed4ada8cf9f049098efc3eb9301dd8febad9301dc9a97e301d9d1b50dd77911080337830203bfee8acbe4e9cb0592f5e9aaadad03f2c0a3f0d15ab6c297028fc88b03d285048521080336ff0203bf8cada799b8cf07f8cc9ee595ab2cda9997d6a916afc5a3cb19b3acf10185a507db330b010a0336f30203becb99e491eda70aa6bb84f78cdb08d188ac99c513c38edd8102acf8c501a89701e73907030a0336eb0203be9aab91ec94e90bf2f8afc1b0b703d0c1ee919f5dfcabb962f0a36b83038f2103010a0336e50203bdb8cdeda0e3ed0f80de9bf0a8f504bc89cef28f03a2a4a28b0389a2eb01b58301d11507030a0336d90203bd98848bdcfe991089a78cc48de367d0d185a516ad82b520b4fd36d503ed1d080336d50203bce795b9b7a5db11c095b999dcb31199d0a8beff09dc91b1ed0bacddcb11d9f525e913080336cf0203bca681f6afdab313c4ed80d6958116a9b7c5fbcf0586b8869104a784cd6b83770b080336c70203bbf593a48a81f514e585ebbce28f3bf5fa93b0ef01c9968df7ff4497a7d134d88b0196bd0bc715030a0336c10203d299a2e49cab8314ebd89bf1af05d0a581f502d3faa50cf79f6b837907080336bb0203d1f783f9ecd89f0198d1d58d9a8902e5d2ada4a535bba0fb0cf79f54e9670b03010a0336b70203d1c3d5daa59c8902e4b7b3fc9eb369acf7bef745b3c29d01ab8feb0283f501e733080336b10203d1b2c6a58db2d703a6be9da884f30283e291ffcd02c0e7e5a922c2c536af330b03010a0336af0203d4d8fa87c6bef901f3d7c8b7abed0995eed6f88b0690d1bf9108e5868901c2a7018d13080336a50203d4c7d7f6ee8bef02be81a0848cd102a7ccaefb9157d0b0f172a7d101c2a7018d3303010a0336a30203d2c4d7fcc08dd90a93a6c9e7d6952095fbe9a39f15c0c4fd8d10bacbe304defb01e733080336850203d290f1cab6f4bb0bf68488be8ed907eb968eb3f504d591faad09a69126b11d01080335ff0203d1eeada9868ea70d80c7bbc9ddf7049692fda48f028cabf49501d684fb76cd06e301080335fb0203d1a9a4e6a4c1ff0f91b8ffd4fbdb7dd7cbe6d956ded48d0e9bb304a70301080335f30203d09f93e0e1a9af13a184f1be9c850ccb85d7a4af16cbdccd910e9fad9303d28504e111080335e30203cfb7c6fccef6f316bd9b9c8dabb50587e5ffb6d9078888b3f701a59cf72af32103080335d70203cfa6a4ebf6c3e91780a5d5cfaca305b9a2b0a7ad0187b6b4a334d88b75913901080335d50203cef2beb9edaacb18aeb997a0d9e921b5ccf0cabf12e397a08315cfd6ef069a9d069f15080335cf0203cebed887e491ad19d4f7b7f2aecd44deaa99d88d4dc4bae8c313acac851dd9bf2cb7670b030a0335c90203cdb4c782a0f8dd1eb0f6d380b1f904dbc2a9e7fd469cb59f01cfc49d02c18908ed15080335b90203ccefbebfbfacb51fe9bd82c7c9e959caec9ab7c722a3c39c811cb6d4ab49972101080335b10203ccccfa9e8ec6a121ab8de099cde91ec0c0d8c19947a9dbefcf4c9a86d355ba9b6a8f33080335ad0203ccbbd88db6939721f1c6e1b3d1e11bf8b9afa2b50cefabf0bd01dbeb8f04d0db7901080335ab0203cc9993ec85ad8322f6f3eec491831daf8da0ffc314eea0c9910abae5a710bef111fb39080335a70203caecbec591ae9f27acde87b4e8ad0188c7faf2a9cf01ac86e981b377a49199068bdf08ed018d1d010a0335930203f3acb9dcdec18d01ee9baba081f1039f87b09bd928afa7a72886b730eb018515080335890203f399d0fda0adc302b3c0dbf4ebad02f3a183a99d039edb90cf02e7aeb50480a1018d1d07030a0335870203f2bbc59fe9cbd104fae2b9a6b88714b496d789fd0f86b5d29117f381d909f39503ed01080334fd0203f2a8dcc0abb88705d48a84958ce5189e86d0d10f97a1e113e4bf018d0301080334fb0203f9bfd49cddceb901caeaccaa838703ddb58cd8ab718d9be713fe8d76cd04f32f080334eb0203f9acc2ffb3f6e30293b288dfec8b3af1fff9ab78c4f2d534d88b01dbc501bb01080334e90203f7c6f49fbfdadb08c7abc2838bb10bf887a0aad506b2e5bff103ecb0f735f14d03080334d10203f7a0d1e4ecabaf09da98ece4e99b03d4aab8ece506e9a1868501b9d7ff01dfcf01d10b03010a0334cd0203f69ad997c8c5d50d98a39eb1ddcd2a9bd0d8a09137c6e8c3bb52fc9e971aefb90ab32103010a0334bf0203f5bb8384f88fa71089a78cc48de31487b6c48a8101caaad8a35fd48f029fa301e72107030a0334b50203f581cfacfb88a511a3aeeff2cba948dfa8cfdab9018f8a9fe8c101ee94d38d24a4a930eb02eb21010a0334af0203f4eebe8fd1b0cf11fbabd9a6bcc936b0b5c1fd8d67f0c9fcf312e19c8309f3950fe70b080334ad0203f48ee7fd80faa113f7fbba9dd1cd0192e28defb295029ee2a2a8836c8efdfd6aabc70c8f2103010a0334a30203f3fbd6dfd7a2cb15c1c6968be3b910bac2d381f121bea890a501a2f2ef0192c102c91303010a0334a10203f39c80cd86ec9d1880f2bba4a2dd2be2eff6c78d05f29399bb07e2b122a501e707080334970203f2e2ccf589e59b19e8ccbcb39d9713fcd3b190a5018f8fb1e301c8e5bd18eb2107080334910203f1efe5c58fd7971ce6ddd6c1b7e9359d85abe4b52dcab1cdf92ad299499733010803348502048f9dd9c5aaffdb20b3cac5bcf914bbe3928f03dcf99d01cdff0bb707010803348302048ee0f29ec0a8a501edeeb9e58ad705f99482cb8f038cdea88901b5b3db13ed570b03010a0333fd02048dbedee1cebf9506a6d8c8afc0ef4392f0dda55acaf3a346bb9d04f33313080333ed02048c88a8ed8eb8f30b939ee9e7e5fd0ddfaec5a9a90691c8a99b0298ad8154e904f31d080333db02048b8eda9fb98a870ebfb8d9cdcfd70889c58eb4f107a2d7faa70ebb9fd707e2b106fd3307010a0333cf02048abdd0c18095bf10dd8993a1db9f049981f2b6e527fc819501e8c711fb3913080333c7020489879accc08f9d15d69cb2958a8d04ea8ef8a7bd03f184bdf95ce4d326b1018d01080333b5020488ded5dda3d4f916a6bde0f2aacb40f7fafc8ca34180beeaf50ce9b8a924a4a901bff32107010a0333b1020488a1eeb6b8fdc318b185caffabcb0a919be78ec902d2c7fa870282a0d10dd7390b03010a0333ab0204888dcbfeeae0b118cafba2adcbad36a687a0d89b2ea780fdb506878bbf0196bd01bb15080333a9020487d0e4d88088fb1a9297e8eea28f41e58bfb878f73cfbab2d901e1cc9be702dba6894ac557080333a3020486ebb8c1f8f7a11d8d9ab8d79fd927e0bfb2fad306b8b18ddf5198d3018e8701d10308033399020486d7968aaada8f1d8c88f4f8ded76deff38ce38301beda80ab9b0aa9d49704defb11d51307010a033397020486aed19b8e9feb1ebefd9fdb98bb48ddaeb1efd149b2f08fbd0282a0d102b78105d107080333930204a6f7d9e0cdf2d30281cdb0f0e991018082b7b58b0bacddcb0a88bb04e11301080333810204a6a1a5c4bfa5bb0483cdcee881eb1deea488e7ed14e7e6fae10ef1fbb506828b05d115080332f90204adf3cd91bbb58302bef7e3e3aee559f1af8a851eb3d5c53cefdb5ab36707080332db0204ad85cb85ebe5c905a7cfecd4b4c5669496a5a1718d9be71687d3018d1301080332d10204b3aac4a38d83fd4bcdd8cce3c53ee7e4e997238ff1c10d84e92def390b03010a0332c90204b2fdfce7a1cba901db84a2c6c2e101f3fcedbfe903c689a09b01ada2bf6b8302bf03080332c50204b1b5bb99fe8caf06c3d38bfdb38b24f1d299f8e12a9dc4ddb939c5cd8309f3950dd701d107030a0332b30204b19f97bc88b08507a4fcfdbaa5990ca5f0ddfdcb0481c2a49f0788f68b16b7e904b11d080332b10204b8ddaffe8381b9049ad9f68bc7a10e839298fb04a784cd08af8503ed13070803329b0204b899b4ffe690d705f2fd80f18ee502a0eff7aaf3349ea98901dbee8510fda307bd15080332950204b689c986f2cdcf0cc7aef8bc8ea717c7ebbfa4bf67aef3e362d3f9529f1101080331fd0204b5aefab3f6e1f70eee81a5ddbcdd1483fefcb0b90fe891bc9720d0f39d2fa0d70c8f3911010a0331f50204b4bdd88c9bfba911ecc4f6eebfbd01d3f1a8989b01d7bdacdb089c9da510d9ad0ad34d080331eb0204b3f9dd8dff8ac713bf83ebe5d4e509cbf0bae9cb0193e6f3a9019efddf0192c101e72107030a0331e50204b3b5e28fe299e51591e8d6a883b51192c29fc8d50c80ac9ee901da81af14f75701080331df0204b2f1e791c5a98316eecb9fb4e9f30ef18792a18b019cd8f0d15192a903a69b0ad36707030a0331d90204b2db93bce6ae8d17b480efc2f2fd11c0d2f7f6a163b6cfb7ad039c9ac705b9d508ed018d15030a0331d70204b29798bec9bdab199aa9aed8b98506b0ec8aecd30189fbcb9772a7d101a3ad670b080331d10204b1a5f696eed6dd1bf1dda6bee7dd1add8e84dd9b25e49d8ced2785ff8901a8970301080331c70204b0e1fb98d1e5fb1dc1e4e6acdcf9259ec1c8cff913b1c6b1ed0fbbaea3178bbd1e911507030a0331c10204cea39ecdddc4ed01edeeb9e58ad753eff895c518fdcdff09f39507db2101080331b90204cddbcea29bc4ef03cadd84c8bdf901eff8d6c487019a8dae9f0282a0d101dfcf05d11507030a0331b30204cd93fdf6d9c4f105a2ddccdfbef307fab2ade0a901f08caba75fd48f02e3e77701080331ad0204ccccadcb97c4f30785daa3df99ab0388e2c8998502bfe5a59d3af1c106fd2107080331a70204cbd4fd82d49aa109edb6edc292df0dc18586ccdd018bb6e0d903be89e907e2b122a501e715110a03319d0204cbbd8cf493c4f70ac3f1f29291ed018af582f89f0cc2abc707a7810dd70b010803319b0204caadec9d8fc4fb0e80cba6e0c58b48e1efa0c1188bef8b1a9ed910f315030803318f0204c9b6bbd4cc9aa91096e9dadaf3c35bfe8d87cfc33fc0d7aefd33af8fb50af68f0cf5210b010a0331850204dab3ee8cabddb5018bf8c4a8fbc337e0c7cfcb29fcc6df2fa0d701dbc55701080330ff0204da9ba2aaefe29f01d4e9c7f5b1fd02a3c68fdce90385d58d8f58b1cb570b01080330fd0204d9d1bf86bbf0dd03b6a4d3e88b870188a681b2a901e8a1d9e501dbeb8f08d98d30f73907010a0330f70204d987dbe287ff9b0592a0a3dbf2cb05ace9b090ed2683a6811e99b107db6703080330f10204d88ce0fadc97ad08879b86f2f6bb068ba6b5fee704da9ae5dd05cbf89d049f8914f701d10b010a0330e70204e19dbce09be9f102bed88ddcf8a501a88ae5ffdf018fb38ca37ae6bf30eb01d11507030a0330d50204e3dba39392c0a301cac5a393efc124bfc0f8c52282f9cb04defb17ab390b03010a0330cd0204e3a8f6fcb5aee702e193e283b09f29ebbda3e3158ed9cf1badef14f701e72113010a0330c90204e2ddb4daa9d4cd04c1d5b0f5bec101e4f5ecc6ab0187b6b4a301e6eee371bb390b080330c30204e1f8dcacefb1d506e7d084cadea1098fc790aa89039f9fb6c7019efddf038cdb04b13903010a0330bb0204e1c6b09692a09907ffa4ec95b1cb0891caaad3eb13e6cebd0492a901e7151103010a0330b70204e1ad9a8ae3d7bb08c5e08aa2a8850cfcc9f48a9503e3a199db01faa1e707db060330b50204deff9182b4eed30fd2eda9e6b9e507e9bbc395dd08d8f09904d0db01e711010803309d0204de81a2c9cc82fd12aecadfa98bdd24af968484d92debd5fff737dedaa148df8508ed018d13010a0330930204dcea9e85b4cec9168dfc9bbfe1ad09a18dcab78905ffd1f8fd0adab3db1ec9ed12dd390b010a0330870204f48598dfca80f5449ef3d3a0f55894c3f3a95fd1d29337a0b301e8c711d52108032fff0204f382aaa2e4ea8703bcf8d2d5e7ff05cdf0a8f49702d2d290d901eed2df02adc7391d08032ff50204f2e89496d0cbf10481f299e185a90ceaf292849315f5c3d7b905f582c502e3e708ed1507030a032ff30204f1e5a5d9ebb58306f5c39496809116fe98eafed70389c2eda30ab2931e91390b03010a032fe90204f0fccda99abcab09b5eddcfbf2b307fab2ade0a903e5a5f4b901b0d4c301a897038f0108032fe10204fbfa82ea84c68b6aebbb91caed02bd8ee1e48304bec5f2a902f0e8cd4cdf570b08032fd50204faf4ccc693d2d503e1cdd780a9e10bf887a0aad543a695e10f98c11ca301bb0308032fcb0204fad9f4f296d59704b9feed888bab31f483f28777a9b59176958b1ac70b0308032fc90204f9d4becea5e1e107aebd8cafc1970c8de290aea3019485b103a69b1089151108032fbf0204f984b7d2aee9a708f4e1d488d4892be2eff6c78d4896f1818f3b9fa6f94890991ca3018d0b010a032fb90204f8b4b0d6b7f0ed0afdf781fda0d709d4a5e9d2f10495b6aec53af1c122a5330b08032fb30204f6f9cb8acd82bb0f93ccd0b0a4f10deff7c0fdc902f6a0b9b9059c87dd0196bd08ed1d08032fa50204f6a9c48ed68a8110f5d1d3e6d6e91299b6be969f16cbdccd9113f1c5af3bfdc34ac5018508032f9f0204f5f494e6dc8f851280e8b3b1c1d520eec3d5bdc501e1cc9be70186a4cf0185a506fd3303010a032f9b0204f5a48deae596cb1485c9dbeaa9c702cddbaaafc903c7f9bcd901cc8d936b83038f4d0b010a032f950204f4b9af9af1a0d316afcdf3a4e0ed0bf887a0aad502e2c0f4eb02a7fbeb038cdb10891308032f8d0204f2c99aa78cb7a51be1c3c498c6ab0dba9aa892b711c896b8b32cd5f29f018596e94cdf02c903010a032efb0204f293eaff92bca91bfd87c388a3ff018ab9bec0908501a3c69eeecf01fa8091a901f5d9cd5ab304f31d110a032ef702058eb9dbe9cbb8d504d28ea2ab99e906a0b4c7e5cb0cd9ebf4c30db7f39b03a69b0dd7018d15030a032ee302058de5e282afa5eb06bfd6ceccc6f703989a9ca3f901e6f6889b5fd48f01b0e304851508032edd02058addfef681a3a70ef3c78694909d15a19ba6deed2ee1ab9928c6db5ab3110108032ec10205899a8dafeaa285138ce7bbd0b2fb1eb3d3b5abdb48e1efa0c15fd1d29301c5c904852108032eb3020587f299e1b1fcb116f794fe8a81f109b7e299c0ed0292e5d9f50288bbb10280d901e71d13010a032ea7020587ba9df1f4c59517cbf0b3ade98f5093e7c6e7cd6ddcc4a2e3349dd09b2badf729851308032ea30205fb0000748400
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
  have blk30 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,2,true⟩],163,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 431 0x2b90221dad2bf90cba501a5d595bd8ed12cdd9dc5e33ea9c7c112959b1bb51503080302b7020d82e0dd9edd86cd71abe68b8ecdb301d6beeabb8fd71acc93a8cd04eeaeb709f39501cb0b03010a0302b30205000002ab0210a2b3a0c8d387a71eaefce98ea3bf22fba3d8f29d01ecd6bbdd298ec704b1330308030200000299020c82e283e7dbf2b90180f5a39d9cd8a744c7bbf0c8fd01e690a0d377d2df01e703010803029502030000028b020bbba1a7f1cdf7b37ca0b6d4eee7831eb5f8c2def55ff29eb50af68f07c90703080302870203000002870201000001f5020b88da889ad7edf309c983e9ddbb9d05f0aaa9aba302958aa6c110d9ad0d9701cb03080301f10203000001f10205a680fecec683e5039f9ecee2a9d502fdd79cb9c504f8fdcfa102a7c9f314f701bb01080301ef0203000001eb020683c3f6c3f3ecd106fae2a997a38b0abed6a681dd04aaf4b7fd04b8dc8f0192c10ab31503010a0301e90203000001e9020d8fc2b7b3f4d79703bac0aabce9b70390ede3cca944b8b4ad1885b31ab7390708030200000000000000000000000000000000000000000000000000000000000003ac00
      (by decide) ⟨81, rfl⟩ (by decide +kernel)
  have blk31 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,2,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk30 (.nil))
      400 478 0x4c5020598bfdab098ff9952a3f49e9cfd6dfbe7f09f27a0e8a301bdeb0b060304c1020e82e2c58df9e88d3897afa2e3b53e8bd0c88b45d0be9334fea92cb73901080304bb0210f48bd3ca95d2af07bebedecca0cf298defa8c9eb0ab888fbe50198b6bd02a5b1018d15080304b90219dbc9a8fcc1a0bd0aafec8a9da8e102c1f2ed89c7029ef688831de5b91f994d03080304b30209000003e7020dee91a0fdedb3e30df7e5a9e085f102c4c1b4b8a769fdfdbd118be90b9d1503080303df0203000003d10210dd91bd8ccfcf01b599cda92ce98d07db01d111060303cf0203efd6f5dcc1ee8715d8aec6acd8971bfeb5e7ed9924c9adaee520ec88a120dcbb2cb701cb0b010a0303cd020bb4baf5d58481ff39c2bbc8b5d28901aaaacf889ef354a586cdb352b7fce50c80e301e71d13010a0303c90207000002fb020edfc5b098d3b5cf039c81e19ce4b726e9babbb313e4bf18eb01951101080302f50203000002ef021380a894d2e393f701859ddcd08c84df028ba3cab89a830584a4b3b1c703ccf7c2836ea1cb0cfd019715030a0302000002d1020cbfb2e6a993fee30190cbcdfe93fac525a397a1a5ef23ba86ce911191bfad02b8f3038f0b03010a0302cb02030000000000000000000000000000000000000000000003db00
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
  have blk32 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,2,true⟩,⟨113,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1070 0xf97020386b488f9f795db0291b5d0a3d0e307baeaccd4910389fcdbfb02e09f33150108030f8d0203e8ad94f4b5cdcd01c3edb19bd3e301f585eaf2bd019689d9ad16858930eb2f0108030f8b020acbb8bfcdb6ccc50a819ddac4a6970ee4cb838fb112d4b487bb14b190ed18faf31afb0708030ef9020cdcf893d9b7ec9f1cafa7c3d391d5138aa193f4bd03a494d7ab02a7fbeb6ae904851503010a030ef3020f8febdee6c0bd8b0dbb96b0abead705c6d8a4d3cf7cec85b901bfa0e114f702a10b03010a030eed0213b6a397aa98cdd12ecbf2a9b1c4a120e88fcc96f132f8b391cd23add6c704defb50f15708030ee10217c4889090eeed8907beb5fafbe6df07c59abaf9a905e6bf99d36191d901a58b1d1108030ed7021899e582a8c3b6d11388a5ced793ab06e4e2868cad3788a18f13bad114f702eb1303010a030ed50218ddc0e5b3d1f1fd0190b1a5fcf19ecd01cd97e49bca9f61c6ddb6fb3ad787bd13e4bf22a501e71d110a030ed1021ab9ff93b8eeafbb16df928789f88b07dad3b7fef70185a6bdeb45c5ef22a501e70308030ecf021c86cbabeff492db0cd7eabec08aab0ed1d1bddcb910f4a1c0f72accbad7279cc713ed7903010a030ecb021eada3d09994faa509fbdfb6e9a1c704bae08c84ef02f79991b343dfef14f703ed0108030ec50221c6bce2bd9eeee902958eeecebedac104e1cbfef280e534a6d1b0e90af3ee9107e2b113ed0b03010a030eb70229c4c6f3edea8889268f94a5beb09d07a8d7b49bd968a8cedb41e6f535f1391d08030ea7022cefe984ebd2858d0c9ca6bc9cf34c9a86d373dcdb6ae92f06030e9f02319aaab19981b9b71d9dffb689e7a110cbab9b97d70deea9a1b5088bb0b501e69d07db7903010a030e930234dcbaf6978bf7a54188d9a2dfa28952f9a388b6c32d9cf0cfdd05c2ece748e52f0108030e89023987d88188ac8fad5bafcbd0a487e702f2f7b3f7c4d319fef5829f05aac7bf35f102c91308030dfd0238ffc2effbb1a5cb01c7d490d699d0b709d4ade6f4bd0593dd9ecd4ddfa71ff901e70b08030dfb0238ef98cde1bbd2870398a7e0daf1838f02abfee489fb9924debaf7e31ad4b4a101dfcf069f1508030df7023ea695f1daec80cd07c7a6fd8282c901ad98defde531c0a7e51a9ed91f99070108030df1024488e3fbbc83b5dd018fcae4c7a6b0eb0184e29b99b0855ff8ab9cd525a9e1ad2fc8e114f7018d11010a030ddf0245b88be9dec7cbaf0283e0dcadc0b59b01b993f2addbd33cb085eca516e48ba7089ec504f33315010a030dd90249ade5f9f6aec0953387a1b888fe812ae2cff9bc910ccce1e59102f4ddeb35f107db018d11010a030dd30249ec98858bd2e9b30297f7b6ee86df9b79f7d4d8c1954acefdc5ed39a6dbdd11c39d11d51308030dcd024ca7ffbaaabbeafb02e099c2b0c890870287cc9f82d4b901a58281b39f65889ce501abc4b701cbf77103010a0334000008ab00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
  have blk33 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,2,true⟩,⟨109,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 5624 0x26ff0219e8e98fed83fef510c7ad84d4c5e9068ba6b5fee707c2a0889911b4bb1c8d060326fb021bd1aa99d9efc0c71eb8aaf9a1e8910fddf98fdfd30fa3f1fffd0dd4eb8b04d0db1507080326ed021ca3bafde2e886db12d5aee5bce5d517d5a7d1efe70384ffac955aaee30495f702c913080326e9021ca280c1a580969537a5c89495e4951cdfe2ceb1b9059484e4d301deef9554e97911080326e7021dcabfb39ae3f4ff3dedf5e2b9c5cf019ba8b8f78fe72ba789a6ab7fdee3cf1085d714f702eb21010a0326dd021e85bcd0a69aee936da4a1eea180c538c48d85db8b03ebcb99a903d98dd502f99718eb3307010a0326d7021f9cf4bcceb9a4d95cee82859ed09106a29cbca0d4fd04eed0fde301e8d2a506f9db069f2103010a0326cf0220dab2f7a0f1ded70f99f1ef9fbded08a8d1a294c10acec399eb049aaeb9049f8912dd13080326c90220d780e38bf4f1db5980828defb69509fee290b4a10bac99d4fb03ed848f01f68d0ad35707010a0326c50220d5a7d981b6bb9d7df7e9a9928fd30694dab4aae501e19ac8dd01d9d1b52cb71503080326c30220cb919cc2bff4a902dbaa8eb3bfc0b90ba0d1cba3b90685c1e9ad029beefd01aded210b080326b70224999fe1ca99ad8d3da19fea8fbbbf0bd9c0eaac950685c1e9ad1889e773932101080326ad022493caf3cac392c701aa88b99dbd92c102c7d6d4feccbb0299eff8a5d901cfc49d03a69b0ad31303010a0326a70226d8f5adb892a4a55cb6e5bbca99b301aa939b8295ad02d99081ecd932eda5f728c6db07db3303010a0326990228f5f9b4c99689b113f5ffcab4dfbd0abc99caa9990888eccdc503accecb28834d030803268d0229a8abf280ef9ebb4ae9a7bcb5fc9734eeb7f781a12ce0c1a89117a7a7cf05f8b9038f570b010a032687022abbdffd818ae6a767bdbaa3ffe3a332d5bdc1cead3795ef83f71fbdfbd355df9d0cf577080325fd022de5fbbcd7fdc0b901cdccb8bd9d9bb31aec8ce4fe9710caacdcc92ea1fef34cfdb726b1790b030a0325df0231a8d0bffdcdb39d01cde1979ed4ab32f8cf84ef30bf8fef4ddfa706cf1501080325d10231e98a9bbfa5f5ed07c3c4f5d4beef06c3ace7879f03d4c985bd05cab701e71301080325cd0232edc9ea88d7b3d15690b3ecf0edbb1ad6e1c697892bb0eea7a915ead0817f8d01bb0b080325c10232edc9ea88d7b3d1798682eade86fb3fad80cab88d6fbebbac9d27a0e8a32cb701e73303010a0325bf0232edc9ea88d7b3d101e0bbf6b5a1f4c502d7bdafc7e28903a58094abbf039edb90cf0186a4cf01dbc53907010a0325b90232edc9ea88d7b3d102a9c6f6e6e8ec8705b098d3d99d07fc87b2e9018488c10192c10bc713080325b50232edc9ea88d7b3d102ccb5fbd1e1b4b33189f1bd9df112d3afc19921d2afc91cbe8922a5018d03010a0325b30232edc9ea88d7b3d10390e186b8eff3ed02bbdfcfd0fa8f05a7e0d0f903e8dd07db4d03080325af0235e482d0e1dabaf503bdd4a8e3f0b2cf05cfc8cee1bae90283e291ffcd018fa89781028481cf02e3e703ed080325970239b2aa9cdcfd95cd0180b8f2fca39cfb01b0a7e684d5ed35a1d1a28116ad82b51a908b01e71d13010a03258f023ca3faeb8ce9c3954cf69593d39cd11499b9cbdcb908b7d898bd708ee5018e87770b080324fd023c9db8939cdbcbb10199f4ac87a7d8ed0e9ddaa995f91885ccd9d106c081fb6785018515080324f9023c93d48fb4c6d7db028cb1f6ba9b92ff0184e5a0b0e1cd44e597808701c7e9fb9f0282a0d126b1390b030a0324f3023c90b2e3bcbfdbe902b1a3ec81cbc9d902cebbf6a8be8d018f8496ccc141bdc5ff029895069f2f080324f10240d394a3b58db5c12dca92a0c180ad38f4c4de85a125f4b4cc9f06b2a1d50b889f14f701e71d110a0324df0242b5c8f9ed979dd31ee7ccbec3b39107feb79f8e990495b6aec504a09b9106be9b038f4d0b010a0324d30243e886f68ffaa2fb3eda91e1bc87f577f3b3b3e2f544e597808701d995ebcf7893a51d01080324c70244bb8dece98af3a554a7cafebda7d101f3c2ddb099f30182bcd980e5019689d9ad1085d709af11080324c10244a8adc1cad9f3b30298f5d3a6a2de8b0cdc84b3cacd1cc6b3ddf107b3f08917bd9312dd5711010a0324b702449d8da7d289a6d5038ca1d8d7cdb0b301d0d5fc83bdf972e8e2d1d7689ddff330f8cb0c8f4d080324b10247bab98582b3f7bf5891cb9bccd98b0286ab85b5dcbd0adee0fdf928beaac511f7a5108913080324ab0247b6c1ccfab69cc50180f2a6cde2938937f582d9e3af0793dda7d30882f39b09aec9069f0b03010a0324a90249869e81b2f7bef71afab2a1dd8d8523b0c389c2cb47fcfa9ebd05db958f049f8911fb5707010a0324a30248fe96f6dd93ba83688f858ae1efb301cbf8edc0afab0ab888fbe504cfe0c511b4bb14f76d03010a03249f0248fa93b1b2a1b7c9018eebf9f3aced890289f8cfbae3f503c3969fa0ff01c0f8b6fb01efdbf303b8a110971d010a03249d024aac9bbbf382cde501f6b1f8b8d191f30295e4bfedbdc91bbcb8b4b905ba9cab41c902eb1d13010a03248d024a8792dfc4d2dde304cfe3e6ddf0d6930ad8c4b0e9a48505db9b9ccbc503d59ef5c904cfe0c510d9ad12dd4d010a0323fb0249fae5968ac2e38d05cdabded3ae80e90392aaa1efecd70284f4bbf1c50287faacbf0dd7d530eb2107010a0323f5025097afaced96ff871dbc9384bca5a30aa1d3b9ae9d69fdfdbd76958b22a5018515080323ef025085be93fecac0bf01bbace2d5f9d1f17689988dcfe708addbcfa1059ebfeb05a8b304f36d07010a0323e7024fe1dbe2a1b1c3af03f7e4af9ab1f3a301f584899f9e8f02bbb791f6af0382aee0cb2e95930c8f21080323d7024fd4a6efceb894b904d7e495cff49fa918dae4a19ca4a722a5989aa6b301d8a4c0b302c198cb04defb26b101cb010a0323d1024fb9bd8aa8c5b6cd06dcf18fcbd89bdf01f8e4afcede85028aa3fffee551bad0e35bacad03d28502a10b030a0323c50256a8c5ba8c87f0a512f1b4b5eb819d0d81c889fdb902c5ccb3d706a3abc70d85cd30eb01d113010a0323c30258c6dfd498de899b019999ed9ba5e4bd0289d28381cbb302d09f8dffa14ecbe9950ba1f907c903080323ab0258bcdcc9b2a9c2d701e9d0adf5a5afaf0289b3fa81aacf058ad1d9ceed01a7fcb3cb01aca4f511fb3907010a0323a70258b7db83ff8f9fb50293d3ae8ce0a09127c1b4f3f6a52d86daebb310f9e1fd0e8bff4cdf21080323a50258add7f998dad8f102dbf2dfe7b4a8dd08bfd188a4ffcb01c9b3a3c5ef14c48ae512eef726b13903010a0323a102589ed3a8ff8bef8b03d7edff9bf9e5890597cfdbfcfddb03ad93edab810aeaf2e8e30e9efef1098fa504f307030a03239b025de0859fe08c9baf12909085c5f8c102e193cd93a301ade799973091854cdf02c9130803238d025f8ec8abf1cb998f13b1a09effa4bf24d0aec6afd10593e1aef7098fa511fb06032383025f89918f9db5fd853c86bfec80fce321ae80a2c1f50e81f2c3a703a0979903a69b06cf0b080323810261d4998af5e989fd2de4d0bab181b12ccf83db8ec915ebdaf7cf0ab2d3c9018e87038f2107010a0322ef0262cbf589a8b197db1fe19af5f0e2c124d0aec6afd1088d99e7a703d98dd504defb09af3915010a0322e90262baf6bfa9aec889019ab1d2f1fdd7a522f6dcb5de993089a8edbf10aed58102d79301d10b080322e30262afcce3aa8292fd01e5f3f3a4fba7a706becd8efbe9e501e792bddaa90198e8c29704defb04b139080322df02629ece99aaffc3ab02d6cdfeec9fc68b10a6d79bd5eda10ebbd485b3e51dab9fa6a10adcaeef0ab0ed04f315010a0322d90266b9cdc4dcfbb3f9018890a79fc3a38b64ed87e5bb9d24bfc0f8c5148fd6a31f92c775911d080322c70267d6808383eecc9f0fd5b18f8ef8b108ab97c5978907e9ba9da30bddb714f7038f21080322c50268d7f6abaf8882cf5f84bc9cbcf0cb0282f982baa5917fa8a7d4ed0596b3d103e8dd06fd330b010a0322b9026af4decc819aa69b178cb0f9dbbcad34d39b8dafd108c6fce1cd05f8fa9544d55703080322ad026be9e7f083f99cc10be89ab8d9aec71fcde8c1b4833ce5f9a8e10bc592e502f9ad10972107010a0322a7026c8ee4b1e9d1dabd02a1c9d3b8d18bfd02b28383f28ac501bfef9085c5029cbdf99d0784ef038f1307010a032295026bef91da98d1ebe303e1a3fba990d9e712a8e4e6feeecd09998b958cb506a5dabbcf03d98dd50489c7018507030a03228b026bdc93a5ceb8a9ad04eee0f490cb89a301c0eceba7fcd7038f8299d4f944a3e78d2198dd1ff901cb0b010a032285026bc2eadfc0ebd0e50689c0c4d8bbb5fb0cef83d9d6a2e30991b88780f702d3f09c8701e4e68b018e8701d115110a0321fd0271dc8bc8f49499fb01aca7cfc0ebf8f775f8f2d48af539d1c2e7cf32eda5f71a9ed90ebd3913070a0321f30271d5b0e1df81c2c901cea4f0ebadbff708ecd6d2f1b6f7028aa3fffee501a6eb87d50794810ad3210b010a0321f10271b3eaddf5a48dcf03a6bd80f9a5fed902a197a3c7b1fb01ce80f880db4db5c506e31503080321e70276d581cce9cbf8bd0295eeb19af485f101eb80a5f1be8901f3deb499970db4f8d908edb714f74d080321c90276d581cce9cbf8bd03a2e28cdf83c9ff01e2a884e2ffa70295a9ed8abb018e958cc93ed68135f1038f151103010c0321c10276d581cce9cbf8bd048be194a6f9e5a102b2f79da0c1ab02fbe1dfbcc929d6d7ef32f7e94cdf018515030a0321bb0276d581cce9cbf8bd05bbf8829aa4fdcd02a4a5e6e793a16dbec2e9cf01bbebdaef0dbadb0cf539080321b10276d581cce9cbf8bd05d88ec8fca1da8109a597be9a948b049bae8bbdcb04ced796fb1dd9bf06fd03080321af0276d581cce9cbf8bd06fdbcaa95a2caed13f48bd6c4b0a70dd2d2ccb4f1079c90aab708b788f105d9a302eb21010a0321a50276d581cce9cbf8bd07ace5e18cf7d1ef07e39ca79fd5a70ffbd4e99e8f15e9ecd50a88bb0ad31d13010a0321a30276d581cce9cbf8bd0899ffb5bda8ffd304a6f6afffe5c50385e882aafd03fc9985c3018abfb901f68d0ad34d0b03010c03219d0276d581cce9cbf8bd09c4d5fa86fbf9e109d890d19fb1a701ba9584b8e310ecc9d307e2b15ab307db018d0b03010c0321930276d581cce9cbf8bd09c48ca780ebd4eb2daec0af989ba90fc48ab5abe902fbeeaeb503dfd38d01daaf790b030a0321910276d581cce9cbf8bd0ae4e8efdb86f3d73cb6fa83fbedb73093c28db79940c296e88b02a5fff914f71507030a0321870201828dfb9be09585a10beac6b0abd6d3078ffadea19d01fdf4afbd01f782b102e3e76d0708032185020181e6cac3cdeb94df01e0faa9c2b5998502acc0f49e88c501d4f28edff53fcfd59134a38920fb5715070a0320fb020181dedab1fdafcb85028da7fcb397fdf5018afbe28ca2ad42bcd486ef2396a9bd079481069f0b03010a0320f9020181c789fd8bfcedf7038aabd3b2cb9c8b05a2fae5a7ae9d05db9b9ccbc502e3baa48d03d98dd50291993303010a0320f30201819fd9a4f9d2fdb504dffec9f391f3e307879595dad2ab05adc495e1d30782a4caa308ebcce926b1018507030a0320e9020188faf9bffde6b7cf31f7d7fedcf69b34e9ba95f6b328a9d48da340a892a961f302c70b03010a0320d102018af3d3b7e3a4cae375fb9f89a998df48dab5bcfdbd2e869b99e513bdc2e10794810a9d0b080320bf02018aeb8d8593bbc3a901a285fa9b82f0a31faaf6fa80dd1ebe8ab8d113ff89971cbe892cb779080320bd02018cb8cfd9d7cad0e11b8cfe92a2f8f70bb78888e2910cf5999db308b788f118eb01e7150b030a0320b902018ea990f3d8e39a8d20a4bfcff986e36eb89ce5ed8f12cb91c4b1029fb0f911d50701080320ab02018e8edcd6da84eea301a490c082cf85c1018782f5f3998320d2bdfec721c5a8e504e5bf0c8f39080320a502018dfd8f98daf0d18701fbfccce5f8a19d019de791e2f9e940dbc8f49b109585a50dbadb109701850b030a0320a102018df4a8b9dba6c2b902a6c99ea9f6fce902d1fbb0e081d901a398b1b7c12bf7b0f104e4cd2883018d21030a03209f02018dadf2c1ded5cdc90585efa88bddb0b503b78da8b5fad102ca9de2f4bb01a7fcb3cb0182d2e971a12f0803208f02018cf98a87e198f5f50789b9e893c1bbcf07f7b081b9f6b7019bafa0e8b51bcd8eb901e69d02a10b03010a032083020194aad3bdc6f5dc8549b6d2b7eca58f02e78289b2f77386daad6dcbe535f107db5707030a031ffd020194a1aff980d2d9b374e7e4a7d58fd1018f9198ede3f372e8e2d1d706d3ccf7089edb13ed1503010a031ffb020193e9dadddb80c9c702fef5a4add7fbc101f7d1e8acc8b30186848e8ab722c49bbf3494c978893911010a031fef020193cdf0908897c1d103edb2b58fdf8fd118e693ccf0b09710bad2ad8f930392f0d1b101deef9504defb1ff901d10b0a031fe9020198a6b49ceaaf9bbd01c5a1a29fa5c7b1029a97c6f7a9c70bd9e2e5bf59f1b31c8d0b0308031fd9020199fad1c4efedc8f35cce8086f5838520d295eba1c307c7dba4d70abae5a70192c1069f3903010a031fd302019adacea8fecfc1db1fcad1dcd78bf941f8b0eee7d715808ee9c30eafff9904defb18eb390b010a031fd1020199ef81ff84e9c9a9048be194a6f9e5a1039d95a29ee9cf01e785ae89f35989f1b7019b83f535f107db21010a031fbb020199d1d5f3ccaaeea70595c4d3acebf4eb37fbb2cc81bd0ab0c0d2970583989b0b889f0ebd3921030a031fb5020199c7f1efe495fad105bcf6fb89e8b1bd05fff98ab1cbc104cff7c7f48102aa979ae10395bdcf019f9f07db018d0b03010c031fb3020199aac5e4abd79fcf06bda2faa9ce85f10cd3dd93f5b4c101b6b1ebfaa335e2f2a11889e72cb7390b030a031fad0201998d99d8f398c4cd07ccf4c8bfe8dac703fec9a0c1c3dd01c3eefb8bab429a949b05f8b912dd6d03010a031fa7020198f9d1d1a2eedda1088cb1a8f7ecb8851ebef0a8c49cfb0296ec948fc14c9a86d378b9e714f702c913070a031fa3020198efedcdbad9e9cb08d1b9a3defcc3d506aeb8c98892a509bd8ccee8e704c3e58a9b059dcce90a98cf07c907030a031fa10201a1c997adadf9d4f701ce9d8cc9c589ad03c9aee2bd81f701fb98b89ad52cd8a59b64ffc9019f9f02eb15070a031f950201a0d78fd3c6bc87a505c59b82f0e396a901fbdc83feedbd39b7b9dccd3fcfd59147aca914f702e508031eff0201a7d3cfd8dbe99fc101a98fa287cc8d9101d3e298fccec32e89c78f8b03fbe8d102bead07db018d08031eeb0201a7bdeffd8a84fbb502858cfb8c91a2df01eac1da9fd3f101a48bc2f8ed05e4aad302adc702a11108031ee70201a6fcd0ea94d88f91048be194a6f9e5a10fd58af4dcb0c302c9a2d3aaf50495fbf4d11a9ed904b12108031edb0201a6f1e0fcabe5fd8b04c6a5dba3c590d3039cccf29992b9019afedeccaf64d6c28112bbc5038f1d07030a031ed90201a6d191b2f18fc6f905ce9abaa09a9e9505c3bd8ef49ac505ceb2b7e0b704868ddb8b04bfd9038f4d0b010a031ed30201a6bbb1d79faba2ed06a9eccacec3c9bb068890ee97f28d049b82fcbf8d01f08caba701bfc1897f8d018507030a031ecf0201a6b0c1e9b6b990e706a9b7d79bc8e69134c7a890a7d79d04cff7c7f48131a7b98101ab8feb04e107080301fc00002bf500
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
  have blk34 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨47,1,true⟩],173,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 420 0x2df02019792faeeb08ed522abb6b9acb3109dc3cfc90bb8d99503e0d301bb0703080302dd0204fae680b88fbfdf19c0fdb6dfc4e71eb7e2c7f6d30cee99d8e70497ccf306fbf304e10b080302db0205000002c90201000002c30208c1ccd0f9acaae7408c84e1beebf70682c5e091f6ab26fdc5e5a8c70bcff5b5a929ced7930eeae902eb0b030a0302bd0203000002a7020281f8e0e9b7ade902d3c085dff7e97af1a789bf03e49f990189fd038f2103080302a50203000002a3020100000299020a90bbb8cff7c3a915e7ee9f9880b918bae694c79101c1f5fbb13d97df3ee101e713080302950203000002950201000002810201000001f10206a5e5a981e5e3e507adc4bdacc79308a6dcb48ca504fefdf987019eb08701d2e702a11307010a0301ef0203000001ed020c90a2a9c9b4f3c723bbeb95ebaf8122c7f9f5c3994fb8a08df3059895a30180d901e921080302000001eb0204a3b29cd882c3f312e782d5ceab0e89ddd58d31e6bf8762d3f93c8904e101080301e9020300000000000000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)
  have blk35 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨47,1,true⟩],149,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk34 (.nil))
      400 420 0x4870209c8a395b3c1c7bb0cd7a0a2baf8952289acae94a131dceeefc11789efc50e8dbb5ab33315010a0303fd0210a9ddab839491c924fce7cecfbbf323caf198d49772a2a2d3f367bf9ec52597ed75917907010a0303f70205000003ef0204ac8aafb5e590a3198eb2edbb99a108fdabcbea830cfdfff4b104d4e98335f101bb0b03010a0303eb0209a38ac0e0eea1bb16ddabdcf584c106d1dbd5a1831cf3e8851dab9d04f31307080303e70205000003b902019c8e84a2aff68902d5d0d9d5c8bd0192948997f50181c193ed1d94950dbf019d01080303b70209cb97dc94d188c521a0c7a09adadf52eeb3c6e4a921e999f9bd1aa3e7e138b4e3628d02e515010a0303b1020cc7d39acabfb3d314c086afe5fce92fd4dbabe7bf0289888985018ed4a134ab1d01080303af02070000038f020389b699c2eecfed0383dadaeadc91019083eab495019c98acbf04c3ff02e50b010803038d0203000002f90206d8e6a3f7fd85cb18f8faff9b87ad7dc4a1a4b6e574bcafb29931e7b8fd45a2b74ac501e713010a0302f50203000000000000000000000000000000000000000003a100
      (by decide) ⟨74, rfl⟩ (by decide +kernel)
  have blk36 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨47,1,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk35 (.nil))
      400 719 0x7d90256ad8aa1fea6df05f7a3c3f68102a5e984a33b9bed01b58307db1503080307d70203ef95ced0b4d88502ddf2ebb5bba706ab97989fad03e5a5f4b901bfc18902edaf01d10b03010a0307d10206e2d3ddd6a3ece32ac5e386a9aabd2787ebfda6e514beacff9b75ecb90ad3330b03010a0307cb020999af8f99e0aed506bed1c8bec3f30299eff8a5d914a0b0c50ccbcb30eb038f1307010a0307c70210c99ddfd5e39faf16ecb3eccdc1ed0b8adbc9badf04d0dfeecf0398dbe302e3e7038f1303010a0307b90212b3eeb9c1cda1af01c5afcaeed781f102bb8ce28deddb02fba785acaf0382aee0cb048ca1e305e6e904b10b010a0307b30216f0da92b8fada8726a79da7ee8fe521b9e7bbdb8b12b6f099870edaae990beddf0cf501cb0b010a0307ad0219979da9fff8dbed12a6d8b8fdc8c30e95bdcbbde901f5ef9ac72198dd06cf0b03080307a9021da1c6b48cf6d1b72c9881ededa9c7518a9ba9e7bd0193d38287c701c0cddb8d22c4813aab0b03010a0307a10213000005e7020281f8e0e9b7ade943ec94f0f5df4de6cdc389259dfd9101f79f1089018d03080305e30206b2bfbab8b1f0930adaa9b3b5e2c91dedd5c797a7078fbdabaf0a93e7f908aeef3913080305dd020ad9fb98d19f97e71eb1d6acc98ffd05a5beb9eaa901eec5faa9018ed4cd0489c702e503080305d70210d3decfa297bcf11dddc9e6ec9ca719a3a3b1ccbf01c087d58f55ba9b018ead1301080305cf0209000005b10204adc3e5a4e7ee9b04a9b384daf88f13dd8cb89f04b6b08d02f99701e7151103010a0305ab0208c2e4c4edd0fecb5e86f9bbe1edfb018d8fe0cda19936ceaa9dd304c7ae9303f9f502e503080305a5020cb5bcf3c486b4ef0cbdbac78f95f106b8d5d482a503dda395b706f9db01e73903080305a102168be39a8df2e9ab16a4c093919b9b10bfdb9d89a101e5c6f9bd05e6e907db018b0b03010a030800000000000000000000000005cc00
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
  have blk37 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨47,1,true⟩,⟨127,1,false⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 544 0xa870201b6828ab89cacbb04d891f090d1bf02cc86cbd08f05cb97f4930380dd9307e2b14cdf02a115010a030a83020385c0bcafb09db95efc9b8fd0a92f81be95fb0ebdf8bb11a7c706cf060309ff0203c5e1ede4a8f4e525ffffde93e8ff1eeee081c7c94893d2c8891388c99b0ce88b78871d07030a0309fd020afdecbc8580a3a50281deafedcdb32df0dea9d907dacecf28c6db38c7018d1303010a0309eb020eaed4e783f2ddb34dcc80f788a0c5358eb0c6c5ff02abb8899b178bbd309b2107080309e10213d683e6acf18eff098ff8b8e8f7e50af3a8a5c6ed13bfe5aee520f7c4a34fcec704f3018d13070a0309d5021684ccd09ac6a6c10bee87dcd0a4ad08bfde8eb3c904e5f6a1ed1eb8a902fd0301080309cf0216808286d5adfae371ad8bfebfdfb704f2cebfabfaa102f79dfbb1bb78f1df8f0ccbcb14f702c913070a0309cd0217a289bafbb9a8a50281f8e0e9b7ade903c68389eef7c370f4ffdfa312beb1fd03a69b07db01cb0b010a0309c7021af5bbc2bca0c7cd62dfd0ffaacebb51a9bae79fc30189c1a89a970ad38bb17887018d2107030a0309c1021d8ffca0ddc0cec914b482ccb782af1cd6f49cfb1eb6a5f340989701e71511080309bd02219cefeab6c3ffed688081a8e297f30289b2a2c5d6e50fa5ca8df310bacbe30ce88b09b15703010a0309b10224c7eaa5e6c7e3f155fdcaf8bd8fa317979c98988518f1fff9fb05be99a109ccd301e733080309a9021b0000049d00
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
  have blk38 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],233,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 409 0x2df0256e1daf5b791d741dffbf5aecf1ea5cfbf970ab4c5c902919911b92101080302dd02048fcec594a8a3bd08fcaeedc7d5b31afdeebc83df01b584c1c140f4ad019eaf0cf5018d07010a0302db0205000002d1020ad181bc95d996bd099dab8dbff4e105c18ab0ecd101fadeafc1019faba544d501ef21080302cb0203000002cd0203ad9ec2e8cdf0d31490fdc488aad103e0abb1d1c3019bc4d5c340f4ad028cd701d107080302cb0203000002bd0204e080a3b88af4893d81add0f682e568d4e6a28edf5894c3f3a939c5cd8331bcd335f14d0b010a0302b90208f48cf3e199ba9941e3eafcd3d1df06ad9cd9caf501bcf2c7e101bc8c8f038e89038f15080302b70205000002b30201000002ab020c91ec8d83e1e1b93099acc9aa82e50b87b5fbabcf13fa9d879b2fadb2cf07a5832cb702a51d030a0302000002a50201000002a102010000029b02038f87e98cedf8890399a19fe4e583028e95e7e4ad02ddbe8ceb03be89e93b9d018d130803029902030000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨116, rfl⟩ (by decide +kernel)
  have blk39 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk38 (.nil))
      400 404 0x3d70202c5a791a5ac8dd50fdfd4b4e783d90f9a95abe5df04ecc1919501fac28f01e69d5715080303d3020790d4d2abeccab33cdd99aff5eb08afe4ef8d06ed91e93dbf01e70701080303cf020987d5ffdaceefe527adf4abecf98f0b98b8cfd9eb058bd8acb304b4ad04b11501080303cd020dea83a19ec2beeb0186f2ebf2f19530a2c1fbb33bcf81d51489f33cd9038f2107030a03080000039f0206d6ead19698f1b903b998c2b3e6ad0790d49681a51ecdf7de8105dfd2d505e6e90a9d1507030a0303990203000002f70202adcde6b0d2e4c305f4fcfeb8ebb104e1fe9edcf704b282dfc71298ab0bb71101080302f5020bccbdd5baede48b1afd94f1cd88cb2db2b3ef92db0dbeccf4b5089c9da544d5571307010a0302ef0205000002ed0207bcbb9bfe87a0ed31e5eaacdda9ef0eaef0e7d7ff07afacb7e90a9b8c83038dd5330b080302e70203000002e702099cd2c7dea1ab913cb8c6f4f1eda547adef8dfaf309878ca1e106dbf4bf058bbf26b17907010a0302e102030000000000000000000000000000000000000000039100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)
  have blk40 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk39 (.nil))
      400 423 0x4e50204a4c894eed2a6bb09bdfd87cfdaeb02c3aac4f98f0283ddeafb0197bee7039cc908bb0b080304df0208f6abe0a9d9bbb70df5d3def19af102ccccced8fb04d899a0b7018abfb90c8f5711080304d9020ac4f795c4889d9b06e09d9695c0d1379bbcd7dd11818edb7393150703080304d7020f9aefc18ea8d4a706fc8a83e6f5b707c6fbbbe5ef0681c6af852886b722a502eb21080304d1020900000489020b8bf4a1ba8dddd717e2b5e5fcca990393d9ccecd36ce5b2b30cb2d306e3151103010a0303fd0203000003fb0203b097b6b5f2a7f905eab9fee9919f02a2f5caefbb11e1a48d038dd50cf54d07080303f70206ff8d81acfc87b3399195efe79eb705b6cafb83b122e8a6fd24a4a9018feb0703080303f3020efecf86fc9da8d73e86f495c4fbd10cb6e7c8df8511a9f4e7df04fccedb11d9f526b1038f07030a0306000003e10201fef5f48ba3f1e10388fce4d0d0e703fadc9adddb0292e5d9f513f0891ed70b03080303df020ebf8ce5808ba78d3cfff6b998f0f90caaefd7a8c708b8dcefe507ead7fb0cae990cf513080304000000000000000000000000000003a400
      (by decide) ⟨90, rfl⟩ (by decide +kernel)
  have blk41 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],167,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk40 (.nil))
      400 590 0x6d70233cad7c48297bd018fd6dfc48ff73aa48886b9018e89e4b10184a5b10192c1038f1303010a0306d50207cd98c98ab7f38503fad385d5e8c9039eea8c8fe10195989b890ccbcb5d8901e71507030a0306c7020cd8efb3c4b0d3b30cbdded0d8d8cd13f6e0e5e3cf2fcdf6a52396bd35f101a71d080306bd020db6aa8ea8ab98e5339c9ee5cd8687039edefd89dd09fcbed30f89d1038f1d11080306bb020fd7ae98aca6f9bd1a87d0e58ca0a324cb8ffecabf1ce992ef850ef8f48103e8dd04f33903010a0306b70210d696a39cdb87bd1fcc8ac4879dc165e4f7f3e324d6d2a330c79d22a5018d150b030a0306b50215aaffededf2e4f75dd7a7ace2bbbb01b5e3d6cc80f1688a85cccf05d9c9b102bead02eb0b03010a030e000005d7020499eddfbdc29c9f01fdf3cda099b939e0ebc7fb12b2b6c90cd7af18eb4d13080305cf020a8887b3d9c5889338aac795c6f8ad0ac28897b88f0adda4bbf305cce1b5059e9d11fb150b030a0305c5020fbbcd8beb9fb9ff08bce2aab2caa50ccaf6a0afcd0a9fda8ef711eaeebf06b78d04f33307010a0305bd0207000004fd02048da7a9a7c9eea303dceff9f6c4ef02d588b284af48a3cda13e90f52e932f01080304f7020cd2a3b896aafded30d78089a580cd669788dbcaef01838bbcf9810194b2fd01bff301e711080304eb020ea5a9a8e4aeecd71c8be281edc9d710fecae686f304a19cccbb038f8fc301e69d0ad31303010a0304e90211a4c9b483d2aecd18c28ec3addee303c0d887e88576b9fd9750ceab6bd703ed1308030800000000000000000000000004cb00
      (by decide) ⟨83, rfl⟩ (by decide +kernel)
  have blk42 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨47,1,true⟩,⟨157,1,false⟩],159,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 512 0x9ef0201a4f8e3a0dba6c1349bcbc2dcd141b8a5d6bd0180c4adfb4ddfa735f101d11307010a0309eb0204c8d9fcf78feb8f3eec97978bff19a9aebebb0fe4bbc50ab0af0c8f5707080309e10208958286839dd2c92bfa9f84c5ee8d0491d3def09d46b8e5ff01b3d9dd03d70b01080309d5020ab1dad2cfd7b7870b8bfbb0e6d3e90dc3bac5bcb515e9ecd536bfbb23c9211303010a0309cf020affa6b983c8b08511b7cfd8cdf98311f5a4a4ed8f0787e4d3a702fdbc9d03a69b01d11307010a0309cd020c98dee8becbca9b73efe9989c98c514f9a1a3cedb14bcd4ffe504b4a4ad0194b506e301080309c7020f84b89bf8cfb981049eb3c2baf0d56981c5f4f901a9efe8f549a89b01dfcf04b10b080309c1020fcff0afc3b1cfeb5d94a0f0b3969303c8a6b5a491db02a9adb687e14497a7d12dc9c30dbf02a113010a0309bd0212ec86f2f880b8c101bc96a9d2f2b5b719a6c5e1a0d712a1e4b08104b4a4ad01dfcf03ed11080309b10216e3bdd1de8ad38b14c394a897aac125a0b5e9a8cb1cd1f094a110e1e4a502f99707db2107030a0309a90217e284bca8b8f7d1018fa0bcfedba9b902f1b0e4a6c88d03cefed9a59704bdfeaa9f04c2e5cd23c9018d0b030a0309a3021aa39ab29fa8ae934b85a1c9d3fdf501ecb789c4dadf01cbecb4f289019ac5fca9018d9ea701cdff04b111010a03099d0219000003fd00
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
  have blk43 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨47,1,true⟩,⟨151,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 956 0xebd0274c1d4a2fd8ac711f7d293b49b09e0c68b9905818dd104c6f506fd130108030eb70204a7c9e0c5addae105f1e9e4c1829f07bf99f8ccb905a4eef7a505a3b38537b902c31308030ea7020685a5a2b3c2978104d2ee9afd8b9b02d791838dd503d6eba885019b83f522a503c5210b010a030e9f0208c1a1e3eac296a913968aafe9a7db16be88b6f9d30a81b984b301e3afab439f01bb0b08030e93020abf8aeaf4b6a7fb28d9c596f6819b2fc0b7ec88c919bcb9f1f902acf8c502e3e701971308030e89020ceaaecadeb5fee947bdc3dbf1d78d7af4d5ff8e8f51dbdde9af04acd6a70788d5038f0708030dfd020de0f1ec92acdce308f2c190f0a0bd119aacc6fe9904af91e1ed03f2c79b03e0d306fd3908030dfb020ebcaef4fcd5aa8d1be0bda7a2a89902878388ff990180c4adfb0ebcd30ab3110108030df7020ff5e2fc90b6bfb507d7c4b39dcac55f9194b2d909ed87bb1986f711fb570708030df10213c284e2fec090ef2b8cf483ed96a926c7c8d5f8b7318be8e7b52daa8d8529ffff0ddf019703010a030ddf0214ea89fbd8aba38b2890f3cfded3c947b3d6f4fcdb12a7cbf0b31582959f0ea5d91afb3908030dd90215d29b84a0bf87cf65e79fad8288f909f3b9fb9a8703ebb0e8d509a3b518eb01cb0b08030dd30217dabe8ce2bed2fd02f3d2bcb6f09d049fd1dbead101b9b3b7ad0cede514f72f0308030dcd0219b7e8b8e6d195cb028296b8ebf9df038992bde7c504bcb98bb105a8eda703e8dd03ed2103010a030dc5021a92f6bde1dcacab01b4fdea8c87a8e505bcc9fd8fff8f02bea19fe08143b8f2e1168bdb76cd048515070a030dbb021a8f8599fadbef8901f5b3f3f3e58297088db6df9c8f0cb4e1c0f30887e9a70dd0e102a10308030db9021db9829efde489ff018ee28dead1b38d07a592918a8cb30ba9c282b0e70a8fbaf18305cfb5dd0192ef04b139070a030dad0220dbe499e8bdbeb306e29fb8d1a48f1480fec1c2d10bfeecc2f90e8fe4b703b68306fd3303010a030da30220d6ed99c7d4c5d142a382a8c0fa9d57f4c898b6ed2d80d4e8fd0680c7a93c9503c5150b030a030da10220ccff998682d48d01b8bc90d598ab8502c1ca9384edd107b6dcdbc3cf0197c0c29b01ada2bf01fba7108939110a030d9d0226d4aeb5d7f2bebb47e9ccaef8bc950193beea958ccd4d94ae8702c382ef44d54d0108030d850227d3dae68efd899f5e99bd8ef18f38d1e7fdf53588b7d50f9e830c8f2f0108030d830227c7c3ed81d493cb7aeb95c78594932699c5c1b4dd0ae9c1beeb168bdb6a8f038f150b030a030cff022f000007b900
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
  have blk44 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,2,true⟩,⟨29,1,true⟩,⟨47,1,true⟩,⟨149,1,false⟩],151,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1439 0x11a70204e1ddf4a6d8b101a4c2868acf02aba4a734ff4d0b0301080311a502018d8ad19ea397ff13fcd3b190a51dd4dda5cd01efe4eb098fa536db01e7150b030a03119f0201e2cfb9ab85c7cf05cae2e8cccd9301e8ceacbb8b029af5a8ef42a4ff0185a577070803119b0205fb86a18cd898b30efefaea85d9d7068cc3fce2e7038187a4f51edcb544d51d01080311830208f8eba5c5d8d7a92a98b8b6bfab8939fed2ec96f7018a918bb2f30ae4ea9504999904e10b03010a0310f1020ad1ecdbe9cfcfcb07c5b9b885bf9d0787f4c0e3a73e819bd979dad53baf02eb13080310e9020ca189cb90d8bbbb1bdb8fc6f9b5b90dbbbbefeff10c82befee303ed848f02a8c901bb0b080310df020c9fce92edb7daf14adfc98da1e9f50392fec18aff79f6a39701a5ae9301950b03080310dd020dbffd9bf1d2dfbf05ace2e1b8c3d5048beecff8ad66f8c3af6edd890cf502c913080310d9020e9cf2a2a1eec5fd30daa2e5c9dbb71da8fddcc6b306b38fe9f3708ee526b502a11503010a0310d3020ef3dfa4df8ef3a707c6d496e3cc9102c8de8fe58f3fc0f2ed1885b301850b03080310d10210f690c8889c96a170cc93ecbeb9d73fafd0efe39501a398b1b7c10189c6c5e748c5e701caa901e71d110a0310c10211f68b8782d6938f1ec19dd4c9e0eb0fcffbe1dad908ecade585039e96f3058bbf019507080310bf0213d3e4aeb7dadbb950f1c9c3ec9a857db6ddefeb8d218685c1af02b9aae301f5af10b32f080310b30215f580f7b5fcf7cb13c4caa1949ccf46e2d69cb8f52ff78a9bb5029dcfdb0180d9571307010a0310a90216a6b0a5d6c1b1ef0fecdd9cd5dfb52da281f886837cb6c4edc35595cb9932f7e9069f2107030a0310a702178e958a96f2aef303aff287b9e18d03c0d887e8853e91a1b701e297b301c5c9019501080310a302178ba9c2e9daad9133d685e1cbfaa707bfd194ffcb02f3ae8cf90185938544d5390b080310a10219a5acf6c78987db29e8ec8894c5f568facbba90b714dd86e55f9ac9089313070803109502199bfb9ef5d1a5c101bbe9ddc0e5d6c15593d6af9acd36b2e5e7eb1aa8bf1e9139030803108f021c8d9dc0ce8dbc952eb0a9dddea88f25d5def4c7b90af2b284f107ac80a906f9db01d11507030a031085021ef8e0d6f4a7fca701c8cfeec2c9b9448e8fceb10daadce30bba9711b9110108030ff7021ee5aaa3f1a5c9fd01f7d6ccebead4e561f5c089abb509878ca1e11ee790a7029199168f0b08030fed021ee1b9808aa58cdb02a280cbdf8cb4f107e78bd8fbb0bb63ce86f3ab028cefe9a131bcd32cb73907010a030feb0222caedaa9796cbc323e9e4ffdacdbd03b2aac3dccd20a78aef57fdc11ff901950b03010a030fe10222bdd7dfaeb2f1f101b98c84e9f9f5e532a2e9debef923ee85fdb301efe4eb05d09f03bf3308030fdb0224fbecc7a7ecffc3318fa6b1c9e2a914acdca6daa7478393c8f52393c6851add8b06fd1503010a030fd30225fdfd84f7e19cad09fbbcbaaeebcd15b5a9e486a906b1b3b3b50481afc102e3e703bf0708030fcf0225f98eb2bac6e7a73cabd4dccbe49312a889aa98931bc8e786d702cc979b01e69d04f33907030a030fcd0225efb18dc091fd9b01a0abe3b2a1a0f16bf2aec7dfe9018283d7feaf7be4d9d346bb9d04f3150b030a030fc90227e5c5caf19cfba73389e282d5acff369bbde0e38906f6fbeea107f8b5f7098fa514f72107030a030fc30229c7fff5edacc7c706face8ec1b1d105c18ab0ecd10192d5fcc101f4adbd168f390b03010a030fbb0229d4aad6eaadadc30181948a89d4e7b501f8d1f3c09ed104bbffe9eaf94387879f088fc12e9f5707030a030fb5022de5e0e2a2ffc9d164fb97ace9d7f3018eb9868ef8910293aef5ba9109d1a2d74cdf03bf0b08030f9f022ddfdfcf9b93d3b30197b2f8b3c9fe990297e48a8bdba56780f1d6b5018dd6c4f901d3b1d75d8904a70b010a030f9d024700000b9c00
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
  have blk45 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,true⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk41 (.cons blk42 (.cons blk43 (.cons blk44 (.nil)))))
      400 513 0x7d1020280b0bbc4dde2cf02e08df7c1aae904ecbeae9e9d30cbf7dd2fad9501b58308f533080307cb0203e3a2fdbfd38f9d01c5e3acdbc6b734ff98fd99038c86a354e921060307c70209baf7ecb0c4ea833fb0f8a2fdcdeb25b2f294e9c50ccc89d9cf07cffcf3079ff103ed13080307b9020cc3ba9dfabdd6cb09d1bcb296ebe9198f92a19902a0d1d314f7391101080307b3020ef4aee587defedf299dc2dcde8d8b01fc8af7e8dbe7019083eab49502c6d8b504f34d03080307ad0210f6d1bfbfd3c9950ac7f1e6d0d3af03f0aed28ba350e483c306e78f069f1d11080307a90214ad9896b49ab88b1792d6a7a0f19919f189e9fdff03c6868afd4a9cbd08f50301080307a1020f00000000000000000000000000000000000000000000000003fe00
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
  have blk46 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,4,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 514 0xcc1022e95b3cbb4aed553f481aaa4bf538186e8db70bb9fad3bae9d0185a502c90b03010a030cbd0202c395e98feec6d30bedf2cdc8c1a916f18bfff2d706ecfec5e903c6aebb35f102c90108030caf0203a081e7b1e49fdf01c8b3e1a9e0d702f1e8b48da704c1adcde127b1d930eb01e71108030cab0204bfd4ed8aacafd906cca5e9a5d5f510f986d2e8ab0187e694bd01c2dd8711b91301080308000008a102018fcae4c7a6b0eb02f8b38b91b68d01b7c3d2e99705d3ec8714f702eb151103010a03089b0201c6c2c699ae969b0cc4cdaae0e5af15d69ec8afd101a2ecc8b9139be512dd0603089902050000048b023eea9fb880a1dd1db788c8a7b30d8085f5f7268acf04f3018d1301080304890203000003d10252d3f7b3acff8d2ce6e685d88f15c492f6b30388c38d05a4b519a9018d1d07030a0303cf0203000003930260daaacfcacbef3af9e891adb704c78bd6f102c1b3cd01939f01e70b01080302000003830201000002c70201000002bd0201000002a50201000002930201000002890265a4cca5a6e5bd449cbadcff8f25a9d9ebab02c6d8b503adb7570b01080302000001fb0201000001ef0201000000000001dd0201000001db020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ff00
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
  have blk47 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,4,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩,⟨103,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 4857 0x51d70215dabaf399e7018ed5bebb4edc8b12dd390b0301080351d5023afa8beeeaf2db678192a888d331a698ed8505ecb09b029199150b03080351c10247cab2e5ddcd870ccb85d7a4af07b3c9feb108a9b6910c8c870bc71507080351bd024cdcabbfcda6d174ecb7bcbcdf5098888bcf54e9ed8745a2b748e5210b080351bb0201a089c8bcc1fdcd7eeab9d3bbc1268dc3ddc937dedaa13feb837591151103010a03519f0201b3829094b4afbd05e8aaf4c9addb09a9e9bc8fbf02bbedffbb0282a0d102e3e707db3907010a0351970201fa9f96aaa0bfb31b86e8f3c2b310b3a7928d0a80a6e701a89701e72f030803518102029d9aa6ef98c48b7ff3d098c7ff67f1dfb0c90de0c1bf1a9ed9038f1503080350f50202c5ca91a9d29bcd02a9cb81f6dab102dbf895b3ff02c3b0eac703d5889302c18906fd2107010a0350e70202d8fb9ca2a2c0c36ba981fbade11ff1d1e0970c9cdca701cdff08ed7903080350e10202e3fec6e6f2be8501dbf18edb89b101f3fcedbfe929ced7931e99b11e911d11080350dd0202e6fae6bc85ff9704d5bff4cbbceb06e08ecbd1d90995d0d0dd04c3c8f903f8c51503080350db020386ebb19aadeea502d083c4bec9d501cbd8ffa28352c9e9fb418af702a11307080350d1020397e198e7ede8e109bccc97f6bbd90a96afa7928d13c294c1c70e819bbd09e08904f313080350c90203bbfcb78bdf84c70391bce9c6b59b0cb8c5eb8102fefbdf0288df4d0701080350bf0203c3aca88c8ddefb01db99f9fef09101a187fbbaef5fd1d2931ef1b761af04b13903010a0350bd0203d7f9fc87a1abdb10d5aaa684b4df1a918dcb9ea301a199f2893cefdb0dd7391503010a0350b1020488b0c381939a9f1089a78cc48de305e3e1bec8e106cedbc8e307ac80a912eef713ed77080350a102049986b0bd9d8eb705b3a6ea8689835fd4f5a0c50184faa3e101a8a5e502c18904e1070803509f0204a7a8e5fc9c81b50386ebfbeca7e32cdadffcd329ced79320b4fd29850b030803509b0204c1dac3f7a5c5d540bacdffaffd0e9fbdb38f0ca798f502bead02a11307080350930204cf80abef9facef0585b6becc9cd505d3e48498cd0195b5e799018bf2db01dfcf04a7070803508d0204e1e2e7ae94dce7049899be90a5e160c9f486e328feb5bf4296f961af069f15080350870204ea92c9f293fba507d9b7a6a2e38d05a6bac7c2990184faa3e101faa1e701e8c702c301080350830205abd78cb4ed909701e5ade2889fb14ffdc7c1ad01a7d2d8b967c7cf22a5330108034fef0205b3b8b3ddc48abf1ddb88d7cbc6ad0aa0f28adac90382aee0cb01faa1e702bead02c90108034fe3020681c9d393f6daa1059e9d8ffda08106d4c98ff1cb1ac589af8f1eb0f8db7bf5b301b9f104a707010a034fd10206a68bb8d0c9f4ad04c2a9fdf3808301d180d8f6ab70beb7cf34d88b0185a502c90b03010a034fc50206b3dac9ff91beb902ea98a7c6eeb118f0a79af7238ff1c114bfe11ca34d1303010a034fc10206cbf3eee984f0d502b488db94feb70890f9d0868170adbbab418af701e7210308034fb90206d9cac2c3b7a98906d3ecd6bfebe90284aacecde321b69b8303d7f104f3330b03010a034fb30206e995cc859d8cb702fc978ca4cca5049692fda48f01bafdc6895cd4a554e902c90b08034faf020782a2b2dbb391fd01debbe7ac80bb1a8bebfcbb05f9fadd08d98d30eb02a11d08034fa702079fd2fbc0beabf50292b9febba5ef01c29ed29edb02a5e7ef9902db9e8d4997151108034f9d02079fbbc686b9db83089982a3f8e0f70d8b868a8f8b0a8fbaf18303a3d89101b9f102eb1503010a034f9b0207b1879692d1baf908c7f2ec9488df02fdbea3bdad01bcebd1874edc8b3dfb02bf0108034f950207e29bf5e9e1dcd118ecebcff3d4e10fd992a5e4e713c294c1c70cc2abc701cdff08ed570b010a034eff020888f2fce8ccdd9d0a85a8e2999c950babea919bef0ac5caac9f14c18e9505a9c908ed1307010a034ef702089cd8fba6f0a1ad029ccbda8ff6ef03d5d5adf7c706a583dcbf0de0c1bf0fe09d07db2103010a034ef302089c88f4aaf9a8f314dafad99198b105d6e6afcdad07d48de8d50280969b01a3ad02c90b08034eed02089bee9cd6fcabb51af3cd9dcbe1f702c3b1fddacd03d4c985bd02c6d8b576cd670b03010a034eeb0208cde0dbe5c7e1b90ce1b6f48e80f102f2e985ddc528feb5bf4ab7e74ac54d0b03010a034edf0208f7f1db8ac2daeb39818ad6d1f31b86fb8b8701cfc49d02aca5018d1d0108034ed50208f7d4d0bce2d3ed06cbe6db92f5c905a2c2ccecd77ec8fbad01df85b108d98d22a5018d13010a034ed302098a989d84a08ebd05fbff82ebb4c901e8b6908d8f51ecdda1038f8fc3038cdb06fd1d13010a034ecd0209ccb389bddef0bd05a996e8ed8bb12ad3edadc537dedaa111e2bb54e901e7390b030a034eb70209cc93dff3b7b7e70bb6cda4dabef90cf7d9d99fdb09fa8689cd03be89e907e2b135f104f30b010a034eb5020a99a2db8cc5fbc111bde8fff094932db1c384b9b929d990dea71deadef33889cb3dfb02eb21010a034e99020a9981a9eab4d7ef17eadbc299d3af1cf696809e9907bab3d9eb06f6ddd902d79302c90b03010a034e97020b87edf495e483910eaff9fac8a2b311e2eebff38b4cd99496a13ac1b2ad189fd7018d1108034df5020b9cced29dffd4810bb6cda4dabef91b96b49adbf112ccf8cec30690e7c302f99701cb0308034def020bddecc4a2b9b6e30582a7eedabd01a49ecaa501afdbe93dfb02eb0b0308034ddd020bf2fae49dc0afc302e1e59e82d6850c9090c7d118d4d7ef02f997018d151108034dd5020c8dd899b4cae6d705e8e487dd84db01c9acccebe92cd5f29f2198dd6b83038f390b010a034dcb020c8db0a08de8c68d0c83aff78096b109d5ea94b2dd04dacecaf909adeeed11d5030108034dc9020c9fedd6faf7fcf30bb6cda4dabef909aee6f4a3a902828bbdf101cc8d9302cbbb02c90108034dc3020cd6e4bee59cc2990498f4e1fab5f106bcd390aca158dd83ad058cc112dd070108034db3020cd5e6d8b4e1ce871783c4c08ce7d509fbe3a3e9a702c8f1ecd5099ed1810e84ef02eb0b03010a034dad020d8a90a2f897a1cf0cacf58ef4b4d112b9c5b1fc8f0286f192d302d3dfdd09e08904b11d08034d9f020d89b9c9fdf5e38b1986ca8195e9930582d6a6d2cb03f4e5aed906878bbf07e2b101d10b08034d9b020db9c5a2ccc881a10cddb7e98986c30393b5d795a701cfe8a19703e49f991ac7130108034d8f020de086a6cf928ea909fd8ed2de8adb038d8389dba30286f192d301d89a8111fb210708034d83020ddfd8cce79fdee310a38d8dbef8d705cdf0a8f49705be99a10ab29325e9150708034d81020ddecfbfafc8d091238df38c8ceacd149cdaecdd910388a9cebb0389a2eb02cbbb05d1210b010a034cfb020ddcbda4c09ab2ed46e8edecd2a2d502aa8987c4a8a1028aaadaa7f901afc4978701f5d9cd7f8d1503010a034cef020ea9cbf3b69588f30de4d4ccb7fd9711c2f6f4989744cda6cdb90280db92b32aa3fd10f31d08034ce9020ea8ecb6d9f085871a9a98f480cc9930f684cfe68752eafe9ae904c5a8cd03caab01e70308034ce5020ec1eb80eba1cbdb25a4f3f6d5ba8508f682c2a3ed02c8f1ecd503aadeff0c8f391108034cd9020ec0d9d58f9e93e938a1dfd5e5e1c90ddcf2bc838d068d9cef9d039c9ac704999903ed1508034cd3020ebf97f094c49ed151c2d5feca91f919d4b8e4b2c10adda4bbf332e085c33889cb02919907c908034ccb020faae2a3c7b3b9ff09b680eceec5ef3cd690c697b30690e7c306f9db08ed391108034cbf020fa9fbd1e4a1effb16c8f6bd85d29f05ef8eb7fdd90a929ac391039c9ac703ea870dd72103010a034cbb020fa8e1d78fc7c0f52784a88c938f9502d3c789c394f501a59ea7cfbd38d9d4ab228be91e911d13010a034cb5020fd5b8b1a3ae9fc920dbab80ea9daf07dcdf85eeb707e2d7d7fd0593e4e106828b03ed1508034ca9020ff6dd9699aeb6e905b8efe293dadb1eab9b8ffb01bfc18914f7390b0308034ca702108cbeb3e6b096af2583ec92ffff9124f1d299f8e111fe9cf8d304a784cd04bfd904f3390b010a034c9502108b9c8af0fb87fd38adb5fc959fb10dfefbefade70e8ed0b1970de0c1bf09a691130708034c8f02108aafefcdacfeb144f8b5ac9ea5a724dbe9ff87e5148d89e1990ef1fbb50cf79f0180d901e703010a034c8b0210898dc6d7f7efff57db87bbc8b9e353e4d3e781eb018af582f89f01d7bdacdb038f8fc3049f891ff915110a034c85021181ffe0e69a958b039db5f6b496b77db5f7f89f12fa8cb109a6910485110108034bf9021181c6b38cf5fec509b680eceec5ef1c8bcfeeacb937f4e3adf12488c9bb17bd933dfb7707010a034bf70211b0f5edb4c1e0ad1be1c3c498c6ab088b85dbbdf502828bbdf102a3e4cd01c5c9038f6708034be10211d7aeda87ea9bad0d8ef1ffd7d0a30cfd8898a7cf02e6f9f3bf46bb9d35f10b0308034bd90211fb83e0dec4a69507a8cde082a08f048cb48bdd8502b4e9ca8d019efddf01b9f104850b08034bcf0211fac6f9b7d9cedf0de2bf9df2bfcb01e7ebb8fde924d694f50e8bff05d1151103010a034bcd021299ee90f38ed7c31e8ffaa6cbd4bf03ada0e895a704939aadf372a7d102e3e706fd1108034bbd0212dbdf9abd94b29d02f2e985ddc50495b6aec501cfc49d35f104b1030108034bb10212e0e1ac8e88b0fd0ceba6c8d0e8a705e487edc3a9058f90c6af06e6bded09f395069f1108034bab0213868995e1c4d4a70af1a8bbced1b738cc959eb6e706acfbade103e8b4fd54e9018d1d08034b9f021385c8aeccb9dab511cdf78bc288db17bedbe3c8e10fe5b1d2f5078fc4b302d79304f30308034b9d02138485f98d98ecdf24c6caf4d6acab5194badac79945e796908333af8fb53af1c14b973308034b970213b0a291b4f4ddf104f0b1fca48ed301a28ec48cbf1281c3f5068bdf07db0b0108034b930213aedc8dd398ceef1888acefb4b7b91f8d80de97d74884d0a4bb40ef84cd2198dd0dd7390b030a034b8d0213cad5bbc8c3bfbf1ff09886d1c0eb1f8884d1b8f3099dc0df9d06a3abc70fe09d04e10b08034b810213f18a9e86c8fe8323a4ee95f0aab1118ae8b6bc8d068aaa85891488999f13e4bf06cf0708034af30214bd84a89fb7dfc541c783ebfdc4dd0196b9f6eec2df35d3f992f91980fafd03a69b03ed1303010a034acf0214bbf7e7c39bfa994fb296c3fcfbf92db596d5ec972f8acfc29b40ef84cd0e84ef04b13903010a034acb0214b9dee68ae4afc1649680a3e39bd905cbb18a8ee6d302d5dea5f4a903c689a09b69bded54e9018d07030a034ac30214b88c8580bad7bf7cf586a2b59599328fd5c9cca71cdbba910283f539210308034abd0215b7e983bbdfa79121a9f7e380abc173fdb1e6d566f8c3af5ac2d97393210708034ab10215ddda978ac7f9ff18ebbcb6a3b89933eed9cbf7df1eecbcf6b52d8fdbad01a2e6ff018d2108034aa70215d9ce88f8f1eec144ade297e3d28302d3c789c394f505d8edd0a1830ecf8edf8b09e9b3fb2198dd06cf0b010a034a990215d7edb9df83e9cb59f8898a80c8c75fabf5b7b78755a4affc8b158ed9cf2ed5e330eb7903010a034a930215d4ac9baba7dfdf0180dbb98dcef4d3019cf9b1dcdfe301c9968df7ff028596be817dfffd02919905d139110a034a870216d9bbe6d8b3b7a10eccd3e587c5930e86b3e29cb702ccedf9d913fe8d0dd7570b08034a810216d7d09feafda7db2283cdc2938fa932d1868fb5cb2f8acfc29b37d5a6b901e69d018d01080349fb0216d6b39ba283f2d72fabadf3c084e31dd5d0ccc7a31684d6cd9504e8e9b910d9ad01cb03080349f70216d5e4d8fdc7989535f2838bf3b5db20b3cac5bcf908d7dabcd70191d5b501b9f1038f1d080349f50216cf84ffecabb4bf7de1bba1aacbdd5799b6dfb7d70a83ebcae504d5debf06cc9518eb1507030a0349df0216ceb6bdc7eed9fd0183edc4c3fdd09f0193eebfdbba8751b7adee9b06ffd9bb13fe8d01a3ad02eb03010a0349dd0216cd99b8fef5a4f901919a9beeeeb29b7982a6b197b301aedfb2cf99038eeeeba301e5dcb708d98d04f339070a0349d90217e2afb1f4c4b0fb02f790aaafa1d502a7ccaefb9102d596e0ed78a78717ab570b03010a0349d70217df92bcacd3dd9923e4b08589b5e917ef9789a0fb02a6c6fced03be89e907e2b101e71303010a0349cd0217debff1d1bd999f2aadcbe2fee4df1bf0b584cd8513c294c1c704a784cd0492a904f33307010a0349cb0217dcc891bff9cdb13db6d2b6edb4ab7ac4c4c7bbe741d69cc7d501d4e7e4b774d0b70c8f1d080349c50217d9ab9bf888f9cf5eeab9c8cbb68f47d394f482a302b1e1ec838302e182bbd131f78d0fa5390b030a0349bb0217d7b3bbe6c5ade172f2f681a5fcf129ba9de6e7d51b92b9fa8937ec8fbb17bd9335f1069f03010a0349b50217d5bbdbd581e1f30186f2848ff4e7bd12bcbcb3ff8f15e0bfa6b705cbf89d01caa9018515080349af0217d0f9d0d6e4869d01b495d8a287c899018accb4928ba301f49e98f5df67cdb0e32ed5e31ff901cb07010a0349a1021984cfd89cc7b4df139da9abc0f4f71f868bb3f7810d81d2a1b7158ed9cf1cbe8935f104f3390b0a03499b0201f1000025f600
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
  have blk48 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,4,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk46 (.cons blk47 (.nil)))
      400 597 0x2bd0201000002b50215aad29bbd9df2a71c9bdce49cd28109dbd3f8e8a303d1dae7b701819e8348e5210b080302000002ad0201000002a50201000002a302010000029d02058bf29fddca969d16e0fbdadcb8bb1cc8cda3e6971b8290bed104d284ad02e3e707db2f080302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011950201fbdaa9968eef930583999bb1e3c702c8c9ffd2fd03d1dde8cd01c4d9d506be9b0ab31507030a0311830204899396c3c4de8f54c4c0e8b1cd17a88787f703ac9bcb01dfcf04f32101080310f10204f5d8d9d4d2e69109e4ebe0f7e7d311abce80a3a50381bb8cff39b38702f9971bcb01080310e90207000000000000000000000000000004d200
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk49 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,3,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk25 (.cons blk27 (.cons blk28 (.cons blk29 (.cons blk31 (.cons blk32 (.cons blk33 (.cons blk36 (.cons blk37 (.cons blk45 (.cons blk48 (.nil))))))))))))
      400 495 0x48b0201000003d10201000003930201000003830201000002c70201000000000000000000000002890201000001fb0201000000000000000001dd0201000001db02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a30201a1afe6e986f1e501d98bf1c2d88d53f3b48e9533e0b4b720b4fd1ce30701080305a1020fa7e3b9b19d9eab598bd9bdafe8eb01e7d2c2869bd54fa4fdc8c51184a9b704f0ed06f9110803059502129dcbe09088c4c71fb1d7dcc5cde726ceabe8a9cd2ba6acfc85238ff1c120b4fd1ff95703010a0305930219ddabc3b18ae6f70fb19bbac8c9d72ec0d5e7d5fd098eeaccb1049ae9f70193f9058d2113010a03058d022082cdf4f2f7f8b70194e1aca5bf92e505b6f7c692d2ff0bfcc5dcc7c90a9faac2e90398eb9705d9a33907030a030a00000000000000000000000000000000000000000000000000000000000000000000000003ec00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk50 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,6,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,false⟩],77,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 516 0x1c30201000001b70201000000000000000001a302010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028890232c78c8eacc59135c9ffeb86fd1bcabefbd50582d7f721a0df02eab50bdd1507030a0327ff0203000009e70201000000000000000002d70201000000000002a10201000000000001fd0201000000000000000001b70201000001b30201000001a50201000001a30201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a50203f3da968bbec10b9392f6d3973adea8ccff2a9281910192c104f3018d1503010a0310a3022f92ae86afc5c901b9c0cdc0d3b10181ceeef3f742b2f38102dfb301ed0301080304000000000c9f02010000000000000006a702010000000000000000000002df02010000000002d30201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb0201000001b502010000000001b30201000001a902010000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048100
      (by decide) ⟨38, rfl⟩ (by decide +kernel)
  have blk51 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,6,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,2,true⟩,⟨47,1,true⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x54fb020aeef3dfa3868b01c4d7c780b102f486dcd90989babb07a5f1038f1d01080354f30214d9a4dfe7e6b70981ebe6c3c321caede1f704dd9dbd0beddf0dcf01e70b03010a0354ed0216bbcbd4c2a3fd01ccd7b8f1bcef29a0c182a30fe4bbc502d1bd018d060354eb0220ddd9e0aaa9ed019ceadbf3f2c114dad48ca50deecdf31eda97210301080354e5022b93eba6d2be8358cf88eade8b2bb69ed1c525ee89ff5886db01b0e301cb0b080354df023893c282d9949f0490f9e3b19d9906bdcfd088ad01f9bdc8a30991df8d0ab5eb0dcf01850b030a0354d50245dba3c882c3cd40fbcfc4818f68f2c3c0a915c384a70af68f04f3018d0b080354cf020f000008df020782a9e3f1930bf3b9f30480a106fd2f03060302000004a90201000000000003a10201000002eb0201000000000000000000000001e10201000000000001cd0201000001bb0201000000000000000001a902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
  have blk52 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,6,true⟩,⟨17,1,true⟩,⟨19,2,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],95,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 460 0x4f30201000000000000000003b90201000000000002e10201000002c50201000000000002a10201000002910201000002830201000001ff0201000000000001eb0201000001e50201000001e3020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b302010000038b0201000002dd0201000002d102010000000000029b0201000000000001f90201000000000001e50201000000000001d90201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c1020100000acf0201000008b70201000000000005af0201000004b30201000002ed0201000000000002af0201000002a50201000002810201000000000001ed0201000001e10201000001d90201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c900
      (by decide) ⟨47, rfl⟩ (by decide +kernel)
  have blk53 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,6,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],77,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk50 (.cons blk51 (.cons blk52 (.nil))))
      400 439 0xd870201000009f50201000006e70201000005f70201000004e30201000003810209fb938793e9e304f3c991d5d703c6db8fa702f899a370bf3907030803020000000000000000000000028b0201000002850201000001f50201000000000000000000000000000001cb0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b50201000003cd0201000003a70201000000000000000000000000000001e30201000001d30201000001cf0201000000000001b90201000001b10201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002890201000000000001e70201000001e10201000000000000000001bf0201000001b702010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b400
      (by decide) ⟨38, rfl⟩ (by decide +kernel)
  have blk54 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,6,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 558 0x4d9023982f3a7ec95a71fb4c687fce10dacf5f7ff1af6d6c110fda301cb03010803020000048d0201000000000000000002e30201000002d90201000002bd02010000000000029b0201000000000001ff0201000001fb0201000000000001e70201000000000001df020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ccf0203c3ad9e9ab8f7078cc2a4af970381d1b102f99707bd0706034ccb0212dcaeb5f6e4fd3faafbc0fd8301dec1be9aab01cdddfb8d02acf8c503e0d3210108034cbf0217f6bd98e992cf41a3e4adf2cf01acb5c2f5a101afc4978750ceab76cd01e71508034cbb02208f899fc5f6b913bac69581f90adda4bbf30fcea5db02bead0ad3650108034cb5022fc69ee9c49bc12f9986eb948b16b790c5f70ac4909d0cd78d5ab3038f0b03010a034ca90231ed9cb0c2b89755e8e7a0bab933ccecaca31d8eb4cd29a791038f330b03010a034ca7020d00001add020100000bff0201000009c10201000006eb0201000003db0201000003ab0201000000000000000002b30201000002ab0201000000000000000000000000000001e50201000000000000000000000001cd02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ab00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
  have blk55 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,6,true⟩,⟨17,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk54 (.nil))
      400 513 0x3074b6a00820000000000000cb302010000089b0201000000000000000003930201000000000000000002bd0201000000000002930201000002890201000001fb0201000000000000000001dd0201000001db020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008810201000006bb0201000000000005810201000004bb0201000004a70201000000000000000003bb0201000003b10201000000000000000000000000000000000000000002bb0201000002ab0201000002a302010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c102010000058d0201000000000003d90201000003c70201000000000002f5020100000000000000000000000000000000000000000000000289020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fe00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
  have blk56 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,7,true⟩,⟨17,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],77,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 596 0x3075f65008217c3020100000acf0201000000000000000000000004b30201000002ed0201000000000002af0201000002a50201000002810201000000000001ed0201000001e102010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008df0201000004a90201000000000003a10201000002eb0201000000000000000000000001e10201000000000001cd0201000001bb0201000000000000000001a902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e70201000000000000000002d70201000000000002a10201000000000001fd0201000000000000000001b70201000001b30201000001a50201000001a3020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a702010000000000000000000002df02010000000002d30201000000000000000000000000000000000000000000000000000000000000000001bb0201000001b502010000000001b30201000001a9020100000084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d100
      (by decide) ⟨38, rfl⟩ (by decide +kernel)
  have blk57 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,8,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],77,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 493 0x2d30201000000000000000000000000000000000001bb0201000001b30201000001a9020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a70201000000000002d30201000000000000000000000000000000000001bb0201000001b30201000001a90201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ea00
      (by decide) ⟨38, rfl⟩ (by decide +kernel)
  have blk58 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],77,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk49 (.cons blk53 (.cons blk55 (.cons blk56 (.cons blk57 (.nil))))))
      400 631 0x3077e018400820307596b00820000000000000bff0201000000000006eb0201000003db0201000003ab0201000000000000000002b30201000002ab0201000000000000000000000000000001e50201000000000000000000000001cd0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070000000012c1c0cd7a9da71aaaf4f908e3d1d3041cbbd2a7c3e9fcdf1acca3e5b39ce5070400891b9ace81c714b4e39afb0201bfdbe8d4e8819801b38fdb9fcbc4070400890000000054e0e7d97be08deb02bedcccc502e5dbf2d70401d78af8d5888dc40290cad9c786a90704008907b589a89530d1a0fdd10207b392af80efec09b0abc6fd9407040089000000000000000050bc8f5bcb830216b0b7c4eceda19f1dc3efc787dcc80704008907b8d2fb9d01bec3e5b9020196e0faa3c7e68701c6f88380decc070400890000000001eaa999e7028fc994fb0207f7ac9fda84d00abbeb9ba8e7070400890000000001d197bba102c4f7abed0243efabece2e991be68d5acbef0a6ce070400890592afc0bebd0ed5c2fcabd90202abc883b6e28e9603cdfcfabeef8707040089000026dff2bee91be8bde395020aaa8d84d9859d0ff6f3dc87d0070400890000000062cae9ab02f5cb89ef020ff4c59defd3e819e3db8eaff3070400897791c886e57bad9c87e1022ba5ac99b6a54692b0f6e8070400890000000000000000000004f400
      (by decide) ⟨38, rfl⟩ (by decide +kernel)
  have blk59 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk0 (.cons blk1 (.cons blk2 (.cons blk3 (.cons blk4 (.cons blk10 (.cons blk12 (.cons blk21 (.cons blk58 (.nil))))))))))
      400 596 0x4070000000014b5a9d5048ad5910231f0dea8fe89c3ef2df7bc93a9c0e6070400890b9fbdbfcf029ff2d9c30202d084aae4db9cf702b5b8bdc098f60704008900000000038798e9c101fcb7b38d0203fac5cdf3eca7d203d9a29a8999ae0704008962eb8a94dd3ccc84d4f90211b6cec2a08ecf10a489e9e7d50704008900000000000002a4d3a7f3d2d4bb02a0c090dc8eeabf02018fdda0a7ade895a001a2e7aee59c8dd007040089118a8980f1af1fcea0b9f0a30204fab1b8cb9ebf8105ceccb2c0eaf1070400890000118ddc87d322c496abf70215efe9ddf49d9218e3bdfff2c2070400890000000002b897cdc903d9f5cdf5021fd2809fa5e894288cd6bebcb90704008952bdeccde701de9eb4f5fb02568bf69c918c6d8dec80820704008900000000000000000000000000000000040700000000000023e0c0e3a291bfad11dbd5dceeca93890209999cdda18daeaafb169b8deaf1e1bd85070400890407000001c9b5ccd8f501d2e3ae8fb10203a1b4b0d3bfda8a07f08aca83ceea070400890000040700002a8795e144eeb8ad0221ce8ae0adc9b55195f89496fc070400890d8bc0ee930d9fa1ceb70236b2aa94eceed40183aed7ab8e82070400890686cf9e86fd06c380c8ce99020194808fa1a19002e5b7eaf1fe0704008900000000000000000000040704070000040700005cc49bdf8f0115bba5adcbcd2ec89cfcf407050089000000000280eeb3ad01e899b7890216c9b6b89ba90704008900000000040727fd041493020100040713fe0402e702040000000000000000000000000000000000000000000004d100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk60 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1409,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0x3e4ca89cf039da99bc3021d948ef1c0920704008903a78ea4c154cfd48d021db992dfad940704008904d7a7b9d577eea591021dc3dcfedecc070400890395a490d301efa19cf7021dc9828eb7a80704008904fee5a8bb011dd3ccade8e30705008901a08bb9dd011de3bbdcf2f60705008904070080040700800000000004070cc70401000003dee2c3c9011e839abb879c070500890397ebf0eb05cab0e3af021e88bfcadff40704008905aca5e3f502a787fab1021e98aef9ea870704008902e8f4a4f14897a0fd021eb88dd7feae070400890391de80d705c994b3ab021ed2c7a6b9f80704008902f8d4888d4baab4e9021ed7ecb692d40704008956a1ad8102cdd4a2cd021ee2b6d5c48b0704008904b9c9a69f02908f87d3021ee7dbe59ce70704008903e5b2cd93618a8fb7021ef2a684ce9e0704008902b4e4c19d05b6c8f3b9021f8295b3d8b2070400890292f68cd901d59882c5021fa1f491ecd807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨704, rfl⟩ (by decide +kernel)
  have blk61 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1277,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk60 (.nil))
      400 403 0x3bc9dcabb0395a0a8bf021ab6fce5e0ed07040089059fdffbb10186ace5bd021abca1f5b9c907040089048aa6e9c504c388fbc1021ac6ec94eb800704008904e5938f9704d59ecfeb021ad6dbc3f594070400890580b6fda9011adc80d3cdf3070500890585acecdf05f9f0fc93021aebf082d8820704008901c4bdd7d30481f3f7f7021af6baa289ba0704008903b5e5e58957c7c7b5021afbdfb1e2960704008901accabbdd03fd908bf9021b86a9d193cd0704008903caefcb9905d4cb8f85021ba688afa7f30704008901bcdbdfb701c3f9938b021babadbf80cf0704008901d1f5cfe102e6b1f6ad021bbb9cee8ae207040089058084ead3011c9593f8eefd0705008905fd88d5c903d5b5ddf5021ca583a7f98c070400890daf02000004070dae040ae50203000004e0b1d1a305f2bedd87021cca8795e68e0704008902fbbde5e94bf2e195021cf9d5a384c807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨638, rfl⟩ (by decide +kernel)
  have blk62 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1123,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk61 (.nil))
      400 426 0x40712bd0409a30201000407099e0408e90204000004070407008000000000040712a3040993020100040709910408ff0204000001a7eca8bd0117e9da898bdf0705008903aef9a7cf01f4b2a1c30217eeff98e4b70704008904cb89f9cd0293cf98a9021889b8e7a0820704008905859ba7d5029f9fbb9102189ecda682f00704008903b29093db04b1b7d0df0218b986f4bebb0704008905f2bc82e503d3a6b3e10218c8f6a3c8ce070400890388d0beb704a991a68b0218d8e5d2d2e10704008904d88ef7ff7882feb30218edfa91b5d007040089000004070ffd0401000005cd82e08f06889be083021998a38efbae070400890197b9c2b905978d8da50219a892be85c10704008902bbbd998b05b7f49ecf0219b881ed8fd407040089040700800407080003aacfdb930391ddc5b70219cd96abf2c30704008903e3a9a4af039d8987a30219ecf58a86e90704008902c4abec89011a87aed8c2b807050089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a700
      (by decide) ⟨561, rfl⟩ (by decide +kernel)
  have blk63 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1021,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk62 (.nil))
      400 423 0x6be7f8bb02d1fbfebf021591ed8d85920704008901e0f5e0f90487cbf9e50215aca6dbc0dc07040089019fb9f5eb0115b1cbeb99bc0705008905d3b0b1c10689bebd8d0215c1bb9aa3cb0704008903fcae87a704c0a481bb0215dbf4e8df96070400890407008000000000040715cb04019491aad7cabd048b998698cb159deea9c13c9b97c101abed8d019c8104a70b03010a03010004070ae50408a5020400006ff9b2e301b4cbf0c70215fbd3c6f3bc0704008905f7f0c9990197fcf585021680f8d6cc9807040089048cdfd5eb04c3c7c4af021690e885d6ab0704008902edb691f10385bee9fd0216c0b692f4e407040089040700800407080013cf020000040713ce0409eb020100040709e70408c9020500000000040713b90409e1020100040709dc0408cf0204000001b6a2ba81059da28bcd0216eadf90bac20704008902afa0a29305b5bba0b70216facebfc4d5070400890192d9df9b02d9dfc69f02178fe2fea7c407040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a400
      (by decide) ⟨510, rfl⟩ (by decide +kernel)
  have blk64 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],907,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk63 (.nil))
      400 412 0x4bca087cd72b9cea90212e4a98ec4a607040089058bade0c102a0bce08d0212eef3adf5de0704008904f787828903bacf80b502138487ecd8cc0704008903a7a8a9ef01f2eeeee302139ec1bb949707040089040700800407080003edd18faf0113bea099a8c10705008903eecfbff5039faaa6b10213ce8fc8b2d007040089068cadcec703d8bd8fdb0213ddfef7bce40704008905f393c0b9068febf3a502148382e5a9e60704008904de9ca48d03b5d3a0e902148dcd84db9d0704008904b9a6e29f05ead693d302149dbcb3e5b00704008903f1b6f2c90281d896f50214adabe2efc3070400890000040719d5040cf902010004070cea0407e50204000005aab986a304e38cce870214d2afd0dcc507040089058aef92f30114f28eaef0f0070500890407008000000000040717f9040c8702010004070bfc0407fb02040000029d81cbbd01d79aa8d902158cc7fdacb607040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨453, rfl⟩ (by decide +kernel)
  have blk65 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],787,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk64 (.nil))
      400 413 0x3fee08cd505defb9c910210a6f5e0f9a70704008903829e98db01ebb9d1df0210c1afafb4f2070400890197dadbb7059793df8b0210e18e8dc9980704008901f8efb4ed01cffd8ac90210e6b39da1f40704008903c9e6f9f301f9e1e597021180ecebddbe070400890380cdd1a90389a9f6d502118691fbb69a0704008904d09be5fd0294d2e199021190dc9ae7d20704008903e8d8bafb01fff8beff02119681aac0ad0704008904a7d8bfb905e793a6a50211b0baf8fbf80704008903e1b7b09305d98cd6b70211d5bee6e8fa07040089039af185e704ace4cdfb0211e089869ab10704008902d0a9dab90111e5ae95f391070500890687ca8491019b8ee79d0211eff8b5a4c407040089048dfde8ab05e28194ef021294fca391c60704008902bd8b8dbf049a83b5f302129fc6c2c2fe0704008902f19cbbb504a4ba8bf10212a4ebd29bda0704008905afdae1e90189c5ad950212afb5f1cd910704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨393, rfl⟩ (by decide +kernel)
  have blk66 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1987,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 411 0x25d0fa969307c3b284b702029ff4ecfad2fa070400890dd9cbeeb125adfebcbd0202a0e482d9fec9070400890386fbc6dd09a281aaf90202a1ae9199c6a80704008907d7c6e2b712ecac9a8b0202a1d398b9aa98070400892594ad9e83108b8ba2e70202a29da6f8f1f807040089269eb7aebb10a6da8cbf0202a3b1c3f881b60704008914f2d69f9915bec8f3850202a4a0d9d7ad86070400892790e9f0ab07e9e1fcef0202a5d9fdf6a0b40704008920b5b4eabd17e5c29bd90202a5ff859684a40704008918b9aed68f27c1929e830202a7b8a9b4f7d20704008925f0a1e1e518f1a4e6e10202a9bbdc93b2e00704008913ebedc5f726cb9ee7cb0202aaf580b2a68f070400891b82e5dfd5288383d3910202abe49691d1de0704008901bfc382d908fa8fd0c50202adc2c1d0a8fc070400891be5efb9b305c7c9bed70202ade7c8f08cec0704008906d99394df01abb784930202aeb1d7afd4cc070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨993, rfl⟩ (by decide +kernel)
  have blk67 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1861,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk66 (.nil))
      400 410 0x28f0b0e3a50896bcfaa102028dd6a4a8befc070400892a82def9cb08b3dfe58f02028ec5ba87eacb0704008925b5f98bb707bdfecf8b02028f8fc8c7b2aa0704008916c69cc1a92790c1e6d502028fb4cfe7969a0704008914d6f8b1951e8cebc6d102028ffedea6ddfa0704008926d2b6c1af07dda4c0a3020290a3e5c6c1e90704008904d38fa89977838885020291dd89e5b5980704008928b0f3dbbd2ad986b8d9020293bbb5a48cb60704008901b9e1c2e311cce4e0c7020294aacb83b885070400890c8fedaa812585d1fbcd02029599e0e2e3d40704008912c9ee998b26aaebdecf020297e7a280e6c20704008916d9c39f9d1ec0c7a9b90202988ca9a0cab20704008907a486bf8d01bab4bfe902029ab4e39ee9af070400890afd9ce9e71c94bfd1fb02029ad9eabecd9f0704008905e584d8b51b8fd4b4f102029df1ba9c97ec070400890594b5dedb1affc4cfdf02029ee0cffbc3bb070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039700
      (by decide) ⟨930, rfl⟩ (by decide +kernel)
  have blk68 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1721,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk67 (.nil))
      400 415 0x24a0fc97c10ff481bb8d0201f9b4a8f7eff00704008915fce5f0db0d86b099df0201f9d9b097d3e00704008922facbe4a50fd2de97a10201fb92d4b6c78e070400890bfa97a8dd13d9d5f4f90201fca6f1b5d6cd0704008925ecc9c08307c8f58ce70201fd968795829c070400891cc1b2dda10eadd995ed0201fe859cf4adeb0704008906f1c9cfa712d7f9c9bb0201fef4b2d3d9ba0704008928a6d49c892ad78092b5020281c1f3f1dca80704008922b584888f06f180e883020282b189d187f7070400890eccf9e09b02f5e5939f020282fb9890cfd607040089279df0e4ad2abbd2d489020283a09fb0b3c6070400891fcfa69bf117d18c8bfd020284fecaef8ae407040089209df187c32988b98ea7020286b7ef8dfe930704008920f99cd2e706cbb8f6fb020288969accd5b1070400890ad49ba6df13b8bd8e93020289aab7cbe4f00704008915d8f3d3cf0cff99adc302028bd2f1ca83ee07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨860, rfl⟩ (by decide +kernel)
  have blk69 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1601,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk68 (.nil))
      400 409 0x18ddc3d0b91ef4c7b3a50201e884f68587c10704008918bd83cebf169a9ee2f30201e8f48be4b3900704008917e6c1c9b11688f7fbbd0201e99993849780070400891d9888a9dd05eb9ba1f90201e9e3a1c3dedf070400894ec4a1830fdab9e70201ead2b7a38aae070400891de1f1d3951ff5b780d10201eaf7bec2ee9e0704008904b1cad1bb23bfcb83bf0201ebe6d4a299ed07040089238daff5850782d6b1810201ed9ff8c18d9c0704008908c4faac811bd685c5cd0201f092c0fef3f9070400890eeddcc28725cbcecd9b0201f181d6de9fc80704008905c3cd80d3018dc2ccf70201f1cbe59de7a80704008907a7e094e5248ab5dde10201f1f0ecbdcb970704008929cb80918d19d09e89e90201f5adc3baf9d4070400890e93b2ddd925b9c69fc50201f5f7d1fac1b3070400892098dfecb30f8bfbe5d70201f69cd99aa5a30704008919d9cca4fd16b9c6f4990201f7d5fdb998d2070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨800, rfl⟩ (by decide +kernel)
  have blk70 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1487,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk69 (.nil))
      400 416 0x59acdc6b712acfaae8b0201d7c4d8f1cae10704008906ede08ca91bab80a5d50201d7e9e091aed107040089168af0c49515dd81add10201d8b3eed0f6b007040089239fd3f2bb2181e4a0bf0201d9a384b0a280070400890488b0ed9f09bbf2b2d30201db81afeef99e0704008901fae4a5e31aadcdf7c70201dcdfdbadd0bc070400890883aad29b249cde9d9f0201ddf3f8acdffb0704008926ddafd2ff2aaedf9db30201dfd2a3ebb7990704008909c6e6929d24c3ea90b90201e0c1b9cae2e80704008919ca88dfe9058ee893950201e18bc88aaac8070400890ad0d097ef02909084e30201e1fadde9d697070400890c8c8ca4e702b5cfa0fb0201e38efae8e5d6070400890c96a0fdb30b8bbc82d70201e3d989a8adb5070400890dcbe5c3eb1cd7b4caaf0201e4eda6a7bcf40704008949a98bd722ddf7c2ab0201e5b7b4e784d40704008902dad7cded2394cdcfc90201e7bae7c5bfe2070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
      (by decide) ⟨743, rfl⟩ (by decide +kernel)
  have blk71 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1373,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk70 (.nil))
      400 413 0x11aad6dbcd0c8fc6e2a90201c784bbde8e82070400891f8ed58785069cc49b810201c898d8dd9dc0070400892699c9f38f18f9c6b7830201cae699fba0ae07040089248ef7b5f9219884fae50201cc9fbe9a93dc070400890591d4d2f71afefe80cb0201cea2f0f8ceea070400890ecee2aac31cf1cdc5a70201ceecffb896ca0704008928cde6f4d5228b81d4910201cf9286d7faba0704008923e4a5f3e10fe7f09aad0201cfdc9597c2990704008909f68a9de713a5d3a5fb0201d0cbaaf6ede80704008904a786f1df1295ec9d930201d1dfc7f5fda7070400891cb28284eb0eaacfb7af0201d2a9d6b5c5860704008912c6e7c6fd03dafb8e990201d2ceddd5a8f60704008908d0cdcea31bd8afe6870201d3bdf3b4d4c5070400890cf190a7c702c9e9d4db0201d59c9ef3abe40704008920cde3e2b117eab280bd0201d6d5c3929f920704008916d9d9eccb04c591fc8f0201d6facab283820704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨686, rfl⟩ (by decide +kernel)
  have blk72 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1249,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk71 (.nil))
      400 411 0x8f7fdb59901e4e5f1850201b58afaabddf30704008922dfe4d6ab20f5819aef0201b6c49ecad1a2070400890facdcd8ad0388f8f8890201b991dfe8d48f0704008924848ccd8718c286fc9b0201b9b6e788b7ff070400892aa5d883d322b698a3f70201ba80f5c7ffde0704008904dddacff11af4cbfffd0201baf08ba7abae070400891fd289ae8b28f9a4afcf0201bb9592c78f9d0704008906a2d8f1e901a0c4fd950201bc84a8a6baec070400891be2ef95d51fc2b6c1910201bcceb6e682cc0704008914a597a9ef26d6daaee30201bcf3be85e6bc0704008914dce6f3fb0ce6b0b3ff0201bdbdccc5ae9b0704008908aabc9adf0aa98ea2930201bf9bf88485b9070400891fe7a7cdd117d5f2e2dd0201bfc0ffa3e9a90704008914f7cdedd71e93afecab0201c0b0958394f80704008926f1a195a907e3b9ead50201c5a6909fb6e3070400890edbffb5af25c888e4a30201c695a5fee2b2070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨624, rfl⟩ (by decide +kernel)
  have blk73 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1123,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk72 (.nil))
      400 413 0x26e1e2c8f32aafcfe8970201a2ecb1d9c9f50704008913b39b9108d7d9a29d0201a3dbc7b8f5c40704008924fab0e68707b289e19b0201a6f39796c091070400891ad7bc97f927faaec4e50201a7989eb6a481070400890d82dfcf8b0ba195accf0201a8d1c2d597b00704008917d38fecc31ed8f09fa70201a9e5dfd4a6ee070400891eb9a8958d17b38cbde90201ab9f83f39a9d0704008929e89bc0b322a9f2c9d70201ac8e99d2c5ec070400890ba3e0f6d124f082d7dd0201acfdafb1f1bb0704008922c6e0ecc929c3e988f50201ae91ccb180fa0704008909c7cca0ed01f4dc86c90201afeff7efd8980704008918929afbb91691d6d2a50201b0ba86af9ff8070400892d8ad9bf08dceae1f30201b1a99c8ecbc70704008926c2b7fcdd10adf3e8f90201b298b1edf796070400891692cac8b71eb2af988b0201b2bdb98ddb8607040089288ff0969521fed0a7d10201b3acceed86d507040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨561, rfl⟩ (by decide +kernel)
  have blk74 : (⟨[⟨3,1,true⟩,⟨7,8,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1877,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x15bd0201000015b90201000015a502010000158b0201000014ff0201000014f30201000014d10201000014cd0201000014b10201000014ad0201000014870201000013fd0201000013ef0201000013e50201000013df0201000000000013d50201000013c90201000013bf0201000013b10201000013ad02010000139f02010000138b0201000012fd0201000012f50201000012e50201000012e10201000012dd0201000000000012cd0201000012bd0201000012bb0201000012a70201000012a502010000000000129902010000129702010000128b0201000000000011ed0201000000000000000011c90201000011c10201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨938, rfl⟩ (by decide +kernel)
  have blk75 : (⟨[⟨3,1,true⟩,⟨7,8,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1669,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk74 (.nil))
      400 403 0x1aa3020cf298ccaedda712b695d6bbeb0cf6bf86f7039084b308ad99278f02d70b080302000019c50201000019b7020bcfec9de99e8512b4daa3cfc904d2bda8e101d09eed05a4930da1048511080302000019af02010000198b021c85d5ecfcbc83049bcab18c8701c9ae85d1259ec12aaf01930701080302000018e10201000018db0201000018bb0201000018a102010000188d021d9fd9b3b181ab56f8acc2cff735f6b397c101bb8ed29b02d4cbeb02d5ed02d701080302000017fb0201000017e90201000017b50201000017a30201000017990201000017930201000016f30201000016d90206d5ea8596f8e709899b80f0e578948b97018e80a901f9bd0cf55711080302000016b90201000016a70201000016810201000015e10201000015d30201000015cb0201000015c7020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨834, rfl⟩ (by decide +kernel)
  have blk76 : (⟨[⟨3,1,true⟩,⟨7,8,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk75 (.nil))
      400 405 0x1ecf0214ce9ce18f8fb70ceaf4c3bfe905a0d1de8d06fba79101f08301d1070108030200001e9d020100001e85020100001dd7020896fba0a1b8f503a5b9e89efb059eeac19d12dfa88522cdc302f9eb0bc71307010a031dd5020300001dbf020100001cf30205a9fd828fffb10d8ddd88a6b903ed87b2a508b989c7129d8f069f310108031cf1020300001cdd020100001cbd021ed7b3c0c98db716bff6c5e2ff07ada5b1bb019890a9039ea714f71d0108030200001cb3020100001c9f0216f5a7e1a6f0eb0de6d2b3b99711b5c7c7af24c2bee5299eaf02bef10c8f1503010a030200001c81021ba6ebc8b1c58d1694e1a1b6fb04db81cecd03b1d9ff23a3bf02bef1038f150b030a030200001bf7020100001bdb020100001bad0207cfebb98bc38506bac9a7be99089c8491d107ff9ce50a84e512e1210708031bab020300001ad5020100001abb020100001aab020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨779, rfl⟩ (by decide +kernel)
  have blk77 : (⟨[⟨3,1,true⟩,⟨7,8,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk76 (.nil))
      400 434 0x27d90217d2bcca8aa9f503c5beb7e2b346b7f4f36ed0895ab315e9038f0b03010a0327d50203000027a70201000026dd0201000026810224d1c5a3e0d3970e89e182fd930d87e7d9bf0cc8faf307e2b115e904e103080302000025d5021dd6fad487b4b113c1aae4c2ed28b19dca953fa9bb816cf2e711ff1d03080302000025bf0201000024ff020585dada91919706c584b3b2b704979fa69501c9abef01b58302e52107080324fd0203000024850201000023a50223eda39ae7f18d2ae1db89a4e122b4b0d6a92790c4e762ab8505e4b515e902c913010a0302000023930201000022ef0201000022dd021a80aefbd7c4bb01a58bf5ecf69102bddbf5f6a903f884bc9904a8f59d04eb810a9d3103010a0302000022b90201000022850201000021a30201000020c702010000208d020100001fb9021fdd8be3e6eab50cd4ffd5cdbb03ed87b2a50591bea30bdfa712e1391108030200001f8f020100001ef502010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003af00
      (by decide) ⟨714, rfl⟩ (by decide +kernel)
  have blk78 : (⟨[⟨3,1,true⟩,⟨7,8,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk77 (.nil))
      400 414 0x37f702319a85ebdca4c30186808ff4acad02b887ecda8301b3fce5af01df92e51efb1d03080302000036cd021db4b9b196cdeb03a7d4a8a99906d4a7a59f02d9a3a904f8e501e71511080336c70203000030a1021385c1c791af9909e6a79ae8ed0bd59ea6bd06d6c0e701dfcf0193151103010a03309d020300002fa7020ef9f8a389e5df1db3bcdfc8ad05899095e32efac1e108ad99038f391503010a032fa5020300002eb50207c5c5beedd4cb03e0e6c9a7f301f69c99f50aaea9a70ac1c707db151108032eb3020300002da30220f582e2b8ba8368c0bad0bff901e0ccf599e301a9f1cb8d058398850389f550811308032d9f020300002afb0201000029e5021385c1c791af9933b6a2e6bdd329b4c2f0810b9fc1ff0198df13c31507080329e30203000028a50223fbdd96edfd8723d1ce97c6c137eeb89fcb29a6858706f9db04b1210b080302000027f10225f587bab4e2d3559beeb1e08b02b5bd93adb302f7e7d6db01c39af71afb210308030200000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
      (by decide) ⟨660, rfl⟩ (by decide +kernel)
  have blk79 : (⟨[⟨3,1,true⟩,⟨7,8,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],1279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk78 (.nil))
      400 430 0x4483022999c7edb9c19b0ed7ccabf5cf06b9e1998b3abcaf0389f51dbd2f01080343fb0203000042cf0219fad6b2a1aea31ce680e88ca349988cbbbf26e28bad0bdfa71ed77713080342c90203000040cf0205c8e4e8d4828101999391f48501fcf3f8e9029cdcbb07bcd30cf501e74d080340cd0228e5fcfd93a4ff32a3d5baf3eb24b7f083db37afb08b2edfdf0bc73903080340c7020500003ffd0239abb3f2f8a7cb29b5dc8bd9b50ebfe5dbc108fdd68d0fc7a122a501cb0b03010a030200003e95021ac3e1b09dc7c32b9594a5fc952be2cbeaed3fdcd6cd0bc4c10885570308033e8f02279fc4e6a6cef5058bbdda95ef0690e5cee95adcff32f51506033e8d020500003d81020100003cb9020100003baf0233e0eab9c5f7f722e3f98288a726d997dc8703dce0c304b087038f5701080302000038b3021ea4c798a28a9d39ebb5be8acd018b979ef8ed17aa98d322cdc302f9eb06c121080338ad02299fa39b8fabaf03aed09ff5d4e30795cbec819501adafc2a702fcd4e10ae9b31ca35713070a0338ab0205000000000000000000000000000000000000000000000000000000000000000003ab00
      (by decide) ⟨639, rfl⟩ (by decide +kernel)
  have blk80 : (⟨[⟨3,1,true⟩,⟨7,5,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],1105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk79 (.nil))
      400 406 0x44e1020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000307000005c8a7fcacc4f5088291ddd9a7b10240d4c8c9b98294a607b4b7c3d4c9870704008908be838daf09f8e2dca30203b1a9deba8bdead31d3fbd9a3c507040089000000000000000004070000000004070000039300
      (by decide) ⟨552, rfl⟩ (by decide +kernel)
  have blk81 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],763,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk65 (.cons blk73 (.cons blk80 (.nil))))
      400 577 0x4070ac699f39fd70bd2f4d5dbab0267e592b4dfc1b106e7cd9fcdc1070400890000000020bbb2aee1298eacc9ad02019891a5c1dad00704008914969ab5fb1dfff2adff020198b6ace1bec007040089169d80b9c51eb4b9fbc1020199efd180b1ee070400891989cf8cdf27d198dc9302019a94d8a095de0704008902d0c899fd11eaf9a59902019b83edffc1ad0704008916e7d1a2c704c7f6d3db02019dd1af9dc49a070400891492f5ed930483e4afb702019e9bbddd8bfa070400891abe8ed9a51fa1bce8a102019ec0c4fcefea070400892692b98db121cbf8bfbd02019f8ad3bcb7c90704008921bbb2f1b706d8d6fd8b02019ff9e99be398070400890f9bd8c79514ad9694d10201a0e8fefb8ee7070400890fa1c9fdcd14aeaceca90201a1fd9bfa9ea607040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d8e84dc9bd71e9b9fd1d2ab0206bcf8e2bc97d7ea11b5e088d4d40704008922af8db5ed952eb5dca58ad1020ac0c5dfd1ec9ce71ca0d3b0b7d50704008945a49da2db019db2a6d3df021ccabfb4ffb4924cf0f0b4840704008900000000000004070407000000004da7fba5e101bde7dca4ad0208deee90f3eeb07cb6c0e9ab07040089000000000686dc94cf03d7aceac3020ff7a7d3daee070400890294ba92c302f3d99da7021081f1f38ca5070400890000000000000000000000000000000000000000000004be00
      (by decide) ⟨381, rfl⟩ (by decide +kernel)
  have blk82 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk59 (.cons blk81 (.nil)))
      400 12 0x4070000000000000a00
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  exact closes_of_closedBelow (slots := [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (19, 1, false), (29, 1, false), (47, 1, false)]) blk82
