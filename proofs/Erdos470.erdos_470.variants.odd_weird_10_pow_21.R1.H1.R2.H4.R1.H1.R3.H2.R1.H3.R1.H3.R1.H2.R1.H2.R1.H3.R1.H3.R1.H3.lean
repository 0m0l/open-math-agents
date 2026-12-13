import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.R1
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  have blk0 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨229,1,true⟩],277,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 603 0x1ddf6cf84ae92fef660f9dbe0da87b42becf087c7820704008945a6c28ae5f10101f2b9b5e582ead8c4658b81ffcbe88b2c94c582f0ce07040089040704070002a5dab8aed098f99d76cc8bb9ffa2d830bfeac1b6f20704008914dc92f29dc30102b8cab7f9ebc684cb78f0a899bafeeb30e7bfbce0be070400890002d0c2ebbfafb1dc887fe8e2c7f6d3b831b6e9b3b3d50704008918d7dea482e10102f0a2d6e8bc9ff2c70187ecaaad96cbf733ccbc92d6e7070400895ae4ace3fdfb010384a0de9ca7b2e1d8018eb2f185ced0fa34c3bb84d3ca07040089000396cfa38ff0a7d9e80193b8d5a0f9f9ac3689e3eda3c507040089040700000000000000000000000000000000000000000000000000000000000000000000000000000001f496f3b09ab4e4c065e7ae82cb9c9f2cbcf0dbffd2148eefcbc207040089040704070002ac82edb38ed7cafc7992c1fd9c91ca31c5a9a5db9e070400896d8c9cd4bbed0102bfa6e6f2bfedf6fc7bbd8386e295ce31edebb6e984070400890002d7e18d84acdbe29a0182c8caeb9f84ea32beefd984d2070400892488e5c50102f5f3eabfcdd9f5e90189f6acb9b394fd34b1c18fac8d14a188c6f107040089000000000000000000000000000000000000040704070002dcb5c38cf7aa9dbe0186de968ab58dce36b3e0c4e7e6169fe686850704008922cafdedff0102f9c3f7a3d4ebadc0018fb2bee3b1a8b037b9e7c6c3e416b1ff81b4070400890003a2c0e8fffaeab8da019ab0a0ea9cabd63ad1b0c6ddc616d6b0f89207040089000000000000000000000000000000000000000000000000000004d800
      (by decide) ⟨138, rfl⟩ (by decide +kernel)
  have blk1 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],227,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk0 (.nil))
      400 412 0x67a0daf1dedfc8f836ebd4f5e2d3d61dafbe8acba81091a5f9db0982b3b0070400890407007eff86a1ff9abab43f9ff397b3f3a120a0cb87aca61190e3ace407040089040704070001a8a7dbee8bd299da4fbfd0d9e4b7e825e9f7e2b2d012b4c4838c070400890407040704070000000000000000000000000000000000000000000000000000000000000407000190c8b0b0febee8a746adf7b6c0bdda2385b8fee0ec11efb2feeb09bef18e07040089040704070001c9e6a8c3fd9cd4c65da083f8ccacd32c85d7ad93c214faced7910a99cdd9070400890407040704070002a6f4c3dad2d6f4ac7afae6b8fcc3f435dbd3d19f9e18a5eb83db0704008917e6b0bb950102c6b0c09883e29ba40186aa97f9b6d2b13880f4dca98e18bbe7ecf3070400890407040700000000000000000000000000000002c8d9a5e8a79d8bf80187a4abc6c0dafd38b3ebe6ae9218d287e3a70b92c99407040089040704070000000000000000040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨113, rfl⟩ (by decide +kernel)
  have blk2 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],283,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 456 0x4070407000294d2e09e9f8ee1ac6fdaacc1c1baeb2dd79fd9adfc0704008911ccd6e3acdb0102a6b6b58e90ed88b171edccce959b8a2dfccde2ffa1070400890002bcfce99489f0a19b78b2b9b4e9c5cb2ec7a9f6a1eb070400890c91b5c8b1e90102daf0cecb96fc83867ffaa9c3f89efd30ccecb9daed0704008914f6ada3f0d30102edda8b9e8684f1eb01869095dce7b8b631bcf6d6cedc070400890002ff808cb4b0ced0fb018af0b8dbc1edae32f7dd86e5940704008904070003a0d28dc2859ab5bf0191a892d58edc9a33e7e7a3d98207040089000000000000000000000000000000000000000000000000000000000000000000000000040704070002c1a2f18a9993fed77c9ec0ce98b68f329599d7d9b214c1f6879c070400890002deaba6cc9dcced98018588bc9ebccfa833bac9c8bfd20704008901c0e5cd990102fd87f39986999bcc018cc8a1d1f4a2af35b1edd0eeff14d2d9c9b40704008900000000000381f39bfcdbcceedb018eacdbbcb282c23688d0a995d214f4a0cde30704008920edfd87c7a30103aba59fd890e4a5b2019cdbb588bdf3cf39e7b88bfdde070400890000000000000000000000000000000000000000000000000000000003c500
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk3 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],257,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk2 (.nil))
      400 417 0x19b999ba790f3f5db49a6eab5b7d8a222f0d8da91f510fcf78c9c070400890407040704070001ccd1acd0acd1b8a759b2e9ffa3d4f628b7c78183f30704008919c5fac4e5f70101dfc7beb5f9938da45d9af1cace83e428dc90b5c88a070400890407040700028ee9a99ac9fc9cc46dadada7b3a2b22cdc949582c6070400891cf49cd5b0f50102a09d8aa3899bc3a46fbae7df9498c62d80ddc9c6dc070400890002b6a6dcef9fc4928275ee85d2f2c3d22dc9f0b2cf8a07040089119b85a5f4870102d3c9f8acf8a6c48a7da1c5ecb6da982fc9f2a2aca8070400896becd3df95fd0102e680d8d6e4d8fbb20183a6e1e7acd18330b7cebff8eb070400890002f6f88c9ffef2dea20187fa9de9c1fab931eebdc6cddc070400890407000397efbae6e8a0f1f6018ea0cca885d5df32dc99e49aa0070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e193e5a0a5a7fec85df088ee98ddb02981abd083e612c6a1a6b8070400890000000000000000000000000000000000000000039e00
      (by decide) ⟨128, rfl⟩ (by decide +kernel)
  have blk4 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,true⟩,⟨229,1,true⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 406 0x13b898f1e6870101b98ce4a581ffebcf4d96b6a9a4a2f821dbbecea99507040089040704070001e09df0fda0e7f6865ac5b3d6c1deec2583b7f2a7910704008935959b9aafa50101eed2b3cacc8f9ab85ca4c0e78c84a825a1dbfe82b607040089000280f5fac8cce398bc61cae7c3bab48c25dea495b8fe0704008906f38ad5a29701029994c6bb82faccac67dba8b0aab3ec27b2a0e7b7fc0704008925d99a91abad0102a8b5c49cd9f9c7ec6cdbc2bbd695ea288d8d8ac9e9070400890002b6b88afcf193c8dc70c8c6d9c2e39729a4c1c5929e0704008904070002d1daa58d80d4d5aa75e499bfbda28629ffade8a48b07040089040737b3ebbbb5930102f8d1befdedd8f0e87f99eadbe8a0da2bd3aabaa3890704008904075dc5babddaa7010399eca5fbf4dea6cc0186edfffed3e9862d898380c6e3070400890003ada4e2df8ea4dbfe018ab4bdbfeffcac2dc5cb97fdac0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk5 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,true⟩],283,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 680 0x4070407000285888290aa88f0a169b4f3c4afd6ac2b8deed18fe60704008927f0adb797f7010295ebbecb9c9793ff6bb8d2fde1f4872bb18fab8e8a070400890002ab8fa6c99da8cb9c71ceade5f0c68c2bf7d0df8ad107040089209fb5f4859d0102c7abbcbcd3edbe9378dfdba4e1aa9b2deeb5d4fecb0704008936cec6afd2cf0102d98d9c848a91b1ac7ec988b99f9cde2ed897e2f9b6070400890002e9b6c1cfb8d08bfc01838789d3c7d4c03088bba4f0e907040089040700038995faf590f2a5d5018990b0b9cbffb230f29db2ebd40704008904070ebee18ce2f10103b6bfcf8fb8a6e4d801948c83e0ded5ae32e982a8dfce070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040704070002af96bab3858594e8759edcfbaffbe52fabbfe4a58f13ae80ddac070400890002cacd9d969cb6e0827dc981caf4b1d230c7c5ead98a070400892692b4d1a6870102e9e5cbfcaae4e68a0185bac096a0e09832d8a7c8d2a8070400895ca0e6afdbfd0102fdb6d4cea3d6e9b2018bf2a78cf8978333cd9accaaeb0704008900038fbbee86fdfe8ca20190ecddc99ee8b9359084fd93dc0704008904070003b2c780a99ed193f60197c7eccaafd3df3684f880eca007040089000000000000000000000000000000000000000000000002ec94e8cff1b992dc0186aaad9deb91df3382e5c090af13ddc0b1c40704008925d09bb3fddf0103939ca9e199b3d7ea0193f1b9bf93fa8036c6cfbee28b070400890003a6a5bbf58e808cba0199908ff69ff4b53894cae5a8d4070400890407000000000000000000000003adf3ab99e8d68cc1019bf1a0dacaf8b439968cddafd20704008904070000000000000000000000000000000000000000000000000000000000000000000005a500
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk6 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,true⟩],273,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk5 (.nil))
      400 404 0x1c18deb8380fb899d54ae9e93d4ddf8269480fcd794070400892efebddaadc30101d2fbc496c883b0b957fae6d1fa969e26b6c2d7ad8707040089040704070001ffc8c9e2c5e989b46798eec5d5f7c42a99daccdfd30704008937e398b9869901028ffeebe99cff97de6997928dcfd4ae2abc9ca7b5c6070400890002a4e9a8b9eaa5e0d46f9c9d84efe3e42b819fdce1ac0704008925e2b6d1a6930102c0b9b9aff5d5cfe2769aadc1a1b9822cf2ebd7bad20704008956f5d8dfc8c10102d1ebaaa8b89d8cc47bf482a8c0d1892ddab0e7bcac070400890002e1e8d2aaddfa8bf40180a5f8ef9cd0c22f86f9ace9ec070400890407000380f2c6d18e92c2e801869ef19cd1d4f52feebebcebc507040089040757d1c7e589ff0103ada28aa3bfdd96af0190fcfeb3ebd2b931e08ab7c4eb0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d4bcb195d79fbacd58cb9ae0ccb3ba26d9d2f2dbf311c0c2b8b2070400890000000000000000039100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)
  have blk7 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,true⟩,⟨229,1,true⟩],293,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 406 0x40704070001d3cd86f4a3ead2c855b8c6d088818622f8baa9deba0704008913ced6c6f4890101e199d5d9a3bfb5d8578b8b8cbdd6e223958489f1a8070400890001f2b9b7bed28f8c965c8b96fce9d1a623ce97ca97860704008956f5fc809ee3010289a9a0ca8496dcd661efbfa5a2afbc25969beb9b8c0704008923f2cfda99b1010297dc9ccba8fae68666cbd1a2cbf3e725ebf98bd3d7070400890002a4f9d88588ca8bb66a9cf2ccc4b0cd26fae9ecb2800704008904070002bed7a4b0f894ac826f92f7b4ff819327d0c78ceacc07040089040711e7b682918f0102e3b5e3c3fb90a3ed7884d3ccd3bb972998cbadeed207040089040739898e90e9b3010382e190d6f29cbdf67fa1cdc6b0e2ee2ac485eedfe9070400890003958db6cb8facf7ab0182cebe8bfbf5fc2afd99af85c6070400890003a88e819688b0c5c50187b099f4c3e5ac2bd2f6cfbe920704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
      (by decide) ⟨146, rfl⟩ (by decide +kernel)
  have blk8 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,true⟩,⟨211,1,true⟩],313,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 432 0x4ba68a899b9f0101cfd3ddb3a5f7c0f550a6c8bc86f7d620b6aafee7dd070400890001dfc7bd90b986ccbf54f4e4d9e7aaaf20eb84c39b970704008940c8eee3f9d50101f4d397a3e9cf91c25a9fb5fae2dbf122a3bdf2cfa10704008903fc8cfddeb7010281f6c7b8b39df7cf5eccbef0b090ea22f2c4999cb80704008900028e908a96f8c88b9f61f9c09fc3a4d223f6a4849d880704008904070002a5ed87c4eff583bb66beb9de9081de24c5aaaaea9e07040089040740ce80ae9b890102c7dd958091b3b8f46ed7c3c5fab2ba25fde3da9ea80704008904077ccab9c0850102e4cffd9ba5f9dea275acb58682ceef279bf0a7b8d6070400890002f5c5a7d3cccfbc8678b7f0b4dfd1b127d0c9ebec8f0704008900038788aea0affcbbdc7cea8bc99be1be289fd092b9a60704008904070003b1f1f28cb4c4b8c80184c69dadd2abc029bddcdfd3d30704008955c99d82e1ff0103c7be92edb3e1d6e5018abe88e2f7dc812aa78fe8bac60704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ad00
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
  have blk9 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,true⟩],211,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk6 (.cons blk7 (.cons blk8 (.nil))))
      400 656 0x407004ce2a4f5f49896ac2a9690fea6c7bf17c9a68095c407040089019c85b4fcdb0150e8f8ddea86bcc02ba4b1d58887de17e3d2e2afa1070400890407005bcbe797fbfea5b82edad6a3d7998f18e7b2cdaff2070400890407040700738fc5eec2b3a7f636e3dae8f793951ad4c5c197b50704008904070407040705c3c8b3db8b01018bb2b2a6f88fb0e63f8687aff599be1cdc859798d607040089000193b7879d99c8c3f640b481b4c1abbb1d90dedbcc900704008926dc82cfc7a50101a1888bfab7c3e6ca4393d1a4ba96b51dab8bbde5ec07040089040704070001c38eddeaf78b9e804ee4b7d3fae4cf209bfe9cce80070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407005690dc85a5bafacb2e90b9eebdeb8919abd2f0aadf0e9585c2d80704008904070063aabab4eac3eec932d3eeefcca0c61af3dba4b7ad0704008904070407007cecd79ed084e2c93bb498b0eacdb81cf4f385e190070400890407040704073ab0f4908ebd0101979686aadafdb0cb44affbd0b0b1ba1f92d4c79de20704008900019ff1d0fee4a7e2bb45eccf88d2a1fa1fcbe887c3bf070400892da39791a0930101aed68fd3c7d5928048e9fa82a8dc981fe8b1e7d6ae07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000407006ec0a4a39c8bfee73784cfe9d999b01c88bd8dcecf0ef484eb880704008904070407000192ba9af7e9dfdddc4596a69d99edf420f599a9fc8e1082c3e7d10704008904070407040700000000000000000000000000000000000000000000000000000000000000000000000000000000058d00
      (by decide) ⟨105, rfl⟩ (by decide +kernel)
  have blk10 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,true⟩],313,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 410 0x2c0de98bb9bebd9b879e9a4a190a2e82f8e83fbe5e507040089668db5fdabb10102deffb389a883ba970181bcd2a4d194e73196d3d5d9d70704008956fcd0bedeeb0102f285baf49f91fd880187dbedffadc3ea3288888ec29a07040089000383c5debda8b08b98018cc3ace38dc6dc33c58a97f0b50704008904070003a5caeaf8e2fcda99019384e9d4a9bfae34b6bed0d8f807040089040700000000000000000000000000000000000000000000000000000002e1a5cef9bcafa4dc0182a9968ec7d9ae31bff08bcdde139290a3b407040089708787a6a99901038797eee5dddbb185018fbcbbdabefd9834f69b9894a207040089000399d89383f5e99fb50194c78ffbcfaca836be83d3ecd60704008904070003bdd69a9283f5b1d5019bb89cd382b4e437b5f5c4bba80704008900000000000000000000000000000003a188f9f0e4fca69401979ddbd98ff8eb37bbd6e7ebb60704008904070000000000000003b9d2df9ccfded3ba019dbbe7bd98c18e398ccfcae28914f8c3aab807040089000000000000000000000000000000000000039700
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
  have blk11 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,true⟩],277,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk10 (.nil))
      400 757 0x1bbac8a9cab8ff1d851ebf89deda2b925829dfac0e4070400894aa4a48a83d50101ccd5c786efbbc28455aae195d09fbc25a3dbe89fc607040089040704070001f7f89a86c3dfbfeb648ecf94e7a28d28f8bde8ce9a07040089399bb2c5c2af010287efdccca6f181fc6685a7a4edb2a12999fbd6acfb0704008900029c8ace9f8fd6c7fd6bf3a8ddeeb3ed29dcf7b1eabe0704008939a1f583c0850102b6f199f1b4ad95cd72d6e1abd6e8b82bc7a8b281e8070400895e9380adbac70102c7e0d391a1ff958d789ad2c98ad18c2cabe1fb9e8c070400890002d7a0f5b08dbde2dd7cbbe6b289fbc62dd3979ff7f30704008904070002f5b48cc6a18baba201829e83d6f7d4c02eb7d0e9949807040089040707c3bbec8ef90103a0ba8eababdafcb6018cd38fa7fbecdc30a281e9abc20704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce90d790b09b98d055f8e3d9e69ec025c5e6c487fa10fdd381af07040089040704070001fda2d389afc5f7dc66a29785e6e48c29e9968d80db0704008950e7b6e1e8c101028dc683a9e1ec99e6689e9695c8a0c62a8bb08f95be070400890002a298c5a3e784e09c6e9ca7feb486ac2acfe493bf84070400895dca8e8b9fcb0102bdc8f3b5b2a69bda7592b49595efea2cbf9aa2d0ba070400893fb1cf9bfba90102cee6e4b78c97d18c7ae5c1e7bb8ef12da5e8a98ee4070400890002ded1dc9cfcd0e9bc7f92b28fcac88a2ed0eab3f6d40704008904070002fdb7f1ced6de9de0018584bfabead0fd2fb7b8bab4fd0704008904070cefd3c2fb970103a9b4b1b3f0f8eca7018fd6a09caa99a131a6eec9c6b3070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040704070002a6909f87bafddff071deeb91fbded02df6d2eacafe12e48688b307040089000000000000000000000000000000000000000005f200
      (by decide) ⟨138, rfl⟩ (by decide +kernel)
  have blk12 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,true⟩,⟨229,1,true⟩],313,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 428 0x23a4f6b19bbf0101dabda6e0cf97c3a754beb09f96bfff228ed88fe8e2070400890001eb9b95f9d4e5868459abaed9c19ff422c691a4c6890704008950c5b7878cb5010281b3cdd1c4e4e4eb5ef9cadfdeada3248899ad8cd3070400892beba9c9c8d701028fafc8e2d0bbb59463c3d8d686e2e624dbaf8c98ce0704008900029c9abec994a5ace4678788c68597a825e5fe8081f10704008904070002b595e482f3f497ad6beaa6afdff0da26b993df8dec07040089040748cc8cdef0e90102d8e7f5e781ebfdb074ba88858988b627fb9be7d4b60704008904073ffb96fc96e50102f79bc684b0fbc9cb7bbbb4aa9f9fe129a1c7a5ecac0704008900038981e0c18ff185827edbbeb281f2e329d980bac9d40704008900039bb9ddd7b39fca980183ab80edcecd8c2aac9699d5cf0704008937f8a8c3aae30103b0c7dbfdc391f1a40187afe5daa5f4d72b9b88c3909e070400890003c8c180cda3d6ddb1018bbad3f1dd89d62bd2c1d7edc507040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a900
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
  have blk13 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,true⟩,⟨211,1,true⟩],331,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 406 0x4398a480f6d30101edacc185caf9d2c657c6d2a3a1978c21a0c3dba0dc070400894ca483e496810101fa9d94f191f281965be38afaf5a9b721ed9c82c6c707040089000286888a82c6ec98c65f83a5adc3b1dd22ed84c485d007040089040700029d8ab4e9d2fbbff263b6f3b186fba323b9dcebabbc070400890407538f8596acbf0102bdf98ccdb292addd6bb0d5a7fe82e724ecd5c783e20704008904074afcc59ab3a30102d9fdc1eeafe5cfe671ec8cbad8e39e26868695cfb9070400890002eab29beaf2d882bb74ebe0ffa995cc26b996afe8d6070400890002fbb2a989afb888b5798d98a4988a9c2785eed78ec20704008942d5b79bf5d501038eede4d3808bf9c97ce9dba386ccfa27ec8f8bc0fc070400890003a4f89f9fa5c9ce900180cbeaffbda2ff289f9fa5da9a0704008933bf8b8dc6f90103b9f1ffbab7feeef80186acffc3f7bdfc2985bfda8cd4070400890407040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
      (by decide) ⟨165, rfl⟩ (by decide +kernel)
  have blk14 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,true⟩],211,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk11 (.cons blk12 (.cons blk13 (.nil))))
      400 767 0x407004abcffbfe7aae48c28f581afd88aa616ef9eb290e6070400892f84d3b1b5fd014eb495e6bebbc6d829ff82c98cc8ca1788e6bf9db40704008904070058edf0b0fac0cef92da89ce0ae93d61888cf80dcbd0704008904070407006fd7dcf081e596993592b6d4daa7c819eed7f6ce800704008904070407040725e9a69abacd0101879debeb8fdef7db3d9597f2f898ea1beea8f9cc920704008900018f83e6e884b493cb3ebdf9aee194ca1ca1b993e5af070400892ce5b9f3868301019ca0e0d8a8d1b2b0419389f0a4faa81cbb81a0f1fe07040089040704070001bda5a6e7a1f8d9984cb7b8b9eccc961fa0f2d8a2ca070400892a8bb794a7d90101c9bab2c89ea5fbe84df3e3cd85f5921fbabae5af98070400890001d8f1b0ebcedabda652b0b0f7f0a8b61fedcaffc8b607040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070053c7d687e2eb84ba2ce09cf9fea78c18caeb8cd0ae0ddef78ea70704008904070060aefb81de8cbaf43192abada096d41a8cf6d0aac8070400890407040700798fd9bab5aa93cc39d19ce29c9dc71c86b7edceba0704008904070407040715cd9c90d0ab010192d4c09787bba1e242aadf8895bbe71e9bd5d5a0ff0704008900019b8ee4ead4e4b8f243e1e1e4aaa4801ed38ee9fea60704008906a9e7d496850101a9bae5aaeabfe59846d3dbeeeaf8e71eeeebb4acfa07040089040704070001cda4d1efe5ac80e952f2908ceb929421f2fbc5ba8e0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407006b9a90d6d5898cbe35b2af93e0d49a1b9da0dbd5be0ebb8bc4a9070400890407040700018e8adae09695d1dc438e84918af8dd1ff7b9d1f19a0fc5aa95ac0704008904070407040700000000000000000000000000000000000000000000000000000000000000000000000000000000000005fc00
      (by decide) ⟨105, rfl⟩ (by decide +kernel)
  have blk15 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,true⟩,⟨199,1,true⟩],337,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0x30a6a79bb5950101ec90f2a5bdc1899856cdacbe94aded1ff98fa6e598070400890001f7a6bca8e8c68b8859d68df2c298d620f1de9c889007040089040700028d82ead8e7d5daf45de9fc87a182a921ba8dc8e9f10704008904073986f48bcfab0102ac84c6bca7d6cdfb65aab3bfa1a9dd22e2fc86cdff07040089040747ffad98f9df0102c6bee9dfd9d6fece6bb79cc5d4baf023f3dae091c2070400890002d5fd98dc89f280e16ea1a2ddc3ace624a3faa8d2d8070400890002e682dbaad7c8b1f372a3fd9df3ddd124eca9d5b4ba07040089040700038d9d8980d1c0eed079accfddfdb3f025fd88aef7fc0704008924b2ceb680ed0103a0ffe0d9f3c5aae27ee4a186adbbd626ddc7bffaa90704008904070286a1d1e5810103c686879ffcb78eb401869cb2cfe7a5ed27eea699bdec07040089040717f4c88ca50103e4a98790c2aee6ad018bf89bbea2e3ce28e6d9898f8a0c87f290a30704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨168, rfl⟩ (by decide +kernel)
  have blk16 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,true⟩,⟨199,1,true⟩],227,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk15 (.nil))
      400 407 0x46a3fce4afbf8edc26cdffaac0c5e815caab9ce4f3070400891e88b5c588c10149fee6f5e2e1a0f827d09db4f382a215e2bb8185be0704008904070053ed93fb8db8dca72ae1bdd7e291d816db89f6a8b607040089040704070069b2b4beb4e1eda232939da183d8f218b497fccdda07040089040704070407339ea884f9d1017fcedea395a1b18139dc938fba81c21aa5b5e793ca07040089000186fcbdbbcee9a5b13afbb3e0b0b4fc1ad5d5afd4e00704008913fd91fce3bf010193ba88a1a7b2bb953dbda8c6cbd0d21aede593f5ab07040089040704070001b2d0b4e1caabe9b84890a8d7edc8981dbfc28fbdc7070400893ed4fce9c0cd0101be8de58da8afcc9249c285ebd098ca1dd7d1f3de92070400890001ccd5c2e29ffe8ce84ddeb2b6e583b81e87f1bc9fa80704008907dbc49ad0cf0101dffd8dfdcf87c6ae52cfacd0a388a61fb0dffa83b607040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨113, rfl⟩ (by decide +kernel)
  have blk17 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],173,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk1 (.cons blk3 (.cons blk4 (.cons blk9 (.cons blk14 (.cons blk16 (.nil)))))))
      400 424 0x1ed59d9cebeaade614aba1a7d88c940dd0cbf7dff009d1dfb6a106f29dcd0704008904070407002d9ab8ff8ff195ba1bb6a1ae96fdd411d1edca8af40bbb84a39007ccfa990704008904070ae3c9b7d4a7013e82b6999db6d9e922fca5a9edd1821489acfae09a070400890407000000000000000000000000000000000000040700000407005ba2e880aadae6ed30f0f3d7bcf3831aeda2b7dfc20f81a2abb80704008904070069a1b99b83b2d5f435d6f5f4a4b4ac1cc1a4ccd0f70704008904070407000184a6d2e785ba80c33efa8fce87ad981ed1e9b686be070400890407040704072294faaf96890101a09992d28281ce9e48bab4e0e69ce02180d2ab97a8070400890001a9b7a9a783aeb5ce4a82a9d1a29df021bd9ac2cdf107040089000000000000000000000000000000000000000000000000000000000000000000000000040700758ccbbcaa91e3b93aa99195caa3de1ddef5f1c0f20fe5f7b8c607040089040704070000000000000000000000000000000000000000000000000000040700000000000000000000000000000000000000000000000000000000000003a500
      (by decide) ⟨86, rfl⟩ (by decide +kernel)
  have blk18 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],331,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 584 0x5dc9909087d30102cb81c7fcb3a1ef9079b3c6e3968d922ce495d78f92070400890002dad5c6cdfcf6fea07dda9096bcc3e42e8d9ffcc0dd0704008904070002f98f8b81d58dfbd10183c3d8cbf59cf62ef2d9acc4f00704008904073cebf380d7ed0103a4cbeea6b0acd094018e868493dbd2a230dfb4c7a3f207040089040769f7b6c19ed90103c9d6e1e6a1be9aaf0196cccbcedda3f532aaa7a7ac98070400890003dfb1d4c8bb95bafe019ac88eaf9cb6cf32edf89cd9d0070400890003f5f0a69f97c6dcdc01a099d0eafef39033d3b1ccdde30704008900000000000000000000000000000000000000000000000000000000000000000000000000000002e0f583a3d2bba6b47ffc82d1e8fb822ef7c99c96ac0704008904070002fff4e48089a0bca80185f382b8c3b3b52fdeecc6898507040089040749bcb5c2a1bf0103ac95e8bdf4efe7ef0190cdceedb2cef931cfe9d2bfab0704008904072ed6da83d4a30103d1f69f84a4daeec20199a7f2c2c7fbd4339eb0a6a4de070400890003e8839aaddbd6b2cd019dacc7d8c9b48233e39d97c6c4070400890000000000000000000000000000000000000000000000000000000000000002f5db98db938ce2e601859fb8f8f686d630a8b4c7b3ed11dc9acea00704008904070003a6b286dcfefeb4fc0190f9bfde838ae232c6fce2aeb3128399cbac0704008904070407418dc8cef39d0103fb93d19ab4ea939e01a6f0b585ddb2b037e2dda0ffb907040089000000000000000000000000000000000000000000000000000000000000000004c500
      (by decide) ⟨165, rfl⟩ (by decide +kernel)
  have blk19 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],307,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk18 (.nil))
      400 405 0x4070001f8f196adc8d8d79a609fb282f6cce826eeb28a88a60ff2a0dfda0704008900028fb380f498f4b8c3678ad1d09bd8d327eebad1a5b007040089088d87cbdb0102a980b6ca9a9cded76dc7acecc39bf629ceb096fec60704008914f9c4b4dad90102b98fbab288b9dfb372ebd0bbb8a3ea2aaeabd9b786070400890002c7f790ccfcaa85e376f4b8e4b79e8c2bcea49dbff10704008904070002e4de8086b8d6b9cc7cb5db868ad9b62cae9fdff8b20704008904075f8bf899f3e701038dedffdfe2e389800186afa486d6dc9a2e8e95a5d1c807040089040716dcd7abdfab0103b0f8aa8c97e89df7018ebad6f39d9cd82fce8caac2c8070400890003c5bd8398d9d2d48e01929ae2b395beb6308e89ac92f3070400890003dae08997bade83980197c5a58afff59230ee84eecbb307040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aaf9cec9b2fdfede6ea3a2c296bfb629f1a58580c610999fdce6070400890000000000000000000000000000039200
      (by decide) ⟨153, rfl⟩ (by decide +kernel)
  have blk20 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩,⟨283,1,true⟩],317,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 431 0x1f5c6dee8d7d1c99e5da28af985c7ce2488c599c584070400894f91f5cb92f901028cdc86918ac1efba638ff0c79ccbf625d391a6e9e6070400891aefbdffa78301029ba6ceb696b6efee67f3e0cec6c9d426a9fb87f9c7070400890002a8d9e1a0d0d4bcfe6bcafcbbd989f927bad5ff93e80704008904070002c2e1c38eb3f9f69870c989e783e8f82891bfe0a3c907040089040739f9b1eab0bd0102e7fc9cea8c9392b679c9aec6a3ece429dc8bedc8ab07040089040722a2f1f7d8e9010387daf7f687d8f99a0180f294b087e5fc2b89dfafe7ed0704008900039aa5a69eb78dfe800184a4c3e4b4cbb62bc3d0c5f2ae070400890003adc583b5a084edfe01898e86eb81cde92c9abaa7828e0704008961b5babc89ff0103c3c9e6a3d19c8fda018da9c7e0cbbef62d8e9cd39790070400890003dcc9ebe1f0d6e1a80191cbb495acc0af2dc88de9a1d00704008909e2bbdef30103f1ebb8dbf8c0d1e30197aeaccde8b88f2e9ed3f1f2880ebca5c2ce070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ac00
      (by decide) ⟨158, rfl⟩ (by decide +kernel)
  have blk21 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩,⟨277,1,true⟩],317,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 430 0x1f0b18b99cacaccc95ba6e39ae7c49923a7addb98950704008910d0fe9fb0f701028787fcb8ede2f2e86184e4bfe1d5c324edd7f6e5d30704008936c2d5f9d9cd010295ab9f9db2e9bff965dbe3ebfcd19c25c2d7de86ee070400890002a2baa4cafb9094e969a98a80acd2dc26d0acdfbe9a0704008904070002bbfbea8fffe7b5c16e99dffab5d2b827a5acc6dfb407040089040725b8859ea6f30102e0b2a2d2c7cffada7781e3ecccf08c28ebd6e2acf207040089040714dfd69dbd870102ffbbbad884bca5887e96edbc9d8e9d2a95d6b0efa807040089000391d3e0b996cd86b00181c08abb87ce832aceabcb85b9070400890003a4bfcf88818cd09201869ccdcb81f9942ba3abb2a6d407040089069fe891fb910103ba8981a7e2839df6018aace0e6c9eeec2c94d5e6d2f7070400890003d2c5d899c497e8da018ec38eb5cfe5862ccdab80e98907040089068abbfce9e50103e9e1fdf2b19eb4df0194f491cd84f7f32dbed5b595ac07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ab00
      (by decide) ⟨158, rfl⟩ (by decide +kernel)
  have blk22 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩,⟨229,1,true⟩],353,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x285cea29cded3b0885b9f9195c49eba20c492fabe8e0704008904070589f1aab3c30102a3e2d196a3b6bcfc62c58e9f958ace21e8ae88d1ac0704008904070adacccbfb970102bdbfd0e7ead783f368bcb69dc7d0a422f58eb9aafc070400890002ccc7b28f92c5c9b26b9cbff09fe2ea23a483f49e97070400890002dc94ac9e89cae1b46f9183cb84d3ee23eab48ccaff0704008941b985f792810102ee82d9c8e8bc8fd872c6a996bcee9724c89f82b1b507040089000382a4bbd6e0a0a3e57680e0b7ea8aba24f794bda4d0070400890181a0d08a95010395c1b8bef488f1867ba59d849d9ada25d4ffb38b860704008904074bacd99399c90103b9c58e9cf193bc930182c391c18085de26e1dfe3e4d6070400890407040704070003fedcd384a6e8ba8b018f868890f1f8ea28e3e5e7deaa0704008915d7f0ad8d01049188ba828eb2fcaf0192f389dcbeee9a2992c0f3c4a40bddaedce40704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have blk23 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩,⟨229,1,true⟩],239,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk22 (.nil))
      400 409 0x51c5be829ff7b8c829cad9e1c3e597168affabead007040089040704070066bee4c5afe588dc30e2b2d994ae9617de8ff4f1890704008904070407040701ac8e9bcb99017c8ce1b4e5f0d7d23890d09f8eefc719c8db9bb18f07040089000183a0c8868793e98239abbfaee2ae9b19f7d0d6a4aa0704008917cb8eafc2f701018fb291df98d585923be4c58db687f61a8f8bb3ddf807040089040704070001addac8d9acf2e88d4691ffbcdae7d71cd7c1d084b4070400891d97eb8087f50101b8efbc85a9d087b647bee9fcd2ce8f1ceefcadbe81070400890001c783eea0e292e7a74bcca5a8f7a8f71d9df1e8b19c070400890ca1d8a0e1870101d9e7aef787eb8dd350ac84848aa2aa1ec28cf6c4ba0704008930f5bdeb84fd0101e5d0a5d795fec0d7549bfdd7ad8dde1f88bd8ef1a2070400890001f0bebf9dceedd3c75799f6a5c998f01ffde2e291a5070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
  have blk24 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],227,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk19 (.cons blk20 (.cons blk21 (.cons blk23 (.nil)))))
      400 424 0x46dab89495dbb5e625ef8cb3c0d39c14e6e49a8cb60bd0af88b60704008904070000000000000407005adbaed7f1fad0f22d978be685faa9178592e1f7e60c9ead82cd070400890407040700789d99e9f4a395de38e4d9d4c0aee91b82db99bad80d93a9f9f00704008904070407040700019ec3a69afdf7fc8045a0bad0e7f8fd1fa9aeefd0f6070400891de6c5c3a0e70101ad97d5b8b4d499f8489ac5e7fecdcf1fc5d9bcdbfe07040089040704070001d1e6abbab9afd08254dbb2a0bdf6f922d2adf3f6fa0704008916eabb8ce3c50101dfa490bbd8aa958f56ac91998287e422eed8c1828307040089000000000000000000000000000000000000000000000001aeb694f5ed85eedc48dcd0b7e7b5db1fe2c8dae49a0eafa5ee9f07040089040704070001d6a7e7e6caf79d8056c4c8ccfaa8ee23b1dbb8b5a3070400894eaf8ae2848b0101e48adb82be95b6ea5899e68cc7fefe23ced483bac40704008900000000000000000000000000000000040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a500
      (by decide) ⟨113, rfl⟩ (by decide +kernel)
  have blk25 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩,⟨211,1,true⟩],353,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 425 0x1f19d97a1c29bee82549193cfd9dafb1dffd9adf1cf07040089040719d7c4d292f501028d84e2cfd5ecf5e95aeeae929094c71f978ee6ff810704008904073caddcf287c10102a4e1998de18187bc60aac1c287c9862098f3bcc1ac070400890002b2d2e0dfb182e2c362ef93f498ead020c49583d7ba070400890002c1848f96ace287f166bcd7eb85d5ef218587aeb8d00704008949c18fd9f6e70102d1c0aad59af1baad69cff4a8b7fdf821dbcabce4ec070400890002e49880fddae3b9fa6ce7ef98d3f8be2286ec83fafa070400891fd9fbe3def30102f5f59ebbcd90e7d471d7d1a8f6a7e022ddaf92a79707040089040704070407040704070003d6f794a9f4bceba60183f3b8b1eaa4d025cd8cafa3900704008904073ab4cdd9fce30103f9a3abe0e9e0a6d5018bd88184f6e7bb26e4c1e8b0c20704008917c7f1bdbb010482889686ebede0ae018cf3958fa793f626f9fbaad4ac0ae8b1e5c10704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a600
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have blk26 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩,⟨211,1,true⟩],239,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk25 (.nil))
      400 408 0x4b989eadf38c9ebd26abfd8fe0f8ba14aedd81bbb80704008904070407005ec0cff7bedebdcc2cfc81efca8dc415f1b481def80704008904070407040714c0a4f0a98f0172b78bc085ecdaa333e0eac28795c817c9dbe5cdc007040089007983c4de9acea1f334efd19280a29617f4fdace3ce0704008921acb0adc5e10101849c88adde95adab3790a4ebbaede4188ace90aed507040089040704070001a09693d4f89c819240d6bcb7a5d1fa1ab9b982c9b9070400893ba8cd8387930101aabbdcb0f88ea2a441f5eba280e8c01acf89e694c0070400890001b7c2f3b3bafdf1aa45daae8e9d9eda1afaabadaace0704008935f5edc7e4d10101c8eb91eeb1ce97dc4a8adfedd9bf901c91e0e6b880070400892194dc8fd8cb0101d3de988ceb96b0fa4dd487afcfa4b71cd2d3919996070400890001dde0899ccea0db8a50b49ef3c3f3981dbee78390ba070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039500
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
  have blk27 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩,⟨199,1,true⟩],353,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 426 0x1e3d1e5a4d9f6ecd44fb2bff6bdadfc1ca7b2fae9a50704008904071ddcc5e690990101fdf0eea0cce6c6b255df98dee29b981db6a4d0c88f07040089040717eef4d5010294a29ed1dac7df965af3f3dab299c81eb0e1bed0a1070400890002a1afd594f080f3a45da6a1a1beefea1ed9cb8dfdd2070400890002aef9a6bbeef1cc9a60d9e5ab86acc51f96e9c581da0704008904070002d08fd9ed81e5c8dc66d7a3d99ac1eb2091a6b389ec0704008939a7e185ddef0102e0ed8d8eddebb6de6ba3f496dcb0ba20e2f9d1e4cd07040089040732f79cf2adcb01038099f585eeaca5e671c9cac0ff9bc821ddb6bfecdf070400890407040704070003bcb3bfedd2f58c8e7cbcadf2bac1ea23bdfbb4a6aa0704008904070df3f18dc19f0103dce884e6edd3e7930183e8e4ed94d1e124cced8a859407040089040742f681a7def90103fa9f829287a8c7f90187a3e7feb4dd90258a8bc1899d0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a700
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have blk28 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩,⟨199,1,true⟩],239,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk27 (.nil))
      400 407 0x46fa89a0aac4e2b62497bfaec9dad2139bf0e59bfd070400890407040700599797c3c8da8bc12ab7e1a998cd8e14d3cc8aa898070400890407040704071e8786acd8bb016bfdfcf29b94dc8430ebd1aed7aef2169fdc978b8a0704008900729aed98fcf59d9431f2b2a9beefbe16c8c5e6b8bb0704008930bba0bceff5017ce2d7b7b795c8913482e4d4e8dcae16dcface8f930704008904070407000197939afcd58ce7943d848fdeacee9218faddf9cce70704008910fbfcbfeb8f0101a0eec7a3acb7deee3e9ac1baf4fa8a198f92e1a3c0070400890001ad97cc95a0eff88241e3ded1e197f219b7fcb0d0f0070400893a9feab488a50101bdc2febdf8909eb645f4c7dee3d2aa1ac6ee86afda0704008905b7af80c1a70101c7e7b9dba3fbd19249a48deabbb3c81b848cbdb3e3070400890001d1a18ff1a3988ae24bf0b9fceb84dd1bea94c3e59c070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
  have blk29 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩,⟨193,1,true⟩],367,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0x12e6d9fad0af0101f6a6f48988a3aed65397ce858b9ec01cc5efc5acd607040089040724c0a4a8f3d301028c82e1b3d7ab8b845898cce6c7c1e91dbcd8bfd7dc07040089000298de8fafcfbffbd45ac1e7f891f2b71de4a69390dd070400890002a5f3f28ecff9aeae5de8ac8b86d7f01e9fdad0a6a0070400891aeb99fac4a50102b4fdfbe1cda6e58260d9bfbab38dd81eeef5f798a3070400890002c68bc6a4d5a6d08e63cefdf9bde6c21f96c3cad1a50704008947e59bc7fa890102d6a984b8a698dea3688a85cdcfb4e71fe5def1c3a807040089040748858fd8ac8d0102f4de89ce87b1a1a96e97d5f498d39020dcc7ebeeae070400890407040704070003af91d5cfc2919cc178e0e8d2e2d0b722b6b2f6e7f707040089040730e5fda991d90103cecab1a9efcdc7b27ff196e1a3c6f423c182daefbd0704008904072ca1f1e797cf0103eb90f78aa5f3aec401839efdacdaa5e123fcb7988580070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨183, rfl⟩ (by decide +kernel)
  have blk30 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩,⟨193,1,true⟩],257,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk29 (.nil))
      400 404 0x56c2bba9cdd7f2bc2995d185ffecf31484d88ecce7070400890407040704072ce2a4e0d89d0168e1b5cba5e8dcf42fb184e4ffbbc815cadcafe9f007040089006ee6c1b6ae88dae430b3e2f59e969115f2aa83a2f20704008913828f8ad2b3017985fefca3d5d5c432bc84c9bfd3d3168690ecffb20704008904070407000192d1ded0c3c59a963b9af9b1f0bc9d189bb0b58ebe070400890fa6a2a7a6e901019c87fcdcc6ccbd933cacecc7af82f018af979eeaff070400890001a881f8c693e8fbad3fe8b6f3c394bd18d6e4f2a4810704008909fec2eacd830101b7eef4e5dbb1a1e443e9bbd7a8dbf719e1b4d6abc70704008927a0f1e9ca910101c1ec8ac2c0aea19d478c9187f1bb901a9ce993c18a070400890001cb81d39bcdd3e2cd49cec7c1becdc01affeba48fce0704008904070001dcec8ca6a5e4abfd4d839689ef97bc1bbb9fe1a59007040089040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)
  have blk31 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],193,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk24 (.cons blk26 (.cons blk28 (.cons blk30 (.nil)))))
      400 411 0x40718bbca9ed597012cd49795adf3aa9719d184d883b1c40fc6b294d28e0704008906c1fdcdc4fb0132f4dfed92b48cfc1cdad29f8c898810bd9b8efd940704008904070039d8f4d287fc8eca1fd8f99af9f8ad11dbd1dce19a0704008914abaeeee9cd013cdedaa3cfd2afd620c3edf8a6afa811efb8c6bddb0704008904070044eafed9c6a184b2238da0bdfe8bdd12d2bad78ca007040089040704070000000000000000000000000000000000000000000000000000000000000000000000000407038ca5beeced0134bd9fcdcad1c4bc1dcbd9b7cbadb210fe8db9dea9070400890407003bbc8f9cbd80828020d5e1f496c38212a1b3f793eb0704008928a083a0d48b013ecdf3f381a39dd421c3fbd4cff99212b5e8deeac407040089040700000000000000000000000000000000000000000407003f82c4b1a787e8ee22cfb3a6cfd8aa13acf8abf98d070400892cf089e38e9f0142aca791e4c4f9d223c4978da38ce813c2c98fc494070400890407000000000000000000000000000000000407000000000000000000000000000000000000039800
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
  have blk32 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩],337,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 410 0x2d48ad1facee1c0877ba8bdd0adfbba2d9d93a6d2900704008904070002f1fa91e19998c193018183f1a29fe7862e80d682f8b60704008904076580ec9eba8101039ccd9ae3dfb89dcc018bacd3ac9489c22fe8f1daa7900704008904070fe69ede999d0103c0fdf8d0a0ed96fa0193deb5c1c8abe731aff792f3de070400890003d6a486dbfaffebee0197d0a6a3ba84b931f2a3d0b7f7070400890f85fcdcef0103e9e6bacba9d9bde2019cac998afabd8d32b4a5e088c210cb8fb184070400890000000000000000000000000000000000000000000000000000000000000002e8908ace86fcb2d50180b3afd1d5c7e52ec7c8e0aace1189dfa29b07040089040700039784b4e985f396bf018bd6fb9196a2da30dbdbb6bc8811afa8e690070400890407040726efc6fcd10103e68fe0bbcdf782d4019ffad3ddd39cf935bada92cccc1286ff84ca0704008900000000040718cdf8cdad01048de2bba28edc959c01a9c29fae92a4e537e3e49390ee12d2928cb20704008900000000000000000000000000000000000000000000000000000000039700
      (by decide) ⟨168, rfl⟩ (by decide +kernel)
  have blk33 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩,⟨283,1,true⟩],317,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x1eccffdc3a1adde9e59f08591c987ee22e0d8cdf9b70704008908dd90bbcdc7010282f9bd89e8facd815fc2c9b7d191c524a3f5f4bbd50704008921bbb18fa6bd0102918096e998bd8fce649099fce2bbe824f7cbce8ef40704008900029df4fbee94d59abe67d6a4f7dbfdc22683858e99d30704008904070002b783b9e7f9e5eea36cbd98d9a2bac426d6dae7ecf20704008904070ecdc59aa2830102daf0ff8ec4e59a867593cb81efb0d82899f88eaf90070400890407559987a1dfd70102f9bbffb2e591d3a17c9aa9a1bf9cbf29c1a3c1d5ce0704008900038baff1b0c784e1bc7fbcf39ceff28529f987a88d8e0704008900039df684ffcd8e9abe01848ffcbeb7f2d22accdd81e0ad0704008958be8ea981c10103b394a0dec5b49ae2018897eedaa6cfc52bbca4cecfac070400890003cb9ff9fdce828c93018ca5eef1c2f48c2bf488b586eb070400890dd3da96cd0103dfded6c2f8a899d80191edfba5d7adac2cc7bcc9eab30df8f9cdee070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa00
      (by decide) ⟨158, rfl⟩ (by decide +kernel)
  have blk34 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩],283,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk32 (.cons blk33 (.nil)))
      400 441 0x40704070001cec2b8dfd0b4a4bb53b1ec8eb1b6ce228d82f4a69807040089040700000000000000000000000000000000040704070001efeafb81fed1a2a25cdfc099c2afd325b9c590ae950fa8a68ae20704008904070002a08ab4f2fdf490de6aa28bb2f3878528aeafd0bdf50fcdefced6070400892a99c0a9cded0102befd8d80f7c9c8ac74fec8fec190aa2b93e1b0c1a9070400890002ce889ddce4e0919c7991909bebfbd72cb6d8eb84de0704008904070002ebb487feb292f0ea7edfcafdd8fec62d98ba8e93cb0704008904071fddf5d992d3010395a6c2afcea0e4a80188f0fd8b81e39a2efcc7e08bc90704008904073fcaa7fbd1e70103b984eb948bffba8c01918fdee8d5c6c630c08aa6a9a3070400890003cdfad9d791d5dcbe0194f8e7dbce9eec3181a0bdddec070400890003e3d0d6ffe383f3e0019ab08cb9b195ab31e381e0ecd80704008907ff9da5e4b10103fcb8d586cd8ef4c4019f8fc5bf8bf6f032e5ae8fd5ea07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b600
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk35 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩,⟨277,1,true⟩],337,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x299eb9f5d8f301028ba0c8869ccbc8c26282b48cc6d19f249488f1e8ce07040089000297f2c7d0aad3ebd265bef7c399fde0259ccad2cca20704008904070002b0bdb08592e09dfa6a98f2b4dbd28325eebef38887070400890407079bfcf9decd0102d3caa6dab3cde0e172d7f4e0dd8aaf27adce9493c9070400890407298e8399f2b90102f1c2f1f6d0a3f6b479cbd2c8ccb79e28d1b6d58b940704008900038386c4abdddad28b7ce5b4d5848cb829888495b382070400890003959adadfcaafbfa90181abfabf88dea729d9f8b5eee8070400893383aae1a1af0103a9ffda99c4b8efc50185a8f3edd9fad02ac793b6bec4070400890003c1cabea9edead1e20189abeadbcd9eb62afde0f6e6b20704008925dac4c5a4db0103d7fadbe097e5b7dc018fbf93d7f69ac82beafbf7b68f07040089040728e0fa94bce7010481f286fb94ab9ac60197f4e499e1f99f2d8ee4b8adda07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨168, rfl⟩ (by decide +kernel)
  have blk36 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩,⟨229,1,true⟩],353,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 418 0x1fc8ce1eedab39bb457f6c090a58e811facdfcce1ae0704008904073fa2d79fb9fd01029994e3b9aa9296bf5efac2d7cad7ed20cafec2b7900704008904071098bd889ca90102b1fa8695a9b68fc864d69d81b68d9821d2cff0b7bf070400890002c0bbdc859389d78967a9c096a5dfd221ffeaffe2a4070400890002cfc088dfb4b9e6876b8beac48fbbce22c3d3d6e2bc0704008914c6a4acd2bf0102e0dba5f1bcde95e36eb19d88f4d3a4239e89f5b886070400890002f49ee18becaefed671dbc9ac9ff18123cba584e2ec070400892ec3e8d6dcab010386e2a1899ee083b676e7b9e581dfe224a5dba3b8b607040089040740bfe2e09ef70103a9bea18aacbaa6a87de3d9a69ea4dd25adacd1b8e5070400890407040704070003ec93ea93e5b8dcb00189ecaca684a9d227a681e5e49207040089040703e6d3b5b301048ddd8fec959cfdd60191abdbbbbdfecc28adbab7f8e10ba6e3ead7070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have blk37 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩],229,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk34 (.cons blk35 (.cons blk36 (.nil))))
      400 712 0x407004ec9fecf93c084f32889969f97dba415a49ad7ddeb07040089040704070062e1e6e1958ab9df2effb78ac5fea616efd4dcdeb20704008904070407040736f4a1eafda70177cb9ba192aec8e9368bb3d6f3f9f418d1dca9b4ac07040089007ebddbf1f7d0bfb937a0d28abab0a018fef7b8df91070400892290b7bdf4c901018a96e7b6bbbfd8aa39cea6f9f8a4c61995c580b4c407040089040704070001a7b293d4eeb496ae43cbc8f9bdf8e41bd282ebe0880704008904070001bfe5ccdbe4e8e19448ecbd85cef7c41c95ebc2e0a007040089238984bdbeb90101d1f1dbfec8b995e84db68fbec6a0921db48ab8b6820704008910bf83ffadc30101dda3d1eebdbf8fe45194858ae7fcdd1df7f38fb699070400890001e7dfa5e1dac8f4f454848c9f89ffcb1ee8f6f5e19607040089040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070057b59b8baaf7dec92bc4eb908db5921699f6affed50be5b3dbee07040089040704070073edd9d2a0d989de36dcb7c8b1b9d21a84fbc1afe40cd690a7cb07040089040704070407000198e1c5b4a88ce4bb42de94db80bdbe1e97cbedbac60704008910e1d891fed90101a6f1d8a8dc8cabc345cac0abd4d6ec1eb2f2cdcebd07040089040704070001ca95fbdeb7a686ba51d192efcfa1c221b1918fe5c10704008904070001e7d2b0feeffbb3f257fdeef3e694a2228385b0a1a6070400894cc59db6a6c90101fdbfdcfaacbab8d45dc198aa9784f823c294d1ace8070400890000000000000000000000000000000000000000000000000000000000000001a88abaf0c681ccdf468a99b181a0e01ecedcac90a10decb6b79c07040089000000000000000000000000000000000000000000000000000000000000000000000000000005c500
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
  have blk38 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩,⟨211,1,true⟩],347,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 415 0x1d5d889889cc4e8b14dbe8481c480a41cb5c7c2f9820704008904070001e8bac4c6a5a2aab95189cda2d0d4c01cf48beeb2ec07040089040702e3e3bebbcb010283a0da9cf6cbead257c7bff493e4f41e8680d3e4ba07040089040734d5e1d8bcff01029a8edde0eaecf9805cea98f6ddddb51f8389aad890070400890002a7bfd4f6d78ba8f85fa384bee2aeeb1face1c7d481070400890002b5ae89ffac9dd4ca62dfe4c681fecc1feba5f38dec070400892cd0a7b7d8d90102c59dd2a2b9ec948e65e4acc38ed4c420bed6ad85cf070400890002d79eae90cbe8cfc268edbceabeeffe20e8aeca81c10704008902d7f8a4c6cd0102e8a98b88d1adffe76dc6c889f689db21bbdf83f9a407040089040704070407040704070003c5e7c2acfac4da957f8dcbb8c8b4eb249e8cfa96ab070400890fffbae4850103d68decf6a58cfe9c0182c3dabfb1b9de24c7cfb3d2ba0ab6879efa0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨173, rfl⟩ (by decide +kernel)
  have blk39 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩,⟨211,1,true⟩],227,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk38 (.nil))
      400 411 0x3cdd9efb9a9ab6ce21aea3d8819b9112d2f0ddf4ae070400891aa2c984eda1013ff7c49ab8fa83ea229ee881a7cdd412e7dcecb2a70704008904070048baa7c6f1cec7fe24f9c3ccb7f38113cff9b4e8840704008904070407005b88e6f8fe90abf02baadddbada1f7158bc6b795c30704008904070407040733bbe183fab1016ea2c5849dbca19831effb858a94f416dbffc880fc070400890074d0a4a985b9f1c832f9c98ca08ba51785d7e4fcee0704008931dcf5e5eedf017fb4dd8bcfa2f990358fddb7a5d1d7179ac3f3bae6070400890407040700019aacdcd1a389bcaa3ea9bd9d97b9c119beadbe9e820704008904070001b0ece78ed0d1e2914395faaca69ce119fcf1e9d7ed070400891793c2ede7ef0101c1c4bbd092f8d8e047b1fc9697faab1b8ee6cf89bb070400890593b2b1c8f50101cc84e5c5c9eabac14aead3ba94bd841bcdaafac3a60704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨113, rfl⟩ (by decide +kernel)
  have blk40 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩,⟨199,1,true⟩],353,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x1dbaeb180d79789e74cc180d9c383c01ba3d484e9960704008904072fccb7dfa0a70101f4d3a9b4d49cf88a52d093b1ef98a41cadacdfadac0704008904071be5c58ac9eb01028a9cc2e8c191bfa557ccebc4f892f31da3afd1c39a07040089000296ecfaed84b78a9859f487af8ae3d11dcadba29fea070400890002a3f7b5bfa6e09ea25d97e0c7a3d5f61e85dcdbaae10704008904070002c3f3b6e98bb9dadf62f9b4bed3c4d01efbdfcdc0cf070400892ca5be9cd5d10102d482fcb2f38cd2dd67b0d1cd98fb811fcab6eef9ee0704008904070cc3c8bdc3f50102f29df1b3ebc3ddd66db982be83fff420c0b9e18fdc070400890407040704070003ac9fa7e8b3a283ae77f98aefcb91d12298e9dd8d910704008904074ea292948aa10103cbbd82a3ab9ffca87f83a9a2aff2da23a2c2b7d1a707040089040715e094ffe90103e5dcae8adbd2848c0181e5f4a1eea29923c9da9fe0e809eaf49792070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa00
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have blk41 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩,⟨199,1,true⟩],229,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk40 (.nil))
      400 418 0x1ed8aef79db5013caac3a5d496e9e720a7f4f4c8f7a911e08bbeb1f80704008904070044afedc1b0adca8622ef8cbff882ea12c2b8c899be07040089040704070055f891de99bef7fa28f2a2919ce4ad13f3bcf3baa40704008904070407040705c29ea9b185016887b69bcfc5b1b82f88aacec3d1c915b8978789b107040089006e87a9f8b9aae8a8308a98b88ec7fe15dfc2d7e680070400891ef5c0b99ecb01789e80ef878fe4aa3290d78aeec58d15f398c094a80704008904070407000191d3e2cef0ed80a73ae88adfd38faa1886c9f59cd40704008904070001a6f1ce85eded8dba3fb1cdf0e0b5ca18c1cbaea7cb0704008937b3a7af9e9b0101b6d0fbb199f8b08543af99fba3e19119cba488ebe1070400892985f199ae990101c0c5c7ffd287acaa46cf87d9dce7f41a86a5c1f6d8070400890001c9d3a0ccc8c28ada498fa998c080de1ae8d2cbde9f0704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
  have blk42 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩,⟨193,1,true⟩],379,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 415 0x17a38f9591ed010282a3b5acaca3e2b854fe94ec85add21cb3c2e4f8e00704008900028ec3cde89b8cfae7579cc8e79efe841cd9d88fc5de0704008900029b9c8b9fa481c38d5ab3dec7f4c1cb1d92f88fb99c070400890bcafeebf29b0102a9dffed3b6fa92b95d97bbfda8d5e41ddfa2e4d398070400890002ba9dfb95aba2a0ae5fffb0a8ddeefa1e85b88fa096070400892da7c6dd8eb70102c9eff58883fbfc9864a5d6aeeab3d41ed1e2e4ba93070400890407049ba58bf6b30102e797b4d5dec5cf926a96f18fcbc5ab1fc4a2e4a18e0704008904070407040700039fbb9ac68fd0d7fa74aeeacb8cc0842196988ec8c40704008904071fb4e88feee70103bde1cbfce3a1a9897b9e82e0fce0c7229be2e3d5fe07040089040738b2cfb2cbf10103d9a3a287d9eeadf87ebc9991a58dda22d582e3c9bc070400890faffcd9df0103efd3a3c3f2e9d2a90182a383e8ebfda122e7facddc9609c5aad39d070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨189, rfl⟩ (by decide +kernel)
  have blk43 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩,⟨193,1,true⟩],257,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk42 (.nil))
      400 416 0x53afe790e7969e8027d684ac94c5c813a7b891ccd40704008904070407040705c3efa8f2a30164f9eee7a8c9f9c72dd4c2b3a0aff414e6a2e6cdcc07040089006ae2ece093a3a3d72ed2c08e85e6aa158cb8919aca0704008908bb88c1e38d0174d2d2e0e38699f730d193f4d2fee8159fc2e6c189070400890407040700018da7a5cdd7dee2a63987b1c0f0fa9e17aad890dbfd0704008904070001a1f481c1bcbae38e3dbfb7d2fdc1fe17e3f890cfba0704008935e1a1c9c0bd0101b1979ba1ddb89bd841ade8ede9d4c418e9c2e5dcf40704008921f0c0bac2af0101bae5f99cd695e59e44c1a1e9c0fdab19a2e2e5d0b2070400890001c3d0ecaedec0dbee46f7fbe3fe80fc1a82989090ee0704008904070001d4e8a79df091b9be4a9cdab4fc9aff1abbb89084ab07040089040739cadaf883910101edacd180c385bee55094bd90dcf1fb1bc182e591e5070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
      (by decide) ⟨128, rfl⟩ (by decide +kernel)
  have blk44 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩],173,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk37 (.cons blk39 (.cons blk41 (.cons blk43 (.nil)))))
      400 410 0x19a2a5b9d2a8d99a10f7bdfab392c60bfce79beeb408c88af0ef0704008904070407002289979ed7e280da15f597a7d6d7bb0e9ed482b1e709b8e7bccc07040089040719809fdab2a9012b84abefc3d696a418d9ded19e9df70efe82e7f0ad070400890fd1ddc284c5013187e6e5e5f3d5bf1bd584b2d192b40ff0c2e7d7a80704008904070037ccb3a4ac86a3f21ec5b898ae968e118998928ba10704008909f7a0b6e8f3013ac482eba1e59ce61facbbae99cc94119ca2e7b1e00704008904070042aad0becfdd8b8921e9f0f9d88ade11fbd891f29c0704008904070407000000000000000000000000000000000000000000000000000000000000000000000000040708b284a7bdd30132c981beba8a8d801cc1fdbaaaf38910af879391920704008904070039a7acc1a68cffbb1fbddc82f4c2ba11ccb5d683d00704008900000000000000000000000004070000000000000407004491b296d38bbfd524beefbf818f9f1485fcb6b2850b9aa0d486070400890000000000000000000000000000000000000000000000000000000000000000039700
      (by decide) ⟨86, rfl⟩ (by decide +kernel)
  have blk45 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩,⟨163,1,true⟩],389,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 414 0x1efd3b7ff96a7fba84cbfd4cb88dbf318d5819481c00704008916d0def787e90101fbf99dfab291baac4eecd5dea9ad981995ccebff9207040089000289f2d0f2caacfcb6519d9bbb91c2c919b5f2d7fdfa0704008933d1e79ae49d01029790d0b1d8a8cbc054eeee9781cef419f6beaffbcb07040089040730a9abc1a9f10102aff784ff9dcf86c059ec9aa7b1a0c21ad7aff3f885070400890407040704070002dfc6d89addb9fef862bbc994d3a8841c898085f1c407040089040717d0a8fcf0ad0102f998bcbbfba888ed68a3c299fd85e71cfa84bfedb20704008904070ae589c1d19b010390bcb4dbddb496836b81fdc2bbd9c61daabda1ebcf0704008904070003bae8a1d1b686899373b88f839ec1d91eabd4d1e6f10704008944c2978698e30103cda2e7e18ef1eca076a9a080a4d3c81eeca0a9e4c2070400890003dcb4c8f9cba1a0b0799df5c6f2a9c31f8cc695e3ab0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
      (by decide) ⟨194, rfl⟩ (by decide +kernel)
  have blk46 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨157,1,true⟩,⟨163,1,true⟩],279,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk45 (.nil))
      400 403 0x5aacbae6d4fdccc627bc86bbd9fe8811ed83b0a1b9070400892788e7d5f6cf0162d9ec99aed6a5f72993c485c99fb011fd96a6a0ed07040089040704070077c8f4c7da97cc9e30a3f3a78690e413df9f9a98c90704008904070001898082ebc5bf8fb43484c8be8f8084148fd7fc96e6070400892195918cc1df010195f6bad4aef7b5f437a6f3aac795c41580dcb692d4070400891893bbb6bbc501019e87efadeade81e439fca4b8b5e8c215b1959890f1070400890001a5c4e799ccb9f1d43c8398ddb4828f1681f3e68df60704008904070001b489f6afecf5a7f23ee79afe9a90be16b2acc88c9307040089040722fb8efd80fb0101c8eb96fbed90a0b043ea8deb81b2b217a3b182888107040089040714cd96fb88ef0101dac5f1ffc3ff929447f4e3afc7b3ae1884a2c684bb070400890001e4f4ecd08cbaadf649e7908084828418a4c8b283a40704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨139, rfl⟩ (by decide +kernel)
  have blk47 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],157,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk17 (.cons blk31 (.cons blk44 (.cons blk46 (.nil)))))
      400 499 0x4070015eaa1d3f19f94f50fb886e9ffbbc00b8585ccc1b20704008904070407001ca0b280bcf0c5d612adde9bcccbda0c96aff2bc880704008913efa692b195011db7baa280e498da12f7a4eae3c7c00ca6c2e8bbbc07040089040704ccefb6c4830124b4fcd2e7a2a2e414f3addbdd91f70cd6fbcab9d9070400890193d3c6e2b70129c1e1aac183bffe17b4a78c90af880db7ed8eb693070400890407002f85d593c9e4da8219ec8583ceb8b40eb984beb1b50704008911e0c1ebb5b10131c3c0c7a5ed9bde1ac39bceacf4a80ec997b4b0ea070400890407003890bfb0eccad09c1ccfe79ab8b2a40f99f682adef07040089040704070046c6928debcadc9b21c8efb2ebabd010aba0a8a8c6070400890407040704071ee78ba9d4c10155b689e1e5e0e29626d1b9aaf087c811ccddc4a2d0070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407000000000000000000000407001a9ca981c0b9a2a111c9a1c281d1f60cb6d1d8b48808f1b8a2cc07040089040704070023addce6ecebf2e116df82b99399800ee3b69c84d409e6b599f007040089000000000000000000000000000000000000040700000000000000000000000003f000
      (by decide) ⟨78, rfl⟩ (by decide +kernel)
  have blk48 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩],337,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 515 0x2c7a0a0d1cb87d9da76d4f8cef2fbf12bc2ddb18df40704008904070002e3ffbfc2a990c5fe7c94e08bfc9ad72ca2bfbfe7e80704008904073192d181f3eb01038d84cd89ca80d3a901868bd7eaf5c48b2e81f9e28ef607040089040712c2a7aedc9f0103b085d29c9cffbfb2018e94f8c0c8dbfa2fc1bdffc2dd070400890003c4c4f38a9aa9a58f0191f484eeaad4f03081aa89a9aa070400890eeccabfe50103d7a98fd5e08fa7ea0196b996c7b5fdec30c0eeb99a8c0ffb82b9d1070400890000000000000000000000000000000000000000000000000000000000000002dac4fcc0faec82c47bc7a6aab588f42ce6dcf9a1af10b7a3f696070400890407000387d6e2f58ce7f8820186b4b6c4a9bad22ef0ba8ac9de10dbb880f307040089040704072088bdaee1a10103d6a3a6dfddb9bb9c019adf98f6af99e633dbd1c2d0cc0704008903bae0fcdb0103e9fff4a2c7a4fb88019dfe84ccf590de33fe84e6fbb611afe6efa107040089000000000000000004070003fccd8188f9b0b78501a3fddfbad4f5be35fad3b39ca00704008909a0deadcf010491dafba9829bb39401a98aebd698a9f636c285d9afbe11f88f84db0704008900000000000497a2e18097dfcccf01aaee8688adf196378ba6b1e2a412909cb6c4070400890000000000000000000000000000000000000000000000000000000000000000048000
      (by decide) ⟨168, rfl⟩ (by decide +kernel)
  have blk49 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨313,1,true⟩],331,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 406 0x2ccee88a8cb7010293b484e494da86f165cbd189a4859526cb88b18da50704008919eea8c3f08d0102a2ad86fdffb086de6abedea0a2fdb827a486dde5e4070400890002b08af1b9d18e83ce6ea1d79894dad228b8aed2f9a30704008904070002cae5d5a5c1adc69373afd599feb0d42991acffd1e20704008904072cb59a9580b30102f0f6f2c6d2d1e7f67cccd0c8bf84a82ae0febda0a007040089040744d7e4bac0c7010391badbb38384a99101848cdec8dd90ef2c92fb96d19e070400890003a4c0a1f8d1dc88cc0187c9f5d5809dd52ccea4df8c9e070400890003b89da7a7faf1c1ae018cc2e7ebc7bbc22da7a38be4dd0704008904e4b4f7d3d10103cee8a3e097a19d920190ebdfaff8a0f52e9df69cdadc070400890003e8b7faf58edda3e301959b96caa2b7fc2ed99fe595db070400890ad0e3d5dca5010480dfddc9e684b6b1019bf2c598c8afc52fcff2f68bda0704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
      (by decide) ⟨165, rfl⟩ (by decide +kernel)
  have blk50 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩],313,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk48 (.cons blk49 (.nil)))
      400 405 0x1fbd4f7be97deabae5fcb96fcd3bafe24fbb6f3bee7070400890000000000000002959b9b9cc8eaa2de66a0f4a3cfced426ebba9bfba40f82bfc0c6070400890ab1eac29b8f0102b2f8d285bbf1a1c770c9cb99ec93c229c3ad89f3c0070400890002c1baf4ebccc9a49774c890a19bb3ca2ae091d9c8e00704008904070002ddd984fb8f97e68379fbbdafbce0962bbe9aefe2a607040089040749d695edbab10103868196b8ec94f8bc0183dbf682a7f4922d99daf8f3a007040089040715da87b4e48d0103a8b2f4c1f6c0d9ea018bd2f282cde9972ed5eda5a6ae070400890003bcc3dee5e895fdfe018fa9c1888087892f94c8dee287070400890003d1b187e0aec18ae40194c6c887e3b7c62ff2d1f4fbce0704008921f0ef98c9fb0103e9a19c8acfbacb9001998f8bcdbfae9630f088e7f38107040089000484aca692caad98a0019ddebeaecea88831aee4a1aedb0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
  have blk51 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨283,1,true⟩],337,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0x428987b695ff010286d9df9c9ac3afae60acd3aafeadfb23c59c94a4a2070400890002939096bbd8d5f7fe63e1cdb3def18c24cbb49d9fbe0704008904070002aba5b0c1bfd1e6ae68b1a7cbc18c8f259bf5efb69b07040089040711adb98297c10102cde5e1b2fdb7a1d570dde7bdbaf4cb26d7e4af95f507040089040735bcdfd4e0dd0102eb9d86efc2caada877c2be92f6d38227f8e7d3c3b0070400890002fcbabcc2d6fbc4f77ad5a2d5ab98d428aebe8aa7ee0704008900038ea786c9fa97c6fd7f91f291ee97bb28feffdcbecc070400892bea88bda6ab0103a2dedb99b9cca5e901838695d481e09429eaacca87c8070400890003b9f68899abadb6fe018780a9cdd9a7ea2aa08380ec86070400895b96eccbe5870103cff5bfcda4fb8fa8018d869dd6b7d0a42b8bafeeb58307040089040766c5a7cf8bc30103f991b29fb2ebede20195a9c09c99d5fb2cacb392e2be0704008904070407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨168, rfl⟩ (by decide +kernel)
  have blk52 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨277,1,true⟩],347,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 409 0x28daaead5da97c2bb61d4e58687a8e423e8e8c5daa90704008904070002a4fef5faa5d986b4669884ef81d1ce24b7d19fb0da0704008904070ff8e1affbaf0102c6e2aae29fcbc6e86eae85d4eda4d225efc5c5faa00704008904071881ccb7d2d30102e3caa9959c8bc7df7580b7d4fbe0a0278d96f9a780070400890002f4b9a89ea4e89de6788adeef80caee27c1dcdfe0cb07040089000385f5e6b793d2aec07cbba7b38fc3ba2890c5b9b6fb0704008940c29fcfada5010399f6b38ba6eec1940180a586f4ea86b328f9d186aa91070400890003b0cfa4ba97bdbae9018494c781cad7e629ae96ece3dc070400890caabc94f7890103c693b9cdfeacbada018a8a95e2e7bd9e2a97a2b9d6f20704008904071bb9c3acfd8d0103eec0a49affead597019297928c8fa9a22bb4f3ed83d20704008904070be2fbcbe101048fbcc5f1ccb7f9860198b495acd5d3bc2cb883f299c50d91b9ceb007040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨173, rfl⟩ (by decide +kernel)
  have blk53 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩],277,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk50 (.cons blk51 (.cons blk52 (.nil))))
      400 490 0x192ffe4cdd2a1ccf6409beee59981ff1d85e8eba49607040089178799c3b1b30101a0cbdb9983c4bd8e42fabaefaae08a1da08bdec0fc07040089040704070001c2c5cc82b59cbcf14ec6f3bee0cc8b208ff4abd48807040089369cf2dd93e90101cf85f281ec8de9ca5088bbc7bdc3cb20aa979ef0ed070400890001def3d6e495ac9b9b54d4facce4e4ab20dedd85aab80704008934beafc5bc830101f3f7bdbbeb91febf59fdcc94ccb4ae2296d1abf3fe0704008943bf9491bf9101028195f0ef86add18b5ea984ad90d1a222e5ba85caae07040089000000000000000000000000000000000000000000000000000000000000000000000001a1dee0eb9efdaae243b7e2aa9b8be61dbaeffdbca80da9c7809907040089040704070001c6dd89d8d5f1abf6509f8fcfe8c4ae20e8aab0978d0704008942c2e3bbb4a70101d3bfe4bfc9bfc2b851e4ecbc94d7fc218395cbc9ac070400890001e3d99c9deb89f39e56bdffaa8cc88e21b8ec82adea0704008914e8a3cfddad0101f996f482c7b3aac85bf5a2a885d79422f4dac28dc407040089000000000000000000000000000000000000000000000000040704070001e6e4dfd6b4c9edaa599fceb08e92be2484d896d4840edeabb5e907040089000000000000000000000000000000000000000003e700
      (by decide) ⟨138, rfl⟩ (by decide +kernel)
  have blk54 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨229,1,true⟩],353,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 418 0x1f2cba1c0d69386df54cdef8b85fdc81e95ac9f84ce070400890407459899a79cbf01028ec6f5dcb0edf0825baff79080a58c1fadcefc9cf40704008904071ebeeaa1c3a30102a6b4bbc2e8959b9d60f083e5a4ca8b20b091a7c482070400890002b4b085fb93cde4e063b6c0bcabdcb920dbd28ba6b2070400890002c2ebe5a0dfa8eada6786d1bd9aa3ae219cf3a0f9f90704008943ffe298b5d50102d3b3f29a91809bee6a9c90fbacb8b121f3f4e8bed8070400890002e69986c0f8bdd9c76db6b2a0d5d7c8229fb5cca187070400893cbe86a1c6f90102f88389d3c9b795e572a9d6c5e6a4e922f6b793e5e60704008904074fbff683b0bd010399b7b3f7e7e190be7984a18bbcc3dc23f8f9bf8cf4070400890407040704070003d9cb81a3a488fed60184d2d0bb96dab925e89de3e9f90704008904070c91b8e8d10103f9f29f94caf6eec7018bede98ccd8ea926eac986c6e80af098f8ca070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have blk55 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨229,1,true⟩],239,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk54 (.nil))
      400 408 0x4bcebf9c8788d19e26c7d2dcebd1b214bdb683d1860704008904070407005f84e8fcfaafeae22d9cbbbbf7ceb5168199c4cbdc0704008904070407040707bfb2a3eacd017389d58dbeecba803486978ed984a117daddb7b7c9070400890079daefdde88d95f03595e4e692b2a618869e9b99f80704008902e2f8b1d683010184fbbd8ddeaaabc237b888e6bac195189bfecd8b9007040089040704070001a189ded0aff5c4cf418592b6a189f21accc487bbdc070400890ebfa29fb7d90101abb6de948180a2d542a5b4a284a0c91ae2a4b9acf4070400890001b8c7ab96e7bedb82468cd4e2a6c6921b8de59d8fa30704008942aed5b6c6d30101c9fc898689879dfd4ac09af9829df91ca687faa7c9070400890586f2af96810101d4f6fe85e4ffdef24e8c8cbea2ebdc1ce7a98ffb90070400890001df808ca5e6a496a250eea298cae6a61dd48b89b187070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039500
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
  have blk56 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨211,1,true⟩],353,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 424 0x1dfd7f1eb88a8e6f04e8286f5c7ce851be8beaef48a0704008904071bb0f783aed90101f9bcd1ea97aadfbb54a0d1d697b5a11cf4f2c0c9f40704008904071ceb96f9a99501028fbca2b3f4d8eac459a9f0abb3f1e41ded9f98eef30704008900029cacc98dfd93efad5bd6f589abf3861e95ae8bd0c8070400890002a9d884e8abd9a1a35f82f1a0fea7aa1ed1c4b7e3880704008911e4a7aa9fb30102b8faf9efd8e6edef61f8e4dde5ab901fa1e29da6b2070400890002caa4dba3bcede58a64f38abca9e7bd1fc9f19088880704008944fdd88193af0102dadcf7d5d5cb97fa69b5beeaf5ebd6209a8ef5cbb207040089040704070407040704070003b4d7f0b080ccc9847aa7debfa6c58622ef8dc589c607040089040709dac190eedf0103d4c4b2808cda9ef80181c3ebc5b5c6c623fbc1d6dfb0070400890cb7f0f1970103dcd7c7cfb7f1dfed0182d3e08d809f94248fb4eab7f20a83dcd8b30704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a500
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have blk57 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨211,1,true⟩],239,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk56 (.nil))
      400 407 0x45dcb0dff090f1bf23c78a898eedc812f195e894cf07040089040704070057d0fdfabdc29a9329d9b9c790b6aa14a5d8eccc8e070400890407040704071bd4988d8bfb016a8dfec8b58be88d2fff8bc88d94a015eea3aab4b80704008900709d83f3f0a5c19d3183c186bff4b41696b29d968d0704008904ee8fa5b4b5017acdb1e9c0b0c4f6338f968390b5ca16aab9d6c6f80704008904070407000194c3a5cdcdf6f7c23bfcbe8389a18818c3a1f9f2cc070400892f8fbce4b0cf01019e8986dae8eb988a3d90a1c3fee3b818d7a9b3a3b6070400890001aa96dae9e6a5d2f840d1c6caaf9ae818ffb8a6858c070400893a9294b7c4e50101ba9de5b1f4a399e444d998bed6b5c61a8becb7daf60704008920b7acbe82e70101c4abb2fea8bec48848819fc4d9d5d11ac882e3edb5070400890001cdd088f3eae8f5d84ac7e98fc48daf1baca882e1ca070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
  have blk58 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨199,1,true⟩],355,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x40725cda4a0d3cd0101ebb5e4c8dbd3a9e14fc18e84fc95af1ba4b4ee92c90704008904071fdbf6d6c3b901028096e6ffa7db9fb454a5e3afbe8c9e1c95fde4b6940704008900028caaa0c598eda18b56c1edbcd6d7b81cbbebb6c28207040089000298f5c4c2decef0a959d5dbe3c0ffa71cf4cff1d3e80704008904070002b7d793e5958dece25f9bc5a48cc7b61de698e7f7b2070400892b95f3bdcfdb0102c798ebd788adeedc63bdaf83d5c5c81eb1f48c8f8f07040089040743dcedbabbe70102e4a1ede1e8db95c669a8babb88e49f1fa3bd82b2da0704008904070407040700039c8b8fe393ceface73b5e7ecdbe1b820f3d885f3f8070400890407398c8ec0decb0103ba91ffdfe8ec91bd7a9dedd7cb93d321f897e59dba070400890407058497ac99ad0103d5b787a8c4cbb78c7db8d5aa8cb9c622b0fca0afa00704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨177, rfl⟩ (by decide +kernel)
  have blk59 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨199,1,true⟩],243,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk58 (.nil))
      400 404 0x4070052d98bf8eaa3e4b427ace2f9a0fbcc1393addcccb00704008904070407040714a48aa78897016490efc583f686eb2da583eeaff4a014d0d1f787d8070400890069f3e6d7f5e0b3bb2ea1fec6dea0be14f6bfc993c607040089179cd98d8fd90173d9aaa6d78a80c3309ec9c0f4adec1589b6b299bd070400890407040700018c94aaa18ccd99ba38cc85e0f9b0c21792b5f0ecc10704008932ff98f895fb01019595a1dfae87e6ac39d7bfdad0bad817a5acd9f2b8070400890001a0cbcff6baeaa2f23cffbd8fdfd3a217cb9aabfea60704008922d587a4b7c90101afdef8a4bbe0c1d440e9ec97e3eff818cfda8ba7e8070400893a9788febbf30101b9a3d6a4809387c243fa81c8fe9c9f1988bec6b9ce070400890001c285b1a7edec8ad246ae98b494fce019e790d3d7a20704008904070001d38afcdcd4b7a6fa49cfc1bcc8d9831a9ff58ee9870704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)
  have blk60 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨193,1,true⟩],379,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 414 0x2fd2bcabd78f0101f8c489a5819cb9eb51e3dcf1c399bc1baaad8a99e407040089000284a98ca0e6d9f9fa53f7a9d6ac89d21bcf8a8bfadf07040089000290c4a4aff889d7ec56ff9184e2aba61c8695cecc97070400890ba08eecd3c901029ec281c5a0cdbff059d5b8c09e9def1ccfcfd28e8d070400890002aeb0b086819df0cd5cafe2d7fdf7b21cf4acd3ef880704008924aff0afbafd0102bdb6e5d7e1df9a8e60c1a79085b2c21dbde6d7b0fe07040089040723f4cadcc3d10102d9d0dfddb5d9fcfb66968caafeb7c61eabfddcd3ee0704008904070407040700038fe4dfbcdd9093b36ffcecc3b6afd21ff5fda6a9920704008904072680c2f5f38d0103acf8e6cfd6f58ae076caeee0d5fa9a20f6c2ecbcc007040089040732ba9fbedcbb0103c7b5cd858de9adac79d9b4f5eff5d421adceaf8df80704008913e49c99b50103dcf9cfc483cbbec07dadf2de8d84a821bfebad98850997a0b89c070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
      (by decide) ⟨189, rfl⟩ (by decide +kernel)
  have blk61 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨193,1,true⟩],273,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk60 (.nil))
      400 403 0x6879afdcaa1016192a883abab969a2bf88081c1a49f1481e99db1a7070400890066df9889f8bdecca2cf19da6edb6c314a6c69f92a20704008902b6bd88ccef01709fa6c5a2b6deaa2ee6a39fe6a9fe14b8f4e082e00704008904070407000187fceccaebf8aab536f3e9cff1b89f16b9ffeca9bc070400891ccae5bf86dd010190dbafa1d0d68dbe37fb8ee5f9a6a716ccaead99f90704008900019be68abce58ccaef3b96b8b2b7efbf16f18baefaf4070400892aefc19cb3ff0101aabfc1dddfbf95cb3ef29684aacd9217f1d0f58ea20704008907f1f8afb8a50101b3dfe7f6ebfda99f41f6b2cb90bfc618a8dcb7dfda070400890001bca085c1efadd58f44a1b086bdb4b81984c4fc928d0704008904070001cce4c295babec78047b69ee0899ec219bbd0bee3c60704008904071481fcd1d49b0101e4b2adf7fde7cef44d91ac9caec5b61abc9684f6f4070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨136, rfl⟩ (by decide +kernel)
  have blk62 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩],193,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk53 (.cons blk55 (.cons blk57 (.cons blk59 (.cons blk61 (.nil))))))
      400 634 0x40702d9d3d8e5a30129b4c0c9d9b982b217e2b8cab98aaa0eb5d3bb8ecc070400890ea5a3c8eed7012f9aeddeb9b39e821acfb6c6969bdf0fa3eac0b1bc0704008904070035bff1f6d090b9991db1f795e2b3ef10b6dec7b5a80704008909c2b0e8bf910138a9abb2f3f889f51e9588e48ce8ff10c98d88a5e5070400890407003feaa2a3d99991e020c6c1b5b289df11a4f5ccd898070400890407040700509d92f880d4c9c42696b7d2a99e9e12ca9894ccc107040089040704070407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040715eca2ddb3b10130d4e3afa9c2d5c31bb8a1bd8ab8e00fe080ecc3fc070400890407003792c9e68f99fcf61ea5d691d2c1f210f7b7b4f3b5070400891fe2cfd884a7013a8792d8a78ab5fa1f8bee94c1f5c0118aae9df9ac0704008904070041e5d1e2b696b1d521c6d9d1a6ab8211e980ab97800704008904070000000000000000000000000000000000000000000000000407003ab7f9c58dad84ae208d9489b2ddf811f8e98fefd00704008922d5acd9cfcb013dc2e1a38daf8e8220f9b8f5ac8ec0128cf0c9a0ba0704008904070000000000000000000000000000000004070041c8ac9990bbc9c4238ed2cac1cba213a594d2d7d40ae4929fd5070400890407000000000000040700548f87bee3f4eca029f2caba94effc15aed9fe85c40bacbab58f0704008904070407006fbe99bacd8efdde34d495bca2c4bb19879be9a4f00c98f6d5a6070400890407040704070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f700
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
  have blk63 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨163,1,true⟩],397,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 420 0x21cedddac1e30101f2b8b8fec2f8c8c84befeee4a7dd8e189c85ffbaf9070400890001ffeebdaa9dee83e84e94f5dbb4e7a018bb8fefc5b307040089079a99f6a59f01028cccc7dba0d5f38551d4ffcdf4d3a118f9a3cfdaa60704008904072ed6efc6a6bb0102a4bb99c7b6d4828356baa5dacad88a19d6c19ff9d4070400890407040704070002d2a4edfcccd68fab5ee083f4fbb6d11b81b7c8b3910704008904073aad969df6cf0102eafae8fefda1e98c64abf48e8bfafa1bee9a90d7db070400890407369baee1c8c9010381aea9d3fbfefcce66fd92f0e1a2971c9ce8f8e7b20704008904070003aa8dd7c8bcf8cdfe6f8acdc9b0bcd01d9990b991980704008904978bd4d9e10103bbef8bee8b9dc5a571ede7ed85989e1dd7a499a68c070400890003cab7ded7de95d9d574d4b5cec8a88e1df6ae89b0c60704008901878d80870103d9a6c7c7a2d8e3be7782f488efa9d61ea4effe97de07e2bc82cc0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
  have blk64 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨163,1,true⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk63 (.nil))
      400 434 0x690b1a5ef85015efd93de9b96b3aa27cce3faa096d511a6acc5918c0704008904070407007387b89bc8cfffa02ebadcfac9deef12fff1d5daa0070400890df487d096bf017ab9f2ecfdddd1952fad9a9ec5c0b6138fb6cddfbd07040089000183eaaf9cb8b892df3289a0dff0fccf13aec0bde9f7070400890e9bb581c5b5010190a2b0fc9298b9a2359be7a38c9f91149ba3868ec1070400892ae7f9ffebd70101988cc0958790d1ef37e4a7d5ebf08a14c9f1ee9e980704008900019fa5aac3f6f5c9bf39e1a6a287caf21597cac6b8a80704008904070001ada49db1b8e2e79b3cb7f191cbf9fe15c699aec7fe0704008904070eb0b3f09de90101c1a19ce4a8cd88d441a2c391aab5da16b2fbf6ecc80704008904072ea3c3a6afe50101d2a6b4e1c0e2be824599bcbbdcdbcf179099c78bf6070400890001dca3a6eaebf9b6a64782d6d6d784d117afa3b796af070400890001e6ce83d1f7afddbc49ce9bab89879e17ddf29fa686070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003af00
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk65 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨163,1,true⟩],173,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk64 (.nil))
      400 409 0x1580ea8ae595a9a40eedbeffed83850acfdcfaf1d90704008904070407001b97f7f1e5fdafc811d589d6a4afd40bdbc9b3a0dd070400891afc9689d5c7011ca9a6c8b6ce94d2129bed88d1b8860beb8eaba5fa07040089040706dab1e5cdc10123858dc7dbbfb6f1148eb4c781b7aa0c99dd93b5d0070400891ae7e5eb86fd0127f9a1ca88e688be16c39ff3d18ade0cf6fae3d4fe070400890407002da2bac994e0e6cc18ef9caab1eddf0df3a2a3fee40704008907c6d1fad4fb012fd4a6f7f49cade019c38df283aabe0e82e79c8481070400890407003681b4ea88a6f2981bc5c8a9ece3af0ed0bff49e9207040089040704070043f1b5f3f0c8c39620a6df8fd2cbb50fdcacaccd950704008904070407040720c2fcc8d7ab015299c2baf0b4e3862596ece198949e10f7dddd81b6070400890056f88f8486918a9625fdb787b9a4db1196e7cd8bf00704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨86, rfl⟩ (by decide +kernel)
  have blk66 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨157,1,true⟩],401,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 419 0x1f6c7d9cb89fe87d44ba9938fa6979c17c9a3dbbd88070400890af2fff886a1010282eac1dbfa879eb64ed8f7daa4c09a1885969afc9507040089040726fcbfa58385010299ea8bc383d2e9b853a7f7cac0abb118df81fa9ae8070400890407040704070002c5febdd69697a8905ba788cbd684ea1a83dce8e8aa07040089040730c1ded4acf10102dde1cfeeebaae2af60d8f59796e1c11aecc597f6e00704008904071adbf7bff70102f3acefb0c59cf2ee639df2bcc4dea41b99bb87c68a07040089040700039acecdbfcda589be6b85d0f8ede9ec1c91a086c4a3070400892fd2f7cedadf0103abddadcac9fdfc966ddbf692cf809e1ccd92c683b0070400890003b9e29ac097838fe670b5befde0daad1ceb8be5e2f60704008934cdcdd78da30103c9f7acc2f5d7ebc673949aa4b8e0c11da6fea5a282070400890cf79ccfb90103dc99e1ba84aaeaf074ff9a93d4ebe61db5eef88fa407bea7f7ef0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000
      (by decide) ⟨200, rfl⟩ (by decide +kernel)
  have blk67 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨157,1,true⟩],293,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk66 (.nil))
      400 404 0x4070407006eeffac5a7fb909c2ce2c0e9c1e6cc12a7bbd1979b070400890407007f84e9e2e2dabadc30a09c82c998ec12d4b1c0e6c407040089128fbdf9e98b01018b82fab5b5f78d9a33a4918fd2fcaa13bd99eff4fa070400891acbb4f39be9010192c8d1e7f2faf3cc35e0d8d7fe93b113ea8fdfc4a407040089000199bffeddf8b793fc37d4bdf4b082ca14b4feeef3940704008904070001a6fde2ea9eea87a03a9eceb58cbfbd14e1f4dec2bd07040089040702b790ccbad70101ba9de693cae1ade73ef2e1a8dce5e115cadd8dd0f30704008904070feb9acad6db0101cad3d7879aa3d8ba42d7b5fde1e8ec16a4c8ecefc6070400890001d4a292c6b9e68f9544b892f0acb6ea16c2c28ccf8c070400890001de9ce3bf90eac4ff46f7d0ccaab39d16efb7fc9eb607040089078beee8bbdd0101e9d090f0b09ae3f3498ee0859083ae17abaabbddc20704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨146, rfl⟩ (by decide +kernel)
  have blk68 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨151,1,true⟩,⟨157,1,true⟩],191,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk67 (.nil))
      400 405 0x1a99b3e8e0e0abf41182eeabaff5e80ba58698e4de0704008914b2c0bdc9f9011ba5bdfafcd9aae911c788ab8a8cb60bb482e8d4c207040089040711819cd4d6ff0121e283addbf3f4ca13b0e6f9c38d910be0f8d8a3eb0704008907ded9c4abc30126bfabf998d6d0fd15dab4fcdcedde0cbae4b7c2be070400890407002bcfe2d9d5d7a2f017fbbdaec1dfdc0db2c9b6c0d7070400890682c1c4f4c5012df6bfd2c18a81dc18cca8c1ce9dfe0dc1c686b0ba07040089040700348685ababa9d2a31ac5b08df8c28c0e8cb595dfaa07040089040704070041b5bcf386f9a8a61f90b3e8daee860f9396e4cda60704008904070407040709e1a0ceca95014f9afaf997e9f2b523e9e8f4a9c49e10a8f583ab86070400890053e3c0b688eec3a524ccd5e7c8bae010c6eea38acc070400890399b8cba7bb015bc38ffce6c391912694bdd99292e610d5eaf2faaf0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨95, rfl⟩ (by decide +kernel)
  have blk69 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩],367,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 556 0x4073dbfe6d6ab8901038cc2d1eaaed88b960182bce0d7d2e8d32bcdba85f2f20704008900039faa9af0c2e7a8f20185f4bafbaabfcd2c88869edafb070400890003b2e899969ef0b9b0018ae5c8ead8b0d22cdff8c3f78a070400892eaad584d1df0103c98fcecaf3d6e48c018f87da80a499f22dd590f5c79d0704008902cd91c3d30103e081ecf9849bd8f60192d1e9d7b0d1e12df296b7c1cc0ed3869a8007040089000000000000000000000000000000000000000004070003aceafdb5edd7b598018aa1ecbbf69ce82dbfbab2d2fd070400890003c0fa88d28aaed4ee018fa7a4a391d6882e9a9ac3b7810704008959ddee90ebc30103d7feabb0a7a5f8fa0193db96d3abf4892f939ad9e787070400890003f28f82d4cafb96a3019895d98cda8de42fcfdae4ff8a070400890797ddbee7010488abf5b492fc998a019e9a8fd0cedea630aa98f7f8a20f9082e5fe07040089000000000000000000000000000000000003c3a9dcf7ce8cc5d20190889b8e9ed6ac2eb9badbd2b50fa4aca9fe070400890003e1f6b797c4e8be930196e9a4fea597ce3092a4da8de20fc2eacffd07040089000489d38efaf2f1a082019fadedfbb1ba8d31efd7a6f6de0704008903e9d0afb10104a0f6afa0e892edc501a5d6e1d6a591c932ceb88e92860febbdd7fc07040089000000000004a6b1caaaded0e3ef01a7abace5e380c3338fb0e8b49c0fffe79bfb07040089000000000000000000000000000000000000000000000000000004a900
      (by decide) ⟨183, rfl⟩ (by decide +kernel)
  have blk70 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨337,1,true⟩],347,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x293f6dbadbca0c0a76486e4c986fdd024d985dafd850704008904070002ac94f6c6e8f0d9a868d89bb2ede99a25a9e5b3a5ae07040089040706a3f8888fe30102cee296a0f4a2aa9c7187e9e5fbaeae26e69a81ae8c0704008904075cabce87ceb70102eca4b8cc8dc8e19377ef84bcca9cc42887d9b1fedc070400890002fdc8a4c397cf8a927b82ff99ed96ca28bdc3eceef70704008900038fbbc2c0d294f4d47fc1a49dc9938e298ea3c5979f0704008949d0edb6b0e10103a3fae6cdb2d0eff80183b782b0d0f8b729f9f8baf7d5070400890003bb9ae5fb98bcffc50187b2d38ab8fbda2aafe2f5e7f0070400892cb8c1cdbff50103d1a2b7afc68ac7e6018dbae7e58ddaba2b9bb7ebc8a607040089040718cae287dea90103facdd9c29cefc7f30195e195b7f7fdbe2cbcf79c98f6070400890581ff9ced01048ddfe799f2f0fc8c0199a5c799f5e1ae2da8af87facc0dbacedc84070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨173, rfl⟩ (by decide +kernel)
  have blk71 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨331,1,true⟩],337,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0x25bfa8b7a8a7010282e6e697cd9086b65ef5d48798a0a32381dbefbc9a0704008900028f85d1a6ebedf08662a490b6d993942485f593d8e60704008904070002a6ecf8ee83abbae666eb86f6cbe6d724d59df69d9307040089040722f5b0d5a9990102c8ebe6dde3e5c98d6f87d9dfc0b7f3268ea7dc91fd07040089040713c4a9a5c9d50102e5eb99f9a0c5d8e075dfbeeaaef3da27acf9a19ad8070400890002f6e7f3a0c29783ff78eca6b9c7a7fc27e1e9e2f2f607040089000388b2cae2dcb5e6f57da0b6c1acc0b328b192c5b7a40704008916eed0c0d2f301039cc3b89ad8e9a5c101818da4878d8bac299af3c8e7e0070400890003b3aee1eeb5eafca60184fff6e5c6c2a229cfe48abffe0704008938d086d88cef0103c984b6dec1c3faf0018afaad9cb798cc2ab9c58df0bb0704008904075affbc93b8cb0103f1d286a4d1e2878a01938df4a1a688a32bd896d2f9960704008904070407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨168, rfl⟩ (by decide +kernel)
  have blk72 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨313,1,true⟩],333,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x3fbcd29ab5d50101f4e8a095ed9cd5b459e4f9e9f8b0d2218fbce6c3a107040089000280b2b392fad5ffa45cfc93ffcfd3df228cc3bdec86070400890407000296f4ffe3d2dbdfa261a3c9c1e5df8e22d7c7bf84c307040089040722f4d397aeeb0102b788d894b2afa5e06987a9cc8fd4c22486d0ecbdd10704008904074f9691f28b9f0102d2bfbe80d9bcbfc46fb0edf3dcf99e259cd8eeeecb070400890002e2c6dfb8c1eef1c672a89c98d5dc9425cedbc4fef4070400890002f397e3c8fb98bdd876bdedacd6c8a32699dfc697b0070400890290f8d7c4b90103869dad82cbb2c69c7a90898ac1c48826fde4f2b8820704008900039bead5c88df4f2c67de7e1f6ef95f927afe7c8c8aa070400894ad28a99ddad0103b0aab4ebb3f094900183b8fdc2b3d3842893ecf4e8fb0704008904070acaada4e50103d4bff0a3afbed6f4018abf9ce0e396ad2990d9a8f5ac0cc0d5c48807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)
  have blk73 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨283,1,true⟩],353,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 410 0x1fcad8ba7d781c6db5881e394bbd2be1fb0e28ddbbe07040089040713a3e2f1cba9010299b8eac4dfffc0945f86d9abe9849a20cf95b2b1880704008904072ac5f697a50102b2a1a4e2b8ad95c264e391d8d4ad8f21d6f89afab6070400890002c0e4e98b96d6d2e667b6e0b798b3912284999392ef070400890002cfeb8cf3aebcf8fc6b99c8dfc7aade22c88ac7b7c60704008951db83b1c6a30102e188c5858aacd2886ebfb1baeea2ce23a2ccb7e8b9070400890002f4cec188a0dae2a871ea94beb2f6e023cfedb080f3070400891c8badb383df01038794b1d69d8f93c576f6d8d78389e124aaafa0b1e607040089040715e7abe2eefb0103a9f4ecb7f8f680c37df3eaec96deca25b29288fb94070400890407040704070003ecd2fdd0afe491eb0189fe84b0a3e59127ab879e81d10704008965befac70103feabfb9a82cad6d6018dd9d690d5908027d891b3b8cc0ba89e868c0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039700
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have blk74 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩],283,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk69 (.cons blk70 (.cons blk71 (.cons blk72 (.cons blk73 (.nil))))))
      400 475 0x40704070001a7c7cdbcebe5c9e043d49dd5c4fbaf1bd5c89fdae00704008932c4d280e4ff0101b2a9f7b9e093d9d544faf99bae89f61bec98dbe6fd070400890001bffe978891fac79f48f5e88c9ac98f1c99b9d3ffb707040089348bad96e4f50101d28ccfe5c196a0e24dc085e9d7edd11db7ecf8d58107040089148b89e7de970101ddc080e8a2dcaeaf519eb8e3edf6ca1dfbdeacf9d8070400890001e7fd80f1e8d8edff548eefa3eabfb21eecf0d9b6e807040089040700000000000000000000000000000000000000000000000000000000000000000000040704070001c2cbf2a88cac99cb4ba0878abd9deb1eb1a4afebbe0cb6c0e288070400890001d498e4d295b2918450cca1d5c2ffd41f95afb7f1d6070400894a9cf4bbba8f0101e89ba19889d4d7a455d499c2e5d7d420c4b8e5aae40704008900000000000000000001e9deb4c2f4c2eadf569c97e6c1ed8e20dfe4c9f0de0cd4ff888707040089000000000002a498c48ccaaac2816897818db38dae25e3addcfcb20dedb6c6830704008904070002caa09ba5a8bafe8c71aaa490f69ab327c3b4db80b40e8bf4ec82070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d800
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk75 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨277,1,true⟩],353,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 418 0x1f7858dcef1bca89a5694ced899cffb1edc9ad0d3a407040089040744a1d1dc82c7010293c2bb81cfc2df855d86c9a5ae8ddf1ff7a38d94fa07040089040742c3b4e7cb8b0102abe8868fcbaa8d8e62d3cc86b984a620fc988a96b1070400890002ba84b7e8c19eccd365a087d6f2c4c421a8bf8996ee070400890002c8e29595b8ddeb9d68f8db83aad88421eaf9c7d7ca0704008945c9da8296ad0102d9d196d2b0c587d16c95d391aab5c222c3c7c5d8c4070400890002ece2bcfbbe88df886fb7b899c0bda722efeec4d9820704008902bbfa9395b10102fef6b18598c8c6d074b69e8eacc7f423c8bcc2d9fc07040089040747f2c2afaad50103a0f9999aade8bfda7ba0c9d5c4e9af24cdb1bfdbb3070400890407040704070003e2a3c199adefbbb201878a9cf3e3b2c426c187fa9e840704008904070db5f5a9c901048396e491dbd5fc88018eb6b3bae7a6fa27c5e6ee96c70b89dfe08d070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have blk76 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩],239,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk74 (.cons blk75 (.nil)))
      400 422 0x46f6b98cc7e9a2fd23a9c7e2b2dba21281e8b6a0fe09c8d59a920704008904070407005e8098dbfee6cddf2cb38d8be6efde15909d88f9a10aa4908c9007040089040704070407007bf8e1b2faf4eee33692d78dfb948218bedce2cad7070400892cf3d2a687eb010187b3e6daa1a583b838baa4fe83858018d4f0a28af607040089040704070001a4848d92acf696d0429df5fba5f6ae1b8b819b8ea2070400893ce5d59b80910101aec9b58e93d592c043c190a4b4bb9a1ba194dacec0070400890001bbf8edf9aaefb8be47b1a9b0dfa4ce1bcdbbd9cefe07040089168a8cd393bb0101cdd6bfc1e5f095ee4bef9bbea1f2841ce8c49690d40704008940f0edb5fbf90101d8eb9492adb5f3ae4fc3c5afb8d1af1daafed4d1af070400890001e38bf6eb98a69dde52ac9b91bcd4f51e99e09292c807040089040700000000000000000000000000000000000000000000000000000000000000000000000000000000000188aff8d682eca2ec38ee868f82b7fc18ebbec2ecc20b9e89a48c0704008900000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
  have blk77 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨229,1,true⟩],367,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 426 0x23fdecda88d70101e48fbee8cbdcd68c4d85c8f1d6da861ab890e3b4850704008904073bf2d9e7ecdb0101f89e90f8e391c9f051d79ef4debdda1ba69783f68f0704008900028481add395de9bba53eac1d4c3cfd81bcaeeb9b6e8070400890002909ad7a68ae4fda456f1eda1c5c2af1c81f1c9d7ec0704008916cadfe5d5dd01029e96a3bce288b49859c7e0c58bcce41ccba0b4d99e070400890002ae829c95a8f8c58a5ca1d5f2acf1e51ceff7ea99f6070400894394b4d8c8a10102bd86abfcf493dfa460b2c9c8f8b9881db9a6d59ba7070400890407039eb18c8d850102d99bffadd4fcb9946686c0a0b5bfd61ea7acf5ddb10704008904070407040700038fa7dde19eca87ec6febe18fe09dd81ff18ddc81980704008904070407040714edb3abcdf70103c6f08d9ba6bca9b779c6ebdfdfc39221a8c2e7c4d30704008914d6c0f1b90103dcb0f9f886dadaa17d9ae5fba498f021bade86e0e20995edb094070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a700
      (by decide) ⟨183, rfl⟩ (by decide +kernel)
  have blk78 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨229,1,true⟩],257,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk77 (.nil))
      400 404 0x5090f1ec8fc5aeef2690cd81be8ef412c7ace481820704008904070407040725dfd6bab495016183bcbef0e3feda2bf1a4ededadd413fee1efc4bc070400890066cfbf8da9ffefca2ceaafd4f2babc14a3b9a58595070400891fd38de5bdbb01708e93eae9d4f8a32edf9098c3b3d414b5e4ffe5c10704008904070407000187e88abeb5fafdd236ebb8a9adcea816b6c8f6aaad070400891e989083e781010190c5a2b1afe0d99437f2c8ece7c5bc16c8f4d18ada0704008900019bcea582f296c2b83b8db3d58580c816edcc86cbb2070400892995c593df8b0101aaa5bda48bbfbed03ee8c8e2f2959817edfe81ede8070400892bc7defacde90101b3c4aee383829ba841ecaa8c8ea7d618a581928eed070400890001bc83a6b695919bd84496f9fece81931980dbd7f0ca0704008904070001ccc5a088c592b48e47abaaf689bbe219b7dee891cf07040089040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)
  have blk79 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨211,1,true⟩],379,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 420 0x21d38193d59d0101e4f2b5809c88b0d54ba8cdfe8cc39e1995f6d1ca82070400890001efe099eb95b689804da6b7b3d283f019b7e09bc2e5070400890001fafff08ca9c7d486508fa48cefcaa019eabecab7f90704008908a4f098a5eb010287f098a4d4d1d4f252cac5c8c085c11aae91dea9bf07040089000296be8fef8182bbab5589c183d5c5bc1acffba8a2a20704008930ba9294dac70102a4acaa89e6bff8c458f199eef4f3c01b93cebc93e807040089040704070407040704070002f099a8bc98ec84c16790aada9f85f01db38ff0d6b00704008904071dfcca85e4f701038b86bebed2ce8fbe6d9bc0c6b384dc1ea9c1b3bd8a07040089040743b88b9ed2e10103a3b7c38b8288ea9a708ac7f3fdaca61edc9fe2b29e0704008904070003cfe3ffeabec09aca78f3dfd0d799ec1fe3c68a95aa0704008949a8c5d28cb90103e38eb4c5dffd94e47bf6ade6a4b5d120a7999e86ef07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨189, rfl⟩ (by decide +kernel)
  have blk80 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨211,1,true⟩],271,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk79 (.nil))
      400 406 0x40714bea2afe4f30159bbe4d993ca83e028bbcdd49991d112b7b2b482a907040089005ed0829f9bd3fff029aba0efbf98f112d99bfdfb8c07040089198feff5d2bd0167b084e184e6f48c2b8cf8b2bbc59412ea90e2f7be0704008904070407007d9dc9bef9ace4a332c8c19ad0bfa514d6f3e8c4f2070400890eb38ba0b9e7010185a3dbaecaa583d433c58e87fad9a914e7e8cdc1a30704008900018fbea9d6bcf5969536bff7c2d393851589d297ba86070400893186afafd9ed01019d838cb8f9cd9df539f689e0d0a2b0168083daa0e00704008924d6d6afd7bf0101a5c5e8e1a38eeaa53cdbcfeeeeb88416b2e28995f4070400890001adb088a2a3f9aaf53eeefdc7c4c1de1787aa8283eb0704008904070001bccda6fe94c2d8ca41e3edc1a3b49817ba88b0f9800704008904071de395d5f6810101d2acb09f9aa6b2de478598dea5f6d418b0b9f3dfda0704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
      (by decide) ⟨135, rfl⟩ (by decide +kernel)
  have blk81 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨199,1,true⟩],383,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 420 0x1e29fb7a5eac5fcda48f985f386a6d51880ac87cae3070400890001ecee80d0be89b8c84bcdc8d4b6a4ea18b09ccaf882070400890407000286e687d5bbdeb4ec50a488b9f0d2cc198ffdd1d2bf070400892ceab3a9ced3010293f0a8e7ddb2ded953f0a4ddc7efe519cfe980e4920704008904071eb29090f8bf0102acb1df99ddb8f58758e69aaf9bf5ce1aafca87bed0070400890407040704070002dbbaafce9582d7cf61a8dbe19ea0d51bdf91a98f950704008904070894edbef8c30102f4e5f5d1df9ce6906787ffacb897b61cceed9bce8707040089040711d397f780f501038be791d5bf9195b269e2b081bbf2b31cfedddefba60704008904070003b5d3ebd98580eca2728bf9d4ffbdbc1dfeb4bd9ecc0704008915e08bbea4ad0103c7f2eebce790f9f974f8e494dd92fa1ebe9fecb0a00704008903def4a79b0103d4f7ffcbfca8fba077aabfc1f3ade41ece8ddd8bae07fdb5f298070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨191, rfl⟩ (by decide +kernel)
  have blk82 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨199,1,true⟩],277,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk81 (.nil))
      400 436 0x3b1b5c09bef0154b6d4ead5b8dcba2697e8ede0fefa11b2bdb780f2070400890059a5d9d5e7b6e08a278197819d82bf11d2b38ec9dc070400890e95efc3bf810161c6d08596f2f1a628d693998bd0e911e2adfaae900704008904070407007696c8e9fbcdfe842fdbf1e692b5a313c1e5dfabf40704008924b6bed6fef3017de2d6d7b1a7f5a930d1bc9a87bbf213d1e0cb90a907040089000187b3d7b8eedef8d333b6fa8bdcca8313f1d6a2d993070400890efa8590a9f101019496ebf1c381888e36d4b589e4ab9514e1b2959885070400892eefb1a9d6ab01019c9c8fb5b8c1f4a339a5e98683edce1591a2d8c5a4070400890001a3cdf49583948ab33ba9d5a2e8ece615e188f3bbac0704008904070001b1fdabccc9b89bc73e89c4c8dfaf921690f9b6e8ca07040089040703d2b4eac5950101c6bfd198f9acf0c04384f8d1b089de1780d5a9a7bc0704008904070bdde0a998e10101d7fff7dac2829fee4789c2d9d5f1cb17e0b6b081fa07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b100
      (by decide) ⟨138, rfl⟩ (by decide +kernel)
  have blk83 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩],199,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk76 (.cons blk78 (.cons blk80 (.cons blk82 (.nil)))))
      400 466 0x12888696ca99012983eaf2e7a4f7d21791b1c888cfba0da3e7d28fa2070400890407002ebfbef9b3cdf2e019c5becccabfd30ea3beb0b2c8070400890cbaaedff4ff0130f9d0a2f2d8e6c41a9bd394a5ee9a0eb3b99c96fd0704008904070037bce2e6cdb9d0941ca58e96dfcbe30f839fb78d8607040089040704070045dcf4e3adb7969a2196e699b1d8c91092f18194e107040089040704070407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070031a2e3ecd9f7bbaf1b88d5cef8e9950f90cad7dcd6070400891b8ed08e91c30133efd5c5df83b6e31be3fcc5be91f10fa1bfbcd987070400890407003ae4d5c3ea9a97c21dfda3fbead7e50ff687b5c6fe07040089040704070049f1da80bb89d3a22394a8f69d87f4118ea2c2a6bb070400890407040700000000000000000000000000000000000000000000000000000000000000000000000004070037a494a385fbf1811dcddef8c3bbaf10a1f5c3ee8e098bd8ce94070400890407003fe0c1cfd5ab82c820c1c4d3bba9e811a2a3b39df307040089040704070000000000000000000000000000000004070000000000000000000000000000000000000000000003cf00
      (by decide) ⟨99, rfl⟩ (by decide +kernel)
  have blk84 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨193,1,true⟩],397,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 420 0x1c84b0f1c5f10101f1ca8d8cc79af5cd4bcdaacbf4be9e18918387f9e0070400890001fefa83c8d98cb1cc4df1ac94fe999318affee6aace070400892090e6effbc501028bd2a896d8ec91e451afea94f1adf818edf6a38ca80704008904071cc5b1d8d4b90102a3b68bfc92abb49e5692f998ca80b319cae9be9eef070400890407040704070002d18af397938e81965eb4f4a4ddee881af59285abc80704008904071eb391c4b0d50102e9d5d19ba5c491ba63fe9edfbae0e41be1c38fd6c607040089040729aca0a4a9b30102fffef8faddd5aafd66cea4889b95ba1c8ffcdd9fe90704008904070003a8cbe1d0a8a1958d6ed886d793cfa31d8bebd6e39e0704008906f295bca9bb0103baa58bb8aadaecc471b9ffabf9c1ce1dc9e393c4f8070400890003c8e78ddf928acfd4749fa9f68ea2e01de8def1f5e507040089159ad3ba878f0103d9c2d7cdd3a1bd947789fdb1b9f3e41ea6d6aed7c0070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
  have blk85 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨193,1,true⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk84 (.nil))
      400 434 0x228d858ef087015ed1f5d79ff8eff427bae0ccb3d6d4119ebcc689ba07040089040704070072d388bfbcdecaf42ea5ca8bf3b0a212f79edadfb6070400890694eeb3ada5017a8294abe4e9ae942f97d3a38ded961386dcc9f7ec07040089000183aeaeaa87d3e9f231f2bbb0a1a5c213a5d8a8a8da070400891dd0b986ec9701018fe0dbcde7dafd9a3583cadeaeafc8149289b2d3d80704008920aebdab99ad010197c7a2dfc39bb9a237caf5d1cec8b314c0c3809cfb0704008900019edcea8eb2e1ba9239c78190bb82a9158df8ac978c0704008904070001acd5adf3e3f2fd863c9cb08cbdaccf15bcb1f9e0b007040089040718f3d5b6e7930101c0c9a1d5e8f08fb14184e8caf593a316a8e3848bae07040089040723bdf8cf84a70101d1c6d987d4ff97ba44f9fd87bac8e21785d69f9df5070400890001dbbf8683958df6c746e2ad92e0b88817a4d1fdcee2070400890001e5e588f2c8aaaae949acdaf899d29017d38bcb9886070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003af00
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk86 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨163,1,true⟩],397,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 432 0x23c989b98f9b0101ccb5a58f869581b93ffcd2fca19ce414b5eacdaa98070400890001d7ddef88ebf2a1ae41f3dedcc1f9fa14d084cde396070400891ee3b0b5ffb70101e2bca581c28b919844edc5a9c0e4d41584b8ced5930704008904071cf6b5e583b30101f6cbebe89ae7f09248f2d3a7b0b6ab15d386d0808e0704008904070407040700029d9dc58489c6d0fa4ff1eef69bf18416e395d2b9c4070400890407348f95b5efe70102b2849b8b8588ea8954cdbbdec7cfc717bef0d480fe0704008904070ba0d4f2a2f10102c4f5fdb4f6aa96f856e9e8a9f7c4da17e697d4d6bc0704008904070002e7a3afa4d8c2e1a85dd4c7e1f8a8aa18ceffd6bab50704008928928489d7c90102f6a09ca1fccca9b8608087a087aaf41983b3d7acb207040089000382c4b5d0a9e7bee862aeb5eda0a2bb199dcdd7e5b0070400890ecbc9beffe5010390d6eee082e4abb464e1a4d3bfa8c719d281d8d7ac070400890407040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ad00
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
  have blk87 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨163,1,true⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk86 (.nil))
      400 432 0xff2a2978e8d01508ab1f1cd96e8f721b1e3ccfbf3e80ecb85c0d2890704008904070407006181c6eb82b1cba6279683c8d8979e1082bbc3e0fd0704008911b8e592d2d701679fc8d1e6b0caa827f6c6d0ade3cc108fc8c3fdbc07040089006f93e0e0849ca08e2a9c81e6f8eefe10a9e2c4b6ba0704008927b2d8ebcbbd0179d28a9b9f9cc6d82cefb785a0c5c41185bdc5fdf4070400891cbff882abaf0101809f83b1f8db929e2f84b4cbc48eab11ace4c6d3b207040089000186a7b7eda0e4a8ee30d9dcb4d5edfc11eea5c7e1ee0704008904070001928db9b7e898e4be32fac9df939fff1295ccc8b7ab07040089040723e88692fa910101a2f9b48696c0a9e5378498aacec2fb12f1a7c9fee50704008904070cd7dfe8bced0101b1a8bfe9b3efedb83aaca0ecb1fcd213bff5cba9e0070400890001b9dd8fd5e9f5d7e73bf0f1b1a38f8413da8fcbe2de070400890001c2b8b29cfbcee68d3e88b6ab8ab4cb1481b6ccb89c070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ad00
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk88 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩],163,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk83 (.cons blk85 (.cons blk87 (.nil))))
      400 743 0xccf959fe89f0117f0d7e28df684b30fae8e8088fa9c09fdbcb6cff00704008904070b81a284f1a9011dc5d19bacb487a410facff492ccf70aa4e3b7a5ad0704008915f2d9d9a7c50121d7a2c8a7f0aabf12ff8391d3f9b40af3b1b8d0a8070400890407002695d09fc0d198f214fbf9c5bfc38e0bdc99bab4a1070400891ba0bbd195f3012897c0baadd8f5e615c2d780dd83940be9a6bad0e0070400890407002dc58acef797fa89179ccce7bea7de0caae7bbdf9c070400890407040700399ec58c84bfdf801b9e9e82efcac80da0dcbddfd4070400890407040704070ae6b4eedfa30145a7a59f9b84e6c71facbabab8c6f40ea3debffccc070400890049a6dff9cadf80d72082f9b6b6bfaa0ebdf8c0b5ca0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070014c093d2abd5ebfa0ddecc94aad5d409dbd2ed929106f9a7f89c0704008904070407001bd2bbb5eeb0c6ba11e3ffd0a88fe30bc6e98293c707d4e2ea990704008904071ac8a68e9edb0122f593b2b0c4b2e81485a0afa4bbf40c94968887c6070400890cbebff3e6af0127e789c187b1c08f16b8ff94aac18e0cf189a39a8d070400890407002d8decbfe0b98eb818e3f38bb3aaf20decf89cddc20704008908d38f84fbf9012fbecdd1bcc3beb419b7bebbd9dcae0dfcb68bf5f80704008904070035e8e9b7ff89acbd1bb983a49a85e20ec9ebb7f08907040089040704070043d2c294e6cdf7d5209884eafc80f40fd598a0cbf4070400890407040704071590cfc59c890151f48cf3b6b088e72585f6bac4f5ce10f082f8c096070400890056d0c5b18da8909725ec928a8bf7a6118efed6f1830704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407000000000000000000000000000000000000000000000000000005e400
      (by decide) ⟨81, rfl⟩ (by decide +kernel)
  have blk89 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨157,1,true⟩],399,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x1cff1eafc89a09e8e3fc182b7cfc0c213f085e2bba5070400890de394b2f8890101da9ea4b0bdc4c4a342ad8ae0eaa2e714a2c5f0fda807040089040708e69a87e28d0101edd098cacfdaafa9469fb290dec19014eea686e0ae07040089040704070407000292ee88cd87d1fac14cfe87b9dbbeb715f996aed5f70704008904070cb78fb8dfd90102a6f3f6d4cbb095b251c3db91ca98f416d1c6c889bd07040089040713fce1bf99cf0102b98de4da94eeacc453d5dcb0d6e7e116f7b6d2fb800704008904070002da9ba59bfbe38a945aa0d4e48cba9217dcb6efff860704008929c280d0f0f70102e8d2b99dc0969c835cc1a2b7a3d9c8188ef6fec18a070400890002f4bdbdcdaec6eed35ee4d1ebbdbc8018a89785e28c070400891894ba96c6db0103828e8cfda5f1db87618cacc0d9fff418dad794a48f070400890407040704070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨199, rfl⟩ (by decide +kernel)
  have blk90 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨157,1,true⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk89 (.nil))
      400 435 0x2ead7b2ecb3014d95d7c3d69ce7c42096b180a3f9d30e87948cadb20704008904070407005dbe86c0c3c2989625dfdbeeb9929d0fb7f4bf94be070400890407006b8eb7d19d9191ad28d7c38bbdcabd0fdde4ca86810704008901a7c282c78301759bf9f7c3f6bbe42b9eccd9eac9f710b694e3b9c70704008912c49ccca891017bca96dc83b4d79d2da9c1978ee99010dc84eeab8a07040089000181b6ade6d0b1d8cd2ef788a2a883c0119b9580bdce07040089040700018ce5bbdf82d3c5fd318db5a2f19dbc11c1858baf9007040089040702d3b792af01019d8384c38683c8d6358488a493ccc01299b5a4e2d607040089040712f892abedd30101aaefa196c6ece584389cdb9a96d3e912e595bac5dc070400890001b2fcdeb394bdd1d439da98d0fda0b712feb5c1e6dd070400890001bbafbabf85efd8ae3be7c8ceede1f013a4a5ccd8a00704008906db8a80eaa50101c4fdf6dcacadb7823dd2f4d2ddafd813d6e5db9aa30704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b000
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk91 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨151,1,true⟩],409,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 407 0x691d3b9ccc30101d280a3dfb8fdf7ae3fecd09893e0fa13c0d393a5be070400890407169188d3f1ef0101e4d4c5ad84cceec043cc90fa8ccbf51489c5bdc0cd07040089040704070407000288becc9685dda4884a8a9ffd9b8bea158f978af2aa07040089040726ade4cfacb301029be3d29e91d7c0dc4eb9fac4cce2a215e49cbc91fc07040089040711b4e8fcd0850102ada5cbffb3b2c28f50c1d0b7b68ae81688d5d19fc30704008904070002cd939b939f83b2ff56ece1e6a0cbf916e9ee89c3d8070400890cca96b096bd0102db84d69983e08ece5982bdcec0889c179abaa5d5e2070400890002e6b6c5cab3a69ebe5b9aede9dad5c617b2e0b3dee7070400891edeb8d7a5890102f3c5ab9ac8ff8ada5db7b4adf4d7a217e3accff0f20704008904070407040703fde5c28b0103c0a5c3e1ec8a90e868f3beb6a0a7e618e8f6efddfe0689c3c29f070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨204, rfl⟩ (by decide +kernel)
  have blk92 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩,⟨151,1,true⟩],313,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk91 (.nil))
      400 422 0x9cba1d0d0e3015fdec3facdb3bbfe2582f4e2bac6940ef9c0c1ccc2070400890067898ec2b68682cc279384b082a5fc0f91e6cfd5c8070400890df6c7808ec10170e5e9d3e8d0b0f029cde2aeb4ceaa0fe6ec80f59a070400890daed6988b9b0176f5aa868e8e9c9c2bcecde2d9c3f5108ba59682e107040089007cc5a3dfffff88ac2d94b48ffa998310c884b999ae070400890407000187bdbe869d8ea7bc2fa0a0e6cf9af910ecbdcea6f607040089040703aac4aea8a50101978cd4fff5c6e7c73383f89dd8d68511c1c2ffc6c8070400890407118cbfdac3b10101a4b682c3d9e9dcd0368d95c7fbab80128ab5a9e1d7070400890001ac9cad90bf85cbc137c3bff0d7b1ea12a2dbb7eadc070400890001b4a6c2e19090cacf39c6daf2d18f9612c794ccf8a40704008917f4ef97d5f70101bdc6c8a9d2c5eccb3ba996a999c2cc12f7e0e98aae070400890001c885e6efa6ce9aee3d8ea692dd8789139086f793b4070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
  have blk93 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨127,1,true⟩],151,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk88 (.cons blk90 (.cons blk92 (.nil))))
      400 583 0x4070023b2abac9aa7d0a213b8e2c39199cc0aef8d938a94070400890a98a8dfd6af0125a1bb97c1aea5c613faadcfc4dfbc0afba09a8ed6070400890407002a9d97f1dab7b2db15c4b782b39bdc0bb7ffbda5a30704008904070407003589dfeef6eda1f719a0dba6849b9e0ca5aafccdfa070400890407040704070ba7b6d4c39f0140a295b0dcf3bfa11d88d5d480b49c0d9ee9c2fb94070400890043fcb7b096c1e0f11dd8efc894a8f80db78fd184990704008902c187cc9dd1014aa0fd95dfa2e6921efafeb3cbffbe0dc3a2d888dc07040089040704070059fac69684d2e58624a9b4949a8d9c0eedadbac8800704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e97e0a78efb0120bac196c7fcf2fc12a6d0ddf5eb880ac0d389db940704008904070024e3fde5edbcb4ca149aae84a8aead0ba5d3a6df9a07040089138ac2beefcd0126dcbde8f7c3cdd614dec2a890f1a80bb2a3aaafdb070400890407002bf191a0a8e7d6b216b0c1f4f8e1dd0bf1b3bcc2a0070400890407040700379492bdbdd6c0bc1a9fbcd4b9f2f30ce383dd96e707040089040704070407159ad0a3be9d0142e4dda7fbfc92f41e9ac8879cbdc80de1a481bbf0070400890046d1cbd4f0d0b0e41eedf4bfa5b4910dfac488dcf20704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c400
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
  have blk94 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],127,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk47 (.cons blk62 (.cons blk65 (.cons blk68 (.cons blk93 (.nil))))))
      400 575 0x6fdd3ebe1a6e49b9d05ffda88b19d82df05c2f9ced0a9b80594c185a0fe0585b0f2c70704008903bdadeeffd50107a883d8d6f4a8c0e806a48dbdc9e6bffe05e4bca6a4d3a905b3e9edcab30704008904070600002cd2c09d8bb6a1bd15dd99f3f092cd0ae998ade19605c2b294a1070400890000000a9ee4c3d783e0e6d908acd59ca38ab3980789f1e3b4d080068a9ba693b60704008904070600000b85facba6c0dcd808d6acb7fee9e40789a093c7cb05ffaee09f07040089000000000000000000000000000000000008d7d29ae3afe39ec907aea8eeedd5b6b806a9c1969b9a8f05e9b9a0b6c0070400890407000bd49185eb81c5eecd0993dea2b698e2e907bba6c4ea92c606a9e5aa9ed00704008900000000000000000000040705000407000a81e799d8e9d6f5089585878ba2e406f5ee9fb89405f98188fa05bce4b60704008900000407000ea68eb191ce94ac0afadca2ccacc808cdc2fafcaa078287a78c05f9a2930704008906fbcef5cff3011182bfa2f985a4d60ccbeadfb3e9a109d3b5bac7f207040089040700149f87ecb4b9b6970ea8ad93b18eb60a9ea4c9f6e207040089040704070000000000000000000000000000000000000000040700000000000004070018a8a1f1e498909410a5dab2e4d3950bc2fcdfa8e0089eddbf9207040089040704070020e4d1d6c2d88ed4158bac969a95f60dd9f1e8defa098b99dfa8070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bc00
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
  have blk95 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩],379,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 598 0x2dd88f9e2e1feb3ac70c5f9bd97c4922584a1b289da070400890002edb988adb1f2db9274d3aac8cad4bd25ce90f9b5b20704008957f886b898bb01038098f9e4e9a381be789eabdfdaebfa26b0d0adefd407040089000395bbc19dacc9b3847beedf89f0f3a326e1f0888ce4070400894094afa581d70103a9d2d88bbd8beba60181b4e7b39ccde227c4afbcc78507040089040739bbafd486d30103cfbbadbcf29da48e018980d98fabc2f028d88ecb9eb70704008904070407040704b7968eff010495d48dc2b289d5e30195bc9fe5e481c92ace97a8da890ca7f6c7a2070400890000000000000000000000000000000000000000000000000000000000000000000000000002efb0d8ef84b9bed675a2b0948fbbc125e7cf85c2c60cb8bc9db807040089000388a4f4adbbe4b7f47ae2c6ebbeeb9327988ef9e2f10cd1a4deda070400890003a8cfaeccc0e5d2860181dbe182f3dbea28cca4cfe38d0704008907c7ac809fc10103bde0c9f3e4c7bafb0187c3af8cb39fdf29b3b7d0bbd007040089040719ebc294b9a50103e5adf6e19beadfa1018fbd95e6f7fc882ace9491c0b6070400890407040704070000000000000000000000000000000000000000000000000003c08293abb5b0fffc01889bb4b2f3acb029ceaaa3db900d82f5e19c0704008919fab3dccd0103e1beacaca2e1ecae018eff9b90b58bc22bbcefcfbdb60da4818dc90704008904071ff29da7e1010495ffd0d2afcbf0f4019bd9b3e5eefc942e83afc49fcd0dd5d2908c070400890000000000000000000000000000000000000000000000000000000004d300
      (by decide) ⟨189, rfl⟩ (by decide +kernel)
  have blk96 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨337,1,true⟩],353,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0x1f4aaadcba8d0ecd2559bd6d9dfb7de1eb18ba6e2f30704008904072bdad29de6db010290bfdfb89ec481905c83fbe18198d21fcabaa0cda10704008904071489bee1efcf0102a8c39efbfe9282f461c990b8cbdd8e20cdf4e4badb070400890002b6cbd5fc94f4ef966491f9c5afd8a420f9ddd0b4c4070400890002c594dd8e8fa3c68867e5b5d4d09ad321bbbaf2aba00704008907cfaaf3ef890102d5ec89828389b08c6afdeab4cae8f822938cca9ef2070400890002e8e2c284d2dcead66e9b859a94ffa922bef5b698da0704008950bb9ea7fcbd0102fadcf9988bd686e07392eae392b9942396c78e8cab07040089040747aec5a7bb9101039cb082bdbbe8c4e079f3cbc2f992e2249a81d1f9e5070400890407040704070003dcfed4a88988f7980185ccd2ff96fea4268b82a3d7e40704008907adcf8ef50103ee9081c2edd3a9d0018999a2c9c5858926b6d8d5c9f80afa9afeb80704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have blk97 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩],337,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk95 (.cons blk96 (.nil)))
      400 436 0x1e0cd9689adb9a6f451b8d0c39affaf1defae84ec9607040089040700000000000000000001edec8bd899e981be54e6dbf0b191e81edffec0d7b60ba3c995f007040089040700028ce9d3d5c48e84965ca091ddc2fa942096afabb7890bbcb1d79107040089040704072c93c6b885f10102c2e1fcf4fff6db906a9aa8b8f6b7c023bfa2c99597070400890002d289dda0f0c4e9816d809e88d5a5aa23eefbdfa89c070400890002e1f7e9dba880d58f70fd899595b1d624b6c1c0c4e40704008946fe8e85f7b70102f48c90b6a7c0a18b74b9cff7faeb8c2595f3eceaee07040089000388d8f8a8c9e19eae77fbb38ec4adc925c5cd82fdf40704008910e3aead8c8301039c9ee1c5f88ee0ee7dab8cf7e2ecba26a4ffafa3fe07040089040743dbf983bfaf0103c0eefccfabe9d2800184d8b0d4f8c7b527b48af1dd8d070400890407040707c2b3b5cb0103f0bf8595d988f1d8018dc5808697d79828f2dadee9d20bf6a5c4df07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000407000000000000000000000000000000000000000000000000000003b100
      (by decide) ⟨168, rfl⟩ (by decide +kernel)
  have blk98 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨331,1,true⟩],353,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0x1f080ece0f7bf8fca53dad0bddaed981deca0fcd8800704008904074697d2fab98101028bd6b782dbb699de5ab3bdbcd8fbd41f82f4bfb0da0704008904072eaaa4fcec9d0102a3a3bfb0cacad7d55fec8bd28ffe9e2084859d8f82070400890002b18c87db9c988a8062af8beb8ec8f020af8ae783e5070400890002bfb48de58aaac38665faa4faf5c9a020efd395f2f9070400891493b6bae6eb0102cfe5d4aae297fff2698bbcc0dae8c121c5dea9dcbf070400890002e2b19dcaa1a8e0ab6ca1af9cbedcbc21f0e3f3d1a20704008910bfcf96efc70102f482fdf5a997c1c4718dfdc5b5c8c022c6ef87bae80704008904073ef59cb1f08301039589ea86d8cedbd977dfb7a5dfd58423c7ffe59990070400890407040704070003d4c68be0bbdeb1c101839dffafbbcaf025b4debbdbb0070400890bc08199ef0103e5b0d28f9dbfcf890186e2bc80f2e7dc25dfd288d3d60ae1b2bd960704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have blk99 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨313,1,true⟩],367,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0x67bdfce0a30101fd9abde2928ce3ca55c282cfe0a4dc1daca39bdb82070400890407359b85b2acf7010293c4a0ceaff4d5f85ad4fd9edce1cd1ea6b6c78bf8070400890002a0cd9cf8b281dac05d86c2dcab9ad31ecf92aaf1c9070400890002ae929fe9fbbfba8260b8f2ede5d5841f8c9c80ca84070400893ec2bdc6b6a10102bdd2b6a4ffc3efa663b4b2e58ae79c1fddd3c895a7070400890002cf9db09b8d8cc1aa66b4ada3bbf3f62086afabfaf90704008901a59ac7b3b50102dff58c8d81dbf1ef6affb5ec9ef6c320d7e6f3c69c07040089040712f382bfefe90102ff97a0e2af81a0c571a2face939bec21d1fa9ef792070400890407040704070003bb9cb289d3dee0bd7c9284c0a9b0d323b1f383e69307040089040726b2d0e89ec50103dbc5f6a691a0ccce0183bbfc9b90d49824c0b4a189f10704008904070f8d8c96cec30103f8f2f3daa0f186800186f5e8f8a8eda524fdbdf6e2ac070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨183, rfl⟩ (by decide +kernel)
  have blk100 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨283,1,true⟩],367,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 426 0x1cf6a5f1b0910101e58bf3d6c2c7ded34dafcb9a9793e91ac6c6b5cc9c0704008904072caebfbddaed0101f9a5c2d5ae8ffddc5283e59eb2879c1bb588e2b1bb070400890002858f95d3d6b1e0d554989e9985cdce1bd9f49bfdf007040089000291af939ce2e2aafb57a19fada0be821c9195b2b0c00704008906cfc788e19b01029fb2aef0db8cfea759f8cda1dae5881cdaeca5c9aa070400890002afa6f9f796888dd25cd3ffaf8cc5d51cffd7df95e0070400893fbeedeef9b70102beb3a3df95a397e260e793d7cec39e1dc9aed2aeca07040089040745bcb9b2a5b30102dad8a6d0bf8093a466be95bc93e7991eb7f0ff93e90704008904070407040700039181c7a3d18a848c70a8e2b1e0afce2082bffbf88e07040089040747edbdbc89e70103aea187d6a9fd9fc076f9b0ebf4b0fe2183b885c3c80704008904070af3d49198f10103c8e89fffe4858ed37a8993c0f09fa421bad99bf697070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a700
      (by decide) ⟨183, rfl⟩ (by decide +kernel)
  have blk101 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩],283,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk97 (.cons blk98 (.cons blk99 (.cons blk100 (.nil)))))
      400 607 0x4070407000188b291a181d9e7ca3789abdba1b2b016c2e68f9eb4070400890fbfc6e98cd7010191948ab3f6e7f0f2389185fac7bbf016d59bec84ce0704008900019ca391f2b8eb9ba03badd0eea8ca9016fa87a5d184070400890989b5d4c9bd0101ab82abc8baf996fc3f8ae9abaa848e17faffaf9cbe0704008903f09485f5af0101b4a6a2b4aaf5adb042909e9cddbf9918b2a0c5cf8d070400890001bce9eba7f8dbe48044bc9193f68dd7198ead95ce920704008904070001cdb4e68deeb1a78847d29eddb698ed19c5ceac80e20704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000000000407040700019eb384f9e48ec5ec3da0bfe4eca99818ddf0c982f80a8ed68ea7070400890001acdcd1e69385f6d941cdacaeb2c4a919afa7fca4c50704008904a595edaee70101bd82bdcbfecfa7d845dce1fca7aa931abde999c8a30704008928b4e2c8d89d0101c7a3b9addb89a489498b95b3cde3ec1afaf2efa0de070400890001d0d9f4eca49dfaf94bd6d0e78accec1be0d8a8deea0704008904070001e384aaa1e489f8b14f97bde9cd8dc81c9de1feb7a4070400890407000000000000000000000000000000000000000000000000000000000001bea1cde9a09bb2e04697bba9b48bc81ad48ef7e6980aa7becfc8070400893ab299b9d4bf0101d2d4faa9deaeeba54da1dcf4c4ad841cc08ad584f4070400890001dcd0ade28b92bbf5508090cc96f2de1dabd8cde8eb070400890407000000000000000000000000000000000000000000000000000000000000000000000000000004dc00
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk102 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨277,1,true⟩],379,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0x39a8d9fe6c30101f485e389fac8d2bd50a6e0b7f6a8ab1aeb999b85e2070400890001ffcfc7b2ddd4fbc052b5b0bee4be991b8fa1b2cd920704008900028bcec3f3dde9a7fa55b68ed3c5ecce1bc5add5f899070400891595a7aed4b5010299abfa99ba9bce8e58869fadeae4d11c8dbe8586f8070400890002a8f5d5bce4d483a75adaa9b1b6a2e81cb1c69ccea70704008922aa89d1ccd90102b7d9a8bcb2e4d2c55ee2a6b9f1d2c91cf9d6cbdd86070400890407338a91d9d59d0102d3b28e99dbe6aa9e64aa819efaa9bc1de5ef92b39407040089040704070407000388c8fedc83dfbeb66dfa8ee284fc991fac9c93fbd90704008904074091a892a6a90103a599d7f9c8c2fcf074b8eec8eedd9220aab8e6b5bf0704008904070ba6c5e1f3ff0103bf99a8edd7efc3ca77c09c82cba9a320e0c589e0c60704008904070fc4dec8b10103ecb4e987e6e2c1bf0180af91df8cfcdd21ded48582cd098285f1ea0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨189, rfl⟩ (by decide +kernel)
  have blk103 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩],277,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk101 (.cons blk102 (.nil)))
      400 404 0x64f1de98a3c890d02c89bfb6dda68613f7d0d9f1980704008901d78ed5e1a3016e9bf29bbf85c9e22dfa8f8cdba9f51489d4e5d4f00704008904070407000185c2cea2a4cff0af35f4f8b7eba0d216868e8ac8bc0704008914eb91c6a5b901018e8cf89abb9cbbb536f9e581abb2e916989296ac9407040089000198fe858ec0b2d5e23a8dd894d9e4f216bc9aadf3c307040089259cf197fdf30101a7b5c1c7e0cead9d3de0eae7f7afd917bab780ada90704008901dffcd4d9e10101b0c0b7b5d4be95d240de86b1e0d1bc17f0c3a3d8b0070400890001b8ed8380d6b4f9824383d19cf2818618cad7decae70704008904070001c98ba5a3bd9fc9ff469198c1b1cea81980e481f5ee0704008904071a8ce0c8c8df0101e0a2cba0ffb9f7a24bdf8cf5eef6ec19ff80d4afd40704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f8190c0e6db9af62ea4a9f3e9e491149c8d889cdc0992cbc88007040089000000000000039100
      (by decide) ⟨138, rfl⟩ (by decide +kernel)
  have blk104 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨229,1,true⟩],397,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 426 0x3280c494fae50101e8f8d4dfb390ccc248f3b08eeae19817a2cc80f3e3070400890001f5ebb1e9d9b3b0ce4b8cf9c4848c8217c0ba8892e507040089019ca6b8b2c901028289cea69ef0a8e34ebbbccc8acda717fc9696d0e807040089040727e8a58796cd01029980cae3c297e1e95388dfb5aebbd018d5e0acadee070400890407040704070002c584ba9f998b91815b84f1e4a9e0f719f9fdd498b7070400890407040704073d95c5e7db8f0102f2a1efdcf6c2eb8462f8e090a3f9a11b8fa3f8b3c0070400890407000399b4f5dfa0af80d46addc8d5a7fdd21c86dc95afc60704008934f08dadf6b70103aabda2b1d1c690c36db2edf1c5b3881cc2b8a3edca070400890003b8bcef86febadb93708bb5ba8293c01ce0a6ab8ccc070400891b9ffe97969b0103c8cbfb98a0a8eac772e98dd0a4a5b41d9c82b9cacf0704008904d5829ba10103dae7e6dcdaca95e174d3bdec83cabc1daaefcedbf507bbc1e7de070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a700
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
  have blk105 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨229,1,true⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk104 (.nil))
      400 433 0x9aff4cab7f3015ba0eac7f4ffc584268697cacca69310cfcbb2bff20704008904070407006ec6b6acbc80b6d62cd1de9cba92dd12a0cde598fe0704008904b4adedffa90175d3e6cedec18fd32dbfddb7caeab012afc4e8e8bf07040089007ed59eeefceea9ed308e92c7e3bafd12cdb2f087c10704008926c6cde69ac301018acef1c28df7dfa43390f6cce28cb713b5f489b487070400891ce485e9d6d101019291dfc0a184d7dd35ccc7d9f9e3d013e2d994a2ca0704008900019986c0c6c3fea18d37bfd1e4d19c8014adaca6b08e0704008904070001a6bf9ed0b491e1bd3a88e6e18cf9fc14da91b19ed00704008904072ae9e2fec3ef0101b9d887f4e6cbbc963edb9ad3ad8f8015c2d2cacb960704008904071081e0e9c9930101ca87e6aede8df8c442beba8498b1a9169c9ce0a89c070400890001d3d2d5ab97eed294449ec2ecdbc2f716ba8ae7c79d070400890001ddc9c9abb6a18fee46dd8985f0e1b016e6eff2b5e0070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae00
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk106 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨211,1,true⟩],397,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 431 0x17f7d8e9efa30101d6e5b6d9d0bcbbf6439ca6b39adff215bac19faccc070400890001e2d7c4bac59791cc459ff7cb81a3bb15d685c0bcbc070400891dc296cda0df0101edfbdcbdf7b4d98e48acf4f2f3fbaa168d8e82dc9d07040089040704070407040704070002abdae0c8b18bbffe53f8f6f597c6da17f7929ca39a07040089040705acb89aca8f0102c1c8cafd98c2808358f395c7b0c2f118d7c1909ae407040089040728ca8ae1890102d5b58aa6d28289e95b9df9d5b597a01980e7c1f2cd0704008904070002f9c1d7c5c2ebc39962b58cd3e8e0eb19eef8c6b28f0704008935c6a4aa9ea10103899feb81aae09bae64efe68c9293821aa68188d1f00704008900039693ebbbf0aed7de67adc1a1e896851ac1c5a9e1e10704008939e780aa87dd0103a58297e08de1c2c869eff9f3ba83f11af8cdec81c207040089040703b7a88fc70103c79cd5b4a0c8fdc06fb4e499c1fce61bafcdf784d206f188a3fa07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ac00
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
  have blk107 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨211,1,true⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk106 (.nil))
      400 432 0x9e6a9a0d5c5015492d7d8c99da3a1238adae1e6d4de0fa9e7efa88307040089040704070065f7edb0a4e2d1842994c4b297ddc210eac5d79797070400890ba3e1c8e1ff016cbeb082abdeef9e29f9facbf6cf9a10f8a7e7df90070400890074e5f8c393c4d9b22caea8baf78ba21193ec88ef8007040089019ee0f083f5017fe8b3bffef7a2862f92fb82ca8f9a11f49afce6ca070400890681ebe0e397010186e09ec49ddf90c231b68099839ab8129dc1aebeb30704008900018d9087d0dd89e092339691ffc4f68d12e2ac81a68c070400890407000199c2dc91a0dccaa435c5d48cff9aac138bd2b2fdf50704008904070496c58986a90101ab9c8ed49da2868239e9dfe6b4b88813ec81a6f5bf0704008904071bbfeedac6a50101baa8c7ccc3b7f6e63da7abd0e594d814bece8aa591070400890001c393eac8add8a2d43ef5f9ddf894da14da92abb582070400890001cca7dbb0a7b686ea419bd6f8e0ed951583b8dd8cea070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ad00
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk108 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩],211,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk103 (.cons blk105 (.cons blk107 (.nil))))
      400 538 0x40700288dce94a6c1f2b016849794bef4b20ca8ac9fc9db07040089048e81cfaebb012a9cc9e8b0d7dfc416cec095d095a20cb68eb091d4070400890407002fecfaa7e4a3bdc618b3bdeec6c2820cfaf982f9ad0704008904070407003c92b686b8d18cb11ccf98a5a9d9be0df6ec9880e80704008904070407040720e9cac1c8eb0148e9cae9f2889fb420f88fe0a58f820f80c1bdd09a07040089004d8380cac782bec421d380d8bebdae0f9c85dee08b07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407002cfffcacfbbc98be188ceba6c5abbc0d9ed6b584c807b39efcd30704008904070033f2c483a3cdb3f21abbb6ca8b829d0e8790e2eae0070400890407040700419cfadba4daf2fc1f84dec784cfb30f8dc083b6a707040089040704070407029ef4bbfadd014efda3f0a2dbc3b423dcb2cd81d78810a2e6a7d1b0070400890053c48ebcebf2c9a424befac3d2c2d110c0d4aef0b20704008900000000000000000000000000000000000000000000000000000000000000000000000004070039ddeadaabddd9da1ce0c58ad0c6c70ed4f6eebcb807e4efff960704008904070407004cc297fdb0be9de0249284dbab9b8211999ea8cdd208afa9c2fa07040089040704070407000000000000000000000000000000000000000000000000000000000000000000000000000000000000049700
      (by decide) ⟨105, rfl⟩ (by decide +kernel)
  have blk109 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨199,1,true⟩],403,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0xce3a599f8cb0101e0c7e5f8b2b7ced644a39ab7ba9a8214edddf5b99607040089040709c192beac970101f4c1d0d1d296d4c848a3faa3af86fd15bbd78ccac50704008904070407040700029ae9cfb996b6b4d04f9bcfd5e0dff216cacaccaab20704008904070898e2fdadbb0102afb9ebc3d5cdbae453f29181a59b9a17a5c2d1fed407040089040736edfd96c5bd0102c2979c82b9d6f3d7568c8ad8ebaba017ccbf9dc7ab0704008904070002e49fc3b4af93efc75cefb9fdbecdd118b4b691dec00704008910f7de96f2b50102f38c9bb6bbc6f7f65f98b69deffdd418e8b1cbea8a070400890002ffa393df91d1aae661c49ebcac97de1982afa8efef0704008918f7b1b5fda101038da6aae5ac87a7f263f4c28af3989a19b6aae2fbba070400890407040708a1d5e7d30103c8cb8eeaebafa9836c83c9e3e79fa51ab897f7929406bfb7a1b707040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨201, rfl⟩ (by decide +kernel)
  have blk110 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨199,1,true⟩],311,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk109 (.nil))
      400 418 0x6098e7b2eacee2ce26ebddebabba840ff195cdeba807040089109b9698b2eb0166b08bcfb4c884a627cbb8d9bebd8c0ffe94bcae9a07040089006e9bdefba2d3ceb429eeb787d9c0e410989299b480070400891d8adff9d5990178cedfbecaa1cec82cbefdfbe4e6b210f38a9f88a2070400891dfecfb7b3e3017f94c8c6f0f0e1842ed1d0c389befd119a86ead0f90704008900018596b78298bc8a9430a59291bcdceb11db81939fb6070400890407000190efdabcbeb9909432c3c7d4f685a11281fddee88e07040089040703d6beafb3dd0101a1c9bde99786b79f36c8e39de3fe8d12dcf5e4bcb0070400890407068c958b97890101afe988b5dca9a0a839eda283edd6f813aaeefbcddf070400890001b894ce86bc9ed8a93bb09ea9b5f5f213c4ecd8d3c4070400890001c0e6bcde9dc480e73dc5b5c5abcaae13ebe9a49c9c0704008904070001d5f4fbc5e2aefcf641accbcfd4dde114b9e2bbadcc0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨155, rfl⟩ (by decide +kernel)
  have blk111 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨193,1,true⟩],399,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x1cfc3d78bb0faf2cb3fb2f5d1febaf413ebd0f8e6930704008905fea8ebe98d0101d9edead5cff989b9429ead99dda9ad149e85eee7d20704008904070891f7dda6a10101ed9bb89aeefcebc2468fe68695c9a014e9d59fe9f007040089040704070407000292b186f1c98beefa4cecfc8685acbd15f4a6e4adfd07040089040720d0c0eb8b9d0102a6b2bbe6f493989451b1cede9fc7ae16ccc3b2f0cb0704008904072a92b9ba81ab0102b8c8a4f0adc1a8ce53c3939ac6b59f16f2ab8bb1da0704008904070002d9ceb9abe5a885de5a8cd0d2a9c48417d794f7b4d80704008914c380dc83f30102e882b3d183faa6995cacdea6def2fd1889c9edb697070400890002f3eae7f0e2a2d4a95ecfcd89ce98ca18a2e4a8b6f6070400891ff0cee2c3e7010381b8b4a7fb9a9ac860f6e696cfe2ae18d5999eb8b5070400890407040704070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨199, rfl⟩ (by decide +kernel)
  have blk112 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨193,1,true⟩],311,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk111 (.nil))
      400 418 0x5da9a4b48dc4ebb325d7aac7f5a8a60fb4bdc995b0070400890e8be8a0e0ed0163a8f9b5f8fccee926b497e0a2b4850fc18ae6d5e007040089006af6d297aa9b88f628cebeae8adbc60fdaa5a1d6bf0704008914a7ffa5f3af017581f5bdeff6e4e92b94ffb8b291fd10b2c1f0998d0704008915ced6abafb5017baeddc89ab9c9a62d9fb8d88cd1a010d8a9c8da9c0704008900018199cedaf6959f962eecd29ab8d09a1197abdc9c8b07040089040700018cc699d28da7b38b3182c1b8f1badc11bd93b4dd9a0704008904072887dcdbe58b01019ce095b3d3f8cfee34f8a4f9bbe1901295b0839fe80704008904071dfbed8ed0bf0101aac9a8eaa8e1f58938909d9db1f88712e0ffb4a286070400890001b2d4ffe5c3c1f39439cdb0cf94e6bd12fa99efa2e6070400890001bb85edb598cafde63bdaa4ebd0f8fa13a081c7e3f5070400891fbdba8c91990101c4d298d3ede8abaa3dc59cd7cadecd13d2b6bde5b407040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨155, rfl⟩ (by decide +kernel)
  have blk113 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩],193,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk108 (.cons blk110 (.cons blk112 (.nil))))
      400 493 0x407002be7b0cca4f9c79a16abc5938281e60beee1a387fa0704008904070407003787f1b1ccc7a5e61a99d283cee3c90ce098accba8070400890407040704070ce19689fef10142d5f1e3c1b4fbb41e93ecf3c8c6fd0dde9cd3cf85070400890046c1f2d8a292b3e41ee786edaab88a0df7b78ecfe4070400891d9ffecf929f014d84c4e99dbb81be208f9df98183a90e8484ac9094070400890407040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070025ecb48cd881e8ca14e5a787c2bdb40bcfc5abf1dc070400891ad6d1b09cd70127ec8dedbea7978e15abb89489e6f40bdcc49ab4ce070400890407002d93f3eae4dceed31783c2dc98ecc40c9dbec3838b07040089040704070038e0ddcdf0cac7ff1b80e9b9c2b5c60d92b4a5dd920704008904070407040702b992f8d6c70144dcba90a6fbb2891f8acded9289d40e94a8f6fa8c070400890048d7ccd3d98d8cd91fe0afbbdbe4c00eaea6d3fff10704008908fca8ebb7a9014fb3f5e3d6dbe28a218ddcf1a2f3e60ebba5c2c2e4070400890407040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ea00
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
  have blk114 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨163,1,true⟩],423,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x407040704070001e8969c8bc6b792c94183d9f7bcabb812c4f3dcbff80704008904070b9c8ee9c7ff0101f98dcd978cefeb8644ef83af83a494138fc797aaa207040089040710f1afc7b699010288bdd195f0d5b1a246d6bde38de79e13afc6b0c5c60704008904070002a4b98780f48cf4d24c9ec1fac094841484eef3e3d2070400891bbef39ba6b10102b0d1acd5edfb8dcc4e92a6d389bdc914afc395b2d7070400890002bad18cc8f5b9a3fc5088b68bf89ce814c4eda69a9a0704008901baa99497ad0102c692e3f586f8d7f352829ad19ed59414efc1c7e9a0070400890407040704072887d4f2d08501038b8499abc7bca2f95cb89ac2e996df15efbeacd6b10704008926c8c2c08ae30103a4d4c0dcae89f5e360d5cd939481ac16cfbbf8a89e070400890493a6ce9ddd0103b5dfec8aaab6829663c384aba2f0e016efbb91c3c20704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨211, rfl⟩ (by decide +kernel)
  have blk115 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨163,1,true⟩],331,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk114 (.nil))
      400 430 0x18dac79bb6c5016381e3baaca0d48d24c386e7b4ebf80defd885eda8070400891ca2dcf292870168b1c6ceeaa5d2cd26a4c1c19caccc0e8fd79f88cc07040089006da9c596cad3889d27d292c7a491860ec580c98bb30704008904070076f6d5be97cee1e229bda2acdac6800ee4ffe2a6d807040089040721eb9dfbafb9010184d1cba884b3caf62ce5edc3f2d09c0fafd39d91820704008904070bbed4eedef5010190aacaf1a6fd9ced2fbf859d879dd60fefd1cfc7ca0704008900019796f8c0e7f1f9a830df8c8bef99b81084fbe0af8d0704008900019ea2e0e7ffedeede32c2d1ab8be1f810a4faf9cab1070400897dea9a8fd30101a6b2919fc9b1baaa3489b7949adcb910cfcf9b99b7070400890001afcda0e7b9f6bef335d2c7ddcf8cd410e4f9ac80fa0704008902a1a4aa88cf0101b8ac82a7e3c0afac38868b858cf688118fcdcdd0800704008904071cf3c4aeebab0101c8dcbe88fefbdea13bab80f49694cc11cfcc8086c8070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ab00
      (by decide) ⟨165, rfl⟩ (by decide +kernel)
  have blk116 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨157,1,true⟩],443,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 422 0x1dfddd3c3f98cccf23ed586a7e0f88411eecff4c3c407040089040727e0b7a0f3c10101f0869dbaabb5c8b642aec18bfdd0a812b6c7f89c9a07040089040719fbb28efaa70101feeeda83e4bfe699448dc6a4e8f19e12d5b29eaff5070400890407000299e7fcf8aaa18ae949bbd8cfab8ab713a7cdd9b9ea070400891994edeff68f0102a5c7c4f0b6aebbf04ba6cedbf8b2f213d0dbb6fee4070400890002af98e0dac68acdc04d93e4d99a9dd413e5a2a5e1a10704008913bcd090b3930102baa4edb7d68bcac84f84bedcfb9fa8148eb083a69c070400890407040704071ec681c186bb0102fcd5d5e8f892b5c25989fe8afdf6dc1589d99bf58a070400890883ddb8f2dd010395aedabcd5c185d85d93d985b8989015e6988eb09e0704008914879b8dc4e30103a5eac1e4a79abaa65ff3ebbecbe0db168582b4c3f90704008902faf4b3890103b598f1b6f489bdf862acdee6e4acb416ae8c80d1800591dbd8cd070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨221, rfl⟩ (by decide +kernel)
  have blk117 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨157,1,true⟩],337,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk116 (.nil))
      400 412 0x13a5c98ccdb90164cbdbd093eebaee24f2a9d69fbeef0dcdf9fd91ef070400890069acdcefa8ac9d9e2699d2d0a084b50e81ab9288880704008904070072cd94d3e6bd84da27fc9c90d5fbbb0ea095b89be407040089040711c18ba0d187017fe8a2f2c1a5e3c52b95af9fcab39f0ee88dbbf4ba07040089040701edf1ddefcb01018b8aeba5f3b5f1ce2de280b6cbbee60fa5e2889bf107040089000191d7aa9fef9594932efc9eb1ce8a840fbaa8f6feae07040089000198c291befaf4ebdd30d7c0d1b190c40fd9939d928a070400890ae8c9b085ed0101a0abdcc8a8c08a91329789a0aadc821082a0fad784070400890001a99bfcad88c2b4c833d8f1dff8e9e71096e7e9b9c20704008910d995919af10101b1d287858181ea9036819de7b085b410bff5c6febc07040089040703db8ceeb6950101c1b6a5d29be1f59a3996ecd6fcd6ef10fdca93a5f307040089040704070407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨168, rfl⟩ (by decide +kernel)
  have blk118 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩,⟨151,1,true⟩],443,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 422 0x1d7a58afcabe2879c3ca6b2d885c4cf1198ac8cc78f0704008904070bf69dd7fcab0101e6feedddc9fba5e63fedfee8f7fcbc11ddc8d98e9107040089040714fc80c8f1cd0101f59fe2f1d8aa9b9041c4cee6c3fb9d11fb9e8c9aa407040089040700028f96f2efe0b5a18046d8efa49680ea12caacbf90820704008919b2b7d8b9c501029abddd8afee1ea9348baf6e4e7a89b12f1f3d8caf1070400890002a3e0b4ec96dbf7834a9f93a6bc9ec01385d7a5a8a80704008914b0e7e58ff10102aeb6f6faa59ebd9e4c86e2e8d7e9bc13ad9ebee3970704008904070407040707f4dffeaaa90102eea792a6a8e8c88b55dbe1d392d6d914a3f48b93e40704008911f1affdb4df01038688f49cfcf895cd59d1e4f7dcaef314fcf4a4b89d0704008915fec48dbde1010395f597bea3fef2b55ca4d2d1f4d0d6159ac9d7c4b00704008904070003b0e7c8b2afb7d2986182e8c6bcb38215e9d88aba8e0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨221, rfl⟩ (by decide +kernel)
  have blk119 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨103,1,true⟩],151,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk113 (.cons blk115 (.cons blk117 (.cons blk118 (.nil)))))
      400 618 0x65aff4c88685b2a024e192d99bf7e40dbdd5db84dd070400890407006ea3d3e9b5aba7d126bb95f4d1b0f60ddbab8e90f007040089040715cccf8693ed017afefabcfe97fc9429c4f0fba296a20ea0c7dad7f207040089040706f2c9bbead9010185eb8bdabfeec6af2c84fbd08fdff50edbf2c0f0980704008900018c97dbfef6b8aefe2d99b0d7acfacf0eefd68dcdd007040089000192e1c295f5fbe8dc2eecaff7d6bf900f8dabc0d9e3070400891ecb8ba3a38f01019aa5a7f187ced9f830a4dbacbadbcb0fb4f2da94d2070400890001a2ead7f2d78eaa9d31df9be2a2c6fa0fc8d6a6f2890704008910cbd9e2a1bb0101aaf88be29ec3a4f333fcb0c9d394df0ff09dc0acf80704008904071da4bb879cc70101ba908d9bb8c88c943782d8b9e3999210abc8a6c59e07040089040704070407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c909b84bffb015fb4f9b9d1f5eaae239988a48297c40daf8fd6fe940704008900000000000000000407004efbd5babc9397ab1ff1aa96e6cfcd0d8585b1e7da0704008916a7c28bddef0154859eb6cf83c3bc20bff3829686e10d8fdaba9bbb07040089005abd92a3d080adbd22aee2ee80e1ad0da584cb82fe0704008900000000000000000000000000000000000004070010d885b2f393c7df0b97bdf5f0d89307f4a8fafbc205d3f2b1a607040089040704070016c0a5959a88fe9f0ebcd38ab689d009b3e09bc894069eabf58a070400890000000000000000000000000000000000000000000000000000000004e700
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
  have blk120 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],103,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk94 (.cons blk119 (.nil)))
      400 479 0x289d796ebb8808df7028be2f9e59d9da902afa8dcd2f9b902e498ab84cf03aa8caed7070400890407040706000407040706000000000008ccd3eeba9d0105f9f59792cab89f87058ec482d9ebe1a204daddf9a3e2a604b391d9fa9407040089040706000001d0f8ad83c68ce5e339e1d7f5f689cd1084f4cc879c04beffa9de0704008900000008aafbb5dbf194edca06e5f0ed82acfccd05e1b1858d81d404f9bab9d2bb07040089040706000072ada58f8de2ccc3279efdfdd1a08d0dd7f1ac95ac04f0d0aca007040089000000000000000000000000000000000000000000000000000000000000000004070407050004070407050007b39ce2ee9d0104e5ebe1d8e7bfa7b304b5a1eda6bfffac049090d795fab0048484c9b9cb0704008904070006bd96e9a893dac1f105bef0cbdaeac7d004dbe8ba95aac704ac848d85e80704008904070008d8fed58eb0a3b2d506ea80c2eb8bffc105c8c895f0cafe04dc83c4c7d807040089058ca5bc82950109df9ccfb593c8ddca07bbfaac80f18dc905eed89ca39fbd04e483b8bdaa0704008900000000000000000000000000000000000000000005aca9f1d28ee7d604f695ffd5dfca04cce384aebb04bfa594ee04c3e8fc070400890000000000000000000000000000000003dc00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk121 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],89,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk120 (.nil))
      400 643 0x407000484eda9ebd7869de103b690b183fbe6e002f8b0b7eee59702dacbf4e9d80704008904070005b5e1f5b8d2bf938504a0e682da83c3d103bc959bbd95ce02f8c1ba86880704008905add3cfebc5010689b888e4e0a6d9da04d3f0dcca9494b903d3f792c28b8d02fdbfdaf5ba0704008903e39f8b8e8f0106faa18ed0a4c39cfd0592d890def5a59203f8eebcad9491038cbabdc3d20704008903bfa0a7b8b10107f6c4b8a39d92d98a05d5bd8cad9ba3c20498e2bcf7a3da039bb5a091ea070400890407000a87c7efddd8a8929b06deef94cc98aafc04e29aa3e3ecb603b4acc4bee60704008900000000000000000000000000000000000000000000000000000000000000000000040705000001ab828c91e6c98ee401c8e9e6aa85af8c01f09eeeb9bc9e02aac6d5888302faaebbd007040089040705000407000390a4cf83e982b5c002f5fedad3f5dede02edb6b7adec9802f0a6de8bf607040089039fb1d180c50103ebb7d1d0a0bafad003c4c5d3ba9fddf003a6e8a8ccec8e039d90f5eba8070400890407000597eab3f1f8d99d9e04b2dbf2ac83fdd103e3b4a7e7fcc403bd93cff8cc0704008904070006fb869dbccbbf8fe205bbdc87b89befcb04babcb0baf0b203e3ca88eef60704008904bff3c0fffd0107e6c1fb8bd5d8b69e05fdaa90959acbb604d8ffa896f7e703e9fde7d7fe07040089059bf6aacbb70108f7b5bab1e9bcf39a06cdffccbfbffdd80588b6f0a4b48b03fd998493930704008906e993b389010a978495fb91dac7c807a3e3c2bcf0e38805b1b496c699db0490b4a0cea8070400890000000000000000000000000000000000000000000000000000000000000000000000000407050000000000000000000000058000
      (by decide) ⟨44, rfl⟩ (by decide +kernel)
  have blk122 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨79,1,true⟩],397,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 624 0x2c7cbce9e8eda84896489d48ab5fdc61fa8f1f8cfbc0704008933dbaaf4cca90102d7f2d68dd5c2acfa68c7acdcf7d2be1ff8bc8cc0d20704008904070bf3dee5bfad0102f6b9d3d8abdeeeb76ed8cab3c4e6c220efebaaaab2070400890407040704070003b18fda82c8d7e3cf79a7fc8ae6da8e22cad7a181ce0704008904073393efa9c7f90103d0dafd9afc96929c0180bcc4f2dcb19e23d5f983e7d40704008904071589e58f810103eba1d0c295fcfe9a0183a3b8c2ed82d323fdd3dee5d609f9a2be9007040089000000000000000000000000000000000000000000000000000000000000000000000000000000000002d9d2dcac8c919c88698bbc8083d89c208da3df82830a8684a6be070400890407259bd3ccb2b1010381db8ef8a2ab91807282d8fb86f38221eeb1caedc5070400890407040704070003be9383b2fa98cdb87cfafbd0d3c2c423cfe7f9ac8407040089040741b0d38de6ed0103ded7f3a18ecdf3ad0184ab8ce4f893a724dfa1e8b0f20704008906ceb5bb950103e782d8eea6f8ac990185beb4a88ceee824f3d688a9920a9fc7f798070400890000000000000000000000000000000000000000000000000000000004070407040704070003cb96ace3abd9b7a00180cdfb96c0aafa24d4f8d1d6ba07040089040750a9faf7e3810103ecd4e9a7a185d4bf018899d4d793f5b125e8caccfa9007040089040700000000000000000000000000000000000000000000000000000407040704070003f4b580a2edefe18f018af8e4849088e626f5a5e988d80b8c87ae980704008904070000000000000000000000000000000000000000000000000000000000000000000004ed00
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
  have blk123 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨79,1,true⟩],379,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk122 (.nil))
      400 456 0x28da6f68fd6a5b1bf56ea86beb8ebbc1cc988b1c0b607040089000299f88888d9b6e1b559ffb0ee83d2f31d8287afb3e40704008928dea8cbc8b30102a8b3c899aba08a815ce1c0ec89e3ec1dce8681f8a0070400890002b8e7ffe68e97cfe65fc7e58787d8e21df485ab9abe070400893eb9bcd1b0af0102c8b0f4b0949ef4b063ebcd84cdf48c1ec083fddefb0704008904073ab299c5fa8b0102e5c7bae8b9ecbaca69d9b4c8a1d3e31fb281f9c5d60704008904070407040700039dcadbf9feb6c4f273ebbce283bdbc2182fe9cc1fc0704008904070cbbbfc4dbdf0103bbdfcc91e0c2c0c17ad6d987b2de8f2287fbecf9e60704008904074ae487c488b90103d791adcaa2a8f1f07df38093eca7e222c0faeaed940704008910ecabc6970103edb5b8a3d5e8b7e10181d7f3bac39ea922d3f0f1fd8e09bfeaa8c50704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029bb7d4e6bae6b7d95abcc59a80a0d71d95e3afb2d809cccc90f2070400890002aed3b1c3b2e0b1d65edbe8d8d8bed91e9df999b88009dfdeedb60704008900000000000000000000000003c500
      (by decide) ⟨189, rfl⟩ (by decide +kernel)
  have blk124 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨79,1,true⟩,⟨367,1,true⟩],379,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0x3cbdcfada9d90101f981a7ffd195ab8a51f7f09a9a86ac1bb18b8cb7bd07040089000284e99fd19ea2a990548c8196808b861bd5f19ff5be0704008900029187baa0b190f0ee5794c9bfd2b2d91c8d8abd92be0704008941bfaec4bc8f01029f88d2a1dba9de8a59ebc5efd1bca61cd6d6e48ec0070400890002aefaf6968debacf85cc6c5da93c09f1cfbbcf7ccc0070400892ae0c6e2aebb0102be8588c793b1f9aa60d98d9f87b5961dc5899ec8c107040089040744e3b6a4bdc70102daa5ffc8c3a0988266afa680dfc7a41eb3bbd982c307040089040704070407000390c7b2c9ccf5db8a7098bd9c96d5861ffdedc497c607040089040705c0fffc99ab0103ade2d68bce8adfaf76e8919596fc8520fed388b0c80704008904071ac5e0a59ccd0103c8a682b7b4ca9ab579f7ba8d9a89d421b5eca5cdc90704008904070debc0bac30103f6b7ecf6afc8fe800182fdcedae8d7ea22b6c8dda1820999c4efbe0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨189, rfl⟩ (by decide +kernel)
  have blk125 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨79,1,true⟩,⟨337,1,true⟩],383,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 414 0x1efcf87b5929ad4994da0f3f0f299fe19b5f7b3fa90070400890001faedf7dbccb297bb5089c78bd7a29919e8d29fbfa20704008916b3818aceb1010287ddabb6d3c1f09f52c4d2b8c4d9ba1aaca0d9c68e07040089000296aa9e8e8cfcd5e85583b7a9f182f81ace87f6c9c4070400893ef88395ee850102a497bb80d1a1c5da58eaede19797ee1b91d6b0d0b10704008904072ecff8fec0f90102be92abb8dae1c1cc5e8681cdfaa8851bf78c87dad4070400890407040704070002efff8b90d193d2c46788feadc6cffe1db183e7adbe070400890407019a84f3ab9501038aeaaefc9fffacc36d93ddb7d1c6ed1ea7ad8cf9bc0704008904070ce8a8c3b2f30103a399d6c8a29dbfe27082cafcccbeb01eda87f8bece0704008904070003cfc382d1c8eea1f278eb939996b1881fe1a4eccca7070400890ff0ca8dfd0103e0eeb0f5eeec8bf17bacbce2fdb2c52093f7ee80ef08b9e7a0eb07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
      (by decide) ⟨191, rfl⟩ (by decide +kernel)
  have blk126 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨79,1,true⟩,⟨331,1,true⟩],389,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 420 0x1f6b5d0e7b89f9f984ed493b4bed28c19ae93e6aecf0704008902d0d7dfade301028387f0baebc6daa45189d4faa8c5d719f0c98ad19e07040089000291b3d9a68ce6c4b153c2e7d3b6f6d61a91e3dce2c50704008916ceafee819f01029f81c58c90eb889757a1cdeeb3f8b31ad49981859407040089040720c59185b2bb0102b8c1cde8dfbbb0a85cb0faaa99a1e61bb7e8f7b98a070400890407040704070002e9bdb6b8b8b39dd0659fbecad09be31ceebbbb98a30704008904073392a2bcd2cf010383ebf3f996e3bbfa6b9cb9bec3d5e81de2d8dad4ed07040089040709fe979dccc901039be480feebae94846e84e7f9a3afa91e94c0d5eee80704008904070003c7a8f8c991f6a5b476d9b3c0d88c861f99ab9eb4860704008944b5ce93bde10103daa69cbced82dab779d4fb9fe2c0e71fdbe0c2d6d5070400890afde3bc870103e7efb7f98dc1e5d57c939996f6fc8e1feca6a28cc608a6d4c4a80704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨194, rfl⟩ (by decide +kernel)
  have blk127 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨79,1,true⟩],331,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk123 (.cons blk124 (.cons blk125 (.cons blk126 (.nil)))))
      400 487 0x5b7aabde7d70101a2c38ebbefcdd0943bcde5e1f0b9e615feb9bacdce070400890001aa9b8a9daab787e43ddc90e1d4d2a816d1bc87f8f10704008904070001b994e0d3ebd2e4ad40ca9a84e9f3da1783a48392ec07040089040715dfea99a1e90101cec187a7d386eab045dfa199f1bfb617f7c1a2cfb60704008904070ff5898ea3e50101e0dbe4e7f4cfd6cb49f8d8b9f188e118db919983ac070400890001ebb09c95f69990824bf1f19cd5e9e318fcabeb94d4070400890000000000000000000000000000000000000000000000000000000000000000000000000001ada3d0e59ed28dc03eeabcbdaf818e1785d6aedba80704008904070001bcbfe4cfe8b0fffc41df9280d186a117b8b19aa0b90704008904070ad694e4e0d30101d29da8cfc8e5d88347808ddc8782f518aedabfecb70704008904071f9dbb9287e70101e4e285abeedba4d64ba39cb4cd9dd819949096f6da07040089000000000000000000000000000000000000000000000000000000000001b7bfd3a3e9a7c0fa41b6b6d3af96a217dccfa4b2b908d9dbe5dc0704008904070001cfb38c85dfe18aa04795ffaa8fd9f618e9a9fbeddf08eceec2a00704008904070407000000000000040700000000000000000000000000000000000000000000000000000000000003e400
      (by decide) ⟨165, rfl⟩ (by decide +kernel)
  have blk128 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨79,1,true⟩,⟨313,1,true⟩],397,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 420 0x29f6dce6e1890101f587bfc7b3d598b04cd8dcbfd48aaf18bdc29df2cd07040089000282d08aee8ca4908d4f80f8d088d1f218dcf78fadc80704008933a186e3f6bd01028fbfe3aecfc7cfce52c5ee968a9a82199be0f2a3be07040089040721bbb384bd910102a7cfb4f8edc8fcbb57b1e4bef68f8619f9ffc6d4ae070400890407040704070002d5f8b8afee91fef35fe2ffa1ecff921ba6e2b6d8d207040089040705e0eae6c6cd0102eef0c2effb8feaa065b6cdd39a82da1c94dbc3e78007040089040735e39bc7f4fb010385c380a2c6e090ec688bbeefa882941cc3eaedffb80704008904070003aedadaafed8eaffc70a494b79d9d821dc1beb3eba40704008917c7cec2e6c30103c0d4d6e9d4d998ae738b9a8fa6f4df1e80a896e199070400890003cfb1bc85f7f998be75f5d7e785ebb61e9fdd889c940704008903d99cc8f50103deb5cde7809f98c678a7d196d184c71ecee5ca9b9c07ed9caedc0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
  have blk129 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨79,1,true⟩],307,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk127 (.cons blk128 (.nil)))
      400 403 0x407007a9a97cbbbf0f28e2fa0f8bf9bb4c4138abce29ab207e6ebbac607040089000185a0befa90d9dcaf32ceb787a288ff13c9a0c0d7b40704008914f6d48ff2bf010191e9d9fff3c9f88b35e5aab5e8fcd214b799cde5e2070400890fe0b4cbcfe5010199ded2c5c8f5f2df38b1b0fda3978614e6a8f7fe9a070400890001a181b6c5cde5f6cf3ab18dcec5c5f815b4ed93d1cd0704008904070001af93d4dff5b891c03d8bb291b4bc8215e3fcbdea860704008904070a9ca6fabcdb0101c3aca3aff1eaa1b441fcdbd3b0f4f616d1f5caf8b407040089040717bfdcd6adcf0101d4c9839c86acecab45f98cc9dcc9fc17b0949fa9a4070400890001ded3dab8a294c3ba47e4e9a080d99217cfc990e49f070400890001e98cdc8afbe6b6ac4ab3f8aef4e1e617fed8bafcd707040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000192e4e78fcbf3fae23692deeca6aa8214c8b9a5dbd207f9fe978a070400890000000000000000000000000000039000
      (by decide) ⟨153, rfl⟩ (by decide +kernel)
  have blk130 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨79,1,true⟩,⟨283,1,true⟩],397,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 426 0x338eb2a1df930101dddc98dcabedaac645b1e988c7a7c216938c93aa9c070400890001e9ffb2e68bb5b8fc47bdea9fe694cb16afc28eaacc0704008927e1b6808e8f0101f5d295e88db79bfe4ad7ced899fcda16e8ae84abad070400890407138c99b396eb01028bbbe0e9858aa6864f88c08c90efe817bdcff5acbf070400890407040704070002b5b090f6f2aff6ae56d3c0b39cfa8a18d9f8d9eeca07040089040708a2d6fac5bf0102cbf89be0cd84b7b35be299f5d4cdc119bdb5c8aff407040089040711d397e9f4d90102e0b6d4b3b4b3b6995e96cfdedab6f019e886c0f0bd070400890407000385d8a885dab6c1c965cbb5fce5e3fb1ad9deacf1ff070400890ccdc1c0a0f1010395f7b889d6e9aa9e6890a2f3eea0d21b92caa2f2e0070400890003a3a0ddc586c9c8ce6ad89df4c7f4951baf809df391070400891bd9cfe5c7ed0103b2ccb8eaeba4d2d86da58a829cbec11be7ec93f3f2070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a700
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
  have blk131 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨79,1,true⟩,⟨277,1,true⟩],401,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 425 0x1e588edfe8b9fa7c645fd9ac9ac88aa15f39df4c3cd070400891d86a4c7f5810101f0bc9ff3cd80debb498eaee5b6dd9f16aaf0d4e0900704008904070ab594e6d4e5010285eb839989e494e14db3b8e8afe9c816feace58af6070400890407040704070002aeeebc9ed9cfc1b954ea80d0a6c5ef1897b0add9af07040089040743ace9d7d10102c4f9e0ddc3e8c6ea59eaf5fcc6dcbc18f8e1968ba50704008904070ec1a8e5d3970102d980fee9fdc48abc5c98ecdbb1a7e919a2bf9ea0d80704008904070002fdbe9dfda3bec58c63b9d6a4a7befa1a91e4ded9de070400891c93f9c7ebff01038db1cbc3a486949b65f7d7eeafdcd01ac9b7bef6a20704008900039ab6fdeba38cebeb68b8df90eedca81ae5a0ef84c40704008913f597eda9c30103a9b9add2e6bd88af6afecaacbafbbc1b9cf3cfa1870704008904070ce0edb0990103cc82aca7c9c3b6d270cafcf2b7d7da1bd4c18a978006faac83c6070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a600
      (by decide) ⟨200, rfl⟩ (by decide +kernel)
  have blk132 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨79,1,true⟩],277,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk129 (.cons blk130 (.cons blk131 (.nil))))
      400 595 0x18ece8f9694c3d4a533db87a8a7ad9812fbcfab838607040089040700019b91bcf88982ebe5368de2aac9ccd413a5adb398b80704008904070f98a7ff95f70101ad82dbc0afb18fbe3ab7d0c6afdff81486de9bcaae07040089040702fa8bb2ccfb0101bca3c084a9e797ec3df9f4e9b3ccb114da9aabf594070400890001c59ad6fcfa8baaac3fcad9a6d6b7ef14f683dc83b5070400890001cebaf2d282f4e4d641f3c2a3e18198159fe1e498e80704008910c1cddfbfbd0101d986dde0c3f294ca43f6ebcaab93e015d7b4c4b5ab070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000055d2a8abcaca938023dacdd8d190a70fccdbcdccf607878debf30704008912b7f283e385010183f887abb4dc8d9630d5ccecfc9aca12be91e5e3fa0704008906f8e69be3c701018b8cc480b38eacb2338283d5cd87e812e8e2dea4c307040089000191d6d5de88deda8234e9b38481dbfd13afe9d1e5bc07040089040700019ebcc0f485e187b437a2daa6b0df9c13dabacaa6850704008904070ae3eafcfdf90101b0defce8a58ffd923bd8bd88c5a3b814bdf7b8e7af0704008904072df3e2f783b50101c0a9e0c8a3f2e5f63fa4b8e48fe1a8159399a9e8c1070400890001c9b9c29c968ceec440f9dbfaf2e88a15afcfa4e8f2070400890001d2f399c69787dcfa43a8f5faf9d1a515daa09da9ba0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407000000000000000000000000000004d000
      (by decide) ⟨138, rfl⟩ (by decide +kernel)
  have blk133 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨79,1,true⟩],211,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk132 (.nil))
      400 434 0x2ffdae19f0103b2ae97e4d3b6c39c62e0b8aaf2808d16d8e783d3b305a7de89dd07040089000004070022dbe4b6f0fcbffa12cbf7d4c79bc80a9bb7a69b8205dae5ab92070400890407040703fedd9fa701029dd3d29ec6c9acd04caad4c0e8afb014f68589a2ac0704008904070002bbedcdb9ebfee1a052abd8e0b596ee15d297ed97d80704008907b1e8f4d38f0102c982e7908dece48254b2ffc2bbbcbb1680a19f92ad070400890002d3e9809d87a785d256bce8f3a59dc21697a5f88fd80704008927c387f8dc930102e0a0d492c080b5ed58caccfeaee39616c5afaa8aae0704008904070407040707d994d7a7bb0103aad3f78ef38acf8b63ebb28da8a2a517cfcbbffaaf07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407002cc59ca88fd290b61697c2b2eeb1ed0ba885a6d7f206818ae4990704008904070407003b84979ee295ede21bf0fcaaefc6a50da29fc8a28406bac2f9e40704008904070407040700000000000000000000000000000000000000000000000000000000000000000000000000000000000003af00
      (by decide) ⟨105, rfl⟩ (by decide +kernel)
  have blk134 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],409,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 430 0x4072b92fbd296a70102e593a8e2d2aea8f469c9ffd1bdf1f21fadb882e8be0704008904070407040700039d8eb5beeebcf1fc73dacaf5f0b9af20fe95f6ebef07040089040706d39d83d78b0103bb9ef3cce89092c67ac4e7eb9bb3dc2283809de2b107040089040712adffe6aced0103d6ccd6a8e8f8b1f07de0d2f6aabcbd22bbf6f7cc84070400890407000000000000000000000000000000000000000000000000000000000000000000000000000004070407040704070003a996a4f7c5d8d3b3778b80c5aae29921f9b8f1a2d907040089040742f981c8dcd70103c897afa68eb8dad47e8ee0c8bba4b2238293cbf6f30704008904074cf4cd9381810103e4abb0d7ac83f9d60181b6cedfbee78f23bcdf8588da0704008909b8a0facf0103fb9fcde4c4c5cff40185a994dac78de823d09af4d49809e1f498a407040089000000000000000000000000000000000000000000000000000000000407040704070003cfaeaecc96cabf840180d3fa87a2a88d2484bbfa98dc0aa2f4ef9c07040089040704070000000000000000000000000000000000000000000000000000000000000000000003ab00
      (by decide) ⟨204, rfl⟩ (by decide +kernel)
  have blk135 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨73,1,true⟩,⟨379,1,true⟩],383,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 415 0x1f9aeb59af3af918450b389dee195a71abaa291ae8d0704008900028587e7ffc3a7e2fe53aab2b7b1f2c01aef84fcf3b00704008922cddfd4efd5010292ba9be6bbdfac9255f2a68f95c1e81bb5b3b6fab3070400890002a1d38fb8a6cb96fe58be86c6adb2921bd8cad3fdf5070400893adfbcd7c8f90102b088bbb9aa83d6d35cb9a6b8fa9dd71c9ef98e84f80704008904073ad2bbeacabd0102cb8abe93abe0a09961efcbb6bf98801d88bee58fbe070400890407040704070002fefadef194b7beb16ba1c4ef9ed3a71ec9fec4e2e70704008904071187eacce6c901039af1deadc8aadea271cbfa828bda841fc58feaaf8d07040089040706fdbd95bddf0103b49ff4b4c19bbeb474c9ddafb7d1f11ff9f2d5f4b00704008904070003e2afff82a695f6847de098e2cfa5e22186cfca82b60704008911a6c9dad10103f4b5e6dd85b3defc0180aed19fa78bfc21bbabee8bde08e5e7a0ee07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨191, rfl⟩ (by decide +kernel)
  have blk136 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],379,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk134 (.cons blk135 (.nil)))
      400 405 0x286b9b3e4a8b1d5fa53e38abbbcb9fc1b81a8b9eedc08f1d08de1070400890002989f80e8f0bfb08e57da9193fef3ca1bffb3e1ada40983adb18d070400890002afaad692c29790ca5cd590eca6c5fd1d8085a2eac80704008920c5fbe9beef0102beb7999491e189ba60e8ac9188df961dc9dd9bc1f20704008904073edfbcbcfacb0102dadccaf68fdbf29c66bfb7c6d881911eb8a190c4f10704008904070407040700039186c68697a190c470aa95a6b690c62082f2fcb5860704008904072eaecd83da9f0103aea6b7f3c1e7cab876faef8dfbc3862183ecefcdf00704008904073c868da3f5f90103c8edfbfaa5ecea8b7a8ad78d9691ec21bb8eea8faf07040089040711c6a5e4d70103f787a78df5eaecf2018392a9fffdace422bc81c9ecf2099aff8af307040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c086eecca1e9a38b61a7bdf3a7e3971ddd828debe009a6e7f7e6070400890000000000000000000000000000000000000000039200
      (by decide) ⟨189, rfl⟩ (by decide +kernel)
  have blk137 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨73,1,true⟩,⟨367,1,true⟩],383,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 414 0x1f1c1909da9d9d9944deef9f9aae4bd19cfced088e6070400890001fcebaeb1d3b4f7e650dab9caa1d2fa1a82dcdca5f507040089158587c38799010289e7e2dcc8a48daa539883adc790cd1ac6efc1f7b407040089000298c3b5d1beedf0cb55d9aaad87a4f41ae8f8f4e093070400893ef4b3c1d78d0102a6bed2a7ba9adfb959c4cda8f0c7ad1bad8bdab1d20704008904072899a8fccca10102c0d3e0a6e98de9c25ee583abd9a7a01c93a7f2ebf0070400890407040704070002f2f2efb8bd9bdcfa67f18f9fe4aabd1dcedbcaabfd070400890407449cd4a2b99d01038df9a2d4a28296946e8281a4ebe9ae1ec5fcbc9acb070400890407289390a0e3ab0103a6c19a85fe8ff6ce70f3e1c6a3a79f1ef98ac8b7da0704008904070003d397aaf1c1dff3de79e59e9afe8e842081b093dad8070400890e9599e8c50103e4d4b5d1f29d85ac7ca99392d9a9c620b4b88b90e008c2acda9607040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
      (by decide) ⟨191, rfl⟩ (by decide +kernel)
  have blk138 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨73,1,true⟩,⟨337,1,true⟩],397,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 420 0x35e287c1d2a70101f499d483e7d080a44cb6acb9c395ca18b2c5ddaff507040089000281dc9590bbc4d0cc4eddc3ede883ec18d1ecc6d5df070400890eb2faa7a8b301028ec68bbae2d4b5b952a0eec0d8afc51990ba99a1b207040089040719c88895a19f0102a6caf5d7c2bfe0e7578acf90dacdae19eeaed592f0070400890407040704070002d4df98eae396a9af5fb8899992c4b51b9ac498a2f507040089040725b585e6a6a30102edcc8db5829ce1f0658993bbdc8fd61c888c88e7a70704008904073fbcf1c2a19501038494b891d6b3839267dcebffb0bcd31cb786a6e0860704008904070003ad99d8c7c6d8ee826ff1ebe7f392dc1db4a1cbf7ac07040089268fe6eddacd0103bf8bcfcf9994f8d972d7d0da8b899a1df2ef9ec380070400890003cde1e8b5f2c6b2c975c0ec80bddcba1e929687e8ea070400891093e29afb0103dcdfb5c1ab9df1aa77f1e2daaecab21ec18b8fcee207e9daa9b80704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
  have blk139 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨73,1,true⟩,⟨331,1,true⟩],397,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 420 0x2c97f7a1a3a50101eff0b7beedf2b0f04b899b88dbfcfc17fba3e2eeb6070400890001fd94a89d87d5fdb24dab95e194fd9d189a83d786ee070400892ab3f4828589010289e196f1eadff9ec50e6c1f8d3c4b018d7c3bfb7df07040089040727eca4df838d0102a1afc6e1a196c5bc55c5ab8ba7d4fe19b3e39c8189070400890407040704070002cedba18eb7c8b8d45ddfeeb1b5b0801adcf2db87c00704008904071fe7d7f2acd90102e78fefc8af88bde963a4978d8c97ab1bc8c2b1dd8607040089040707c9a4fcd4cf0102fda58afab4ed9f9f65f1ee8ae6a7aa1bf6d2a081db0704008904070003a5cdaebf94bdecef6df4aec48ac6ed1cf1d1f0e3bd0704008902d28de3b3f70103b796e1f0c7cc91cc70d3e8f18196ec1daf91d994ae070400890003c5cbdbe1a286949c73b6d1f0c5deb71dcdf1cdace7070400890ba9dea9e10103d4a7b2a8ebfea28775e2969aef92f41dfbfcbee98f07d7fd868c0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
  have blk140 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],313,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk136 (.cons blk137 (.cons blk138 (.cons blk139 (.nil)))))
      400 503 0x407040704070002bccfb9f9b4dee6c058d79dfa9df2e219a3fea3b5a2070400890407039597dae9ab0102d3db9682b5cbd1d45df5a2819caeaa1a89e5acbea407040089040719be97e6cccd0102e8d783b4d09bf3c760b0f4ad87e7b01ab5b68be6db07040089040700038ee8b0a5fdece9b767fbf6d8d0e3a11ba9e2dfa7f0070400893ab4a4f6bcc501039fb898d4d2f1dca66ac8b1b5e3bfe41be3f98988ba070400890003ad89b5e3b0c5b9966d9883c0dde4ae1c81849df8df0704008925ce82c9f6f10103bce38fbef18d8ec26fecd5afe08baa1cbb9ac7d9aa070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000187f5cdb996ea8ce23291c7dd82f1d11385c3f1998107aece88fa0704008900000001e8a49eaefbd5ebe84a92cbb9b9848a17f3f88ae4a2070400890000000000000001a9f4c596dd9790e93ccaadac8ed7b115fbe3bda99a0887a0b9d70704008904070001c085ba91e6d5ebe341f3badda2f1ee16fe88cffbb40898fddd8407040089040704070a83e8eabf0101e6c992e2a5bcff894befa292c2fa8719adc59da08607040089000000000000000000000407000000000000000000000000000000000000000000000000000000000000000000000000000003f400
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
  have blk141 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],73,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk121 (.cons blk133 (.cons blk140 (.nil))))
      400 795 0x8a0cbb8bea0dac4fa05aec1f4cfb7d88603c7a78984a2a202b19090e3ac01d7e3e789070400890407001089c9acb0d7c3fe0aabbbb387c1f706dbf59ba9f304baa7a2d80704008900000407000000000407002092deb9aeacc9e9119bdae087d7cb09bacfc2c0d105a4d6f6e2070400890000040700299f88dbc8cf9e8d14c5a1dcf5ecd60abce8f4dee105c891bdba07040089040704070036d4d7878ecbe1e219e8da9ee0d18e0ca4bff0979005fda9a7bf070400890407040704070407000000000000004fa6cea6a3c5f183218896d1eafbac0eb8ef9ef8fd06c49eb4f00704008914edc5b0b68b010392b59dd5b08e8edc65999aa98aebd219e09f90a7b1070400890407040700000000000000000000000004070407007193fc9ff1e9bd962be186d5e797af11d5cfe8c0a1079cf0e5ce07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407000af5d8bfc1d0cef7a6088a90d2c0eafff70698d09ab9adfc04eeb790ebec070400890407060000000407000ceff793bad1a3c508d0afd7b6dad2068cff88e4f404aebceab007040089040704070011ae8ef4c5e1b6850b95a6c4c483bc07a0d7b4fce004e7f4fffc07040089000004070000000000000000000000000000000000000000000000000000000000000000000000000000000000000004dcafa7a3eeb4e38003daccb4ead8a3920382f7af93a89402c7ffbbbbcb070400890291adf1dbad0105a5a1b4b2a0e5a7c004878cc9f0eefd940397d1ab8cbaee02ccabbe85a0070400890480c9fbc7c7010687c5d8b1dbb2c5b804bde88c9088b79103b7e7c5ec8fd202d9afc5e29e07040089778bfadcf90106f3e7a995cbbeacbd04f7ffc1f4a1fac103d3cdaa8dc1e602e6b3cdbf9d0704008904070008e1d3d9cdf6bbb38c05efd7cbbbcc84f80493c9fbb0c18902fc8fdaafc50704008904070000000000000000000000000000000000000000000000000000000004070500000000000000000000000000069800
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk142 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,false⟩],53,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk141 (.nil))
      400 709 0x40700000036eb84c0f2bac5856093acdcdfbea601adabf2f18fa402cb94e8ed8e05b6f383ef0704008900000407000183fb88b6c69b89b601bde4e2b4c89bb502a4d7c683fa9203da9cb791de06bfc1d0f107040089000000000407040704070407040700098fedc8cfe7dadbe508c391acbfadc18f08aa92f3e481ba08b2c5b99d9c0704008911deb9b4ec9b010b99e4d8c99b93c5820aa8a993eed9bbb509d1caf1edfbdf09b5aaf19aaa0704008900000000000000000000000004070407000c89dbd4fa81f797d10b8fb2ab9eb3c0ce0ab1f1aef7fbe40a93b789dae90a9dd4deb707040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a1dfb1bbd8eacc048aade298d88207e5f7f4f3f610ae8481f123befdec55dbdc07040089000000000002c4fbf3bfeac2f0f05df2d78ed7fec01bb0a7b2d29a088bf596f802b3d39807040089000000018edea8fcc4f6b0c832f29addcdd9ce12ba8bef96dc06e2a9e1ce0704008904070001a1aa96a9f4bfaee837aeb1c3c9a1de13a7c5f896df06f19c92cb0704008904070000040700000001dcbcf1e083c892bc46b094feb4ecc716d8b2cee6e407bbd887be070400890001ebb69fb3ebfdacfe49d6e28acbddad17c2a8f197eb07cacab8bc07040089000000028cef938ccd99b19251dfc1d9eff98e18fcbeebbf9a07e8af9ab607040089000004070000040704070407000385a18b9ee7fffaef6c8aa68dc6e6da1ea2e89cb8e408d0cff1a40704008904070000040700000407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040704070500040705000407000000000000000000000000000000000000000005c200
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk143 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨17,1,false⟩],45,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk142 (.nil))
      400 708 0x4070057ededd684dbc6c363c2d5dbe5cff374ef95fdb4b1018be78adefd01addec6c001dc97bf070400890000040704070000040704000000000000000000000000000009a389e2caf4add1e0078dedb6ef88da9305cabeafe691e804c6c1c3c0c003ede4bccc070400890000000000000000000004070400000000000000000000000000040700038bb9d9dff4f3cbc002af8ce6c1ece1e301ee8299c499db01c286d7d5e001a4bfa7c60704008900000000000004070006d097b2918ffaa38004b2c39fa19f928902f8fdbdea868e028acc81a5c001bed1c3b40704008904070407000000000000000000000000000000000000000000000000000000000000000004070400040704000000000000000000006185e49baab9a5748bd9fce7b30190a2b6d38101b6eaffc501f1a2a502dafd0704008900000000000a9083cd9daca90ec7f9d6cfca16bac3add524b1baf23fe6be7380070400890000000004070005aefecdfa94c5b3de02eff6d7e7b9cca001ca8fe190dd9370fd8982883fdaa1a124c8ba0704008904070400000000000407000000238c959fc1edd89032bcd2aab9a99f4debb3b3cac07e8f9de8d001dd91f8d3038ed6b5070400890000000004070407000004070407000591daceb0f5b3f1bb04ddd4aeb2c98fc404b5efc2da9d8804a8f4e4ad9304ada286b107040089000004070009cffd92cfdcccd5a607ecb58eaf87e9d906d3b6acb288a805dbb6b5ccbf05a1c5b9d0070400890407000000000000000000000000000000000000000000000000000000000000000000000000000398a9f294dbfc9504cba0f69595c20789d394a6e60bbbb0eed3148cf8de249ec407040089000000000000001bf3fcc5f3f0932b84caeef1f545dda6d5d77aa1ec8f01dcb5e503a58b070400890000000000000054ada198dece01a193cce4de02d29492b605ddd0c80debe225d707040089000000000000000005c100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk144 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨17,1,false⟩],29,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk143 (.nil))
      400 4 0x200
      (by decide) ⟨14, rfl⟩ (by decide +kernel)
  exact closes_of_closedBelow (slots := [(3, 3, false), (7, 1, false), (11, 1, false), (17, 1, false)]) blk144
