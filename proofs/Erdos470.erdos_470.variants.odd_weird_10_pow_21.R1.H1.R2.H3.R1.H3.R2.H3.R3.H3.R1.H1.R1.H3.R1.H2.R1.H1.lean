import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H3_R1_H2_R1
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

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H1.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H1.R1.H3.R1.H2.R1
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h
  obtain ⟨c1, c2, c3⟩ := h
  have hc1 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],25,2⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 1, true), (7, 1, false), (11, 1, false), (13, 1, false), (19, 1, false), (23, 1, false)]) c1
  have hc2 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,4,false⟩,⟨19,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 1, true), (7, 1, false), (11, 1, false), (13, 4, false), (19, 1, false)]) c2
  have hc3 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 1, true), (7, 1, false), (11, 1, false), (13, 2, true), (19, 1, false)]) c3
  have blk0 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 495 0x3cf2cbb784fda573f3eed390b0a102249cbdb7b9d3d1976be9ced7d5a5c5070400890407060002b8b3cfd6f53ebdc391b10202e185e8ee81a7089af6c485f50704008904070600018abf9dd542989391020188ed9984e581ba0704008904070080040707000407070001b692d9eb4af5d2af020491e6d6bba4f407040089040700800000000004077f0401000000007902000004077804710203000001a4a18389010ea1d5a9b3ba0705008900005f02000004075e0402000051020000040750044f02030000040700000000000000000000000000000000040706000407060004070407060002a2a791e3a509ffe4f0b6a10203d1e0cfe3e38609f4b89597ea0704008904070600000004076f0401000000006b02000004076a0465020300000000040755040100004b02000004074a0402000004070080000000000407490401000004070000000000000000000000000000040706000407060003c4b98d9cc285b502c58fccb7f9e9f10264d39499a2e9b0d401f38a85a7a69bb5070400890407000004070000040700004b02000004074a040200000000490200000407480447020300004102010000000000000000000000004902000004074804020000000047020000040746043b020300003f02000004073e0402000000000000000000000000000000000000000003ec00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk1 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 613 0x4072a88e48ffee7d525dc9795d485910207c2dd80d6bcde8014bdf2b2ee9d95070400890000040700000407000004070000000000000000040721d70410f1020100040710eb0406a90204000003bf020000040703be040385020300000000038302000004070382040299020300003acea3874ea2c49b0204dbcab6f48cc807040089000001ef020000040701ee040200000407008000000000040701df04010000040701a1020000040701a004019d02030000000000000407019b0401000000000407018d0401000004070080000000000407018904010000000004070185040100000000018302000004070182047f02030000000004077304010000168aaa851accd0810208b6e489fbc483d3070400890407040707000407070000000407630401000000000000000000000000000000000000000000000000000000000000000000000000000000000000040709f704010000000009e9020000040709e80406a90203000000000000040706a7040399020100040703930403000002b5020000040702b40402990203000000000297020000040702960401950219041f560a01c1060501000407018b04710206000001c1020000040701c00401bf02030000000001b7020000040701b60461020300000407018b0200000407018a040189020300000000018702000004070186044f02030000790200000407780402000000000407730401000000000407690401000004070080000000000407670401000002bfbb9b01f6f29f0222dda2cca6d4d607040089040704070700040707000000000000000000000000000000000000000000000000000000000000000000000004e200
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk2 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨29,1,false⟩],51,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 733 0x1bd82ae80f29bc104e0dd95c1ff8f8d0201a5d088fab790dba803908095d0dec0b907040089040700000407000003c8ca9ad48504dad8fe9c81026fa1dfa9b8d7028cdb948d8a07040089000009e7b28ced06afadeac90203fdfea485ab07040089098ae9af870104b5cac093820705008904070e8195d19b0bcf98e09f0204ffdae5cfe9070400890000040701c90401000004daa0c48909e181aab50205b7a781ddba0704008906e593acb112fef9c2bd0203cfcc81e0f4800704008904070080000000000407019d040100000dd0b1efcf010693fbb0c9c80705008909e6e7ddf90f97e6cae50206cbc7ccd7930704008908c592f4b10ac3989abd020795d7f29480070400890ea88395bd07a2d7d2d90207bae084f2b6070400890498b4b0c712bcb3a9db0207cda48ea1d107040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000040700000000079502000004070794040200000000078f0200000407078e040200000407008000000000040705b30402db020100040702d90401950204000002c9020000040702c80402b302030000000002ad020000040702ac0401970201000407019604040000040701c5020000040701c40401bf02030000000001bd020000040701bc04610203000001a9020000040701a8040200003df6a9e7019d9281fb02070400890000000000000000040701a304010000019f0200000407019e0402000004070080000000000407019d0401000000000000040701990401000001850200000407018404530203000001b4e3c979f7f50220d0cba69da5fa07040089040704070700040707007aa0f96e9de5022b88c1a9a2eb810704008904070080000004070080000000007102000004077004610203000001bfc5d901d1efc5023cd3ba8ce5fcea07040089040700800407070004070700000000000000000000000000000000000000000000000000000000000000000000000000000005da00
      (by decide) ⟨25, rfl⟩ (by decide +kernel)
  have blk3 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],107,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 425 0x3df020000040703de0403cd0203000000000000040703cb043a10340801893006050100040701e50403000001ce93e7014def8bb5af8ad9070500890407040707000407070001c496f3279e970259f18e90bce2e30704008904070407070004070700029902000004070298040295020300000000000004070293041f221e018c15231c0108050100040701890401830204000001919fc301eaf6a70201a1f9debae9a8b80704008904070080040707000407070001f7d3d302c483f70201c1cbe1dbe7c28307040089040704070700040707000194d6a301a6fe870201cd8d969af19cc507040089040704070700040707000fb7a347db8702028ec5a3d4db86fc07040089040700800000040700000000040701d30401000000000000040701d1040100003dd6d301da9af702029da7e2e5a98f8307040089040704070700040707000000040701c30401000001bb020000040701ba0401a70203000023a0930299c6b70203aaa6e995dad6d5070400890407008004070700040707000000000000000000000000000000000000000000000000000000000000000000000000000000000003a600
      (by decide) ⟨53, rfl⟩ (by decide +kernel)
  have blk4 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,3,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x4dbeab08105b188c9cd0204f2d5fae6e70704008902f0ec9f9349e2b9b70205bd888890c9fa0704008904070700039fe19de907a7cd9995020598ae93ccc80704008909aead8db708c48fc98b0205c7bcb2cbe10704008905f789f1f505d08ef0b10205d0f2b8e59a0704008905c7fc879f05c6d8f4d30205ed94cbb1c2070400890ae7888da108e98895ed020689b6ddfdeb070400890a81f091c5049cc3a3c102069ca2eab0dc0704008905b7b2e7ef03a79db4e30206b8c4fcfd85070400890482dfe3cb09d7c6c78f0209a8d5dcc8bc820704008900000000040701f90401000009cde99ed704928ed9ab0206de9d95e2e60704008905cab2ba8309ffbdbee7020accfda5c38f8a070400890407008000000000040701e50401000006c5d4e8830a989194e7020ae9b2bbd9818a07040089000001e3020000040701e20401df0203000007c48891a705f98ec3bb0207a9cdc7aea80704008901db02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
  have blk5 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],87,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk3 (.cons blk4 (.nil)))
      400 440 0x4075887fea89acaa30183aeb7c7a482870243a1ffeed3c289bf50bbe7f4e8d8c507040089000005d5eab791e2a5068a9b878ca7a10202f6acc28397e3a003bfe8d8c6e6c5070400890000040700000195f2fb92f501ea9ba8d5b1025aca94eae4d56cadd3c58707040089000009b4809cc9048cf9d8f5020481cdb0b5c3070400890881bfcdaf03e99ffca302048b83b6cefc0704008939e99de304c3eedfc70203deb8fbf9bd85070400890407070008cff28bfd06958a8f990204dfe9eeb3f6070400890000000000000000000000000000000000000000040700000000000004072ae9040100000000000004072abf0401000000000000040719a7047134100818237d010805010004070cd3040300004db4b30198ddd70230f9aef8c3e6b50704008904070080040707000407070002afb5e30181a7c70239beb9c7bea2e1070400890407008000000000058d0200000407058c0404e902030000000004e7020000040704e60402b70212171a5f3b18040108050100040702b304019502060000018eea9301eab8b7023e93dfa0f8d5e80704008904070080040707000407070000000000000000000000000000000000000003b500
      (by decide) ⟨43, rfl⟩ (by decide +kernel)
  have blk6 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 612 0x2688eff8f3feeae70faac8c0d4eeb7bb0205b3fb8082d0f8a290108be59aed85e2fa070400897cd0cd8edcd7649487bc84eb0234d8a0a2e59ac0019cebf4f3bc8a070400890407060012c1a8a8d50f94a9ed9102049a89ed8c95070400890491cce1a906c793b9950204c9ecb3d9a3070400890f82a3908b0ebaf5cecf020591c09dccf90704008913a8b9b4e509cbdcb0a10205d99487c0ce07040089040708baedb3ad0d9384bc890206b8d994daeb0704008904ad8ff4c112878fbbcd0206e8bbdba7f9070400890000000000000000000000000000000000000000000000000407060004070600040702fce3d6fabfe70281fdeae6f6fb0245c1b48e8cedfa01bda79ea0fa8d07040089040706000796d7fcc11ace85c28d020582f2b49a820704008904cad8c3d30dc0beeef70205d1c2e9d39e070400890386bed79d0d99a08cb90206a0939f8cbb07040089040712d3eecaa510a8dcf0a1020788febbd8e0070400890d9683dbd91be7c1bbc50207bdb489fef3070400890000000000000000000000000000000000000000000004070600040706003282f901e3f1e50228f4b7bf8598f5ac62e6bdc8c6c0f8070400890407000004070000098ff9a8db1febc0bfdf0206dabec3ff960704008904b0e5d9950ff18eedd10207b884c1fdc3070400890407000000000000000000000000570200000407560447020300004b02000004074a044302030000040700000000000000000000000004070407000006b4e3c9e3d30d8dcda0b9f70203e1f2f9f4d4d60895bcd29fde07040089000004070000000004073f0401000000000000000000000000000000000000000004e100
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk7 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨31,1,false⟩],51,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 688 0x58ab6c9bbe7aeb705b0afdf8984b4cb0201b4adc7cd91f9b89a0387a3f6baf0d9ea070400890407000004070000040700000bc8a1fbb505ced0cbb10203a7d6d4849a0704008904070af68feebd0c8badae990203df9ab3a6ed0704008906adba9d910b96b5eadd0203fafca2f8970704008906d1878fff07f6fbb5b3020488ed9ae0ec0704008909d79ef2d9059eb6b0850204b2c0829aea0704008907fdb6cadf01cca4c2930202feee8feecbb907040089040707000ae8f190cf0c88dab5830204f7f4d9a692070400890a86cecdeb0105afb8b8c8ec0705008907f392e6ab0897b0f9ef0205cb9aa89a90070400890e969af3a7108592fbbb0204cae699e7dae8070400890407070000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c5cbcd14c3b2a902028e8be0d890a60704008900000cc502000004070cc4040887020300000000088502000004070884040489020100040704820402990205000028c9b2e315dde0c70202f39297ee98850704008900000385020000040703840402e102030000000002df020000040702de0401bf02030000040701d9020000040701d80401d302030000000001cf020000040701ce0401890203000001b7020000040701b60401b302030000000001b1020000040701b0047f0203000001ab020000040701aa0401a70203000000000000040701a50401000000000407018d040100000a97ead938c188c5020597ada0c0b497ea07040089040704070700040707007702000004077604610203000041b4dae935f7e2950209d185ea84eba0da0704008904070080040707000407070015afc7bd3adfb4d9020eaba5858ac4ff07040089040700800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ad00
      (by decide) ⟨25, rfl⟩ (by decide +kernel)
  have blk8 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨29,1,true⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 424 0x2a86c1e11596d1ad0202dcd9a9a6afbe07040089000012c1020000040712c0040b8f020300000000000004070b8b046a019621342332720508050100040705c50402b30204000004070395020000040703940402f50203000000000000040702f30401000002ad020000040702ac0402a5020300000000029d0200000407029c0402000025c7ffdb2185eedf02059090b19c9be00704008904070080000000000407028d04010000000002810200000407028004019d020300000000040701cb040100000f92bbb3368c9cd70204efa09cf3ccf3a30704008904070407070004070700019f0200000407019e0471020300001da39ae312cfc9c7020986c1d693b2ddf30704008904070080040707000407070001850200000407018404020000040700800000000004070183040100000b90e8c335a5bfa7020bbf88b2aeb3c5ee070400890407008004070700040707007b02000004077a040200001fe8d7b306aec4d7020eb2fba7b7c9e7c8070400890407040707000407070000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a500
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk9 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 416 0x40700800407040707000407070003d9020000040703d804020000000003cf020000040703ce0401e9020100040701e70401d302050000040700800407040707000407070003970200000407039604039102030000000000000407038f040101c70801816027180108050100040701c70401c50204000002f3020000040702f20402ef0203000000000000040702ed040100000407008004070080040707000407070002c5020000040702c40401b30203000002b5020000040702b40402b30203000000000000040702b1040100002e80f9d5012bedfbd58cfc07050089040707002b8ef9df08cfe5930248eaeee8f1cbcc0704008904070000000004070295040100000000000004070293040100002deed1ad0131eacebafed60705008904070080000000000407028f0401000004070080040704070700040707000285020000040702840401d30203000001f3020000040701f20401df0203000004070407008004070700040707000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
      (by decide) ⟨69, rfl⟩ (by decide +kernel)
  have blk10 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,3,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 718 0x1598f8cd1cbfefa90203c8c780e9c1e4b807debef6f8b7ef070400890407000002a7f3f3b68d3b97978ae9023ce79d8fb69d0183f5d2d9e6070400890000000009bbb9bdeb09fdb18caf0260ecf4ccc9e207040089000009af020000040709ae0408870203000007dcafa78909d0e2a1b50202839ca2878307040089040709c0d28cbb01f3aa82bf020199c4d9f1f19207040089000001d5020000040701d40401d30203000008fffd86910102b6979db0c00705008906fa8093ff0102bed6b1f7b30705008901910201000007ac9cb49b01bc85d79f0201ea9fbb8684e90704008904070700790201000007e084acd307cedd88f70202bee6bfe3fff1070400890407070009e8a9c3970883caf3eb0203b5cad1d881070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000169f959d24e5e7b90204fce5e8e9ebc9830fc485d6eff28d070400890407040706000407060018bfe4ad04f394890207e9b196efbdf9a417a4eed5f8c1a20704008947c6b9d2fd03c1dd82ba99024c9fe3e8ccb401e2fcaf8ad2070400890407060004070600118babdd0bc0c7f9020aa98ae6ae99bd911c8decb280c5a80704008904b3d7bde6b502dff6b6f2f1025bb9eadad0e001f987dbe6b50704008904070600040706001980a5e315969fc7022d86d8fda5daf46ce78eb8a1850704008903ece6c8c3ad059cf695d789027ad8dea7b2bc02a8a8b5effd0704008900000aaa8bfd9b0288b5cc9f02018fdb9cb680b2070400890000000004075704010000000004074b04010000040700000000000000000000000002a8a4dd20e7d0f9021dd0a28df6bff6e440a3a58f83a0a80704008902e3e6e7c7eac102a7ec85e5d28d0247c6d6f3e798a3019b9dd6c9abde070400890000040700000ae5dbfb9f0103afd3e9f6ca07050089000000000000000000000000000000000000000000000000000005cb00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk11 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,3,true⟩,⟨29,1,false⟩],59,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0x10ece4bd23dbddd902038ef6f2ecb68ed005fa90ffdaccc80704008907a6b5a5d9e933aaa6988595020de0e4b88ac8851aa3f1c6ebff0704008900000407000000000984f2bb9907bf96f7850270a9a3cac4bc070400890000000004070de504010000040757c685a902848e82d5020190a0b1e7e1880704008900000000040703870401000002d28a83c1069bb59f8d0201a1dbbce18d820704008900000000040702a70401000007cdd893950102abb49b91bc0705008908b6c0969109a28cf19d0201c7d0daa9a0a00704008900000000040701d10401000008b2e3c2c903c9c78ef50201dc8aecf887c3070400890407070005c68ca5810380cfa2cd0201fcd1bdd3d7c20704008900000000040701a10401000007f585e9b101cacdfbbd0202abc3f29c9cdb0704008904070700000004070185040100000694f590e70582fdecfb0203a38ecdebfa070400897d02010000029d93c3c93983f3f50202f9ad949ed8e807040089040707000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk12 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,3,true⟩,⟨23,1,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x4fbdadacb0787bb928f0203dfa1b8a5e582070400890407070005d29597d305d6d697f70203eda09f9eae83070400890407070006f2eee68f07b8f2ae830203e6b0a8f389070400890bb1c88b068accc1cf0204c5b6928cb7c2070400890407070005a3d2cc8b01048092a489b0070500890382fedae306d5dbf8c70205a4ebcbcce2aa0704008900000000040703810401000004de918ca90104a0acde859a070500890000040702d30401000006a9ba93c50104c6ffd6e6cc070500890407029f0200000407029e0402950203000003a7f5caff0104f48b8eadc60705008903afa7bcff03dab5ffb3020580fc8bf8d00704008902efb198ab06d1e684ef0207eec99ffbaad9070400890000028f0200000407028e0402870203000005d4cff8f907999fb1e50205ae87c3bfca0704008904c8bbf0a10105d4dabca1820705008905ffccbac902dbccdef50205e1cbb9ec8c0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
  have blk13 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,4,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 526 0x2be8be0d301088decc1c883e213cac083e3880705008901bafdfaf39d0198d0fe8db90222d99196a1e807040089438794e2f30db4d0fa970226bda29fbdd1070400890407019cc1cc91eb0192c4f4e0af022bc2e3d6b8860704008952e2fccff710c6ffa9cb022e85c4b1f5a10704008901b78eb7c6f971b99387e5022fa6f4dfd3ef070400891ed0dcf2af52f9cddda302338b85e8efd70704008972e2e0c0db63e3ceb9df0235cde6c4acf207040089358aec92e901a4a1f2aa950239b1f7cdc8da0704008901afb6cbb2a149bfd386ed023eb7b984c3900704008967e9ceb1ed3b96d3d3c90240fa99e080ab0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000193a987b703eab497cb0208eb9ce6a6abde1bcbd0c5cf86070400890407060005bbbc98af05f2be91a3020ba8decb97b3af21d8c39ea7e907040089040706006affedd703e2abf8eb020dc9ce95accbf324fc9bd88cb8070400890407060003bf89dcff01f38888f302129b9abcbb88b32bfe8ae6c6900704008901b695a5819101d1a4dfd89d0231c7829cbb8677d6fe8fc407040089000075e8b79b04fe93e49f020acfc1c1ffe79ce21785b9c3a08fcd0704008904070000019adff28a8302a29dc1d2e7023df3e1ddd3b30186a6c4ebd30704008900000000000000000000000000000000000000000000048b00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk14 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,3,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk10 (.cons blk11 (.cons blk12 (.cons blk13 (.nil)))))
      400 421 0x40718f8e5bde082ef04fec7bfc6b3e3026580f2e1f9ee81ad03bde9bce0f291d113b18de2e991b207040089000001f1effdafa9fd70d9aebcad990205a8bbf7d78b9d8817bbb98beaa8d40182caeaa0b9ad07040089000001f788b9dcc703e2dfe4b99b0223e89ac18683ca019e89def7b0ce06efdd95f1ad0704008900000001f1a389ff829e08a8f7c2968a2ea6cb9cdc07040089000005de92f7ef02acbd8ea3020af9c7dd8be1e00b84cca9b58e070400894df39ff9b96680f2c4a5023cdbcabbf4883d98e39f8a070400890000000001debab0e701c691e6bb0207f7e78bf0fbd3119be3ffdfa8070400892cb2feb7eb0198f6abb2af0222f98babe8c44be8a9fb9907040089000000000000000000000000000024ffb2ad07b38a890202e5dd88f6b3908a02b3a7c9e8a4fd0704008906dd8f8d828b149787f8f3cf020fc6e8afe1a5f90dae9dc3d4b0070400890000000004070000000005b3faf5c505d0d0f7c102039fc2f695ee0704008903abd1e3a306ddecc7870203b6bfcf9f8fc5070400890407070000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
  have blk15 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk0 (.cons blk1 (.cons blk2 (.cons blk5 (.cons blk6 (.cons blk7 (.cons blk8 (.cons blk9 (.cons blk14 (.nil))))))))))
      400 447 0x7ad1deb5edd5e718c3c68ae2ddfb024de58df2e787e88b42e9e0fe8ed3fa070400890407000019cafad3b4971bf4fdd887ab0212e9a3f7a0b9ed1095dbee96d407040089000060fb8c97d13dd7a4acdd0268e08a88b0dd59feacdd84070400890000000004070000000010e0f6a12c9a9aed020db4e6cd9bc299b4070400890407040707000407070004070407008004070080040707000407070004070407040707000407070000000000000000000000000000000000000078e5cf01f285c3027dc884fdbdcef1d20287bcf7c8adadee07040089040700000be8dffbb7c702aec6b2a4db02138e94c1d4bd8c288cf6cae9ed07040089000001ee8bf8a8cb02abc7e3c68f0254ace8adf7f101b0ffceb294070400890000040700000000000000000000000010abf1859edac7ff0fe7d780acd79df30202e6ade6caaca7a7b108dee3a493e7fde2070400890407040706000407040706000407060000000000000000000000000000000000000000000000000053d9ade9eaefed2cea8cf88cc3c90212e19b87ecaddbb33ac8bbc18abdbd07040089040706000407040706000407040706000407060000000000000000000000000000000000000003bc00
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
  have blk16 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 618 0xfd9dee90101bf8bfbed91e98703cdc190c6afec070500890407000049a8b9a7cd2bfbb6e8a90219b9db93ead33dbbd7a8cb070400890000000003c1fea9f304bdb9d5970223d599d392880704008900000000040709f70401000075d3aaab0190b2aeef022d90d9fdfda207040089000002bf020000040702be0402bd020300007fc9e2cb0192b0ba8f0237dad686aadd070400890407008000000000040701c70401000003dbac82fb04c2c2e6ff023bbdd3e581c00704008904070700018f0201000008cbb1a503e595f0a1022cbebae7b1ca8e070400890407008000000000040701830401000004070080000000000000000001a692f3b3219db0d7026380ea8cd9da0704008900006d0201000004c1dce8db73c5e1df026d939bcef79607040089040707000000000000000000000000000000000000000000000000000000000000000000000006d9f6dd058f84f90202a8d9ccf7b7d8b0079ea49bf1dfdf070400890407040706000407060008d9fbed10eccdc90203d2c8adff8eb0bf0aecec9ddfcbbd0704008901abb1fda8bd01edd2c399d90223c3a3eae3cf69e08bb4ed0704008904070600040706000a87d19d09c8b7b90204e7c28ed1f4b7be0d8ca6b89afeb20704008950d8d9fff57fedb0aab1022acdfa8fedfb7485a998870704008904070600040706000ea6aecd06d1c3a90207dac6cbdedde98a12cecedb92d6b8070400890407000001f5cd808eed73dc84f6c902399584f6cdc6018a87aba5cf0704008900000194a8d1db01d2fad6df0242fbadebbbf207040089000049020100004102010000000000000000000000000000000000000000000000000000000004e700
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk17 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨29,1,false⟩],51,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 430 0xab5c8e1028adbad02258aebeb899eb19e50ba9e82a9de870704008906bbcdf298d1fd02ceb2aac5af990201a3d7ca878e90df02e38ea2eac5d20704008900000da6b88beba90ea79ba9b8d50205d2bbd6be8fd00c9fb198f5ac0704008900000407000000007797f2e5012ab3afc0a5be0705008900000000040707ed0401000003c883bac50134abc2ba9bcc070500890407008000000000040702db040100004d87bf9d01f283f1b9021ad18487ace1e807040089000002bd020000040702bc04020000000002a50201000003bcdbfee9049e97969502439bf9a2ebc80704008900000000040701cd04010000048eebc98102cbfea6cd024badb3d0cde70704008900000000040701af0401000001899c8ee1018ce0b5ad024fccb8c5edbe07040089000001a50201000000000407018d04010000039fd980895391e6b50266c6debfddba070400890407070000000060b8e6f101f5f492fd02018bc985efded2070400890407070002ce85fc9942e7cc8502019798dafce48607040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ab00
      (by decide) ⟨25, rfl⟩ (by decide +kernel)
  have blk18 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 419 0x3a7c9d8ab02e4d494ef027eecd0ea88b4070400890407070002808594d3018dedc0f7020188e5aed19cba0704008900000000040704c304010000029d8de1c302c8fbb0a702018df3decfbfca070400890407070002b79afedb0198f1efdf020198b4c0e1b884070400890407070035adb9fb01bffbd1ff0201c091af80ece407040089000002bb020000040702ba0402000002c89d83e303ac9e8dc70201ccaa9e9392bc070400890407070002caf8e78b02d290e4cf0201dfa9caa488c2070400890407070003a282c0930288f386b70201e5ec858da6d5070400890407070002d2b088d301f8fc94f7020287ecb686b8ba07040089000001e7020000040701e6040200007b82b4cb02a8c5f48f02028ef6f59abb82070400890407070001d70201000001cd0201000001b2c4abab038ea5fbef0202cafb88bba9fd070400890407070001e7e6c2c32eae8da70202e382dbcda7dc07040089000001bf020100000000040701b7040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk19 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],149,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 415 0xba0c980d52adccef4910221e8f6cbe8950704008922aaecb0ef06eefc89e30222a2a0efd6f20704008909b2979b8d01f0b7ebe90223ce9fdba38b0704008940bffae2b327f0ee8bd70224fa9ec6efa3070400890ba0b3dddf1d9ddff1930225ecf38eccde0704008921ef86aafd06e381a299022798f1fa98f6070400893fd187c6a327dad786870228c4f0e5e58e070400892ab7b594b530fae4c4f10228fe9b89d3ec070400892d93f5d3c73effa980db022b9ceebcfdbf0704008939cfa3ddb941beb29ca5022bd698e0ec9c070400890bf7ecfaa50ff0b3e1a1022cc8eda8c9d7070400893cfbdcf3bf34d59fd7f3022d8297ccb8b5070400891e80e2de832ebcd486e7022fda95a3d0e5070400892f92cffda724b4cbf7bb0232b292fae996070400891ad9f4e1f312eab5a9970233a4e7c2c6d1070400896beaaa850dd4b39e810233de91e6b5ae0704008904cbdbb8911bf39b839d0234d0e6ae92e9070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨74, rfl⟩ (by decide +kernel)
  have blk20 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,2,true⟩],23,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk19 (.nil))
      400 502 0x5894f4a911d0fdd5020191eeacdd9e8e9276f5d7ea96ec0704008904070000000004072de0dddad331cfecd2f7021de4fa8983cc070400893cfe85bef14294c5e2fd021f90f8f4cfe4070400892cca80b18b08f599d6cf021fcaa398bec2070400890000000000000000000000000000000000000000029aa5f3930180b4c7f7027ab7ddc4f0dcc901e9f482f890cc070400890407000000003ae69bfcab4f9bb584ef0210afae80d6bb23c1eed3eb070400890000000001e3bf81df02cda6f7930203e695a7acc2f8099691d2f9f90704008948a594908d010fd3a3ceecd325e68dc8880705008900000000029d85c4f70290eeba8b020491f4b8c6b39e0cf6ad8b8ac6070400890407060059dbb1ff59f2baf30245d0e79ed0f78d8801cfa392c9a9bbe2070400890dbea1ed82af11eaa8fca4a30205a6d2e4fa9ab80fe4949ad3f207040089040706000407060002c195ffd702e08590ab0206adfbd99ee0fc11a8e19bf1d407040089040706006896fbbf01ecd8abb30208c4848d9280e114cdae919fac0704008956f4b7f7dd01179ba9ffd9a8388884e9c107050089000002e5e5f2d701d7bb92ab020c8284ccbe90cc1a88e0e0c1a60704008937b39ab9c329b7cf8fa7021cffe8fba6bc3ef4e1c681070400890000000000000000000000000000000000000000000000000000000003f300
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk21 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,3,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0x1e185aa98bda4b501d6f892a5a5b0f1020783a583e0f3b1dbe01f81a3b8a7a5838c01acc9f1e0a8c8b50704008914b6fdc88af9ef048affc1cefee3022faaafada6a5b29201d0f4b28ec7f4b6098ad08be1de850704008900000002beeea3ecabbdb60affb1e4ebb7823d98b6bca9a407040089000006c5efa1c38707d3b2b4fc9b0210e48f91dafad34a89acdfe9d7039c9de2e3910704008900003592f383c335add2aaa7027bb6f3c0b4a704a0e58b8693070400890cd7d19b8917f3a18db50201a3bbfaf1b3f805a2fbdaaf83070400890fa7f7fddb0ddfa0b6df0201cfd3a2e1f1ac05ceadf4e7a9070400890495c281e10bc1fc84ad02028fe5f9e99aef06d0c4c490990704008931adadcdfd1f9e80b1990202ba9ae0d3a4c607a7a8f980e4070400891dd5dfa08f1ba68aa8830202e7afbc91fdd907d2db93b989070400891398adbb8b2ec8aae8cf0203b997a8f9a3c708a9bfc8a9d407040089178899e2912fabc0bd9d0204a790dcf389d809abd697d2c407040089000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
  have blk22 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,10,true⟩,⟨19,1,true⟩],23,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 457 0x4c50201000004910201000000000002bb0201000002a502010000028b0201000000000000000001e30201000001d70201000001cd0201000001c70201000001bf02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dd0201000002a50201000000000000000001a5020100000000000183020100000000006b02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bf02010000000000000000018f020100000000000000006d0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b020100000000005f0201000000000000000000000000000000000000000000000000000000000000000000000000019b020100000000000000000000004d02010000000000000000000000000000000000000000005502010000000000470201000000000000000000000000000000004902010000410201000000000000000000000000000000000000000000000000000000000000000003c600
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk23 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨13,6,false⟩,⟨19,1,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk22 (.nil))
      400 411 0x330300852d0300850000000000000407000053c2b997fd64fdc5d0990245bccaa7e1a9c802b2d281afbf940daac2ebe6ed0704008900000005ac85dbd2e8f217cb9dd2a6ee0183a2d78798070400890000019dd799fd019f99b399020195a2e1bdc584d10592eda5b7ac9d1cd2d58dc4d20704008902dfa4f1c08702e3a0b98bdb0207eda9dcbab6a522d5a6bfe7a901c0f6c5c79a07040089000016a1c98e8313b4ecb4e70239baffd2a6f901fdcfb7e6e5070400890987bbfec906e69a98f5024c8cb68aebdd02ba9ac2b4fa070400890f9ac6ab9f0160d4f39c98cd02ceb3c5f9dc0705008912e9be89cd17db9280a90224d08b8190c69c72abfcf3f59407040089040706000ad9f4c8f5118cf58db1022ef3eec6d087a7018bcffbd897f5070400890407060005958daec30101a7a488bd8db103c7c9db96860705008906e0e1c0a515a6998ba1024bbceaacdd94ee01b6a3e8d8d9d70704008907acf0d59bcb03abc5babf8f0201cdae9fd7869903effbe29fb907040089000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
  have blk24 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 518 0x2ddbbd90105cddfff9988f6850dc5b7c48c9f98070500890407000001c3ddf4caf90129cbb2e1d1f764b8c0d19c07050089000001fb91cceb02b7ee8faf0230da85f4fae20704008900000000040701a5040100000399c4b58b02d7c58acf023c8f8fb7989d0704008900007f0201000004070291b6abbb36d7d5bf024d9aad88b29207040089040700800000000004076504010000000004075d040100005b02000004075a04590203000004f18dd1f30382d3dd97026aebd08eb39a0704008900005302010000000000000000000000000000000000000000000000000000000004efc68d03d9c6e9020a85bf8bb3c2c4c115e4eeeb96e99d0704008969cff6b8bbb17a8b9bc5e5bd0218a0cafdd0d49c34cfafd892db0704008900000407000003a4a080915486b39d0243bc9d8d89d707040089040700800000000004076104010000040703888de1a1059b8c99ed0256d2ec8db4900704008900000000040751040100004d02000004074c040200000000000000000000000000000000000006c2c5cd0c9aa4a9020ff0ed94d28d93f221a9d4a2f5dccb0704008901c2deb086bf68c7e0bffaf30222baa0e690c49048a6a7b8f6c707040089000002edb689af8501dfefd7db81024adff5d3ebff019cecf8fdc00704008900000407490200000407480402000000004702010000000000000000000000000000000000000000048300
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk25 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 425 0x29a9dabdb018fd488df022391d3ff829496070400890000000004071ce104010000000000000407118d0408c9020100040708c60403000002e28feea7014880b9b899d007050089000005a3020000040705a20402000002dd89d3eb02cbb9aaaf024fb0e890ead007040089040707000390d3929303acfcd0b7025b8fdc9b8bc307040089000002db020000040702da04029902030000018bd6bda301caadd987026c84e6c3ded8070400890407070002d8fff29b019c9afd9f027584b6f5f4c407040089000001ef020000040701ee0401d30203000058b9939311d89db70279d5c1f6bac3070400890407070001aa9a90fb01d0bb9cff0201839a9dc6bcd207040089000001d3020000040701d20401bf0203000001c3ca8eeb02acdfe9af0201888dee95f8e2070400890407070001c991aec302adee89a702019297d583e79307040089040707000000040701a104010000039da7cf8b01a9efdccf0201c3fde0c8b58b0704008904070700000004070193040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a600
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk26 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨29,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 432 0x293e0ccc902fe98c8f5026dfacdb3e4b107040089000003e7020000040703e60402ef0203000002b1ffb0f1018efae4fd0272a7ebcfd5e4070400890407070001b48cd8fb02eb87e4ff0267868b89a69089070400890407000000000407038d0401000000000381020000040703800402b302030000038b929bb901a0e4faa5027ff0bb92fff8070400890407070002bcc0aa81019187e3cd020189aca6f2a3d4070400890407070001f7020000040701f60402000030869e9901fef1fe850201b8918ff8a9bc070400890407070001d9020000040701d80401bf020300002edbf9a901aceeced50201cf908eb4a0bf07040089040707006dd8b2e9028b9c82950201ede2a2e1f7c807040089000001c1020000040701c00401ad0203000057d3f9d163a5a6dd0201f49394bcc0e007040089040707002a87d3d95a9685c5020287e6debbf2a107040089000001b5020000040701b40401a302030000029493f4d902acc1c2c502029c9bd7e2e4d8070400890407008000000000040701ad0401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ad00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
  have blk27 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],29,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk24 (.cons blk25 (.cons blk26 (.nil))))
      400 457 0x683f69103f79d9d022cacbef2f9e7c4db3ac2d0ae8fcac40704008901c7babccad5ed01a1df94dcb3c90201c3deedcbbd8e8b0282a68a81f9bd07040089000002a7e1d1bdd911a2bc87ffc50206dffad2dac5ca08f488e2cac607040089000004070000000002b195e5f101e0c6fdfd0255ceb193a8e40704008900000acf02000004070ace0405c50203000002dcc594a101e99da0ed0265c0cbb3ecc707040089040707000000000000000000000000000000018588e308b192c7023296f292f99dffb451a6dafcd6a0aa07040089040700000407000040f5b995bd37a2b5c2d9021bcc8feccfa32cdaf7d3c80704008900000000000000000000040766c90433a9020100040733a4040aa702040000000000000000048d86cd08ffc5a90201d7eba2a3e1dc8a05a1eafde085a6070400890407040706000407060005cacbf90102d3b6a2a19baf8707f2b0b6ada4e507050089018ae1f8e0ad1be0b1e0890219ec8ff9c4914cf7b8b48f07040089040706000407060008ccb18d01dc89e90203bfe5d0e38fcff809c3c38aa3de9d0704008973d59fe4e5179186ade1021effe6e799fd54b5f7a6ce0704008904070600040706000000000000000000000000000000000003c600
      (by decide) ⟨14, rfl⟩ (by decide +kernel)
  have blk28 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],521,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 434 0x2bbc0f29b0180c19d9f021293bbfef382a007040089000005ef020000040705ee0402000005eb020000040705ea04049d0203000005c9020000040705c80404a30203000005bf020000040705be0404ad0203000005af020000040705ae0404b30203000002bf87e99301819c9bb7021598b2f6b396e8070400890407008000000000040705a50401000053acc1fb0193be99ff0215d2b58dd28bd2070400890407070046899dc34fb68ca70215e5f1fba8e3ca07040089040707003afdb88b01d082d1cf0216a0dcf691feb00704008900000593020000040705920404cb0203000001d1fcb9a301ace7e5870217849393bd94fc0704008904070700018db1e7ab02a1f4c7ef0217c0cfd5bafbd9070400890407070004f9020000040704f8040200007fa8c0bb029f8ca6bf0218929acca486a4070400890407070002bc8a8bcb3f9bcf8f0218d08ebcc3efb907040089040707003feeb4830292b3f0e702198ed0f7bbb58a070400890407008000000000040704e9040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003af00
      (by decide) ⟨260, rfl⟩ (by decide +kernel)
  have blk29 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk28 (.nil))
      400 405 0x1c8c2e2eb01ecaa8daf020cc68ef7c8adf4070400890407070002c4f8df9b02c6cfc69f020cf2eabccff9e907040089040707000000040707eb0401000001f5ce8e8b318fcfcf020dbedcab838cf907040089000007cf020000040707ce0404cb0203000001ddf1b59b01f0cd849f020dfcd4cbf588b207040089000007ab020000040707aa0404c10203000033ae999301cebfcbb7020e9c858e93998c07040089040707000793020000040707920402000001f7a9e2d301b4a486f7020ecbcfafdee9f10704008904070700019cbed5cb60dab18f020faccfd2fda0f007040089000006db020000040706da040200000000040706c10401000001ecb8eee301b28dbcc70210908aa0fac9e107040089000006b7020000040706b604049d0203000006a1020000040706a0040489020300004bc2e29b0191f5ed9f0210f5ff99d6e4c4070400890407070006890200000407068804048902030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨216, rfl⟩ (by decide +kernel)
  have blk30 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],359,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk29 (.nil))
      400 405 0x1ceacbdbb6ad6dfbf0208d18df5fb809207040089000010d1020000040710d00408ad020100040708a80406ed020500003df3bcab0cb0d8ef020982e2c192c29007040089040707003edaa0a3018fade0870209a8ddd0d594ea070400890407070001bd8aa8c301a8d0fba70209cfa7aaefc481070400890407070001e281bd8b2d99f2cf0209e9aee5eaddf907040089040700800000000004070c91040693020100040706880405f50204000001959994c35f9fd7a7020a90fbbcc1fcca070400890407070001f1f9f89302b682feb7020ac6dbf9ccfcb1070400890000000004070acf0401000001f2d5b8ab01f4e184ef020ae280c9f7cfa20704008900000aa302000004070aa20405bd020300000199b8b9bb02a4a98bbf020b99b2ce979b800704008900000000040709d30401000001a2a3d5b320baaad7020be095ce9a80ec070400890407070008f3020000040708f2040581020300000000040708af040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨179, rfl⟩ (by decide +kernel)
  have blk31 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk30 (.nil))
      400 407 0x407018e9f94e281dd1cb9b7ad99f90204d99fe5d9f3f6c76891fd96d69607040089000000001981d8f3db0580abb0df021a92878787c7f604c3c7dbe7cd070400890000000004070000000002abbed99b7da7989f0206be88978e9ba007040089040707000407008000007ed102000004077ed0043faf02010004073fa8040ad1020500000290c4b0f301b9a9b0970206dea5edc8e49a070400890000000004074cd70426ad020100040726ab0409fd0204000002bfaebda33fefd9870207abf284b4e7ea0704008900000000040721a10410d1020100040710d00408c30204000034e0d3ab4bfae3ef0207ce95d3e98fd9070400890407070001c492bd8301aa85e5e7020888d4fe91bc8a0704008900000000040714f3040ad102010004070ab90407b30204000002c0c3e1b30284aaa6d7020894c8d2d8f4ec0704008904070700019ab886cb1ef1ce8f0208acca94daaff007040089000012bf020000040712be0409a30201000407099f04078b020500000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨154, rfl⟩ (by decide +kernel)
  have blk32 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 415 0x1bcb3bdf30103edd8b393a0980bbdcbcdebf20705008904070600738ca6df7eedb4930242e9f2efb2dcdb9701b5ffdc9f84d9820704008918bcf6cceda70af2b39efebb0204d09298c5db960cccd29cdbdf07040089040706000407060001bdc5c2e101f5ca99ad0202a3dc90cbacadd205c0c3f7e1b8ab070400891ffd9cdc81cf14d9c7a8d9c302069abaa7aff6be0efed7d7ecb707040089000042e6bcf88134a699d1cd0210f1d4f48b8d28e4cfbcc207040089000001e7d8ade70196969bfb0208defc9eddf0dc12fbccb9ffd60704008960d5cda7c9299ea3e9f50215eaada2ddfa07040089040734b7deffb136a5bbddbd0218d8c2d9a4b70704008915f6dab4d1011a8fcdb4c7db070500890c8fc09dbb18a9ee81bf021aeb92e299a40704008946e7cdc1bd0e94dca6d9021cfde2eb8e92070400890000000000000000000000000000000000000000000001f7dedc8701cda6c89b020b93f7fcb5f7d517b4a9f4a5c8070400892590a4bd9d50b7d3dbb90218988cf082e232e0de94fb0704008900000407000000000000000000000000000000000000039c00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk33 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨31,1,false⟩],87,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 461 0x4ac895b101aad5a0bd02019ce0a8f99f98bb01ceecd0b6b6a40704008904d282d9baef0aaf8df9d4e302058798e4baffdc06d683d6b0e007040089000000000defd1868136d8cce7cd020dccbca686f7d40704008900001df902000004071df8040f8b02010004070efc0408a5020500001dc5c3d79139e9e3de9d0215a2bc99b7a00704008917f085c99d04e39adbb9021690b8dea79f0704008937c5e6a7e7328688a7fb0216c7b780df9f0704008959ecfc93278a89d2b70217b5b3c5cf9e070400890efd9dda9529f7c6cbd10217ecb1e8879e0704008903c4d1f3811ad5a1f0cd0218daaeacf79e07040089040714b1eaa2fb1187aae6ff021cc99ee2ef9b070400892adacbd8a915c2d7f1d5021dee99ca979a070400890fbdc495f31089d6b197021ea597eccf9a070400893c96adf1ed1981ebc3c90220b88f98e7980704008934f79495b73ec0c0d18b0220ef8dbb9f98070400890290f088e50db3f8e1e102229488a2c7970704008901bd020000040701bc0402000019a983e7a71285c9c1bb0224a6ffcedf96070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ca00
      (by decide) ⟨43, rfl⟩ (by decide +kernel)
  have blk34 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨29,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 417 0x21f4ffd7c72ba4e692db0216b3e686d1bf0704008935db8ea7eb16f4c788af02179b8fecb19907040089040719b7a4f0e929cbd3fe95021aec8bf69fec070400890c9e94ac87011c878aceefb90705008906f2f3f19125f196fe9d021cbadfc1dfa00704008934c9ddc68f16d7bda883021ebd88808ec0070400893bf889bcfd3cd4c5f499021ef0dcf2fead0704008932d682d0b716a6deaa8b02208bdbcbcdf40704008925fdde9a891ff7b4ecb50221a6daa49dba070400891ac0f88dcd05a6cb9ca902228e8489fd94070400892bc386ac872d9ae7bd9b0223a982e2ccda0704008920f1d1a1d937a087bbc50224c481bb9ca10704008924c7b6f1af37fe8298a30224f7d6ae8c8e0704008911e1baca851bf1e0f6810226f9feecbbae0704008933a7b4dafb0aa1bddeff0227add3dfab9b0704008917daafd4ff299fbcc5b3022894fdc58af5070400891b91bdfaed11cc9db2c90228c8d2b7fae207040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
  have blk35 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],2801,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 422 0x23e081d8b924ada483a50203c8c1d0a0c48a0704008913bec793f30dd0f7ff970203c8eba984dbbe0704008919c7cc99e3058ea8ebc70203cbb8efa696e1070400892fe8f29e9930c0a4a6850203cddcdce3bacf070400892493dfd6c52e95d3e4c10203ceb08eabe9b7070400892aac83f98b2fb48e9ecf0203cfad98d8afd4070400890589ddc1c31e9c8398a70203d0d3fbe98da50704008909a0e7a9810bcafeb6cd0203d1d18695d3c2070400891be98cafed05c89c89c90203d2a4b7de82ab0704008916c9d19e9704c1f6d2eb0203d59bd6e3d581070400891c83a5ab8f2cc5c88f830203d6c2b9f4b2d2070400891cd4a9d909e3e183c50203d892f5e9a7d80704008930ce9fd1ff1d98c0a0b30203d9908095edf5070400891db7f3e1bd2ce9d7e6d90203da8d8ac2b492070400892ba2ea89f512b1e5b0b10203dbb3edd391e30704008924b89fcce71ae0f3b8fb0203dd84a9c886e80704008904071bcb1988008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨1400, rfl⟩ (by decide +kernel)
  have blk36 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],2693,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk35 (.nil))
      400 413 0x1583a6cfd52b92aee3910203b6f695fed4830704008926bcb0da9b24f2fa9d9f0203b7f3a0ab9aa00704008904d09df4d327eec6d0f70203b99a83bbf7f107040089208bb8d7bf23cfc8cff30203b9edb584a6d9070400891baee1879105bcc6ce9d0203ba978de8be8e07040089179ccdb9b7188ec9b58b0203bb94989584aa070400892fbdf5da811cfbd1bbcd0203bce4d489f9b0070400890dbdb0cdfb29d19795ff0203bd8eacee90e40704008903d4fbeba527d5f382a10203bedee8e385ea070400890eb3a1d2dd208addcef90203c085cbf3e3bb07040089129bd4ede903d2aac9950203c0d8fdbc92a30704008923fafca88724b2d6939b0203c2fceaf9b6910704008917f9a8f2d118a18ef3dd0203c4cda6eeab97070400892aabfde2f5129a82f5b10203c6c7bbc7b7d00704008902b780f5ef0a9c9d92e30203c6f194abcf85070400891cebcae0ad2cdab680890203c7ee9ed895a20704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨1346, rfl⟩ (by decide +kernel)
  have blk37 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],2579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk36 (.nil))
      400 413 0x7f2c7add31ee498adf70203a4add1b09dde0704008909a9b78ab728e6e5a28b0203a6a7e689aa980704008925a4bf898924d4c9f3b50203a6d1beedc1cc070400892bffc4edf92680b1bae50203a99f858efcef0704008903d3b0f1f11499c3d9fd0203aac5e89fdac0070400892396e9bbdd10e2cbd3f90203ab9999e889a80704008904aabab4e114aaf8e7ad0203ad93aec195e20704008922f6aec3ff249893b2b30203afb79bfeb9d0070400891af9fbbcc918ee85e8f50203b187d7f3aed6070400892de2ad9b830993d5ebe70203b1b1b0d7c68a0704008907d2d796ef28bbebd7e30203b284e29ff4f20704008912a8f7aee703d4fea2fb0203b3abc5b0d2c40704008916cb9f83e52bbaada0e10203b4a8cfdd98e0070400890c8ba1aeab1fcfc3faef0203b5a5da89defd070400893095fbdbd726eba2eaab0203b5f98bd28de60704008918f9b882a92298e28bd50203b6a2e4b6a59a0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨1289, rfl⟩ (by decide +kernel)
  have blk38 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],2423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk37 (.nil))
      400 417 0x22a5fac7df10cc82a39302038af9c4a9fbf0070400890594b3e9d50ae28ddd9102038d9db1e79fde0704008919fbf4baa122b2ee96ed02038df0e3afcec7070400892ab7c196c7129ca9ffdb02038eededdc94e4070400890df8bdf48b29dd809dcf020390e882b5a19d0704008909ddebc4c30bd798efa70203928ee5c5feee0704008925feffac8107ccccd5cd0203938beff2c58b0704008903c88982ed1497a290c9020393dfa1baf3f4070400891ad5a98e8f22c4df8e83020397fda3d1a49c070400891a8dffb4d122b6bd95dd02039af4c2d6f6f20704008912d9b4bc8320f8e1b0e702039cc4fecbebf8070400891daffdd7bb19ac86a1bf02039debe1dcc9c90704008903c8bdefe71df5b087fb02039ebf93a4f8b107040089218cc0cce523e9b0cde102039fbc9dd1bece070400890c85ec8edf29acbcd69302039fe5f6b5d682070400892cc1aacc9d12d1bf8ab90203a0e380e29c9f070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨1211, rfl⟩ (by decide +kernel)
  have blk39 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],2311,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk38 (.nil))
      400 415 0x2695e3bbcf24eb9dfdc30202f8dad8bfdd800704008917aab5edfd2bcdb1e9990202fca5a98ddebf0704008922e986c5c32495becca70202fda2b3baa4dc0704008912cedf86b503dcc69af10202fdcc8c9ebc900704008926d29bc8fb11bba2bcff0202fec996cb82ad070400891abbc6fda718e1c88fbb0202ff9cc893b1960704008915fad186a50e9093c9a102038099d2bff7b3070400891998fc95a3229f89a987020382bdbffd9ba10704008914dad8cee117ce98b9ad020383bacaa9e1be0704008913f2e7bbcd17b9b582a90203848dfbf290a60704008911eb9dbb872ac0e0929b020384b7d4d6a7da070400890bd4c4ca8515e6c7d281020385b4df82edf7070400892eae97c5d11cdef1eadd0203868890cb9ce0070400892bff8a87f72680a5d9cb020387859af7e2fd070400892bfcf298bb1ca1eaaebf020388ffafd0efb6070400890fe8a3f3b90394edcaa5020389fcb9fdb5d307040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨1155, rfl⟩ (by decide +kernel)
  have blk40 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],2203,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk39 (.nil))
      400 413 0x12f086e68b179fa1d7cf0202e78f9e9decf90704008918b8d8a5b70ecfe1e98b0202e7e2cfe69be10704008912d49f9fb52ad5e0bff10202e8dfda92e1fe070400890ef4b19ced02fdd6d2c90202ea86bda3bfcf070400892ddca396dd1ccec0faf90202ecd483c4faf20704008911a584cb9703bacddbeb0202ecfddca992a60704008910c89ab6a32aa092de870202edd18df1c18e070400891ee3aed5db19cff6badf0202eef7f1829ee00704008909c7eba5cb01f4e2a18f0202f1c5b7a3da82070400892094e5a6bd2dafbba7d90202f1ef9087f1b6070400892c849f9fc92681a9f7f50202f2c2c1d0a09f07040089178c96b1c121e9a8958d0202f3e9a4e0fdf0070400891beee6c9e722e3b899fb0202f4e6af8dc48d0704008911a4c5b6e516f6c7e7e10202f5e3b9ba8aaa070400891aa9c6b0b12c9a81f6bd0202f6b6eb82b992070400890983dacad51f819c9a910202f8b0ffdbc5cc0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨1101, rfl⟩ (by decide +kernel)
  have blk41 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],2069,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk40 (.nil))
      400 409 0x3091edd4c513aeb2f2c10202d1a5e1e5ccca07040089229ff69d8910cae7e7b50202d39ff6bed9830704008929e1e4f7c3128b97c6a70202d3c9cfa2f0b8070400892290aaefaf10c7d8dea30202d49d80eb9fa00704008906ccfd9f811ec389c4cd0202d4c6d9cfb6d4070400890abec8e9b315c8c8bed70202d69795c4abda070400891edf80e49719cf86f0eb0202d891aa9db8940704008925bb97dae924d98eea950202d8bb8381cfc8070400890be9ee9fd915eae9c9c50202db88c9a38aea07040089269c8bb9931b8ebc9bb70202dbb2a287a29e070400891bc5d087d122db9a8cdd0202dcafacb3e8bb070400892bbcdaefbd25f382d4d90202dd82ddfc97a4070400891696b099f721d1e0c3cb0202ddacb6e0aed80704008926e3d1b2c107e0dd8a8d0202defcf2d5a3de07040089078a99adb90b93a284a50202e0a3d5e681af0704008904d6bff6e327efe784c70202e39af4ebd48507040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨1034, rfl⟩ (by decide +kernel)
  have blk42 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],1949,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk41 (.nil))
      400 413 0x7fce098fd28c4a0d8990202bde092ead08807040089109cd887b7039fab9b8b0202be89ebcee7bd070400890fb3b7a1a516c6abb0a10202c1d4bc9ce8fc070400891995c783eb229eb1f2af0202c2d1c6c9af99070400891ff6c198a3108faa80870202c3f8a9da8cea0704008911f7c191e1178793e0ad0202c4f5b486d3870704008919fed5a6cd18d5b1b1a90202c5c8e5cf81ef070400890d8de1ae871fe9d0e19b0202c5f2beb399a40704008904ccf0da9314b1ea88b70202c6c5effbc88c070400892dda8aefcb1cce88f38f0202c7ecd38ca5dd0704008918ebb2b9c92295fac9f50202c8e9ddb8ebfa0704008908e5f78bbb159d9ec5bf0202caba99ade1800704008928d8d29ead11efe0ce890202cae3f291f8b4070400891280eabadf2ac58992930202ccb4ae86edb90704008915d6d49cd517e6fdfc910202ced89bc491a70704008929be84c9c72f9e8eaedb0202d0a8d7b986ad0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨974, rfl⟩ (by decide +kernel)
  have blk43 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk42 (.nil))
      400 412 0x7b395abd301bdb7bbf70202a7a3a4ea80f1070400891ad79ba8b718e78c988b0202a99db9c38daa0704008903ccbae1af5c8be0a30202aac49cd3eafc0704008905b7fb809f14c79fa9d30202ad91e2f5a69e07040089068d8ece9514d8a39fd10202afb5d0b2ca8c070400892a98a890db12968bb1df0202b0b2dadf90a9070400890fb4ad878720a4c6a69b0202b1868ca7bf910704008926dd9ff9d907dfb9cbc50202b1afe58bd6c6070400892f89b6a68509b58aee810202b28396d485ae070400891690d4a1ff2baed1c0b30202b2acefb89ce2070400891591c3bac9049d8dbef50202b3fdabad91e80704008903b1d5ffad1df0e88b890202b5f7c0869ea20704008923d8a6faf310efd7fa970202b6f4cab2e4be070400892388ebdbb12df9efe5bd0202b7f1d4dfaadb070400892e8e8c809b12fab8fb9f0202bae8f3e4fdb20704008913cfe68f8d17b2b4dfe90202bb92ccc994e60704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨905, rfl⟩ (by decide +kernel)
  have blk44 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨23,1,true⟩],1693,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk43 (.nil))
      400 411 0x22c8bdf2fd10d2f6929902029487aed39be4070400890cccf0f0891fdcd3eeb5020294dae09bcacc070400890ee980cac316b7ba85a702029584b8ffe2810704008920cfa2a8ed06c386eec9020296d4f4f4d786070400890893e1a0f1158ce6fcfd020298cf89cde3c0070400890191e89deb1d94ecaf020298f8e2b1faf4070400891d86b3a79519a3dde4d102029ac99ea6effa0704008924f8aba0cd2ea9e2f3a902029bf081b7cdcb07040089048db2ac9327e197c2b702029ced8be493e80704008908cef2bad101dcca8bdd02029dea9690da84070400891d818394f72380d7c2cb02029ee7a0bda0a10704008930b0dae8b91d92cc8ba50202a1debfc2f2f80704008903eaa9dcdf6288ac930202a2dbc9efb9950704008929beef9dab128499cdef0202a3aefbb7e7fd0704008908e9baa29d28d9ffc0b90202a3d8d49bffb20704008930ccf0f7a11d989da7ed0202a5d2e8f58beb0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨846, rfl⟩ (by decide +kernel)
  have blk45 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,3,false⟩],23,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 443 0x2af9b9a9185b7a53cd29ee9e7bea102058ebd94c5bcd19eb516c8ddb2f9a1d9a17dccb4a6d4f8d70704008907eefcb0babebf0ebdbe81b79ef30222b98ec6eed8a4fd019884f599f1b1e106ce909cf9e6a20704008900000001e887c099dfb2e60880a18e90c3f22cc49cb8afb407040089000002acb5b1f8d70585eee9e7ab020c9babd1f3fdd035f4a1dca39402ac81bbd4f80704008900002599cb99d326a2ceb1f70259e1e28bf7e9038c99b9e5950704008906f4dffdb9098bc384a50276f389b5f5cd03eaf885ef8a070400890f95c5bceb12b9baafaf020197859383b5b7048ac29f9d86070400891dafeaa5911cffd7fc9d0201c5dbc2afc0ac04e9a0eba6fb0704008905ea8eb3ed18a4f8e5c90201e4c9f18afff605a8b59e82f40704008907acec9adf10f1a8c293020285b7e5aafcbb05c7ffb7b0f00704008910c89dac9b12dd98df9f0202c0fb9af7ab89068793ea8ce90704008909ccd8cfc111aaf1b38d020390fbdefcc1a306e5f2b696de0704008924daf0f58f16e0f6a1830203cbdace89cbc907c4d182a0d20704008904070000000000000000000000000000000000000000000000000000000000000000000003b800
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk46 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],23,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 458 0x65f0b1c9016cdebba5ccf1be03dff99be3e0ca14ef819accc3070500890182c1bdaa9702acb5b1f2eb0205dcabb4a491c719a0b2adb18b018cc4fcb4940704008900000582d8a4e50180c4ede1025db0ddd2aa80ba21a5d9aee9bc0704008901cdbdd2d293298caa90b7020485e6de80abd001b8cfb5908c07040089000000000db4c09c8d06a48bdce902248fb4a181c4a733f9b2dacfe60704008903ccf2affef95c96efffe502019f87b5cba6a201e4e0fb8bef07040089000000000eec80edab0a95caddef0246b0b1a9b08901f3bc92b590070400890df2da9ad109fda9b3dd025c8ff1a7d7b6029fcdd8b0f20704008908adeabbe508efc6a0e1022293e6a284b6e965d5dd89849707040089040706000ce5d6a59f10fad9cad30279e7fc92b6b202cbdf9eacd50704008911b9cd94db078bc1c1df020195c5f8f0d88002e995ccff960704008911968cad8111eae4b2cd0201bae985ded9f50395a792faf9070400890ca2a982fd02ba889a990262e4b69cb486a701cfa4c7e7d688070400890787e8bcb7cf04e4e0d2d1c30201d69882b0cdf603c1b8d8f6dc07040089000004070000000000000000000000000000000000000000000000000000000000000000000003c700
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk47 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,8,true⟩,⟨19,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 468 0x2ab02010000028b0201000000000001e90201000000000001d102010000000000000000019f020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049502010000039d0201000002830201000000000000000001a5020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003870201000000000001c902010000000000018b020100000000000000006d0201000000000000000000000000000000000000000000000000000000000000000000000000000000000005fb0201000002910201000001b50201000001a502010000018502010000000000730201000067020100006102010000000000000000000000000000000000000000000000000000000000000000000001b3020100000000007d0201000000000000000000000000000000000000000000000000000000000000000000000000000000000061020100005502010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk48 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨13,2,false⟩,⟨19,1,false⟩],23,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk27 (.cons blk31 (.cons blk32 (.cons blk33 (.cons blk34 (.cons blk44 (.cons blk45 (.cons blk46 (.cons blk47 (.nil))))))))))
      400 679 0x39020085000000000000000000000000000d00830307029802bd008200000000000004f10201000004af0201000000000000000002fb0201000000000002850201000000000000000001d30201000001cf0201000001c50201000000000001b7020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000591f998b385bc9a16d885a0d486b67ea1cfaace9007040089000012c6e8f5ad03dafbb1890232ce9fb1f0f99d01dfb1d195c6a909db99e58e8f0704008900000003f2a9e38387e21197c19acb9e5fd0dfe1e807040089000000000002f9b3cbe0ea0d81e3dbc648b6b680070400890000000012c2849d8f179687c98302028686c4ffad9c0704008905be8db4e10aeab99fad020286b09de3c4d0070400892792ede1cd11c899a8a902028783cfabf3b8070400892bc5adc59325f4dfffb702028880d9d8b9d507040089239282a0850783cda081020288aab2bcd18a07040089158cec9acb049c95d28f020289a7bce997a6070400891be7d7e3f505c7f7fab102028af7f8de8cac070400890a83acc5b115bcdcb7bd02028e98f0c7f6b70704008912db8fc3d7179b89eaab02028f95faf4bcd407040089049f90fae36cd098c702028fe9acbcebbc070400892fa7f3efd51cf79df3910202909385a182f00704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186c0d8e30182dea4c70201a8e6b5fbf8aefb01aa90c6c2bae10704008904070000000000000000000001a18acc9f549198d302209af59092ae85ed64c7c589e892e70704008904070407060004070600000000000000000000000000000000000000000000000000000005a400
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk49 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 435 0x709ea3f9018eafaae50201a880d7d580d3b50395dfebef8dca070400891487a88fabf710b3b281b58b0203c9c4e8dfd38008d0ffc7ebe10704008900000ecac5e3d502f5a7c791020a8d8e9cfdde0704008918c49885bb1bb296d7bf020b9a85f885ed070400890407279cbfeaf3138b95da97020cd5faf1bbac07040089379cc5a79f3881feb4d3020db3f5ae968c070400892ee3e4bcd114ccd09ddd020de2f2ccc3bb070400892daea0fc970989a098eb020eefeaa7cbca07040089000000000000000000000000000000000000000000000000000030ebdab309e2abd702028aeae6e7dfcca304c2f2c797a8a307040089040700000db3c9c6a102d78edaed020cc9b6d9c9c70704008904073dea86eec91981e1e9f5020e9ca781fc8c070400891cf9eaea8d05e595aee9020f85df9695af07040089000000000000000000000000000000000191bef99d778592f90202fb87838e91bcf4069bb2b4d8b5b2070400891bb9d4ede3ef1fb4a3a5b2e30206b6acc9bfd5840dbdcad2f0c507040089000004072193a5978706d0d49e9b020fe2d392bced07040089000000000000000000840000000000000000000003b000
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk50 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 407 0x229eae8960e583f50249c3cd8cdb9fb1779196ec8bd607040089019bed92bb9707c1c0edd5eb0202afcaa099a8a603ebf09a9f9d07040089000000000b98bff7af119da19ea3020984b0c3c2d7070400891ae6a5b6c114ace8de8d0209a48697f282070400890bfaa8cda711b0e9afbb020a83879580840704008923e1b8beb31dd1d0afd7020ac2b2bddeda070400890a98bcd1b109c4a393bd020ba1b3baecdb070400890dfea8eca90aa5b8e5d5020ca08a8caa880704008921bc8c88d51d96fad891020cdfb5b588de0704008916ffbbf98f04ccd8e583020cff8b89b889070400892599949ddb0ef7cea2df020dbeb6b296e0070400892189dbc08d1d8cf0fce9020dde8c86c68b070400890ed4b6c59919b5b6b185020e9db7afa4e10704008905d5a6fbf7108fe985cb020ffb8efdf08f070400890cadfda88302bcb2d4e70210babaa6cee50704008916be9e9a811afde4dbcd021199bba3dce7070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk51 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨29,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 441 0x30c1b7a70181cffbbb0210e9b682b2d798881699d0c2c09ec40704008971aecd988eab16d68fb882ef024aa0ddea85e39d61feaa8087c607040089000000000407000000001cabbd83fb1adfe094ff020aca9eaaa4c00704008921cdf3a9a31be6d1b687020bc1a196e2ea070400891387c6e4871ff5caf39b020bfce2cd81ff0704008906b4b18ac501a489e8c1020c9ac3a891ca070400890ae28fa889179df0cfb5020cd684deb0df070400890de5b4c3ef1eeee0ece3020cf3e5b9c0a9070400890cd7a9b2f309c88ad597020dafa6efdfbe07040089179781c8bd04d1b3c1d9020effcbedccc8070400890f9dc4b7c1118cdfa18d020fbb8da3ebde0704008903a3eab9eb15de9cb9af021094afb59abd070400891698a3eca920c5ddc1d50210b29090aa88070400891eebbcf7f7149caac7cb0211c6f3d7f7fd0704008919e3c6b5b51a9e959ef10211e4d4b387c70704008922d1e4b5df14fdcc87930212bdf6c4b6a7070400891abbdb9ee113acb0cfad02139798d5e5870704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
  have blk52 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],521,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 417 0xf9681c1b913f380f4a5023187f2f290e6070400890ae8a2e6a307e4b1ea8702319ff4e1c18e07040089049c9ae5b511dad2e1f10232f885cbf3fe0704008903ad86b68b0bf4f0cfcf0233c08b9a84f90704008901e3c9e8a50bcccaf3a10234b894c6f6c50704008909e5fca8fb07caaa90ff0235809a9587c00704008909b99199890d90f2e3b50235c89fe398ba07040089078ce2acf301b5e0bc970235e0a1d2c8e30704008913b9a3d4c103f1edc48d0236a8a7a0d9de0704008915dffb95e304ace5b7c70237a0b0cdcbaa0704008913d18f8ab103f6cfe8bd0237e8b69bdca40704008979c3c5e705e7ebc9fb0238b0bbe9ed9f070400891beb949ce91c86e2dc950238c8bdd99dc80704008908c9f0a29f0cfad2cbd3023990c3a7aec20704008916ec8ef7ed0fe7f2a9c90239d8c8f5bfbd07040089129dddb8d90ef1e8b6c5023a88ccd4a08f07040089179baa9fc30ff1aafea7023aa0cec3d0b80704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨260, rfl⟩ (by decide +kernel)
  have blk53 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,true⟩],419,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk52 (.nil))
      400 407 0x9abc1978b01ef8d84cf0227bf93c1f0c2070400890aa681d5ad0287cd91890227d795b1a0eb070400890d8fe0c9cf13bec78fc30228cf9ede92b7070400891980e6afd115eee1f0dd0228e7a0cdc2e0070400890da2a8a78713c2a2a29b0229afa69bd3da0704008910eefe85970129dfa9fab4b20705008919df88e5c110b28ad98d022aa7afc8c5a70704008914c79bb5f9048e9f8ae5022b87b78686ca070400890cf0bdf38513b8a6cb81022bb7bae4e79c0704008910eefbf8a3012bcfbcd497cb070500890cfa8f9fdb0dead8e4df022bffc0b2f896070400890cc988e79f02c1e894d3022d8fcbcf9a8c0704008914dde882d70492e1cdab022defd38cdbaf0704008906af84e8c31291ceafa7022e9fd6ebbc810704008912f0fae1bb09b2f6cfbf022effdea8fda40704008905d1a6b3db012fafe287ddfc070500891b908d83d510d5bedf91022ff7e7d5eef0070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨209, rfl⟩ (by decide +kernel)
  have blk54 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],315,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk53 (.nil))
      400 414 0x3aa1f6f10183c9d4fd02029af5b884cbc4fd31e7faafd289070400890407000000000cd9caa99513b3dca2d1021df6b491d09e070400890afcd493e30298f79dc7021f9ec19da2bc0704008911e4b380b114b5f19abd021fe6c6ebb3b7070400890df9dafcd308b4d6d4f70220ded098a5830704008910cdfbe6f50ec8a1d9b10220f6d287d5ac070400890aafa7a2a112f888baed0221a6d5e6b5fe070400890aa392c3d70da68cd2ab0221eedbb4c6f80704008917b9fece8f1b96c4e6830222cee2f2889c0704008901d6b9e6dd16e983eaf9022396e8c099960704008918e4ddc2b304fac5f3d70223deee8eaa910704008916849c87ff15a2d382b302248ef1ed8ae20704008903b4ec83cd11c5fccea90224d6f7bb9bdd0704008915bbf9efc5159498fdc10225b6fef8dd800704008914bded83f10fabb8abfd0225e782d7bdd20704008916f39bcea91b88b0ffd50226c78a94fef6070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
  have blk55 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨13,2,true⟩,⟨19,2,false⟩],23,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 462 0x3f9bcd04cca2d90202fafac6c690a0b5e40d88d1f0e1d4fdb048dccda089a19b070400890013f8fcfb98cb9cbc5884a7c7bbfcc003e9f6cbbaa1960704008900002ba8c3d689953b80f4e4bb91020186aefdfe8a8dd504d188e184e1c119e4c7809ab707040089000035e7dabaff0ae1c5a5b3020789998a9493cf1f9bacbebeb301addafd93ac07040089000008fde8f3c90104c09086a9b9f3a829ae82cde3ea0705008901fc99ad8c9b32b8a2cf9f0218fad79f85ac8801e5abf9f3a007040089000000000ecefdc6c114e2dc8ccd0244e9d8ae9689029c97bfb6a90704008907f5aa958313b7989ca70257b793d9c2aa02aebbabf7ac0704008915dac09da90da1fb91f50272b9baabde8202e5a6f1bab60704008913a7ddb5cd03eeaca4a9022ab7a4af80aeaa7ea7c5c7b9c8070400890407060005dac58c970ec3c087db020197aae2988db6039c92b6fdbf070400891091e898c310cec78a970201b9e5a8cfebb403c0da8fffc50704008907c9eecbb913aebfc0e50201e88d8eb5deb603f7c5d5c2cf070400890ff0edc5970c8ceacd8b02028a8db9f1dfa504aeb19b85d80704008904070000000000000000000000000000000000000000000000000000000000000000000003cb00
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk56 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨13,7,true⟩,⟨19,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 464 0x3a70201000002b10201000000000002830201000001ed0201000000000000000000000001a90201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a70201000000000002870201000001d902010000000000000000019702010000018702010000000000730201000071020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e50201000000000000000000000001850201000075020100006d02010000650201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b7020100000000000187020100007902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5020100000000000000006b0201000063020100005f02010000570201000000000000000000000000000000000000000000000000000067020100000000000000000000000000000000000000000000000000530201000000000000000000000000000000000000000000000000000000000000000000000003cd00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk57 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨13,2,false⟩,⟨19,1,false⟩],23,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk49 (.cons blk50 (.cons blk51 (.cons blk54 (.cons blk55 (.cons blk56 (.nil)))))))
      400 491 0x3c02008535020085030702c402d9008200000000000000000004c302010000000000000000000000029b0201000002890201000000000000000000000000000001c70201000001bf0201000001b902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029df0ae9e8716ecebfa9cf508a58ab8878b1cf4868485f90404ace5fd9bbe84ce1399caf88fb0d26aecffd492df070400890000002aeaa6f1e4909001bd85e0cebea4089c89e282d207040089000018c5f2fdf31bfde7c2b10203a5dba9d3aecc0ec5adc9bfb050f6ecf7cd0705008900000020b7fcdbf5e8018f95faabdc069ce3f6da07040089000000000000000070f5918770c397db0212c6c2b3c5cea5b239f590eefbd591070400890407040706000407060060ecbbf74faaaacb021d9691cbd9ba86c556ebc999f2bbcf070400890eb6f2f5bfa70998c1e780bb02029ca9fec4f8f506ceafcc82df0704008904070600040706000191b99987019581c29b0226beae86a694b9ec68e8bc86a18ee4070400890cdbf2adbc8f02c5ca898c830202d583b0d8f39907a0e0adbbc907040089040706000407060000000000000000000000000000000000000000000000000003e800
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk58 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,6,true⟩,⟨13,5,true⟩,⟨19,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 473 0x5810201000000000000000000000002830201000001ed0201000000000000000001b10201000001a90201000001a10201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a90201000003a90201000000000001d90201000000000001a7020100000000000187020100007902010000730201000071020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003910201000001e5020100000000000000000000000185020100007502010000000000650201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b70201000001a7020100000187020100007902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5020100000000000000006b0201000063020100005f02010000570201000000000000000000000000000000000000000000000000000067020100000000000000000000000000000000000000000000000000530201000000000000000000000000000000000000000000000000000000000000000000000003d600
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk59 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,6,true⟩,⟨13,5,false⟩,⟨19,1,false⟩],23,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk58 (.nil))
      400 470 0x2008303072371008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f0200850000000000000000004d0200850000000000000000000000000000530201000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b02008500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058d0201000004c50201000003e10201000003bd02010000038502010000029b0201000002890201000000000000000000000000000000000001bf0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d300
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk60 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,7,true⟩,⟨13,4,true⟩,⟨19,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 478 0x3a70201000002b10201000000000002830201000001ed0201000000000000000000000001a90201000001a10201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d9020100000000000000000197020100000187020100007902010000730201000071020100000000000000000000000000000000000000000000000000000000000000000000000000000000000003073334008200000003910201000001e50201000000000000000000000001850201000075020100000000006502010000000000000000000000000000000000000000000000000000000000000000000000000000000006a30201000000000001b70201000001a7020100000187020100007902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5020100000000000000006b0201000063020100005f02010000570201000000000000000000000000000000000000000000000000000067020100000000000000000000000000000000000000000000000000530201000000000000000000000000000000000000000000000000000000000000000000000003db00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk61 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,7,true⟩,⟨13,4,false⟩,⟨19,1,false⟩],23,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk60 (.nil))
      400 609 0x3008303072a7b0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b0201000063020100005f02010000570201000000000000000000000000000000000000000000000000000067020100000000000000000000000000000000000000000000000000530201000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e020085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038502010000029b0201000002890201000000000000000000000000000001c70201000001bf0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004de00
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk62 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,11,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],23,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 459 0x2ad02010000000000000000000000000000018f020100000187020100000000000000007b02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b70201000001ab0201000000000000000079020100006d020100006902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f0201000000000000000000000000000000000000000055020100000000000000000000000000000000000000000000000000000000000000000000000001f3020100000000000000000000005d020100000000004d0201000000000000000000000000000000000000000000000000000000000000000059020100005502010000000000000000000000000000000000000000000000000000000000490201000000000000000000000000410201000000000000000000000000000000000000000000000000000000000000000003c800
      (by decide) ⟨11, rfl⟩ (by decide +kernel)
  have blk63 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,5,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk59 (.cons blk61 (.cons blk62 (.nil))))
      400 403 0x80083000000000000000700830000000004008300000000000000000c958eab97e30ac5bfd08c8902b7b688d1c767e7adc5ed0414bfdd8ce7e7f6e85abccbbcfae0dc03f7c0bfef89da07040089000002c4e0e9f1158fb8d2fd0201eec2d2cf9bfdea089ce3f9f3dcc62de2fa95dd80070400890000040700000002d1a6cde4bbe1fa0bd0e3e4c8d79640ddb0f2bbb00704008900004af78ec68d3ddff284e90219f6999dcadbd872b5eaf9dfe404fce3a18f9d07040089000000000001fca8f0dfc7c208d9d7dffdfe30b5f3bd88070400890000000005d48882a7970ac2a5f7eff506dfcba180bb0bcde996c99904038ed3fedcc8ae830ddfcafee3ccc74cc0bd9583a1070400890000001ed4fbb1b1c7e00187abfda582b405f19bdad3c207040089000002d7ffada503afc8c5c1022d8389f5b3a1e901c6dd8486979508d1face979a0704008971d49a8ac30102add3dfa5fb810ab3b8a09aa539f1e0818f070500890000000000000016f88a9b9cb8659f9feaec04b3b984ca070400890000000004070000039000
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
  have blk64 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk15 (.cons blk16 (.cons blk17 (.cons blk18 (.cons blk20 (.cons blk21 (.cons blk23 (.cons blk48 (.cons blk57 (.cons blk63 (.nil)))))))))))
      400 614 0x3cfcbeaaee20ffe99de9e58fbc6e8070400890004e3c58985c6158b9ae5d207040089040706000007fbedd0869420f382caba0704008904070600002cc8dcafa0019a97a0ac07040089003797f7b1c601aca5a0ae04d484a2070400890000000000000000000000000000000000000006a0f0bcf9aa1bcef4ee860199d8c7c00704008904070038e5f88a9001eac1e7be088b8caa0704008900000000000004070407040704070407040704070407000000000000000000000000000000000000000000000000000000000000040700000004868beff4fa11eee0c69663b6a4b00704008900000000000003b6b99b0c82869f0215f4cf89c2aab89619ddbfc082deb20704008938828b8287ed0b9a829a81c90279f8a6e2d8dd9e018f99828a9acf0704008900000c8ad1acbecb08a48096e68f0205a6cefff6c8ca069cf4a0e5cb07040089000004070000000004070407008004070700040707005b8ecff36cefb397027a82a38197be07040089000006d3020000040706d2040200000000000000000000000000000000000000000000000000000000003ac8cdcd880282c0bbfc0b9ed0ba070400890407040704070407040704070407000000000000000000000000000000000000000000000000000000000000007bcbc6d8c804a1c09dbc17dbeafa070400890407040704070407040704070407000000000000000000000000000000000000000000000000000004070407040704070407040704070000000000000000000000000000000000000000000000000000040704070407040704070407000000000000000000000000000000000000000000000000000004e300
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
  have blk65 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 636 0x4fbe6c505bb84c10210b8e2a0cb859d8d1ceac6cad5feca0704008953cda4a9a4a35afbd0cd9487021dd2c1a99aa8b033fdb1d4c38e0704008900006395a2808d40b9cae8e90236f7fdebb9c20704008901a29dc0c1bb79d6fbabbf023baa9ebd81a4070400894cbbea85d701c1e1a5a4ab023ea189c8dbe60704008926dd88f9bd07dfb4fed90242d3aa9aa3c807040089669d99b7d5019aa5eadf910248c180b1d8cc0704008952dbf7fe910196b2b0ed9d024bb7ebbdb38e070400890000000000000000000000000000000000000000000000004dd291c35ff9b0a70238bdf585c6b807040089000001a1020000040701a0047f0203000000000407018d040100000407008000000000040701890401000002e494e7bb0388f4e1bf0248e2fdc79fa4070400890407070000000407730401000002f5d1c1f34add8d97026385aee8ccac0704008904070700000000000000000000000000000000000000000004c698850283b4810213efb6f1c9c8ab862098ffe8d0a7ae070400890407000001cae0cfec9501e591f3e5d1023d8bdcf3ffe062fdf7dfc3070400890000000004070185040100000407008000000000040701830401000001fd94f6b1014ae283db8ad607050089040707006f02000004076e04610203000002d4cd8cbd038ede95d90265e0bae7dcc8070400890407070000000000000000000000000000000000000003e8cae502ffd3e1021cc99dbf8da5e7fa2c8888bca781970704008961e5bebbf8ab57d2b9aee4ef022ea5d1e2eaf49f47b2aaea93eb070400890000040700001aca9a9302eadeb8b70250df9696ccd5070400890407070000000407630401000000000000000000000000000000000000000004f900
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk66 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 480 0x4e7f9f5039990b10206cbd2dfc793d8f30deaa391fa83be070400893ca984f5c4f736e5b280bacb020ea6a4a5bd89ee1e80cc93f1b40704008900007fe79f90c9011f82dfbde3d8418c87a7b1070500890000040702a8e58ce70284b498fb0227eeb4e4edd60704008900000000040703c30401e3020100040701e10401df02040000018bb281cf5ef2c3c3022cd88782bcdc07040089000002c9020000040702c80401b50203000001fdcbdbef32dbf8e3022f9a8de8cba907040089000002a5020000040702a40401ad0203000077c1f8ff019df7ebb302379598f893be0704008900000000040701e10401000001abf2c3c765b2d0db023ce8d8d09b9a0704008904070700028184a88f01b9b8a8830245e88cc8ea9c0704008900000000040701ab0401000001d8e3b1df02b7b5fd930252e2e6edeb8207040089040707001eced1b74991ed8b0259d58addc7e10704008904070080000000000407018b0401000063b2ed8f029ff98983025d9bbaacdd9c070400890407070001a2d9a79763c797eb0264c2d4f9d6a60704008900000000040701810401000068c6aac757f6cbdb0268a3bff7b9f6070400890407070000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dd00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk67 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨53,1,true⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 451 0x29fa7ab8101eeb480cd0228a5e6b0f4f907040089000006df020000040706de0403b102282c0c0801b501b40c60560b0a050100040703af0402950206000001eaf0fce12efcffad022ac89a9a8de20704008900000000040705890402cb020100040702c40401fb020400000195bdedd10196c3b2dd0231df92e7c4e0070400890407008000000000040703850401000001a59c9ea10292a6f2ed021787c3cce1a7b5fe070400890407040707000407070001aab7bcc10293acac8d023ef9e7cedfb907040089000001fd020000040701fc04019d0203000001bdbcd8f1629aecfd024ad1c2f0baae0704008904070700028c80e29935ccfa850250ed8dd394aa0704008900000000040701bd0401000027ebbfc144a49b8d025486eaa8fcb9070400890407070001af020000040701ae0401ad0203000000000000040701ab0401000056d5e7894dd389b5025e83ddbca1a8070400890407070001b7a7cad160fd83dd0264fee2c2d4a90704008904070700018db894b1028dc68abd027fa7fd96e0c907040089040700800000000004070189040100000000000000000000000000000000000000000000000000000000000000000000000000000000000003c000
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk68 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk65 (.cons blk66 (.cons blk67 (.nil))))
      400 451 0x4070407000018e1b3c3a3f92eaaa4d2e0e5020c8eb2e487adc715eb8ab6988107040089000004070000000062fef8e901c8df90950223f8eda7b9c80704008900000000040717c7040be702010004070be304030000000000000000000004070394ef9502eef4d1020cda93c1879895b816f3d3eca2cbfa0704008944d7b7b19bff60ffa9a1d2b30218a2d6f3b2a3f12be0e2fd8d870704008900000407000001ee8df9a77bc9bbbb0232c5dd99f1df070400890407008000000000040701c70401000001c5a78dc701bfaee2db0235b1fda6c8880704008900000000040701b9040100005fc9d7d75f88ceab023eb2cbe3d1e607040089000000000407019b0401000002c9b580df02f1d8c0930244e4f19fc8cc07040089040707000289ad93e701ccfce3fb024efb9396a39f07040089040700800000000004077f0401000002f4cdaeb74ac2d68b025dcf96eaabf4070400890407070079d389cf02c891dbc30265b586ebb78007040089040700800000000004076d040100003dc2f0e701a49adcfb0269b6fab1de9f0704008904070700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c000
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk69 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨47,1,true⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x1deecbb9b2cc8f29f02388bc2d4d4d607040089000004ed020000040704ec0402b7020100040702b60401fb0205000001a49bf1ef0142c09ef389df070500890407070015bcbaa76fc2d8bb0238ec87ef979da8070400890407008000000000040702e10401000000000000040702d50401000001df94d49b0197edf79f024af29aa59bd607040089040707000194d0b1c301bec8b0a70250e1cfc1afca07040089000000000407029f0401000001da9cb4b301ccbdfdd70253e3fb8188da070400890407070001dab7f88f0159fdf3e3d9ac070500890407070001cb020000040701ca0401890203000073c1cad3178d8ef70278d1c0c4f8de07040089040707007185befb16cdf2ff020183ecfa8e8ed2070400890407008000000000040701b50401000001f582b5833180bde7020187d9cebdffc1070400890407070001a5020000040701a40402000074cbc4bb01b8949abf02019ffab593f99207040089040707000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
  have blk70 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨47,1,false⟩],79,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk69 (.nil))
      400 476 0x4c58ee10103d2b6a6d1fea2b705cfa782c3eae6070500890407000046add2aac735bb81b3db021bd7e39ebdf6070400894de4b3ff8d0fc7a3ffe9021dd1ece8edf8070400893e9de088a533eb8493a102209fa4a1adfc0704008901a2aab2a14f849dc6ed0221c5fffdcdfe0704008911bfc8d1b352a3d6e6d7022299adebddfe0704008940d9bfcacf0cf8a6a8c30223c089c7fe8007040089269bd1bdf92f849aeae5022493b7b68e810704008959939fb5d525c398ad910225ba9392ae83070400892cb78a86fb57d5978aff022a81d4959e89070400891081c4f9d751fdd688ab022ba8aff1be8a0704008950809ef59d37b1f78fb9022da2b9bbee8d070400890cfbc4c7af3dd6ddc2a3022df5e7a9fe8e070400895095bd8fb123dd9ea5bd023196ccd0ce920704008906dbed97c301abfc9ea70231e9fabede93070400891fc6b0f98906a7d6cbb50233e484898e9607040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062d9a9cb7efbd58f022ca98cd6f68207040089000025e7020000040725e60412f7020100040712f30402f5020500006fccd6d70130eeb3d997970705008904070700000000000000000003d900
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
  have blk71 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨43,2,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 418 0x42f2abc8ab3ef7cbb8ef021cdeecd295c6070400892ed1e5e2a719ecaaccbb021deafbe9fda8070400894ceceac0e151b8eea3ad021eb183b5f199070400894bcbdec19d40d6a2b7b9021fbd92cdd8fb0704008902f087bcb342d38dd5d70223a7c7e184910704008925bbb283ef398699c4e30224b3d6f8ebf2070400891d98c4e7a526f08786a1022685eddcc7c50704008916ea9ad587158ae8b09b0226cbf5a8bbb6070400891996e09fd936cbd5fdc50229aa9ba3feea0704008910d1f0dfbb24aedcd1bf0229f0a2eff2db0704008936b488c0f12bf5c7e4fd022bc2b9d3ceae0704008929a0ebeacf29a4f5a0c3022d94d0b7aa80070400891ab5e9e1eb26a98eb8af022ea0dfcf91e20704008906f1a4aaa111f2d0daed022ff2f6b2edb40704008909b68de7ff33b8abf2b30231c58d96c9870704008926fda7bab928eacdfda502328b94e2bcf8070400893fdfe5d1f30cdffadd970234e9bade80ac0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk72 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨41,2,true⟩],127,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 415 0x48eb84a8ab4adacaa4ef022096bd8990b40704008923849bd6c70780ebf7db02219694f5f9ad0704008925f1dcc6ed16ceb888c90222d5d8d996e2070400891699cdab9f04b8a988d3022395c4cfcb9e070400894a98b3fbc11defe3938d0225d4e09fd1cb0704008925aeb6fdf316c0fdad97022694cc968688070400890a8a82fc99028280cc850227d48ff9a3bc070400891b9de7fba741cb91b5bb022993d3dcc0f1070400891f8ac1fba315a0999387022a93abc9a9ea07040089379ac7f0c93892e5b8f5022bd2efacc79f0704008905f396b7d72ea4c1faab022d92b38fe4d4070400893f93a688a148e2d184ed022dd29f869990070400894096a1bdeb39f8aac8af023091bad69fbd0704008913f18f839503fd8380d10230d1a6ccd3fa070400891887ca9ed140f9f1efdd0231d0feb9bcf20704008904969bd2836aebf6e7023290eaaff1ae0704008932a0af90b70a86bcd08b02358ff1f6ac98070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
  have blk73 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],853,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 426 0x558dc49358c0dab7021aca9cfde9a79e0704008904070700018f83b7eb0187eabeaf021aea9680debdbd07040089040707000000040708b7040100000000040708b104010000089d0200000407089c0406f10203000002a4df9b47f8c69f021cacfdb3a4f0d607040089040707006bfa82c301a4c7cda7021cbdbab399e5b80704008904070700018cd4d3cb63cef78f021cdec2ddad82f0070400890000088f0200000407088e04078b0203000076feacd33bc588f7021e868afec9a4ba07040089000007f5020000040707f404078f0203000037de939b76afea9f021ea885fba7e1a007040089040707002d94b58b74a18acf021eecb59e8aaac2070400890407008000000000040707e5040100004493f8fb78ede4ff021fc2dbe6fc8bc0070400890407070042c4ee8b54e5afcf022088b785cfc3e607040089040707000000040707cd04010000019db0b1c3439bf0a70220e0b4c9aeafca07040089000007c7020000040707c60407b90203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a700
      (by decide) ⟨426, rfl⟩ (by decide +kernel)
  have blk74 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],739,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk73 (.nil))
      400 412 0x4070acb0401000073bf82eb0182a9cdaf0214969ccfd5bbd0070400890407070042b0dfdb3182acdf0214ce86ee9acdf2070400890000000004070aa50401000032a3b6d32de68af70214f8a8d99fb1a8070400890000000004070a930401000001a7b6d4ab21be90ef021594d791e7ca90070400890000000004070a87040100002087c4bb2a93dabf0215cdedac9dcbb6070400890407070009e7020000040709e6040693020300000000040709c3040100006cd89ae301a4dab8c702179ad4faa5d4ce07040089040707000189b7948b3f9d9dcf0217f4d6ea9c8bc207040089000009930200000407099204020000018a86fa931bce98b7021883e7eea0919e070400890407070008fb020000040708fa0402000008f7020000040708f60406bb0203000008ef020000040708ee0402000008eb020000040708ea0406c7020300000195b4ffab41cfffef0219dbcbf081fac6070400890407070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨369, rfl⟩ (by decide +kernel)
  have blk75 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk74 (.nil))
      400 415 0x1ababd683018dbfaae7020ff087cb9489f8070400890407070008feb99325c58bb7020ffcb2ad8cfdd5070400890000000004070dc10406ed020100040706e00405a10204000001aff6e4fb46f6e0ff0210c797a1849fc00704008900000cf502000004070cf40406bb020100040706ba0405a5020500000cdd02000004070cdc0406b5020100040706ae0405ab020500000190eaec9364b9e2b7021186c485cdecfa07040089040707000186d1f5c3018693e4a70211b9f1879ae2b807040089040700800000000004070c91040693020100040706880405bd0204000017c1a1a304d9ed870211faf4e6d1bad807040089040707004ff9e5f333dde1970212afcde48f9f9a070400890000000004070bbd0405e3020100040705de0405cf0204000004ccd29b48b3dd9f0212f2a8beb382a00704008900000b9502000004070b940405d70203000075c7dc8b01a6bdc5cf0213a8adb7e1d5e607040089040707000ae102000004070ae00405e302030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨329, rfl⟩ (by decide +kernel)
  have blk76 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],601,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk75 (.nil))
      400 406 0x35a7c3eb0ad4daaf020d9acdabd5d68607040089040707000196c480fb41ecccff020dbcbcb0b983c00704008904070700108cb0b326fb89d7020dded6b498ccda0704008900000000040710fd0408bf020100040708be0404e9020400004efced8b7b82e2cf020df5d4fd9da9b007040089000010cd020000040710cc0408a7020100040708a6040400006dacc59315efa7b7020e819bb6f4b1d5070400890407070035a087cb0ad39b8f020ec7a6b9a0cef00704008900000fb702000004070fb60407df020100040707db040581020500001293babb27afd8bf020f82ddd4c183920704008900000edb02000004070eda0407b3024d520231029664600108050100040707ad040500007a858ca318b49c87020f8eddb7bddb8e07040089040707000ea902000004070ea80407970201000407079404058d020500000180e59ac30184fe85a7020fcba3f9fc96ca0704008900000dfb02000004070dfa04078b020100040706fd04059302050000000000000000000000000000000000000000000000000000000000000000000000000000039300
      (by decide) ⟨300, rfl⟩ (by decide +kernel)
  have blk77 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],541,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk76 (.nil))
      400 407 0x193d496e341a384c7020adab3c3a486aa07040089000000000407208b044b01cf0414291e6c715c050a050100040710850404a302040000018aa4a5e30186f187c7020af8f4d2ad9e980704008900001dd102000004071dd0040eed02010004070ee80404ad020500000bd3f98302aab1e7020bacc0dafba08a07040089040707007bcfd7c3609adea7020bcbf4bccfd7a5070400890407008000000000040718e1040cbd02010004070cb00404b9020400000ecfbdab4ab4a5ef020bebd39da0aaa2070400890407070028c8b1f34fccbd97020bf6a784ac939a070400890407070031d595bb0198f3b7bf020c96bf8ea2b5ed070400890407008000000000040715e5040af702010004070af20404cb02040000528489d3019fb081f7020cccf1b8fbc9de07040089040707006ee0f8db5dd1b1df020cedfc95bd8be0070400890407070073f6b68b1797d7cf020d8fb1f0fae9c20704008900000000040712c10409a3020100040709a004030000000000000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨270, rfl⟩ (by decide +kernel)
  have blk78 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,2,true⟩],1709,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0x2b9bce879919fcc993850201f7f7aeedfd860704008901c9fdb28d28b2d6e90201f9d5f8a8b8d4070400891ea8cbb2df28dccefa930201f9fb84c7c2cc07040089029be482a11ab890daed0201fbb4c1e2f4a2070400891de6fe93f905faffd0e50201fcc8f2df9c81070400890685c4b5e712c4fab5fb0201fdb897bcb9e80704008926bcc8e4ed198394f2c90201fea7bc99d7cf0704008903facac2bb1ae4d8b4bf0201ff96e0f6f5b6070400891de4ccb5b51ff9f2b1f1020281e4cf8eceec0704008920e5f0fd830f9cd9e1e7020282d3f3ebecd30704008928cd88909f2ae3f4d9d30202839e8caa80c2070400891eb7c2a78928dfcd91b5020283c398c98aba0704008908d9d7e6fd0ab3eeaa99020285a1e283c688070400892ad983fba722c4b0d9bb020286db9f9ef7df0704008925cbc393fb18ecc6fbff020288b9e8d9b3ad0704008920968fcb9320b6ffe9b7020289ce99d5db8c0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨854, rfl⟩ (by decide +kernel)
  have blk79 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,2,true⟩],1597,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk78 (.nil))
      400 409 0x1af78ea2c905b1b686f50201e7da81a1d0d60704008912a7f68aa50ca9f4b1a10201e8a499dfe4c50704008962fd83f311be85df970201e993bebd82ac0704008920f690a2bd06cae9d3d90201e9b8cadc8ca4070400891e8cff84f928d78cbde50201ea82e39aa093070400891396f096e726bfbcdafb0201eaf287f7bdfa0704008912ee9bc7d1158d8becdd0201eb979496c7f2070400891993f8d8bf27d8beb4f30201ec86b8f3e5d9070400890fb5f7d481038ae4ddcd0201edbff68f97b00704008915c88484cd26fcc0d7a90201f0b2f0c5fadd0704008930face9b08def5a59f0201f1a295a398c4070400891ff0e7f1f720afc4d7cb0201f1ecade1acb40704008922f7a9d4e120fdd1ebad0201f291ba80b6ab070400891a8c8ba0e90df1929c950201f5ceccf5adc8070400890aaabac6c524dcfee4c10201f698e5b3c1b707040089169d9b9ed7278dc5a9ab0201f6bdf1d2cbaf070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨798, rfl⟩ (by decide +kernel)
  have blk80 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk79 (.nil))
      400 407 0x1d9e81b18f28c0f3ad830201d797c7b69aae070400891c9ccda78b16fce2cccf0201d7e1dff4ae9d070400892293a0a8d50fbfb084910201d886ec93b8950704008913bef3dcd1159d9dbddd0201d8d184d1cc840704008907d6f3a9bf1bc3fa95f30201d9c0a9aee9ec0704008927a2faf7d321ece28bf70201db9ef2e9a5ba070400891c8cb2c0c705cfa3d9db0201dcfdbca3e1880704008910d4aaf29f25fefbd3d30201de91eda088e70704008913e8a0e2b326cfe083d70201dff0b6dac4b5070400890d98d797b925a69e8ea50201e0dfdbb7e29c070400890d8d98a6950ba4c883d10201e1a9f3f5f68c0704008907c9fcc5e301c1ffa7c70201e29998d393f30704008911b7fe91fb0c93c2e5ff0201e3adc9cfbbd20704008900840000040711c1040100000384dce7af1acd8fa2a30201e58c9389f7a0070400891bf497d7ab0e9fc7f3ef0201e5d6abc88b90070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
  have blk81 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,2,true⟩],1367,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk80 (.nil))
      400 412 0x1199c59da303b8a7b9870201c6b081abda8e070400890adbfef9a90ae7c2fad50201c79fa688f7f6070400890a87dfc68113abe69fcd0201c8b3d7859fd40704008916d8abe88304c4ef94e70201cb81c59cf98a070400891ceec289e50eb883cae10201ccbb82b8aae00704008928aabb99cb10ddcf818f0201cebed891f0a6070400890cd3a7f2a71cc39ea4bb0201cf88f0d08496070400896fa78f9108ebb1b29d0201cfadfcef8e8e070400891ab58c85ad1fa3cbf5890201cff895ada1fd0704008918f1ef86fb27d1d68aff0201d0e7ba8abfe40704008927c5c0fe9310c9b6c8b70201d1fbeb86e7c30704008912c499ecaf1584d8a7a30201d2c683c4fbb20704008911d9f1bd991dc4c6cd850201d2eb8fe485aa070400890bbde28b8724fab9f29b0201d3dab4c1a3910704008916e0fdfddb04c6ccb2df0201d5b8fdfbdee0070400892a83d5ffbd118987c8d90201d6f2bb9790b60704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨683, rfl⟩ (by decide +kernel)
  have blk82 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,2,true⟩],1237,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk81 (.nil))
      400 411 0xce7b2bed10b9d80bbdd0201b3c4e5c7d4a9070400890dd3fbc4850bb2dbf0810201b5a3af828ff70704008910839cf3ef1d99cfa4e30201b6dcec9dc1ce0704008917aeddfb891680b2ddb50201b9aadab59b83070400891e8d9ec59b0ed7e2f09f0201b9cfe6d4a4fb07040089119b8594f70c8ddde6cb0201ba99ff92b8ea070400890fbdfcdefd1d8be2ba990201bb89a3efd6d20704008925ce80a4cf18ed86b2c30201bbaeb08ee0c90704008904bfee9c9523c7d5f5d10201bc9dd4ebfeb0070400891ffadcd09120b1c2b79d0201bce7edaa92a00704008904fd86b3e309d4c4b9c70201bd8cf9c99c98070400892b93879cff22cffe93b30201bdd79287b08707040089159adb97931e9ea8c5b70201bfb5dbc1ebd50704008918ade889dd04efc881f90201bfdae7e0f5cd070400891ba098adab288e91c5ef0201c0ca8cbe93b40704008903f7faf5d523b9a5a1910201c5c0dccebca7070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨618, rfl⟩ (by decide +kernel)
  have blk83 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,2,true⟩],1117,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk82 (.nil))
      400 415 0x219d9abfa920d28280d50201a29386ff809a070400890ec491b597149ea3b5eb0201a382abdc9e81070400891cc4f9959d0eafdbb3b90201a3f1d0b9bbe8070400891b95909e9b0e8cc6b59f0201a789d78fa98d0704008920f8cdabe517f5c980e10201a7aee3aeb385070400891fbbe1a1cf0efad6cfc30201a8e8a0c9e4dc070400891f9bc0f8a728f3cceebb0201a9fcd1c68cba070400891ca7caf4e90ea9ebe0950201abb68ee1be910704008919d2f3ced70590caa9ab0201aca5b3bedbf8070400890bd2d6d6dd24fed19af90201ad94d89bf9df070400891bcaf5dff51fc1c7bab10201aea98998a1be0704008917ba9dd9c91682d989f50201b087d2d2dd8c0704008907d6e8bda50a99d888a10201b0d1eb90f0fc070400892ae8d992f322c7c1de970201b1c18fee8ee3070400890dacdcf3f90baaeface50201b2b0b4cbacca070400891780e8d58b27a1bb9acf0201b2d5c0eab6c207040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨558, rfl⟩ (by decide +kernel)
  have blk84 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,2,true⟩],1019,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk83 (.nil))
      400 409 0xbecd2ce9f0b84ba8bd3020193f9af8c99b0070400891adc93c1891fabb3e7b50201949ebbaba3a80704008923efecc6b329eaef97d7020195d7f8c6d4fe0704008924ccfad8fd07a8fef899020195fd84e5def6070400890ada83b8cb24e6c0c88f020196eca9c2fcdd0704008922f6e1d4ad20fdc3b889020198a5e6deaeb40704008923a8a682ff0fdd97c9b3020198caf2fdb8ac070400892885e8a6c119abb4e68d02019a84b098ea820704008902a2bea993238eccabb702019aa9bcb7f3fa0704008924f9c0dc992a86b39c8502019b98e19591e10704008919f2c390db27ebb3d9df02019de6cfaceb96070400890b8dd1d8b71c9bd9ec8b02019eb0e7eaff860704008921dc93fba129b3ddbbed02019ed5f48a88fe0704008924b8b2e6bd07a4f0c7d902019fa08cc89ced070400892b89edb68b19f982cfcf0201a08fb1a5bad4070400891ad5e597d105aae184dd0201a0fed682d8bb07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨509, rfl⟩ (by decide +kernel)
  have blk85 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,false⟩],479,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk77 (.cons blk84 (.nil)))
      400 674 0x4070407000004070000000012f5d990c51de3dbaac1020186f48895daa5070400890ed898dcdd02f884f8f902018888b9928284070400890da5a5d59925a8e18185020188d2d1d095f3070400891791a1fb870da5b0ae9b020189c1f6adb3da0704008909e789dc8d24cfc1e8e902018ab19b8ad1c2070400890695caf0f3019df5b09702018cb4f0e49788070400891bfb918d8f0ea0f9e58302018cff89a2aaf70704008906f9acf0d51bb19fa49102018deeadffc8de0704008916ee93fca31ec8cdc08702018eddd2dce6c50704008918a5cafcbb169895aabf02018ff283d98ea40704008918fcc7958127d3e7dacd020190e1a8b6ac8b0704008911b5d893b51dbda7f7f1020192bff1f0e7da070400890a8a9d85b124d6c5d7bd0201938a8aaefbc90704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040700800000000004070d80ab0406c0a3020100040706c0950403e702040000040700000000040701c8df0464b5020100040764af0403eb02040000040700800000018cbf0200000407018cbe0446a70201000407469f0403f3020500000407000058cb020000040758ca042cb3023601bc0285685c090605010004072ca50403f7020600004383a1cb3192ed8f0209a0fdbdd990a607040089040707000407008000003da502000004073da4041ed302010004071ed204048902050000648ef1cb1482fd8f0209f790fbb19bdd0704008900002da102000004072da00416d1020100040716d004040000239ac2d34ec3a6f7020a80f28ff1e5a80704008900002bb502000004072bb40415e5020100040715da04049d020500000000000000000000000000000000000000000000000000000000000000000000059f00
      (by decide) ⟨239, rfl⟩ (by decide +kernel)
  have blk86 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 567 0x3f86a9ff21f1cfb3020599c5d7f099e3ce08b6acedfd8af5070400890799fd90b7b71dc181e7ff8b02098efcf6c2f3cf0ee2e5faaee107040089000011e2dffba128bacedded0210b293ca8fc7070400891391d79bb528ddccfdf1021199dc87ccec070400890a9fbfa8c70286a6a1db0212b588e3e8e4070400893a9ced948f3cece59c8302148499dee3ae0704008936d9e5cd830af8adf5e70214ebe29ca0d3070400893db3beb8f93dbe8f89e502159fc6baffa60704008935adf3b7cd16fcc4c4a90216878ef8bccb0704008930ff9c808b22b3ada5cf0216baf3979b9d0704008900000000000000000000000000000000000000000000000000000000000034e38c891feac9b50206f4a8cebdcc86b50ad3e28d8a95cc070400890407000033f8bbdad317d7f58ef70212c9e1e1d6ba0704008925fdb6f8912fbef9db9d0213f1c3efe7b20704008921bcfffd8921a5b8dfb50215d19c82d3a80704008912fdf6f2b538feefd6f10216c1888c89a30704008939acd692af33aee6ada30216f8fe90e4a007040089000000000000000000000000000000000000000006d6b1fec19683f708f9d393a58eabcb0205c897ff90b6d0b0a50880a2c0f3d5e0ea07040089040704070600040706000a9fc9af2ccdb6a3020bc1b0fab3c4bbe50f98a0f7a5d3d7070400890dc5b9cdb8d70d8eb0c5d8ab0210c78284df819815ec9d8a9bd40704008900002494ad819f079dd5e6d30218a6f593e39e07040089000000000000000000000000000000000000000004b400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk87 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk86 (.nil))
      400 593 0x28a2a4e51daab4e10203cfcfc9f6bd96be06c3e9cdb1c4e0070400890407000034a18fcd8b2caebed6cf020dcbe7d8f5b00704008914d0f0f8a531abddbba1020dfbba91d7d70704008917ade1a8e331f1c0dec7020f8ab1bbfece0704008930e4fef79f36fcc6d4d3020fe9d6adc39e070400890690a0f6d50cc3deda910210f8cdd7ea95070400891e8c81f7ad11a9a5a7890212b797baf3b40704008934b3ebe2890abdc8e0b5021396bcacb8830704008921e9ffedeb33fdc6ecaf0213c68ee59aab0704008923dde6a9e72987b6b5fb0214a5b3d6defa0704008905c2dd95a117db8fd5ed0214d5868fc1a20704008930abc8f3dd36f188d3f90215b4ab8185f207040089000000000000000000000000000000000000000000000000000000000000000000000000000000003caa95b136cfc5bd0204b6a2eab5c5a9bf07e0f597c3ca920704008916e3f7f8929718bd83dbe3eb0207fcf0c59fe6a70dfe84baa69407040089000032bbfa9ed92dfffed4c5020ee382cf94fc07040089079fa6d0cf31a9bad6c3020ffa9dc5b4c90704008911daf9c3fb1bbdb1e3ff0210df84e9c9d2070400891ba399c6c905ba9edaf50211f69fdfe99f07040089279bc6f08113e7f4c1cd0213bfeea893b007040089028ea284cd18ae86d7a90214a4d5cca8b80704008927eaffcff737ebe689cb0214d7899eb2fd0704008910c4b5cae3279ba490c70215bbf0c2c8850704008922f2f8cec52af1b1c4c10215eea494d2ca07040089000000000000000000000000000000000000000000000000000000000000000000000000000004ce00
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk88 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk87 (.nil))
      400 781 0x2b9c80c31df5faa702028ebca1c191f1bb03a18ea4a0ccee070400890407000000000bcb96e5c9269cd195f5020ccef3dbace80704008913f18ccaa30cfa82bc87020dc0eebbedb30704008915bde3f88b0da2faabcf020ed8e7bcc3c2070400892097e4fecf0fb4fac6c3020fa4e3fceec90704008926fbffc99d22dcccc9b9020fcae29d848d07040089059ba3d2c11bfcba988d021096deddaf94070400892396cd8df718fec2c3cb0210bcdcfdc4d80704008908c1b4fedb25cdf0e7df021188d9bdefe0070400890407039dbbb4b924c6d8bfa50213dec9dfb1c10704008904b38bfa9370cf98b70214d0c4bff28c0704008917b1c281e128cad9e8ad0214f6c2e087d0070400891b8281aff30116b4ba80f3a80705008906d5a6e78d0aa7d4c1e90216dab8a188e60704008905c6f59ce7138897acfb0217ccb381c9b107040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017cae98d44c6b6e90202bdf4fb96d2adf904bd91faf4c58b070400890eb7deeddeff0c8ae7ac9fb30205b1da96fe8c8309dbb4cdbf9907040089000000000cb3edc89302bdc98eb7020c829990cb9e070400892bbedcfa9d26cfac84b9020caca996dd8d070400891aa6a6b8ab2d93f6b4ef020daad9a992d907040089198488ea8718fa92dd9b020dfef9b5b6b60704008929a398f5cd129da788a9020efda9c7ec82070400891b89c192e505b58d83e10210a5e9e0b3bc070400890c96cffae120addcd1ad0210fa89ecd799070400892fe2b8d6f327bcf1ca970211a499f2e9880704008919bcf8ee8f2cfeeda6830211f8b9ff8ce50704008926a3b6e2b911d0c6d1a50212a2ca859ed30704008927fa91b5d10112f6ea91c2b607050089040723a3968d97078784b5eb0215f1fac8e394070400890688a7d3dd1f91a1aff90216f0aadb98df07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040700000000000000000000068a00
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk89 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩,⟨47,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 422 0xdbeedc2cf1ad1afb0c3020df1aac79f920704008927eac7e59b0ff985e49f020eb583bbd1c4070400890ef8f39ccd12f99fbfa9020ed6eff5eadd0704008926e3b59fd91fd8d7a9c5020f9ac8ea9d8f07040089040723caa5e3c31789c39aa70211cb98f5ffee070400891c99aba8c10dcf99d88d0212b0dea4cbb90704008911bae8b8fb13b9d0c4ff0212d2cadee4d20704008927ecec98e507fc95d1e10213fbe981e2ce0704008906848bff9f0997e09cd302149dd5bbfbe70704008912a0b1c29d0bd0ce90b90215839aeac7b20704008922fae1aba316f9cf8f870215e8e09992fc070400891c938e868f1dc8cfbe830216acb98dc5ae0704008912d1fc8c8d0bdac3b8e9021791febc90f8070400890ab881c1931a8399e3b70217f7c3eadcc30704008906adb3dcc501a2d792c1021899b0a4f5dc0704008925ada4e4f707bca0facb0219c2cec7f3d8070400890fa1c0b0890386d9d6b50219e4bb828cf10704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk90 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,3,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 420 0x1ac86f68d06cb89fae9021eb4f1bd90f2845ac490a78bc207040089040706000f8ac3fb970cbf8dd3eb026cbcd195d3e102a7b5bcb081070400890b89d8f4bd0eecefddd9025da2fca0c4c393769ac9e9eeed0704008901eca1d0f2b302dec0abe3d70201fde5c6cbfbbd02c1d1e7b3ec07040089000000000780e6f38504c7d8ef810260feabf4988cf60195c981b3979c07040089069de3d0b98906c9ef94cbb50201ea88cdf3f2b502e8fca7f9cc07040089000000000ceeedc8c70c86afc9db0201bee2bfe69ccc0390a6e8bfad07040089040704bf95a5df0ab084a9930201fb90fbd9b7ac03c4dfbec782070400890e83d0a0bb098fe5b6bf02029194cf9bddbc03defbe9caed07040089068991e6f50dece1c1b10202afda95b8f6c003ec89ff8ce30704008906fffee5b70102d8cb85a2c7ad0493b4bfd2c9070500890880c1c58f04e19e9983020383dd9a968c9604add0ead6ae0704008907bbb8e7a507e7e0dea10203c4b1bbe0adca04d4fbab9c8e070400890000000000000000000000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk91 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,2,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk88 (.cons blk89 (.cons blk90 (.nil))))
      400 439 0x55dcd8f9f5bd8d2aa2d9acd4d5e90204e9fd8ab2e3f3adfe0f89a5dbe39be4fa3492a8c4b4d29d0704008906bbdf879089f703f88bdcbdb9cb0220c39bbf93eac5ac65c5ad9fda81d002dfa3e8d1fffd0704008900000407000001d5d7a3d8cf01dee5b7afc3020bc493c2ba97eb2480bcf886e17cc6eb83c90704008900000d9ec0a5c5015283c1d587bd02808afbeaa70705008900000000000000001a93cbd7059dc2ab020daebda08cf0f8d029dc83f3e9e3d4070400890407040706000407060017a0e28719f6f49b0215828ca7caafb9b03ec7dd99c5c8da0704008909c284a2fbf7049283a0c2cb0201cceabc9cfbe004e1ddd6ffea0704008904070600040706004effae970fe6a2eb021bdd8dc7bbbee9aa4bc1d39cbffcdd070400890795c395839f08e7c58c89d30201f5d7ed85cac4059d8d9bad8c0704008904070600040706006584c8a969a8ddd50201eb9e9de3cc88bc02a4aac5a8c0d10704008904c9d5a983870cd1f0e3f69b020580d0e390a3f4069c8ff080a4070400890000000012f2ac89950be1809ed1020dcfbe8d85fa07040089000000000000000000000000000000000000000000000000000003b400
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk92 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 408 0x6e3daf6a502eab285a10228ffba86bfc3ba568386b3b3b30704008901aba3aae7870384acb2ee9b0258f1e2afdeb101bac2d4dbda07040089000001eab887f501ebdea2b1023089f394a79ac45becda8c86870704008902eac583aae101a3fdd1adad0264ea93fb969d01c0d0c4da8707040089000002a684a1f504f1ad9cb1023da3b6fa82f7aa6ebca295d6ac070400897cb3a0d09f18f0d3a9d3027581e1bb9eb601d2fa94d58c07040089000006a8fd88ad02ded2bc890246d0a5e8dacdee7bebbd86c08f0704008901f9c6e384fb03dae98480ff027fa3bfc2d7a101df95f4d1e407040089000001a6808f8d039af2f7e90250de82edc491980182e7dddeeb8b0704008901a188a292b502e7dfda8ef102018dc18b8dbfdb01e5a3e4d09007040089000001a2f6aebd04d790ebd902639085a791a98e0198ef8ce7c4a40704008903d986e8b3f70101a0c7998ce4da01f7cdb4cb9b07050089000003b6dd82950294cc87d1027596f8d680efb201a8c3c1d7ded5070400890407060000000000000000000000000000000000000000000000039500
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk93 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],1103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 405 0x5eefd297cd01cfe9b19ea90206e7f8f38dc6cb0704008901b389ed84b75383c4b48b0206ecd6f5caf8980704008952bddf8a9f10bfc69bd30206f2fef8f28fd50704008901ac9c93e5a10180ef94aded0206f7dcfbafc1a20704008901ddf3dde3cb5bcbf4c78f0206fcbafdecf2f00704008957b6f7f4bd01ceaaebfdd902078de986f8d3b6070400890195dcb7d5c301abcab0c4a702078fb387e2b9a50704008909b2dbb4a9018fc284bdd5020797a58bf3b6d107040089018fff98b7914c81b3be9d02079dcd8f9ace8e070400896199e194df01d0a58184930207a5bf93abcbb90704008910e1daefe10190fed196ad0207aa9d95e8fd870704008901a2dad7ba8b4fe0c08bcf0207aefb98a6aed40704008901b6bae5f2b30182f5a4e3d70207b5a39bcdc6910704008901b193afc1ff23b789c0b30207bedfa0c8a9ac0704008964f5f094831497c9d0e70207c1f3a29bf58a070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨551, rfl⟩ (by decide +kernel)
  have blk94 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],1009,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk93 (.nil))
      400 424 0x193d8ef86f34ce091ce9702069de2cca192e30704008901c6ec8680d701e4cf88b3ab0206a0f6cdf4dec10704008901bfd39c84d90184e0c99ac50206a5d4d0b2908f0704008901a7d8c5c2bf21c4f4a6f30206a79ed19bf5fe070400890185a9b4a5e501a8a6c9bae10206af90d5acf3aa0704008901e5facd89eb01bbd0b4e8af0206b0dad696d9990704008901bfcca8c98d01b3faadc1e90206b5b8d8d48ae60704008901d799b6d5bb5aa09ff7bf0206bdaadce58892070400897edf95ddf948c7e692e50206bef4ddceee81070400894ce9b994c70faed89ddb0206c6e6e1dfebad0704008936f5a5a1853a9982ed810206c8b0e2c9d19c0704008931dfffc8af09f9ccdba30206cd8ee58782e9070400890194e9afb5fd1de1eff1990206dba8ecbf97d2070400896b95b0b88115b7bcf1cd0206debcee92e3b00704008923bdeacde765c2d8f5fb0206e086eefcc99f0704008901d2f99bc0ab2a989f8cef0206e39af0d094fd0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a500
      (by decide) ⟨504, rfl⟩ (by decide +kernel)
  have blk95 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],887,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk94 (.nil))
      400 405 0x79d9df999501d5989a9ed10205bdc099ebcce707040089019da3b3eaa901ad8be2fbd50205cda4a28dc7bf070400894bbdc0ec8d01cbf8fac8e90205d0b8a3e1939d0704008962fc83ecb513e5cdc8f10205d6e0a788aada0704008901c5e284a2e301b598a6a0c70205ded2ab99a885070400893de684e08b0cae80f9cf0205e4faaec0bfc20704008925b9e993af36d9f6eaa30205e88eb0948ba00704008912a2c3a2b132eeefa0bd0205ececb2d1bcee0704008901d1f09fe3db599881e0df0205f1cab58eeebb0704008901e7fde09fa52eb2e086a10205fcd0baf3b7c5070400894e8e86bce901ccbca28c950205ffe4bcc783a30704008934c09d87d301c7acd9e7f7020684c2bf84b4f10704008945db8e82f50df8cfcdb1020689a0c1c1e6be0704008901d2b3e4b09d0188c0d7d6b902068fc8c4e8fdfb070400892ccac2f2873890bbfd9b020694a6c7a6afc807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨443, rfl⟩ (by decide +kernel)
  have blk96 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],787,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk95 (.nil))
      400 416 0x59bcc49891418dd5eb9d0204eecbf0c1e7b2070400892ab8be95df37d9d4d1930204f6bdf4d2e4de0704008901a7eef6f38b21c9b1b0cf0204fff9f9cdc7f907040089779199a6c9478580baf5020581c3fab7ade807040089028cb0c997018e8795c1eb020589b5fec8ab94070400896f8b91e2d545b6fefa9102058affffb291830704008970c68fbd9901a492dbd98502058e948185dce1070400890198db8782ff4de0c9cdb302058fde81efc2d0070400897eb4ecd2a501d690e9dda1020597d08680bffc070400897ff7e3bab748e6a8f28b0205a2d68be589860704008901a88dbda1fb21cfbfb9ff0205a5ea8db8d4e407040089759389b6b946d296f1a50205a7b48ea2bad30704008901baade2b39d01b2f49fbdb90205aac88ff686b2070400893ee5e198ef3be2dbd1e30205b5ce95dacfbc07040089048cbda9f368f2d5970205b8e297ae9b9a070400890bebd487f160e5bae7fd0205baac9898818907040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
      (by decide) ⟨393, rfl⟩ (by decide +kernel)
  have blk97 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],677,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk96 (.nil))
      400 406 0x1c7c6c185c701e4e1949adb020497e5c38784d107040089548b9b81c901cdd5a699f502049cc3c5c4b69f070400892df0a4b8b138b1cfbebd0204a2ebc8ebcddb0704008901808888edff19ceb4fcb30204aaddccfccb870704008966fda1fee701d1b8f4b2fb0204b185d0a3e2c4070400896d8cc180cd749f9db3a90204b8f7d4b4dfef0704008901bf82e6a8f555b5a9bbb10204bf9fd7dbf7ac070400894d88918b9f6deb93e8d30204c3fdda99a8f90704008969c0e6e6a1158cfafaed0204c8dbdcd6dac7070400893eaed6e0c5019a8e83c6c10204cbefdeaaa6a5070400892fc78ddfed01c6ae89f9c90204d297e1d1bde207040089018cb5c1b6d71c8ad9f1ab0204d6f5e48eefaf0704008901d99db2909b2bb98a839f0204da89e5e2bb8d0704008901a8d39ec301bd8eb1b9a70204e0b1e989d2ca0704008901e09ee2c1a7018ba2f0f3bb0204e3c5eadd9ea807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
      (by decide) ⟨338, rfl⟩ (by decide +kernel)
  have blk98 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk92 (.cons blk97 (.nil)))
      400 564 0x1feabcadd01efdbe2f90275b1a8b2a0b7f318c1b694f7bb0704008965b28fe38701d190a3fa9b0203e5a5a8cdc8ed0704008901d2c4ffafcb2a8de6a38f0203e8b9aaa194cb0704008916ff8ccf8904cccfa9b50203ea83ab8afaba07040089019580bbbf957c9ce98cd10203f3bfb085ddd50704008901b6849ce1c353cf9ae0a70203fbb1b496db81070400890198bbb1cec11ebf89f68d0203fcfbb580c0f00704008917e99ebee504e1ecbfe10204808fb6d48cce0704008959e186f48f01cee6bbe483020484edb991be9c070400893e89cfe391019a86cefa9d020489cbbbceefe90704008901ab95c5a2f751b989a0cb02048b95bcb8d5d8070400897edd81a8e301a6fdd8eec7020494d1c1b3b8f30704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000392da80e506c3f7e9e1020b88a0bb84af8422c5bce0f1bc070400890407060004cd9499cd02b2d78ca9020e95fa8dfcad9f2a97d6d3a1dd070400890407060004e092ac8502b6bd90810210ffdf91e5d08b2ea5b6ecaff7070400890407060003b689effd57cee3990223dbd1a49ed6f2378a9ddeb8bf07040089028fc1a5aaf336a6d4a2970261979f9df9990195efb4e5d1070400890000000003c185fec50296d4a0c10226d498fee9fcfa45d8d8a993dc07040089019cb6c0a2c9028ea682aef5025da5f1d1d4bc01a89984e0d607040089000000000000000000000000000000000000000000000000000004b100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk99 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,2,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 416 0x379efecaf77bbcbddccb0206cc8bb58ee4bc13d0d1cddec60704008927cce8c7ad2483aae8890207c5babde4c89814c5aa9599fd070400890ca7d598a156e3ecabed0209a1abe5fb809216aedba490eb0704008932d898b6b342ace3f1d7020bc8f2c4bcfcec198ce4fac391070400897beea7b3e750fe80bdfb0207a991c1e2ca91a00ceb99b9baf0b10704008936f2e4b9eebd0afdadd8afd9020feff98c9381831beaeed0f5b60704008900000000079793e3bb39d2fcc7bf020f8682a1e1cdf61cdfc798b0ed070400891dce899ec55a9edd93c10211bb97edb984b11fbdd0eee393070400893fc8eccbf961848acfe50212ffa090d8afdb21a781fdda81070400895380b5de9701818395c6eb02158f8cf0d8a39c229bdac595b80704008905c5dd85c155b6d4a88d0217fafbfdefc7c424f9e49bc7de0704008908d4fbcad501dde5c291021afaf9eac5c98426e395aabecc070400891b83c496a73dcf869ebb021fbab8bfd5ccda29c19f80f0f10704008900000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk100 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk68 (.cons blk70 (.cons blk71 (.cons blk72 (.cons blk85 (.cons blk91 (.cons blk98 (.cons blk99 (.nil)))))))))
      400 637 0x4c01008505cfe3d892cd32c0ddb7b4a9022fdaebd3bc998c9d01a586af9da6ddd505a9bfbae09bdd0704008900000003d5e0f2daf886e20cd98dbda2b0c634b68eaec3c807040089000032d38fc4d52fc3fab191022491a6ac899a857d8184d3a39d048494e5e4950704008900000002e3e5b2a887ea09ceeccd98ae27da9ba1e00704008900002cf6a4cd1befa9a90202a1c9a8c691b7a5d00788848e99b3a6a818b7bb98f3c6940704008901cea19ffbdfb702978bc0868e8b020f9ee6fed4b6a4a32fcaa8c6defdd901a4cd9a90b3e107040089000013e0cfc9cd9514d289f1e2d10266d688afc3da8c02c0c4f1c6aadb08d4f1e2e1fa0704008900000185b0b6d5a31ad6be91870205da89b48f9df411e7a0bee7d807040089000000000000000000000000000000028dbab3dab207a49693d61e88fcb80704008900000000000026a9efa3a9da9efd1dce8d99fa9dae990207bde386a9dbf6d1a317ae8fe1e692c0ad070400890407040706000407040706000407060042d49898b4bcf1b50daab884f0f2c9f1020eb9c99282c7c29de72b81d9dcabab9bb50704008902f6e88eb5a18503d5effd92c58102018ceaffa3aacbf703a39de089f5e5070400890407060019c6ca8f891492cdfdb5021bd7f1dfb896070400892acdfdb6a544d4e2c1a1021cd7c9cca18e07040089000000000000000000000407060004070600040701c69fbade99b527d38bdfd1f10201b9e7a3f2ffef9603fa83beaea5da070400890407060024fcb7e8ed28b79e86c9021b8cd5eeb9f40704008937f9e7f9c94da1ede1f5021c98e586a1d6070400890000000000000000040706000407060000000000000000000000000000000000000000000000000004fa00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk101 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x3fcb098ad0586df988902488d9cf4c9c9be6f9982f996b4070400894fc6fde3e302e4ca88adc70274e4f1e3c2ee01b48ddad2bc07040089000003af8ae58503ef82a98102559ea3a5b1e39d7acb97b79af7070400890407060001cdd1efdd2990aff9026ad1c3c8c49bd2018cdbdfe184960704008903ceae86f7d502fbf4c39b91020199a9e7c6fe8701caa9fce2f0070400890000048ba7becd01f0f6f1a9020183d299c3a7a3fa01a6eadad2e1ef070400890407060004bee4acd572fabc91020191b6dbaee3e4e101b4dcecc985f00704008901c0dbdfa78901ffdc84c1b50201b8a2a2e188d201e4ff8c909607040089000003ecc8c6dd0583cabaf902019d878eb3eaf18a01bbf0cad3c59607040089040706003dc289f503a58db0b10201acc3f2e394f38801cacdb1879eac07040089048d958bdce704b4f7ccf8fb0201ceadbcaeceb301f2a9d3e6e8070400890000018e8ba28503b59c82810201b9c5e8d3e1d8cc01d296b9b0b89c07040089040706000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
  have blk102 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk101 (.nil))
      400 403 0x4ddd6d9ed0491f7f3c90245e59af8b5ecc82887cacaee860704008901d989c0878301f7e8b0e7e70201bdf38ca0dcdf6d808784ae070400890000000002d2e3b7b501cc82eff1023b80d6fab3e09032d89acbf8ec0704008901f6ddf0d8f901a4a99cb1e502018eb3cdd082de7aaacedb81070400890000000002edc8af9503e1f584d1023e8aa0bfeaa6863ec8e9a993b00704008963a6ffc6d70293aea6c1ab020186cdc19baaf60187d596b1d4070400890000000004070396eff4e551affde1023cf29edefaf19c50ad97b4ddbc07040089559cc3d0ef01ea9c98c9e30274a3f1879da50199b8cba597070400890000000001b693dc9d03bd9ddab9023ed0fc85b2a1975a8a82f7f7d607040089018aa6a4dc8b0281ce9385cf0270efb49f889c01a2aaa5def90704008900000000040709adf1fcbefd01efc9ffa699024294a4cdf7ae935f938de8f288070400890000000002e5bedbbda50382cee6cca1026c92a5a6aba801a6e392fbea07040089000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk103 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 415 0x54e3b0bead6289e9fe890209d2f79686dc92149faaaa89eb07040089040741c9ada5b521b2c7c3f1020cd9dee3c4b78e16f2f4e48f90070400895ab8d5d4a93ad38e89d5020de8afaad396e2189cda8191e30704008907b388dce701bdb4f8fb020fae8ea594aab618f1cccfd38d0704008926f6c7a1f107e4c1b9fd0211b6e7d2b080d91af0a4bb9789070400892cb0dab4c545dbe78cc10213ce90dea9f7941c9a89d899dc0704008902d3a6aaf7298bd1b4cb0216f0e1f4aa86d41e98e1c3ddd8070400892eaba3e9bf468df5e3f30219f5beda9f94ba20ecabfde2fe0704008904ac80d6f315938bb497021bbfe7ecc7eb9e2296919ae5d1070400895fe8c19cc927b8e58ef5021d8fbc9983cfd622eb83e9a6fa0704008910b5e2b3dd54b3f3fbf9021ee5ddbab1bea42494e986a9cd070400896186f8b8fb64c491fcff0220c1a9f5f2bac624e9dbd4eaf6070400893bc2b697cf48dfacd3c30225edadb0fbe4db2693c0f1edc90704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk104 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,3,true⟩,⟨13,1,false⟩,⟨19,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk102 (.cons blk103 (.nil)))
      400 409 0x5b69decd3badeb2971092c6fefbb4e68d32b3d7b1ebb7a50703008937d490d0efbd0b90e9dcfcd90235b3c3b4a2c0ab82019efbcece99a7d003f0a4a1909cff07040089000000048de7cfb4aaaaba0c9d99d4c8b6c02696bdb0cc9807040089000024988489c10128b996b5d9efb078b39090fcce02f7f0e4a8bd07050089000000038e9bf0f19c8209a1b2a0b3981cf4deb9b00704008900000000040705e2adf9b98701ace2c1c7f29b02129abcedbeddd1ea2bfca8dac5b1e377e097dbacc80704008900000f82abd79c850f85fed7ac81027ad3e7edaabdb502a89cc3a2ceb006a6de83bae50704008900002188c7ebd106cec1c8dd0206de87e4afe7fd10a1fad381f2070400892cd0c89bc35a8688aaa70208b58682ea9e8612a0d2bec5ee0704008900000000000000000000000000000483b8c1bd05889486d9020aa79adfddd3e11ed6f9a5f2ff070400890407060003ee84b0f562e7a3b1020caeacfe81f28d21d5b0fda8be0704008904070600000000000000000000000000000280b280f8b406a0b89bec15d18b88070400890000039600
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk105 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,4,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 405 0x24f79ea88b138cbd9ecf0204ecac8081e8890ac1eaa78ab0070400892097bbb7e51292f6a1e10205c7a2f4af9f9f0bd4c0edf1e007040089040713ccf49ead1babec80890207a8ada9a9a1d00d9889cca6a2070400893a8adad78117a9fcc1cd0207fabfdbb7eaef0df9edfbc0c20704008914b2dbdc8f1bc09aa6830208ecb1abe5bbb90eaae0938dd2070400890cf5b799890ea5dbe8b5020a84eabca6f6fe0fbdb6d9f5830704008917bde3ffd9010ba5d9e9abd6a2109f9b898faa070500892ef3a9abd3010d96e78dc8fd8d11b1f1cff6db070500890face287a7269a85f8bb020ef6d786c88fb212f5baaeab96070400891aab92a2bb10fda19dbf020feb99dda2f68b13d79eddc5b6070400892487c290a112f69199ed0210e2e691f6c8d8148890f592c70704008936b4dad79516cbfcc1d10211de98effa9bd614e9f5a4ace7070400890dd4bb8a8331c9e8c2e70212dcd5abf6dac8159ae7bbf9f80704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk106 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,4,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk105 (.nil))
      400 603 0x3076865000003077f69000307019b6c0000030701cf73030702a47500030702df7b00000307038201880307038f018d0000030702fc01a20000030702e001bd00030702b201c50307029201ca00002800830407000010f2fdcbf90bf2f0f0e50201e592e9bde499a405cbb1b3bad1dc13aaecd193b807040089000001a4d1d49f049b93d6bd01b5cd95f304ac8f9891040291f181969cacbb06d786a2f18ab1178e80f8d6d9070400890014eab88d85d69e4184bee0f5c601e0fe9ea5da07040089000000000407000001faa98ac5abab9f018c97da8491d0bb1e86a9c2f7f5d7018095969cc887e50681a1f3e4e4ab68908ecdb4f6b90604cbc0b0829ef0f2800dd4eca3e2f9d8da2ad3e7f2e6ef9407030089002d98d29686fe87d80186c3b38f85f49a03a3fe8ffd82e20704008900000ba591dad3af40b3baa8ed04ca859798c305b2af9095a10403bcfc97ca88f5d30aacc7fedfbb9d20a79c88c99707040089000000229cfa9493ccf065f0fdbefbe202be89a6ffea070400890000000001f7d1e6ef31c3c7e3020ac5aff0d387abd619baeee78091d445ab9ad9effc0704008904c6e7aadd01e0818d9c990246fff9c5fdf3b101abbca0dbddf103d2fdfcc0c8070400890000000006a9aefcef18d7f7dfe30202e1c8c7c78694089cbd99bbce0704008935d8b782d539cace8e91020394b4b3829ded08cdafb188de0704008910dda4cee93298b0ea950203f0c396eec29709af93e0a2ff07040089000000000000000000000000000000000000001684d4b0919644e5faf6fe01edffeeb2070400890000000004d800
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk107 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 517 0x25ddbba526eab9a10201cfd4f6f5c989f202ec8fd482e0c0070400890599a3bb97a30185878beb870202f6b0a3d9b3d40590b8cccfc507040089000011f0ec85cd03c9e2b4a90205b5c2bdf1dd0704008908efeb9bff0105ecfca98d8f0705008904aaabe89705a28192eb020691f89b9fa6070400890db79794fd02d7eb84990206c9b286bad2070400890985a4d6d1010793a9eadf92070500890de5e9ddd10794a790dd0207b8a5dcf1a90704008900000000000000000000000000000000000000000000000003c7b6d1c5ccd8b301c6bbfcaad5b6b702018b98fdd2d8b482c801e1c482d5afd2cc070400890407000001cdc1edd5e30ad1d996f4c70203abf9feb4ab8205b5b29acb810704008900000999f2f7b506aeaeb9b1020681bda69bda0704008912a88ddec50106a7badab0de07050089158feea3930da2abb0b70206e0b6e8d095070400890ebeac8ebb0bf8b7dfbf0207acb1d0fa920704008900000000000000000000000000000000000022cb9a9d0edeca990202c4a5dfb98499c503f48f83e2dfed07040089040700000ed8a8becf11cd99b0c30206e88297e4ee070400890ad6f0abe50291b088e10207a5c58f90e0070400890000000000000000000003b1abd8ac9cb1e356d5c4ef9fa3c702028595f299d883a88002f7cef98cbfa8d30704008904070407060004070600000000000000000000000000048200
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk108 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk107 (.nil))
      400 650 0x18efcefd016495a5c6b4fbe601d297d9a4c5940705008907aedda2afcb04eda4fdaccf0201d9a7b5a8c2c803c7fee3a4d907040089000004070fc399b4a306e2dccd870204959e88b0a10704008908ba8ba28f05add9e3830204b490eeb1f70704008907dcabe7ad0104c3caa1b2e8070500890fbeae94870e8ca9b29b0204f1f6bab5a40704008911b288c09303bd9ba6b7020590e9a0b6fa0704008907e387d7d1109c92e8dd0205bf95b9b9bb0704008905cfbcd8c908babb96f50205fcfb85bce8070400890a86d584d10281aacddd0204f48db18482bb070400890000000004070193040100000983fae1ef05bcbcefe30206aba79ebfa9070400890dd4d8b8bb0a88a790bf0206ca9a84c180070400890cdebfdbad09f0d5b1890206d9d3b7c1eb0704008905c7a4aac908b8e9c0f5020690c5dba4a8d6070400890407070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040720c1cf8925e4f0b50201aa82cb86b9d49702b2c1fad7acb107040089040700000ee7c2dde102fb8dacad0202e288cd9eaf9907040089000001d7020000040701d60402000004ceb0f18911c5bfbfb502058fc589dcdf070400890ac9b69d9f0ab6b2c0d30205c3faaeefe70704008912a9c0868b03d58ce7cf0205e6f39cfcc2070400890ea4e9a9f90fa9aa93e502069ba8c28fca0704008908caf6dcd101dbe4c5dd02058fe6d8adc4ce07040089040707000a92e6adf90697ced9e50205c6b4f096ecca0704008904070080000000000407710401000013e7c2adc703fb8da2db020795cfc3bc880704008900000000000000000000000000000000000000000000000000000000000000000000000000000000058700
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk109 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨47,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 446 0x12fe9ddd1ba1bb990245c2a19eeaf29c6b9acf82ea960704008904b3d1a29bd30384c6eae7b70201bda98ca2bad402a3fbc2dd95070400890000000006e69cb9f50d8be0a8b10202d6a48faec5e30704008904070700068b8284c10104b4f8ecb8ab0705008904d1d2989d06e5cac6b90204e6cca09ac4070400890cd994afc50baba885c10203f8d292a7e3a50704008900000385020000040703840402db020300000d86e1c9fb05c5ca95ff02058beae7849b0704008902c1020000040702c00402a5020300000ead8eddd108dea3badd0205b189adedf20704008903fdcb8acd09cc99b1a90205c9f387df820704008904d99bed8306e78cbde70206a0e582aaf8070400890a93a9b4ff0de1c9a7b30206b9cedc9c87070400890d90efebd505c7cd83910206deeda385de0704008904a5a8979703e5a58beb0206eba28ffea607040089068981a1c9078aa0e1f50207a9aab0d98c0704008903a2d1fb8b03cb93eccf0207b5df9dd1d40704008905edafe3e1048da6cead0207dafde4bbab0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bb00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
  have blk110 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk108 (.cons blk109 (.nil)))
      400 420 0x14adca8304898ee7020a95cb8ffadbf9b81bd8dfd4a88ad80704008970effa90cb018a9fbf90ef025a8d89e4f5c501f5b19db0dd070400890407060004070600000026e7c5df0fcad2f30254ecd2de86d1f10198fbe0efef87070400890407000007a7fecacd0103fcd78396d1070500890fb98c92cf0cfebe8c8302048ace9393a5070400890aaaafa7b50104b4b3c389b7070500890ffc9accfd10b2a1d6990204d0a1e382e4070400890d9fe6c3d30104fa8792f8f60705008909f69acce708cae0a5fb0205b1e3d2ebd60704008907f2e8b4fb0ee3caeaff0205cdd1f2e589070400890bdfe0d9a10c9fe8cdad0205dbc982e1e2070400890ff7d0a59509e4d1b7d10205f7b7a2db95070400890dc2fbcb8309a6f3d8e7020685aeb2d7ee070400890787bcbcf70ba7e1ae8b0206a19cd2d1a10704008908bec793b904ffd5a8e5020782dec2ba930704008904fa9fd3ed0af1f5998902079ecce2b3c607040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk111 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],1033,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 411 0x2bdc0b2853fc08a810221e996cefbd30704008905a2cc9e8306f5e2fae7022282a2fdc49c0704008940c2f8b50481bcd4f10222ac8cf5e7ec0704008908808d90d705c1b1f3ab0222b4bbdad5af0704008907f2f4dce901ca97ac950222dea5d2f8ff07040089049fff998b6ce69ecf0222e6d4b7e6c207040089098f9eb28101e9b9a3cd0222ffe0e6af8b0704008907eaecdf9307b7b6a1b70223cb85f288e80704008904a39ebbcf6db9a5c30223dbe3bbe3ee0704008901a1c4c7c90494f097f50223e492a0d1b10704008906ddb0bbc503a6c7ddc10223f4efeaacb70704008904d2cdf7c302f19ab6a702248dfc98f581070400890280cfe3e50124a788c7bdd0070500890180f7e691029489999d0224c8c3daf3d70704008908f599aaaf03dec38da30224e1d089bca00704008909d69beca501f7d2afa10224fadcb884ea0704008907b28080d305b1e2bcf70225d6df8db9cc07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨516, rfl⟩ (by decide +kernel)
  have blk112 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],911,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk111 (.nil))
      400 421 0x7d8fe3830293a7cbe7021deaf0c6e2d30704008908bdb4c3db01d98ac0df021e8cabda98e007040089040700800407070009b8e6b7e503ec85dce1021ed7d0e5f2bc0704008908dac7cf8109c886bccd021ee8aeafcdc20704008906abbee79f098bb7f4d3021f81bade968c0704008905eccd9e9508feedffd1021f9ac78cded50704008903a4da86eb02ceb6b9af021fd58eceddab0704008907befd87e707aed38ffb021fe5ec98b8b10704008907c3aaed9d01c0d5afb9021ffef8c780fb0704008901a6f0e59b0495f9849f02209884f5c9c4070400890390b4e8f3508ac8970220b9c088ffd10704008901e9c9afa9069dc8e4d50220d2ccb7c89a0704008909d9cde9fd09e1baf599022184e594d9ad07040089040700800407070005f0f6adf70390efa7cb0221aecf8cfcfd0704008908ea97e9f101e284e1fd0221b6fdf1eac00704008909db8480ab07e7baf4ef0221e0e7ea8e9007040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨455, rfl⟩ (by decide +kernel)
  have blk113 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],773,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk112 (.nil))
      400 416 0x2ada1848904b0e98ab50219a9d497ddba0704008905fec9bdbf0199a8a5f30219e49bd9dc900704008901e0d5d2d104a1c0b3dd021a8e85d1ffe00704008902e3f58ce506b684dde1021ac09eaf90f30704008904070407070003fd9ea29906d4d9e285021af2b78ca2860704008905afb6b9bb0189be8bbf021afae5f18fc90704008905c7aba5b70388c6d98b021b8bc3baeacf0704008908cb8ba1b103d68d8bbd021b93f29fd892070400890407008004070700040700800407070003e7ec93f508cadacab1021c8981a3d5be0704008906cbd19897059da5f4eb021c91b088c381070400890287898197011ca28dd29e8e0705008903ceb9d1c108c5d0bd8d021cdcd5949cde0704008903fec4de99011cedb2ddf7ea0705008904abd789df6f91b593021cf5e1c2e5a70704008908c48f9afb09c3c7feff021d86bf8cc0ad0704008901f8bcb2a702abfda8bb021dda92fd87cd07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
      (by decide) ⟨386, rfl⟩ (by decide +kernel)
  have blk114 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk113 (.nil))
      400 409 0x499c9aabf02e5e6a6f30215cce9a2fac70704008906d6818cb903a58b87a50215d59887e88a0704008968a5968d0489b6dae9021687b0e4f99d070400890490e9d3e906d8cf9f950216988eaed4a30704008904070407070007dee5999f01c6949ed30216d2d5f0d2f90704008903a983f6b108be92c4bd0216fcbfe8f6c90704008905d3e9bec906ffcf9af502179dfafcacd60704008908f2b8aec305d8a0f9a70217c7e4f4d0a50704008906dec5ef9b079baebe9f0217e9a08886b20704008904070000159102000004071590040ae502030000099fead1af05e1ab80a302189bb8e597c50704008905e8ccd1cb0194f5dd8f0218ac96aef2cb07040089088ccdf3a301cfa997870218cdd1c2a8d80704008907befafcd903ba89eac50218e6ddf0f1a10704008903a58fa9d502cec18d910218f7bbbacca70704008901f2cec4ad04a58be489021998f6ce82b407040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨329, rfl⟩ (by decide +kernel)
  have blk115 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk110 (.cons blk114 (.nil)))
      400 503 0x40704070000000001c3ddb1d5d30299eda1c4f7020af9e682d0cab40181f6ddedd1070400890000000002a0d2a7ed04aea691c90212f5eafbf086070400890981cf8bd505dba5bf910258a2a2e1a9c6f0070400890407070005c5a0949d0582b5dab90213b8e1a2dc9f0704008902ebd9b49b04bda7c79f0213d1edd1a4e9070400890407040707000895b7dff301d18b93970213f3a8e4daf50704008904d6a9f6a906e6c2bfd502148cb593a3bf0704008904f2f3a0a508e6c2b3a102149d92dcfec5070400890282f9c9c702ae89c6db0214a5c1c1ec880704008904070080000000000407349d041a8f02010004071a8e040fbb0204000002ca8dd1ad06b0f08589021581c497a0eb070400890180cf958f048ea5c183021589f2fc8eae0704008904ad9bb7ab04e481c7ef02159ad0c5e9b407040089059b8a9aa106f4a2c6ed0215b3dcf4b1fe070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bde8ac30a95c7870204f3a799f4da81c60fa6b5daa1b58507040089040704070600040706001680c0931beedbd70207dac7f799bdd58116f8df86c5f38307040089198093b1c303aa918bcda7024b8fa9aee8f101dfceadded30704008904070600040706000000000000000000000003f400
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk116 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 417 0x48cbe98a905bcf1cdb50225dfb784ccdef9448697c096f30704008901dabcdbb09302c388aed7b70251ebdf8cbfde0193c5ecac8c07040089000000000407028197cec133b7f68d0230bcc4cdd9daae57b1d29ca7880704008901ddf696fcab2cb19e98ef025cc893f0b9fb01a6f086fef9070400890000048cb98ac101fdf1c1850237efacc8ccb68161fbaceaa09e0704008902f4b1bf9fd7019ea4f6b9eb0264d7b8cb87f901b0c594a8af07040089000001d289c3d103e980fdc5023feee2daa6c3c567bd99b9998b07040089499fc3f3d9029188c991d5026ff8b9939eea01b5afdafd8a070400890000019aa7be9102c8edd78d024eb4fe81aae08278f6dcc5f4e00704008953ccb2b78f01cafbd8e183027f819bb9f8de01c3efaefb9c07040089000002ef9bcdf101deb8b4f5025cd98ac392def70185a8b1d3d08c0704008904070600039bb9c5f152a58dfd0273fbf6a1f4fbc2019983edf086be0704008903ccd8d3ac990396b78a9d950201a6df90aab48c01dc8490a2e30704008900000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk117 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 411 0x2ea9efc0e528a19be3c10201ccc2c6dbfcb905c3c3d286e00704008931fdf493df09ffcab79302028bdff1a9a39a06c3f393deb9070400891a9ad5efe3059ef7c9c70202b5c7d4abdce80799bdbfc3ca0704008929e7b48dd11d838e899d0202e288ddaef3f907c4a2d5b692070400891fd3efef9510d4e4fff10203b2da91c0a98b0899ed819ba3070400890bc0a8ddaf21a5dab68302049f8b92eb838d099a9cc2f2fc07040089138ba3fbc10e938982ad0204eed69e97cec30a9acc84cad40704008907ba85c7f71693d1c88b0205c2a8e0ee8adf0ac5b19abd9d070400891aeabe8cc924ae91f2d50206b3d8d38fd29c0bc5e0dc94f6070400892792b5eaad1cbef4e8c90206fbcbc7c4d2d30c9bab87fa86070400891dca9de8a324f4bed1e70207dfa482b689fd0cc6909decce070400892ef9cae1d513dcaab0b10208e4dbaaf9abaa0dc6bfdfc4a7070400891fcf848a9906a9b482850209f1c381efee900e9c8a8ba9b8070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk118 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,8,true⟩,⟨19,1,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 414 0x7f02010000790201000000000071020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000730201000000000000000000000000000000000000000000000000000000000000018702010000000000000000000000000000000000000000000000000000000000000077020100006d020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk119 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk115 (.cons blk116 (.cons blk117 (.cons blk118 (.nil)))))
      400 762 0x4008303072201a300820307018d019500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019daddbddf81b3e458f892fbd388a002ef9dc1f6a5ae07040089000003aa9ec3988b0283ecc8b6bf0201fd9184cfe1cecf06ebda8989c79f1c9fe7c2afd30704008900000013bcb1baf2ee9c43aea7d2d5f8029691e5e1d60704008900003ad1f6a3018ffc8b970205cf9ea3b8b08eb211c5b5f88196913cd7f8eeddf80704008907a5ae9eaa8901bad68688b50225ec80a1e09cab7692debdd4f50398dcbff7ec070400890000000000000000000edfcbacab94338284d49001d2d2ddbe0704008900000187b6a901b1a0dd0201e3ebffdc9fb9d7ae05c7a8ca8781b482139ce2eef299c707040089040700000e91818989890cd6d2bc91fd0250e4d893bf97dd01fc9b908af48306e8c29586c307040089000049fb9090bf0104a09ec5a8a5e00da38b879cff2df5f5e8c60705008900000392b1fc9105a4bbfafd025dcdf7d4a5feb4aa02a49f828795e89e070400890407040706000407060004948feec105beb591ed020b9aeda08dd4ee21af98c7e194070400890407060001aededef104f6f88edd020db985b6c8e28a24cf8c86ffa6070400890407060002a1a191b701ceecdc83020dafeaefd6cff4c60fffe6dcf5fdb70704008958dcd8f1d6913ae5eac0d58d0224b5f782b2cef52bc8f1d5b48e070400890000000001aae1a4aea3015fb2e182c58776c6c4afef070500890000000001f8b6a5d902dbd785b50223dfdde7df8eea3790c6d2f0d80704008901acdaab8e8d61b391c9b90256a381e5ecb701858698adfb07040089000000000000000000000000000000000000000000000000000000000000000005f700
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk120 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 410 0x22bb99d0bf24db8ab2f302038affebc5b3af06d8f992c4870704008918d1f9d9f11ba5b5f2bd0203c4f2f1a6e6c007b6abe9c6ee07040089040713bcc2d4991aa191a4c50204d49be59f8aa708b2efb2f5a10704008907ba9fa3b9010588c2e6bad2d608f19197ccc10705008919c48194f3148282ef970205d1858491929f0990a289f8880704008924aab5c7850edca5d0c10206b28dfaefdba409edd4e0faee0704008906a4f3afa91f89e992d5020798c5b6b68de00aabf6c5d2880704008922e1c5c78315eeaa92e70208b2889edcaec50b89a99cd4ee0704008923ad9fb8ab15fdbc8fef0209c0ceecc0d0ee0c85ece683a2070400890cf5ba94af0a84f3ace3020a8ae7de8eed9c0cc48ecadabc070400890aeddf9dfd118aafa499020ad6fba88490cf0ce39fbd86880704008913edd9dfe112f0e1b1ad020ba5c4c9dcbde50da1c1a1dda207040089118cd5aa97219ec9c4eb020bf688c3dbf1ff0dc0d29488ef0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039700
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk121 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,3,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk120 (.nil))
      400 709 0x3076c670000030701856b00030701a46f0000030701df75030702c67800030704997e0000030704de018b030704e101900000030704ac01a700000307048a01d000030703d201f70307039801fd000307029b028b3200836ba591eabf15bad0aef3020cc59b98e1bbadb22793b2c787d8ba0187b8dbeef4be07040089000026e0adbdbd0bf2db81a728a4bbdaa10db6e99e8b040191f6eadfe0afa803c7cab4a4d8c00ca888aac0cc0704008900000407000008d7e0c90ab2d0a912f8ff8914d3eee90418ad89bfb9c38f8148bedde0cbfda701e2a7e081ed91070400890001efe1948ef8c48605c9d9e2ca9fa411b49281e7dc07040089000009e8f5d4a10ea1f6ee930202e080e1d9dad59f0897eabad2bdb919c7a3e2e5aa0704008902ca8b93d6d90194839987ed0212b6d5dab7dbe936ed93fbabdf01ab9fdab6890704008900000000000000019aaf96cbdaf003e1f797d9c80d839ca8b4070400890000000003e4aedb10b3939f0202f68be0f8ccc1acd208d9c9d990d4eef41b94c3de88a7f307030089001ce3aed487f6afcc55d4b7c4d38ff6028bb6b6dfd7de07040089000002b8aac3bdb301bcc194b3f702029baae4f8e6e18406cbb4f9f0c3d614c98cabaa950704008900000015e5c8da8cf8c440efeaa482de01cac493ce86070400890000018bbbbaa301dade89c70206db9b84c0ddd3df109b89dfb4bdf22c93a2dafec30704008905c2c5968d9904b7acc6e495022d9addfaffafd46d97c18ebd9a02a9acfaee96070400890000000016f4c1a5f70101e190d2e180be059e93e4bec007050089129aaa97a103d288b7ed020281c0bbf0fbe005bda4d6ea8707040089228da1c0e524d1f2afe10202bc9496d2869205fbc6bbc1a00704008900000000000000000000000000000000000e8487bef9a22be79ac1aa0197c5f3ee070400890000000005c200
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk122 : (⟨[⟨3,1,true⟩,⟨7,6,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0x6cdf88aa307a7dda9c70201e8e4bdfdbfa9a731df98ffd6e1070400890190fed5b3bd02bcb9dcd8d90207bf9ed7b8e8d401ccfdaf8dc807040089000000000a9bb688bb014dc8f7c7f8d801f295d2f6b70705008909cacdff8f0159d7b09ba2b6028afb95bca8070500890784f684a907b2dcf5950266c9eeccfdf10297adf6df9a0704008907f6a8e5e30ac8d6c2e70248bde9e7f1c4846fe3fcd082a50704008901cfe18bb18d04e8baccd9e90201c59cce938be702b093b9a58b070400890000000008c4c1d4f707d985d28b02019dab93f5b8b502d5abdd8df40704008909fad1c3e50101b4b2b4b8ceb102fac480f6e207050089040709d4ecf1ad0101edbcacabb59a03ac8f8682c4070500890ca48492e1010282a6bdb1a7c103c4f4c8c8b4070500890bf89dfc8b05b0f5b9af02029f97a2e9a2a503d1a7a9eba6070400890c96b1a5a90102c5eb9fadcbe803f6bfcdd4950705008908c291a3910ad7ebb5bd0202eed0e8a29098048fa5909a8007040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk123 : (⟨[⟨3,1,true⟩,⟨7,6,true⟩,⟨11,1,true⟩,⟨13,6,true⟩,⟨19,1,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 505 0x2c30201000000000001e30201000000000000000001c302010000000000000000019702010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cd0201000000000000000000000001c902010000000000000000019b02010000019302010000018f02010000018902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004910201000000000002c30201000001f302010000000000000000000000019302010000018f02010000000000018502010000000000000000000000000000000000000000000000000000000000000000000000000000000001f10201000001dd0201000000000001a30201000000000000000079020100007702010000000000000000000000000000000000000000000000000000000000000000000000000001bb02010000019d020100000000000181020100000000006f02010000000000000000000000000000000000000000000000000000000000007b020100006f0201000000000000000000000000000000000000000000000000000000000000000000000000000000670201000000000000000000000000000000000000000000000000000000000000000003f600
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk124 : (⟨[⟨3,1,true⟩,⟨7,6,true⟩,⟨11,1,true⟩,⟨13,6,true⟩,⟨19,1,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk123 (.nil))
      400 422 0x3cb0201000003b90201000000000000000000000002c30201000000000002ab02010000029302010000028f02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d50201000000000002f30201000002e50201000002b10201000002a90201000002950201000000000000000000000000000001e10201000001d30201000001d102010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bd0201000000000000000002c30201000001f70201000001e90201000000000000000000000001bd0201000001b50201000001ad020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk125 : (⟨[⟨3,1,true⟩,⟨7,6,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩],27,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk122 (.cons blk124 (.nil)))
      400 417 0xe00830000000000000007008303076f02ad008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ba9dd59bcfd48c19e5909285cea86abebab1dda60704008900002e97efede35596d7e9df0249b3bbb8f8e89701fdf79d9bbdc70898bef0afab0704008900000005d2d7808fd68413c48ab0edc050d2f5988e0704008900003aca8d9158afacfd021ef782dbcdd791cd60c7efc0aadaf302ce86bcc6abf30704008902bcae88d6eb22af82ebc7af0201d0aef3a3aac5aa058ac1a08ab3c911cab4e192d0070400890000019cfcffded11fb2ccdfdd020afbaab5a898f3229d90f4befd76b4acd4d407040089000000000000000000000003a7e4c7c4b40dd5e9c49a3cabaeb6070400890000039e00
      (by decide) ⟨13, rfl⟩ (by decide +kernel)
  have blk126 : (⟨[⟨3,1,true⟩,⟨7,7,true⟩,⟨11,1,true⟩,⟨13,5,true⟩,⟨19,1,true⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 417 0x3cd0201000000000000000000000001c902010000000000000000019b02010000019302010000018f02010000018902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004910201000002f10205b802a801c802af04bd04ac01c001080502000002c30201000001f302010000000000000000000000019302010000018f02010000000000018502010000000000000000000000000000000000000000000000000000000000000000000000000000000001f10201000001dd0201000000000001a30201000000000000000079020100007702010000000000000000000000000000000000000000000000000000000000000000000000000001bb02010000019d020100000000000181020100000000006f02010000000000000000000000000000000000000000000000000000000000007b020100006f020100000000000000000000000000000000000000000000000000000000000000000000000000000067020100000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk127 : (⟨[⟨3,1,true⟩,⟨7,7,true⟩,⟨11,1,true⟩,⟨13,5,true⟩,⟨19,1,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk126 (.nil))
      400 418 0x6d90201000003d50201000000000002f30201000002e50201000002b10201000002a90201000002950201000000000001fb0201000000000000000001e10201000001d30201000001d102010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bd0201000000000002e90202ed0486039807c87e4c1401c1080502000002c30201000001f70201000001e90201000000000000000000000001bd0201000001b50201000001ad0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c30201000000000001e30201000000000000000001c3020100000000000000000197020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk128 : (⟨[⟨3,1,true⟩,⟨7,7,true⟩,⟨11,1,true⟩,⟨13,5,true⟩,⟨19,1,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk127 (.nil))
      400 414 0x4fd0201000004a50201000000000000000003f10201000000000000000003af02010000039f0201000000000003830201000002ff0201000000000002ed0201000000000002db0201000002c90201000002c50201000002c302010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007cf0201000006970201000004f30201000004cd0205e07d04b704029e04f702c902a3080502000003cb0201000003b90201000000000000000000000002c30201000000000002ab02010000029302010000028f0201000000000000000000000001e502018701c801c04e09d04001a2010805020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk129 : (⟨[⟨3,1,true⟩,⟨7,13,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 492 0x2e30201000000000001dd0201000001cb0201000001c30201000001b70201000001b10201000000000001910201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ad0201000001ff0201000000000000000000000001a102010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cb0201000000000001ed0201000001bf0201000001ab020100000197020100000185020100000000007b020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a702010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007702010000000000000000000000000000000000000000000000000000000001810201000075020100000000000000005f020100000000000000000000000000000000000000000000000000000000000000000000000000000059020100000000000000000000000000000000000000000000000000000000000003e900
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk130 : (⟨[⟨3,1,true⟩,⟨7,10,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],27,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk129 (.nil))
      400 418 0x390100850000000000050083000000000000000700830000000000050083030701cf01d100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a50201000001e50201000001d90201000001cb0201000000000001b50201000001b30201000001ab0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047ef9fc0a70691fc8fa326b7ef8bf55d82d7d6930417e38ca084d7bf8462958594e5f5ca03b1a3bec1a7a607040089000004070000028193eab702b2d6debd01f080baa902a1c3aeaf0405b5f684c7b7c49616b19d86b7bbf862e6c2b6f0ac0704008903b396c9db04cdf2cfaf0206b0cbc984dee68b1aabdd98f6d5e774a28e8cf5d307040089003e8da7eb888c940280b6fb9984ba08ebe9e1fbd607040089000000000000039f00
      (by decide) ⟨13, rfl⟩ (by decide +kernel)
  have blk131 : (⟨[⟨3,1,true⟩,⟨7,7,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],27,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk128 (.cons blk130 (.nil)))
      400 413 0x8efceeacdc4b224d0ffa7d4dc01a1d8a0a1e0070400890000040700000bdec2fb048fa7870ee9e59301edaa990aa5ebb70fd38abd0603878bc8dac8bc85a309c4fbc3e2c692cb20fff0c4b2a9df07030089040700004fd8fbf6bb3db1869ed1558ea79fff42e6b1c89504039ddaf3cac6bab60a8bcacfeefe9e22f496f594d207040089000001d0fd92ad02b68af6890203eeb4e58fafd7b90c87c483bfccff29dbe4b5ce8f070400890025cdbbc3e3d09475b3b3cdadcc039692d8c9e807040089000000000407000000004a01008500000000000000000000000000000e0083030701cd039b0082000000000000000005e5fecdd6bd06d995f5ffd9020481e8b29fb6b0cd0df1c38b9d92c539abba95caed0704008900000027c2e2b3b08cd20188dccdbfc8f604b4c4c89f9807040089000004b5ffc8c70483d193db023a83b3dafdb6d701c8dee6e4a0c606bceed5e89a0704008944a5e1c8c561bff8eec1020384e68dc3a7b50ac183e9cd8d2bb1d5fea507040089000000000000001796c0de8ca25fd8e690ec03a6afd4b007040089000000000000039a00
      (by decide) ⟨13, rfl⟩ (by decide +kernel)
  have blk132 : (⟨[⟨3,1,true⟩,⟨7,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],27,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk119 (.cons blk121 (.cons blk125 (.cons blk131 (.nil)))))
      400 441 0x4e6c8eff0afcc93a70efed3f390e2d1af33edc1b0f1aef30703008902f4c0ede39f03c7d981ffb306e7d1e78c9707bae9fba8ab0437efacfef7b7abd801aeb695e9f7fdf004dbb4bdd6a2bc0704008900000407000009fe9ba4e50ea7bdffe3023b8cfc92d3faa601b8c1bbe2e9fe04fea7d5d9aa07050089000000000000000000000000000000000000000000000000000307019301800307019f018200030701ad0185030701bf018600030701d8018a000000030702ae0193000003070494019d00030704d701a40000030704aa01b4030704ba01ba00030704c401ca0000030703fb01ec0307048c01fc0000030703bc02910000030702b402a10000003a00830008ac8196de9db5b418eb98abeee9ae4dc5a3b4d3d607040089000015f6d5f09b04b1aae39f02528adc8087d28c01f4abe897feee05fae9c8b1ed07040089000000000005afd1bacfa9b210e2e29af4ba3a82d3e0be0704008900000000040700000000000000000407000004070000000000000001a59aa986ce05aa91ebc017c2e9940704008904070407040704070407040704070000000000000000000000000000000000000000000000000000000003b600
      (by decide) ⟨13, rfl⟩ (by decide +kernel)
  have blk133 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk64 (.cons blk100 (.cons blk104 (.cons blk106 (.cons blk132 (.nil))))))
      400 125 0x4070000000000000003c09b87ccfa0ebad6fa943fe8c1f807040089040704070407002e9fe6e5e80189d5deca03ade69207040089000000000000000000000000000004070407040704070407040704070000000000000000000000000000000000000000000000000000000004070000000000007b00
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
  exact closes_of_closedBelow (slots := [(3, 1, true), (7, 1, false), (11, 1, false), (13, 1, false), (19, 1, false)]) blk133
