import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h
  obtain ⟨c1, c2⟩ := h
  have hc1 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],39,2⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false), (37, 1, false)]) c1
  have hc2 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false)]) c2
  have blk0 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 526 0x4071cc0c2dd84e538b2f09ffde1020cf683e58885aa2398cbd7a8e8070400890407070001a3c492dd04f7d4f6f9022bf692f2bcc2070400890407008000000000040701950401000002bce3a3a53fadbaa10237c9f784fef10704008900006f02000004076e046b02030000000004075b040100000196d2c09101499fe9bc9c9907050089000000000407570401000002afd58a9101588cf0fcc5d00705008904070800059ef8f78d029bf6e7e90262e1d9e998920704008900000000000000000000000000000000000000000000000004070700040707004595bdb78aa4f509ec8a8eadeab7b10202e5b8adeab9b0f5f806dfa0a1b3e6adc6070400890407000004070000040700005b02000004075a04590203000002d3d3dafd04dbc3c2990251cffc8ef4ec070400890000000004074d0401000004070000000000000000000000000cf3feab0a96b2ef021eecdbcfa88de0070400890407008000000407000000000407590401000000000000040757040100004b02000004074a040200000e99c5cb0e9dc18f0235ede18d8490e5070400890407008000000407008000000000040749040100000407008000000000040747040100000000000000000000000000000407040700000407000002d6d6c9cee944c4c1f6950259caf19d9d8501c2ada7c5e207040089000004070000000004073f0401000000000000000000000000000000000000048b00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk1 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,false⟩],41,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x16c5ad2d81890245ef9492908c99d001cffdbef7b8ebce0704008904070000040700004cbda9b0d92fbbf296c50216ccdb8deadc43a2eebaf20704008900000407000000000d9097d102d084dd0208f2dfacefa1c30704008901a3aca5cee101c2c285a9ad0256dac5f1b30704008904070800040708000890dac101d0928d020adec48fe8e78a070400890407008004070800040708000000040702bf0401000000000000040702970406023f01e11c01060501000407018b04350204000008cbd3c107ddb78d0218c7fbfe96d68a07040089040700800000040700000000040701b304010000000001a9020000040701a80459020100040754043b0205000000000407018504010000000001810200000407018004430201000407400404000000000407770401000004bc8da172b5ed023e9cccc7b3e2aa07040089040704070800040708005f02000004075e0402000003839fdd0157bc839e9ac9bf0705008904070080040708000407080055020000040754040200000407008000000000040753040100000000000000000000000000000000000000000000000000000000000000000000000003aa00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk2 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,2,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 732 0xf8894f5c58be7cb0bb1faf3f2abfb8f02088fafcdeaebfac8ac11cef4a6d8ce818a0704008913a9d8a8e0db9549868b9ea998d10221c3ccead5b5bfb148decbc9859fa607040089000004070000040700000fea99e2b14fa1bee0bd021389e0ceb3d1070400893e8bd0a2a71fb8cba0bb0213d9e1cad0d40704008921e8aeaad919e4de88c50215c9e4bfa7e0070400891ec983bfdd3f97e5bff90216e9e6b7e1e70704008913a7c593f329f4b7b7970217b9e7b3feeb070400891bbce2dec52bc5bdacc10219a9eaa8d5f60704008943b492e6a959c9f0c7d5021ac9eca18ffd070400894288f0aec3209eb889a7021cb9ef95e788070400891d9ee78cab3ef5dfe8ef021ef9f386db970704008906b5fdb1ef4db0d2d6e3022099f4ff959f0704008923ecd1f8fd53a1fd98990220e9f5fbb2a20704008943b3a0f3a10dbdb9e3ed022289f7f3ecaa07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bbe3eddd02dfdfd5f90224a9c4f2af9e0704008900000000040704bf0401000002c6bfaaad41a6a2890226e4be80adbc070400890407080002a7dfbcad01d89fac89022ed3a1a6a2a9070400890407080002edd3f5a54990e4a10234a687bc96840704008900000000040701db0401000001cb020000040701ca0401ad0203000001a9020000040701a80401950203000002bee8e6cd02f9faa1a902479699edd9e50704008904070800018b0200000407018a040200000000018902000004070188047f0203000002a594ced53ad0f6910260eedd88e79d07040089040708000380d5c79d01ea83e1b90268f79b8abdde07040089040708004182c3e501f8d2f0e1026d8af88aa7c40704008904070080000000000407710401000002bfbdb6bd3ff2d7d90275d1ae87f899070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d900
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
  have blk3 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk0 (.cons blk1 (.cons blk2 (.nil))))
      400 729 0xfb902000004070fb80402000004070000000004070f9f0401000000000989020000040709880404cb020100040704c4043b020500000397020000040703960402ef02030000000002ed020000040702ec0401bf020100040701b60404000008d5c09b09a9f39f0224a68cf2cbc1f00704008904070080040708000407080005f99c9b03dc9f9f0234d5d7888faf83070400890407040708000407080001bb020000040701ba04020000000001b5020000040701b4046102010004075a0404000001af020000040701ae0401ad02030000000001a9020000040701a80459020100040754044f0205000000000407018f040100000b8bb3db029bf0df027ba8c987c7c2fa0704008904070080040708000407080000000407770401000006efae8b03f3efcf0201e59cbbd5cfbaca0704008904070080040708000407080005dde2bb08dee0bf02028d9b8cbcabedac070400890407008004070800040708000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b4d7c1ebff9ce503ad83e0b2e2e5e1020180d1ae92a4e1c0a802fef595a1ccd7d6070400890480efc8dab50ee4bfd6aef10209e5e0f8b6a0b81d948edac886070400890407070003b8c0d8ad01e0b2a8890221d1e2bcdd9707040089040708000580bfe3e50390d7c0e1022883a1c5c59f070400890407008000000000040701b30401000003b4ddcaed01dfd1d8c90232d2dacafbe90704008900007f0201000003d9fef4cd03f7d6a7a9023ec28093ebe50704008900006702000004076604610203000066e3ff9d03adb7a9b90242dffa90baa707040089000061020100000597caa19d0395a6b3b90250a4b0b3a1b90704008904070800038ad0d7954ef6c4d1025a8090eff7ef07040089040700800000000004074f0401000000000000000000000000000000000000000000000000000004070700040707000000000000000000000005d600
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk4 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 448 0x8e0cbf908d280e502029cdceec3a48a8e06cfc784c5a6e40704008964cfa3b0893384eeeeb50215d78297a3de40c4c283d407040089040707000407070008c7b1e9048185950202f7d0a9a4a5d3a707fefe93eb81d00704008975abb7e5e17dae96ccad021a80ad8280fa46e8b99dea07040089040707000407070007de8fd90691f9c50204da88b8aae8f3ef0bae85f2a8cfa907040089040700002182beeef901a8caebcfe50222f1b2a3e3f454a0ac92d20704008900005fde8faf02ddedb6a30228ee9499a6830704008900006102000004076004590203000001c6a3a3fd0195f2879902179fe292f389c707040089040700800000000004075304010000000000000407510401000002aaa7ffbf01a9f2fff30235ed86f4cecf0704008900004f02000004074e0402000004070000000000000000000000000000000009a18ae901ed82950208b6a3bfd2d4b5ce12a3a890cb98d00704008942b6c498d5bd0da4c0ebaad90214ac9282d6e9f02c91d4d3f4d0070400890000040700004502000004074404430203000004a2d0dfed02e5add9c9023cb7f186b2a00704008900004302010000000000000000000000000000000000000000000003bd00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk5 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨31,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 720 0x28d9ac735ebdb021fb890adedb795b1449aa7e9fee1eb07040089040700005ad9b1e7871291f0ae9b020497feeab0cba8098ae9f892be07040089000000001a86e6defb1783bbdaff0211f1aad7b8ec070400891dca9faecd17dde0d1a90212bcace0bfc007040089040742e8dec2df42e888b2930215b3b78de0e60704008932ac83d1910a88e7909d0215feb996e7ba0704008949cad5c3d755fde0faab0217dfbfb1fbb7070400892dad82bca33ec2c2e4870218f5c3c488df0704008933a6de82810aa1acb3cd021ad6c9df9cdc0704008931e9e6eff91be488c4e5021d82d283b7ad0704008930de8ec7e51bc890bce1021e98d695c4d6070400894e87d0e8bf339faba4f3021ee3d89ecbaa070400893fbe98d4cb0cd99ec48f021ff9dcb0d8d30704008915bac8fa9d04a5a898b90220c4deb9dfa70704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050c5e4df02b68994930221fee6979ff807040089000004f3020000040704f20402ef0203000060d78bcf01efe7b5c30224a5c19ac4f60704008904070800040702e0d49df702ecbf9fcb0230f7faf1e2ce07040089000001e3020000040701e20401b50203000002a4ecbe973ac8f2eb0233d8d0c4c9c007040089000001d1020000040701d00401ad020300000193c1bcbb013cb4cc8cc09a07050089000001ad020000040701ac0401950203000001a2aeeaaf01b3ba95a30242ccefa9b0df07040089040708003da490b755dfd08b024cb9ddb88c8e070400890000018b0200000407018a047f0203000041ab998756c7b89b025ad28eaff58707040089040708000195ccbd9f02c3f0f2d3026298a1bbabb8070400890407080073020000040772046b020300006f02000004076e04020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cd00
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
  have blk6 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,3,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 461 0x299c8e0b1010482f49a99dbe20bfcdfeedeb00705008960e2ecd9bb4ed695ebbf020ec7b9f1dfbe070400890adabbafe73dbaf2affb020fecf4fb84f00704008909bfa8c9e529b8f78ee10211e58dc8fcfa0704008955ce89e9ab118fcee1ef0213dda696f5850704008937a08aed9d32cca4afb90214b083dbc7de0704008961c2e4b1e313c0c7a3c70216a89ca9bfe8070400893db2aecdcf33e9c58fc30217cdd7b2e59a0704008959c0e6d4a111f3ae90ed0218a0b4f7b7f307040089419888b5c720e7dfcadb021a98cdc5affe070400890000000000000000000000000000000000000000000000000000000000000000000001cbe0a7f90104f4e284bfc9f30ecfd6b787d1070500890407070005ec84bd0186b08dd902558e8ae8ce80a8d401e7e4ffc0a691870704008917d5c5bfd595148ff59aead10205f29286ecb9901085eaadf0dd07040089040707000407070001d4f8b8e90107f3e2f9ecf3aa138bc3c0ecb30705008978afa6a8e36380aeeec70215c0f9f3a6d733f8d1efd607040089000051ee8bd501d897af91020b9180c781ab831893c4baccc1070400897690efa285011aef84e584df3aa4fb9a8a0705008900000000000000000000000000000000000003ca00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk7 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk4 (.cons blk5 (.cons blk6 (.nil))))
      400 748 0x8f5bfdf8bb99d189fc1b8adcbb902039994ceb298ba9bd90b87bcf6fd99e4f62dd4c5f3c2f2cc07040089000e8df9f0899cd4b730e7cf91c5fb9b01c9c4cf82a0dd0704008900000295c299cfc507a2dbdb89c1023ea38cd892e88601d7b7d8ef9af006f9c4f799bf0704008900003ffac2d98f4993a9a5830202a5c7cd91d7bb07f7c7a389910704008945f38bc5bd3b9ff7a2d90203809fc8f7ce8f09afccdaaaac0704008937dc80e1e90b92b3ad950203bc9ad3b1db870aaaa5d4c0bd070400893c92d4acf32a9adeec970203fc8794bae5ec0ae7d291cbc60704008923e1da84ff43c1c7c7b30204efdbebefc1b20be2ab8be1d8070400892df9d2e8ad18a3eae08902068b94aef2b3d70d9ab0c382f2070400890000000000000000000000000000000000000000000001efa3e8c90103f5b5c1c5f4ee08bfe99fc7af0705008949c7e3e9d701109290a2c8ba2382b8ff820705008900000000000000000000000005ad8ab50aa0eef1023bffccc280a9ade701a3b2d38dcfede107040089040700000595fdbab8ed08aabae09ec90205ce849fed89f20fa3bfa8b9a007040089000004070000000001faff90f502b88193b10202b89195f2df9ad8070400890fc1f9eaba8d0d97ead9aee90215cde0b1b7b707040089040708000407080001aacb8ccb79b1cc8f0209b8b39fe0e7c007040089040700000000040703f704010000000000000407039b040100005cbcdfa90120c499b3c6980705008900000000040701d1040100000181c6eead029fdca689022894988cde850704008900000197020000040701960401830203000002bbd094fd3f908499022af0abaca8c7070400890000018b0200000407018a047f02030000040701969d86f575a8b1b10239e89f98908f07040089000000000407690401000001edf4c3d5038cd4e791023d88edbda29d07040089040708005d02000004075c04020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e900
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk8 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,3,true⟩,⟨29,1,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 457 0x19b5f3c90182edc3f50266bde19ecdbabe02978cfb9a9494070400890407000015ae88f1ef04a2e896e30209fe80d9d59f07040089040722f991ed931ff0ebafb7020cb6d7e5a5820704008922e987f0f51fedcfe3b1020ceae6a79cfd070400893cbfbbb68b31b88197cf020e8791ed84ee0704008903cfcbcd9719cef6f5eb020eefaef0f4e4070400892bcbb0cdd908dbf08fc5020fa3bdb2ece0070400890485bcd9cf32cbf5abc30210bfe8f8d4d10704008903ecc4c8fb19d4dbf4ff0211a885fcc4c70704008900000000000000000000000000000000000000000000000000000000000000000000000001ce9697f101038c8986a7dad9099b8092e4a707050089040707005288fe953aab9fd10235ceb1caa2b2fba30192818783baa394070400891396dad19dad12aefdf999890203db868af2f0d60a8ddfc6c3ce07040089040707000407070001b4db89e10104fdab8cf5aad60c839d9ce3e407050089040742bbd5b3f14c96f4a3fd020fcdeba6a2da0704008908f08594e740d4cad0fb02108fa3c4c182070400893e86acf8994ba5ec98850211d3cc9f9bfb070400890000000000000000000000000000000004070000000000000000000000000000000003c600
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk9 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,3,true⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk8 (.nil))
      400 745 0x3fcfa7dab2bcf50cdcd4def0bfb1020282b2ada4fb95b9bf06fdf3b1b79ca0c51ceaf9ab8995c6070400892280a4d096c10183e1ddb1fe8d0208f4bfabc7f5cfc61ee9bfb9a5e2ef7fa38a8dcdae07040089000008a7bba4fcdd01d4d8d498f90227a9f2b4bfc7be018886c6cde9c804b1e19fb4e707040089000021fae9adc923a8f785f5024a949e9fb6edfe019bce91a6d5cb0704008907ed99c9b4d706a9d196d7ab0202b1c9c79b97cd05819aacc1a4070400890000000013e2c3ff9516fcbdecd10201f2cea8a5cc9205f5b68794b8070400891fe0f3b2e119afadddad020298bcd9afefdf06c2f398f6c50704008924f584e89b1ab3b19b9f0202c0e582f58bf806e9d1e1e7cc0704008913ce89a9c703f681eedb020389e995edc9ee07b78ef3c9d907040089040729b4b3948b1ba6babdcf0204b484c1bdb9b9099fc6a8f0800704008900000000000000000000000000000000000000000000000000007bc1ed9b0196bcdc9f024f8befdde5d9d701a5fbc4d7d9ba07040089048e8fc699c5699cdaebc10202c6c784c98eeb05ad9db9ed9a070400890000000011f886b1e10e88e2f0ad020ac2b2bea6b30704008925fbf4abf707cbfdd5cb020aeec1c8ede00704008928e9d0918912d2d883b5020bf2eee8c3e60704008917e1d9cbcd19dbbbc2a9020ccb8cfdd2c00704008929e3b9c6831da8cedae7020cf79c8899ed07040089339acaf9b529d7cdb1f1020dfbc9a7eff40704008912b7be8ad903d7f2e8c5020ed3e7bcfecd070400890bf28ceed30cedfde2f7020fd894dcd4d40704008914d1a8abbb23c8f9d5bf021188d186f2870704008918beb7cebf19ee81c2f30211e0ef9c80e1070400892eb385e0ed13e1afc6c902128cfea6c88e0704008905bdeb9cd12b82cf85dd0212e59cbbd6e80704008908a299a0e7218ca9ecfb021391abc69e940704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e600
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk10 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,4,false⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 405 0x12a9c5f6e6d78686ed3fb2a9a1f4c1f2990285e0a6a0d4da9f0704008937a59dc0b3e53ae5f1d0b0e10265fdbce8d0ff91ef02e0e5fbf4acf9b50bb0dadabba0d6070400890000040700000018d6bfcb93d1a355aed8c2a19702e0bcd4dbe107040089000001a0b0baab0180c08def020788c4b2819fe0cc18b999c8d7abfd64f8c8c4f0e00704008906fdeef68edf089dd0dac293021f988c9087ecb26bf2beda948a03bdbffad38a070400890000229abcf58315f499a9e70238e0c7d9f3e3e07b90b3b683db0704008905868af6f1dd08c5bbfac9f90201e9ee9490e4a203fbadf3a28c0704008900000000158ee9f3c713a588dcdb0201bffbd1f2a7d604d7a7bafdd90704008903b88a928b089ca299cf0201ddf692f090850594cdeae5b70704008918a6c5d7c922ff8ecff50201fde98ffeec9905b3a182d9a6070400890b81d9afad18e6d8e5890202b7cdc7f4fefb05f0c7b2c1850704008914b6cef2971393b6c2eb020385a1f8aba2e606ccc0fa9cd207040089000000000000000000000000000000000000000000000000039200
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk11 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 630 0x4070497b6dcaaea9509ebfbc4efdbd10201dd93ce88c2dfa304daa588acff94070400890407070058eea3b3e311e2edbdc7020ffd8cd4b6fb0704008938c4bac8d50ba7a5a8910207b7869ff69fc107040089000001ad020000040701ac0402000024fc9f98b707b2b9b88b0213f1b5dab48e070400894cd2bb8ab10faa8be8bd0214c4e79bb3d10704008935b3b898cf46c4dfc6c30216befbdeb29a0704008929fb9eaaeb30a682c5af0217e5dee0b1a0070400891df0d8aac505fcf888c10218b990a1b0e4070400895fe6d6f8c362fc8aaba7021ab3a4e4afad070400890000000000000000000000000000000000000000000000000000000004070700040707000407040700000407000035d39295e10114c586f8f6d631cdb4ffe4070500890000000004077904010000028df0f2a7011dd8d5d9a18507050089000063020000040762044f02030000000004075d0401000001d48aa0f301ecd8a097022690f4d0b48f0704008904070800000004074d04010000000000000000000000000000000000000000000001f6b795038ad4d10204faedc9bf97d7fa0ae1a8a5f9f2940704008937febce193d93d96d4a59dc5020bfd9ea8d29dec19feac8a898407040089000004070000510200000407500443020300004d02000004074c044302030000000000000000000006d1a6d505aff6910207ebf89b81e9a7d210bad0978ea8af0704008919dcd9d4b99727c6c9f1f1eb02118284e082b7fb23daa7ac8dae07040089000076ddf795cd01ad84c4e4a90224f597ed95c34dbb92c9d2070400890000450200000407440402000004070080000000000407430401000000000000000000000000000000000000000004f300
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk12 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk11 (.nil))
      400 504 0x3f387f10290bffd0227eac3b2b3d7ba896099b68ad1acb5070400890407000008a5d488d7c90ec2bc92d7f50203dcdab190a0ad08ffa593d09407040089000004070000000001acd5aac101bcaad28d020f91aa96bbd307040089000018c5020000040718c4040ca302010004070ca2040299020500000000040703ad040100000407008000000000040702f50401bf020100040701ba0401ad0204000001eb020000040701ea0401df0203000000000000040701db0401000001cf020000040701ce04020000000001c5020000040701c4047f020300005495c79901ddf39b85021eae9bdbbe8d07040089040708006f9ad0bd012284cdd6bcf20705008900000000040701870401000069b888917bcfbb9d0223f9f0bb9bf10704008904070800730200000407720402000029f5f1d13bd3a6dd0213bcfdfa95e4a2fa0704008904070080040708000407080063020000040762046102030000000000000000000000000000000000000000000000000000000000000000000000000000000078de869cf1ecba9561c7b0b4f29783d1021199bfa8c2ba8cbcaa3399a4d4f2bbe9b80704008907a892aab8fde50786ddd5aadae10201a7d185b2edbeba03f3809088bfe8070400890407070044eeac8bb5328bf8abf1020ce1e6c6eeca25ffb4a09807040089040707000407070000000000000003f500
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk13 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 446 0x19ba992eb01cbe09daf0204ed8dc1f09cabc50704008908bbb5aac8c31fccbd89dba70215aee3b691d207040089040708000407080001a1b1c6c376cfc1a70219d9b395aabf0704008904070800018ab1f28f011ce7cad4ee9807050089000003b3020000040703b20401df020100040701d90401b50205000003910200000407039004020000000002f5020000040702f40401bf020100040701ba0401ad0205000001a6fffdd54cc999910215f9c8e4db889d07040089040700000000040702990401000004070080000000000407028d0401000001b2b5ceab01a599c2ef0210be98dd87ed86f3070400890407008004070800040708007ed2ab8b6fd688cf022d80f58cfdca0704008900000000040701c30401000059aaba9f0135aea0f38891070500890407080076c395d301999c9df70239e786b2fdd40704008904070800000004070199040100000407008000000000040701970401000000000407018f040100000189c4fba301c898ff8702439cf0ccc9df0704008904070800018702000004070186047f02030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bb00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk14 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,2,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 410 0x3594fae901a7a7e295022688e7a6be82dd9a71a98ce6d3b4d0070400891283e7de8cf9148acc82c5e50202f383e5aca0ea08d0baf58fc00704008904070700040707000ef9dad951aa90c502329cc7f0adc7de840188e3c999bdb8a90704008914fab692dfd10d9f85d8a4dd0203bd828789e1c609bbfada8a8c07040089040707000407070001bab6ace74cba94fb0201db9dffefe299aa0491bcafffb7f00704008901fc87d2d9e905e58aa091950204d586d8929f8d0ba1f880abf407040089000044b5fec5c748b891dadb020cd8c4c9ddee1ed3b48dd907040089000001a1b59b9d0106c8f5a9848cee0ea0aea0cea407050089299280f6bf29a3c0daf30210b4a0acc0e10704008926b7fd99e949e4cda5950210f98682f2e207040089040700000000000000000000000011b986c301a095b1a70203eed0fee2ffd1fc088df5bebcec9b0704008915e8dfcb90f10cea91ba98fd0208b18bd1f9b7f611cbddd5f6a30704008900003be5efb08b4385a3f9cf021296daab9db92692a2a48007040089000000000000000000000000000000000000039700
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk15 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,2,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk14 (.nil))
      400 651 0x38a69c9759ccd0eb02569e85f8bceed1019bbbc9e7cef70704008904e2addfd1c90ab9c6aad9f50202e485b98bb3b10581f0ca89cb070400890000000004070c8ef5def11fe6ba92fd020be589c8e6c80704008906b5cfc79f14ef95f4d3020c8eb3b5f1b8070400890fecc19af90395d9ebe5020d8ab0fd928907040089268bc58eed1b99fa9cc9020ddd84d7a7e9070400890cfbe0b0af1ffc9ca3a3020ed9829ec8ba0704008915beb987b72bbbe49b8b020ffea9d2f3fb0704008927a997a1cf0110d0fdad89ea0705008906f6c5c59114fc93f49d0210faa79a94cc070400890196c685c527b3e6e7c10211ccfaf4aaad070400891fd9c5f2d306abc196f70211f6a4e1b59d070400892cb8d6b2c712d794a3db0212c8f8bbcafe0704008913bfc1d8a903f38d91d50214ea9db797900704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a5f1e99d6fc293b9026ca0f7d5e8c5a60285b9e786e6cc070400890407000000001ff6fc94fd1dd2a394990204acd890fcf9d90704008904070080000000000407058d040100001e9393a8ef0683eaa1e3020bd1fc87fe9f070400890eeec998b902fcc1eba5020c82e4e39fb607040089040722f0deaac329eea2ada7020df6f0abc5ad0704008908b88aa5ed01d88287c9020ea7d986e6c5070400891bd5cb85db1ce599aadf020fba9398ca8c0704008932ed97daf715e6a3c0cb02109be4cf8cbb0704008915f996a79d27a393f9b90211ae9ee0f082070400891ea9e5c3b50688adf3f10212f1c1cdf4e107040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058800
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk16 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk12 (.cons blk13 (.cons blk15 (.nil))))
      400 734 0x1f1c0dbfce08395e706c3bda5fbd6c98b1af9dc888f96ed07040089029fe987a5d0f502a2e6d9e1e3b10208a9faabfbd88dbf1ce7d0e0dfe4c576faacb4d1c607040089000041eaf29ac1048ff392da8d0224e0f49bc4fbc67f94b88c9eef048d85f891ae0704008900001f9ae1f0830f8ef4ece70201ad9dd9f4f99904d7a58394b6070400891cc5fdcbd917badbd5c50201e2e0d890f7ac05c3f5d4da960704008918d6fbaa9504f7e5bbd102028692cb86d0f3068cabb5de810704008921ecf5cb9706e2cadbeb0202abe9e885e3d606b0c6a69ff7070400890dfcf5b2b326a5cfe3d70202f08baf81efb406f8fc87a3e2070400890397c999891ba1b2bbb50203cbeaacf8daa507e5ccd8e9c2070400890ab0e6d0c70af9dc99db02048f97fd98ccc208d29daaafa20704008900000000000000000000000000000000000000000000000000000000019de6db01cc9fdf021582afc7e8e49a9d2893e89e9c9ee707040089040700000393b391999b089e8987b89f0202e6abe5e0efa605accc83adba07040089000000001de1c2a0d725acf7dbab020bf4aecac7c90704008914dbbb95930ecdfc8fb7020cccd8d6ed820704008903d4af9d9d2090daa7b9020cf8eddcffde070400892d8ec68dab32f1cf95ef020dfdacefb7f3070400893391b3ab8714d8e0fa9b020ed5d6fbddab0704008918e0f1f8cd24ace7d3a9020fda968e95c0070400890bf6b6e1e50cecfb9ee102118aeaa6e0b1070400892dd391dde113cca784ad0211e394b385ea0704008931ec8187f31ef3adcb9702128fa9b998c6070400891fad85d38f06a2cdf7830212e7d3c5bdff070400890dfcc6d9b902e5daf8a5021393e8cbd0db0704008903e0b49b9515d7b7e8d10213ec92d7f69407040089098dedadbb0ca4ecc7bf0216a1a682f99a0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005db00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk17 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,3,false⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 500 0x2fde2d4c794c19503ca81858d8aa6d1020dd1ccecbeb2a0cdcc2f96eadbd0f6c09c01c2e6c582ce92b807040089040700000003a6b08ec4edf8930bb598cdfc86c72f91a7d6cab107040089000011e69e99d30c9084d8f70212aeceb9e1c7a63fc3ece6faee0286a8d5f3a60704008900000889d8b119b9c6bd020198c1dc98f4dc91d2048fcecce482becc1182c4c5a59ee30704008943efb9968b8d01a0c7e9e09be90205a194cb9d8193f71298e2f2f98e9d4b8fc9f3b1ee07040089000005b9aaf8f9f906949b8bdee502179af98cdf8fcc50a5ef8683de02cbc5d2e38907040089000011b8afaaf50989c185b10232e8bae3f2c78d5bceacd6ac8f0704008905c49ebed2ab018dd2f2f6ef0201d1b2a5898fa202f9bfcfb9e0070400890000000017c39ddcbd0ff0a8a5d90235b9d49cfa8cbd01818b9ff8d2990704008905dae3deadd1068efdec82dd0201b8d292c5ad8503bdf6d8a08c070400890000000004e7b28aad17a79bc2890201a590c4f9e0ab03ebc688e4a90704008915bcbffa9f09f0ddfbd30201bceee6d1b5cc0482ade186b8070400890498eaa9db0c81b7cedf0201e7eee8a3fd9a04affd91cad507040089040706979caccf0cb4a882c30202cc8b8fe299b505b8eba397ac070400890000000000000000000000000000000000000000000000000000000003f100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk18 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 479 0x7ba86ceedbedeeff319e4c0b3b290b3a76abbf1929185d10704008910e98388d3b30d84c9eb89970229bdc0b7c5af9beb018fc081c092c9a004d0c28ebab3e2070400890000019486d7919501bf8ae8bed10201e6ecaa88b8a3a8069ecd9faebf8a19e1bae8dcdd070400890000000a84bfdeeae0ed22dbd5cbc499018fac86c89f0704008900002ea480d90102eebad8a5beddf509f3dfe5ab9adc28f2c9bb99cc0705008902baf9d290e902c8adc7cc95020cd1ab9ae6e2fc2bdb8ec7fbce01b4beb3ef990704008900000ca494b2ff013bb4bfb4d9b401cdc3b8e39f070500890ea3acd2ed0bffb2c8c90219e796c69beadf46a3f193d3e90704008901dfc6b2d9c10294a0fea58d025992cf8ad8b601f2e3dce99c07040089000000000ca195d6f90159f3b2f68caa028bceca9888070500890aa2e6c3a30166e9bca8f6eb02988480efb6070500890ef3aaa8ab0989b5a4ef027e9df3d2c08a02b0eeee9e85070400890dd3edfecd0befbfd1a90241abeea7d3819b018de1a9f29c890704008905c4bed5adf1018dd9aad5fd02019dd8fdb6dcd202d68f92a4910704008900000b8ca0acdf0badfcf4930201b4e5ccf298e502fbafb6aa9c070400890000000000000000000000000000000000000000000000000000000003dc00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk19 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 562 0x2a9bf9fd08b8e5990213f4ebf1a38786d9308bd98aa99890070400890407000004a483dca69d03c1f7b494b9020193d89c80ae8202e4d7bcb1820704008900000cf396f2e70db7f296fb0203a1aeb585a7070400890f91c5f1f50103ceedbf87b507050089040704a1d2f9b10bdae4cbbd02048bc1ccb4d107040089098fa9ff9505b8d7ccd10204a9ebd38ba60704008900000407770401000011ade9b1bd11f99ed6d90204e6bfe0b8d00704008902e1f9abdb04968188df0203a2a08f8bcafa0704008904070800000000000000000000000000000000000000000000000000000000000000268dc4f11af680fd0256918488a9838801baeedba19ea3070400890407000009c68ec0ab0a86d58cef020487bbfab0aa07040089040711ffcafae10fe88aa5ad0202b3d6c7a5eec5070400890407080009af86d8cf0e8b969ec30204edc9bfdbac0704008912efbbb9a107ec9bb1ed0204fecbe0cd98070400890ba0b7d8c70ebbb9d1db0205b1d2c3a2d907040089000000000000000000000000000000000000000000002beaf4ff2faf97b3027aadf5fa9ab88e0280e0ae88e9d80704008903a797cf96c504eac9cbc4c1020289ba899adcd904ad829ff4e407040089000004070a9c8e998d06c8d2d1e902058bc8afbadc070400890debf5a7ad0105b1a7acabc207050089048a9ea0b712f4c5a08b02039484b4b6d7c407040089040700800000000004074f040100000000000000000000000000000000040700000000000000000000000004af00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk20 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk19 (.nil))
      400 493 0x8add28d14fcb6e90209e4becb86addae812d8e8a4b2ad920704008945abeff5bde10def96b18cad0221ecf788a792ee40d5eb8dfab307040089000004070000000004070aeec2acb102968da2bd0201daa1ff8c8bf50704008904070800078fcfe4ff0cf197c7b30203b8f9f3b0c60704008904ce98bfe903e4e0b395020282bba6a0b5f407040089040708000bebccf7f7059deaf1cb0203e9a0bbdd97070400890dabd3edc30e90b1fca7020481b3dff3bf070400890ccd9197e10dfdbe9ead0204a5d0d694fc070400890bb5989fd90592f9f9c50204d5f79ec1cd070400890999bdd2c10104ee8ac2d88407050089068ce492930104fa9494e3990705008900000407018d040100000bf8b6d89901059eb18b84d60705008907f2f3a2c90d858586f50205b6c4af9af0070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ccc879d05dc81b90209b5a9d38cfdd9c91c83f980a6d2a70704008903f284dc93ed63cddf9dc9025be3b9f4e6d902919994c9d707040089040707000407070021efcccd2db08fa9020cb695c090e1bff621ead5e58fd8ae0704008903f4fcf1a4a56498fd87a1026e8a9098eac502abe58e92ba0704008904070700040707000000000000000000000003ea00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk21 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],89,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 492 0x13c594d9010787acc6e2ea9bac09a8868182b5830705008946cc9cb987e344c2809581c7021d91f981e3999b26b9fed9b7c407040089000002f4e292d0fd02f6829790990278a886f3bea7019ee1dc9eec070400890000000008b6ce87db0baafcb4df0203d19bdfcab0070400890aa2c181e306f0c3b3c70202ffcebe95a6d607040089040708000aacb8d1fb01048ec69ae6b5070500890a9ae39be506eefdb8e1020498e2cfaafa070400890bbad699bb078efaebbf0203d1f0a3d1c4870704008900000000040703ef040100000bc3d4b7cf04dbf8f1c30204b7b7ecf8f6070400890be1b4b5d304e1f2bdf70204cbf0d6829d0704008904f3e2a2f9010593b7c5e2f6070500890a8c9db8ad0105a7f0aeec9d070500890a97a1968f0105c6c5ccba98070500890a8fcee5f50105d0e280feec0705008907ab9d94ab010683f087d68e0705008907aec0c6d503f1a88e9102068e8cbc9ad4070400890a8ecc9df30106ace1d9e8dd070500890ae8d2ef810be896fccd0206cbb6f7b6ca07040089058d89dda10106dfefe0c0800705008908acfca8ab06bfb5d4ef0209b98dc9f6d1bc070400890407080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e900
      (by decide) ⟨44, rfl⟩ (by decide +kernel)
  have blk22 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 540 0xdc8f7e4c89682eadf2ef8edfb8486ffa301c1eae2f7efdad5070400890fd2ebe2defdad0390c8e0c69989023bf2bcebff99a8f201cf99ee94de8bab06d7c5cf8fb5f207040089000016e8a0a4c39912f982829785020288ae9de3f6e4b50792c5ff9ef1a21dc098dffba007040089000001f09d86ccd53085e7dc9102098eeac48bd4e81fc4cdf9b2ca01829ba4f99d07040089000008fb8ce7e10695e4cead021cb9b2aab5ec9c2486eaf087a10704008971d2b0a0bf5ce390ecf302759ceee888e60194c888d186070400890000000004a9bfd789059f88b1b5021acbf0d3c7c4bf32e6f7d8f99d070400897f94d4e5cd02e6939394a9025beeccc1e1ba01afc097f3f7070400890000000005cf8ee09103a880e39d0214ebe28cc9e1f43e85a184d8ba07040089040707000ab0c1a8c7014aaad6b1b7c601cab8a796f70705008904e5e8fe8109dbbfbfcd0221c586dcece3f05180909f84930704008973f8b382af0180a0eecda3025ba191e2e79d01dcb386d8df07040089000006d0e2e7e907f2a6eb95022f9ed993f68b9766bea0f0d2bd070400890287f1cbfebd0397b1959fd9027280f39086f001f7ab95fbd007040089000003b5e8bec902efdfc2f5023ca4aac3f59ba27ebfd2f9c3b90704008902e383fccbd303d181de9bf7020182dae8dfcebf0292a3a59ec2070400890000040704070000000000000000000000000000000000000000000000000000000000000000049900
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk23 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 422 0x3e79986b504cf9beaf10212baeed5c69f871df4b895f9e10704008901b3b4838da923f0e782d5023fe2bbef978767a9a1e7eb070400890000000077d6b09d0485dba6b9020ca2ccd3d9e28024c3a2d8b4de070400890407070002808ff9d504a180b591020edbe9a184e3ac288ab4b9a5af070400890407070003b4e5fccd57adffa90213dfbf82d4d5a42fd890faacf70704008946aff9c0a301c79ef9c0870235dd95d0caa90181e181c2bb070400890000000005ccdfc09506a1dc99d1021be7fcba8991c33cabaa9a98810704008902cfada9e8d902d8e98daec502438fc4afaeec0191cfa1ac8407040089000002a2f2f7f50383aedeb10223bf80d0d3a5d64abceeb7f5fd0704008901b9c2d8a2f702d9dbcda0cb024cfaa887af9b01a1bdc195ce07040089000004070187c881c502e4a693c1023586a5a0c3e7ef5fd1d3b1d0d107040089040707006c92f2fd15d0ca99023d92aead9b8dca6b9af7ed8ac70704008955daaba3ab02a6f28dd3ef026e97eabbea8b01c19a80e8e007040089000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk24 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk23 (.nil))
      400 511 0x407534e0004075d5100000407755604070199580000040701f3600000040704bd6c00040706d078040706a9018100040705f9019b0000040704b501ff31008300078dd083b7ccc2cb18cae7f09aa49f65c1a4d3b6d907040089000001a5c7fdbb02a9b6f3bf0209d3a89edbe9c3e521b1c2c7d5f0b10189edc09fd6870704008922f4dce7cd06fddfaea90235c0f7bb88b9a401b98dcdda969405fca7d5bec00704008900000000040700000003969a8df8fdfd8cdb0afd9fc1c5919bef2daaa7a3a1cb890704008909b7d28497eb0a86c38ff4af0211d4ceb783b1a0b13d8cbfe0fab4cf01fca38bb1aefc07040089000020e3b0b59d1da2f0e7b90262a4db8ee085b402d482bb9ae7e40afbf9d3b8f00704008900000004a2f2f8fdf3c50ee3fcacf5913d8481b9a7070400890000168dc8b50123ace9e190f1ebaa7aa5b9fcffcefc03f8f9ceadb4870705008920feafceac8517c1f2f9fc8102019c83cbc48e88ea049be2f480b0c311b4decaaada0704008900000190e4a58d91018cfabec49d0205b0cf99debee812ce9feaab884cecb0eccc07040089000001f8ddbbad02faf79f89021587ca89d0d78b159ce6f0c185070400893c9ed1aff335998ca3970256e3c6fcb6dc57bb81fea207040089000000000000000000000000000003fc00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk25 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],89,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 418 0x69fff9baf12fdedebefd0227fe82c9d8a30704008950ebcec9e95fe4fbf595022bbfebef80bd0704008966cd92c89549ccf6c1d1022da0e0c1d4ca0704008918ccb7dfcf39fffdf9c3022e919aeafed1070400891df0bba69b55ccaba19f022ff28fbdd2de070400897ff8dcb3cd19cbac8aa90230e2c9e6fce5070400896c92f3cad93095dda8c50232c3beb9d0f2070400895d8bd6beb7629ecaa68b0238d6d6daf7a0070400894d8a9dbcc379c9ebbfa7023ab7cbadcbad070400897899abdbc167d4c1df8d023d88faa9c9c1070400895eccfdb9fb7d8ab1f1ff023df9b4d2f3c7070400894ebaa8b7e55fa7f4a4e10242abd8a1c5e80704008924feebcc9f5782b4f5d302439c92caefef070400896bb5ff999d7fd2cbebb90245edc1c6ee820704008951bea2c4a310a686f4870248bef0c2ec96070400892afdde938f589be5b783024a9fe595c0a30704008928dcdee38d72a79293e9024cf19491beb70704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨44, rfl⟩ (by decide +kernel)
  have blk26 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk25 (.nil))
      400 513 0xabb8eeb0cdad7af0216dcaced86a294fa4ecda98095d6f402c4c7c288fab307040089129ecbe7fe9f098da183f7d30264a4e980d488e002daf8baea87810b98c3fb94dc07040089000053a09cef8358f1edf1e70203baceb181f6d60bfb99c59ede31b2afd3b6070400890000019986c59703c7a0bdeb0209beb8f59acd8c0dd2cefdb5f707040089000000000183eed7af03c3828ea3020994f4e2e3e4e7139d98d9e283070400894392d084cb4cbb93c48f021fd3e492a6b042b68cf1e507040089000000007aa2d5fb0107f1d6aa8bfa9417bdc5b8eafe070500890407070003db91d98f0487d5f5830209bb8383ced4aa19e28dd8e991070400890407070001ade0b4f701f789a2cb020cd8e4e7b285fe1ed481f9d9a90704008960fceb97d9638281d1c50222c4f8fcbbef53b4fff7a907040089000003e9e8c0cf01cc8ff2c30211f0bcddff8cd926e4e9dda2e30704008918bfd78cdb01b885f1d5df022b92f6b1b2ea5dcdf8949e0704008900005ab88fef02d0c980e30216e8aebbb982f02feffce3c79f070400890184f5c8d0954cacaef9d10231bc83c7bfc967e6f0b19407040089000069c9ccdf7fa3a893021ae0e4e4838c98338ef0a6a0c1070400894fabdaada376db8bd98702388ec4bc97f36b99ede5bb07040089000000840000000000000000000000000000000000000000000000000000000003fe00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk27 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 509 0xeebdab119b7eec302fbf8bd0dc88ccf0401c2a5f9f5bf8a97f805a094cbe9bec5d815d7afeee0fdfc0704008908ecebb0dbf709ca9888fdcb0208b9a5dacef2f9cf1d9cd8f7e0c1b478d5b9c596ce070400890000002f80d3f0fd88ff01a2ceb083b0c3059fb79d81b5070400890000028487fdaf01e989d9a3020db4c3f2a78bf68c2eb2a29cdddcfe01bfc7a68ba3f1070400890883f294fcd304e8a2df81f7023b97e4c8cf9f8b01cce08fe6bbc006cdb697f9c20704008900003cd5eed1b944dbda98a5020296918de78dc807c298cbb7c90704008945f9ab859b2aa3f7b89f0202ec8ca0e9d4bb08f0d89bc6cc0704008910c5fffe8f11ba9de8830203a4f7f199bba909e582d0fba3070400890e90f9c5b53bb4a995f10203e1b9e0c4bf8c0a9f97ebd5cf070400892b83b48ac916e08ed0f50204cf8ab7d9a9f60b93c2a18aa6070400892e94e88fab25c383d3ef0205e2b6ef96df8c0cc281f199aa070400890cd9a387c502c58781c10206cecf9c90a6c60df0c1c1a8ad070400892df3f9c8f317a9e9aa970207c0abb295beba0eaad6dc82d80704008902de9ea28d3990ca8ee90208dabbb2bdf4ca0fd996ac91dc0704008911c392cbe12df8c3c8ad0209bc99f7d19e9610cdc0e1c6b307040089000000000000000000000000000000000000000000000000000000000000000000000000000003fa00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk28 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,5,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 411 0x38aea384c28dff0298a7e6f1dcb0b3020ceeadeda7a1fccfe52cbfc19cdea9b5f301b7dcf8d5cfe4d80704008931b08084b528e5deaab1020195d5cfe0d1ccb9f60485e382cea88fa010d9f3d99e998f070400890000000dcdcd88e1c889b12f89809ea8808d01c2adb6d3efab0704008900002780bdfd33b4e199021595fbe9868bdb94499f82ebb49ac402aeb5e2b7ae900704008907a7d1afcd02ffb0baa902019ea9f591c7d6b704a3dd8ea7fedd11d5cae4b1ae07040089000000000ca1f7c30985d4b10220dde6f098c7bfff719ebab18ca7df03d3c889ebe09b0705008906e08febff018caa99bd08bdd8bbe302e9f2e9a10401f6ae94e5caeec506d4a39485bdd31bbf88f3e4f80704008900003ea9aab50102cca6e2a9ff988608fdcba79898ea258ad7fcd3ac0705008901c5f6c1db03d3e2c8df0203a2b4e4c494fee10ba7bdc3c99bbf2ed8d8f1ec8c0704008901c3b095ebcf03b8bfe985c3020eb2adc4bc80ac31e5c7858a9e01cdccceced10704008900000000000000000001a7bea698849304c3b4f6a2c712d8b5aeb1070400890000039800
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk29 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk20 (.cons blk21 (.cons blk22 (.cons blk24 (.cons blk26 (.cons blk27 (.cons blk28 (.nil))))))))
      400 449 0x3f0ce95a4c9a763a99deddbbb020ab189f8d3d5dff88823f5f1fbabeab0890194a8eb9a9889d407040089004e979686d48cf681028ebbb48998c89d08dce0d2f0a39b0704008900002fe2cf9df712d7d6b2852bd0b5a1eb0ec5bcb5f90404ccd482909ed09f0ff4b7b4aaabc441d8bfcfe8be0704008900000407000000000002858bcc8783e0d6e107879dddcc9ae9fd1d91bce9d7c9bb0704008903ed8d8fc5b10ba6d2ec96bd020bad839ff094e19b27a2d7acc5dff101a293aadd8b9a0704008900003bc3d4e0e71ac7b8c0fb023f96ac8b91bada01dac6b0ddf0920786b38fb5820704008900000002dfc2f0bdeb8f09c089fae093279d9cdde507040089000000000000000004070017dde092888a9ceb528cfd83d6e1bf02d2fff3ddd1b90704008900001df6e7809b0180c3a8bb9f02018489dedcbfecd803c8f4dcb989da0edecda78095070400890000058eebd99103d7f9b89d0201a6f6f7bcb9bae804c1be858bf78812d0b9fca0cc07040089018785bfd8ed6af6c1dec90205df83b99b9cd713eee5efb7fd5283a4d08e0704008900000000001ff9f4f2d6b56ec4f1e6c103c8b59bf7070400890000000000000000000000000000000003be00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk30 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 419 0x2a6f2c7010a83da90d5fdf0ca109ff6bed49cf70705008939d0a48fe0bb0bc3a0e9c6bf0211caf0b6d69aba1cbeff8998c90704008900002fe59699f7011eeadce8f9df31fad8e99907050089000001a5b7888b74bfe9cf02229d9baab7c20704008900000000040701870401000001a0e5fff301c6fe83970225de8cdbb2ac070400890407080001a5becddb74c1aadf022ba8bcdbc7a907040089040700800000000004077104010000019ccdb3eb019cb8a6af0233adcc8698f407040089040708000000000000000000000000000000000000000196dce7010eb5edcf8c89c0b6169ecfcda0bffc070500894fe4bcdebded43bedb97ffc90217aee0c9e296d924849fdddb98070400890000040700006ed9eec501cabefcc10228e0a3d5eaca070400890407080001d2bf8d9d01b1aeafb9022ee3e19bda8d07040089000067020000040766046102030000000000000000000000000184a49301f2f0b70212e8cdb9e0f2f4b91b8887ebc2819e0704008966ae8aa0cb70caaafe8f022ce0a9edc28140aebf89a60704008904070700040707000000000000000000000003a000
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk31 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 726 0x407128d99ecc7aad30b97f295fd82f7020495e3e6f5dba9c907fbe187bebfcc07040089000017c7e2a2c5c704db93d3dadb0208e087fb8a9ed810dbe98093bf0704008900002dbec387b92ab4d8caa50212f5d4caae9c070400893980a1dfbd2cdbb8a8d9021481fcf0ecff0704008941dad5e6931de69d92b70214c891848cb10704008934a4ac86a54d8aebf9a102169acdbdeac50704008917d6b2f58947aeba8fb50217a6f5e4a9a807040089289faeb69b3a82c6eb9f0211acfba8b8f1fb0704008900000000040701a904010000040703e4f29b8f11b5899d83021c9eab91c3e5070400893097faeedd2af9e3def9021ce4bfa4e3960704008928f7fbf6814ae8af8fcd021df0e7cba1f9070400890cd6f7bcb71398d78a8b021eb6fbdec1aa07040089000000000000000000000000000000000000000000000000000000000000000000000000000000007fad8fc701a59f8cdb0214e3cf8580f60704008904070800018bba9bd91bf285c5020cf5ebf8f3e8c607040089000002bd020000040702bc0402b302030000000002ab020000040702aa040197025f261201b701803801c8010805010004070195040500000184ecf8cf01a6abeec30218cdb6eded92070400890000028d0200000407028c04018902010004070186044f020500000000040701d904010000000001d3020000040701d2046b0201000407690453020500006db6b8bb011fd9dee6c1f50705008904070800018c89f1e30124b1f3dba1e407050089000001a3020000040701a20461020300004bfe9abf019afc8ef3022b92bf9defd9070400890407080001a094ac9765f5c0eb022edeb0a293ca0704008904070800018502000004070184040200000000018302000004070182046b020300007d02000004077c040200003caf81a774f3c7bb0236ada8f0d59607040089040708000000000000000000000000000000000000000000000000000000000000000000000000000000000005d300
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
  have blk32 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 464 0x4070407000018dad5f9f4810c90b7b5adcd02079be2aabbcf9e0f92b387a2e707040089000049c4c8cebf010fd48b9ed2b320eda6a2f10705008900000196a881910183c1a89d0210dd83fdb0d707040089040700800000000004070ecb0407a9020100040707a50443020400007afd8391019fedfa9d02148f9ea0bba007040089040708000180f790e95db5c0950216c6fbecd4ff07040089000002e5020000040702e40401b3020100040701b20404000001a386c0c9018687b4f50217e9c1bc9ad6070400890407008000000000040702b904019d0201000407019c044f0204000001f7020000040701f60401ef0203000000000000040701ed047f020100040776045302040000699efab158d788bd021ed981e8af92070400890407080068da9fd501239e929b9bc307050089000001b3020000040701b204610203000056bd9c9954f6dc850217feedfcf897e2aa0704008904070080040708000407080004070080040700800407080004070800018d0200000407018c046b02030000000004070185040100000190aff3b13ed8b5bd0234d0d0c8cd80070400890407080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cd00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk33 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 454 0x2d9de5810182e4aacd020ba3fbbe8b888b070400890000000004070adb0401000000000000040708b904049d0201000407049c040300000000040706fd04010000000005ff020000040705fe040385020401e26902c03b0606050100040702ff044f0206000003cd020000040703cc0403af0203000000000000040703ad0401df020100040701d60453020400000183989aa775c59cbb020bd1d592e2e6bbcd0704008904070080040708000407080054e786876ca1e59b021fe2eddb88da070400890000028d0200000407028c040189020100040701860461020500000f9eb6973ff5a2eb0215d185edabd6e2dd070400890407008004070800040708000407008004070080040708000407080001c3020000040701c2040200000407008000000000040701bf0401000071e4d8ad7287dc8902269f83add2adeb07040089040700000000040701b504010000000001b3020000040701b204020000040700800407040708000407080001a5020000040701a4047f0203000000000407018d040100005f8ed8d30144aadeeaa9c60705008904070800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c300
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk34 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk30 (.cons blk31 (.cons blk32 (.cons blk33 (.nil)))))
      400 403 0x407040700000895a4cb9a8f16c1c992b28302068ec0d0a9dfdc0b82dba2ebd20704008900000407000000000184a5f8e757a9fcfb0204fc9d88c3c9bae80704008904070407080004070800000000000000000015cbd0f4b8d4d309e8b583ef92f70206b4def2eef7e6c30bc7d2dfa7c5f107040089040707000407040707000407070002e29ca302e7b4870208a6a78d8ba4f5e60ec6d68cb6eea10704008905b9c7aafdb50dc9f9a685f1020efb9298dbf08b1a9e87ad8bfe0704008900003fb4fc82b3509cb7b9d7021afcd0e5d4fb2fa5f6efc807040089000001ad020000040701ac04020000000001a7020000040701a604590201a30a370189572d73018108050100040753044f02060000018f0200000407018e0453020300006bf7cfdd66dfaff90224ddafdd9fcd07040089040708007702000004077604610203000001c2f4d4e54fc7ede10231feb4ca92850704008904070800040700800407080004070800000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk35 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],89,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0x6f8ce9fd67b0b599021ca7c99af5f607040089000005d7020000040705d60402ef020100040702eb0461020500007a9d99ad4ec6c5890213a39ddddf95e38f0704008904070080040708000407080076a693fd17d4b7990216d1d69e9bf5be9b0704008904070080040708000407080076fdd8fd68fa98990225e6a09ff6f607040089000002db020000040702da0401b3023a4e038f22413f200108050100040701ad046b0206000002bd020000040702bc0402b702030000000002b5020000040702b404019d0201000407019a04040000040700800407040708000407080031abefcd768a96a9022db599eb9ca607040089000000000407028b04018902010004070185047f0204000001d5020000040701d40401830203000032a2e285258dda81023cf1bea2f9ae07040089040708000407040704070800040708005986c2d57e82da910244becffdc3a707040089040708000000040701ab0401000001a9020000040701a804019d02030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨44, rfl⟩ (by decide +kernel)
  have blk36 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨47,2,true⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x28ddede7b1128ae893bd020dfcc9dbe9800704008902e693a19347d0d3b7020ab3db86eb8cc30704008900000000040708af0401000011b7fedec30db6b8aba70210a38a95d6ca070400891acb85b2a71998d8d4bb0210f79ccae3cd0704008926ceba89a51bccc9cca10211a1a5e5aa8e07040089068790a5e928fb98e9950211f5b89ab791070400890bb58ea28f2a84b2828302129fc1b4fdd20704008913e78bde9317eb8d90b70212f3d3ea8ad50704008909e683969d1fe2f79ab902159a94a3f89f0704008904988293a16b9a83ed0215eea6d985a2070400891bf8caeb8b19bbb3accf0216ecc2a8d8e6070400891696e2bd890eafe5f1b5021796cbc39fa8070400891dd8e2bc9723e0a3eeeb0218e8f9c7ffef070400891cfca7ac9523cde4ebd102199382e2c6b0070400891888bacdff04e88bdcb3021a919eb299f5070400891caeb3b4c10fce8fd68d021b8fba81edb907040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
  have blk37 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,2,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 417 0x1399c5e3e714c1a5c7fb020faaea81f8fa070400890ff88cd78b039882c4cf020ff1c68ea09d0704008916b1a682a504bd87cda10211e988b9a9d7070400891bb6e4d4c91693f8c4f50212afe4c5d0fa0704008904f7b29bc309a995eca7021399eed88bee070400891a938daaf126c8fed6fd0213bd9cde9fc00704008911d79cdaaf03c4d2c5a30214ee82fd81d70704008922a49da3dd28999bbbf9021591b18395a8070400891dc2e8e6d70e9ed3fbab0215fbbb95d09d07040089248dc385e928c7efe9950216e5c5a88b91070400891781d0a8ad1dcde6d6890217aca1b4b2b4070400891a88e9f6a7059baee4bb021896abc6eda80704008913aff8cbb903effec2a5021980b5d9a89c070400897c9ec7cf21c4b5a9c30219a3e3dfbbee070400890cbdfd8ae50aeabeb5e1021ad4c9fe9e85070400892790dedc9b2995a8c79f021af7f884b1d6070400891c97a2f19f05d1ba96d3021bbed490d8f90704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
  have blk38 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨41,2,true⟩],127,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 416 0x1d95f5f7ed05eae4b1c902109ed195d5bd0704008915cfb7bbb11b8add97bd0210df8a8c96db070400890985dbb8bb01e7c5bebf0211bfdfbdf8c90704008902f4c9d89917abe0ea850211dffbf99998070400890bf0d8878720dcbae69b0213818aa1bca4070400891582a3f6e522c6b0afe10213a1a6dcdcf3070400891df0c1cdef1593888ee3021481fc8ebee00704008916dda09ad104c5ecebdd0214e2d1c0a0ce0704008920d0fe8cb515d9c7b4f10215a38ab6e1ec0704008917cddfbcbf04dcacd8f3021683dfe8c3d9070400890eabb9f1a102ef8bc9ed0216e4b59aa5c7070400891da2cd82a71ccec7f2bb021784d1d5c696070400891bf7eee4ad14e1aae0890218a5dffde9a20704008917f4e8c8d313faa9c0f70218c5fcb989f1070400891e95a6e8f71ce5c0a0cb021986b5afcb8f0704008911d4faedd503c498c9910219a6d1eaebde070400890d9f949ec120ffad9e8d021ae7fcceafb9070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
  have blk39 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],211,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 425 0x5faac1af1388c0a3027d83bbc9a8d70704008900000000040703c50401e3020100040701e20401df020400002cddf9875ecec89b02018bcaacd0b2a4070400890407080048dfd28f23fbd683020190ce8cae96c0070400890000038b0200000407038a040200004ccaf09f0fa8c9d3020193949f8e9ae707040089040708004584ddd70de7acab020198a98ab0c7e60704008900000000040702f90401000002eb020000040702ea04020000040700800407008004070800040708002cf092df499cee930201b0d3eca0eacc070400890407080002c9020000040702c80402870203000043fa97f763a181cb0201c1f0c483a3c6070400890407080038d6d6ef20e0a3e30201cae5a9eee3e007040089000002b7020000040702b6040200002ba1eebb0101cde7a4fee6e3070500890407080002ad020000040702ac0402990203000002a9020000040702a80402000050a7cc9f65dda5d30201e0aef08ef7b0070400890407008000000000040702a504010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a600
      (by decide) ⟨105, rfl⟩ (by decide +kernel)
  have blk40 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk39 (.nil))
      400 403 0x30b29c8f5fac9c830245b9b7acd8c0070400890000000004070dab0402c323266f681d034108050100040706d50401a302040000439f9383014ae9abbf90b20705008900000000040709c50404e5020100040704e20401a7020400002d9e898b014ec297ef9cf8070500890407080033bb8faf4ac5baa302549ce8ed8ad707040089040708003ad493ef61b380e3025a918b91e5ce070400890407008000000000040705dd0402ef020100040702ee0403000019ccb8bf5ae4d4f3025c92efdfc6ec07040089040708002bd0e5c71e92a6db0266c6c3cfe2f607040089000004c9020000040704c80402a5020100040702a404040000578e84db0168d9b3e28cfa07050089000004b7020000040704b60402a502214701cf356301c81f02080501000407029b0401c502060000040700800407008004070800040708002fc980f749e1eacb026fa38fddd3d8070400890000048902000004070488040287020100040702840401d302050000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
  have blk41 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk34 (.cons blk35 (.cons blk36 (.cons blk37 (.cons blk38 (.cons blk40 (.nil)))))))
      400 444 0x40704070000018f87e6c99f05cca598f6d30204edcf8ad89d9503e892909fc20704008900000407000000000407000026eb020000040726ea041fe90203000000001fe302000004071fe2040ff702010004070ff1040400001af102000004071af00417b702030000000017b1020000040717b0040bdb02010004070bd804019d02050000000000000000000000002acf8daefaf69ab331b4f8abb1f3a3d70207a5bff99a85f589bc15dae586c7ca94fe070400897c96f4b2fde37cbc97c9f9c702478ab6df96f2ac01d3cbd8c4ffce07040089040707000ed4a086c319d8bef3a7020ebd89f6f19307040089000000000000040707000407070004077ea4e18dc4b3028a88c2e8d1d7025de3d99cfaebb601ffb2f5dcbe910704008904070700288ec9cfbf10ade7a9f3020e9db1e9aab5070400890fbb9b99ed038bebebc9020ec0dfefbe8607040089189ddeb9d11ded838cdd020f87bbfbe5a9070400890000000000000000000000000407070004070700040704070000040700000000000077c294dd17f3d0f9020aafa4e3dddab3df070400890407008004070800040708000000000000000000000000000000000000000000000003b900
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk42 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],971,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x21b681853ce58d810211b0b8bebaccd307040089000009bd020000040709bc0407d1020300000000040709b30401000009ab020000040709aa0407df020300002aafb09d2cc5d6b902128cf69cb2a2c407040089040708000997020000040709960407f1020300000987020000040709860407f5020300000ea5928538fbaa810212f4ea98d2dbd30704008900000981020000040709800407fb020300004c83cbe533a3a8e1021391c88b91d6bc07040089040708000ed0abb526ffbbf102139b96efeafdfe070400890407080008eb020000040708ea0402000034a8f6cd40c8f1a90213d5a29cd09c94070400890407080008e1020000040708e0040899020300004bb5dbad0f8adf890214a3e384d09cc607040089040708000000040708d3040100002dbcb3a5098c8aa10214dfb8f3eafefc07040089000008c9020000040708c80402000024fd90ad2bbbd0890214e9baa991d7c6070400890407080008c1020000040708c00408bf020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa00
      (by decide) ⟨485, rfl⟩ (by decide +kernel)
  have blk43 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],859,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk42 (.nil))
      400 415 0x18d691a53b8590a1020dcdaccc82fcb307040089040700800000000004070ba7040100004686b69d2085e4b9020dddcae9fdfcc40704008900000b9d02000004070b9c0406ed0203000002e491d524d09d91020e9780cbe0c6cc07040089040700800000000004070af70401000007bee5fd13c4a199020ea7ca9cc2b9f6070400890407080011dfc19503c6a6d1020eaff2d3e6d2c307040089040708000adf02000004070ade04078b02030000000004070ab104010000159c91fd049f9d99020fa6a5ece4a09b0704008900000aa902000004070aa80407970203000025e0978d07c6b7e9020fc8e6d9c3d3d407040089040708003dd3ca9d0caaa8b9020ff4ae80fbc3fb070400890407080025c2a68d3dcdfae9021097c5d3a8dde6070400890407080009ef020000040709ee0407b3020300000000040709e3040100000000040709d90401000023ced8ed3d9d9ec902119e95efd699ab070400890407080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨429, rfl⟩ (by decide +kernel)
  have blk44 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],763,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk43 (.nil))
      400 403 0x2984badd3ea7fef9020af3f9f2d0e996070400890407080013b9efe515f6bce1020b82bf92c9a9aa0704008900000df502000004070df404078b020100040706fa040693020500000daf02000004070dae0406d9020100040706d704069d020500002189faf506cee5b1020bdba994d1eebe070400890407080003ddb08d12e3fce9020c88e0ae8aead4070400890000000004070ccf04010000298fcec5089cdcc1020c90b1ffe19cee070400890407080051eca58522b3e181020cb6eead91cd9c070400890000000004070ca1040100000c9b02000004070c9a0406bb0203000026d8c8e519e381e1020cce95f2e294f3070400890407080039b7d6b50bbeaaf1020cd5fd9dec80da070400890000000004070c850401000003e7aeed24eabcc9020cfda68a9dd18607040089040708004d80d4c557c5aac1020db591a9cad6ee07040089040708004aecdaad2180d289020dc5a18bf8dba2070400890407080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨381, rfl⟩ (by decide +kernel)
  have blk45 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],709,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk44 (.nil))
      400 418 0x2be0b0e508e089e10209a2f0b3ced1bc0704008900000000040711c704456f444f1d3001802108050100040708e30405cf020400002df0cafd0996c2990209c4c5fbf7f79b07040089000010e9020000040710e80408bf020100040708b40405d70205000048b2d4e90109dfe98299bbea070500890407080053e493f534e9eab10209f4bccf99a7e30704008900000ff502000004070ff40407fb020100040707fa0405e3020500004fb3d2f533f9ddb1020a89a5f5cccdac070400890000000004070fc70407e5020100040707e30405e70204000010d9a7ad39b8fb89020a97a2ebc4a2eb07040089040708001ae6c9bd17b2ced9020ab3b9cecdc5a4070400890000000004070ef50407c7020100040707ba0405f5020400000be9d68502aede81020ac8e4819b97d307040089040700800000000004070ecf0407a9020100040707a70405f90204000021d0c1ed4eeef3c9020ad78ca9f9e0ab07040089040700800000000004070eb70407a10201000407079b0406810204000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨354, rfl⟩ (by decide +kernel)
  have blk46 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],653,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk45 (.nil))
      400 405 0x2de3a99551a5eed10207ef84d8dacf8c070400890000188d0200000407188c040c8702010004070c860405930205000012e8a9d527ead591020881ccd78aca8307040089040708000980c7c513eb81c1020887e9bfdef1ca070400890407008000000000040716e5040bb302010004070bb20405a1020400001cb8be9d4dea8cb90208adc984a68ffb070400890000000004071591040ad102010004070ac80405a5020400005a92b9a55a95d8a10208baa6eacf94b307040089000014d3020000040714d2040aaf023911173f101701e92e02510a05010004070aa90405ab020600001293ecc54be2e2c10208cdc5ceccf5dc0704008900000000040713fb04261f0c1f1201e60188018108050100040709fd0405b3020400003692a6952ef387d10208e7bb89d2edc30704008900000000040713910409cd020100040709c80405bd020400003bda88b53081b4f1020988a492faf3a307040089000000000407129b0409930201000407098d0405c502040000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨326, rfl⟩ (by decide +kernel)
  have blk47 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk46 (.nil))
      400 438 0x7b49e8d37cb92e90206cfcd9eb69cd407040089000029f5020000040729f40414fb020100040714fa040400004e8eaead57e1d6890206d5a1dd89d9c6070400890407080052b3c29d58cfc0b90206e6add4d18bfb070400890407008000000000040725bf044d0188081501b74d5f0108050100040712df0404e50204000030b0daa51bdb85a10206f7cfa5cbf7fc0704008900000000040722e70411bd020100040711b30404e9020400002aebdf8d3ed69fe90207839cb7f3a78b070400890000219f0200000407219e0410d1020100040710cf0404000034b3dbc52ec6c5c102078986cffa9dca070400890407080025e8b8cd2bd18ba90207acb6b0f195cb07040089040700800000000004071ceb040eb702010004070eb5040581020400003b8ef4dd41f6f0f90207cab5e8958684070400890000000004071ab7040d9d02010004070d9b0403000047aef5b520a7bdf10207d0bcf7b5f3fe070400890407080011cbcfed03c2a9c90207dcd2b3de8de2070400890000000004071999040ccd02010004070ccc04058d020400000000000000000000000000000000000000000000000000000000000000000000000003b300
      (by decide) ⟨299, rfl⟩ (by decide +kernel)
  have blk48 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,2,true⟩],2243,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0xfeb9991c114d486e58d0201a49885d5d0de070400891181ef91a903b3c9b6d50201a4e2f7ccd7d10704008904ba988bf97284e8e50201a5f8dbbae5b8070400890587b0e2df0e90b7f0930201a68bb7f8c7950704008905bb96eee30e9ae5f2c70201a6b0f0f48ace07040089059efbb68b018698d7cf0201a6fbe2eb91c20704008914ecbee6ad11a4d4a4890201a7b3f8a4b6d80704008904d8aad8977888c4eb0201a7ec8ddddbef0704008910f3bef3db10bfd4a6df0201a891c6d99fa9070400890af59ea4e706c78cf2fb0201a981f1cbe9d60704008905a3c9b4a512c5dd9fa10201a994ce89cbb30704008915b182a79f04a3b3d4d30201aae2c7b0feb00704008908e1b8f5ed0101ab9adceaa3cb0705008910c9d0fa870c87d1899b0201abadb9a885a40704008901b2e1d98904d3b3fdb50201abe5cee1aaba0704008907e8f5cced05f7eb94c90201ac8b87dcedf4070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨1121, rfl⟩ (by decide +kernel)
  have blk49 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,2,true⟩],2111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk48 (.nil))
      400 410 0x128d808abd158e81e3d902019ac4ade99eed0704008904c3fb86c30e82f9f7a702019ad78aa780ca0704008905f6a69a930197d4b8b702019becee958eb10704008902e192c1910dd5cbb69d02019bffcad2f08e0704008904a0d1fbbb0dfbf1dbbf02019cb7e08c95a40704008910e8c3d1df03aec0dd9302019cdd9987d8de070400890ac8d8e1dd0aedec9df902019ceff5c5babb0704008902ca85978b04f1d4d6cf02019dcdc3faa38b0704008914d18fb304b3e3eed702019e98b5f1a9fe070400890ed9a2878110879baacd02019fc0f69d99c207040089088b91b7b9138dd286a50201a1a1cc82ae9c0704008914a5edbe9d15c697d4b90201a1c784fdf1d6070400890ca2b1bb8702ba89f29b0201a1ff9ab796ed070400890be0a0c2ef0fbbe7e9e30201a2ca8cae9de0070400890b90d981bf13dbc6e1f30201a3dff09cabc70704008910cde6cdbd14e7e38ad90201a3f2ccda8da4070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039700
      (by decide) ⟨1055, rfl⟩ (by decide +kernel)
  have blk50 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,2,true⟩],1997,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk49 (.nil))
      400 409 0x13a3bdfc8f10fcbac2830201929996a8dcc0070400890790cce78d01b6c2c7e9020192abf2e6be9d0704008912a9c4c8910884e1ad9d020192d1abe281d7070400890a88b5e1f906b1ab98e50201939c9dd988ca0704008912b6b1ece30887aab4c7020193d4b392ade107040089059c8980c912c49d94f5020194b281c796b10704008911b1eafbaf0c9cbcd6a3020194c4de84f88e0704008908c4a8e6d5139989f691020195a2acb9e0de0704008914e9fbd0e70cf4c080fb020196a5b3ea8ce80704008907e7cad3cd01c7f5aaa902019783829ef5b8070400890ad4c7a9b70af09bf98b020197bb97d89acf0704008903b7cfb9a357f6a587020198abc2cae4fc070400890ed4cf97a102f7a9b7ed020198be9f88c6d90704008902f3a8bfc54aa1d9c1020198e3d8848a930704008906f2d4b2cb0a8febae8f020198f6b4c1ebf0070400890cb2ad99f10fcc9dc7fd020199d482f6d4c0070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨998, rfl⟩ (by decide +kernel)
  have blk51 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,2,true⟩],1871,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk50 (.nil))
      400 410 0x5ff92c88d12d885bce9020188fdd3f5cfe60704008941d1de9304bce3feb702018990b0b3b1c307040089158ee0f9f70cfbedefcb020189b5e9aef4fd070400890bfaead6b506e1e8fcf1020189c8c5ecd6da070400891086c4a5e3039af487c702018aa694a1bfaa0704008907d8d5e4af0ed3f2bda302018b96bf9489d70704008908c9bf9eb10abae790bd02018bced4cdaeee070400890df5c6c0db0ff3a2cfdf02018c86ea86d48407040089159ebc9ce908cfacbe9502018dafaab2c3c80704008901faac99cf0dc183e1c302018dc286f0a5a5070400890db587ac9f1496839dd302018ed7eadeb38c0704008906e29ac69d0ebc99eab902018eeac79c94e80704008903a0f0efd7058383e8ab020190b8c0c3c7e6070400890184e998d908f9efc2c5020190f0d5fcecfc0704008906c5ebb3c105d79ca98d020191bbc7f3f3f00704008914f482feeb0cf6c1bdaf020191f3ddad9986070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039700
      (by decide) ⟨935, rfl⟩ (by decide +kernel)
  have blk52 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,2,true⟩],1733,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk51 (.nil))
      400 411 0x4b8a29ca771d3d2bb027ef1e6cff8df0704008911a1f38e8f0c99a4da83027fbcd8c6ffd20704008907dac9ec910ed4a3a59d027ff4ee80a4e90704008904ececa6bb05abe9a6bf020180ad83b9ca80070400890adce3fcdd06c29aeaf9020180e598f2ef960704008901b0a1f8b323a0b1d70201828dd99ededa070400890cdbb0e2d502c5bcfa91020182c5eed883f00704008913c7e39f9915b3af9b85020182eba7d3c7aa0704008911bcd19dff10cea4e2b3020182fe8491a9870704008911dfb9e3ab03c6a593ef020183eeaf83f3b4070400891196d2f8d114f6abf9dd020184cbfdb8dc84070400890af7e6c19d0297faf3b9020185bca8aba6b2070400891081a895c507c9c289c1020186879aa2ada5070400890385a1f1954ded96d10201879cfe90bb8c070400890bc1bbc9a70b85ffffbb020188a085c0e796070400890bcbdbf6a906d8b2e9d5020188d89afa8cac070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨866, rfl⟩ (by decide +kernel)
  have blk53 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,2,true⟩],1607,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk52 (.nil))
      400 417 0x109da0dee50bfee183e10275d6a49cec850704008910d2a9ddeb10b983a2af0275e980dacde2070400890cd0dee38f02c3acc78302768eb9d6919c0704008915cbcb89910d88838c9d0276c6cf8fb6b20704008901f6df83f711effb95cb0276d9abcd988f0704008910a9c7c0f907d1c8abe5027791c186bda6070400890ed1b0a0c71085d1afdb0277ef8fbba5f6070400890eea86badb14ba9cd3df0279aaaca4f7960704008908f88cecfd13a3b7c4990279e2c1de9cad07040089059bfde98109e4f3d2cd027a87fad9dfe70704008904e79ac7e77b85a7fb027a9ad797c1c40704008912daeedc9f088ed097d3027bfbacfcd69e070400890ec8edaaa31083f79887027ca0e5f899d80704008907dab9d4a10aa4ccb4ed027cb3c2b5fbb40704008902b6ff96ef0dcd94ade3027d9190eae485070400890dc0a49f9b1498a2ce9f027e81bbddaeb2070400890b839ad0d906c9f2c8c5027e94989b908f0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨803, rfl⟩ (by decide +kernel)
  have blk54 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,2,true⟩],1487,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk53 (.nil))
      400 424 0x4d2c4938d0e85eef9e9026cf2f7a384c2070400890593c1959312c2c1ffb7026d85d3e0e69e0704008902cbcfc2f742a9c0cb026dab8cdca9d8070400890a9391f9f913c2b8c6e5026de3a295ceef07040089028580958504e3eda381026ed3cd88999c07040089018495c7b11ab7c1bd026fc3f7fae3c90704008911d6cfb799158391d38502708ee9f1eabc070400890a85d5e0a506b0e4e5a10270ff94e4b4ea07040089018092aecf11d89f84c30271b7aa9dda80070400890e94c589d30bc9e8a5f70271dce3999dba070400890efed2abf50bdf84c6b1027294f8d2c2d0070400890e9f90f59d0ffbcb8db90272dfeac9c9c4070400890b8da491a113daefb1ed027385a3c58cfe0704008911e3adff890ca6b0bdb50273d095bc93f1070400890c85a8d8ed02b4a1dec90273f5ceb7d7ab0704008901c0d0aebf04d696f4f30274f8d5e883b50704008904a4d9fac30dfcd9dba702759e8ee3c6ee0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a500
      (by decide) ⟨743, rfl⟩ (by decide +kernel)
  have blk55 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,2,true⟩],1367,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk54 (.nil))
      400 422 0x13fccb80b515bdf794f102648fcaa99cfe070400890983b9e3df01e78bc7930264c7dfe2c2950704008913b68bccc703f19bf5db026592d1d9c9880704008903f9f5bbd50594eb91910266bb9285b8cc070400890b93e6c1830afceefde7026798e0baa19c070400890acae1a2cd06becdbfa902689be7eacda6070400890edcabb5d11087ea80dd0268c1a0e690e00704008902e0acc6b70dd5b7848b0268d3fda3f2bd070400891380fd9ffb0cc5f3c3ff0268f9b69fb5f6070400890dfeebe09d14a4e48eb90269b1cbd8db8d0704008911bfa1b4c50c9f94aec10269fcbdcfe2800704008915a4ede88915dfcaf6b5026aa1f6cba5ba0704008901a1d2d8ef04cffde3e3026ab4d3898797070400890dcbb8c6f102dbf1dafd026aece8c2acae0704008911b3bab3bd07ed92c2d9026bdd93b4f6db0704008912ffcbdceb03e6a8dfaf026cbae1e9dfab0704008901a29397a908ffdea8d5026ccdbea7c18807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨683, rfl⟩ (by decide +kernel)
  have blk56 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,2,true⟩],1231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk55 (.nil))
      400 418 0x6d4a4fb8d0a89e1efe9025a96b9c1a7d4070400890a9ff2aef706b6848ecb025acecefaccea070400890ca6edfce306ead084c7025bbef9ed9798070400890ed1c284c907a6add2f5025c9cc8a1ffe80704008914ce94c5ff15ce9fbcb3025dc588cdefac070400890bb7c493fd0b8481db99025dd7e58bd1880704008971a2de8116d3dfcd025dfd9e8794c20704008908e8dbe3ab0ef0da89ef025eb5b3c0b9d90704008912ffe8a7e903e6aebb95025ec88ffe9bb607040089088bbaa3d305fedfa5f7025f80a5b7c0cc070400890299cfcfb704e7fd958b025fa5deb384860704008914eb908ff50495b6b6b1025fb8baf0e5e30704008904a89dfeb909cde0bda5025fddf3eca99c070400890a8bedf9c50ae1d6efc10260ce9edef3ca070400891390ce8ecb0899b0888f0260e0fb9cd5a60704008910eafca2ed03aeffa0c902619990d5fabd070400890fdcdd809310a1c0dcb70263d7b4eff7e807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨615, rfl⟩ (by decide +kernel)
  have blk57 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],539,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk47 (.cons blk56 (.nil)))
      400 512 0x4070407000002f1c2ecbd9d01d1b9cbbfb90215e2c5eabab1fb02a29bf2c0fb070400890000000013e78df29f0cdaaa87d30256c2b1b99cc2070400890bc8a7e6a10b87af9eed0256fac6f2c1d90704008905b8bdd3cb018ba5f78f0257b2dcabe6f00704008907d08ca3f30ed296fd970257fdcea2ede30704008909e98df5bf13ba84c5f30258edf995b890070400891097c4a1c310ada296a7025993b290fbca0704008908ba8bd7e50ee7b0bae10259cbc7caa0e007040089769fe48f17d39483025a83dd83c5f70704008900000000000000000000000000000000000000000000000000000000000000000000040700000000040707eed90403f7b1020100040703f7ac0404a302040000040700800000029785020000040702978404018bc70201000407018bc20404ad0205000047829ed5209ec6910205dd8bf1b0b9cc07040089040708000407000061eb020000040761ea0430f7020100040730f50404b902050000040700004fa302000004074fa20427d5020100040727d1040400002487c4e54fad8de1020682abc4a8bdbc070400890407080021f4b1dd4ef689f9020692cafceecff207040089040708000407008004070800040708003cc2f8bd1e91f1d90206bede9e88e1db0704008904070800000000000000000000000000000000000000000000000000000000000000000000000000000003fd00
      (by decide) ⟨269, rfl⟩ (by decide +kernel)
  have blk58 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 662 0x2f2f9f931d5d1e50203b2f5ad80e1829205facc81e1e2930704008910f4ce9aea8f12d9e8ad9d83020690898aeb92940adee7cceed20704008900002187c1c0e10fe8b9bbad020bacb5e0e4870704008901b5e8ed8712d8d48c9b020ca0c780f7ff07040089098ed6a9931db7e393b7020cedfd96affa070400891a8ab587d1059bd7b4dd020de28eb6c3f20704008920bc9ac0c90fd9b1d4f5020efcfae1b3e80704008916898fdff516e9a8d6b1020fcab0f6ebe3070400892788debaef1182a5d3e3020ff18c81c7e00704008926f2faa2bb07e3e5a0bf0210bec296ffdb0704008900000000000000000000000000000000000000000000000000000000000003c894b731e6d78b0203ff94cc82c8c4bc06bc9af1b9d098070400890792d6fbaf0ae6eb8d88a3020780a3c295efa20bac99928cd70704008900001ccce88d95010ccbc0cdd7de0705008920fb86d19d19c1c797b9020d9b868491c4070400891abeb4aabf0ee0fa98f3020e92ae95e8a20704008929afad86c71b98e8bbdb020fb1b982dbf60704008927ddd1a4db2de4cf95df021080feb995e00704008910bad3cf810ce09a86cd0210a8e194b2d40704008900000000000000000000000000000000000000000000000031e6af913b86a99d0205a797c7bd8b8b8b0897b5a5dfdfd7070400890407000018c0b1a1ab0f90aa89ef020ea2a0cdb6a2070400890d8adce9d902cef8fbc5020fa38db3d5b3070400892ea2cd829109a0c2cd9d0210cef3e6d4a00704008900000000000000000000000000000484a9dc8ce8d1ef03de89f1a1c0bfe30204a2fdd7dccdc79ec80692d5ebbbeb9d85070400890b92e6f3b1870998e2b3dd9b020a94efeccedff00ecef5dbbeed070400890407070004070700000000000000000000000000059300
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk59 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk58 (.nil))
      400 688 0x1cb0c2b536e1f9f10201e6b589e2d2d6df03b898fdd3b0fe070400890c92e5f5aab702b6fae4a28b0203f3f0add9918807bafee2e1cf07040089000004070bb29ad6eb20fae681af02099db895e099070400891587f6e2c5049b97e0c10209bde5bdb6ca0704008905efa5e0c310c1eb8ba7020a9eedb4b9dc0704008915e18ff9ff0c82e894b3020adfc883e6be070400890cc4c5c4f521988897b1020bc0cffae9d00704008902e6ebd3cd1f9ef69aa9020cc28599c394070400891382c9dda903e6f592d5020d82dfe8eff6070400890cd8dfe3cb11f0c3bf8f020da38d90c6a60704008903a187dec717d4e3d3db020de3e7dff388070400892294cbe6c116968ca68d020e849587c9b90704008923a9f3dbfd16b3fad799020ec4efd6f69b070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b79db34cf896d70201feade49ce7bd9703e5f7f8e4f1c80704008910e6df98c3a712bcca96e9bb020495ddaf9fffa607fbd4e1f4ba07040089000004074d928dbb1fe9bec7bf0205a588d2f7b5ed0704008900000000040703c50401000011ddc5cff30bbcb6a1970209e5c898d3be0704008927bae9cec51fd5daf6c1020ac9e78199b7070400891898979ea904eb9e9fd5020b8cd0f1c88807040089108baeeda7010bf0efda8e85070500890ffeb3eeef010cf6c3baeba60705008917fea3b8e3010db9adab99f60705008923a294dafd1eeab0ac99020ddae2a3b19b0704008901dcfd8fa1188fdee9ed020e9dcc93dfeb0704008903c1ce879720b3fddfeb020ebf818bf794070400890ea1a4ccfb02ed87a8ff020f81eafca5e407040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070000000000000000000005ad00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk60 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨47,1,false⟩],89,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 447 0x4084c2b12dc4a2bd0201aa92ffd6f6c6f201e0c3a5ec8dee0704008904c3cdaccdff05b4fd8edeb30203cfaff18f88b904e3bb9d97e2070400890000000002ebfcc7b912fd8b9ea502099f91bf8faf0704008909f191b1f10e9ff1e9fd020a878fd1d2c00704008909989384fd01eb9db499020abb8edaf488070400890bd8baf7870ece93de9b020ad58e9fc4ed07040089059de2a4b30797b19dd7020b898da8e6b5070400890d82a4fff508ded896b1020ba38cedb79a0704008906a187e0ad010bd78bf6d8e6070500890c91e7f8af02b6e1cba3020d8d88d78ea00704008909b6cae99b01f1a8c89f020dc187e0afe90704008911dfd8b58915fad0e7b5020e8f86aea29607040089069e8dc69313d3f584b7020ea985f2f2fa0704008911e19de9cd09d889f8a9020fab83ca86ef0704008906acda80d719e8a1f3ab020fc5838ed7d40704008908d2e9aac51491d498c102109381dcca800704008912baa7d2ff0110e180aabcb1070500890580e3a6c719c5f0c7db021194ffb3ddf607040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bc00
      (by decide) ⟨44, rfl⟩ (by decide +kernel)
  have blk61 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk59 (.cons blk60 (.nil)))
      400 468 0x3cbde28f1cbaeb830215a5f3d2d8a8e3eb39ffdeadba87c00704008906eafbef94d708f6fcf68bab0201bcd9d197998f0481f48e8e8a070400890407070004070700000019cda19b369af39f0201c5dcbbf886829a02c0ae908d84e90704008904070000000003a0fe8aab0ebacefaef0208c6bdabdfeb070400892283fbebcd06e798e2a902099e80ce9acb0704008911b5e3d8d111a596bddd0209d8adbac1e00704008901c18ccbfb079a9db1ff020aaff0dcfcc00704008901b1968ea30e8ad3e287020ba4cab5caea070400890af2fb8f87098acd8c9b020bdef7a1f1ff0704008901fcd1ebc51c80fbedc1020bfc8dd885ca0704008906dec68d8908a08fa5b5020cb6bac4acdf07040089058487baef15dbd28de3020cd3d0fac0a90704008910bafceff318809ce597020d8dfde6e7be0704008913e7d6eebd03fb91afd9020eda9ae1f0c80704008907f4c1b5eb01cac0a4af020fc2a2eff5c39907040089040708001d99a3e6eb0cdf88b7af020fec8af0d2bd0704008906978ec6a90f85b8d3d5021089a1a6e688070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk62 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨37,1,true⟩],239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0x16e3e2a8fd1390c6da990213bea38fe6ad070400890be79d8de315e5b8e7c70213d2fcc1f2bc0704008903fdd38da965f782d50214babbbcaf8807040089089290afb301d0b6bcd70214f8c7d2d3b5070400890fac8793f50388e7eab10215b6d3e8f7e3070400890ed2fdd3f30115f4dfff9c9407050089068de5849d0fe5e0ecb9021689b9b1a89f070400890fade6f3a711d2c7cfbb0216c7c5c7cccd070400891796e3c3ab139ae0c5ef0216f0f8abe4eb0704008917d9d9a8c904deded4f5021785d1ddf0fa0704008907d1e085f7108cf9b9cb0217ed90d8adc60704008914d4d0d7810490f6c4cd0218fe82b782b00704008910d2e2cee511f3c6e1e10219a7b59b9ace0704008905c2d7bccb018dab8c8f0219bc8ecda6dd0704008910ef8bf9af11f99beaa30219e5c1b1befc0704008908c2f6d2b901da97dda5021af6b39093e60704008914d988c3c30dedb4e6a7021bb4bfa6b8930704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
  have blk63 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk61 (.cons blk62 (.nil)))
      400 403 0x4689c4eb4fbbebaf0201aacdc49194ad856eeced9fa59907040089040700000000169a86b9df09a69aeb93020e939d9ad6b9070400891299f7fc81129bb1b7cd020ed1a9b0fae7070400890acfbc83c70bebbf8cdb020ee682e386f60704008902e8bcfe8d13ffa5cae9020fcdc1ddc3c2070400890f9fc1c2f30386a6da97020fe29b8fcfd107040089159ce0ce970dfaf9ceeb02108bcdf3e7ef07040089128abfc1b50daabfe5f10210a0a7a5f3fe070400890dccea85a111a5c89fed02119cbfd2bcd9070400890493e8b9ad05d894eb89021298d7ff85b4070400890fdfa7f1f10ceed4d5fd0212c28ae39dd2070400890dbe97adb707c784cf8b0212d6e495a9e10704008916b6e1c8bb0e99e09abf02138096f9c28007040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035aaddff0ad5acb302109292b8d4fed19b3086b0f985f5f507040089119199dfef05989bdfcde302019da99fec88cb03d4a7b88c85070400890407070004070700000000000000039000
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk64 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],2707,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 422 0x48ec3acdb0d8c95b5df0201b9b2a1f2d3960704008905e689b5e709abd3fdfb0201b9d5a6f3e5e80704008928f5efe90493e783950201b9e6e9b4af91070400890b93b2ca9f0ab4dc9bd30201ba9bb0f68b8c0704008912fdbfc7d90bfd9281c50201baf2fdb8f9d8070400890bbd8799c30ec8d698a70201bb84bff9c3810704008907b185bddd05c8d0c5f90201bbdc8cbcb1cd0704008913f7e993d514acecb7910201bca296bed6f0070400890acacdf3810aa694f0cd0201bcc59bbfe9c207040089148d88e7ef10a5bcf4e30201bdbfed83eae0070400890000040716cd0401000005aaeac4ad099fe7b4890201bf80c8ca91a20704008907fcfdb59709e3b7fdeb0201bf928b8adaca0704008902c49fe0a508d88bd3a10201bfc6d2ccb6c50704008905fb8c9cd111c78d85dd0201bfe9d7cdc997070400890189d791fb04a79489ff0201bffb9a8e92c00704008909aadd9ceb05fac8bfaf0201c187ae92dd86070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨1353, rfl⟩ (by decide +kernel)
  have blk65 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],2593,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk64 (.nil))
      400 409 0xd88b8aca10ef1ace8ed0201b1cbd391fffe0704008911f2af8e910be1a8a99d0201b2d7e796cac407040089048ca6d0f50101b39df198efec070500890ec0acecd50b8ac1bc910201b3c0f69a82ba0704008910bbb4f4b90bbcdcd7a50201b4aa859dbaaf0704008907c5dfaea709d8b1fcbb0201b5a4d6e1bbcd0704008912e6d38be1148fe882ad0201b5fca3a4aa99070400890989a1ec8b1296de95cf0201b68de5e4f3c207040089078ee4c6970dd982baeb0201b6b0eae686940704008935a9e8cf0496a4cec30201b6f6f4e8abb70704008903989ca29d118090a0b90201b7abbcaa87b2070400891388f39af3108b85b2970201b7e083ebe3ac070400890998b982bf1299e2e6f30201b88388ecf5fe0704008911d39cf3c103c3ec978d0201b894cbadbfa7070400890dc4eacb8d06e697fbe90201b8b7d0aed1f80704008907f394c3e309e1bccdc70201b8ec97f0adf307040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨1296, rfl⟩ (by decide +kernel)
  have blk66 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],2441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk65 (.nil))
      400 415 0xbb6a9bdf90abbdab2e50201a79894e6bbdc0704008905c3d3baaf09a4e2e5a30201a7ccdca897d70704008908ffafead305f1f2cef70201a8b5ebabcfcc0704008908e295e1cb128ef5ad8f0201a8fbf5adf4f007040089128ffe89d90ff2edfbc50201a9b0bcefd0ea0704008909e5febee50a9284ffe10201a9d3c1f0e3bc0704008910e1dee3b70fd081a78b0201abb7a2b89ccf0704008914a2d1c9a90c9e95ced50201acd4f8fdb0bf070400891393fdc58b03eab2dacf0201adacc5c09f8b0704008912fde8e78307f1cae7e70201adf2cfc2c4ae0704008904abaae9cf0986a7bbc30201ae95d4c3d780070400890b81ce8b9d0ab194f5b90201aeca9c85b2fb0704008910c8e1ab8713d6d1a29b0201aedbdec5fca40704008908cc8a89950dfef0aed10201af90a687d89e0704008908c8e4c5db01dbaddadf0201b0d181cdfee00704008910cab08b9f03a8bce8d30201b1ba90d1b6d507040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨1220, rfl⟩ (by decide +kernel)
  have blk67 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],2339,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk66 (.nil))
      400 411 0xbd193facb02a9eab28f0201a09ad589a0b90704008902d6d693ed10f3829dc90201a0ac97c9e9e20704008901859994c30cbdc097a70201a0e0df8bc5dc070400890fc0f49b8f0fafebff830201a183e48cd8ae0704008914ab8098dd08949ca4f90201a1b8abceb4a80704008913dabde4ab08848f80ef0201a2b2fd92b5c60704008911d3bdd6b90bdb91d1a50201a2e7c4d491c1070400890407040700800000000004071bab0401000002ceb7eaef08da90bbe30201a39c8c95edbc070400890d87d89ebd02ceab9fd90201a3d0d3d7c9b60704008903f5c39aa91192e4ebd50201a3f3d8d8dc88070400890df29c8cdf1392909c930201a4a8a09ab882070400890bb2e6d0830abb809ce70201a591af9deff80704008906e48adfd109c4edecdd0201a5c5f6dfcbf2070400890fa6abdc870793a4ff9b0201a5fabea1a7ed070400890ef2a29d8d0fa08ee5e90201a6f58fe5a98b07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨1169, rfl⟩ (by decide +kernel)
  have blk68 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],2213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk67 (.nil))
      400 412 0x8e281fced128ef1b2c9020197caf7a595ab0704008908f5c6b0e509fbc6c9e10201989181a7bace07040089129beb97d51480eceb910201999d95ac85950704008911a4e9a5ff0bd1e794b3020199aed7eccebe0704008906b7afbdab01a4d6a5ef020199d1dcede1900704008907beed83a305cbb2878702019a97e6f086b3070400890acdb98893028fbeceb702019ba3faf4d0fa0704008910d1aae1b503a9eef9f102019bb5bdb59aa307040089149bbc8ee110a8adc9ad02019bd8c2b6acf407040089118afff39903b5b3978502019c9eccb8d29807040089098bc78bcf09fff9f5c302019cd393faae9207040089109fd2bd9d0fc2e59fb902019d87dbbc8a8d07040089039bf6bf8908e9d099b502019daae0bd9cdf0704008903be88e68d0cfc89dae902019e93efc0d4d4070400890f97dcf7089aa3d2cb02019ea5b2819dfd070400890284e784f504bfe487b102019fe68dc7c4be0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨1106, rfl⟩ (by decide +kernel)
  have blk69 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],2083,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk68 (.nil))
      400 410 0x7feae8ccb11fafa9c8f02018ed894bff7cb0704008905bf8292d7018ccd9dab02018efb99c18a9d0704008910b3e09cd903a3f9d2c502018f8cdc81d3c6070400890bf8badbbb02b1d8c5bf02018fe4a8c4c29207040089118ffc86ff0fd9a0e1b3020190cdb7c7fa870704008913adad98810c86db91cd020190defa88c3b00704008906f0fea1f105bbe8d9fd020191eb8e8d8df7070400890b82f3fd9b0ab1b68c9f020191fcd0cdd7a00704008913e9dedca90c92e585d5020192b1988fb39a070400890dfeddfab506f1e29ef1020192d49d90c5ec0704008902f2d5cedf10f8cef693020192e5dfd18f950704008908a2b7c49901d3d7f485020193bdac93fde1070400890df988a1d10afca0c6dd02019483b696a3840704008903bd85f9eb598198af020195a18cdbb6f40704008913ddf1bcd303f996d8f7020196f3aae2a6de070400891491888e9f14b1f2cfd302019796afe3b9b0070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039700
      (by decide) ⟨1041, rfl⟩ (by decide +kernel)
  have blk70 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],1973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk69 (.nil))
      400 412 0x59ad693dd0590faa3f902018794cae0b78407040089058690dcb30da48ba5d7020187c992a292fe07040089078cafafab0dd8c4cfef0201888f9ca4b8a20704008951fd89b9049c8288a5020188c3e3e6949c0704008908deea84c505ebb1bac1020188e6e8e7a6ee0704008901d7a98def10d9c682e3020188f8aba7f0970704008905b5a4d69b018ad4919f0201899bb0a982e9070400890f95d2da9313b2e7f8b7020189e1baaba88c0704008901dbf1f0e10cceebc3ad02018a9681ed8487070400890af296ab830eb9d99be702018aedceaff2d30704008912fcf8f6a50bfd83f1a102018aff90f0bbfc0704008906eee4af8711de9ed69b02018bd6ddb3aac8070400890f88da988d078daea4e902018cd1aef7abe60704008912df88bdaf03dfe88ca302018da8fbba9ab207040089128edbd4fd0be6fe849902018dddc2fbf6ad070400890d83bed0a102cdbfdced02018ec6d1ffaea20704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨986, rfl⟩ (by decide +kernel)
  have blk71 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],1831,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk70 (.nil))
      400 405 0x1af82f4d70cc5eef7ab027db8d8f7e1af070400890db2a8d8c70ef9dcf1db027ec4ecfcabf60704008906cfbd95cd0dccade4a9027fbfbec0ad940704008909c1e29ea305ff96a687027ff48682898e0704008905b3e9aeef0595fe8fe3020180978b839be00704008905ecb2c3f10195d6f3fd020180a8cdc3e589070400890e9e9be2bd0b83d7d3d9020180cbd2c4f7db0704008903c5b3b4a75ad78abb020180dd9585c184070400892cf4d1e108a09cd0ad020181b4e1c8afd00704008906a8feafa50dc4d4b6a10201829df0cbe7c5070400890bfe89c0fb12e1a68cff020182d2b88dc3c007040089149789b28908909e90b502018386ffcf9fba070400890daa96f9e30aecbd8bc7020184a4d694b3aa07040089149bbff1850485bffd81020184b698d4fcd3070400890fb3968ff50ba1bcf6b1020185c2acd9c79a0704008904e4bb909f11a8fce9d3020185d3ef9a90c2070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨915, rfl⟩ (by decide +kernel)
  have blk72 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],1697,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk71 (.nil))
      400 418 0xffba2b3a10fbbc283ed0274a2f191b0fe070400890183cdb7cb1aa98b8f0274b4b3d1faa6070400890ed298f4e50f99d9dde102758c8094e8f3070400890bf1f18bc902b0b09bf50275f58f98a0e8070400890defb2aeb31391c7efd7027686d1d8ea910704008906d9999ecd05b787d9a90276de9e9bd8dd07040089028fa596c536a184c10277a4a89dfe8007040089048d90889b69839b9f0277d8efdfd9fb070400890db4d18fa90aeec8dcd502788db7a1b5f60704008901e2ebb1df08c4cdfd930278c1fee391f0070400890ef8fce4d1078a9bcddd0279dfd5a8a5e0070400890dbafef18713878ab09b027a949cea81da07040089028fd0f9f336a9e597027ab7a1eb94ac0704008904b8b49f950d94c5ccd1027ac8e4abddd507040089109598f2f90bb58aa3e5027bb1f3af95ca070400890c9e9efbdb0ad0bed8df027c89bff28496070400890eabfdd19f139dd6f6d3027cf2cef5bc8c070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨848, rfl⟩ (by decide +kernel)
  have blk73 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk72 (.nil))
      400 421 0x9fbc7f0cb01ff8eb08f026bd393ada5f00704008909fdb1eac301ffbd95a7026c999dafcb930704008901c791a18f27e9ed83026cbca2b0dde50704008913ade3d4d50c86e68491026db6f3f4df830704008904c3c6fc8104ffc485cd026dd9f8f5f1d4070400890ac2aefab70aa4c1f28b026e8ec0b7cdcf070400890ee3b5dcb90b91c39fa5026ea082f896f80704008911a08defc503b9cfc9c1026ec387f9a9ca070400890ebc9fc19b02f2b9c09f026ef7cfbb85c40704008905c5d894bd0599c7bdd9026f8991fbceed0704008912b7d6f5930bef96d7b7026fbdd9bdaae8070400890ef1b9b5ad0b94aab189027095a68099b40704008901c4c7f4890cca96aab50271c4bf85f6cc0704008909ad8feabf01efb6aef30271f986c7d2c70704008902ed809deb10f7bdecaf02729c8bc8e599070400890f93c0d38d078fc2e3e90272adce89aec20704008910a3d581f507acada0b10273ffec909eac07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨785, rfl⟩ (by decide +kernel)
  have blk74 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨31,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk73 (.nil))
      400 423 0x138c86c6e5108bd687e10263c9bfcbc0850704008903caa7d8bb5bd4debf0263fe878d9c800704008908daf0ebff128dbae2b30264e79690d3f50704008908e8c8cdb909f8fa9ca50265bee2d3c2c1070400891090bd99a30bb491c5870265d0a5948bea07040089139acc91ef0c82faf6e30265f3aa959ebc0704008905a5d3e6f10187c3fafd026684ecd5e7e4070400890cf88bfdbd0ae2baf2d90266a7f1d6fab6070400890bd2c3be930eccfbecb70266dcb998d6b10704008907b182bf9701bd80bfeb0267c5c89c8ea60704008901bfc18bfb0cc994fbff0268aed79fc69b0704008907a88c8bf30dde8aaf970268f4e1a1ebbe0704008908deed82f709f781c0cb0269ddf0a5a3b4070400890e94c8bc850b81e0cc81026a92b7e6ffae070400890aec8ff6b112c48de4bd026ab5bce892800704008913a0a48ee70c848cc2fb026aea84a9edfa070400891488d3f39f14b09bb0d3026bb08eac939e070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a400
      (by decide) ⟨726, rfl⟩ (by decide +kernel)
  have blk75 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,3,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 590 0x4076c620004077f650000040701a16a040701cf6d00040702957200000407058b7c040705a101800000040705b001920000040704fc01b000040704c201d4040703ff01f10004070392028d00000035008373b1e5cbafd32fb7f3efd5f70203c4aab6b3daa6ba0c9ce9a0c495dd32bd99e9b6a80704008900000298c5d7a1e701a3cff484fb020fccbfd2baf9c035fae6c6e48a01dee6b3eab10704008900000fbc879ef50ac18ea1b10249b7fefdb0e901fe86f28bd00704008907b9c6f68f10a8f4ce8302609294cddcea02ac939dff89070400890dfabcf2b30a9ab2cbd7026f93f29ef39802caf0e5f6da07040089119880e2810792c6c7cd027f91cc9189c902da9fc9f2c20704008909e7c1afc510e5a6d9c102019c8be8b0fdbb02f8fd91ea930704008908d9b0a7df05b99cef930201c381afba95fd03a789bdddcc0704008909b19debd109a5acb0dd0201dfcbb3abd3b303d595e9d184070400890684efdf870caa9ce29b0201fdcff4cfa1cf03e4c4cdcced0704008912c090a1f90ee9a3a2e50202a6aaf3b2d9ec0492d0f9c0a6070400890fa5bdd7990102c093c3a8f7c704b1aec1b7fa0705008912c0c0f3d303d9d9e3f70202e3f9ca8afced04c0dda5b3de0704008905ccf588e504e9f7b5e1020393eebfdcb9fa04eee9d1a7970704008904f198a5c908b291d5f50203c6b6c0c6bcc0058dc7999ee8070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cb00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk76 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,3,true⟩,⟨29,1,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 417 0x4f69ff9ab7e86b1ef021af7a5d599c99349acb08e94c6070400890407070001d79696b307ab9483d70242919decbcbad557a2cefcd4fe0704008904adb49190dd6fbdd09cf90201b3f9ce9a8f9b01edbaef8ecd070400890000000004077f8ddb8b09c4a088cf0247ac95d8be91bc0188a6c497ed8b0704008903a4a6f9aa895487e588b502019ad8e7a2aab802a7c4b48c83070400890000000006df88dbbb01accec5bf024c96cdddf8a19a0191c483a880b60704008948f6ccc78f02affacfcb8302019fe1a78fa38002b19baaa0f707040089000000000886fdd9f106a3ce99fd0201b9b3e7898bc802cea08cdfd20704008908cb8eb9d508dbf8f1910201c9d5ba86b6fd02e1cdf989ba07040089048289f5a30a91d2c187027ff6809dc3d58601cfa283ced0b30704008901a4eae0d4fb02faacb6e0ff0201e09be0d3e3c302eba4ef9ead07040089000009cde6ef990101feb2ffffb2ad0388a9d1dd8c070500890588d9ac8d01029e9fea92ea8c039bd7be86f40705008900000000000000000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk77 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,3,true⟩,⟨29,2,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 453 0x380bcf728b6eacb0255cbbccafdecc188028b9aba8388f1f4079cb2808acf8f0704008930d9ee9ee2fb28b8d1f396ff0202f9e3879bc9e2da099bb290a491f91ff087adf9c007040089000002b7f090d1830289d1b6ffe7020de0a587dcd2cb2af7c4efc3c10704008908e48ba0d70290e2d89bab020ff3998fbc879c2faaa18da6e60704008966f4f68ecd02a3ccbab1a9021297ea8bad808131c3cf9c98b807040089019f839ffac102aee8f5fa8d0216a9ffff80a1bb35f6abb9fbde0704008904070184b693d7dd01e5dfb7cdf9021ffdf4c998f9fe438ec093a5cd0704008964a88fbd9b019bc8faf09f0224a3eedbf29a9f45a7eea297a007040089040702c4e0c1c49901c8bad1d885022de686b1f9aece50a6d4eccfbc0704008912edacf6f7018ba3cdc8cb0232f5c1ea9d9dea52c082fbc18f070400895aa998f8e155e8dabdad0239e2ecd186ac9b598c8da896870704008902c6e3ee92f541adc99db1024180d7b1d1b5e45dbee9c5f9ac0704008902c3e48bd78740e0e8de9b024beca1e9edafe8648af3f2cea40704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c200
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk78 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk41 (.cons blk57 (.cons blk63 (.cons blk74 (.cons blk75 (.cons blk76 (.cons blk77 (.nil))))))))
      400 476 0x18c82afaee9bfb36bdcb7c8f19cd70207d3d4a1ddb1c3c1d517f2b982a3c6aa8f52d4c8daf487fe07040089040700000001ed85d0baa0dfae05e4858ae4d9d6148091cbafaa0704008900000393a38a9905ffd7c4f50202abcbd9bae2bae607a7a7d2cda9fa19a3d5a19cdf0704008940c3e6d9a501adf6eacec1020aa799dac0b9cf2096bdc390f96fa7dbe1a0070400890000000030a39ccb09b4bdfc8f02558b97fcc3e28436ddb1c1a782070400890282feb985d70396c1cc94ab0202a5f7ea9ba8ae01bd88a0a68a070400890000000004c1de82e373c680c70216ba8797af9ebf42ebaa9bf1e1070400890407070000000000000000000000000000000001f1a7a1aaee06c2e59ce21af6f0ac070400890000000010aae7e2af0fc5838da30261c2da82f4a0070400890eabb7a6db02ef8b87df0261e5df8486f20704008910978581fd039e9acd990261f7a1c4d09b070400890ab6ba99e9028af2859502629aa6c5e2ec070400890ab9feb49f028bccbdd30262ceee87bee70704008901e18ba7d70ccff0ceab026394f889e48a0704008912ff9793c310898ccaa70263b7fd8af6dc070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d900
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk79 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x16bec99d0e8e8eb902038feea5898e9eb704e8d3dcd1f3fb070400890407000016b38aa8ef10bfb581e30208b390d5a8ce0704008912c3b0c0c50fdca386c10208fefecedfb7070400890bddf7ea9d02acb1c8b90209e4919ba8c40704008907b3c6e7b913c0c0fea5020a96dac1cd8a0704008911e184cbfb1bcacd9bff020aafff94dfad070400891ddd8ef6b70bfa82ee8b020ae2c8bb83f40704008918e2f2c7d110fc96d4dd020afbed8e969707040089000000000000000000000000000000000000000000000000000007d3ccb5cbb4ffe308b4d385fd9685c70202c283ecddfabbc5c403cf92bdbaf3dce10704008907f8f4b88c9b05d784e1f69f0205fdf095c6b48c08cdbe8aede9070400890407070004070700049bd2fb1dd78fff02059a9ca3e2c0e38406ef91c2ffacc0070400896ed992b8c31691ea8ba70207be9497e6e2c509f0afe088ee0704008900001682a0ccab04b3d3a8ef020afed1f5c5a2070400891c9683b7ef20d5d9dce3020bb7b9e1dbf2070400890000000000000000000000000000000000000000039100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
  have blk80 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk79 (.nil))
      400 593 0x29a28ce52eda81e102028086bbd08dc9b603c0fbc79dff97070400890ecce4eed88305f5ddcfdfe70203cdce83ebe0d006a9b2f3b9ae07040089000004c0f0f8ad06a7bcf0890206d78589d9eb0704008905ea92fe9f01079bb4e2baff0705008907efd8bab70cb1dea28b0207c8ff9dd186070400890bf2fea1dd1880ff99f902088daef6b2960704008919b4bee1f50ff2d990b10208e8c3ecdeac070400890297f3efb10ba096f9bd0209968ea7f4b7070400890bcbfbaee30d90feecc70209acf3c5bfbc070400890af492efbf07cbaa87f30209dabe80d5c7070400891193fc8a891987cbc8b50209f1a39ea0cc0704008911a28de1a508ee8fb8a1020a9eedd9b6d70704008900000000000000000000000000000000000000000000000000000000000000000000000009fe988b1eeaeacf0202acf891a8c188c003e7ccafc081d40704008904bdb7aff6a30dc9d8fb828702048fd5e7a1a78606d6fae9deb307040089000016abc3f4951ad999f5d10207b4d9b5cd9e070400890498aa86b91788c7f9a50207e3c3cbc6f807040089139aa7e5f30efaa7dd970208a9e2ecbdbe0704008903efcb88db11b98bbbdf020987b798b0f20704008902abf1e4df0683a6d2930209b6a1aeaacc070400891bb1b189cd0b84b3a6a90209cdd6b9a7b80704008914d389b0b10490ced6bd0209fcc0cfa1920704008919af95b7870589b7be9b020a93f5da9dff070400891bd5b299ab1be1c9c9ef020ac2dff097d9070400890000000000000000000000000000000000000000000000000000000000000000000000000000000004ce00
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk81 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x16b2f1d70e8be3ab0201a39499bb9589e7029e8aefa3add40704008903caa0d6eebb07aff7baebbf0202d6ae998eaa9804d8a6f5d6b6070400890000000012c0cebef911d5d2cde50205cea5d897ca0704008912e3e4a0eb0105e1fbd2e9ce0705008903fae699c113b5a0ed8d02069cfdc2dfcb070400890deeecd0d502e2fc90910206c4a9b883cc0704008909a2b9f0a706c1a1f0bb0206ffaba7f9cd0704008906ac8f85ef13f2a982e30207ce8392c1ce070400890c8b86b3e30bddadf1c70207f5af87e5ce0704008909cbd9f39914c5b7ff850208898582b7cf0704008912afbcf6ed03d6a5e4c90208b0b0f7dbcf070400890ae2ea86eb06e7dedbaf0208c486f2add00704008912f78ed2b30108ebb2e7d1d40705008907cc9dd9f11492abf9fd0209f58cc28fd20704008904eab58fd70ef7cdc4ab020abba1daf0afc1070400890407080016c0ccb0d709948bfdab020ad7baa7a9d4070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk82 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk80 (.cons blk81 (.nil)))
      400 440 0x15eafaf10dfdb1fd02019ff99cc6e6b1a2028393e6fcb7d20704008909fccaf4a58b04899eb3a9cf0202db8086e4b5ae04b29da0878b0704008900000ffdd7c2a710dbb19cbb020683d8efcda80704008913c6fff7b30cf68cccd70206a9e58a8dda0704008904a895b8b112f1b78ebd0206e2f7b1eea4070400890ce4abf3a914caa280d50207af8fe6ef880704008904d8e2dbd509f9d3c7910207d59c81afba0704008908e187c68f06a0fb82830207e8a28ecfd20704008904c6aeafdf01088eaea990880705008910e087eb8d10ef87d7e90208a1b4b6b09d070400890eaebea0990bf19988850208c7c0d0f0cf070400890fe5eabcf70c95eedacb0209ccebadd1fd070400890a93d995831486f7ede70209f2f7c892ae07040089079f84dd810abaf3facd020aac89eff2f90704008903c9a3cabb12deb9f8bf020abf8ffd9392070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bc9c8496f1b7a302f291afa796dc87026dddc4f7a1e7b4ee01c5e9c4b193bdfc07040089040704070700040707000000000000000000000003b500
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk83 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩],87,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0x17ddd29f21cadcd302018391d6ea84cc9801bccd99d283d50704008904070000000012dfaaf2ff07e6f8bfb302068ddbcfccac0704008908b58bf29b0106d2b5e3f7ba0705008911dcb98d9b0fdaf4e29f0206f4e2ee8cfb070400890ad7d6a2c112adeac28d020785f9b397de07040089128784b0b50fe3b782f10207a8a6bdada3070400890c92a7ace312d394aac70207b9bd82b8850704008904f2c180970d92c392eb0207dbea8ccdca0704008910d38282d907b1a3c2c50208d487f098fc0704008902d6a6e18d10e0e181e90208f6b4faaec20704008912d89f80af03deb9b3a30209a9f8c9cee90704008908adbcacd505dcfbfe910209bb8f8ed9cc0704008909c891bfcb12918ffb8f020a90ffe88fb90704008907c7a5b7f101c1bad7fd020aa296ad9a9b0704008909ecf9939301fc989db7020ad5d9fcbac3070400890c9cbcf589010b899dcbdaef070500890b8ac7b581029bdb8acd020babcad5f0b0070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨43, rfl⟩ (by decide +kernel)
  have blk84 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],127,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 417 0x1db909edd0ee1b692f90207d3d8c7e3e9df0704008900000000040705b50402db020100040702da0401df0204000005aed2e79f0fbef6d4d30207f9f2accad50704008907aeec8cb50589fbf8f10208a7e7a3aada0704008909ed9c9bb70ce4b8cf8b0208b78ea0a086070400890fbdd9e1a9038cabc6d5020983d190eae30704008902b1b59eab0ba5a482ef020992f88de0900704008905958ce9c10fb9e8d58d0209c0ed84c0940704008909cf9ab1ff09918590b30209eee1fba099070400891186c4c2db03b4c0f3df020a8daff58af20704008911cdc3ccf10eaaf3d8fd020abba4ebeaf70704008910f58d91af03b182d0a3020ae999e2cafc070400890fb7bde8890df3a5deb5020af8c0dfc0a80704008902a1e2afe30eefc6c9c7020bc583d08b850704008910b7d6b99d11daaacbb9020bd4aacd80b2070400890bdaece9b902abe2c8a5020bf2f8c6eb8a0704008902b8f2ffbb0ef496d9bf020c829fc3e0b60704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
  have blk85 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 422 0x5dfe2f08706edda879b0214daa991f6b6070400890cb2f387e105aad3e0ad0214fef09febab0704008904b2bff99509b8a9b4d10215979fd3e3fa070400890abc84f5970dc18dc5eb0215bbe6e1d8ef0704008903f1a7dd9f09aba4c8d30215ecc5c9ca8c070400890c8ae9c0b302b5aed9d7021684f4fdc2da0704008906f1b1b4f90ce5b085e50216918cd7bf8107040089079cd6e2ed0793be84c90216a9bc8bb7cf0704008906eed1aa8901afdd88b50216f2caa7a1ba070400890396d5f59103becdf69d0217a3a98f92d7070400890dd295dfc505cac18bc10217bbd8c38ba5070400890af48bb98d0584bf83e90217ecb7aafcc20704008901f8bfcea10be6e68aed021884e6def59007040089099abecae30ab3c2dec70218a9adecea85070400890b86a18fdf07f5b3a7930218f2bc88d3f00704008905e2aee7e509dbbfcae10218fed3e2d0970704008902a3e7c7830befbaefe70219eca98caef807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨216, rfl⟩ (by decide +kernel)
  have blk86 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],337,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk85 (.nil))
      400 412 0x9f18fafa704eaa69bbb021091b7b3a7df070400890aeac7e6b50582cb8cf10210ceadf595a30704008907b0a1d1c301bced90a70210dac5cf91ca0704008904f9bda8b703ebfc9a8b0210f2f5838a980704008901a583b49105fbc6fb9d021197bc90ff8e0704008905eaf4c0850111c89af8f0ae0705008906f3c0e19b01b0d9e09f0211ece286e5a0070400890299ce8cd5098092d291021291a994da950704008905f6bb87d706f29ef2ab0236eaec9eeb88d40704008900000000040707ab0403df020100040703d50403850204000008ccd9b9ab0d919eb9ef0212ce9fd6c7d9070400890ccc95cff302c2b7c3970212fefebeb8f50704008909aba4e5e70ab6f0e3fb021397adf2b1c4070400890bbad0b1ef0aed938ce30213c88cdaa2e00704008906b5b0e4bd09ec8ce3d9021485839c90a4070400897bafb9cb05f39cc98f0214919af68ccb070400890bb6a8ccc50114ce91b7fa930705008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
      (by decide) ⟨168, rfl⟩ (by decide +kernel)
  have blk87 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk82 (.cons blk83 (.cons blk84 (.cons blk86 (.nil)))))
      400 501 0x407018f97e3ced7af59dcdbad86a30201b0f4b5ebd5a9ff41a0fe8cb5c507040089000000000407000000000be8e3e6bb0af6b0cabf020da3f0a896c9070400890198abaeef05f98293e3020dbc9fdc8f9707040089040700800407008000000000040735f3042504dd0654206060010805010004071af9040300000bcc8aec8f010e85adf7f9860705008904070bbcd4bfad010ef383a1d7e6070500890bc6e9f18f0ddceec583020eff9afbd4890704008905de9d87a30cc7f8e387020f97caafccd80704008903959bb2a506abcbe1a1020fecf0a5b2ea07040089000000000000000000000000000000000000000000000000000000000000000000000000000018a692b30ebcb6d70209c0adab9285dbcf1ca4e39e97f9910704008904ccd9e281e301f79188f4c7025ccef99bb8bf0293d992bfe10704008904070700040707002893c3831ba0d9e7020cc4e29e87e5d3cf2292b78de49a9c070400890183d7bcc0ab04d2fced88ef026f8bbf9eaf9302aec5b78ec607040089040707000407070004070407000001a3d1c6a1b305c6dad392d70202bde5bbdcedce02e7fd90d6fe07040089000000000b81c791bd0106d1c5cebff2070500890d9ea9bdad02d2eed9890206f093c8aac607040089000000000000000000000000000000000000000000000000000000000000000003f200
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk88 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,2,true⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x9f8dc849906acdadf850201bcf4c2e2c2ce02cb9edcc3bc0704008909e8fbc6b706a9c7b98b0201d284a5c2e3ea02d4a7ae9b8f0704008901c6a2abcf27d3d5c302019390aab59ee68c01e2f2d0eae3ee0704008902fab7de81fb04d6fbe1c1ff0201f492efa8dbd20704008904dfda83e0c903d6b2b59cf5020285aff6fca8b10704008904bfc8b3828104feb2a5dbcd02029cac8196b9b00704008902d9c482cecd458dcda9a90202a7ea86a3c1ef0704008903fc95c585f765d18de7cb0202adc988ea868f0704008902ff9b8588e30686acd0aec70202b9878df78ece0704008906889eeaa0c503f88cfcf6c10202bee690bdd2ee0704008903b885cba7f10286b7dcbffd0202caa495cadbae070400890000000000000000000000000000000000000000000000000000000000000595cae7b101028c92b38ecde80381d2c6d1b00705008908c5dae2c7089ffed49b0202b8ee999df9e8039cecbbd8a40704008905eac4e2ef05c3bcbee302028cceb2a7e6fcc102d4b5dcf4aca007040089040707000000000000000000000000000000000000000000039a00
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk89 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,2,false⟩],35,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk88 (.nil))
      400 578 0x4076f6a000000040701826f0000040701a77400040701da790000040702d1018104070581018400040707ba018c0000040707ae019b0407079f01a20000040706f301bf0000040705f801f7000407058802c5040704ac02cd000040008323fd9dcff8f740bffe8ed0cb0202e188afddb8c68808cea0b18deef41de599c5c88f07040089000014f899defb02818ef38aff020c96ad9cbf82da26818d97b1f90183bed099c0070400890000038a9c86874eec819b02019effe1a9fed1aa33a1e3b4c6b60704008971fa8de08316e59cace70204a5a1ea83a28001b18beff1c1070400890000000005abe7b7bf07ce8198b30215848ca794d2f63ecdd79e9fd007040089040707000aa09bb5e706b4cde8fb02199d87e9fccdfa44da84fd9a8d070400890407070006cac3b8cf05d6d5e9c302518de8c79bc2f751dfc88faae50704008901bdb99cc6c125f1ec8e8d0201dcd8d19fbeec01deb788a7de070400890000000006e6dad6a703c59cd9fb024eb1abede480b667b7effd89960704008903ebacbfe89304b99caad2b70201bd96af80b5be01f9d0fdaed5070400890000000003aae9c3c70583c3ebdb0252e5958d8b94b67fd6cee7bae407040089029bf9f8eddd04c48980bdf90201b3c1a898e6e50294eaf2b5cd070400890000000006f6cc9a9b07f6c8c5df020195d3bcd2fc9f029df3c48da0070400890407000000000000000000000000000000000000000000000000000000000000000004bf00
      (by decide) ⟨17, rfl⟩ (by decide +kernel)
  have blk90 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk87 (.cons blk89 (.nil)))
      400 573 0x407736900000407018f6e00040701b3720000040701fd79040703897c00040703db01830000040703fc0190040703e501960000040703e001af0000040703aa01dc00040702e101e6040702cb01eb00002f008310eaaab68b1dc0ddeb970209b6d0c0938ab6ec1db784d7f0d2b865e7f4c4e3830704008900000046fd9aa2a9c38e01ddcbc8d297b605fecaceaa8a07040089000010c69ad70111a9a4b3dcf5ebdb368aa0bdcad6f101bb8ba0e6abe9070500890060b1d68798e7d802acf5ce9cd9f00891828ecebc070400890000000001de9f83db02c2a7919f021bbff8b4efc4e1cd55ed8ad3f288c702a980a4eea9d6070400890bd2a581accf168384a5fcc30279af82f589c8ab02faf3cad4c3a10a9ee6abe689070400890000000045f38ed7d7010496b69494e1fd0d84b8d7f5ee2d8bf4c4f007050089000000000000040700000407001fd8fb9bb1f3d49e62f9d1ebaec3c602d6a8a284dbda0704008900000182d2adf4ad01949882e7e90201b0b1efce95fd9a04a6d781f4868e0ef186fc9be307040089000001bce798cb01cfcabd8f0232c1bcce84ccbbdd019dd8f2a5c9d5d704a1c4e8e6a8a60704008910c0bbc5c0ff15add2cff9b30201def6f893caf9fb05b7fcd7f29bf112e7d8eeaa990704008900000000358cc6c9e3018283959dc70207d5d1f0e5b18917f8d0e6affa52e9fbecbc0704008900000000002ad693d891f801859cc9fa9003ccf0d9dc07040089000000000000000000000000000004ba00
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk91 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 430 0x49ec89ef0121b285e3f7a9c93082f8bf97b8070500896cc0fcb9c3659a90e8a7023ac3b4b3a9e4549694db810704008900000000738acafb02aa86deff0224b28d97d0a0f8388fcaa7c2d2070400895792a6f9f53cb3cad8b1023af8f1cacfdd5af3becaf5070400890000029adbefe301c287f1c7022b82c6c4ceead63defc4aef498070400890407070047dac2cb538cee8f0235e98ba6a2fcd94782e0dcddcb0704008901b5bbf3ca930184fe9ab8b7024db1b2a8c088668f84b08c07040089000028d1b2db029b94f3df0242b8c1ba93e3c75499ffa7bde00704008904070700028786a5930282f1c3b70249b38b85b4ec875b9bb99bed8c070400890407070001ffbf8bcb77ede38f024fa2a6c8b792a25ee9d0e9e4cb070400893aec99e9890162becdaaf09e75e8e68aca07050089000002c6e2f5f302d4b2819702578a83f7b9b4de66a0f5ad939a070400890198a5f4b39158bce0fa9d0268939cd9f4907aa781ffe907040089000001ac8482e301f0d7bcc7025dd2ec80c3d6fa6a8a82a2caaa070400890407070000000000000000000000000000000000000000000000000000000000000003ab00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk92 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk91 (.nil))
      400 429 0x1f9c5e48b01bbb6d5cf025a90dca29ee0b3f301f5bb93e5b5e5e60704008917add7f6eef324b9bbb1a69702069ed0b0a2d9d210fefea6eee307040089040707000407070002d0f1d6b501ccf2d2f1020fa0c394c0f4be9807b6a3cdd0dfc7070400891dab84e6fdbb0fabb68cd3bf0229c5b4f597c9d8149bf8d4a4db07040089000000006cebf7c09101649296b2dbfc3781dfa0e2070500890000000001f18ffcb301b9df8dd7021e978ae8e5c0dc19cad5bb94da0704008976d296fd8f34de9cd1830248eb93e2dbfa3ddf8990d20704008900000000028fd2f7c97b8babf5020eb8d1bfa6b8deaa0ec798d7feb78c07040089099ce2dd92d310daa7bddaf7021faac886ab91c61fca9298c3cc07040089000000007cf0a5a0a1399ab39ced0243f7f6cdcf9544bcb380c70704008900000000040701b3a68e8301f291bee70216bfb4d4f2f7bc28c786cdab8a070400890407070001dee8ce8b71a9a3cf021fcea19987bbf82dbbabb6de8b0704008901918ab1c88d01b7dcd6f4e90238fbe3d9879551f786e0af070400890000000000000000000000000000000000000000000000000000000003aa00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk93 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,3,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x7b0ea8cb9268fee87a50205df8cb7cb9cf50aad9fb792af0704008919d6ccc2bd29e49babd902069fcbbfbfb5a70afa82cfe2ed07040089159aceb993049ef68bb70206f9809daaf2880ba0b49c8b8c070400891fe38fdda50fc292faa10207f0d8abd5c3a80c93c98183ea0704008922d4a4bc8919a0da8eb50208eefeddebd6800ce0ac99d4a807040089188b89dde320a6e4c9c7020aaca49ff8b7ee0dd3c0fecd85070400892885f1e5cb1aaacffd8f020bdc86e8e1eece0eed87afee82070400892680e9fc8f07ccfbcc83020cb7c4e0aaacf30fb9eac8bec00704008913f694c5dd1fbc99f7f9020d95b7c5b1f99d0fe09c94e6df0704008926efd1a3812cb682d8cd020df6a8b9d88bf310acffadb79e070400891de0b987b718a391b78b020ed9ce9bbdaccd10d3b0f9dfbd0704008921fc9ae09b06e5d2939f02118ef3fe9dd48511a09492affb0704008902b9e2eb9509d3bd96d10213e6f5f6c3bba413acefa8c9d50704008900840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk94 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,3,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk93 (.nil))
      400 515 0x407018e018c000407019b018e000000000000040701be019900040701fc019d040702a0019f00040702d401a3040703a201a600040704a701ac000000040704f201ba00000407058401c900040704ff01d60000040704c701f1040704d701fd000407049d029a0000040703ef02aa040703d102af0000040702c802c000000040008303b3edda8bed5795f8b5c902019895938088ddacc602efbf93a99ca9ea07e8eacfedc4f4070400895dbe9eb18b12d99fd6cf0206cbdab5c5b7f6890ff5d0dad5cace2bada5aad5f907040089000000000407000000000a98d6da94b6fd08edbbdba5a5b90202ddc7c3d7bd9a8ed905f6aedab7a393da0ea7c2f4fbeac80704008902cb9f85f4bb04a7ea93f0bf020f99addd82feddd620fcb7e897ebe94fd0e093e2c907040089000004070000000001a0c8a8930195b1a9b7021890a5c9dbc79c8a34ac83b5cfa7ba7eb59994e8c30704008908ccd7e1f1a701dc91c6e3bb026abdfe9eddcfb201e78291f09dbd04adf6d6d2cd070400890000000012a8f9908503d4fed081020385e4d3ec808e07adafbbfff70704008909aab4819f0b83cdb4d30203e6ffbb97d39808a0c4a0f8d5070400891cc8f4a2912199c6d79d0204aeb1b7e789970993d985f1b207040089040700000000000000000000000000000000000000000000048000
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk95 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0xee29cffc314d79dfee70202e6feb08aafd905f1a4baf69c0704008904cca181c50cdeb8eec10203979bb597bd940689fb87fef70704008914c091a5fb048ce9edff0203d8cbafd6f8eb06d3feef9989070400890a98b58dc70dedd6bddb0204828691a9a3890785ac89aabf070400890bf7dbe8e91a8390be950204bbc3d3a9d2da079e82d6b39a0704008906f58ad1ff0d99e7cbb3020588bc99f9998e07e886bdcdac0704008913e0afd1ab0fe2bbe4ef0205d9d4f880f8aa0899b3d7dee2070400890689c5b1c50106d3ad86d9d6a008e3b7bef8f7070500890f89c1fd9108f6a6a9dd0207c4ac8ff4f9e409c691f39be00704008911b3c6de9d0fa6a6e7b90207ff93e3dfb48d09f7bf8dad960704008904b8d980e70cdac487fb0208bbc292cb8da30a9095dab5f10704008913bbb8fad315cfbd97b70208f9e5fda0e4b50ac1c2f4c7a8070400890ee2c9efd514d7a6fbd10209b9d0c2f7dab30ada99c1d08307040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk96 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk95 (.nil))
      400 593 0x4070190018c000407019c018f000000000000040701c101990004070280019d040702a5019f00040702db01a4040703ad01a700040704c001ad000000040707c701bb0000040707e301cb00040707c901d800000407078401f30407079d01fe00040706c4029c0000040705fc02e6040705c702f80000040703f1038d0000004d00830407000000000b81b7c4c906b3b5c7c10201a799d2a19e8af7a102eaded7abf395bd06ec86bd9aa9b2070400890407000000000eaab794ed01208daaacc0d0c74dc4b5fcb1e401d3949b948b0705008900000000000004a69fff02fafeeb0201919dcb9cddda98d9038bc2fb9587aee00999afc1fd98ea0704008902fed4fe9aa10385dd99faad0206a89eafd3fe95e611999489fac1e13398a3f9f5c7070400890000002391a5accdd2f25fd7f8e3d8ec029ceaffabd607040089000000001b9d9b89518af5950208dfa4f5a982a5c11a83eaf58680e751a1e9f0c4d10704008902eed1e5d8c501f4f2d59ba10226cbf484baa0ef72f0eba28ccd02e6d3e4ddf3070400890000138bad82c903e8d5e6f50201b2b9b4e4b2f204939985a7e80704008903e2d8dcd30cc9aab3f70201cc8dff9febf204abefd2b0c307040089039db994d152d89ddd02039fa8c5bd8896ac01deb6f5c5d48e0704008906bfb1c8ca9f0a94efcdfbd30208ea88eecfa2bb04dd9cecc1f9070400890000000006a696d1e90102b98c86cbbd8e05a7a0d3dc8f07050089000000000000000000000000000000000000000004ce00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk97 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk92 (.cons blk94 (.cons blk96 (.nil))))
      400 604 0x40701887c040701927d000407019e0180040701ad018100040701c0018500000004070282018e0000040702fb019600040703ab019d0000040703af01ab040703bb01b100040703af01bf00000407039701d7040702f601da0000040702de01e60000040701fa01f500000031008368bad2cb62c9c4af020de791f2e797b4d3298ca9af86bfd50180a6bcbbbce6070400890000040735e8b88ccf0ae1d882c3021eacd3a5e5a2aebd49a5e692e8bfcd01c7ceb6ef94ac070400890000000004e6bebdf503f89ffcd50201a0d38a97d592ac03de9b83c3bbf20bd4f9ebe5a60704008900000000000ecdaf9c89a6c02bbcd18398d20187dcc1d1da0704008900000000000000000002afd09aa8e8d9c99e06baf2f8d9b09a80139dbbaeddb3920704008905a593c8ad8d07f0c3ebfee9020d99dfd7fa96c98c23f9eee7aee3c46b82c9eca0820704008900001da484a5eb2be8ca84af0249bbdfc8ecd9e501c88a9a87e19404d3cb839486070400890000000398e5bbc9bed808d9a7b2cae619f28493c407040089000000000af2f4df0bacbc93021786bdf89ae9f2ba44ceeafdd2eae401d69bcaefa4f00704008902dfdceeefc3048ad3a3dea70265dee4ffd18cb402aeedc1bdb5e607b1c084cfa50704008900004aa4e6e8974d9efcfceb0203c1839dcbe9ff0ab8d187dbd920ccf3d9ca070400890000000001bdaba0bb25ef86bf0244a8a6f8fcdbc2ee01cbadc7a3d2c080070400890af1b0b4aaeb1f8cf5dec5af020599e8cac7eede0fbdfbe3f3d007040089040707000407070000000000000000000000000004d900
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk98 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x181f9b4efb6cea502c3caf084baa9a10265bb9484d0bbb8a8019cbcb1b3ee9aea07040089039093eecb88eb5083fcc29baf0201a4b2bdbecd8d8301fdc386f691860704008900000407000001b89886d30a96bb9af702029edad0d0e1a807040089040708000592cebf830af5acbfe70203d99b96839c0704008909edb2e0cb0bedf3e08f02038699e6c7b5f0070400890407080005d1aaf4af06898a97a3020497cb9ea4c5070400890bd2d588bd07a2f981d90204a1fdf4ffb60704008905e483c8e10b85d0dbad0204b6e3a2b5990704008900000000000000000000000000000000000000000000000002dbbf9c91f4eb9502d5a4909caba8d1020184b2cfeeb7a5eefb01beb4d68c909fb00704008901f7e3f18d9d078fb29bcfb90202baefdfa79df303c4ecf7e7e80704008904070700040707000296d2c4a3b4b98537dda7a0d7a5810201beb99ec7e5cf8bea01fba7f3c5d5a2ae07040089040700000892afd7feb507b78990d2f1020389f6ae9fa2de0487e8dcd8da07040089000032f487ad0b9a819b890203b6acd8d3958f07040089040708000000000000000000000000000000000003aa00
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
  have blk99 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],71,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk98 (.nil))
      400 519 0x407748e93a2a8e3029e8fdbf2eec70269a2c4dcc9acb901b8cacaf4ddbc07040089000003ebe1faeef562ad98c9b10201bde3fea69bdd02cce295c89a07040089000009b581868301f1809ae70201c8c7f1bafec107040089000000000407029d040100000a91fbdf9d06bd8ff9b90202fbd389d19f0704008906bf88effb03c2fdafff020282b3e992a29b070400890407080001a9020000040701a8047f0203000005dacdbeb307e8b5bfd70202dfd7bebe83a3070400890407080009bccda1f70ae5cad3cb0203e2dc8287ea07040089018702000004070186046b020300000181020000040701800402000007acdd9adf05f5d6d29302048899b9becc07040089000000000000000000000000000000000000000000000000000000000000000010a9fa89017bdcdecb86a0bc01c8bbc3b0d7ef0705008901bd94a8ebd505c1cfceaf910201d8f8b1a8a3e902dfbfe89aa70704008900000000040701cb0401000009bfabbea3010399a690be9207050089019f0200000407019e040200000ab9c4cddd08f9c4b5f90203dcd7b8fd840704008908ab9dc4f903fa8fcde50203eff7e98f8107040089078ca892bf0103f9c88198840705008909e9a696cb01048ce8b1aa81070500890ba5af9991098f8cf89d020496b8c9b2fb07040089000000000000000000000000000000000000000000000000000000000000000000000000048400
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk100 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 449 0x783fabf9903a99ab3850201a3efefabafaa0704008900000995020000040709940404cb020100040704ca0402b30205000008d29f9af905c7d6ebe50201ad8cf3a8f6dc07040089000006ab020000040706aa0403990201000407039504028d0205000041a0e8e907e1f4c8950201caa68ca4c9c807040089000003bb020000040703ba0401df020100040701dd0401d30205000006bed883970102d7ec8dd59e0705008909c0d4a4d903e8c5fac502028081e1a79dea0704008900000000040702910401000007cfc1d28901c38d90b50202afc4ccb2a4830704008904070800018abdcaf107f0c78efd0202c8e88efae3e4070400890407080007aeb4d8cf0991abdec30203a8dc99c992070400897596af9105f78a969d0202f0d0838b9fa0070400890407008000000000040701b50401000005c7eedce106ee829fad0202feb3ae91dcd007040089040708000888cee9d905b8f9fbc50203d1949fc38f0704008905b8decfb704f5e3c38b020489e2db87bd0704008902d0f9b5c143b1f18d0204a6cf96f9db820704008904070800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003be00
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk101 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 454 0x13979db507e5a5f1021b9ef3c5a59bd3b3318e9fcfecc7b5070400892d91c582a7b76df2aeecbb8b023b8ce6fdcbafd76ac5fac7afbd07040089000026ecd2d6ad7597bafe890201809bcfade7bd01e79392d68f070400890000498ad88f05d6c3f88302019ed6ab809ee50704008900000000040719bd040ce502010004070cde0402e70204000008b8ed8ce7098db1e8fb0202a5e3efd29f0704008907e9e48ffd0102bda381affb070500890894abfe8701d0ef999b0201d7f9cdf4c3c8070400890407080001a5f2eecf028ebdfcc30201f7f28fedeca50704008900000000040702c10401000006bc8ef7f3010383e0b6c9820705008907e0d5dcf308fbe0ac97020393b597dce30704008901d9020000040701d80401950203000001c9020000040701c804018902030000088fc6f6fb05aac2caff0203b2deda84ad0704008901b7020000040701b6047f02030000069ee4faa108d4fcfeed0203f99c8f9db40704008907d8c594b1010488f0f0b19e0705008906cdafcbaf08dea5c2a30204c6dbaba4ca8e0704008904070800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c300
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk102 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 433 0xe95f5f506e584b10214e8ee9b93bc84ef208dd592dee5e3070400890182f088ff89b901acd8f39be8a50232a3f1e89eb4a54dc59d81f49c07040089000004070000000007edee93c901c99683f50201c2dcc0a5d49f070400890407080007d5b1c4c50102c1b2b6f7a507050089028ae992b103e0c1d0bd02028982a4a8f1b7070400890407080005b7cf9bb90102ebe1e2c7a30705008907a2f7e7fb0102f2e9d4bfa30705008905f4b4f2b7010380f9b8afa20705008903e79eccc905e295e8f50202cdf0a4ac97e807040089040708000588c6849102d7a4a79d0202e6cca0eba4c40704008900000297020000040702960401a70203000006d0f5eb8f08808aaf830203c7c8abdf9c0704008904a1ebe2fb0498a8c6ff0203d5d88fcf9b070400890286deeda1078aec95ed02048db8e6f0f090070400890407080006e2c3d1970103f1f7d7af9e070500890000040701af0401000005bad4918b01049ca782ff9c070500890584e081e10104b1bed8e79b0705008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
  have blk103 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],127,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 457 0x28aa2d8ab01f38cc4ef020392e581a7d8b407040089000003c7020000040703c60401e5022d01f11c01b7235d080108050100040701e30401df0206000006ef8dd79301afe991b70203acad9ac8db8c070400890407080004d8d0ccb70103b5afc8dfc70705008902a8e7c9c303b786a8a70203e1ebd0a985a5070400890407080004e7fb9df30103db8ffcc4940705008907a3a0acfb07b1d088ff0204b7fca985a0d207040089000002a3020000040702a20401ad0203000007acd2fbd305f5d4cbf70204e5d8b985b7de070400890000028f0200000407028e0401a30203000005f69186d30493a89af7020595978bbcaaba07040089000001ff020000040701fe0401a70203000006bad7cfdd079cdb8ff9020493e0ca9b840704008904eaa6b88b0104a6d0e48dae0705008905a0c884b302c4adcdd702069cbc9de8b8da070400890407008000000000040701df0401000003daa78cdf0598b29c930204bfe6b1a5de0704008906a3c692d10104dfa1b1e4a2070500890000040701cd0401000004c0d9fda30104f291cbd6c907050089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c600
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
  have blk104 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk99 (.cons blk100 (.cons blk101 (.cons blk102 (.cons blk103 (.nil))))))
      400 467 0x393c8f510b9dbb1020593e3afa49eb5c40e84eb9c80d2e30704008902a08d86e28d01aecdab86e9022dd69190bcae7cb1b1afc20704008904070700040707000fd0a9a50efee8a10210d79290efc3f9b213fa988aceb28e070400890407000001faeccc87c501bdd2f8c1c1027bdbf1f3e0890193ffef91ca070400890000000006aedbcac30102c48eadb1e00705008904e0f3ccdb03f5bbf5df020289f680b5ca840704008900000000040714a7040a9502010004070a930402db0204000006ced7e4c107a0db948d0202d6fec7a48207040089068d85e3cb0102dda3faca930705008906d490d2db07a1e6c3df0202e9eee196a9070400890000000000000000000000000000000000000000000000000d8fa6d50ac4ae91021f8bdce9c7fbef9c3886dbd0ab9ade0704008901c6eaeca096c101cef1aacc9e8d02419ef2f1d2efcf75cf91e9ddb907040089000004b6bce0bcfd03cffbf7ac99020188f3859bd2a001f6e6eae0d2070400890000000007ab8880c105a69f808d02019296edf1def0070400890407080000000000000000001384aad503e7a291022d8ec4e7e88cc5c151aab7c5fcc98307040089040704070700040707000000000000000000000000000000000000000000000003d000
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk105 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],347,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 414 0x49ef6e493039995fab70206ea9da6c79e0704008902afbccbf10106ef9ec6e4f00705008904f1020000040704f00402e7020300000297efe997059192e1eb020788a4e7f8ef0704008905a592f3cf03b481fdc302079ca9e8efa50704008941b9d18903cffc83b50215b1b0ebbddfa8070400890407080004a9f5e1e905c7faad95021689f58c9e8d91070400890407008000000000040704ad0401000004e08fa5f30107c4b3eadc940705008903919ef88d049390a4e90207d3b7cbb4f80704008904e2eaf0850290baf0810207e7bcccabae070400890000040704830401000001f5d4b0e9058aa6f095020885c48ddcff0704008904dca5d68f01089ecaaef1860705008904e49187c90108a3cbcf8ed3070500890000040703d904010000059db1a69104c8e0e19d0208c1d390c0a00704008903df98dddb0108d0d6f1998c070500890486c8fdb304aacbf2d70208dad9b1d4a30704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
      (by decide) ⟨173, rfl⟩ (by decide +kernel)
  have blk106 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],271,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk105 (.nil))
      400 422 0x5e4e2b9e105eda9d8ad020ba7f2add1cc990704008904070800029af390c901ceefdcf5020be8bcd0a4b3e80704008900000000040709b70404df020100040704db0402b3020400001f9590d1069de9dd020c94a7d5e09ea90704008900000000040708f10404b9020100040704b80402b30204000019d99aa904dea7ebd5020caabb9fffc59a07040089000008d3020000040708d20404ad020100040704a90404000003a1a5ceed05acd0dcc90205e2fbc0a7f40704008905c7ca86bb03baf3b4bf02068684a1f7920704008903d8f0c5c705b7dfdadb02069086e2b2ad0704008904cebdec9103a2d7af9d020f89c5d2c48ee90704008900000000040706a5040399020100040703920402bd02040000068d0200000407068c04038d020100040703860402cb0205000001cdbde88901bfb1eeb50210ed8cf484b0a80704008900000000040705c304028401db080192029b34100108050100040702e10402d10204000002b9e0b6f102ebab8afd0206d19785b39b070400890000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨135, rfl⟩ (by decide +kernel)
  have blk107 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk104 (.cons blk106 (.nil)))
      400 469 0x2cb9ab508b6def10210b5dfcfd1cbf4f607e0dac1819cda070400891fdb97bcf1a906abeb8c96d50238e6f3ac8e82ad1aea9cfcdfac070400890000000004070000000003dfe8adcf0104bdd298d6fd0705008903cb9be7890104c2d3b8f4ca0705008901f7b0c1b102de87f3bd0208afcdbe86bf800704008900000000040734b1041a9f02010004071a980402fb0204000003ce89d9a101f2dad1ed0208e7a1c3a4c8d90704008900001ebd02000004071ebc040f9f02010004070f9e0402ef0205000004e8bbd7d103a7f0c4dd0204e0dafaa6970704008905eecabaf305efa4f2970204f9e19bba9a0704008903848ffbc105a6e5ff8d020a96d7e1b0e0b90704008900000ea102000004070ea0040797020100040707900402cb0205000005a9bbad91029ecafc9d020ad3fd9af091a0070400890407080005c2b686d902a3c9f4c5020b92d781b7ebea070400890000000004070aeb0405bd020100040705b50402b7020400000000000000000000000000000000000000000000000000000000000000000000000001f5f0c50c9ff6c10203f48b8faebbaf920bd0d0ddae8480070400890284d6e3fa9501d3ed93ebd1022689ffa0c3a271acd190b007040089040707000407070000000000000003d200
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk108 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 458 0x484eaf4d104b2d7bddd0220b2eebef0e4f034befbf7daa90704008901afb79f81ab238b8699ef02469fb7f0eff371e8b3d3fd070400890000000001af87a3e102fbbfeaad021ffbb5e4c6eec63885ffcfeff407040089019fd6f8d59d01c6e68097b9024384d6a4cec775c5c8b28d070400890000000004070390df9ab9049bbbc5a5022b8cc398c198ae4bc8e7e4eb9c07040089028fd0b4c5cf02b8d8bba7c3024dd5aab581af018897b088dc07040089000004bbf8ae9901e59be6850231a1ffa5e5deb84fe9a7aed3e1070400897cab8c9ca1019dd1dcf8ed0256acf6bbc1e5018bf4c4e6eb070400890000048aee988904b3f1deb5023cbec284c5bfda5da4a1fde0a80704008901d786c1edc772e3d0e2db0261fce5f9e9ff01978c83819a07040089000062fcb18113e5d6cd0247c0dc808fb2da66ebbafbede7070400890407070001a890bff902fa8ebce50259bacec8ceb5f376868ba789dc070400892494ed9b9102ca989fd29d020180d08deccdb701a9ddead7e90704008900000298e6f7c4d9a97ae5abb08ed5026eb7c5afc5e8d0018bfaace9f0bf07040089040707000407070000000000000000000000000000000000000000000000000000000000000003c700
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk109 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨47,1,true⟩],137,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 408 0x7983e7e9ef01c4b9c6aee30263a9828ee6bc070400894f81fed3953aeecc90d10264dff4fda58c070400894e8689ef8b01bbed99fccf026bf2b3a5de9d0704008901c9888ec2b101d4bab4c0bd026da9a6949cee0704008911ec8caad32ed0ceeef70271cdfedfd8de070400892e9fd1bfed099ff6d9c90275f2d7ab94cf070400891b8bc1f5c15bc58cb18d0278e0bd8891f00704008901c79282eae327ea80c8c7027d8595d3cde10704008957e982a3fd0192dfcc8799020181a9ee9f89d20704008911ede09fab03c9939fef020182e0e18dc8a20704008926abc69dd932dda79fc5020189f39fb681b30704008922cca8ada701888d86efbb02018baa92a4c0840704008939f886e9bb36d380fbbf02018e97f881bda4070400893798c5e7e1368cdaaead02018fceeaeffbf4070400890185d7d6a89d01c6fdc2eeb9020198989c86f3d607040089358ec8cbf90acfdba8e50201a0e1cd9debb80704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039500
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
  have blk110 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨37,1,true⟩],499,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0x649c83fef77aa88feccb02029cfe87f787b4070400890198fb9ecaf30184eeaee29702029fa1a6b5aa9a070400894de9aac8d953dfa3cec50202a2d69492deb3070400893bac9acd8d01949da1f5e90202a9bfefcdc6e60704008938c1b789ff0193d4dae8b30202aad1beecd899070400895a9debedb9019ab3fefca50202b4f08884f4e60704008960dcb4e48713ac8ac79b0202b8a4f5e2a8ff0704008931b1edc5e94e87b181950202bdfd81fdffff070400890183cfe8b70188c8acc88b0202c1b1efdbb49807040089739394d19d019fb1edc3b90202c4e6ddb8e8b20704008934fa9a858f70ee94a1830202c5f8acd7f9e50704008975d8969bb539d0abcbf10202c9ad9ab5adfe0704008914ddd3fbbf48a9df8bf30202cf85a6d184fe0704008976e9ccb6e501a08ff8d7e10202d2ba94aeb997070400890198acf197931ebc96d1b70202d5ef828bedb1070400897d97ccb7fd01a1b2df8b990202d780d1aafee407040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨249, rfl⟩ (by decide +kernel)
  have blk111 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨37,1,true⟩],401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk110 (.nil))
      400 416 0x5ceabcf6a556dfc0f1a10201e59edd81b2ea0704008910eaf2dfbd03aefdacd90201e9e599fdf8b60704008965ba999187019cd3a1d09b0201efbda699cfb60704008966ffcfaa9136d89db59d0201f0cef5b8e0e9070400890d9ac7a19b46e98fe09f0201f6a781d4b7e9070400890197a8c6c98562b8dcb5810201f7b8d0f3c99c070400896af6dcddb315b1ac92d70201faedbed0fdb5070400896cd3f1e28f37e98ada830201fd90dd8fa09c0704008901a1becdb0b520a68fbcf1020280c5caecd4b50704008928b6f7bfcd2a96bf86a90202858c87e99a8207040089518fa3afc932a894cff5020287afa6a7bce80704008901cf96a3fb44c0b993ff020288c0f5c6ce9b070400892bca8392976efe8fd6eb02028ae49484f1810704008931fae5b7ab09fefad7ef020291cdefbfd9b40704008934a4f8ddc370dd8dcca702029694acbc9f81070400897d8e96f99f1982eafed3020298b7cafac1e70704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
      (by decide) ⟨200, rfl⟩ (by decide +kernel)
  have blk112 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨37,1,true⟩],307,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk111 (.nil))
      400 421 0x1feeff82b7018edde99a8b0201afe2d0ca81860704008954cfada2b33381e3b3d70201b285ef88a3ec070400896ab483fb9d15a480e5b90201b397bea7b59f0704008956e48f9c9955c4d1ac850201b5badce5d886070400893dbdf3b5bf2eb1be9df30201bdb687bfd1ec070400890197b788a0e50184c790d9e10201c0eaf59d868507040089019cf1fc87ef0185d2f4d4e30201c6c381b8dd850704008902d1aea0f943bcb9e50201c7d4d0d7eeb80704008921fef7909506e697e9d10201c9f7ef96919e070400895ab2fdc2c3128a998da70201cdacdcf3c5b8070400897e8688abdb5db1e9c8df0201d1f399f08b840704008924a488ab814bb7e9c8cd0201d5a887cdbf9e0704008961a98be0cf35c6f6a6c30201d8dcf5aaf3b70704008960dffab78b35b8a684cf0201db8093e9969d0704008901a2a690f1b120bae9e3bd0201deb581c6cab70704008901808ed6e6893bdb9ef4b50201e2fbbec390830704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨153, rfl⟩ (by decide +kernel)
  have blk113 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,3,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x7ca8f781b918eecb80a50205a4b1b6b38cc410bfd2bfd7d30704008950bba190f5108bed83b102068e82d6cbd6de1297f093cfac0704008925b29ea9b721bfb6958b0206febbd08ed1931383fefdcb98070400897881b299d33282ba91f70208ca97ede0dcb114dc9cd1c2f1070400895bd9aea2e92cadd2fa95020adc81da8e8eeb17a0c98fb6b6070400895b98cdb2e72ca0d996fb020ca58c85ed83d119e4f5cda9fa070400892bb5d0998108d7c39ecd020df8b5a8f8e9bd1ad184b7a5e7070400897b82a891ff32cfb890b3021096ee91818c961d95b0f599ac070400892ebbbae5db09a5befadf0211ccc1e7dae0c11eedcec99184070400896f90809dd5309efcf9910213c8b0d2c4fefb1fd9ddb38cf00704008975c0d18ab331c2a6dbd7021699c0b4a3a8b4229e89f180b50704008942b280edaf27a5e3bca30218fda1bef7c7f623f6a7c4f88e070400896b9ced828563bfbfda81021d92b9d693d0c526bad482ebd30704008900840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk114 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk108 (.cons blk109 (.cons blk112 (.cons blk113 (.nil)))))
      400 407 0x7b9d996c3f98c868417a1b2c08ca8f0bc50bc96becd9b980704008903d9b8e2e58fd503b4c8e7aac3910220f1b5dee6cfa9cc66d5cd9eccee9b02e396ec88ffba07040089000007a3ffd686a11984b086daed02019193c0eab2dfe503c594a887bdcb0c9fd7c8eceb070400890000000000000298b0919101aaf3e09d0232c6bff8a9c9a21589e68ffda007040089000000000000049fcb9ed901dfc5fcc50208d2e8efbdc9f919dedbf2c68f070400890407070001ca8093b10380f1cdbd020aafcaceabc1d51c9fc5e09fa407040089040707000199dfc3c903ea88b3f5021dd5e6b5a89dfc21cdf7b4bb8c0704008968e8d28bd714fbaa82ab0252969fe0f6f8070400890a98d2f1995894c2fd85025c96c3e6adaa0704008901d484e6f3cd55bbfacaa9025f84a9c3aacb07040089000000000000000000000000000000000387a987f102b3f687fd021dc8ea8fabbed82ac3ace0ecc00704008901cab3a7f1e501b9e7e3b6e10247aea1d58dcf66d0f5b9ce070400890000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk115 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,3,true⟩,⟨29,1,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 417 0x40cdade5b14eb6d1c7bd0203aa86efebe3c30ab28f9bcda40704008928a9f2ab8d28e8e1bbe90203eccc8cfef4960bbaa9fcffd4070400891cf78bb6bf47a5b18af30204b3b6a9e3d2e40bfeb7add8ec070400892396f6e6fb17b4e3baff0205b3e0809fd5f20d86d28f8b9b0704008904071ee6aedcef0694bcc5e30207def3b2b7b1fb109fa2b3a2a90704008908a880bcb91284feffa50208e48281a9d7de10e3afe3fbc10704008944d6aa96c73eeed1f7db020a98b9e2bdfac212afd7f68788070400891e9ac3aec316b5bfc9a7020b8af0b3efe5eb13b7f2d7b9b80704008918f2a5e1ed04fda193c9020ca9c48583c4c113fc808892cf070400891ea0fee1db26e6fdc6df020dfdf28981ceb315c8a89a9e96070400890e8098bef71396d0cccb020fddfec7fb86ee16d0c2fbd0c6070400893b87c68b9d2cc8a5b5b90212aded95b2ecdb189ceb8ddc8d07040089378490dfb51bb1829ff10214e5dadfc39ca01aada0d0c0ec07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk116 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 629 0x7ac8db85019fb6bf81021d80c2e0bbb8f42eff9ce1fbe50704008901818cdc8c8367e8b8a8e7023492a8c9a69c0704008901b7fadfdfbf01c0e4abdff30236dbe5daa0fe0704008942b2b7b9b50da3d7f1f1023aca81b3d990070400890185a4c8ec8d68d3ce88e9023fdcfbd5ced40704008974b69aa7e917a4b8bb950242a6b8e6c9b6070400893d93f8cb8b339dab88cf0243cb97af86e60704008945e6eed08734fadca39b024694d4c081c80704008966c1c3c98162bfe6cecd0247b9b388bef90704008901b2a19fa0bd01bfd2b8b9d9024a82f099b9db07040089369a9cbd930aebd2bfb70253848694e7b10704008901a794e2f7cf0196b6ccd1c30255cdc3a5e2920704008965bea4acc562a5c6e2c10259bbdeff9aa50704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000519381bb029e86f3bf0215fda8aec4c4ba8121f2cdd5d2c7c9070400890407000050c4d68ddb01b8dfd682df0239d795db8ab358fa8bf2960704008900004aded3cd0195ee8aa9022a8cc1aba1d49e3cc5e2a4aacb070400890407070054e6d1e501dbaa86e10234d5b0fad9c1f745bfec93b2e007040089019cbade9f9d4edcb299b9024bdd81a1b8db63f6e3a88d07040089000002c5a0e3d502cef0879102418290cdc589a452b2ede18083070400890407070001c6aad49d6b8fdab90247e9cb8785c6e059a18585838d07040089040707004fb7c8e5029ddb81e1024dc8d78286d1975ce5a6a6abe007040089019ee3e789a301fafebdb5870260b09ac3f29a73a5aac0b307040089000000000000000000000000000000000000000000000000000004f200
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk117 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x58b9c3e9cb0183c2e8958f023ee592b48cf00704008950b5f6c5990181f5a5c1850241cfd5f4bdf30704008954b0fafdc349e5b98ca70242c8c1dfa3ca0704008961e8e3ee9d4cbdb4bcb90247a4dcf59ffb0704008952b1d8acc765ed82b5db02489dc8e085d10704008932e0dccdd94388cccfc5025c89f0ff849ac607040089000002e7020000040702e60401bf02030000389faf9bab449590abef024df2cfe0e7d907040089308ab8e0b742c492a08b024fe4a7b6b386070400894b99dde58564b583c1810252ceeaf6e48a070400891ec6aef69b5bbdfa919f0255b9aeb7958d070400891beda49bfd05c9879f990256b29aa1fae40704008930dfa986df09dfeece93025b8eb5b7f7950704008915d9b2d6a13da0ddeaed025c87a1a2dceb070400895fd3cdc0ed0184fb9da6c9025df8f8f8a898070400892e88fc9c977b85f3b8eb025ef1e4e38def070400890be0d2affb57dce7cfff0264c6ebe3eff60704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
  have blk118 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk116 (.cons blk117 (.nil)))
      400 434 0x17a6c19b0292be809f0209a09e95d2978ce307a1f9ecefd3a0070400891bb98df3d8f52ad4b0ebebb10219998bd8bfbcff13e4cb92b9d0070400890000000050d3b2d2fb29b6c8f6ff023ed5d6fff58035eb8ddf9b0704008900000000028bf584a901fff9ddd5020aa4c6a3b193ea9d0aaef598c9ddbf070400890407000000007df180c1c535d19d93c10234b3f09daeb7070400895b9aadc4f12ed9bfe0fd0236a5c7f2f9e4070400897dfbebb79f018b83a3a4d3023cf3badec1c20704008900000000000000000000000000000000018ac5fef90117b5cccae5f59f1ef3cbfeb4d1070500895faabe98ef0191c5f9d1e30232e3c6c1ec924380dd86a9070400890000000002cdabf7ad01c9caab890216f8d2c18994e320ffbec9b9d80704008901a1bf9be0b90182a988f3a502308eec8792be4599d4f7c107040089000000000192daa9ad01e7dae589021681ddadc9a4e227d7ece7e5b4070400890407070001cd8dfaa502b6eca5a10219afddde94c1d22cbed3d9daa00704008964ccabbac36080f8a5a7022ddcdfa5f9eb5096acadb8070400890000000000000000000000000000000000000000000003af00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk119 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,2,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 416 0xfb598bcd10106a9c4cab4d5e40ddca3fcc6eb0705008935d6fc91fb38d1cef1ff0207a098cbee81940f9bd7a3b09b070400891aeb8a8bcd23fbfbb2a902089cf1a6cfffc50fdbbddafe82070400890407269293e9df35c3ed9d93020ab18da5bae1c4129abdf18382070400893ceabdfd8949af98dfb50206cb8a96ce85a8f10ad680a4d18a960704008920a6dbeeca9129ebf58eb59d020bc5dcb589f6b012daa4a8d0e9070400890000000038c6d9fad70ba7dee5ab020d8cd3e8c2e6bd1499d7cfba9d070400893291f6e7a337f7818387020edecaafc9dcf21599a4bed5ea07040089088a87db8110f5a4d0cd0211999ac3f4fca216d8d7e5bf9e0704008938a7e8d8f91ac884e9e50213bdaccaccc19c18d7f1c3f6b80704008934c8b9e4e547dbcb8de10214d5b39b93c9a819d7beb392850704008949e9f9b7bf3cd5b4dff30215f1bbe59e96bf1a97a4eadfec0704008917958187cb32c4b6a38f021792bee9ce97811b96f1d9fbb9070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk120 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨29,1,false⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk118 (.cons blk119 (.nil)))
      400 512 0x28396a4f088ffd5f60683bfafa0fa84f412e8c8fac7d4ac0704008902fba0f9ad8307a4b3f891e7020ba2ae88e587db9921c5c4d5d9bdcb68dc9b88b6c107040089000028c0c3eec51adcad9cc1023edafeddf7aef401bad6a5f3f29204c6e4e9ecee0704008900000002dcf8ddcfd9c0088edbbdb1d219aae8c2da07040089000000004fa0cca0d6bf8526d0b2e393838102058e8d888a8086a4a10f9b8c8c91eea4bf2fbeddfa98c5c0070400890297ba80c3bc9137f2808dbf9d0216c789898199b68943928991f1dabf01d1cea2e3c6e907040089000005d2bce497ed0bc3d9acf1c90263c6f2f3ffcce002a8acacafcf8e079d96f7e5e2070400890000000002f288a5a50ff0beaca102038f8984b3ab8d09ddf0bfd8b3070400892dc39efcb146a7ac92bd0203cdb3cee0fefa0addbdaef480070400890ef8c4b88b02fec0f1cf02048fe092d297f30b9da3e6c1e607040089338de3b8f719c2ea96cb020587fad3bfda890c9cf0d5ddb4070400890000000000000000000000000000000001ccdb8fb9015389acd3dcf0c00cb496e6b5c80705008930d19bfbbd01029efda9daf28a2aeeb6a9a807050089000000000191b9b3c101058bcafbebbda90f93cda69c97070500890407070001ac8f8abd02b09fdbd902068dc6e9ef87f110d0be95b6c80704008904070700000000000000000000000000000003fd00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk121 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk107 (.cons blk114 (.cons blk115 (.cons blk120 (.nil)))))
      400 428 0x407736f04077b70000407018573000000040701a17a0000040701df018000040702c501850000040705b2018f040708a30193000407088d019c0000040707f301b0040707bf01b900000407079501e00000040705e802b000040704bd02e6040703d902ee00004500830003f3b5a3b6ddd2980c9793cca1c0b02a91e9ec92fc07040089000038d5a3d326b58cf70205a699b4f4ee9efe10c5a6e0c190a6399cdcc6f9ba070400890fc3acb3b90da1b1baa50206d5fae28fb688ad14ea82b2a9f3d34886fdf3a5d307040089038fbdbce3f54ff2d8fab1021db0a789c59de35bdbbed5fdc402bda4a4f5be0704008900000000000004070000000000000407000d83f3bb89e0d7f828d78df6efd090018cdde489f7dc0704008900001adab4e4b337c88395d70248c29e83f6ead501e2b2d7c1ab8f068f9acab4fe07040089000001f2e8a9c5015bd3aab5c688a3029e90d2bd83a407ddedbcbaee070500890000000000000011c5cdbbacae36e2d5ded601bdbd90aa0704008900000000000000000000000003a900
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk122 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,3,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 465 0x3a5a9b6f50899a6f1b10202d088ebe5e2e9f201b3fea7c2e9ac0704008901d493acdeb901f5ff8ff9a50206ab88f0b9df8a03b2b0d5f79c0704008900000000079a89d99710c2bf91eb0201e5c9a7e7b3bc03e1dcfdbfdd0704008904070491d7eea30102ae9cd6f0818004a0edb2a0b60705008904b7e78c8f0102c8dec8da8ab004c0b5ccd0e1070500890bc0a9b4e50dce82fde10202edbfeeb7e4b004d099d9e8f3070400890bee8ce88701039edab2f389fb04ffc681b1b7070500890fc8c6f0df038ec1b0930203d2d0f1a780c6059f8e9be1de0704008906bc90979508ead584d10204a0baad8387da05cebac3aa9e070400890fbec785c90104e8dc90e0d4cc068dcaf88af8070500890b8ebb84c911a6c980f502058eaab3eddd8006ad9392bb9f070400890f8dc9ddab0ac7e0c5ef0205b4f7d7bae49406bcf79fd3b40704008910bda8c7a703a5eec1bb0205dce284b59fce06dcbfba83df0704008911b1c6c7e10b82938ead020685cbb1efd9e406eca3c79bf40704008906e1dfb49d058fd5cab9020784dff5eadc85078bebe1cc9f070400890084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ce00
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk123 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,3,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk122 (.nil))
      400 626 0x40701a4019d00000000040701b401a3040701c901a50000040701dd01a900040701fd01ad000000000000040702ec01bd00040705ac01c30407088801c600040709a601cd040709bd01d100040709d801db0000000407098801f3000004070981028d00040708da02a500000407088e02d9040707c702f100040706ee03b400000407058a03d0040704bc03d80000005b00830407000000001e8d90ad11b9d689027b89968296b084c102829feb86d4dcaa04b0a2add685eb0704008904070000000005cecbe8e107c6d7abad0205ed9abfe89887a80cd9b2fdb6d2bf1ed5bedf9c870704008901ede8b68dfd01b093aea9990219e38ddffbda9937f5b1adbe9a018785e1bb8807040089000000000000000021d8f08b1aec81cf02018fdb9fcec1c0fbb802b7e4aac6c4adb505f0feb1d0feb007040089028d92e7f9fd01bb8397e59902069fe4ead6c386990dc790ffa6829a20dec198ef880704008900000000001bd991bcd8d5b042f1ebb4b1ec01b695acd892070400890000000014ffd3c5dadbe90499c3f4abdf950201e593e4e4d5b2e99004a9b784a8a0adb10be39ba9dac7da070400896fd09e84c6e516a9d2e7a7e10207f3b88a96f8ea82138adbfbcd92eb33fcc1a2a99707040089000003bb8fc7e4f102b3c29ba0fd0222eff5b3d7f7a5549ce3ff9f9501e5b0b6b9e4070400890000000007a5a7e5ad059d97a1890204eafbebf9f2d0d4018e9ee0fbcdfd0704008905a9fcaf9bc305a79da4d2a7020d9499fde1ced7038384aeaedc070400890000000000000000000000000000000004ef00
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk124 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,4,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 472 0x40701a3018f00040701ce0192040701e5019400040702850198040702b0019a00040702f3019f000000040703fe01ac0000040704a301b900040704a801c40000040704a901d9040704a501e3000407048501fa0000040703cc028d040703bf02920000040702cb02a10000003a008301c8f18abf05cf9ef9bd02d1c3bfb370c19591040cbd89fbb4aab2e61e918bfec9a0a45288b6b883ac0704008900000001919894adce9fae02ded2bfd3cbb207baf997c8ac0704008900000bceaede98e8b71ba3dced91c08b020580bcdd89c1cbc18b0aedc0bf89e589db1a9be49ae08c980704008904070000000001e1d4e58109b1bdcda303a6acc0ad0af695a8cf043391e9b2c1b6eeb66ef98defe0b1c4028bf9828df2b00704008963bec586975ad089a4eb02029bc6e3e5cbb4a204e7959be0de8d0bcdd7bbe4dd07040089000000000000189480d70c9a86eb0244dee486bcb0c0a2019590f0f696c28d02e895b9e3b8dd070400890407000000000396a9c9f3028299c9970202ffd5a9c5b996d1079ecbd3b69af613dbbdd8a6d10704008901bce8edd78725e1e2de9b020d99b9c4a2fad71ff0978389bf56e7fdabda07040089000000000000000003d500
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk125 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 470 0x11bceaab1f98b0ef0206e2d9e1d9d6caaa0afca3a1c592d9070400892988f9fdc6c311acb8b6f7a7020befd880e3cacb139ea3d3f2a507040089000047dcfbf19f0114e7d3dcdfd421dbe5d0c807050089000014edecfd0495fc990208ffccc7f0b9c9a90deffad9a18a88070400890407000021d8f3e18f18869bcd83021898b2dfa2ae0704008925a0fedba53bb0d9f2a10219f2efa7e08e0704008949b8e99efd53f6da8699021c9695b387e4070400894db1fef5990fbd99b185021da7e8b8dbcf070400895590dfe19b44faa0c09f021df0d1fbc5c40704008920cde69cd706c2e19fab021f82a58199af070400890000000000000000000000000000000000000000000000000fe2ceedf1aaef830d88bfefca9e93e702079fb8e0df948ac8c90ab5ecf9f0b3f2ae0704008928e4d39f8cbb37a791daeabf02119ddbd5bba19118e4a284fdb607040089040707000407070059e2819b2dd3829f020efedad4f0c5a08913e3f3d6f7bcfb0704008914dfcef78de31f9de884fbc70215c7bde4c9c8dc1cb9b0c5b0980704008900002090b893cb06b6beb78f021fd39282dc820704008960b4bbb08f3a9da2d8830220f6e0eca29c0704008900000000000000000000000000000000000000000000000003d300
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk126 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 411 0xb8eccf739cec6cb0203c982d4b3cb82a906b7f6afcce38f070400891a8ee884d6db1ee6d7a9afdf0207befe9aaedb820dc0f092d7e0070400890000000030e2bdd6d909e0bfc4c5021094db8fd68f0704008917c5c9d4b71fc4f9bc8b0210cdaeebe5f407040089139ad4d5a111a0ecd9ed0211f7aa8095a20704008938a1f1dbb540f4ec9bf10212e8d1b8b4ec070400892bb6e1b2c7168cef9fdb021492cccce49a070400890ef9f3d88f02fee3f8830215f59bbda3ae070400891fd0a0e5833bfe8f9de70216e6c2f5c2f8070400891d87cadaf93bbcb19be502179f96d1d2dc0704008936f6e8b1cd25e8b2e8a9021890be89f2a60704008937e28e8e8b40e88bbfcf0218c991e6828b0704008937c9afa89f18c3e59dd30219bab99ea1d50704008922d4aaddd12f96cf86dd021cc783a390970704008917ae8cb4e5128b91b9e1021db8aadbafe0070400893efcd0c8f742a0cbfecb021ee2a5efdf8f0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
  have blk127 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 407 0x78ffebd14fcbccdd0203a9d4ddabccda8c05eaaeef8888970704008916ebe1f4dcab10c58bb9ccef02079bbb81b3e8cc0cd39c89bcfd0704008900001df59edda139f4e0a5ed021089f7a0c4d90704008910fb95ccc703b29df5db0211aec0bdabad070400891092c4aed3039da7a2f702129c9bfb9aba0704008910c1f6e4911da29eb79d0213c0e598818e0704008935fbd0d9890ae5c3abb502159c9c93dfa80704008930cedf86b509dcc69af1021689f7d1ceb5070400890184cdbeaf2793d9c1a30216c0e5b0c5fc0704008931c3dad3fb23efb2b3ff0217aec0eeb589070400891b979fe7ed05b7ece1c90217e5aecdaccf0704008902d5ba85f91abfdf8ae50218d38a8b9bdc070400892feeb2df9716c780d7eb021bd38aa3e0ca0704008910d5ecfca31da69cbc87021cc0e5e1cfd80704008923aef688e12e82c883ad021de5aefeb6ab070400891ce4dc9fdb12ded5e4df021e9c9cddadf2070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk128 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x4880ccbf2a8caaf30202f9d6ef9484ce9d049f96e99bb0a20704008904070000000006baf083bd18d4bdd8d90210b6fbc3cba4070400890487898f9f0cbfaf88d30211cbaef9d7e70704008927a0cc83a707ecf5cdbb0213919e9793960704008929dfee9ebb2bb3b7b0bf0213f495e5f0ed070400892be38c9aa114b8968aed0214a5d1cd9fd90704008921f9acd19535c3a4a6d1021588c99bfdb0070400891096a7d283039e87f6e70215ba8583ac9c070400891fd0b9a0b729b0ace48b02169cfcd289f40704008930b0f198b909d6c9eba50218f79fa5d1e6070400890df3dab3ed31c293edc90219da96f4afbd0704008926f0d9a4cf1f92b992c3021aeecaaabc800704008905faddb9b52ff6e1a1f1021ba08691eaec0704008922c9aaa8eb29fbdcffaf021d97b196d586070400892a9ed5f7d11490f1d0dd021dc8ecfe83f20704008918ffd082b333de91e3d7021edda0b490b50704008928c891d08d36ecd28ce9021ff1d3ea9cf807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa00
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
  have blk129 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],113,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 415 0x389a3be8d15b1b5b2e90213e6ef98f88b070400891fadc999c325b6edd8a702169bb4a7c381070400892fb8ea83bf28d2dad3f30216f3c8878fa2070400892ef0f7db951e92f9b8d10217f7e5d6c1d507040089259ef6a1d71c9c92e0ab0218a3efc6a7e6070400890ff686c38922abe0adb5021a80a0f5a6ba070400892dfcdff7cb32debccb8f021aacaae58ccb0704008916b1ced5a104bd8fdded021bb0c8b4befe0704008918dff5b69f04f9cad7d3021cb4e683f1b00704008913979aeffb22ff97cfff021d8cf9e3bdd20704008903e7b4acd161bdd5dd021e9197b2f0840704008918ede8f9cf2490c0ebc3021f95b582a2b7070400891ddfd781e92fbf87cd95021fc1bef288c80704008916bdc1db8304bfc0abe702219df0a1879c070400891ac6ddedfd24bbf1e9990221c9fa90edad070400891b88d7e79905b4f7fb850222a28df0b9cf0704008916f0ebe4db04c9e2addf0222ce97e09fe0070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
      (by decide) ⟨56, rfl⟩ (by decide +kernel)
  have blk130 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],389,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 419 0xbfdb4dccb02b2d7ac8f0235ccf99195a60704008902a8aaa5931990c5ebb70236d9a988c98c0704008906a593ca8711d9f18d9b02379fc184a2ff070400891182f5a08f0bd09aec830238abf0fbd6e5070400892199accf9d06d1efa9b90239dbacf0f7c4070400891b8adbc0eb0dd1e2bfaf0239feb8eee4bd0704008914c5a8a8b91ce3929fa5023badf4e4859c070400890d9dc884a71ba7fefebb023bd180e1f296070400891ebbf787c116c4ebb38d023cbaa4dbb9820704008926ddc3e1f51898adf8b1023d80bcd792f5070400890ee385efb71bcfbec78b023de9e0d0d9e10704008909b1cedbbf12a996c3f3023ef690c88dc70704008931dd9dd320fbd3b5f7023fbca8c3e7ba0704008924d9f5e2d907abcae0c5023fdfb4c1d4b3070400890ff09fe9cd248893f8a90240a5ccbdaea60704008902f9b6fde908e7f4e5950241f894b0bbff070400890ce3b886f10ae3c1e6fd024384c4a7efe40704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000
      (by decide) ⟨194, rfl⟩ (by decide +kernel)
  have blk131 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],281,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk130 (.nil))
      400 417 0x24988e8f8f0fbaeccf830226e5f2859a890704008923d297ecd50faceec891022788fe8387830704008901a884ffeb18f6f1caaf0228b8b9f8a7e20704008902879c84ad21a6ace489022aae8de9a2b4070400890cbcc292c123b1819a8d022af4a5e4fca70704008910fedde5af1c889cf8a3022b97b1e2e9a0070400891090a5b6c313d5db89a7022bddc9dec3930704008924e7b0f58517e790c981022dd39dcfbde5070400890f8695bdc703819df2db022ebcc1c984d10704008909d1df95950a9396b6d1022febfdbea5b00704008927cfbfdee320cbca90c702308f89bc92aa0704008913a0f9f0d70c89b5afab0230d5a1b7ec9d0704008915abc8d9f11cf7cbf5fd0231bec5b1b389070400891ccdaeb3f926cdfda0e50232caf5a8e6ef070400891181cce0bb1c88e6aabf0233b499a2addb0704008910b9ebf5f101349dbd9bf4cb0705008925b294978907bd9dd1b50234e3d597ceba070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨140, rfl⟩ (by decide +kernel)
  have blk132 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk125 (.cons blk126 (.cons blk127 (.cons blk128 (.cons blk129 (.cons blk131 (.nil)))))))
      400 587 0x3999f5c30103c2e2e3cee4bc8b01bbf8e8f49e9607050089040700000000198f88f8b5058381e4f10222d7bea5b7ec0704008910c49fe9f703a79ffbcb0223c0e29efed80704008926e992c79107e1ea8e9d0224aa8698c5c40704008913f681d49314b6edc2b7022593aa928cb10704008908ed91b99901e2d0a5850225b6b68ff9aa070400890b84c5abdb12d3aea0df02269fda89c09607040089000000000000000000000000000000000000000000000000000000000fe4acd33ac68cf7021baf8ffbd9bad8dc51bbf3ff8da2de0704008904c5cdfbb28306ddf7d4c2e702028adebeaeadcc069a81b9d1ae07040089040707000407070016a1a1a32092ef8702248de189d797bca662aaf5a7fde3a1070400890ce4809bc8cb0c93fc82868f0202bff8b28fc5a006e7a9f5b7f00704008904070700040707003bb6939d7ad5a5b90202c496d88cf0bce402fcd7dac5928d070400891096ecd383d30aeeeef5f7f70206f2ecd4bf87b5088cdedc96a807040089000000000dba8fb6bb17bb97e4bf02128abde9f9b6070400892cbfcab2f72887a190cb0212e2d1c9c5d8070400890397dae7912a9788ae9d02138edbb9abe9070400890000000000000000000000000000000000000000068bbadb85dbf9c307c6acc6b0c1eea70202bc838e9ab89ddeb304b9ddf994cfdf8107040089040704070700040707007ce28387010ab1b7bcea8b8f129b87ecb4dc070500893edbc19cf10112dbe2e1c7b320e8e784b907050089000000000000000000000000000000000000000000000000000000000000000004c800
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk133 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 414 0x1ecfe6e3f718fc9de8cb0201bcf197c9acbc04b2a1a5b6c6070400890fa980f1ad1c98c8a1890201d885cad88bce04ccaff1c4a207040089138e84dced0102899ff584d3cc0580cd89dfdd07050089149193e6b316efda82d70202cbb1dade8dff05cef8ee88ec070400891c99e5cabd05d1fadbd90202fbfabba1edf9069da4d2b1ff0704008914cacfc9bb16fb9996bf0203aeffe8fbb1ac06b7b39ebfdb07040089040710b9c1d8bf1691affff30202adf3d9f89bc3e40491aee98cd3a20704008905f7c9c4e1f90be4e8dbdee50204a087ebb5bec907b9fc9b84a60704008900000291f5c59706daeff6eb0204dcf2d5d494af07d48ae79281070400890aa9ebedc114f4d2848d0205aea9b2f7b48d08a2b6cbbb940704008903e38eacd50784dba591020684a0a0a7a18408d6d3e3d6cc0704008913b3add1a710b8ed95bb02078584d5c7eded09a4ffc7ffdf0704008908b4c6d7ef07fbb3ade30207fccedc8392ca0a8db9f8b6ce070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk134 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 406 0xf90b48bd706dbd29dab0201c38bfab9cbc303a7a0b9b0f80704008905e2dc89d908c4bbd1c50201dfd88bd396dd03d5b0ba82b30704008911b0c0dbbf129eac97f30201fddebebdc0f003e4e0ba9dc70704008907c282ec8d0102a6bcb0d3cf9c0492f0baef860705008911b0a2faf3129ea69e970201c0acc0ae92ec8d02b7d3b9a5c0be07040089038180add3e54d808990e10202dad0d4cc8a9d04b1d0bba5aa070400890000000012a891b1eb0eddf4c1af0202e48fa4dcebb304c180bbc0bd070400890ee4949ae901039487d6ffd6fd04ef90bc91fc0705008905d4a6d69108c1cac79d0203c6d39a8ea4b8058df0bcc8a0070400890aa0aeccbb0d8fc793bf020492bcaeb0c4e905bc80bd99db0704008905e5c0e5e30c9db198c70204d8eff0fb869605f9c0be86aa0704008910c398ccc706ffb390db0204fdc292a2ecd90698a0bebcd10704008910f5ebd4851292ceb0810205a390a4b3b98006a7d0bed7e507040089008400000000000000000000000000000000000000000000000000000000000000000000000000000000039300
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk135 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,false⟩,⟨29,1,false⟩],37,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk134 (.nil))
      400 547 0x40701837a0407018c7b00040701977e040701a57f00040701b60182000000040701f0018b00000407039a019300040706b5019a0000040706f901a7040706d401ac00040706bd01ba0000040706b901d6040705cf01e40000040705aa02a200000407048202d30000004300835db7efeed30297bc93d6f70203b7a6938de383ce0a9bd6e2c6e2a01ff2c0ebefcc07040089000000138cb2befcd5d638ecab91e49401b1bcafa1cc0704008900000000000000000000000000000000000004077f76000407018878040701947a00040701a27d000000040701ce01840000040702be018c000407039a01920000040703d2019e040703c801a300040703c301ae0000040703b401c7040703aa01d30000040702f201e20000040702ac01ef0000003000834c86cfe6cceb0f9af6ae8faf0205b9b1e295cbd6ea109bf9ad93cfac32d1818cfbd007040089000003ec928090df01cdc981f9d3021885f0c9eee0fa47ca87d5f6a401dfbbc0c4b0070400890000000004071ad48cc38703aa83c9e09b0216c7cbf7c596c302aca0b7d7da070400890000000011e0dedfcb0af7a2c98f026f9992ecddd002cb80b88e820704008907c7c3c39b0599eef59f022ae2e694a3f58374be8ba9ced607040089040707000b95ebc6ed10ffb4e0c902019c93e7bfc7fc02f990b8dfbd0704008900000000000000000000000000000000000004a000
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk136 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk132 (.cons blk133 (.cons blk135 (.nil))))
      400 513 0x40e483d29bcfc3589c9bf9c4f2a70203d0d29aeab29be9bc0baacbcab396c488279aa192d78c9307040089001baabde3c5cabbde55aa8be5ccdf8602a798c4bcf19a07040089000003d280819303d8bd95c70201cde5bdbf98c0c90582bce8c8b3ba11aecef7c9fc070400890000040700000000000000000000000000000000000000000000000000000000000000000000000407726c00000004070187710000040701af7700040701e97b0000040702f7018304070680018700040706c5018e0000040706ba019f040706ad01a60000040705e801c50000040705870280000407049702b1040703cc02b800003c00830395abc1f8a502d8e9c6e7910203fbffbca5f3c1ff0cb1f88db4e2a92aeebed0ff9007040089000010f6f8c1830b83faf5e702168b8b9a87eaa044fa83e0fca401eec5a59bc1070400890000007af2e7bae6b802ffd6e8bad00aafa8f09c070400890000000022febfe8f8b8c306ffd9c8988ba70201e6afd2c987e891f205cf9afed4bdedd113b88aabe5ffb807040089018e84af9eae971cb489b9a2eb0207f8e8ad8595a1c318e6b9a5cbb8f955e5efdbfe810704008900000281e6f9b89b33c7e58b9f022387fff7ead7846dbba8b1b79002fad7c9fdfb07040089000010faacb7a31cc2b7af870201a3afa89ddabd03fe848d9b8e0704008900000000000000000000000000000000000003fe00
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk137 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 688 0x407018f0189000000000000040701ad019300040701de0196040701f90198000407029f019c040702d5019f00040703ac01a4000000040706a101b10000040706db01bf00040706e301cb0000040706c601e2040705ff01ec000407069402860000040705b802c30407058f02d70000040703e502ea0000004700830007f9889d93919ff81398a798c1c49434a1c1f186ea07040089000022e0d08128a1f8f7020caea9818cd09dd71dedb9fde9aeb451a7aea099bb0705008917d997e36bfebebf0210d6b9b1ac98a2cc28a2f2b8b0e1986dd6ee91b0a6070400890eabd1b4c129cb89918d025cbae5c1e9e1f501dfa69292f3a504e090dcffd4070400890000000000000495c8908ea4fb08e3b6f8ceb2ff020397e8f9c9a4b8b29606f4e1c2a9eba1a910d8e4a2ccf289070400890407000002f7d6f4dd4b91b0f90220c883b4d7e4ee8246d2bfe7ba8ee801aacebeaa93c4070400892abf87c5db26c1d79cdf0201b4c6caaa86d79b0387da9adfc98007b280c0cc9607040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040701a201960000040701ae019a00040701c1019c000000000000040701fc01a900040702f501ae040703c901b100040704db01b60407078501ba0004070def01c100000004070ea301d40000040709db01e70004070dc601f9000004070cbf029d04070cd602ad0004070bdd02d80000040709dd03ca040708e1048c0000040704f604bd67008304070000000002e4e1a0db0101f4a69ef083ad9b04ce80cac8c2830cc6e989db9e0705008936b798c0cf0108b3e0bab7d0d614a685f7b1e437a3c3f3b407050089000000000000000005ad00
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk138 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 452 0x199999fbd03a2b2ccd90232c0f2d3d8b9de58c7dac98cff0704008901a988d9f18f21e891fd83026dc1c0cd9cdd01c082d1dbc00704008900000000028df6e88d01f7eec4e90234b9ccaeb498b05ec7b1aa99c2070400892daaaafe9966fcf38685026dfffef1c8f901c6a7d2dcf3070400890000000005adb8ea8d048cec8ee9023f8ae4b3b8d3c271ddade5e0d407040089040707000383a8cd8505938cb9810248dafff2c596cd7fbf8fccac8a0704008928d3c7cde302cfa6ac8fc702018384928881dd01e5e0d7e3f307040089000007b6a7e5e504c1e8dae102538ef5ad82d9f90186d5dec5da970704008931daaf96cd03caa4abd1a9020191d7c1e6c88e01ec85d8e5a607040089000006bcd7b29504a9bf83d1026686bbe981ffc6019db0c3ca868c0704008929f3e3dafb03ed89d8deff0201a5a5d7c5ba8a01fef4dbe9c007040089000037ccdcad04d0e0bc890278d1cf90c7b7e301adc095e194d80704008904070700038df0c4c50291ba8ac1020196f6b1e0f1d2ce01c794a7a294ca0704008904e1f0b293fd79fcf0b7990201d980d6b5a6e8029eade0f0bf070400890000000000000000000000000000000000000000000000000000000003c100
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk139 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk138 (.nil))
      400 484 0x4ff83fa8dedddb8a80fcb82fd9bd3b9c035f5d9efb9cdcc0704008912eceed499a308ca84d5a487021be4ac9093dca5a556dede86dce4df02ac89baff868e07040089000034bcf5f9a50abfb198a102019acfd8cd8399aa03e2dcd9a5c59e0d85fbbfa4b30704008900000006dcaf9db6fcfe14fe83ebbea648cc9b8fba07040089000000000db4abfd0137cebaa2c0c6edd901adcfbc94a798bf04d8d198e1f69f07050089209abcced8cd2ea5f498aba90201f5bba6b68ae0be05fea9c2f0d3ba14db88dcfedd0704008900002dd786f9b901b9858cf8a50208bbaafcabfef61ab68fc2d18a5bb4a7edaf070400890000000006ca8281fd04ac94ad990245ddaedca291d623c7caa7f4e40704008901e49fe6e99101a0e1f1889d0201f0f0f3b7b0bc7aebc6cc8e0704008900000000068bf49fa1010ecbadf88f95f62bb6d39598a40705008904070700040702a3f0b7d50580819b91022fb3969b8bb4d938d9f6d7b7ba070400890282d289f89b01c591bfcb9f020180fccb9ec3d7019aa4cbd38d070400890000000004cd90c1dd75e9d9f9022ec2fff29ff3ae47dfcebe89840704008901c6bfbffbc102eeef90ff8d0270a3dc82d3fb01ad93ced7a7070400890000000000000000000000000000000000000000000000000000000003e100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk140 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk139 (.nil))
      400 637 0x3cd490c1efbeaf2a9491ffc7c1a30204e3f29aa99df3edd60bc5e3c1fe938bd41fb8caf7e595fc070400890037d098dad9e6a3fe0186abf886c391c202edefbee3bc9c0704008900003e9dc5db010587a499b0d9b4cb0c9b9ff081d7f321a1adfacbae0705008900004edeedbd01b480e0d90201a7f8a084f8dead9002ecabf7b3f8f5ec06eff696dbd1ed0704008909b1dbdc8d01f0abf8e90209effef2b0d3c2a915b69bfcbe94ca33dedbdac3f8070400890000000046c0fdab0191c0fdef020acea0ca85ac82e019d0a884f795dc45e5cf8adaa2070400891c88e2aadd05cec6eef9023aeb87e792b688018e8c9cc1c6fe0382fdf186f20704008900000000000000000004aad883cdfefa0be6d1e3d9e42390e4c6be0704008900000000000000000000000407727000040779720407018273000407018d76000000040701ad7d0000040701f5018300040702a301890000040702cb0193040702d4019700040702d701a10000040702c201b1040702cd01b400000407029b01be0000040701f901ca00000000002b00830aa4a59bc50287a185c1020ba0d9dab6dfb4932391e68de9acf479c7f9ba99ae07040089000004070000058fb59fdef6f301838ad392fe970204a8cef1cccdf4a2c90cecffd590d983db288fcd80b48fd10704008910b6dcae9ed50ab5aaa0f691021883b4a1dcd4d4c447c2da8b8af38201dfa4c4fa82de070400890000000185d8c6e8b7baf0038dfbd8e0c5e209dab79eb9ea07040089000000000295a7f8a90293f4a9d5020190ece69b87f98f03c49bbbfd89900c9cb5c1d39a0704008976e6c79da54bb6d9fca10204fdea9999e5aa0fc7a2fab19e35e8dda0b30704008900000000000000000000000004fa00
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk141 : (⟨[⟨3,1,true⟩,⟨7,7,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 448 0x1bc8efbbe711f18febfb0201f7e5b2f1f1c5c8b704d6b8c0f8bdd89f0cdde692f3d8fa0704008903acd79ded0288cca7c90216c384a3aeeee5d836b2e68cfaec8e019492c1d1cbe207040089000000000001d4ac94dab4a88a04c2a6c8dddad40db9ba9ff98e07040089000000004082d5cf93ea950ce6f7c383fbd10204a7c3c6aedde1fcc30db9ebeeb49ebea42ec4d2c6ccf79e070400890407000001a5d2b5b503e39af9f10201f49698968ba1da05faa686e496ce14cd91bdc2a307040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004076c6a000407736c00000004070188710000040701b17700040701ec7b0000040702ff0184040706bf018700040709e7018f0000040709bc01a0040709e501a70000040708fa01c60000040707e5028200040706b902d80407059f038300004900830002c9aee6ebe0ebce0884a1dd958bf61be59e98e4ca07040089000000000396dfa689038e82b4b502039edcae9ff3e7e60a8edee4d78efa22ff8d8cdddf070400890289aabe90853588bfd081020ea294e0a7ebef2cc59899f999019a8b8494c007040089000000000000000003bd00
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk142 : (⟨[⟨3,1,true⟩,⟨7,8,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 491 0x4076c670000040701856b00040701a36e0000040701de750407028578000407029d7e0000040702b9018b040702ba01900000040702b401a000000407028d01aa00040701f001b2040701d201b6000024008331c0df830291b0fce30187ceeffb2d9aa5a904269dc5eadafbadc577adb4c6f3b2ff039cf3cac8a7ae0704008900000005bb89fcf1c3a49f1186beaebcfac93afe9cf7a2b0070400890000000000000000000000000000000407018f0189000000000000040701ac019300040701de0196040701f90198000407029f019c040702d4019f000407038801a4000000040703bc01b10000040703dc01bf00040703e101cb0000040703d101e2040703a901e900040703b501f000000407038201fb040702eb01ff000000000000360083000bceb598ae8783fc1fd08e91a980825e92989bdf98070400890000000035bcaa8303d8c0cbf70201e38c8bd1ecb9adc205c4fd94dd97a0a11394d785fd95c80704008927fccf8cd32cf597b79f020dad9bb1e382a3c029d88aca9c93c401909bfb8b91e1070400890000000002bd93e88501f893eda1021281c7dbbbc1a198389decb0a3f7b001c2c4d4aabdfc07040089409a9793931e94a9dcb70263ef91e2bba2f502b7e4aafea9af08b6cda2c69e07040089000000000000000003e800
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk143 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk3 (.cons blk7 (.cons blk9 (.cons blk10 (.cons blk16 (.cons blk17 (.cons blk18 (.cons blk29 (.cons blk78 (.cons blk90 (.cons blk97 (.cons blk121 (.cons blk123 (.cons blk124 (.cons blk136 (.cons blk137 (.cons blk140 (.cons blk141 (.cons blk142 (.nil))))))))))))))))))))
      400 423 0x407000000000000004f9de6d0de9c01d7e49cf9e20582aaacb807040089000000000000000000000000000ba7e2beebea1ee6eea2f45bd8f1ee07040089000000000000000000000001b3bfced48a0496a8c3b00d848e8807040089000000000000000000000000000293a182b1f907b89f99b51edbec83070400890002f3a3ebebe70a84b6e78b29b7b8ed070400890003d3becdf7d50cd1a19ee13495dbd70704008904070407040704070407040700000000000000000000000000000000000000000000000000000000000000000000000000000000000004074440000004075145000004077c4b000407028850040704905400040704985e0000040703c07c2100830407000002b3d185c501da87bd81027dcee1c6a893aa03b2c7e9d7c9830e82a8c9829a0704008900000007b1e7ce94b58319c7fed3c9f769c6939b810704008900000000040700000004b8d5e7e2cd0fafa5b2f93fbb81bf0704008900000000000000000007c5e4b2fe991a8d8be0d56be3bce3070400890407002bf89ed9d3018996ccfb03dac78f070400890000000000000000000000000000000003a400
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  exact closes_of_closedBelow (slots := [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false)]) blk143
