import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  have blk0 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 409 0x40706fd04010000000005ff020000040705fe040385020282ee9184e704f19687ab02fca7f3019ecb0b0306030100040702ff044f0206000003cd020000040703cc0403af0203000000000000040703ad0401df020100040701d60453020400000183989aa775c59cbb020bd1d592e2e6bbcd0704008904070080040708000407080054e786876ca1e59b021fe2eddb88da070400890000028d0200000407028c040189020100040701860461020500000f9eb6973ff5a2eb0215d185edabd6e2dd070400890407008004070800040708000407008004070080040708000407080001c3020000040701c2040200000407008000000000040701bf0401000071e4d8ad7287dc8902269f83add2adeb07040089040700000000040701b504010000000001b3020000040701b204020000040700800407040708000407080001a5020000040701a4047f0203000000000407018d040100005f8ed8d30144aadeeaa9c60705008904070800000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk1 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨53,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 485 0x4074bdbac85d1e7589c8defdbfb020cb1a8e5b394cefc15dbdea983e4fa070400890000048acae5d1ab68c294a9ef0236d5a2a7afc7955fed97aaddeb07040089000008d9b0a7df05b99cef930201f1a4b49ab59f03a789bdddcc07040089000019cda19b369af39f0201c5dcbbf886829a02c0ae908d84e90704008904070000000003a0fe8aab0ebacefaef0208c6bdabdfeb070400892283fbebcd06e798e2a902099e80ce9acb0704008911b5e3d8d111a596bddd0209d8adbac1e00704008901c18ccbfb079a9db1ff020aaff0dcfcc00704008901b1968ea30e8ad3e287020ba4cab5caea070400890af2fb8f87098acd8c9b020bdef7a1f1ff0704008901fcd1ebc51c80fbedc1020bfc8dd885ca0704008906dec68d8908a08fa5b5020cb6bac4acdf07040089058487baef15dbd28de3020cd3d0fac0a90704008910bafceff318809ce597020d8dfde6e7be0704008913e7d6eebd03fb91afd9020eda9ae1f0c80704008907f4c1b5eb01cac0a4af020fc2a2eff5c39907040089040708001d99a3e6eb0cdf88b7af020fec8af0d2bd0704008906978ec6a90f85b8d3d5021089a1a6e688070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e200
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk2 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩],87,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0x17ddd29f21cadcd302018391d6ea84cc9801bccd99d283d50704008904070000000012dfaaf2ff07e6f8bfb302068ddbcfccac0704008908b58bf29b0106d2b5e3f7ba0705008911dcb98d9b0fdaf4e29f0206f4e2ee8cfb070400890ad7d6a2c112adeac28d020785f9b397de07040089128784b0b50fe3b782f10207a8a6bdada3070400890c92a7ace312d394aac70207b9bd82b8850704008904f2c180970d92c392eb0207dbea8ccdca0704008910d38282d907b1a3c2c50208d487f098fc0704008902d6a6e18d10e0e181e90208f6b4faaec20704008912d89f80af03deb9b3a30209a9f8c9cee90704008908adbcacd505dcfbfe910209bb8f8ed9cc0704008909c891bfcb12918ffb8f020a90ffe88fb90704008907c7a5b7f101c1bad7fd020aa296ad9a9b0704008909ecf9939301fc989db7020ad5d9fcbac3070400890c9cbcf589010b899dcbdaef070500890b8ac7b581029bdb8acd020babcad5f0b0070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
      (by decide) ⟨43, rfl⟩ (by decide +kernel)
  have blk3 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,5,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩],87,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 456 0x9a90201000006a50201000005bb0201000004af0242e1eea0f0e9e351ba82a0b3a30183c4f6a0ab31eda287288d916ed101cb01080302000000000003b702010000000000029f0201000002870201000000000000000001df0201000000000000000000000001bd02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce3020481dd9de6a1910ff087a2fda579d282dd02aa9ceb049e8111b9330b03010a031cdd0207d09ba8e5dad70a87fa9cef8f048985b7db0389d5ff01d6e1059b350108030400000000000000000000059d02010000000004f50201000004d102010000000000000003e702010000000000000003c102010000000003b102010000000000000002fd02010000029b0201000000000297020100000289020100000000028502010000000000000001f10201000001eb0201000001d502010000000001d30201000001cf0201000001c702010000000001c50201000001bd020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c500
      (by decide) ⟨43, rfl⟩ (by decide +kernel)
  have blk4 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,5,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],87,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk3 (.nil))
      400 486 0x17bf0201aca79cc3e1eff316b8899e83ff43b9bd91208afb58cb01e7070308030200000fc70201000009bd0201000004af0201000003ed0201000000000000000000000002cb0201000002b102010000029d0201000000000002830201000001f70201000001f30201000000000001e10201000000000001d9020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011cd024f9ef7e9a6f5ad4cd295bba0dd0a85bb82d505dfb9c3079dc903ed0b03080311cb020300000ca90201000007ef0201000000000000000003990201000002f50201000000000002c10201000000000000000000000000000000000000000001d50201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e300
      (by decide) ⟨43, rfl⟩ (by decide +kernel)
  have blk5 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,6,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],87,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 478 0x2970201000002850201000001f10201000001eb0201000001d30201000001cf0201000001c50201000001bd020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce30201000006cb0201000004f50201000000000000000003b10201000002fd0201000002970201000002850201000001f10201000001eb0201000001d30201000001cf0201000001c50201000001bd020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003db00
      (by decide) ⟨43, rfl⟩ (by decide +kernel)
  have blk6 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],67,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk0 (.cons blk1 (.cons blk2 (.cons blk4 (.cons blk5 (.nil))))))
      400 463 0x10fcefc112eab9ad0202b7adc9c89bc4b803bfe5c08be8a00704008901c5bdcec702bdada09b020dbeb7e8cbade713b2fbb687d1070400890000000004070000040747c784c0d90ea7e7a6c5020593b4d2dacfa5e106b3bb9afd85a20704008900000407000004070000000001ada0ff0109db8590d4af8e880ce8a6b8a5b7c40705008901e389e381ef01abf0cae2e3022aeec0ebfddac938c7f6c79df2070400890000000006e6dad6a703c59cd9fb024eb1abede480b667b7effd89960704008903ebacbfe89304b99caad2b70201bd96af80b5be01f9d0fdaed50704008900000000000000000000000000000688aea1019ba2ed027a92cb8bc3d2ea9201c5f3fec3a4d8e2070400890407000006a3fe9a9101a0e6859d021dc784dadf99ec2ff1bd8cc5f70704008900000407000004070000000000000407040700000895a4cb9a8f16c1c992b28302068ec0d0a9dfdc0b82dba2ebd20704008900000407000000000184a5f8e757a9fcfb0204fc9d88c3c9bae807040089040704070800040708002d9de5810182e4aacd020ba3fbbe8b888b070400890000000004070adb0401000000000000040708b904049d0201000407049c04030000000000000000000000000000000003cc00
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk7 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,4,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 533 0xfe102010000000000099b0201000007c10201000000000000000005b50201000005870201000000000000000003d502010000000000000000000000039b0201000000000000000002ef0201000000000000000000000002cd0201000000000002c50201000002b902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a0e9dd18eb99fb0205f5bfc7fddd8bf205828ef1c9c1f60703008900000407000003a6f3899d54ca9bb9021cf7f8d9dd95c29f0c88a8a8dfc5fe0703008922b9d8e94ec7e7fd0201d9e5e5b9f6f1c15ae7a89bbe9c07030089000000006dbfd5ad15f391890224a594e1f79bd9a01681f5c5dcabb60704008904070000000011a3bbb135f0effd0201b5fbddd5e7bb8f019a9ffe839d92070400891bad9fb3f91d8deae6e50202cc839eeaf8dbce0299b9ecaec9b8070400891fbef1998d06a696d1e90206a1a7c2e1dbad05a7a0d3dc8b0704008900000000000000000000049200
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
  have blk8 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 433 0xe95f5f506e584b10214e8ee9b93bc84ef208dd592dee5e3070400890182f088ff89b901acd8f39be8a50232a3f1e89eb4a54dc59d81f49c07040089000004070000000007edee93c901c99683f50201c2dcc0a5d49f070400890407080007d5b1c4c50102c1b2b6f7a507050089028ae992b103e0c1d0bd02028982a4a8f1b7070400890407080005b7cf9bb90102ebe1e2c7a30705008907a2f7e7fb0102f2e9d4bfa30705008905f4b4f2b7010380f9b8afa20705008903e79eccc905e295e8f50202cdf0a4ac97e807040089040708000588c6849102d7a4a79d0202e6cca0eba4c40704008900000297020000040702960401a70203000006d0f5eb8f08808aaf830203c7c8abdf9c0704008904a1ebe2fb0498a8c6ff0203d5d88fcf9b070400890286deeda1078aec95ed02048db8e6f0f090070400890407080006e2c3d1970103f1f7d7af9e070500890000040701af0401000005bad4918b01049ca782ff9c070500890584e081e10104b1bed8e79b0705008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
  have blk9 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x58b9c3e9cb0183c2e8958f023ee592b48cf00704008950b5f6c5990181f5a5c1850241cfd5f4bdf30704008954b0fafdc349e5b98ca70242c8c1dfa3ca0704008961e8e3ee9d4cbdb4bcb90247a4dcf59ffb0704008952b1d8acc765ed82b5db02489dc8e085d10704008932e0dccdd94388cccfc5025c89f0ff849ac607040089000002e7020000040702e60401bf02030000389faf9bab449590abef024df2cfe0e7d907040089308ab8e0b742c492a08b024fe4a7b6b386070400894b99dde58564b583c1810252ceeaf6e48a070400891ec6aef69b5bbdfa919f0255b9aeb7958d070400891beda49bfd05c9879f990256b29aa1fae40704008930dfa986df09dfeece93025b8eb5b7f7950704008915d9b2d6a13da0ddeaed025c87a1a2dceb070400895fd3cdc0ed0184fb9da6c9025df8f8f8a898070400892e88fc9c977b85f3b8eb025ef1e4e38def070400890be0d2affb57dce7cfff0264c6ebe3eff60704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
  have blk10 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 405 0x3b30209fee2fced8594d31295b39dc0f08101eecc9ce8bb228cf7c11b98f515b101a1070803020000000003ab020100000389020100000000038302010000008402e30202a691f9d583c904c7c588d8e165948aa76b86d502f08301a30b03080302e10203000002d502010000000002d10201000002bf0204c5d38ba48dc7df0c8f81ffadb3bf10a79a98f7ff0e83bf9fbd0abea8bd04b69704e1070803020000000002bb0208fa96b9afea8b15bfe5d7dc9904caadebb10bc1f4c704ccb107bd0b01080302000002a90201000002a70205b39dcab1d999df02be9487cc988903a0fc92d8bf01d999d8fb30f99550f177070803020000000002a302010000028f0201000006a8a993fd90aaa10684d9e0eed0d102d990dcebe901e5d9c4b16e859550f1019f01080000000000000000028d0201000002890201000002830203ace283b1d7c703aadbbfa0f101cca280917bdfd126b102bf0b01080302000001ff02010000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
  have blk11 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨113,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 2307 0x3ba5020183f8e7bf96e10281faf4c5d91d85b7dd29f2870dd50b030108033b9f0202b1f8c7b7d6eb01e793cfdecf01e7deeec51b8ea17f8d01cb150108033b990203a6a2a8c99bf701adedfddbed2ecc81f3049e81059b170b0108033b950206838fcde0e9f90dedb2ba8b10a7c9ed1ac7ef24bd77170308033b890206b2979ec49fcd0ae8e1b4d3f914f3e7e7b518d8e89926cbb701e706033b870208ddd28ca6e8ff0195f0f3a2f702d3eae995018ef6c32dc73106033afd02098bf0a2a087f90cf0d9f4809d0196ef8bb11b8ea12ba101a11d0308033afb020a9ef5e298909327c9aef1d7d309c4d2f7e360cdc740933306033af5020b98bd85c992a121c588bac2a534f8d9d6df4ffcef9d01f7f9eb42d54d0b03010a033af1020ce590f295f3c53bfcce9df8d50186d2cbe4fb01c8f6cad70184e78901a58b03ed0108033ae9020ec7a884bea7c508c2a8dfd3b711e4c997d10ea8db8f0b94f747cb4d0b03010a033ae3020fdbe7c18fd19121c588bac2a5368580d1b114d489971b8ea16db7210b03010a033add021293f1a28acfd50bc69eeaceb567c0fbe738d0e30885350b0108033ad3021482b1a4c6d5c304e0c0f388f904c3deefbb03fdb69302bb9507bd4d0108033acb0215f4eb81f99edd339082ccecf570e5a8e5a908c8cdf914d8b534ab04c7170b010a033ac10216e286c6e98fc55bb386929501b7d1c9c30295b8f360ed4506033abf02179cf6afa7c1ad72ecbfef95b566f6b0a8e311ac9cf302eead19cd150708033ab90218d4d2ae91f3a52fcdccbde9d718eaa998f513fee0c512f0a147cb330108033ab5021cacbc88beb3d160aaafe6bca30185b2adc0a95790a797018491e701ffab0387210b010a033aa3021d98b8f7a992a72f8e8feccbc71cfc80e2975cbdd121cd01bb1d0308033aa1021eded9ec97a7a916dbff86b6f314cdca9ff10ea8db8f01dfad07bd030108033a9b0222f786d2deb1e907efa19a928b0890b3d3ed0cb997f10adf810deb571503010a033a8902268ddabef0c48f40cc84d2a4a313bdb1d6eb18a0c1a12e99fb2aaf570b03010a0339f90227d0d8abc1c6cf2ae4949ffec562f4e792d701a7c58df754cb8133f7060339f3022be1bfc9dab5ad23fae8b799f119d1e6998d228cf7c13bd1d50fe74511080339e1022fe3879df4eeb701d9999dccf7cf4cff99e9e178a8e6ef38d0e334ab02bf0b080339c90235aae3e2fbbdf31bbbb4ccbcf702e4f0b0e361d5c10195d704e10b01080339b70235a8f683df8fa956cbce92e3a157cec58eb51dc8b79525b3bf64e71507080339b50239c5fea4f487fd09cde3b5a6a709a4b8fdd11a95b8970193e9770703080339a50239c3fd91c0be8b45a7b28ea08128a4ffcde11fb4f3910deb771703080339a3023ba399c1bfdae50186adb988ffc301dbaaf3c2e527cdea9b2da7e307bd450108033999023dd29baefbf89901b4bce4aed8c117bd91fdfd03b1eb95079ccd1ed715010803398d023fa5e5cec6c2ed1af7a4dba3b10a97e1afd909edbd870fb3a924830603398b023ffa95fd91e1db01e3c789d6d9ab04d2b786ff9b0d9b89a9fd01b9f78901d6e101a115080339810243eadc9f83b6cd018bd4ddb2fda301ccf0909a8303b4e2dbcb539081698703ed1d07030a0338f3024ac8c883cc88b50191e4acd6ce8d02d4ffaaa8cf42b18f971b8ea124bd771503010a0338d5024ac0d5b0e0a3ef02c8ecf083a8fb01a4fff3a5e70194d0c2eb119e930cd1770b080338cf024abbb3ceede0eb03c2d9c8e6b5f549d3e5b9cf4c82c989119e9313c31507080338cb024fa3a0d1c0c4870981b3a6fd9b1bf58cb3c778d38521cd770301080338c5024f9884ece5c6af01f690fcffacdb0685f0ddd18b24cf99df04cceb13c32103080338bd0252a794bec4a783018e97e3c18cf943d6ea989d01cba6868b34d0b124bd4503080338b30254dac6fcb088f108fdc9d9fbb313bdb1d6eb04a3b7bd0accf107852103080338ad0254d7c693d289c7449696d585d901f0f896a9bf02a499f9e90298dbf70489c703e301080338ab0255b28dafaafc915dd9c09c95dd01d5c69ec9c70295a0e7bd02bb9507bd1d11080338a7025983aff1dcd5b922fea68cdfa95496e0c2c762a5a3e101e1b4fb01a8cb330b080338990259d6c2e0d3b7837c96e1cca0c902879ae9849308f2cad1ed0691b9ab0c9bbb15b13303010a033893025ca7f4bac0e08f4dacb798b6d3019be19ff9d102c59cdee7038cb5b502eead0deb3511010a0338890260fc8c99cce9f703df94ffbabf07b090e1bb0691b9ab1484bb39a901cb07080337f70262e2a9c7facce705a6f0a89e9b30f6ddc712f0a119cd210703080337ef0266bdedcfd6f98301a6d39185c7fd31fafbe0fd58f799f94e9a9b01bcdd07851703010a0337d90266ba96c8a3c28d01e3c789d6d9ab018cd7f4bd9b4bd0808b69dce70195d703e30b07010a0337d702689ce3c6df8dd301ada0f0a5e79f02cb93ccc49b01eedac4c71cc2f12dc71101080337d1026a9a84e7e281e1028e8e8eebeccb0bc9959a8723d7c74ac101e71103080337c5026dbdd082a7e5eb1884dfddb0bd309dc286bd03debef16ed101930701080337bf0270bce8d696e78502cca0fc85f7ed0490df9cc18704dcefc4ef01f9e4f17a8f03ed1d080337a70270a8bdbeede48704ff87d7fff4cb0797d1a2d4d717bcf1e9dd30c68f830fa5c3059b1707010a03379d0277bc89a79fa8914dacab81dce5018ba7858cad62a5a3e14a9a973dd102a11108033791027ad5a89bde94974aa88b9ae0d735f2ebe6f909edbd870cda830f81450308033783027ad5a89bde949701bd858c85e8cf01c681c694cf01f8b9d4b5048eafb101d6e14501080336ff027ad5a89bde949704928eca84d1c707f6cdfd8cf314ef9297a709bdeff102aee701e7170b010a0336f3020180c3abbceb80d713f3dba4facb0196a1d7fd02aa9ceb0deb710301080336eb020181b5eef998f7c54ecda8b1a3ef4a9d80b68334d38c855cbdd10181e3770b03010a0336e5020182e9c58dfcbf8701eeafa98de8df08dbe4f1d68703dbd1b88502e3f9990897e1158f0b07010a0336d9020182dffcbbeb908b02ead7d6c2c0cd09eafcc7bfc303edc1f09117a8e51cc93507080336d5020182d1cfc0d189d104abb3b2a3fc8505a1a4a185b305a881f4e355c09d24bd4d0b03010a0336cf0201830000128000
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
  have blk12 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,2,true⟩],127,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 519 0xab70203c7ce9e9f888fdf06b3dcd3c1f2e101969688f8d12dc891d91293a50cd1350108030aaf020790c69481ced8ab09c0dcb0dac78707dcb9f9b5b35a9ecdd30fd79903ed150708030aa902089be6dfe6fca19117c6ebeffb9fab0fb7c49d80d70981f1f09304a381c708df9b05f73511010a030aa70207000007f50201dfc7b3dbc8fae90288ddc5e2d0c50192b7a4e8ff01949db3d915d5e70deb170b07010a0307f10203000005f50206cf9bb5a6cc98af0ba2b9c385b6b71fa182d4929f06eeb8ace901e3ccc764e7039b03080302000005bf0247f2919f9d899701d0ada4fdb6c101d1f4e2ffaf01dbf2a5f74aeac11ff15703080305bd02030000048d020381a1f892e0c1b707cfabf68e8d02d9adf5b734d0b10b8d010603048b0203000003f70204b2f6f992e9ecb314c8fbe1e78fdb17b5effcb8b104d6e6d4dd25cea751ef01bb01080302000003bf0204e1ca8cb184a8b503f1bcd3d7efb517f1bbfcb1059dcce903c78702d70701080302000003950201000002fd0201000002e10201000002cb0201000002c50201000002a90201000002a502010000029b0201000002970201000002830201000001f30201000001ef0201000001ed02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048400
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
  have blk13 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨53,1,true⟩],163,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 406 0x4d50202bf88848ca9fed12df8b5c4a9a908d9b4c8e764a5c377d501fd1507080304d10203000004a50277bcf8b180e3c701b1e68ebedea535c2aa9e8f159de4fd17ddfd0fd11701080304a30203000003ed0201ab89cbfd83cb8b02dea6b39ed891069cabf9b1c10394c4b09371cdbb31a3210b080303eb0203000003c30249c8f99bdfd0b73ea98edeee8d0fcd91a4f50d93ab870fa5c308853515080303c10203000003b70201000003850201000002fd0202aaa1e3e7cfe5ed03e0fa81e0e39b19f5ae949918d8e89906d7db0ac7170b03010a0302000002ef0201000002e90210e8eab190fefd058cd3a9ecdf02d2ed838b3dfd8339a901a11101080302e70203000002c70201000002ad0201000002a70201ff9aadd1b4c6b50bf3febfa0c8ef1ee6d9c580df06f3f4f2a3049ab4e701eb9b01cb07080302000002a302010000029d020100000295020100000293020100000287020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
      (by decide) ⟨81, rfl⟩ (by decide +kernel)
  have blk14 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨53,1,true⟩],137,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk13 (.nil))
      400 413 0xf810201c29ac7a983bd8903cd8ac29bce9931e8f2cbfb03d6abe302fe8d01cb0b0308030ef90202f9c992e3c9e8af08e4d9a0e9a3d90ec5b7ffb98b05a1ab8dcb01c1d5e51cc9451108030ef30204bdbaf5c293cebf01d4c98cc6c8a701aae0eefdd53692bad778a7b3129906030eed020795a9abd696dfdd22e990aae09ec72791f78a9abd01fd93dc89288d910cd1070308030ee10209d2c1e4f2f5dfbd20abeebae8c9b703a584f28da501f8b9d4b501b0a2d704efff0bc70b03010a030a00000cc1024eabbcfad5b1b901dac8c0e7b0e55ad1cc81e9028ae4ad02dc9d02f3150108030cbd0204e2f2c796dda88505918cb78694e3049893abe1ef029f95f1f526b10106030caf0205f287b8c980c2d90f928adab2f69977a682eebf4480d29b71e1ab01848b571d08030cab0208a09e85aaedcb9b138fc6d5c8c7c312898bac889d1e9d95b732c89b37b101e701080308000007890201000006c70201000005b50250b2889ac0d6bf01b090e4d4d5cf2f99aaefc103fdeddb03919f0a9d4d17080305b30203000000000000000000000000000000000000039a00
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
  have blk15 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨53,1,true⟩,⟨131,1,false⟩],133,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1348 0x29ab025881a88edccde13bf7e397839d0fd7b8d89d0bce9fe30cda8311b901a117080329a1026c8ff4eaf982950295daab84f2b101d8c6fac38302fde2f4bb04c0c08b39a901cb0b0803299f0201aee895ad98dda37ca3a4e882db63a7a6c2ed04b2f2cd64e7350b03080329990202acbbd5d3a1b0af06a1aeca88d88d03f9a5c8c78777a0de8d449cff548703892107030a03298d0204b684dcd5e4acbd02d3b8b8dea79f2ea5e5d38f2abdc30c81210703080328f50204e2bcb98acab5d701edcdf2e7f99b02ae9ea0f4f704a3ac85e709e9b8f913d0f91ed75721010a0328f10204fa95def58e80ef55b5f0949127efdfcd23a5f129c1210b03080328ef02059beca296c5ff9f09efa89daba3f70edfd19cf1cd62a5a3e107d3b71ab53501080328eb0206d6b1b4fcde9e8f13e3ffb0c5b1b90ebdc4c2e6890cc7f2ded70999c9a704be93059b570b030a0328d90207e3b8ee80e5b89309d6d0d7f4d18d109aeec59c9707b7ceadcb0185a78d01cc9102d70b07010a0328cd0208b19185fce6c7c11392b3c7e7bddb2487d7919bed0c8b8fefaf01d7fab37f8d03ed15080328c50209aed3c788c5c3e50383b9a7bce2e702b4849c9a8726e6ff952ae18921e301a111080328bb0209f0dbe4a0fcdfeb17d79fbf9095cd4cd6d39ec4b501c6cdd1e6af0384a0db02c6bd01bb07080328b3020aa881f1e19ec5ef0ccdd0ab94fcf305d4dfb1beff2ca9e1991efba10cd1330b03010a0328af020ba1e88c88b8ff9b2bbae2a7edc8dd1885fd9ce09931e5f8f715f8d968e101a10b03010a0328a1020bebb2cbf69d8e9d23a8fac38e96ad1d9d8ddaeef302b6a4a8af53809901978f04b1010803289b020ebca6bcf6a1b8d304949a8699a7f909c8ec92e5c301a3cefb8706c5d301cb1703080327ff020edafdfcfdbcd4d526b6e8b6e78ee54c83dca897ff01a6c9fa8ead02cbaa97f104f0bac97f8d571d010a0327f9020fa5c59db0c3e4951dd2debdd2bc9f27e9ca92db9b1e8bbad3bf05b8859b04d4d506e315080327f3020feff5b2b9ac9d9d14e6b098deb4ab228e97938d9303fe8ce1c332c89b01ecb50deb5717030a0327ed020fef8fb5dee4dfbb2ba6b3f6b99cdd32848de2e0dd028bef9d8902fbb08108c2c308851707010a0327eb021197dbe5d883e8bf05f6f7a6f0be8510ec9dc5b6b1099183f8bf01b1f6c701cfe13101080327df0211df93a0fcf68bf90e98e284b19709e4b7c1e309f1ccc90c9aa109c3330b03010a0327d90211ed808dc4e0bbff1df1c5b6e3cacd03e486d0f28b02df96ecc92de7c5059b1703080327d50213b9accffbc3cb9f1681c6b292ccfd74ebc489f102a1cfbffb02aba7bf42d57703080327c30213e8efacfae4f9993db996accddecf2ea9c3aad1cf0cf587da9d0682b4f101d8e95701080327bb021583d49896ebad8b25efd094c8c4a30edfd19cf1cd149fbfa78506cffacf06a6850deb5717010a0327af0216aaebf2ccd0ec992ca9f48381e6af018bc3ee82f9b1018a96ee91bd1fc9bbdf29c135030803279f0216a9da98d6b7ff8b44ade882b08c9304aec79aaae75e9ed9b301a4e30b03010803279d0217a0b5d6f9a3a0ed3ad4b8a79fd9b113f1a88af4db16cfdaafcb18deb7e30489c70a9d2107030a03279302179f9dcfc0d2f0ef50eeb1e7d7bd9b7be9dbd6e6b7279be1f3cb1ba0f6c71bd5b307bd0b03010a03279102189fffffc5faa2ed12bac8d9fdb6d50bbba3d2b8e71688f0810b94f717c5350b0803278b0218c4c3fd85eeb1ef19ced8f5f4e0c1079c8cd4ce9507e4d5d4e37abbff1ff1450108032787021987e9fe8af8aebb17d79fbf9095cd16b9e792d0b313d7f3eee903b792a14ee701830308032781024500000ac100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
  have blk16 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨53,1,false⟩],113,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk10 (.cons blk11 (.cons blk12 (.cons blk14 (.cons blk15 (.nil))))))
      400 444 0x7c502149095b2b8cac5cb03eeb09f96979101d2d9cdadd7219da69b2da7e30deb110108030200000000078f0204d4bd9df7cd8d06c9fdbee7fb03819cbaa503bdc3fb04ec8d0cd1210b03010a03078b02030000068d02010000000005eb020abce38cded69511aef29598db3093d8b3a13bfca1cf35c88107bd1701080305e70203000004eb0203c9a8a0ae999bef0ccdb2dd808cdd0387b4cfbbdd028bf5bcc767d4d501aa97351d080304e902030000000004d70201000004c5020bc1eeb2a491a5953dbefda3a2fafd1a82d59ea2c302fcb4caa9019a9da101aeeb09950b03010a03020000000004b50269b2b2c7faab71aed6d3ed02f78ea2cb01bde3e709c7ed13c3350b03010a0304b30203000003c502010000000003bd0201adfda897a2c501b3e698d98101dcf596f30186858f01a1f301cb210b080303bb0203000000000000000000000000000000000000000000000000000003b900
      (by decide) ⟨56, rfl⟩ (by decide +kernel)
  have blk17 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],173,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 411 0x5db0201fe8ab38f91d3fd01ccf3b1c280c50190e681f9f11bfbbfd13f86eb18eb01cb01080305d70203000005810201000004e902029280c4b8f1f48504e595c1a2f599758dec8fd346c487ab57a2ff68e102f30b07010a0304e502030000048b0201effde7f29aa68704c8be9d9080b30187fea283c701ddc5fb9b15f8d915b101fd1703010a0304890203000003fd0201000003e30201000003d90201000003a10201000002f90201000002ed0201000002e90201b8e2c09ec09ac701d8bae0e0859101bbffabb8a9038ef998d504f1f9c10ceebd0deb019303010a0302000002df0201000002d30201a58cfdf3d9859d2ebfffb8a6e701f29cf6bd01cec99f279b0193060302000002cf0201000002bd0201000002b50253aad2b4f8cba501befba0d9f2a501a9aef0c3953f9a89f31d8bd5229101bb03080302000002ad0201000002a50201000002a302010000029b02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨86, rfl⟩ (by decide +kernel)
  have blk18 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk17 (.nil))
      400 504 0xed9021bc9e4d792b8d526fcd58de3a312ecde8fe515c1bccf0ab1c107bd210708030ed70253c4d7e59abd853ae2df97ce8d71f1cdf0d101bda8f49566eda711b9770708030ed50201bdef9184e48ca106afebb88de28924a194fdc52182ffb51197f508a1210308030ed10201fbcbceb0ace8a5629ccebca3a76f969bbb952fa7bf8734d0b103c5030108030ecf0202ea93d7929cfd8902b7b6db98ebcd02beb4d6eb8701acedd9af71c3f904e1030108030ecb020494ddcec9fab6db1ea6f7a4d4d704deed8cdf30a3d124831106030ec502078e82fabbe0cdf50fd6caee99e7f10ec783d5e2e759c7ced70c9aa14d06030eb7020f000009fd0205e0d9d1a6bdfdfd04f9b1a8d8dead019f91e990df6ec7c48b02cbf30cd13501080302000007d9021ebdc5a1d79a8902e2a8b1808102d2c2f2e50198cfe739a901bb060307d70202f1fcca83f9bee907d8ddbea29cd308969ae6bb9702f78ea2cb5898f742d54507080307d10205000006dd023ad48696c4d79d2187f386c5a70cbccecb8701f789977a8f03873101080306db0201bcedb9af848f9705d3b6f4d7f88903a0bea8d9814adf90df18c7a334ab03871503010a0306d90203ccd787f7cd929f0582839097a88308ebb4c496b308b99a89ab018ee2e101aded0885170b010a0306d5020700000000000000000000000000000000000003f500
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
  have blk19 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk18 (.nil))
      400 487 0x11cf024efb85e2a0dedb36e7eda4dee737b7cca98f10f5c1b302949708e71507080311cb020282c2ebafc3dea305c9f4fd94b9ef03cc98d1b8eb199cf0f306dad306e32107080311c30202dfcb8bf8a9c38104f3b0bfb8e1b373a593ef9f649b8d995ddbe115b15711080311bf020391cacbe9be949b018b99b5cfdc83018ca7cea6e76be8dc977b82b114a5350b080311bd0205fffae9a690a1e70497ccd6f798d74bb7a6a4af0c93a2bd06c5d315060311ad02079efccc84bea4b71de294c9d6e5bd129cd9c8fce50bdda8d3810283e5e365a3570b080311a50208b8bac3b6c0fc850efba3d1cad38f01e7ad81c2c726e6ff9509f2d108d90b010803119f0208ec9cc2bfb7e38536a483a0cee7f901a688b185fa9d04adebdcf727b1d926b501930b0803119b021100000000000000000000000003e400
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
  have blk20 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,5,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩],113,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x3bcb0212c9d0e2c8b2d73ff780b6c4e70180c9d9e4f90a95c1bf11c5bb07bd210708033bc50248a8e0c1e5cce72d8da5f9c5d311d2f39cf511c6aed70897e11afb771503010a033bb70256e2cded8be3a50198e8e98983bb02b294c4abdf01f9bec6a3379cb526b101a11108033bb3020185e0cec4ace5d514d7f59f93e105f1c5f4a902c3b5dd0499d1770b0308033ba702018c86bcd7e8ec8501c2b9a4f3f5ed2bdeaeaae91eaa85d13aed8543fd210708033ba5020b0000078f0201000005ed0201000000000004b50201000003bd0201000000000003830201000002e30201000002d10201000000000000000000000000000000000002830201000001ff020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨56, rfl⟩ (by decide +kernel)
  have blk21 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,5,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],113,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk20 (.nil))
      400 439 0x5ed0201000000000004b50201000003bd0201000000000003830201000002e3020100000000000000000000000000000000000000000283020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b400
      (by decide) ⟨56, rfl⟩ (by decide +kernel)
  have blk22 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk8 (.cons blk9 (.cons blk16 (.cons blk19 (.cons blk21 (.nil))))))
      400 447 0x4070000000013e0c8d70e88efab0230f4ddabfba585aa2d85a3a7c88bf8070400890407000000000407000000000aa59fd90b86d9c502038aeaa3b0bff9ba038df89bcc8bfc070400890fb598bcd1010dcec7d8caa9c10ddca3fcc6eb0705008900000000028bf584a901fff9ddd5020aa4c6a3b193ea9d0aaef598c9ddbf070400890407000000007df180c1c535d19d93c10234b3f09daeb7070400895b9aadc4f12ed9bfe0fd0236a5c7f2f9e4070400897dfbebb79f018b83a3a4d3023cf3badec1c207040089000000000000000000000000000000000000000000000407040700002dc1dfe7c7229ba988db0201ffa88debd9cedf02d0f4a28ce6ad0704008900000407000004070000000071badafd9cbaa15ee7a78392feed026a9ea2a29ccdffdf0198e587c9d5ddb4070400891994d085c9bd16dbcdd99ed90203d4f3f7cfbec38a05a2b0e780d9ed0704008900005bd9aea2e92cadd2fa95021095d2ebdcf1c417a0c98fb6b60704008900000387a987f102b3f687fd021dc8ea8fabbed82ac3ace0ecc00704008901cab3a7f1e501b9e7e3b6e10247aea1d58dcf66d0f5b9ce0704008900000000000000000000000003bc00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
  have blk23 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,6,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],271,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 406 0x12ad021489e39d9afd9511849584a6f50fadf0ade503e1d4ab01848b01bb1101080312ab020300000fbb020100000e85020100000db7020100000b910264cba7c9d5c5cd1fe4ae8ab98f29ead8ca8564c3968f7ceeb306c107030803020000098f0201000008d90201000008c1021cc1f1bd9ed6c70f9adb899f9502adc9c2ad3cd1fb21cd01a11103080302000008930201000000000006e90201000006ad0201000000000000000000000005d10201000005bb0201000005a702010000059b0201000005890201000004f50201000004eb0201000004d90201000004c50201000004c10201000004af0201000000000000000000000000000004890201000000000004810201000003fd0201000003ef02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
      (by decide) ⟨135, rfl⟩ (by decide +kernel)
  have blk24 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,3,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk23 (.nil))
      400 420 0x18f1025b82fcd1febcd9019de1f6a0eef701eec1eda3f314df8c91149ba907850b01080318ed0203000013cd020100000000000000000000000000000000000000000307000003072afe12aa008214f595ed0bc78b89020d99fac2f3eedf8606dde7e4f69ef4070400890581fb838702b1a9ee9b0210cfff81bd8e91aa08bd98bdf9b6c80704008922ee8b98cb01aceccc988f02499af1b6fde78925aae3d4d2b907040089000000000000000000000307040703bcf9d9a958feded50203efeea294a3b5c33a88f79e90bf0704008900000000000004070407000000002acceef8c3b8f108c2c9b1daa4fd0239e5f6cfd9a7d6ec16acea99b3f8890704008927ab84b1cd02d09abad0a90201ff8aa9cbb19ce462d28de1cccb070400890000000003a5a9b6f50899a6f1b10202d088ebe5e2e9f201b3fea7c2e9ac0704008901d493acdeb901f5ff8ff9a50206ab88f0b9df8a03b2b0d5f79c070400890000000000000000000003a100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
  have blk25 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x4880ccbf2a8caaf30202f9d6ef9484ce9d049f96e99bb0a20704008904070000000006baf083bd18d4bdd8d90210b6fbc3cba4070400890487898f9f0cbfaf88d30211cbaef9d7e70704008927a0cc83a707ecf5cdbb0213919e9793960704008929dfee9ebb2bb3b7b0bf0213f495e5f0ed070400892be38c9aa114b8968aed0214a5d1cd9fd90704008921f9acd19535c3a4a6d1021588c99bfdb0070400891096a7d283039e87f6e70215ba8583ac9c070400891fd0b9a0b729b0ace48b02169cfcd289f40704008930b0f198b909d6c9eba50218f79fa5d1e6070400890df3dab3ed31c293edc90219da96f4afbd0704008926f0d9a4cf1f92b992c3021aeecaaabc800704008905faddb9b52ff6e1a1f1021ba08691eaec0704008922c9aaa8eb29fbdcffaf021d97b196d586070400892a9ed5f7d11490f1d0dd021dc8ecfe83f20704008918ffd082b333de91e3d7021edda0b490b50704008928c891d08d36ecd28ce9021ff1d3ea9cf807040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa00
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
  have blk26 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 517 0x7fd0201f6a49099d3c702dbe6a9d0bf729584fb01a1d0ab01cfe101a10301080307fb0252aecf95f3fbb501c4b990a7c3bf01d087f89da14a9ce2cb0b94f703890b03080307f5020189a1ece3cd9fa101a4ca8ce8a3cd5cd5a4ab9311cbbcdf15fe9534ab01e70b03010a0307f10207000005fb0206d8ead1b3f1b5198aa788a8f958edc3e7ed5af68bab16b7cb0deb4511080305f90252d0f982abe6cd5de387fcb6dd0ebb8de3a909bab8e701df9703ed0b01080305f50205000005c30258ac96cbdbe79b01c393c884b4d901da92b9d9d901cba6868b2aad812dc701cb03080305bd02030000048f0201000003f9020bbbf3b8a5a4ad1bfbf1bcd2ab1e80f8ebb519b7f39306a68513c33515080303f70203000003bf0201000003950201000002ff0201000002e3022ee999f1bde9eb0fa9fc84b4fd0697b4f88d0682a49301cc91771703080302000002cd020eb8dfedffd3bf09aea0bbe39d079baecefb02fea0c303d2d30995210b03010a0302000002c50201000002a90201000002a502010000029d021f95a1fecdf5af27b780e3acd31c8bd280fb1fec89c919c5fd42d5170b03010a0302000002990201000000000000000001ef0201000001ed020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048200
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
  have blk27 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨53,1,true⟩],157,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 481 0x799025adec7c3befeab4891f7d6a0cb15acfaa0c735d6fb01c5bd01cb0b03080307970221c7e59f81b992bf06c2dff3afc79306e094abddab02b6a4a8af01f7899701fc9502e5010803078f0205000005f5021d8af39e8ea0ff9f01b0f8e6989392f57e89f78df0f70180b4d3a0912e878ac3198cf10e8101a30b030a0302000005ab021a91c6a5a9bdc7d10785a7b094e49d01bfc9a6b59d01bcfbbc8501e19ee11e81210b080302000004d70201000004990201000004870201000003c50214b093fcbd91e98537dfdbb6dabe8708b8ab8df0fd17a6e1eb05dfd319af350b080302000003b9020dc7b08e81c7e1dd13b7f4f2f2e4af0f859cdc9ae902a6efeba31de99f09951703080302000003a50213fad6849ee39d857c99cfdae095af71bb91fdbcc34299f0cce50ebdada506f2e7049b0b07010a03020000039d0201000002f10201000002d302019c93e8e7d780e73485ffe59399139aa2e4b70197d8d12dc707060302d10203000002c90201000002c50201000002bd0201000002b30201000002af0201000002a102010000000000029302010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003de00
      (by decide) ⟨78, rfl⟩ (by decide +kernel)
  have blk28 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 433 0x4ef020fc097c083c4aab7029791d1ab9fa14999dcd3c32fb9fceb13d4f10ac70b01080304eb0203000004c90201000004b70201000003e90207eff2ceffc08a9d08d7a4b2f4cec711b4f0dfedb11294aaf8af0185aaa30188d504c70b07010a0303e70203000003b3020abff8bff0ea9ccd049dedc3c4f1b1018dadc5cbd70182c5958723acbb03872103080303b10203000003a50207a4f5d199f9afa1039ee4a4b7c4b73386b29ba526c1d5d108eda51ed70301080303a302030000039f020100000391020100000381020d8dbdf891ccdf970ec296d4c69bb305caf6a3c9dd03d2b3aeff01d29cdf01848b01fd31080302000002fd0266bdc7e1f5c1f72c948aa0c6d70ef0e4dcc103fd95995ca102a11d03080302fb0203000002e50201000002db0201000002d10201000002c70201000002c30201000002bb0201000002b70201000002b50206c3a2f3fab4ddad0e8a89acfef6f50883d9c2bba50689d7908703dfd5cd04ccb101cb07080302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae00
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
  have blk29 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],117,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk26 (.cons blk27 (.cons blk28 (.nil))))
      400 716 0x7dd0210c9f58dbdb78abb65f9dedf93c30193dcf48be520c2b9d70b9c8d0eef4d07080307d70203000006bf0203b298c0a8ff85eb05a7b3b4e3b3d301f5c6ae93870180dffbeb3bd1d577ed4d0b07010a0306bd020bd1dda4898ca2b1048cd691a9bbc119d4b4d1bf0986d4bf6bd717060306bb021be1aba7f3a9bde530eba2d5b8e1a523fcb8acadc3209991a3a702dbb0f708e7210308030600000697020b928fe8e9d4c5f908e7a7c5f1f1e304a7e4d5dea902cddafcbf01e0eb01fd1501080306930203000005850201a8bdf9bdfaffef01bcf7dcadb2bb01fb85b1d19156ceb9eb38cb9942d503873515010a030583020cbbe1d9f6b4bdf91981f4bffddbf905ae899fa08d04dabda6b3018b93f10181e91501080305810205000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d90201000003b9021ea7d4938bf48d9b2b96b983e1e2c711b6a0e982a10881f38be709e090a50897e1059b210b030a0302000003950201000002f70201000002ef0201000002cd02078aebf5cad5d2ad0188e6d1e4b98f01ade995b7fd10f68dd1018e83059b1703080302000002c70201000002bb0201000002b702010000029d02010000028b020100000285020100000283020c9cbb9bb39aa6e320f5a6fef8dd992f8ecbeb9ff322b5839bcf05e489d102a0850b03080302000001fd0201000001f7020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac30201c5dbf4fcc9c88501fac7dda68dab01a3bd8bddb538ed80d917b48f11b95715080302000000000000000000000000000005c900
      (by decide) ⟨58, rfl⟩ (by decide +kernel)
  have blk30 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk25 (.cons blk29 (.nil)))
      400 412 0xac50201000007fd0201000005fb0201000005c30201000004910201000003f90201000000000000000002ff0201000002e30201000002cd02010000000000000000000000029d020100000299020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070000000001e5d1af02fdea83020ffbfd858db792f90ddbf392fed3b1070400890407000000002fe2c1c338e58fe7025faeda8df8febf608ee8f6efe5070400890f90b48bd706dbd29dab0203a3f998f7d09a03a7a0b9b0f80704008900000000000000000407189ea185d101b4d7d7d7fd020ec69e92e4bff2d812b887e58ec9a70704008900000407000004070000000001899c9b0191ce9f021bfbfbd9d8c9818924f48a94dabdfb0704008901e4a689ee8f0686b2d1e683027bb997ff86bfe001a2f386cba49c070400890000149193e6b316efda82d70204a0e9cbb4e0e805cef8ee88ec0704008900000000000000000000039900
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
  have blk31 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,5,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 428 0x5b5021fded4e0a0a3ef1edaf4f2c7811b83e3bff911eaae9b07bcd309950703080305b30203000005a502010000059d02010000058f0201d6a790b2a2c0d90180e4afecccfd2aed9bfff524bda6ff18d8c505f721030803058d0203000004ff0201000004f70201000004f30201000004ed0239bdbbc3abf2f301b6b5a7e0a5e14afddba8ed339cbad91daa9f12e11701080304eb0203000004d90257b2a285a096a317c7f0a9feff16f2feafc30c9af7c50ea5e104d7060304d70203000004cd0247d5fddfc7eb8d01dc8ec8dcd6d302eab280f98d12b7a5bb09ea9b11b95717080304cb0203000004c70201000004bb0203dfbfd1a3f58e8b139fa5b2d5d511a7cfedf901dedbe548e5790703080302000004b70201000004af0202d3a7eecc9ebac104fbafffd0e8f105f5da9885d95cd488c30fa8b9059b1d03080302000004a102010000049f020383a8f1d6edc3c50293f88ad8f9dd01c1d7b483b74fdccdc76bf6c711b90b0308030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a900
      (by decide) ⟨216, rfl⟩ (by decide +kernel)
  have blk32 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,5,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],313,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk31 (.nil))
      400 431 0xdf10207c69ff0da83f9f12dff9696b5d52cb88995a558f9f89b07bcd303871d0108030200000cfb0235aaa2a398a78d0182bebec7b1a30a8a9e81fb14ef8ad32faea56db701cb1508030cf9020300000acf0201000009f30204c5eae3e6e4c3eb4fe4becab5db28bee2b2f30991df8d24bd170b01080309eb0203000008f70201000008e30203a9fe9edb8ce1e304e8b0c2e7e9db05c695e9b79f14e0f1b5279eb939a902eb03080308dd0203000008bb0201000008870201000007c90201e8abe3adf6d3d701e6d9e6a0ce955298c0b3e10387ebdb39a901fd1103080307c70203000007a30243e1dfe3ffc6f168ca9492d9e138d9bf8f8f12d092ed07e7c307a10701080307a10203000006ff0201000006e90201000006cd0201000006a90201000006990201000005fb020280b39fc0a88da11c91f1cefbb322ccedb2e10fdedc8b1396fd24bd04e117080305f90203000005db0201000005d50201000005b9020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ac00
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
  have blk33 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,5,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk32 (.nil))
      400 423 0x16cf0201e4e5a2a3be8ad906cca9b4bcc8a104b3f7c299ed58aad4f306a0d70ab31101080316c70203dceefee8eac89d0f949cd0d7c8cb078799ed9db905cab8bedb05ed8c9903919f14a54d080316bf0208ab9bd589e8cfc302a9c5d2edf5f102e59292bde702a7dcdf8103e1d4ab1997571d080316ad02098d94eba0d1b29120d7ce8588ef9f05d7c6edd9b505a886b09703cce6cd01d6e101a11707010a0316a9020ac6bdf3b3e3aa9927edc3a592c78f05f69acc89af079cd4dcaf04eebb9307bcd3570b080316a3020b00000fcf020bc9e7fbaee8d914a199c4b2912096f9b2dd3d9acbbf2589dd28e3170108030fcd0201cdc5b481aedacf0180d9d8cfd98902829ac1f9bb17cda8a50bb4d324bd02b30b08030fc90203ee9ab895d0d3c704c58eadde9cc507a1d59e9e8501a59d9a8302d1c1dd58cb05f74507030a030fc30206f3af8d8ab0f7830586f9dbbbfa9304ac9efbc8a302ffb888f701f1e38503e6f107990b07010a030fbb020900000eb5020595f6898196b0b901cb8ef497ea876ff39ac8e506b3fb9b0b94f757030108030ea7020300000000000000000000000003a400
      (by decide) ⟨146, rfl⟩ (by decide +kernel)
  have blk34 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,5,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨283,1,false⟩],285,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 434 0x22d70202b9fcefe896e7a905bbd2f9b5f48303c4ff9abcf548afd9d778a7b30198c71701080322c70202e4f99c80c48ab302f883b5e0f1fb039b8aa0f301aee4db0294970cd15703080322c50204d59c8d88deabfd059080f1ccfed104afd0d881a502f8ddc6f102ddb3d701a1f30387350b010a0322b90206c4dbf3dad7f98b0893b9edbbe5d130e69ce4a10bdaf6f9139ce31dbd1701080322ad0207b2b4f0ba9a90c913d89ce9e2eae7029fe5e891952a8ffd8519bea3451701080322a7020a8686cbdff6e5992bcc97e881f4891b9fba8ff3b116edf697ab31acf0ef31bcd332ed5717030a032295020bc5deaca4c3bcf135ed95f1b787ed2bfffab684a15af4e496c167add7852aabd518a901cb11030a03228b020cf3bfa0e98babe501d88bc2a4e7bf40abbe95810fd093f71e91e9029b1d0108032285020dfdc0ede993decd19aa9f84e4a2c701c794e9cccd0284fdbbd101bd8787059b3307080321fd020fd59cebbdb7cbf30bc3e9d3998cd115dadfc2b5fd29e395a1af0182c7f7548701a103080321f3020fd4a6c489f6eff134fb9dfeaedfc30a91f2f5d3a701e09adf790b0701080321f10217000003af00
      (by decide) ⟨142, rfl⟩ (by decide +kernel)
  have blk35 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,5,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨281,1,false⟩],283,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 692 0x2783021b89eefe81fcdf0fce898dc9d90fe69cd38902d7b9e702d1bd0387150108032781020185aa938ac6d2856f8291b6a1c110b2e7a8db7781dd018afb02f30703080326fb0202ff9cc99d9cd0f350e99cf6b69141f5c6fdf529bdceb13697e101ef95059b1707010a0326ed0203c2acade4d68af304e6ebe6e9c6f70595f5aeb8d52dcaefff2589dd32bf7701080326e90203e6f4f6a294f1b103f7fce8bc99e15a88ad97ed25f4b58932c89b42d54511080326e702059ada85ddd4bdeb02bad0a6d79d890389e389a4e301c6bfaec315f8d918933301080326dd0205ffa3a4aed8e2eb08e0ef97fabbbb139ed5abaae107eff8cea901e5fcf903aa8904e11703010a0326d702078dad8aacbcf4a909bab4afb5d1df04f1c9b2abb912d092ed08eda501cb060326cf0207cda694d8a8d8cd34aef7ed80c3bb16f488f0fbbf08c697bbd9039ea89503fb8f4d01080326c902089fdc8389c7d4e929a9eee7e3affb10caca93fcc507eff8cea901aacce332bf1501080326c50208e2c98192f98ad50a92a8a6c3afcb10afaeabb6fd098988bffb06b7ded301eb9b060326c3020ab9b8fa88cbb8c709a9c29ab6a7e708d6db909e8f388389bd40daf51ff10b03080326b7020be3ade5879de39711dbd4fac8aae90be99dc0e2df048ba786a56ce1cf059b5715080326ad020cdcb588c681d4f903ddfcbaaea0eb01faedab96c71da2c299138bb108d9060326a7020ed8ccf998ceefcb019c93e6bf9b9d4284c4f2f711ac9cf304f6c304e13507080326990210a3e0c59df5f0a90c86dfcb8da7d701dbb484fc973789de811e91e9189301e71707010a03268d0210f2e7958fd484cd27f8e4a7bb8bd308d9ecc585af068ef8b2f301b8c3af0195d74501080326870212b5ceb4d9dfe6bd16e9fff8caa3b958fabfd5a5d901be92cdde970497f5a905f0ff09c32107010a0325fd0225000005b100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk36 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],157,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 437 0x3c70254f79dd8ddc5cf02c0c5d7c1afd701e2b7d0f9cd4c82acd72589dd14ed1101080303c102030000039d0224a69784a591e949add2ebba874ff1a09d9319c1d79106c5d306e3060303990203000003850259cfe5a6ab99c73286b29bce8d0c83a089c101acaaad01b8f3572101080302ff0203000002e7027ca8fe8eb5e8bb01a4f4e884a2c101bcbc9df9df3fcce9fb21cd019f0301080302000002d10269ffb0b688b39b038da2cabfeccd19abce9c811084d4d72fb5771101080302000002c90201000002ad0201000002a90246e6e987f7e9a102a0f6b8bbd9d109f7c1a5ddd304f9e7c7d702c79e9903f58d0deb5711010a0302a502030000029f026bf0c3beaeaec1028ea3c8d298e74fa8f3d5cb03f9dd9b04d9e3210603020000029b022eefeafe92f6af3fc993dbd0c3429b80c4c53defe0bb27b1d941bd3307080302990203000002870201000001f70201000001f1023c95cde8e99df912dad3c9bcb31782f0ffe11492e2e116ebab1afb571703010a0301ef0203000001ef020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b200
      (by decide) ⟨78, rfl⟩ (by decide +kernel)
  have blk37 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk36 (.nil))
      400 754 0x8a70206adb0c8c1ee8d0c82cdffdb950890b3d3ed03ddcaf902bef106c10701080308a5023be7adb2f6a5fd4ed4b2a3e0ef08d5fbfbfb3ea5cd548702e51d010803089b0246ecbd8ac4f7992fa780aaf99102ff8ed1c701eeccb301aded06e3150108030899027cdfebdedad08537e4fef5b6af65b2ada4cd0ce984d507e295038911010803088f02019cd2de85b6ebd373fcf8a79cad02ed87d8aaf30485cab2d102b5e1b90489c70deb01bb080308890201a2dcdd89b8f9b705ce9dd8ccffe304a4cfee90a109a69de3c705b5ecf10ca58324bd03080308870201dabca1f2f6a88703eaf28dafb58b04e2deb293cf018fc3fad736af9301d6e103ed1503010a0307fd0201e2cbfcfbf1a39706c1c296edf7930494e3bf8efd48b8af89169a8742d503e30b03010a0307fb020284eba78bec84b904ccb7afd5e2e90b8ab0bcffe501c2ac87ff018c9f9d02eead06e3210b030a0307f502029f80fadbf2fbc50d89f5c0c1e31ed8f7e5b125bccfa904efa329c11103080307f1021500000693025ca0a0d2e08dab37b0919096c57b99a0bfdb0292e89db953c79724bd1d11080306850279fa8ca8e6aff101a289cafbd78f7a98c2a7d32f81918d0dfbad36cb571707010a0306810201b89993dce7c4b50cf5bba786a50bf6c2fca902aa9ceb0686b712e15701080305f90201d38fedb4e4e0ab03cd8ac29bce990dd1a1e89e930ea2eea1b71293a501e70b01080305f50209000005d70236beeace8ef79f01a2ccc4dabe9b01fcc4a1c7d52d9e899b05dda71ff14d07080305cf02018a8bdbde88d4e901bcfa81f095e720be92e8db43cdb8e50181f9a774a901cb07080305c50201ce91dfb0d69bbf3bb2bcf0d2e919e1ebced144dbf5993e9fc308e7170b03010a0305bd02070000049b020100000483023bcefaaaffdfd723bccca5be8f16b8e9abc101d08eff05809d0fe7572107010a0303fd020187f0b4f0a6aedb0190abb4c78e832feca5d89b44f7faed2897fb01848b1101080303f7020500000000000000000000000000000000000005ef00
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
  have blk38 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,2,true⟩],173,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 435 0x39b020befebedce8c9dbb209b9981d3eeef2aecd69993ab10cba2e7b702ceddf901df97571703010a0303990203000002fd020bfdae96bbbf849b0fc9f6acce8b910181cfb2e7e12e88a19f0abaa711b9570b07010a0302fb0203000002f50228efddafe6aad29d56dbae86d2dedb2cacb79d8c9f16daf1be8b07a8c7fd06f9db3503080302ef0203000002d1022eeaacf78acdbbb301d0a8e7a2f09ce3038ae0faabe29f01a1d2ca9bb301fab9ef018e8303ed1d07030a0302000002cb0201000002bf0212e7eaebb0e9fcaf06c691fe9b9f8719da819acd0895d0ef02eead04e11501080302bd0203000002bb0206cbd7d2baace8cf2396cec6fcaaa518c8caf7bac302f2f7de8901eceac51ed70b03080302b9021dd4fd91c8e3ecbd138aa3bbc5a9db11d0f5b1c88f2696e7b531c8d764e702bf1d080302b70205000002a102010000028d020100000287020100000285022f93dcaff99cd28f3394f3f0c784934ee98fb19d1688af9b138fc31ff1572107010a0302000002810201000001f90201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b000
      (by decide) ⟨86, rfl⟩ (by decide +kernel)
  have blk39 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,2,true⟩],149,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk38 (.nil))
      400 548 0x5970207f3e2c7a1cfa59b04e6fcd59c96eb5fc4da97bd48d39ab7678fa7059b070308030595020fc48ba790cfbfff459ba4b2e9dca301a593b18ee2cf01f3e187d6e304a688a3c50ac8c6c90f8da131a301a1170b010c0305930228a4ceb4f4e6889b1bf3afd1a0d0b31689f1d1b5dd01d1b3cc9701b2e8fb01aded05f7350803058d0240acaeeba0a4e4c549f4e8d581edf53eadcacbbdef07c9d0d6eb0586efd50688b70fe73307010a0305870250e0feb3ff90f7ed39b987c6b1fdd131acdcb294cd06ee9aaec501a094d31cc91d0108030583020b000004f3021eeb8bed8482adf15fcdad94bca5b729b898a6dfbb3bad92809103b88dcf018e831701080304eb0226b1c086e185f9d101f3bd91b8bb8f8b03eff1a2d2e8a1368ea9c4dd16eaa1c50a8ea502e501080304e90238fa96d189d893c56a9cc881989dab0f849af4d1f106b79daaa904a7b9ff0ab1c102e50b07010a0304e50253efaedeeb83e8fb0eb0efc398b9b321e087f5baf30ba8f1e19b02b09a8d0489c705f71707010a03080000049d0201000003e10207df93e1cfdcaf8b01a6fb84add5830193c6d6b09d06e8b6cf02f58901930701080303df0203000003c10226adadcf8ed0c3ed14a9edced49fc3048bea9b94d501d4e6c5af56fcf364e701fd0b07010a0303bb02409c9c9398f7bcf5019b8ccdd2cadac102f6c9f5bde4dd72e6caeca13fbdc88b0be1fb06e31503010a0304000000000000000000000000000000000000000004a100
      (by decide) ⟨74, rfl⟩ (by decide +kernel)
  have blk40 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,2,true⟩],137,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk39 (.nil))
      400 643 0x8bb021eb286fca484d69f19fea0e2d1a4d906aad88abfb302dcda98e95396b36ed103870b03010a0308ad022ca18faf8aeca4eb0cbcdb9287fc870be09c95e88b0b9f86d7ad56c8f901abfb210b080308a7022ffaa1fdf7f0cce17da2d3c6aedab101ac80a7f9b9a15bfa85e1cd0181afbe8761dfbb01c89301a107010a0308a50247eaafa5e9dd91d506bf9ba6e5cbc50289f5dbacdd018bf7a3e306fbc91ff157170803089b024ac0e087b091a69101f7edb5c0d7f5cd03bb8088b3d09301c88ecb9e8313e6fd8115faff1afb3511010a0308990260a2e2dac9c0b6c3039094dc82cefbb90191eac791e58f01b7fdff9d30e0ff42d5049b170b010a03088f0270f9ce9df19be4e71bb792ed94ccb74fa481f5b4e778cedac4bd3984dd872589dd26b17707010a030889027195db89b5bdb6dd04c6a3f2ead0beaf04f086cf8d87fd03fcc6b9810690eedf64e702a11503010a0308870211000007cd0203e78bcb96b3d3850481b69bb4f69d228eb983bb3e9fc373930193060307cb020e8682fc98fcf0b31383e0fce3b3cf07aad5ebc0bb0be4acf9e1019a9da101c4b70701080307c70231ddc1c9abd5a18b5ca0def6c19f9b2edfcedcfde31496a9b0f703acc1cf1cc9570b07010a0307b90241d5bfdf94c1afe729cfdff0f6b7bd03859cb381ad01abf2f541bd0b0701080307b30250bdcdfad2dfbcc90185e4e0aca5e7ed60d690ecb7c53b90b6c1ad1baf98c90db1d704e101080307ad025bc5b6fed8dbae992cbcdeec9e80bf20fdd09db8b101b4b5af9902c79e990595ab01e715080307a9026db5abbe97cafbf90390ccdfacd3a685089aafe39aecd903ed8afe8f8f02b7d184ef02f6c787019fd101a103010a0307a1020f0000000000000000058000
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
  have blk41 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨53,1,true⟩],211,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x2f70206ddbbadbaf3ebef06afb3b994e0e709b4f6909f81048dd4dcd90199ccef03a69b02bf01080302f50203000002d7021e8ab6dc92b4f1cf079ca0dff9f5af02b6fef1bcf54cb79ce708a4ff18eb571707010a0302d10203000002cd020bb49e88d1cff88706c1dff7f0e4b30380ac9cead901d2f5e2ff018cbef901ceab01cb2103010a0302cb0203000002c90201000002c10219f0f6ead6fcba910bcbb9cff8f1c710d8c393c6b309c2f0eb91288d9101aded02a103080302bd0203000002b702168a86cbe9fd9a8b1794fefc9cfbad0bfee08bdefd07d3a395eb17a6bf571701080302b30203000002b30201000002a502010000029d0209da92d0e8dca5c933acd8dbb181c71ed3fe8ef3b30290cf9fc7088adf1503010803029b021be2fff6b4e0ded31cdfc8dc99cfe302aab8b793d57cb8838302a8c90fe77701080304000002970201a7a7b58ef6d3c302ffefd1f2a39358b2a5a9c508a7dccb079ccd16cd351d080302950203000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)
  have blk42 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨53,1,true⟩],179,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk41 (.nil))
      400 443 0x4a50255a5c989e1f0ff5a9e8db9f1890dc8b2b98f018484e54ac1350301080304a30213f29de3f2dec1b71cb7b7e9c9badf09f3b3c889bf039d90bcaf018e82b968e157150803049d0205000004930215abd89b82c5808126aed9ecaee2d531bffaa4e98f04f49ae4c503d6bed101b8f315070803048b021bebea9290b797ff48a6c3fee3859b01ab96a8efbcf52483aec9f105c892f702eead0fe701bb07010a0304890205000003cd0209b6c6b68ddba89501fab8de85888b0489efcaeda90685eabddf03bac4f7498f572103010a0303c9022a84fda098dfd9d92ca9cde9d2bf832694abb598a503d9a4b98b029bdcb103919f04e11d080304000003c10215f7c6e7a2d6eef10897dbddb2d0f702efa6fafbc531d9a4b1498af548d71701080303bb022592bfcb8ff4e0ed01ee9896809bb5c906c092cadf8de10786f7ed875fd48f0cd1210b080304000003ad021ff2dade9094e7f3148ea8e8dff8f92cdf998487c517fd93a0a701e6aef3548701a103080303a50228e2aefff9e2cdbd33928a9debaeb922c48b84e5f31893d5d8e7168aaabf02cbf37701080304000003a30201000000000000000000000000000000000000000003b800
      (by decide) ⟨89, rfl⟩ (by decide +kernel)
  have blk43 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨53,1,true⟩],163,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk42 (.nil))
      400 483 0x68d020fa1b9dd9c8ae5eb01c3f6ef9ebba321fbfed7d571c3f90197c502bf1703080306850217c6c48af9cc96f53a9ca9edfca514b5f7eae551d8992aaf571103080306810227b0c3fb89cdf9a15d82dfef86cdff01b6eeafb88df101fdc79affd70e9bd3c51385cb26b101e711010a0305f9022fca95edf5d6aeb768b6b39796cdb732f3dc99fa9777d8cee1db0de5a7cf04f3e70cd15715070a0305f5023ad69afaa7b295f90290de8ad4b092f70286eab2a2dfab0184fcd48fc75f949e9130a3d126b13503010a030a000005bd0215f598c1ed80bf912fc0acd5bed5b312b8caa6d5ff0bd7b1febf03a5bceb03d5d509c33503010a0305b30228b4a588f2dbb2ff63ae8f87f39fcb61e0bfd5eaeb01d6e3a3bef148d39ab742c6dd12e1450b030a0305ab023698aa95ffb28b970193efbaf3b4b8e102f3909bae9a9b02a4a0889aa317f4a3bb02a2c702f307080306000004e5020d8585bee8faf8d53ae2e0b2c58cc15ba4decbebfd739bfaf59d66c4e9a90785bf06e317080304df021dcd8ffaaa8cefbd5adec7c3befeab31c483ceaec91be0a5a5b301cc9fa304e11501080304d90222f1e1d8f1dd89f50182d4b4e2c788a10188a9e8849a9537fff6f1d708f6a195099ffb09c34d080304d70207000000000000000000000000000003e000
      (by decide) ⟨81, rfl⟩ (by decide +kernel)
  have blk44 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨53,1,true⟩,⟨151,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 464 0x9e90207d2a597cb88bbc913e39ce4ccdd91079bd08485d506c2e592db0281df9515b101cb0b03010a0309e10215e8d7f791e4f0fd24f79c89eff1ef33f99ff1faf34b83d1808d1ec6b2e510a99d07bd07080309d5021cc9f487cc8df29157d3d7f5cbef9535edc59fc1bb0ba280a5c501cb8ba17a8f4d0b07010a0309cf021efcb79981f9dae356d6f3e4dea7a71899ccebcdab07b889c0ed0394f99948a357210b010a0309cd0226dc9ce0a0f6d2ff0af4f4bfaf8bab0ed0d2eaf88b098893e59914d8b54ac101a101080309c7022dddb8d783baf9ef1dcae2919c809d16defcdaccbd16f5dfdfb57f87833ec3019f07080309c10232cabcf79b86e3cf13a399938f97f90bc48cb0fb8705d5c2d7d340c0e964e701bb15080309bd02409fd5ceafdd83bd65bfca9cde9cbd4aaacfefc1ad1888b4c6890596a8df03b5d509c3170b010a0309b1024981f0ffa3dce4d101c8eb96dbd6d8d92695abab90a3068ef8b2f30195f8ab26f7019701080309a9024ec9fcaabfe0f2870394a6a4ae84b5dd59bd95afccd525ffcc90ef04df98d70489c705f7350b010a0309a30255bcedf8e482d9af03b38bede7cadaaf02fcacf6bfb89f1ef4cb87db1da991c51a8ba72aaf0b03010a03099d0217000003cd00
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
  have blk45 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨53,1,true⟩],149,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk43 (.cons blk44 (.nil)))
      400 695 0xb850203afbec294eb978b7996aeb380f329e1c2e3e5029efcad02dc9d04c7170b07010a030b81020dde838ae1f6fef70ddcb7c186f2df05b790da8fad09b9fff1c9059dcce901a1150708030af7022092e6ff8af0d5f743c196cea9b19f27adb489acd90dcfe7dff704eab7ad01e2c9770308030ae50228b08c96adbec29b55848ad6cbf7997cd9d984b9d72382c288df25a49ae71197f505f72107010a030add022e92d4bca3a8dce90196f7bbf4b7c5fb0fbeadbdc2a701ba8ccfb107a19103bf170b03010a030ad7023597c6f4eef3d5d935b898f695b4d32ab2fcf19df71190ec9b9106dedb9f17ddfd019f0b03010a030ad10256d7a99f97f1c8f902b892c1af949bf507d195eca7d0d502c3f59fcbfd06a5d2b50a9ff303ed210b010a030aaf025f80a79ac0c1c2b139e5a5d4b0f6e550fc98b7c4c317fbbced9f40c0e96fd901930108030aa9025eedf2d0d0bfef9f02cfa086eb82c48909a3a58fcdfdeb16fd9dbacfb70de68cc1a503b1eb9502d0b54d0b010a030aa70213000007bb0201dab0c684af8aff01cafac28abcbb4097fef89d0fd1d4fb05eafd05f71701080307b9020bc0aa84d6ddcfa74fababd9c0dd05a490f3870b8383a91f9ecb26b15703080307b30214debccab3ecffe347a8b2efbf949d11e28191c8d10ac6a4fcf10ad5a4f90cfea515b12103010a0307ad021bd1f2e8c5a79d83179ff2aaf9bacb0d85b7cb9acd01f8b9d4b502afece901b4a7049b03080307a90227e88a90deeea2930187bc82afa6c9c32baf869d98db10e7d4cde772dac76fd902bf17080307a10237bec8b2f7bfb8e901d7fa8698eea2c501d48b96e3daf901ba89f1c2f101bcb3a4932fd6ef4ac11d07030a0307970244c6f4a6fe9dbce701d689b5f4fecaad01ea86b7e59091028bf2f3a7d101a8f5ecd3019bf2f903d2d357170b03010c03078f020f00000000000000000000000005b400
      (by decide) ⟨74, rfl⟩ (by decide +kernel)
  have blk46 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],251,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 426 0x2eb020efdfea5d1d984e95ab0c38adacbc101f8e4aafaa4af6794e2f8e506dbcbcb02eed912e14d17030a0302e70203000002df0206b299c3d881c58d02d8e8cdf1d3e502b9d78e8eab7385f4a703aa8903871501080302dd0211de96b6c0d99bb118f5bee4bbe8895dc7ac86b1a3258de1d48102acc3d704c4a102a10b03010a0302db0205000002d5020f9faac7b287dbe12fc7cefeaafed72796f997c79104c9fcdceb6fc5df4ddb771503010a0302d10203000002cb0201000002c90201000002bf020c8cb8ceb0af8fd105e7caf8f8c9cb50d7ae80f310a7c9ed079ccd11b9571503010a0302bd0203000002bb0204b9e2abd884f6fd0ac6c1ef98cdbb0af09b94cd01dda68f02a8c90b8d2107080302b9021296dbc7e1c4cff13591fc8a8aab9b02fffbbd98cf0ba2c9f706c6fb0deb1501080302b70205000002b90201adf0fd94fa998d5086d2c781cd4fdd9c95811ac297870188d50193060302b7021bf6ecc6c2f2aa9d01f8d6a289e4bae70498b8a6a2be9d03abeedde09351aaf6a1029db501a1070803040000000000000000000000000000000000000000000000000000000003a700
      (by decide) ⟨125, rfl⟩ (by decide +kernel)
  have blk47 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],223,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk46 (.nil))
      400 462 0x3bb020addccb1f9a3b6a101f8c885d9f59301a2dcdd86e740d8d0f54cc7cf4ef101e70b080303b702229ad0ee81ebf7d529d990c3eb91ff1bd0a3f7aeaf28d2e6f1e902cea38103aa897701080303b10205000003ab021887f7f5e488c9872b95b6e4fbc8b364a193c3e2f745efc0a6cd27cdea9b2680c33dd17707030a0303a50220aada9eede8d7f735e580f7e7f0e5409b8594a9c52f83aef1b51d85b7dd0f8da103a30b080303a30205000003a502048ca6d5e1f59af702b4ca92d980c901edf4f8b08301c9c091e101a9fec53dd1571d080303a3020300000399021bb69281da88daef23cda899ffbef56ccb9e84f4f161c5eda3e522bc85bb07e7af14a51503010a030391020300000387020586a0d0f280a19b14c689e8d6aca301d595a4a1d5038baad1ff17ddfd04e13501080303850221bdf7b8e3ccbed14abac7ebb298f95ba9b2e9bc8704a9c6a2890283d89b04d3d109953303010a030400000381020983f2d9d0ddb9c319e59c9cc5cbc50ed3ecfefc9f02e7fdf1cd15e0d715b13101080302ff021cdef9b780f8fbf713b1f9c5e1d2bf36c08de2efa53bae8cd0fd17dcee9309b3dd05f71d07030a0302fb02050000000000000000000000000000000000000000000003cb00
      (by decide) ⟨111, rfl⟩ (by decide +kernel)
  have blk48 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],191,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk47 (.nil))
      400 602 0x5950202c8f89d8abdb48128d0dcb4ff9d1be5cc90d3019fefad10b533030108030593021094f1bddec8f88506de948591ffb106cfc09082812bbbafe7599fc102d70603058d021da2a9e9c4e1cef74b92bb898b81dd4f919edaf8f703e3ebe7bb01ecc38158cb05f71503010a0305870225baebddc0a1a0dd01bdf9e8e88eebbd01c79ac18183c70292f9daf7ab45f4a5c10bc3b511b95717010a030583022bafebdabc85cd8510c587edebe4bf0fe6b7a98bb708e7fb83e10b93bfed18c7a311b95711010a030581020b000004ff020ef2afd6ced89edd26e58ceab6eb8d07ef97bfca9b04ddadf8fb02bde7a301b3b701a103080304f7022bd9d5beb4e2a3eb06d9e9a6ea8ded0187a8d09d9354aad79d3385ad26b1350b080304eb0205000004d7020bbfc89fcbddff8508a3e0b5d6e18710e2dc998de706e6dbfbfb499c977393330b03010a0304d1021b8a86aa80bc84d703e6dec3b4a8af02f48bb395a301acedd9af7ee5c707bd2101080304cb0205000004c50207c8b1e188bfb7ab0ea581c1e0f2b716a98bea8f9711e7dd96db16ebfee71f9ecb24bd5703010a0304c10217dde6f697cf96910ffd879fd0bdb7118780b79edd01e6fdbaab38daeb46a17717080304bb021d8c82eb819197c5149ef1f2a1ca9f4c88cbb9b111988ed90deb4d0701080304b90207000003f30215c6a5c9f2c0b1ff4491f4ddf6ffc930bfd1abd9db3091dba4e905d3f8df07ebf30deb7711010a0303eb0221848bbdd9d6f09102a9dec28e97d1a106abb1cda3e9c313a7d1b4e141a8d722cf7707080303e7020500000000000000000000000000000000000004d700
      (by decide) ⟨95, rfl⟩ (by decide +kernel)
  have blk49 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],179,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk48 (.nil))
      400 429 0x6db0201f3e2dfedf2d2cd0b9e949da99508c48582d10cfdd6eb02ebc101e7060306d90208a5acdee3b6fe9f168c9faebafdf505eff8c394dd02d6bf8ef10192bfd358cb04c71d07030a0306d5021f9eb9b882a095cb17c8a4ebaac4a71883bc92cbff03e9ae86c70384a0db06d6e904e11d080306c7022fd9e2affc80bfcb0fbfc1e5a6da9f01fba985cb8130f6ddc70fc39714a5571503010a0306bd022fcb84f0b2aec0fd03bc99bd8ffa86cf05eca2a6c696a701d2c3bbc1ff16a1a4a72096d73cef0b07010a0306bb02388093cdeaede8a301d2d3ecf1a588f101f58ade9ea0f346c584eac351fce6912af3d539a902a11d030a030c000006b10206ef94a7beafcfdf33be8a8bb4cbd914eff693988d25c7cffb1484bb01cb1701080306ab020ad4f698d491aeb10cdc94b9d2b887049aecd1afab22ebe8f93ec7eb01a1f302e50b080306a9021f9dbef29dc7efed3db2a5fa9cc1e30195bad7e3f1019bcda6d929f287069d33010803069d022de598e7d2d29ef303a9f397f5cf878f068ca1ad9eaffd06c7a2e6b8ab06ecb69da9029ae6cb0188d501e711030a0306930209000000000000000003aa00
      (by decide) ⟨89, rfl⟩ (by decide +kernel)
  have blk50 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨167,1,false⟩],169,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 528 0xa9b0202f0ce9ad6e4fcfb50a5bbfdccf13adfcdf2970adbd6a3038ca121070308030a970204edefa5f4cbe4a504eab5c8e595e704abc1e79fe560d1a29761dfbb25eb070108030a950208e0dabdf3b9da9114ffcfbca4bffd029291fcddc501e5d9c4b10f8da13cef170b07010a030a91020ee888878aeea6bb1291a0d0e280b91fe5bea7cf10e491cb0688cf059b110108030a8b0210e6d8e5a68999d514ef85c794fd9510defcd0c6a70ac8b3e5a903918c9101bfe501fd2108030a890216d698af8bc9fff529caf7db9d968732c3b8dfece910aa8a9ccb1688af9b109bff0cd17707010a030a83021af5bda2a2d49e9b0dc5d2f2c7a2af119d98d1c9e501f8b9d4b53bd1d50cd11701080309ff021cc9daefb6d9afd73af8a2dae6a5af0ef0e4dcc107f5eca504bb9d06c11507080309fd022dc2a6b1fb96e7c901cef8b8b3e1ceb16c958ebab0c914c1e3f28d0aa5f1814ac102a117080309eb0238c08bbfd5a1c4f1598bd798d0dca12faabbddd39512caaef8e706e9c583028cd7049b1703010a0309e10242b48086eaa8b9e702ecfcdbfbafb38f01c2ffc8c3a8b701bb888cd9c70399a4fad5079ccd0c811707010a0309d5024b99bfebd2e29dc90dbcd9d79daecf02818aeafbf944d4eff749b5d50c812103080309cf024b89ee8eb4aff9fb0295a0fff6e3f4b309adb4ab8396b10190e39fbdb523f89edd15f8d942d51d07030a0309cd021b0000048d00
      (by decide) ⟨84, rfl⟩ (by decide +kernel)
  have blk51 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨163,1,false⟩],165,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 744 0xccf025b919de5c3dff101bbfee8b4d1912794ed9fd304fe8fc70cdff70c81070308030ccd0203f1999dabd093e30295d4a3efe2c101a684b885d11882caf91bb3db04e1150708030cc90205badbc6c8b7bdc704819898bf97e904e1b0dcb0e101dc9f87dd36af931afb01930b08030cc70209fa9887eab9c1b126d5f5b3d0e58507c18cbdd98301ca80c2e317f1c331a301930108030cc1020d96a984ab8efdcb21a6e3aa82e7e708a3afa1dba908f3bed5df0192d19901aded03ed1108030cbd0217f3d599cff6f09953ceeddafefbc90dafdf9ca0bb02fdc4fafb31d09134ab01a30b07010a030caf021b9e99e7ecd7f8e13edda8ba9fd5f9019cf1a794b9970cbcbfebc301e19ee101aded210b03010a030cab0221f2c7e3c6a1839318e9b6b7e5aca327fac2b6eca121ad9effe726f9e5f722aad17a8f5715010a030ca30225a1a1e88f8984d90199e495d58b893de7daeda50ce5d4b108e70b06030c9f022aa0f6d6f3e4f6f101acb88accd2b5a102d284d4d9aa8d4bcfb1ef993d99d09d0d82f726b101fd08030c97023089c8e6e8e9d5a728cbb8a5d8a18301918be6ca8b0df6df8b02a8c9059b351d08030c9102339da6baa8d08dfd2bbac68ea5badb16f5a3de8e970ec2e79ba30f8a83890289e102a10108030c8d0236b9c59cf6b7c3d101f0aa8e9ec8c4c5019c8baec7c2cb4bb7a6a4af38918ac914a5150708030c8702408fbd91dda0d99b01dfbe9f90ee89c737d3d6e4c78179cfa6acc52bcdc6e1088adf170b07010a030bfb0245e0979be8a29ea902b6e9cdbef8dee505eed5fee2f0f109dfefae95b507aeb8a29304d29fd903c6cf02f308030bf3024f968be49decc48102c7fca1f4a6f5cf039995b6ba8c87078af08dc501ecc38111b957210b010a030be70259b0a89da1b9f8b101f3c1d5c5919a9b01df8efdd8cce71cf993c3f504e2f4f92a831d1108030bdb025cc1aef589b8e4a903bba19f89f7eded0b89b2bec3b59303d5d8c498933dfaf8971fa0e315d301bb07030a030bd50225000005e500
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
  have blk52 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨157,1,false⟩],159,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1539 0x149d0203fafbdfb9ff80fb03cca898a19e9b01fcc4a1c7d501abd4abf905eafd04e1150708031493020eb8a2fed6a1938706d8ecd7c899dd09ca89de9fd35c9dddcb15f8d947cb1507080313fd02119ca18bdba3c3f711afbd83bdfdb30aeeb1d690eb53dafafd25d0db50f15711080313f702129391fdd0d588e514d3e4e6e9bdab12a0c0f085cf0ad1fd9e8b0a97f3e109b3dd0a9d210b010a0313f50214eec39df59983d527eee7a7f8e0b51bc9b2a88c8940d0c090ab059082a71dbd4d07080313ef0216cebae6f18f95993cb5e189e2e9c716ef8bd0a3ad03fcc6b98102aa9ceb01cb0703080313eb021aeed7dda183c5ad059db2c6d6f4ff04ffd4cddaa10389a7fdb733fbd31cf7210b03010a0313e3021f8d8cb9cd88a091499fecebb2e9b95cc2e9facdd356c0a1f58713fee0c513d4f106e31d080313d90226f7e6f4dabe90c501aada82ad8d9daf4acdcae3ffdd15d99cd518cca7772101080313c7023490e0aba0b2b9c14787d6e6bb8983189b9381d18f04808694e734a8c507851d01080313ad0236c08d8fa7a495a70ca0d885a5a1b50be28f8398db03be8cddc578a7b358cb03ed0b07010a0313a90238c08b80afc3d7cb7aa3c0aefcc0a76181e9a6ffbb0c83a089c1088adf0a9d1103080313a3023ceee6abdcd68be334d9d18d90a7c9429bf5b2befb0daca685b721ed8702bf07030803139b0241c1d4c0e3e9ded301becbe9cdc0f9b7018d8df4b5eec970f0e888b31689f4a708a7b706c1110803138f0244c2fdeea2f1e1b901aadbd7eed3e2f502aac7c990f1991d98f2a9ad09cc999d02eead0fe715080313890244b4ce92e694d3f503ada481fab5f7d502c9d8a7c781d701e9bcd8fed118c9bcaf0cc5c901a10708031385024e92a9a4bca28fab29d5a1f3a2868b07e5b6c193e10486dfefcd01e8c8d301a1f301fd1707010a0312f7024ff7e198a7e0fea101b2d0958dbed99d2afa80f4ff9909fea185f10ad5a4f90188d53301080312f10251f9a9bbeae38fb3029cf485d581a18b0394a88fe39f8f49ac95efab13e2f6e308d98d570b03010a0312eb0258a2c4e9a3b09add01cfd7c2c79f85fb04bee8a094e1b503a1a0ecc2af0182b183fb02c1958b3c8d07080312df025af1a3cfcddfbedf01f2a3f9b8dededd01ec8caab9bc9562909dfdc93fcce9fb1dd3930a9d15080312d9025eb7eef99daed2e921ee839aced3b510e1b6c7868105f2dd85a107bcd309950703080312d5026090d8898fd991d101b4cceeefbff49f039ad2beb7ebbb049aecd1afab07c3bfa11c9b2103080312cf026086ae9ad08b829302b9f3ce859b83a502bdd1ee9b91f50180d6e6faa307ce8b970489c702a10b07010a0312cd0263d383d6d1c3b7b161e788b8d78ae502aee0dbc6a1fb2798a7a2c904999def01db8501cb21080312c90263b2eac9b8b1e1bb03f1bb93b7ecfdb501c8e9b79cb28b01a1f9b1a5f131c5c0f92df0dd1dbd3507030a0312c3026cce99ac97fc8ca701ae98cab1c4e2910186b5cf8988fb15c691df8f059082a702e2bd01cb01080312b50270cacdb686a6e6b321c0a1e6bdf1df6af6cc81b950df8fbf1bb3db24bd4d07080312af0270b28b8af987fcbf02ad89b7b7e1a6db01b291c9a3a5bb019b8eb78cb90c8fe99b58cb03d703080312ab0274d6ffb399d4a09376fec1d5dda7d5019ee2b6e18fcf0198dcb2b8c562a8dde123a5f10c8103080312a5027685f7f683e1fedb43bfc6ce9bdbc5038998d5c5ed6ad1ea9741bd1d060312a302779f95a6c3ca95b70298ea94ced6cacf118bc3d69ed301cdd5c8990293dbef02a8c9059b3507010a03129d020183e898b7d293e9bd10aec59acf85ad04f7d1c58a9b04b7fadcbf019efbd164e702d70b07010a031287020184cdc4bfc6a6c3d12499a1ada9ff87018abaafd2a6c733c1f7ad9f02bad99d01eb9b09c34d0b010a0312850201898bbf8187abf1e301c4ad8acc8afaf728a89182c1df1ea3b3bd9b639acd68e11701080311f9020188ecf7d7a8d3d3f703d592b9cda2a88702c2afee88c8a101bb99e1d88301e9eee2a901a7d0a102f8995715010a0311f502018ecaa0e6a9c3d8e368b5f4ee85eff34cb7cb8a96d56bc2e3efbd0193c8a9c736ca890a9d21080311ef024b00000c8000
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
  have blk53 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],117,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk37 (.cons blk40 (.cons blk45 (.cons blk49 (.cons blk50 (.cons blk51 (.cons blk52 (.nil))))))))
      400 675 0x8850209cbe6ceb7888fc913bcdad7ebe4810ad9e0e2faeb03a989de9702eacfcf0bc7060307fd020c8988ace7ddb38527e4a6c6cdc4db01958dfba0af8d05e3a98cfb048f9cef02a2c7049b15080307fb0214a3a0deb792cc9706d1ccc2a2b5f10ad88094a0fb06f6d38edb0197d8d101db8501cb0b07010a0307f50219bbade7a1be9ff913ef9bbfe3eccb07c7f18bfbf10189c09cfd3bd1d5018e8301cb15080307f10228b1e3a2b1b380a10189b6e3dfebebb103fefdbbbf80d7028cd496f4857bfe849117e5c31afb571d010a0307e5023095f0fda4e2db83019ed4c8dddeb69102cff1c9eff79f7c948bcdc91ce4cbd719ad8d06c115080307df023b90c5a590c0ae9b6fececafc4b5d301b2c394aff2b762d7c5988927a8e1f102bef1059b3307010a0307d7020f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b910244bdfdc2dddf31fde1bdf90789f6ff0897e10c814506030b8f023781a2abaec5a11bdce3dbf0d50ed69086850bd3c7d901e5993506030b81025bccf2e088f88302d5f29ca2c1b502bdb6b489bb67f580ad42c6dd01d6e107bd3308030af70201a3cff39c9e9ebf79f2959efdd703d8e5befff70ba188a2a915d4e4c9098beb1ed72107010a030ae50201bfc2f2f2e49b9704a4e5f1f18d810680f481fc877afcd2b502aa9ceb059dc502bf1708030add0201d9afb7a5e1a29501f597809c84890195faf090910396dbb1d904c7e4cf0ba4ad0deb019f08030ad70201f29993c681e6b14496a0baa7a34aa8f5e99112dbc4cd26cbb744bb01930b08030ad10202f4b7cfcbd7f6e7038b95bfa9d0a303d799bff6d54080a8977e8df309c31101080310000000000000000000000000000005a000
      (by decide) ⟨58, rfl⟩ (by decide +kernel)
  have blk54 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],137,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 437 0x699020596bd99eee1c48d019c90e8e1feb176a2d5b29903eac88301eb9b0a9d5701080306930203000005dd02058ed0e8e58bdcb901feeedafafb9322c78897a304c0c08b0ba4ad1dbd570b080305d702030000049f0250cdd8fcbdd0bf01feeedafafb9301bf988cf78f768fc3e505d09f03ed210b0803049d0203000004850201000003cb0224b8f5bf9ec6dd1ce7fcc6c5b918acb4c88b02edc4d30195d7571103080303c902030000039f02010000038702019ba48cd1c5a9b96ff4988282c112fc96c7d907bcddf15a83571507080303850203000002e90203f7a0c2d785adc50689aab9f1ece5049d82c3e091028fd0fa93489fcd01bcdd04870b080302000002d10201000002cb0201000002af0201000002a90201000002a102010000029d0201e8a3a7f7b8dbd931e6c6ded2f506dab4a99903aa8dfd02e3fb02bf2107080302000002870201000001f70201000001f30252a8bb9e84f9f301ffd4b3a1f3c11bd58ed107e2f305d30b030108030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b200
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
  have blk55 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk53 (.cons blk54 (.nil)))
      400 436 0xba70203ddccb2fcdebf8502cdd6fe8782d101d5c69ec9c727b8979b05f1890b9f1d0108030b9f0206e0bbc7f5e7dadd07e5aa87b8a68302d196feabeb12e4a3f921bee521cd572103010a030b990208eba6b6fad9f0e902abdfcbcac9ff0199a08ff2c34080a89706bcc501cb170108030b950209e0cf9ebdbaf8b70fcfa7b1e09c930cd7d98cbbab099ad5d0a5038994df0fd1150708030b930209000008b5020493e6a3add385a712f5c4d9aeae8704f097e8d7e305e9ac91ed02cde0890193e9330b03010a0308ad0208aaec8a81a5acdd1bc5af87ce98a927db84fdf7851492e2e10cdff709c3210b03010a03040000000000000000000000000000000000000000000014ebaaf716c4f2cb02049299c7f189dca80496aff7e8f2c60704008901cbdda5b10196fc83bd0216fbf78b8ef78017938a95a492070400890000000003b100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
  have blk56 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],503,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 446 0x4c50204c79aa9d1c98de31cfdb6e3b18af101e38ae2b2d731baa99d1ddfeb01e71507080304c1020cf899ce80d3a0eb0385d39e9bd7c92eca87efa70f84caad0bb1f51dbd3503080304bb020fd583ef8ac4af83039d8595f6c1d15ee6bde6fb7399c6e5109bff450b03080304b90207000004bd0202ab818db4979cad08ccc697939ad371f290fee365f0e8e947d89304c7060304bb02059991c3a8c0f9a539dadcc8ead502e2f2a5bd3782bf0cd1330701080304b9020db8f99995e7dbb912c1f5ab9fca9b069dccf6f1af04a599caa902d5e7a103919f15df02bf0b010a0304b30215caadd582a9dadb32cfc9f9ead7ff39e1ba92fdf33fc4ffb2d707ffc4bf089c91078531080308000004af0201eb8dd5d7a2b98b3d85aef4d2d70cf2c5d7db029beb9904ec8d03871701080304ad021084addaaeb9cd973e8691a9f085b5519aa892e2dd07e7cd9eaf15d5e715df7907080304a30205000004ad020d8884fe8ac0cf891bf9c5c1dba4af2bc2b68199d5099e8b8e8d0aa9d497018afb4d01080304a30215c4e6e5adfcc2cd4fb1dcbbf89ec561d98eb8bfc760f8b687d156efa1ab38c49905f721080304000000000000000000000000000003bb00
      (by decide) ⟨251, rfl⟩ (by decide +kernel)
  have blk57 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],479,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk56 (.nil))
      400 562 0x4e90203dcb6bdafdfbc990ca6f5aafda1eb1cb6a8b9fdc31cccb88eb909f8ddc50980ab21cd01cb15010a0304e5020b87a4e1c595e1b10d9b98f0cfa3f50985c2d2dd09c8be8505c1d108851507080304df0212a6b6f0aed5e689199ffa9c90ddab2eebc1aaf4af2b96c5d4c70db891a50bacf909c33515010a0304d90214c3899cfa86c08335d0a19bf6bef943abf0eeeee340f4c092ad2dd6a1bf24d78702e50b07010a0304d70209000004dd0202fda4c6c091c6d505ae9eae82e8bf06f3e7d6e19d048ec9ced303a8bddd02f1cf0cd12103010a0304d90205c580d1ee9484dd02e7bac8ef98a101ece1b5be8575e8cfcf2589dd3dd17901080304d7020d81a6abcb8fb0f115edba85a2dba306e885e8e2f504acd1aeb50ed3db08d90301080304d102148eb8d8ecbf9b8757ecccd7eba7e525faa191a7910a8fecc48d028589df01c7ff7911080304cb0209000004d70205cfc7f4dc999de16eaeb5e3ddb303a8948e9501b0e304d101060304d1020dabf09ae19190b505e6faa4c993fd0595abf1ea810180bbedb7018484e50289e1049b1707010a0304cb0205000004cb020bf5a8ace8cba9f905f0dc848ea4f101989ea8fcb777ddfbaf52a9bd59d504e10b080304c10213eb9d8de3eccdd51585d5d6b9e8c1088ac1ec9ecd138897f7dd018fefd103e5d90deb01a103010a0304bb0216c9e6efaacbaff70dc3ff8cac8ef505d5fb98adbd06f8b3a48506a889a101b0e307851d07030a030600000000000000000000000000000000000004af00
      (by decide) ⟨239, rfl⟩ (by decide +kernel)
  have blk58 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],457,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk57 (.nil))
      400 553 0x59102048bddc8f5b0869304a4b882c3c0cd03d9aabe8f9d018c8bd9c13af99b01b0e302f30b07010a03058d020acb85e0eb97caa70dfd9bfbe9bcf903a4c0bdd3c119c3f9f91285ff2483170b07010a030587020ee8a9fadba0ca9f21b1dcb39883f123e3c1c0c90682a4930deb070603058302119bd8c5a0c3fafb06a49dc3fae2a309fee181edf90685eabddf07fea19106d6e91ff15711010a0305810209000005890201ecb7c8f0b3ff8d04ca8489ecab8113c0ce94e314b39adf06d6e901a10301080305870206a3fdeef3b4a7e309c1e1e2a48ed910c79e969eff15bbf0e7d504829d9508a9af1ff14d03010a0305830208bcadf6f2e7f2870f95b9a593f68534a291b9d5a501bcb680c11fdafb04b11103080305810212dcdaec8b94cdbb0183e487ffb483d702fce6b5ffc8e938f0a2ca9f2fe6a1c35cbc9702b9ab1707010a0304f70209000005850201fddfc9d3ccfca301eaecf5a0fe9f1080debbfd088cc281089c9101a10603058302049fadc0c9d19b9501c2afcfb4ee9f19c791cbb50f82d3e91e91e91ff1790108030581020f88e78ca5edf0853e82d4908aa8b541b7dad8cde941cabdaffb28dad69705c1d108851707010a0304f70207000004ff02078dbec7c9baf7fd01cc8ac9d9a4a314a69d88950fb9ffe907bd1d0703080304f7021490949ab2f59dc567c6ece5e6bca702f2d0bbf0f7dd08e8cdef86c313e18daffd3dfd8358cb7907030a0304eb02050000000000000000000000000000000004a600
      (by decide) ⟨228, rfl⟩ (by decide +kernel)
  have blk59 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],439,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk58 (.nil))
      400 415 0x5bb0206e4a5e2e6ae8e8766d29fe4b5c306f0cdff87069fc9a704e4b304e13501080305b3020ec389ece8b3b09317dfaac6b0f7b10ec5e8e8f48d03b6d6e3db018198ad01a88701fd35080305ab0214acf1a8b38aaa9525e0a08fcaad9155a59ed0d0e901ace2f6abf101c7e991af7ae69d0fef0b07010a0305a50207000005b10205858eafbedbc19502a088f89795fd04d4e8d18ae704a0ada6850298dbf702d8f5019f01080305ab020af1d889e5a1e3df1fd8d3e6aac1ad2892ca8ca4c109ece38bc101f1afd31bb5350b080305a5020f96f2a7c9e7dfb701d4f283adced325fbcca1a312aab0d90c9aa11cc95717080305a10207000005a3020186f4b8d5fdc2f10191bd9cd392f103de898ec30287b6ad038ca101bb0b01080305a1020dafb5db89989bc322f6d2eba588b305a1a799ba9702c987f7db1ddfeb12e14d0108030595020fdeb2bbd9d2a5d930fe8d9b8b8f11a2f982ed08e49ffd0ba4ad791501080305930215f9bf87debd84f90ab8e98eb9a8ed01c5f9e381df34fdc0e10b94f703ed21070803058d02090000000000000000000000000000039c00
      (by decide) ⟨219, rfl⟩ (by decide +kernel)
  have blk60 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk59 (.nil))
      400 421 0x5ed0204f5e8d584bd97f30fb69ff1fff0f309e6c08afd9977a6fff1018484e501a1f303e303080305e70208b8ae84a4c288d5128f87c08bbecb019bb88a92ef2dadd7bf28d1ef34ab03a51503010a0305e3020dd689b9b9e0aec91c89de81ce9ae10bbfedba95b10189e4918378a7b334ab1d01080305dd0212d8e1869cd7db9f418981be8599f314ffd3cfd08301eea4d2a30bacf917835703080305d70209000005d10206c3ebedf4d3e71ab3f484bcd116c8c1e8fb03de9c8d04f6c312e11501080305cf0209b490d7ee92cdbf0a8f99bd94cbf90891cdcfbbdf37c3debf09e19d15df210b080305c50210ffe98b8baca5ef04c3868b83c19903c89ee9d7c301968a99af5881a558cb02bf2103010a0305bd0207000005cb02049ae48bc6c3bb9312ca899cf58aef2eb78d9f99f918f3d284931185f58901ef9501fd1503010a0305c5020be290eb82bfedaf1dc48c91cf879508b7b0a981d579b5caa555cecd738102e501080305bd0214eab7cbbbcdfabf5b918de2bb87e155a9c892adb309f394afc94ad8d1548701e70b07010a0305b3020700000000000000000000000003a200
      (by decide) ⟨210, rfl⟩ (by decide +kernel)
  have blk61 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk60 (.nil))
      400 493 0x6b7022ea59ae1f2bcaf2cdb9bb6dda7329ecda4c709f5e9fd049ffd351501080306b50207f8adaabd97cecd0de690bebe81d90dbfa68cf6ed0889b6989303fb99a303fdc30cd101080306ab0209c9e0c6f3abee93019be584abe7bf019af7db93ed5aefdfed2faea50196a73101080306a90212e49fe387f7d0e70388ff99e1cccd04ccb5f4fb01a691eb2ea901a10b030803069d0209000006970202a9e9c9e3cda68575d1d297ef9118dce9c6b102fba6a703919f0bc7070308030693020ddaa7b4abfde2bd058392e7fac3a90af2908f8f9906ef8781ab02d4cbeb42d52107080306850210f6fbc3cdc4ccfb09d6e2d49ba4fd0e89a8fae68d01dcaf81870184d0d913ed1701080306810217a6bcb1e3b9fced1cb392b2aa96a546a6f2c79bb528bee2b2f305d6839749bf7911080305f90209000005f50203c9c2df99d8d0c7609a8c97edf548a2d89de93a88f7813aa1c901c1cf04b103080305ef020aaef182ff91bec51988deb7b2aaa75ad8bb8dbdd501ab87ee878712e0b6d507a6c7158f0b03010a0305e7020df9c3eccdf4e1ef0e99c69f89f9d111c0dcbbd0b30386d8f6f960c4852aaf019f0b080305e30212e185e1c8b5fed345b3b4bbfdf3c91b9daec3ebef1da4fb98c91fd4adbd2096d703a32107030a0305dd020900000000000000000000000003ea00
      (by decide) ⟨200, rfl⟩ (by decide +kernel)
  have blk62 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],389,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk61 (.nil))
      400 416 0x6ed0209cff2eba1e289f102d7bacdb99d8b17b6e7db8d018bdea134ab01fd0b01080306df020bfbadbeebf6e0af3ce2fb81f8fd8308b3a386adc343edf2a71282d31bb53101080306db020de49ee1bcf0c3bb06ddafa7a0e4b903f3d5d5ffd701b1eb969716ebab34ab5703080306d9021089aeafe6a2b7e746cb80affbfed554e5d3b2ea9120a699d1b909e2bcb503afb704e13303010a0306d50209000006c70206fcd2f788b3ab9d26c09df2b6b8fb0eb7fdcfd181088bb496b905d389dd39a903870b080306bd0208d9edfce3eaa1b90887b1dcc2bb810cb18f94e3c17ce8c3bd01e1e1a103919f0deb019f03010a0306bb020bd9acf49592e5930692ecf4d9dec90296bbc0bbaf11eaae9b1396fd24bd02d707080306b7020d9a90cff893fd8f0485999be0fbd10c94e8baf9fd059cbab8bd038c8eaf02a2c702bf0b080306b50214bbe68e89feb6e11c97a3adefd9c3058ab4d7ceef0185e0e4a757d4f906ab0701080306ab0215fdffc3e7ffa4b718e283f5f1d6b701808b83eac54ddbd3897bb2bb24bd02bf0b03010a0306a9020d00000000000000000000039d00
      (by decide) ⟨194, rfl⟩ (by decide +kernel)
  have blk63 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],373,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk62 (.nil))
      400 617 0x7cb02028e9581fefc95896fbee5ebe88b02c8aae6fcdf59dfa0d31681f31ed7330b080307c7020a98b58fe8d6bfc732e9919ed6bea91eb484c0a8830ef7d585e906aedebf0abfa516ab02bf07010a0307b9020e8ab18588d1a29511daf0bbc1e9d11181bbc1939501bcc7dcf91bf5b913ed0b01080307b30211d98b80f5dae1dd13d1d6db9a98e720a5fbb9a3990f97e79ddd0addbeb101abfb01fd3303010a0307ad0213d4faef80b7eec14dc4ddf2fbdfa9289cf5a3f8c705f8e5b1eb04af9a8f05cdbf0a9d0b080307a90218908b8cf1c78bf97c90e9eb93d4a302a181e8e7dbfd3d89a6aefb0582f8ab0188d501e707080307a1020d000007a502028293facfa7e9a90190a8c58488a90189bac1c9c358cac9c11bfa8d15e301fd1703010a0307a10208b2ff94acf3beb503d58a92b9e0df01b59af0c5ef01c1f49e972edfdf0deb01cb0308030797020dc5eeeb98e5fbd926f399e3cac716dae39c89069adbcf03c8cb01e717010803078f021082f8a8a6c0cab10afbed86aef28301ef91b8ab9550e7d29558cb01a10603078b02090000078d02019cf7a79ca3ab9747bfa9e6ca8f13abed99bd10b5bda30492a9078b07010803078b020eafdcc8d5eb9e891098a8a3b38aa70796d9bb9da302fdb59de53f97f1158f1101080306f7021186bac19da8c5a90d8389f180f2e317bcfc8ed2df05efa0cdd714d28d21cd1501080306f30212bbe9cfcfbeced301d4f6d887f0df038690daed8503928a88ed0490f89d7a8f02bf17080306f10214f8e1ece3d6fea7189aa3e6fbbd9f1ea3ecd7c6851eb6aefbc109faf0f708eda50ab333080306ed020b000000000000000000000000000004e600
      (by decide) ⟨186, rfl⟩ (by decide +kernel)
  have blk64 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],359,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk63 (.nil))
      400 672 0x8b90205c68892d8afcfb712bf8dc2b5c9812fc1a0bbb49f14a0a282f50fad83c10dac870ab317080308ad0208c9afbfe5d59dd52198ece5d0e1f133d3adc3b0cb2cb88995a51cae89e31e91e90bc711080308a70209e78ca4e28e988509f0c1f38a8ddd01abf89fc8f501cbc6e58f60ed03874d07080308a5020eacceb3bf999a8d61f08ee488fbe348cbe8b7c7f90bff9bb6e107c7b09305dda71089450803089b020fd7d9cfb4ef97e53cc087c5fe8cdf6ece91bbdae95bbfc5d4ed0191a8eeb16aabc7018f857915010a0308990214fe999cd6fd93fd34b992e681abbb3fd3ecd4b7f104aa90fafd03de8bbd03f58d059b3507030a03088f0217efbdefb193facf55bdc8e48de0891bfdac91e09108f89fd9af34c2c904e10301080308890218cfc0b1c0bfa5b57bbcd19da5ae991c9bcd92eabd07d3fbf98106cde2910788d504e13511010a0308870211000007f70227acb3c9caf2f3079cac929adb02a6efeba34bddfb059b17060307f50202c7ffe0f8c7fcc703a4fda7b9b69304a3b4dae0bb06b8b6b4c302b9e0d902a8c903ed1707010a0307f10209b5d5dbe1fd86dd01b3b5b498d0a718c6dee8e109f5e9fd0693b901fd170b03010a0307e5020cd5b18afca39dd117bfe4aaceb69d08ca9e86b6e3018d83b3a74495b901e0c3570b03010a0307df021181d4c3a6f4e7bd32dcedbfbfa8cb32bdfbbc95ab37cae9c1c70acdc8a505dda7178502d707010a0307d702149698c6ecf9b5cb54829e8ae28fa738d7bbeb8fdd7ae7d1cb8507e2cc8903afb73101080307d10217988ccbf68cd7810187a3b3bcaea4b10194c2caa6f7f90690ddabb5018fefd101fd3301080307cb021aa5bce881faabc71eefa1ff81bd890dbefa9dccff33fdf8a09b0187e5dc8b0dd28f059b2107030a0307c7021100000000000000000000059d00
      (by decide) ⟨179, rfl⟩ (by decide +kernel)
  have blk65 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩],349,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk64 (.nil))
      400 683 0x99f021eadd4c7d5e2a52dfad6ffd1d70499f694b90194a3851ff1019f0603099d0204dfa78ac3f8a8ed12def1d1c8f19f0b8585f7ac87078deec58b0ca596a101ef95059b1d07030a0309930208ccf0ded2aab9db01caefddd4d3fb17c4a387a10ae6eb9303cfb101cb0603098b020d95cc93c0b5f1e70c9a85d8d49baf0b80f9aa93f76882f0ed43acbd1bb5570b03010a030981020dfee69ea4e8938319fa87edfde6a71bc7b68ba59304e0c1b58d03f2b5c1059dc502dd01080308ff021888aea1ac8583f92eb0ffa0d1a0a11291c083f3b901c9b8dea301a38db907bd3501080308e9021ae8dccda1c08cc932f9b4c7a39e813ba39ff1a4a314d4d9c19b11878d9b0f98c1419d35080308e3021dd6a287f8b1bccb2ab582c0bdd5d359afbfc8b89b0185fbf7ce9d1198c3a10bf9cd0deb1703010a0308dd0211000008f30204aadcdf9c8dc19d04e6ebe6e9c6f75b98d6c99906a889a108eda503874d03080308e902079ddacb818283fd08f5ba8ca7cbdb09cbe491c5bd08cbb0838569dce70bc7170b03010a0308e3020a93a0eefbecbddb0ac488fe88e9b70a93afe1a79901aeeaf6ef69dce713ed2103080308dd020e828981b183cded0ff98fce90c8fb09b8968cf99707e895dfa367b8ff29c14d0b07010a0308d5021185ceeef487fc9f03d19baefc80b979efcadc8707a2d99d03d2d302f32103080308cf0213c380fc8aedf3953d89f0f68f95852ba7a683959d22f7afcbcd179bb08b21cd01fd31080308c90215daca8dc0a9cac91ff9b1beed85fd0199ce9398e57a9082c54b97c307bd3101080308c50216d197c5c1c4988926a1859c9be5a3139285b6b1e50de8c0dbd305c892f702d1bd03870b03010a0308c30218d9bcbcdbf8c78f1895d1b5f892c707fe89d2e9d347c59599529b9148e503ed21080308bf02130000000000000000000005a800
      (by decide) ⟨174, rfl⟩ (by decide +kernel)
  have blk66 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨337,1,false⟩],339,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 547 0xac1020690eb99a0bf8af91cc2edb486dbf90aead6aff0a90989b4abab0bed97d10980ab059b5711010a030aaf0208dca8e0abb7f7d9509998c5b5e305d790c703ecab06cf210b0108030aa90209b5cf92dfd98c930cbba2a1dbf4e903ecc6e3b9b502ad9895eb028e908101ceab08852107010a030aa7020e90e9f18384efdb10879ed9ace4cb1c9ee79a97cf72e3d39cfd62db949736af930c812108030a9b020fdcaf9890ecf4af0ef3ceccb6dbcf1685e8eae5af0a8c8ea0fd13d6d6c30d8a932aaf01fd170b07010c030a97020fd9a3e8ebfea9dd7698d8fee9a88d019188aad9e48356bff293cf3e9da4b317ddfd1cfb3307010a030a9502129a9db8dbc395eb5acab998c59f72b6aebcf924a7a78307abf50995170b07010a030a910214b398d7b5d6afe7179a899c90a0f706938ce3d6dd019a97daf10ee3c91ed7351d08030a8b021585aec2d7e5bcb728e7c9d488a5f301b7ed909ae5c125d0a2d89119f3f18339c4f734ab4503010a030a890217d4fe96a3a0f1a70a86fbf1bbc6c7098bc6ce869f54dbdb870af7f90ab30b0308030a830218a08685d185ee9b0186e887ade4a98102c7c2fc839ea903a282be9fbf018d83b3a701afc1e502d8f5038757030a0309ff0219a5b499c2fafcc767fae5d4aec2ed019ea592888193798cb0b8a503e6e6e34cad3501080309fd0220a5f6988d9ddbe17785ee98c2d9b91287919aa59b0d9ae3a4e7048ec5af04f6c321cd01e715070a0309eb021b000004a000
      (by decide) ⟨169, rfl⟩ (by decide +kernel)
  have blk67 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨331,1,false⟩],333,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 488 0xba90212ed98f9e38ca30183bdb6b3e50185e0e4a7018fefd150f179070108030ba7020381f1d1d5accb8b01e69bb9b2a29f7fc8a49e891595b7eb03a0ab05f7330b03010a030b9f0205949b85b689f1af048cf1dcc7cecf70f0e888b32aeacccb44a7871089770b08030b990206be8ef7b995a7f112c09c9098fdf10efacef5f98701edbe90910ec4a71bb5350b08030b950207abafbef7e1df9301c8cfd8a190c75598f2e5a508b7df9707f38d08d91d0108030b930208cbf2f4ca969b9b198fbbbbfee4e92bcba399aaa1109382dd870c88edb503f58d0885210b030a030b8f020dafb3fbe1b7ccc13b998a8bb6e2a31bcda0a9bb8503a8e4a8b70397eaff07ceb90dd51108030b810210ca94febee4f8d56be7b6cd82e0a901f0c3f58bf7a701808b83eac546eedca90abfa524bd038745110a030af70217dbacb195d2b8831a9c8edca2e9af15a78be394cd059cd5f1af28db8f24bd790308030ae5021adae7edf0afcc9d0bdebaf3caded10291edf386f575ed90a1018dbf9f2aaf330108030add021ce1debfc09881b319b6dabdc6e7cb03988fc0dca504f49ae4c509f5e9fd04f6c304c7170b010a030ad7021cffd7edbb90b2ab028cddcbf1b3b6f303af9bbcc5c7e703d8c8afcdf70597fbe9db04ca98a502eead02eb07030a030ad10219000003e500
      (by decide) ⟨166, rfl⟩ (by decide +kernel)
  have blk68 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨317,1,false⟩],319,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 764 0xe81020186dde8f2d8abc71ccbc69ad8df1283bfe8bd03db9fe709d5b50bc7030108030dfd0201caf6ddf2c4c7d903a9f1ffa1908901808b83eac53ee59fc30f8da109c3570108030dfb0202d892d3a2e8d0bd04d9eebded8e8103a29bd2c7df36b294bf0f98c13cef351d08030df70204b1f4fcdeedcdad6e9ec4fcb8b101e69cc2f2b364a488fd6aabc701848b03870b08030df10209afbcb3fceea9ed0584c8a884d88903def3d2b6d963f8ddaf73b89701ceab571708030ddf020af1bbdba4c5e89518c6a9f8feddb937f3d7efbeab7ac399c70dfbad24bd03871108030dd9020cac9ef4f69c9fb3348fce989597f554a6fbb2b12c98c0e7018fefd102c49f059b0b08030dd3020e9ac6ac9a9decdf1bd5ea819bc5870892fee890f90cb398c3d707ef8db772b1450708030dcd0210c8ebcd96d0d4e30ad4fbcf8b8fa714dd9680c950a4932aaf02bd070108030dc5021382f9fcabd1b6ef34c0eea1e2f5d7498ea1badff916b6e48ffb07c6e2b306d6e91ab51703010a030dbb0213d3fbd4a4c5aaef2b9a8d80eafde915b1c0f6bfe506c1a5fdab0199ccef48e5450108030db90216dafbaa87fbe7c54ff4d1b6d0898925d2adbda8f507a082d0f301fb9cd904b69704e1170b010a030dad021a8bafccdaaab89904a782a4feb9c702b788c095836fecd0b5149ba90a9d170108030da3021a9cbe84f5c393d139e6d984c4fbd15b96cbf3ea951ca3d7a4e909d9819903e5d903873503010a030da1021b9d9ff8dcab88c74790a9d2eecbf7019cd2d8eefe8701aecbd6c9d1019696fdcf44f68f018e8301fd15010a030d9d02228791eb80e5ae8135dbda88a0b88935c7e4b2a0e50fc6a0818101abf2f501b0e3791503010a030d85022281f59ad493f8e70182a690ab91cab92eeceff4b4ef0ebab7c3cd06ea84e50ff1f1059b5711010a030d830223d88af8fa9dfe9139add4cb9cfff101dbdaffc9eeef0490f285d4e970c6b49306d6e903871108030cff0224c98b91bd9bfab9019ffee6e9c8f5a703def3d2b6d97ef585937ceeb358cb350308030cf90227000005f900
      (by decide) ⟨159, rfl⟩ (by decide +kernel)
  have blk69 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨313,1,false⟩],315,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 843 0xf8d0221e8c0ae84fef558c5b0f3efbd63c5dcde9f198df7f704ccb10ab3210108030f8b0204eb8aa7e9f6f1e903b6eee6fe81bb259feee8ad179bb08b099d8b57150708030ef90206b18ab788c99bf901b6eac5eb8c890b9e95d6bf09c7c0fd01bff3049b110108030ef30207ee94c1fc93ff8308a8af8bcdb1db04a9dae28bdb0381c4928715f8d915df570b07010a030eed020ae4d890cba6bbe719dd8986fbf9950be2a2d0cf9b03c8f9828102c686cd01848b790108030ee1020d8e98fabdf2c5ab36f693cf80f4bf0782b398d9db37d9edbf09b5c51bb5450308030ed7020dce939daf8ad0e738a3ecacc4fedb09d6e8c0889957e0e4d556fa83018e8301bb0108030ed5020ec19ef7bde4d5bb47b0fcecbfdcc14593a0b984e179d3dbf2a14796cab92ab4e3049b1508030ed1020fc2e5afd783bce107d7c0a4cff4df03dfcff980a102bce19cc902a59eb1328d791508030ecf0210bcf8afceb5f5f7109797cdee8ab306a4d4b3ddc306e1c2869501eab7c368e101fd2107030a030ecb0211f7a79ffbc998a919d588c990bff719b781deacd103fbafc5e9288d9108e706030ec502158c95c2d3feeca14e8ccfd5c7ccbf1e818e8aa1bb028aa7e2bd01849e8301abfb01a10b03010a030eb70219b292e5b49ecfd732c0d5e099928d4192979b82834ab0d6c3e70c94b7d507bcd306cf2108030ea7021bd1f0d8e2c9908918b5be83bdade519c1fc9da19f18eac8c91ac7ef4d030108030e9f021ec1b2d482c093c13181e5b09e92d70b80f9aa93f72bae8ed107d09f0b8d110108030e93022190d5fedeacfba327b392dc9296c9018a9cd7b8e195019cffbcefdd7ce8c3bd5d8dc7309b7903010a030e89022485ccd3dbceade53b968b9ba0e4c730ceb1c2e4e901808b83eac537d1b1b70980ab059b2107030a030dfd022480b8bba5eccdd30181d38d908fe9a733b1ecaba9e303e68dc8ed07abe5ed07e2951ab5210b010a030dfb0223f6908abaa98daf028ebd979a82b5bf46b1e0abd3a34b8af0cbd919ccb58d06d6e9059b0b08030df70226dcdfc6c2a0f39d6be7b288a9ba9f4bf0b9b9b2b901a6939cccb92fe6a1c31efba103ed0b08030df1022be3cab9c1d586f330c2bb83f4d1f50186c1c5c68bef2be4c7a7a121dee6fd0fe48d03ed1d07030a032a000006c800
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
  have blk70 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨311,1,false⟩],313,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 966 0xfdd0215cad4968b87eb15fa95d7cd8304bfa1cdb167fb9515df019f06030fdb02028a99f69cbef1cf04f6c1aca5ebdf01e7959fbdc501f2dc87a915909f1dbd791108030fd30202fac4add1da928f119bb9d5a6b7f90b9de7dec4d102b49c9ee53dfd8372b102b70108030fcf0203c6d493bc9d98a103c1a7e69bb7fb01ffbc93cce91df58af11b81811dbd070308030fcd0204bdbfc1b39efbb109add8d0a29bb30386fa80abef71dd9f9b02adc7059b150108030fc90205d7ad9b9fbdbda32aa0c1a9d6a0cd27c7e29afdb717ead59495058198b50382a9070108030fc30207e6d0ec8ee6bc9f14b4ca94b8cde521bde4d6adf315f4d6bff903c19fb503fe9b11813108030fbb0209b59499bcaed2f7019885938ef8af05dcb5878f05c1d10885170b0108030fb5020ed0d9f2d9a2b1b113b3a9b89ed8d507b4c0ade5ad09ceaaf4c701d79e9d48e50b0308030f9f020ee6a89fd6f9c5ed3b9bfdbfab9bd57cdffec9bc8110b2e7a8db13add2ab10bef11add0708030f9d0212c0f088fde2cddf51d7dcfff694ab02dafdd9a28cad01c4eedcb7bf5faafcbf22bdd501c7ff03871d110a030f8d0213cbd7b98fd09ac307f785a9b6addb029ddbcafec149efbfb907bcd30fd1150108030f8b0216cffdcbc9d2ae8f01b29be7decee3bb02c3f4dae896d90383d7c2dd8507abe5ed05c1d105f72107010a030ef90218d9ebcfcecab98764efd7efa8d1c30189cb9fc38bd752f1f282f53e9da4b31ed8e711b94d0b010a030ef3021ad198a9e2d69efd29cb959790d9ad079edcabb0b302e0d0cea102e7948f018e8304c71d07030a030eed021dcf9bdb9a95bfeb21cff2cfe2f0c109c5869ce1dd02a0a0dcb36383d915df770b08030ee1021ffde7efaba48ced2a8ea0e9aed4b55cfadab3e6c90bb2a8dac70e85a9d70ff1f10deb571d010a030ed7021ff9ba8f8ceda5b76ca0cff18388c301a4a7b2f5f5bd43a4acaff113d28ce90289e109c33503010a030ed50220e2f8d6a9e7beb30180dab089d2efa105a9f296eccb35bf8ad11b81811bb5571503010a030ed1022299ac96ad9feb8b08ca8599a4e3bd0ec284f4ae9d06c986c7b90dfbad29c11d0108030ecf022381cfe4bfb281b31ce6bdd7eaa0d92797948fbea311cde1e9850e8293f302d8f501a11508030ecb0223acd8d1c1bd97df01a8d58ac3c7d0a704b4b8cee882995097fa938546bbcba9569b9348e54503010a030ec50227ff8adad2d9abe50f8af98bc9c5d103f9deb1c0a30788aabb0cdff70387070108030eb7022bdcf2fbf5e2909523ffdf9fcd8a950a88ce8c8fbd05aa87ae9138cb99548701a10108030ea70231000007c300
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
  have blk71 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨307,1,false⟩],309,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1227 0x11950203dbb6ece4a996d70bf6aad5edf1a507a9cadbab8306e9dbd8ab05fce983049ffd03873503010a0311830207d9eeedb8938da108f2dc90e491b902c4fda7abf701a39b83e573b89715df330b03010a0310f10209b7adcbe0c2b8870cf680d0f4838d29f683e7dd4c97c59f2fd9e315df210b080310e9020bc6abbfa390f8c517d49786dfbded13e9a4838bb917e99af7c328dad6972286eb0b8d35080310df020bfef0d3e0ab89f917c8f48fdbbfa509faa5e197c30f94b4869f18a0a2df049ffd06cf2107030a0310dd020ced8fd7e7e1b6db19e8ee86888b872af5e5bdcea309abb6aaf308c78bf105fe8109951707010a0310d9020e9dd1ef87b89ac912cadcfada93ed16c4eaf5e7b521c0dab2b365de9101d0d503873507030a0310d3020ec983c9a7cc9cbf1f9381a6beb1ed4cbb8cdeb1eb26a9aeb4b90cda86810d8a9342d501e70b030a0310d10212a588adcdfd8ab706d9d6e4ac90cb74d0c4f7fb019fcafff501eeafed3cef060310c10212ca9499c4cdc9c719fd8597eacb8901d490bf89ed0198aced8901b78bb301ef9508851707010a0310bf021582e5f68de3faf73383fbb4ddcecd48d7aee0d4d105e1e0eb890298dbf701e70b03080310b30216fb8987c6caf8f354e2c5ef8ee3e336d98eb5818f08f89fd9af04f6a5ad54873501080310a90217eb83de83da8db11db0efbeb2efed1dc79aefa9f914bd93898109c7c0fd03c8cb05f70b080310a70218a8e3bbe3d3eee94fcaa2e8d7a2c90184a58382e5ed1989fdbca70f82d3e915fdaf58cb01080310a30218a5e4f498e39ae30188c9cceaaa8ea303b0f594d5f2bd02e097b786e91bde968f01b2eb5711080310a1021bc4c4c4a1a883ef3fb69f818ccab9078db28c89cb44d8efc11efba101fd110308031095021cc490dd94f1a7db67ffdfeb9bf9dd018098e895cae90187ce8ae0f1018a80a9b529f28708853507030a03108f021ec3eecfe09ae8f10182f582a9e8ad9b1de1c1b0d8a70bd4f7eec90ca8d7a70cf5ad10e54d03010a0310850222c7fdd6edbfae9f09cdf3ede4acef05c39e9ea4f905e0828b99048bdedd05a5fb11b97917010a030ff70224cdf8dff18dbe851d98f7b7aff0d72f93afe7eac509ebc496a305f1e1f903d2d308852108030fed0224c9a9c2dabcbc935aa4c38a8990cf22e7a0b980db01a6bbd081599fc13dd1351508030feb0227aebf909ea7fffd0f96b7a8f5aee10b869681bbf301babbcac542adbb60ed01bb1508030fe10227ded8e7f28ed5f1018687d7fbc7debf028f96d9d4f79165cafa9b8f2d8191ff15fdaf1bb50708030fdb0227cabad5e4a5d3d902f6edd2f1a1d9bb06fabaebc4ebab0dbefa9dccff018dcfedfb17cc810cd13507030a030fd3022add8d99c38691c15ac2f4a3dbf1cd01bfd3c7f78ddd35bf97a69b2087aa8303e6f101fd1703010a030fcf022ad7d0e6f4eea7e30199dad4dea5e6f714cce497a4ff08ad8ad2cf0bed97d10d8a93309b4507030a030fcd022accd881d8bed4a7029195a8a7bf97bb04b1b0abe5f8b501a7fb8188d3028bcdacdd02e8bfc51cc95711010a030fc9022dd5a2d1dcc2e0d5358fe2979681bd7bbca981fed50281b781fce908d7a1a106a0d703871703010a030fc3022fa1a5f6beabe2d149fd818c9c87b901cbbcdf87f7c101a48390a7d739a9bda304f6c31ff17907010a030fbb023b000009c800
      (by decide) ⟨154, rfl⟩ (by decide +kernel)
  have blk72 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨293,1,false⟩],295,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 2352 0x1a85020fa1fc9081ed8b1ef2c7dfc0b505beeb9d830a97e8a707e29508e706031a830232d98893dbffd92495b39ce68706cba481930186a0eb0deb01cb0b0308031a8102019babc7e09f83930286de8dc1aa910dfbbbf6cf01a8f9bb02dedb07854503080319fb0201e2aef48c88c5b301f99e9ad49d810380a18bbfcf0187bfc0ad0dfd9315df01a10b080319f70202c4e2eeb085a9b709e9c09396c5f313f086f2c1d104db8ba4cf01c0fc891089019f07080319f10203b7c0ecbc9a8fc701d4919afb97e73591d589971592c28b02d8f503ed0301080319eb0204a2e280d2e1ddcf6897bacaaeeb2ac0eafdfb078b87c502a8c9019f0701080319e50204c3c2f3e6b7a29503c2ec9a83b5c9019281b0b3d545b9cfbf36af932aaf571703010a0319e30208aeaef1c7fad6b9099ac0c4b1b7e30ad6ff88dbf707fcbe97eb01e6dfe302f1cf05f73511010a0319c7020a8583d4a0acd1a907b98f85e1ed8d01ccbadffba355e8cdad01ccd7a702d1bd02eb01080319bb020a9aaba9cba8b2cf15b289b6c9a6991ceed68287ff3ec9ddf1c9098afced58cb049b0b03010a0319b9020ae9e9f5bec3e6bb0ce8e0e4b3dca120e78f96ae9f02dc9ff49f0199ccef03e5d90785170b010a0319b5020b8bd1e992b991bf0ecfc5f8cfb68d0eb6dba9fefb0a84a085e1179bb08b149ba9570b07010a0319b3020dd5f5aeadfff9fb4ac590c1ea98930dbefa9dccff0182b183fb2589dd60ed0387010803199d020ee089fb9684b08f4c9bd9b28f9ee9028e8ba3c9b6c905deb2ccaaaf188ff39d018e83059b1707010a031995020febcdd09bb99efb09de9ffbd391dd06a986e6c8c304f4dcebab08d7e4dd5fd34507080319910210efa9e7e896c39d13f2e491f1eb87078fefbce1fd01f6e69ae704d686d102d8f504e103080319890211e8fb939af2ded304dcbda0f5afd1019cffbcefdd0183aea34ddb01e7060319830213b4b99ffb9684910dccefbce7a5873ced8bb6aac710a3fbbb8903b990bb0aa9a30c8107080318f70213e4dab3fec3eefb23fb86daecfcb166a3a6e3bf930ec1c8a8b90e8293f301df9701a1170b010a0318f30214e3c2849dd1fbf5109b95da8ef5bf13d4c4f6fab90de9bfb2ab6e85951089350b03010a0318ed0216b1e29e95c2a6ed16e998c7c39cb50fcffef19ab714edf4d0c30be2f88f64e701bb15080318e10216d3fdf1ab9ee3ed1888c7e3d3a8851189c7cac9ad08f1bdb49b0bf8c9049b060318df0216d0a986e8d4baa161f7c2f8e5978d6f9b9ddabc8f45eab2fcf143a7c1bf05a5fb07852107010a0318db021aacebfd93c888cf52e4fea0f5ce83509998c5b5e305acc290b102f6cb9902baa301fd03080318c1021ca2d499e1b992e5799cf2b5fdd097138bf6ddabf50181c4909d1d809f4ddb02f307080318b1021da8fbcd98cbba9b16bb8d82fdf39b09eec893bedf1eb5b89f1ab9c30bc7060318af021eaac7d0f492f6c9449c86cdaaef9b0287c0bead9eb3039fc4efb9db79e2b69702d1bd03871d080318a50220fe9ea78eee8b99559aa1c1fabadb11b5f0c9d39318f2b7c9b502f9a1e101ffab03e317080318910222ad86c6c0f8f4a710f382dbf3fff305dcd191d2d5019fe6e5d523e4b560ed01fd0b07010a03188b0222a7aca9b7ecf5d35cd3a9b1a3dc917885ace9d3cd2ed99c9bbb03ddc2fb03d2d310892107030a0318870224ad8decf6ac86dd2cc9b7dee6c8bb0b80f9aa93f750e1e0af02a2f8e10387210b03010a0317fb0225adb9f9c494cac316ca8b94cecfbb13b0ac92aa9b73ed92f103d2d302a50701080317f50226dd8dacfeb5f7ed39f1d9c0b4e4bb0282b29e9b9cdf1cbdc984d30ccf9eb511ddd90ab357080317e9022891fdf9dbd1ae9314e6a6839cf5ab0edf86ecf0c115f8f0bab31290dc952faea511b93507010a0317e102288b9cf282dfa2c760e8b2ba81e68b01e487d08fb8cb02c89fa09b8d29afa4db39c4f717dd01080317dd0229c485d1c0ac849701a18be7a8deb6b701818ad283bf873be9d89102d8f5059b0701080317cf022aecc9b7bcfc99993fdfa6ced1dbf36281b397c8d9449092e1b30ceab19b05cdbf04e1170b010a0317cb022ade8592eefbcec101d9c3f9a4c1ddc103aeb7ad82deb90595c2eca2f909fef78bf9238698f519f58d419d17030a0317c3022ccfd5e5e0a6839f0197a4a6eb91d9fb05b086e5acd5c13fa096fb9310cad4e310bef124bd01fd15010a0317b9022ccbeec7efb5b2f101c293d0d5a88eb501e48397f880a365e7dcd6cf018fb2e4c9288d91548703874d010a0317b70230fcffe2d9a5d0b30180b3d299a4949702ffd39cd6acf50198db99a9a72bbb81a91ac7ef01fd1703010a03179b0230f8e3cc9292e3a101aa8f8cac8282d97dd3fbaaaffd24c9d593cf05ac9c9d05a5fb13ed0708031799023382f8d7d683ac9d0ba8c4e8abfceb04c3c4ce92c75cb39ee339d8ad38a3790b080317930232f5dbf1afbee9c37ff994ca92ecf90385b2d2e6f6e737cae9c1c71fecc6d57f8d03ed010803178d0232ecf3ad95e6bd8701d1cffab79da987019093e68f8cab14e79b8acf01cfbeb10fd12107080317890234cc8adcc3a0afa301e8928398b1d5bf03d69884efe9fb07a6d9f8e28d0182b183fb12baab0deb5703010a0316fb02379a83f0c2c1b0fb71d8afb796eac90187c9e98bf0a154eb85eebb1dc8d08115a1990ab34d03010a0316ef023781f1ecd1c09ee902b3bbd7c4cbca9b08def7eee786d305f19f9583a7018394d7a33dfd830deb5703010a0316e50236eec9e9c3f2c3c103d6898ca0ec92c507af99daddd8c501de82f780c12f81918d01f9ff01bb07080316dd023b9c979c84a3aecf1a9ce7ccb593f904f9d0fb87f326f984c10ec4a714a54501080316d7023b8cc1ed8dbde5990192859dcced96c302a5f8ddcdf5a70189d5e7f6f11290dc950ec4a70c8111080316d1023af2b3c9c7bf95bf02ddcd92dd89f5d5029a9186b68b8f018eb984a8df77e0e5f92eca8b04e107080316c7023de4e5f3d4a693a778fa98da83f29d02abb5a1dc85eb01f9dbbdf5d17a9082c51ac7ef0deb3507030a0316bf023fe7c7c2b483abf301b7c9d596f48bcf1bb6b2abfed71dacb7d6c90281c09b50f1790b07010a0316ad023fdc91eee4b9def70282f7bcefa49db3079581d7c8ec890796c3d0e7e907a082d0f301cfbeb101b0e301cb03010a0316a90242b5fe93dbf1dbfb1ad3ba9f97d0c5098cb790f48535bf8ad115f8d958cb01cb21080316a30273000012ad00
      (by decide) ⟨147, rfl⟩ (by decide +kernel)
  have blk73 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨283,1,false⟩],285,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 5980 0x2bb7020ab785a08b95e1299799d6ff0af286910ac2bb309b210b0308032bb502028f9de7ed83ddc90698c5acdece9f05988883fca305a5d6b19d03cce6cd05f6ad029b210b010a032b9b0202bae7a09fe3adcf03ddffdef8cbe769f6d1a9c708a5ecb7089c9105f7350108032b970202f9b899e09ed7eb02db8debcb82cf02c1b6ebc79d06f78fc5759779110108032b91020387e3c0829cdfe108e9f8a7e4baa50dc38498c4a10da785f6810dccff8306bcc513ed2103010a032b8f020487f3d5e9c89299048392ee8ab09f03ddd4a5c8cd4eae96b330d3fd18a901bb0108032b830204afdf99e4d7baab05a1e694cdeebf048693abbdc120cca5ad05f6ad05f7170b03010a032aff0204c6cbc9ee829ae102fdf4fc8cecaf6793edf99508c1a8d30ac2bb18a9791108032afd0205f0858ec999e18912afb89a9b949304fcb1bd9dc714e5aecf4799f70a9d030108032aeb02069fb3bdf5b6ff9f0c81cae5cf8df90ef8fc8ae5e50184c9c2b501909b8f0deb170b03010a032ae70206bca6f9b9b4debd03dfb8d3efaacd02ef9894dc870190d6b38301c0ad02bf150108032ae50206e8dbc88b8486c114f2d1c3f99f970adff5c8918d07fae6ec9f02d4cbeb01df9702bf1d08032adf0208daf5beffd8e3a704d2bd8a8cc9870adab1adfbeb07db97e79101f8dba53dd1029b0b07010a032ac902099593f6ceb1c3ed088ba8bf95abe1039df2fdc9bb2390e4eb3f95b301eb9b01bb1d08032ac3020994dcdffc8cbfcf1d89da9796c39501a0aace92b502be8be88b01bd8787029497049b0108032ac10209d995f0eab19d9701d9fca6d5cac502ac8cf3cc8f0391a2acf56acbd968e1450708032abd0209f2908fa79e86dd26868290a2bbdb2be4ddc3efdf05a5d6b19d019ea2e901848b791108032ab7020b8afa94a3f88b9708e5baa39ed6a901e9988db2f901f3a5b5b70193b1f77a8f4d0708032aab020b8ab79085e4be8d1dea989fb99ce505b0ab88e1a35ccf95bd0dfbad25cb350b03010a032aa9020bbfe1aae0e3f0d511cfc9fac9ffab23fefef095059b85c907e29524831d0308032aa5020bfbb1e0a9dbbf8713c1daeed2cbf30dbbd5fd9f977d8ea0a3088adf0c814d0108032a9f020cb3e4dca5b8df832dab9fe18bdfb705f1f0cbf2f308cdfca6db0bc8a7c704ccb107bd3508032a97020d8f9dcdae86af810fb1e0ab89f5851693f3deafaf148ba284ff04b4c48906a2c90a9d1703010a032a91020da7b9c6d3b5eedf34fb9dfeaedfc34fe09cf9f136b294bf09d8ab09c3351508032a8b020e80b48692dea9d119b9ccd6fdfbb317b098a7ce9d10edc5d7c304e2ceed03919f09c3170b010a032a850210bbe6edcff3b2c1129997aa819bcf13e4f190fb8f05c1aaf1f703b2da8505dda70deb2103010a0329e70210f3e5bfa9f6ffbd03b5d49df4ed850398c3bdf5a702d5f8b98301909b8f02bef104c71d07030a0329e30211c2e1a2ecd49c9d4498adf9c7b08f09b9f7b7939101f5abaeb33f95b301bcdd01a115080329d50212c18ac785b2c5a72bfafea1ecffe556b5c8f190eb01afceaba6bb52fab19944fca301a1f3049b0b030a0329cb0213eccfbdc385e6e910d0e1acffacc521dabfc2d8f90fcfb5f0b9048884d95487029b0b080329bd0214a396bdaff2c8d317d287e183bf972996b8928fcb0cc0fd85c304eebb9304ccb108e70b03010a0329b70214c890aab7a0ca99308eb2cfa68195429ee9f5b7ff4ba1c9b58708df8bbb05dda701e701080329b10215cca5deb9dee3e94ffba8a0d5d1bd6a88b0b281bb35c6c5efcb13cf9fcf1e9af725cb5707030a0329a102169fd09c82dcb08711f9ebe58781c706d9c0bdcc910391a2acf504f8f69d03d2d31089150803299f02169cb1f8aca9e4f152ccf0b9f9b3bf21d9daefc68f0189908ce10f8da1571501080329990217a2d0b38bf6d2c946fa91c2cf86f173e5ebe5b4a701d698c3f9b5018ee6bb993f95b3018afb01cb1d010a03298d0219d196d990a18bbf0fe1c5aeecf09f06d4b1d3f5bd0b9a9babc906dffedb1f991d01080328f50219ffe09998b3e3d30aa3ca9982ec8d05d8fdab9deb019585f3a34195ef3cef3101080328f10219febdb3bcf1f1cd1fd7c0a0a1f79d3987d09ff7c161ee9ae8e90280e1b1059b570b080328ef021ac598b6c0c385d902c09e9896979547edf3838b09c7c0fd07bcd30c81060328eb021bfef2e5fbe5fef701d3f2ad99d59b01e1a0d1e38b2a8ffd850fca890bc73507080328d9021ce883f4b984fabf13dcb6d9a4fecd07c3a5a499b709ceaaf4c705d48ef907ceb910897907010a0328cd021ce2ad9ddbf39ee769e9b5a7fadda301e591f7e2afef0191e0b4f4e914e5aecf02949703ed21080328c5021df6a2ba98bcb6bd3d9ccbc686e2ad0197bcf18bf1ef52c3b196e51c988c8d11e38742d502eb17010a0328bb021f8191c994a9d98505d6ff90fff8e703cab39496d501b9d9dfc302a98b8b01ef9505f71707010a0328b3021efe88c9a3a1b5e931d0b9a5a6ed8d1dacbadda5c524bef9a0a704eebb930198c704e12103010a0328af021fee9185828fbba75186ecf9a485ef4390849eb0e72ee090fcb556eeb1f701c3ede903919f09c3170b07010c0328a10220bcacc5d0828fed4096dfb8ababeb67aff28ad8993bb28ad6bd179bb08b2bf1ff11b9790803289b0222f797d9b1eeb4cd25ce9ec985afb70eb1ed9dedbd22b0e0c2eb0d9eadd10d8e8d1dbd5703010a0327ff0223aa8fabd389eca52ff882dcd99abd3bc5cbddf6e901b7aee9b5e307e2cc8902e3fb3507080327f90223a4e88c8a9a9dd772baa182d4eba5719acc92cd8d42dfc7fb8d05b8859b02f31501080327f302239fc0ecc1aacf8901b3d2e4d79db2af02c9aec5bc8ba706dfa3ebf1950ac7b88ebf4aa59f0198c704e10b010a0327ed02239ddeb7a985b4ef01caf2f7e4b1d1fb01d690d5b48fcd01c9a3cf95911cc7babf17ddfd0785350b010a0327eb0225d7b3e4f6f3b6dd0e87feb6eaa8eb0cdba4cee0a308de918ad90ab7b39308abf10cd14503010a0327df02268ea8b4b1c5c0f514eeede5b8dcc90183daf28cc754aee4b94fd2d148fb01fd1d07030a0327d902268abcead4b5e18141ddf295f1e0b10885f7f9b5a10396bec1875be2db0ab34d01080327d50227bfb98cc6fcc78545c6ecffff9be111f78ef7ccc312c0cdb1af06cd8fd303919f04b11707010a0327c30228a6d8adf7d8808530c1eae1e9fab10ce59fbfef9d0486a8e19102fc98f902949d210b03010a0327bb0228f0f6f79fddc4ff61c18382979add0ebacdd09ee30ba3ff8cc906bfa9c109a7d907851703010a0327af022aefe8f4bebbe49f078183d0dde0b506bbf1a7c7cd09e381d7a978a7b301bcdd07010803279f022aedd19c98f79e9d1db9a1edb5f8e72b9bfeb3c0eb03b5f3fffb038c8eaf01daaf0387570803279d022bd487a8cee0c1bd1df2ec8da0df8b15e2b984b5bb04e1a1ea8505f6d78102949707bd1d08032793022bd1e9eb8ede8fdf34c480cdcaa8a326f6f7a39e8738ebfcc79915f1adfb0cdff7049b0b03010a032791022bcb91b2ced6fac578d484dcf291a73ec89cf992857afed0a2cb19fbdb9d29f28715df01cb0803278b022bc6d6b7ced2978901a6beb6e190978b1abc8bbb8d950fcfb5f0b909aeac9b02c58101930108032787022daae9e7caf0bbeb15a098efd8fd11bb8f97a70186c9b51dbd45170108032781022da3ed9fb69da2e944c892d1ffbdc91998a0809afd2dee9fe9cb14e5aecf44fca37597049b0b010a0326fb022eeeb1f2f2ebc68f09f9bcd0f5ef8b08a2fe9e84bb03da98948d5a85ab1dbd3507080326ed022ee9c8a9f8838ee336d9efed9dc391019ab29eda8deb01c9a3cf959127e9a4ff0ac2bb0dd50b03010a0326e9022ee793c5bacef38d4ed2e7919aecbb1ceeced3ddf319f3a8bdf11aedc6ad109bff08e70b07010a0326e7022edb8bcf87c9e8df01c0c58890a1c6cb018c98ec82d4fb6380dcae9562aab7dd2cbce72dc75707030a0326dd022ed3eda1cfad95dd0281ca8cd4f4fabb04f3f1e6a681a90291a3a2b08d01c5a8d4db34ab1d01080326d70230dc9f979bdcfdf54ffba8a0d5d1bd27ed8fb1c8b70588aa96ab0497f5a90590bf08e71707010a0326cf0230d4d69fe7f098930193d2b493efcc9101e8e3f98fb0d558aea0eff940dba3a931bcd34db72107010a0326c90231fde6d095f788af15abc296cbf5d50ab8a7d7ddcb05c1aaf1f701a38db94ddb02eb11080326c50231fb9ace8888ace92cc2fbfadae69b04a1d3fda1dd0497fddd9301afbb9501daaf570b080326c30232ac86e3b582e1f976d0dde4a1b5c329eab2d9d48902bbf191a70492a903ed210b03010a0326b702329ef9f7cb91b7e301e9ccc0c38ac79f0194e1ae8deeeb32c8d186c940aca68d0188a28b01c0ad04e1170b07010c0326ad0232978bea8bcdb88902a6c7e5ade7fe8909d0cf848688ab078ce5ff99e52e878ac360c4854ddb02f317030a0326a70234ceead498acd2f30187969edaa0d0ed018eff9989e59517b6e7db8d6cf8b17f8d03ed01080326990234bea6df989af8ef0292b8c2dd9abcbd01d09ff8ee86b505e5dad6b90788aabb0a88fd04e10b07010a03268d0234b684e4d8928bed02d9e3c6e4e7dbe916d596b3d6c125d6dde1c53cd89af71efba10a9d01080326870237d396e8c8c7a0d5238bbb93f3dedf36f79fc1ad9d2a9fc8e9bb09f8e9e302adc701a10b03010a0325fd0238f8dec99cfdecf701b28685facbe5ed03d0f3b788f955d695d922c88b419d0301080325df023b8ca0befdaa91cb2ea292fd82fcf30aaa8ae2dedb02c987f7db03e2e5f50980ab15df01cb080325d1023b85fcbe97b38adf5d919fd7ff86d749deacfdc3a701e7ef8bbb30d3fd25cd01cb1503010a0325cd023c99a3efc4cb87a345cfcad999f4bd03bccaa3b59105b49e86eb0d8e8d571d01080325c1023c9689818eb0f9dd5ceec98e828b8d44bbed99c7e315e1aaa5a10addbeb104fdaf15b1170b010a0325bf023d8ddceed6ff97a5239787fdda98bd17fdbf8fce9706ebe3e1f501fcf2ab01df9707bd01080325b9023d8799aa8b97c4f152ecaf84989ca910e0dcf1bebf4796cab95fa5af21cd5711080325b5023d83f7c7e5a3dbd76addfedddee1a3068bd29d82fb07f78ef0cb018e8aef72b15703080325b3023cfdb48399bc89a30199e6b0ec86c3ff4ac5e7bc99b7019fd19bbcf301eeafed529f01e703080325af023f939dba9f908ca17ac49891dfe29d438088bfa0c943a4acaff111f3bec701ffab790b03010a032597023f85d296c7eccbe901d6cfa6f9ba83d50491dffacae8b906f796f9a6d701fcf2ab0198c706c1010803258f0240f0f4edabda9ac101a6d7f0d586d2df01d9c4b4d38ca5038ce2ebd9ed02e080ffe51ddfeb1dbd1d07030a0324fd0240e9f2babaf2b1ed01d5d08c9dc7c08302f0d7a5ebe7f752b787a1dd75cebba90f8da1059b45080324f90240dfaeee91d6d4ef029bdfcd88a7fefd04f2d3b8eddde702c183dee38d6095fe891b81812aaf01a1080324f30240dbedd4d9a2e0c502b5eb8fddb5849302eff89794c9d713bff396c302c0dac902949708851d07030a0324f102438d8ce4cf9490c101bea4c7ed82fec10284efafbbc7f701f1b699879d11efe0851bf78b64e702bf15010a0324df0242f797cafbfcafcd02cd8081c7a79add04bcbbd3c7f8fb03bed7cc9d9104dcb0c7a373db8904e13303010a0324d30245c9aad4d2c4e0e178bcc4a2fe9fad028c82dae7ebe903e9fcc3e9890495d4acc17ceeb3038717080324c70245bdf4fafff2efd701c388edb38b8bcb48eaaed7d1b915f8f0bab314e7d2bb03fedd1089210b030a0324c1024783f1e19b80c5d762e9d882b0c0b701c3e984c3c2e101e4d0a09cab3bc99cc511c5bb10890b03010a0324b7024890e695ffe1b5ff14e1b7ad9888d1298fd7b6b09309b39bfecb0292d58f0389f54507080324b1024884f3c889db83e55b90f2f4daf9af03b8afd4a59f8f03d9d6e18fa9019abacabd01dcb1891bb503080324ab024880f883b7d8f38775b8f592f18ff301d28bb2ead4fd02db9e95c48105fdd7d0c705d48ef903c18502bf11010a0324a90247f585b5c1d2c0ed01bbede9cabde1fd04d2e2f9d9dcf10fc083d5be83029dd0ebbf03dae8bb21cd01a111030a0324a30247ed8eac9dce9fb101f1acb3d0aecde325a29988c19101d5b6b7877ae69d60ed01a10b0803249f0249eab6cac0dce1fb08e4d498f4859909f8d794f89f0bfcd098b50994c0d312eeb30387310803249d024aabd2b6afcedfdb69a6f0ca9fc9d502d58dca88ebd96b9dd0c8a5019de283e301e19ee1028bc3038707030a03248d024cc7c0a6e0c4c88b08ef96ad8efbd10ee289f7a5f11f85e393ad07ae81f306e0bd0fd1210b030a0323fb024cbadda3cefcd9e5539d8ac6c9bad713e1ee8acaf50da785f68105facad703c18503875707030a0323f5024cadfaa0bdb4ebbf0198f39389ecd6d304eff7c3f7f1e351acbcf99304eebb9301ef9503870b080323ef024c9cf69ca5ffd8b701fdd19e97dea19903a7949bb8858904a69f9dd38f069c8cdabd0d9dcc9b54870b080323e7024ef8938d97b9afa14985c7cff092f70183aaefac97df78f796caa31e99b29d08d4ed059b33080323d7024eeaeffaeece87f70192d4d39ee0b58102a6dff4e69ab501a6e0bcc4d50394bcc3c971c3f97f8d03ed080323d1024ed0a9d69cf7b9a302aac69cd0efee8f1bfcff84ff9526a19bdeff01dbcafd40937907080323c5024ecbf3a5b9feac9502c2e3ca968d99ed7ab9c089d6810cd2fae78905f7cbd302bef13515080323c30252b2a0adb2b5dfd9539d8ac6c9bad752e2e1a1d3af17b6e7db8d07c8d9e7419d5703080323ab0252a8f6c3bdfd9bad01848bc4e389808f0298abe7a5f4e73dbcbabcab06b199d505f6ad770b080323a70252a4a1cec3e0f997019f8a96a7a0a0973489f0b1c1f122b6a3eddf12d092ed1bf78b01848b03870b030a0323a502529af7e4cfa8b4eb01cbef91c5eed6bb05f9c5e8cf93f70a8695bbe3df0ec3c2c3d12b888f04b111080323a102528cf985e0d3cea90299e99af0e6e19f03d580bbbae3ff038b90d6a5d503c4f5fdef3fc5dd48fb03870803239b0251eca6d3898ddf8f03c7bef2f5a1fec906b6aef6b8e7a90395f994b79b02e2f7c8e10395cb9b0198c707bd170b07010c03238d0251d4fe8aa680b4a104c6cbc9ee829ae105a580a4cbcdab0ad48188f0c303d794cab901dcb1890196a7350b010a0323830251d0a995abe4928b04e4b0ffb9c1dab762d0ac86c68301e6a9fee2e530c1ece3029497059b1707010a0323810257e3ffbbdf8eb2bd0aa0fcd9dec78f0d9bc7ffcfed158adcfeb103f9dd9b01d6e14d0b03010a0322ef0257e8dbe2c3c1abcf438eb8f08db4f1138daef8f7ff1fb3cf98ef059b85c904f6c304b1170b010a0322e90257d9caec9fb3fe85018f8ff3a38fa0f371c6f59dad970180d88bf1cf179bb08b20efcb09c3570b010a0322e30257cfbfc887ab8aa901c29998cfabb3cb7ecdc68087db38b99ecec303f9dd9b05dda711b94d07010a0322df0257c0aed1e39ddcdf028ae784efd988f7058ce8d2b0e69905869ede87e521cb97db15d5e714a55715070a0322d9025792fbeef6f5d48103ef97abc1ffa8d106ffafb7aab3a10498d1c497d34796cab941ea8b39a901cb11030a0322c702578df69ceaf19a93048ec1e982c4ffc101a3eeb7eccda90eb0caff8b0ce984d50bc2d905f72107010a0322c5025bb2b79ac6a5aeaf64efd7efa8d1c301d2d8d1919b9b01f3adfecaa302c3f6deb501f1afd32aaf790b030a0322b9025d93dab8e088f3e33ff9c0de9ca74cd4e595d51cc7babf15f8d9309b571d080322ad025d83b7e5dac6e4894ea2e3efc38ad51083e5e8eea110edc5d7c363b78513ed1d01080322a7025e99f6eb96c5a1b570cc86d88fcfc71788f88bdded5aefdfed20a5ed018afb770108032295025dfeadb5c988eaeb01f1bae5a2b4cef501cbf389f6e48d0c88badbc102bf82d501ceab04c7150803228b025dede7e29acafda502bfedb1eef585b901aed69bc6b8cd0ec5f9e0a720d692b34aa59f70e14d03010a032285025dd7e09ddccdeb9d039ddcd0a3bb89dd0bc79d8292c9ff14d0c2f5b8e51cac9da7f70b94f701fd1d080321fd0261d1df97e5d486f515eaa0ab9ca3c729d8b8d596d705e4b2d0b501fdb8e701daaf4d0b03010a0321f30261cbfde999fcb7872fdfa8b1e2b4d95aeaebd29bbb39afe49ff722859e8502d8f503e30b03010a0321f102029d00002ed900
      (by decide) ⟨142, rfl⟩ (by decide +kernel)
  have blk74 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨281,1,false⟩],283,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 7943 0x32bb023a9786fbc6e6c51acdc98ff6e50cfeb2f0f71492e2e110bef1529f790b07010a0332b30249c6c1b9a793ab02b1ecf2adfce535fea6d1f71ba0f6c71afb01060332b102028ab295a5a5b29302d19cc891b5dd02d198ec9ee977adc0db14f48b48e50387030803329b0202baf0a681e889c706e2bc9d9d9ecb08a8cf9aa6b101d7fea3bb0192accd03f58d04c70b07010a033295020491ad9cf5ebe9fd0381b894dd9ccd59af8798bf348da7b50f8da108d90703080331fd0204d6f4a7a4c8989503d4a3f794e8bb02eebd82e9d14bd9afcd6f9d9701df9707bd1503010a0331f50205a8b9cdadb4cbe709eef0b38de5eb068690fbe6b904d3e9a7c505ac9c9d03afb7049b0b03010a0331eb0205da8091c687a6f70ce9e78a9d89a519c882befed710b2e7a8db0ed4ccc105f0ff0b8d3303010a0331e5020697dbc29598aae503fcbfc5a3aded57c3f8faff3ef597ad49bb830bc70b03080331df0206cdb1e6a8d1aecd02f7fdd8d3eacb03f9a783d3e704fee29d8b36af9309952107080331d90206def2a084bdc2eb02ff938bd4cdc703aecbb9f68103b7edb99301f6faa738a3571707010a0331d7020784c390b1d6f99b11d491f1f593f932c7a3c5cbeb0491f1cd9b05fadbdf7f8d02f311080331d10207ecd4f1d5cfb1a301d7efe5bb89fd1ac1d6cad707c7bd9503afb703871507080331c7020899d1cff5c18fe3099bafdeb7ac831584e9a8c2ff10d7b89501ceab01bb0703080331c10208c7889aa590fcbd2283c886d594cb1294af86cbe519aa8af7f13f82ad70bf4d03080331b902098b9d90d3e2e7e512d4d4baebd79d01b1eaf0add701d4f689d95089f558cb210b080331b30209d2ad9ee4b9a7831af8b4a7bcdb09fef892c97ae69d0cd1791103080331ad0209ecadf2efd7f3c11ae2dfd798aed30ccfe4cac9f107b3c49abb039ea89504ccb11d03080331a7020ac5e2d4dddcdb9f1993aa9087a5bd0aa6fdcbbff5129bb9d3b165d8817707010803319d020ac5e2d4dddcdb9f2ac2a0daf3e3a522c0b2cbd4c10586e6d7b503b990bb0294970deb3303010a03319b020bafa9e5efe4f1a72abfc796dbe2d10899c280f18b05bddcafb702b7e4cb04e4b301fd010803318f020c9aaa91ddbfbad517a0ae98c0da990a8be2ade2830ec1c8a8b91486c0d70abfa511b93308033185020cdeb8ef8d9afcf907eb9fe9a6a7ff05d3de8fe6f922f1818913aa8f0b8d060330ff020cddf6a7c0d7c8eb19dfab91a591ad1b86e7b2ceeb0ca9aed2a302e3b5bb03c1854d0b03010a0330fd020da6efaedd87db8705d1adde96ae95058ab4d7ceef07b8b4a18d06e5f4b903919f04c70b03010a0330f7020ddfcdb2f287a6b301cbfdb0cfb9b101c5f9e381df5c88b7df1efba107060330f1020ead96a9cbd7e6930be78ec69dc5eb4cf8ccd8ed13b7f69d1484bb06cf1103080330e7020fb1d9f6e7cba1812595829ef7e19d0e96ab8cb6b30fc1a59bc30883d2fb11b9570b07010a0330d5021089c8aeb69e828313b8c988f9a1cb1896affcc89b1cbff3d0f303abf5fb02c49f0387570b030a0330cd0210889f82db93cdc737debce0f791cb29e7ceaba8b10980e3bca502f9c18301ceab08851707010a0330c9021086a18192c3feed6eaaaeeffcb9c730beab848ca349f8cbcdb931baa99d18afc501cb01080330c30211ab8bc9eeade689108ba4e582c7c101d49cb38ec1019ecdb0856f9d9724bd0703080330bb0211c1cc80d78b8eaf1cd0d8ef90bee509eec893bedf01d9e8df9f02e3b5bb03e5d908851703010a0330b70211c0efb7cae89b9d2ecf9596a0c9bf2efeabdfbbe501c8fef9fd03859a890289e13515080330b50213b0b39588c4e2d111f5b9b4b38bbd199aeefc969f05ceb1a4f10580f1a364e70387450b030a03309d021490eaf39bd3f48109afb194c8f8ed0ad5a8d8dbff03c7bff9c90497f5a906bcc53307080330930214fe80cb8e84a8e305c4bac6add5c50a87cabcf18f019790a1c501f09ddf64e703871d0803308702159adbb58bb8ce892ec5cdfab3dfeb4a8ecccdb4cd089080fa990ce984d509d5b521a70b08032fff0215eca1fe85b5aedf34cba9c4bde5d15fcafdbcf5cd01b4aef0bfe9019d86ee9301b2d1e340930308032ff50215ebada1f0b0a8d945f6a48cedf6a101f194d8a9dfbb508acacce722859e8531bcd35487170b010a032ff30216dcc0a5e0f6c8e72e85fdfbd880db328897cefaad0dada1b4b906abb6b70caa8912e13108032fe90217c6d5cfee85deef0abea3f1fa85c550ef87d587109fcdcd0d8a931bb5570308032fe10217d7d29f84f981dd61c9fba8c0d9b501a29ac4d7a48920fcea81c103cce6cd08d4ed12e13307010a032fd50218dde087b2dbc2b133f487dfccb3e14db9d181f08b1ba7dbd7e10ce984d50ee3c91ab53507010a032fcb0218dcdb80bdb7f4cb45b8fbffdf8fb301d3dfae8da3eb018ad192ddf148afd9d70185cfd7419d7915070a032fc90219cf95b0d7b5aca72ca6f493e0be990fcfd4aa9d8b6bbb98c71eaff312e1210b03010a032fbf021a97dabf9dcea2ad18abeb8e888d811acdc98ff6e505ff86b9ff7ae69d2dc7210308032fb9021ad2d7f7afddfacd1290e3e2e0aea30d97d08aed8513d9b484b102b894f1548701fd0308032fb3021acae8c380f4f6db0193f9b580858add0184a4d0dfadf57dec87c1eb01deacc302adc70c81210b030a032fa5021ac7b8e3b5fee2e101c7fbe7ddc3d8d10583f5879596a903e0aea0ffa102bce792b103afcef334ab01fd0b030a032f9f021ca4c1a8fbb4808712f1aeec86b88d17c69095ba870ae7d7ffe505bc86890abfa511b93511010a032f9b021cc19482f196dee32abfc796dbe2d14bbfaae4a3db27ede1efc70e8293f301ef9502bf1508032f95021cbca986b5f58dab75a68eebb799936adad2aff89b01ccd693dd951c82c8cf07ceb908d90b07010a032f8d021ea790a986e0d4b328c9b6d7d7b5c560f380c6da9903e287ccb501dda68f74ad0387570b030a032efb021ee5d9af9191fde10de5ea8bf685e709c0bf9dfcb502c1fbd89321bee51893330b08032ef702208ca9e1bfa6f99316c7cedd91bfb11dc1cc9eb6ad06ffa9f0e70199ccef02e1b904e11d08032ee30220b9bdabdf9aeaef1df0bab4c1f8f335b9bfb2a0936181e6a28f5d9afc9f5ab5bb48e5038735030a032edd022293cb95d2f199dd39dd98a0f3c1bf1dd0ccd5f4e92ae8cae4a50bed97d10ff1f10ab33515010a032ec10223aeb5d7be90fbc719f899e1d09b9f09c0bf9dfcb50bd4fca6d50292d58f0c811d0108032eb30223a5a382acd490eb018c9fc9d2e292c31ee5abcec6a51cfd9b9cbd20cca5ad3dfd8314a5350b010a032ea70223a29ce5fc9597f701b2a2e2919ade952ff6d5fc9abf15b996d0ad08c1a8d304f6c31dbd3308032ea30224fd93b1c2e18ba30185c8d0c3d9b9dd01d99fc491d2f94f8ed6dad316b7eb95089c9107bd0708032e8f0226b489fd82c993f304febfb4d1b38102bae6bee4a1029bcebae5099fa30cd1450708032e890226f991dbd2a6e6ed4c92a9e28bd1851ef5d9c3a089158adcfeb10fc282cd17a6bf15df0308032df90226f7b8db9efa82c35e83be8cd4b59701cdd4a7c2848125b7cef2d70bb8af8703e5d902991703010a032df70228a288f2c29ee8b30ce3b2889bfba17c8794e3e16992cadf65de9142d503ed3307010a032ded0228a0a88a929399f520809feecfcfd50bf8d0c791b301d6cac8c301c386d31cc9571703010a032deb02289b85d181f0aebb59a8918bf7cccf5bacadc8f4bd1ea6f6dceb10db9b91038ca104c71d07030a032de5022897c480a1d991bf018090dcf7a382a142c3bad1e6f311d7e891f3238698f5288d9125a901a111030a032de1022892a1c791b6a68501ba97cdd1f0a993339ae6bb94f30bcbb5c8eb0397eaff03d285330108032ddb022890c0dee1aad7c701ccc4add9f9928101aea0f7affdd310d0b7b0d30395f4bb018e831d1108032dd902288b9ea5d187ec8d0285faaff3f3b6f701ec80bccd919303eed7f4f8fd01f5abaeb30187a6e925a903ed17010a032dd3022a9eb992db8bf89117b3e3e98fc8c729cfa0fda9dd06c0d78bcf05dd8ac70289e101e7170b010a032dcf022b9ef591eeb3d5d14baf97f9c4b71ca3d7a4e914df8c9107e295019f070108032dc3022bada6b0bcd2dbf326e6e5d587b5bd08c98b8b8de906e9dbd8ab01f6faa701cc9101bb0b08032dbd022ba5d696afcbb4fb718c9aca8ecceb03cbf3dddcbc9b03cbdaa29ebf018d83b3a70199ccef01a1f301fd210b0a032db5022b9ffa82e5e5f7e101aecd9da68fa9e33fcdadf9a1e90cc0c39dcf0f82d3e910bef11dbd570b010a032daf022cfbfac2908af6b507e08fb2eaf3b301b0bcbafee953a3ead33dfd83529f330108032da9022cf284baa4fcecf36991c9c2f1f7bb2983ed99aceb099e8b8e8d05ac9c9d58cb450308032d9f022de8c79bb6b0a09338ac9ea0acafd566d185a190ad0191a98ef6e92aeacccb06aebb03ed1508032d97022de4bfff97dab0ff5ec8b6c584ad8701df81c6a5c3f701e9c0c993bd01a8899cb705dda70785350b010a032d9302309a82f9bea3879530ff80f3c1a1df018ff3e4b6fdd15ee4b4fcf50192accd39a902bf0308032cf50230d68db4bae286f52abfc796dbe2d11acdc98ff6e50ca9aed2a301b4c68724831d0108032cef0230d3f7d995f9adbf3e93ff96d3adfb22edb89d90cf12b8b9a5dd15d4e4c9288d9148e57903010a032ced0230cfcca2cca7fad365c5b1f4b8bbd92ae1d881e6cd27e98d99dd0d88dad10788d513ed1108032ce90231baa6e89bc2f0d901aac8d09fbab5a313c18fe7cfa3018ee6bb990d8a93548702bf2108032cd50231b3d4b6b98be99b01e5b7f4bda1d2cb4ae688f9e5ad7288ac9db71ba0f6c732c89b24bd4d08032ccf0233d286bedcd3e1891f8caceba5edfb2899e8b19aad0c8fa5b4ad08f1f2f511dfbf21cd029917030a032cc502349882879887aaab1fcbbc8bbd88fd09d9d8f8dcb103cebea705fe810995210b08032cbd023493a9a4fcd3ee8f46b7cfe8b0c69301849a9fd5bcb113d3868a91048d858d03afb706cf170b010a032cb902348ca491d3c6d3e50180cbb9e8c9d38902caadb899d49731f3d9a9a33da8bbb912e285059b1d08032cb3023585c9c7a5bcf2cd0180a2f3dbe5ddff04b5e0cabcfaf709a2d7dcb6bd0182b183fb5d819711b9790b030a032ca50234f9ccc5c2b3a9f301e4b6cbb1b9da9b0486e8a2cea6f704d1eda9859d02c2b1c9d505d48ef90d829f1707010a032c9b0234f799f8aecb81e101f9b6b6abeb8dab0384af8ee0aae972bc91a8cb14be8eaf48e501e71707010a032c990234f2b4de86fab1bd02a482efd2b0c0db2be586fcb08f239f9dabaf15fbd4f904f6c303871503010a032c950237a78bfd86c3f4bb019d8dcca491eb01cea386ea830dc0d89104f6c30dd50b0108032c930237a28acb8de8f2d72993f4a1969ac91a98a9c0feef06ffa9f0e707a7ade101ffab0387210b010a032c8f02379ac8c098e0b081658cd3b684fac738c8b5a481f70b9a9babc90aabb1b11197f51cc9350b030a032c8902379887e79cb2ef8f76d5a09489f9fd02f4908bd1a5ad03d0f4b593b901e49685bb01f6faa748e5049b11010a032c870238c993b1d591a2c754d5e69cf4dfef23d9d6cbc4ab0fa4d58cfb188ff39d14f48b34ab01fd17030a032bf702399cb2cb80c2c0d90299eccab3c1e9b55dffcc96959d19e290898f0192accd04f6c30b8d210b030a032bd7023bd1e1e283ccfdb53cb6a1ca9ea59b4897f4b1a09921a5ef9fbf20cca5ad16b9d525a901fd11010a032bcd023bc6e9908790b4ed018ce4df95afb5e701aca9a1f0fea502abcfbc91e304b2b1b0a10dfbad03875707030a032bc5023bc1ace788f290c901b58ef2f993f4c101ccfa92aae6b701f9d5d9c2a331dffea92096d747cb3307010a032bc1023bb992a9cbc4da9301f0a78ac7fb8bbf03a1dfc2f7c9dd04bdd7ecf5e705b2caba8b04dea6bf0bf8c91dbd07010a032bbb023bb0f7ec8e97a3dd02aed5ae9dff80bb01e4aab997c98b039ac6a48fd303cce6cd08baa50deb019f08032bb5023f95f1a6e9fe88dd2f919b9db2d6d14dafc7b49a9712d7b29e9b1da7b59f10c5ab0deb791d030a032b9b023fcf84bacfb5adbb19d6eee495ecf102d9cafb95ed07a082d0f36480ef7f8d770708032b97023fe894bc93b8f4bd34f3d6b0cf8aad2ae296a388c31e89b882d10596ea9f0294970ab3170b010a032b91023fe599dcebf4a4e348d7e9e88a9297018795c88ec8db01b99adac19120808bcf03f58d01cb2107010a032b8f0240b9f794c38d97f95dd8d8a4d4f5a153fef5f3c4e73adff6f7912cb2e5a108a9af0dd50708032b830240b3f892a6c7b9ad0186c0d7caa6e0a778c19e84b0d101818aedd0a72c8484b302a2c704b11707010a032aff0240b0f8d198a4ca87019aacc6b1b8b9c301d2f6a392e9b101a0faa4c9bb4bd9afcd67b8ff5487038731010a032afd0242e59ef2cab8a0b305d7d58187c1fb01feebacddad02d199dfd708b39a8906daaf15b13308032aeb0242df80c98ae2cdcf2ed8beef82c9b52dbff7c7c7ad06f8b3a48502bf82d5059b06032ae70242dbf1b4aaf7e49d43c89f9dfce98313f5849294b90984ccb69508b39a8907e29525a9019307030a032ae50242d2c3f68bb7a8870181bab9ed86d8db24a29ffcb08507f8b3d2c112e59ffd099fa308e71d07030a032adf0244fdb4efb5a6c59717e6a28ea582cd14d98cd2bf8b0f88f295bb0395b59b0deb070308032ac90244f3d8b6a18e9add55cedcf5fcbbed5c8bc4e0e3bb01e3a7b4a59722cebbcb05d2f302bf2103010a032ac30244f0b9cdefdbb79f69ede7d7ec9edf01a49afad9d9b93498a09b93398dd7bb13fb9703873511010a032ac10244e9fbfd8cf5f0a30191ae8dcf87c4c303ab85e6ca94e904f3bdf1d9ab06e9dbd8ab05ac9c9d68e1019f08032abd0244e09fc3f8ddc5e901d2f9d7ad80ffc115f7ae94fef76486b48b0192accd03e5d907bd3303010a032ab70246fd92dbb684a2ab1fbaebd5ee90cf0bccf3b9c4fb10b2e7a8db19f3f1832589dd18937911010a032aab0246f9e5c2da9cd2a933f48ee794a6e546d2b0c0ae9503c7bff9c96aabc71893330108032aa90247a98acddbacf39127f99197c1919d2aaaf6e2cd8f239f9dabaf0d84cefb07e29515df01cb210b0a032aa502479efbaefacab7a366d4908eb889dd33eaa4e6f4cd0ca9aed2a308afa7fd01a1f304e11508032a9f024791bcb0cef1e7bb01b8dd84d49f97c7028383b1ebfecd0388ab9efab716d4999315f8d90deb2107010a032a97024787ad91ee8fabcd01f3cfbea1d3e88b05f7c1b3dcdf933893ecd79309a5f09901eb9b03874d03010a032a910249a9d699adc1f19d0bf38ccaef938d2c9d9ae6f914d2c79503fdc309c34d0308032a8b0249e8b2d19088fed901ebf89e83c2b511c0a1afcb05bc868906d3dd450b0308032a85024be7bdb6c697a6c30a88d4b2db969901f9d5d9c2a301958fb7ad1bdde90bc73515080329e7024be09cfbeda4ecaf348cbdcee0f7f92cb3cfee8e811eada8a3e506afc7e90a8ea514a53507010a0329e3024bc6ebaeb694a0e901c782d5aadb82d101d7efe5bb89fd01aaf3a5c6d10185e0e4a701afb8f701bff30299080329d5024bb4da9bd7f68fb702b1c6c4f2fcead10189afef8ea9a11da0bbf3990bd0ab830183a72101080329cb024b9ba8cea0e5c3f103c6b2ab93fc8d8740a8f28cd0f71fac80daf11492e2e118afc508853303010a0329bd024eecfbbfe588d0f129e3f8e3e9ffe11181bbc1939510908eeef51c9ec3f50788d509950b080329b7024ee1c5e692b6dfe767879a96fbebef02f5f79ecdbb8502daadf5abed01848c8d9934d0b129b107080329b1024ff08be3befee9db66dfae81c4d7ff018fd3d6f9c1d10383ecf0dc936486b48b7ceeb339a9790b010a0329a1024fec9c949689f9e57cf4f6c8fb919b33b7a9d6ffc52ac5c1c1bb08f1f2f51197f515b13307010a03299f02518c96d58de8a5ad11f1e9b4cdc5ef11af9fda8b8d07b8b4a18d06a889a102d8f503ed21080329990251a5d988fea69ffd5fc1f5d6b9f1a102a8f58698b7e312d7b29e9b01deacc30289e101fd2103010a03298d0252e5e9d6a7a2e4b173f8d3c38cccc735fd91e5dac701ddcebeab5fa5af74ad210b080328f50252ddddc8dff2e9fd019e80989485eead01c7caaff5b4d90182e3dfd3bd2e878ac34cc7cf018e8303ed07010a0328f10252d9d7c1fc9aece301b2fda3b6edc59f0296faaa8f85a501d1bf98f6d307debad90389f5029915080328ef025488b6b2a1a8acd12997a6aadea8cd2ddaf9deacf703b3ccfee506bcc2f70289e107bd3507030a0328eb0253e3afa9befa89bb01eba7c7c3fed5a301a3d087fde1d30fcadafee70788aabb01989906cf1707010a0328d90255e9f39cb9deafaf4f98fcc3c7e7871881bbd1d9a946d5d9ecdb6095fe89018f98d534ab038717010a0328cd0255d8fecca7f590d701a5d6c0bd93f7d76ae5e8e3e1f378f4afb09901e49685bb018198ad01b0e302f317030a0328c50255c3ece891d1caa9028bc4d78ea598d507eff1cba2f8c502c3e9e2acb906f5e29e850280e1b102d1bd04e11d010a0328bb0255b2f897ffe8abd102e6a3f5da93fbb504a19ff5da89a302d8e487e7db50b0f7ab108ca903873507030a0328b30255aabdeff6f3dca5038e9692cae1dcf107edc6d5a794d10cbec5f38d810581b690bf01d4cfa503c185049b07030a0328af0258b887e7cc8ca8dd018296d1f1aab09b01a0acbe96e0b93abd92c1a927fceaad2cc59d25a902bf1d010a0328a10258aaf0d6a7ceffef01c4c2f29b98fd8360dc8ee9bbf704d3e9a7c5059b85c901fc9501a1010803289b025bb8aed9bbfbfda92dc4fee48bf39702f7f9fcd3cd0191e6a5ad018484e5189301cb1503010a0327ff025baad2d9e1e0dd9f6fedb182fae8b90bccf3b9c4fb029cfadba101abf2f501bff3330b080327f9025cafe7a5a0cbfeab1ed3aecfe4dcbf64bedffe8aaf01cead84ccdd01c1a58ad701b2d1e31bb53503010a0327f3025ca1f59aa49ed7b561cd9192a49c9d33b8cce689c706ffa9f0e706f0ed8715d5e70ab301080327ed025c9da4c1a5ba9fe3788ae7fad698b30dc3a7ddcca301aeb7d7b701a38db902990b01080327eb025c81c0abacdfd1f701f9baec9c9892b503e9dff4d7dcfd028685a8a2e101c6bfaec301abf2f502859f02eb07030a0327df025bf3cea0b0b2ab8102bcfbccf8e3dfdb02eecba782e28503cdc7fbea8b01bbc7c18f55b7e701ceab4d080327d9025beaaceeb2e9bbdd02e8b3abacfcf5fb03e8e4d785a69f018ee5a1cc9113f0b1cf149ba90deb3511010a0327d5025bc0d6cdbde1c6fb04abe4ee97c4a5c90889fbc5f3e9bf03eed7f4f8fd019790a1c502ddb3d70deb3303010a0327c3025bae93e9c2cfe8b304f9d699a1f092f312fbad87e7b1ad02d5eca99f02a59eb17f8d330b080327bb025b92afd3c9f59ac7068cf4f4bad8cbe304e6ebe6e9c6f7048b8eb8ceeb04dafcedf702e8e1db48e501a111010a0327af0262a2d4dafcb6b8d30de4e3ff8de1c90e8fa7f5fb9d0ca2e78b932fddc71ab50b030803279f02629dd3d0f5f3cdb924b8baabccfddb02d1909297d10182c9a38524bbfb078517010803279d026284ce9ed5a5b5b70194e68ec3e5d0c93dbcc28198c701fdb6aabf01aacce324bd3503080327930261ffcd94cee2ca9d01abb182f9958ae13aae8ac2c38328f1f9b1a503a8bddd60ed03870b07010a0327910261f0c9f6bb9a88cf01ee98f8aed4908d01a99ae4f6d3df01ebf4f8f3ef01ccf1cfaf5bc785059b150803278b0261e6c7e2ae94b29b0297a8e798d487ad05aaf1d4ee93cb41ab80fa9f26a4aabf0de593059b3511010a0327870261d7c4c49acbf0cd02dfe1c2b4bcb3f94ae290bcf3b31ccf91ac830880b89b70bf019301080327810261c8c1a68783aeff03a3e3d1dbee81cf2194b0f1e6d301e9b9ceef038489ab04f6c318934517010a0326fb0261a5b9dfd9afc0c904b9d1c1aaa5e0cf089babeffa89b110d1d7dcd0e103b3ccfee502b8aaa12aaf02bf03010a0326ed02619bb7cbcca9ea9504e9f0b7c7b39eb3059d84d2f0cbe51fafe3ba9746daa4f904f6c307bd3507010a0326e9026196b6c1c5e6fefb04ef91a781aabbff1692aa838be8c7328bd09ceab50ca9aed2a30788aabb0ec4a712e135150a0326e7026683bf95cacdd2c97094e288d5c0a71bbf99d380990282d0a0a565de91419d019f07080326dd0265f3d7ea99e5909b01b3ba8bbeb994db01b1e7f9af81cd63dafcbcd90d99cdc517a6bf0dd511080326d70265dece85d8d9e2b3028fcffae3dcffeb42c3bad1e6f308f8d3dca901dbcafd34ab01bb1503010a0326cf0267edba898ae5a4fd35b9e5d3bbf1ff41d9d6c488cd0cfeb2f0f707eaacd303f58d04e13503010a0326c90267e2d7b9d8a098a95ffcddafb587db03eec0d3c2c3930182e3dfd3bd57bddaa32fefdb15df01cb15010a0326c50267dda691fefdd1ff7adab69fe5c2bd0a8be2ade28309fcf4ffc706ca93e504b69708853303010a0326c302699bcbd98edfc3ad25e493d4e386fd0582a19fdaa7138de9e158cb0387330b03010a0326b70269809b9c99c8cedf0197ca86e3c195f101b2c2dde1b1a117de96afbf0497f5a9049ffd01cb01080326ad0268efe4c4b9d4bbfd01ddbe99dd8bbfdd49edc58cdfb13a99a18fa511b992d324d78718937711010a0326a70268c9baa2af9ae5c302f8e081f0b7bac706bfebf2bf83ad0489adb1b5a948afd9d70589a903e317080326990268a8ccf2efb2bfff04889dcbfaaeecf1019dddc5baeddf0edf88f7d30ce984d505c1d108e7330803268d026cb8c0f585d5e5f72dd5ccfcb4abc346ebf4b6f1f505ebdabdf302c686cd2aaf450308032687026ccea9dcd9b2d2997084d2f6899ba71292b2f3b3ab07debad90188d5210701080325fd0202f900003e8400
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have blk75 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨277,1,false⟩],279,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 8125 0x3fcb0243eec4909bacf7f50191b092e7b8c0cb02fbe184dccabb03f4d6b7b4b506be8383e1129ed5c72096d772d957170a033fbb02459bea86dfa2f9b509deedb7cac0e50ae6aac8f8e731f8b7d313eab90dd5070108033fb5024595a3e2b88c8daf32aeaceeede49f618ceee4ea871a8abbabab1894a5c31ac7ef34ab01fd03010a033faf02458aaed0cc90d9a577d6fad89ccadd22b784bf998f21baebb79f4796cab965de91059b3508033fa5024581d0f5c2c7c99d01aeecb8b896f6e31599e4d38ba301a89f9fb30bf8c91ed7350b03010a033f9d0244fda287fde3819901c7f8b4d8c0babb02ccb68fc4d2c96894cd8fc73ba6f3f7059dc503870b08033f990244fb8ad19bb0dd9701d89adf9bb0ade90ce4d8b9e4c50fa583f1d718b5d5b10f8da106bf0108033f970244f4c4acf499f19101feabbc86f0c2cf0394ed91afa5e30d9eaac692ef0bdab480cd3697e10cd15717030a033f910244e7b7e4a5ec998502d3808aff9c83af0199ab8da78eb91ce0c295a708fbd2dd0a8ea5571d08033f850247cfc4a9c080eda725a7b2a8d3dd8359dd8cf1c8bb6c81a9cc8f188ff39d02c49f03873507030a033efb0247c8dad7c7eb90894ec9c5b1e0ed910180a3a9c8df8501bc83d99cab04ad83e8e916ebab14a54d17030a033ef50248e8edc1d49f969342bde5a2ca9b01b8f1e1f302e1f9bd02c49f09c30b0308033ee70248e1f386d0fdbcd50186b2929ad2ddbf3e9cef988db36f9cb7f2977abadd8d53def301b8f302bf11010a033ed10249f1f7cbb7acbeb719c3b0eaebe5eb08f1eba881f513a4b4a3e705bdd78b04b69701e70b03010a033ecb0249efc9acf6dbfdad27b8aa8dd69bcb0cd9e1c88da319e290898f06a889a106a2ef15b11d07030a033ec90249dcd7b8f1d7f4dd0196e1b69fa090e52aa49af8c8ab5ad3e99305e6a313c30b0108033eb90249b9a1efa8a0a4c702e7dbe3e28b979942a487d491ab01e69d95e0e72fe6a1c36f9d972aaf01bb08033e9b024cdac6faaabbcd9b0cb9aca28c88ab6e828f9adb1ba0f6c7419d15030108033e8f024cd88ae9d7fbceb11abad79d9bf7cb069c96f6d2d1748ad1b561b29721cd02951707010a033e8d024cc9a285e8fbd5b56eb8c1abfbb5ab30c4c6d6c59709a5a3dcfd0a95c1bf60ed570b08033e81024cc4a9e4c3fbd7e1018af583bbccf7f501b99d87afa3069c8cdabd2f86cb1ff1070108033dfd024cbcf5b2ccbbdba301b0e7ecc3b0afa1049ab4d5cdcbff089bfbaed3f11385dfadd917a9d88d2096d77f8d01cb2103010c033df7024cb384f082bbdffb01eca1eaf68584f90182cd92e5a7e17f9fd3f6ab2f81918d1fe1e531a34503010a033def024eb5bdc8e898e9c7308cdff3be8b9d1fb3f1bfc3ad0295ead6eb01a691eb0196a7350308033de3024eadeed1c6a1fbf958ea81c1b1b8b301f0a2aa98e2f344c2b4e5d334e2dbfb2b888f1dbd7907010a033ddd024e9781ebe0bdb38f01d9b8aa82ce97992ea2e9fb94a314aa80a2b501b9f78901daaf04c71708033dcb024e91f7f1c9ee94db01edbab48ddac3a108c2eea9b1c69f08c9ca82bffd01dbc980cd01a6d101bb1d08033dc7024e8fb2f4bec6c5c10280e39ebcafa4ff03acb0c3a2e2cb05e48fe88edb6db6a2b7028e908103fdc312e145030a033dc5024e8aa8faa7f7a78d02a0a1a8cf87bc9d1383dbeee38f1490d0a0c707f1edcf1df8c701cb2108033dc10250c283f5a484a5b50bb88faab082f10191e0b4f4e901eab7c3419d790b0308033dbb0250afd8ab8fe5d0e36eb8c1abfbb5ab36a2829cacb508818e9d8912d092ed07ceb90dd50b07010a033dad02509ffc9090ddd1af01c1e7e3a9afd3d302a2ad82b799b52cf1e5a0e52cbd9cf30186a0eb03afb701fd11030a033da10250909ff591d5d1fb0292b4d490ae898706ecb1cbef93ef0588ece69491018aebc0d33994d9059b5707030a033d950252b48ab6c1a6a88b1892c591d0c7c708df83fe8cbb05cde5e0c906a889a101bff3330108033d8f0252abfef389afdeed41d5b3cb81dbcf01accb9ed3e1c504c8caa5b4fb01b2dbd5cf04bfd907bd3108033d8902528bd0e5a9d5b9f501eaeed38fae98e703bec7f0ddc2a906a3d3f9e5f50685b4f0d30190a1f904f6c309c315010a033cf10252869eb8af86b3e10286dac1b99999e9049ffda0f1918345a09991fb08fbd2dd03f58d04e13511010a033ced0251dde4e797b5c5cb03daf0fe92c993ed069df7db87f9db04a8ccd5d5ed39eab3a103c8cb310108033ccf0251db8bd0da8e82c103e9e8f5d6b0ceb305c69eb0f3fd9f07e783e6e69303bd99e5dd198bf115df01bb0b010a033ccd0251d5d9a3dfbefcad0486e59bd7beeedd0593c1cfb686b105e0c1dfcbbd08bcb5917a8f790108033cc90251c5c29cefd1e9f104e19aaafabfd7c53acb85c9b6a705e4b2d0b506ca93e506a0d7210b08033cbd0256caf080fffeeef92d8d8cdf85a09d23c8f0e5a88942929187d319ebf5fd06d6e917e7019f08033caf0256c591d2b19ed89d4a80bfade9909f2495b39ce68704969a87b701b2d1e32aaf02bf0b08033cab0256bcc48cbb8eb6937499e4bad4fc8d01b7cbd3d885d74a98debb8d0cd9b9c704ec8d03e30b03010a033ca50257fd96dec6cb94c10687d3cef5c0d501d4dad6b0f51fd4adbd1beed521cd350b03010a033c970257f7aa9e8c98c9a52386d5b7eda8f504a2bf93d09703b7aad5cd03c1da8705fe8103ed3308033c930257ebd19d97b3b2ed5cf68bf0a9d79518908fc5f6c904fee29d8b048abbd304f6c3049b0b03010a033c8b0258d7e9999685e59107fec5bbe9ec950ce4f6afe1f10cfeb2f0f701c386d303d2d306cf0b08033c870258cefb8695dfada7338de8edd6cce34ac3dae6a1bf78afd3ddb17ef585933aac9721cd1108033c810258c392ecead6e2ef6cf4cde6cdf8bb76e5d4a2b0ed30b987b5870ad5aec504b69705f70108033bf90258bd9ee09592bdd30189d2b4b7b6989d01a2bec5d3e7cd0ff8a3c8e70ceabeb902949702f30308033bf502589fdaa0e9bd83c70299f3ecb999c6d302adfbbe8dd69501b5f4d5b8f127f89f8710bef113ed3507010a033be1025896ec8de996cbdd02c5baa7b5a5b58302b5b6d984f8a101ae81fb8ed348bcf0c94fbacf5fd37708033bdb025890f88193d2a6c102e3e6aba0f5a6830191cdd483cfc502b198ae83b301ce9beedb01b6a6e10289e104c70b030a033bd7025bc1dbeab88a86e91ca7b2a89fb68b0e9383ddcddb0fd094c5ff0bc4e99960ed350108033bc5025bac99bca58891c3018380c0f2c885f101c29b91d3cf2e878ac307ccdd35150108033bb7025ba686c1b1f5a6ef019ddbfcc1f2d7fd02ccf7d8b3cc8d019cb58698b50dc4dca30ea8fb09c35708033bb3025b93cdd0d8bce6f301f7b9f1bcdda48568b3cb82bac313b4aafd9104b4e4b505cdbf0deb170b010a033ba7025d91cd87a9baaba105ea948c9deef903b684919aff75d4848f44ffc501df9702bf0708033ba5025d8896cd83c0f3d331ea908bf497c319c7dedaddf709869f84cb5bd7db1cc9330b03010a033b9f025cfee092ddc7bc855d8addb999fba9018f87beccf7e911dcb2c1e908afa7fd018e8303872107030a033b99025cf8bbebeef6c1d17a94a1b69ba4dd01bdc7f0a0cef101c5f9e381df58d9beef26cbb717e7019f08033b95025ead9ee3e280bd9b0ca6ce97b0f3cb09a0a3f881ff54f4f1ad04bfd905f7210b03010a033b89025eaa85ef99cfe5951ad8c1a28ba6f33ac6f1e3858524d4aecfa907b583bf039db1571108033b87025e9a89a8afdcacf764efd7efa8d1c314e6c2ee9dd32394b2f7d10682a49307bcd3059b1703010a033afd025e96f0b3e7abd4f173dbd1f9eb8cc30cc78eae8c9d069d9dd6a306ca93e505b2ab07bd3508033afb025e8da5d68e99ccdf019cb7acabb3eedb03d7e9bb96d39d03c29b88e39348bcf0c90ee3c913ed0108033af5025e86f3ecfdb89cd301baa5fbb9f5f2c303b3ca8aa8dde50ec49ac9a74a889101c7ff03872107010a033af1025dfa909adbf5bcbb01f5b798878cecab03afb7c08dace17ba0acdfa31ed199dd37cda14ddb0b03010a033ae9025df0c5bd82e3b4a902a580e7e8f6c5bd1197c7e1c6d504e8e5dbcf0ba8f6a90294970ab34503010a033ae3025de6fadfa9d1ac9702cc9ad5ce86e6f505a195b2edbfbf5284f6ecbd3cccf9ff49bb83059b1508033add025dd6fe98bfddf3f90396d2f6b7d1cea304d18088f490ff09f9b0d68e9702aeb2fdb530d3fd3dd15717030a033ad30260e9aff7b3ee82bf36c6def6b2b6a75fcecfbed1c30aba82b09907fe86b30788d507bd0b03010a033acb0261a2bec8c3c0eca936bdb785de84d501cd9ef684a4c501fe9eaff8e950e6d0a337a7b942d52103010a033ac102619f94fbceb090d746b1c89fddfb934ec9ecacaec558979992b75487d9ed189c8b1dbd570b010a033abf0261959894eefdfde172da8e82daf0d10182bc808fe8c162fbbcf1ef1da7b59f2da7e303870708033ab902618ec4fb84dcc6bd018fb384febeb2df028ff4b6c2d1c902dfd3d9b6d12bbb81a90c9aa13ab501a111030a033ab50260f0cec6e6c68ddb02978fbdf7b0b5df4bcdfa8f8caf14abfde2af0485c8b909b3dd02950308033aa30260eda4f9f1b5b28902a2b7e3c7a6f0bf0495f289b7f8fd01dfe3e7ba8578fabc811e91e924e52107010a033aa10260e3a89392839f9302d0cba4c1d0ab9902dcabdaaba59b04a6bd88d3dd01f8fef8db14cdff05f7350b010a033a9b0263de84c4adf2f1933eb8bfe78c96cf02b1b588d9ccb704e58cf1ba9508df8bbb05cdbf570b07010a033a890263c2c79186a7f9e301b7aaa6d4d4fedb01d5a5c7cde0f10189d1a1a79776c58985018e8aef018e83059b17030a0339f90263b8a08de7bbed8101dfad83c9a7e59506d7c99ffcaccb02e7bce6befd01a2bfd0cd3fe5817a8f029515010a0339f3026399ab848af7c6db02eaf0c4b5839cfb02a6adf798a5fd04ddc3b7cdf10284fdbbd111ddd9548702bf0b030a0339e10266f4d8d7b4e1c8d91cc3acfea6f5a329b4a1d18c970bbd97d6ad0283c48b02bf0701080339c90266d4c28bfe9fdaa701a3fbacd28effe101a6f3d9d8ccdf29f1e397874796cab9079ccd17e701fd15010a0339b70266d0f8bcbfa6ce8501b188e58dee909903acb0c3a2e2cb01c9a3cf959104c4c6b2a901bd878747b50b080339b50266b4abc0c7ddebf502abcf8d97f2ffd90287c0bead9eb301d8a4a286db02e7c4ccc708b39a89049e81019307030a0339a50266b0e1f188e4dfd302b895dfc4c4ae8b04d5ced587d8a50192b5f6b1eb70eaa6df0ceebd01bb01080339a302669ef1e3ce87a2a9038482d7bdd486f104c3c9979ffded0b9c8e90b59f0b8d8bef109bff21cd4d03010a033999026689b886d4b0d8dd03e0ffc88acde1ff02caa5def9e2b162aadcd7855d98c8bb48dbd11dbd3507030a03398d026685eeb795b7ccbb03f2ae98c0ae8e9730c4c6d6c5970cbd9aa69d03d9d9a508aaf103e3170803398b0265f3fea9dada8f9104bea1deb58ce9a921dcd6f4b4f329acf5eef53ceef5d503afb704b1170b010a0339810265dafafda28ab9a305a0ffa4aedaf2a707c8e6cef0c2d90985f8febdd358f39f8d0b94f70deb01080338f3026c9283c2f095b59b1f9d89c0888ac50a89b2f2c8a902e7c4ccc71efba1059b1d01080338d5026c86c9ea88f8af814da7b5eeb5eb9518e795d69dbf2cfffcc4bf02f6d2e102c49f09c33511010a0338cf026bfef8d9c48fd5c56b80bdf986c29301a5c4cca6d69d69ddd8828d56e4b5e505a5fb01a10b07010a0338cb026bf3bf80dcf2cfab01969092da83fb8b04afac98e2f6e162aadcd78508ced1ff2aaf350b080338c5026be49cdfd3a19cb301d7d6e686c0d4fb35f19adfb2f10fd094c5ff1ab4e9b50394d70c814507030a0338bd026db8d8928e87bff33cd2b1f9b4d69572fef08a99a37190f49ec349d8e5c705b2ab078501080338b3026dad85e89bb5a0ed6ac7e0c2d9f1a501ace9f4ace8eb03ddb4be8efd109fcdcd05cdbf0fd103080338ad026da99584f599ebeb7ad7c2caeaa7d95bf8cc99a5a3199c80f78d0682a49372d9059b5703010a0338ab026da1b3bea8e381e70195c0bebed0f5c904e6ebe6e9c6f70382e0b0a3fb2cbd9cf3019af5a707bd4d07010a0338a7026d869e879da38ed90286b4b9c6f1d3f91599e4d38ba3119cfdf19117cda8a502949708d91708033899026f878f8eb5bbbda327fec4a08c98cb39c8aa8088b52cb88995a50addbeb10d8a932ea901e707030a033893026ef3abb4b3dbd5b975a8c7a7c8d8c168b0e4c98cbb08f1bdb49b0497f5a903fdc302bf1708033889026fc985eae3e9acbf0187f5ecbcd7eae55e9bd4beca8701d4dad6b0f533b2c8fb01d1cbf114a53507010a0337f7026fb98b8faf82ccf701c5e4ecf8f1dded0194b4c0c5cef501b9a2d0bed302d199aaa704bf8ef529c14d07010a0337ef026f8d99d3fde8869102eb83bfc280c39b079cb3b3a4e08f4ae5f396ad04f8f69d01eb9b01fd15080337d9026f899afd90ceae9f02fed3c4f3d69df50393d7f2c6b39502bdd881a6d703a68db1cf03d2d310897907030a0337d7026efd9ef8c981a6c903a2df8c91b0ddf10dcadbc5dff9c71bd2a192f3eb03f4ebd89b03f2b5c10183a733080337d10272aae0c786b9a6bf48adac8291c4e915f0c1df929709f4c6c889059b85c905c1d105f731080337c502729eb3c490a9f08d7788fbc2c9aeb146f7be988fa311dcb2c1e91bcbccc30e8ad513ed210b030a0337bf02739f9dd8f08fdff97ed8c6fcf09cf70387a1d8dab8e304f3c595b7c10290cf9fc701f2b1f739a902bf11030a0337a702738ab2b6e7e9fcc301cef5e8e08e89cb01cea29da78a9762aadcd7857ffac7c545bbbd01848b03ed15010a03379d0272f1b1daddefebcf02acc0a6fccb838902c3cae4dad9c7018fa0aac0a53aeed6a51b818121cd5711030a0337910272d49bc4d2a1ad9d039699dbc5f2e0a507869bcaf58791059db79dd8a503a180c7e331bcd338a335080337830272cbf0d0cef8d2a103bcbdcc91f4928127ccc6e0e5cf05c1d5fabd39c4f74ddb02f30b080336ff0272b2eff4c4fec1ad0494c78debb7d68306d9edd7febb8d04b4e3c286a50187bfc0ad34d0b1170b03010a0336f30276dfe3f3f0bdf5a31c99cc9ac8e4994286f294d2bb03cfafdfb703a8bddd351501080336eb0276d2e4e4d4dcc9ad4bf6e0efdfd3c3439ce8f0f6ff43b6b0a9cd318c869d10bef10deb7915070a0336e50276b8e6c69d99f1c101a8d7c4c58ca98d0397f5e3d68dbf08dbe4f1d687748ad1b50ec4a70cd15717030a0336d90276b091e6e083d49d01c9928cffd6a4a302ceaedbb6a8af01caa69df3c902e9adf4cf02adb8e90289e1059b330b0a0336d50276a392d7c4a2a8a701f584fea1e6e5c506b8fbff968ea502f4f9bbc8ab04b2ace19b01888ef102c49f3303010a0336cf027691e998c9f5eddf02b4cdf3b8aee88f06c28d978ee1a104d5dae1f1e179b5caa54fd9dd2aaf01cb21010a0336c7027684ea89ae94c1e902eaf0c4b5839cfb02fcae8fdfd5019efcddbf02fba6a701fc9502bf0b03010a0336c10275f7eafa92b395f30399f687c695ab9b5b979de7a6bf018d87c1cfb17a9082c526cbb703ed0b03010a0336bb0275ef969ad59cf8cf03b7f7d2d5f59ac902c1c480beee850387da999bc72098bb9329ded302950b03010a0336b70275e2978bb9bbccd903e3b6ecfb908be506e08abfaef5a10491a8a8d6bd4ec7a683489fcd15df019303010a0336b10275ddecdbdaf0be8703f78281e9f4a7d1038dd7cdfcfe9f28eb95e5cb04b5aadd089c9108852107010a0336af0275c898ed81f8f4ed04c0cd8f85d3beed08fbdfcdd0f5dd0fea998fbae505fdfbf1810994f89502bef1049b0b010a0336a50275c3eebda3ade69b04d5b4b8faf7d3c50498f799e3d7e7279e97b9b936959aef0ca5f71cc917080336a3027baab1a8a4c9c4b92082d991bc8ffd66bca8d7cacd20feee92c507f5d3e52286eb03e30b03010a033685027b9cd8c58ceb9cdb4ea2a7eda8ed9302f6ded8e6e9fb08e9c6c1daa7058cabfb9d0580f1a31cc9570b030a0335ff027b93c882fd81d7c770f3d0ebf889a353c3a8f6d0f334d1d99a8175a1b4f502f9dd0cd1571d010a0335fb027b81a6feddaecd9f01b19bb3d0ea9e8f77a5fc8cbdf318fdc8a7fb0d84cefb04bfd907bd3503010a0335f3027adce4f69e88b8cf02b0989bc5c885cb039185ddacd3a5239f9dabaf0ce984d504e4b301bb15080335e3027ac1b3afeecbe993039485af948389b71592e0e3ee9d13bddd8724d78721cd5715080335d7027abceb8ee6d786c90394f9efcbef98f30f9ad2a8e4a18918d3f28bfbd316b6e48ffb09f9a68503d2d30ab30b010a0335d5027aaf92abcef8deeb03d4dfa6d5fe8fb506c2a8bb89930284fdbbd16e859558cb05f7350b030a0335cf027aa1b9c8b79ab78d048084a1fbd887a5059493f3d5b4fb05f1d186c78b029ddeaec902f6cb9901a6d1049b0b010a0335c90279fcf7bff7f4a2bd04f893a7dfccd6d50dfbaffe99f3cf268da4d8a7e916cffbdf990682a49304f6c31089210b03010c0335b90279ead6bbd8a1989505c2d09daad597bf04add9dee9d2bb02a980bac2c704c8c8d29501dbcafd1cc931080335b10279e1c5f9c8b7d38105dcf9c2e987a3830aab9695d7c191019feea4a6ad24fa85f50ec4a706cf210b010a0335ad0279dcfdd8c0c2f0b705dcde85eee8d7a51ab6e588bbfed923c8f0e5a8892fa7a2f6d320f084d5649edd01bcdd01a1150a0335ab0279d3ed96b0d9aba30693b3a1dc9ca891049afc89b28fa30ffdbbfbcfbb1cc8b4e6a904eebb930394d70deb330b0a0335a70279a69acbe1c9d1bf07b6cae2d6fa87cd02cf98cd8e8ba762fd999e9702f4afcd328d01e71703010a03359302798fb1a6ba81e4cd0883a9f0d9c6dec106cb9d94f1c0f903e297bbf4d501b8f1e1f302f3bf0fd1330803358902798ae985b28d8283088db99282878d8f0ccc95c491eff506aebdf58dc705d89495fb01bd878748e50387351d0a0335870278f3ffe08ac5959108e3978985dc9d9707d1ffd8affe8765ddba81913ca6bdf944ffc57a8f04e10b010a0334fd0278efb7bf82d0b2c708f7ac8eabfe97e103ccb886f084e3048eeb81cae703f6a8d2e703918c910cd13307010a0334fb020182b6f4c884f49b930ffcf3dbd8d983179b9c9ea18b0ad3feeab101a1b2ed12e13501080334eb020182b1fcce89b4cda120c9e3d5f0c3e30cd9e1c88da31ef2f2ca8d35929edf1bb3db21cd019303010a0334e9020181f6dd96bfb9a6c901e39ceba98bcdfd03d6c0fcaed2df01d4e8fa808901af99a3d92096d77a8f01a111030a0334d1020181eceda2c8ba8ae502869eb0f5c0ef9301d889a3bf9ead03cce3c2fdcd01e690a0d31e91e960ed03ed11010a0334cd020181caa5cce7fce9c702f28a97e499f2a109bbdcad9ccd9705e48fe88edb06c28afacf0194eed5328d01e70b010a0334bf020181b1cdeafebee48d03ca9cfbf0a390b703f7e6ef8f8db303caa083dbb701c19197d53fe58172b135080334b5020181a2e5fd8bfffab703fc8088d9ede9ff03dabd9ae3c59305b0dfd6dcc701a493f6b11197f52107080334af0201819dee8390c0acc5048fadfdb7d48ab574a29bc7eab31b93e1f2a723d88ac538cb9942d5450b030a0334ad0201818596a1a782a78b04e088ff9ab8abf902e4e893facfe101a3b4a1daad0581e5fd01bff301a1170b010a0334a3020181809ea7abc2d99904ea8dbaa4c4f29d0995e58a8faaa90eaaa599f3a704a4b5acc501f3b8ab02eead1707010a0334a1020180e7c6c5c284d3df05bffffbfeccb6e905fe82a3e6c3eb1f9aecfb9919b59fb30db9f7108901a10b030a033497020180d8ded7cfc5ea8905f1bdfd9bc6bb8f0687d3cef5c0d51692affdc311b992d302f1cf14a52107030a03349102018792fcb6bf9cf0ed02e6e8e0f0949756a1c6bff525fba8d72bf48929c1571503010a0334850201878de3caa093cbdb13b4958184eca516caaabbb6e315b1f1e59301b5f39301daaf02bf0b03010a033483020186fe9985c2f7dca545e69893bdbea10ee886b3d78314d7dfcec10fad83c10e8ad51dbd1d080333fd020186d4d2a3caadb39501c8839ad898e78b048ca3b498a7c10181caf5e9d95ab49bcb0cdff704c717080333ed020186a5f2d5b2d9e4f302dee89beedfefe304a7859fc793eb0a95c1bf12baab1ed73301080333db02018980f1a4daea83af4cfcdc8b9fdbbd5394b0a7cb9518ba8acbf504f8f69d01a6d13307080333cf020188ebd3a5e4fbe1a70190e0f9fbc5e49f36f6e79aeb973b90b6c1ad57f9ed8901b1fd8b15df7917010a0333c702018ae1b9e1aec3fefb03d0c9ad9ce5d939f9a1a28d2bbb81a915a4f91dbd170b07010a0333b502018ad6d3f6acd8ebbf25a6a493dae38925d2adbda8f50ab7cdb1970994f89503d2d3078521080333b102018ac6bb95e9f88ea557cbdbc696ecc178a4f6aaeed33c8fd095a33d99d09d39c4f72ea93507010a0333ab02018ac188a0a982c4c769ace5c989fff11593a2d1fbdd02f3ffd7990280e1b160ed770b03010a0333a902018ab0efbfe6a1e7ad019ba5f0c2a8b7af0194b4c0c5cef512dcf783fd09ddebcd01bff3059b1d080333a302018a95f0f4a1d5f6d701eff786e4d8dd9501b6cdebbfd0d31cc8b4e6a908c6d9c9079ccd17e701bb11010a03339902018a90bdfee0e0acf901ff938691849c890396b39b93dcd701f68ee4c5b73d99d09d7ceeb308854503010a03339702018a85d893def599bd02a1abc181a1f7fb02f794e0c7ffbb03d6feb6cf9748bcf0c92589dd07bd3503010a033393020189d58df296d381ef03b4f1c4b5ba8ff50894c389debc8109d9d8f8dcb12895e9e71197f50deb2103010a033381020189bfc29c92fcdaf703fae8e0d2f8b1df069c8ae6e1e3876fdda3b1bf0188f9c8b32096d717e701cb17030a0332f902018eb9cbf7fca1f6ff34bc9b84b7f0fb1e9c98d7d8fb12e1e0aea710e7b7b93ba9d9309b5715010a0332db02018edfd0e2f185a9c9489c92cdacc5bd2eb58697b8a705ba9eb78355b7e702e2b74d07080332d102018ec989ecd980ca81018da29088a0d9f719b7cfacc8bf2096f9b2dd13e5d3b51bb3db32c92103010a0332c902018ebde6b1ccfe9a9d01afddf8f0cfd3a11692e8858fa529df9fa1c304d686d104ccb115df01e715070a0332c50202f100003fba00
      (by decide) ⟨139, rfl⟩ (by decide +kernel)
  have blk76 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,true⟩],271,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk65 (.cons blk66 (.cons blk67 (.cons blk68 (.cons blk69 (.cons blk70 (.cons blk71 (.cons blk72 (.cons blk73 (.cons blk74 (.cons blk75 (.nil))))))))))))
      400 565 0x9b50201e5ebbaa1a1a6c7019bd2aef9f29f31c494e4b323cd98890ff1f108e70301080309b10205aeaa8d89bcd2eb098bd5e2f7adf903c3f6ceddab01f0d09af91e91e90deb01a111080309a9020888eca484d4f5d10ae8cca3a38ff109dbe0f8c8a30c988cf1cd07debad924bd03870b080309a3020aeea8bfe7c081e901dafff4b498a3489d8cdee104c698fb15df01cb11030803099d020ec695f4b897ae996ddd808adf94ef4f82d696c4bf35c1bec9d705d48ef904ccb109951d080309930212f68cdfa5aec38d0eca84e0dfd9f11d98b382aab91abdf9e3d704fdd29942d50b030803098b0217c1e4b4b1e99cf107cbd5abb4bc9b02b0e0eed1ad019fdcfed97c8fef13c31703080309810218b2b1f0ccffd5f90b87cab9b2e3a505baeb8ffdf733ffa4ef1c98a159bb01bb07080308ff02110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b200
      (by decide) ⟨135, rfl⟩ (by decide +kernel)
  have blk77 : (⟨[⟨3,1,true⟩,⟨7,7,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨53,1,false⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 488 0x4a70201000003f30201000000000003a902010000039f0201000000000000000000000002c30201000002bb0201000002b70201000000000002a702010000000000000000028f02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ff0201000002e50201000002dd0201000000000000000002af0201000000000002930201000002810201000000000000000001f502010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e90201000000000005af0201000005810201000003eb0201000003d70201000003a50201000000000002eb0201000000000000000000000000000000000000000000000001fb020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e500
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
  have blk78 : (⟨[⟨3,1,true⟩,⟨7,7,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk77 (.nil))
      400 482 0xba10201e4e8f2bde0b2ed0190a3eff4bfa716a08df0cb1ff6cfdf03d2d301a10b01080302000008b10201000006970201000005db0201000000000004850201000000000000000003870226efa7df82c48d78a6e5cbd0e575f780bae91efba107bd350b01080302000002e90201000000000002cb0201000002af0201000000000002a102010000029d0201000002870201000001f7020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e30201000005e70201000005c70245dd92b9f8c9973cf4e7e7dec70dddf696c104f0dcc705aaff0dd507010803020000000000000000000000048d0201000003c902010000000000038d0201000003870201000000000002ed0201000002e90201000002d50201000000000002c10201000002b90201000000000002af02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003df00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
  have blk79 : (⟨[⟨3,1,true⟩,⟨7,7,true⟩,⟨11,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],225,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 418 0xabf0201000009e50201000008ed0201000008d70201000008b10201000007fd0201000007c302010000079b0201000006f90201eef5e0e2f58c8301b9a99cbdcf9d74ea9182d930ea98cb11ddd93e97770b080302000006e30201000006c70201000006a30201000000000005f70201000005d70201000005d10201000005b50201000005b102010000000000059902010000058b0201000004fb0201000000000004f10201000004e90201000004d50201000000000000000004b90201000000000004ad02010000049f02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa0f7b9f3dc98c505e4aac5eef69f070300890000039f00
      (by decide) ⟨112, rfl⟩ (by decide +kernel)
  have blk80 : (⟨[⟨3,1,true⟩,⟨7,8,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,true⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 2209 0x482f70258e086c9f1c903e7e3d6baa328bcc3b7109bff0deb770b0308030482eb0201ecb89884efe706f1e4a1e4ed09efdb88ab05a7b3f30b8d35110108030482d90202dad288f8acfb0de7abecd4eb23cc86ced70185e5f102eead07bd330708030482cb0203eca4928996b502c389bff4dd1db0e5993e82e902d70706030482bb0204b097bca4f69901d4ec8893f72cced0971ddfeb1ff135070308030482b30204caf5c284989d08b9cca9b8ef14b39adf29ded301fd210b0308030482af0204e2edbebf868501a192eaf0fd01f7d4f7bd018484e511b901a106030482ad0204eccea6f5d2cb29b390cfc4d53385afbcf501edc7970a91c304c7030108030482a70205a49398febfd313dbdce0da830881f0bee114f7ecb115d5e708e7210b08030482a30206c98cffe1bd8705cfa9cea3c506beed96bd02f583e9079ccd0deb571508030482910207def7e8d2baa3179bddab858d1c97a1edcb13add2ab60ed01cb06030481fd0208d58f8ebfed8d05dac4adc7a10e85fd9bab01b38af502ddc135110108030481f10209c58b88899fbf1beedce5fa8308aad793c10298dbf704ecc70c81330108030481e1020bd98d8ff1dbff03a894a4b0f535d7fa8d04ccb107bd3306030481c3020be3d5ae95df9b09bdf7c4a9a903cfafdfb70bd0afb3109bff60ed150708030481c1020c93c3d1ad89e52dadf183c1a30becb0bd9314b39adf30d3fd39a901f90108030481b7020c93bdc9e0bcdf3dddc1eae1f343c3d0caad1ba0f6c70188d503870b0108030481b5020cf2ed8b9dbbe933efa7d19d3d99d09d4f97dd68b3170b0108030481b1020cf2d9e5cfcb9331b397c8d18d01b7dade88d354d89b85489fcd01a487059b2107030a030481ab020dc8f5edd38bbb0ef2e68defd94e81c6891ddfeb018e83059b210708030481a5020ddd81a7a7efab0bc59fecc4e503fdd5edc703f9dd9b15e4f709c3350108030481a3020ec1e1cf85c9f10b8b87baa6fb25da8082db0284978d0898c321a715070803048197020f83d9cef8dce71d82a1aacc911cfaaec0e90ac293ad12c3ab21cd3503080304818d0210918ce386afb53487ecfe819903a7d794ddaf09d2e6f8ab5a85ab018e83049b1508030480f9021090f4cf8df6876899b6c7a8d901dab38ffdff01b6c4f6e519c2c56db705f70b08030480f302118c84f1aeacd10feaabb3eab53cc290bfcf5af89fe703c9c7c37a8f03874d07010a030480ef021290e19eaba0c372b1a080c701f6f2dab107a8c99719c2c542d501f91108030480e1021296be9696aedd1cb4a1b3a1ef25d5decac90e9da1db2b9d8f60ed03872107030a030480dd0212f1a3d19790a726abd3acb09710d1cbc0d90fb1f88703919f0a9d350708030480d10213d3d1b5b7abad0785fbbec5a90dc3fad5892c92a4db21f7f10195e501cb0b08030480c90213f4e0a2e9c9ef38fc879fcbe56dffb6e28301b6b2b5f903f9dd9b1484bb08851707010a030480bf0213f4a4cbf4daa3019eb982898fcb35fea6d1f701aca9f301ffab0995170b07010a030480b30215c487a782f8f101ad83d59ea30396bec18701a594872dc71506030480ad0215c3fcc5f8a9c7128599ebd2ab16f792ac8d129dc3ed2096d74ddb02f30108030480ab0216d7eae5ebd3fb04b19abecb8f079eaceaa50298dbf70898c31dbd7715080304809b0216d7c8e3f188b533fdd9ecdfb502ffc488f2e7019286f8f301edc7970696b915b3019f07010a030480950217b7a7fbf8b8cd09bad2def1a708b99a89ab02d4cbeb04ecc707bd1507080304808f0217c8e589c4dae138f5eab8ebfd02958cd7f3a725b5c5cb21bee515b303ed2103010a030480870217c8cdc188f08558a1ff858dd104c2f38693df3fcce9fb01bcb4851ab5350308030480830218b188c0c4cd890588978ad8bd03bd99e5dd06ac81cb6db708e7170b07010a030480810219aad5d6d6b0bf11a8d7b1c4db1fe1caaa8742998dd16e85951ab51703080303fff10219aac980fc83e121d196d9d5e76493fea5c701cdd5c4af288d9134ab571503010a0303ffef021ac5d9a4e8c78b3fd481e1c7f17f82a8eb32b2810fd1771501080303ffd9021c82d0bac2ecb918e88cc999e95eedab93ab02cff6c8f10d93ff05f74501080303ffc7021dccedb4dae9f34ab3f6f797f52bd8acbce1488ff5f539b8d101e8a5571703010a0303ffa9021dccdecbe1e4fd58929183969d03be939ba7a503b7cee10a91c30c815303080303ffa7021ee6e3d98f9ded15acdfda95c904fcc9ded168fdc91dbd11060303ff9d021fa2bc8daee2e14da5be86a88501d9d285838b03a2a7c2af06dbcbcb29f2872dc701e707030a0303ff8f021ff29bf6dcb89720aedbf0ed9135fea6d1f742998dd101c3d39b07ceb908e71d07030a0303ff8b021ff1ec80b8e2b953a6e3a38f89129ccaca9b098afced109bff06c10301080303ff85021ff1bc8a958cdb0182f2a0b5d5bf0397adaf98df03a29ab69f03f9dd9b1bf8f97f8d11080303feff0221dbb0b19bc8fb11a4ad8bb9db1ceaab85fd45d0c1a952b5b70195e501bb03080303fef10221dacb82e2d8f7759fcad9badd01c9e3cec7a705b999f3eb0e9da1db06f9db03872107030a0303fee50221d9f6c6ddfbc901ca96d7dde7c10192acf7e3fd6fecd0b502eead059b1d11080303fedb0221d980a5f0f8ef02bdffe1c1f8f903c4f181fde504cdd5a49505deeeff04ecc72aaf01e7080303fecd0224a8e5efd98f9d12d7bec782ef4edddf95ff0cfef2a160c4852dc701e707080303fec90224d98cd78ea8d901bbb7e3c789e301b7dade88d37da2c7c901a691eb5fd35301080303feaf022698c2a7e1a9971eca88dca19933a4c094bf0ce984d506f9db09c3210b03010a0303feab0226ba8df4e4cbdf6ec1cacb99f70495aaa0a8cd0483a9b49d05ac9c9d138ec709c33303010a0303fe9d0227d5f28ecea2f757f7cafaafdf0588978ad8bd01b683ce950393bdcd11c5bb42d501a117010a0303fe8d0228dae1c8f9a2b10a97fc9aa1af1ce4adae9b73eb839901b38af506d6e914a5570b010a0303fe87027b0000119e00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
  have blk81 : (⟨[⟨3,1,true⟩,⟨7,8,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨53,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk80 (.nil))
      400 471 0xdab0201000007f30201000000000000000000000003ed0201000000000000000002990201000002910201000000000001ed0201000000000001d50201000000000000000001bf020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d302010000000000000000000000038f0201000000000000000001f90201000000000001e10201000001cb0201000001c70201000000000000000001b1020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c70201000004e702010000000004c10201000003eb0201000000000000000000000000000000038102010000000002f50201000002e902010000000002df0201000002c302010000000002bb0201000000000001010085000000000000000000000000000001e50201000001d50201000000000000000001bb02010000008400000001ab020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d400
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
  have blk82 : (⟨[⟨3,1,true⟩,⟨7,8,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk81 (.nil))
      400 467 0x307019701960082030701820186008200000006fb0201000000000000000003eb0201000003d70201000003a50201000000000002eb0201000000000000000000000000000000000000000000000001fb0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003077573008217df0226dcafa0bb92f133df9b94aff702cba7dad904ace4f505b08910c9150108030200000f850201000008f30201000000000005db0201000003ad0201000003850201000002d90201000002cd02010000029f0201000000000000000001f70201000000000001e30201000000000001d70201000001cb02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d000
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
  have blk83 : (⟨[⟨3,1,true⟩,⟨7,9,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 496 0x3ad0201000003850201000002d90201000002cd02010000029f0201000000000000000001f70201000000000001e30201000000000001d70201000001cb0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002990201000002910201000000000001ed0201000000000001d50201000000000000000001bf020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c70201000004c10201000000000000000002f50201000002df0201000002bb0201000000000001e50201000001d50201000000000000000001bb0201000000000001ab0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ed00
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
  have blk84 : (⟨[⟨3,1,true⟩,⟨7,9,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk83 (.nil))
      400 502 0x9c70201000004c10201000000000000000002f50201000002df0201000002bb0201000000000001e50201000001d50201000000000000000001bb0201000000000001ab020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eb0201000003d70201000003a50201000000000000000000000000000000000000000000000000000000000001fb02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f300
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
  have blk85 : (⟨[⟨3,1,true⟩,⟨7,7,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk78 (.cons blk79 (.cons blk82 (.cons blk84 (.nil)))))
      400 416 0x19e10201000010d9020100000df90209ee8ce4ae96d1069695d8bae50cc392d88f1eb5b89f1fbdef0e874d0308030200000c85020100000000000aa30201000009a70201000000000000000007c50201000000000006ab0201000000000006850201000005bd0201000000000004ff0201000004f90201000000000000000004c50201000004b70201000000000004a10201000000000000000004810201000000000000000000000003d70201000003d50201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000129d8f971e84b7eb0207e09cdaada090b40bfa96d6f486a60704008904a796e59103aaf3f49d022afde28cb8fa8b42a4d3b6d4d7070400890000000000000000039d00
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
  have blk86 : (⟨[⟨3,1,true⟩,⟨7,4,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk30 (.cons blk33 (.cons blk34 (.cons blk35 (.cons blk55 (.cons blk76 (.cons blk85 (.nil))))))))
      400 549 0x4070000000001c49ebaebf904d1cf81e8e5022ee0db92879589ce169fdf9e80c6d4070300896c89f989019982e3b50202dddfd3cb93eec701a6b68aa2e7b20703008900000000000004070000000000000ea9a4f0f70d8baadacb0265ecfefdf7a5bac601818a90ba9afdfd0704008904070000040700000000198cf5b918b49ca50206e09bdc87c9f7ea08f4b4b4eea4e60704008957fdfafdf53dc9a8a4b1021de695bca188fa27a990bab3be070400890000000004cd90c1dd75e9d9f9022ec2fff29ff3ae47dfcebe89840704008901c6bfbffbc102eeef90ff8d0270a3dc82d3fb01ad93ced7a7070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015d488ffefda8d45d09080f5b4e90249bce0e6c2d6ce8c22fb908adbd78c070300890aa4a4f169a78df50204a5cede97becaea0285c3b8db8ee00703008900000000000003072ca518fc008215a48ff908f9c1850208e7c18cfdbab3de04a4dff6df90980704008903d283b9bf01cdead7f30230ec8bd297bcba17e2ebefc5a20704008900000000000000000003e1a2908dd6e202949f88d5ec07040089000000000000000004a200
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
  have blk87 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk6 (.cons blk7 (.cons blk22 (.cons blk24 (.cons blk86 (.nil))))))
      400 368 0x4180e2ecabd027b7d6869a070400890000000000000000000004cebce3bf768c93f3022da6a2a08aaeff9412d2b6b797cdf607030089030700000000040704070000000036d59feb598ed8af0204a599b7d187fcdc01eff6929886f40704008909aab4819f0b83cdb4d30212f2bc9fb4aee308a0c4a0f8d507040089000000000000000014b0c2f9e1f9b919d49fbca0f5a5024befbbdef8f5bbee2e83a8beb9ca9c0704008904070000000004070000000001bea496e9f39bc37cc2ccfcc8faa7020189bce397c7d0fa9b5c90cd98c08ba50704008907dc86f486970589f5a4e2eb0204dee4a7dcfc889a0396d1fbe5ebef070400890000000040d5d0879b2c9091829f0213e9e5dcd799f70e82d7bfb5e9070400890000000001f18ffcb301b9df8dd7021e978ae8e5c0dc19cad5bb94da0704008976d296fd8f34de9cd1830248eb93e2dbfa3ddf8990d20704008900000000000000000000000004070000000000000000000002ed00
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
  exact closes_of_closedBelow (slots := [(3, 1, true), (7, 2, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false), (53, 1, false)]) blk87
