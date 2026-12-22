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

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  have blk0 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 464 0x4070407000018dad5f9f4810c90b7b5adcd02079be2aabbcf9e0f92b387a2e707040089000049c4c8cebf010fd48b9ed2b320eda6a2f10705008900000196a881910183c1a89d0210dd83fdb0d707040089040700800000000004070ecb0407a9020100040707a50443020400007afd8391019fedfa9d02148f9ea0bba007040089040708000180f790e95db5c0950216c6fbecd4ff07040089000002e5020000040702e40401b3020100040701b20404000001a386c0c9018687b4f50217e9c1bc9ad6070400890407008000000000040702b904019d0201000407019c044f0204000001f7020000040701f60401ef0203000000000000040701ed047f020100040776045302040000699efab158d788bd021ed981e8af92070400890407080068da9fd501239e929b9bc307050089000001b3020000040701b204610203000056bd9c9954f6dc850217feedfcf897e2aa0704008904070080040708000407080004070080040700800407080004070800018d0200000407018c046b02030000000004070185040100000190aff3b13ed8b5bd0234d0d0c8cd80070400890407080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cd00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk1 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨59,1,false⟩],65,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 440 0x40718d4f2d4e8c904f7b0c494f5020ccdc6caca8ad5e5188acdc3fcab9f070400890000048c8df9f3c501d4ab94c8c10237d1f0ea93bf9d6aa5fde1dcca07040089000009b19debd109a5acb0dd0201f5cab6a5ba8403d595e9d1840704008900001cb0c2b536e1f9f10201e6b589e2d2d6df03b898fdd3b0fe070400890c92e5f5aab702b6fae4a28b0203f3f0add9918807bafee2e1cf07040089000004070bb29ad6eb20fae681af02099db895e099070400891587f6e2c5049b97e0c10209bde5bdb6ca0704008905efa5e0c310c1eb8ba7020a9eedb4b9dc0704008915e18ff9ff0c82e894b3020adfc883e6be070400890cc4c5c4f521988897b1020bc0cffae9d00704008902e6ebd3cd1f9ef69aa9020cc28599c394070400891382c9dda903e6f592d5020d82dfe8eff6070400890cd8dfe3cb11f0c3bf8f020da38d90c6a60704008903a187dec717d4e3d3db020de3e7dff388070400892294cbe6c116968ca68d020e849587c9b90704008923a9f3dbfd16b3fad799020ec4efd6f69b070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b500
      (by decide) ⟨32, rfl⟩ (by decide +kernel)
  have blk2 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 505 0x1a6bbf501c5acb102099bc4d3f0f5f2810e9b85d1c6e8d007040089029caec6ddc102b5e6c8f18d0228d69bc49bf3fb3edceea8b7a707040089000003aae9c3c70583c3ebdb0252e5958d8b94b67fd6cee7bae407040089029bf9f8eddd04c48980bdf90201b3c1a898e6e50294eaf2b5cd0704008900000000000015eafaf10dfdb1fd02019ff99cc6e6b1a2028393e6fcb7d20704008909fccaf4a58b04899eb3a9cf0202db8086e4b5ae04b29da0878b0704008900000ffdd7c2a710dbb19cbb020683d8efcda80704008913c6fff7b30cf68cccd70206a9e58a8dda0704008904a895b8b112f1b78ebd0206e2f7b1eea4070400890ce4abf3a914caa280d50207af8fe6ef880704008904d8e2dbd509f9d3c7910207d59c81afba0704008908e187c68f06a0fb82830207e8a28ecfd20704008904c6aeafdf01088eaea990880705008910e087eb8d10ef87d7e90208a1b4b6b09d070400890eaebea0990bf19988850208c7c0d0f0cf070400890fe5eabcf70c95eedacb0209ccebadd1fd070400890a93d995831486f7ede70209f2f7c892ae07040089079f84dd810abaf3facd020aac89eff2f90704008903c9a3cabb12deb9f8bf020abf8ffd939207040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
  have blk3 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,5,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 521 0x7e10201000004890201000000000000000000000002c90201000000000001e70201000001db0201000001cd0201000000000001b70201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d70201c29ce4a1abd58103cd98b091adeb01b197fff8dd3f81a9a11f9ecb569957210b010a0302000000000004970201000002e70201000000000000000000000000000001ed0201000001c10201000001b90201000000000001ab02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d970201000000000ab30201000006bb02010000000005e30201000003ed02010000000003d102010000000000000000000002a902010000000002a102010000029902010000000000000001ff02010000000001f902010000000000000001ef02010000000000000000000001b702010000000000008400000001a502010000000001a3020100000199020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
  have blk4 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,6,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 433 0x2a10201000000000001f90201000001ef0201000000000001b70201000000000000000001a3020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d10201000000000002a10201000000000001f90201000001ef0201000000000001b70201000000000000000001a30201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae00
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
  have blk5 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,1,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk2 (.cons blk3 (.cons blk4 (.nil))))
      400 455 0x16c502019adefdc997eaaf538bded4b2a144c18ee7a909eacb8506b0a90be93b03080302000000000004d9021799f6b387e2ab2eaeddcfb9a90de183e1cd14a8de917a8f039d45030803020000049b0201000000000000000000000002910201000000000000000001e70201000000000000000000000000000001b5020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000386cafcb907eca7b6a5023e86eadccacacbd4599fb3b0a69dc60704008904070000000002b6eacca902d4838695020da3b8a3f5fb8815c1c2f1a5910704008900000000040700000407018dedeaa6e71cafc8bafb0204f7efe8eb94eeff078ce1c4e6aca9070400890000059689d8f90581f0a0e5021bbcbed4deb7fe27c1b695998107040089000000000407000000000000000003c400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
  have blk6 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,3,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],117,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 419 0x307038aac92acb10488a0efbdbd021fe99a81d7b1d1e514d6c69797d28107030089000003070000000028b9b9daeaca8119efd39ecdebcd0256f6d7cdf8f399d825fce6f6e6cf8b070400890407000000004ef5fe85018587a18102038d84bdd5d2c9c9028a89da9ff6f7070400891cc8f4a2912199c6d79d020dd4b1efe4a7b20993d985f1b207040089000000000000000005b4a0a89706ba859ceb023c9bb580ae91de8b3385b7f9c38add0704008909abf4f69114ecd5c99d0202cf8d91f0eeb8ef029c87dfd885b2070400890000000004070000000015f8b2bf86d2ad64bae09ee3ba89026dadb7e283a3b7c06695f2d9dbe8fd07040089118ee9eee49906fabca3dc850203e2d5ceddd697d703c2fafc81c886070400890000000022a6cfe9d516bab6ef910210d29dc1f2b5bd0fc6a4f5cfde0704008900000000028fd2f7c97b8babf5020eb8d1bfa6b8deaa0ec798d7feb78c07040089099ce2dd92d310daa7bddaf7021faac886ab91c61fca9298c3cc07040089000000007cf0a5a0a1399ab39ced0243f7f6cdcf9544bcb380c707040089000000000000000003a000
      (by decide) ⟨58, rfl⟩ (by decide +kernel)
  have blk7 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨11,4,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],119,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 510 0x8e10201000000000000000000000000000003d30201000003a502010000038d0201000002ef0201000002d70201000000000000000002ad0201000000000000000000000000000001f50201000001f30201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000508baff08dab5ac08a8db9ef025ebaa3beeacb8bc45f99bcfbe6b19a0703008903aec69fbb01d59d89cb0205c2c4c083d28f9805c88cccd0a28e0703008900000000040700000db1c08b02d6d9cf0214e6d0eabfe1b1e60db0d2eefa87860703008900001db6f1e129dca8a1020196a2d7fc94b69064daa1beb6fb070300890000000072b1cbb316f0a8d7021cb5e1b5a28294ad18b5879db7ed950704008904070000000022e087ff52cbbe930201a9dceceaf1b1ab01ab87f4dfd0f9070400890ee29cffc314d79dfee70205ebb396bbaef605f1a4baf69c07040089000000000000000003fb00
      (by decide) ⟨59, rfl⟩ (by decide +kernel)
  have blk8 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 454 0x13979db507e5a5f1021b9ef3c5a59bd3b3318e9fcfecc7b5070400892d91c582a7b76df2aeecbb8b023b8ce6fdcbafd76ac5fac7afbd07040089000026ecd2d6ad7597bafe890201809bcfade7bd01e79392d68f070400890000498ad88f05d6c3f88302019ed6ab809ee50704008900000000040719bd040ce502010004070cde0402e70204000008b8ed8ce7098db1e8fb0202a5e3efd29f0704008907e9e48ffd0102bda381affb070500890894abfe8701d0ef999b0201d7f9cdf4c3c8070400890407080001a5f2eecf028ebdfcc30201f7f28fedeca50704008900000000040702c10401000006bc8ef7f3010383e0b6c9820705008907e0d5dcf308fbe0ac97020393b597dce30704008901d9020000040701d80401950203000001c9020000040701c804018902030000088fc6f6fb05aac2caff0203b2deda84ad0704008901b7020000040701b6047f02030000069ee4faa108d4fcfeed0203f99c8f9db40704008907d8c594b1010488f0f0b19e0705008906cdafcbaf08dea5c2a30204c6dbaba4ca8e0704008904070800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c300
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk9 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],107,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 462 0x5b70207eeb9b08c86a5890ea594f7cd99db05ca8ad4f8ed03fd84afc30196d49f0298db039d0b080305b30203000000000591020683cba3e3f7910cf7dffbe9f50c8e9afeaf05cac9e30b96a515b1571503010a03058d0203000004ed0202c3a6d4c2f2829b07b3a3f4a79fe311d3f6ee88ed05a5d3cda9759fd72fb501fd2107010a0304eb0207c6e2edd3cda5eb0bb39fedbaf88311e7afcfdb06b4dde10ebd3b060304e902050000000004cf0207dfe2d3addcc503b2bb84e9c13ea7bde501b082db01eb9b07eb1101080304cb02030000048502010000000003f10201000002d702010000000002cf0201000002bd02010000000002b702010000029f020100000ecefbe89c84fce317b8959ad5c2df02998fceb59b3facdb9b2ef8c90195d701cb0b03010a0000000000000000029902010000008402910201000001f30201b1a0bdbb82bd05cded8abacf01f0b3dd03f58d0fe701a10b010803020000008401ed02010000000000000000000000000000000001d50201000001cf0201000001c7020100000000000000000000000000008401bf0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cb00
      (by decide) ⟨53, rfl⟩ (by decide +kernel)
  have blk10 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 498 0x10e3020288c581f28cf8c704c6b1b3fcffc30ed0febefd0ba8ed91179ff71afb01b103080310df02039ef8f2a7c0f1cf02ac89a9b8e2ff05a3bddee2934ac083e911d8cb0b8d1701080310dd0205c2c3899dd9b5c707a4a980a798a728e19fb4f107bfefb10d9c990bc73b07080310d9020981bfc0fedfc4b304fca6aea2f0e707faf1d2d2e711e482b4e108aef2870adf8143e102d703010a0310d3020a87aa838ae8838b13abd485c5999f0cf0cbbb898f09fba2b2ab0adbdbed0ccdb110d14507030a0310d10212fe8685ecf2de993decc0b68592df65eb9bce99810dbdaec48d1c87bef902eead06c115080310c10214bbbfbfaa9090c5159df8efdeded319e3a7dfc2e701acf5f7b51c91f104b12107080310bf021ba5be9d98e9f2c124e1b3f2e5868f0ff9e48dd7c10483eaa49903deb0810489c705a74d080310b30211000000000dd90203e1d7e2b0f79b01cde5e7f3eb2cf190a707a4bd01e71506030dd30209a2e1e8c4f0ef0fe6bfc5ea990af6fcdbbb04ebcedb06b0a90deb01a10708030dcd0210dfb5eaebdacf12ad84d0a98d029ca5a69101a2dfc13dd101cb06030dc5021a94bf81f5a6bf0c98c9b9e3db03e3d587d701adb58b64e701cb070108030dbb021bcdc8bdb8cdb741ebf19fa285018ab7f4bdf70180dbd3e903ad87b705a7310708030db9020b000003ef00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
  have blk11 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 420 0xba50202a1bf97d1bfd38d3ea88dd4a19109fcaaeda704eea78906b0a9059b1d0308030b9f0205bc8ff898c9839d08d2c3bdac81ff08ac8ab8d7b50df7b8f0ad02ece6ad028ed301cb1508030b990207d9b0de8590b6a102d7c5b689f7d76fbfaa8dc306eea7a10ed8e10bc7210108030b950208e1bae0b8f0f6e70699ca82a4d69703f6ceab9d994ac083e97698b741bd01930308030b93020afaa1b9998db8a704cdffe5f7ef870784999b9ef901e2b88fc10189978101ded1772108030b8f020b000008ed020284dbc3d9cdc5d503aac29bc4b98705e7b7c1af9b59da94a323e8f958cb049b11080308e902069cc9c7fceed6ff0bf9efe5df8bcb089fcdfebfed31fcd1a33eff9701d6e14d0b03010a0308e30205000006a50201000005c50201000004c10201000002f30201000002d50201000002b30201000002a90201000000000001ff0201000001ef0201000001e30201000001db0201000000000000000001c702010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
  have blk12 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,2,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 605 0x1b8b024fbf8baaa2cec501da9a97fce7c964a3c9ccf74293bdeb208dcf2aaf771508031b87020187ffe6c388b4bf0185c893c09d9b0296b3b9c4eb05bafacb07aaf716cb3b0108031b850201f5deccdfbbdfb903819b94ec8ef302d2bf9ac0892abfa1eb12add706e34d0b03010a031b810203d2a6fc97bfa2eb05ebdea3c99e8705cac19f9bcf7f81f5b708fff117c14d0b03010a031af90206f68b9fb0b5e1e520eff5aea2ced908e2b988dfa7059beaa6eb02a2fc9b01ffab771503010a031ae9020bbb80d18c8ab5850ac697d4dea19b03dfc7e7d39f16a0b6ab0cb6d917c1570b07010a031ad5020ce1eebafea599bf0ba0def3d3c7b903dbeda1c5d50392b9849b03a08cff7f8d039d1503010a031acf0210949ebbb4efcfc717c8d9d1dc8ae317abc9d999d50edbe5a9df03a5cccb0298db450108031abf0210ccacb2ffd9e2ff17abb195c68fb714a4d889d9c501a8edadc542c6dd1b9901a10708031abd0214a1ed9ea9d8c9d96a98f7dbe6e529a3a0e2e90cb997f108e0e71981770708031aad0214a0a8afc9c0e29f3a8ef789b285e50dde97e4fbab16a7a3c493269cda8d26cbb72fb502d708031aab0216c1dadbe8e9deeb2ffdc69da59db30ffed1e5f2a720de95c9fb06f2a6ed08d98d04b10b08031aa10216bfff9cd4b1e2d567e0f5a7bec9d501f5e2c298e6f507d58bb3a311988ed940934d0b03010a031a9f0219e0f1d885c6de8d17e284dabf90f112fbaf8aa9a104f8a3ab9f08df8bbb08d98d04e11703010a031a93021ab8a0e6daefbdd72fdcd49196bddd439bc4bea8bb7c9fdff3870ebfed9b06d6e9049b1508031a8f021f000004da00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
  have blk13 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨59,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 437 0xea70201d588aff99aebbd02f5c389e4ab9550c5ba84db29f3bdb14a9bc524bd1d1108030e9f0204ae82cea397b59f08afbbfffdaadf6491bec6ed2fe094ef0e928d11f1570708030e930206d4f2d6cddfb2b105b8d291e6fdd708bddf84839701aeedcaa132b8ad0fe76d0108030e890207000009810218f8fe99b692cb3b95c0b380f70eebdd8f9717c593f50ec4a7059b4511080308ff0203000004a10202f8b0d8869a8ecd02acedfab4a5d903efc3d8afc162caafa30289e101e71507080302000003e30201000003a102010000038f02019687dad485f38f19f0aaf1d2a1099aab82e305e4a7ff0885a301b1060302000002cf0201000002c50201000002ad02010000029902010000028f022de3b7c2b6b8b10f8cbad4ff910d998bdaf53fcccf34ab02a10b01080302000000000000000001f1020185d9a4d687909501abdae2deef9d01d6fdd6d4c501c4e38ee56bbaeb05f71d03080302000001e10201000001df0201000001d90201000001d70201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b200
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
  have blk14 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨59,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk13 (.nil))
      400 427 0x14e30203888ddbe4fb870386d399eced02a793dfa91ebeff21cd771d01080314e10201c884e6cad4f38b45a5b496a0a321e1aef9c908a2e9db06d6e902d7060314d70203dbfdddd0d1d7a7018b8abdaca9d532d1c2ccaf22918b83258fdf05891701080314c90205bdd4cfbecbd29d0caa88d0fed89709badbaaf8950a9fe88b8f0cf99ed502fffb039d01080314bd020697c9ddc4f3e0fb01bdea9180cd892bc7eab481019ac89101978f049b0b03080314b90207b0faeee6e9df9706848df9c799a5089b85cacc9b07baeddcc70cb997f119d2dd24bd01b103010a0314b10209ebb4a4d6c8bf9307ceecb9b0e48302e3cad6a6bf02efd8e0c517a1f33dd11d03080314a1020a89a197fcee88d111a291bcb6aecb02b7bf95e5a501d4b3a5bf01a2dd9b24bd0193170803149f021100000000000000000000000003a800
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk15 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨113,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1160 0x25e3021bd0dc8aee8cd71288b29086bb06f08cbbfb038a82b3019e8d06970b03080325df02019ab681dd92baf55582cea092eb28f4e79fc10287a6af0daf210b03080325d10201beccc8a39386a56ec0dffc8b8936d4d3b2d733dc9a8f3f999b01ffab1507080325cd0202a6e39995ee9baf05e6cff79caa9f028f85deda91369791b31b8ae739a902a10b080325c10202becff5abeef88513fae692a9d111eaa0a4e501e7d8a90282cb770b01080325bf0202f59480efd4918b189cbde0e5d36dedcd9d01b6cf910fd101060325b9020394b6a3f7e691bd05a5cffcb6abbd3cd8f69da738cbedcd58fef72fb501fd0b03010a0325b50203a483908ac8a4a907e9e68892eb9b07c2d0ceba8b01d6ee95c3018d8fb902b3b9770b03010a0325b30203cbffbfaefc94a104a49e8a9edefd6e8ec9f48f01dcc287e15dffed0188d5770b080325af0205aaa8b786a892ab1cfae09ae2df0ca3b0cbcb15c791ed03a69b01a10301080325970205eca4dbd2d2e6fd06f59b9892bccb0be8da8dc8ff04adebdcf71cc2f117c101a1010803258f0207968bbff4e9918f72c685d2c6a732d1c2ccaf02e5f5fb0188d5039d3311080324fd0207b698f4c39dd6e905948fa988a3ff01c5aad0e58f029f95febf02b4ed9d02aee701a103080324f90207eeb5fb8fd8c7ff03bcfcf2dde18503ecbc8d85870396e6c9fd01e6fcff01859b01e701080324f30207edffb4cdd5a2f51689ceffd9ac8d05edb2b7f1810c9acfbf16cb570703080324f10209a7be81ded8f6e528fad0b792a5498cb7a5bb2c8be2f5188fe906c10b03080324df020a93aadaddfe938701cd98fb85fad50ac7aa8aab04d884810188d503ed060324d3020afef2ffa4d589bb0391fec6f48dfd03b7c9af8fab01acfedeb52c8aa319cd1703080324c7020b89cfa0ccd5a5cf2ee8ffb2d796ed1899e790be9518e7edd2af31d8cba56cb5b901d6e104e11d110a0324c1020c85e1d0b5a2c68b0dd7d6c7e1bcff0fd8cca6fff302bce5f8cb038cb5b54ddb570b07010a0324b7020cbc9ef2dabd94ed0ded9baeb6f4c30588e8d7c3b907b595a5f70189d29701b8f301fd07080324b1020cd8a9858e8ed89527abfaaeecb6b30183f4e7b1fd8b4691cac6dd10b9addd08fff11507080324ab020d8e8e8880e9a58304dadbf3b48acd08de8af9aae901fbc9d78b488cc96abd02a10b07010a0324a9020dabd087bff3f9ab1dbee2f589d1f32acac7fa9b972b82d2b5c11a8d9dd11faacf46a15715070a0324a3020dcab7dce2d4f3d522e8f2a5bcddf748cdb5b1babf55daf1a3cf68f4a4dd02ace1fb4a9b2103010a03249f020dedd4eb9f9bbed112a2b48fc1c1ff0acbc58de9a7119d9af3cf27b4cdaf0af98307bd210803249d020ed7edc7f5e8e3df39c29c92cb94db12dcc7a181ab078ab9f3b905abd6c705a9dd13c3710803248d02108b89c186c2a6d92a8df381a98dad03e7add3909f0185d7c0e913f89b059b3303080323fb0210eb9e82dae1f08145aebc85c9d507bacac8ef08b2accb13c3d50fe75703080323f50211918e8ad9bff4b110edd3c9a0c2912fc9baa0a6a92ce68aef8334f18bd3488cc9019e8d01bb080323ef023d0000098500
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
  have blk16 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk15 (.nil))
      400 542 0x289020100000283021c8ef7ecc2fcdddd0292e7e5a9b19d01f1cfb2a18d029cd2d5f926cbb704e11101080302000001ff02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d50201000005c50201000004bd020199eda996f3cfa131879eacafb91384eda29502e8e88b02a8c9059b0b01080304bb0202d2d6f9d688baed01b4ceeff498ef3d99dd8bbd5fb6b78d64b3b326b121030803040000049d0201000003ad02010000039f0201000002f70201cfe5c8bac5dea724cdc1adf3c3049ee4e4fd04ec8d14b307060302000002d90201000002c90201000002b30201000002a302010000029d0201000000000002850201000001fd0201000001fb020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049b00
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
  have blk17 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,5,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],93,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 437 0x2cf0201000000000002ad02010000000000028f0201000000000000000001f10201000001e10201000001df0201000000000001d7020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ddb020188b99a83aef3028683a4c326999d3b030106030dd90203000008830201000006db0201000005910201000004cf0201000003f10201000000000002b70201000000000000000001f30201000000000000000001d50201000001cf0201000001c70202a7ed9eed96d705cf9dfc93e301e2baf49f3ddc810fe721060302000001bf020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b200
      (by decide) ⟨46, rfl⟩ (by decide +kernel)
  have blk18 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,4,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],93,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk9 (.cons blk10 (.cons blk11 (.cons blk12 (.cons blk14 (.cons blk16 (.cons blk17 (.nil))))))))
      400 579 0x6db0201000005910201000004cf0201000003f10201000000000002b70201000000000000000001f30201000000000000000001d50201000001cf0201000001c70201000001bf0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003af02010000039f0201000000000000000002c90201000000000002a30201000000000002890243bffcd0fdb0c91cdcd19ad3c321e5ecfa8b0a8ed18305c1d10daf0301080302000002850201000000000001fb02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f3020affd8f482afec990abb9ee29fa98d04f8ae94db930397e7e7a7698ea70195f901e71703010a0308e902030000000008830206cfbfcdb1e38505bdfbd4f7ff02d09d83d10294878101c7d10bc73301080307fd0209fd868da7b6cd02a3f090b4ab02f1f3becf35f6910289e14d0701080307fb0205000007a50204e2bee3eb83ca9502e1b1ebc793f747c7f5f0af02b8e0b303caab771101080307a102030000000006db027ebcb3cfcacf16ca83d3af0fdbb9b308d98d04b1210b03080306d90208f2ffc3afca8d1aedc3a39acd07c6bb9dc70384a0db03e307060306d502050000000000000000000000000000000000000000000004c000
      (by decide) ⟨46, rfl⟩ (by decide +kernel)
  have blk19 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],71,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk8 (.cons blk18 (.nil)))
      400 463 0x4070000000015fe8fd90a82adc5022ac4c69afdb98ab231f9ccc9fad3b30704008910bbdf9cff1f9cdc8fb30201ecdbf1c5d5e1d60295fdc2b3a48707040089000004070000000004fcd5cb0102dc9c80ae99cfca03b9a7a59aef810705008935d6fc91fb38d1cef1ff020c80ebeef58cb90f9bd7a3b09b0704008900000000018ac5fef90117b5cccae5f59f1ef3cbfeb4d1070500895faabe98ef0191c5f9d1e30232e3c6c1ec924380dd86a907040089000000000000000000000407040700003d8cfdb2e931f1b9f8950201f2a2c7c3e8eca802f5cfc1cba4da07040089000002bcd395fb3faa9dff0202b29782ccc6abaf03d89794fc9c9b070400891ee6aedcef0694bcc5e3020ac4a3a79fa6d0109fa2b3a2a907040089000000000407000000000297eac28cd5ceaf37fbda82c4a9a30268c9d2a2d59cf5fe01a9b890d28bdac50704008913cdbba3d0d303f5f2a0dcf70203cdc9b9ed9ae6ff05ebeef4b5e7a80704008900005b98cdb2e72ca0d996fb020ff5a4cadcf89119e4f5cda9fa0704008900000484eaf4d104b2d7bddd0220b2eebef0e4f034befbf7daa90704008901afb79f81ab238b8699ef02469fb7f0eff371e8b3d3fd0704008900000000000000000000000003cc00
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk20 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨11,6,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],167,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 464 0x21f3021db5f096b6a7bb079dd5d499e50281f8f9a901abe5f901ef9d08851703080321f10203000012bb02010000109102128b92f4bad8810f96b084f49b03e1d4ab24bd039d310603108f020300000a8f0201000009bb0201000008b30201000007fb0201000006970201000005930201000004f30201000000000004c90201000004a702010000049d0201000003f10201000003db0201000000000003b70201000000000003a302010000039b020e9daa8cc2b6a704e59bcabba901dae9de89018198ad01bff3039d1d03080302000000000003830201000000000000000000000002e1020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cd00
      (by decide) ⟨83, rfl⟩ (by decide +kernel)
  have blk21 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 407 0x78ffebd14fcbccdd0203a9d4ddabccda8c05eaaeef8888970704008916ebe1f4dcab10c58bb9ccef02079bbb81b3e8cc0cd39c89bcfd0704008900001df59edda139f4e0a5ed021089f7a0c4d90704008910fb95ccc703b29df5db0211aec0bdabad070400891092c4aed3039da7a2f702129c9bfb9aba0704008910c1f6e4911da29eb79d0213c0e598818e0704008935fbd0d9890ae5c3abb502159c9c93dfa80704008930cedf86b509dcc69af1021689f7d1ceb5070400890184cdbeaf2793d9c1a30216c0e5b0c5fc0704008931c3dad3fb23efb2b3ff0217aec0eeb589070400891b979fe7ed05b7ece1c90217e5aecdaccf0704008902d5ba85f91abfdf8ae50218d38a8b9bdc070400892feeb2df9716c780d7eb021bd38aa3e0ca0704008910d5ecfca31da69cbc87021cc0e5e1cfd80704008923aef688e12e82c883ad021de5aefeb6ab070400891ce4dc9fdb12ded5e4df021e9c9cddadf2070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk22 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 459 0x9d50235dbc7c09285b302d590ccc7fb02eea89db547a4ad0deb770b01080309cf0248d3adb9eee08765c9fbf8ecc96498cdffbd47e1a8f72c91db24bd1d01080309cd0201848db9e1fdf5e73e94b0d4e4bb43de8afa8d2aa1d5e123a5f103ed060309c70207000006d90227ad97ade6dfb341f887f0e6ad41e99da4c318c88df504ec8d08853107080306d50203000005eb0243e58b80aaddf743c381eccead518094b6b108f5ec9d1a908b0fe7019303080305e70203000004db021681869191d1c136e5b984de87589991feed5388f8931ec79926b101cb21080304d90242829ba3df88b96698b8aa869d01adb2a5fddf01bf8adbcf0fbebf2fb50387170b010a0304d70205000002fd022cb7da8eb5ec9139acea8385a761c48e92bb6bc983c7019ac99b29c1210b03010a0302000002dd0201000002b90201000002af0201000002890201000002830201000001f30201000001e7020dd7fbecc193a530afe9f9c09320c1afb0e903cef3e302f08308854501080302000001df0201000001d50201000001cd0201000001cb0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c800
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk23 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1063 0x24c50206c7bc9fd0d2a901d5c69ec9c701a89ce12fb5039d210703080324c1021ee6a397c3a2ff2af1fb8589cb07c2c1c0b504c7ebab02b3b901cb1103080324b7022de096afbdf4af0fbdd2e0e3b902b4d2b4b30185f6dd019e8d610701080324b1023bbfe395aaf2c9018d8fffeb88ed019af8bbbe950285e9f8b902dfdf8501a4c73b0b03010a0324ab024182e5cffefee53fd8c4e2878f3a82f9cddb48bedfaf0ee5e323bf5707080324a9024fd5a1a9b492b14be9d6aa86f127b7d29bf3079a9d9b01fdf5770b03080324a30259ccd4baf79cfb3dc9ce86f993658992c3f340d2b2af01ceab03ed170b07010a03249f025efce4d4e9a3ff0386f3c5b6f954a58eb71cc2f138a301930603249d0201858780e389b7a3019dbb9cc9c5cd01f4c0efb99f2d87809907dffd05a7170b07010a03248d0201ae86cadab0fbb904b1d2c78f9bed09c0cac28cc51ca983fd1293a51dbd210b03010a0323fb0201bfc7b5efeb86c101d7e1d98dd1c77e838d8cff029ad7f2c90489c70bc74503080323f50201cfd6cccaffe0a32881ed8595d7038c92ff9b6dc88943e1450b03080323ef0201defbf1dfa0f1ed04d1b095cfdbcf04d0ffaaa5817993b18d07dffd19811703080323e7020288cffda0e798b902a7dff2b58ceb5b96f5fa8f1482ec9301c4b702e51d03080323d7020292cbf582bb80fb07839e8586e08f07dab293a98b04e1f292a172fcad4ddb610b03010a0323d10202b6d7acba9392ff3cb0d9d9e48108c2b4e6bb02e18abb288d03060323c50202b8d8f9ba968b8b03add7ecacbdf701fbbeefe78b01bda5b9d1369feb0188d504b11703010a0323c30202f58d8ce6aed1af01f4aab68a9e997bffb7b0e10280aab49905918302bf1501080323ab0202f785e8929df58909ddfe9bc9cccf089de799a8af029ad7f2c95f8de90b8d1507080323a7020384d08feb9bd2bb018fe3a6efdabb7bced0fecd19e6818d01ceab01cb060323a5020385eaf2bda7cced09dcaabb84c7b9039de9eae2bf05abe2dad162ab850daf2103080323a102039b9ae19df7c0eb038a96e394b49d03fec2aab5d903a98bbbb93da5d1018ddb04e10b07010a03239b0203b7f0cfdfac8a8f08d081c892b7b519f7fdc7ecbb0cc7f2ded706d9bdfd0282cb57010803238d0203d996f8e8ccb9db0bd6ebd682f110ffbad5ef12a3fec90fbebf1fe7310b03010a0323830203dc9ef19ce5f79b01f4ff98cfc4f903d7e0aad0ef0197c981cb02f3c4a723bf17030803238102048a93e08f92f2ab1f8899d585830e8edea4cd13c2dfbb36ed01a10b03080322ef020497a9a4ba9be08501e7a1ff95a9cb69cf9780d3208c8de158afef7f8d7707080322e90204a5b993d99be3ab02b4a98589e89302ac9ab2b3bb018ee6bb991390fb0ff501a107080322e30204a4f9f9db84bac70cdcffe3e1cdc502c0eb9bfdc77083f0bd01e3ccc726d34503080322df023b000008a400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
  have blk24 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],97,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk22 (.cons blk23 (.nil)))
      400 734 0x5a5020ebcb0eee3d2b4ab12c69e87f39cf1049ac680988357fbb4cf2a84d102d71103080305a10203000004c70201000003e90204b2d8c1e9e7c2e32afdfada91b512b2e7dda114d2ee971fc6a5288d2107080303e70203000003d10207cab4a8f7c6f68b02d69ed9c38f9303a0bca6e7e501aed0f1ff53809943e103a111080303cf0203000002fd0203dad986d2c6c39b50a8df859d9d07c7c3fbad0da39dcb01ab8f3b060302fb0203000002f10223ffe3a290d1e101b3c38dccd9048eafb1019be51501060302ef0203000002d10201000002b90206cbdcc18bedf7b50c9186f89cd88b27bacfd2f4c54299f0cce51ccb81ed06f9db0cd15711030a0302000002ab02010000029902010000028b0201000002870201000001f50201000001f10201000001eb0201000001e9020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ab0201000003830201000002d70201000002cb02010000029f0201000002970201000002850201000001f70201000001ed0201000001e30201000001d90201000001d7020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd3022184e585dec88f0baec08acafb05ac868be7118ee6c901d6e13306030ccd023eba8cad949fa91dd986dda2a51f8be9dad33defe0bb03caab01a10b0308030cc9024d86e4c7b881c334c8f0c0f28b4dbcf8889b0680f2fd048ea70193070308030cc70278ec8a92baa0fd7aebef97f2d56690f2e5fb5fcfcfa157a5f52fb501e70708030cc1020194f3f1d6a5a6ed02baaaaef3e0fd01aab7bdd8fb02aeb187fd02aefc87049ffd06e32103010a030cbd020b00000000000000000000000005db00
      (by decide) ⟨48, rfl⟩ (by decide +kernel)
  have blk25 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],127,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 477 0x9c9022eadc6d896acdb1485a994c3e50782ed888107b596ad03919f06f9210b080309c7020dc3f4fce6ccfc8b0a86b8b6eaaee703dbeba9edbb02c2db8ad502a7ecfb04ec8d02a10b07010a0309c10216b5b5bfa4f6e2c102f1b9ded6dbc1019ac799b0d32ef2b1eb1fc7994ddb03870b080309bd0207000007b30210c6ee9ad99e909909dd8dd19de1b16ddb8adbe34efcbaad07d3b726b10b01080307ad021cb0a8b7cd88efb302b38386cb9aa705f39be0fd08b0a8a302a8c907eb0701080304000005d10204cab0a5e0e0d9dd08ededcb8adef106f8e698f6cb0caeeab1d70b9aa2c502ef8f03ed1d080305cf02030000059f0201000003fb0201000003e70201000003b102098b8da4c4aff3cd03dc95f5f5bba705f29cebb88322aafaa71ab5f303af170b03010a0302000003890201000002f50201000002d90201000002c50201000002bd0201000002a302010000029f0201000002970207c4ea99d9b1e89d03b9cfd192d8c902c6f2f8d9fb01aea7efe314ffdd0ae30b03080302000002930201000001ff0201000001ef0201000001eb020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003da00
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
  have blk26 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk21 (.cons blk24 (.cons blk25 (.nil))))
      400 528 0x3074e6400820000000cd5021b859be6fef3f14296e29290ab01b3cbb4832fdd9913c31706030cd30203000009d7024cf98488c6bb9b0193e3da95cf972fb2fafad11686ce9d16ebab0fe73107080302000006d90201000005ed0201000000000000000000000000000000000002890201000002830201000000000001e70201000001df0201000001d50201000001cd0201000001cb02010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070000018e9df902ecacc5020db789979d9994a10f9ba29885f1b1070400890407000000001ef3c2ed25d5f5c90250e3a689c1ff8b6acbcdfa8abd0704008905e2dc89d908c4bbd1c50202e3d9dbfbefdc03d5b0ba82b3070400890000000000000000040749f6d382cf66da92df93020da18ef69fc8bbba14b99edcf4c4c007040089000011e3ead4d90b99dec6c50249e4e0f9bfc18e71e5b4adbeb307040089000004070000000002afc2d53cda910219a1adc2bebd978d28f6edb382b2ba0704008906f4b4cef7a1049da084bfed026fbfa9b0b88df701b4d3948798b40704008900001c99e5cabd05d1fadbd90203ec89ceecf391069da4d2b1ff0704008900000000000000000000048d00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk27 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,5,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],251,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 428 0x4db02378c8aa9ee88bb3bb6aae885e942b38dde8b15cbbbd303daa70e8b571707010a0304d90203000004bb025bfeb7a4dfcabd01bde6ff83bb8f47f9d8f0fd6ba99db11fbdef22912103080304b902030000049f0201cef093b69ac9a102f5f0a5eeb29f21a8b4ce9b52c4fea10183ecd57f8d04b10b080302000004870201000004810201000003ed021be49ffdf4e2cd0bc9ab8dba8503b7aad5cd01e28aed01e39f01a11501080303eb0203000003e1020dd99ae2c7e9a519f4b594cded02f9afa2ed7abfdb2dc7330b03080303df0203000003db0201000003c10201000003a302010000039d0201000003990201000003930274c98af5afe7d302c281a3eec5d5019bb8d294ff308bf3cd01daaf0193060302000002ff0201000002f70278cfcffbf1f0cd2fa1d38f9ceb2cd6de8bb326f984c14ff1b917c11d03080302000002eb0201000002e90201e7dee1d6c993b9698886e782e501cadbedd7c726e380c343e1039d330108030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a900
      (by decide) ⟨125, rfl⟩ (by decide +kernel)
  have blk28 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,5,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk27 (.nil))
      400 411 0x10d10203edc9b7baa5b2e50ac49cacf488ef109190aee2c909c2b5fae102dfc2d129c17707080310c10204aebd9a88acdec509daa6ec91a5f501cefccfb7d1018af998b30192fe8b34ab7707080310bf020500000dcd0202b0f1e1c0d0bc9702ebc58bdc839b57acb88bcb2af1a8e916ebab36ed4d0b07010a030dc5020300000cc10265a19acab887cb17a3b4f3cee53789de8108bdbb03ed0106030cbd0203000008cd0201889ce3f99bfdc501ceec9cc48aed0199ce9398e53cc9a0bd07ceb902bf0b03080308c9020393e0b5a7b8b69f04ee85ce81abb901ceb3defacf6ea6abb553def3569901bb0b03010a0304000006dd0208f7a7d9829be332a6b6aae5359af2cd5ced8960ed01fd3b03080306db0201bcb8bd8eabb4c103bcfee1b0d2d102e1e3fdf5b12fd7a2c504c6bf06d93b07080306d90205000006a502010000068d0201000005e30201000005ad022eb0a69aa4ddf941eceffecbaf0b8dbc9a891cb4ab38a307060305ab02030000059d0201000000000000000000000000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
  have blk29 : (⟨[⟨3,1,true⟩,⟨7,4,true⟩,⟨11,5,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],177,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk28 (.nil))
      400 446 0x12e70201addba98dffeb8b019e9ba2d0ccd902bbc2bdc6cb52f3b9892389ff4c8d7911080312df0202d6accf95f1f2a559b0c78797af2dd29ee6f16fa0fba111ddd903e3060312d90203c1f6ad84f096bd0591b0bbb6f2f705c3a2948d8701a1afdcb72389ff24bd210b080312d50204e1cfcb819a80830dc0dea1e1ca8307a4889599d702aef7c3e702ab97c71fe701bb01080312cf0205959cfef7fcd19911eac8b5988cf513b889a9e9bb0a958489ed03cce6cd05fe8113ed4d0b010a0312cd02068dd981bdddccd909c8c7fe89d5e133e3aa8ec315c690e501dbad01e70b01080312c9020d000000000000000000000000000000000000000003bb00
      (by decide) ⟨88, rfl⟩ (by decide +kernel)
  have blk30 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],137,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 445 0x2c3026490a19089cdef850187ad88a3f597b36e81dbb58bad0197c8bbd7e915c690e535a58f39a95717010a03020000000002bd0241bfc9d8fef1cd01a1f7fbaa95bb02cac2aeb7b30194f8a3f905c1d1330703080302b90203000002b7025b91faa2fda8d1f90293e1cde4b8cddb02a8cf96add3bd0281efced0a503c7afa5fb03f9dd9b2fb501e70b030a03020000000002b302010000028f021ecb9bebb8b59cad47e1cb8d8c9ba71ccacc8cdcb70eefef88f31199f6ed13a1911afb01fd15010a03028d020300000000028b0201000002890213efe7c58594b4d501e38181b4c4bd37bae7b59506f6ba815dc901b10b010803028702030000000002850201000001f50201000001eb020d879196c6b49ebf2ac0d1b9d08fb94494a1d28fed01939be3cec11ecdc3a703daa70bc74d17030a03020000000001e9024df6cfa2efdd8f17fdf2f59fe70c9cc0d09d13a7c99d2fb502e51103080302000001e10218b58bb0f7c4e159bfcee0d1bf08a4f197d70798d0d70897e101e71507080301df0203000001d70201000001cf0201000001cb020100000084000000000000000000000000000000000000000000000000000000000000000003ba00
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
  have blk31 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],113,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk30 (.nil))
      400 587 0x5890206a0efc48fb0c2ad1498a9c28092f10588a6cefadb03d4ea83cb01afbabb2dc74503080305870223b2efac9e9e9f8b0180bc8be7b3c5f528b49081ce810ca1e7fc8b06ccc5a307ceb901930b080305830231d1dfa3f9e7ffaf01dfeec4f6f0f0bf01a7e9e49ad5ff01e4c4dbf6915c98cee922abfb0fe701b107010a030581027be6d8b1d9a5e38d02c79bf0b4e8ced901b4cfe2be90df039ba388db0281fffd0fe7570b07010a0304f702090000000004e90221bfc2e8f9f6bf25b394f2b78b308adca3f90ef9eef503f58d0cd14d07080304e50257a58b9984c1b702a8a9b9a3cd0399f9d4d70db6eb0fe771060304df02018aa0ad93efafdf02c8b7a39eb4ef62909dfdc959ead1c32cd29f39a9210b03010a0304d9020195cac6c0ebc4a109848cf3cd88f906a480989fef03ebcfe106bca7059b570b080304d702090000038d0260b3eafabe84dbe702d4dbceea99f981079b92b39ab4c903a986fe99b50199aed1e51f8a9113c32107030a0303850203000000000383022f95ccde98de9947cbe4e4bbe724aacac5a137ecd08b6de2af2aaf02a117080302ff026ae3ae85acfbd504f6ed8ea1baad04fcdefaa28301f5928de907e39507bd0703080304000002e9021fc6f995e2d0f8f702cdc2bbc3a5a704d6f4dedb8d48b8af8923a5f101cb0b03080302e702030000000002e30206abeca885f2fb079681918ee110a2bb8b1bcbf12aaf02e51703080302e1024bd0dc80e8d2f302ebea96ede28d04b7d1d8ebc304ce81cba11bf18902e51507080302dd0205000000000000000000000000000004c800
      (by decide) ⟨56, rfl⟩ (by decide +kernel)
  have blk32 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],107,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk31 (.nil))
      400 463 0x6f70210c0b4ccf7be85208adbdccfe711d1b5a6bb0bb2fbcd0bb9a90999210b080306f3021ca6c4fa8a8fc91c85b2f887ef1c9ae7fdaf07acd185079aab170701080306f10233e396b4a098cf23efd4abbab90bcee786b90b85dccf11d8cb0cd13101080306ed020185fae7afd8d9dd3baab7c3d0bd16fdaed99d01d8dee70195d7039d1701080306df020199bba2b2ced6e504be9787f8e2a90199ddff8bb35ef3e6930296c79b24bd170b03010a0306db0201a48689e28dc6f105d4899584f0e502d4d991c5a101f2cfebcb32ffab39d702d70b080306d90201b9e6eb92cdddd107a7b2b396849112e5b7e0c59111cc8e9bc30cfdd6eb03a69b1101080306d5020f0000000000000006830205dac98fda92a507c7a082faab01ca92dab956feef3ae101a11d0308030681023bba9587d088bb01b9b2b1b4f8db03c3eaffa5c538d69d997bec8d40933303080305f902579ae4a89ffa9b01a5a18f8cfcb701c2abf6b9e76bd888812388e315b1019301080305f5027fd88187b6c1d30297d3efeb928501cecdfeceef33eb90bf3eff97210701080305ef0201b2fcdaceb1f78d068882ba9bb39301bedfef988d01f3b3a19367fee3029cb701fd1707010a0305e7020b000000000000000003cc00
      (by decide) ⟨53, rfl⟩ (by decide +kernel)
  have blk33 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨103,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 457 0xa95020cf9d19ab9e2bd0edba9bde7a916a4ccfc8b18aba4c905e9ab08ed150708030a910223f2d4e984ca8329cca1aa9d9b2db6c6aef902a9a69f06d6e90deb771503010a030a8b022ac8abb0d38c9b01aeceb280a9bb01d68d87dded02bd87f78501fadecf01f8b901fd3108030a890241c7cfa1b8c49101c2c0b280e5d302cde5c8cfbd37dedaa12ebbbd18eb01b10b03010a030a830251cfb586f784ff75abe38dbfc104dda6b4db599fc113c3450b03080309ff0259a0c1deeee28f7dfed78fb5c902a6e2afd5d30294c9ecbb06bc9f950ae0e913c301a10b030a0309fd02019ec7a38c8c83d70194e2e0c0da9f0185cdebbab94092958b03919f01060309eb0201c0e6b8aaffbfbd05b6a3d0e19ba90cb7d8e4d3cd0bbe81eddd01aa9d994ddb3b0b03010a0309e10201f0e1aba9d8ce8b03efa6ed9398b16392e4a1b56ed0f99d2edfdf01aded039d210b030a0309d50202828ef8c795c3df09d4e09e85ccbb01e7f59eb7c97f8bac9501bbe1ad02a10b01080309cf020290d6e38eb0a68302eaa880cbe5e93ab3de98ed03d1ef8b0ed8e12aaf02bf03080309cd0202a8d590aba8f9bf028084f3b3f8af3bd0f1cd9d1999ce9b02ccab05890701080309c70219000003c600
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
  have blk34 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨101,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 721 0xdc1020ffbeda7ecbaa70cb68385c0c7668fa2cd26cbb7039d3b030108030dbb0215c6d0f7f8fbe51ab0c5feafff1da7e187cb27e6bbc115a9b32fb5570b08030db90236f393908fa3a50183a49ae6ecdb499da6939b2fb4b0fd0ff1f1289f01930708030dad025483afb0b0cdd12fe2f081b3c555b7b5d3fd0dceeed509f2d1049b070308030da30259e8a7b9e7de9b24ac81d1a1db0f9e9ce3f10892b5d704ec8d10c9330308030da10263f9b2c78c8adf01c2f7da9ccc8b02adfbbdcdd13d99d09d45f39764e701cb0108030d9d0201a3bbdffbadcdd106a69582c5e6ed08a6ecffb3a3439ff1e54cb6810cd1170308030d850201adba83da80a68b0285e7e788caa303abada5af953beebc816cb5b902dded09951707010a030d830201ba878f98f3bbff6d8ddbe7ca95709cfff7f31282d8f707d1d306e33b0708030cff0201c9d1a9d29195ef02a8d4abce96a906808cd5b5ab0eb38cc903caab0acd330308030cf9020281f3a294b0f88902ff8adf8cb3970791d8b78ba50da8a99b9f0ceebd18eb650108030ce502029e85cfd7829c8f03a7fa8982c29d08e3f4bbd095058cd6bbe171c3f901eb9b0bc71108030cdb0202a4f2aad0cff9a30db697e0dbb9cb18b6f8a8f3cd2a9aefab8f12bdd2810ee6c52dc77703010a030cd50202b4fef3edae96f7039ac888d589c562b5ab89fd27e6bbc127b1d97a8f02bf1d08030cd30202c0b4d5ddefa99b08ecb3c4fccfad03fd9bfbadfb0987c9b7ef028e908104b697039d1703010a030ccd0202cae9ccc4db83fb09ecc7f6d5e1d170d6ecdadd2ef2b1eb0cdff70db5170308030cc90202cab4fb91e5abb50fddf9d6978ea11cefb2cb9fbb1c9ae7fdaf0892b5d707a4bd0acd2103010a030cc70202e5ac98d3bce0f3068dffcdc082b358e8b8fad52991c2fb0897e115b1770b08030cc10202e4b9f4f7b3d3a711f6f4b682bec93bf18e88fcb10ceb98cfd704cfc8a101ded101e71108030cbd0227000005ce00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk35 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 5834 0x2cef0201b6de94efb6f311ef999bcf03f9dd9b04f7a10acd0b030108032ced0204dc93aacaaad52ef2d6aea52780f4eb07dffd23bf3106032ce90214fc9ee3ace48d1cb597dcd2a70af4dcc3a901edb0fd01c4b701fd150708032cd50219d6d1a1c2f2ff39e1d2a290a367c788b1fd11988ed902cbf30ff501bb0308032ccf0222a3abecbdaef30be2e4ca82fb1a8fc091db0295d08d5a97039d06032cc502289cb7c284ddf95dffb69acb9916d99a8dd509dfdc9d08fff11dbd450308032cbd022bd181ee8682b54e8196eca5af019bfafe87cb0197c981cb0adf814093610308032cb90230e5a4dfb584e33393f192b0fb239dbaa3bd03f0ae9f05f88b01a106032cb3023c9dadfbcc9df53f84d1bbaad109ef9e96d508c6c68d03caab7706032ca50244fa93dd8cc7f536b9949fc744cec78d559d8174cf1d06032c9b0245c3e5a899d3c10187d8b9bad1f901f5f1cccd9f269cda8d18c7a33aad01e71508032c990248a8bfe7daaaf701ca9781b081c72f959f9ecf37b8f68316ab9d03e3170308032c950248a59ccfe3f9c103a0b683dedc831cf5ade4a30b91a1c10897e10cf1210b08032c93024ddfa1b8aba4f3018adae290e39501c5bbd7edc939bf80cd599fc10a9d210108032c8f0252cefecccbdc850194cecb8fbba330cde1fdab05a29dfb1dbd0706032c89025583c7d792d3c93393e7b0b7ed0bb6cca9e913dd9d9f0489c703ed150708032c870260bdccede3c58d028cceb8a38da90395a8ecf6f12ad3fcd531cf9d4ac1110308032bf70278facfbbb7eecf03fbaf979ac3df04c4b799c28901d0f8cf8f01a4e9a502b1e1610108032bd702018593fbea9cd9e504d6f4dedb8d13e2c8c703afb702a30706032bcd02018b8fb9bfea828f54acfbe6c49d11aca28b9703b0f0fd02a8c903ed110308032bc502018eeeef8bddcfe11ad9a994f19d01f2cfebcb05d59d0cf121070308032bc1020191d5af8cc9eab502a7f7bdf48daf04dc8fd483bb03a4bbdf8f03ad87b75a9702e51508032bbb020197b9bcbdd4e5f101c081d4bc88bb0182a6c1e7d301a38faced4cb28739a94d0108032bb50201a9b095bac6b8ab04f8a5c9eba3af06d6a49593fd08bb8bf0bf3acaff12e1310b03010a032b9b0201b1c69883fcafff0ed2f9f3bee101a08cd0c902b088bf03919f05a706032b970201b496b0d6a680e902b3a3a0e1e68303ce9e84e8bd05e2eb96b902e7c6db03dabb06e33b0b010a032b910201b48e83a7babbb7048f8186c392b3038b99d4a1ff01d0f8cf8f29c8cd16cb0b0308032b8f0201bc98ea8e87b6cb05f7e1939a8fa13da4eaebf907ce8b9740937706032b830201c3ddeaf88ba49501d8e0ec80cda10f9084f79d15ced7d11dc8e113c301a11508032aff0201c3d4ddb7a1fabf03b4a0f7bfdffb45eed3ddc90ad6edcb0283f704b1030108032afd0201d5cc9886da83e326afe3bbefcf2ef7bdcf9f55b9c6f91bb3db3106032aeb0201d780cd9ce9d4dd0290bdb0baaebf07bf91d9b5a714b39adf19f89111b9610108032ae70201d780cd9ce9d4dd03e8f78ff9b9ed01ee8891fdf35c98cee94d9ca374cf01b10108032ae50201dcc6e8e297d6e30399929bb2b78703f19ed9bd8302ce94d38101d4dcfb02a2c70b0308032adf0201eebb86ffb3d59503b3f2a3e68bc903f8cb83879902c8a0dced018c9f9d01e99106032ac90201f69be7d3b69ee74ed695f0ddeb72a78387e301d4dcfb1afb57030108032ac30201f6909dafd2facd02ade98e8cd2bd12e08ef5e1129bcfad05f88b02d7070108032ac10201fbb0c0c5f8d8d332a698a8aedf01858d90ae8d7f878301eb9b0589110308032abd0201fedfce9dbee08501fa97ebf6feb902be96fef88703a4bbdf8f01f1d3d103d2dd610b08032ab7020284e2face88d2ef05dd8e8e8dddb90d8fd9d483cb06bae1cfc70af889ad0897e117c14d08032aab02028bf3ebe889dcb32bfb8699a19320f7dc808933c8ac8b15f8d929c1570708032aa902028bdac2d2989cc703e39be9e4c5ad07fbe58796e334bf8bd73cc2fd25910b0308032aa5020292eafdf1ebd6a101ceeec5c29ff304a4b0f791f505c6b8e7ab01d4dcfb4ddb02a31108032a9f020292b6f7c694daa908cde3eaab85ad04dfada79b8f4b8282fb0ed8e105a7450108032a9702029ce9c4908ac7cb0393a7c9a0fae904ffd88baa8b0bcf8f8e8102e4fbad15fd310708032a9102029cc0fca9c182a908b3c98cbcbf9b05eccbf79bef5aefdfed77e7ed028ec508ab1503010a032a8b02029c98b4c2f7bd870dc79790daa88d139dfee5a1f504e2fdbbc302dbaacb01f8b905f73b07010a032a850202c1cb88e19ef4e17efe8ff6e7f9039190b2cbab7abdf0cb0cb6d90bc75707080329e70202c1aca693b6c98504bedecbaad88907dcf4fbf7e109dadab2e109dfdc9d1dc8e10acd2107030a0329e30202ccc788caeaeadd04e8aea2af96b707908dccd5c50589e7fbdd06d9bdfd04bf971afb6103010a0329d50202d2c087da878fa30793a0c4aee7df01b1a9fae8f559c5fdab0bc3bb1ab50301080329cb0202ddb9c096a5deb907def9e5d9dcb978a8e6ef51fdc90b8d3b0701080329bd0202dd86f9cda884ab0d88bcd78b8ab701bea7e5ca9702828dbc8b0185f6dd01ceab6101080329b70202eca2e987e7abc902e3a5acbbdaef03a3edd9eec707e3faef1ab53b0301080329b10202f9acc4a9b8f7bd02f2cbe8dfd9d16be48bac9723f4879351c69d3dd101fd1707010a0329a10202f99a9ef695a18304d7ab9db9a3a1019a87eaceab019cfefaa94381d70bc721070803299f0202fdc99c8184fab505a0d89da696bd01ac8cd690c967cbf7f360a8ed01869101e71707010a032999020387a1cca58bee8b05bac6debba3a305c1c7e7f90384a0db028ec501cb07010803298d02039f87c793ebacdb01b69ad2f5bfb125c5d69bd905a29dfb09c0fb03870701080328f502039edefd8be1809f04f88397e4d98f0cd4ecef84d504dceee4b360a8ed019e8d3101080328f102039ecad887dbea8106e4fba69bcc9706e3dcb1d0b30bf3cdddc50de0cf853da5d101bfdd019307010a0328ef02039ea28dffd1bdc50ab8e5bb93a1e901a1abf1adc960a4a9a301bca39901ded101cb07080328eb0203b7bbd5d8a5fea709eba0b0bdc107d5dbe881099e8799029cef01a11d03080328d90203bf90dcca919b9302a5daa1ecb085099cfd819d03b8faa105d59d0cf13303080328cd0203beb8cfd0c6859b09b9cd88a5ddb30fafeda4f4bd18998ab18d24f7c6cb67c8b503cdc104b1080328c50203cfe2b7cac5e5cf3d98ea9cfaa522a3e4fdbb42e1a3812aad810b8d3107080328bb0203cf86deacd2fde707dffab5c28de104aff39c81990fbae7a1ff03feaca3019be501fd01080328b30203ced8f1ddd9c9f30bb5cadea7949902ade3bbfeab30c1f6a53afcd547cb01cb17080328af0203e4db90ab939b997991e797ae9528fe94e6fb12d092ed22c2e702a32101080328a10203e492f1bbe29dc306a884d2f9f49d1287e8bd989f08fddef4b108ebb2ad01e39f049b1707010a03289b0203ffc5c8fd91cdbb028cceb8a38da902b0abf18ce941f6928f38bba160ed01fd17080327ff0203fef8e9b699ee9d07c6c1efe3b0a50dcda5ccc69b0b9ba385ed1794b0c307aaf701e707080327f90203feac89efa28eff0d8df3cc8aded70bbf9299e1c7038ae8d5e30cb6d91afb771703010a0327f302048afad7f9d2f3ef05bfdfc2c0e0af03c38b858ebd6aa3d4fd01b29fbb4ddb02e507080327ed02048ae0b8c6aaecd907a5a4b5ba8eef0b839e9e859504b6a1e6ab5ac8a101869101fd1707010a0327eb020498f799e2c0b6970386fcfda2ee9503c1ecc996cf03b4f0c8ab04c7ebab02a8c92103080327df02049c8199bbcf85e304f6d7b3a9d2b102a6b0d9f8db4092958b35a58f3aad01e715080327d90204a1c291dccad39102dd959aacdfb54394e8abb310d0bbb90cb6d916cb4d07080327d502049fcac9eac396a712f6a6eae8afab4899ec929cbf12e5f399d104a2ec810389f505a707080327c30204b79396e9e1a29302c0dfa6adee9f4bdad6e79d3980a2813589e112e16103080327bb0204b5e6dae1da85a70dda97bacee6f104c6e0b4d4eb5c98cee90bfd8709d71103080327af0204cb83b2a6a287a505cd90c685edd90bbb93deacfd05c8a2f8fb01e0dfa9019be533070803279f0204cae5bce3c7feaf07c397a2bba88f0694b792c5cd04aadc87f92aad8105a70b030803279d0204d9eeb3bbfbf0875eb2f699a8c914c48c8cf108c6c68d09f2d117c14501080327930204d9cfd3e1b2878d02cffcdcf5958f13ded8f09b02f5cd049b03060327910204d8f3b4d1d4cc9f08a3adb2f4e8b701bcf3a0c4e37f8bac953eff97028ec502e5070803278b0204d8b5f59cc0faab0bf690d3dafbad11e0c4cc84ed0bf2a5d2db0cb997f111e8a108ab31080327870204e8ad94e2f3b9990188ea9ffbcecd2ef1d88cdb19bd89cd07dffd07eb0b01080327810204e7ceade5d0bc8306d9bdccb1b7cf06fb8aeedd9503a98bbbb902bffabb03acc902bf0b07010a0326fb0204f0f4a4eaa69eb708fad2b3c1938d03d398df8ab904eacf89068be50deb61170b010a0326ed0204f0b3f9c7cc88eb0ce0c88bf980d503d3b9e8deb907e7cd9eaf02dbaacb03919f039d170b010a0326e90204f093e3f69efe850eb9ccbce888ad1d9ee3f8b2ef36b9949fc744f287f963c0c701af87059b03010a0326e7020586a8d9f897cbd95fe6c78afaa953b5ccd9d337b8f683188d8702d70301080326dd020585c4c8caae83cb06b6b9d0c7b1bf06c486bfce8709e4ddc5cf60b2e958cb019307080326d7020584bf86e2cbf8e30dfeffedbd86930eb3bdd09bf93adbb3ab9716a0b6ab0adf8139a93b07010a0326cf020583daf5b4e2b0d5139cafeb9cdda34de399c2c4a32894c287cd0bdeaddf09b3dd09d717080326c90205839894c0f1aba117cc8698bfd89506e4e9a7b7f703d3a8f5870c96b71dbd6101080326c502059ad5ececda99c901e7b8a58a9da1468fb5bd8b0191afa7dd01d4dcfb7a8f02a307080326c30205a5cccf93dab8b960f9aeca92fb019b8dcaa19b1980d6a915f8d919811507080326b70205a8f3a6d89688a905d7aec98ffab502998fceb59b03cdbafee901a8eedf02f5cd09953303010a0326ad0205b1f8c3f2cafeff01ccd7bbcae48912abecc1d70c96b71981330301080326a70205affcaec0afa1c10f8cadfaff83f930feb895cf72c9c183569eb929c1210b080326990205c4fd92a5eca0ff03f9c6b4abaca903ad81ebf3cf05e7efe701f1df01cb11010803268d0205c48dbfd6e6b09d09dddfc791c7dd0795d6efb0d10cba93a8b10da5bafd47cb3b0b03010a0326870205c2d3b5fddcc9cf12f6bfece4fadf46b1a6d9fbfb28af9da78112a4cd8d18c7a3288d0b07010a0325fd0205dbce96f8ccfca112e7c695e9f2953585bff9e88317b6e7db8d11bfd99d1efba10daf0b080325df0205d9bee685d7d8af1fe8bcb99bc6c90185d887fe86b101df90b38abf0191afa7dd0199ccef01ded11d080325d10205fac9f5fdd0dfdd0386ddca8183b503d482a783fd05d593c7a506f9b1950bc3bb1501080325cd020682b0bf91b6fea50589c0c1decfeb0b99dacfc1cd0ba7b399f705dca48303afb705a74d080325c102068287b58eaa98db078b94aca6f6b305bdd7ad8ff906e1d7a48305ac9c9d07aaf708ab3103010a0325bf0206818c978583e7fd0cfded969ca7c906c1a492d0930491c3e8e502c5a0ab58cb01bb03080325b9020680ba82feea9ce910faf0afe8bdd701a8c19ddbc71fdfb7a70ef48f01a10b01080325b502068090f8fbddb79f12d1cfb8b5b2b126afe3bbefcf0d85c7ddad10d0bbb908fff1610b03010a0325b3020694acf0bf83b6d501feb8a98cf8d303ad81ebf3cf02808d82d708e0e70bc76101080325af0206a3c680e3e2dddf06b2a3cda0f6fb17eed89ee1bf33a8c98ca721efe599049ffd0acd0b080325970206a2998dc6f3ee970e9aa586eaafa12890d4d5979f2894c287cd159de4fd10f0dd1d030803258f0206b5a9938885d7bf0a98fee492dab5038ca1b3adb94dceecfb23a5f12fb5210b080324fd0206b4d0a6c5ead8930e91efa996d3d708cee3bbedf10cc4eac4c138bba1288d2107080324f90206b3cb83e2c299911491f1fbc5cccb06b58eb4f4d102828dbc8b03c99ecf3aad02a30b03010a0324f30206b39ecdc1b4d9bb16819dbca8deaf169bc3f9d1e10fbae7a1ff13e2c8c70489c703ed1d080324f10206b08ee597bb9cb5288afaefd6fa8d05e591f1d28d0483eaa49902d0dacb29c13b0b03010a0324df0206dbeaf9e6b3a9cb069fbaebd5cd95068a92dbd18701ece8a2b902d4cbeb04b69704e1170b010a0324d30206d9d1b4cbcbb9df129be698faad8d149c8aaac0d30197c981cb02d1f9b701aded4d0b07010a0324c70206d8c4d1fe97c1e918b3c8c7d6a38b01d8bace99cf6289cca977e7ed02cbf302a30b07010a0324c10206d6da82fd96a4cf22bbf1cdd890a5028ae8c999dd02c2f4cbdd03e6fb9902b8fd02a307080324b70206f8b8f2d6a587ab05ce989fcac6ab09a9efe4dad708e6c2bbd108b0b8ad01e39f7721080324b10206f7a6b0ceef80890bdbe487e6dda306e1a6b6f69b03b18ea39d61af9d0acd0701080324ab0206f6f5c5a1dcfdd30de5b8bbd19ee3649ee1efff50eff9990db1d709951701080324a90206f5e3839aa6f6b113eff5f6eac9b901a4c0b0b8c354a58eb701d8dee70188d502a303080324a30206f581acc082f1c517c996f0d4b0a32ef5e687afb337be80ebf50ee8e2b51ab5f33aad4d0b010a03249f0206f4d0c192f0ef8f19e78daf88f1b3158af1cab2e54df8eac7369feb7f8d039d3303010a03249d020790beecb18785db0b97d685a0c3a70ce186d2c3df35d1e6a330d3fd58cb4d010803248d02078cf7f1a09bdadd1d8bf8cadd9a8f48c1daafdfc92b93cf9bd52991c2fb0dfbad01b10b07010a0323fb0207adf0f1eec3faad01d3e295db80db3de3e2f69374b3a08f15cdb1771701080323f50207acd3c4a6c2d29707e3a8f9f98b9106e0f6dfa7a91fdfb7a703cdc105f71d11080323ef0207ab81dcf1969ccf0ff597a2baf9fd11f8cab0fced06d087d7db01b6cf91028ec506e301080323e70207baa0b495aab59f0dd3efa68ba5d92b8f8281e79b0ae0eda7b102a59eb101c4b702e51d080323d70207b8fff88181bfc913fa808ba098b71dcb80e6fa8d35d3cfe6f51a869699208dcf21cd6107030a0323d10207cf90e38ca798f307f5c7e0bcdfbd02c4d2f8c9eb6fb3e2db559d811afb01fd1703010a0323c50207ced9f2f2bc95c509fca1bfd691d705bea6b7b29506e8abf0a90cfdd6eb03cdc1611707010a0323c30207c9c7b0bcb7ed9d22d8a9eee0ed9f1dabba9bdcff42aef3e79f239b899d0186914d01080323ab0207c8d9d088e1e6c126e68f97faa29723a5f082d6d915a1d6d9d940f0869d3fdbb101af8704e10b030a0323a70207c8a2dfeef6e3932984be8c8eec8b0ee4efce918f01a6aca1cb76958b01c4b702e52107030a0323a50207c7b4ffbba0dcb72ce9bed7a6d6893ce58dbcfbfb32f8ecb1c535a2cea106b0a91fe711080323a10207c690aeeddfd2ad3383dad4dcff833fd8c4e2878f2fd583c6cb4b8282fb01a8eedf1dbd150803239b020882b1ba8991c2a302e4a8d69fc2eb028ffbdfc7bb208c8de128a7f71afb77070803238d0208808d86a1ddc5cd0da7f6fae18b8f0182a6c1e7d301ccda90e102bffabb2aaf0b01080323830207ffd2c8d9ecdfef0fa2f9c78aadff138fac9588c118e1d5ecad01c9b2c147cb019307080323810207fbc49ed2f5cca122a3abecbdaef30acfe0faf0cf039d8880bf028e9081028ec502e511080322ef0207fa94e5fba39b8728bedbcbd0c48716f780a3b98f20cbef92b506e8f4d10a90cf0daf31080322e90208a2a5c99fee9fe705bae2c98a809502e684e384ad0384e7e89f01e8fe9960ed01e711080322e30208a1abeb87cf9ab309d2cfa598dc950aa6eefbe7b1068bdaecad098fb293018ddb0387170b010a0322df0202b100002dc700
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
  have blk36 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,2,true⟩],127,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 452 0x3b302029e838cbff4f4a7498fa8c0c6d9409bd3daf50fd8e6bb08de9904e1060303b1020f97cd95aaf1ffb519b8f4e9f9f6e50696fbb6cbe512e98fd30399e308854d0b03010a0303af020500000389021b98abbad1f9abbd0c8baad9b7cb832bbeeaafb2991bd1ca9ecf01dbe5a30389f503e307080303850203000002dd0202b7e2a4f4b1aff90184b29dccb49b01888392a2bd0191dcafd72b90d34ecf01e711080302db0203000002d10225f89e93cfb086c11dc6c5d9e688ef1fea96b39eb9209ccda4fb02e4fbad02bef104e1170b010a0302cb0203000002a102010000029b0204cfcec5a4a49cdf0890a68dec9ef50be881f68395069d98cf9b09aa99b507fee505f73103010a0302990203000002870201000001f90201000001ef0201000001e50209c9f8fbf2a48ca320f5cb8bf3c0a721fa8ee6deab0f9084f79d10a2bb8b0993e705f73b03010a0301e30203000001db0201000001d90201000001cb0201000001c9021bced1a2e6afc98d26e1f0d7d2eaed1ac4af81e7f71c9ae7fdaf0199ccef02a2dd01fd1108030200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
  have blk37 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,2,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk36 (.nil))
      400 517 0x7d90202cbdaf7d9e1a8f503e3dcb3acbff903b48ee2f1ff179ffcdf03f58d059b5707080307d70211a5c89089c9bb971ff596b0a9e4d118cfd397ecfd0486c69fd501b3b79158cb02c701080307d1021ffde985fef3bbdd3cdf94dfdd80cb01a181b3c6cd914fa0d4f2c143e08f8929f2872dc71503010a0307cb022a9ef4fb9a88a1b516aad186ed99e50295bbf6aba15aefdfed3b99ad12e13b01080307c7024ad7f3ecadecb4b702c4d1e0daabfacb01de9b9b96e9b101d8efffb3dd09998ee5019385019301080307b90259f497a6c4ffd6d50297c09d97dac6d108dfb694f2b7ad02b7f8a1869101949d80c12edfdf1fe7210b030a0307b30268bdb9c6f0c1a4b502ccc1dfbc84929751fd87f191d101aba0bdfd5389af36ed6d03080307ad0273b2bee2bd909ccb01cff598af8f949301d0e2f19aaa813dbee9ebf105a3b5f30489c709950b03010a0310000005ed020ddb87f7f3a295832beecaf1948fcd0fc5ccac89cd0af3bca0eb09b3a4b3049ffd08854517010a0305e7021bcbb491eca1baff05e08396eaadab0efde7d7d7e909ccf3f88b04eef8c12ba101bb07080305e3022ed7a0cea9eaeb8d01a8cf89a494cebb5efde588c5d314cee7c6f910f1fccb0dfbad01b101080305dd0243df81cae7b1dcdf50e98bd2dcc0e30fdb90c1f2d7069d98cf9b01afbabb07bd0b03080305d7020900000000000000000000048200
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
  have blk38 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨59,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 444 0x2f50217dce990fec49b9d5bd69b81b28bdd1099e6b4c6d70782f2ccd901b8f9a539e701cb2107010a0302ef0203000002d50211d9c4a683ef94c704c5b98d838fb704f8d9aeb2d50484fbcf9f0181b5c96db7060302d10203000002bd020db0d8a1a9ead0d71f8ddae5a7f08b0396c3a0e3d309cd95c8a902e8b29502a69502a115080302b90218f2fcb2ecf9a8a10deed088c7dab109f4f088ecdd02e6f1939b01d3a1e90183a77711080304000002af02010000029d0204f3a488f2b9c6af0992f3eda09d8301d092dbbccb1b9093d3178bbd0cd121070803029b02129c8fd4e9f1bcb516c79f93f989e914baf8cc80d76280c6870dcb8f11b957070803029902050000028d020100000289020bf998aad7ceabfb0ad0dbff8ce88102fbefabe8ed01a8f5dff7108ced05f70703080302870203000001f70201000001f3020dd3b6b5fa85caf716bf808ebdb59313b19abf9dff01debdd9db46e4830cd12101080301f10203000001ed0201000001eb0206e9fbc5c0fd9cf501b995f8a5dfe145d29dfcfb0ab0fd9f2dff57060301e90203000000000000000000000000000000000000000000000000000000000000000000000000000003b900
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
  have blk39 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨59,1,true⟩],127,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk38 (.nil))
      400 523 0x5b702078abcf3b68cb19b12e4f6c8b1eea90cc8a9b785e10cb4c188f505b693d944bb57210b010a0305b30216dfeed08cd89cc94dc4fad296fa8f01c3f69c95dbb753c2a6ae9513c2dfbb079aab04e117080305ab0222eccfbefeaa94a54fafeaa0c1e4cf1084e0b9d1890782ed88810287d79f01859b01fd2107010a0305a5022ae5cfd6ccf6a0e55ed6e0a7be90f34de6f7a2cfe1028ef3d2a90194c1a926b17f0b080305a10209000004d50206ba88ffa1c3888d1085c6daccf9871287ed8498e9039eb884cb7bec8d61a501bb1503010a0304d10214fee2a9dcf0a9af129688cbb7d8b307f48a80e7e903ade3e5eb0188d9d30298db06c115080304cb0205000003f30212d197d5e3b197d52883e1d7a3b0a108dab7ebb5b501b0b6952fb502e51103080303eb021ef680fed6e9cf9316d4e494eda5df01a2afe1b78d0e8ccab108d98d1afb7717080303e70205000003d90211fddbcde1cde0f736f7deb28d92d920c5f784bbe10ec48ee3bf0a9b95ff0bb9a907eb17080303d3021fad969f91b9cced03cffe8e8eccd903bdfa8794bd0181c8cdd711d8cb2fb504b117080303cf0205000003830209a298f598ebd8a102e2bad296c93bd3d8d319f8910bc7571101080302ff021a85eb90f88290dd22b79a83a0b0d73cfb81c7c0c31691aa8da701c2ceb90383d302a12107030a0302fb0205000000000000000000000000000000000000048800
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
  have blk40 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,1,true⟩,⟨29,2,true⟩,⟨59,1,true⟩,⟨113,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1071 0x10cb020588bfe7b195908301da8ca1e394bf13a7c99d06b0a916cb07060310c10206a0aa8092c488b138abc79ab9bb119898cba104c9ac8103aab301cb1703080310bf020d9beee5a2e28dff0c8fb4d5dfa1a317d7deabcbd10280aab4995af48301e39f02bf01080310b30212f9b6c7ffaeae9b1fbff0a7f1d2870aa89390d5cf6dedcd9d67ebdf6abd02bf01080310a90214a7e0b1f2dcf3b907dbeca0c191c30cfb9a9d81a11187d2e6ab0494d4bf01eb9b1103080310a70216cfcebf82a7e4850d85fe8eb6eef905fdcaeddebd01fdc5ccaf4c8c890183a73301080310a30217e6b7d2e2bfefc10ce2c595ef809d08e8e9b3adb10585aca7df02e8b29505c1d1059b2107030a0310a1021eb3a1e3f68ca5f546f2d7a9ebeaf541edcaf0a1cb13ded8f09b01eaced16fd95711080310950221f695f7a19ce0b5488aacfee79be10fecc29de5cb079585e1e504d9eb8d03c18503ed010803108f0228a692c7c5df8ed708fed1e398958d09e8a88fcdfd03fc85d6870b93c10b8d0b0108031085023098bcd9c5f3d2ff34b9a4d6c3c0c52181c5afdbab05dae6dc8f0295f2ff01f8b903ed3308030ff70235c1f393f5b984cd7bbd8ae1b1f28950c5e2fea5f7018eb88cd0cb1df884ab0aa98b12e1170b010a030fed023794a9bee9cef9e3408082aa82a4a920f08ca4e5c30afebe8ae101e1b4fb1ab53b0308030feb023be39cfad2808ab501dfe7c3aee0fc9702adbebaabf3a303a5eec1e3df07c5deb6a301fadecf5dc97717030a030fe10240f2e686cd91f0af169ee391a18ca10a93eaf3f8cb07c5deb6a312dbc5f51faacf43fd02e517030a030fdb0244dcdfae8e83cc99018399b0a8d3a9f303b6f994a3f6fb01d1e481ced533dc9a8f1dc8e106c91503010a030fd30247aabe92b7b7f3e965f4ccc0d399d30fccecd897ad108fd287c90ef584bf06cced08e70108030fcf02498de5f5a596d59519918d85a08df913fdd989ded9058dc8b79b02c5a0ab1dbd210708030fcd024af2b780eda7f2d961a0848bb1e6e945928aa7aedf30e7bbd72099ed39a9772103010a030fc9024c9ebe83d7e9999d02f5c9ccf68d95e903ebd3e6dbacc302ccadc891af028187feb301bfb4d909db210b030a030fc30253e88dee948ec0bb0a8393a7dca6bb07958dd8ecf75c83e6cd0facfd04e1170b03010a030fbb0256fc91c1deebd7bf39dffdf0d68ceb32e0d2dda725fb89ef1faacf08850b0308030fb502629eaed288fbefe1028dc7ee87b0db9d0297a4bb9095cb02b294c4abdf27f3b8d57bec8d01e39f3307030a030f9f026291bcd9bbc5ade303b2f383c594ef9128f1f7d8c699119df6a38b02e5f8dd43fd02bf0108030f9d026daec8d8f386fe8f01c9d2fcafb5aae90181d3e0cccc9317a9cac347eced1dbd170308030f8d026da08ae2ded68df902eb85f9b2b5e2c104cbd7f4fb878d09bde089f09943c3b5b301c2ceb9018e917707030a030f8b0235000008ac00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
  have blk41 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],167,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 428 0x2f9020ec080e2a8c3bcaf1682d0a8cebfa7099dc2d5ddf701a8ecf29f01afbabb019e8d059b5703010a0302f50203000002df02029ee5c7c6ced9e302cef0b1b3dde503a2affabe9101cfccf28302edbba703919f06e33107010a0302dd020af1c9989ae39ce302faf198cfb4cf2aa6bbe4cf0884f2cd0487bd07060302db0205000002c90201000002c10212b8eeac8399bddd79ecfcc088a99d01bacbf2ada8e1048fbeb3bd03aa8dfd02bef101a107080302bd0203000002a702048fd1ade7e1c1c50289b8bbf0aecd0197aba9b1cf52e6b7eb61dfbb0195d7059b21080302a50203000002a30201000002990215d5d192d583879938e0cce791fecd0dfdfbffcaed0cf095c4e301bfe9fd4bb501a115080302000002950201000002810201000001f1020db08d99cbf7ad8914cdc1c6bcc0db16848796b6eb06becdbfbb07ce8b9706b0a90f9b2107010a0301ef0203000001ed0201000001eb020982acb781aabc9573afc1f9c08151d0beaea91a839ad50e82b706e32107080301e902030000000000000000000000000000000000000000000000000000000000000000000000000000000003a900
      (by decide) ⟨83, rfl⟩ (by decide +kernel)
  have blk42 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk41 (.nil))
      400 428 0x5b1020984e68abeb599d70296c793a3da8302d4c7b3aca321ccfcd702a2c7170b01080305ab0213c9b5af8be9e8b90af1c4878fffbd06e9b5bde2a303def0e78106abe7a709edcb02bf17080305a5021adbcab7dedea5ef01d6b7e8b3fea30197acf1f4b706abe7a7058eff0b060305a10207000004870214b69abe8fc9daad19c282b69bb4b912c6fe90f8bf0987ae839b04e0f88906a79f02e521080303fd0203000003ef0209b8faaaf4c6e88305f5bbfa81a78301d8a2f2c19301ce92be8b0ceebd06e33101080303eb02148682aeaadbf1ef0fef8095f8b38901c3b49892bf12d092ed0897e10deb7707080303e70205000003b90202a7c58fc79db0af04a4be979fe7d96888c7d3ef3188d78b10a8d709d7170b07010a0303b70215848c95ddd7a7e504e8d991b8d5ef01b99ddafa930bb8fe8d0988a707bd3b03080303b1021aefb0c6a9edbca3389989c6b4a6c330d1f5cca5d901dcd8c49b4098df50f10603060000038f0206aaaee8f0aedf9b08edb296e48db30cfeaaa59bf907b293848d06d9bdfd0282cb570b03010a03038d0203000000000000000000000000000000000000000003a900
      (by decide) ⟨69, rfl⟩ (by decide +kernel)
  have blk43 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk42 (.nil))
      400 502 0x7d90265d3a69fdeeea101b0a2ecaab78b0293c28bf2c7259a97eb109bff24bd7715080307d70207deafcfcaf6b0ad07f5aaad91b0cf0291eaeb91e128b6dfeb04efa311b94501080307d1020edc94d88edb94c309ac9db391f8db07c48b8883a701d4b3a5bf01f1a2ad03daa7039d3107010a0307cb02138aa3f9d5eafde32ff4a9ca86cdf91bdec2e0b28f03cbeff8bd04cb8abd04efa307eb0b07010a0307c70223d3ccb6d3e0d0af0fddfcece39ab70294f3c3b9b936c4fead1cd6c560ed03ed0b03010a0307b9022a8fdc97b9cadcf751aaa3c7fbe58101c5ffbdf9bb8301bd9b9dcec127bf99a53bd1d509d731080307b30230f9cfb280e6f09767c1dfcec0d29b5dd2f5e7ba9742d0dea0ef04d8848101ffab01fd21080307ad02368893a0f8c6eae92eb689ec82fb9711b2affefdc3148499cdf311cacca10ed8e10deb3303010a0310000005e70203e0f4a8ed8399f90e9fd8fdbae5a510a3faddd8c703b18ea39d09b69f039d1507080305e3020dbb8795db9887c70df4d8a893ea9b13d1ccae8d9d60f49d9501fbdff306fbc90cb3170b010a0305dd021797d083aee5c49b0b898a98f9f5d721beceb8eeb70bb289dd8706c391b309b69f06c1210b030a0305d702249ac4e7a2b1ee911a87e5e7d9c907bacac8ef0781f9d305a9dd09d73101080305cf0209000000000000000003f300
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
  have blk44 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,true⟩,⟨23,2,true⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨127,1,false⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 453 0xa870202a3bfdcad95dc9f0794eed3a8b4c528e8b1b885208baba90487bd4d170308030a830205daa6f2ace8a0d10b87def7d5a8990db68bd59ccd08c8e9f3d101c3fa8501c4b7049b0b03010a0309ff0207b9a6aacfaba2d109c0ffa781bcd108b3d3dfd1bb2991c2fb05f18906c12107080309fd0216b8f1c3d1d0e1f7529ddba8a783e130cda0b78b9f2f84fccc8312deadb908c2c30bc74503010a0309eb021fc9a8edd2a5f3951594d4a9eff59b04dd90a08edf0281c0c6f50489c707060309e10228f9e5d8cbbecfc50194c9bb95d9d1c14896c387cb8b4ab6da998b07c6eac703afb706c11707010a0309d5022ebca2a5eea7b4836ae3ae85acfbd50d8a9bea97cb3d99d09d10f0dd0cd11d03080309cf0230e8f9faacfeb98d1bb9e082f0b4a312b7e4c9ee991aa7d4eff909b7ba8505dbc1039d45080309cd0234dec0ce93e68cd701bdf4dcc6cebf9b2bdee6db82ad0ceab6fbf304a6c4cb02bef105f73107010a0309c70238c4dee998c6dbff02ebffc484cf88f1049cfbddf1dbbb578fc3e49d0faf80c11a9acb039d21080309c1023d968dd1cade919301d6dbf9b5a291e902f9afafa998e321d5c285c106ebf4992aaf02d70b080309bd0217000003c200
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
  have blk45 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,4,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 507 0xaa9022fc9acbececc9b1e978091da9b21b2efaabf19ecb5c936c38750f102e51d07030a030aa70206ac9adab4cff9cf0ba9b599c6d2a909ee89e0a1d30884d3dee102a8bb874ac101930b07010a030a9b020885abf0f997ec9d3495b0c0f4c8a959b8b6a2b5e10c89f9a39d20ffc902bf150108030a970209a9deab848eabbd11d68bfad6cb810cdabcb8f0b704c9fcdceb0397cc9101d6e106e34d03010a0308000006ff02068186a6caa6bde302a8feeef09ad93ea3c398e329c0bae92c8aa317c16b03080306f702030000068902039ebf97c290a8cf01dfc0c7808dc975b9d4dc8b2bbb81a904bb9d1c8d210b080306850203000004ef0202babdf8a0d6a0ab03c594eadeb8c309819ce5d2bb02c9a8afd90189c4952ba15707080304eb0204eb9dcf929aedd3028e8cbee5a919ecb5c917f7ed01cb15060304000003850201000002e30201000002bf026cd487868fd7cf0493e7a6c8a5079feef5b309d9819911d8cb18eb3301080302000002b50229b0e8ccaab0c91aabf8b1e99306fba1e8ab029efcad6ed13307030803020000028d0201000002870201000001f70201000001e90201000001e10201000001d70201000001cf0201000001cd0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f800
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have blk46 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,true⟩,⟨17,3,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],97,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk32 (.cons blk33 (.cons blk34 (.cons blk35 (.cons blk37 (.cons blk39 (.cons blk40 (.cons blk43 (.cons blk44 (.cons blk45 (.nil)))))))))))
      400 774 0xde50201bbe2cffbced3a902a3d6d2b98e8d01968690d8bf78ffb934ab33070308030ddf0203d78fe3a4fedae903dcbd98b3c7c101e9f6ccc302a8bb87038fd14d070108030dd90205f4d485ceb9cde102fab3d4e4d7bb02cdba97f79f01a0ca81e115f8d96ed1570108030dd30207eddb95d3ddd2e926abe28fd9c4a72ec2ebc1b28f338181df8b02dc88eb03919f0fe70708030dcd020b8aa5e78c81fae705eaec8dadf0f97782aeddef27afebf723f98308e7210108030dc5020b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099f0201d9c9caa2f0e3b101b5a5c5c794b726e6ae85a908b9f8f711effb18eb15070803099d0215fa909acdaba5a90bb6b4d38a96ef05f583c594ab03b18ea39d04b3ec8302d99f02c10b07010a03099302268dcda7f5e8988119d9ccffa58cd52ffcf4bf8df32ff8eadbf12bf8a28b019e8d03ed070803098b023acae4a5c8c6a8ad07bcfccbdff4c703afbb8ab7cd01c18abe9502eead0deb210308030981023e99b7fc80a6a7cd40c4d3acffbb8b6ac8ee96a9f311c183d8f3019ac89106e33b01080308ff026acffbceeba4ddbb68a0f7ff9db09f27fe93fdf4eb1daeb5a3c50298c3bf03daa70fe70b080308e90277a7a89ecdbfade32ad9e2e1858e830ae1adeb95db03b989a0e701acbdf90193fb5703080308e3020181df82b5e9a1ffab028ab68ec6e9a2f3029c8d91d8919f18ab88b7d911c6e2df08d98d0e9b5715010a0308dd02110000000000000000000000000000000000000000000000000000000000000000068300
      (by decide) ⟨48, rfl⟩ (by decide +kernel)
  have blk47 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],311,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x3a50234adeae0faf9d145b3978698e50be4b3ee871084d4d7049ffd0cd11507080303a30203000003a10208da8db784cac9db16ae9af991fc852c99f4f7a68901be8e86af01c5e4a94093571703010a030399020300000399020ad4c2b6e3b5d3fd0691c8fd97d3d501d5fad39bb554aee4b95fa5af15b10b03080302000003850206eddb8aeed2c7a31ea284e4f5cdbf199ac4a8c6c331f7aaadff0482c5850885a30cd101080302ff0203000002fd0201a4ae96a091a7fb55e4e9e7d8d33cb3d097a532ddddab0897e1049b0701080302fb020abcee818ab89adf10bdf489dddfd50dfbf8dce5a90dac98e3e90af49df90cc3b104e1210b010a0304000002f10201b994e6a9e5c69f01cebbbbf7a9eb3bbcd3e4df14a1ebdb0bdfa70b8d170b03010a0302ef0203000002ef020b86b591faa8b4bd09e8a3b1f88ae107848383c1e302cdffdb8f02fba6a77a8f02bf1d080302000002eb020485d6ddbdce89fb01b8ce9191b7f55f87cb87db5285a68b11ddd901fd1d01080302e7020300000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨155, rfl⟩ (by decide +kernel)
  have blk48 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],271,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk47 (.nil))
      400 473 0x48d02268ed3acabb0eb24a7d5f4aaa90391a2acf50183aea31afb170603048b020289e3fba486ee9f04e290c4fafd93329782a6ad44ff8d43e1790301080304890205000003f7020398f093b2fcc1cb05c7dfc5a5ccb701bbbd8794b701aeead3fd6bbaeb74cf02bf0b080303f3020ae8a0f5e3a3a99312ebdaebbacbd909d385bb90f15dc9e48333a3a524e54d0b07010a0303eb0205000003eb0202ddedf1d5dfcfd101a285daa2f59701a8eac4cee75aefdfed3697e101938501bb1d080303e7020adbf5a5a5e9c9c307fef1f196a9dd03f4f4b1fec3029e908ef70298ad81039ac308851d07030a0303df0205000003e50204ef8e9aa59ba8e503d580bbbae3ff118debe2e30ee3c904b1330703080303df0203000003cb0214c7a9bbf39bf720f6f49cfbb310d1fffbff0ee5b4b10d8a932ea91701080303c90208f8f4eb9c93def718dc8bb0e0d8db1c9099e9cacb0298b3eba701eaedf101c79301e70b03010a0303c10205000003ab0207a0c0a18baab5bd07e6dce490beeb01b693e791837a9082c53acaff43e17911080303a50209b68299b6cad3bd34b7dfdbb5aacb189994a6b6c712a0b49cb50edcc0ab02fffb790b07010a0303a3020500000000000000000000000000000000000000000000000003d600
      (by decide) ⟨135, rfl⟩ (by decide +kernel)
  have blk49 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],251,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk48 (.nil))
      400 466 0x4eb0271e299c9c6a9b501e3f8b0c4e0c501e088a0ca9f65d6e8e71d809f21df4d07080304e90203dddbe696b6e58d01f883f5bcb5eb029aac9be8c902b8bfd90183a7771101080304e50207f9f889abd1f3f707edfa9b8fdbf305958acd8ad306a497b1a33fb1f124bd01a10b03010a0304df020bffab91cfce9abf24b2aebdc5fff522e6daaccef112c9f3e2cf0eb0c302e51501080304d90209000004c90205f4c28bc6f68c97049afbc6d8869f0397dca2aaef7a9082c5279eb931cb01e711080304c1020ab19e8ac9e4d6db16c3e1e79bdee11eb7fcc0c49f2de4dbbca103a8bddd04ec8d099507080304bb020bd0aafd87c8f7ed3bdff9e0868c8f7fc0fac1abf90180aba9afeb18c2c88903afb703ed2107010a0304b90207000004ad02079bbdc7a1c1ebed16f2dbd7c9c8bf14d6ed8692fd15f8f0bab30db2d7bd02b3b904b11703010a0304a3020c879fec8ebeeeff2786fddbd4fd8b49f099f987c30fadcec502dded03e3060304000004930206f896f1d2baec990dc3c08bb8cdb108d9f3e5f78d019fd0d7e71e88af02eb21010803048b0208e3c6f7d486a2d705acb99bc2e4d901fbb3f78ff501ace382dd1ddfeb099515070803048902050000000000000000000000000000000003cf00
      (by decide) ⟨125, rfl⟩ (by decide +kernel)
  have blk50 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],233,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk49 (.nil))
      400 456 0x5fd02018cc7819386ddd702e7b9d2f6b9f15fabdbb99f48b1acff2292c917c101fd3107010a0305f9020392ffef87dff5fb0e97cab3b5dd990fb5f9eaeebf0d89eacffd029fe5d5019eaf05f703080305f50206adb2d795d1a2d70ee382e0e483ff04f1da8cb5f903c9a79e8101b2b3f556995715080305ef020ac68b86e8e4cacd19c4cc97f6eaef3aa292e182d11d9ce6af9338aeaf890ac8bf09951d080305e7020cdb9198e3f1ed9d16e19ddfc1a5d30fbcf8f38bc1019392c48902f1cf059b1d01080305e3020b000005c30202c1f4a6a5f49ce502e1c99da7cc8901c8e4beb8c77a9082c534a8c505890703080305bd0208a49194e5e2f9d518ae8ef6d18dad1692e8858fa509def4e1cd04829d9505cdbf02bf07080305b3020cfdb394f1bac3c91f9df594a8b4e902edaad886a101e183ccd73cd1fb23bf5703080305ab0207000005b10203abf288cdabefeb4ddedb81f0c34af3aa93bf02a3acef5ca1790b01080305ab0206e9e88a91b7f7c719c4efd9f2c6b115efb08391a910f986bbfd5ca2bd01b0e3039d03080305a5020998d08cb38ef78b24decfae8cb2c515efb08391a909d2ebdf914086d958cb1701080305a1020700000000000000000000000003c500
      (by decide) ⟨116, rfl⟩ (by decide +kernel)
  have blk51 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],223,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk50 (.nil))
      400 651 0x6ff020382b8bea2d3b69103d280d5adc0a903eacfe8a2c30182b183fb028095db0deb1701080306f70204d2c4b0d0a7d1af13a8c8f6f9acb30cd0e4caf8ad0affe890bf04b4f28101e9910b03080306f30205d0d38fd1a8a29705988bfaa2e689048d87beee8f028eeab5850ec4a702d70701080306f102079ff5dc98d9c3cd15dec7839af39b06a8dfafb6b309c7eacbeb02e18abb03c8cb06ed4d0b010a0306ed020d8aebf3f7bc96eb39e0b4c6a9e6a745d2b6ac8ecf2fd5ed88fd58b5eccf0185f6dd018dcb01fd11030a0306df020f9dd1b5c392b9e907a0e5c3bbbcc90bb9a6aacafd01daac948707d1af01fd1507080306db020ff6cbdaf89bb8851e87ede0d1e8d31fc7cde584e31b8d9b8f8505b4f6fd0289e1049b11080306d9020f000006c50202f6a0b5a483d7e501e3feb2c8dd8301d7d6e3c08367f2ff9d36b4a513c33307080306bd0203f0cddd849ab5cd01afd6829dc5b76cc4b9a3b716e7f6970ec4a71bb501fd1703010a0306bb0205e0959e8685f5f105d78dd2d0a8f7029b8c8bdbd51596e9bb0bf8c90deb3b17080306b70206d3ffa4cab2bcc10be4839ef1adcb03afc9a3d1eb0391a2acf502a98cfd2ea9790b03010a0306b5020b9bd9c3a0df9dd325cdd7e0a8aeab188e9f86baef1395d4a88f0cf3dff305b5b503ed15080306ab020c83ddf79bf5f9af378e93b699829d4bc48db6f4d301af9cc8cb07bcd30cd13301080306a9020d000006ab020fcad1d88a87b90b8aa49c9add05e1c5e29904bac09504bfd91bb51507080306a9020687ff9689d7cbf701aef19fbebfad0ad0ace69f0286ff01b10b07010803069d020afdbeb5a983b98d06cdbf92f892fd019af8bbf081038ab4e903919f0387060306930207000000000000000000000000058800
      (by decide) ⟨111, rfl⟩ (by decide +kernel)
  have blk52 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨199,1,false⟩],201,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 767 0xdbd02268eb3c3ed9eb515f4aac8b5fb06c08c90d903c194a302a2dd03ed170108030dbb0258ebd0809dbef1019ef2c7c1d9e54af3aa93bf018af998b373b89701b98101930708030db9020390a680e597d3fd4cf4a4ec97cd59b8e0bdf901819cdfbb238ecd288d170b07010a030dad020589d0898589f3b30a9ad5faae86870ad0aff1e1f37ce9cbb74af9fd018afb06c10108030da30205aed8ffcbf4a49d18aaff9996a28357d19580d09740c39bb99f04aaebef0daf150108030da10206a6e2f2f5f299eb08c695cde794cf4891d5b3b715fe929b08fff102e506030d9d020b84909eb2e5ebd517f7ccb9a2a2af72d786f7d9cb10eebac79704d4f89d60ed770b08030d85020b82b7d1d5bcffb34dfbadd7879dc72eb1a4df85c502a9b7f18126cbb740934d0708030d83020ca297f0e893c98715f6c7add9e9db2084cfd291d136bed0ddf355fcb12ea9330308030cff020dc0f1a2f98ce2cb12e7cfddfaf0870a8edbeaf5c112aebd8cbf028bac9d028fed01930b08030cf90211c8be8e97a8c5c311a49180be82e304b595b4e5a301879580cb02c49f03ed110108030ce50213b39efbe8eadaa929bad7eea8dcc10edb8edab6b307b2dad5ff04a09b910588a101fd0308030cdb0214e1e5c9d0d3f28316aae6e6eeb5d50ca0b9e487d905e5f7daab04a09b9105febb09d70b07010a030cd50214dec1eb96e0ca954c91d8e9a0d9df01afe88abefc870adba7fffb0accebd901b49d03ed2103010a030cd30215e9bddac489fbc95d9f95b9f287df59f8e7eaffb36e96a3b6bf32b08b97529b91288d5715070a030ccd0216d4a5a9bbde84df5aa5ce998abfe53a99bbd4a5a106c08c90d908a3efcb04bfd90bc75717030a030cc90217b6a1f9bf8fc8d52ca9e696b5e6ed208bebcd87f90caadc9da101f4b8f33dd101cb1703010a030cc70218f8a6edaebfd38d05f68cc6cefaf7039cb393ccbb0283f7d4c91fe1e540933b0b03010a030cc10219a2c688be85cd874281b783f0b8b701a59b86d2a9fb7dd4c3c5dd388ed9b50183aea3419d019303010a030cbd0227000005fc00
      (by decide) ⟨100, rfl⟩ (by decide +kernel)
  have blk53 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨197,1,false⟩],199,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 819 0xee30217c39880c9f0a911f0a4ccf5dd028e9999871aecdd15b1170b0108030ee1020281b3dbcfeafae51cf0c1c7c2c103c8c5878355ebaf5ae7019306030ed70202a58ebfdbdbc9cf0b99b8e8b0ef9d0dfeecf59de919afcb939b01e6fcff01a4c701fd170b010a030ed502038cc4cd90fdaaa901bad5b686ca8101ecabfb8dc903fcffd3d90283c48b76c101c50108030ed10203b2fea397f0cda109e7d5a5f3db8b5ba6c5b3df15beeca101bff30b8d330308030ecf0204989880b3b4ddb90299a486c69fad31bc80c5cb13b9a9d303a6ff04cf170108030ecb0205a68cf68ab2a0f354b6e1cdf2e36cb3dbfec5019081ad0188d501cb0b0308030ec50207e9828cb294ede705a2cd94f3a0e304858bfae5db0283f2b89b489fcd5dc901fd3b03010a030eb7020acdac99aae4d3f7179fdfccb297e108edb5d7e3a102e6f1939b0295b0d101a7a901fd1d07030a030ea7020bf6f695dce1fa9d28d5cba2da818b1f8bf8a2cfcd3d99d09d19f891309b790b08030e9f020e9c8c93eaaaa4891cbe99a2f9b29d01c5d396be93018395d2c52cd29f16cb571703010a030e9302109fbeadedec91df0387d4a0f4aae701b6d4aae7c327f19d8103988501cb110308030e890212b2d9c6ac8adafb08ceebc98993bd0dbef4c1c305dbbcff05f6e1039d0b0308030dfd0212b088cce3b4ebcd39ccb2e09b89ad38e7f4cff59118fbe3b1950daf8ea51e88af36ed2107010a030dfb0212f8b4aa868ae4d34ee5d8eca5ae973ed2b8a9c9b72d89bfd39d1cf5f6970fbebf08e71708030df70214c9bdd0a3f0d4ff0ab5918eb593cb16def9b8f6b505bca0a8dd54b5e134ab01a11508030df10217c7dbdb9ae6fe8931bbe3c28eb18b03d08c92d5e345b8e5eb31bcd35dc9331108030ddf0218d89c9689aef6f72d9ef4cbcde9c510bbf6ebb6ed0bf8b58cb10289ae8301b8f3770708030dd90219fcfeb5e8ccb1f514e3b3efc299eb1aa78bbacebf04f795f69d02fba6a702d79303e30108030dd3021acac7fc9bfce3db52dfa990b7b1a701849afccd8dd90197818ab4e301cad0e69735a58f34ab5708030dcd021cb9df8fc6c48cdb1fc4bcd1cce1d31eeabbb4f1ff26b8a7a98708c0f1e924bd150708030dc5022b000006b000
      (by decide) ⟨99, rfl⟩ (by decide +kernel)
  have blk54 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨193,1,false⟩],195,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1279 0x12b50262e3c3eeac93cd19bbb9a39b870aa3f49be30acd82bf01c103060312af0201a89bd6ecac9e8d04a4e4a3b1a5e702d3a0fb94c30180c0dec118c7a3790b03080312ab020299bae6bff5cbc101aeeee0bcfbf702c0a1abc3ff02b88af7e73b81b103e30b01080312a50202bba7aeeba5f7c704a2f4ebd8b2bf04f5ef97e59101a186e98d56feef688501cb0b03010a0312a30203aca38fb2a29beb01d4d482b087d53ffacec1f701c5fde706cf210603129d0206b8fcaf92ddf3ad09b8afb6baadfb04e3b788d18d6684c2b338a4f558fb03e30b03010a0312870206e6d1a9bfc1ef8d4b83d3e994e718a7949db519db929d14c6e713ed4d17080312850208a5ccab95b99ad91e97f5d791dd910aaab28589e70bc3a8f48904979bdf0389f505f711080311f90208feb5f6f587b5c50ef8b1e0a380d906ac8cb6eabb07dcfcdaeb02d6d1df04e11703080311f50209faec9bc794cebd7192fcc3fc9b36b6b3a1c5109ab4a339a901bb1501080311ef020adfe9a59eb1c18f0a9ad5faae868702f1f6b0faf343a880df5fa5af7a8f01fd33080311e9020be39fb58cbba4c719d4bda0e6fa971edfcbd381eb2787ddb5c30986a3fd02c49f07eb0b07010a0311e1020cc6aab092a3ce952ec0b6d9d0e90e96a9f0f305d48ef901d6e101bb0701080311dd020cdff1dddfa49bcd0bc8afcee096ed01f3a9f4c5f57a9082c5449bbf38a35715080311db020eb790b8f6d994ed5a9ec4f1c0fcd7258fd58bce8d0af1f5c8931084d4d732d58d4093790b030a0311cb0210a1ca9a8dc4de9f03958ca2aaab957cc699fc8d7ecd9df501b9e3a705e9ab049b0b03010a0311c30210e0c4e0aeaaa2f10dd58ac0a5d5d50cbca684ad8302bbb181af01afeb8f028af108851d080311bf0210decfc6eb809bd333d297b7fe8cbf66c9acedc9bb0184ecb7c69f02e2d3db01ef9502eb07080311bd0213a6eaf2cdb9eeb112b09cafea988d06b4a2a9e3ff0cabe9a113c3d5288d01931703010a0311ad0213f4a2adec9cdead579feda8f0e8976998e2a58ae30296e1e2acab0487e6d4cb01d2bac9028af10acd17030a0311a50215aea586dde4f7c70ca694f9a991cf0bbbceb2b28d0680a28301bff30deb45110803119f0215a9aadd8a85d8e35ab18a9a99aacf40d6eef69fb71eedcceae30680a28301abfb77010803119b021999bc8cdbe9a0d723cb8eb794e0ad39a8d6e6e8bd3bbcb4db9b048fc1ad02f1cf09d70308031183021bbcede7e784ced94bb3f893e889b91a9ee782cff11a9dad85dd05e29d8d03d2851103080310f1021ca0a1b6dcdfb3e37ab8d6c4a6ee9d6df7ed95b8c71fa9e0a89503c6d88702a2c701a10b080310e9021ea5e0f0b5b0bbbb2da5c19bdb92d330dbfd80e2852584dcfdb50cec81970386b5039d2107010a0310df021ea291d2dfbfdaf155ea8ca5f3e8f11ed398ddb2b303aefce8bf1ac3bf6db701c103080310dd021e9af397b3de99dd01a2a084e8de849304c8afd0e1a49304ea96f0f7eb05a486d5af35a58f0daf1703010a0310d9021ff09a898d988e813fb69087c085c338ffd3b6bde32b81faa79f07a9bf8b0a8ea5059b01080310d3021fecaff4c6d4aacb66e281eeb5e0e701d8f7b2c8a39701d8ebb18c8b0c86d7bf03919f1103080310d10222c79ddc84c8939d33cac785f4cfed1ca5bab0d08d14fbbac8e30bdfda910af68f1ab517080310c10222c385e9b2e3e9e35a97d0c2abead302c89fd1fd9dbb0286908bc5a961e4f0876695a102d701080310bf0241000009fc00
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
  have blk55 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨191,1,false⟩],193,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 1662 0x158d020e93ada9e8c3b7149addd589850eaaa58ec51cc6a7c502e6bb058911030803158b026cd4c887e1849f78b8d8a99997018ee6bb99018bcff710b507060315850201aba29da5ab879501eea4def2ebb507acc1de9327b58b39a9771101080315810201cc818e92be86b570e2a3c1e28d3cc3b988f3188ed7e705b4df059b4d03080314ff02028baa8ccc85ada9018bafece0cdd337e391cbe936959aef49bb8301eb9b02eb21080314fb0202ebc2e5dc83faa918919fe3dda928e5d7af8312e2ff8f06c58f0acd2101080314f50203c1d698ffa68fd9099bf9f1fe9edb0eb58bd5c4c10397c0fadb01bdd4b35dc97901080314ef0204c6c2c0b2ffb2c503c2c1d69ce9cd02d6fc8ff3b90191edb98575d8e90daf0b03080314e70204f7b4cd88b5c2a91292cff8cf94ad03fffed7ccb504d6c18daf02fd819504b10b03080314e30205a7dbdfabfedfed01d0a7d6a582e97ea1f8f98115bab3fd08d4ed14e13107080314e10206c4acebba9ccc8d03e4bebadcf9eb04cbdeeaddb102c8cc87e70b94830bc77903080314d70207fecf8b8981a38d27e5ad8bfcd1890de1cbdfa5a518d7ce97a707f4f6d701f8b904e117080314c90209aee4c793b28ee336a2e9f9f39ff705d5ae9fdad302c5aef6ed02cc9aef03919f0deb1707010a0314bd020a93afa4f1a8b6b7119d8a91f4fde704a09485fdb901aca0eaa90188d9d301bff30bc73307030a0314b9020ba399f18483fd973dddf0e1a4e110c8c4dad109b3a4b3079aab14b12101080314b1020d909e92b285fb9911b3c4d28ed1811490efede2fd15d3e1ddab03a8bddd049ffd01fd330b030a0314a1020da4a7d0de9fc5c71d9ffeb5f2afe91292bf87eb0584b8f57a8f070603149f020eedd5d0ce9cbdd712a4b69ca7bde718a68dd8fcd30af0d1c9870687948301f09f3301080314930211b8dac7da82f2fd24c7de869682bb23ce8cab8bcf0da6c4bcfd01eaedf17f8d01fd33080313fd021287e687cdd1abf73581c9c6f9b8d303d8c5a5f7b902dbc6d2b1018dbf9f0ab90703080313f70212c1eed9ca9be09b19f8df95c3b0d964d0baeae2b901869498a99f67b490b173fae513f50b080313f50213adf78b92b8cb870de5ad97b0868f1681a7fee28b01e599d9d101d8dee701989902bf15080313ef0213eed398f6d4e5a90cde98d3c182d504d181a8ff972e99f69f0d91d91dbd019301080313eb0214fab79284e1ed9d05fea1ba86ed01d4b3a5bf01abf2f5018afb04bd1701080313e3021686959bfcb6c5fd1383f9dee2c8950ceeebd8a99117daf7cf0ba4ad1ab53303080313d90217fceff0bcb7efd13a9afffdfee8b10b8bdfdfef950aa3f49be305b7b5bb07b49301e707080313c7021ac6e2c4fedc83d9018b80c5c5f0a1b902a6d4888cbff703b6d5f5c1d30286f6d1a3018c9f9d24bd01b107010a0313ad021be1a8dcdacc8da53196e49889b3a101919384c38f830af3eac6d5599fc10deb4d0b07010a0313a9021cdad6e9f6da9b87188ec4fea9e58d10c98ceaf3b711fdfcc7810db6e9cf0abfa52ba32107030a0313a3021db5a2a9c498a6e73cc1c6a8b9f28319a7f3f9ba9f01aeead3fd0ceebd07bd3b030803139b021f8ea6bacde0f5a721d78ed9effab54a82c1ac899d23e99fa5934891cd0387170b03010a03138f021fd9c1a389f3e4bd35b3a2bc88dbc97780cb99efcf01d4d6ecd5d50ca0b19711b8970deb019311030a031389021fd2ee9affce93e97b8d9ad2aba2fb01b3ad9bb9d69b01ffb5e8d7cf1295bc890ee3c9570b080313850221f2fdddd285cccd3ac4e1d7f29e951ad5aca5c1b70881dbdd9701adbcc317c1570b080312f70221e89eb7fa99d4ab01a282c188d79ab702dbff8dc4f88305ce908bb9cd01daac948709eff104bd0b07010a0312f10223d8bdacfd95edf713defea690eaf50bc3de8bc5d504978de5f90484afa703b98f06cf1707010a0312eb0224b7c9ebe1e4dbb572d8ebb1c98fa94fd3fcf5b7e11eb8b4f3e1178ea08102d1bd01b117080312df0224abf4f083e5fab301ddc2c2a4e0a4a760ab929b858317b6e7db8d0fd4b89b1bfedf1dbd5711010a0312d9022683aef2eef7dbf14686ed8ce3dbf125b3b3aae3e7298ae49fe108d8979502888f4d07080312d50226c8deebfd98e9cd6093c0b1899f9d0eaaa599f3a7118f90cae701c6eead01f09f3b07080312cf0226c4ccc09585e58701848dcfa9aff79708b3a386adc308e2b9c7d3658ddf0ab30b01080312cd022885a6ea98c4a3d102fd91a79adef10296f8a6c8f14ddbd38904c7b90acd2107080312c9025500000cfb00
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
  have blk56 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩,⟨181,1,false⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 17251 0x57b302188aeaf3daa3edc122c8e9b9a7e48920eae9f4dbf106a3c7e9bd01c6eead03d28505f7210b010a0357a9021889ddd7cc91e2dd319b9de18bc5e512b9c8cea4b32fd583c6cb15f3af8b0bcbf505f71707010a0357a50218bcfbbfbdcfef8504e9f3d68afc9d01f391e1dd8f59f488a14a80e7019e8d4d07080357a30218ba94c1da9bb8df28f8a6d6ec91b1249fd692dc850891a495a102fe94c903e58304e10b080357990218b9ccdbdff7adf130b79e989be4d908d5b1a1eb93098cfe97ab04979bdf03daa70a9d0708035797021981f3dad196e98f09dde090e3c1930585c9d2f79f01aaa8c8e11cb4ab4093170b03010a03578d0219c4fd88e8caa6ad0390ccf9e7abb175d9e6e7e331baa99d3b8dcd24bd01e71703010a0356fb0219c1b9fcc4e8f3992de183819daaa70198a588909a9b57ffb4bc8f5aefdfed25acf939a901fd0b010a0356ef0219c0eee59498d5ab368ec8b2c5db9d1280daf58ad5179c9593cd09ffa09906a0d707eb01080356ed0219ffb8f0b299ffb1058bc4ccf0c399029ff5d78fa5019199d4f70e9f9d08854501080356e9021abee583fc9ad6e908ebdb8cd189f109bad697a6d50eccf484c3118bbdef0ff1f124bd01e7080356d5021abcfaa3bac9f9cb1ed6b8ab8ca7911c8af6a6ece71ab68f9f91089df9e711b89715df11080356cf021ae4bbd3d7e584ed04e8b8bbd4a6b305c4e18beb3cd1fb21cd77060356cb021afa95d9bcf78c851785ae9e97f6ed2e9387dff0db28989dd1e3188ed7e70eb0c3038701080356bf021af9c5f5d2eec58f1ed088b0c8d6e30f88dddb9bd504cdd3ebc303cce6cd049ffd02bf0b07010a0356bd021bb0ad9887c3eacf09bc82b694f3d305d9b5a597ad5aefdfed0e96af09f31507080356b3021bafdc88cd94b4e510ecdc9489f78501d7a5f590c565cacf932bb18313ed790b07010a0356b1021bacc6bba9a7a7d334e6e9ebb19a8566bab39df4f145f7bca68148a3cda177abf745a50b080356a7021c9a85c3e5c5e1a10b978c93a5fcdf0ba485cfa3c304c0daa5cb41ea8b1bb501cb2108035693021ce3cbd8f0a5e9bd1299e8da85e2e70d85aea8859714afa5efbd0cfdd6eb04dbaf059b3307030a0355fb021ce09f96b5b988b736c78d81e3e59f55b6ff8482f76a908acfd10a8ed18306b0a9571d080355f1021d9fbcb0aa9de1bf0c84f0f78e80e90dfbf8dce5a913dfb6d101d6e107060355eb021d9cdfbdda8f99d729cfb9f6dbacab0ec5fa85e4835dc9e48301e5eca548e50701080355e3021d9ad9e7de84a3e93fdbb7b0d4aecf1af3e6c2fdeb048fbeb3bd02edd48701faa5039d3307030a0355dd021de2c5c2b3b6b4d72d8bd893cf97f55ba5c498a4a118e5e1cdf90faabb870d8a932dc73b03010a0355cd021e9fe0f1ab99d9b10bb1e7a2a1f8f70897ec80a49509bcc4d1e106eceeb164e704b1210b030a0355c5021e9c9ca0d4e8a5cf30b3dd8ccbdc8b14dbded9fa9f09d3eceebb04b7b0eb4ddb571503010a0355bb021e9bc1dda9f881d537e5fb9689afdf18be838b9b9d14f1e8b9f302cadc8561c979170b010a0355b9021faf88b5e286c49b02b7cdaaaad7e5029ad194df89018da48cfd169cb921cd57030803559d021facede0f3d6fb9118bffa90e3ee9f2790cacbd0a90bf8b58cb16df1d721cd030108035597021fa8b8b796f7e8fd45a293ce8cebd91fd986b7e4f7058f84bc9508b39a8907ceb91fe73b03010a03558b021fa7da9af292d0cf4bdbd285d395f5019ff4c4dc80f50fd9c1e3fb0bf8fcff0d8a9307bd0b08035589021fa5bfc683e387c562e1b8dfbfd08147a4f2bd9d932687e3e5f521ee9ab174cf02eb2108035583021f9fcde3ddb9c4d5019e96ccfdf4c4c360a7a5e5b2f533cad891cb2c98c0e71cb4ab05f71503010a0354f3021f9db38eef89fbcb01b09bd6ffeaa7950584e0fcbedc81049bd38588e9029599dca901f4b8f303b98f059b33030a0354ed021f9cd4f2caa4e39d01bababdf98aa4a702a0dad4c8a2b7039db5f0e8c904a081c5bf06eceeb170bf17080354eb021f9aba9ddbf59a9301d298fe9fcc819d72df8eeaa7d30ac3a3829504b188ab7b837917080354e5021f989fc8edc5d18901e6fab5f7c3bff702bcebd688fdeb01f391e1dd8f61e4f087508de770bf01e711030a0354df021f94c8bbb5cbd7a3028beed79abee3af02e9978d83f2db029dbeb2eeaf2face0e729813101080354d5021f92ade6c79c8e9902a195e4f2b583cb03f0d1888d84d90183bb93d1e32b8fa4f3169cb90deb7911010a0354cf0222818ea598c3eae321dff2e1e2e5d90c9dd1af9301fadecf12e103060354af0222a488f1c3a9b3a1208cafb08de7f322e6daaccef105e0828b9907cdf7c303c8cb059b0b03010a0354a50222a0e8b4a8e786b93ea1949bcab5eb1cccc99e9aa51993bf89d110cde29311ddd908855703010a03549d0222e6aff8cec18bb91ab5ef86888dd90aabfd80ee8503f9f99ce701eed1f17b8301b50b07010a0354930222def78f80ae91835ea3a2f3eee1ef0de4dfdf85f10b908dfee301a2c7a301eb9b1703080354810222d99283fcbbead90192eed4c5b4e6ed28a1bdedabc921b0a9fca90f82d3e903daa7039d15080353f30222d6d4b68d8aecc701a8e9b496a68be37c87fc9de7ad0281daf4ea8f21ee9ab105cdbf0bc72107010a0353ed02248198d09fe0c7d70cd9a3eaf78cc50190a8cd8bb126f984c134dccb309b039d3307030a0353e90223feced8dcabeadd23b2ecb7bfbca7049893f8f8dd1084d4d71390fb01e7060353e30224a2bd8095c9d1e327a582b0e0c6bf48ddffaa96b72ea2fbf78509f8ecad058eff0b8d1703010a0353d70224a1ce85c1a992b92fb1bacea1db850792cf99cdf904b2f0bdf90788d5059b4511080353d50225898f81eee4aaf304adea989cbfe901f59bfa8bff06d9bdfd0389f5791103080353c3022587abe29ca4d6af13b092ecaeecdb19eaa6d2dbf112addbe5a70af084bb6db74d01080353bf0224febbc3ffe6afdb5f99dee1b792b73487d3a8a5cd19c9cd85bf20d08db118fc8d12e14d080353ab0225e7d2a9c1ed81b303ecc7bdb1e98d01e3b2fc94c12ac1eabb3acaff0bc77917080353a70225e4f5e083a7c8b51adccae4b88b810181ace9d0cd01a59d9a835a85ab10892103080353a10225e29996c4e28fb731c1aac985d2ab0bb6a1f3f6ff0ee3b0afb104d4cb8708fff112e13b03010a03539b0226bb89dbe8b7afc501819881da948f43b6b3ebc931baa99d3bf4bb3dd179030803538f0226b7afefdf88b8ed1fb9a39eb7d3c310b6b7dc8ecd0f94b4869f059ed99303fdc301cb15080353870226b5c2f9dab0fdc12e9a8fca8fefc952caf69eb6b50194d7a3d8ab1b86fdf704b697570b08035383022781cad4ba83928911d7f58eeed0f50f90dcf8e5dd08bcbab9af04c993f91afb3107080352f50226fee1a6f098d0eb28baa9f4eafcfd28c7dd97daf522ddfbd6b923eaf6fd15c1970cd107080352ef0226fbf7f9a6ae8fcd3fdbb7b0d4aecf03e1d1f8bed901f8b7e1f30dd8831f993b0b03010a0352e90226fa8785cabcb9b94deccef6c7e98b019ab8eea3e3f717a7e9b7ab08c0f1e909d5b508854d080352e50226f6a59e92d98d916daa92dbf2dac92d87b0addcf30db2df9ba10ab1b8c508d4ed0deb5703010a0352dd022890e0d5ddd7f2ed1d898b85cfdf8b01ffb5e8d7cf1989beed0ff1f110892103080352c70228b2fad1c4eec4d115c1b1d6a6ba971dfdaecedf83648bb89f6f9d9702a2c702eb0b03010a0352bf0228fbf687bdc8daa32acfccd681bcd51693f1f5a5910cc9d5e0d5138b91ab2aaf01cb17080352a30228faf6cacfc7aaa132a9f3b5b9f6d316ec89e8c9a312e1e5dccd10cde29310e88f24bd1703010a0352a10228f2fae3dfbcaa917092a2dfeef0c306f494fe8a9d04a4c0e5f901aee4db03919f10897917010a0352910228ecfdf6cbb48a85019eba8f9db7f0e501aa89ecdc8f428db1ab08a9af059b2107080352850228ebfeb9ddb2da8301a592a3fcdc8cad0183a5cbc0fc8d74acfcf8e501819cdfbb12cad70cd14d07010a035283022aa8a3f2c29a93bf128798dd80a5d90f9bf2de9f8d02fb94bc8901c1a099039d0b03080351f7022aa38ee7929aee8538a2c7d9dcd7e352d19df1d09f139cf2ef8303b2dfcd049cd71701080351ed022b85b98387f7d49905c9cbdf91b78f02bda8c4fbd974a0af8504c881049b060351df022b83abb68fecb3fd14fa9ddeb4cebd16c58bc6adeb04c3f4a78d04ad82b905cdbf11b93b0b010a0351db022b82a4cfd3e6e3ef1cf0e5de85d0a302aeaaefbfdd0280e090a303dd9ba102f1cf039d4507030a0351d9022b809782dbdbc3d32c9ca6a6cc9c951ba2bdf6d0d32acbcf97d113c9b6e34a9b02eb01080351d5022bd1fda4bdb589a91de2c9c7acdbf502dac5c3c4d10c94b7d506f9db03ed1101080351c1022bcfeb93c7ce9a852dabf796b5ddf702ccd8d7faaf01dbfbc89b0283c48b0195d701fd01080351bd022bcee28b8cdae2b334f59fb6ea9d891dec80a1d7a90aec998c8703e59def04ec8d04e121080351bb022cb386abce91e5d92e81f0a6e3c3af6df8dd98f1897fe2edc6f332a4dbb309b3dd0387070803519f022cf3f5a89080dde108edd28deaa79902bbc2bdc6cb03b2dfcd05aaff0b8d110308035197022ce7dfcdd1afadc75e8cb2a296f3ab68c8e2d98d8307dcfcdaeb06dae7cd5dc901fd2107030a035181022de2caa4cdf5f9ff0ca3fb9692b4b70bd8bff9b1bb09cd9a83b503aab5b303daa701fd3107010a0350f5022ddad4cef3a1da9542f1c6b6ac938334e4c7a3d7af01dcedd2db4a80e75dc9310b03010a0350e7022dd7a297f0fdccc35ad0b6ddcfd98f1ae9aeb6c6db1c9ae7fdaf13dfb6d107ceb9188501e70b010a0350e1022dd580c8c4e5c3b76995b9f6f381e101aea4dfa2dcbf3dbab8eefd14b39adf0788d50bc717080350dd022dd3efe0eed9bef170f1a4acb7fac301bef1b1beb4c5368ae8fbed31baa99d08fff1088531080350db022dce9bdac09da893019994fba985a6bf399faccfe3fd20fab8e3d51484c09710e88f24bd01cb210b0a0350d1022dc9d8bbe7ed95fb01b6af938f82d6d302cc83eae1bde504e4b9dae4a305c892f703afb701e7170b010a0350c9022dc484b5b9b0ff9d01df87dde6fcac990195abdbd4c8af61a7b2c2dd18fcf9db0ad8af13ed2107010a0350bf022dc2f3cde3a4fad701e382ebe0fae599058795e5b7fbdd19b1beaabb33ed8504e13107080350bd022dbc8edfdedcdfb30292d9c7e7aaf5b504b98f84affe8f01e2df8caeb76c8f96bd489fcd64e701930b010a0350b1022ffa83e9aef685b10ef7f2fad2d8a303feb7b4b48d01ad9c8bd76f9d9701bcdd01fd3103010a0350a1022ff8eaeee287e38f16eff6e3efe6a73ebed3d1d329c0bae90bf8c906cf17010803509f023095a0def5b0f5ed07f0a88c9e818301acd8d3cbc901928be6cb04dbaf07eb0b010803509b023090b9eb9693dcb52790b7c9b8ffa935d8d588b7d55a8b9099832981abeb03919f10895717030a03509302308cecd4aedde9ab3ed3b981b3d98552fbb4fcefb125beefd9ff228eafbd06b0a921a71503010a03508d0230899fbdc7a7f6a156bdebbdd985a548dacb95d9a303d293d1ad0190bcd101bcdd0b0308035087023086ec83d7d9a9c566afc7d1f8bfdd40f8dcd4e1dd53caf3d6d71084d4d738dab1059b5707030a035083023185c8a6adbb809d2b9fe0c5b4e7af08dbdcc2bfef07c7c3f58101e8d8b301efcd059b2107030a034fef0231ce80d5ada4db990b90f2c3a6c48704cdb88ec0ad06aacbcb950dd8830bc7571708034fe30231c2e7ede7dfdbc352a99facc8dccf3ceb91ff9db72daaaeb69f1ac4d18913c8a721cd1503010a034fd10232bb81fb9d86cf9102eeb4cdc7a88f03a1dceaaf8505dbfa978902cccd9701ded102eb1508034fc50232b8bd91fcbbc49d12e9b585cb97ab04a0d5b4a5f10cdceae504b69757110108034fc10232e3a3ddb0e7b5f102f4c6cdbbaff964b1eba2bd309de2c3279eb907eb1d0308034fb90232dfb8f0d6908a9b1ae3d2d1d5c5d70f9aed80a2cb03a8cc958b4a80e71bb5150108034fb30232dcf1d2ef80c2b72a8aa6b798db9b66b9d8e4b48d3ee28cfec91b86fdf705fe810deb7708034faf0232d7e397a0e1b2ef4ac99dd8d3c1a924d9deb0f58504a081c5bf66f6e923bf0b0308034fa70232d1b18cdefabfb572bddbd7d6e8fb2c92f1c3ecad6ba99db153def37f8d02d70108034f9d0232d08dbdebb2dbc37a99bee89495b34ee5bfeca5dd6299a880a706b7eddf0dd88311b91508034f9b0232cca2d190dbafed0190c08feaa6f48b02a5aae79ccfdd0191a0ace2c50dfc90810298db01fd0308034f950232be9aed99c5e58701e9cfa0b2b5aaf7018dedca948cc13ca993d5c527b3be990abfa51d0308034eff0234b3d6ddf5cc91ab108cb5f9a893a703c3f6ceddab7d8a83b54acebf09f30b0308034ef70234b182e6d386a5f71fe5ede7f3c0b134f7d2c895831d83dbbf891084d4d710e88f1dd90708034ef30234ad84f3df9dc4e938a7ebbaf1989f03dfd1bf868d0391a2acf501eaedf101a8a301a10708034eed0234abdaf88dfacf8f4096f1df97fef91a97d3f3f9a908daed86ef01f4b8f301faa501cb0708034eeb0235949ae9dde9a0bd16c894e099db09e398b0ef02daa8c513ed57110108034edf02358dbadbada29adf28b9eadcda8abf06ddb9be8af101b0b4f1d311b89717c13b0108034ed502358c8df289fab399308f9ec78aadc939bfd1e5d7f91cecb4e8ab03eedb9150f1310108034ed30235c4cd83e7d785ad0c90d9d5d9a2f10be692c8b69f029f89b2ed01b5c8f7059b3b0b03010a034ecd0235b5cf84dbeebed764aacbacdc92a95ed2848cd4913eab89e7a70eebbfa90282cb450108034eb70235b4a0d6a0cddb956ceed6a8e4df8124e1adac978b1ae9c3ea9505b4f6fd04f6c301b50b08034eb50236d1f3a99ed190d72d9aadc99ae5e728c1cdb9ccb303e394bba762adb91d06034e990236d0c0b89dd8ecf935ace39591e4bd24afbf91878919bad4e4f70bc9cc950ff1f10bc7210b030a034e970237c983a9f880ff952ecfdcedba85b752a397c6d3c7018692fba29d38fab8dd1bcddf1ab51508034df50237c4dfc8deefa5cf47cd8bdccac5ed0cb4bfbfabb12bbb81a90885a31089310b03010a034def0238c2c2dd8a83a28306a58085ce80cb09b0c3aec9cf05e0828b990bb1fdbd03e5830bc72107010a034ddd0238bcda8ed6de8c8b26d3fedae8c5f13194dae9bccf12addbe5a761dfbb7f8d01bb0108034dd50238b5b7acd6cfd0d54fcee2bb9586e922ffe694dcff0ecfd3b7c30ee2f08703c1853b0308034dcb0238b3fd9989e6ab9757fea1e7e29be709a5a4def1ff05d9bdb98505d48ef907ceb929c11503010a034dc90238afcedea3aabadd70a5b1c1fac2cd23a783c4c2d907e7cd9eaf02b2c1a76abd01b50b03010a034dc302399d87939fd3dfe338da85bbaafe8512e1c98de3b706a6c588e30185f6dd24bd02d70708034db3023998cfa78787e6fd50aaf7f580d185018af4bab39d9301c5e09ad3e512989ca111eec545a501b50b010a034dad02398ea2aacdd6cd8f018ad4e5b2b29caf10b6b7dc8ecd0cc987bfb901f4b8f30acd1d0108034d9f02398ba7e2bda3fccb019ad6ce88e6f7e33fdeb780d881549aa6d2ab29c0bae909d5b5039d1508034d9b023982b88a8c8c8aff01caa9b6dfab99cb02828d8eecf6e546f49cc9a70d8cd99101989901bb0708034d8f023aeb9ad9c5f0a2dd0bd8b0a0958df116bbdfabcdad708ad2ed659d870deb790708034d83023ae9d792abdd989f148aaad08ed1a903d0a19c83e101b6d7b7d101cefda734ab01cb0708034d81023ae58cbcdda3f8e52cbf81e2a98f852ca7a0d4c2a501d2acf3df0999f512e1170b03010a034cfb023b93dac9b8a8a8fd26a19ca2fab08321a8faddb8e30a96c98ee560d7cf17c1170b07010a034cef023b8f8bc6c5f3b38b3f8fb7ae9192c114f2c3b380a50193869d9715acf311b901930708034ce9023b8c81c4cefae4bf4fb0f9e7f0e4bb34a7a28cf1bd1ca0afeeff0fb9839b0d8a9321cd01a103010a034ce5023b82e3beea90f8db018086839e80a4e101a2c48f81f4b92daaaeb69f01feed8148e5571d08034cd9023afe94bbf7dc82e90199c6afd4b8c5db43b39e82e8876cdd84f9955989ebc343d5f324bd01e708034cd3023af880b889eae5d101b9d4f7f6fdfff701b7fbc384ecd101d999d8fb19bea315df330108034ccb023aeee2b2a580f9ed01ebbda995849bef0192cebff28f8d348abfcafb5385b6c53697e164e701e707030a034cbf023aebd8b0ae88aba101f9c3d4f8fad3a703cbd8bfaed3a7028dade4a1c70481a0a8bf58ba81059b4d0b010a034cbb023ae789adbbd3b5af02958db697a0f18565b6e5d9fbfd2daaaeb69f10aee8f90c96b715df5708034cb5023addeba7d6e9c9cb02c6eeb3e7f9baed47ede6ca9efd2ff0eba7a517e39d9b0e928d188501bb0b010a034ca9023adca6a6dbada2a502c6e5ebb687c4a308eff083b7aecb01bf90d9ea8727cce8cf04f6c310894517010a034ca7023aceb99e848ec0cf039981fdaa9ab8e579f589e1f6db3af3bce8f739a9bda321f4db1bb53307030a034c95023ac9ea9b91d9cadd03b1e18fa99cbaa37bf1caaeb2cf0187ff8ba2dd3df5bd9516ebab34ab01fd1d110a034c8f023ac6e0999ae0fc9103b8ef8981c9bc810a9ca1a080d79313eabbbadfc70788c99c9d28e1ad03ed1d07030a034c8b023ac29196a8ac869f03d9dfa4d6abf3c702a0e385e4c8a16ea6b3d2df01b0b3a3bd02ddb3d716cb4d03010a034c85023ab8f390c3c29abb03ff8f82dc88bfe90eaba4f88fd2a30a82bbaae1b504c3f4a78d01d8dee701938501b503010a034bf9023ab7ae8fc885f3950492c7fdd6e089b3039bf5cdc1ca9f0184a9aab89f228eafbd53b701e71108034bf7023ed7eef8be8289ab3edae8b0ad83e537bdaa909fd50183cccaffe328dad69712e2850deb0b03010a034be1023ed19fcfe995c8d3608fc4ecad9ce34181cee4b09b2caa918e933bceb8cf279eb964e7019307010a034bd9023fcfc9eeb5f9ddeb03efd193f6fdf16ba1e5deb901b9e0b7bf3bf4bb43e13b1708034bcf023fcdf2bcc78dbda10c9d9cc9eb9cd70697f2908de303b9f288ed0884f2cd019e8d04e10308034bcd023fc0b7add0abb8d14e83a3c896fbe301b7e199f698a90489f0bab101c4bff701989903870108034bbd023fb6ab82b7a1f5950181e3b6def59ea109ae90c69be7518395935fe89558cb01fd3108034bb1023fb1a4eceadd93b7019a9d92b0f2c1cb67e9a781d4bf57ffb4bc8f13e3b3ef7f8d01bb0308034bab0240cefae7c8df94d525b9d8c7d0f6f31ba2bdf6d0d30fb0b6a7b711c9abed168dc501fd2108034b9f0240cd9efaf2f386bf2e83a19bf9c2870997f184ffb506ade2c9a301f4b8f301cfef570b03010a034b9d0240c88bb4f1aedbfd46d8dee8aa9fb959b8c0bc91ef46c8f292d329e7f1950492a909d72103010a034b970240c4d3dbc5d6bfd157fea1e7e29be722fafea1f78d2b90bec2b90eebbfa90a8ea501e70708034b930240bfc095c492958f70a5b1c1fac2cd01a1ea97d9e0e34af3aa93bf179bb08b0bf8c901fd3303010a034b8d0240b59989c189c08b01a290e69bc0f2fb0282f9a589f7ed449389feeb4ddbd3894fc9bf53b701fd33110a034b810241fecc96ce82d0df09dc9af5d984bf05f5c5fec3d932d3b38d3cc2fd0deb0b0308034af30241def0a88c9684ab01a1a4dcbabdc0f50187f1f8fe929701c59380d8f71a8cbee70298db04b12108034acf0242ffd4e1a7f3bfe90efd9497fdf9b503d4bfe783fb02ab8da7ed16dcdd01e706034acb0242f8bcf8f7cd8e913183a48de9fac103d096a3a6910bc9cc950facfd09d70b0308034ac30242f38b8ad3b0a8ef4aac85b999a2e71f98a8bbc5c51dacceefb9238698f502a8c901fd1708034abd0242e8a7ae8af6deab7c97eb8faa8bf901bb8ce1a7dda301cff7e7a1c301cbb8edc54593c77f8d1703010a034ab10242dfa9cbcec6e09d01a897ecc1808afd04a498f8fba504ad95b28f059b85c903919f039d3b03010a034aa70242d2dff4fa83c9a301e39b84fcdef7b54bc9e7eef18316bce6cec31999ce9b01e3d501cb1508034a990244bbf9d5fe91c9b90edab0b0e6b4e105acdfcfc2db03b2dfcd02a2c7039d110308034a930244dceabfa6c684b315fc9d9df4bfc91881c4c3f5df06bcf4aca906d9bdfd02c6d3770708034a870244d7a1e1efb8c6f52f81c6abdc838f6df6aaf6878b1ee0f5c78b02f79f8945a501cb0b08034a810244d1d984b8ab89b749baf7b2bee0d71093a7f0c7c306f39ebf9301a4f3db03919f1afb11080349fb0244cdfdf0e8f7b5e359aedfcec2dbcd01aea4dfa2dcbf319ce3c4f711ef92e30cfad907bd0b07010a0349f70244cc90a7819dcbf961d7b4cbb4bf8101cd91dcfdd5d10280b687e0d90184c9c2b528eac934ab5711010a0349f50245caf7b0e5fff4c52df988f6fff3ef359de6caa6bd31eaffae8f0c94b7d503919f0bc74d17030a0349df0245fbe2ebc481f0c5049e9fd7b9f09f469a9a82d9248587bf13c8a739a9019307080349dd0245f7fcf9bab4bca1159ebd909c8fc51d94e490f98516e5f180af03b4fedf02dded038701080349d90245f68a80b5cde28f1dd8d483f7dcfd31adfcdcfdf127e286d6ef1eabf38941ea8b018afb049f17010a0349d70245eccba39dcc9fb5498d9f9eedce9105ce8cc0d8d70388dda5b30184a89d34ab01e707080349cd0245ead8aa98e5c5a3519bc1bee49dab45a4a287d2874bc2ae89c135e5bae305aaff01cb07080349cb0245e4ffbf8ab1b6ed6aa1e188e7ac9301aafd9eb6a1d1179c9593cd01aee4db39a901cb2107010a0349c50246f1bdc6bfcbcd9d57fe9e9bebbf58e7b092d125b7cdaf08d4ed13ed3301080349bb0246ebd8bbbbd9a6f31abafa88f68aa915b7edcce9eb098ec3cce5079fb6c501ef9506cf21080349b50246e5f3b0b7e780c934b2c1bd978cd515dc9c82eaa501949bdcc50dcb8f07eb060349af0246d8b296d9b1d1e77181f9bf91f0e908b3a386adc305bba9f2ab089698832aaf02eb03080349a10246d2cd8bd5bfabbd018ae982d8bed0a9198fd8a4c2f703d3d4938902bae8c501ffab4d070803499b0246bdafe39cc6f4a301e9cfa0b2b5aaf73eddccd3d5df5af4e496c1228eafbd07ceb91f994d080349850246b7cad898d4cdf90283cff5d6add49135aeacbbf6fd019897c199bf5cb39ee340b5b334ab5703010a0348ff0246b5d3d4c283ebeb028b8db4a1ec878f01cac4d7b0b7b9018fd2c1f5ef20d7858546e483018afb02eb15010a0348fd0246b1e5cd94e2a7cf029c95bee0adecad01e6aaf8facef302b6a6f7e3855798aef9018198ad40937907010a0348f90246a4a4b3b6acf8ed02d8db8383cfc2ed01e4aae0fdade70185d291b5bb5989ebc367b8ff0b8d3b03010a0348eb0246a0b6ac898bb4d102e9fbf6a0f2dc9101e5f28ddee4ad03deb0deabb5059a97f5f902c1aaeb03c38b01cb11030a0348e7024987b6dda0e5b5eb1fcbabf197cbd9088eec8bb5a70182b183fb0192fe8b02b3b907bd3b080348df0248f5acdce380c3b16dedd6ec9d808b27d791cf81a318b6bca983029de9ff03d28501fd170b010a0348cd0248eba795b2baa09f0196cec6f3f3e99b039597e3eaf9850197e1a6c6a549a99889268ff704e115080348c30248e9a6878f92ccb5019faea2ebabbef50392e6f3f294c543b6b3ebc92fa1a6f716ebab309b039d0b010a0348c10248e5a3eac8c3a4e101b3d6838eb981b524f6f5a280d145fae1af1efba104e10b03080348bd0248d198dbe7b6debd028ad5b38de5d0d7448bdec0cafd1cecb4e8ab09a8cbf306dd95108901080348a90248c18fe9ccf9bfed02ccbad88f83f0e504c1c490a3d3c502ec94a0fbaf07b293848d0fd0e5f908fff10deb45010a0348990248bf8edba9d1ec8302d8e4ebe095f1ab76e4f3ecf4f515e1aebef102b8bfd97f8d039d1703010a034897024b9ad8abb5f0b89325fcb2eafba7a33ac097fec3d5549aa6d2ab48a3cda15a85ab309b210b010a03488b024b94b7899294fafd408f8784acdcc15befbffdf2cf4c94baffb10ea69aa916ebab39a902d703010a034885024b87f4c4cade80d174f082c49aedab63939993afd522ddfbd6b92dffb1950389f5019307080347f9024b81d3a2a782c3bb019084aeefcd9efb0384bfc996bd3ae6b6bf33ed8524bd01e71707010a0347f3024c9ee3e1d8fbe3992dbf82bcf0bd45d8b8aaa11bced7990f98c10bc7570b07010a0347ef024c9286a5d596dc853586f2deb18e9529f3ea96affb0be38baff709b3a4b304a8f307bd2107030a0347e3024c8bd7c7d3a498bb4f94eb92d195fd5da19a8bb3a91cd7bfe3c11084d4d7058eff08e707080347dd024c83999fd0e0e98372fa9fffb8c89f24c1f6b2aac91093edbdf709c7c0fd43e101b501080347d5024bf6bbe3ccfbe1ef01a7fcd7e981a9b924fb8ffffec30cc987bfb90fcda29d01d6e102eb01080347c9024da0d6e5d0a9f9b10bbcfeec92b0936f92b4b9a10dfc90810288b779060347c5024d9a99b6e39f99c325dad7d185c2e332e0db95d1d33d8df1ceb71ccad0fd219ef521cd5715070a0347bf024d8b8a9ee4dbb9ed648fd783a992b30eaaa599f3a70681c6af85059381891f994d03080347b1024d86e1aa9bfef9f973f4c7b2f2f9c70285c5d8f195a303fbbe80959703e9dba9c902d4cbeb309b02eb11010a0347ad024d80a3fbaef49a8b018fc7f9c0bad3c901869aa9faf6ef15f3af8b1fbdef07bd1701080347a7024cecebeee7d3fac101e083c2909289f93abac7c0facb2ddac4f0e52d87809944ff8d21cd1503010a034795024ce6aebffac99ad301fb8be0c8ffe58502cfe8ece88501f794b4d70196c8a13dd179170b010a03478f024cd9b3e2a0b3daf702b096d7d79cb4ef17e3b6d08dc906ade2c9a303afcef3018afb08851508034783024cbfbea6ec88dbbf039ab9a38fe5a4a1359cb5a9a7c3209fcaf0d503eedb91079aab059b3b080346eb024cb6ecbddacfdbd703b8f88a9ba19cb105b1c3b09389c50599a8c985b90381c492877da28745a55707030a0346e3024cac869aa4e8bbf503dbe4b4f68faec90ef697adb6a2cd04a78cb4dcfd039496f0cb03d9d9a516cb2107030a0346d9024ca5c8ebb7dddc8703ff9eec88f7fadb0685848da0c1d70b85c09bf8bb08b1a0b8930ac8e1af01b0e301fd21030a0346d3024ca3b4b193afbc8d048da6f58deeebfb77edbff4c7eb1df3a48ab114c6cb930ceebd058901080346d10250cda295c8c7ddcf0cc8f2c5d796a10dcbbcb78e8f0fd3f7dd970586b6a908b1a316cb5711010a0346c50250bafdfacbf7bd9f54c0abedc0bfe916ec89e8c9a312d59ad2c9048ebaa164e701fd3307030a0346b50250b8d9b79cadb9995d84d9f79bd68752d9f898f7a902afe1bf9314c6e709952101080346b30250b490b0bd99b18d6f8194eb94e4c356b4d1d3f3e303fb8697e504eb968715df0301080346af0250ada2e6aebba4fb018aa1ebfebef4eb35dcbecbdc9f27e286d6ef09cae1a105aaff05f73b07010a0346a90250aafea2fef1a0f5019280e0c7f3cb9f01d5a9f0ceec9d01eee4df9ebb02d9d4bacf42baef4ddb7911030a0346a70251b7a3bac9b8a0ef65a388f4ace79d11c6e1cea0a10886c5f9a503eedb9102bef1571707010a03468b0251b4fa81f3b586956df5899ba8e6ff44c49db9dbe90b9a9babc902c5a0ab039d060346890251adfdd7f1abb687018996e286abea8f31db9f84edc71ddaa184e5359af2cd0999f50bc70b03010a0346830251a08583ed9895eb01becb87f1eddccf019bd789a3d0d701f794b4d701b5c8f70deb01a107080345f7025194b5e8bf8890a901ebc281cebbaf8f01bcd0f0c2c0a301929cdb95a561c7ddb10f98c10deb5711010a0345ed02518b9085e6fba5c1028fefd3fccad08901a2a19eabd4f101f391e1dd8f64e7f1df33ed8501a107080345e5025186bd94baf4f08d02a2c59b93cfcff758c7b8d5cbad08aef0bbdd7df2870282cb02eb0b07010a0345e10250ffc0eab8eb9fff02b583a3dbc5a0c309a486fed6b2e905c18a8a9c9101f794b4d70dfbad11b931080345db025482b281ecb8a7cb1fedbeaca0cc892bceaa81e8fd05a199f2bf038a82b302d793059b3103010a0345bd0253fb91a1efc0c9e13bb097c38bd5fd1cb1a694f1c501ea8283d101c6eead3dd1060345b70253e2f9b7a4b1bbd50195de9ed2eba3d1019897f7949a9301cff7e7a1c30193869d970292d58f02c6d32103010a0345a30253de8ea1fbe1d2b901a7fcd7e981a9b9019d94cc9df781418590c2d903b8faa104c88112e1450b030a03459f0253dbd8d7a7b9ddeb01b2a39ae79fddb908a5aeba93cb1b86fdf741ea8b2ed5791d07030a03459d0253cd9797adcaa29701e98be8f8ecc69b06c8d0dc9ba51c8fcc930cb9d301fd3311080345910253c18ba28882db910291e496bdb6c7a10581cf83b49dd902aa91aaa5b754aee4b92cfcd30deb791d030a0345870253bed5d7b3dae6c3029fc6849ae6ddb332d3e99fc3ef4afca48fd119f3f1830897e110895715070a0345850253b7b4f7b6e388d902b1ebb99ada9bc709bee48fedeffb02bda8c4fbd901a186e98d33caa1310b03010a0344ff02568c8a83d8cafef90894d9a6f296ab0cdad389bde904efc4f0d504e288e301bff37707080344f5025689ca9acf92fd8f11ade09490b0af0f85e7afecfb0498ad959302fba6a7018afb088507080344f30255facba496c2f29348c882bfd0db97198ab0cbe9ab059993f1d35bc7851ed70b03080344e70255f5cbd283d2eebf5af1e8acbaeef7268596c3e99f078fa4bdb908f1f2f502c6d307bd07080344e30255dccdb7a5a2dc9b01b5eef2e2f5a1ad01bad5b686ca8119c9cd85bf0dfc90810bf8c902e50b080344cf0255d7cde592b2d8c701c8feb1f5ac8efb61f1bee4d0bb2184fccf8708ce99a36db701cb21080344cb0255c18fb3bdbac88d0299d1f8e79dd69f0384ea83eff9d11daabc948518fcf9db0999f507bd1707010a0344b90255b7908f97dac0e502c0e1a7c0f6df9762e2cbb1effb3bb68ab1e70eb3d58b1dd97903080344b10255afd0d3fbb2bba702d8d3ffe69ac3b504bcf7d7e2b68905e09b8fcfaf01f0f585f93697e124bd01cb11030a0344ab02589290acd48bbcc70ee1bec7b4a8b50896fed2e5830487effabd018fefd101a4c701e71703010a0344a502588cfbc0b9c294db21aff2abe3869105e09b8fcfaf03de898ec302f1888d1089570b07010a0344a10258859c9e91d498f93cdaf7e09ac2df4cd4ebd7cf8704d89fa4c108f1f2f561c945070803449b0258c99fd9da96ccf121aff2abe3869119cfbed19bdd05b0e3aaab03f9dd9b02d1bd01cb150803448f0258c1b989e3f292f73ccaf58cedb8f577ab83f0ebbd4fe09cf9f101dfc8b106dd95059b0b07010a0344890258b9d2b9edcdd8fd58cf94b5f2e1ff6cf194e9ea8d12f3cf9aa907f6ca8b0cdff7059b0b080344830258af9ef9fac7e1857ecfabe3f192cb0ec4e3aba2ff08e7afdfdb079e99cb01cbf1790b080343fb0258a7b8aa84a3a78b0199dcaaa8a9e7f779fb8ceeeacb7cce98cba50683d6e104c8810bc71703010a0343f50258a29eca8ae0ab8f01ab8eafe5c7b1c70297dfab84afed0281daf4ea8f01d4e5b9af71c3f9309b01fd210b0a0343f1025897eb8a97dab39701d0e49bea9ecdb901e5d2fed894cb04c3f4a78d03e59def04b697049f01080343e9025892d1aa9e97b79b01e4c7f2bcfacab752c7ad90a0af29fd97969d018fefd1019e8d059b3b03010a0343e50258889deaab91bfa30287fae5b7a6d3b502bdccbeebc69d048ffa95ac9102e6f1939b5793c50deb15080343dd025880b79ab4ed85a902a1edd4a2e0959304c69298adfee3028685a8a2e16992cadf01f4b8f30cd10b03010a0343d70257ebd09acee195b902eae483edb88ab70690d8d3c4b4cf04cecfdf9edd03f8f28b8568f897309b01e717010a0343c70257e3e9cad8bcdbbf038794f1b1f999e305dc928a86e4c701d490bf89ed11b992d30cb9d30b8d15080343c10257d49caaebf3e7cb03bbdeb4a8b6bd9d08fcf4bc8cf1c709ff8fc4f581018fee8e8501a8eedf569901fd0b010a0343b50257d1cfbaef92a9cd03c5cca9b3b7be8308c0ea9c84fbb54db2c7ffb11f83d5ed06f9db09d72103010a0343b30257ccb5daf5cfadd103d6ddd0c0aecccb09f9baf4ee908707c39fe790870383d69eb11390fb29812107030a0343af025bca95abdeaee99f11f5bcd68ee2b30ab9f4f4e6b103f9f99ce704efe29b01bff302e501080343a1025bbcc6bca5d3cca940d88a9df4b8a540c7eaf6c58d0193aa89ad01f4b8f304a8f308853b03010a034397025bb9e9f2e78e93ab4a90a5a0f6a7b5408ab5fac4a9358ee8b79315f3af8b149ba918852108034395025ba485a6f2e2cbbb0193abe39cdd8d8902e5d6bfe389b338e49af69d289680e70999f501fd2107010a034385025b999380f8cce7c301bbc68695c7d5bd2c92c1bdbdd520fb8c87bb0daf8ea506b0a921cd7703010a0342fd025cefa5acbdb1a0b307a6e7ff8087af038cd2dfedbd02e4a6b8c71ff88764e701fd2107010a0342f3025cd3c3c1f791a69f64fee8d9b0f3e901a0a8f4d5dbcd22ddfbd6b907ccfe8b74cf01a11503010a0342df025ccdfcdfe98af49b77e0f4c29f86ab01bb85beacca9901acd8d3cbc926ccdf8105fe8109d72107010a0342db025ccb99aee287db990182d49c97b0b1bd07fec6fcd5ef05c78aaa854a80e701bff3059b210b030a0342d9025cbda8b9bef7de8f01b0c8b0eccc9bad01cea9aeeb98db24c1aeccad07ef8db702adc702eb15080342cf025dfbe5c481d8ab8707ec8ff798dad13cbdeae08349fda9c91efba124bd0b01080342c9025df0c08ddaaea68f2ddcb0e0d2a1cf23f2fd9285b744e6dfe135a58f4a9b7707080342c1025ddfc7fc9faf9edb66bac581f0819d62c0bdde93d360c9c789e9018ee6bb99559d8101abfb5715010a0342b5025dafc8f5b89cc9dd0287fae5b7a6d3b501b69df4a8d0f336cac2acb51ab4d3fd07ceb9188501bb07030a034293025da78cecdadd868302a583a0ac9b84e57cb4e8f9ffa545f7bca6813e9da4b346e48301abfb04b115010a03428d025fe1839fccb49fe91ae3d2d1d5c5d726eceedcb7e522f1e1d08d01abf2f50995170b03010a0341ff025fdb9ca7c4e5e78d2daca189f9b1b57c92f8bf94a336e6a6f49d10be8ddf0bed8d04e11703010a0341fb026087a0c39ba4d7ef2a8aa6b798db9b3fa6b18bd3d533e5e2dbdb0faabb870ba4ad03ed1d07030a0341ef026084ab98af97c3ed33fdd58fbcd2c71d93eacae1e10aec998c8702b4e4bb02b3b9059b1703010a0341ed025ffbcb97eaf087e750f0dd9f90bcb31ce6f0c6d1a108f6d58bd503f9dd9b02b3b901fd31080341e7025ff5e0c292d5dfe3648fd783a992b31fb9acc7e3b722e2faeaf90deda89104f6c30bc73107010a0341e3025fca80bfbd90b3c501f1d4e8c8ffb3bb0391dce4d88ca706a2eca5d09509a5a6f79f09c7c0fd05c1d10acd1d030a0341c5025fc78b94d1839fc301f9cecc96c6ccb304ecd9c5b986e302bda8c4fbd901cdb2e29d0293f5915dc931080341c30261cccacfddbcb7dd1aaff38296f5b317fcfc9fc3d322ddfbd6b906e3c4f501ded101fd4507030a0341b90261c0d3c4d1c993b541a28ebcf8c5830bafc6d2ead567f0bb9f05cf9b0deb0b01080341b10261b7da9ca8d2d8975eb4c1b9c1d1fd04fdba88fd917d8a83b5018c9f9d23bf4d07080341ab0261a8e5aeb9e2cae5018d879bced7e3db01eeb6a6b0bea902c3dcdac7a901a9f3a3a93eff9760ed1707010a0341a1026185808d9688dded0281fe95b8e295cf01a9d6d7dda2fb2ef1dccf8912f89be3571103080341890260f38dbcc49be7b102b8d7bbce8bbac504e7c2b7f4abdd019ed182d9f54ac6f6870a82e506cf170b010a0340fd0260ea94949ba5ac9302dac992f3c0f3d5038af9fdb2d73a82ebc731bcd33dd101b50b07010a0340f70260d5a3e0e6bbcccd039c9aecd6b1b2fd029f9cab98f88d03bdfca6f7bb04b796948501b5b3db039d3b03010a0340e90260cfa89ba0c1fab903aabae285c4bdcd07b1fcd9e988ef03bdfca6f7bb04de9ec8e75ed3c71bb501bb07010a0340e50260ccaab8bdc591af03b3f782c0baf5b307d182d882cdbb01c5bbd7edc901e786d28101bfe9fd4ddb01bb1d030a0340e30260c6aef2f7cbbf9b03ceceb5cafdace72de7fab9f5f304fb91d5bf2886b745a5791503010a0340df0260b1bebfc2e1dfd5048dc48bc4a2e6bd059db280eaa6f70c91fcd4e3eb0dd5e3f903c8cb06cf77080340d10260abc2f9fce88dc104a2d098b9af839903cbf6b7d5bba504958f9cfbd701d3abb6a903b98f04e117080340cd0260a2c9d1d3f1d2a304c28a9ed597edaf019ff4c4dc80f50292d1c59ce76e90d089268ff71089019307010a0340c7026084dff5f691b7bf05a18fc3fddda5c30399b5c2f4d8f95bace7c7b5019f898b58cb02e50b03010a0340b30265aefb8e9a9dbc9b0e97a9b59ec9c309e596bf8d8f06d6f091e3059ed99309edcb099503080340ad0265a8d4cdcae3d8ff21f0e6acb1fab10dfbf8dce5a9048fbeb3bd7da28701989905890b03010a0340a90265a5c1ada386e7b12bbcfea8e3efa730a8a5ddf4df28989dd1e315cbbbd30ba4ad09d721080340a7026595e18bdcb6afab5ce7a99791effb30a0e48288850fd9c1e3fb09ea8dd70baf8908855703010a03409d026592cdebb4d9bddd66fffaa0fb8bb106c1c9f6e8c906b9f9e6ef4a80e712e115070803409b026582edc9ee8985d70196be93f689e3bb01f28ab3afb0972e9ba0be9142a8baab489fcd43e15711030a0340910264e6c0a788c5879901ebfaddbbd4cf810596e0dfcda5b904b8f0c8cd8b02f79e8a9f01feed8102e5e107eb17010a033fff0264d3cce59a97ddc502abdcefd493f0e551e7b9e3f1f9168da0948d12d092ed21c6c724bd4d0b010a033ff30264c6ffe3fba4978d02d192c4a5df9cb502d5b0e1abe7fb0299a9cfbcb50197fa99a75fa5af2aaf0b07010a033feb0264c0d9a3abeab3f102e4d0bcecaa9ae502f6bdc9bcaa81669aac9fd506f2e68d03f8e9571503010a033fe70264b79fc2b4d3df8702ff96e4adb49fab05f9a8b1aac091048cfdd380874f94dadb02eead02eb2108033fe10267cacd9996b2c18b20ddbcd2fbd4b909ff8fc4f58101bef6c1e10292d58f64e7059b0308033fd3026885d38cd9b9f7d736a2e7c982b3a909c3a0b7a5b901eb93e8fd0199ccef4ddb01e70308033fbb0267fbe7fbb3cee0d953e79bcaeaaec142e0fbc9c4b71a8fb3a08703918c9103e583039d210b010a033fb50267f1fcea8de3c9db71e0ca9cadbcbf479c82abceeb1ab68f9f91079e99cb09d5b517c12107030a033faf0267e1caa2cedbce8901a2fe83afeecca101a5fcbe879b8531c7e19db90184a89d01bff309d70708033fa50267d4bbb69ca284e101caf6e3eeece7df01a9bdf1e6ebbf019bc0e3d2d101c3d4b9ef41bffd0deb3b03010a033f9d0267cdf4808385a08d01df8fd2f5a8b2b3018fb7e9e496c778d7dfdbbb0285e9e1812fc1f101fd3307030a033f990267cad0a4f6b6ede301e9cfa0b2b5aaf74fcceec3ead33ba78ad6d320d08db10dd88305f70708033f970267c0e593d0cbd6e50287fae5b7a6d3b522a096d5989b0d96b3a9cf07c480c102e5e1059b3307030a033f910267ad8ef184f5a8e902c3a4b8b2d0859572fd8684e69b01b088b9c3b701b0b3a3bd5c9e8161c902bf08033f8502679cdca9c5edad9702ece8caa58f80d109a695bbee93b306b1aceaa2e906bcf4aca9028fadcf08e70708033efb026792f198a082969903908b9880fc97f90485afc092ada902b88cbfe29d0280e090a301cff68901938501fd210b03010c033ef5026aca8ed894eaacbf0bf0c0c7feafdf05f4f7e0f5d905f4ea9dab2dc9c320c3570b07010a033ee7026aa4e3fafbdd96b97ad9c3a5c7fd9536ec8aef9cfd03f3a3e5b74086d92aaf01cb2107010a033ed1026a9accd5f4f0edc30197dcd6ea93b9f701dda0c0dbf8e339c89beec31580f1f123e8f970bf01b50b010a033ecb026a979a9ef2ccdff101a1918dab9790f502b6bce4bea2f765d1e2d99148a3cda106f9db039d0708033ec90269fc86e6e0abf2e101f3a1e1eeb4efed0195ffe2dbc6fb48bfdbb9f1248587bf288d210708033eb90269c992adbe8ea693038bceed9ea8c7d73badc2cdfac704c68edc9902d4cbeb02dded01fd0b08033e9b0269b4e3e3b0b5d4a703c1c0d7e6c19fb7079cd6fbb8cd936bf3cfd5ed1cb5f4b70885a305890108033e8f0269b1b1acae91c6d503cdedcbc8e1828f04feb7f8a0e38716c5c3cb990cec819707ceb92aaf0308033e8d02699d82e2a0b8f4e9048cd6fca6b49efd02e9978d83f2db02a7b49b9175d8e90298db03870108033e810269969df49bf0d9c504959da3d1ee83870eb182f1c5e7d10debbdbcd389029cfadba15c9e8139a9039d17010a033dfd02698c86cf9584b0cf04b3f2b6f69cf3910dfabdfae9befd18f2fba9c4892a95ab8693018198ad01989901fd33030a033df70268febcf38bf3fa8704ea9fd2a8c2f8ef1e89f5deef9d32dca396f90ddec8ef018afb790b07010a033def0268ea8ea8fe9ba89b05a6a6a4acdd85b36bd8f7b690a50da9b3b3bd02fba6a70dd883039d170b010a033de30268dff783f7aeffa505bdf69be78280e107c1f6d2c59beb03f2d1fed4d503a8cc958b529b9164e71d08033ddd026ecb85bce29ee9bd16d48bb494b0b911c6cbc0afb507dcfcdaeb059ed99340930b0308033dcb026ec3ee8dccdadce12aa8c3d6e0bfa9018a9d92978ffd01b8afaaccf71da2c2990baf890a9d1508033dc7026ec0a2b681f8d6b334eaed9bd7c2917089a8addadd42a7e0bca733a2b9cd3697e101ceab571d010a033dc5026eb98b86ecb4c9d749e89feac7dca540f9d2f9858b5ecee895a766bec2f13697e101eb9b7907030a033dc1026eaea8808c8eb6cd66ceb29adef8d302cfe5a7e698e901c0cbd4d8eb22d0b1f504bfd906cf4d0b010a033dbb026e95969b80e08a8b01ad898ce9c8bcc904a3d8a2bccdf105d289efb6df08b1a31dd9170b03010a033dad026dffd08dc093e3f701eed1d0c080aaf54ba2eaa9c9a30182d4bac1ff12989ca11efba10deb170b010a033da1026dea89ffffc7bde302a6c88d82acfebd06badcf896dcf506cac3f4f4c94ddbd38925f4a50fd11503010a033d95026ddfa6f99fa1aad902c89aff9aeaacff03e0eaaa94998d03a9dc87a29101a8d389cd30d3fd06cf3308033d8f026dd4c3f2befb97cf02e1eeaceafff0bb0982b6f08eb1f10490a0b7a5df0c86d7bf0cd1b701bb0308033d8902709496c5bae3be897aca9082f0db9f01a2ac9fa8ddbf47cee5a1911084d4d711ddd909f3170b010a033cf102708ce7abe4af8da5018ee4d1e6f2f7af01edadf98393eb01adeae3edfb4af6ed911484bb12e15707010a033ced026fd5c5ab9ca69fb702a6c88d82acfebd0681bcacbab1cd0992bbdfe4f30ea8ee84eb1ccad0fd3ad8f50183a701e7170b010c033ccf026fd1eddeb18c878502b6e4b3d6d0b7dd21c2cdbd83d1098cfe97ab09c7c0fd109bff0cd15703010a033ccd026fcabec4dad7d6a102cbd0b1d3bae7a71be9c5facdf70ea7b8cf8d0ec2a3cf02f1cf0b8d1708033cc9026fb4b0f7d7bac3f5038786b8c9dedeaf0396eaf8f0cca90281daf4ea8f02eeffa3c75f8de915df3b08033cbd026f9acbdde983999703d2b0d4a9fa93e95398e7bacfb301cda9a58ca3019a86ecbd599fc10bc74d17030a033caf0272eaebfcede0a3dd1089b8a6d3ebf112d5a7ec96c51fbdbac3c702fba6a702c6d301b50108033cab0272dfb6a39b8eb2d32f93f2f5c5f5dd50ec8395ae9b45fae1af1d809f309b01fd2103010a033ca50272c4e3d284fa80917994f68cde8cd923aeeec094e105acc290b10780a5fb0788d50acd1503010a033c970272bd9596a398dfb5018d91babf89bbd101acba91c7c7c501fe8984f50aa98b11b9330308033c930272adf89edfd69dfd01b880ba87f1cddf48b3eb8682a320f7978ae124bdaae911ddd90deb01b507010a033c8b0272a6a9e2fdf4fda101cd9dc0b5f6cce330deb2f5e2d93c8ccce9d9399ba89505fe810acd3107010a033c870273edfede83cbd6ef1a87c185c6e5c704f7db84d8e925ae9bcf32b8ad70bf331108033c810273dec5d4bdcebff743efca95dba7bd44808bb491bf1993bf89d113ffccb112f3bb05f70708033bf90273d6e98fdacff4bb59bbb3d5ff95b30be5ebbaf7d71eebdcd3a93cc6aa911ddfeb1fe7570b030a033bf50273b09ab7ebd6fb8f01c382acb0a4f9e527b1bfe0b299059deba1a9028aefc101daaf310708033be10273a4cfd0d79989f501e2aae591ad80bd5bd8a4b1e39b658de4f09d3e9da4b303a1fd791708033bdb027594e3e8ceaea5d729f5cdd8e9b725e5a7adfb15e0f2e30999f511b9791707010a033bd70274f1b8d1b6ccf9c55fc0dbadd3dfef4cbda6b791912494ebad830fd0e5f916cb070308033bc50274d5facdcee4e5b701a7fcd7e981a9b902cfc8b48cfdfd1a9199e5a30be2bfbb04dbaf07bd3b08033bb70274ce8dba9eebcdb301bed28ddd80c191019eb1cdb0f7dd1eebdcd3a9128b84a30ad69517c13303010a033bb30274b6c6808f8085a701fdfec3add7cfa301ddbfeebca7b501c5c8c4e3c5018da48cfd64d3d5309b5707030a033ba70274b2cfb6b783b9a50287fae5b7a6d3b502afb4b483898905bee0ba95b5039c8e90a701f9fbff13ed01a107030a033ba50274a6ebd9af8dd59f02a893b2bbb3cf830291f0ccc8ece36df2ccbbdd54aee4b91390fb1bb501cb0b010a033b9f02749b87fca797f19902c48ce2e3f48ed7068bf3849ac5b703f19f829ee12d8fdaa109addb059b4507030a033b990274939ae8f79ed99502d8bed0a7d0e8c30780f2abb5a88b01a7e2afaddf6cdc84b72cfcd310892108033b950273fbd3aee7b39189039ee5c3fbbcdec147f89cc8ea9b1acadefdfb0a8ed1830999f50b8d2107010a033b890273f7dce58fb6c58703a89988ca8aa1ab01e6ace6daf38133a8c499a10ad5aec50885a303870b03010a033b870273e48bf4d7c7c8fd03ded3bcdda6dd8b46e782ecb6c71ec3dbacaf13c2d5f309939f01930308033afd0273e095aaffcafcfb03e9abb9e3a094f1418a8fc98e8f10a399e0cb188ed7e732b8ad3dd13b03010a033afb0273d4b1cdf7d598f503faf0cfcbb6ccef0eebe4e6bfbfd906cac3f4f4c90b9a9babc903dd9ba1450108033af50273ccc4bac7dc80f1049893a9ebadb9c706ecc4928187ed07b7f9cef38b0885abcca105c892f706f9db09f321070a033af10273bcea93e7e9d0e904bff09885dac7a709df85d0c7f1af57ffb4bc8f08c0f1e909b3dd1afb3b03010a033ae902788bef978395a8890ed9a5a7a1d1db04a498f8fba501dfd4e2952fc1f10b06033ae30277ffcdf4edeea8b72ef29998bfc2e11faae495feb1029599dca97da28702bef104e11703010a033add0277eb96bbf582d3d964fbe9ccf7eba316ec89e8c9a312addbe5a722dce4bf06a0d702d70708033ad30277daea8eadf9a9c1018e83bb8b87a5f702a885c1e39e8701f4fc96a6d501a186e98d5793c5529f4508033acb0277c6b2d5b58dd4e301c5a2aeae9785ab018c8be0fdbf931eebdcd3a9049895d506a0d70a9d0b08033ac10277c2a7ca83abaa9d01d086ad89bc8ad1018eb4a1cbcee34b9f8486f105f09bed03daa708850708033abf0206b100000186df00
      (by decide) ⟨91, rfl⟩ (by decide +kernel)
  have blk57 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,4,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],179,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk51 (.cons blk52 (.cons blk53 (.cons blk54 (.cons blk55 (.cons blk56 (.nil)))))))
      400 428 0x985020198ee918aa5f0a34ae19ed9cfef01d1fdeedab70180948da5279eb911b93101080309810201e6ffdbe3a3899b04a5bff0d0a0c903c49891efcd1eb694f1239fe31dbd210b080308ff0208eaa2cd9ebdd2b505c1919ffe80d301a7ba80bca957d8ad9113868501fd1d01080308e9020ad5ebd18e80e1cd0fade8b5ebadfd1692e8858fa50ace89f3cd4b8c8561a11103080308e3020cdae1be92c8fbe718e2a0f5b2df06eeae8ce102f6cc8d03afb7049b0301080308dd020f87fbc39a9e93bf1a81a6dfcbbfd735f1cae3edd536d9989af514be94db16ebab2dc74d080308d502118682e3a8b790f111efdfafa8b9f90b9cdeb498e703a3a3d29303a0ff970289e105f73b080308cf0212efb0dde2c8f0b71e8bbaf8aabced0c97d5afe1b702d598c7a501bcc6e301e39f1d03080308c90214abc1cac0c48ea905e0cea38d9cbd02cedf96dafd018af998b30386b5038707010803120000000000000000000000000000000000000000000000000000000003a900
      (by decide) ⟨89, rfl⟩ (by decide +kernel)
  have blk58 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,5,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,true⟩],235,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x5c50201000005b5027fb4dc8fe3c0b70bbfdbe7aca504f2b9ddf302adb8e901daaf3b0301080305b30203000004ed020b96fe97a298d9c70491afb2e982b908b3a386adc30195f7abf311a1fd08e71701080302000004cb0201000004af020692cba882b2effd01f590afb988fd45e4a4becb48a3cda1408caf2dc73307080304ad02030000049502010000048d0201000003f902089893bea19fafa90fdfd9aaca95c53ceddfe58f1db3c7bb20ffc913ed3107080302000003ed027fd4a9a3a4b8ed32fceab8848517eff9e5c30bf8fcff06daaf189301fd0b07010a0303eb0203000003e70201000003cb0201000003ad0201000003a50201000003a102010000039b020cb4f281c49b84f30beed5a7b4f4c50b83e5c2bdf90a81cfe2a902bf82d502a2c74d07080302000003850201000002fd0201000002f10201000002ef0201000002eb0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)
  have blk59 : (⟨[⟨3,1,true⟩,⟨7,5,true⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk46 (.cons blk57 (.cons blk58 (.nil))))
      400 441 0x5ff0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000490afd769d6ab0222c0c2f4b8b1eec218d697c49fdede070300897cf6d4c77bc58fdb0202828cd4cda3ae8501b8c7fdc9919207030089000000000000040700000000000003c594f9138a87e50203c18bc0fafa8ed804d0cec39fcdf80704008903a9f0859f039fec8ed30213ba94f29288e219d5fec4e6f90704008900000000000027b5bdb938ad98a5025ce985bda1e5e5b8018f92c99c95a38a0704008901829398c19f4fc698c6d3020484c890b9a0fac0069cd0b28582f90704008900000407000000000582f2971aedb6eb02068cc5caf8b6a6c109f0d6e99c9dca0704008938d6c1cf9b37a7e9ce9f021af4f0efd189e32bcdcaa9c48d07040089000000000199999fbd03a2b2ccd90232c0f2d3d8b9de58c7dac98cff0704008901a988d9f18f21e891fd83026dc1c0cd9cdd01c082d1dbc0070400890000000000000000000003b600
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk60 : (⟨[⟨3,1,true⟩,⟨7,7,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],95,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 522 0x4e90201000000000003c90201000000000002e902010000000000000000000000029f02010000028f0201000000000000000001ed020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003930201000000000000000002bd02010000029302010000028d0201000000000000000000000000000001d30201000000000001c50201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ef020388a2a5dad4df04d3bd8cb2c75ecac1e73cc2fd05f7150301080315ed0220a8ebc882ba9501babaa2c5bb01f6bdc0cb44ff8d2fb531060315e7020500000aa102010000089b020d90dbb3d8b5c12bccacaabd0c8ad69504bb9d07eb03060302000005fb0201000000000004ab0201000000000002cd0201000000000002a30201000000000000000001eb0201000001df0201000000000001cf0201000001c70201000001c502010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048700
      (by decide) ⟨47, rfl⟩ (by decide +kernel)
  have blk61 : (⟨[⟨3,1,true⟩,⟨7,7,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk60 (.nil))
      400 410 0xddb027ae9fcc3eec6f5018684c58eb6f7249ac398b707ac94db08e1a10bc7650b03010a030dd9020300000aa30201000006fd0201000000000004ed0201000003850201000000000002bf0207f2cfacde939b06de92d49db73997b68930e0ff019e8d04e121010803020000000000028d0201000002870201000001f70201000001e90201000000000000000001cf0201000001cd020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008910201000006c30201000000000000000000000003c70201000000000002f50201000000000000000000000002b102010000000000000000000000028902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fed89bf3193ddf30229f695aab4dead49c195cfd090070400890000039700
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk62 : (⟨[⟨3,1,true⟩,⟨7,7,true⟩,⟨11,2,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 416 0x12b7022aa0fcb0bb98b73688988fd9d731bc80c5cb088c9cbf04b69757060312b50203000010ad0201d3a2e0cff384b77b9af0b6fcdb2fe1de8be138a2a29b49e9bb31e17701080310a9020386ccdcf3c9dc8f0696c7a1f3ddf90397b3fee3c70193b0f7fb019bc78f01989902eb2108030400000db5020100000cab0201000008c10201000000000006a10201000006890201000000000005a90201000005990201000004d702010000000000049d0201000004850201000000000003eb0201000003df0201000003d90201000003bf0201000003a302010000039b0201000000000003910201000002fd0201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000895c39684ace8e306b583a3aecda9070300890000039d00
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
  have blk63 : (⟨[⟨3,1,true⟩,⟨7,8,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 453 0x2dd0201000002c70201000002a50201000002970201000000000000000000000000000001b50201000001a70201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004eb0201000000000002ad0201000000000001ff0201000000000001e10201000000000001af02010000000000019f02010000019d020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cef0201000006ef0201000000000000000000000000048f02010000038502010000000002f3020100000000000000029502010000000000000001f902010000000000000000000000840000000000000101008500000000000000000001c90201000001010085000000000000000000008401a702010000000000000000000000000000000000000001970201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c200
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk64 : (⟨[⟨3,1,true⟩,⟨7,8,true⟩,⟨11,1,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk63 (.nil))
      400 499 0x15ef02010000000000089b0201000005fb0201000000000000000000000002cd0201000000000002a30201000000000000000001eb0201000001df0201000000000001cf0201000001c70201000001c5020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e10201000004a90201000003c50201000003a10201000002eb0201000000000000000000000001e10201000000000001cd0201000001bb0201000000000000000001a9020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f000
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk65 : (⟨[⟨3,1,true⟩,⟨7,9,true⟩,⟨11,1,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 424 0x3c50201000003a10201000002eb0201000000000000000000000001e10201000000000001cd0201000001bb0201000000000000000001a902010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dd0201000002c70201000002a50201000002970201000000000000000000000000000001b50201000001a702010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cef02010000000000048f0201000002f30201000002950201000000000000000000000000000000000001a7020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a500
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk66 : (⟨[⟨3,1,true⟩,⟨7,9,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk65 (.nil))
      400 535 0x1a70201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048f0201000002f30201000002950201000000000000000000000000000000000001a70201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e90201000000000002d702010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cd0201000000000002a30201000000000000000001eb0201000001df0201000000000001cf0201000001c70201000001c50201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk67 : (⟨[⟨3,1,true⟩,⟨7,4,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk26 (.cons blk29 (.cons blk59 (.cons blk61 (.cons blk62 (.cons blk64 (.cons blk66 (.nil))))))))
      400 516 0x15e1020100000de90201000000000009c50201000000000000000006970201000005f90201000000000000000000000000000000000003d10201000000000000000000000000000002ff0201000002fb0201000000000002e90201000000000002d7020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407000000002cb38bbcf359c5c099f702369cb3e188b190d326e2fca09cf08b070300894aeeaadb01ddbc95cf020395cbf4d3dde19e02a2849d898d9207030089000000000000148993e113d48ded020ba1bda6f3e0d6c403c38fdf8e80c807030089000005ff9bf713fc96cb0206d385b4beedcdf404e0c8c291e3860704008903d2adebf102bec3c7fd0224ef84fcdccddd1aaec186f9f70704008900000000000000000002f7e1a1a4f6e602b2ad86e0f2070400890000000000000000048100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk68 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk0 (.cons blk1 (.cons blk5 (.cons blk6 (.cons blk7 (.cons blk19 (.cons blk20 (.cons blk67 (.nil)))))))))
      400 504 0x3070000369de1d554c8f091020fefaf9da88d8cca05c4bec1aa9e8d07030089000019d4cbe31b9ff0870209defad5e8c1edfc07bbe0a99fe8ea0704008924f08da901b8a7d6d5020ca29589ded59fb209b3bdb08b9ee307040089698eeafaa501baf392c5a1023682b1fed0ada829b3d3c4d98e070400890000000000000000000002cec88db742f4e98b0217ffe0a8b598b0ae08c79ca3e6e09007030089040778ddc4a706cf8e8abb0201b4cfcdafcdcf9440b399e6f3a80704008900000000000001a1aef8a770d8debb021d93bfb9dbeabcfa0fcebacf8eafa8070400890407000000001d82f2c34691fda702018edcdd84cbf58a6db2b0a8a7dc07040089079a89d99710c2bf91eb0204f4c0a7de9de903e1dcfdbfdd07040089000000000000000000000032f49e8183e82bddebb1e4070400890000000000000000000000000000000004070000000000000d98ef0ed4e30272f0bd9486fefbaa01dbbc91bf938ba9070400890407000008d6b09bff01de89d2b3021be5fddbe0a6b5358dabb38df007040089000022c6d9f9012390cbca8cdc86438ec093a5d1070500897f8ddb8b09c4a088cf0247ac95d8be91bc0188a6c497ed8b0704008903a4a6f9aa895487e588b502019ad8e7a2aab802a7c4b48c830704008900000000000004070000000000000000000000000000000003f500
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  exact closes_of_closedBelow (slots := [(3, 1, true), (7, 2, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false), (59, 1, false)]) blk68
