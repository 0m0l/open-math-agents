import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1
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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h
  obtain ⟨c1, c2⟩ := h
  have hc1 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 3, false), (7, 1, false), (17, 1, false)]) c1
  have hc2 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 3, false), (7, 1, false), (17, 1, false), (37, 1, false), (43, 1, false)]) c2
  have blk0 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨47,1,false⟩],49,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 491 0x8c5eaeaf599be87df0fb3fdf39d9a8ebd1db7afc9849af43de1a6fbefcd0185febeec9202c3cc86e80704008945c7bec8b5010a85bbdad1a585e988128dbafbdea2aaf222cbb1cde9cb8c48caa0e09488019dbb90e8b60704008900189e99909fca9db52bd8d8c8c7adb753bcc5edfaf201af9483f3a302fc8088b407040089000006f09d9dcdf501a8a997a9c9049fcaeefae3030faadef4a7a28ddba21af1c2bc93e0d08d30bcb6f7a1e7eb5ccd9eb7f49001c2a8af8a9f0704008904070000000000000000000000000000000ba89b82dde9bea8c514b2ee81a992f3f326fbf4c7a6bee851e2b7dcfad701b1b2ebf0d607040089001ba9c295f5b989da31a1b0fe869b905e8e8dac849601c5bd898eda03acb6b28c0704008900000041f8c08494e08876f0d6cc81a601e38ed598e603dcc8dee40889f4c407040089000000139dc5dfe3a990fad421dc918bf0e496d53ce599b488cfcb7491c9aff1ed01f3d9aae09e070400890014cc98afeeb99e9dea248eae9fa98eb8bb418da2d8f5b1b57cb0a3dbc5bb0704008902cfb4c98c93012b98cbcd88acdfe84bddfbe5e888a30188c4b9a990a50284ebebccce07040089000000000000005abaca8e8fd385019ece959e82eb029df98b9ed104a2a4bbd008faa6d90704008900000000000000000000000003e800
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk1 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],53,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 583 0xab2bca485b2fbaab412decc9cf5f3a89a23e6b28d9cbbe24b8fc1a2859001a2fce29a880704008942a4dbf9a1b7010bffdfcdb8ff83f98015d0d5e9aeee83ba29a9b39fa28fa456db88f3fc8007040089001a81e8869486ca9e2ef385bfb0e2ac59ccbffee8ca01bc8186a39e070400890000000faa9f94bdb084b0b41af0d2d8c1c4b8dc30baedb59a99fe5cca9db9da900704008939fff18fd9012194b0dddbd0edd03a9299eabafc9868e8f6d7aee20704008901a9e0d7e8dd012783feb29dfdfaac3f9ee1ecf7efd66ef1c7d0c5ee070400890bdb97c598f3012dcbe3afd0f7bba846a7e0988de3ae71f5f08d91b4070400890000000000000000000000000407000000000000000000000000003ccaa6869880856d9bca80ab9b01d0d3a0bddd03b5e9b9ce07b5edb30704008900001fceb9abe10111d5b8bf95c3a2eb811efda2978bb8cb8737ecd3a0cea8d56ad98fe2ccfc01dff1c8faf50704008908a1f0caeb07ced9f5f715c5e0b7fd0327d6e3b88b868be745c9a0aa9df28a7db6c58d859401efcfae85e0070400890407000000000000000001aee5da84a4c50113c6a9ff81d1e7cc8d22a3d2b2efcb88803de68f91e681ee7687ef8994fe07040089002982dec8c1dad6ac47f6e397d8f4ed0181d690c7c7f301f7ddedfba50704008900000407040707007bb6e881fffd0139fafce8d6bba0af5df4cf8cb7eba501a4d59fddd98b0704008904070700000000000000000000000407040706000000000000000000040700000000040704070600000000000000000000000000000004c400
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk2 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0xbf2bfb8ead392fedb15b8e3faa59d8ead28fbe1acbfbda655fba6bffeed07040089039a9e9dda950119e78187cfa7a8a52ec2dc86c3a0fb58f09782f4fd01babfaa81ee0704008900000037f9cdc4b2c0ee64ef8896ac9001c0d9f4efb40394adfdca070400890000019cb5dfe3cfc9010fdba187f58a8593941bc6cbc0dd88eb9531d5e5efa4978b5ef29ea8d4ad070400890020fca7a4b489ff9139e7fedfb2fe97689ce9f48cc501c78efa8bcc07040089000006e785a9c90125ac8ee8ffb58fbc41bdc9aa89bfa47686b8bdb6f6070400890407070019fbe5e8b5e1012eca9ebea1fea0ee4bbcaaf58ba8ef0184aad5e2acac07040089040707000037f8be9ebdc7feb356a2d6dda2e5db018be3f7bae2b90704008902e7dad1ac89016286c8ebc8dcbd01979b8c8bd5f001f58093cbc80704008900000407048da584a29f0177a4f3f799a0cd01abc7e391c5ac0288c9d6c9a207040089000000000000000000000000000000000000040704070600049ca396df9d013da294a8dce5c4985ebdf79eb5d48601998b9dc6ace1028cb6e1b3b4070400890407060000000000000000000000000003aa00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk3 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,2,false⟩],45,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 523 0x1a19ce9d3f50104c6f3acb1fcf6b1e808d9cd8aa694efbf12a0decc95a9d227cdc4c5e4b95fd3b484a1070400890006ec8f86d6fefacd990cabbdb1f3aee5ff17c9c1d9cd8eec31bbeab1c3ab6ba8eda892070400890299f6effec10109b1eea4f2cafca2d810bbafecc3d48eb91dd79ae2a785c738da98b2a0c176fea6cc820704008901eca5edfc8b65a2c1b59721e0eb91dd030cc7b1a78e99c1bbb614acafbddff5bea223d6c8de9fb5b340a8d7eeb4fd7af08f82d30704008900000000000000000000000000004bddf289c90104fddaffcdf3e6ae8f09c2a88ec4cc84ba13fcbaff83ac8b2baa9c97f5ec68d2d2c89a07040089000dc78d88b5f5af8e19f2e999d1fede36abd8c6cbbc75f2a89fcc029cdcc4950704008900000008b8d2cec4d3b2faf00f9c9aac9e82c2ca1d89f982adf1d43d81fdf8adf00184afd8e8ee070400890014aff4b2e682fbfd24ddcad0e1b2af469690becb9a01939fdfb9eb02bfba838c0704008900000289f1acc491010cf282eaf1b0b0a59a16cd98a18ed8aac528dff285cee1f34decd7fbb8e801a3adc0fcd707040089001bf9c5949185e2ce3180f9a1c69bcc58acfceefaf601a8e59abef502e297c2830704008900000011e9bda1e1aaad83861cf0c9abadf3cde132d1d4e188ccb45ba5a081f69a01aeb487d5e20704008904070407060000000000000000000000000000000000000000000000048800
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk4 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk0 (.cons blk1 (.cons blk2 (.cons blk3 (.nil)))))
      400 579 0x40731c9e9d8acff0106b1aef4d492c4dc8c0c99c4cdd69fcbea19ccd59acc87be37c4d9b397f807040089000fb4c9d3e6ffafb21db8c0a5eafcea3de3d6d3cbb8018683d1d88007040089000010d18c8fb29f4ef8f3e9bffb02e9baaaf0dba90309bdf9d498a9a7b8c6118cc3f1f5e1f49020d589abe4e6f744c5b38a85ea0704008902a5979fc5d90114c88cafbdca89ef2589988dbeabad46e9b7cdacc40194cec6c1dd070400890000040710eafba4ed11ccdac9c111fdca9beb0320e886b8af88fde9359592c4d2dfc25d9ca7c281a001a887e2a482070400890028c9fef689f0eed93eca81b68c93e465b29fbc8d9401b1e4b09595070400890000000000000000000000000000000000000000000798efacc6b99ef5a80ddfa386e499a5ff1cebcbd3bda2923ec8f087c5f9070400890011affac08bbc98d62198e0bda78dd845d3b5bbb2c401978df694aa0704008900000029f7928acdd3a6508dd2a7af8501a88bebd4d302ecd6b7cf070400890000000000000000000000000000000000000010e4e1808de386bde71db7d7d68dd0dfbd3588b98ce7f2ef65b0cec2c0da01d4ddceddab03cdc2b5cc0704008901b8c6bd95bd0113b2d8e5dcf9ac81b622819bd8f8f2c9ce3da886d4d0f7fc7591a5c7f2ba01f5e5ab92ce07040089002a86f3c8d4a880a049dec1efcfb9e80184f7f4f9f49201fdfc81e8ec0494f5c4e80704008900000000000000000061eb9a9b84d8ad01abc6bfbf97fa02b5a392f5bc04ceed96db09d7e99e1581dd0704008900000000000000000000000004c000
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk5 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨41,2,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 651 0x3ec97c1bdbd6da3d8fbf10291d08fc5db0304c59aa1cfd2f9e1ec08d6aead90c2e2eb1299f8acab87ee27bee4c693cd5fafe4abe5070400890005a9d0cc98d5d7c9800a969bf18aeab0e615acc2f3cb97ea2ea897d3dbbc07040089000cecfff2f5a083d618c6d7d7dc96f633c2bea597b46fe2d7b4b40704008900005bd4b995db970107f4ae8bd4db98a18a0ea18ce4acc6d3ac1b9ee182c9d3ab3994bcf2c2ae07040089001193818ddaa0bcfb1ef599b7adc3c13b8882dea5a07bf7d3b0e9070400890000000a8dc1bec3eed4ce8e11dc89cfeadcab8c1ff8f6a7aeafb63d83d6c7b0b50704008901d3b6f58cab011598e098f0a291872594cdbef498dd42ffa4f8cfcf7ffed284fa07040089000004070407060001a6f9d79da5ef0112e3cfb5d6eb9dd6d91cfae4f1cff8d2dd2ef5f7dbdfc09752a2fa9f8eed070400890407060000000000000000000000000000000000000000002791dbb0e50107d8f38ed6eee090980defcbf6b484fae21ac096e48faddc37ce81d28b9878d2bbfbe6070400890012c8ecd28395cbaa21bd82fad1b78c3ffaa88584cb018699eb8cce02a39395ed0704008900000498a9f69a850883a6c8f09905cac9d5ee93030bdfeb93d180b8b4e514cceede85a28b982591e4bdafad9646f9ede7efb60194f181d9f407040089000cc9aeb5d8ff9d92d51685f2dad2b39fe227dfaeacb6e7944bf791eddba30704008901addd90d0df011aaf92cca3e1829a2e9e8887c0b9eb53ad97c5b585019f9ef5c9ab070400890000040704070600000000000000000001ccd0dad1e901109fad90c0b7ddc3a41aa989f78c8685d42e93b69dfcc9d5539a80b684cb019efaa398ed07040089040704070600000000000000000000000000000000000000058800
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk6 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 426 0x11ee86f8d0ef0104f2929cbf85c3dddc09ac9b95faacf9da13ce8aed82eaee2ac5cde3ec8807040089000be78be78adaa78b16c6eeb7c884ad2fa9d6f8e4de66d68adce307040089000002bfe2e19b8d8f01bfefa4b998ab02bfe6f3e7dfb90307a1fad0dcc68ff48c0d8cc5d2b7899eb61982f9cbaa95b534c0f8ebdac307040089338fb692e9010fe0aca9defda6c41cb38d9ac9f0a236a0d6aef9fd71ecb7a9e807040089000020a9d880c1db0109a49d96e7bebcb7a010a3bbf6f2ea849b1dac8ea5d69ced3887edbacce60704008905d5a7b3d9c304accbabe2af03d89da7e6e50313bbfa87df8d96812291b9fc85b8ae3dc5a9b4ade875c99bc3bf07040089000004070407060003ebe4d0fea8a734b89595ffa30382f4a6d2a9e10311a080bff9f9f4de9a1acd8ed39a92afac2b8d92f090b7d14bc9f3c18cfe07040089001f8affbbb6f5c4f72ff8a497e5d4874dd6aab6e0cd01889990c3f307040089000001d6feadb3bf06b9b3a8f19b04e9a9b19d890326f7e3d2ff95c3ed37ffd79ce0ccf756ade385e58e018bf5f4ddca0704008900000000000000000000000000000000000003a700
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk7 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨59,1,false⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 441 0x1f6ea92e8af010fa9a4cea0eabdd3c51aeefbe7f3b799d230b7ea83b6eea45cc4b9aed5d301c295f6a2f6070400893c8eeb8fdbad0110b3fcc4abc2eeedf71ce292bc9b9be8f433ee9dd8dcaaf26389ffb4faed07040089078fd0a7a9c50894f98ee5f902dca8afccd30322b48798cf8c8de43caa9790eed0e56ce1d6e2f4bb01cfe4d1dbbd07040089000004070036f7fd95d1bef2de54dcbfbed5c9e80189a2ea8e85df01f0d98ffcc2070400890000000000000000000000000cd8c5ecb08b0110f9f28e98bce1e6de1ddcdef0c6fc8a8f35cba09dec8ec166b09f81cebf070400890023c9969aedaab2a33eafd2e3d8a09970b986e880b301d6e996c8c6070400890000028b8da68b0128a59deef3ee9aaa46d2e8fca9eba27faec6a1858807040089040707003bd59895cfd30132a0ce8ac0e19a9c51b6babb9386e1018ee2ff87a38e070400890407070007ec8eb5cb0169e4d994c5d3c701a39284efeffe0288aa988cda0704008900840000000000000000000000000407040706007abe898cc701428cd5829dd7a5ca65f7e2dcf1d0cc01a594d8d5d8bb02a1cccea9be070400890407060000000000000000000000000003b600
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk8 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],53,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk7 (.nil))
      400 444 0x981ee9680e196ed9b10a099c6a983f6d51f868eb68db79b41938fc9d4e4018dabd3d895070400890b9dbf829fb9010ab3d8a7a3a9d4bf8212e0e5c1b388b3a823eacbbdf2e09e4b98a8f18c82070400890016c7b0faf6a9ef8428d5b681d5a9964dd8d7f3f39801a383c58684070400890000000da5c39eea9f9ca38e17a7bfc5ebb1bde62a82d9a996aaa450a3dca8b9f20704008917e1bff1b7011cdfffd5b7c0cdb232b4ccc8d3a5ea5af0ed98ce800704008977a3cfebf30121ebd8b3e887e59636eab7dfa5aecc6092a690a5b40704008904071fe0bfd1ab8b01308be29ff4a4bfea45959ec7e3d2d26ad597ffd49c07040089000000000000000000000000000000000407040706000407000000000000000000000000000000000034c4ff899cf0815edbf78eea8b01b4fa91b58e02fbdac1ef06b7e2d807040089000004070407000000000000000004070407060010dea4e1cbcd07968fe0d7a102b285a09d8b0344a1b482eabea7ad69a2c6fcd483c001aac898a1bbf802ab898cddd907040089007b81bab4f1beea01bdda9392aaac02b3af9db2db049af9b1de07040089000000000000000000000000000000000000000003b900
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk9 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨47,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 481 0xaa896d2a3aeb9f6b012cc84e1ece9b0be23c2f7f4a091ee4ac58ebfbd8c070400890289bf8accbb0116b08adfd3c5e1e128abb5d0c08aab4d88b8cdafee01a1db9493cf0704008900000030c1f8c4feafc157bbb1d2f3ff01a78c9a89a902ded0958a07040089000001bad1aecbf5c7010dcfffdf8689eee4bb17f1fc85abfca0f12b88fad5ad829b52a49c82cabe07040089001ccbc0bbb9efd5b53290d4fda4ccc25ab088fcf4b401acd498e58307040089000064bdbbc70120b0b5e3e5a88e8638e2f6ecacb19e66acf8c1c3ac070400890407070005fadff2af0128b1afb6e8f0efc141b7d89881b6ea72de91eebe8807040089040707000030c0a5c5b5f390e64ae69e91cebfb07998d7dbdd8d070400890407070004070294eeb6b5d10167b6cc8d88c4b90194dfe3b0ffa301e5b2c5feb207040089000002aef48da88aa70152a2aec5a4d9d9e26cc7deb3ebe7e6019c90f0e1c9830704008904070700000000000000000000000000000000000000000004070407060004070600048df793e0b30135909afed0ed9af751f7899ea39f8e0184dfdb8f83ca01e8e1d7f09b07040089040706000044b592f5bbd5c38762b2c6ada0ccf60197def5e080f001f5ee8689d70704008904070600000000000000000000000000000003de00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk10 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 410 0x1c9c7e7d0e4bf03e0afde93ec9b02d7fe9cffdc89030cc284a4d5a3c8b98515f985e1cdd1d39227c898e7eda8e44bcaf0adc9930704008969c5f7e8ef011aa1cec6a8dc8be62e86ab85e8dba45382b4aec5de019ecd99c3ed070400890000018faab2bf10decde29b05ca99f689031ddee8b5b5e689fa3492fbbcad9df25e81deccadb8070400890407070004f8f2dfe704ea8db2e30ea0ddbea103258ca59af6a0e1a33c8db7b6fbc6ec69b1edbbc787070400890042ecee82a985eb6ca8a3d6b2a001bdf5fbf68e0704008900000194949282ac83012cc6cc9f84ccb2d844daaed1e594cd6fa98cb0a29e070400890407070004070adba5e4d49907fda3bbed9d06cea2a7b9df035f80a6fecfc0fa0188d0fd8deb8d01d2daf9ffd907040089000002c3f7ddb4bf9f018aea95dfd1fb2ea3b1f59ba9034bc8d6f7bfa6c9c463dbf9a89edfdb018fb591daf9ea070400890407070009b097ad8f09b88bcbab09bc85dab903018dc4c68ad6ef9b01b3afcaf0b19a01ecd997cbd607040089000000000000000000000000000000000000000000000000039700
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
  have blk11 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk10 (.nil))
      400 545 0x47b2de93e08d0109bcdae383e0dd8fcd118aa5b9df8df79320d0e68ee5bb8544bcb6e6b1960704008901b6afede0d301e8f6f0e7ff069ff2d8c6d50314c6f7e7ea88b3c225878ca3dfd5b446e5b7f7f0830194c694ece607040089000002b4d18add0115fcf7d79afc8ba827cf9abbefdc864bd8a3a487860704008902ac87d1a6a9012e8badd4a7c6fe538bbaf0aab4019edebee7df07040089000002efa9b4dd011ce69190b3cfc1d032bfade894b0985b84a08edae2070400890407070001fe89ced50123f5e299b8e3eecb3a99c5ff8ccdc066869c85b7ae0704008904070700002b91e9a6bbebe7f442c3cabeb498aa6be5b382a3f30704008904070700040703dce1e3a9ab015bfeeba884b0b70184a6ccd6abd101cc8481858c07040089000001fc81e5f58afd01499689a5fda1dfa860c7ada0fb88ec018aefa081b0f90704008904070700018bc0ffb5ee95015fa8c2ceddd0b7e078e685ecd39685019fb3c38cddee070400890407070000000000000000000000000000000000000000000000000000000407040706000407060007cfa9b0e08b01c2c2b5879704caa4c6d1dd0330e6dcfdb79f97b14ba1c0dedeb9a579f8dbf7bccf01d5e8db87e5070400890057f98ce3c3f4ed0187d0acb0d08001dbe09487b80381a8cd9907040089000001dad5d5f3b7013eecb2f5a5ca80815ab1bca4b0a5ab018bb289d8be8a01e1ecd6ff8e07040089040706000000000000000000000000000000049e00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk12 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 442 0x2bdb8c7c10111d4abd2d593c39d1feafdc7c196c33ce984f1d8950704008901f4a599a9fd012584ba9290bead42e295f1e7cb7fc781d9b007040089000002e98fb1c101179285b2a6c88fd428c9dbeeff9dfc4993a99ceade070400890407070076fc8899011ceed090c7f6bebd2ee29daff2f5b25280b3c0d99d07040089040707007eb583f90122d597d387a8a79635baf1ca8eaed756cf9aeeadf4070400890407070004070d92b8efe70149f685a0c1cda86aa8aa89aeeb01a3faaba5c307040089000001e79fe8e1fce1013ae6b7bcf184e1fa4dcbe4f5a4ffd16fcbf5e7fbd0070400890407070001c999dfc2add9014ccc9cffba8c83f5618994a2e5c0cf01808c8af595dd07040089040707000060b6d28d88f78be277eab6e79ddec10197eee6b4a0c8070400890407070001fef1fd87cbf1016ed4c48fe2f7d2b30184b0bead97ecb001a4c19d82dbdc07040089040707000079defbd892ee94d3018efba1d89fc5b601ab82dac5d6dd0704008901dfe1ba97cf010197a1c3c891cfcc01b1d0bcc6cfad01d4bee2e0b20704008900000000000000000000000000000000000000000000000000000000000000000000000003b700
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk13 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk11 (.cons blk12 (.nil)))
      400 596 0x2c5e2dfb8e4ebde9405abcb80f794d3aa0bcb84adb4b5b61bfdd5b1a5974c9aa9f38f0704008904070007f5bfda9c90cdcc10ced7c1c1a98b2485e99fbdb25786e8b8d30704008900000004d3ddeb8fa0b494ee08f28efcb488b5e012d49782f9ebec28bd91b3fba207040089000b9ddac49fc6a19515bad58a82fadb2d83bf8edea461d7ecdcd507040089000040d0e2e783fd0106f4e6ec90acfe8be60cbb91dfe3e4f78c17e7b6f683b5a731facdbcf49d07040089000efeb8f5e0e597b21b82cdb09ea2c433cfbdedacb36ca8f180d60704008900000008eac4d7cae7a1d1f20fbea7e39bdbd1dd1bf5df92b5c99b35abb9cba7a00704008901a7d49fffd90112c2fbdfc1edacbb20bda7f18fc3983ac6efc8aaae6feec7e2810704008900000407040706004be8deee86c50110b4ea80c28bb5a18c19a7eab59db894b22981acb5ebd2eb47f4aae8f6c807040089040706000407000000000000000000000000000000000000000000000000000004070407000004eacba7d1010a91ccc9c6f19cb415a2ea8fecefd02e9393e5d28e070400890407070002a0c8ccb1010e9ae8f784de93ae1b92e1a6a3e5be38fba6b2f99c07040089001ee7d2ac80abe93aee8ff8aeba7bc1a7df91070400890000000000000000000000000005ddbdb2a59e9de2db0af9a391dffccfe016fcb0c6e8eeaf31eb90b1c0de0704008962f3a49cb3010debb2fcd3bb9cd81ab894fbc1ebae37bd998dd5d278adfe87f40704008900000021b2fea6caa2ce3fe791e2c59e0185f1cd93fc02a2bbf18c07040089000000000000000000000000000004d100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk14 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨41,2,true⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 430 0x1afbb1c4e28101049ef4d4f8cda5fce6088d9a8da1d0e7881180b6e396a7b424f1defc84fa07040089000a9e9dd5aaf1dc9b13c790c7a9e8be2984bbf698df598397d9a807040089000002bdf0cb80abe101889dfbc9a5852db4d3ede1d70306a6adb8a8a6c3b0d10baddaf7c6ed8f8715d99eb8baf8c42dc3d2e1bee307040089018cefe2dca7010dd4ad93e688c4f018cffaefb4b3b22f85d3e7f98962dbcd9fa70704008900005bbb8fed8495010886a6db9cf69894fd0e8ec7b1befec9f019b8f2a39280fe30ce8fe7b7ae0704008903f5d186e5ed04ffb9c9bec105c4adeaeaeb0310f0e0ee85adddb81dccdcd7dfa7e635aeb08dfb8c65f989e1a70704008900000407040706003fd7c4d083c95fd4d59096cd02def8a0b0e9ef030efaca8faecff7a9ba1788cda5c9b8faa325affbced9eae841c4a9b48a9607040089001afa9d86b4d2c1e229c8eabea98bc443ad8c90dcb9768cb8aba6070400890000040704a9edc282b7058891dbeff301d885f3fad1032ce1faeba5d7c88d3b8997c580f3bf54fac1bfa599018382aab3a4070400890000000000000000000000000000000000000000000003ab00
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk15 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,3,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 480 0x10dcc0fe88f10101fc98b8c580b1aabe0491988190e5c3e508fc88d99df6a015d4d8d0a1c9070400890002e5dfe5b39ad7e39f05abbae9ebb189890b9a92c2e7cfea18a7aed8c4c70704008911c58a96cacd0103ddafcd98cfb398a006dccecdef8bc4e60cec94a291aee91afa84e0e7c40704008921e99df0bb8f0ebfb1b099ab04eabb9088b90304cdfcdc83c986eaf5088abcf0a2a8b6820ec8fc968efef41beaf6e3c8c30704008904070007ae8689f4cacdbef30bace5f3c39b939b12b1f2f0d2fcf9209fb0f1adbf070400890f97ad8e9306c0eee1bf0295cfcb950308faceb392fabb81df0cf187e281b08fe413ef90cd9080912098c1e4d49a38b981b0b807040089000000000000000000000000000000000000000000000184b6facdfb0102f6b7bd9adff792a305cbaaf8e0fa91b50bdd8489fde78619b8bcf58edb3db8d993c6070400890004b2e680b8fcaa91ce07f6cfaaa299eac80f92b0b297a7df1fe3b5a486f244f89ce899070400890184cfb1bfef01068487e3bea187d3e00ac9e0868ebdbcdb1388c899b8e0ad24b6c8fd83a64cb7e0bced070400890407000aa5d5d6bbb0a8a2db0ff088e0aa9c9f9a19dcbbc69aa3fe2d8d8bbdddaf0704008900000000000000000000000000000000000000000000000003dd00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk16 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,false⟩],39,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk8 (.cons blk9 (.cons blk13 (.cons blk14 (.cons blk15 (.nil))))))
      400 466 0x1a2c8b29d86e0869402e0d7d0e1def59a06d3e290aaecb6128fda9c92cc35f995bef20704008900000000000495ff80abe8cef80986bef5f2cb8615edeef3d5f23bc3dcaad001b199fafe04a99bf60704008900000001c7c7aed1d499acbc03b0f88eb3a9d3920895cb91eff0ce169fc79895b4429cb98faa070400891dbab480e7e50101dbebd2fcd18c80e403dcf8dd9dc9fbcf08ffeeb88dbc9f18c0febc99de07040089469cfac0eb03e1f98988f701a0d38382fd03058dd990d1bcf4bb0b8a9892dea8fc1ae187ccd2ea48efe98faa07040089000004071cfeffaf9301079bd0c8c8a0bffa0f928de3e7ad8820ecdad282f04faae293a907040089000000000000000000000000000f96c6dde4d98c20f6acfdaf824fc28798fe01d8c6fb840584d09a0704008900000407000cecb6a8889896ab18c5cb8dbfb3ee33c097a6e7cf6fddd7b7f8028debf4f607040089000000069ebe98bec2adbdcc0bf5bbcbb8b2ace71980fd858fc1dd36a0bf80a1cd07040089000f88b29a9796f5cc1ce48bed9ef4aa3cb2c784d9fe018383afe7b80704008900000024adee8385cb9745bafaa899f40191e0b79bd302bc9afc8a0704008900000000000000000000000000000000000000000000000003cf00
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk17 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,4,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 435 0x3a0200850035aea8ccf29ae1946ffcbc81efd3b001f2f695dd81ae04cad7ad9cfa0cbde380c8259494e6070400890000005edb92b699f9d0d901b4f8d1868f988a02fbd7aea1e9a106b7dbf3c79407040089007eb0b8d5a3bca49701e3eb95848dbbf903b3a2d9ed8ca70791adc4f7e00704008902d1a586b2f101019c97fec3da96b0ac0291eeb984defeed03eddcdfceedf307af9e8adda50704008904070407000000000000000000000000000000000000000188ebae8a8cb9ed9301f6d8feabb8d9e903d7a697c9b8d807dcfa8bd98110e1c3b9ee0704008907c3a0eee4cd0101c2a99cf1b69e8f8502d4dda9f0fb93b804e6a2ebfac2f60995c4bd86d60704008904070000000000000407000000000000000000000000000000000000000194f9afa7ada8fdf1028cc3afb6dcc2cf048180dacde69908b4bc9ed3ba129fb2b5b7070400890001cca9d6ab86f2d89302e6a2bfdba2f1b00585f2bce3d2d609d1f9a1fbb9149da290d40704008900000000000000000001dcffd6b5f7ec91b20383c0a7a89be49005bacca2e8fa920ab6d0e18ba915f0c4dec72fbbdeeb0704008900000000000000000000000003b000
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk18 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 580 0x9bd8dda919501118eafdb89c7cda3c723f498c9ccdbbfbd4df3b392d3feed01bc91efb990ea0480b0d5d2810704008941d3d8dfb50fc0b6a6a922d2ec92e303359786ae8f9ac5f66fcbd2cbe593fd01f28c9fd493e804c8d7c59af107040089004bb898c6e7c2cdf701908fd39ab0e0d102aeb5e9aceed205908cd183ff070400890c86e4a4a6a50164d4fedf82f1b5e801b5bda3cbe192de02dadaa9a0829105d7c1dced8c0704008925c5faf197d71caaa8f4929317dcbff5cfb1037cb4a59dcdbacc8d01da9285d59cedda0389a2aad591dc05efa8e0e5bb0704008904070001c6d399e9cccf83fb02b2ad84add2d7f303f0af85b891a106e6abf4bfa7070400890407000000000000000000000000000000000000000000000000000000528ffe99d1cec0d2019cf2cce6bcb2ca02c99cc4e9f49805ca9fc586a007040089006dcae9d6ffeafbcf01c5c7e697b7cbcd02f9b782a1a7a40697fdf893bd0704008902f1a5e2879f010187b7b5dfd9bcc4a301edbcad92e1a29903ac8f87bceeb306b1f2dec2c60704008904070407040700000000000000000000000000000000000000000076d6ac9e9b93948601d5f9b4dac2fcd00398deb382f4b706d9d6efa1aa0ec4dd80c1070400890eebb6f5d1830101a8c0e7a5fdc2ace602a7bba3cbaebfd70494d59df484b907f9d0d7d9e70704008904070407000000000000000000000407000295edbdb2e9ddb99303acbffbfe98a18205b6a3cc90c19609c1aed0f1870704008900000000000000000000000000000000000000000000000004c100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk19 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk4 (.cons blk5 (.cons blk6 (.cons blk16 (.cons blk17 (.cons blk18 (.nil)))))))
      400 453 0x4070009b697fab6c7b4f3d814b8e885a1e0ada631afece3d3f7920186bbc0e18db00390a2a0839e09e1ceea960704008917ada9b0f6d90692b3a2fa9d0b88c2eb829f030aff99cac1f48bb7ad17ecf49fbedba7f839cd87ebb9a2c1019cefe9e3a1ae03d2fcc0e8f4070400890022a3e79fe2d59fec4aafa7cbb7d7a201b3ce83eba89e03e99392cfe40bb089aeba07040089000000000000000000000000000000000001e781bf9af5899703f596e28ad4db09bab293c2e019e0b1b7eb4cd4bfe101efaa8b06bbf20704008900000002b6d3aaa2c9f3abe4058bede7b1bcd2c00b8699cef8acde1ad7b6cfc6ea48d5cb9cd801d8a8b996070400892cc7d6beb90102d6dec4e397e4a3d305cf989ae79ae9b90c98a395a395a11db89afbeace5096ae9add0704008938cba3c4b4975e9289f6ead370f5bd9085f1030387c0cdf2f8ebd2cd06b5c2a9e0b48ffe0df6a3b5d9eac321d0aef39a8e070400890183bc8784bd0108a99f9c8cccb0da11bba284b3ceb125f1b1fcc4c45bbfde8fdd07040089000000000000000000000000000000000017cfecf1fcfab431c990c7a5d06bc5da948e0283ddbcda05c3ace810b9c60704008900000000000000000000000003c200
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk20 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨17,2,true⟩],47,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 621 0x1b093d6c295b384f702bdc9aab2e3efe504dedab6a087ac09f98bb0e4e515c9faa8da070400890001f1d596b8eba5efc003a7deff839cc9ae05fbf6fcb8a5840bb3b9a1a8cf17f6b999e507040089040704070004c5b1d3d6bda0d1de06c493d1c1b492900a89bed5cdde9e10a9a6acddbf1ccfb6fbfc070400892589acdcfdd10106aef4a6c29bc692eb08b3abf8e1f7be940c8ac7ea8bb4b612d187b999a0070400890000000000000000000000000000000000000000000000000003cccdd0d3e8a3bf06beb1e7f8ba910cb2b5918aaf1a80efbf8838b5fac10188a1d40704008900000002a6f8f297f2a3bbf2048594ed8589a0aa07a4ace6eabfc00df59aafb8a61d99ceb5aa3facdbfc070400890005c7e495e4b2d0bf09e087a7f9d6fc11ca82aee4aa21cac5bcd546bbf2a00198f0c307040089000039cadfe3930103f8cd90fb92c0e5ad06b1cadfc4a4bbc70b99c999bdef9d1498bbed858f26c9bee1ba07040089040700078bd2cef5f0e399fb0a99b0acbc9df0b50fdd8eb594b49819bde0a2a4a02cd79ea3c107040089000000000000000000000008a0d3b4d8e8ead90db085c3c6ffd617b9f894a1a12aa3f989b750e39ed401a9bfb30704008900000005c3fbe19fc9bf81bf08c3e6fa9b8d8ca60de8fff6cfc7b2189de7a9b5c32bd7fee3ed53bb9aa3070400890407040705000181b9b8a5d30108e7e0ef95dae1eba20cd5f8cfac959df513c5a7c1a6e7d11fd4e0b5fae337c299a4d907040089000ff0a5c3daac9cdf16eaecd08ef0b9239bc3a3d3843987aac9f46485ebf5070400890000000000000000000000000407040704000000000000000000000000000000000004ea00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk21 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],61,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 647 0x3819b95aef79c9ded04f0928bf7e4e88208c6b1a199f6ed0fb4fceeab8b1db9a28ff00704008904070407060012dfc588e2d90104bbe9baa880f8c5cc06f1ecd3e195c0820b94e8e0e9cba513c9a9d3edd807040089040706000005e0b1c4fdc5d38ffc08a389b3dfda8d890ce1a2c6c6bde514d6a7e3dd8a070400893bce98ada1010a8ada83b6af96d90ec0a5b7a1cdee16aedbd3d79f249ea9c8ac07040089000004073bde95b787010dafb28bd986fe9511d2aaacbbb9fe19aff7efb4b02790eeeafe0704008900003386b3f7a881010b89b5a0d4f5a5aaae0e84aa92cad5a3ed12c2b4fce7e79f1ad1919cbef9070400890407060035f3d1cccbb9010edaf2e5efba8eb6ce12a3f4c7f5b0cdc31795b79ac18ed41ec992dfd798070400890407060000000000000000000000000000000000000000000000000004070407050008c7b7e0c50106a6b2a48ec58bc4ca0987e0e1fb8380dc0dfcc584c8c2a216d1f1bceefb27d99cf1d807040089000bad96eac5a6aeb210a9fbb8ef9685199789f88b8128e699e9b347c4dea90704008900000008ebe591f9c5ddeb900bd5bfc39ddffd8c10e3f9c89fa3ef19f0c08cdbaf29f78bc0a507040089040741f1a6e5810110a7f3e4d7c4a0b615c39693b09ad61efabfbfe99e0704008946acb69c8b0113e8c191e9e595a8198ecaf9b8e1df2191f6d8ffd10704008900000000000000000000438ba7dfaad5010d96f3ddb7bec0dbb410d9edf592aea1e616858be1ebaebd1fd9a6bf869c070400890407060000000000000000000000040714a2eac497f3010e9dd2fbe8e38eb3f61284cfe6b69ae0e317e6b794ad928c229db190a9ee070400890407060000000000000000000000000000000000000000000000058400
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk22 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk21 (.nil))
      400 600 0x6ff3e985bfcccbdc01d5e4f4cfa3c3f803c0cdb9faa4de07cd9fadbb9207040089000195aaabf0b4a386fd028d9bd4c1d1cfaf0482a9b0deea9a08b79e96c4eb0704008904070407040706bfe49aa5fd0102f191cc8cdfedb6910492f2bcc68e969006b2dda19dbcae0aaec68bdbb90704008907c0f4c7e6cb0103e9baddf188edf5dc0585f191808bd8a007a0f4d7ddcecd0b98c4f4e5910704008904070407040704071b9ab29e8a9301098ed7edb1ff8de8840aa9c799aeb7d0940c8ff5d4fcfeaa0ec0c0998bf2070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a4f3fdf8e0a6ef04afcabd83acbc09969a9791bb13f3b6d0c23088a3a30704008900000001b6b8b7a8a0adf9dc02c8f494b2f7d0fe04f4ae93eed7900aa6c3bcc8dc16acc4a3f2070400890003b8a4fba58c93eb0699e1a4ca8b850becb7f9bbab18ee848bb435f7b2850704008900001eecda84c1f10102a099bca4d9ceccf103f9aaf49da492c4078f83b8a6af8a0dccbc889bb2070400890407040725b78da1cb850104c0b5bfcbd8f5b68506bd80dbbac3bcfa09febbda93a8e31097b89db4a80704008922c9c184fee30105fca5e6f984b4c9a107f0c6fff6e7bc8a0baac0dbf8c49c11bcf6a880e2070400891688b5edfd0107b7e4b99fb0b5b3c309b69cb9abc8e2850cb7dbd2a1ded311f19ae7f6f81bcaacb7ad07040089000000000000000000000000000000000004dc84d5e8eaa8b508a390fab687c20ef5b680e1b41cbfecf4833be6c0e60704008900000000000000000000000004d500
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk23 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 751 0x13baa5ac81f2e9db9128e9c3ef9fa19acf58c8df969ce28301d5f3a787e4e804c6c4f5a2e30704008907d18ef5cb013cb5ca82ccf9908c7ee3eb87c79dcb02938693d3d2f20598a297a893070400890055dbb3ccfaaeb79501a3e0a5b99dacdb02d7cea0b4f8a405e9bb908ad5070400890072b0f5b3bacec3f201ce9af2a6d7d2840389fa889c86f306bad488ed960704008906ee96ba9a9901018daedf8bddfda8bb01f7efe2ad8fdf9803beefaddaaeae06d5dcb18e81070400890407040702f6c7a0c58d01029ae0aafeb986ccaf0396d3f384faa98904f390e7b1a3f407f88ea2d3840704008912c8aab49dfb0102f6f5d692ce87fac203eedeca8baea29905c7c4b6e3e0d808c9a79bb5c60704008904070407040704074dafb7c30106fdd7dca3e3ffe1bd07f4a8bb9c8987cd09a4e397df99ed0b8e8afebfcb070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059e390d78efbf8e101abc19a91b5b79f02e7f1dedb8db8068ce39ddfd10eddd2d6a407040089000186f9a9a89494c5ec01f3a4d1d8cfceba03d0e4c881988507cfa4ed919010c3f0bf93070400890001b991cee1b6c6c5a602c4cffde9f9f9f104c99ecf81dbe708de88e98ce412aa8ea883070400890407040704b5ceddcdfb01038bcabaa8f3b88f9f04b8f6cb9fbff4ce06edb0dbaf84b80b8dca88d98f07040089049fe888ccdd01048cc2adf8d9f7f2da05b492f9a9eae6de07e3b9b9ffe1bb0bff939a9bab07040089040704070407000000000000000000000000000000000000000000000000000004070003bdb3ee9de1e2c3e10580cacb8fbdc1b607dbf1bdefe3b70cc0d096bd9415f6c9f9e20704008922c1f8f096e10104f0a093928cc2c2e906b7e0c3be9394b709a0dce6e7e1fc0ea385eedf99070400890407040700000000000000000000000004070000000000000000000000000000000000000000000000000000000000000000000005ec00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk24 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨61,1,true⟩],73,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 412 0x4febdc0f991deb6f30796a1e7bccda4c20b888f9093b7f411f6bc93d89307040089040706000407049aedced3010bf0eeb4b28ce1a80fd6f4d4fc968816c6ac8cf3a00704008920bac1ea91010eb7d3cf9db4a3f412a5caa585cb891891f5e9cff20704008934caa6fd890110d6a4f1c0e49ed014dca8ef9dc78a1aa1adbacbb60704008948b2cdd8b50112b0afb3c0e2c9bf15fe86bb9cb7d41ba989a38998070400892eab89baaf0113e9dabfc5a0e2e217a487d0bec4fb1becf797a88807040089040720bcd5c8fded0119e4f2b591e2b7b919fef1a6b89acb1db8c0f484db07040089000000000000000000000000000000000000000000000000000029dbb4e0a6ef0109ccfdb898c3dce6ef0c95c2bac58dcbde1087a49ddf939a178bf4ea87ad0704008904070600359586819ed7010ce0cbb5c5f0f7a1a60fececd1baa1bbf6148b9bb5e6fe801ac0f8d1c79707040089040706000010d78795a1f3d1d29e13fa8afbc48991bb18e68199c1f9f31fb6c0f1b8f50704008904070600040700000000000000000000000000000000000000000000039900
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk25 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],61,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk24 (.nil))
      400 468 0x2ce84abd1d4cdd3dc049d9c8cb087bbab07b4feb5a1b5ae0daeecf5d3d019c4bef1f4070400890407040706001395c5adb2870103efe5e6cbf7f991e305fccce6d9acd1f209d6ec9ea5eaa610fc9cbc919707040089040706000000000000000000000004070407050004072bdaec9cc4950107b9f2f6f5b2fa8a8809eae09e9ef08d9f0e92abbe98a2ce15e7ecd9deb8070400890407040728d8f3b48b010deca8eacbbeefd3bf10c89491ba8185c114cae18cfee2961a8b8ce6d28322b69e8bac0704008900000000000000000000000000000009ec91f7bea4b4a20e94ab86b9f7f415eaf6e9c8aa23b0bef3f33e84af900704008900000007d5b990b4fe8faeef0a8f8daeddd5f7980ec6cfd093d4da16b8bd8e8eec24ae928091070400890407050004073ad6ba9cc9bd010cabc2c9a1a4cb85b90fd1e2a7cef7efc314d1c188ddcdd11dd782fcdea6070400890407060041aad8a091d50110b29e9ac1a2e38afe14afc28fc5f782c519e8c9d4aafffc2288d6d2a0f80704008904070600000000000000000000002bf189f6d3010fd5ef93b99c8584a413bcddb2a1e9d6fd18d78d95f0c98620c8dba3bc8a2eebb9f6c70704008904070500000000000000000000000000000000000000000003d100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk26 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],79,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 753 0x4070a8bb4f9d50108beefe992ea88c20b9a9ce5e6d9e2108edaa7fe8a0704008911f39ac3a7010aa8b6d99e95aab30d89b4ec82dfb511a09bc0d8830704008924e6acdaef010bf5a5a2ddfeb5da0ee7c0fad9baf012e29d8ca5a40704008931ddc9f4e3010d9193f4d8d09ed20fdb8d86e7d0b113c39df28bf40704008924f4f68699010e95ceccace9b49310d1dfe8f6b2f613f3dea4ff9d07040089129381a9ed010fc49ec1d1f0b4bc11cc94fc98e48c14d4df8ae5ed0704008907eaec82dbeb0112b78794d6a6caa812c9d0e5bbe2a615859fbdd99607040089001691abb1a682bfc315d0ba839cadb015e6a0a3bfe60704008932e9afe3a6f1011ae4acc4b7aedabe198390b0febcb318b9e387e78007040089001da6bb95fbccd5e01afdd4f0a892fd199ae3edcdd1070400890021a6f49edff6b4f21cce8c9ded84cc1aaca586a7ca0704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000249fb195b3990106eeb8a78fe2eec8a408d9a2cdbba3a7f90bbd87b2e0d8e210c0e6d7b0b407040089040706001edb8397c3d101098ef8d0cabf8bb7cf0baa9793aecbf5a60eaded97a2fc8512f99ad0edb70704008904070600000bf68efb8e9cdcb5f90ea1d1a6b4f3da9611dce087fc93bb16bb9fe1c5ec070400890407060020e9cdf5a2a9010df88efdb6e08afeb910af8e88dcbd958913caa6aea99f9f18aacffdf588070400890407060004070386bcc5beb30117f1c082e0ff85fd1889c9ccadacab1ba2d18cee9b07040089001cd8999488dda7b71c848cedc09cca1ca0ad9adaf0070400891daa9fa6f3c90122dbabd8a2a6d08320b7b8d9f8e7a71fd8afcb979a0704008900000000000000000000000000000407001ea9f4cce1b481b41dd181c88998b11deef0b8c1d3070400893c8cf5f4d3fb0124d98bbd9d84cdb522a4c2e497b28421c082dc83a1070400890000000000000000000000000000000000000000000000000000000000000000000005ee00
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
  have blk27 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],101,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 409 0x109dede291010a9bec8985b6c4a50c9cc389cfbb9a0f98a1d2e5970704008917e5a29083010b82f28ffcb09ba00cf8e9eaea90d10fbdffe6d69e0704008912d8bedcdf010c8adf9db9c895c30dd88898a682b31089bc8eb8ab0704008912e1bfbaa9010eab9cc28ea49dc70eb9d698a6cae110af9aa2a9b10704008900119c99879bfeb1cd10e9dbf3c1b9fc10fad6ca8bbe0704008911f4b9bdcccb0114eb8d95c794e2a913bbf292a2dc9d1382e9d5a2ec070400890016e5d9bbf9bfd99b14fee6d2eaaddb13cea5fd84fa070400890019f4af9494c0d1b116a0fafdc7de9014bfc0b8d88d07040089040700209bdbe68ef498921aa281bbce98c716a1f5affeb5070400891bdf91bff89301239eafbd96bcf9fe1bd5f1ba9fe4b616c7d3c3efbb0704008917aa92a9bef90126f9def8a08df9b81dedb489b1f3d217b8edffc2cf070400892de1f5e0d2c7012af39ee483b7cc881fdef18599bd8718aa88bb95e307040089040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
  have blk28 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk26 (.cons blk27 (.nil)))
      400 465 0xea8baeabae90101959dea85a1ad86a4028d858cd8e7b2c20481fea3dbaadd08b6c3dde9c8070400890002c3c9a9b0deb3e904c7abecedbfe308dab983c5d612a2c18dd70704008900000001bed7b6d1b6e9e3a002ceaccae1989f8e04dae2b3ecc1a408ffc7baf7af0704008923f3baf9e701039c8fc1feb7b4f805d2cfe7b78ed90a96e180e3a70704008905faf298e30103e58fd6edd1def5069282dc8fcef60ae29da8c5b4070400891c81e5e1cd0104b6d78086b4da9c06e9f59aa5d2e20b87fbbcb6bb0704008901f7d5b6fb0105b1b9f588d68dec07dfc99ceea2cf0bf995f889cf0704008910bfced2d70106cdc1cfa5cbe88408dbdd9891f7e40cc4d29febdc0704008909e8c48ffd0108839ac9f6d7b49d0a95e7b1aad7f40db5ecdbbef00704008915c684e6d50109a2cb8ff7dfcecc0bc2cbfaf9bcae0ecce5ab838a0704008900000000000000000000000000000000000000000000000000000000000004070407060015e9a89becd10102e2afa7f8f8b0b38b04a2bfdaf3c988a306f5bbbdb4e2f10c90cc9ec3f707040089040706000003c8add0affbd3d4bb0590aace99ebaef507f496c495abd80ce7fdcfd4e007040089040706000000000000000000000000000000000003ce00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk29 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk25 (.cons blk28 (.nil)))
      400 477 0x4070037859cf7eee5a6c773bfb6b6a39dfa01fac8c280ccb104dd9293aab90cf085ede407040089000004070001d887df989e8fd1039ce2eda0f6d006e292c9fdd90ed78c8cf607040089000000000064bc9ad49fc6eed201bff8e0e3e89cac0392e28e9cfea806e9e69ac396070400890001f2bcbd97ada2e003cf9dc8f984a407cc83a5d3fa10bce6cda607040089000000000000000000000000000004070001fdfdd3898dc9dc03e59bfe9cedf807fa94fa96de11a0f2f19229d6d98307040089000000019e99ba9a81f6b7b6029d9a87c9f8d3d404a0eef5d2858208f7a9e688b613b0b7fbe0070400890002fde4cfb5b289db05b0a596b1b0e10aa2f8d8cf8015c79cddc92ee28ec60704008900000dddd1eecaaf0101f9effbe7bff3e79a03b691bd84b0f6eb0695f0d19890850be5838fd2ab070400890407040704070c9af9a697cd010596d78b89ace08fa506eabbbfb7f193f309e9d490b9ae980f93c2c1bb8d070400891a87d686db0106b9aa8fa0cd9c84930895fb8abb87f0e40ae49ebad5eda80fc187ecea9517f5a6a9a9070400890000000000000000000000000000000000048be4b4d3c0aa840796b5a9bcbfd20cf7deaaa8c018db99bbe333edc489070400890000000000000000000000000000000003da00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk30 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨41,2,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 419 0x4f0d6a9f9012588e183b3a790bd50b5db96c8a0e201c29ca4d3bcf80490f8ce83fc0704008906a3fedbe50134b0c2e5e4b8c4a86df4c0cfa4ccce01eeb9c0a194e204bff0a7a29307040089004aa7d7e2e6d0e091018dfbca89969c9002a9f2c3a691990586a3ed8fb60704008900639595c0bef2e8a201b2e3bacccdaaf002d5c5d3a5b9f305ccd7b2fcd90704008902a2a8d2b887017ac7cacc94e8abfe01d6f2ffa58dd9fc0383b689c4d9c605e4939fcbe50704008904070407040706bcc7a9dab50102c586e3c5f4e2d2bb03acf7e5819a8bad04e8f2e0afe0b707b7adf193ce07040089040704070407040704b4e380e9ed010686eba69fa39ffec906edd8d8d0dea6b90886d7db94e9fe09d0fc88c8db0704008904070fcd9192be97010990b3aab389b1bf8b08f5d2b399bcfac808fed1849ddace0a97afceb5fe07040089000bbbc8d9ebe8d7f1960adb94a3adce98900abbe180acc8b80ac6a7a7d496070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk31 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨47,1,false⟩],49,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x4b010085000af5c686c9ef88968a13d7c2e5ffe1bbe025cdb58dafa7864ef4a3f28b8a01ab98bcc19c07040089001aacde848a85def82fc0b69295dbb65ae0aaa6c49601beb7a08dd4039d91f39407040089000002d1c9ddd8b70110d6898a91e8879e9d1d9df7afcb88eeea34da82bcc6b7cc64d7f5b8ba8b01d3a3bff08e070400890024938cd8d5c4f5b53fb1a2c3e6d29b72a2ded9e4a101daa7cfd5c003ca8be6890704008900000407040704e0b89cebf3014d9f80ceebd5c5b06f8bc1cdb7ceb201aba8f1c1b8b40295caacc9c90704008903d5edfb86c50166b5c884e0e7cba60187939be1a9fce201c2afe2f28bb502abe0e7949107040089040704070000000000000000000000000000000000000000000004070056fbe8fdd2beb0eb7d89e7c38ae2a501c0f1e9d6bee802b8c3e2a7d004a3ffcbf10704008903a3f2bebbe90179f290e4a2ddc2df01a0ecb0c4fd80d101e7aaa0b596fb02e4e080d1fa07040089040700000000000000000407000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk32 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],61,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 457 0x4dd094fffb011596dbccd7c5d191cf22a885eab6ace3803c958fbe8ed1fb6cbbdb82818d01cf9c8db3c60704008904070038d2eaa4e8f2abf157ae80b8e489dd018dc5d6cbe69201f897fdc3fd0704008909eaf2a3f7cb08ab9eaa9ed707cbb4adb29d0346f9f4ffafd39fcf6685d0c490e0d4019daf9e8fcfe101fefd9282ca07040089059699b4faad0fcba5f1d98105998cd0c8ab035e8a8edbcda8b99b7c92d08fa880c401b2c5f7c5bde60293accfbeb0070400890407000194e9e78ed0d8f7cd01b8f9c5ddfeb0aa01eab28eefc18702b5a6b5f7b007040089040704070000000000000000000000000000000000000000000000000000000000000000003c9fdd87cec0afef5cf4e4aacae6a70196c5a985e7a80287fba6d3e303dbf0a8e507040089004ff28aafe7e799f472f3968e8e8d9701b198f8bae2e7029f8ceef5ed03f7b4af930704008913c3a0eff110838fd09dd505abdac5b4c7036ffbf1fca3d38cb60193e097dbb5d1f201d4bfc687e5c502c7daa58dc10704008904070001b18ff1a7f0f7a5a001dc8ee2c7f79bd30296fad1e98cf202f08e8585ae070400890000000000000000000000000407000000000000000000000000000000000000000003c600
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk33 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],49,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x6f7dac8c196f49bc60d9ff5cfa6c6c1a81be6d391b5ced43ca8baefc6da070400890010deaed1def1c6d61ffcf083a9e895438caa82e4a30191c8a78cbf07040089000001a49bd3d89ca5010aa6c4a6df87f4c6d512c989c7d3859fcb23bda3bac6e1ed4ab99eab909e070400890016aaf1f8e8f6b5fe28a2878e8cbe804cf6c6f2e88401a1b5cfc2da070400890000000d94e0c9c7b989a681178a8bc3cdf7ae8729cdd7beb2add54fbeb8aae3fc070400892885fbece1011bcda6f8a6dad0e130b3b0fee3b7b457a19281b39a01a6da87d4e207040089000004070407060004070197d9a8ecb501379b8fa38e97d4b54fb3f99a8682aa7abac2d0a1f301c6b4d8c1980704008903b7b3cad9d301499adaf5bdf6d89160cdbccbedb6fa018af886cdba8c01d6a280f7b207040089040704070407040702fc85aff7db0101aec0c789badedbfe01c5d5caec90d98e01e88ff9f98dd70295d7a2d09c07040089040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk34 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk32 (.cons blk33 (.nil)))
      400 410 0x1e2cfba99b7618fe28af320aff683d10305f5c1ecf4b5f9bacb0ba798c6c1e1aaed17dcddbdf78d9e33bc94c9cea37ca783e6ee0704008900006ce8fab18f010a83e7a4b796bfbc8e128abc80e3bcb1bc22c5d5fdd4fafa48bea1c4c58e019da18e96e80704008900189a9fcffdb99eb52bd1c99ecea9eb53aef8e8aacd01aef7bec7fe02fbc292c30704008900007acad29caf34c4c7e7cb11c1c2cd99030fa8b3edfcb0acc3ee1aedb68dfd93f2ec30b585cdbdc9d65cbf90b8a99501c28ae1b9a3070400890010b0c18fc4c5a2cadc1cdc88fdb7a7869d33e3a482cabbc362f589cbcf950704008901b89986fafd0122acead9daebf2c23c9dc28dc2adad6ccaecae80cb01cfb982ccb00704008900000407040702e18dcdd5810144da8b84bd93f0a662e7d6abead3980198b0ecbdb6f601f6f2e59de70704008914aaf1f2e7015b8cbe9694a1abac789b8497fb88a801acf1d58fe1eb028acfd6c6c30704008904070407040704070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039700
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk35 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk31 (.cons blk34 (.nil)))
      400 409 0x4d0100850000000048010085002791b2f6e5f499bd44cfcd8393908a7bdb9cf1ecac01ecacafc6ab03eff8b1ae08b3f88d0704008900000407040702a8ee80b48701608ea3bd9fdcb6d6018a9d94e9ac97c901d595ebd6f2ad02d9b1fc9ec70704008902c1fef48ad1017fb7f4809ba581c701a894fed7aff1b901f1eda4f7f4a302f4fdae95b20704008904070000000000000000000000000000000000000407006c9984e792c3f5d1019bcddbe280e1d001effcbda9d2ee0384e8bcbcf905a9e1a28c070400890780aa81d7e5010197d4ed9c9ffce5d801c890fb81d38cef029feaafbdab9e03bbf1939fa807040089000000000000000000000000000000000054a1c5d4e6e4e7a60181f990b8e0ea8701d2c5f0c284c402f196cac6920599c7ae8007040089006fddf48e87efc18d01a0d984bcbf8c9701f7e8f5f7c0ee0391c3f695ea05c086f0bb0704008900000000000000000076dea8e19bd0caf701aae2a0dde5ca910287ad8f819ccc03aad9a6f3ac05ec97a9ed0ac4eaf3070400890000000000000000000000000000000000000000039600
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk36 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],61,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 463 0x4e01008504070407060000318ed489fdf7e2ba4bdf8af597849c7adcbf86e2eb01d797d4a0ee07040089040706f2b5e6c7a30cc9f899e38f08d7bbe6c1850351c8f8ddf089de8b6bd1ded4a58699019ae796c2c9ae01eedeabfddf0704008904070001818586b2b89085b901a0ae85baf9f8c501cb9d99f788df028c96d9d1ed07040089040704070dd9abd6b4ab03af96ad86b706fafefca7bd0301c2b7b8faafbfeb8d01dc9f8ba3c4c3dd0282d190e28ca802b5b2b394b3070400890000000000000000000000000000000000000000000000000000000000000000000000349f8fc39bdef2dc50c8d5d0c3bab20182c5919cb2f501e4f29ad8a8039cd3a786070400890045a3bcbb87e4b7c063d19bfed38dc20199d3ced198e401f8fac1eb9903b4c3c48607040089005ec98693bc9a82b07ce5d5fcd4dcac01b3bdafb6958f0294e4e7fd8f03c0bbd2c50704008904070001a5ecba88e083eeca01ce8cfeebe797b2028599aaf1e88c02d8d69bc8a307040089040704070000000000000000000000000000000004070001dae6d6ddc2c5e9e80285dfa8acf18cf302c5a3988688e2039c9db1be91049ffcc6c30704008900000000000000000000000000000000000000000000000003cc00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk37 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨47,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 417 0x27e6d8a3c4ab0108f790dac1c5bfadb1108cedb8e7ded1db1ee193f9f484fe40c5c9abef9f070400890013aecaa9d28ec8b122f4b6d5f1e48f42d8d994e6d9018bf988ddfa070400890000000bb4d1f4f7a3afb0c514818fd0c4ef8ed224899dfdaed1a444f4fe86b6d307040089029cbddbcbaf0117f7a5bb93e0afca29fba0afcebc9b4bd3b1acafd50190c3cd8a9b070400890000040704070600169baffae3a301159abf9cd6b6f9e88720da9ac7fdc9f9be34fedbd2cd8b9a5cf4fdcffaeb0704008904070600040702e3c89de4dd013fbcb6c5dcfbdcb553e0f29a83f58378bae7ebf4a801b9e2b498bd07040089040704070407040703b1b8b987d5010197a6a5f0a99ec7bf01abb185c39998af01c9a0f79cb58201f0e0e8abc107040089040703e09bb0879f0101e492fae9a5f1d0fc01def698a0c4a4dc01e0d6ef8fd3f201fec0b5b0a20704008900029ec8a5e6e9a398ba028bded284c0dccf0285cde8cae0b40287d5be88e20704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk38 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk36 (.cons blk37 (.nil)))
      400 487 0x590eabab590daf8db09e6ebedd890d1fe14c98eb1dac09f2cd0c1f6d7e86be4a1d1a607040089000681cdb7dd98abb4dc0bbea590d6aad6da188d99ba898bee34a5a884bf8807040089000ec1ac8cf1efa1e71bdcae85c2cee43a95dec292837e99bbd99a07040089000000000000000000006bb9f8fae10108d999919b91d2b5940fd6f1e8f984e2861dfa87a68db8e83eed9e809c940188ae88d79a070400890014fec281eac6bdd125eba5f1a39fbb48a4eecb849e0197d7ec9fbf02c98ac1c807040089000007ffaa90eec104e6b8d9b9e50881c79dc3f7030da3f483dc9ce4bca617a4d49bc8a4b8f129fdcaa6f0a4e75099f8f88fe401a8a5d3e78307040089000e99d7a5ffc0e0ebf318f395c7f18dcce92cf1f0e4dfdee355e19aabbad6070400895f8c8dc0d3011de48ab79d9ce0bb349c99a6fcf1be5e92b19ce6c001b3edd0d5c40704008900000407040706000407040701cc8685ce89014efe81c891f5b9a3689d8682e9bacc0195f38fed86ae01e795e481c807040089040704070407040702b6fbb1bba10101bca2dae6d396c1b801d5a1d3ccd0cfe801fab7faeab6d902abcba8bca2070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e400
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk39 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],71,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 424 0x62b6baca8dfb01d8e382eaf2c70293f9a6fba4ed0313bdabb4d9c0a8f5811e85939285b3b19530d68ee7e1eedf55ac84f6e8f50704008900238d9e92969fee9d3691a9ede1c59057dba1e5d8a80199e694d7890704008900000407038bb2d5ae8505b5f98fc1b901e7a8afeb93033aa6c89aa0d392e64cf7c0f78cddea6ed2dac0eea701aad1a4a08f070400890407005c9dd2dc909c9ca872cf8c8a8cd9d90191a188fca9b201bfd797dbb607040089040704070ba6a4849cbd06cf8ed187d10abf818ced9b03018afce9c8f0cbf496019db69695b1b0c601b8eecbad89e401dd92d2fba0070400890407019dba8697d702b3efcac29309c8b9e89bb10301d1c8a7b8f3e0cbcb01cce281b4d5dfa601ceb0b1e6bc9401e9e2fed28407040089018082f1e4870102879cd2a2b0db9efc01f5f7a0f9e8afe901f0a6adf097e101f298c6b6c70704008927deb6fff502a8e192b6e90afca8ee92a30302c392bdd4feeab0b902a9c998c6f2f9ec029682fddbbbd9028fd481d6b1070400890000000000000000000000000000000000000000000000000000000000000000000000000000000003a500
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk40 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk38 (.cons blk39 (.nil)))
      400 480 0x4bcd2e3c3c94aa1f7e48d03a88ef3fbaf0301f8e6f187cec3b4ef049be3c5c6e0cce30a97cecc99fcc81bdea2a6d78352c89ed5a907040089000687e8e5f0a8da9c0d9390f4f1c0b21fe0f690d0ee56beb6e9940281b9eaca07040089000065fdd0c5010383a5e8d3c9a1b0a906acd7dfe5f687840de38ed1ffeaaf21a28b9ac7ff5accbf99fe07040089040701828afde79901118d98bfb2dafa8d1dfecac1c991b33688a1aff3c967a4e5fbf807040089000000002ce290a2e9a30105c2f1f0b9b498aca80ac6bcf3bdf4f39e1691e4c2889b823083efe1e28407040089000da9fef5ace2a3de19bb9acb96bdce35b6ff9193ec73f591d2dc070400890000000009add3a29bc37cf690e4d8af01b6daafc5f6e5030899fe89d3a4adc9d20ee4f78fcc9dbea41ca0ac9693c5d33ba4b2dcd2f6070400891af0d491d50111e4cfc5d4c8fdd32088aab98a85a93da18e9ce7980180c5bda9c107040089000052b8e4eed59f010abdd08f9f99c9c7b612b0b8a8e0e4f9f4219182b09ea28e3fa69fa4dffd07040089278cb0ece703a79e9ddfe3018d8a89f5a10315fdd991e5f6f4cf26c5cdb2beffe545beb1b1c8870184e0a19be20704008900000407040706000000000000000000000000000000000000000000000000000000000003dd00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk41 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨17,2,true⟩],47,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 646 0x1b8caebf4ee89e88602cce2efcf8993b804fbdfa3c8ddec0ab682d79ce216ce92eade070400890001fd9e83d1eafb97fb03bc83c7a183b8b106a0c08d8aeedb0bf9a8a8a3fe198986fa9f0704008907ead9e09d0102d2d7fb9e92c8e0bb04a4e193e9c6cbd907c29ac9ab869f0dc6d7c8dbfd19f282ffb40704008904070004e19dbbeab8ddb2e106ec998fc9fe968b0ac79f83fcf2aa118dadb5b6ee1dfeef999f0704008904a4d9b1dd8f0106d5f0919682e8cef908e6e1e9e5d1c9ab0cd4c1f499aee513c38ddeb0a8070400890407000000000000000004070000000000000000000000000000000000000000000000000000000000029294da9df0bf98af03e0dcb581c59fec06e2d3d6c7a4ba0cf7d9968a851b929feb903af1ad93070400893c8cf5e1c90103a5afadfaf99ec0a405aadcf7eaecf8d409ad8df598a4d510ee95bdd1cb209b88c7ed0704008904070005f5f8d5ebd6eeabbf08c289cbffc4eaee0d918a95caed9815a3e38df4af25a7f7b692070400895d98b6abbd01088ad581ad949ad6c40ad5aa9ee8baab880fabcfb9a1ddf517d49dfeeec926aac0e5e6070400890000000000000000000000000004cea3fb83c29d809c078ea884d5cefff90bc2f7facd93b2149a98bcd69024b6b6f8920704008900068edd9a96c6c6bfcf08e5dcabb390cea90dc886d8c2c1d415fcec87a9a426c48e90a5070400892485bdbddcf10fb99aacded5059388e49fc70308c998dc93c69cf5db0ba7ebeb8ba3f6cd10a2a594a1bdd7198b9f8b99ae0704008900000000000000000000000000000006bfe6a2b8b2bbae9509aca5e3efa7bfdf0eb4f1e4858d8617ad97f9cad228f9a89ee349e990cd0704008900000000000000000000000000000000058300
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk42 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],59,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 435 0x15c5f7c094db0101f0d0c0f7fea3c2a003a5f6af9de4b79b05f8d3cc91d1ed0bad9887f3e607040089040704071bdc82e3a5b70103e1a48a83b49c8edc05b4978fedf1f7be08abbae5c8a7f80dc1c6fab7c5070400890d9ce3c8f7a10104fe93e1deaae5a8f206ca8cf191cca1ae09bb8e9bc381e10ecbdeb3d9b5070400890407040704070407000000000000000000000000000000000000000000000000000000000000000074d5adfde5089291d974c589dab30302b79094ff9b81c0c203f88d9d93e4bcdb06f3f49086d1b80cb9c2f78a8e17e4abe7a1070400890003a686d2fdeed683e9058af084ccf39485089ecacbc0d2ea0eb990e8ab951a85d2cca3070400890004afd4b394d9ad8ac206a4f3d0e2e6cf9509d9a5fe8dc9b10fdb9bc2cd831bc6c1e4f90704008962c8fb89c965eca393cd67bdf798cf0305fbff87dcb9c7c89d07f093efe699e7cf0ba9f79894b6a911bc84f5b9d41ca6f9b1a4070400890198c3f5f0bf01c29ec5a89b01d78bed848903089edfc68dd9f2c1a00ab8dad6a896d6e20de3f3d8e9e6b913e8eceebef81ec8a096a60704008900000000000000000000000000000000000003b000
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk43 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨17,2,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk41 (.cons blk42 (.nil)))
      400 498 0x41c5f6ebdf1c8bd7c0bb09aec7eae903159ce1c8fac8b5afa42cc4dfcfd382fcc360cfdcbbfdf0da01e9ad9bd9a8db04fbc1f9ddb40ee3e28b86070400890042978c89b0f3d2b6018aefb4ceb8b9fa02ada3cda1bfec05d7cedee9800fbdcbc6a22e8ad7f407040089000000759fc2c7d38db9ac01dfff8acfc8e68703d682a2f0b3fd07fbd9c594ad0704008900019cbaf381f8d6b3b0029a88eab2b08bbe049af0b2b69aee08eae1acfa8c0704008911c2aea7c0d70101c1afa29a90ede98702d387bddd94e5aa04e3a1a8fcd7f4098fe3fa9c8007040089040704070a9fc080fde3010382e29bc5e9e6b2d304ac9ff9cbfceaf806d9eaaac6f3ad0aedf3c9e7be070400891abfdce3a3d5010480eba1d2c8d596ff05a4de84e7d6d3a807cda481958dea0bdcfbb1cd9c070400890407040704070407018793f0f18d0109c6b7ad9fb7f2f6c40ae8d9f1c6dce2b40cda89a1c3e4d50f999ad0e496070400891cff80f9bb010bc5a8a08efd94e2930bd0f999a8a5ba950d96cc8f8ac3a50fbccba5d6a512c1a6d0f3070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9c7faa0e7f4e8bb02b1d8a0f4ec81b504c880bef0b5bb09c9b9d7f08414e2cdb5f5070400890000000000000000000000000000000003ef00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk44 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],61,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 515 0x4070002d886fe91adae9cd40492cbc5cdd3eada06dbd8affc99cd0be3b3c0e9c00704008904075490bac3c18531c490eab2b94fb3df8cfa930304bbb4bcbcb8f783c105f283a1ceb8d38f08bcb8bbecc0940d88b28982a1070400890407000787f8d997c48ac4c308e3acae9ae184ab0b8fd2eadc9acd0ed6d0a3a19b07040089040704070188d4b3c0fb2580cf94f73ed395978d030ab6f7e8a78482c4920be891f582a6c4c20defdcd5dfbcbb10cc9dc1bedc14cfe98385070400890000000000000000000000000000000000000000000000000000000000000002edfcf0a6d2e9858204b4b2d9f4d4c5b40792bbbbe792d30cc3b8f6f29616cadbe8a8070400890003e5a6e6948aa4ce9205b9fbb2c883a4e408b4b0b5a6cbfa0dd080d6aea317f1fdd6c007040089000596beea8e97c8b2ee06ea9bbe95adceaa09e9a68bdfb7bd0f92fbc1f5e918c5cecdcb070400890407000989e5a6c1bb879cd80ba3e3e5a5edb6f40ea5dee4bf97a612eec0b093fd07040089040779edba93b10187d8fdb4952d9dd4bc87030bfdb0eca1eb82aeba0e88d5c5cc91d1b310ea89838da9b014f4f3cd96dc1ac0c1b2ee070400890000000000000000000000000407000bfce284c7bc8fefce0ea9cbb48ddca1a511e6d1a49682e016c7e39aeab71de2d686a907040089000000000000000000000000000000000000000000000000048000
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk45 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk44 (.nil))
      400 529 0x65d2f1a9f8d6c4b101c298cefa94b2d20397be92e5878906f484d493cc07040089000187d2ddd6b2c1e0df01f4c5e9e3eef2f103d398c0c4c2cf07d4ab839ca8070400890c99cef0be990101a7d2dba397c6a2c402a5fa9ea592bfc50491f99bc8afdb07f4b7e89f9d070400890407040704070c94f0b8f2fb0103bcd0d891f09e8be704cadda3e88aeef506cbeaea94a0ea0a95aaf5b9b30704008904070407040704071ed08bd4d4c30108a3efe5ba858e809909b0c8a1aebeb6a90b81eb95c89aa40d96c4b1dca707040089040711c8efd8f5010ca0a3fff3c19484c90bfcaef399f3b9d00c88b7aac4b7ea0dd5b981deba1086b2c1b3070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019383cfe2ded5a98b028988aaedc0a6b103fab2a7ebf8f008a6cc98ecf91281a5a6d60704008915c6c7d2c6d50101d0d093a8fd95edfd02ede7dbded2daf00593becb9fe7fe09ebf5d4c4ae070400890407040704070ae9bce8bcef0104a9a69bed9ca196fd05da908fd28dc4e6089a88e784bbd80cd3b1869cb60704008904070407040704072096b4848a97010aa6efcf80a3e3d8da0bd5f8e2c6c5fdaa0ddaadc3cacfe310b2d5c8bcc0070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048e00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk46 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 417 0x5daecffec2d5aad001b2af85dae4cef402f6a3e281d38a06abffbef8d6070400890e8f8dbd9dc3017ccbfb8bcfb382b901e0cfa0ced1ec9303ad8fe2cdd1e60784baa2eca70704008924fbccc4bda11ed5b4fdc3c51bc2a99a86d7030199fe9df6cb8189b1028e80b4bcd2b6b703e6e28bd5f2a507a1f8c492ec0704008904070001f5f3d1839cf385d302fb9cde8e9d92c204e6b8a3e9d7d608b5afead3c707040089040722fdf8e0fb930eff8f97a2bf04ffdab2b695030398b496f3b6f2b2e0049af6ffefb4d2a406878bc0c497f109aba8efeddd0704008904070005868c8bedcd8decae06a2f4f78fd4d1e307f9c6f0f99df40abee096aeb807040089040704073dcde899bb9b0dfc8e958ae721d5cbefa5cd0307cdc597cda5c6e2d808cee2e0fbe6c9a80a8effdbc7b38e0c8d93ffbc9e07040089040729ab80da9d2182afd6d152b5ecfcdb030ba0cc959f9dc883880affcdad97d6c4af0b8ad8859cf3b10cc78196f4c10edf90d39c070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk47 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨17,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk43 (.cons blk45 (.cons blk46 (.nil))))
      400 526 0x5fbacd38599dcacd50cf88a8af7e182f01f9fcb89c0cfd9558cbeebcb9601fda894aeac0696ead2a015afedb50704008935000085006d86acaae99092a701eccac1e7dfddc604bbaf90b9ad970c9488c2cab8249881c69270fcf5960386eaf3070400890000000046010085000fca829df4bc8ec521e680c0f1eac051cfdacacce901dea5aab8860595daa4fc1091e7f037eac50704008900000000000587ff98a0b8ada7b90afde8c5fcceefa11ac39787979cce489eb9ac88dd01d784a7dcb7059fa9c6f11292b5e007040089000bd7d88697e5c6cfca19acf0f5c792c6dc3d9cd994d4f0b001a6debf89fcf203f0ab928be40c8dc58fec0704008914ea8485afe720aaeee0c6cb15d9f1b2c8c1030dcef59d9e8abac5c11dc59eef93d9f8b947ac86f6db878601c2a6a39ab9a504c2b0b9968f07040089002abae0c4d1e9a18e5c8ed3cda8eae801debbc58ab78c04ddeeb3fbd60e8bbfdc9007040089000005bcc8f9d8b301159989fad5c2c5f4d72cbd8281b3b9e6ca60bef9c1fabca101e984dacd96e904fad3d0cfb4070400893c91daefb319e382afdf08cbd68ff50341e7cebba0ceddbb018a8be3cc89d7c102abcbb9d98eb905d3c4db858607040089000000000000000000000000000000000000000000000000000000029ce9f7bf9de9b704e9f796e290f60bd4aea8bf871fe0a6fec85ec2b2c202a78ac607fce30704008900000000048b00
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk48 : (⟨[⟨3,3,true⟩,⟨7,1,false⟩,⟨17,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk19 (.cons blk20 (.cons blk22 (.cons blk23 (.cons blk29 (.cons blk30 (.cons blk35 (.cons blk40 (.cons blk47 (.nil))))))))))
      400 422 0x36000085005cbfdec1d0b9cca701c8d69b92dc8c8b03e4d2d086c8d00aa7f1aeb7fb1ed8fb90915fea83bb02cbc1e20704008900000001d5c0f9a389a0bd8803cf99f5dfced3b608ded6dfff88e217e6cea68de046ecfdf4ae01dd98f6a607040089000000004e0100850009b99df5b0d9fbc413e9b4a4bc9da02b80f1b7a0fe67eee8f28a029aef95b806ca83b6070400890000000000000000000000000028d496c9f4f6b5589ab5a9849001d583b5f3f904c4949af60dbefdcc2a8fc00191d5070400890000000047020085000d928d8fc1cdd1c91cc1a7a894ebd144edb5f1f3be01bbc2c187ed04ae99a9e70dced5a12f8cd00704008900003e0000850407000004070500040705000000000000000407040004070400005e9aeee0ca80a48a01b3fdeac287d2d102f9d5d78ee88f06b3aceef2c30fbae7c3a82a8d8ca3070400890000000000000000000000000000000000000005e3ada6ef8ac70cc482ea82a61ea1eed6f752b68cd801f5acf205fdf614d307040089000000000065c2eb80c4a501dca097efe00493f6e5890ba8d3e621d89c699002e5070400890000000003a300
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk49 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨47,1,false⟩],49,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 414 0x4a8186a79d9ac9d90185b69697ecc5bf01fef2facff9ac0496ef8fffeb0988b295d20704008904070407040736ca80ccc90101d2928abf8280a4c302ae9cf0f1d1fdbd03d28acebd90f005f39687a0c80704008900000000000000000000000004070001b8988eb9c4e69c8e029c86abefeedce803cc9ddc939cd506a6fde0d9e20baeebdd940704008900000000000000000000000000000053b89f9bf9d2a89c0196b6c38cc3eebe029fb0e1cfabd004db83d9b79c0a9ca287b2070400890407050005a29d96ccb1010183eddab5bca7d8b501e799e4d6df9d9b03a0e896edc1a1069ca6c6b4c00704008904070407000000000000000000000002949ed8fb9aa6b003e4aee7b1baab06e99cbfe5dd0d849fc2b61baccabd0704008900000001b09590fd91a9d488029db7a6ece3aeb003f4bdf3bb9cd10786a3f0cdef0dbbe199f9070400890407040706000ccdedeb8499010285cd869fbe8d8ca30393b7cbf984e4ab058dd59bbab1e908fa93d4fbaf07040089040706000000000000000000000004070407050000000000000000000000000000000000039b00
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk50 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,1,true⟩,⟨59,1,false⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 503 0x15f181acbed909b0b7b7d1dd039092bd9b9f03798ff7fad6e6a2a701d4b0fe969dbaa402fef1c6cfdec205dbbe988edd0704008904070001c1b3e7d0a0a3a8d902aaa1d194b7f8dd03e3a1b7acba9706cfaeacb8ed0704008909b1d8e9aecd19b291d5ebc108bbb0c7a3eb0301f29f9ac4d88cc58b02dcb2d1a7e990c50499a4b9c58fc806e6c4e3daf007040089000000000000000000000000007d9cf1ec839581ca01dbc9b9cbb8b2e8038becfdbabdfa05f4a0b8a3a1070400891da6d3f68501028ee882a6ccd6aa03daecdf9bacfb06d888c6d8f50704008915a2d3d8b90102bee2ef9a8cadef0484befd8bbfdc0789d0cf87ea070400891abdb6e0d70102f4ade38cacd89e04be9ebfb0ac9807a2b4d39fa507040089199def99810103c581b3b8b39c8e058bc2de8efac107ece0dfe5d50704008915eae1e8950104abc4eed997cb8205dd8ab0b6aca2089ea8e894ca07040089000000000000000000000000000000000000000004070407060006a0a2d3b7c30101e8d9bcc1f39ccbd502e6ee9cc6e4caf104c5b988ffd3c307fbc2e0b7b907040089040706000002abd583c2ac8987e503aefd94f0d6b2af0598d1fea2fbf608b4f1b2d5e20704008915e286bcd501049b959486a19acd0687b6f0a081d709abebe1c5ae07040089000000000000000000000000000000000000000003f400
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk51 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],53,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk50 (.nil))
      400 554 0x4fb4b4878c93a5e8018f94c89b9ba8920291c08fd8a4ec04bdf3d5b0e8070400897ebaa4b4b9016291fe95d99baabe01ac8abfb5e9ca9602b69ddec0caf404d0d7b0dce207040089040704077cbff4a18d0101c4a3dd8ba7ea8aa2029aa58090a2a2ca03b3ab97aa86c405c1add4e4be07040089019df596c1fb0102849ffc808de4affa02d7b687f5caf79a03edf4cad5d98205f9d8e6e8ac0704008900000000000000000000000000000000000000000001b8fea2aaf5d0f002cdbfcac2c7b204fd90b2d5890ab8f6aba716d4b98b070400890000040704070dc9a3e9d1b1010282d1ea9eb1b3b5d602f3fcf0c2db97c804bdd38bccd58607a1babcf5d7070400890000000000000000000004070407060010ccc5d7a5e129cab684d0853689ae9ba5970301f0a7f4f6f890bbcc02f2ccfce79dbff204d8bbf4ac8fab089cf087cf88070400890003b187e2aab996f5059bed91bcead108ba8bc887e30ee9aec9d907040089000007c68dd7e1e50102b5bbefaae799c3bc03bd89f0d4c9d19f05aeb19588ccbf08d88eecd595070400890890f4a0a723b4d9dea33186ccbda10304ace7ffa9b28ad406a0e7c5bfebf709d2fde0b187070400890000000000000000000000000000000000000001f18cdfa1dd8ba2c002f3e8bcc6c2b9b604dab7edb9c6ac08a0a9e9ff940ef0aec886070400890003ccb2a1e2c5f28f05c680b48a8c8f08feb1a293c50fe18ebfab1cb4be9107040089000000000000000000000000000004a700
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk52 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 585 0x64d2a195cdeee2d401b0bc89888aa4af02be9293f8f7b904dfe5c6caaa0704008916b1f2af890101d9cfa9f4869cd702fdca9bf287ad05aff5c9dbff0704008901e5a9eaf1d8cb01018e92dea4cba6e69001e6a88a97d1c0b70393eb8cccc1da070400890407070017edfda8830102ab9cbfb5c28ed803cdb9e9c1c8cd05ebd5cbae9e070400891193d8a7b50102ec84f2b2fdab88048bc7e0f7abca06a7b5cd80bc070400890b8b99a8d90103beb797f5e099fe04cd8db8d1be9e06cfa0a3b7a60704008910a7fce0d301049ead8d95d7858e05afab9c8ca29b078b80a589c4070400890a9e81b9bb0104f2bdfea1ee9cb6068ac5c9d38bb407dad5d1f798070400890bb793cedbebd30104a0fa8193cff9f4e2058bf486958adae106aa91baceb2c4070400890407070000000000000000000000000000000000000000000000000000000000000000000407040706000abfded297df0101bb82ea83d5e5ac8e02a0b5db848f8ce803d3a884f4ecd506b3b2f5a9e207040089040706000001f0ebfccfc9a6a1de02dab0ee99a2f991049696f5c198c506e1c0d6d9af070400890ae0f9ea990103b1a490b3bbfaa604ef92f0e1849907c0ffe8bf9d0704008910bf89e78d010493ac9a97a5c3ea05bd948894978a07f0b3eefbf20704008909efdb878f010585c18a99d6c5a706b288fcb9f1b608b7c1f8d6f207040089000000000000000000000000000004070795e4a6bb0104bde6dba88898e005f597aff5c3c008c0fdd4de980704008900840000000000000000000000000000000000000000000004c600
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk53 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,1,false⟩],45,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk51 (.cons blk52 (.nil)))
      400 603 0x4200008502c9a481ad93010f9b94fbb29a9bd8df1d87fa99caf3858c3cfde79ecdb6cb0184a6d0e58df202bfc2ddd793070400890029b1f98298cc93f04f89b9aca7ac9701a5f6b9b0f48a02e7fcd18ce106e5afb5a907040089000004070055acc7b0d79b84a00195d3b1e1d183c1028de5d4a6ffff0483b6e08da908b9c6e98a070400890407040708f9e7e8acf70101b6b5e7fa9de58a960286ade0a5dd97890394ccdcfe84ed058fc6ecc487070400890000000000000000000004070000000000000000000000000000000000000000040725b592fbd917f1d4f2cd2cce82c5cf032f84f1a0e4db8e9c59eecaffcbeefb01bcc8c9b7e6be03998c8be5bd0704008905cbc9cfebf3013ee29cc8ecfdc4b771949defc0eef101d897afc1f69203c5d0c290c90704008904070407007bef8180abb0ebac01bf838cabda84a902b5c0fbd8d182049ed9aee6e00704008902e0bbf6a7850aa1a4ddabf90e81d990eeb303019b92ea8fc182f1ee01df9181ceb2afa002d88df388a8ce04adc5c0f58f0704008916a8daeac318cedce2e9af13d48ef08be50301cddba6eb83b4baf4028fbabb959381f00386b4b8a9f5f304da89f7a09b0704008900000000000000000000000000000000000000000000000000000035849886cbaac69065a8bd9de3fd9601d4ccc5ddfbda03cd9db1a98c07040089040706000407060008e1a596a887014ee292ecd9e2a690018e80a1fdd4a892028fa4e790c5a904b9a195a0c7070400890001aae4a69f9cce9002b3f28eeeaff604cc9afbf59909d2a3cdb407040089000000000000000000000000000000000000000004d800
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk54 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨41,2,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 680 0x1eb9ca6f6cf0f99f18c87d30588d0aed7f1030deecbc9cd86f1f3d21abea1c9dfd083ca37c9ff8e94999878c9dfd9a5a002a399fab899070400890ea6bfcee101279cf4a29afc9cc84af897b7e78ddf019d9fee83e4f202d5939ca299070400890be7f5ebef0134abf2eba48bd0db5eaed885f5acad01b4a3d9f0c7a602faa592d0ed0704008906c9fad8a1b90140d8a790bf8e9ab671b6f299b4e68101ccbef3debed70386d5e4e0b4070400890407040703e693e0e2ed010181b0e8d191a9daaa01ba89e783898cbc029efb89a58fc203d0f9d1bddb0704008901ebfdbbf0db0101abc6ba81ddf4969001e2b08d9bae888c02c5c9bfcba6ef03f68bc7ecaf07040089040700000000000000000000000000000000000000000000000000000000000002849a86fdbf0117bfaadeeaa8ce88ee2aadd688dadb9edc50f5e99a98a4da01a9e6b98af1ee02f0b0d99188070400890038d9cfd8898d86c4669c9589929b8a01c3a4cebbbfb20399e3f4b1a006f981fcb807040089000007b3aa8ff1950150befffc9594e7d4018d91c4aaafd0a201feb8ece282f003e68d8b81f3070400890407040709f3d897a9d90101a0fdddd0daa1f5d801e7c39ae5d88e9b02e586bef4dcd304c2c1cdd0c1070400890000000000000000000000000407000184ddce89a58ae9c601ccd8ec889496e702cbd4808d9be404c5c4b1a3b2070400890d898eaec9d305cd8693faff01ef8286d3d50301a69ff190d18ba4f401ef8ce3b68ff99602f0dddd97a9c004d5b8a2a8fd070400890000000000000000000000018d8efed2c2f4a09401d9d096caeaa2a102e0ce87b6e88a04eaa395e5a808dad1b7ba070400890001bb8fe8f8e38ed8d7028d8fc7ea8d8df1039f83f9c8d1ec05a0ba9fda8c099b8cdacd07040089000000000000000000000000000000000000000005a500
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk55 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 458 0x1c8a4a2f1a6ed04e6afdaa5c2d103c3b8c1a0faab0309aaedc8c0d59699f913cb9ec8b3e0f1d72abfb7bbba869b66d0dfa7dea00704008901fed7e5c5bf0119b38dc789f8eae435a5ff88c79cfd73d0a0d7fea20297a081d4b807040089000012b3ce8cf91feef9bbbd26cccf92df03248483cdf6b3b08244eb84fdf98ff90190b8deb29fd702b9af94b09b070400890bc6e1fee716f7e7b5d307d2cd91f103308aab99f0becba256d792b2a1aabc01a5ccd8d0de9802dbbea78bfe0704008907f0d8aea3e10c8bad86ada50483e4ace4b7033bb689c1f7e1abad6898d6e98beda001bbebcbb2d2ce02e6ee82d59e070400890407005ef1b5fcaf9eeecf0192aaa4fbf8d4c701ed8be7d2c588039fdcccc3c30704008914c5c3eec8f516d5b89eece917ddb2b6fee30376ecc1d1a3d6fbf101aaf6d5e299b6c60287ccccdff5e703ab8ca88ce407040089119bc3e4c8f316aedfbce79f18f8ada8f6b503019dcae4f4a1bdfaad01cff98fdbb2e49602ab88e791ea8803cd9bbae8c60704008904070001f9a4bba5b3bdf0fb02b5e59e988ea2cc0388cdcdc5ec8104868a84d6ea070400890000000000000000000000000000000000000000000000000000000000000000000003c700
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk56 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨59,1,true⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x6ccabbc9a0bdd5ca01beb1f4ddb097f502d79ebece99c3058fdec5f8d8070400890be0daf88b0101eae59bd9aae6c5039bd886bdfaab05e699aaab910704008906a8d3c2d7010294afdfceca9ef703bfe5d59fdcd80691969ade930704008914e5ca8dd90102c2eabe9cbea1f603f1ee9f97f0f706a6d4d2f7d4070400890ea1c3ec8f010388e1b6ae9ac68604b4efad8d9ef806e78ffbc4960704008912a4f488fb0103e1d3e49bbda9e004fbcaf785f4c007928cebf7980704008913b39889c90104c992ad8ba6bafc05e5c8d7c7acf107d2c894c3da0704008908d49688810105a3f4e5a2c3abc806c7fc81c9fcd208a8c1f5a9de070400890084000000000000000000000000000000000000000000000000000000000407040706000795e78ec1ed0101c9e392cfbefabae402b795e8a49d9dfa03f896b188bca306f48496f4c00704008904070600000283ebd98f8dfdbbd402f5da95df8a84f704c0a8adef948707a5e3b5a0cd0704008904070600040705d99befc10104eb89a5ffc3c3f606b0f5eaf0ee960996f2e8e8de070400890000000000000000000000000000000000000000000003aa00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk57 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],59,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk56 (.nil))
      400 558 0x21a4a1dc868713b5c3cb81d31ec38ebefc91036983a4a2bec4919201b893e4b5bae5f002cbffcea38ab204faa1d2d6890704008904070001a7d9f0eba9ffb2e00282d081a5c2a78e03a384f0a2eecf05dee09cc48c07040089040702cee588e5951bdcb1e1d58928a3988e8d83030296c1c1e98beb8fff02efc2d49bead5f10490c8edceee9b06af92a4b5da070400890000000000000000000000000000000000000407040704070ea4c4b7ec990102a9aebbde83e2efb30388b2e1a6a7a4dc04b4ac9ed0fdbe06e6a8bbc9f807040089000000000000000000000000000004070407060020d9edfbc7ff0e81f8a2d5db04d5fdb69cc90301d0b09afa8f95c2c802c1ad868cc2c99d0488d5f9d6dbce0790fad3cccc070400890002f7c1beaacfd28404c38d8ba7c1da07aaa5b4acc30ced9ce2e007040089000008fa94bceadb01028cabf888abc2d4980381f7a4869ef9da04d3968394b5ec07c4aa95a9910704008904070600040725bddcf58b5acaf4b49740fcb0f8dd0304ffab8dfcf0e0c406cbd4ccc0c0a409bdadb8e89c07040089000000000000000000000000000000000000000000000001d18b9898a0f5d0f202c2b9ad81f894fc048ab9a3d5e386079489a0de9e0cf3c1aeac0704008900038fa1edf896d18a04e7ddedb394fc07e5d2b2f0810dd5a5c2ae18d1d3e807040089000004070000000491b7bcd4abcb8d05f9b7aad3f3ec0996a0f390e20eeecbfec51a8886f807040089000000000000000000000000000004ab00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk58 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨47,1,true⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 733 0x57a1d5acc19acc8901998195d3a6f89c0293ecbcd5a3f2048efeffaeaa0704008911c487b2870101bcd5af8de3ab8f02cae88cbb9ccc04d4b2d3e1da070400890aafd4ee830101de8ac2c6f089e802e7ea94abc5df04f6f7c1bcc20704008914d580e0ad010283b598e8fec5c503908881a1f4b9058899f8a9f6070400890d82c3f99b0102bbce9adeb2fb9503c5f4e5de878a05bc819cf29307040089038bccbab701038385e4e184efa403fededdafc78405dec68accfc0704008903e8fbd1dd0103d69aeabb85afa104d3f4b0df8d8b0692adaf9599070400890ce0cfdbf501049f93e1e1a3fdec05a2febbad8b8e06d7b78acaea0704008910e5ddedb10104d6d3d4b4c6819805cc92dde6ab8306f9fbf8a5d20704008909caad84e3010585e8f48a8e8bc905f6b2b1b4fcc4078b9eaf9387070400890df3c9d5bf0105c3ffe58ffddcf606a1fdbfc9cde607ade39cedef07040089000000000000000000000000000000000000000000000000000000000000000000000000000004070407060006ffeda4a8910101a294e0cfddd88c8601fa8ab5b2bd9aa7039598fdb380a405c6bdaae3f207040089040706000001d0ea9fb7dcdea8b602acabbff48cc8a803cf96ae8fc9a605eebaf4edb70704008904070600040713a9c694f50103f1beb68fb498a20590bda19381c207b09388ebea0704008912d09e9b870104dcb0c1e8b2d9e605fdf9868d96b007f2dde0bbc7070400890be8c7bccf0105ba90feebd3bfba06e3cac6d1cb9008cbc1aad0c40704008914d6f3b7c3010681bbc39fe4bebb0798bdd1d2a4b508f7f38fdb820704008900000000000000000000000000000000000009b8e2f69399010391faeeb5b1eddcfb03fdb586eee091ac05a09be48e97f007c6e4ae979d070400890407060010de9695b5d1010495fba0ffd3a6d1d30597c8b2f9ad8eb406c8fa95bda3c908d5dba2f8b2070400890407060000000000000000000000000000000000000000000000000005da00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk59 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],79,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 507 0x407358c87b7dd21aabddbf13cbca5dbfb0303c8fae694d9df8604daffddf3dda606e39de8ecee070400893980a1fdff18b6fca3db0892a9b6c90304ab92c0b28e87d805bfc6abcaf4cf07a0b2cbfec10704008909e9a1f0b8e5e30103e687fcadb3b1ae9504dc84f7def982f005fdc1e8ee98870704008906f8f18ea887010581a1d9e7c996fe069cf4b8f6e2ac07f1f8faebb007040089000016cca599fef8ff10aaf884b9a6db24be8de2a0cfc90304ade7d0a1fd8bf6c7059ba4d1d4f4938006bd9fee97bfc107040089040707000edffdbfc13b9ac893e52cb5a0cff70305fabca4b5f7ef9106ffb0bdc7c7b608af8dddfd8307040089000000000000000000000000000000000000000022f5fc8c95c107e1e1d783c513b2b8de8eb70302f19defa4859caf8403d3f89dc0d7dcf604e9bea9c9bdcd06f8898caaac07040089040706001ac2a3f5d39913d1efa3f7fd2d94e4c8b1bf0303eabeea8bb0addbbd04e1c5b0c9e58da10684beca9e938b07fbaef9db99070400890005c19efde19df1be06ecb5b591d88508d6dac0e7bc0bb9d6b8b807040089000010ca8ab1e9cd010581b99cf0f9abbaf605ffabaaf6af87d607b9cafdb5f2ad09b8c0cdebc40704008906df8689b50106dfd8cba4db88b2088999e9cecde40a83fda685d607040089000000000000000000000000000000000000000003f800
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
  have blk60 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x2c9a988bb323abbafedf1ef48cb8b50302a1f2bc9990b7c403a0f6cdf8ff910582fca881bd070400891f81d18aaf2e8aa8d3cb35ced4b8990302e3c18fcdc7b19003d58fffbdb7f005a2d994e9c80704008914eae9f9c0b78d04f5f1c49dd0a10aff86f18596cb0302acb0e18ae2ebd7b602fcd791ecd9e3d503f6abddbef987070400890003aff2fef5cfd68304a3adcebcad9405d2a4b885d807040089000026fae8a39d31bea0a7b136dffca9bb0303f2f3b5f699c3f804ebffa3f8e5a20691de91d5ee0704008924eccca3f92097f5f6fd1dedcae0bf0304a5f0d3fcc099d20591e6bbe3f1ea06b1bafebdf90704008909b296e1bb14b5deff8719f7c38ded0304d19a8cbaa38fc805b8cdcf9baaae06c1a9b4f1fe070400892cb7d8d8f733ead0beb337c48cb19103058aa8d7d99dc3a805e0d2aad9dfd806e186a1da890704008904070b9bc281eb9104e79ca5adf501cd89b78fa7030683cdaae2dcc4bc0689d781e4c0fe06f0f4d88e8e07040089000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
  have blk61 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨59,1,true⟩],71,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x697c1d0b10101c5c295a3b3dcda02c083c1a187cd04b192b6e7c0070400890b8af9d9df0101e6dca897e6ec9f02e3e7e7ceacb704c0c0c097980704008905e5acf1b9010298d9f29cd79f8f0393dab9ecec9404eecadca6a10704008907a5fecfad0102d89ea2b7b78fca03c6a0839afaea058da6ef85d2070400890c80c7acef0103a29a948baca5eb04928099bade8d05bbb18b94db070400890cddd4eef70103e38adccd949ea204d8ab93b1f3e805f8e9b0d3bc070400890494f9e5cb010494b98dac85e8ea04fcf8f99dfaf90697c5c3b2ec07040089128ceaa3d10104beb2df908bbdeb05a2c2d196b5ae06a6f3cce2c50704008908ccf6d7850104f5d9cada8fa2a405c9a4f4ab96f406c5cfdfc1f50704008908cebba8930105eb9286c2dfb8f005f18389ccabde06d4fde8f1ce070400890bc0ceadcec4f7010698a8c4dfdac982f906869682d7d3ce91068ca2a4fcd09707040089000781acd4bab4bbfb06ece6a1d5b49806f3d9fbd0fe070400890000000000000000000000000000000000000000000000000000000000000000000000000000039a00
      (by decide) ⟨35, rfl⟩ (by decide +kernel)
  have blk62 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk59 (.cons blk60 (.cons blk61 (.nil))))
      400 453 0xc8eb88dd5910598bccefff501ddbeefd5a7033eddeec0e3c9d3dc718cafe4c7acb201d888adb8bbea03c5b180f6b80704008911c1eeb2e301018cd099c3a7eff701fdc38894b29903e4ac87f987070400890c8a82d89d0101a7e683fea78fd902a69c8e80c4c60492b6a48890070400890000000000000000000070abfbc6a501509488cdcc8ef3c8018cc6a0cff998a901fdb191acfcd703e489e7eaf10704008924daadd7ff30c2d0abdb36b6e1d5c90301ada5b5c9f697a802afedb98fd2d604a3e5e1c99c0704008939a29baddb28f885c4a720e2facfcd0301cbfe8e99d282e202cac0feda93b604c3c2ceb1a7070400890cbbce809515deadc3891aafdda4c30301eea3b782bed1b402efbba1facafa04d3b184e5ad070400890000000000000000000000000407040706000488d399b8b9078393cce7dd1afebbcd95df030194facffabda1fcbd01e5dbf9e1f2c3e102f499ec96c1ce058cd0b1b3d90704008900028cb7daaae9abe8039dfcbb8f92fd059ededcc5ee09988be4ec0704008900000a97c0c5a1bd0101bfe9e1c5a1d3f7ad0293f1a3a5e2dee203a9bb83c585db05b1adb4dcb007040089040706000000000000000000000000000000000003c200
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk63 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],79,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 417 0x5f79e92cd0101e1c6b6b2808cce02c4b1c1a3faab03f4a19682fb0704008904858eefd1010294cd93b2d5c6a602ed8099cc8cc6048cf98cae8e0704008908f6bbb0fb0102d085938dd884dd03a9efdbb183e604b1fcfdeeea0704008908abe3f7a301038496c4d6f4bc9e03e2b2b088cb8c04e3aceac590070400890ac0c3b8870103abebe5c9a7c3f403ffe7e9fab1d004fc84e0f0a30704008909dce7dac50103cdc6cf92fdd3ba049e80dcf8f7a80588b0dc85ec070400890de591b2890103f9fefcdfb9dc8604bd94ae93e29605a188d2b0ff070400890baec2abef0104d8aead82f0f3a204dd8bb8bbac9805adb4cdc6c8070400890badad8cf30105d1888ad3faa6ad05c0c6b7adf0cd05c68cc3f1db070400890da08de7bd0106e8bea6e8e5d99006af95e2eefedd069cc0a288dd0704008906b3caedc10107babb8df6f68bbf06eef6f28fcacf06b59898b3f00704008909aee087eb0108bceff587d9fe9907a3fcbee1d6d906da9c89f4cc07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
  have blk64 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk62 (.cons blk63 (.nil)))
      400 403 0x407040700000c98ecb497014ad287bca092aa019ccfee8d8ef802d3e5d4eac0070400890393e2da8a8dbb0167f5ede797e7c49d0183d9e6b4998da601ade5ac8ae8aa070400890001e1a9e6d4cecfb5029dc7fea6e68f02f8e9c6ab9d0704008900000000006efadfc78fc4d5c8018ccfc2cdbafcff01b9c7f8f0e2f10704008903b0fee6b5ff0101e8dac7bee8ecc902a6f5a6d292e2038595c1c0e607040089000000000ae093a381010186e9dab8cce28201ecb48ba5efe003aa99b381c20704008905c7a6cba501019edabfddfdf8a4028192d0cac0d403c2f1a9acd507040089089fa9a9ab0101b9b1cf97d88d9e029df389c4f5a803cf9da4c29f070400890000000000000000000000000000000000000000000000000011bec8d5dac0e6d8c321b4d5abb0dd9df6468dfeceb88af701988cff94bcf0070400895382d4e091012a9ea3d8a5b9ddd650d8b4f397e4d801a9a8de9bd5c402efaae8cdaa0704008900000065f7a38f99beb001c2de91b5efd70398d082fdca06f6c191a107040089000000000000000000000000039000
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk65 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk57 (.cons blk58 (.cons blk64 (.nil))))
      400 652 0x7e2ccbea0878c96b910a7838f9bb2c7d423afe486fcc29f55b782c5fcaf01e8d4bdb3ce070400890ac5d5b89901189584b8fd8683ba32daa6da97978b6e80d3fc86ec0289d68eb59a0704008909ecfdfdcb0122a3ec94d989aa8041bedfeab3dca30189b683ebeec902aa91b5f2d10704008909dff88d012ddf9fc4aff1fdac52bbf7f9bba5e2019dc6c8bff6fa02caccddb0880704008903f6bce8f4e30138c4b9fee6a693bb6390c9d0a78cbe01b2db96e1f3c002d5b5eac4c40704008904070407040702d1f5ee96e9010195f6fcd18ea6918301c5ec95f9c6aaac029cc5a3f0fc8e03b6e7e0fce8070400890407040704070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040700279cdbbbd293cadb4af7e886fac7e0019d9f8acdc6af02d591c4c8de06b7f0b1cf070400890000002dfdd0f48093aef257ec98d487f78c01b8aaafc5b088038ff3e4fcb607040089040706000407060007e2ccb4dae90144a5e291e99db58d7b8fe781bddaeb01eb9ca4a9859003edca84ef9f070400890001948a8db2f3efe4028afae3efcd9e03fe81bee6ad08ae988e9b070400890000000000000000000000000044eda0e6f9c384da7c90d7fe8dc89001ed92c0f6d39603f1ceda89da0704008902a4d1d0d6d701558c96b7c0aaeb8401959acdf4cddeac028cffa5d9b7ae0481f398a1a00704008904070407040702b7e2fbaab50101e1d4eb8cef82dbe802a9e489afaaa0c803aca2cfd181e00594bbc7f5960704008904070000000000000000000000000000000000000000000000000001a0b5db99b89bcd02a19ac38880ab04a8c1fab1d00987b095df13d3a0ee070400890000000000000000000000000000058900
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk66 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨41,2,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x40703e5d9fbc4b1011682db88baf2c0eb2e9ad695f9bdee649fead6d5cd01f28e8ba5e507040089000017fbc5bde724949c92eb189188cfc1031f9edacfbfc68d9b3bd7a9a79493a07d9e86f7f7ef028fd988c59e070400890fb1a98df920bdc6ec8516f496ed9f0329d7ffdfe38b838d4b93e9f4e3a7d3018fca96e180c502ada485e4d6070400890bd3f2a4f5ef02beb0ed98db06d790cac4b90333c2dd8c8cde84de5aabade0ceb88f01a2eecef0f0c102b792afc4bf0704008904070052a2d8cdb2d09afc7ef08da2c4e99201cdc98a94a89502e8ba80a3c80704008904071185b6bcedbd07a6f2e39cd102b7d0f6b49b030188d1a5a086ecd0d901b4a6d3bbb9eea70283a7e2bbceec038ff3a7a2e90704008904070001d892f18ead84dacb028cce92e3edb3e302d4b5b4f9bda503c19af881f30704008902a08afa9fb3010283af9998b6a1cff402b6a2f6d49fb5aa0381cabcbbfaa003e8d49f8194070400890407000000000000000000000000000000000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk67 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk49 (.cons blk53 (.cons blk54 (.cons blk55 (.cons blk65 (.cons blk66 (.nil)))))))
      400 555 0x47000085000cdf87d4d7cddabe1bd2c983d3e0f842e1fdd3d8dc01b5ea94ec86049da19da00d99e4c80704008900000004e19fbe8a8eb0ba820aa9e0c1a0e4cf8418f894c6d481b843f5c5cba8ea01ca96baa7cc070400892ce1dffbf6ff01059ef08eb1a1a6fa820bafbae8fc9ceebe1bbb899cf4bbff4ae4fb95c5a7070400890acabdbdd8990bd3dc97f09d0c98abc4fc9f030fcaeee88ccfd7a321e7ec88f294fa51d493bec3fb01deb1b7e694070400890000000000000000002eaad3a68a93d264c2bfc7e1f401f2e1e6e4e8059592c3ba0fb087bc0704008900000000000000000007b4f6c59df092e59a0fc7989be2aebcae21dfef8ed7c8c851c0f1e4d5ec01ddfcfcd8f60594e293f00704008901a487f9bddb010896b8aa85bd82b1db1193e7c191e4e1a4259be4f3a4b5d559f0ffe1a59801f4e4e1b1e10704008900000000000000000000004894f181f6b99a0197b6a7f3a0ae02c8c1e1b4c80699b291ec10f0dcf6329ff0070400890000000180b6ffc78da5e88e01e198c5ade2dae60395fdafc2a5a40687cd90a2f20cdbbf9be6070400890407040700000000000000000000000000000002aaf2e1bfab9dc1048c8bedca9e9407b0ebf4b6ba0e8d89b0c21dcbd8f04099a807040089000004070000000000000001db92cac9e8d3adee02e38985e5e3f1f904eecbbd81af8c08e2b592868210e0a8b1da0704008904070407060000000000000000000000000000000000000000000000000000000000000004a800
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk68 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,4,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 456 0x79ec8cf010295fecce98a8d82e204938ad9b9bbb5bd08dab3e9ee8ba812f1d8c9badb2dcefa91fb070400890003a1ec8eb2d1cb89e305f1a687f6aac2e50b9f91a7fce88e17cbe9c9b1f53397bdfed0070400890181b2a7f2b30104bd9cb197f0a4d38a07ed8cf9a88ec3db0e9481dadaac951b85e0f093db38e081eba40704008902e9e6f9a0d102d69091b2d57285b0bbc70305fed29acfe894f5e009da93e3eca0d5d81182838fc1a9b91ed6ca9192c73acdc38fc10704008900088ff784c2e1919fd40cc3dfd5cfe989ca14a6bd84a08ed323cc9deef3f0409686fc960704008900000000000000000000000000000000000004070004effbeab4f4b4b2a308c68a9ce3e4d4e60fb4b6bed9e0d81db89bd7a7cc3de389e9c20704008950a7d2a90106c2c18fd4fcb5d28e0ac88ee3f4ceb9d912c2eac9beb8ec21b296d5cea23fe5cbe4ba07040089040700000000000000000000000000000005a393a7a0d3e9df9c099fe9df90f6f6dd10d69cb0f587831feda8ecddd542ebd7e8a6019181bebb0704008968dfc2a58501088e8deee4b997e7950d91ffe48dd7e5da1785a0f7b5e78529c4fca381b34fade5e3a8070400890000000000000000000000000000000003c500
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk69 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,4,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 582 0x4682f1e6e30101a2a694ecab878eb802d4c7d7e7c3a1e105e2ebe5c6c88e0df8afe6e1f4070400890001e69ecfbeeed7d08603b7ee8abee4d3a5079afe89b68df30fd2b49d8faf070400891af7bbe18cb70102b39ea0daeff3e08e04a9f284f1acf2f008a296ffe481d411acb8d3bcea0704008939bfa9bea49d62d887f3f0b177a4b78ed6bb0302fbdafef8cfbfdb910599e5d7c8fdaee409b0a78bec90ea11f58fbaf6d20704008904070a87f694a950dfe3b7ad748bda88ef0304ccf1a5f6b8878cbf078c94c0d3f9f5a60bbfb9c3bf8eb2149489d8c4c324abb3dced070400890000000000000000000000000000000000005cc0caf1a10101f188b5f8a8effef203ccc5cab2a487c907c6b1bdd6cfe710b0c8d1decb27c7b4a190070400890002eaad93f7ec81c188058da0ddd0ec98a609e081b2f0b5e614bae3babfe42cb1b587c4070400891581aaeffdc1010482aeb3b4caffd6f80785f2d6d1d7d5a60cd9fa8193a1cc18a2a69cf8e70704008907a9b9dc9d010583e58684f9d6908808938d84f699b2b00ea58088d180d119e1ad98c9ef319bb5edf907040089000001aeacabf7ef02d7fdebccbb01f0a8cda599030598ebeb8889e3eb9d08b59ba3dfdbffd70ee0e7f8c5d2ad1acd97aab8ff32e9b6908a07040089000785ed9380cddacaa00aeee7c6f99cece511cdbb9d8a8b861eefa3bbe0c437d3b6f6be070400890009abf09bd7a8d1b49b0db7f4e78bfb94d514dcb2cbdaf6f821c9c6d0c5c03aefb7bae10704008900000000000000000000000000000000000000000000000004c300
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk70 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨17,2,true⟩],47,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 518 0x4070005e1de84f0fadfa3c20a8dc7fac4a7f0d3129c879197ffdd22e7a2d2c0f34984e1f09c0704008904070407000deef3f2ce88d1fb9f13f8d69291adc0ce1ee0d3bfb888b831eaafe5958f57afffd0f207040089000000000000000000000000000000000000000afec9dae7d6efee13e7e69ea78ac425ecc1b4958f4fb5c480a501aca684a503a08ec2070400890000000784dcc0e18784f7fd0cabacdcc0fcc7dd169fa3c79ce5f52abfc9d4becd599698bbdd01c1bafee507040089040704000291cffbc8f1010c84c6e4c2ab81c7f313c08aff9c8bae9c2298d9b4feb3b73dd2b1b687f175e295e99207040089040700000000000000199b83b290b5b0c928eccce4d4f6eb47cffaaee0a101819092d7eb01f6d894ae0485d28f0704008900000010f293b4aafba0d7b11a86b3c2eaad8ef02a9ac9e0f8bc8b4a8181a9fda10185b68d9af901fef2e9b6070400890407040705000030bcfcbefed483f745dc80dacbddbc6bc2a99885d901ae9ab981d202b1bad2b00704008921f9e6a6f70143f8c2aeb0e6e1d359d3e8dceff3e10180f8c689f1b601c6ece5f3b70704008904070000000000000000040700000000000000000000000000000000000000000407004abbbc8be1ebb8bb62a1cdfd86b1ad018da992d4f6b701d9f8c1e5ce02e18fb58a04eb95db070400890000000000000000000000000000000000000000048300
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk71 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],61,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 534 0x997f58585b3d58bdd0ef1a3dae6ddb7971a8ce1d7a9cded2f86e4b1a1bf59f29bbdca0704008904070407060052b5a0e3f58f010dd18fa5e1b4b587921583a2b0fdc684d42288c4d5ebe9a93bddefd2919607040089040706000011c7addd9399d4a9f219a093df91c5fdc526f8c3bae895c13f8c998696f3070400890182a28d8df3011ee389979bf0e1cd2ca197a2eaa0d744a0d59ecaae6ecbce94aa07040089000001e3e483e0ed0128e787cac7b5dae035eca4b2f0dbf74db8bfed90e677b6dfb1c0070400890407040704070407029c96cefdc50161a287cde8a3fdb36e96dcb8b6d8a30181b0ffabf9db019ae3a4a69507040089040700000000000000000000000000000000000000000000000000000000000000000000000000000407040705000022d49fc3b3e18acc31ec9c8ad388d94cefaff7dfd57cc6a3c59a01dab1cac5070400893492d2d9b10130c8b5f484f7dd9e408b8eb298fea25c95de86849f018e928cb4b707040089040704070407040777ba90a9e90173e1d3f98dd7a4ee018390ccfbcbc49e0199feade0fe9c01b89adfb4c80704008900000000000000000000000000000000000000000000040704070407040702ce8df2b9df017d81ba8ee0b0f8cc018dcdc59d95fa9c01a6a584fbc0bd01c6f6bcfbe20704008900000000000000000000000000000000000004070407000000000000000000000000000000000000000000000000049300
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk72 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨41,2,false⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 527 0x1b8aba3a9d0b7d7ba0382e7b385c1fb8b06c796c7d7f2ec0fead8a5f19a0704008904070002dd8180c6c3939bdc04f5999fd289a4b209b2869a87e3ea13daaab2beb80704008906e7bffac8db0103afac8083beb3f79305f4aa8ac8dfb2d60ad3c2ed98e3e814acf889f5fc07040089040704072da1b888c8b30106dee5f2d0bb939cdf09d8f083e3f3a2e40ef9d1e3f3c191189cca96c39a0704008915bafe82eb890108f88795c0de80f0830be5d7a8a0d1e9ac10fb9d9bd8d38e1a94b39ce9e8070400890407040727d9a7fcb50110cec39c9ca3c889c913eff0db9787ecf218d9a9f2c6f4ca1fa6b7d0c5c429a6ebdbdb070400890000000000000000000000000000000000000000000000000000000000000000000000000002928295d8edd9bd94048bbfaf96d3bdff08cabdd08dfad512cf92dbadb52cfbc2f7920704008904070004b591cad6a0e3f4d307def6c0a7838fc90dfabacca2a6831ad4f7cb82b637f9c8c9b70704008975ffa8abd70105f3ecccb0a8c599b509c8d59c93fab2bf10e3adfce28ed51e9fa5e8929739e3f49792070400890407000acfd7c2fbeecf9fad0fa3c084a2a994b717c7db85858fce26969bcdeb8a42f7ce9bdb0704008923a69fc7ef010ec08faccfedaef0d01391a8868d80bde71bc2cdddd0c5d62ab8ba988d9044e1f9e9b7070400890000000000000000000000000000000000000000000000000000048c00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk73 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],61,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 536 0x7fbcecff4b5c6b2900cf484a0a18acead16d0dbcfadddfa28e69fe1ffbc4df8eac4db070400890407040706006cfdbca0f7b3010be8feebedafe0f5de129da4e2bcdc93ef1dc4c2879ff9dc33e4ece7f1ea0704008904070600000f9cb6f7eb8ba482b615f29e8e92e9b2a821e1c2bdf4f7a636d9faa6dfb7070400890407060001b9b58191830123b0af83b2abf2fd2ed7c9f7a48aaf43928bb4978967c5c4bdf407040089040704070407040701a5a7898c8b0154aab2bcf48ad1935fc3a3d3dbeca37096d1e5ead0018698d8a3d107040089040701dd86b69ed5017f9596d3eee093cd7ca0b5b3d3e4de7d9dd386dab8018dedbd9d880704008900019fdcf5adf4d295a001959de8fd8ececa0191e8afedc5f60192fbab98d80704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407040705005aa1daa6b60110d6c8fc8d81eee4c117fdf8e1f8ea9deb24feafb8fcd3ca3bf6f0c2b1ce698aa7bdff07040089001e86d5efc5bae2932b9ca59ad5c1e242d3dcecfdd46bffc786b301bdaec7f60704008900000407040704070407040731c1bc9d91016cb1f682cad7f3e87ae3cbf5aad8980190978189e4c901acbd82bdf20704008904070000000000000000000000000000000000000000000004070407040704070000000000000000000000000000000000000000000000000000000000000000049500
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk74 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],73,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 434 0xaf0bdb7e29fc39ef30fd2d5bdc189b1981890b9e6c8cc8d278c89b392de0704008904070600040764b0dc9ec50119a4aaf7ccb1d5e621aed0b4a097a22ffe83bba9f54a8085abd107040089000004070407040704077ce5cfa2fd013ca2eef79dbdaebe44a2fbb28d80ae5096a2c1f0d75ff4ae89b007040089040701bd8e8bc5df015af1c7b8b3c2af9958e79282acbcf159c0d2d581b765b1b8a0e707040089007294b09aadd1bf9f6ad4b8a08cdee3689be4f1b8ae6984e9db8c0704008901afda8293f501018c92fce7b682bbb6018187ac8393adbf78ca90ebcb8375e8d6e78e070400890001a4ac9eb0a0af9cde018d97b38189e289018281a4ebe7e579bc88a1b4070400890001bda7b3ec8e80b8f401a0bcc3d7b3db830189edc783e49a7ef992b8eb0704008904070001fe8cc49dd8f0bdd801c7c4deb594a99401a2d782e4b4b10189f3a6e7db070400897699a2dfed01029cdf89c6c7c2b78d01da9fbddeda89bc01abb188b7c2e0018bdcffc4ed0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003af00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
  have blk75 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk73 (.cons blk74 (.nil)))
      400 525 0x1a7fe9ebfea83b19402e0bfb9d9efa2aa05fcdea288b2b60eb6f4c8ce9727a5f19a8f070400890407001c92e389c5e29cc61ff182ace5d7b625b8b1ddd9ff2ce4f9d9a807040089000000000002b2c4dcd9b1be81bc04c9cfdb9082eafa09ccecc1a7f58e14e9fce2a6e8070400890407060036d8c0aedffb0105ef8afe8edd95a4e20986a6c4849abcc40ed4deeafedbb919dadcd2b2a607040089000cdcc5a68d92f8ab13cfbe92d586831fe59f82d99137df8e889707040089000000000005ae80e8aef9d28af108d7c0c1b3e2a0be0f9cf890bedbc91bb9ca92f4cf070400892da98ad58f010b9edbe1bbd6cc9e129b8afaa38fbf1ff7b1829dfc39c8e6e5aa070400890000000004070407060023aac892e68b0108b9a3ee8ab0e8dbd30d83c28cbb98b2b3158de69df4fbdc2581b3a194f70704008904070600000000000000000000000000000000000000000000000000040700068798f7d1d285fa0bc8fc86f9cac518a3cde0b5d034d5f6e4d37f9ab2930704008900000003e2ef88fae8c1e2b606e6c2eaa5c3d0d40cff8b91e0c4821ba1e0e8b3b63b92ffcce007040089040705007a9dcbf5be0105e1b0f1cec8a890a70a8cf8e582df9dfd129af8b4a980af22e591fce59a4980a5dbeb07040089000cbee78dd6bec2ea15f3b1a4a0b5bb27bdfedaccb54bb7b18ebb019ea4bd840704008900000000000000000000000000000000048a00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk76 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨17,2,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk70 (.cons blk71 (.cons blk72 (.cons blk75 (.nil)))))
      400 438 0x29ffffcb8b011ae3d283b0b4fae4bd3a8c9eb787b3fda8018ca79bcdb68eb102fe8e9a949bbe08f1b995a7a41bdf86e1d807040089005cd1a6e28e8ca2ed01c8fca8dbade29503e5aed3eb90a50aa9ebffc78d1edee599b55ffc9cd507040089000047ecbda289016bf58fb2c49ea38201ea8fb9a1d9bb8f04b5b69b99ebaa0c83f09ec0ef23e7e8f2c907040089040705000000000000000407040000029fd6f38ae390d59a04a5cc9ce8d2b2f209819ff9a99c8713c5fbc68fce2f9abdd9cd0180c88fbc07040089019dcba7b50102c8cbc1c2c69b98ac04f3e0c084ef9b870aa5a0c39d8cfd16a9e2e28fad35f5e4efaa070400890006fe87dd87bcc5bf0dac878fb2c9ca1c808ef8b7db3cdfdafedc0192db89ca0704008900000004acf395a5eead918e07ebfebfd0f0b4bc0efe88cbdbbbfa1fb8e5fb9a8e449be1c5e8070400890407050075f9d19ca70106d2b5fcef82cbadfa0bd3939faa8f87cb1580a2d8f799a5288fe6cab08b5498e1df9407040089000eb3f2dab2bc8c9919a19182b8f7ac2dc4dfcadbe256ffc288fa01b6c6aa8807040089000000000000000000000000000000000000000000000000000003b300
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk77 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨17,2,true⟩],59,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 674 0x407040709d0aad6efad0102a5abcec5aeed92d803a5f187fc9b8ec5058acedfc8e7b9089e94d3c6f60704008906d0c5ff9e9b010384faa5e2bbc1c7870481a1b0c2cbf29505e2968f90d68a08f2b1c4879307040089040704070407040712f28bf189e301079f8fb1a5d8d6ccb9089a989cd3bce6c909d19ffc88e3c40bc3a586888707040089000000000000000000000000000000000000000000000000000000000000000004070002caa998b68b88e69403db88f3d4fd9cb605dcd1cb8691a009a387b7959d10a1b5adea0704008907bde2d1aff70103cef5e1e2a49af88504e2eec4a7faffee06eec5e6c7eda00acaeeddb2ce070400890407040704070000000000000000000000000000000004070407000000000000000004070000000000000000000000000000000000000000000281a092f1afbff5ef038cdce0fdbebab60582e5d7bb8fa208e78bdbfeb30feff8a3fd070400890002d590a2b3b291ef9103eace86aaa2dbe605f4cd97d293c709c9f1dbe38410e5c0b0d20704008911ced1ffb2dd34f38cf08ef146c5aaa8bcfb0303de88fbc2fedadcf904f6edbdb290e2c7078ba68ad0dd8c0af79aac93c90704008904070005f4a2e2fadcea82cb07abeacbe0cbcbe309a789cfc3f5a50ca3dd98b9f30704008904070000000000000000000000000000000004070006b0d7e69b989da3bf07f6f4c8abddbeb60a869cccbcbed50da1a4b5b48707040089000000000000000004070000000000000000000000000000000000000002eacfadc2bdbaae8f0489c2d5ccf5939406a4a2fae183a10a979091b78a11ecf7bca82097a8ba0704008900048c87a3fda6f7f38505b3c4fed3c4c4b707e2c9aad2dfd10bfde6a6818c13b592a6ec2285c1ad07040089040700000000000000000000000000000000000000000000059f00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk78 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨47,1,true⟩],61,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 473 0x40704070696bef8fad10101ebddd1f7b5fa8f8d02d383e68285d7ec048aebd1e19ce206cf919eb2c50704008901f7b0e0a2970102b8c9938fddabfdb8039cbbca87c7dafc04d19adc90d0890792e9fd8ee507040089040704070407040706dfcbe4aaff0105e98983e685a6d19006cbfcd1a9fad6e007df8ba8a7f0a609a1ccf7ffe60704008904070bb2ee93c1dd0108e3c196e7d1f7cca508c9e3eba5e0d5c408d2b6a1c7a7f609e5a5d6dc860704008900000000000000000000000000000000000000000000000000000000000000000000000000000407000289bedcc6a0d2b0ab02fdea83d59ca09004ccebffbe83b507ba89dbc2b60d88f39cf40704008907fd8483a9a30102f482c79e859c9acf03eaf4edeaf8afdd05c2848e92ce9208c0e984eceb07040089040704070407040718f9b3f786ab0106f6e1bfa9d3f3d5a107ecbccca1cbe4b1099bc8aacad6cc0b8388e2e59f070400890000000000000000000000000000000000000000000004070407040704077296cba1cd0107bdcddd8bbb9a97a908bcdcc9ddb4ab9909f9e6ebdc89de0bf3e6d897fb070400890000000000000000000000000000000000000407040704070000000000000000000000000000000000000000000000000000000003d600
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk79 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],67,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 444 0x1b7f4e2ecc7839bff029bcfebdbebfedf03cbc5b581aef506a5e2f5bfdb0bacd4cae1070400890001f3f0c8cbd2c09eb202dedfdeaad1a1af049cf4e6a5fee706ecb592a6e80c80dd97a30704008915e2f69deffb31c7eba7acc723a5d7e6a6ed0302d5dc93dcd09cd0e803c2f6fbd6cceaac0588c3c680eeb907e891e7aaf507040089040700049ccb93eeebcae5a6059fe68ca1adbbab06d3b1c684a09c08e3bdb692e007040089040704071288c390fdc31cd4e5b092af21faf6bfdce50306aec689c09eaf8480079ad6968bcca7d008bbc0e58cb8d60a90948af0f6070400890407000000000000000000000000000000000000000000000000000004070004c7e3f4ba87bba8f405d5bce3fdcb91df0797b4f9d1ed8e09bd9fcdb0ca070400890407040724ade9f1d9f531c0ddb7d8e910c09f92c8a30306efd0a9a2ce90c7aa07e4b29aae8092da099289d1b9c5b30af7dbd6d5c4070400890407000000000000000000000000000000000000000000000407000682a48fe886c1b5dd0799bae1efa88b9b08f98ecfafceac0bab9df7cce10efb83efca07040089040700000000000000000000000000000000000000000000000003b900
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk80 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],59,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk79 (.nil))
      400 691 0x5dfa6b9acff0168e99cb5a8a69ac301b7e68ba08ec6b902cbad9da6889304f984a185e6070400890407040703cca4fecaab0101d1d580f688e5abef02adc585d289e29e03d18393bfaca805f1bac9db9f070400890c9681e3abcd010296818be2debbbdca02eeedd2eac59dce048fcecbfdf3ab06add5de85fb07040089040704070407040713d5a2d4c3c5010596d8ea85aef691ca05eed4e1bba8d8ba06f1c1bdcdf0a8089ec2afb0ec07040089040712d39990bcef0107e7a5d9cfded6b4bf07d0b4bc9b8daea207d88cc8e3f19808daddc3dbc8070400890009e794d4dddde8e2e00994daa7f6b493ad08f9ece1d1bfcd0982efd1a2db07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070001acefc0b6cdc5fe85028accabebac838103affa89baf1b305f5b2fda6a90704008905a9a4ecbe9927d8fb91cd9d0d9dd3db99df0301d8c3d3888dd3e39f02b7b4dad9a99af903e09ff7e9aec4068a908cd6b40704008926b18b82ce8f2bb59098f8ab2df792e48db903029f8e8cf493a4e4f202faeefd9ec6a8c904a0f1cb90ce8806c8a7bae6d60704008904070003c699d2d8b3e9de8804b4b8dce8f28ec405cbaadee986b607aff987d78d070400890407040736e39ad7fdb705f9a8c6d6f32af0c9cacfd10305acb1c9fbbeebfdad06879e8dc6e4d1bd078eaf8cb29f9d08c184f3a7db07040089040710ffc0b99b85238bdea7afb90bd99fb7e59303088880e0bdd3e3a39407f0afd1c8f8f8b307f8a7f9c2bbad08ff9ca1b7fd0704008935dcdfe5a12cccb29dc528849bb9d70309f8e6deb4b3e8cdc909a59885fec19dbd0989fa97b898cc09938da4dcee0aaec7d7fe07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b000
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk81 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 419 0x4493abf4c0e1ddc07aeecbc79cb5c601eadcea91cf8903ecc4f1cce40704008908f5c1aab1cb01549da5898791f4d50193d896f5c9f1e2028aa0e381859403fcd5c4e5a3070400890407040709beaf92a6e70101a8bd9489ebcedfd101f2a787a6cd8dfb02f5d6b9c39efa04ddb9b7f89e070400890797b3b49df10101dfb384faa1c3d1d402a6e5d4b2bedbeb03a7fcd18dd2fa058debb1c1dc070400890407040704070407088ccc9ff2c9010494c4aac0cfb38af704db9cd8f6c182a705c4afe4f3d6ef06cfb397e7d10704008904070685cdf5f0fb0106a383b0bca0899cbe0690d1bc8887f1c10696e8a4acb49f06ffe591b18f070400890007f0d29bc6e2cec1c707aeb0e4beb194860798e6b1aab1f707a086b7e28d070400890ac3cdabe8a10109d6a182f288d99c8f08f4a28befbeabb708a9adef87f6f60890fafe8dc707040089000bac868da981b184cc09dfb2e388cce4be08fcd7a386ffe008b19ca4bec50704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk82 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],67,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 423 0x19fbbd2eaf9c4a8da01f5f699fba5eaec038ebad498e49105bad5a8d5be09ebc8d7d8070400890001d3bbaad3dda583bd02b090a6aae0e39c03d58280c1f7f205f7f6a4bdb50ab4bc8ee8070400890002a0d688f5aa84da9602fcf6edb59be19a04a3ed8c8da0d706ccf0dcd89f0ad8f5eab00704008904070003fa92cec4acc5aadb04f4ffc2c3c582ec069d92b3aea7a1089bf3aada8a07040089040704073bd4c2b5d0db40d0f8afd0a7438f93acd08d0305fad49bc5aac28faa06dff2d3a6f1edfa07f6bdea85def309bdcb94b1f0070400890407368aeba3e5f11796f78fabd507dcfd858ec70308fe848fe6d6c0d7e408e3d984d8ccdac108ecc5caa2efc30a82f0e6a0d30704008901caa3fff6c1010ba4bfa6e4aad3f79b0ac5ccf2dbefe5dc0aa6d8e8a386cb0ab189f295950704008900000000000000000000000000000000000000000000000000000000040700059bf4fad0eed8a7ce069efff9ca80e9cb07e0f79ec5cce309eaaf98e2a50cfcc3c6f3070400890407040704070000000000000000000000000000000000000000000000000000000000000000000003a400
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk83 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],59,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk82 (.nil))
      400 737 0x4b78081c7f1015af086a5bdd489e3019fabf5ff8bd680029fa28eb4b98604a4e7b0c5c9070400890407040704070cc2b5a8a2830101f183ade2ea8ee58a02be8788f7edd6e103c9b6e0a2a7e005c1b791b09e07040089040704070407040706f186ec958b0104bec6d2a5a180d3a5058ae8f8b3a1feb505fca1fe8fc9f50792a1bd93e307040089040710f8dbaded810106e2b1b9c8ba8cae8c06cec5e89089eedb06d59b83939d8507c6bc888cd5070400890008c09ce9d0b1f1e6bd07f8de99e8899ecc07e1b9eca39fb907e9a38fb2cb0704008903e08481cb93010ab7fab2b2ccc7aec109ce9deaa1d9eb8d08fdb58cb2969c08e38be8f7a90704008906d590c2ed010c869c949ec18795d70aacee8c9dd2c29e09c481f780cbf708f3ef8ef9fb08d9e1e9b6070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000407000195efec90cff5d6f401e790dcddbf8daa02f6bedf949ef30590d1fb82900704008904070efe8192fbe14ce58aa1850de4b6feb9d70301f8f5c3cae49a808b02c8bc8a81849cfd03d8b3f1d0cb8705d8c3d7aabe070400890407000389e4cfb7f8b6bd9503e9aee09de09bf004ec97e1f0bd8706b2b1eadcf9070400890407040714bcdffe8bb91fbdc1e0f7bd0abf95f5d2bf0304d1aeb39bd593ffd905a090a7f283c9c90695a4e2c1e5ce07b098eca3cb07040089040735b1f8abfecb0ef094def69717d1ceee929d0306fee08efed6c4e5bb06eaa1aafdddacd806f192bdbb98be07e68e91c1ee070400890f8294cce8fb0108e3ed89abfdfbcec6089a82efc0b9f2c00881fcf8d6b6c8088a86ffd6860704008907dbdbf79c9115f7ff8f82f51d8690daf6a7030ae3d8c8aad7a3998009f6c0fdc5d8d3f609a385cba0b4f00987ee819cd8070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005de00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk84 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨47,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 419 0x3b8ab4f9fbc1d2b46ac1d2ec8dc5ce01cbbeafbbb6bd03aafed780eb0704008905ac82b387e5014982c2e4c085e2a4018084b5fdafb5f201e6e9a9b6e0a003b8fce689830704008904070407040706afdccdcc9f0101c1d6aaf38dcbc38901ffc982c0e6b1bb02efc7f88cd3f504b6ebedd2d807040089040704070407040705f9ca8382c70103cdd88cdee88cc8ef048afcdbbad8bbbf04e691a3e2a3dc05ded5a2b4f50704008904070e84f5e0f6b50105b899b9838fb9e1f105a8a0d6fe94faea05adcea5a3b8ac0688cfcfcdbc070400890006eabbabaae9b6f68406b18297d5e5a78e069ea7a1f094e206a4cbedddec0704008906f98290e7ef0108b1c5aee28ca0afca07dccaf6c9e0f694079bd2939cde9e0786bed79792070400890009eaf2cabde983a19108b9bbe39abd81f107e3f187c7ac9407a2baf5a7c107040089000baa8de5d0b5a89ca409cd9dbfa1b4e99f089ffdecbbd0c607ccb5a2c088070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk85 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],79,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 423 0x18e2f7a5f4d71b92b5b89b931caa94c1aeb10301b1f1ffa399b58d8801eadf80aeb9a58402d1cdd5b08da70488d2e1de97070400890407000299b6d0abc4a7cfce02ddddfdf7fbb4f503bb9d90b2d2ec04c8f0aadfe807040089040704071c9afcccf9bf1c9a8fb6c99b09b3afe7c3890303a888caf1ffe5f08803e0adfcbd95a59804b48bdafdeca905a2e6c495a60704008904071580e3e7a19d03a9938fd4b10eaebdc7f8bb0304ffbc8e96d6c8f39304f0e9d1a2edfeef04f5dfb0d3c1b905c9abbce3890704008901b2a88e95ad0106a39aebf3d1a3a5f105eeb8eca583ffa505dda18989e6c405e3848d96f60704008927af84b1d5a71e8bf8e192a319bab2f8f0e10307da8982f1f6e8dacc078c84d081e3a4c106d0b195c0a0f506bcfaa6ccb40704008901ed96ef859f010984a9a2dcf2f3fbb007e1acf3deb4a9930792dee1afabc306d6d2f780a20704008906c6ebeb94b5010ab3fac290dabafb8e08e989e1cc85bcf907c9f8f699e7b806fd97efce850704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000003a400
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
  have blk86 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk83 (.cons blk84 (.cons blk85 (.nil))))
      400 449 0x2f8efcabaf701099dfde6f7ecfee5fc13b09cfbd5dca7b22a84ea9dd480ce65c39b9089cf0294bf9bc9d7070400890f8b828bf720f4a5c1b329e8f79c91031cd4c8b1f18b80ad3c91fccfbf90de0182bcd890a0e302bb8ddebfae0704008905c2c9d8d51699adaa8907b38f8e830328d4e8bae39ccce04dd7c3df8bf1e701a3818e938a9a02e1d2d78d910704008924aabdf4bb08faf1b0c712b4db93ad0336a1fdb8f7e4b2e361eaaaa291d1e501baf3a0fead8e038897cfdaf50704008901f29efde4cd079bc6ee8aa109f09ae69d8b034388d6f9c0ebd58e75cccba7bbab9901d48187e297ff039583f7f4ec070400890407006b8dc6decea7dbf801a596b8d49c9ead028bd08e83ccbe03d5a1c0f6bc07040089040700000000000000000000000000000000000000000000000000000000000fd4d3b9cbf1b9e5db1df5e499fbfb90e03ee4a1fff7c3af01889ace8cefde02c8fa9d9ccf070400890ca0b4bced012ca2e2c3e9c2cfe754ca88d3dcd98201b1bcffa38bf3038184a9e8a4070400890000000000000000004087d6e0cfe2f69d73bec2a1c9c0db01dcd19d9499e003cefca480af07ecb4d6de0704008900000000000000000000000003be00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk87 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨17,2,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk77 (.cons blk78 (.cons blk80 (.cons blk81 (.cons blk86 (.nil))))))
      400 472 0x58bf180c08bc29db60b86a0c6c1a3eae01ad7c7af8f95a448d5f8eac4be01d8a9c0fec805a3ada5b007040089039ac3fc888305b5d7ddd88f06c3a1cec0950305f7a78daedba4ddce0cefa7a3c0bb99b31f8ab3b1c2a9be54d2e5e8f39b01fbfcb585cd070400890012bfd884ccf5aba22890d6ede3cee460f5c88dfa980287f9aecc8a0691dab1ac07040089000000000000000041000085001ceca4a5a9f8e0ba3cc3df84f198ce0183a8d4d8d9a802bd92c0bbcc06dfdb9f96148b86d00704008900004000008501cca18cc19d06e8ea94aaf109b78ed89fdb0312888bfb90e4b6e0c222c1918fc4aed5b948b4ded793d397019d8cb9f192db02fbb3e7c8e0070400890fdba585c3013388e4e7e9cebaff61c898bce6b6a901ccdcdda9c68a03bc92f883a70704008900000000000000000049f0ffd9ba959bc00185999e8db897e201febbd695ed990495fb8f85f70986b6befb070400890000000000000000000000000407006eacd1fdcac6b1c001c1bebf8bc5acbb02dce9b9ed92cd059ab4b984860af6af8ccd0704008900000000000000000077c1b293b98ec5c101d1c6e9bcb3869402f9e4d1fd8eba05d1deeaf8c20beabcc0f019d5d1a80704008900000000000000000000000000000000000003d500
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk88 : (⟨[⟨3,4,true⟩,⟨7,1,false⟩,⟨17,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk67 (.cons blk68 (.cons blk69 (.cons blk76 (.cons blk87 (.nil))))))
      400 539 0x2cd94b2f783c28fe105d2e4d4bad1b28e0dd1ccbb88e3f42591fbe7d6c06ec7ac8af202d993e79e09aa8699070400893c000085002fcbfaefeadacce967a0baa6d8a8a601f9aefea8a7ac05a790a6fe880fe5cba9ca31a7a6b601aac9d107040089000000004f0000850006e697b7f9b9c3a10edfedb69094ce23cfacbf8cb46180f9968002a0e289b20785c1de18aed9070400890000000000029ac9b697a5b28ed604e585a0f7faabcb0bc8c6d4b098f61fc09291aee35de2d3e0a502a4dfd9db07f4dfe30704008900000000007c9bc2a0909da9028dbdef9891e6058ae9f99aec0decbbe2c8299c978a0180d7f603bd9107040089000000003d000085002892fb94c2d1ad80578cf7d5ded5a901d2adddb28b9c04bcf1d2e29d0da9abccd329cbfed9018ff289070400890000000000000011d2faca9ccee126a4e586ff8e5cbbef9cf401fbe9edc005edcff212a49e3f99070400890000000004070068d480dffdc2c9b201e386c2db89e79404a4acddbefd880bd5b0a4df9a22ddb3badc07040089000000000001a380a88ce6d390da02d684eda9c6cdee05e68698c8e5880e808efa90ac2690d4a6b671c0bcb007040089000000000000000000000005c28581ebb19f860bfbdfbec8b6db1cf3a7e99bc64edadc8e9301eaa5eeb505dbbaeb13e2b3070400890000000000000002b6a799b0d5e905a19abbb3a60cd9ede6ac22cbef8866fcca02c1b608d10704008900000000049800
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk89 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],59,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 508 0x28ee8869fd30102edbbb5c2ba86e5e80580e897da9c92f00983a2cb97eaca119f8ad6a9d4070400890407040713bcdcc2ea8f0105daf6b09eacc6d794089b9bef8ac8da8c0cd593ec8a90ba14c2d79ef4e8070400890bb7cfb5e2890107c992ebfaeaf8e9dc09feeffad5c797bc0eafa3f2ca92f41694bdc39ab207040089000000000000000000000000000000000005fde4a9c3cabbd60abedfa0beb1ee12f4dcb3addc2490d4e9da4be89aee0704008900000003e8ae9dfac3d5c8fe0697a2b3e3d8c9e40aebb788b0c78c13c5a496a8ce25aac8f7800704008904070407060018bcf3ecf78b0105d58caeabdfd098e808de9ca8cfe6dfee0e93e6cbc5acf418e8eddfd19c070400890407060004070e8cee8ecd010d8ffa9693bdabc012f08ed0e186981d8e879290fe070400890494fabfd101108c95a8ccabb0e2159ec8ffbbea821ec5eda688aa0704008900000000000000000000040715daaadf970111b0e384f0c9f6a816f7e4abb1cb8820fea090b0a007040089000000000000000000000000000000000000000000000005d7c5ec87a7f993ee08e1ffe19fa9c7900e99f5f1e89cb218f3cb99fcea2cf2d1bf8007040089040705003494e0f39f0107fea4b49cf1e1d9dc0bbea09d8bac9f9411dbb09497d5921cd9dcce899032a9ccbbd8070400890407050000000000000000000000000003f900
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk90 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,1,false⟩],45,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk89 (.nil))
      400 436 0x77b3fb8990dd91b401e48f9af0fbd4a203ded6bccdc8d6088ebde2f8c013cc84a48435aeb1de0704008904070001bdb0cd94fb97f48e02d5b5af95c8b9bc058ca1979fd2fa0ad8d6b4fd8e0704008904070407040705ffb8bd95970103d48ece85de8f96ac05a19f8a90f0ace4088ea0c0fcdd820d929dfeaba00704008908a5b594c5c10104ecd885ddeac8d9b406b386d48cfce5940999fb98cc988c0e98cef99aba070400890407000000000000000000000000000000000000000000000000000000000002f3aecfd4fdf9ca05c5bcb4eceed40bd0dd98eef0199de49bee3cf89dba0704008900000001efcc9889f4b9b8c603aff990aedaf9c406b99afee4d9d20dc3cbc2d9c60704008906a689f993b30102a88ea9c7ef8ffd8804879aefb9d0f09007a88596b983aa0dfca0e881f407040089040704070894d4f98cef0104d09d94f6bcc8a7b406d3df9483c7a4ac0aa1c48cb0d59a10d0a0c7f488070400890eceb1b2f3a90106919ffce7b7b48bfc088c9aadf7aae1dc0bd2a3849be79411faa0b7ed920704008900000000000000000000000000000000000000000407050000000000000000000000000003b100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk91 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨41,2,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 539 0x18d5c5d9ecacdcdbf233e1d5b491c2c8e670a6aa8da896f0028f9bae91d4f405e2cffaf6ee07040089004cd0d8c881fe998401a0e696958288e002dcececeaabbe06cac0eca2ca07040089040700019188a7eaa582b9be0285c3a1f9a7d98c03f3d0dfb68aea0898b3f6b2be0704008906b0b9e8cbeb0101b3a4b7f0c1ddebb002baaeadb09f8bf804b6deb1adc18208badcb88abc070400890407040701d9e5e0aa870102e6cadbcc919ba3fc0483dbd1b2c3f3b4069ba989eea7f20a88cfc29ab007040089039ae8c8bfd10103dbbb86de84b6d28404f3b4ed96bda1e40786acafdba5dc0aefc987a2aa070400890407040703b18fbce2df010786c5d4fbb08f89f808b7d6f6b1bfc5b60abddead9bfab40da4b5d6ba98070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000071e9c4a999b1fb9c01d9baaad2c3ce9a03c8a6bc8dd9ae07ddf8abcfc812d6e6a0ec0704008904070001eadc8bd5b9d2a180039bc886b792d4c805e5fcbe89a3b20b89bffca8cc179eb6bfc8070400890407040702bcceeae7b10103f5cfd6a2d7cd849e05d1b7cfbee9eda608d8c9b8a399f80e8ad3ac98ca070400890b8ab5b1d6b70105998eadbd92d788d606edd69efdc6eaf609eea2eedbb3be0f9ad1c3b58007040089000000000000000000000000000004070407000000000000000000000000000000000000000000000000049800
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk92 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],59,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 541 0xa99cc88d29d0102bcf0fbc08cec9b9a04abd0cca39fa59207e9d9b4e3cc980ef9d8d5c5ee0704008904070407040707c595c6f3870106c8abf082e9f7d7e608d4f3fae08d8e860cbaeaaf8d8bce139bbfe5f8b007040089040700000000000000000000000000000000000000000005988a9fc5a2e4cc098cb584baabb410b39cf499e61faabb868841dfb2b40704008900000003a7c0b18e89f3e5e405ae97a7889d819e09b395c9e0eaf610f98bedc49420aff88ac207040089040704070600149da3dc91a50104f4dccfdffd9b949a07c9ccc3bc8e9ab40ca2ff9df6bace15c2cfa899a60704008904070600040704070600040711fa9cd7d9010f88f581ac94b1da13f1afc2b7d0fa1ccce18dc8e20704008919a7c0b5d30112a7add494cfef801799e69c8af6f41ecef4b4f2d407040089000000000000000000000f8f9eeb918d010c96b7e1a3d7a989ea0fb7868493eff79614ae9fdba0e9b61da4a7edd5fe070400890407060000000000000000000000000000000000000000000004f6f786ac88b7fbf407cd8089e4abedb20ca8c0f7c69cf015cca4dab1b826f7c0afc2070400890407050004070fba8a9db1010999ffec84e4fbda9e0c92bcbfb1eee6be11bbd2d8a599c61af7df91b4d82bd29be1ea070400890000040705000009dca2abd29be8eabe0ce9f5f2aac1dede12b9b587d5cbe61cb9d9c4f1b82e8cbce98a07040089040705000000000000000000000000000000049a00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk93 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],79,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x407159598919f010ae2cef0c386bda00e9b9a9ddcb88014b8b19de6d80704008904dcc3dcd5010d8aebeaa5e5f0aa10cac9a5909bd615f0f5e9ddf6070400891ca3e6e5ad010f8ed5cbefaaf58812e49fe6fdf79217e6fbf9d29e0704008908a0f7a0890110d4ada4fcc387de13f6ed9aa4c1e818e1ff81ccb20704008910dfcbc7eb0111fcadca83b69fe6158daafa94bafa199fc0c5c9bc0704008904070f84d783e7a10117b094e7f5dbbba817c7dcc4ba95ca1ad88591c0da070400890000000000000000000000000000000000000000000000000000019ccdeeb28b0108da84cb92c095df900b83ecbbdfd7d4c40ec7879bb0b4a414f7b9eafc9c07040089040706000899dd8adbb3010bc7f2dfd48eb5b7aa0eaf8c8ebea3a8a0129addf6bd97941883cde0faf4070400890407060004070f9a98d4a70114ade2d48eb99fa418ad97c1f6fbba1ea1e487af90070400891cb2fde08fa50115fb88f3ccafe49c19e589a3f785c81eecf994a0a60704008900000000000000000407000000000000000000000000000000000000039000
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
  have blk94 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],67,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 423 0xa82ecb9d501048ae5aaccbff5bc0794d6c095f5a40cf4cccfd0f607040089129280a7c90104e7b1eedfccf9c807e58b8fe5b6fa0dd4a8c5e2f2070400890bf3a987c70105ceebf4f7d8eef408d4c9f282ceb20e8496c0ebf0070400890faeffd7910106eac8fbe8d39ba409e9e7c0babb9c0f93e0b286ea0704008916acfcb2e50108b0c2fef2f48fbe0b87a4f7f9a3de0ff3bca898e6070400890aa8b2e7d7010a96fea9b6ba8abc0cf3a7d9a0a18011838699b3e007040089189aeec89f010be191b8c88a8df60ecebafabe9df412c2be85d7d80704008904d8fdced3010cfaf7f5eaccf0980fc0c2f2d2889613a299fbe9d40704008917ffc9b3e9010dfdd2a0babcdbb010b5ccd0b1f0ac13d287f6f2d20704008906a3a3cdfd010fa9fa95b399e79a11aeb283ecfcaa14b1e3ed84ce07040089108cebf8d6db011297ef83d7929cd612aa999cf4869c14e1d1e88dcc07040089040703bc8ee4c1c1011ab6ffafacfc83d418d8e0ca91dcbc1890afbbdeba07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a400
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have blk95 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk92 (.cons blk93 (.cons blk94 (.nil))))
      400 532 0x4070045e59a9f80e7dbc60192b98b8081d9ca02bddba786c4dc05ffa7b0b6b010a9d896f207040089000004070001d8e3ecc7edd0a003c6f0ff8a98ac07daeed0b8e212cfafb3de070400890000078be4f385db017fb6f5eb9bb5a0d001f3b994da99d0d603feebadc5d59a08d4a1a89dcc070400890407060008abc3f899fb0101bda2d2cbd08db4ac02d59c9aa6feb1ae058bf18dfa9fa00ad7f1c593ac0704008900039ab0f7eaeb82e205e3ec86f4f1c80b85b7c0e4fe1795f2afe20704008900000001f1ebb6e3b6a7aaf003a88681aeaacfb805fcbda8a8a1c20bb4bfd2dffc070400890000000004070407060001a0c1e2f1f30103c1b6a8f1cfaaabe005b58ba4ebaee39608e2fd9cf3d0cc0fb187b4b7b407040089040706000407040706000000000000000000000000000000000000000000000000000000000004070002c2848580f2869804e79cddd083ee0a8afb9ed89215f0dde7b434ec84a80704008900000001cfdef0ab838ec5dc02f6c2bdf3b6a4fe05cbbffbfef3900bddb09994dc07040089048bd5bcfbbd010280dfb1e0dcdee1fa03c297bcf8c0b5f206abccc9e7d5b80c8ec287a3ce070400890407040704075eb8f2a5e70105a8f0838ba4eba1c60782bcdde7a7afe60a8c9888ad83ae0fc8e2e6a9d007040089040704070000000000000000000000000000000000000000000000000000000004070500000000000000000000000000049100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk96 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨41,1,false⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 421 0xeaea7ecb3bcf5e2d41f9499d9e995c2da4b9ff0e580b3f601ccf7c0e4e38c04e284bdf0b20704008907b3d3e7b3012f82afeebe87ffdc6680e7ebadd8f201f6adb79497ae059ef6a3ead40704008909b6abdbbf0142b7fac892e8c3be018bb4afacaff0a202aeb99ae4cde405dab886dd98070400890407007de2f7c3da92bde401e2dfb784f084b603b197dfcc96f8078cfdafb4e40704008901eda88df0c501019bb8d1e6a2eefad20290c7a0fb9be98a03ebafab99d0e007aadea0ee860704008904070407040706e6f4dddebf01039c9fa4beaaabeabe049fff879ee4dede068eafc5b0cbe609b6c69df1b8070400890407040702ecb38fdd9101068ec7afc2a9d5898a07a892b1d5a9bbec098baebb9e9d8e0bc2ae9af4ea0704008904070af988eab6e70107d6d1cbcdd7cefd8208d989ddc9a2d7920a9b8ccd80a8d60c9bd0efa0d007040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018be6f8fefac3a402afa6f7a6faca05dcc185c8a60fcaf59cdc2eb2ada207040089000003a200
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk97 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk90 (.cons blk91 (.cons blk95 (.cons blk96 (.nil)))))
      400 432 0x3b0000850026baa1d1dafcfd9053b6e7acf7a2ce01c9bea9f3e19a04a4ddbeb0a80ce1b7848627ebbebe0704008900000000000000000016afe0968fe2f191bc2ef997b8f583f9f865ecefcdf59c8601f5fda3a482f2059df3918dd00fca8fa3fe0704008900000001d9e3fdb1e2f5cc03c8fdedf790c807dfb5f795f612dab091a232f8eda00197d2ee07040089000004070002b2afbb90838ad5f0049999ade7bfa2b807c8bc91d7b6c20eba9b81a6fc1eaab4bdb8070400890407040700000000000000000000000000000004c7e2c8e38ceade089cb78e81fdec0fdacec4e78a20faff83de47c188d801acd9bc070400890000000383c7a3c2b89f9fd805a7c6cfe89cbde009c98ddf9bb8da12a4c0bbd18426af9ca0e0070400890407040700000000000000000407000000000000000000000407040032fd8ad7b10104ffd4a6c9d39e80fc088cb4ab87c4b7860e99a1f3ea929e19cc9988daac30f38090ca070400890407000000000000000abb8cd8e9dfe59210f9d6ffdbf9901ddcafababd835cacac3a266aefb9c01d6e6d80704008900000084000000000000000000000000000000000000000003ad00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk98 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨17,2,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 563 0x194a4d1a5ca98b7fa029ba5c1c28880e404d2b9ddb4cbc00a89d48387de18aad295ea0704008904070002b1eba89ea2829ac60498a1eef0d7d9de07c6e4dbdd96ec0eb6ffbada8a1ea3d4f2de07040089040704070ac6d79fb8b301058da0eda2a7d5ae9007abc1f998f2c9e80ba8f284f6caee12abc8fcd1f407040089119bb8aaaa850106e29a87bde599e7f808f78484cca1a0d80cebf4c5f1fef013e797fcdfc60704008904070407040704070000000000000000000000000000000000000000000000000000000000000407040712e695a2a70107ecc1c6929cabd1fc0aadc5abddfde7dc0ef2b2ea85dd9416fbfe98df92259bc2df90070400890ff9fae4b1010aeaeafba4aaa391b00dddc9bad487f9e4128fa2f4fee1c41a87cad4ebbc2898848dca07040089040700000000000000000000000000000000000000000000000000000000000000000001e9adbdcce4bbbcce03a4d99aa989ecfc06a3dc8c89d9ba0d96bf9385ce1ccaead0a84584b6cc070400890407000497b3c1e5d5b9cdc206e3beb3c1f292e00bf189bcc2b8a815b69bf2c1d228f6eecdac55f183a8070400890407040710d482b191010afd8ee4f896e0a39e0ebe9693dba4cfbe14ead6c1dfaac62090bbb2bfd834879de6ea0704008902a9aa9fd7010f93f0ddd49387b4ca139abb9cdbb7eaf619ac948bbff59624b9e0bec7de389bb0c7e00704008900000000000000000000000000000407040700000000000000000000000000000000000000000000000004b000
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk99 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 657 0x1bee85e1e4d89786f63abaeccfa58f88ba7ee9fd80d0c3ac02b2a6caf0cec006c297b0d8e2070400890056bae198a7d9bef001b5b686d8e48bbc0389cc85ec809207b6c8c889ce0704008904070001a3da8792e1b6d29202a790a9dda8b79804b3e9d9a2feee099f8e86ef920704008908ebf9dcb9ef0101caa9d0b0d1c9f6cc02e2e1c586b0adb404ffc98af487e609c5eefc8088070400890407040704070a81abf1ec9d010498d4a4be83dafbf005c495bed4befad007fabec5fdeaa80ca2d79a98ae07040089040704070407040704b7a3a293950109ffabeeedadb3e3dc0ba995afb4c1838c0da5e389f093f80ff3e297e3b60704008901c3e1e9f3010c8acfd9938eccf6d40c96e6bfd2e1ae9e0de5dca8b0b7ee1099c0fac9a213b0bac8b407040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180c8ba87d3dda9e801f5cf98f9cde7de0483b2e2c2a9c208de9383a5c4158cb7cdf807040089040700028996b1e996d5a9dc03d0fbb685c987c406c69fb4ae8cd60cc1b6a389d81aa0aedec40704008904070407040705c79897b2cb0105eefba491c0cae68a07defb8c87a1e1aa0b919a82fad0921195f3d9b0dc0704008904070407040704071ae6efe0a5010ddaf784e3cee8e3be0fc3f1a8c3c3e18e129eb2ef80cfc215e8c6b5eb941b8eada1a60704008900000000000000000000000000000000000000000000000000000000000004070407040704071cfdc695df010bd49f91db8d9daf8e0ebeb88c88e9f59c12ae96f79bd4e0189da29bffc022ec9ffa980704008900000000040704070000000000000000000000000000000000000000000000000000000000000000000000000000058e00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk100 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨47,1,false⟩],49,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 521 0x59fa3a4bb80dedd8509ba97f9cfaae69b1287fff3e7e6dd25f3b4a196ce529d8bb4b30704008901bcf6a2c7c9010798f39db0fd82bf870cceddaae0b2f18416df87e88f91e22bb9b785fabd5b95f1b4a8070400890407000d86d9b589d3ce8a8f1490bfef93c1db8720cecaa8e0b6c83997e881a983678ca489c5070400890011a7b08cf3abab8af418f294a3e884e69726b1cbffdb85e73e99a282e2ed6d87bdb493070400890000000000000000000000000000000000000005f4e8fbe4ac8196b40ad4b49cbaa7d6e614aed0d4f785882addd39d9db45cdaae86fa0704008904070500679693ddc5010983d0c9b09d979bbd0feaa7caa6fce7e31cc588a0fffa9936c2fecac0e872b4b7e3d1070400890013c9d08b989a8eb622a9b6c19ad4a73df0c5b6bae9769be493f701f887f7f0070400890000000cbdf3e793f4de85ce149d81a791d7888f23bbd198e591cc3ff890c9c4da7a93ad84e50704008904070407060001b2b98190e9910112c4c9cdc59ffca0861ccaf4ccb3a3b6a72ea8aeaae3a4a4519af7e8e7f20704008904070600029480eed9b90129eba085c3cbd1b83c95f7b7b4cffb5ce5d783dbf30196aceccda107040089000000000000000000000000040704070500002f8bd699d0bdc99743dd81dcf9c08668b98aafdda001a99da5efa702a8ddb9ca070400890000000000000000000000000000000000000000048600
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk101 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],59,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 621 0x2defcb2e5ad02f4ffe0c7e1038081b7b8fb0308a5d09bcdebdbc9ef0ec5bddfe094c5ac1a9bf4dda692fa328ba5d8b9c5698d9ad0d0070400890008efd6d99694d188ab0fc7a9c6b8b29aae1c85ff989dc6d035cabfb482f40704008954edacd9970112cde082bae8f3fe20d09c8ba9e1fc3ae8fae091c670afd7b3e50704008900000407040706002eecad90daab0110beb38280ca8986c819b6cbcbc9aff59d2999a1aea5efce489ea1f9c0cc070400890407060001f783e6c1a301259bbfae989be7ca35c2efa1acf2dd52c59989e5c90185dea5b1eb0704008901b7e993a7950131ac82b0b7b8809b418ec58f8b918d5dd2e0c3dc970190b5ccb0ee07040089000000000000000000000000000000000000019180c5dbe1010bbbf6febfb28381c312cab5b9c1b8dfc820cab090d6d8f63adeb6a8f0fc709bc7a5f7070400890407040706000389d5c6fadbd90d8584c0b89d02efcbbdf9eb9f031183b9daca968fb0bd1aa18aac89c2bfe12ac5e6d19185ce4acce6e7d7d907040089001ed7c684ffc3e7e82fa8f8acdbe6fd4cd5e3b3b1ee0186b7dbf0ec07040089000002d592c5f7c106e398b582a504f1c382e9f70326b7ad99ecf7b9f237a38395adf6c4559ef0eafb9a018a8eb1fb83070400890407000000000000000000000000000000000000000000118af192b888c2e7f81aacc5cfa9def09e2ad8affef49ec44aedafa9f5ec0186f9baa3ee070400890020cffdd0b1b7e0d232a888d6fac0ab51c2c593afe0018ef89787ce0281d8d4e4070400890000002ba1b8c2f5cdf0d13e9bfafff186fb5ff9e2d9a1fa019bbbca859e0290ccb4cf0704008900000000000000000000000004ea00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk102 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,1,true⟩,⟨47,1,false⟩],49,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 447 0x1c6f79dd2c502aa888fc78963adafed8303039aa0cbe9a6ecb888068fe2c8a187acdc0cecd0f686b5921bf082808dee43a98c89ef070400890003e0f6fad4c9d6e7c80796e596a3beb6fe0f87fa88fce9e220d6d6f7a2a4070400890407060019d9eaa5a38f0105caa7e8a9d7a68c960a87e2e993a0fea8139c9ca8b489bc28aab79c90f207040089000c8ce4cee195eda115e896df8eddb729d6a7d0bad457b9a78bb3070400890000000790d9d7e483a88cfa0cc0ad84f0a1eecb16c5928cb2faa52b87f4dcbb8b07040089019ba3a8edc3010efa909de0e3f1b81a9ca3bcf8ccf32fa2e0b496d55aa7d2f6de0704008900000407040706002e8becb1fba7010da08aeec781e38b8f14b7d388c8c0b687218e81dda2ebc83a8784e4b683070400890407060000118898deee8aefcddf18c5a7f2edb6bbe425ecb7ae85a4913da99ac0f09a0704008901aa94b6e9bf011df4aca89bf5f9d42b81f7e9a6dbf642ab8ac2e3e06bbdd9fadd07040089000001c7a69de2d90127d491a3dcc3e8aa34aab3eac2d6e64ba1d4ceb4d97488ddbcdd07040089040704070000000000000000000000000000000000000000000000000000000000000000000003bc00
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk103 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk100 (.cons blk101 (.cons blk102 (.nil))))
      400 558 0x2f7b488b7b8ddcd8105cd98fb8ca7cdc20be0f7c3acdbb919c0f8bbaadc3dcd92839507040089040700068690e287a19a97ff0acdb0d7e2d2e2bc138f8dedc7bcea24c389a3ba954cd1febde0070400892fb1fb8ea701088bacd78bffaffe840d8dc3c499f5a1f916fdb5c4dec4e629b6ebaae5f04f92e5f297070400890407000ec6a9b7fca5f286ac14f6b2fbd2b3cf8f20a2c5ac969b8f34a4c2fed4c55bd6eaf8ab070400890000000000000000000000000000000000000000000020a6ebfdbd0105b7a099a5eb80e5c009e5b4d1d4b7f2fa12dac9e8b6a9e427a0d7dfa8c0559581cede07040089000d8dedf5e3d99af617d0efd0dd99c82d92ee8ced9c5ede90ffd201cdc3c5ae07040089000000000000000000000000000000098cf88fb4b98bc6b60ffad0ef97c9e6ce1ce2beeea6f2fc36fb9abddbba73aab3afce0704008964f1a69ce3010c9682b9c4f1c49ed213dcb1aaffe8c7d022caa8f5bd86983eabec82d4e2778d89cbdc07040089040700000000000000000000001597cdb8f2f9dbad2592cc96cee8d342fbd586c2a97ff7dbe698028cba94c104c6b4ae0704008900004d030085000fc3eaa191bcef91ef1994e4f082b281e52c8fb4b190bbcb4fc59fabbff10197fadea1b00704008904070407060004070000000000000000000004070000000000000000002dcfdbcfa4a0bd8a46ade9e9a6f8fc71ffdc88cc8101c7f1bdbeae02e8adf7e807040089000000000000000000000000000000000000000004ab00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk104 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨41,2,false⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 582 0x1ea0c4e49f870101e6a9b9caea8ea3e303e3a6dbbab2cc890898c2d1a1b39113e4a3ac8cfe070400890002c6dfa1a082e09b9804f09d93cac69b8c0a9dedb7e3e3821699dc8899be0704008933e7b7b4eccb0103b4829ddbc2ce8491069287d0cebae4fb0bdddcf3e690de18cf94e4a5ff0704008901949c8fd7f9d925a5ba92c4fd49d19bb2efdf03049aefc2fc9fd3abb907b0efb185d8e7ff0da7b6e39e8c9d19b6a7d8aa940704008906a0f2f28538eae1cfc9028fd482a9e30305a2d485e896ccbae908c58ed3f9e785c60efcd8e98fb8911affb9af8bc733c9ba828407040089000000000000000000000000000004070003dad6c7ce9a91bdd706d7e0c7b4d396b90ce2efefcbdfe71ae6c789d1a00704008905899aebad0104b78addd483f5fefe07e2abaededec6890e80ce96fbf68f1ae0d89ccc9c38929dec9b070400890000000000000000000482a2f4a0d0a6cd83079f91eeb79bcaf90deba09bc981881d84dce3e8f13effb3cbbe0704008901a1def9ecb90105c1c2fcccfdaefa9c09d58abcd5f0eeaa11b69dd9c68ca821a4def9b3db45ecc9aae10704008901a8c2f2f08b0194c3e88dff0395cda2e5e50307afcbe5ccebb7fc850bf8edebf4b2f7e614f8deb4b8e7a425e0f0c1d9de4890fb9fed070400890009fffdc1b7f0dcdbba0fb5f989f6c8879c18fea5b28defeb2be7fbb6c5ee4efe90ff9007040089000da1a4e6c4f3e4cdda138985bbdee4aeec1db4bff9b797d22fd3b8d08bcb53c6f4e9a80704008900000000000000000000000000000000000000000000000004c300
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk105 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],59,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 666 0x3a0bff9e0db0292ced5dcdf049c89b98ea5030798cfd6faa1c28fba0cce9efff5f891d816de97b7dfb88a2bb7e0adaed15b92aef48f070400890007d8d9fbf686a4fda00dbecd8c91cfb4c118a8dfdc98c6ff2ebadefebaa90704008901a8d4aeb69901109190d29f93bd961ca586b1c2f2e133808bc1ebf761b7c9ca940704008900000407040706000183a88083de85010ea5f0f5eecea0b9951685feaafca8bea923dcaad5e9ea863ed19efdf8d107040089040706000012b4bfa3bccebdf5851abd8ee3f5b093fa28eacb9d9695e34294b2ccb7a8070400890407060001f8d49eb3bb012ae4c7d2b7bca4f038bae6bad18eec5199ccf18bcf7d9cd7dccf070400890407000000000000000000000000000000000000000000003fb4afd70109f8fbe1c0cdfabbb3108ec3d5898ba2dc1ca0bec4c183f732f7eef7f3b161a7eed7d20704008904070407060001b4b1dcfac0d7039db6d9908fa302a6d581c198f1030ee1e1ee91c7ac898e16e2aafbcaf18df824f1fb8ad5d7cf40d7cda5ffb207040089001acdc1edafb9b8b52983f0ada5da8942bdafc7e2a674c8c5aef1070400890000040706e3c1b4a3c9078ea8b08e8d07a3dbee83af032c97e29ca1d28ef73aa7a3f5e591a053eddabefda20181a997f2840704008904070000000000000000000000000000000000000000000ee8bad0e7befefcfa16ecd4a08bc6f6d42582d7f397caae40f4f787ab867583bdb38407040089001ca5b3d0e0bfc1eb2bd0e8a696adbb46d8e896fbd47bfab4f5af01dfbc9eb90704008900000025c28c80eda6abe835fab0f4a4b1ab539ae797c9830186e980a69101ecb2ed970704008900339ba9b6b4bde2a743caa9bbf68a996198f595bb830195f1fedbd201f2ee94c6070400890000000000000000000000000000059700
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk106 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨47,1,true⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 504 0x697abcff9999ddbf50aebc79ddbc384db13c5c1a8f9dde125ab80ce9e800704008901b1b187e18f010daedca4bca18dd217b7cfb3d6afbd2a9fe28a9dbb07040089088de6bdab010fdddcd1e6d4c6b919bedf81a6aafb2cd8fcc1b3b10704008919fae7fa850112b0a081e0b789911cabc8c0b281cc2df5c9dcfeac070400895fc89891830116ade9caaeb08be12093f181fae4e031cbb1afdf9e070400893fdaccf0bf011bb5c9dcd097a9fc249798dac7bfdc3484cbe6f5940704008904070407040766dfefe1968b012de092f3d3d39fb535dcf8ebd0cef540a2cffae2e30704008904070192a29ea4ba81013bc1abe2adaba7db3bfda98bb8e48543f8b7cdc3d5070400890047bce293ecf7a9cc45eba0b2d4f8b946b1d284d9cb07040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004070407060053b9ddd2ecc9010bbecba49cf7dad9bc11dbf2c7a4f4e0d21cdac898e2d8d532ab898dd0880704008904070600000ee5e7b5d2e9c7e8ec15a3d6f2c69c90f920e8afd2caaeb53595d5a69aba07040089040706000184aa8da4b70122b1a897bab9a8c52daff5d7d980ae41a0fb9de1e064d1d6dc8e070400890407040704070407000000000000000000000000000000000000000000000000000000000000000003f500
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk107 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 435 0x2190a488949d0105d6f1c1a4f4f0d0e709fac5a3c9bef4e411f9e1ed9a908222a5e193bf9d0704008902d388cf90d501dbaea7868903a2d6a4fd83030bf4b8b4c0b584d414f0fefbcfd0d525d2f58fc5cb47f6a4c3ed07040089000004070407060015bffeb0eeb168d0b7a5eed5019298d3e0aee7030ac6e9b3d785c3b9c910a399a687e3c1b41aafa7af8afdc42e9eacbdc2c507040089001382a6fd82aabfae1daa8debfdb6d82fc2cdc2b2ef53a9b280d20704008900006b9dfdc3c6f5010dcbca9184f2cb8fb913c5eef7b6c08ff81e92a6b9dbe1a630ebb699bbc1070400890407060002af8ad2feaf22acc69dcb01eab1c6c399031fcaf383e68dd4b729d6fae1b0fbc53bf8e081feba5cb8d6b1a30704008904070031fbd18cb4ad9c8d3e8bfcb29be3d14ed8d6d6b9fb67ebe3ee890704008937d6dd88e1013bfac5e7c6ddeefa47dce1eedbe5bc59918dc0a2be70fb889eda07040089040705f7dc9cf7d706b6b6d8929306d5e3f5dfb1034ba4dc89b2b6f5a955a3f782db8db96492dab999f477e6c3c397070400890000000000000000000000000000000000000000000000000000000000000000000003b000
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk108 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk105 (.cons blk106 (.cons blk107 (.nil))))
      400 528 0x71e383fdd70101d1e387f98fc9cce203b8979b959ecad307bafc8fc5f8c41282abe1f69231898cfd820704008904077e84f386eb01058bc7eed9a186c90ad79affaedaa4179693c1f08f37fbc4eedf0704008900000ac6cce5ade90102ff80eca3fda7e9be05dbdbb48f9f94d00bffb39bc3d49c1a8384e78eb20704008900079caadcf6d08bc10de5f28d9ded821cf9bd88f0f93ee780939c07040089000001e389b3e6caa90182add3b9838d01c5d1b9cffaef0304b8f0feec95d8d69b0881cbd9eea3c0a10fa7abafbfc9c0208fb391ea890704008955d5acf79f0109d1bc88a6e58c8f11afdc87e0fcc12198a6a9c8bf45d2bbb7d807040089000000000000000000000000000000000002e3e099a6c9dcbf9705a7d2c3b8c0b6b10b9291f29eb7b21895ffe2929f3ab0a689fa070400890003a0fcc1a9ebe8deba069ccdb2a5f498a40d87c895cdb9801caab8e2f89e07040089040706004ce1f4b3fae10104eba9faebedb99d9908dcc4b7cda1a0e710d58ab0f584a122fbfccdbae207040089000abeec87d9f5f38a12f4f3bec7fc94249180f7c2e04be8f7bbe60704008900000000000000000000000019a2e29eeb0104daf385c889c09c9208bef5a1bbd09d98109cbfc5d5a0ee22859ec2b99249ecfefab407040089000baefeacdc80a6d914bf89d2b68ba727939fe687e15293b484a201b29d8aef070400890000000000000000000000000000048d00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk109 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨41,1,false⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 432 0x4b94a4fac5f140aec991cd953afbdb9d90e703018da8f381d2b0f98602b2cbdb92e0a4db05e4b9a29591c60fe0c4e7f893070400892895a6a0fbe90101c7d7d9879acacbb603a381baefd387bd078d85ab8eb6a81193b5f983b10704008900029ba4b689b7bad997049d99d2a59094b108efd18b8cedb2139fdfd2d49f070400892d809eb0c3c50102fa83deefbfa8ede805a9c29eb5969ade0a9680ba8dda9115ac89aca58c070400895b86cc93fab70198a4f6fa82a367cfb6aab6910303d39aaff4e5a1dcad06b39afacb83fbfa0bc4f1c093f1bc1685c1f4eadb0704008904070005ea88a3a19ab4c9bb08fec7aed591ccb30ec898f2bfb4e119c4dcdfc6e7070400890407688dbaf8aa952ccef4d892890eefd1c886830309d789a29994e9b7ec0ce388a2c8e5b08312afc6ee8fc2d21caabf81dda4070400890407000fa893b4d3f8ad8bee1383f5a9e9c7a2ee188f8d8b97c2981fe9d9ecb9af0704008900000000000000000000000000000000000000000000000000000000000000000000000000000003a49bea89cbd29a078fd49ec4c4cc1199dee1f2e02eec9da8c2018bb99ed407040089000003ad00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk110 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨17,2,true⟩],47,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 418 0x63d69ad4d68684a401b3d8dbaad6cfaa02d7a5d4d9969205d0adba8f800c9ae6f9d81dbea8f10704008904070001e4d7c393abcbf78502f2c3a3f1fc8ce60589d894ecd4a40993a2c684de11bdd398ed24d7b2db0704008904070003b7d59086b2b1da9304f8a9f1d8a5f9e207cf93f08ce5d40cabffe69eb315d2b49ff60704008915cabac58ebf0104e892cfc29e84eab606ad87b5bbd8bb8d0991abdfcbe3ec0e8ba99fe0e2070400891bafea86fb0105ffaaa98099b9e1e407ccbad9fddbe8eb0a839fa3cdbddd0eb5c8a7d9e7169e9688de07040089000000000407040728d687b5e70109d49ecf80cdfeed850bc6eee5d88795a60eade89181a7f612998e8dfa801881bbc397070400890000000000000000040700000000000000000000000000000000000004070005a3bbd6e8a6f9d3d706fbab8fcbcf8e800a81f68de5c8820fb8f8baa4a4198392c7d92bf0bcc60704008943dfa8dac30107da8b80a79d9f86cc09e1d8dbd1b380810cf18a97a2eaea12c3daef90fc1cc9c9e982070400890000000000000000000000000000000000000000000000000000039f00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk111 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],61,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 576 0x407040708a5959e9c9301029787bf84de83e4c00391abedadd282c204eaf888a1afe407eaeb85a499070400890ac0dbba84c50102f28389bcf3e6b1e603e8a3dcffeff3a205be9f9fd1e5f508bafda5ffd107040089040704070407040709a5f3b1a59d0106f284d49ca5fbcabe07e78fbca4cadcae0995a3e493bcd70afbc6a8edb007040089040719b09fedcbbf010ab28691efd1a5b7990a93cbafe0b094f10a9de998f9a9b70bcbd8c9c8e707040089000d86cdaae7f4e8bf9f0c98edd096abdee30bf58ea5a6b8ae0c818fb4db8c0704008900000000000000000000000000000000000000000000000000000000000000000000000000000000000004070002baa987ede1a1dd8b03c487a3e081e8c505b992f7f3d7c808e9c79892f00fbccbdd91070400890a8d94b28fe90103b8b492d0e4eee99f04c593fe98e5b79106c3e8fbfbb1bb0a88fceefdba07040089040704070407040708d1fb80bac1010899e5c8b0afbfc0bd09a592e1ec83faed0af4b6f59fdf820d86bfa6c9e707040089040704cfcb9dcf010c91a69f8dd6af90850beddd87f5f4d1950bf9d6ded4c9930dc4dddcc0830ff2e2a8bb070400890000000000000000000000000000000000000000000000000000040704070407040715e9f2d6d3a70108edd682bab4a1bbbd0a8494b4cfe0ca8d0be480bde5f0980e8bfbe5b883070400890407000000000000000000000000000000000000000000000407040704070407000000000000000000000000000000000000000000000000000000000000000004bd00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk112 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],61,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 468 0x40704070407018285e2a6cb0102c0e6aed5b893c08903a7a9b1daa7e4f204e0e9c68699c407aaf4c0ec9a070400890407040704070407069b8fb297930105fcdbdfc2d6cfeef606e29d94fdaf938607f99cb08fd9af09c0eec0dfa407040089040703da91dbabe901098192aaa3b29b958808e6de8ff3d795cd08efcdddd1a8b70a86ad80dc8707040089000ba8b48cbce98ec39f0ac9a0e5acd6ffc00aaaa1ffaecb970ab4d6d684c9070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000407000290c585909bc788de0387fbdf8da0b89104dcbda595fdc507d3b4a8e4af0db5a8f1c50704008904070407040704070407018ada88bfc90107d6f4d3919aabffae08d9b1b8e58686de0a9bbb9ea4badc0c9c88d48a880704008904071ad8c08dcf010baeb5f2beb69f899e0b8d8ec6e9f8b5e10b98a6edd7cfff0cd6b7abe8ef0ef19ef7c20704008900000000000000000000000000000000000000000000040704070407040716d787d7ef010c83bdf6ea88bbe5d70c8fcdc4aeb6f2d10dddc98cefbfa1108ff7f2f79113a58189b7070400890000000000000000000000000000000000000000000000000000000000000000000003d100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk113 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 422 0x5c08088b70134b3d0e0e5f19197648eca85abdbf401d289cddd85d303c7e0e39a8a070400890045f7c98ba5de90d17e8a85c8d2b9ef01f0eef1e6bdf903f9b6a9c69a0704008908a2deff8db70156b7b8f8d8eaffba0197c6f5b0c7cd8b02919cd982e7e50489fdc0ffcb0704008904070407040703a6f592afdd0101e5a0f79591d5c2f502aec39ace84ebc303b38be6fecee8059efe9483fd07040089040704070407040702fdb7a5fcb50104a2c2ebf492f3debf04eb88f195d89faf05d6fdc1faf88206e5d4adb4c107040089040707acb7a3f8ff0106b89094b2e1bca1ec06a5a0b39995faac06abcbff98aea20797a9f3e0d20704008900088b9393a8e7d6e9ca07c792e9eff89cdf07b0ffeab0e5e407b8b8a2d3b2070400890fc7cb91bf8d0109f6e8d19df691dbec09929ff2b3bfd5aa08c5afc6b9babf08acaac6e58407040089000bd29df785d487f8ad0a8099db8ccbd39c099af1f5fb82b108cdb8f5d7e5070400890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk114 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨17,2,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk110 (.cons blk111 (.cons blk112 (.cons blk113 (.nil)))))
      400 499 0x6c898ccc39da4acd10e9ee58bfea9eb8122b29ae5b3c0e15dd4ffb7c8910296e89690c106e6b8de810704008903f69cb3fb8e0107d2caebdc8af5fbd010cb83ffb28ad6d32887a985e39c936d8be29596aa02c4dec7f7c40704008904070500000bf3aab19fb0ecb0b218fcbfe184ffd6e33696e3a2e5faf40182ec91c7fb8202e4abf9ae920704008912ba83b5a90124f7e4aaa7c5c5874dc0cc9e839eba01a892d2f9c5f103968b9cedf907040089000000000000000004070036f5e0aeb887d8db68f5fcefd2a1e001dc94f7aba8af03ddd2a5cede0981c6dfcf07040089000004070071a387b9faa8ecb901c6cf80e5cfbba602e689839dfbb005ac89cceed70b9bb7e8ca0704008900000000000000000000000000000000000000003f000085040704000014b1a7a78590d5a2d926f8f8f8b7d3b5fa51dc9b93e68ba901b1a5abdcecce03ac96c7e582098e8cb5eb0704008933b9a38d950117a3ed9788e4a1d6822cbced9ed9b0a1da5da9d4b882f1e801cabc80f9c59003e8fdcd94c907040089003fabf4d2b88fb5827981deebe9a6f901fdf7888882d704a6f38fa99b0ab2bcd5a00704008900000407000182d29b91a691b9c501e58991e2dbb5ab039cfcd2c298910694fbc084900cf7c499990704008900000000000000000000000000000000000000000000000003f000
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk115 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨17,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk103 (.cons blk104 (.cons blk108 (.cons blk109 (.cons blk114 (.nil))))))
      400 452 0x3afe3a2c6f5c8b89507a8ddefeca68df511d6a6ab8ce5d2309193fdc699018fa497e0eb03bfa995850c8bbee4070400893a000085003dd6b9bdb485f9950185e6f8aeb8c0f502c39396ceacd206f088d3af9914bbde9beb3ff2d88501dd85e407040089000000004c0000850008e6f3ceaad7f095138ce7a5cdb5f52e90b8a0edd27dd096be9902f5fac8eb098fbd851fc6e407040089000000000002ec9da3d0cefdf696069698bbf8d4c9c50ef4b1b7b4a7fd28cda7a79ee078ef86eee602f9abeff50a99b3b407040089000000000001a08e99f2bf819502dbadffe2d8f506c6f3f5e4d211ecd6f7993590f3eb01a5f08504bde407040089000000003b000085003286afa1b183a5bc6ccac894adced702869eabedc58705ca96dc99f610cdf69ea833ed83e701b3b0be0704008900000073cbefc8e58ae58601fae3c2a8e1e7d004ddd3aed3fad40cf1b7bafd8e26adf8b8b877e0cca00704008900000000000000058ed1a2c1a8aae20addd4c082e19617a492b8ba80389daa8fc40199919e9e03c7ebe8070400890000000000000000000000000015ffdbc5f2a8952fdcd5e5ddf573a181f5d202b9f2b69907a6b0eb16e5854ee4070400890000000003c100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk116 : (⟨[⟨3,7,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],53,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 479 0x39caa85af0110a78cd2c4989bc5ae1db2d48be3bfbe9c3894ae83b2cf9a75ebe2d6eeae01ffd48ebec8070400890027ace991c3b9a1c346f8bbded992b90187c3e0f7e3c8029cb1ecfdb104e8fdc0fe07040089000004b69ef3cfdd0137ede4bbb0f7c8f561f8cdfbb4bea801b0c99afd918602d1aab7ae86070400890407040706b0bcb7d8e1016fdbca9ecaa3cfd901a0d5d889bbaeee01f7e3e1a2d29f0391bbc7ddac0704008901d09ec5e5870101949090b8ac8dcc9501c3bbc6c2b7c7fe02998f96a8f2b003b1c48ff4fe07040089000000000000000000000000000000000407005c8e9292fefbddec018e86b1ca81bee201e6948984f0c50393c881e8f8070400890abcddda88eb0ba085f5dcf70bd1da83c6fd0373afbac8d181e18a01a5f6cbcd91a3c701fff1beceedef039eccf8f2e007040089199cc9b0f38d128fa5b78ce10ec8d3ba99cb030198fcbcc08093cde901c9ee939193ffb702a2a8be84c4fc03bfdbde90990704008900000000000000000000000000000061f88799a2f7f9aa019784dba5b7b5ec01f4dbf1f28f9b03ad8c8aaa9e0685ca87e007040089000181ef8bd6e1aefcca01bae3aeffd3f8dc02a08598d5eaa203d2d9b6c6fb06b2a989d8070400890000000000000000000000000000000003dc00
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk117 : (⟨[⟨3,7,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk116 (.nil))
      400 710 0x4700008509f4d8bbbbd775fdc592930888ddb197b10309cfc7839e9ca2fb9912b0e98fde84abe826c988d3b0aad153d6f6c8b4de01ca8bf2f0840704008909f58cdea9011b9c9394b2a6b2893480a4cd95cb9a6d8fa4f7faf101ecddf582840704008972f5978ed7850110e0a4c8d2f1ded1e31e99e0c9a3edc09939d9a99ba482e8798988ebcdd1070400890024a9a5a9f5c6d3a741bde993d7c3e97d8d848ed6f70286c18ef6f00704008900000015b3eab2d4bbc98c8f25c48b9bbad6f5cc43d4f1fbb5c0da0181a296edd8e507040089039ed9d5a8c1012cf28182efc2dedc4edb98cb95fa9d018df3dd80a7c3028f8cecf3950704008900000407040705abfdd1c3950159e4a8a2a1eee7b0018190a2f3b7f2dd01c791b199acc102c2d3a0dcee0704008902b6ed83e0f3017786888ab3e9c29f019d8bfaea8cfbad01e1f7a88382e202dcb6bad1db0704008904070407000000000000000000000000000000000000000000000000000000000000000000000000000000000000450000850011dff6cc879daaceaa1fffef85c1a8a1c03d90f8b8b0aea60180a3c695e3aa0296a68985fc0704008904070500003ae1df9c99b9d8c36784e7eba7aee001b9e181c1baa602e2f0decba905e8d5be840704008904070407078baed2eb93017dcc80b9e1c6cfa301b4d0c5d7b1d8c80296c7e3e09b9d03c3abb1e9ce0704008900000000000000000000040700018daee1ff89a7a1b001cba7f7ae90a1b302b9c5a5c8d6db03fc828ca1b906fae2adff070400890000000000000000000000000000000000000000003fcc99bdc78aa6c26fc19cf2f990a001c98481cf9d82038087d59ef906a5f2dad70dd4b19b070400890407040700000000000000000407000000000000000188fac9f7ea8da6d901d39b8de3fd89d502d69bdbfffb9a04d886c2d0c508b9e48bf307040089000000000000000000000000000000000000000005c300
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk118 : (⟨[⟨3,7,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],59,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 414 0x1d7af83daa10e9ef2b497c504dfd0e6dd970315cbd2b6b5bcdfbbd925edebda948faaec44a0958cf3cca20182b1fea48eba0291cdce9dc80704008909c5ebd3f30130b7a79880e3acf654f6828ac3fee701998cd389fca902a4beaff4b70704008904070407040706b7b1a4ffe9010180b88dc1dfe3eff101a9be94bcaf9bbf01f3e0cbbbbfc402f7f4c999b1070400890407000000000000000000000000000000000000000000000407004fef82d79aa7bee37b95cfd9e1d0f201c7c8a6b3bba602ddf680da97070400890407109ecb9b9ac303e6e79aebaf08d0fce5c3e5030184d289ddb9e6f6d001af8487c7eda29401fbddc8dbeae103849b8bf3ad0704008904070000000000000000000000000000000000000054f79bcf8b9bbfc50182fd9fe5f5c4c801d49bf99895f002f48df7c891059eec86af070400890070cfca9aa5bac5b301a1fcc2b9f9bbd801f9e585a9c7cd0394dcb5ff9e05c5d3939c07040089000199ded5d7cdf0949901caefdda38ead8202a3e2eca19ed403c1fb91aeca05d986d9d3070400890000000000000000000000000000039b00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk119 : (⟨[⟨3,7,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk118 (.nil))
      400 423 0x8abf884b796e0c5a00ff89ed187fdcfa721b9949bb4b5da48c7f7e4d7d101af9f9ef0d9070400890009e3d9fea2fe88e9bc12d7a88bfe87e2fa2799eb9b9fcd8e558693feaee8070400890407060032fdb8cbf5cb010ec393b2b6b6f7e7b61a97daecf7e19ea03283a28da082a768fcaeb0e4da07040089001fbf88baf1dababf38e3a38acee5dd6cbbdfd792d401e3cd8e82ad0704008900000012c7c283e5dfa4dfca20c5a4efee82a0e83ad5a09ccbdffa708a849fd9a1070400890491b5de8bcf0126f5fcb4eaf9eff3449fc1cceeb0e97b84c3e4dae301eb86df8ed607040089000004070407040705cba3c8d1bd01679ca49bc3d1c7ba01889ae1f7baf3be01c3f2dbf9bc9b02ae8db8fdcb07040089040704070407040700000000000000000000000000000000000000000000000000000000000000000000000000000000000001b59c82b9c1010e91eddc9fd0c4f7f419beebd596e2a9a630d9beb3f680c866988db8bef401ddd996d3ba0704008900228fe1e491e2bfd63dc2a3d4fde48075c3b2f8a9c701f6cebcdcfa04978399b1070400890000000000000000000003a400
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk120 : (⟨[⟨3,7,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 479 0xea7f2e1e0c30108fddecfcea2ffc4881194c292aeafe0be24818ae5bdd1a24e8fafa3e0e4070400890015d6debeffaaf98729b4ff83e7e78156f3b2b694c201bcc48df7cf0704008900004fd285e7fee302cbc9f7bcc4cf6ec3a7e9c1c5030dabdc83cde6babbe81886da98c492ecfa2df9da948fc8a160b5f7f7ee9f070400890294f1ccb0b5011cf6ddb9dad3a8983493ac8aa59dae63d0f2e3f38101d18896cfbc0704008900000ed7c7ab8714d0c5c78317cd84d5810323e098e98eac869d3ed881b8a796ea7181e9adcfcc01d7f499c28b07040089040700398bc1ab879d8bab5885b4f9f5c783018ed3a6e7c89101fa90a7ff9707040089040708b5b6c0d0e501af8490879905d7aea0c2b3035ee8abe48fcbb9fc7d8efbe0bee69301b3f8e1b8e5e20295c0b3c9d4070400890407000195ff81edafafdbfe01bab2fc8bd2bdde01ec9d8e8793c802b7dcc286df0704008949d1b1b68b0101b3fe97f0c9c3e1fc01d7a7d9c9d4afc2028bc8f9a190c802d38ccdd19c0704008904070dc6b5e0d19d14af81e2e7b10dcadd88c2bb0301e280b8ac8195b7bf028080bfe9adbfef02acd0b894b0d702e7d0d6a989070400890000000000000000000000000000000000000000000000000000000000000000000000000000000003dc00
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk121 : (⟨[⟨3,7,true⟩,⟨7,2,true⟩,⟨17,2,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 548 0x1be9389dac5c9effa02eba2c49be4b98205faa2d8cb8bb00cf5dee588e81f99f89fc107040089040700038896b68ceab1bfca05afd393bba980e809d7dab58efffa12c0b2bbb9a126e9dfb39f0704008939fbf3d0d901048cc2c6caf1deaaab06d1edb9d489a5e00bd29489f5cdce14febdb7dee4288cb0cbef0704008904070007afc7f2cd87d396d80acd8495808b809a10ace2f9eac5ac1abee99ec1d12eb9c6c6fe070400893ab9b48ecd010a8888f195fa8fead80da3dc9bf882e6d4138cc5acbfa7f71db9f2d485872fdc97dfcd070400894180d6c1bb010df2a7ed96ad99e2f611cdd9e5cde0c995179dfab9c5cec721b593abf6e133c48ba9bc07040089000000000000000000000000000000000000000000000000000000000002ab9bb0e6eeb0929d049bb6e2e6c1ca8f0886c6a08cb8ba10f2bba3f08b24d3b981ec58c2a49a0704008904070005aebfd2ce88ded5ce08d8a6a7eff49e990f9eaad0b7f9ac1bbc8bf9c9e234bda882fa6e8fac88070400890407000aa7ebbc8786e4bc940eea998ff390f9b716efabafd3bdc7258783ebff8d40fcc5eeb3070400895bfa9cf2fb010e89dca7fed5feeffb12c9c3db84ec98ed1adbaf85e7a9f729999ef4f48e42dffe9eca07040089000000000000000000000407000febdc92f8c2b9d0f814f3e0c39cb2debc1e88a3a2eaffc92eaed8a9b1a54b8fd9d1ca0183dcb3f50704008900000000000000000000000000000000000000000000000004a100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk122 : (⟨[⟨3,7,true⟩,⟨7,2,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 566 0x6ef086e392d4ea8001e8d485e99cd5cf03f8dfc79ac2be09c381abfcaf0704008904070001d1f7a19bc9fb8cbe02fabbfafdb7e8d805d385d482df8f0bed9ac7b1e20704008910c7a7f08da5010283bae5f4dfed96bf03c6f8d0c0b7ecfc06b496e2a19eaa0c9ef48bfad5070400890407040704071e93f490a6df0105b099a2d7cdc698b6078c91c1c887a98d0a9a8ae6f681ec0fde99f58ae2070400890407040727c5d5fc910109ffb392e2bfd1d2c50bfabfc9f29ed5d30eedfcfecfeab412eab6bdcfc918ece2a4b2070400890000000000000000000000000000000000000000000000000000000000000000000000000001a4eec189dec0b2f502bafb9edb99e5fb0594f3f4f3eac40b99ea8efdb51b86eac5f80704008904070002d484d09dcaf88a8a04d49d93d8d9a8b508b2f1edb5c5831085c2cba79821d583aac7070400890407040704070ab48cafea990107c2ffedee859ccdc609f6e1bb999090ca0ea3cea9fedf871682be98d4af070400890407228682f097010bd0ead9e2f8bec3f50eba99dcf5fe8fc212a8e7c9b3f8bf18969798a4e822e287bbaa0704008900000000000000000000000000000000000004070006b291afb9dda2dfc50998d2c1af8982ba0e96cae7f29da316fc8b84d7e828a39c8f9607040089040706c183d9f5010c85f8c2a1b8b38dc70fa292b3838bf4d61492d4fdb2a2921cfcd1f9afe52cd7acd2a10704008904070000000000000000000000000000000000000000000000000000000000000000000004b300
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk123 : (⟨[⟨3,7,true⟩,⟨7,1,false⟩,⟨17,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk117 (.cons blk119 (.cons blk120 (.cons blk121 (.cons blk122 (.nil))))))
      400 518 0x4a00008541000085001ab6f9e9c2b98aca39aba4c085a796018abd88ba87f702f990c2ccaf08e2cef8e51bb0e0c65edcc007040089000000000008c5b4bed7eae29ae712c492b5c79def862ce0f9e1f9a8d779f2a085a6f802eaebf49bd208ece3ced61ecee6b307040089040704070000000000000407000000000000000000000003e0d3c0ad8cb2cc0892e2dbf182fc13d6b284c68535caccad81019fc0a4db03f1facc0dbace070400890000000033000085000196a08ea8addbf3f502c5fbf3d5b1a4d006939f94f7a2b910dffddcb4b631ee8b8a8c019bd4c880049ac0950704008900000002db80d9ae83b49ce805f0e9d39ca1b6d60e9a92bcf4c78226d7c5b0e3c07393bcd5ce02e7bff5c6070400890009edbabda9befefc15b0dc949da2d233d1b7f6f28e018cd095cbf403a2cdf2ea0704008901b5ddb1f6a50104f5dcd187bbefa0b70aa9b1cbd4f59ded16b2dec98493fd368bb8f6b5ba0193a7abafb1070400890407028ccab1f4f9010fa3f3f58dbba9c6208899809ca08d45c88296969801a880859fe1070400890000000000000000000000000000000000000000000fad9991eff8caa4209bd8b6a5d38045f2a7fca69e01a8e6988aaa03cbdab1980ad8b6d60704008900000000000000000000004284f1aa8681ba018fa2bba4fde602da818f988707aea9969f15f586b544b59601ecd00704008900000000048300
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk124 : (⟨[⟨3,8,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],53,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 438 0x7689dae4e2d9b5aa01d4efa088ccfd8c0396d6b9b8c6cb06d5ad80f6ce0ebbabb3ed0704008907e6cc859b9f0101a7cdf1e693a3c7da02a5f1e3cbd4d3ab0491e9fbd48fc507f49ad79ceb07040089040704070db2d991bacb0102cf9beaefe0bb888603e28e92c1e6e3a305e7bfb9ed98a309b4d3aedfec070400890d9fe5dd9cad0103bcbcbad08a8eb08504cac2cadcbcecd306cbc4b7d8b4f80a94efdac1ad07040089000000000000000000000000000000000407000294b1f6bcfda3bff703aa9edda1f2c68e05b2cef9f9acca09baf8f3d19b070400893bdabcfbfeb94294c78ce2bd45b1cc9594bf0302da97e2d4fda0d6d103f1f1a4f4bbaad005ffe9a7fac5ee09dc88cdd9f90704008912cedda1beaf12f8ded085cb39be9ecd9f990303cb81f2a8acecaadc04dddaf4c58aada006e79190ccabcd0abfb7dbf4910704008900000000000000000000000000000002a5f0a3f3f7b8c3b103c59ad390ee96ac05dea7f88eadcc0a87c7e4928d12919ea0d307040089000385d88592a4d2a0b704b0b9cafefccdfc06e0a7bacbc3990af8b2fc8c921397bf88f0070400890000000000000000000000000000000003b300
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk125 : (⟨[⟨3,8,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk124 (.nil))
      400 489 0x407006cfee7bbb2d985bb01c4bee0b1b1f78102f7b199c9abe00693d8c6b9a90704008909d0d399feeb010186d9d3b29bdfa6c701ec97f7f5ee829d03a9e6d2e4da8f06adbcbae8ba070400890407040711d8e299858701028db49c90b3d9b0c30383bba491ebb79204d5c4a59d86e407c893f583a30704008903adb9ebb5d10102e59becbeb9dacffe03d7b0cfe8ebe98205a5f8a2a0ecff0895bfd290d70704008904070407000000000000000000000000000000000000000000000000000000000000000000000000000004070001b0aa8ccf9d98b6ea02b596fbe9cdbe8804adb2b5e2b8da08a8efcdf1c111babe90bf070400890407040709a78398fab10102f8eea1d6bbb7c8e4049e80b0b7a8f2b106c3ee89f5d99d0acaa781bed2070400890000000000000000000004070003a89885afb3e4a9f804e288d8a1d4c5ba07ace9f793c38c0bf4b0bfb7f114f0f18b9e070400890000000000000000000000000000000000000001bee9fdcbc3bc87fe02cecd8f87f8878904db9d87a9ad8f0980b7c1c99c12f29cad9b28fea7e207040089040704070000000000000000040700000000000000039afb94f1bbd3e3c604f9e2f9d3ffbbe00882efdbe688e70e88c5d2878a19ae86c89407040089000000000000000000000000000000000000000003e600
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk126 : (⟨[⟨3,8,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],49,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x66b28c8ab3898aca01b8cbf1dcd4ee8802e0d3ecaf8efb05e3ffd6e7810cc5b5c4f90704008903dec9a5dfd1010191a9eae9a5d2fc9501fee8f595c7a2fb03cbb2a9e2adc106edd2e2f3a0070400890407040704071395cbb195a3010381b2df8fd8dad0f403fcc89ec1c9c1b805dbb5c79adba508e7fc9dcfd9070400890407000000000000000000000000000000000000000004070001efd3c594daf1d1ef02f1caeddf95b5af04d6e98af6c6a50899feb2dc8b07040089040741fa82ec97c14292daa59fe5429f8681e3f703038e8180a182a5add8048d9ab2be85d4ef05f3ad93b2b39e098cf0e7f7a80704008904070000000000000000000000000000000000000001feecd3ca8bafb8d5038982c6a59389f104fce5ac9be4c308dcc8bfc0b90fdcfbbe93070400890002d1f884e6cdf7929403e682f78af8dae105edc3dfdfc3ad09beb6d78ac210d1b485ad070400890003cda8dabb9a87a9f104e0dff8d8d795bf06ebc0d1c4c9c40ac696c9a7b1118bd0a8fa070400890000000000000000000000000000000000000000039100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk127 : (⟨[⟨3,8,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 440 0x40703aeb391e1d3012decf888aa8a92ba609b9382e4f1c801d0ddce9388b003f88dc6b2e9070400890000004185f9e599bbc1db7ca2a5e7c5d4fe0284e192bdff9f04b5dbb7a4e80704008904eab7b780e70156e6c1cdf69dfcb0019cbe9c91f1fff202aafad892f2c904f3a9a896e70704008916f1f7b7daed1ed2bbf9a1c122c2de9a84eb036ba3ba86f8918af801bc8d88eeade9a602d38ec687edcc0587edf8bce70704008904070001aba790b595f4efa2028897aaa3ddf88403ac85b2d787f905eec589fae607040089040706dddca19af72b9ae9ba9ab30eb3cde8de9103029cc0d6858c84eacd02f7b6fedde8a5ff049bf8e5dd9bd906c0d7cb92e40704008904070003c2899490a0b79bd304afa7fb97f6cc8205c4eab499a0b107a7aedcd0e30704008903ae9ba9ee9901049c898e8bd1f5bb82058688c0dabe8dd406a2f0bcc3dae607f9c19de8e20704008904070cbcad81c5df16e8e7a986bb1bff84bce6e90305a693cd93edb0fe830680969a9da4d793078689d1a5f58008b78f8edae107040089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b500
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk128 : (⟨[⟨3,8,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,false⟩],39,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk126 (.cons blk127 (.nil)))
      400 428 0x8919f96dddeb0c48e11d2fc85f6e0a3e82acfcfe7d6ac8c7489ef9296d602d9c489ad9008b6ddf1b80704008915fbd9f7c2db16c9acf1cbc716f096aecffd0309bdf4dbefd795c2c814c9c9939fecebb031d8a9b5dde9e90187a9dddecbdd0392eaaeecef07040089001dc996b7899985a24093f3f5a7bce4019af8c3b5f09803a5fbfeb68a09e88befac07040089000007ca9ad681e7010ee1c9acb2c0e09bb61efd80dd93f997bd439a85f5bee6a801a2a6e0b3f3b103ba8286c6be0704008900000000001984bfc5e8fdecd7b82fea82f9f6b59a8b64ae9b96f6b0d101d9dddfeca7e9048dec89a4f6070400890407005ebfddd4b98890de01aaaeb1eee3a2b802c5bbfbf682af05aaf9d1d6820704008904a2cced84c50174e5869fc3c1c79f01cce483f89497dc02f197befebdca05c1a7938ab5070400890407040704070c86c8a380bf0102b5dd98a7df9aa4960398dba6d6e0cced04cbe7fe8ccbcc078ac0dfe28207040089040704070407040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a900
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk129 : (⟨[⟨3,9,true⟩,⟨7,1,true⟩,⟨17,2,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x5ab7b0d9d50101ebd6d18ee1c5f7d103c29fe3c8929eb207b0e4a0d49de91081d9c0abec26d69be3e5070400890002e2a0afdec0b9f0dd04fed3cd86a8bd8309c48ec2faefd514809ebce2a62bb2b58cbb0704008969f1829da10103e5fef889cbc5b2af06d49396f6c1e9ec0c80a2c9e48aba16f6fbafac85308eceb5900704008904070006f1d8fa83f4faa1c70acfdcbad392b7ef119b8c8ae388e01e96faf1c9db36b49aebad0704008900099192f1c4eebc8bfc0d91bc9efcf6cddf14a18ea0accdff20e9bfccdbd539c78186bb070400890000000000000000000000000000000000000000000004070004918394e8a8b4d1dd079fcdb7e4bfec830d88a6d2c5b3f918faec9be48834aff887f107040089040704070009f8d3efc0b39bc3d30ea6aafafca1b1cd1686d7ebf488a023ddbbd8fb983ed39da2f9070400890000000000000000000000000000000000000004bcc3a9f5b8d1acb507ebf0e5c6f4ebc20e91e898b7ddb41b81c786c88338d799a4e67afc8bb50704008904070407000000000000040700000000000000000000000000000000039a00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk130 : (⟨[⟨3,9,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 692 0xea894ffc5f1010189c884c1fff6cd9902a0d4818abee5f704f29eb289defb0be8b689ec80070400890001c393cbd7e7ed9bd602f4ea9a92df9ef6068eaab2d5bfb40da1a1b3acb407040089208c95b4a7cd010284b5ee8ac8fdf8fb03d5beeca8d8a7c10780f8889ff1a00eda8cdcece90704008904070407000481f9fdd3c1fc9b850698cd8aa1978b880a849bd6a5c7b011cbe3afedd107040089040761e1f899a8fd15dea2e5e69136a5b2cddcdb0306d5c9d4e881b0fcbe08e6af87d5e4e5c20cd3f8f2cabdbf13c29d91ee970704008901a9ece99e9348e5bfb1bf18a1eabb950308a78ca2889be1fda40ac3a58bbeafee960df1eefbaed6ed13fcf7a8e5cc1ee79ca0820704008900000000000000000000000000000000000000000000000000000000040700029bc1dda18f9193b903ff8fde9ba0d8c707d0bcd0d2d1c11080ff9cd18207040089040704070407040716abfcfdd0950107a19ff4ccb1f4baad09ca9cf4f4d1d8fb0de3c7e4c5f9e0159fdad48fa5070400890407208bd0b0fb010b9c92b8e8e891bae00df8dcc1d1e4ea9311d5e9eba1f9b217a8d6f0c1ee21c4c996a107040089000000000000000000000000000000000000000000000000000000000002b3998afd96fceba904a9e8dbf3da8ca308a28598d3bf9611ac93a5859725d0ccc7d00704008961f896eeef0103a5b8ccfbc09ec3aa05e2fbe5d1c4e6c80ab49cbcd28c9a13f1928cd88129dccff8ff0704008904070005fcccfbbb8beba484099b92b9e2ebd9ea0ef6c1c5a6d0bd1a95f897a9b02f97a9e5be070400890007f5f1b4cbc7acf8b80bb29694fdf6b7fa11c8dfef81b6cc1cbbc5baacb131f4d6dbde07040089000ae886e8e5fecceaf80ea2b0caf9b1cef414c2da81aeca971fd2e8f191e733a3ad96ed07040089000000000000000000000000000000000000000000000000000005b100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk131 : (⟨[⟨3,9,true⟩,⟨7,1,false⟩,⟨17,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk129 (.cons blk130 (.nil)))
      400 412 0x1edf7c4afdfc7c7bd04849982fda3f6a809ded4cae8c3b11ac394d3f6be4efac3b8a401f6c08ad806d4e18d070400893f0000850021e7938decad83d749abdbad9cfbd601b1909bb5d6e703e2b1cdb2e80b9bf8efa22382f9a67994c30704008900000000000ac8d582fc8683a19f16f6cbfde1ddabf337afa981ec83980196e5d1def2b303c0f08597b90af9aefaa325effcaa070400890018b3faceecefa5ba8034f9b39e869ceb9e7ff087e7fbdbaa02dca0ecb6b098088cd5efb3d619a4b7e58e070400891b9d87d9e7c13d8288e1cf852baf85bc90f7031cb9ff94e48087bee73ddda3889a84bbcb01958aa99b87aa90039680f09e8ebb09b8ca86d3d1070400890058dcaaa4a8a7989401c0bdbb98c68b9a03d0ede5f2eab609f1ffb8f4cc1db8c5e4f207040089000000000000000000018a9bf7ca9fbbc4bc02a28487c1c8a8f804f59caaaab9860befd0bfcbf220aac894d0609fb8fe07040089000000000000000000000004d2c2f6dbf2b0ed0a89e7fd9bfcb818ab82aeb58142a3ba96ee01c5a589b404e7f6e810d2dd0704008900000000039900
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk132 : (⟨[⟨3,10,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 424 0x2f89e92dbe28bdb8206b09ed8aaf181be0fb3a5f2a8e2ff29f8d1b4cea77ced8796cd0385e489ee0ac4b7c807040089000790e597c8c6c7c7c50fbca5a3f8c2a68525aecbc5f2e1a265e0f6cbfcc902aef3eff3fb07b1d3f39519c7bab40704008934000085007db4d9d4adf49bad02908a99a5d4b4bd05918cc6dfe3fa0dfdc5cbc8f129cf81e0f30181f6d6cd03c1bd8c070400890000000000000002b0a1cfc7a5d2ddbe05948c9989a8b9f80cba98cfefeddc21f5d0d6e78664fbf68ea002bb9bedc808c2bddc070400893c0000850029e6f1a79cc1dbbc5ad8d9cecaf09201db848dc7b9ce04d4c1d39cb40defd5a4aa2ba7c5c20195e9ce070400890000000000000005c9e8ec8de18890c10c8ccff7c788e8ae1d9c89c09189944fc9ddfaf5a001ecf0a9c79205e3c2c9be13feabb907040089360000850065b5e29c9ad6ba9101dc83eae49feb9e0493b2a8c49cc40ba799afdff021d3f89782698996ae02ebbee9070400890000000047000085000df7cec2ec869bc11e9dc4b1c7d9ae4981a594d69401c6eb80b8a004cff190920eb7eabe31f8b90704008900000000000003a500
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk133 : (⟨[⟨3,5,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk97 (.cons blk98 (.cons blk99 (.cons blk115 (.cons blk123 (.cons blk125 (.cons blk128 (.cons blk131 (.cons blk132 (.nil))))))))))
      400 683 0x4abc8ebeec3b5deae09b5a6dae9a3cfd316def5d1d7cede3df7cdff91fb01b8aebbc1ed04bfc9a0e30fc795cb0704008938000085004fa78cbb89dcd9e601ac86dc8facfafb039fc2f985d6e608ebd1c6f6f31aa8cc88d55294cb8b029c9dd3070400890000000049000085000ba2a3b3dcf4c6ee18b980f09c81933b84ecb0ea9e01a0e4accebb03deceb7ad0bd69aa328b18b07040089000000000003c2edabbda3e5dfa007d28ff698bca6b812baa1d094bad132a1b2dd83f50195cec9cdb703d38b94c80ccfef9a070400893c000085002e88f0dffbe9a8ea60d5e4998ea8be01d1dce8c7eaf803fac0e1fadc0ae3b5ea86208a97a0070400890000000000000000000000000001c694b2d6c18da603adf3ebe2ddbb088ea1b6ffa6168bcdb6b341e1879501cda5cb05c69307040089000000000000000000004c000085430000850014c29ff9a88cd0de2cc1d0949a9fd86bc0a782f4bc02a4e2efdca606e7c18e8015a0e7a849c4bc07040089000000000006d4e6bd98a49bd5e40eba92b2a7d58a8a22f4a2e1ad89e65f88f4ba939c029affddd0e206f3c0dcba17f0b9e60704008904070280d3bbf3810111f2e7e2a481c8d7ec26e9f2bdadcaffa25de2e1e1bbb09e01ffb0b0afc7e405f898f896ba07040089040705000000000000000407000000000000000000000002f6f1c5a2e2928406ada89ce5baea0fac9dc38fc629e5b2b9bc7cb3e3c20384b19a0abfc607040089000000000035a1e2b4a59bae73c78bddf5c8029789f0eeec05f8858ff611d6b8f037979801beec070400890000450000850010d38fc9dce5e0d4248fb9d481dcda579e88eaa5f601edc9dc918c05c399fab2119fed8a3bd5f6070400890000000000000007a8d4a4c18ab40ff089a5fdfa26abd2ea9668b5c0ec02b6e9d207caaa1a960704008900000000000005a800
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk134 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨17,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk48 (.cons blk88 (.cons blk133 (.nil))))
      400 6 0x400
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  exact closes_of_closedBelow (slots := [(3, 3, false), (7, 1, false), (17, 1, false)]) blk134
