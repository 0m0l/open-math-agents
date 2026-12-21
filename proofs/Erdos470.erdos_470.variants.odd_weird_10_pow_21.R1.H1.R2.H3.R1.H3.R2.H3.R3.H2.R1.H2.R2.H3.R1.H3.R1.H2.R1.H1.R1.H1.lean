import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H2_R1_H1_R1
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

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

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

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | _ + 1, [] => []
  | _ + 1, [d] => [d]
  | fuel + 1, ds =>
    let (lo, hi) := ds.splitAt (ds.length / 2)
    mergeDivisors ds.length (sortDivisors fuel lo) (sortDivisors fuel hi)

private def divisorLayers (p : ℕ) (ds : List ℕ) : ℕ → ℕ → List ℕ
  | 0, w => ds.map (· * w)
  | e + 1, w =>
    let scale := ds.map (· * w)
    let rest := divisorLayers p ds e (w * p)
    mergeDivisors (ds.length * (e + 2)) scale rest

def sortedDivisors : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs => divisorLayers p (sortedDivisors fs) e 1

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
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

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

private def readPackedBytes : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, n, v, tail => (List.range n).foldr (fun i acc => ((v >>> (8 * i)) % 256) :: acc) tail
  | fuel + 1, n, v, tail =>
    if n ≤ 8 then readPackedBytes 0 n v tail
    else
      let mid := n / 2
      let bits := 8 * mid
      readPackedBytes fuel mid (v % (1 <<< bits))
        (readPackedBytes fuel (n - mid) (v >>> bits) tail)

def bytesFromNat (n v : ℕ) : List ℕ := readPackedBytes 16 n v []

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

private def spreadLowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | g + 1, bits => bits ||| (spreadLowBits g bits >>> 1)

private theorem spreadLowBits_sound {g bits j : ℕ}
    (h : (spreadLowBits g bits).testBit j = true) :
    ∃ i < g, bits.testBit (j + i) = true := by
  induction g generalizing j with
  | zero => simp [spreadLowBits] at h
  | succ g ih =>
    simp only [spreadLowBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hbit⟩ := ih h
      refine ⟨i + 1, by omega, ?_⟩
      rw [show j + (i + 1) = 1 + j + i by omega]
      exact hbit

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((spreadLowBits G (subsetBits ds) &&& mask) = mask)

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, decide_eq_true_eq] at h
  have hbit := congrArg (fun bits : ℕ => bits.testBit j) h
  have hj' : j < C + 1 - G := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj', Bool.and_true] at hbit
  obtain ⟨i, hi, hsum⟩ := spreadLowBits_sound hbit
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hsum⟩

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

def checkTwoTailBandBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (twoTailPruning B)

theorem checkTwoTailBandBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkTwoTailBandBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def rawFangClosedBelow (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

theorem box_closedBelow_iff_raw {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ} :
    (⟨slots.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), next, remaining⟩ : Box).ClosedBelow bound ↔
      rawFangClosedBelow slots next remaining bound := by
  simp only [Box.ClosedBelow, Box.Matches, Slot.Fits, PrimeCoordinates, number,
    rawFangClosedBelow, List.forall₂_map_left_iff, rawTail_eq] <;> rfl

end OddWeirdSubproblems
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_02Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1447,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2495 0xca32ba1098614fdf19ded8709c4edd3b1c906ffa5dfa4ad0396f9f190c301f495f789f57ff38dceab3a91b4dde522f0ecb8a30bd0a492e109e3fd9bff09a3f9e9a503a1a9ded5038bfdf8b701fab2d2b352000601d10199988b25f8949f07000901d101b5dea903000501d1018adfd56edfe924f5a32280a71693950f000701d101adc902000601d101af21f5210ca306001a01d101a9010100001814031a27010303010118180507070202021218000705e0010e9f02000cab2ba90986158bc7f791ef09cb89b693e10783eda7dba50399839286cb01f5b58aeaad0180c6bcc3f33ab7a7939d2387cad8ab0bd7ee9db909eaada3a709aa8092dd03a3b9e18d038e80869f01fbd5edbb56000601b401cce7d32690f1c707000901b401b9a2c103000601b401ba8d6fa881258dab2280a716a1cd0e000701b401afe102000601b401d721f5210cab06001a01b4019e010006078901af2bad09861592b3a3e4a309ce97a7c4ed0786918bf6e1039a87e2c1cf01f684d4dac90180f093fed73acaa0adf92392f9e8af0bdbd3a2e509edc5a6fb09ad83a7b903a4c1e2a9038f818d9301fca7baff019ca7fcb74fe6cfb7269da09b5e000901ad01bb84cd03000501ad018be7a979a1ab2599af2280a716a8e90f000701ad01b0ed02000501ad013deb21f5210caf07001a01ad019901010000000cbd2bbb098609d987f4b0d7078e8eaad6f3039dd7fc909d01f89b97a3ab018282868cb53b8cc8cbbb23badee0bd0be8f4f5bf09f8d9b3e109b7ceaffb03a89de6cb0392c4e5a901fec58aad73d9cac356000501b001c8c3c103000901b001c19bf703000601b00185cb79a1ab25c3bd2280a716c28b0e000701b001b4d702000601b001b121f5200cbd06001a01b00187010100000e8302000cc12bbf098609dc95e5e1e30790b28ef2af039edccccba101f8eae193c70182abddc7993b9fc1e69723c68df0c10becd9faeb09fbf1b7b509bad1c4d703a9a5e7e70393c5ec9d01ff96d7f173fed6bf59000501c801d4f29503000901c801c2fe8303000601c801b2e779a1ab25cfc12280a716c9a70e000701c801b5e302000601c801c521f5200cc106001901c8010e82010200001104022807022704051518030f040303101700070ee0010dfb02000cc72bc5098609e0eacfebb50793e7e59bc903a0a3c5a3e701f9e28ffbf10182eaa0dfaf3bbbf7cea123d794c8c70bf2b1c2ed0a80d5bcf309bf96a3e103aaf1e9d1039587b6cb0280918c9774b6a8b954000501b001e7b89303000901b001c5d19503000501b0018df6d179a1ab25e1c72280a716d4910f000801b001b501000601b001e321f5200cc706001a01b001fa0100050ae301f902000cc92bc7098609e2b1c8c3fb0794f9d7a9a703a0e5edc1a901fa89f4f3ff0182ff8cbce13bc5b49bcf23dcec90c90bf4a485c30a82a1bedd09c0d7ee8f03abb5ea9f0395c7fa850280b9f2f974c8eeb753000501ad01edcfbd03000901ad01c6c29b03000601ad018d9f79a1ab25e7c92280a716d7df0e000701ad01b7fb02000501ad013eed21f5200cc907001a01ad01f801000602dd01cd2bcb098609e5bfb9f58707979dbbc4e303a1eabdfcad01fad9bee49b0183a8e3f7c53bd8adb6ab23e89ba0cd0bf8898aef0a85b9c2b109c3db82eb03acbdebbb0396c980f902818bc0bd74edfab348f986ef26f9fe9157000901b001c8a4a703000601b001babb79a1ab25f3cd2280a716defb0e000701b001b98702000601b0018121f5200ccd06001a01b001f301000502dd01ed02000cd32bd1098609ea94a3fed9079ad391edfd03a3b1b6d4f301fbd0edccc50183e7a78fdb3bf4e39eb523f9a1f8d30bfde0d2f10a8a9dc7ef09c89fe1f503ae89eda503988acba7028285f4e375a5ccad53000501ad018cc48f03000901ad01caf7b903000501ad018efea579a1ab2685d32280a716e9e50f000701ad01bad902000601ad019f21f5200cd306001a01ad01ec01000602dd01d52bd3098609ebdb9cd79f079be583fbdb03a3f3def2b501fbf8d2c4d30183fc92ed8d3bfe9febe323fef9c0d50bffd395c70a8be9c9d909c9e1aca303aecdedf30398cb8ee10282aedbc575b892ab4f000501b00192dbb903000901b001cbe8bf03000601b00194f379a1ab268bd52280a716edb30e000701b001bb9f02000601b001a921f5200cd506001a01b001e901000502d701e302000cdb2bd9098609f0b086e0f1079f9adaa4f503a5bad7cafb01fcf081acfd0184bad685a33c9ad5d3ed24908098db0c85aaddc90a90cdcf9709cea68bad03b099efdd039a8cd98f0283a98feb75efe4a553000501a701a5a1b703000901a701cebbd103000501a7018fd8dd79a1ab269ddb2280a716f89d0f000701a701bcf102000601a701c721f5200cdb06001a01a701e201000506c1010ce52be3098607a4f494e9cb03a886a0dec501feb6fa85c30185a2f0d89d3cca84d6d324acb680e50c8ee7aaf70a98c9d8a909d5edff9303b2edf2e3039ccfaab10284f591d576ccc29b48f986ef27c4968952000901aa01d2f0ef03000501aa0190c9e379a1ab26bbe52280a7178aa30f000701aa01bfcf02000501aa013ff921f51f0ce507001a01aa01d7010100000dc102000cf92bf7098607b0a789f2f703ad9db385d90281c4ebb6cf0186f3a5fe913da8e2dc9f24e5a1d0f90ca1e0c5d30aa8c1eacd09e4fde6df03b895f8ef03a1d4ccf502888d95a97885fe8753000501a80181ffad03000901a801dbdbab03000601a801abef79a1ab26f7f92280a717aeaf0e000701a801c58b02000601a801dd21f51f0cf906001a01a801c001020000010700810dbb02000cff2bfd098603aee4abde9f0282bc9a9ef90187b1e996a73dc598c4a924f6a8a8ff0ca7b88dd50aada5f08b09e9c2c5e903b9e1fad903a39697a3028987c9cf78bdd08151000501a40194c5ab03000901a401deaebd03000501a40192efd979a1ab2789ff2280a717b9990f000701a401c6dd02000501a40140fb21f51e0cff07001a01a401ba01000501a401b702000d832c81098603afe8fc99a302838be48f950187dbc0d18b3dd891df852581d7b9830cab9d93810ab0bdf3df09ecc5dac503bae9fbf503a4979e970289d9979378e2dbfd47000501a401a0f3ff03000901a401e090c903000601a4019cf579a1ab2796832280a717c0b50e000701a401c7e902000601a4018f21f51e0d8306001a01a401b6010200000db502000d852c83098603b0aba4b6e50283b3c987a30187f0acaebd3de1ceacb32587af81850cad8fd5d70ab289f5c909ee87a4f303bbadfcc303a4d7e1d1028a81fdf578f5a1fb48f986ef28a78ba913f2bc870ab5eed905e181cf02ebe4810193b3c379a1ab279c852280a717c4830de9f106e6bb03c8af01edb37cad419921f51e0d850ba70add0983038101e701a5694d372321150f0b07050301130db4010201a7003b0101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1447,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block0 (.nil))
      30 2616 0x1070081000bbf2abd098620dfc3edcc9513d2f5c1e0f308f792c0e69d06c6a795f5d102fd8695ccdf01e4d0c094b977e18390e736b7dec1e920d4d2a7bf0af1c68d950994a4c0cb08d8aae3a90386e1c09902f2e3cbe301eabac08f019ef3e9cf4e93c08523c385eb15a89d8d0b95899371000501ea0185dfcb0181f5997ba2e367d9bd22c8bf2280a714ded909b6d706e6bb03929d1f000601ea01bb2097230bbf06001a01ea01c70101000001130219030e06641502191b15010e000000010102270a180c090201180311041402010229000b0dc7010bc92ac7098620fc8392a3c313e481f1aef508fef59ca0fb06cc80d0baa702ffd1dee0a901e697b8ecff78c99de3e136e78dc4cf20f1888fc90afb82dac3099ca0c9dd08dff2d78f0389b5c39f02f5a69d8501ec86c1f9019ffe8cb94ed7c0d323e1fabd15bae38b0b9ee4d56c000601bc01b2dd0182e69f7c8e8568b3db22e6c92280a714f0df09be1700050bdb0194fb02000601bc01ed2097230bc906001a01bc01b50100060aa401cb2ac909862181dccce89913e7b7c7d88f0980bc94f9c106cd92c2c88503809486fdeb01e6bf9de58d78de89c19336f0ca91fd20f6dfd7cb0afcf59d99099deccbc708e1b4a1bd0389f9c3ed02f5e6e0bf01ecafa8db01a099e09b4ee58dc923e891e715bebdf10ba0ddaf6b000501bf0188f6c70182fced7ca3bf68c5e122eccb2280a714f4ad09c0c306e6bb0395c11f000501bf0139f72097230bcb07001a01bf01b101000502fb01ab02000bcf2acd0986218d8fc1f1c513eea2f4aac30983ca86aacd06cfb6a6e3c1038198d7b8ef01e78ee7d5a97987e0fbf73783c3acd921828ee7cf0b80daa2c509a184cf9b08e4b7b699038b81c58902f6e7e7b301ed80f69f01a0d187df4f80a7b523f4c0bb15c5f3bd0ba4cee36f000501bc0189fe9b0183aa897cceb368e9ed22f8cf2280a714fbc909c3e706e6bb0396cd1f000601bc018b2097230bcf06001a01bc01aa01000605f301d12acf09862192e8fcb69b13f1d8cad3dd098590ff839306d0c898f19f0381daffd6b101e7b6cccdb7799cccd9a9378cfffa872187e6afd10b82cce59b09a2d0d18508e5f980c7038bc5c5d702f7a8aaed01eda9dd8101a0ecdbc14f8df4ab23fad7e515c9cea30ba6c7bd6b000501bf018ac2850183c0d77ce3ed68fbf322fed12280a714ff9709c5b906e6bb0397931f000601bf01952097230bd106001a01bf01a7010100000fa102000bd52ad30986219e9bf1bfc713f8c3f7a69109889ef0b49f06d2ebfd8cdb0382dfd091b501e88696bdd379c6a4948d379ff994e3219395bfd50b86b1eac709a5e8d4d908e8fc95a3038ccdc6f302f8a9b1e101edfbaac501a1a483854fa98e97248786b915d183ef0baab8f175000501bf018bc9d90183edf37d8ee1699fff238ad52280a71586b309c8dd06e6bb03989f01edb375ff3aa92097230bd52b001a01bf01a001000501bf019702000bdb2ad9098621afa8a18dc91482e4faa1df098cf3dabdf106d6a1d3b5f50384a6c8e9fb01e8fdc5a5fd7a84e7aca337bcaefced21a49c97db0b8c89b2c909aaccda9708edc0f4ad038e99c8dd02f9eafc8f01eef5deeb01a1f6feab4fd1f4f92499ccb715dc94a10bb0a2ff6f000501b9018d95970184b1dd7dcf8f69d691239cdb2280a715919d0de9f10785df0399f101f5f77cad3ac72097230bdb2b001a01b90196010200000f8302000be72ae509861497a78098fb09969daed19506dd8d8088a90387b4ba9b8701eaeca2f6d17b81eddccf37f59acd8121c6a9c7e70b97b8c2cd09b494e59308f6cab2c10391b1ccb102fcee90eb01f0eac7b701a39cf4f750a3c2bd24bed8b315f2b5850bbbf79b6f000501b60190ac930185b9b17ecfeb6ac2b523c0e72280a715a6f10de9f1078cfb039d9501f7f37cad3b832097220be72b001901b6010f8202000508f2010bf32af1098614abe9869097099fc782e4b906e3f8acdadd038ac2abcc9301ecdb80c7a57bfef48cfb38ae869d9521e8b6f7f30ba2e7d2d109bddcf08f08ffd3f0d50394c9d08502fff1a5c701f2dfb08301a4c2ebc350f5908124e3e4af1688d5e90bc7cbb766000501b60193c38f0186c1857fd0c76baed923e4f32280a715bcc50de9f107949703a0b901f9ef7cad3bbf2097220bf32b001a01b701ef01000508ef010bfb2af9098614b9bfdfb4ff09a5e2e5c6d106e8bff591d5038ccbccc29b01edfa94a7dd7cd2a382c338d3f8d2cd21ff9597fb0baab1dda909c48cf7b70985da9a8d0396d9d2bd0381f3b3af01f482cb8b01a5b1bacb51abc3d924fcc1d71697c1810bcfae9f06d0e9ad0395d2b701879bbd0180a6af6bf6f123fcfb2280a715cafd0182000701e301a2d102000501e3013be72097220bfb07001a01e301e301010000040419050c32030119160707030402041000000009141108181517022f010101100302010201122c000a078f010c872b85098614ce81e5ac9b09af8cb9d9f506efaba1e489038fd9bdf3a701efe8f1f8b17dcfa9b2ef398ce4a2e122a1a2c8870bb5e0edad09cdd582b3098ee3d8a10399f1d6910384f6c88b01f5f7b3d751000501b6014de4c1cf25a1cdd3159bb4e70c000501b601a9afd503000601b601a3916ce39524a1872280a715e0d10e000701b601a5f502000601b601a321f5210c8706001a01b601d1010100000ec902000c8d2b8b098614d8a2e8a7e909b3e1a3e3c706f2e0f88da30391a0b6cbed01f0e0a0e0db7e8deccb8539a99a8aeb22b2a9a08d0bbbb8b5af09d2b987f10993a8b7ab039bbdd7fb0386b892b901f6f1e7fd5a000601b6018b9da525b493d115a5fcad0b000501b601ac82e703000501b60188e6fb6d99a724b38d2280a715ebbb0f000701b601a7c702000601b601c121f5210c8d06001a01b601c801000501b601c302000c912b8f098614df8e94fa9d09b6ef9594d306f584dca8df0392a58786f101f1afead0f77eb7c485e939bc93a5c722bdd8b0910bbf9dbadb09d5d18bc50996abcc87039cc5d9970387b999ad01f7c3b5c154000601b601a5858925c0c2a515ad81b10b000501b601ade4f303000601b60194976dbdb324bf912280a715f2d70e000701b601a8d302000601b601d521f5210c9106001a01b601c2010200000ebb02000c972b95098614e9af97f5eb09bbc3ff9ea506f8bab2d1f90393ebffdfb701f2a799b9a17ef6879dff39d8c98dd122cedf88970bc4f582dd09dab59183099af0ab91039e91db810388fae3db01f8bde9e75a000601b301cbe0df25d388a315b7c8f70b000501b301b0b88503000501b30189d8816df3c524d1972280a715fdc10f000701b301aaa502000501b3013cf321f5210c9707001a01b301ba01020000000c9f2b9d098614f785f19ad309c1dfe280bd06fd81fb88f10395f5a0d5bf01f3c6ad99d97fc9b693c739febbc38922e5bda89f0bccbf8db509e0e598ab09a0f6d4c903a0a1ddb9038afcf1c301f9e184ef019ca7fcb74effb0a725ebe5cb15c5d2ff0ab5eed905b3fc9d02ebe481018ab2b96ebbdd24e99f2280a7168bf90de9f106e6bb03acbd01edb37cad3d9b21f5210c9f0ba70add0983038101e701a5694d372321150f0b07050301130eaf010101b600390101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1447,2,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 149 0xebb0200050601b10100050601ab0100051d01a1021d06181426080202034302040c050e9f020300000e9b180005060189020100000e830700051e01fd020501071f16020e01b20a020c010c050dfb020300000df91900050601f50100050601ed0100050601eb0100050601e50100050601d90100050601c30100050601bb0100050601b7020100000db502010900430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1447,2,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block2 (.nil))
      31 152 0xfef020f0901260a2d010222040801030a02090101121600052801eb0100050601df0100050601c90100051c01b7022347100a121706010501090205030e050200000fb31700050601ad0100050601a90100050601a3010005060199020100000f850700050601f10100050601e50100051a01d30248172d04090e240d020708080c050200000ecb020100000ec502011d003b0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1447,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 177 0xebb0200050601b10100050601ab0100052101a1020f061d1703141b01110711071201020410050e9f020300000e9b1c0005060189020100000e850700052301fd0211040717310a0a02010126100a010501010112050dfb1800054301fb0100050601f50100050601ed0100050601eb0100050601e50100050601d90100050601c30100051f01bd022d1c0711110203012809160101010e050dbb020300000db7020100000db502012200430101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block4 (.nil))
      31 152 0xfef021302230e01010a1f04010111081107090907121600052801eb0100050601df0100050601c90100051c01b7021c163d0204070a1e050c060603010e050200000fb31700050601ad0100050601a90100050601a3010005060199020100000f850700050601f10100050601e50100051a01d3021e013e1e02010216110e11030c050200000ecb020100000ec502011d003b0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1439,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2303 0x10700810ea702000caf2ba509861583b884f1fb09c7b0dfa895078192d6fba90397e5cab88701f4d6c6a1d1018094fa91cf3aa0e6888122fa8a84e70bd3ae81cd09e6c8c69309ad83a7b903a29897b1038f818d9301faf4f4b77286cc995e000501e9018299b303000901e901b795f503000501e9018b84b178cbc32599af21e89f16a8e90f000701e901b0ed02000501e9013deb21dd210caf07001a01e901a6010200001d040101010b081d1809030302010114000512aa012a05010d0b011a000000310c66091101020b0e06110514010e19000b0e9001bd2bb30986159b9ee984e109d299d2d3cf07898aa381cb039bb39bc6c501f6ebc3ddc30181a685809d3ae2dfaed323a1d2e8e50be0c6a2f709f1d4e0a909b7ceaffb03a5f1cae30392c4e5a901fd90f9d57387da9b55000501b001ad9e8903000901b001bda8ef03000601b001a1e378cbc325c3bd21e89f16c28b0e000701b001b4d702000601b001b121dd210cbd06001a01b0019301000502dd018f02000cc12bb7098609d5a5aabbbb078bacb8dee7039cb78e93e901f7bad5a5bf0181cfbefba13af5cb958f23acf9f3890be4a8d18309f4eac39d09bad1c4d703a6f8ebdf0393c5ec9d01fde28db973accbf753000501ad01b9c3fd03000901ad01bf89db03000501ad018ccedf78cbc325cfc121e89f16c9a70f000701ad01b5e302000601ad01c521dd200cc106001a01ad018e01000602dd01c72bbd098609d9f6ee979d078edfd9aad1039dfcfa87df01f8b1afd1b901828dd5f3e73b91eceee923bdf4c2bf0be9fc969509f9cb97cb09bf96a3e103a8c3dd99039587b6cb01fedbeb8f73e3f6c14f000501b001cbfceb03000901b001c1dafd03000601b001929978cbc325e1c721e89f16d4910e000801b001b501000601b001e321dd200cc706001a01b00187010100000e8502000cc92bbf098609dbbcda8b93078ff0e4999f039ebef3aeb101f8d8f8b5b70182a2b2f1a93b9ba2e28723c3c887d10bebedad9b09fb96898509c0d7ee8f03a987add70395c7fa8501ff84b58173f6afaf59000501ad01d28fe503000901ad01c2cbb303000601ad01a8d778cbc325e7c921e89f16d7df0e000701ad01b7fb02000501ad013eed21dd200cc907001901ad010e8402000605c101cd2bc3098609dec8b1f2ff079292f9f6bb039fc2e5fbd501f9a889fdb30182cbececad3bae8ec8c323ceef91f50befcfdba709feabebf909c3db82eb03aa8eced30396c980f901ffd5c8e5749ba18b4f000501b001deb5d903000901b001c4ac9f03000501b0018dd5d378cbc325f3cd21e89f16defb0f000701b001b98702000601b0018121dd200ccd06001a01b001ff0100050b9201f902000cd32bc9098609e399f5cee10795c69ac2a503a188d1efcb01fa9ee4a9ad01838a83e4f33bcab0a29d23dfe9e1ab0bf5a3a0b90a838cc0a709c89fe1f503abd9c08d03988acba70280cfa6bb74d2cbd553000501b401f0eec703000901b401c6fdc103000601b401998d78cbc32685d321e89f16e9e50e000701b401bad902000601b4019f21dd200cd306001a01b401f80102030007049101f702000cd52bcb098609e4dfe1c2d70796d7a5b0f303a1cacb969d01fac6ad8dab01839ee0e2b53bd3e695bb23e5bda6bd0bf794b7bf0a84d7b1e109c9e1aca303ac9d90cb0398cb8ee10280f7f0ad74e584c348c5b7a726f781c15b000901b001c7edf703000601b001afcb78cbc3268bd521e89f16edb30e000701b001bb9f02000601b001a921dd200cd506001a01b001f6010200000def02000cdb2bd1098609e9b1a59eb9079a8ac5fcdd03a390b78a9301fbbd87b9a50183dcf7dafb3bf087ef9523f6b7f5f30bfce7fcd10a89b8868f09cea68bad03ade88285039a8cd98f0281f1ce83759caf8d59000501ad0189baaf03000901ad01cabf9903000501ad018ef38578cbc3269ddb21e89f16f89d0f000701ad01bcf102000601ad01c721dd200cdb06001a01ad01ee01020000000ce52bdb098609f18ec0e287079fdffca5e303a5da95cbad01fd82f3ad9b0184c4c8cec53c9f95afab2492d9cfcd0c869defef0a91aebdb109d5edff9303b0ba94bb039ccfaab10283bcbfbd75f8cbb356000501ae01a8999103000901ae01cef1a703000501ae018fe3bb78cbc326bbe521e89f178aa30f000701ae01bfcf02000501ae013ff921dd200ce507001a01ae01e3010103000605ff010dcd02000cf92bef098607ab8ae8f7ef03aaedd2cde102808ecb9587018693eab5d93cfdb0afd724cb9d83810c9989d6ab0aa19babf509e4fde6df03b5deb9a703a1d4ccf50286d2a2b177b183ff4e000501db01e5d6d503000901db01d7d5c303000501db0191c4a778cbc326f7f921e89f17aeaf0f000701db01c58b02000601db01dd21dd1f0cf906001a01db01cc01020000180126221102030101170117010d080410000000140101010118130518160101180612070502020304021630000a04aa010cff2bf5098607aebe89c3d903acb3bec1d7028185a5c1810186d281ae9f3d99d289b124dc97d2b70c9edd9bbd0aa5fc80a309e9c2c5e903b7a9aae103a39697a30287cc808777e8aec948c5b7a727f88fc352000901a701daa6e503000601a70187e178cbc32789ff21e89f17b9990e000701a701c6dd02000501a70140fb21dd1f0cff07001a01a701c501000601a701832bf9098607b0e09fa0f503adb7b18efb0281d4b788fd0186fbbba9a33dacbdefed24e7bedcdb0ca2bfc9c90aa991e39709ecc5dac503b8b0cbdd03a4979e9702889d93eb788da0a549000501a10184b5b703000a01a10187d102000601a101b4dd78cbc327968321e89f17c0b50e000701a101c7e902000601a1018f21dd1f0d8306001a01a101c101010000000d852bfb098603adf9aab5cd0281fbffecfb01879098a6e53db5f3e38b24ed92a1ed0ca4b0e0cf0aaadcd4d109ee87a4f303b8f49c9b03a4d7e1d10288c5dddd789fd99348c5b7a7288ac8b113e4b1ff0aaebee105dcf88702e9e2c90192cb9b78cbc3279c8521e89f17c4830de9f106e1d303c8af01ec8b7bd5419921dd1e0d850b9f0add0983038101e701a5694d372321150f0b07050301130dbf010100000da702030101010101100f040c450b2009070210050da302060c100c040508110101100d13010e050da1020500000107008101d800350101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1439,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block6 (.nil))
      34 2902 0xfd702000bbf2ab5098620c8add0edfd13c581e3dbcb08f0e9c4ccc506c1d5f6c99902faf8c1c49701e3aedac2c1778ca39cdf36919bd2f120bdc3e4f70ae9ebf6fd098de6f4e308d8aae3a90384ccfca102f2e3cbe301e994cac75b00060ee001dc98ed23a9f483159992b50b8d95eb0f000501bf0183cbe3018199a17ba2e367d9bd22c8bf21e89f14ded909b6d706e1d303929d1f000601bf01bb2097230bbf06001a01bf01d601000501bf01c502000bc92abf098620e4d8e0bb9b13d68286d6dd08f8c6e0909306c7abacf29f02fdc2a085b101e4f4c6b6b777f3f490a936c0a9938720d9e5bed10af3a1ea9b0995ddac8508dff2d78f03879f8ed702f5a69d8501eadfbc815a000601bf019fe9ab23c8d2e515abcba30b96eabd0f000601bf019d85018289d77c8e8568b3db22e6c921e89f14f0df09be1700050be80194fb02000601bf01ed2097230bc906001a01bf01c401000507b901c102000bcb2ac1098620eaae96e4a113d9b5a7a2c708fa8ccc848906c8bcb7e0ed02fe8499ac8301e59c8f9ab57888d18deb36c9df86a520dfb983e30af59381a10997a89dbf08e1b4a1bd0387e2df9502f5e6e0bf01eb8885f35a000601c001adacd123cee5df15afa3b90b98e1e70f000501c00186e0bf0182a0957ca3bf68c5e122eccb21e89f14f4ad09c0c306e1d30395c101ec8b75ff39f72097230bcb2b001a01c001c001020300070c83010bcf2ac5098620f5d983b6ad13e09be8ba9b08fd98a3ebf506cadecdbe8902ff888bf9a701e5eba0e2b178b28b88ef36dccaece120eae08e870af8f5afad099abe80b308e4b7b6990388ea809102f6e7e7b301ebd999d757000601bf01c8b39d23db8bd315b6d3e50b9cd0bb0f000501bf0187e7b30182cd917cceb368e9ed22f8cf21e89f14fbc90de9f106fec30396cd01f3fb7bd53a8b2097230bcf2b001a01bf01b901000502fb01b702000bd12ac7098620fbaeb9dfb313e3cf89868508fede8fdfeb06cbefd8acd702ffca859ff901e692e9c6af78c6e886b136e680dfff20f0b3d3990afae6c6b3099c88f1ed08e5f980c70389add0cf02f7a8aaed01ec81e3c95a000601bc01d5f6c323e19ecd15baabfb0b9ec7e50f000501bc0188aaed0182e3cf7ce3ed68fbf322fed121e89f14ff970de9f106ffdd03979301f4a57bd53a952097230bd12b001a01bc01b601000604ba01d52acb09862186d9a6b1bf13eab5ca9dd90981e9e7c7d706ce91ee89f30380cdf7ed9d01e6e1fb8eab78f0a281b536f8ecc6bb20fbdaddbd0afec8f4bf099f9ed4e108e8fc95a3038ab4f1cb02f8a9b1e101ecd2f7ad560006098401f0fd8f23edc4c115c1dca70ba2b6b90f000501bf0189b1e1018390cb7d8ee1699fff238ad521e89f1586b30de9f107829103989f01f4f97bd53aa92097230bd52b001a01bf01af010100000fa502000bdb2ad109862197d9c9acd113f4cfac81970986bbaba3b906d1c58ed5dd038293e3e19301e7d8d5baa579aeb8f9fb37958ea095218cd5acf30b849cb9d109a3ffa98f08edc0f4ad038bffe38502f9eafc8f01edccd58360000601bf0199c78123fffdaf15cce4e90ba89cb70f000501bf018afc8f0183d4857dcf8f69d691239cdb21e89f15919d0de9f10785df0399f101f5f77bd53ac72097230bdb2b001a01bf01a4010200000f9102000be72add098621b9da8fa2f5148982efc893098fdeb2dafd06d8abcfedb103859fbbc8ff01e9c68a92997aaae6eb8737cdd1d3c921aecacbdf0b8fc3c3f509adc0d1eb08f6cab2c1038f95c5f902fcee90eb01efc090af60000501b6014feadae524a4ef8b15e2f5ed0bb3e8b310000501b6018e90eb0184daf97ecfeb6ac2b523c0e721e89f15a6f10de9f1078cfb039d9501f7f37bd53b832097230be72b001901b6010f9002000507bd010bf32ae90986149db6b38f8f099981ba92c106df929185850388ab93b0eb01ebb3beea8d7ba794dc9338869586fd21d0bfeacb0b9aeace9909b781fac708ffd3f0d50392aba8ed02fff1a5c701f1b3cbdb51000601b901bbeec924c9e0e715f986f10bbfb4af0f000501b90191a5c70185e1ed7fd0c76baed923e4f321e89f15bcc50de9f107949703a0b901f9ef7bd53bbf21dd220bf32b001a01ba01fd01000507ba01f102000bfb2af1098614ab83b5beb7099f98e9e29906e3d6bcbfbd038ab2f8cbb301ecd1e1fa857bfa88d29b38abecd3f521e78dff930ba2afaab109bdadc0af0985da9a8d0394b9eae50381f3b3af01f2d5f3a354000501ba0150f1fbe124e2accf1687e7c90bc791d706cc90d50393b3af0186bbe50180a6af6bf6f123fcfb21e89f15cafd2c000701b601a2d102000501b6013be721dd220bfb07001a01b601f001000501b601df02000c872afd098614bfb6f985b309a8bbf199dd06eabcfdd791038dbed0b39f01eebf96d1f97cf6b6c3a738e4b087a92289839dff0badd6b4d509c6eee98b098ee3d8a10397cfcdd90384f6c88b01f4c9aecf54000501dd014de4c1cf25879eab159bb4e70c000501dd01a5cdbd03000501dd0187c2d96ce39524a18721e89f15e0d10f000701dd01a5f502000601dd01a321dd210c8706001a01dd01de010200000e0a280632241702020204040c0000001719090f1006010629040a0d0c22000501010601b9010000000c8d2b83098614c9d0dae8f109ad8db4f5bf06edf09ea2fb038f84bca79501efb5f0fdf37db4cdbbed3980d1e1832299fdedb50bb3a9f9e709cbcfbdb90993a8b7ab03999abf930386b892b901f5c38ca554000601ba018b9da52599d79915a5fcad0b000501ba01a89edf03000601ba0186936d99a724b38d21e89f15ebbb0e000701ba01a7c702000601ba01c121dd210c8d06001a01ba01d5010103000704a201d102000c912b87098614d0b79c80c509b0998cddab06f092b48097039088aef4b901f08582c5ef7dde87b6f13993bdc7bf22a5a4f7d90bb78ca7f309cee5a0ad0996abcc87039aa1e08f0387b999ad01f694a08954000601b301a5858925a5fd8d15ad81b10b000501b301a9ffcb03000601b301b38f6dbdb324bf9121e89f15f2d70e000701b301a8d302000601b301d521dd210c9106001a01b301d001000604a101972b8d098614dad0fde48309b4ead0b98d06f3c5d4cc810391ce9ae8af01f0fbdcf1e97e9c9eafb739afdfa19922b69fc78f0bbcdfed8509d3c5f4db099af0ab91039becd1c90388fae3db01f78dfddf019bb9adaf4ecbe0df25b8b5fb5d000901b501acd0ed03000501b50188f6c96df3c524d19721e89f15fdc10f000701b501aaa502000501b5013cf321dd210c9707001a01b501c7010100000ebd02000c9f2b95098614e89e8093ab09bb828088e506f88a8086b90393d68082f701f29a8081e17eef92a5bf39d5b6ee9122cceddbd70bc4a4c99d09d9f1bac309a0f6d4c9039dfb93c1038afcf1c301f8b0a5a770f385a95e000501b901d181e303000901b901b092c503000601b901d0c16ebbdd24e99f21e89f168bf90e000701b901acbd02000601b9019b21dd210c9f06001a01b901bc01020000010700810eb702000ca32b99098614ef84c1aaff09be8dd7f0d106faac95e3d50394d9f2d09b01f2e991c9dd7f98cca0c339e8a2d4cd22d894e5fb0bc886f7a909dd879db709a3f9e9a5039f82b4bd038bfdf8b701f981b98b7197f78562000501b201dda7d703000901b201b1f3b103000501b20189fdbd78cbc324f5a321e89f1693950f000701b201adc902000601b201af21dd210ca306001a01b201b601020000000cab2ba1098614fcd1c3daa709c4a587c0a906fef0c19e8d0396e1d7eae301f487b4d9d57febc096cb3a8dfaa1c522eee2fac30bcfcbd3c109e3b2e39f09aa8092dd03a190f6b5038e80869f01faa3e0d371e1dabd48c5b7a725f5f3bf13e4b1ff0aaebee105b5b58902e9e2c9018ad7b578cbc3258dab21e89f16a1cd0de9f106e1d303afe101ec8b7bd53dd721dd210cab0b9f0add0983038101e701a5694d372321150f0b07050301130eab010101b500410101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_02Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1439,2,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 172 0xebd0200051f01b902060d193016012a060a03050403010e050eb7020300000ead1a00050601a701000520019502340c010402015c0201140511100402020713000650010e91020005060189010005060187020100000e810700050601f90100050601f70100050601f10100050601e50100050601cd0100052001c7020804090704144601111f0a0301020206010112050200000dc31b00050601c1020100000da702010900430101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1439,2,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block8 (.nil))
      35 176 0x108702120404011714050f09170101181107020c050204141800052201ff0100050601fb0100051c01ef022c06180621020419021001140a020e050200000fd91700050601c70100050601c30100050601bb0100050601b90100050601b10100050601a7020100000f930700050601ff0100050601f30100050601e10100052401d7020e05041b121e0905030403181602090301020204030116050200000ed1020100000ec902012700430101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1439,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 241 0xeb902190401011801081029030101010118042405020214050eb71b00051d01ad0100053b01a90211076a05071a160c020405040c050ea7020300000e950204040101191206292100054f0120100a07050101010116050200000e91100005060189010005060187020100000e810700050601fb0100050601f70100050601f10100050601e50100053d01cf021b010f0917011411040201010101190d230112050dcd020300000dc702044f0c05040101260406010902050402010212050200000dc33800050601c10100050601a9020100000da5020601020304080c1107703829010501011005021b00430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1439,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block10 (.nil))
      36 172 0x108702160c0e18180f040230030901060501010101121600052001ff0100050601fb0100051a01ef020a033d0a0e42040b010509010c050200000fd91500050601c70100050601c30100050601bb0100050601b90100050601b10100050601a7020100000f930700050601ff0100050601f30100050601e10100051e01d7021504040940120202010101141d090d0310050200000ed11900050601c9020100000ebd02010900450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1433,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2521 0xcab2b9b098614f1b8dd90d109bf99e4c1df06fb92f4b09b039588cc95f501f385948d937fa7a2f4cd39eef8cca322dc9594950bc9b1dc8709de96f39909aa8092dd039fb2a6b3038e80869f01f99e978571a4feeb56000501b501e1d4f903000901b501b2c2ff03000601b5018db3788b95258dab21d69916a1cd0e000701b501afe102000601b501d721cb210cab06001a01b501b501000502e801b102000caf2b9f098614f89bcddc9d09c2a3e992d306fdb3ef9edf03968bf8b0f101f3d3fbb6f77fd0c6dfe93a81daabc722e7b69a910bcd9288db09e1aafdc509ad83a7b903a0b8ff97038f818d9301f9eeffc171c9dcef489edbd125edf4a560000901b301b4a2f303000501b3018aba97788b952599af21d69916a8e90f000701b301b0ed02000501b3013deb21cb210caf07001a01b301b00100060ce201bd2bad0986158ff5d7e4e709cd86f9ade90785a79da1cd0399d7d38fa301f5e7e589950180e184978b3ac3b0b985238ee9ef830bdaa3a58109ecb1a1df09b7ceaffb03a490b5f50392c4e5a901fc89ed9372caa5fd55000501b60198e1ff03000901b601bab2c903000501b6018bd6f5788b9525c3bd21d69916c28b0f000701b601b4d702000601b601b121cb210cbd06001a01b6019d010100000e9902000cc12bb109861596d8c8b0b309d090fdfedd0787c8989091039adaffaa9f01f6b6ccb2f901818aa882a73ad69298a9239a8af4ff0bde83d1d509efc5ac8b09bad1c4d703a5978ed90393c5ec9d01fcdad5cf72ef84815f000501b001a581ab03000901b001bc92bd03000601b00183d9788b9525cfc121d69916c9a70e000701b001b5e302000601b001c521cb210cc106001a01b0019801000501b0019102000cc72bb7098609d4e084f88b078af9d0b5f7039ca081d2d901f7ace7b1cf0181c89de3913af2a4e79f23aafcbdf90be3d494d309f4a3bbcd09bf96a3e103a6e193ef039587b6cb01fdd3f2a973a6918753000501b001b7b0ad03000901b001bee2ab03000601b001c6ef788b9525e1c721d69916d4910e000801b001b501000601b001e321cb200cc706001a01b00190010200000e8f02000cc92bb9098609d6a587a0c5078c8a8ded99039ce1d7e09701f7d49b86c10181dcefd8df3afbd5d6f123b0cd80f70be5c4aafd09f5edc0e309c0d7ee8f03a7a4c0a10395c7fa8501fdfca6c773b8c08959000501df01bdc08303000901df01bfd2a503000501df018cdda1788b9525e7c921d69916d7df0f000701df01b7fb02000501df013eed21cb200cc907001a01df018e0102000013010102270403032704010133190e0000001d040101312202040201020201131803021401010201162e000a0dc5010ccd2bbd098609d9af8bf1b9078eab88dbdd039de583fb9301f8a382b0a501828693c3fb3b8eb7b69523bbee86f30be9a4d7d109f981cb8f09c3db82eb03a8ab99850396c980f901fecd8f8373dd9e8d50000501ad01c9dfaf03000901ad01c1b29903000601ad018a85788b9525f3cd21d69916defb0e000701ad01b98702000601ad018121cb200ccd06001a01ad018901000601ad01d32bc3098609ddfe92eae70791dcc181c3039faa86a3cd01f9999daefb0182c489a4e53baaca858b23ccdfcfed0beef59acf09fddfdad109c89fe1f503a9f59e9b03988acba701ffc6abdd7494ab934f000501ad01dc8eb103000a01ad01828702000601ad01cd9b788b952685d321d69916e9e50e000701ad01bad902000601ad019f21cb200cd306001901ad010e8101010000000cd52bc5098609dfc39593a10792ecfeb8e5039febdcb18b01f9c0d183ed0182d8db9ab33bb3faf4dd23d2b092eb0bf0e5b0f909ffa9dfe709c9e1aca303aab8cacd0398cb8ee101ffeedffb74a6da9557000501b001e29e8703000901b001c4f28103000501b0018de3cd788b95268bd521d69916edb30f000701b001bb9f02000601b001a921cb200cd506001a01b001ff010005048701f902000cdb2bcb098609e4929c8ccf07969eb6decb03a1b0ded9c501fab6ec82c3018396d0fb9d3bd08dc3d323e3a1dbe50bf6b5f3f70a8487efa909cea68bad03ac82cfe3039a8cd98f0280e7fcd574dde79b489edbd126f4cd895b000901b001c7c1ef03000501b0018ea6e3788b95269ddb21d69916f89d0f000701b001bcf102000601b001c721cb200cdb06001a01b001f8010005048101ed02000ce52bd5098609ebeba7d6f1079bf0e9f2f503a3f98d9cfb01fbfbeeaafd0183fdeac7a33bff81f1ed23ffb4aadb0bffe6e3c90a8bfa899709d5edff9303aed3addd039ccfaab10282b281eb75b9d2a553000501a701939bb703000901a701cbf1d103000501a7018f96dd788b9526bbe521d699178aa30f000701a701bfcf02000501a7013ff921cb200ce507001a01a701ec01020000000cf92be9098607a795d09bc903a989eaa3e701ff85f2fbf10185cc9ddfaf3cdceacea124b7d9c8c70c92c8c2ed0a9bdebcf309e4fde6df03b3f4e9d103a1d4ccf50285c68c9776f1a8b950000501aa01d0b89303000901aa01d4d19503000501aa0190f6d1788b9526f7f921d69917aeaf0f000701aa01c58b02000601aa01dd21cb1f0cf906001a01aa01d5010100000dcf02000cff2bef098607aac788c1af03aaceeccca101fffc8dfac701868a93c0993cf8fd9d9724c8cb91c10c989985eb0aa0bcccb509e9c2c5e903b5beeee703a39697a30286bfa8f177a8b5bf53000501aa01e2e79503000901aa01d7a18303000601aa01b9e7788b952789ff21d69917b9990e000701aa01c6dd02000501aa0140fb21cb1f0cff07001a01aa01ce01000501aa01cb02000d832bf3098607ace883aff303abd298e79d0280caf5a4ab0186b3b7abb53d8bdefcbb24d3ec97bd0c9bf9b2bf0aa3d0d6e109ecc5dac503b6c5c7cb03a4979e9702879091ad77cd93c34d000501aa01ef86c103000a01aa0180f702000601aa01e6cb788b9527968321d69917c0b50e000701aa01c7e902000601aa018f21cb1f0d8306001a01aa01ca01000501aa01c902000d852bf5098607adf8c0e79503ac93eef4db0280f2a8f99d0186c889a1833d958fec8d24d9bcdabb0c9de9c8e90aa59adbf709ee87a4f303b788f3fd03a4d7e1d10287b8c5cb77dfc2c5489edbd127f59697550009019801d9f0f103000501980191fcfd788b95279c8521d69917c4830f0007019801c8af020005019801419921cb1f0d8507001a019801c8010005019801af02000d9d2c8d09860188bfe0a4ab3e85daa7e5259d82fea30cb4abd4e10ab89399ff0a809aa19b03bdb188d503aade8b89028b9db8b379bbf6dd489edbd128bed29f13d9eab90aa8fae705e4b0a902e8a1bf019489d5788b9527e49d21d69917efab0de9f106de8503cef701eb8d7b93429121cb1c0d9d0b990add0983038101e701a5694d372321150f0b07050301130dae010200000dab02010201010101010819500c040907100e010212050201af003f0101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1433,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block12 (.nil))
      28 2430 0x22020513112e04031a1701090c040e0f000804d301cd02000bcb2abb098620d8ebaea1a713cef3cefab108f5a8f5abff06c4fbefd3bb02fcb8a78ed501e4a1e4a2b377c8c6e7ad36acceddc320cdfc84f50aefa9aca70992b4faf908e1b4a1bd038691d3d302f5e6e0bf01ea8acbe55a000601bc0183c3f723bbe4d915a3efcf0b92e5910f000501bc01858ff90181dad37ca3bf68c5e122eccb21d69914f4ad0de9f106fc8f0395c101f3a77b9339f72097230bcb2b001a01bc01cc010006098b01cf2abf098620e49094c9fb13d5d6bfc5fd08f8b2f9fcf306c79ceac1ff02fdbbd3a9d101e4f0cbcc9777f1ead2c936bfb0bce720d99d8af10af389d8fb0995c985a508e4b7b699038798acb702f6e7e7b301eadbb4a156000601c0019ebc8b23c8848515ab9c830b96d1dd0f000601c00196a5018287b77cceb368e9ed22f8cf21d69914fbc90de9f106fec30396cd01f3fb7b933a8b2097230bcf2a001a01c001c5010103000804d601d12ac1098620e9e2c7dea513d987f7ebe308f9f7fca5ad06c8ada7f9a102fdfda9b78f01e597ffa1897886bcc89736c8e1acb920deedcdef0af4f9efa50997938abb08e5f980c70387dbd8e902f7a8aaed01eb83e8bf56000601d701abf89523ce93db15aef29d0b98c8830f000501d70186d9bb01829de97ce3ed68fbf322fed121d69914ff970de9f106ffdd03979301f4a57b933a952097230bd12b001a01d701c101010000140301030219382602140103150201011500080bf9010fbb02000bd52ac5098620f587ae86f913dfeae8b7af08fd8280f6a106cacea2e7e502ff80d5d28b01e5e6e6caed78afe0b3b336dbc38bdd20ea8ed3eb0af8da9bf9099aa794e708e8fc95a30388e2b1cd02f8a9b1e101ebd4d0fb5b000601bf01c6f0a923dab38715b69ed10b9cb4cf0f000501bf0187dfe70182cacd7d8ee1699fff238ad521d6991586b30de9f107829103989f01f4f97b933aa92097230bd52b001a01bf01ba010200000fb102000bdb2acb09862185fec7c3f713e9ff91a8e10981d187efcf06cdffdb8dcb0380c5d7fac501e6dd81c9c378edd6949d36f7d5dad320fb809ce50afeaadef7099f85a4a908edc0f4ad038aacb6e302f9eafc8f01eccdedd560000501c0014eefa4c723ece28915c1a19f0ba297c110000501c00189a9a901838de37dcf8f69d691239cdb21d69915919d0de9f10785df0399f101f5f77b933ac72097230bdb2b001a01c001b0010203000605e301000be72ad7098621a7ecfabdf313fea7e38bc5098aef95e2ab06d4e2cbd9970383cfdccbb901e8c9b7c6ef79e9c1d5f137affaf8bf219ce3aed90b89cbe4f309a8c1c3ad08f6cab2c1038dc0c18f02fcee90eb01eec0a78958000501b9014fc08d832491c08d15d7a6bb0baddda510000501b9018cbcad0184948f7ecfeb6ac2b523c0e721d69915a6f10de9f1078cfb039d9501f7f37b933b8321cb230be72b001a01b9019b010100000f8902000bf32ae309861492d0b4eea909948da3d58706dbc5bca4e30386d9e19cad01eab5edc49b7ae5ad97c537e8a096ab21bec6c0cd0b94eceaef09b1fde2b108ffd3f0d50390d4cbbb02fff1a5c701f0b2e0bd5a000601b60190f5bf24b69e9115edabd70bb9a3890f000501b6018fcfb101859abb7fd0c76baed923e4f321d69915bcc50de9f107949703a0b901f9ef7b933bbf21cb220bf32b001901b7010f880200050aa0010bfb2aeb098614a0969685c1099aa1acf6ef06e087b281eb0388e0b9d2a501ebd3bc97e37bb7f4edfd388de3d4f321d588ccc50b9cadc49709b8a5f7890985da9a8d0392e1fd830381f3b3af01f1d4b1b551000501b70150c6e5e724cedce915fc84bf0bc0fca106c8ce930391dc890185f4830180a6af6bf6f123fcfb21d69915cafd09e7f306de8503a2d135000501b3013be721cb220bfb07001a01b301fb01010000000c872af7098614b4bee7e8a509a3bfbae9cb06e6eaa2cdb7038beabea39901edbff2958f7cb3e0afd138c688f2df21f6ebdeb90ba7ceca9309c1e2968d098ee3d8a10395f687af0384f6c88b01f3c6eae9019ae6b2894de4c1cf24f3baed159bb4e768000501b901a2e3eb03000501b90186faaf6ce39524a18721d69915e0d10f000701b901a5f502000601b901a321cb210c8706001a01b901e901010000010700810ee102000c8d2afd098614bed390d9d709a88ec1e2f906ea9bdaf39d038dafc0cbd301eeb68d93e57cf1d690bb38e29bc1d52287dda7b30bad9f8d9109c6c0a5cf0993a8b7ab0397c08cc50386b892b901f4c087c36f91bdcd62000501b50185e9ef03000901b501a5b3d903000601b501bdc56d99a724b38d21d69915ebbb0e000701b501a7c702000601b501c121cb210c8d06001a01b501e001000504c801db02000c912b81098614c5b681a5a309ab98c6b3ed06ecbcd5e1e1038eb2ece6cf01ef84f4bdc97d9af9fbd738f4fda0f92292feadaf0bb0ffb9e509c9d4affb0996abcc870398c6e5a90387b999ad01f590efff6fb69bd158000501de0192899b03000901de01a793cd03000501de0187eaa96dbdb324bf9121d69915f2d70f000701de01a8d302000601de01d521cb210c9106001a01de01da010200003c0b241603052603010103070e010e000000060305300f095d0b010d01190c0f10061028000a04a3010c972b87098614cfcaaa96d509afe7cdad9b06efee8e87c7038ff7ef8f8901effb8fbc9f7dd8efdcc139918fefef22a3eff6a90bb6cffce309ceb2bfbd099af0ab91039a90eabf0388fae3db01f68a8cd96feda8d755000501b501a4b89d03000901b501a9e3bb03000501b50188adbf6df3c524d19721d69915fdc10f000701b501aaa502000501b5013cf321cb210c9707001a01b501d1010100000ec702000c9f2b8f098614dd908baded09b5fbd6cf8306f4b083e4cf0391fec7c58101f198de8fe77eabb7b2f939b6d3aeb722bab282a10bbe90d68b09d4dad49509a0f6d4c9039c9e9c87038afcf1c301f7abddd170b6e4df5e000501b501bcf6f503000901b501ada3a303000601b5018787788b9524e99f21d699168bf90e000701b501acbd02000601b5019b21cb210c9f06001a01b501c6010200000ec102000ca32b93098614e3f2fbf9b909b985db9ff706f6d0fed393039381f3dffd01f1e7c5b9cb7ed4db9e9539c9b58ddb22c5d3889d0bc1f182df09d7eedec109a3f9e9a5039da4f4eb038bfdf8b701f7fcc68d70dbc2e3489edbd125c996a113d9eab90aa8fae705af839702e8a1bf0189b3eb788b9524f5a321d6991693950de9f106de8503adc901eb8d7b933daf21cb210ca30b990add0983038101e701a5694d372321150f0b07050301130ec0010201b800350101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1433,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 132 0xec30200050601b70100050601b101000506019f01000506019901000506019301000506018f0100051e018b02020501020501012c040f07750301292110050200000e83020100000e811f00050601f90100050601ed0100050601d70100050601d10100050601cb0100050601c90100050601b1020100000dad02010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1433,2,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block14 (.nil))
      36 204 0x10930200050601050188011087020212050116130501071215100b011100062201fb0100050601e50100053701d10215083b1414010101012b03020d0c1000057e010fcf020801131507021813020219170f07030110050fcd1700052301c70100050601c30100051d01bd02151d1004170315072a110d010c050fbb020300000fb118000506019d020100000f8b0700050601fd0100050601eb0100050601e10100050601db020100000ed3021a0b0b02042c0908060137060b010e050200000ec702011f00450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_02Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1433,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 136 0xec30200050601b70100050601b101000506019f01000506019b01000506019301000506018f01000522018b021b022e2d03010101010c0d110601030d0402010214050200000e83020100000e812300050601f90100050601ed0100050601d70100050601d10100050601cb0100050601c90100050601b1020100000dad02010900430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1433,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block16 (.nil))
      36 230 0x10930200050601050192011087020a0e141902012f011f0b060909070e1200052601fb0100050601e50100053b01d30204040217021825020205011702071a0d020112050200000fcf02150617020a1f1802021b0f07020a0c0310050fcd3000052901c70100050601c30100052301bd0207040101051232130101010101161403130912050fbb020300000fb31e000506019d020100000f8b0700050601fd0100050601eb0100051b01e302190430110605083408010a050ee1020300000edd020100000ed30215233e05020316021809080203030e050200000ec702013400450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1433,1,false⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block13 (.cons fangEightIntervalAt1373component_02Block15 (.cons fangEightIntervalAt1373component_02Block17 (.nil))))
      20 1462 0x10a5020610022d0201181302031812060a0b04100510a302150405010112060a0e18100107181107090804020101162f000a390110a502190215030c0575081a12061107010e0510a302260302021a011106010e0a1502011811070d0501020102011805043100084b011a040103010d24180809030103300c010111000530012103180e0a170a0d0101131c01020a0b01011200081a010603010101181305167601030e0a1501100b1213000b04d7019f2a8f09861fdcd6c8e28b1384b3f8baed08d3bac2b28306ac91a893cf02f193c0e68101ddbef3d6e77482bccbf934de9bc5b71fd290c3a10ac685c18b08efd8899508c091bdc902fac8838702eadb94c301e391ced1679fa3df4bdb9a9b22b58bf514d387930ae8bacd04f5a6a302f9ca957dee8778cbc365b8dd21e89f21d69914a4f9099cb706e1d30389bd01ec8b75ff389b2097230b9f0199001a01ba01a101000601ba01a72a9709861ff3a095b3b31391f9d9d28508d9cecbd3eb06b0d39df0d702f39a999bf901dedcc2aaaf74d584a2b13583df83ff1fe8d2cf990acdc69ab308f6809ded08c697e78102fcd5b4cf02ecdda2ab01e4b39fc967e8dfe74c918ac322cdcacd14e1dffb0af093e504f8e68b02fbd6ed7ec7cf79a1ab6680f52280a721d69914b3b109a2ff06e6bb038bd501edb375ff38c32097230ba70199001a01bb0191010006039e01ab2a9b09861ffec4fbdc871398dcca9dd108dcd8d0a4df06b2f498df9b02f49dc5b6f501dfaba9d49374fea88dcd3596c0e3a31ff3f3d5950ad1a6c78708f994a89908c99afbdd02fddc8db302eddea99f01e584888556000601e301ac82d722d9e9f914e98caf0af480b10f000501e301fcdd997ef4b379cc9f66a581228cab21d69914bacd09a6a306e8ef038ce101ee8775ff38d72097230bab2a001a01e301890101000016020c0408471e0e050c010c0c000000201403010f0916022d03130103020e24000b04e701ad2a9d0986208497aef0b1139c8e82c3b708de9dd2cd9906b484d696bd02f4df9bc4b301dfd2dda9857592fa839b359ff1d2f51ff9c498930ad396ddb108fadeadaf08cadcc68b02fe9fb9e502ee9eecd901e5acbca356000601bb01b9bee122dff9cf14ece2c90af5f6d70f000501bb01fda0af7f8ae579e1d966b7872292ad21d69914be9b09a7f506ea89038da701eeb175ff38e12097230bad2a001901bb01108502000504e8010bb32aa3098620958ec8adaf13a6a2abb4e908e2ecd9c6c706b7b68ebca302f6a49deced01e0c8f8a7db75d0efe48535bc84a1eb208ab5e18d0ad8e7a0af08ffbcbcf108cfa1a59502ffe9befb02efe0b78701e6a5d8fd57000501be014ce1f2ff22f2a8d114f7e5970afbd9c906c8ce9302fee9f17fcdfb7aa28766ed9922a4b321d69914c98509aceb06edd7038ef901efaf75ff38ff2097230bb33f001a01bf01f9010100000fe302000bbf2aaf098620b6fcfba7ab13bacafd97cd08ec8ae7b9a306be98ff87ef02f9aea2bde101e2b5aea58776ccdba5d935f4a9bfd720ac98f3810ae488a6ab0988f8dbf508d8aae3a90382fdc9a702f2e3cbe301e89892b160000601ee01b2dbbb239786d5158deab30b879fad0f000501ee0181fcf50180d4a77ba2e367d9bd22c8bf21d69914ded909b6d706de8503929d01eb8d75ff39bb2097230bbf2b001a01ee01e201020000140101032e02180906040104180e1704040201011400000015180910052e040130020a0201070201102e000a01c3010bc92ab9098620d398fb8cfd13cbc296d4cb08f3e3f383c506c3ebb29c9902fbf6d1819701e3fab0cdc177b3f4f1df36a39dedf120c8abc1f70aedb995fd0990eaf5e308dff2d78f0385cea7a102f5a69d8501e9e297c7019ae6b2894df687ed23b5d58315a099b50b90eeeb06c8ce930384cce30181c4a17c8e8568b3db22e6c921d69914f0df0de9f106faf50394fb01f2fd7b9339ed2097230bc90b990add0983038101e701a5694d372321150f0b07050301130fcf010101b9001f0101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1429,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2617 0x24301d0b01040101012f0109060301020101010114150008038101b702000caf2b9b098614f0ddfea38909bef0c584a706faf4d4e1830394faecac8d01f2fcf49abb7fa2f9e9a539ecfd98cb22dafea8ad0bc8ffb88f09ddeccd9109ad83a7b9039fa499db038f818d9301f995dc9d71a192d34884f3ed25e0b0f160000901b601b2abc703000501b6018a88db77e0a12599af21ca9516a8e90f000701b601b0ed02000501b6013deb21bf210caf07001a01b601b6010200000ea502000cbd2ba909861588afcca4eb09c9cfe8bfa50782e599b6f90398c5a2eab701f58ffba6a10180b383d0ff3aaebbead12382a3f3970bd68bfbdd09e8eef88309b7ceaffb03a2faa8810392c4e5a901fbafe4e772a1ade95f000501cc018b8fa303000901cc01b8b98503000601cc01a58177e0a125c3bd21ca9516c28b0e000701cc01b4d702000601cc01b121bf210cbd06001a01cc01a4010200001e032c0b220502031812120504040e14000713ff010e9f02000cc12bad0986158f9087938709ccd8e0abc9078585ad86ad0399c8a08ec301f5dec6bbf50180dc98dcab3ac196efe5238dc0f6a30bd9eafce109ec81f1ff09bad1c4d703a480d0d50393c5ec9d01fc80b0b372c5fedd5a000501b30197aa9f03000901b301ba98a903000501b3018bd1d577e0a125cfc121ca9516c9a70f000701b301b5e302000601b301c521bf210cc106001a01b3019e01000602e301c72bb309861599a0dfb8b109d1a6948dff0788b5cabdbb039b8cdc84d501f6d4b79cb3018199f8adad3add9fb7c3239eacbaf50bdfb9bea709f0dea8f909bf96a3e103a5ca8dd3039587b6cb01fcf9a1e572fcf88b55000501b001a9d2d903000901b001bce79f03000601b00194d377e0a125e1c721ca9516d4910e000801b001b501000601b001e321bf210cc706001a01b00197010100000e9502000cc92bb5098609d2ead084910789c5d4a595039bce9ad6db01f6fbdce79d0181aec2f3833ae6ccfa8d23a3fafcbb0be1a8fee909f2a7e5f709c0d7ee8f03a68da1fd0395c7fa8501fda1c7cb738fa0c559000501ad01afe09703000901ad01bdd6f103000601ad01aafd77e0a125e7c921ca9516d7df0e000701ad01b7fb02000501ad013eed21bf200cc907001a01ad019401000602e101cd2bb9098609d5f3c7f0b5078be5e7f4c9039cd197fae701f7caa7fcf10181d7d7feaf3af9a7ffa123af97ffc70be587ffed09f5badff309c3db82eb03a793cad10396c980f901fdf2939773b3f1b94f000501b401bbfb9303000901b401bfb69503000501b4018cd7d177e0a125f3cd21ca9516defb0f000701b401b98702000601b4018121bf200ccd06001a01b4018f01010000010700810e8902000cd32bbf098609dac0fbd2eb078f9685abd7039e95d3f0f901f8c098ddaf018295b7cfb13b95b0c6ff23c083c4990bead6c1b309fa9796ed09c89fe1f503a8dd87cf03988acba701feeb84c973eaeae75d000501ad01cea3cd03000a01ad01858b02000601ad019acf77e0a12685d321ca9516e9e50e000701ad01bad902000601ad019f21bf200cd306001a01ad0188010006048d01d52bc1098609dc85b7c8fd0790a68f93b1039ed792c2ff01f8e7bea8990182aa8295873b9ede89c923c5d285df0becc681f509fbe0d3eb09c9e1aca303a9a09bf90398cb8ee101ff93aaaf73fd93a14f000501b001d4b18b03000901b001c2f4dd03000601b001b0f977e0a1268bd521ca9516edb30e000701b001bb9f02000601b001a921bf200cd506001901b0010e85020005048701ff02000cdb2bc7098609e0d2ebabb30793d6accabf03a09bceb99101f9ddaf88d70182e7e1e6893bbae6d1a723d6bdcab10bf294c3bb0a80bd8ae509cea68bad03aae9d8f7039a8cd98f02808c9be174b48ccf4884f3ed26e6d9c55b000901b001c5c3d303000501b0018df3f777e0a1269ddb21ca9516f89d0f000701b001bcf102000601b001c721bf200cdb06001a01b001fe010005048101f302000ce52bd1098609e8a996fa8d0799a6ddd18103a2e387d3af01fba1eafee90183ced6c2b73be9ca9e9923f2c6928f0bfbc286850a88acbbdb09d5edff9303adb9bec9039ccfaab10281d5d8df758fd6f153000501a701859cfb03000901a701c9f1ed03000501a7018ee3c977e0a126bbe521ca95178aa30f000701a701bfcf02000501a7013ff921bf200ce507001a01a701f201000508f3010cf92be5098607a4c7bfde8503a7f1fa87eb01feaae2eb8d01859cbffb933cc791b7fd24aad7a1cb0c8e9d8b990a988b9dc709e4fde6df03b2d989ed03a1d4ccf50284e8d2db76c6ebb54a000501aa01c2a3e703000901aa01d2cea103000501aa0190c2ed77e0a126f7f921ca9517aeaf0f000701aa01c58b02000601aa01dd21bf1f0cf906001a01aa01db010100000dd502000cff2beb098607a7f7dd959303a9b6b5fdfd01ffa0d3cbcb0185da9fcc953ce399ffdb24bbc2e69d0c93ebccdf0a9ce7d4c109e9c2c5e903b4a2c6eb03a39697a30285e1c48d76fde4e353000501aa01d4cca103000901aa01d59d9703000601aa0185eb77e0a12789ff21ca9517b9990e000701aa01c6dd02000501aa0140fb21bf1f0cff07001a01aa01d401000501aa01d102000d832bef098607aa97f0e4c703aab9b3a28901ffef9ee19f018683b4d7c13cf5f584ef24c6dfe9a90c97cacde30a9ffacebd09ecc5dac503b5a8efbf03a4979e970286b28fd977a2b5d74d000501aa01e0e79d03000901aa01d6fcbb03000601aa01b2bf77e0a127968321ca9517c0b50e000701aa01c7e902000601aa018f21bf1f0d8306001a01aa01d001000501aa01cf02000d852bf1098607aba7facca103aafaf1f48f028096c4ac89018697ff9d973cffa2c7b924ccaeaaef0c99ba8ea50aa1c48bbb09ee87a4f303b5ec83e903a4d7e1d10286dab5bf77b4de914884f3ed27e6f4db550009019e01d7ec8d030005019e0191c8e977e0a1279c8521ca9517c4830f0007019e01c8af020005019e01419921bf1f0d8507001a019e01ce010005019e01b502000d9d2c8909860283ee87ae8101888efde19f3defc4e6b1258fdcbdb70caff494bd0ab4b5e7a30a809aa19b03bc91f7e103aade8b89028abdfb877990c3c9410005019801b096c3030009019801e2a7e503000501980193d4e177e0a127e49d21ca9517efab0f0007019801cef70200060198019121bf1d0d9d06001a019801b4010005019801b102000da12c8d09860188b892eccb3e829febc5259af9c0c30cb3d395c10ab7c8e19f0a839db5f703bd98a0b503abdf91fd028b8ec6d379b594bd3b0005019801bcb1bf03000a019801878902000601980181b577e0a127f0a121ca9517f6c70e000801980183010006019801a521bf1c0da106001a019801b0010200000daf02000da32c8f09860188ccddb2a13e8bcdae8f25a0c882890cb5c2d6830ab9929e9d0a84df80a503bddbb4df03ac9fd5b7028bb6ecb979c7bcf74884f3ed28c2befd13d2e5b50aa5a2eb05e4f6db02e7a0e3019497df77e2e927f6a321ca9517fa950de9f106dbd103d0c901eab97ae742af21bf1c0da30b950add0983038101e701a5694d372321150f0b07050301130dae0102019b003b0101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1429,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block19 (.nil))
      29 2436 0x3f0402292013030102190e150105020203011213000701eb010fcd02000bcf2abb098620d8b4f5acaf13ced2f9cde908f59a88ddc706c4f0fdefa302fcb3adc9ed01e49ee892db77c6ffd98536abf49ceb20cdc5de8d0aef979faf0992a5ddf108e4b7b69903868cc9fb02f6e7e7b301ea87c5fd5b000601ea0182c1ff23bba9d115a3cc970b92d2c90f000601ea018af10181d8fb7cceb368e9ed22f8cf21ca9514fbc90de9f106fec30396cd01f3fb7ae73a8b2097230bcf2a001a01ea010510c70114090730160217011805100201021304100000000a0c01520306030101014003030101011025000a0bfd010bd12abd098620de85a6b2f113d2839784f708f6dec4d3d906c68187d6fd02fcf4ec9bf301e4c68dddc577dbca9edb36b5a1dfb520d3949fd30af186dff10993ef9aef08e5f980c70386cfdea502f7a8aaed01eaafebe357000601c3018ff9a123c1b78f15a7a1890b94c8970f000501c30185cdef0181efa57ce3ed68fbf322fed121ca9514ff970de9f106ffdd03979301f4a57ae73a952097230bd12b001a01c301c901010000010700810fc302000bd52ac1098620e9a688bff513d8e3d1f39308f9e7bcbffd06c8a19ba6b102fdf7e9bfff01e594d8f3997884dfaa8736c7fce4c920deb1a2df0af4e5e0f509978294eb08e8fc95a30387d686f902f8a9b1e101eb80b7af64000601bc01aae7e523cdd28b15aecaed0b98b3b30f000501bc0186d3eb01829bf97d8ee1699fff238ad521ca951586b30de9f107829103989f01f4f97ae73aa92097230bd52b001a01bc01c201000507a2010bdb2ac7098620fa979bd3bb13e2f4aa98bd08feb4f0a2b306cbd1b8ddbf02ffbca5b69101e68ac9d3d778c2befb8936e485aca720ef9ce7b10afab4a2bb099bdecbe508edc0f4ad03899fc3f702f9eafc8f01ebf9a8e157000501bc014ed38dcb23dffac515b9c9c30b9e949d10000501bc01889ce50182def77dcf8f69d691239cdb21ca9515919d0de9f10785df0399f101f5f77ae73ac721bf230bdb2b001a01bc01b701000601bc01e72ad30986219bf9c1fac713f795dae3910987cfd7e79f06d2b1f3cbdb0382c59da2b501e7f6ab94d379bdfe9d8d379c96bbe32190f3f0d50b85d1a5c709a597b9d908f6cab2c1038cb2bdf302fcee90eb01edeb8bc556000601b601a3d9972484cbb915cfc6ef0ba9d5f10f000501b6018baed90183e4f37ecfeb6ac2b523c0e721ca9515a6f10de9f1078cfb039d9501f7f37ae73b8321bf230be72b001a01b601a301010000000bf32adf0986148bb78bade50990eabfac8b06d992aeb9f70385ce958ed901e9e28cd5cf7ab9bdbf9137d4a7cb9f21b2caf9f90b90eea8d309aed0a7cd08ffd3f0d5038fc5b7ef02fff1a5c701efdceea957000501b9014ff4a4e324a99cad15e5c49b0bb597c510000501b9018ec0cd0184eaef7fd0c76baed923e4f321ca9515bcc509e1ab06dbd103a0b91f000601ba01bf21bf220bf306001a01ba018f010100000f8302000bfb2ae709861498f8818a9d0996fcaf84d306ddd2d5d8df0387d48fd6f101eaffa380f77b8be7d5e937f9ddd5c721c98580910b98acaadb09b4f69bc50985da9a8d0391d289970381f3b3af01f0fe85c15a000601ba01aa81eb24c1d2a515f497e30bbcedfd0f000501ba0190ccc50185c4970180a6af6bf6f123fcfb21ca9515cafd09e7f306dbd103a2d120000501ba013be721bf220bfb07001901ba010f8202000505fd01f102000c872af3098614ad99b1d4f109a09796c9bf06e4b390c6fb038add87c39501eceb84c1f37c87a6f7ed38b1eee58321eadc89b50ba3c9ade709beaf89b9098ee3d8a10394e583930384f6c88b01f2efe8a5019aaf8ac550facdb724e6a399168a958f0bc8afd106c6a1e70393deb90186ca930181a78b6ce39524a18721ca9515e0d109f1df06dbd103a5f5018e000601b201a321bf220c8706001a01b201f001000605f8018d2af9098614b7aa89fa9b09a4e4caabf506e7e3adfe89038ca1c3b9a701ede0f5a2b17cc586c8ef38cdf7ace121fbc7ce870ba997efad09c38bc0b30993a8b7ab0396aec0910386b892b901f3e8d9d76ee9e2f94884f3ed24f8cbd35c000901dc01a3c1d503000601dc018d916d99a724b38d21ca9515ebbb09f6d506dbd103a7c717000601dc01c121bf210c8d06001a01dc01e701010000043f0e0e020303012b06040f05010e000000040118130216016a120c0c1805140e26000a078a010c912afd098614be8ac4e8b709a7edc2989906ea83c1cdbd038da4c0ddb301eeafc0b8857cee9bd49b38e0d2b1f52286e4d1930bacf6f0b109c69ebaaf0996abcc870397b4e8e50387b999ad01f4b9a5a36f8eb3ed55000501b50184e6cf03000901b501a5a0f903000601b501b9e56dbdb324bf9121ca9515f2d709f9f906dbd103a8d317000601b501d521bf210c9106001a01b501e1010005049c01d902000c972b83098614c89b9d8de109acbaf5facf06edb3df84cb038ee8fcd3c501efa5b198c37dabfba59d38fcdaf9d32297d095e50bb2c5b1f709cafaf1a9099af0ab910398fea5e30388fae3db01f5b296d56fc5ad9b58000501b501978f8903000901b501a7efef03000501b50187fce377e0a124d19721ca9515fdc10f000701b501aaa502000501b5013cf321bf210c9707001a01b501d8010200000ecd02000c9f2b8b098614d5dc92ea9909b2cce5d39706f1f486a3b30390eef79bdd01f0c2c7c3eb7dfea5bbf539a29183fb22ae8a9bfd0bba83b3ff09d1a0e5a109a0f6d4c9039b8af78b038afcf1c301f6d3aded708ecf835e000501b201afc58103000901b201abaeb703000501b20188d68b77e0a124e99f21ca95168bf90f000701b201acbd02000601b2019b21bf210c9f06001a01b201cc01000502e7010ca32b8f098614dcbccdd8b509b5d5ddbfbb06f49499f2e70391f1f4bfe901f19192d9bf7ea7bac7a139b4ec898f22b9a79f890bbde2b58309d4b3df9d09a3f9e9a5039c919fdf038bfdf8b701f7a3f9b970b39ff755000501b501bbdffd03000901b501ad8ddb03000601b50182df77e0a124f5a321ca951693950e000701b501adc902000601b501af21bf210ca306001a01b501c7010100000ebd02000cab2b97098614e9fdc3b4ed09bbe7cd988306f8d4c191cf0393f7ef888101f2aea984e77ef9e4ddf939daa293b722cfe1a5a10bc5a0b78b09dad9d39509aa8092dd039e9df187038e80869f01f8c590d170fcc1df4884f3ed25d495f513d2e5b50aa5a2eb05b0cca302e7a0e30189dc8777e0a1258dab21ca9516a1cd0de9f106dbd103afe101eab97ae73dd721bf210cab0b950add0983038101e701a5694d372321150f0b07050301130ebc010201b800390101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1429,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 168 0xec90200050601bd0100052701b9021102020101312901020102011811070b08010101010216050eb71c00052101a50100052101a102111a051107210807181807090302010310050e9f020300000e991c0005060197010005060191010005060189020100000e870700050601ff0100050601f30100050601dd0100050601d70100050601d10100050601cf0100050601b70100050601b3020100000db102010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1429,2,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block21 (.nil))
      35 211 0x109302000506018f0201000010830700052101ed0211052b0304181104260604120205020110050feb1600052f01d90100050601d70100055601cf0202060118300e010202010101011702110202030c0504030118050fcd1e00052d01cb0218150318300e0a230101010801020e050200000fc5025a36070a06171a070b0302020c050fc3020300000fb92e00050601a5010005060191020100000f850700050601f10100050601e90100051a01e3021a1022140d080135010213040c050200000edb020100000ecf02011d00450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1429,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 160 0xec90200050601bd0100052101b902040307410b02020202022f01030f060410050eb71600051f01a50100051f01a1020b06123d0e0801150417010a09060e050e9f020300000e991a0005060197010005060191010005060189020100000e870700050601ff0100050601f50100050601dd0100050601d70100050601d10100050601cf0100050601b70100050601b3020100000db102010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_02Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1429,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block23 (.nil))
      35 215 0x109302000506018f0201000010830700052301ed0207051a0a0c020a0e0f04020318170112030412050feb1800052901d90100050601d70100055801cf0235012504030201080f13040302100301020112050fcd1800053501cb021807212d02020201010101010f09150c010f12050200000fc502120c010116021206220a02012b130b0110050fc3020300000fb93600050601a5010005060191020100000f850700050601f30100050601e90100051a01e3020c0e01010a56181d0c0403010c050200000edb020100000ecf02011d00450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1429,1,false⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block20 (.cons fangEightIntervalAt1373component_02Block22 (.cons fangEightIntervalAt1373component_02Block24 (.nil))))
      20 1612 0xd1e019d0100101e0110b90200050601ad02010000109b020109000f0dc9010b992a8509861fc0bac8fcb912f3bcdefdef08cbe1b6e7e106a6bef4ffa502eecb92a2cb01dbf9f1aead739ba2fff334afa7979d1fb5fdf4ab0abcd4d1b908e7e5efa708bbccdebf02f7f7a58d02e999ca9501e1c7c9bb66c3b8d54b97ede92296bdc714c0d8910adeeb8f04f0f6c102f6faa77cfe8d788b956582cb21d69921ca95149a8f0997c106de850387eb01eb8d75ff37fd2097230b99019a001a01bd01b70101000010ab02000b9f2a8b09861fd1abdc8fff12fdcdb7a39908d0aeeaca9706a9ef92b6b302f08fce98dd01dcefe28eeb73d982d0f534cbafdefb1fc6e9b8fd0ac2a392ff08ecc2a6a108c091bdc902f9c0e28b02eadb94c301e2c0baed66fab2834bc093cf22a8e68114cbd6e70ae4cbf904f3c5b702f8c3a17dc18b78cbc365b8dd21e89f21ca9514a4f9099cb706e1d30389bd01ec8b75ff389b2097230b9f01a3001a01bb01aa01000607cb01a72a9309861fe7eda0aa87138b8eacffd108d6c0daa2df06aeafb9d59b02f295c8e0f501de8cf8ba9374abace7cd34f0e5e9a31fdda3bf950ac9e1958708f2e89a9908c697e78102fbcdb3b302ecdda2ab01e3e1d28556000501bb014bf5f0d722c19bf914daaaaf0aeca2b110000501bb01facf997e9ab379a1ab6680f52280a721ca9514b3b109a2ff06e6bb038bd501edb375ff38c32097230ba72a001a01bb019901000602fa01ab2a9709861ff38e82b78b1391eee7eded08d9c9d28f8306b0cfcda4cf02f398c6858101dedbc3cfe774d4c1f2f93583c0eeb71fe8c0c2a10acdc0968b08f5fb949508c99afbdd02fcd3dc8702eddea99f01e4b29dd156000601bf0190df9b22cdb6f514e1d4930af08dcd0f000501bf01fbd5957ec78779cc9f66a581228cab21ca9514bacd09a6a306e8ef038ce101ee8775ff38d72097230bab2a001a01bf01910101000001070081000bad2a9909861ff8deb3bdcd13959f85a4fb08db8e8e859506b1dfd78ca902f3da84d78701df82e99ad174e98cb8cf358ceeb1811fee8f83e70acfafd6cd08f7c4d19308cadcc68b02fd96f0b102ee9eecd901e4dac3b761000601bb019e96bd22d3c4b314e5a9850af2839b0f000501bb01fc98937eddb179e1d966b7872292ad21ca9514be9b09a7f506ea89038da701eeb175ff38e12097230bad2a001a01bb018d01010000000bb32a9f09862089cfc6d193139fafddcaa508dfdbc1e7cb06b58ff4c3b702f59ec0cd9901dff8d9fb8f75a6ec89d135a8f6f8df1ffefac8b90ad4fe989308fca1888d08cfa1a59502fee0adaf02efe0b78701e5d3b4e95d000501da014cc6bca322e5eced14f0a7db0af7e48506c6a1e702fde18d7fa0af7aa28766ed9922a4b321ca9514c98509aceb06edd7038ef901efaf75ff38ff2097230bb33f001901db01108101010000130101020d0c1404181601011412050513020301141b000704bf010feb02000bbf2aab098620abb1ecf89f13b3d18e94f908e8f6a9acb706bbf0afb1d302f8a7b8b9bd01e1e4bbbc8b76a2ababd535e188889b20a0d1d1dd0ae09b9b9f0985d9f68108d8aae3a90381f3a7ab02f2e3cbe301e7c597cd5b000601bc019787ef238abde11586a5870b83a5d90f000501bc0180f3810180a6ab7ba2e367d9bd22c8bf21ca9514ded90de9f106f4f303929d01f1ab7ae739bb2097230bbf2b001a01bc01ea01000502fb010bc92ab5098620c7c3e298e913c4c2a1a8bf08f0ccd4fb9106c1c0e0b89502faeef1d3db01e3a8f7b29d7789a08883368febd58d20bcda99bb0ae9c8dde9098dc9a6f708dff2d78f0384c38cfd02f5a69d8501e98ed4cb57000601bf01da9c9923a981971598cdc10b8cf1df0f000501bf0183c1f7018195fd7c8e8568b3db22e6c921ca9514f0df0de9f106faf50394fb01f2fd7ae739ed2097230bc92b001a01bf01d7010100000fd502000bcb2ab7098620cd94939fab13c7f2bedfcd08f29190f1a306c2d0ea9fef02fbb0b0a5e101e3d09cfd87779deacdd936999997d720c2a8db810aebb89eab098f92e3f508e1b4a1bd038586a1a702f5e6e0bf01e9b6fab1019aaf8ac54de7d3bb23af8ed5159ca2b30b8ee7ad06c6a1e7038484f50181aca77ca3bf68c5e122eccb21ca9514f4ad0de9f106fc8f0395c101f3a77ae739f72097230bcb0b950add0983038101e701a5694d372321150f0b07050301130fd4010201c200250101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1427,1,true⟩],1597,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2481 0x150201010201010118360b02022e03010a060404010116000000131d18170c07020101010118130202150203122d000a0fc0010cbd2ba709861584ccc6c4ed09c7f4a088830781c497c1cf0397fc8ad88101f4e486b4e701809c83adf93aa481c3b722fc80f5a10bd480a78b09e78de39509b7ceaffb03a2afa1870392c4e5a901fb82e0d1728cf1df56000501b60184a5f503000901b601b7bca303000601b6018c8777cae725c3bd21c49316c28b0e000701b601b4d702000601b601b121b9210cbd06001a01b601a7010100000ea302000cc12bab0986158babe6c4b109cafcd1c1ff0783e3f7c1bb0398fef0c0d501f5b2c3c0b30180c59189ad3ab6d99bc323879bf6f50bd7ded2a709eaa094f909bad1c4d703a3b5b1d30393c5ec9d01fbd39de572b1bc8b5f000501b60190bed903000901b601b99b9f03000601b601b8d377cae725cfc121c49316c9a70e000701b601b5e302000601b601c521b9210cc106001a01b601a2010200000e9b02000cc72bb109861595bad6c3d709cfc99bd8f9078793c7c19d039ac3899dd301f6a89f91e5018182e5d2bb3ad2dcdfd5239884b9b30bddac939109eefbdfcf09bf96a3e103a4fecac5039587b6cb01fccbf9c372e8abcd5f000501ad01a2e3ef03000901ad01bbe9d903000501ad018bfbc577cae725e1c721c49316d4910f000801ad01b501000601ad01e321b9210cc706001a01ad019a01000602e101c92bb3098609d18db4b5f70788a3b7c193039b84bc91fd01f6cfbdd7cb018197acc0953adc88cbdb239dd1fa9d0bdf9ba8df09f0c4f8c109c0d7ee8f03a5c1d2eb0395c7fa8501fcf4988d72fad0e34f000501b401a8f0a103000901b401bcd99703000601b40191eb77cae725e7c921c49316d7df0e000701b401b7fb02000501b4013eed21b9200cc907001a01b4019701000902e1019302000ccd2bb7098609d495e5eff3078ac397c0ff039c87a1fad101f79dfae3970181c0ba9bc93aeee0a3e723a8ecfbf10be2f9d3fb09f3d7aaa509c3db82eb03a6c7e3b70396c980f901fdc4d5a1739f9b8f53000501ad01b5898503000901ad01beb89303000501ad018cbeb777cae725f3cd21c49316defb0f000701ad01b98702000601ad018121b9200ccd06001a01ad019201000602e101d32bbd098609d8e2b086ed078df2e7c0e1039dcbbad7cf01f893d6b4c90181fe8ee4d73b8ae3e7f923b9d5beaf0be8c794e509f8b2f4fb09c89fe1f503a890fca903988acba701febdb0ff73d68ad14f000501b401c7ae9b03000a01b40186cd02000601b40181a977cae72685d321c49316e9e50e000701b401bad902000601b4019f21b9200cd306001a01b4018b010008048e010e8902000cd52bbf098609daa6c8e3eb078f82d7c0d7039e8cedcbf901f8baf4faaf018292d5d2b13b948fd3ff23bfa2ff990beab6aab309f9fc8ded09c9e1aca303a8d484cf0398cb8ee101fee5cfc973e8afe754000501ad01cdbacd03000901ad01c1f68b03000601ad0197cf77cae7268bd521c49316edb30e000701ad01bb9f02000601ad01a921b9200cd506001a01ad0188010006048801db2bc5098609def392fae50792b2a7c0b9039fd186a8f701f9b0d0cbe10182d0aa9bbf3bb093989123d08bc1d70bf083eb9d09fed7d8c309cea68bad03aa9d9dc1039a8cd98f01ffdeaba7749f9fa94f000501ad01dfdfe303000901ad01c4c4c503000501ad018ddac177cae7269ddb21c49316f89d0f000701ad01bcf102000601ad01c721b9200cdb06001901ad010e8102000505d9010ce52bcf098609e6c88ecbdb079881d7c08703a29884eec901faf4e9a8df0183b78cc0813bdeeeb4af23ec8f85e90bf9afd7a30a86c5d4fd09d5edff9303acecc6ff039ccfaab10281a7c49974fad99747f7fffb26fe9ddd58000901ae01c8f1fb03000501ae018ec9ff77cae726bbe521c493178aa30f000701ae01bfcf02000501ae013ff921b9200ce507001a01ae01f501010000010700810ddf02000cf92be3098607a3a0b7bfa303a7a681f9ed01fdfd9ae2db018584d189853cbca4eceb24a4968e8d0c8c87afaf0a96a1cdf109e4fde6df03b28b99fb03a1d4ccf50284b9f5fd76b1ccf357000501a701bb99d103000901a701d1cce703000601a701a8fb77cae726f7f921c49317aeaf0e000701a701c58b02000601a701dd21b91f0cf906001a01a701de01020000000cff2be9098607a6d087bf8503a8ea9ad6eb01fef2f6b48d0185c2a5d2933cd8a8b0fd24b4fed0cb0c91d4f0990a9afd98c709e9c2c5e903b3d4b2ed03a39697a30285b2d1db76e8bcb550000501d701cdbee703000901d701d49ba103000501d70190ebed77cae72789ff21c49317b9990f000701d701c6dd02000501d70140fb21b91f0cff07001a01d701d7010100001301012118061503060e00050101012f10040501140000002006121d0d0606122208030201010e19000a069a010d832bed098607a8efe7bef103a9ed80bfbf01ffc1b3bfd90185ebb3adc73ceb80898924c099d29f0c95b39bb50a9e8fcaab09ecc5dac503b4dac3b903a4979e970286838eef778d86e14a000501a701d9d7cb03000901a701d5fa9d03000601a70198b977cae727968321c49317c0b50e000701a701c7e902000601a7018f21b91f0d8306001a01a701d301000601a701852bef098607a9ffd7bee703aaaeb3b3e901ffe8d285bf0185fffa9ba13cf4abf58f24c5e793890c97a2b1830a9fd8e39d09ee87a4f303b59dcbdf03a4d7e1d10286abadb9779fabf747f7fffb27dfe3fd510009019b01d6e9db030005019b0191aedf77cae7279c8521c49317c4830f0007019b01c8af020005019b01419921b91f0d8507001a019b01d1010006019b019d2c8709860283bfc0cb870187f6ccbfd93de4ba85d72589899d810cadd8b4ab0ab2c78df50a809aa19b03bbc2afa703aade8b89028a8e9cb178fae9ff3d0005019501a8f8d5030009019501e1a3c3030006019501baa777cae727e49d21c49317efab0e0007019501cef70200060195019121b91d0d9d06001a019501b7010006019501a12c8b098601889fda9b8d3df791dde32594a49ed50cb1b6dfc70ab5d9bfd90a839db5f703bcc8bff303abdf91fd028aded9c5799fb4ab370005019501b591b903000a01950182bf020006019501e6f377d0e327f0a121c49317f6c70e000801950183010006019501a521b91c0da106001a019501b30100050195010da32c8d09860188b4a188e73e80bdc9e92599f1dfbf0cb3a5f5950ab7a2d8cb0a84df80a503bd8bc89903ac9fd5b7028b86f88f79b1d9c147f7fffb28bb9deb13cfa2f30aa3b6ed05e3f1fd02e6e0b50193fd9977e2e927f6a321c49317fa950de9f106dab703d0c901ea8f7ad142af21b91c0da30b930add0983038101e701a5694d372321150f0b07050301130db10101019200370101000100
      (by decide) ⟨798, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1427,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block26 (.nil))
      28 2256 0xfc702000bd52abf098620e3b5b5dcb313d5a086d18508f89a9aa4eb06c78ad7c5d702fdb3b3b6f901e4ebd287af77ef9ee5b136be99d0ff20d8c2ca990af2ebc3b30995afd4ed08e8fc95a303878ff1cf02f8a9b1e101ead6aac95b000601e6019ce3c323c7a1cd15aae0fb0b96b2e50f000501e601868ded018284cf7d8ee1699fff238ad521c4931586b30de9f107829103989f01f4f97ad13aa921b9230bd52b001a01e601c6010200002202093f15131d0f010109020c00000033030d05080f011818180f09180b0d011026000a0695010bdb2ac5098620f4a3c5db9d13dfaef6d0ab08fce6e4bbe506cabaa7c5b902fef7cc93f701e5e1add8e178acf3aebf36da9d959120e9ab8cd70af8b9849d099a8b9fc308edc0f4ad0388d98ac102f9eafc8f01ebcf86a757000501bb014ec5828d23d9c6e315b5ddd50b9c92cb10000501bb0187d6c30182c7c17dcf8f69d691239cdb21c49315919d0de9f10785df0399f101f5f77ad13ac721b9230bdb2b001a01bb01bb01000601bb012ad109862195ffe5d8f113f3ccd6cef70985fff8e9d906d199c7c4fd0381fffdcdf301e7cce4fbc579a89cc0db3792a49db5218afc91d30b83d485f109a3c2b4ef08f6cab2c1038bebbca502fcee90eb01edc0bde355000601bc0195bfa123fe918f15cbd7890ba7d2970f000501bc018ae7ef0183cda57ecfeb6ac2b523c0e721c49315a6f10de9f1078cfb039d9501f7f37ad13b8321b9230be72b001a01bc01a701010000000bf32add098621b7dc85d6c51487eab6cdc3098f998d97cd06d7f8e7c4c1038588af87ef01e9b89c9ea97aa3c5d2f737caaba5d921accd96cf0b8eef87c509acf9ca9b08ffd3f0d5038efdee8902fff1a5c701efb1f59f5d000501b9014fe5fcb524a2dbbb15e1d0bd0bb391e310000501b9018df99b0184d3897fd0c76baed923e4f321c49315bcc509e1ab06dab703a0b91f000601ba01bf21b9230bf306001a01ba0193010100000f8702000bfb2ae509861495a8f6cccb0995a9f08bc506dcb8a7c49903878dfad99701ead596b5c17af5e189df37efdad5f121c38399f70b96abddfd09b39eade30985da9a8d03918a8fa10381f3b3af01f0d2efc75a000601df019bcfed24bb8d8315f0a1b50bbae6eb0f000501df019084e30185aca10180a6af6bf6f123fcfb21c49315cafd09e7f306dab703a2d120000501df013be721b9220bfb07001901df010f860102000023040c041703010436080b010c000000630c0103050c271b1119181602010e25000a0bcb010c872af1098614a9c6d6cb97099ec384b9b906e397c7c3dd038a96ac939301ecc0cdd8a57bf18a9bfb38a7e1de9521e4d49ef30ba1c6dfd109bcd5c38f098ee3d8a103949cc1850384f6c88b01f2c4a783019a93b6e350ec8d8124dfd7af16869ae90bc6a6b706c58bd10393968f0186b2850181a78b6ce39524a18721c49315e0d109f1df06dab703a5f5018b000601b501a321b9220c8706001a01b501f301000508d801eb02000c8d2af7098614b3d5c6cabd09a38fced0b306e6c797c3bf038bdac4f09101edb6a9a9d77caedee58938c3e5a2a721f5bce1b10ba794a0bb09c1b18de50993a8b7ab0395e5d9f70386b892b901f3bd82e16ed5f5cf58000501b501f1fcc503000901b501a2c8d303000501b50186f4f76d99a724b38d21c49315ebbb09f6d506dab703a7c718000601b501c121b9210c8d06001a01b501ea010200000ee502000c912afb098614bab4e6ca8109a698808aaf06e8e6f7c3ab038cddaad8e501ee84e6b5a37cd7ecc0bd38d6bcfab32280d7e3850baaf2cbd709c4c3bfc90996abcc870396ebeac30387b999ad01f48dbff56efabffb47f7fffb24fe95a966000901b201a4a7cf03000601b201a1c36dbdb324bf9121c49315f2d709f9f906dab703a8d317000601b201d521b9210c9106001a01b201e401000604bc01972b81098614c4c3d6c9a709aae4caa1a906ec96c7c38d038ea1c3b5e301eefac286d57d95c189cb38f2c0bec52291c0a5c30bb0c08cc109c99f8a9f099af0ab910398b583b50388fae3db01f5869bd36fb1afbd54000501b90190babf03000901b901a6f68903000501b90187e4b56df3c524d19721c49315fdc109feef06dab703aaa518000501b9013cf321b9210c9707001a01b901db01010000010700810ed102000c9f2b89098614d28296c8af09b0f5ad95a106f0d687c2e50390a78f878b01f097bc9ded7de7dcc0b33997efeedd22a7f6a8eb0bb7fce2f909cfc3ede709a0f6d4c9039ac1a4cd038afcf1c301f6a795fb6ffac49562000501d101a8ec8703000901d101aab48103000601d101bdcd77cae724e99f21c493168bf90e000701d101acbd02000601d1019b21b9210c9f06001a01d101d0010200001703180414160d060202031e0f01010106090406141a000704a1010ecb02000ca32b8d098614d8e1b6c7f309b3fddecf9d06f2f5e7c2d10391a9f4efdf01f0e5f9a9b97e90ea9be739aac7c6e922b391aabf0bbbdb8e9509d2d69fcb09a3f9e9a5039bc7b599038bfdf8b701f6f7d38f709f8ec159000501b201b584eb03000901b201ac92fd03000501b20188ea9977cae724f5a321c4931693950f000701b201adc902000601b201af21b9210ca306001a01b201ca01000502e7010cab2b95098614e69ff6c6fb09ba8ec1c39506f7b5a7c2a90393afc0c18701f282f3c0d17ee385d2cf39cff6f78122c9c7ade70bc397e4cd09d8fb839309aa8092dd039dd3d6b1038e80869f01f898cdb770e8a39955000501b501cdb6b303000901b501afd0f503000601b501c3b177cae7258dab21c49316a1cd0e000701b501afe102000601b501d721b9210cab06001a01b501bf010100000ebb02000caf2b99098614ecff96c6bf09bd96f2fd9106f9d587c2950394b2a6a9db01f2d1b0cc9d7f8c93ae8339e2cecf8d22d4e2afbb0bc6f68fe909dc8db4f709ad83a7b9039ed9e6fd038f818d9301f8e98acb718cedc547f7fffb25d9cf9713cfa2f30aa3b6ed05b1aff102e6e0b50189effd77cae72599af21c49316a8e90de9f106dab703b0ed01ea8f7ad13deb21b9210caf0b930add0983038101e701a5694d372321150f0b07050301130eba010201b800370101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1427,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 235 0xecd021d040310080e330202022f01010c060710050ecb1700055701c10100050601bb0100051c01a9022103180410040e1c06181b07020d0e050200000ea317000506019b0100050601990100052901950212071810070104140b04040101010119230814000501010118050e9305000523018d020100000e8b021d020202051414042902020219130517010112050e89020300000e832400050601f70100050601df0100050601d90100052601d502060205010111020518180b080101021801180c050202030118050200000dd32100050601b90100050601b5020100000db302010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1427,2,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block28 (.nil))
      35 250 0x10970215010303301206090602041b0e07030c010407011700052201109302010000108702120105010e0a160118010f020601260710080202141e00052001f10100052001dd0212072e0204140f020403120615030d0a0101121500052501db0100050601d30100051f01cf0207010201ab120203012907030e01050101101400051a01c90100051a01bd020734721403020c09040e170c0c050200000fa9150005060195020100000f890700051c01f5021f040e2f050230070204040501020e050200000eed1700050601e70100050601dd020100000ed30216021914121506020203180b06040f0a010212050ed102032000450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1427,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block27 (.nil))
      25 2257 0x10c502000b9529ff09861fafc9b5e8f312e9ac86d8c508c7948385ab06a38ed7c89702ed86d6acb901db8480cdef72ddc3aef134939ecfbf1fa592afd90ab7868ff308e389b8ad08b8c9c9e302f6ade88f02e898c3a101e0ced889668cbfa74aefc8832284958d14b5d9bb0ad98aa504eea7cb02f5b1ad7cbb8f77e0a164debf21ca9521c4931492f309949d06dbd10386df01eab975ff37e92097230b95019e001a01ba01c401020000000b992a8309861fbae895e88f12f08ba6d88908ca9cb4bfa706a5aeb7c88302ee89bc958d01dbd2bdd9bb7386d18aa534a5f6a7cb1fb0adb1ad0abae4bb8f08e69bea9108bbccdebf02f7b3f8db02e999ca9501e19f959d66b189d34b8ab1df2290adf114bd81f70adcf4e904f086c702f6b7917ce7db788b956582cb21d69921c493149a8f0997c106de850387eb01eb8d75ff37fd2097230b9901a0001a01bd01bb0101000010af02000b9f2a8909861fcbd6a5e6f912fa9a96d7af08cee8fed6a106a8de87c7e502efcdd4f28b01dcc899aaed73c4a5d3b334c1f9ebdd1fc195f3eb0ac0b1fbf908eaf7b4e708c091bdc902f8fd91cd02eadb94c301e297f0fb66e7f9954bb2d0a922a2d38714c7fed10ae2d4cf04f2d58102f7ffe77daacd78cbc365b8dd21e89f21c49314a4f9099cb706e1d30389bd01ec8b75ff389b2097230b9f01a3001a01be01ae01020000109f02000ba72a9109861fe293e5e5b11387d8d6d6b708d4f9e1ca9906ad9dc7c7bd02f1d3a0c3b301dde593c2857496c18a9b34e7a99bf51fd7cbf7930ac7eed2b108f19c98af08c697e78102fb89b2e502ecdda2ab01e3b8eba360000501ed014be8a3e122bb84cf14d6cfc90aeaa9d710000501ed01fa8baf7e83e579a1ab6680f52280a721c49314b3b109a2ff06e6bb038bd501edb375ff38c32097230ba72a001a01ed019e010200001f052f15130201010201011e10030d070416000516011c0305180e0701021813140c13020c0b0111000d03a601ab2a9509861fedb2c5e4cd138eb7f6d5fb08d88293849506afbda7c7a902f2d686ac8701deb3d0cdd174bfcee5cf34fa80f4811fe2e6f8e70acbccfdcd08f4aeca9308c99afbdd02fc8fc3b102eddea99f01e489a8b756000601bb01838dbd22c79db314ddf8850aee949b0f000601bb0191937eb0b179cc9f66a581228cab21c49314bacd09a6a306e8ef038ce101ee8775ff38d72097230bab29001a01bb01950100050bc9010bad2a9709861ff381f5e49b1391e7c6d5dd08d9c6abe19306b0cd97c79f02f397b9a0b101dedaef93b774d495d3a93583ace0871fe8b4b9d10acdbc939b08f5f7e38508cadcc68b02fcd2cbd702ee9eecd901e4b1c78157000601eb0190c2ab22cda9e514e1cca30af089bd0f000501eb01fbd4857ec6d779e1d966b7872292ad21c49314be9b09a7f506ea89038da701eeb175ff38e12097230bad2a001a01eb019101010000190516022f010b0602022e0f030802021000000003010102012c030103151304270a14020201122c000b03b001b32a9d09862083f085e385139bf6b6d58308de92f5f88d06b3fce7c78102f4dbd1fdaf01dfd0cae4e97591ea9cb7359fb0a4991ff99cfc8f0ad389d48508fad3addb08cfa1a59502fe9be4c902efe0b78701e5aaa2df56000501be014cb8e0f522dfcefb14ecc8fd0af5e9a306c58bd102fd9cdb7f89c97aa28766ed9922a4b321c49314c98509aceb06edd7038ef901efaf75ff38ff2097230bb33f001901bf01108502000503b101ef02000bbf2aa9098620a5cca5e0d913b09496d3cf08e7ac8aa68106badc87c6c502f7e483b7ab01e1bc8287cd768d93aed335d7b7acbd209aee818b0adea4d5d909848ac38708d8aae3a90381ae96ad02f2e3cbe301e79bda9b5a000601f201899e89238499a71582c2b10b81a8ef0f000501f20180ae8701808fad7ba2e367d9bd22c8bf21c49314ded90de9f106f4f303929d01f1ab7ad139bb2097230bbf2b001a01f201ee010200003924050429031401050302010c00000002030204010103042309010422040203022c22020302040203771d021c32000a06b5010bc92ab3098620c1d995dedf13c182a6d2b908ef8185f6f706c0abb7c69302faab81fcfd01e3809ae4cb76f3f5d395368692c8db20b6f1c59d0ae7d0c1df098bf8bfc108dff2d78f0383fdbfeb02f5a69d8501e8e4f38d57000601bf01cca6af23a2d7a11594e7c70b8af3990f000501bf0182fcc10180feeb7c8e8568b3db22e6c921c49314f0df0de9f106faf50394fb01f2fd7ad139ed2097230bc92b001a01bf01db010100000fd902000bcb2ab5098620c7a8c5dead13c4b1f6d29b08f0c59ed3f506c1bba7c68902faecb4f1a701e3a7b9aab17788bcc0ef368fbeb4e120bcbf86870ae9bfd7ad098dc1d8b308e1b4a1bd0384c0c89102f5e6e0bf01e98d91d760000601bf01d9db9d23a8e3d31598bbe50b8ce8bb0f000501bf0183bfb3018195917ca3bf68c5e122eccb21c49314f4ad0de9f106fc8f0395c101f3a77ad139f72097230bcb2b001a01bf01d8010200000fd102000bcf2ab9098620d2c7a5ddc913cb9196d1df08f3cdd08df106c3db87c5f502fbef9ad9fb01e3f5f6b5fd77b1ca9ca336a2968ced20c7da87db0aed9e82c90990d48a9708e4b7b6990385c6d8dd02f6e7e7b301e9ddceeb60000501f4014df4c4f923b4fcb7159fe4a10b90d2ff10000501f40184c5970181c1dd7cceb368e9ed22f8cf21c49314fbc90de9f106fec30396cd01f3fb7ad13a8b2097230bcf2b001a01f401d001020000181404052204020101012b04031002010101010114000000090c06020118151b050d0302012d110505011230000701c701010700810000000bd12abb098620d896d5dd9713cec0e6d1c108f591e8eaef06c4eaf7c5eb02fcb0cdcea501e49d94fbe377c69189fd36abc1f8f320cda7c8c50aef8d989709929da38908e5f980c7038689e18302f7a8aaed01ea85edb5019a93b6e34e81f9e723bb88e915a3b8bf0b92c8a106c58bd1038588890181d8837ce3ed68fbf322fed121c49314ff970de9f106ffdd03979301f4a57ad13a952097230bd10b930add0983038101e701a5694d372321150f0b07050301130fcd010101c000290101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1427,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 239 0xecd020c0d05010512020c0c2e0101181e0b020202010114050ecb1b00055301c10100050601bb0100052001a902330419180f04021b040d0f010b010101120007018d010ea302000506019d010005060199010005210195021f141b010b02040402011f0c020f0c0110050e931600051d018d020100000e8b02040d065c02010c0e121c01020c050e89020300000e831e00050601f70100051d01e1020515171a021601190b1e07010c050ddf020300000dd91800052001d502020201140a1224050202021918031202010112050200000dd31b00050601b90100050601b5020100000db302010900430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_02Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1427,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block31 (.nil))
      35 244 0x1099020e04041a1618180329070904030101071300054001100100050180011089023a070601121d01180d0701020130090103040503141800051e01f10100051e01dd020c0705010114040a1f04031503390c04101300052201db0100050601d30100051c01cf021a0319022c040d350609040202080e1100051801c90100051801bd020130062f120216050b100a050200000fa9130005060195020100000f890700051e01f50208030601182a1c022f0a04030106010110050200000eed1900050601e70100050601dd020100000ed30204120101120614042d020129070a07040101010114050ed102032200450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block33 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1429,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block25 (.cons fangEightIntervalAt1373component_02Block18 (.cons hcut01 (.cons fangEightIntervalAt1373component_02Block5 (.cons fangEightIntervalAt1373component_02Block3 (.cons fangEightIntervalAt1373component_02Block1 (.cons fangEightIntervalAt1373component_02Block9 (.cons fangEightIntervalAt1373component_02Block7 (.cons fangEightIntervalAt1373component_02Block11 (.nil))))))))))
      19 1275 0x14101817010e2229040101030a0802010113000516014404260702012b020201180f0413060103011213000b04e201a72a9d09862084acc581b5139c9adccdd308dea3b5ddbd06b488f499f102f4e191f4bf01dfd3f192d97593c7bac735a094ec891ff9d9a79f0ad39de2b508fae4a3ab08c697e78102fea1b6b902ecdda2ab01e5add3ef68a0b1e14cb9f1a522e090cb14ecf0ad0af5fdf304fbb99d02fda2ab7f8bb979a1ab6680f52280a721e89f14b3b109a2ff06e6bb038bd501edb375ff38c32097230ba70199001901bb011085010104000605a201a10986208fd7b1d3c113a3819de5a708e1af8dc5a906b6ab89f78d02f5e584c1e301e0a382dad575bd81b5cb35b380d2c5208580b1c30ad78090c108fdfa869f40000505a20102ffa8d7b505000605a201e5fee7d304000601bb01d4f7f122ecb6bf14f4a0d90af9ecc70f000601bb01a99f7fb8b505000905a20121e89f03001805a2011a01bb01fd01000606e201ad2aa309862095ace7fcc713a6b4beb19108e2f4f9b99f06b7bc94e5db02f6a6fde8b501e0cacbbed375d1deb38d35bcb6c5e3208ad3f6d50ad8f1a7c708ffc4f7d942000505a60102ffeca7f305000605a601e6a7b1c504000501ed014ce2bb9722f2c9b914f7f8ef0afbe3f106cc90d502feecd97fcef31b000905a70121e89f03001805a7011a01ee01f90101000004030e0a16020a09160202020118250c1000000002021611092c01010101011810050f0802010101142e000701010504f5010601fa01ad8af7d913b0cea094cf08e7c6bd958106baefb5b1c502f7ece9dcab01e1c1a5eacd768ff5abd335d8d89fbd209bcec68b0adec4ecd90984a5cc873b000604f50181b799ad04000604f501e7a18f9b019bb9adaf4d8b8589238582a7158381b10b81c9ef06cc90d50380b787018092ad25000904f50121e89f03001904f5019f01001901f9011604f5010a1301044519021701020c060102010110000000030c070226063330010c060302020e23000a04be010bab2aa9098620a6c5a49db913b0dce2c4ef08e7cd89f0e106baf4a0eca502f7ef83a5cb01e1c2cee3ad7690cdeaf335d980bc9d209be6d7ab0adeccf2b90984acaea708c99afbdd0381b9ba8d02eddea99f01e7a2bcbb698fd5d54d8bbee923859cc7158391910b81d28f0580dfc10380b9a70180938d79cc9f66a581228cab2280a714bacd09a6a306e8ef038ce101ee8775ff38d72097230bab019b001a01c001ed0101000001070081000bad2aab098620ac9edee28f13b492b8ee8908e99482c9a706bc8692fa8302f8b1abc38d01e1eab3dbbb76a5b9c8a535e2bd89cb20a1be9fad0ae0bfb58f0985f8b09108cadcc68b0381fdbadb02ee9eecd901e7cba39d019cfaf7dd4d998bdf238bb3f11586ebf70b83cae976000501bc0180fd910180a9db79e1d966b7872292ad2280a714be9b09a7f506ea89038da701eeb175ff38e12097230bad2b001a01bc01e901000501bc010bb32ab1098620bdab8eb09113beb3bbe9d708ede8ecd2f906bfbbe9a39d02f9f8a49bd301e2e1e2c3e576e3fce0bb35fef2f1d520b2c4f7b30ae696fd91098adcb5cf08cfa1a5950383c9bcc502efe0b78701e8c5d7c3019dcdf3834dc1f2c1239df9ef1591fca90b89b4f706d0e9ad0382c8cf0180edc57aa28766ed9922a4b32280a714c98509aceb06edd7038ef901efaf75ff38ff2097230bb30ba70add0983038101e701a5694d372321150f0b07050301130fdd010101b9001d0101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1423,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2209 0xea102000cc72bad0986158deec4daa309cc8faaeeed0784cfc1c8e10399afe3cfcf01f5cfeefcc90180d4c09cd73abdd7aff9238bb4b6af0bd991bce509ebb6ccfb09bf96a3e103a3e7c4a9039587b6cb01fbf1a8ff72bf92d15a000501ba0195869b03000901ba01b9eecd03000601ba01c9a9779ff325e1c721b88f16d4910e000801ba01b501000601ba01e321ad210cc706001a01ba01a001020000010700810e9f02000cc92baf098615919cf9ebad09cdd2fd99c30785defdf98f0399f0ff88c101f5f6ffb8a70180e8ffdab93ac6ffeef72390fff5e10bdafffccb09ecff9dd509c0d7ee8f03a4aab4c70395c7fa8501fc99b99172d1b19f63000501ad019b90b503000901ad01badde303000501ad018bdfc7779ff325e7c921b88f16d7df0f000701ad01b7fb02000501ad013eed21ad210cc907001a01ad019e01000608b901cd2bb3098609d0daa1eeef0787fdf6d9eb039af3b5faa501f6c5a0afe3018191fed5fd3ad9d0ecf3239c96f4c50bdedcfc9709f090bf8909c3db82eb03a5b095830396c980f901fce9d9b572f5eebb4f000501ad01a7a4e903000901ad01bcbc8f03000601ad018c83779ff325f3cd21b88f16defb0e000701ad01b98702000601ad018121ad200ccd06001a01ad019901000601ad01d32bb9098609d5a598eef1078bacabeaf5039cb788a4fb01f7bad1e2fd0181cfbd8fa33af5caa9ed23acf9b2db0be4a8bbc909f4eab19709c89fe1f503a6f8e5dd03988acba701fde289eb73accaa54f000501ad01b9c3b703000a01ad0189d102000601ad01cedd779ff32685d321b88f16e9e50e000701ad01bad902000601ad019f21ad200cd306001a01ad019101000601ad01d52bbb098609d6e8eb99c7078cbbe89ba3039cf8a3dded01f7e1e29edb0181e3fccd853afef2e8eb23b2c4f28d0be696fbaf09f6b381f109c9e1aca303a7bbd5fb0398cb8ee101fe8a99fd73bee8f34f000501ad01bfcdd103000901ad01bff8e703000501ad018ce4fb779ff3268bd521b88f16edb30f000701ad01bb9f02000601ad01a921ad200cd506001a01ad018f01000507ac010cdb2bc1098609dbb3e299c9078fea9dacad039ebbf688c301f8d793d1f50182a1bb86ab3b9aeca5e523c3a7b0a30bebe2bae109fb8cf3ff09cea68bad03a984a6d5039a8cd98f01ff82cab373f5c4dd50000501db01d1ec9f03000901db01c2c6a903000501db018da7d5779ff3269ddb21b88f16f89d0f000701db01bcf102000601db01c721ad200cdb06001901db010e87010100000401105153081d42091002040c0000000204020301010101191403125b230105132a0502142b000a04aa010ce52bcb098609e385fdeef70795b7cb9e9303a181ffa4fd01fa9ae5fccb018387f8bb953bc9b6e0db23dfa0ed9d0bf58af9df0a82f887c109d5edff9303abd2d7eb039ccfaab10280cb9b8d74d0dde347de989726f09fa158000901aa01c6f29703000501aa018e96eb779ff326bbe521b88f178aa30f000701aa01bfcf02000501aa013ff921ad200ce507001a01aa01fb010100000de502000cf92bdf098607a0d2a781df03a68e91ddf101fda28ad1f70184d4f3a4e93ca6cbd6c7249793e7910c87dbf7db0a92ceaec509e4fde6df03b0efba9703a1d4ccf50283dcbcc176878fef53000501a701ad85a503000901a701cfc9f303000501a7018ff597779ff326f7f921b88f17aeaf0f000701a701c58b02000601a701dd21ad1f0cf906001a01a701e401020000000cff2be5098607a480dc92e903a7d1e488c701fe97bc8591018592b1de8f3cc2c593c124a7f6a5a70c8da7b78d0a97a8a0d309e9c2c5e903b2b88af103a39697a30284d4ecf776bdebd950000501d301bfa3f303000901d301d297b503000601d301b7f1779ff32789ff21b88f17b9990e000701d301c6dd02000501d30140fb21ad1f0cff07001a01d301dd010100001401160f0f0c0c0f041d180b0d010e0000000d02010111140c0612182e0c0204030627000c049901832be9098607a69fd4f3c503a8d49afaab01fee5dcfccd0185bbb0d9d33cd59691bd24b38da48b0c9184b6d90a9ab9c28709ecc5dac503b3bdebad03a4979e970285a58d9b76e2a8f549000501a701cbb8a703000901a701d3f5e103000601a701e4ad779ff327968321b88f17c0b50e000701a701c7e902000601a7018f21ad1f0d8306001a01a701d901000601a701852beb098607a7af91a3f303a995b6b39d01ff8cedb8ab0185cff097b53cdebed0bb24b8d8e3bd0c92f2f6bf0a9c8292e109ee87a4f303b480dbcb03a4d7e1d10285cd9dad76f4c7c347de989727d1c2c1510009019b01d4e4f7030005019b0190facb779ff3279c8521b88f17c4830f0007019b01c8af020005019b01419921ad1f0d8507001a019b01d701000602e6019d2c8309860282e2b385930187c5e9fccd3dcea4c4a324fbe2dc950ca9a0f4870aaee9db990a809aa19b03baa39eb303aade8b890289aedf8578cfb6eb3d000501cb019abcf903000901cb01df9aff03000601cb0185b377acd727e49d21b88f17efab0e000701cb01cef702000601cb019121ad1d0d9d06001a01cb01bd010100001305180c0c180e040103010118061208040d1200000004194102040128030401100103020102102c000a02bd010da12c8709860283b0d3fccf0187eee8f8913de0f5c29f2586f9daf90cacfdf3d30ab1fafccd0a839db5f703bba8feef03abdf91fd0289feffa978f3f4873e0005019b01a6d1ad030009019b01e0f9ab030006019b01b1ef77d0e327f0a121b88f17f6c70e0008019b0183010006019b01a521ad1d0da106001a019b01b9010005019b010da32c8909860283d7e4b8ad018883a8b5f33dea9e819d258cc59aab0caeecb3b90ab3c3cda70a84df80a503bbebef8d03ac9fd5b7028aa78fbb798692d547de989728acdbc713c89def0a9fdef105e1e8c102e5dfd90193c88d77e2e927f6a321b88f17fa950de9f106d88303d0c901e9bb7aa542af21ad1d0da30b8f0add0983038101e701a5694d372321150f0b07050301130db70101019800310101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1423,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block34 (.nil))
      28 2256 0xfaf02000be72acd0986218a8cad95c513ecbacea6c30982e0baeecd06cee8efb7c10380f5bea4ef01e6f9d8c9a978fcd987f736febfe0d920ff8cd3cf0affd9c6c509a098ab9b08f6cab2c1038addb98902fcee90eb01eceba29f5b000501bf014ef98bb523f19cbb15c3f7bd0ba3cae310000501bf0189da9b01839e897ecfeb6ac2b523c0e721b88f15a6f10de9f1078cfb039d9501f7f37aa53b8321ad230be72b001a01bf01ae010200000f9b02000bf32ad9098621abdcc0c0a91480d18d8cff098bf6a8eed106d5c5d9d9d50383fce2fa9b01e8e4bbafdd79f7d5fac337b6b2dacd21a0d1cffb0b8af0c5a909a9cc8fb708ffd3f0d5038deedabd02fff1a5c701eedc838b60000601e401c9abd92495d9d715d9e9810baf869f0f000501e4018ceab70184a3bd7fd0c76baed923e4f321b88f15bcc509e1ab06d88303a0b91f000601e501bf21ad230bf306001a01e5019a010200001d040201180602280f04020101011602180c01040404160000001c03010d21092503410d0a2a000a07bb010bfb2ae10986148e8ae1d1a7099284f299a906da83cb9b8d038681d0dde301ea80fd9ed57ac9d3f1cb37dbd4d6c521b6ffcdc30b92aac4c109afeed29f0985da9a8d038ffa9bb50381f3b3af01effcc3d30199dc8f9f4ffeebf124ae82bf15e8b4d90bb6d8c706c2dfa5038ef59f0184fcb50180a6af6bf6f123fcfb21b88f15cafd09e7f306d88303a2d1018b000501b5013be721ad220bfb07001901b5010f8d02000504a101fb02000c872aed098614a2a1a0b7e3099b9ae099ad06e0e0b5bda1038988f5b38f01ebebe085897bc4d0e4973893c7d0b921d8c4c9ef0b9dc1c3a509b9a2b6bb098ee3d8a103938bbce90384f6c88b01f1eda4bf6df7bf9158000501b601d2bfdb03000901b6019e898d03000601b60181e96ce39524a18721b88f15e0d109f1df06d88303a5f517000601b601a321ad210c8706001a01b601fa010203000801b6018d2af3098614acacbfeb81099fe5d799af06e48eeaceab038accc7dde501ece191b8a37c828f9dbd38afc18db321e9a788850ba38d82d709bdfca8c90993a8b7ab0394d48dc30386b892b901f2e5d4f56eae9afb54000501b601e4dea903000901b601a0d6cf03000601b601c4c36d99a724b38d21b88f15ebbb09f6d506d88303a7c717000601b601c121ad210c8d06001a01b601f10101000001070081000c912af7098614b389aa8d9509a2ecfbeedb06e6ade3af87038bcefecfc901edafb2afdf7cab8e998138c2928baf21f4be86e90ba6ea82a309c18dc9fd0996abcc870395d9edff0387b999ad01f3b5f5996ed2d89747de989724f0f2dd67000901b501a2b4fb03000501b50186f0ff6dbdb324bf9121b88f15f2d709f9f906d88303a8d318000601b501d521ad210c9106001a01b501eb01000504f901e302000c972afd098614bd94c9c0b309a7b7f2eedd06e9dc98c091038d92d0fa9f01eea4e3e2f97ce8ccd2a738de8bc8a92285a0c4ff0bacb5c1d509c5e7bc8b099af0ab910397a2bed90388fae3db01f4aea5cf6f89b48158000501e0018391ab03000901e001a582bd03000501e00187b3d96df3c524d19721b88f15fdc109feef06d88303aaa518000501e0013cf321ad210c9707001a01e001e20102000015040d0a0618180f04021b11040304060b020101140000000804322c040f0801130401190c2a000b01e4019f2b85098614cace9e84db09adc6bc99b506ee9a8a81c9038f97bedde701efc1a5d1f17dbacac9af3983adc4a1229bcec2c70bb3efc0ed09cc89fef309a0f6d4c90399adffd1038afcf1c301f5cee6976fd2aeb954000501e4019bba9303000901e401a8bf9503000601e4018cd16ebbdd24e99f21b88f168bf90a85b706d88303acbd17000601e4019b21ad210c9f06001a01e401d7010100001a3b0604030e1508020303160c00000002040201020101011817011701481e0a05010101102c0a03182e000a078b010ca32b89098614d1ab88a6ef09b0cde0eee106f0b982e2a5039099f5cfcb01f08fc6c9ad7de3c9c4f33995fec29d22a6e5c1ab0bb7ccc0b909cf9ba0a709a3f9e9a5039ab3e08d038bfdf8b701f69f86bb6ff6ebd555000501b501a7cec703000901b501aa9dc103000501b50188b98d779ff324f5a321b88f1693950f000701b501adc902000601b501af21ad210ca306001a01b501d1010005049c01c702000cab2b91098614dee4dceb9709b6dcaa99b906f4f6f4a3dd03929ee3b39301f1ac88b8a57eb5c7bbfb39bba0be9522bd93bef30bbf86bfd109d5bde38f09aa8092dd039cbfa185038e80869f01f7bfc78370bfe68d58000501b501bff7af03000901b501adda9903000601b5019285779ff3258dab21b88f16a1cd0e000701b501afe102000601b501d721ad210cab06001a01b501c6010200000ec102000caf2b95098614e5c1c78dab09b9e3ceeee506f795ed84b90393a19aa4f701f1faa9afe17edec6b7bf39cdf1bc9122c8aabdd70bc2e3bf9d09d8cf84c309ad83a7b9039dc581c1038f818d9301f88fe7a770e4a3a95e000501b201cc8be303000901b201afb8c503000501b20189bec1779ff32599af21b88f16a8e90f000701b201b0ed02000501b2013deb21ad210caf07001a01b201c001000502e8010cbd2ba3098614fd86bb84f109c4bd8f99bf06ff8293d6fb0396e9dab39501f48c9cd1f37fee82e7ed3a8f8cf58322efbaf9b50bcfe8fde709e3cbb9b909b7ceaffb03a19993930392c4e5a901faa8d8a571e3f9cb47de989725f6d3995d000901b601b5c2df03000501b6018ada93779ff325c3bd21b88f16c28b0f000701b601b4d702000601b601b121ad210cbd06001a01b601ad010100000ea902000cc12ba709861583e3a5a78509c7c4b3eeeb0781a18cb7d70397ec91a4f901f4dabdc9af01809781e3b13aa1ddf2ff22fad1f8990bd3c5fdb309e6dcdaed09bad1c4d703a29ef3cf0393c5ec9d01faf8f8c97288b6e747de98972682e7cd13c89def0a9fdef105b7a18b02e5dfd9018b86cf779ff325cfc121b88f16c9a70de9f106d88303b5e301e9bb7aa53ec521ad210cc10b8f0add0983038101e701a5694d372321150f0b07050301130ea8010201b900350101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1423,1,true⟩],1433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block35 (.nil))
      27 2396 0x10c502000b9929ff09861fafc3afbfbb12e9a8b68cbd08c792afeeb306a38dbcd9bf02ed868ffa9101db83d6afd772ddad9f89349394c8a71fa58cabb10ab7848ebb08e387dfe508bbccdebf02f6ad9ff702e999ca9501e0ceace1668cabcf4aefb9cb22848ec514b5d5c30ad9889d04eea6d302f5b0e57cbaf7788b956582cb21d69921b88f149a8f0997c106de850387eb01eb8d75ff37fd2097230b99019e001a01ba01c401000609ba019f2a8509861fc0abb994ed12f3b3d5bfdb08cbdda6eeb506a6bbf1eac902eec9e2a4e701dbf987e2f1739aebd8af34af8e85a11fb5eee9c70abccfcded08e7e1d1f308c091bdc902f7f5f0d102eadb94c301e1c6dd9766c387b94b97c9dd2296ad9314c0cea50adee5fb04f0f49502f6f8f37cfdd178cbc365b8dd21e89f21b88f14a4f9099cb706e1d30389bd01ec8b75ff389b2097230b9f0199001a01d601b7010100001a0302021b1502011003041918151a021016000804ce01a702000ba72a8d09861fd6e0f0dc851380edaa848308d1ebf0998d06aaf9e3ac8102f0ced088af01dd95c9d1e973ece9cfb734d4b081991fcc9ce78f0ac489cd8508ee8494db08c697e78102fa81b1c902ecdda2ab01e2e79ddf5a000601be01cd89f522aed5fb14cf99fd0ae6b8a30f000501be01f983db7dd6c979a1ab6680f52280a721b88f14b3b109a2ff06e6bb038bd501edb375ff38c32097230ba72a001a01be01a601000501be019f02000bab2a9109861fe1fbccbfd11387ca94a69708d4f394eeb906ad98dc8cdd02f1d186fa9301dde3eac9a57495e8cafb34e780ff951fd7b3e5f30ac7e6ccd108f195b68f08c99afbdd02fb87928502eddea99f01e3b7be835a000601be01e7ea8122baeaaf14d6bfe90aeaa1b70f000601be01898f7e838579cc9f66a581228cab21b88f14bacd09a6a306e8ef038ce101ee8775ff38d72097230bab29001a01be019e01020000109b02000bad2a9309861fe7c8fab1b7138af8c9b7a108d6b6e7998f06aea898bd8b02f292a2b38501de8afb858374aaa888dd34f0a9be931fdcffa5a50ac9d58cb708f2de86e908cadcc68b02fbca82a302ee9eecd901e3dfce9560000501d2014bf59a8722c0f4c914da92df0aec968110000501d201facbe97e99a379e1d966b7872292ad21b88f14be9b09a7f506ea89038da701eeb175ff38e12097230bad2a001a01d2019a0102000001190205132b0202010c1c2111000809b801108f02000bb32a9909861ff8b18486e9139583e8eabf08db81de999106b1d6cdce9502f3d5f4dddb01df80acb89d74e7e6c283358ca2fb8d1fede1e3bb0acfa0cbe908f7b7f8f708cfa1a59502fd92d2fd02efe0b78701e4d7fecb5b000601dc019daa9922d3939714e58bc10af1f3df0f000501dc01fc93f77edbfd7aa28766ed9922a4b321b88f14c98509aceb06edd7038ef901efaf7aa538ff2097230bb32a001901dc01108e01020000190202011818130e0604020219140101010116010101161d000707dc010ff702000bbf2aa50986209a8197b1cd13a99aa7d0fb08e497cc999506b8b3b7f0a902f6dd99b38701e0eb8f9ed175e2e3b4cf35c495f581208fa6dfe70adab7cacd0980ebdd9308d8aae3a90380a3f4b102f2e3cbe301e6c8dfb75b000501bb014cedcabd22f7d0b314fafd850afdaf9b06c2dfa502ffa4937fe1b17ba2e367d9bd22c8bf21b88f14ded90de9f106f4f303929d01f1ab7aa539bb2097230bbf3f001a01bc01f601000604be01c92aaf098620b683fceacb13ba82b1a6ad08ebe9e7eec306be80e5e28f02f9a3a2cfc101e2aee1c9a776c9a0e9b935f2e0aff720aba09ce10ae3e089cb0988d6f0d508dff2d78f0382f2a5c702f5a69d8501e891b09156000601c301b0badb239683b5158d9bd30b86f68d0f000501c30181f1d50180d0c77c8e8568b3db22e6c921b88f14f0df0de9f106faf50394fb01f2fd7aa539ed2097230bc92b001a01c301e3010103000604e2010fe102000bcb2ab1098620bbd1aadcb113bdb0e6b7b708edadba999906bf90a292bd02f9e4be88b301e2d5f2858576dde0a79b35fc88eef520b0ebdc930ae5cec9b1098a9fc1af08e1b4a1bd0383b595e502f5e6e0bf01e8b9c0a35b000601bf01bdeae1239c8dcf1590eec90b88ead70f000501bf0182b4af0180e6e57ca3bf68c5e122eccb21b88f14f4ad0de9f106fc8f0395c101f3a77aa539f72097230bcb2b001a01bf01e0010200000fd902000bcf2ab5098620c6ec86bffd13c48dd0d9cb08f0b4deeec506c1af9af39902fae6f4fa9701e3a492fcc17786dfa2df368ed9ecf120bc82daf70ae9abc8fd098db0e2e308e4b7b6990384baf6a102f6e7e7b301e989e0c760000601bc01d8caed23a8a283159894b50b8cd3eb0f000601bc01b9e3018193a17cceb368e9ed22f8cf21b88f14fbc90de9f106fec30396cd01f3fb7aa53a8b21ad230bcf2a001a01bc01d801020000000bd12ab7098620ccb9b4b1e313c7bc85ead508f1f8b1999b06c2bed7a3c702fba890b38901e3cba3b89f779b9ee0c1369882abef20c1ce9aa90aeb9a88e3098ef9b3bd08e5f980c70384fde6bf02f7a8aaed01e9b1f0d95d000501e6014de5faf323aeac9d159be7ab0b8ec8b510000501e60183fcbd0181a9bf7ce3ed68fbf322fed121b88f14ff970de9f106ffdd03979301f4a57aa53a9521ad230bd12b001a01e601d501010000191b162f050511150f0308040c0000003f060f0a231b18020f0403010c22000701ee01010700810000000bd52abb098620d7d49095af13ce98f08ce908f4ffd5eec706c4ddd084a302fcaac7a4ed01e499c4afdb77c49ddc8536aad3a9eb20cce5998d0aeef788af09928ad4f108e8fc95a3038683c6fb02f8a9b1e101ea8290fd5e000601ea0180daff23bac0d115a38d970b92b1c90f000501ea018581f10181d5fb7d8ee1699fff238ad521b88f1586b30de9f107829103989f01f4f97aa53aa921ad230bd52b001a01ea01cd010100001d04113004060f010305181703120414000514011a070615182f01080d0c0d01011503011011000a01c3010bdb2ac1098620e8bc99eae113d8a48fc08708f9cacceec906c88c8595ad02fdee99cfc301e58ef5e2f57881dc95ab36c6cce6e520ddc7d7a30af4c2c7e10996e4c6ff08edc0f4ad0387cc97d502f9eafc8f01eafac1b30199dc8f9f4ea8eb9123ccdf9f15ae85f90b988fa706c2dfa50386c9ff018298d57dcf8f69d691239cdb21b88f15919d0de9f10785df0399f101f5f77aa53ac721ad230bdb0b8f0add0983038101e701a5694d372321150f0b07050301130fc3010101b9002d0101000100
      (by decide) ⟨716, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1423,2,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 190 0xed3021a12270f090602062a070c010901010113000554010ec90200050601c30100050601af0100050601ab0100050601a301000506019f01000506019b010005060193010005060191020100000e890700051e01fd021509051918101e01011712070d040305101300052001e70100050601df0100051a01db02210e0d14151c1b1b0d0602010c0f00052601d90100050601bf020100000dbb0223120718181201020201151a01030e03040112050200000db902012300430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1423,2,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block37 (.nil))
      35 250 0x10a102000506010501a3011091020302010118100701185c1b0f0820060d1005108f1700051901f90208071815160315020102181816030e050ff71400051f01e50100051f01e302481829020203160215030b0308030e050fe1020300000fdb1a00050601d70100053e01cf020303020301010119171702740201190e09010d040404161900051a01c5020a0e1818300e09010507020201030201010112050200000fb11b000506019d020100000f8f020905102204250502120616020d0c0e050200000efd1d00050601f30100050601ed0100050601e5020100000ed902151605181c1102012c030103100203011005021b00450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1423,1,true⟩],1571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 219 0xed30219071602121e16013a02020201010202030112050200000ec91c00050601c30100050601af0100050601ab0100050601a30100051f01a1021602300d080e07030328070118010e050e9f020300000e9b1a0005060193010005060191020100000e890700052201fd02110501180112062306020203390202040301021500074c01e70100050601df0100051e01db020c0a01253104032d03070a0402020103101300052801d90100050601bf020100000dbb02170203180612180d04040101011713050103140214050200000db902012500430101000100
      (by decide) ⟨785, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_02Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1423,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block39 (.nil))
      35 276 0x10a102000506010501bf0110910215020202012e02120618181501020d04050101011405108f1b00052001f9020402030101020201012d1501961101050b0614000577010ff70200051d01e50100051d01e3020c2f0204020101022a1108070c050fe1020300000fdb1800050601d70100055101d1021a010130180f040203180d091a010e050fcf02040718110105012b010101010e0209170a07070214050400000fc50203220d1207110301010101120615010b0707010114050200000fb14c000506019d020100000f8f020a031f160a101717022102020405020110050200000efd1f00050601f30100050601ed0100050601e5020100000ed902240640021602120f0a0302010c05021700450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1423,1,false⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block36 (.cons fangEightIntervalAt1373component_02Block38 (.cons fangEightIntervalAt1373component_02Block40 (.nil))))
      13 548 0x10d3020401020a08470401240806090701040213001c5d010f0404020b0c02180a0c02110402011812061504141500195f0110d302040303121e290401010b1f070c0109010101120502000010cf1c00050601c70100050601b90201000010a902100306012a050129020203181204010d020305010101160510a7020324000601010e03b60114080119160215010b2715030904060203110005160114052c030c0c0b09020101011824020901011213000702ff01010700810000000b9329f909861f9edba5ea8912df9d96d99f08c2c7b8eeb1069fdf87c8b502ebc2bdcfbb01da8ea4fcbd729feee5e333f79b8bad1f94a9ed9b0ab1b8cf8908deadedd708b787ffb502f4e4cf9d02e7d7ffe701dfd5fcab65d5cfe54ac7a9b921f1eff714aadce10ad3aabf04ebd99102f3e8d77bf89d77cae764ccb921c49321b88f148fa50992cb06dab703869901ea8f75ff37df2097230b9301a1001a01ba01d101000501ba010b9529fb09861fa4a8d3dbef12e2cbcbeaa908c48b8b998706a0eec3f8e302ec83d988ad01dab5b5b89b72b4aea3c53480c3caab1f99f5accd0ab3a78eef08dff6beb108b8c9c9e302f5a7bfbb02e898c3a101dffe8cbd65e7eeb34ad4d9bf21f7fa9114aeafd70ad59f8904ecc8a702f4abb17c8ebb77e0a164debf21ca9521b88f1492f309949d06dbd10386df01eab975ff37e92097230b950b8f0add0983038101e701a5694d372321150f0b070503011310cd010101b7000d0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1409,1,true⟩],1585,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2661 0x40306252906030101012f0d01040202010101011400000011010a03020101010e0a300c0603020111071601110305011831000a179f010cbd2b95098614e2d192e4ff09b8bc9496d106f69b86a1d50392e9b1b29b01f1d8eab7dd7ecd80f2c339c5f4e2cd22c3c687fb0bc197ada909d7a3a7b709b7ceaffb039d8be2bd0392c4e5a901f7edbb8b70d4d58555000501b501c6f1d703000901b501aed9b103000601b501abbd70cab725c3bd218e8116c28b0a9e8506cfcd03b4d717000601b501b12183210cbd06001a01b501c501000504a001c102000cc12b99098614e9a5c180ab09bbbfcc8be506f8b795d5b90393eac483f701f2a6a8e8e17ef5cc9ebf39d8aea59122cecefcd70bc4efd49d09dab0cfc309bad1c4d7039e909ac10393c5ec9d01f8bcf6a770f8e4a958000501b501d2f6e303000901b501b0b5c503000501b50189d7c170eec325cfc1218e8116c9a70aa1a906cfcd03b5e318000601b501c52183210cc106001a01b501c001000504a001b902000cc72b9f098614f3a486a9ad09c084dffbc306fbe1ace38f0395ac9ffec101f39ac6b2a77fb2bda0b939f484c8f722df9cabe10bcab48ecb09df84cbd509bf96a3e1039fd6eec7039587b6cb01f9b48f9171aefb9f58000501b601e4feb503000901b601b2ffe303000601b60199c771a4d525e1c7218e8116d4910aa69f11000501b601b501000601b601e32183210cc706001a01b601b801000804a101000cc92ba1098614f6ce9db78309c1c6bbf68d06fcefb4bd810395ece9a7af01f3c1a5cae97fc6e2f6b739fda1aa9922e4e0e68f0bcca0a28509e0cb9fdb09c0d7ee8f03a0998ac90395c7fa8501f9dbecdf71c182f156000501b501eb80fb03000901b501b3eded03000601b501afc97689dd25e7c9218e8116d7df0e000701b501b7fb02000501b5013eed2183210cc907001a01b501b5010100000eb102000ccd2ba5098614fda2cbd2af09c4c9f3eba106ff8bc3f0e50396edfbf98b01f48ee3fbed7fefaea2b33a8fdaecdd22efe9daeb0bcff8c8f909e3d8c7e709c3db82eb03a19dc2cd0396c980f901faaba7fb71e592954783ecf925f7868766000901b601b5ca8103000501b6018adbcd7689dd25f3cd218e8116defb0f000701b601b98702000601b601812183210ccd06001a01b601b0010200000ea902000cd32bab09861587a190fbb109c98f87daff0782b5dafebb0398afd7f3d501f58381c5b30180ac9fa4ad3aabb190c32380b789f50bd5bd83a709e8acc3f909c89fe1f503a2e496d303988acba701fba2c0e5729ba98b5f000501b401898dd903000901b401b8949f03000601b4019dd37689dd2685d3218e8116e9e50e000701b401bad902000601b4019f2183210cd306001a01b401a801000901b401a702000cd52bad098609cad0e3d5c90783c3e2d8ad0398f0a19cc301f5a9e0ddf50180c0c4faab3ab4cdf1e52385fbc4a30bd7a996e109e9f397ff09c9e1aca303a3a6b2d50398cb8ee101fbca9eb372adb0dd53000501b4018f909f03000901b401b982a903000601b401b3d57689dd268bd5218e8116edb30e000701b401bb9f02000601b401a92183200cd506001a01b401a601000901b4019f02000cdb2bb3098609cf95f7c5a70786edf9e683039ab1fd978d01f69dfea7bb0180fdb5fca53ad0a495cb2396c8f3ad0bdcedd18f09eec7949109cea68bad03a4ed86db039a8cd98f01fcc1b79d72e3c7d353000501b401a197f103000901b401bbccc703000501b4018bf5db7689dd269ddb218e8116f89d0f000701b401bcf102000601b401c72183200cdb06001a01b4019e01000801b4010e9302000ce52bbd098609d6dec3aa99078cb4a0a7bd039cf4ebe3b301f7dfdaa2850181e2f2aa9b3afeb3fbf523b29f97930be68ab2b109f6a8b8af09d5edff9303a7b892e5039ccfaab101fe888ba373bdeded54000501b401bfa4cf03000901b401bff2f903000501b4018ce3e57689dd26bbe5218e81178aa30f000701b401bfcf02000501b4013ff92183200ce507001901b4010e9202000905af01fb02000cf92bd1098609e5efdaf3fd0797c0edaab103a1fac8fbff01fae39297990183adeb86873bdad3c8c923e9cbdedf0bf8c3f4f50a85eb80eb09e4fde6df03acceaaf903a1d4ccf5028195b3af74f2baa14783ecf926fbbe8b5b000901a701c8bfdd03000501a7018ebff97689dd26f7f9218e8117aeaf0f000701a701c58b02000601a701dd2183200cf906001a01a701fa01000507ef010cff2bd70986079aeb84b88703a3bca4f6c901fbd7afe0df0183eadc88813bf6a9ecaf23fa998de90bfe88afa30a8abefcfd09e9c2c5e903ae94feff03a39697a302828ccc9975a8d1974a000501aa018dc5dd03000901aa01cb89fb03000601aa0181ff7689dd2789ff218e8117b9990e000701aa01c6dd02000501aa0140fb21831f0cff07001a01aa01f3010100000def02000d832bdb0986079d8793ebeb03a4bdb7c8a501fca4ee91e3018493a7b3fd3c88e3aef32485a282c50c81e0d6970a8dcca58909ecc5dac503af99b78303a4979e970282dc87b575cce0bb53000501aa0199cae903000901aa01cce68f03000601aa01ae837689dd279683218e8117c0b50e000701aa01c7e902000601aa018f21831f0d8306001a01aa01ee01000502d201ed02000d852bdd0986079e959bc5dd03a4fe80f19301fccbcdaaa50184a7cd89fb3c92809095248ae6bcf30c83cce9d10a8f92f98f09ee87a4f303afdbd38503a4d7e1d1028383e58375dee88d4d000501a8019fcdaf03000901a801cdd49903000501a8018fc4857689dd279c85218e8117c4830f000701a801c8af02000501a801419921831f0d8507001a01a801ec01000902cc01d302000d9d2bf5098603ab84f0dbbb02809cc3d0bd01869b9191e33d80d99fad24cd9bf99b0c99ded3890aa1e2e9d70a809aa19b03b5f6a39d03aade8b890286e0c8ab77b7c3e547000501a401e7ebf703000901a401d7fd9103000601a401cc9d77acd727e49d218e8117efab0e000701a401cef702000601a4019121831e0d9d06001a01a401d2010200000dcf02000da12bf9098603ac8683ad970280ea8281c10186c3dcbddf3d9392e1f124d8a4edf70c9db6f9fd0aa4f091e30a839db5f703b6fadba103abdf91fd0287b083c777dbd3894d000501a801f3f18303000901a801d9d9a503000501a80191f8a177d0e327f0a1218e8117f6c70f000801a8018301000601a801a521831e0da106001a01a801ce01020000010700810dcd02000da32bfb098603acc6ccd685028190e19a830186d88293dd3d9cafc39324dde9a8a50c9fa38db70aa6b6e5e90a84df80a503b7bcf7a303ac9fd5b70287d7e19577eddadb4783ecf927f9f3c9590009019c01dac7af030006019c018ea377e2e927f6a3218e8117fa950e0007019c01d0c9020006019c01af21831e0da306001a019c01cc01020000000dad2c8509860282d2bd94cd0187bdbec1d33dcabfa9bd24f9bfcc8b0ca8bfeed90aae988a870a8ca6f48b03ba8883ad03aee2a6d902899eb59b01989ac4f14783ecf9289880a713afcca10a92eaff05deede102e29d970192fcad78bd872894ad218e81188c9b0de9f106cfcd03d3a701e795798b42e121831d0dad0b810add0983038101e701a5694d372321150f0b07050301130dc10101019f003d0101000100
      (by decide) ⟨792, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1409,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block42 (.nil))
      28 2306 0x10700810feb02000bd52aad098620aebfccdce113b5bfe19e8708e9e2e6b0c906bcbff5dfad02f8cbcce5c301e1fa94bcf576add9fbab35e69da0e520a3deada30ae19fb9e10986c994ff08e8fc95a3038298b1d502f8a9b1e101e7dbb7b35f000601bc019ebd91238ded9f1588a7f90b84ada70f000501bc018197ff0180b2d57d8ee1699fff238ad5218e811586b30de9f107829103989f01f4f9798b3aa92183230bd52b001a01bc01ea01000510fd010bdb2ab3098620bf92c0a18f13bfbea6c78908eea7faa0a706bfea8ced8302fa8da8e08d01e2eeb286bb76eacafda53681f3c4cb20b4abdcad0ae6e3f48f098b9d919108edc0f4ad0383df85db02f9eafc8f01e8d2d09d57000501ee014dc69adf239ff4f1159392f70b8a83e910000501ee0182de910180f4db7dcf8f69d691239cdb218e8115919d0de9f10785df0399f101f5f7798b3ac72183230bdb2b001a01ee01df0101000015030130012b0301190c09020e010102020203011400000074020117021503180a0e0c0c1a110501102e000b01ec01e72abf098620e0b8a7a9eb13d3bbb1998d08f7b2a1ffe306c6bebb88af02fd90e0d5a101e4d6ed99c777e4ad819936b9a08c9720d5c6bac10af1ece8eb0994c589b508f6cab2c10386ecade702fcee90eb01eac181f156000601ec0195d5fb23c4849515a8e8f30b95b0ed0f000501ec0185eab50181f8e77ecfeb6ac2b523c0e7218e8115a6f109d7bf06cfcd039d951f000601ec01832183230be706001a01ec01c9010100001b2f0301100614030101191b06060406100000001f0202011005011a2b020101192407030201122c000a0edc010bf32acb09862181de8eb2c713e7b8bbeb910980bcc9df9f06cd92e9a3db03809498cab501e6bfa8acd378de8f858d36f0ccd3e320f6e198d50afcf5ddc7099ded81d908ffd3f0d50389f9d5f302fff1a5c701ecafb3c557000501bf014ee5919723e893b915bebeef0ba0ddf110000501bf0188f6d90182fcf37fd0c76baed923e4f3218e8115bcc509e1ab06cfcd03a0b91f000601c001bf2183230bf306001a01c001b5010100000fa902000bfb2ad309862197f7a8b8af13f4e198a1e90986c3b9c9c706d1cb888ba3038296bdeded01e7daa58edb79afa5dd853795bfd8eb218cf3828d0b84a6abaf09a487d1f10985da9a8d038c82c5fb0381f3b3af01edcea9fd01989ac4f14f9a8dff24809dd115ccf8970ba8a6c906bac48b038afef10183d4fb0180a6af6bf6f123fcfb218e8115cafd09e7f306cfcd03a2d1019a000501b5013be72183230bfb07001a01b501a8010200000f9502000c872adf09861488dea2f3ed098fcde1a98306d89fb6a6cf038599f5e38101e9c2e0a1e77aa987e0f937cceca0b721ae8de0a10b8fafa08b09adafca95098ee3d8a1038f8fee870384f6c88b01efbcdbd16ced86df5e000501ec01a4acf503000901ec0197bda303000501ec0184d9876ce39524a187218e8115e0d109f1df06cfcd03a5f518000601ec01a32183210c8706001a01ec01940102000017032a02040612090602020202012b05020a07040101160000001603124802010201011009121501020105011232000709f501010700810000000c8d2ae509861492dce89cef099492f598e106dbc9cdb4a50386dbd1ddcb01eab6fdebad7ae5f8e2f337e8c2c49d21bedb8fab0b94f3dab909b283c6a70993a8b7ab0390d6c28d0386b892b901f0b3f4bb6da39dd55c000501b201b6b4c703000901b2019a87c103000601b2019b8d6d99a724b38d218e8115ebbb09f6d506cfcd03a7c717000601b201c12183210c8d06001a01b2018b01000508b8010c912ae909861499b196b89b099796ad8df506dde5dce8890387dce4afa701eb84bc9cb17b8ec48eef37fafc86e121c9e484870b98cc81ad09b590eeb30996abcc870391dafa910387b999ad01f183afd76dc7acf955000501b501c2b9d303000901b5019be3d503000501b50185c7916dbdb324bf91218e8115f2d709f9f906cfcd03a8d318000601b501d52183210c9106001901b5010f85010100000efd02000c972aef098614a3afdbe19d099bdbc0fdd306e18ff3f5df03899ec0a9f101ebf8d9e5f77bcbb590e93896d2aac721dab1b3910b9e90bbdb09b9e4eac5099af0ab910393a1ce970388fae3db01f1fac8c16dfdc3ef5f000501b501d4c1a503000901b5019eadf303000601b50189976df3c524d197218e8115fdc109feef06cfcd03aaa517000501b5013cf32183210c9707001a01b501fc01000501b501f102000c9f2af7098614b0d8b897f509a1e2b0e7fb06e5c892dda7038ba0e5cda901ed93d6c7ff7c9ccbe8e138bbc5afcf21f0c39cc90ba5c189c309bfffbadd09a0f6d4c90395aabe9f038afcf1c301f399bef96ec5e2b758000501b501eccbbd03000901b501a1e69b03000501b50186e19f6ebbdd24e99f218e81168bf90a85b706cfcd03acbd18000601b5019b2183210c9f06001a01b501f001000501b501eb02000ca32afb098614b7ace6b3a109a4e5e8dd8f06e7e4a2918b038ca1f89f8501ede194f9837cc59794dd38cdfef29321fbcc91a50ba999b0b709c38ce2e909a3f9e9a50396aef6a3038bfdf8b701f3e8fa956ee9f1db4783ecf924f8d0c960000901b501a3c2af03000601b5018da36edfe924f5a3218e811693950a88db06cfcd03adc917000601b501af2183210ca306001a01b501ea010200000edf02000cab2b83098614c4d5c2e9f909aaecd8c7b706ec9cc0f8d3038ea49dc2bd01eefc91db8b7d96adecd538f2f1f79b2291ddfadd0bb0c9fe9f09c9a7b38109aa8092dd0398b7e6ab038e80869f01f587f0cd6fb290a35e000501b20190dae103000901b201a6fad703000501b20187e5ab6fa881258dab218e8116a1cd0a8fa306cfcd03afe118000601b201d72183210cab06001a01b201de01020000000caf2b87098614cba9f185a509adf090bccb06eeb8d0acb7038fa5b0949901efc9d08c8f7dbef998d13985abb9df229ce6efb90bb4a2a59309ccb4db8d09ad83a7b90399bc9eaf038f818d9301f5d7abe96fd69fc74783ecf9259cdfed13afcca10a92eaff05a8d6eb02e29d97018891af6fcc8d2599af218e8116a8e90a92c706cfcd03b0ed01e795798b3deb2183210caf0b810add0983038101e701a5694d372321150f0b07050301130ed9010101b500350101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1409,2,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 180 0xee10200050601db0100052001c7021102021506182103050402010f1a1405060112050200000ec31b00050601bb0100050601b70100050601b30100050601ab0100050601a7020100000ea1020718062816010211081503190c050e9f020300000e931e00052301fd0202021908102902020101011404041201190112050dfb020300000df51e00050601f10100050601ef0100050601d30100050601cf0100050601cd020100000dc302010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1409,2,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block44 (.nil))
      35 210 0x10bb0200050601af02010000109702180201012907150c0804030429190201100510950203000010832200050601ff0100050601f70100050601f30100051f01ed021a120611050221080716230e01010e050feb020300000fe11a00053a01cb021b02060112062d03150101012910030102020701141700051801b70223190408240908071815030904060204101300052201ab010005060197020100000f8d02210312310e050302020118270b010e050200000f871d00050601ff0100050601f3020100000eed02010900450101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1409,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block43 (.nil))
      26 2476 0x10fb02000b8f29e709861eeca388e9f312c0fbb8bfc508b4e6d3eeab0695d3e8959702e6f7c6cfb901d7ae90e2ef70e7b3b9f133a3aed4bf1ee282b2d90aa0d690f308d0a097ad08b484ead902f08add8f02e6d6f8f301dceceb8964b1bca749cef98321bb948d1489f2bb0ac291a504e3f0cb02ef90ad7ab08f779ff364a8ad21b88f218e81148889098fa706d88303858d01e9bb75ff37cb2097230b8f019e001a01eb01fa01000510e20102020202010a01b30316261a09010d0605011200000010020101042803052b012e01011801011027000a13b3010b9329eb09861ef7afd5ece712c7cfe6daf108b7ea8be3bf0697eff7c8fb02e7f8d9a19501d7fbcf93f3718ffee5ed33b5e897831eed8ba7b50aa4aeb7e708d3adbfb908b787ffb502f18f959302e7d7ffe701ddbca6a564d5cbcb49e9b7b721c7999914918f8f0ac5f5d104e5ccdf02f094b97adc9377cae764ccb921c493218e81148fa50992cb06dab703869901ea8f75ff37df2097230b93019a001a01ba01f101000610b6019529ed09861efcf5fcaea112caf9fde8c708b9abe7de890698fdffa2ed02e8b9a2ca8301d8a2aeacb571a4a4bbeb33bf84f8a51ef2cfe1e30aa69acba108d4f493bf08b8c9c9e302f1d1b19502e898c3a101dde483f364e7d39d49f6d6d121cd9bdf1494ddb90ac7e7e704e6bae902f0d6bf7af29577e0a164debf21ca95218e811492f309949d06dbd10386df01eab975ff37e92097230b950199001a01bd01ed01000504b501e502000b9929f109861f8882c9b19512d1ceac83f308bcaf9fd39d069b9a8ed6d102e9bab59bdf01d8efecddb971ccefe7e733d1bebae91efdd8d6bf0aa9f2f29508d881bbcb08bbccdebf02f2d5e99902e999ca9501deb3bf8f658be2c14a91958521d9a0eb149bfa8d0acbcc9304e896fd02f1dacb7b9e99788b956582cb21d699218e81149a8f0997c106de850387eb01eb8d75ff37fd2097230b99019d001a01bd01e401000504b601d702000b9f29f709861f98d5bcf5c312dbccf1acf508c0f4b3c2fb069ec4a5e4a702eafc9196a901d9e48aa6ff7289e0e9e133ed94decf1f8ea685c90aafb7acc308dcd5b7dd08c091bdc902f49cbd9f02eadb94c301dfaad7f965c1f9b74ab8f2d321eba8bd14a6e58b0ad1a2d56e000501bb01f3a0dd7be09f78cbc365b8dd21e89f218e8114a4f9099cb706e1d30389bd01ec8b798b389b2097230b9f2a001a01bb01d601020000000ba729ff09861faeeed6fbab12e8f5cde3cd08c6fba3ada306a2fcc4cbef02ecfeb6b9e101daff87898772daf7c1d9349287e3d71fa4b7ef810ab6e7faab08e2f087f508c697e78102f6a5ada702ecdda2ab01e0c9ceb15d000501be014aedefbb2283b2d514b59eb30ad8ebad10000501be01f5a8f57cb8a779a1ab6680f52280a7218e8114b3b109a2ff06e6bb038bd501edb3798b38c32097230ba72a001a01be01c50101000010bd02000bab2a8309861fb9fba3fe9f12efc9fbfef908c9fedba2b706a598d3ffd302edffc98bbd01dbccc5ba8b7383c2edd534a4c1a69b1fafc0e3dd0abac0a19f08e5fdb08108c99afbdd02f7a9e5ab02eddea99f01e19989cd60000601be0188adef228fb7e114bcbb870adccfd90f000601be01ad817ce4ab79cc9f66a581228cab218e8114bacd09a6a306e8ef038ce101ee87798b38d72097230bab29001a01be01bc01000501be01b902000bad2a8509861fbfc1cabfd912f2f4938ccf08cbc0b79d8106a6a6dbd9c502eec092b4ab01dbf3a4d2cd7397e8c3d334adde87bd1fb5859e8b0abcacb4d908e7c4848708cadcc68b02f7ec81ad02ee9eecd901e1c0e79b5a000601be0195cd892295baa714c089b10adec1ef0f000501be01f6ef877cfaad79e1d966b7872292ad218e8114be9b09a7f506ea89038da701eeb1798b38e12097230bad2a001a01be01b8010005039001ad02000bb32a8b09861fd094be848712fcf2d8b5d108d085cb8cdf06a9d0f2e79b02f081eeaef501dce7c29c9373d4d9c5cd34c9b4aba31fc5d2cd950ac1f0ef8708ec98809908cfa1a59502f9b2d5b302efe0b78701e2b880855a000501d2014bbdaad722a7c1f914caf4af0ae498b110000501d201f8b5997dbcb37aa28766ed9922a4b3218e8114c98509aceb06edd7038ef901efaf798b38ff2183230bb32a001a01d201ac01020000120a0c0c2f0115180f0304060c12000707ba01109502000bbf2a9709861ff1baa58ce31390efe387d508d98ff2ec9b06b0a5a182c702f385a6a48901decffdaf9f74cebbc9c13580e0f2ef1fe6edaba90accf9e3e308f5bff8bd08d8aae3a902fcbffdbf02f2e3cbe301e4a6b1d95b000601be018ce5f322cbd19d14e0caab0aefc5b50f000501be01fbc1bd7ec0bf7ba2e367d9bd22c8bf218e8114ded90de9f106f4f303929d01f1ab798b39bb2183230bbf2a001a01be019401020000108102000bc92aa10986208d99e5d48513a1c2d6cc8308e0d8bed18d06b5ebc7c48102f5c894f0af01e091d9a9e975b3f7f7b735aef0d9992082c3cf8f0ad696c58508fda19cdb08dff2d78f02ff8b89c902f5a69d8501e5ed85df60000601be01cf81f522e9ddfb14f2d1fd0af980a30f000601be018bdb7faec97c8e8568b3db22e6c9218e8114f0df0de9f106faf50394fb01f2fd798b39ed2183230bc929001901be011080010200000ffd02000bcb2aa309862092e08c95bf13a4ecedd9d908e29a9acbd706b6f9cf9df302f688de999d01e0b8b8c2ab75c89dcdb535b88dbabb20888889bd0ad882d8bf08fee7f0e108e1b4a1bd02ffcda5cb02f5e6e0bf01e694e3ad61000601bf01dca18f22efe0c114f6a0a70afaf2b90f000501bf01fecde17fc4cb7ca3bf68c5e122eccb218e8114f4ad0de9f106fc8f0395c101f3a7798b39f72183230bcb2a001a01bf01fc0102000001070081000bcf2aa70986209decd998b313abc19bf58508e59dd2c0eb06b995ded1d702f789f0eaf901e185f6f3af75f0e8f9b135cac6fcff209390fe990adbdaffb30981f598ed08e4b7b6990380d1ddcf02f6e7e7b301e6e49ec961000501bb014cf6dfc322fbe5cd14fdbcfb0afed6e506bac48b02ffd1ed7ff0cf7cceb368e9ed22f8cf218e8114fbc90de9f106fec30396cd01f3fb798b3a8b2183230bcf3f001a01bc01f501000501bc010bd12aa9098620a3b2ffd9ed13aeebb382db08e6dfaebbb506baa3e6abc902f7caba93e701e1acd68bf176858ecfaf35d3e3dea12098d5b8c70addc792ed0983bbecf308e5f980c7038193f9d102f7a8aaed01e78bfc9701989ac4f14d83fedd2381e89315818ba50b80c8fb06bac48b038093f3018086d17ce3ed68fbf322fed1218e8114ff970de9f106ffdd03979301f4a5798b3a952183230bd10b810add0983038101e701a5694d372321150f0b07050301130ff1010101b900310101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1409,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 229 0xee10200050601db0100051c01c702080d070a0c1406143421040202080e050200000ec31700050601bb0100050601b70100050601b30100050601ab020100000ea9021b020219150318100401010101301001070112050ea71e00051501a10241163212061f141a02010a050e9f020300000e95021008010317014812171e01010c050e932700051b01fd0209260d2504030418240502010102010110050dfb1600052901f50100050601f10100050601ef0100051d01d50205020113091414151f2907010c050dd3020300000dcf1800050601cd020100000dc302010900430101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_02Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1409,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block47 (.nil))
      35 208 0x10bb0200050601af020100001097020c01171306191501011911040310010302010101140510950203000010832600050601ff0100050601f70100050601f30100051d01ed020a0e161307061a28160213060c050feb020300000fe11800053a01cd020102040718070f02165e1c121e0603030c1300071a01b7020902030b070618121e182105020402010101121500052001ab010005060197020100000f8d02201026180d0b1008090903040c050200000f871b00050601ff0100050601f3020100000eed02010900450101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block46 (.cons fangEightIntervalAt1373component_02Block45 (.cons fangEightIntervalAt1373component_02Block48 (.nil))))
      17 97 0x75601f50204020118112c04051a110709010805021013003c5a0110fd0200052201f302120103010113060e082b35020d02020202020101140502000010ef1d00050601e70100050601d90100050601c70201000010bf020109001f0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1399,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2636 0xed302000cc12b8f098614d6b09df6fd09b2f381fbf306f29089fcff0390fbd5fed101f0ca99ff977e82a5ffc939a3f9ffe722af95fff10bbab1fffb09d1c7fea509bad1c4d7039b97ffb70393c5ec9d01f6db99a17092978f59000501b601b0dd8503000901b601abc49303000501b60188dab770eec325cfc120eff716c9a70aa1a906c9cb03b5e318000601b601c520e5210cc106001a01b601d201020300060e9c01000cc72b95098614e0a5d9e1eb09b7b485f2a506f5b79df5f90392bc81fbb701f1bdcdfda17ebedfd9ff39bfb791d122bfd4a4970bbff1b6dd09d697dd8309bf96a3e1039cdd9f81039587b6cb01f7d1c5e770c7fce956000501b201c2d4a303000a01b2018c8502000601b2019c81759ebb25e1c720eff716d4910aa69f11000501b201b501000601b201e320e5210cc706001a01b201c901000601b201c92b97098614e3cceddae509b8f4b1ef8b06f6c4a4c8f70392fc90cfd901f1e489fccf7ed2f2f89139c8cbc29f22c593daf90bc1dbf3d309d7dcfccd09c0d7ee8f039d9efeef0395c7fa8501f7f8ffa970d9f48754000501b201c8d1ad03000901b201aef9ab03000601b201b1ef759ebb25e7c920eff716d7df0aa710000507aa01b7fb02000501b2013eed20e5210cc907001a01b201c701000601b201cd2b9b098614ea9b95ccd909bbf589e8d706f8deb1eef30393fcadf89d01f2b181fbab7efb99b4b539daf4a3bb22d092c8bd0bc5b0edbf09dae7bbe109c3db82eb039ea2becb0396c980f901f8c7f2ad70fde2c354000501b201d4cbc103000901b201b0d3f703000501b20189ddcb759ebb25f3cd20eff716defb0aab9506c9cb03b98718000601b2018120e5210ccd06001a01b201c1010006039801d32ba1098614f490d1b7c709c0b68ddf8906fc85c5e7ed0395bcd9f58301f3a4b5f9b57fb7d38eeb39f6b1b5a522e0d0ece30bcaf0a4a109dfb79abf09c89fe1f5039fe7de9503988acba701f9be9ef371b3c89d54000501e601e6c2df03000901e601b39be903000601e6019f95759ebb2685d320eff716e9e50ab08b06c9cb03bad917000601e6019f20e5210cd306001a01e601b9010100006f04010103181003051812100005010101181601010c0602010101021c0000000101045b160712050d0d0a1b000a0ffc010cd52ba3098614f7b7e5b0c109c1f6b9dbef06fd92ccbaeb0395fce8c9a501f3caf1f8e37fcbe6acfd39ffc5e5f322e690a3c50bccdae19709e0fcba8909c9e1aca303a0a9be830398cb8ee101f9e5d8b571c5bfbb55000501b301ecbfe903000901b301b4898f03000601b301b583759ebb268bd520eff716edb30ab1dd06c9cb03bb9f17000601b301a920e5210cd506001a01b301b701000601b301db2ba909861581ada19baf09c6b7bdd2a10780b9e0b3e50397bd94c68b01f4bea5f6ed018088a087b33a9b82f7dd22f6cec7eb0bd29a97f909e5cc98e709cea68bad03a1eeddcd039a8cd98f01fadc84fb71fba59546c3a9bf25feb7875d000901ad01b6d18103000501ad018af6cd759ebb269ddb20eff716f89d0ab6d306c9cb03bcf118000601ad01c720e5210cdb06001a01ad01af010005048a010ce52bb3098609cdf999c29f0785fb81d2db0399fdddebb501f5fed1f3d30180ed809e8d3ac8e8eae323928bd9d50bdbaec8c709eda6b6d909d5edff9303a4b7bcf3039ccfaab101fca1a4c572d4f9ab50000501b0019ca8b903000901b001baf3bf03000501b0018be3f3759ebb26bbe520eff7178aa30f000701b001bfcf02000501b0013ff920e5200ce507001a01b001a3010100000e8b02000cf92bc7098609dcfcd1a29b0790fdc490c7039efef0b68901f8ffa9ed9f0182b6c0cbc13ba4b4d0ef23c985fda90bedd7a9e309fcdaf2bd09e4fde6df03a9c8fbbf03a1d4ccf501ffabe3d97488a1d759000501ad01d88b9d03000901ad01c3b8bb03000501ad018dbebf759ebb26f7f920eff717aeaf0f000701ad01c58b02000601ad01dd20e5200cf906001a01ad018a01000505b2010cff2bcd098609e1bdd598cd0794a4d889c103a0bf9cb2ef01f9f2ddeba90182f2faa5f73bbff1e2d923d9c4a1cf0bf396e0c50a81aad19b09e9c2c5e903ab8e9b8903a39697a30280a2909f74be87b150000501ad01ea82bb03000901ad01c680ad03000601ad018089759ebb2789ff20eff717b9990e000701ad01c6dd02000501ad0140fb20e5200cff07001901ad010e8302000605a601832bd1098609e4bead92990796bee5afbd03a1bfb9dbb301fabfd5ea8501839ba0e29b3bd29ac3f523e4c38f930bf6ebdab10a84b590af09ecc5dac503ac91dae503a4979e970280f183a374e1f5ed4f000501ae01f5fccf03000901ae01c7daf903000601ae01abe575c28927968320eff717c0b50e000701ae01c7e902000601ae018f20e5200d8306001a01ae01ff01000906bc01fd02000d852bd309860797cbec82bb03a1ffc8afd501fae691e9b30183afb480ad3bdbaef4c323ea82c5f50bf8d697a70a85faaff909ee87a4f303acd3bad303a4d7e1d1028198bce574f3ed8b46c3a9bf26fbf9d955000901aa01c8c89f03000501aa018ec1d375d48f279c8520eff717c4830f000701aa01c8af02000501aa01419920e51f0d8507001a01aa01fc010200000de302000d9d2beb098607a4e8bbe6a303a880f8a2ed01feb3e1e1db0185a19aea853cc9a3bbeb24abfbd78d0c8ed3f2af0a98b9aaf10a809aa19b03b2e8b8fb03aade8b890284f1eefd76cb83f353000501a101c3d6d103000901a101d2e7e703000601a101c7fb77acd727e49d20eff717efab0e000701a101cef702000601a1019120e51f0d9d06001a01a101e20100050581010da12bef098603a98195cbb101ff80d9e0b70185c9c1a6a93cdbcc9d8724b6fac4d10c92a8ec9b0a9bc3ea850a839db5f703b3ebf8d703abdf91fd0285c0e28176eef2af44000501a101cfd0e503000901a101d4c2b303000501a10190f3d777d0e327f0a120eff717f6c70f000801a1018301000601a101a520e51e0da106001a01a101dd01000601a101a32bf1098603a9c1a49fd301ffa795dfe50185ddd4c4bb3ce4e0cdd524bcb9fbb30c9493a9910a9d8989cf0a84df80a503b4add8c503ac9fd5b70285e89bc37780e9cd43000501a201d5cdef03000901a201d5afd903000601a20189c577e2e927f6a320eff717fa950e000701a201d0c902000601a201af20e51e0da306001a01a201db01010000000dad2bfb098603ac81edc4fd0280e7c1dccb0186c2b4db953d92c6c0db24d7f78d9d0c9da7d9df0aa4e3a7c10a8ca6f48b03b6f6b7eb03aee2a6d90287adbb8d460009019d0127f3bfa1040009019d01d9d297030005019d0191f6eb78bd872894ad20eff7188c9b0f0007019d01d3a7020005019d0142e120e51e0dad07001a019d01d101010000010700810dc502000db92c8709860187bba890813dc9c0e4af24f8f3d5e90ca8a6c7a30aae82e4fd0a95b0b29f03ba80f6ff03b1e5bbb502899a9499019790a28746c3a9bf2897addd139dffd70a89cf8905dee1fb02dfdbb10192f9ff79a9ab28b8b920eff718a1ef0de9f106c9cb03d6cb01e5c3789d439d20e51c0db90af70add0983038101e701a5694d372321150f0b07050301130dc4010201a0003d0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1399,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block50 (.nil))
      29 2113 0xfdf02000be72ab5098620c2d7da81bd13c1ce9cb48b08efa3c78c8506c0c4dee6d902fab6c2aed701e3878e9c8176f7c4b39f3687e4f4b120b7efdfb70ae7facabd098c9bf1a308f6cab2c1038489a5e102fcee90eb01e8ebfd875b000501f0014dced4ad23a3e0c31595b9f50b8b9eab10000501f0018388a3018182e17ecfeb6ac2b523c0e720eff715a6f109d7bf06c9cb039d951f000601f0018320e5230be706001a01f001de010200001b03181821060402011a050e02050a0602010101010116000000160815260a160101090c031601010e0b2f000c01e601f32ac1098620e3dfa1bb8113d5b99489e708f8a5cef8e906c79386d8cd02fdb79aa8a301e4edf6989577f0b7e88b36bedf988520d8eca8830af2f9b8810995bbaedf08ffd3f0d5038793e4f502fff1a5c701ead8d693019790a2874e9dc7b123c7ceff15aafc990b96c18706b4d59d038691df018285f57fd0c76baed923e4f320eff715bcc509e1ab06c9cb03a0b9018f000601e201bf20e5230bf306001a01e201c9010100000205020120201f011602250c0c0000000f0d0301020a0d034502012e02160224000c0da2010bfb2ac9098620f9e4a6b6d913e2d5e3edcf08fea6feec8106cbc7a1a4c502ffb7d4f9ab01e687e695cd78c184e0d336e3b0dabd20eeea838b0afaa3abd9099bd0ad870985da9a8d03899ae4ad0381f3b3af01ebf6bc9b6b9ec9f546c3a9bf23dfc3a763000901b5018dd2e103000501b50182ddad6bf6f123fcfb20eff715cafd09e7f306c9cb03a2d118000501b5013be720e5220bfb07001a01b501bb010100000fa902000c872ad5098613f6c0dbc3ab0987a986d8e506d295c996b90382b8acf2f701e7eece91e179b9f895bf379aaafe91218fe6cbd70b85a2999d09a4efeac3098ee3d8a1038ca5a3c10384f6c88b01ede395a76c8a95a95e000501cd0183b1e303000901cd0192e2c503000501cd0183e0c16ce39524a18720eff715e0d109f1df06c9cb03a5f518000601cd01a320e5210c8706001a01cd01a801020000160208101812060f02020203111f181400090a9b010f9f02000c8d2adb09861480b697ae99098bea8acf9706d5bcdd8fb30383f8d8efdd01e8e2828feb79f6b1eff537b5e88ffb21a0a4effd0b8ae1cfff09a9bfc9a10993a8b7ab038deac38b0386b892b901eed9c1ed6cbffb8359000501b50195a98103000901b50195aab703000601b501a28b6d99a724b38d20eff715ebbb09f6d506c9cb03a7c717000601b501c120e5210c8d06001a01b5019e01000501b5019902000c912adf0986148784bfa08d098eeae2c8e306d7d6eab5af0384f8f698a101e9aefa8ec77a9ed8ac9937c890f19721aba3ddc10b8eb6c9eb09acca88b50996abcc87038eee82e70387b999ad01efa8b4f16ce3e9bf58000501b501a1a39503000901b50197858303000501b50184cde76dbdb324bf9120eff715f2d709f9f906c9cb03a8d318000601b501d520e5210c9106001a01b5019801000501b5018f02000c972ae509861490f9fb8afb0993abe6bf9506dafdfeaea90386b9a2958701eaa2ae8cd17adb9286cf37e3ce838121bbe281e70b93f680cd09b199e793099af0ab910390b3a2b10388fae3db01f09ee1b76d99cf9958000501b501b39ab303000901b50199ccf503000601b5018fb16df3c524d19720eff715fdc109feef06c9cb03aaa517000501b5013cf320e5210c9707001a01b5018e010200000f8302000c9f2aed0986149e96caeee30999ad96b2ad06dfb298faa10388b9dce68f01ebbc9e8a897babdeff9738889fc5b921d1dfdcef0b9b9ff4a509b7aee5bb09a0f6d4c90392baa1e9038afcf1c301f1bcc7bf6de1ac915e000501b501cb8edb03000901b5019d828d03000501b50185e6e96ebbdd24e99f20eff7168bf90a85b706c9cb03acbd18000601b5019b20e5210c9f06001901b5010f82010200000efd02000ca32af1098614a4e4f2e0d7099cadeeabf906e1cca6a09d0389b9fa8ed301ec899688e57bd485bbbb389ac8a6d521dcdecab30b9ef4ee9109bab9a4cf09a3f9e9a50393bde1c5038bfdf8b701f28bbac36e859acd5f000501b201d788ef03000901b2019edcd903000601b20192c56edfe924f5a320eff71693950a88db06c9cb03adc917000601b201af20e5210ca306001a01b201fc01020000000cab2af9098614b281c2c4bf09a2af9e9f9106e680c0ec95038bbab4dfdb01eda386869d7ca4d2b48338bf99e98d21f2dca5bb0ba69ee1e909c0cea2f709aa8092dd0395c4e0fd038e80869f01f3a9a0cb6eccf7c55b000501b201eefd9703000901b201a291f103000501b20186e9fd6fa881258dab20eff716a1cd0a8fa306c9cb03afe118000601b201d720e5210cab06001a01b201f10100050394010caf2afd098614b8cfeab6b309a5aff698dd06e89ace9291038cbad2889f01edeffe84f97cccf8f0a738d1c2caa921fddb92ff0ba9f3dbd509c3d8e28b09ad83a7b90396c8a0d9038f818d9301f3f893cf6ef0e68146c3a9bf24faf7ab5d000901e201a3ecbd03000501e2018795d96fcc8d2599af20eff716a8e90a92c706c9cb03b0ed18000501e2013deb20e5210caf07001a01e201eb0101000023111a0618120103010d0c0f04071102030112000000080e4d0c0603021108120402080d0301102c000a01b9010cbd2b8b098614cfe1f6858909aff2aa82a706eff5fcd783038ffbb8d68d01effda280bb7dd9ffc3a53991d19ecb22a49792ad0bb6dd868f09cebdbf9109b7ceaffb039a94bfdb0392c4e5a901f68ca69d6feea8d346c3a9bf25a4e2f1139dffd70a89cf8905a9e9c702dfdbb10188aedb70cab725c3bd20eff716c28b0a9e8506c9cb03b4d701e5c3789d3eb120e5210cbd0af70add0983038101e701a5694d372321150f0b07050301130ed7010101af00310101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1399,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block51 (.nil))
      28 2690 0xb9329e109861edba2e5eee112b6e1d6dc8708b0959092c90692a0c7c9ad02e5b1dadbc301d6b7b6b6f570a99cc1ab33878cfae51ed187e3a30a9b82cbe108cbbfc2ff08b787ffb502eebfebd502e7d7ffe701dbf38db363fa91dd49a6af9121a8db9f13fee9f90abcaba704e19fa902edc5ff79ecd577cae764ccb921c49320eff7148fa50992cb06dab703869901ea8f789d37df2097230b93019b001a01bd018901010000118502000b9529e309861ee0e4878dd712ba88ead58108b1d5bc8faf0693adce9cab02e5f1e9afe501d6ddf2b6a370bdafdfbd3390a1abb31ed6c79a850a9ced88d708cd84e2c908b8c9c9e302ef81cbc302e898c3a101dc9ac6f5648c88fb49b3c2a721aed8a91482b4ff0abe9be104e28ccf02ee87c97a82c377e0a164debf21ca9520eff71492f309949d06dbd10386df01eab9789d37e92097230b9501a3001901ba011184020006119c019929e709861eebe6c9cbc312c0d792c6f508b4d69488fb0695c7dbc2a702e6f286d8a901d7aaeab4ff70e5d69be133a2ca8ccf1ee1c687c90aa0c282c308d08fa1dd08bbccdebf02f0858b9f02e999ca9501dce9b9f964aff7b749cde8d321bad2bd1489cb8b0ac1fcd504e3e79b02ef8add7aae9f788b956582cb21d69920eff7149a8f0997c106de850387eb01eb8d789d37fd2097230b990199001a01bd01fb01000506bf01ef02000b9f29ed09861efcaaada8a512caccceb1e308b99797ffad0698eeefbba102e8b2b2d58f01d89e9eb38971a28ff69733be879eb91ef284abef0aa681b9a508d4df80bb08c091bdc902f1caaae902eadb94c301dddfe6bf64e5dd9149f5a29521ccc9db1494ac9d0ac7ce836e000501d401f0cfbb7aefe978cbc365b8dd21e89f20eff714a4f9099cb706e1d30389bd01ec8b789d389b20e5230b9f2a001a01d401ee0102000001020103012c19640c0c180f09190e14000701f00110dd02000ba729f509861f92afb2a3fd12d7e99e95cb08bf98c7f2c5069da38a879902eab2eda69701d9b88eb0c171f2dceedf33e2d8e0f11f888286f70aadabacfd08daf3fee308c697e78102f3d1aaa102ecdda2ab01defdccc75b000601ef01a9eeed21e4be8314a2d8b50acf8feb0f000501ef01f2d5e37bc7a179a1ab6680f52280a720eff714b3b109a2ff06e6bb038bd501edb3789d38c320e5230ba72a001a01ef01dc010200000f031306170118150201180e07030d0204020301140000000e04010f091501021305160218151602032e000d04ea01ab29f909861f9db1f4e1e912deb7c687bf08c2999fec91069fbd97ad9502ebb38acedb01da8586af9d729b83ab8333f581c28d1f9380f4bb0ab180a6e908ddfebdf708c99afbdd02f4d4e9fd02eddea99f01dfccbfcb56000601bf01c4959921f0b89714a9eec10ad2f0df0f000501bf01f3d8f77bf2fd79cc9f66a581228cab20eff714bacd09a6a306e8ef038ce101ee87789d38d720e5230bab2a001a01bf01d30101000001070081000bad29fb09861fa2f39680df12e1deda80b908c3d9cbe8f706a0ca9e809302ebf399a2fd01daabc2aecb72af96c99533fe95f2db1f98c0ab9d0ab2eae3df08dfc3ddc108cadcc68b02f596c9eb02ee9eecd901dff3f98d61000601be01d1a8af21f6b5a114adb9c70ad4e1990f000501be01f49ac17c88eb79e1d966b7872292ad20eff714be9b09a7f506ea89038da701eeb1789d38e120e5230bad2a001a01be01cf01000503ab01c302000bb32a8109861fb3b6f9ddc112ebd495eba708c89acfdfa906a3f1b1f98d02edb3c59fe301db9ef6acd572ebd0a3cb3499d384c51fa8fecfc30ab8aa9ac108e493bc9f08cfa1a59502f6dbe9b502efe0b78701e0eaa5d35a000501ed014af8e1f12288acbf14b89ad90adab2c710000501ed01f5df9f7ccab57aa28766ed9922a4b320eff714c98509aceb06edd7038ef901efaf789d38ff20e5230bb32a001a01ed01c20102000003042c1d0f0404190e0602020c010103040412000000441c0e1f0318180e06030102070507010201122e000a0ab0010bbf2a8d09861fd4bec1978512ffbf8dc18308d19cd7cc8d06aabfd9eb8102f0b49d99af01dd85dea8e973e4c3d8b734d0cda8991fc9fb988f0ac3a9888508edb2f9db08d8aae3a902f9e6a8c902f2e3cbe301e2d6fedf57000501be014bc7d4f522ac9afb14cddcfd0ae5d5a310000501be01f8e8db7dcdc97ba2e367d9bd22c8bf20eff714ded90de9f106f4f303929d01f1ab789d39bb20e5230bbf2a001a01be01a901010000109702000bc92a9709861ff084e7b1d3139082f19de508d8deb3bc8b06b080fb89f702f2f4e6bed901dec68aa5cf74c9a3ef9134feb39b9f1fe5b8a9f90accbdb8d308f58d97cd08dff2d78f02fcaf87ef02f5a69d8501e49c9ea960000601be0189b4e322ca8cad14dfd49b0aef87c50f000601be01b0cd7ebaef7c8e8568b3db22e6c920eff714f0df0de9f106faf50394fb01f2fd789d39ed20e5230bc929001a01be019601000501be019302000bcb2a9909861ff5c688d0c91393aa8596df08da9edfb8f106b18e81dcf502f3b4f592fb01deecc6a4fd74ddb78da33587c7cbed1feaf7e0db0acea7f5c908f6d2b79708e1b4a1bd02fcf0e7dd02f5e6e0bf01e4c3d7eb5a000601be0196c7f922d089b714e39fa10af0f7ff0f000501be01fbf2977ed0dd7ca3bf68c5e122eccb20eff714f4ad0de9f106fc8f0395c101f3a7789d39f720e5230bcb2a001a01be019201000501be018b02000bcf2a9d09862080c8cb8eb51399f8ad88d308dd9fb7b2bd06b3a88f82f102f4b592bbbf01dfb9bea3d97585ddc9c73599f0ad891ff5f6ce9f0ad1fcefb508f9dcf6ab08e4b7b69902fdf4a7b902f6e7e7b301e592caef5a000601be01b0eea522dc83cb14eab5ad0af4d8f30f000501be01fcf5ab7efcb97cceb368e9ed22f8cf20eff714fbc90de9f106fec30396cd01f3fb789d3a8b20e5230bcf2a001a01be018a01020000108702000bd12a9f0986208689ecadab139d9fc181cd08dedfe3afa306b4b595d5ef02f4f5a18fe101dfdffaa3877599f0e7d935a384ddd71ffbb685810ad3e7acab08fba295f508e5f980c702feb687a702f7a8aaed01e5ba84b160000601bb01be81bb22e280d514ee80b30af6c9ad0f000501bb01fdb6f57f92a77ce3ed68fbf322fed120eff714ff970de9f106ffdd03979301f4a5789d3a9520e5230bd12a001901bb01108601020000000bd52aa3098620918caeeb9713a3ede8f3c108e1e0bba8ef06b6cfa2fbeb02f5f5beb8a501e0acf2a1e375c297a3fd35b5adbef32086b4f2c50ad7bca69708feacd58908e8fc95a302ffb9c78302f8a9b1e101e688f7b55e000601bb01d8a7e722edfae914f596bf0afaaaa10f000501bb01feba897fbe837d8ee1699fff238ad520eff71586b309c8dd06c9cb03989f1e000601bb01a920e5230bd506001a01bb01ff01000501bb010bdb2aa9098620a1d092c7f913ade3a4deaf08e6a1bf9fa106b9f6b6f4e502f7b5eab58b01e1a0a69fed75fed0feb335d0ead0dd2096f396eb0adcfbdcf90982fcb3e708edc0f4ad0380fee6cd02f9eafc8f01e6ffa3fb019790a2874cffe1a922fff28714fff7d10afffbcf06b4d59d02fffee77fffcd7dcf8f69d691239cdb20eff715919d09cdd306c9cb0399f101e5c3789d3ac720e5230bdb0af70add0983038101e701a5694d372321150f0b07050301130ff3010101b800350101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1399,2,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 194 0xeed0200051c01d90201060e0a16060c060254232e100c0e1100053601d30100050601cb0100050601c90100050601c30100050601bb0100051e01b9020d0f080246011918090404040101010110050200000eb11900050601a501000506018d010005060185020100000e810700052101ff020202010101180c051f0801080741070110050dfd020300000de31c00050601df0100050601dd0100050601d3020100000dc7022801070f092f01140301102018010e050dc502031c00430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1399,2,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block53 (.nil))
      36 184 0x10c50200051a01ad020d08043201160a060a3d09030c05020000109915000506019501000506018d0100050601890201000010810700050601f70100050601e10100053601cb02012e01010f13080501170212060d0a021200061801bd0212030202030e1c06141b01390404020610050200000fab1900052101a1021d0402190f210907010202440501010110050f9f020300000f9b1c0005060191020100000f850700050601ff020100000ef302010900470101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1399,1,true⟩],1583,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 206 0xeed0200051e01d9020c02151e0a0a18020119180906040204101300053a01d30100050601cb0100050601c90100050601c30100050601bb0100052201b9023107121e100102010101010d230a0701051300056d010200000eb10500050601a501000506018d010005060185020100000e810700052101ff020c0d030301111b110b1517160610080110050dfd020300000de31c00050601df0100050601dd0100050601d3020100000dc70271070b0d14041811072b02030c0107010101010114050dc502032200430101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_02Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1399,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block55 (.nil))
      36 200 0x10c50200052001ad02150404010101220d012902270c010a08071300064401109902000506019501000506018d0100050601890201000010810700050601f70100050601e10100054001cb021a0e101811050d020407181105010a070801121500052001bd020c0605010b25190f040101010101181005020a040404030118050200000fab2100052101a102120702021506181305170c0d1701180110050f9f020300000f9b1c0005060191020100000f850700050601ff020100000ef302010900470101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block52 (.cons fangEightIntervalAt1373component_02Block54 (.nil)))
      19 460 0x11b702000506019501000506018d0201000011870700050601ff0100050601f10201000010df02031d151c1603180e1308020302010e0510dd0203000010d502061702110617020809020202310904020208120502000010d102013c001701010c02fd010b8129cf09861ea9d7bad8bb129981a39bbd08a2d284afb30688ab8bdebf02e0f0d6e59101d3dd9abcd76ef3efb28932b4d5c5a71e9fccf6b10a8ac4a7bb08bdd0a6e508a9b9e29702e9f08cf702e393a0dd01d99087e162d8e0cf48b082cb20f2f5c513dec6c30aabb79d04d9c7d302e8f7e578a7f77689dd63aa83218e8120eff713eee70983e906cfcd0381a301e79575ff37852097230b81019a001a01ba01b501000501ba010b8f29dd09861ed0a0a3b0f512b093aeea9308ad94b898fd069086baa3b102e4b1bdb2ff01d5eabeb8997080f6858732f4e499c91ec688f5df0a97add1f508c8b583eb08b484ead902edbcabf902e6d6f8f301dba49aaf63d6a3a1498c88e5219ce18b13f7d3ed0ab8cab304dfc4dd02ecc2eb79c0f9779ff364a8ad21b88f20eff7148889098fa706d88303858d01e9bb789d37cb2097230b8f0af70add0983038101e701a5694d372321150f0b07050301131193010101b7000b0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block58 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1401,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block49 (.cons fangEightIntervalAt1373component_02Block41 (.cons (fangEightIntervalAt1373component_02Block33 hcut01) (.cons fangEightIntervalAt1373component_02Block30 (.cons fangEightIntervalAt1373component_02Block29 (.cons fangEightIntervalAt1373component_02Block32 (.nil)))))))
      17 33 0x26260110c70200050601bd0100050601b10201000010a1020109001f0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1381,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2048 0x12b06100216030101020130030c090110000000010203021818051305010d350b0a02021025000a0faf010cdb2b97098614dee0988c8d09b6daa29ce306f4f5b2d9af03929e8bb4a101f1abd3d2c77eb5abe89939bb93f59722bd8bf9c10bbf83fdeb09d5bbd4b509cea68bad039cbec6e7039a8cd98f01f7bf90f170bfcdbf55000501b501bfef9503000901b501add98303000601b50191e773ddb1269ddb20b9e516f89d0ab6d31100050f9901f101000601b501c720af210cdb06001a01b501cf01000502e201c302000ce52ba1098614ef88dfaeb309be8fcea0dd06faadcaba910394dac4e09f01f2e9c2ecf97f98e688a739e8aeb2a922d89beaff0bc889a3d509dd899a8b09d5edff93039f8388d9039ccfaab101f981ebcf71988e8145cf96bd25ddafab60000901ad01b1f4bd03000501ad0189fdd973ddb126bbe520b9e5178aa30abeed06bee103bfcf18000501ad013ff920af210ce507001a01ad01c201000502dd010cf92bb5098609ccfaa6a8d107859df9fbd50399d3b7b89b01f5e5a1a1dd0180dfdac8c33ac2e3accd238ebbcdfb0bda93efa909eca4a5b709e4fde6df03a48c8cbd03a1d4ccf501fc87a18b72c98f8550000501b00198afd703000901b001baabb103000501b0018bd5bd74e7eb26f7f920b9e517aeaf0acfa106bee103c58b18000601b001dd20af200cf906001a01b001a9010100000ea302000cff2bbb098609d1b3f3f7e70788bfd582c3039b91a6d2cd01f6d79797fb01819bb0dbe53addf39e8b239ededeed0bdfca9fcf09f0ecb5d109e9c2c5e903a5cee79b03a39697a301fcfc8add72fe9c9359000501ad01aa89b103000901ad01bcef8703000601ad01969b759dfd2789ff20b9e517b9990ad49706bee103c6dd17000501ad0140fb20af200cff07001a01ad01a201000606e901832bbf098609d4afd2accb078ad691dcb7039c8ff0e49901f7a390bc8f0181c394e8d13aeffde9df23a9cbbfb90be399959309f3f1eb8d09ecc5dac503a6d0ceaf03a4979e9701fdc9fbe973a1cfc74f000501ad01b5efed03000901ad01bec6eb03000601ad01c1af75c28927968320b9e517c0b50ad7bb06bee103c7e917000601ad018f20af200d8306001a01ad019d01000601ad01852bc1098609d5edc1c6fd078be1b089b1039ccf95ecff01f7c98d8e990181d786ef873af9838fc923af81efdf0be580cff509f5b4c5eb09ee87a4f303a791c1f903a4d7e1d101fdf0f4af73b3a9a145cf96bd26bbe38b57000901a701bfb2dd03000501a7018cd6f975d48f279c8520b9e517c4830ad98d06bee103c8af18000501a701419920af200d8507001901a7010e9b02000605b7019d2bd909860798e89ca4e903a2c6d2d6c701fb90e4e7910183c5dfbc8f3be5c2d5c123f08eb3a70bfada918d0a87d586d30a809aa19b03ad9cacf103aade8b890281c49af77587ddd949000501be0182c9f303000901be01c9c1b503000501be018ed9f177acd727e49d20b9e517efab0f000701be01cef702000601be019120af1f0d9d06001a01be01ff0101000015010119043f042a060115040c12000805d701fb02000da12bdd0986079afed8fedd03a3c59ce89301fbdcde8ba50183edc3c8fb3bf7cda19523fafb93f30bfea986d10a8adabc8f0a839db5f703ae9e948503abdf91fd0282928c8375ab918d4d000501aa018eb0af03000901aa01cb999903000601aa01858577d0e327f0a120b9e517f6c70e000801aa018301000601aa01a520af1f0da106001a01aa01fa010200000df902000da32bdf0986079c89f7abd703a484c1f0f901fc82daddaf018481b5cfb13c80d2c6ff2480b1c4990c8090c1b30a8c9d96ed0a84df80a503aedf87cf03ac9fd5b70282b984c975bceae753000501a80194a3cd03000901a801cc858b03000501a8018f9acf77e2e927f6a320b9e517fa950f000701a801d0c902000601a801af20af1f0da306001a01a801f801000505b7010dad2be9098607a1c28f8cb903a6c0fb9cf701fdc0c9f7e10184e4efefbf3caded8491249bc1b5d70c8995e79d0a93eadcc30a8ca6f48b03b1a3c9c103aee2a6d90283fbdfa746000a01a201b1e3e303000901a201d0a0c503000501a2019086c178bd872894ad20b9e5188c9b0de9f106bee103d3a718000501a20142e120af1f0dad07001a01a201ed01010000000db92bf5098603a9bcd9d1db01ffa4b5e49d0185dc9c96833ce48ce78d24bc87d7bb0c9482c7e90a9cfafcf70a95b0b29f03b4a8fefd03b1e5bbb50285e5b2cb46000a01d401d5979703000901d401d5a7f103000601d40187fd79a9ab28b8b920b9e518a1ef0df49906bee103d6cb17000501d401439d20af1e0db907001a01d401e101010000040104010103010101180136120f09460101065a160101011800000001050117011e1210082b03020a06030202021234000a02bc010dbb2bf7098601ffcab2b6a70185f08e9cb93ced928cf724c1be87e10c95ea82cb0a9ebdd7d50a96f1fccd03b4e9f2c703b2a5feef02868cab913a000a019901db8ab5030009019901d693e3030005019901919dc779bbb128bebb20b9e518a5bd0b85b306bee103bc9b1800090199011d0dbb03001a019901df010100000dd502000dc52c8109860186d3c8bcc73d9aacca8924dccdf99f0c9eefa8b50aa68b9dab0a9eb9f0b303b7aeb4b903b4e8d0910287cf85ef019597b09545cf96bd27f8cacb12fea98509f9839b05daaf9d02db9893019289b97a95cf28dcc520b9e518b7c30b8dcd06bee103bee501e2c976d735f920af1c0dc50ae50add0983038101e701a5694d372321150f0b07050301130dd40102019c002f0101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1381,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block59 (.nil))
      25 1973 0xc9f2adb098613fcececbea9098a9a9a858706d4a4a494e30383b3b3acad01e8b8b8b49b79e0cea7c537abf586ab219aacd0cd0b88e49aef09a7eab2b109a0f6d4c9038da3bbbb038afcf1c301eeaef0bd6caccab356000501e2018eee9103000901e20194b4a703000601e2018abb6ebbdd24e99f20b9e5168bf90a85b706bee103acbd17000601e2019b20af210c9f06001a01e201a5010100001d01180e0901101a0d00050df4011719030c0a120000001404010302260a0e09010f05021a300119000c06c501a32adf09861483b0a2cc85098d95f8b9eb06d6bae0eed70384b1fdbdf901e984b1d8af7a88b2b4b137bdffd1ff21a599b1990b8cb390b309aaefe7ed09a3f9e9a5038ea5a2cf038bfdf8b701eefce1c96ccffde754000501b2019ad4cd03000901b201968c8b03000501b20184b5cf6edfe924f5a320b9e51693950a88db06bee103adc918000601b201af20af210ca306001a01b2019f0100050e83010cab2ae709861490b78ee7bd09938db5a3b306dae7daa2bf0386af91e19101ea9ca4a0d77ad7face8937e294e9a721baf2f2b10b93d0fbbb09b0fad2e509aa8092dd0390a8f0f7038e80869f01f098c3e16d96e4cf55000501de01b2a1c503000901de0199bbd303000601de018bf76fa881258dab20b9e516a1cd0a8fa306bee103afe117000601de01d720af210cab06001a01de0193010100000403291f601303022b07111000050ade01100000000411041c15150135050b030201030e13000b03b501af2aeb09861496fac4f59909968993d89706dcfe96fcb30387addbf2dd01eae89dc4eb7affdedaf537f49fb4fb21c5dfd2fd0b979ff0ff09b48088a109ad83a7b90391aad88b038f818d9301f0e6b4ed6dba988354000501d301be888103000901d3019b93b703000501d30185b78b6fcc8d2599af20b9e516a8e90a92c706bee103b0ed18000501d3013deb20af210caf07001901d3010f8d0101000003030301010201011835120105590101100730301a000a09a1010ef902000cbd2af9098614ade6c2a59b09a0ba9e90f506e4ccebb789038ae8dfb0a701ecf28683b17c8afd87ef38b3c4bde121ebdca5870ba3f48cad09bed383b309b7ceaffb0394f181910392c4e5a901f2f780d76eb68bf959000501e201e7aed303000901e201a186d503000601e201ce9173ddb125c3bd20b9e516c28b0a9e8506bee103b4d717000601e201b120af210cbd06001a01e201f8010200001b040211022018110202190217110104030112000000011c47030201180f07010d0403020202102c000b07be01c12afd098614b4a9f8b2f709a3b5fcc5d906e6e3a890fd038be7a9c1f301edbdffa7c57cb2e194db38c5cf89b521f6c985d30ba7c381f109c1d8b8ef09bad1c4d70395f2e8a50393c5ec9d01f3c4f1e36ed9bfad45cf96bd24f3958f5c000901b501a2deb903000501b50186f9a573ddb125cfc120b9e516c9a70aa1a906bee103b5e318000601b501c520af210cc106001a01b501f3010100000eeb02000cc72b83098614be8f89c7c109a7efca94ef06ea858397eb038da598dca501eeaff59de37ceeb7a7fd38e0defaf32286ec96c50bacf9b29709c6a0c98909bf96a3e10397b5c383039587b6cb01f4b9dbb56f8eccbb5e000501b50184eee903000901b501a5a28f03000601b501ba8373ddb125e1c720b9e516d4910aa69f11000501b501b501000601b501e320af210cc706001a01b501ea01000501b501e902000cc92b85098614c1b0e4ceaf09a9adb9afa106eb90a1c4e5038de4bde58b01eed5f1efed7d82a9aeb338e9e4a0dd228ca2c6eb0baee0ecf909c7e3a3e709c0d7ee8f0397f6b6cd0395c7fa8501f4e0d3fb6fa0a69558000501b5018ae28703000901b501a68e8103000601b501cfcd73ddb125e7c920b9e516d7df0aa7f106bee103b7fb17000501b5013eed20af210cc907001a01b501e801000501b501e302000ccd2b89098614c7f49adc8b09aca997e48506eda6de9ed9038ee387f6d701efa1eb94817daa8dbb9f38fbeeecb122978fa7b70bb2afe2bd09cae8d9a309c3db82eb0398f89de10396c980f901f5aec5876fc3d9c958000501b50196c8c303000901b501a7e5e503000501b50187fae173ddb125f3cd20b9e516defb0aab9506bee103b98718000601b5018120af210ccd06001a01b501e2010200000edb02000cd32b8f098614d1d9abf0d509b0e2e5b39b06f0c8b9a5c70390a0f7918901f093e18a9f7de5e3cec13996feddef22a7b2b8a90bb7e692e309cfb0e9bd09c89fe1f5039abaf8bf03988acba701f6a3aed96ff8e6d75e000501ea01a8a29d03000901ea01aaa9bb03000601ea01bbbf73ddb12685d320b9e516e9e50ab08b06bee103bad917000601ea019f20af210cd306001a01ea01da010200000501020101010118151b601302111c030612030114000000120a0201030101130512062b053c062c00060101011602000a01b9010cd52b91098614d4fb86f7c309b2a0d4cdcd06f1d3d7d2c10390e09c99ef01f0b9dddca97df9d5d4f739a08483d922ace8e8cf0bb9cdcdc509d0f3c49b09c9e1aca3039afbec890398cb8ee101f6caa79f708ac0b145cf96bd25ae95bb12fea98509f9839b05ab95ad02db98930188d18973ddb1268bd520b9e516edb30ab1dd06bee103bb9f01e2c976d73fa920af210cd50ae50add0983038101e701a5694d372321150f0b07050301130ed7010101af00290101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1381,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block60 (.nil))
      24 2166 0x10bb02000bcb2a8709861fc0fdcf87db12f3e4fc9e9d08cbf3dbb0d306a6cca9b4df02eed19ebaf101dbfdc5bcf7739d9899e934b096d1c71fb6c0e4910abceaf6db08e7f8cfc508e1b4a1bd02f7fdc59702f5e6e0bf01e1cba9c15b000601d601998deb229786a514c183e30adf81fd0f000501d601f780c57d80977ca3bf68c5e122eccb20b9e514f4ad09c0c306bee10395c11e000501d60139f720af230bcb07001a01d601ba0100050cd701050301011817130b0d053105100d000b039401b302000bcf2a8b09861fcbedfec99f12faa8b2abf908ceefb9e5b706a8e2e68ed302efcfe8ccbd01dcc9bee18b73c4fca6d534c2a19d9b1fc1adc4dd0ac0b9ec9f08eafe858108e4b7b69902f8ffacab02f6e7e7b301e2999acd5a000601be01b388ef22a2ece114c88e870ae2dcd90f000601be0182817dabab7cceb368e9ed22f8cf20b9e514fbc909c3e706bee10396cd1d000601be018b20af230bcf06001a01be01050fc20110af02000bd12a8d09861fd1a696aa8112fdca8db2e708d0ada8ffe906a9ee84bbcd02f08f8dd5a301dcefbbb39573d8eead8b34cba6c3851fc6e3f5830ac2a1a78108ecc0dfdf08e5f980c702f9c09ff502f7a8aaed01e2c093935b000601d601c086b122a8dfff14cbd3990ae4ca870f000501d601f8c2df7dc0f57ce3ed68fbf322fed120b9e514ff9709c5b906bee10397931e000601d6019520af230bd106001a01d601ae0100050b9401040518043f0201191504050f01030110100008038f01a702000bd52a9109861fdc96c5ebc513848dc3c0c308d3a987b4cd06ac84c195c102f18dd7e6ef01ddbbb4d7a97480d2b9f734ddb18ed91fd1d0d5cf0ac5f09cc508efc6959b08e8fc95a302fac2878902f8a9b1e101e38e849f5a000501bb014bda81b522b4c6bb14d2ddbd0ae8a4e310000501bb01f9c49b7dec897d8ee1699fff238ad520b9e51586b309c8dd06bee103989f1e000601bb01a920af230bd506001a01bb01a6010006038f01db2a9709861fecbf8d8deb138df2d4d58d08d7e2d583e306afa69c9caf02f2cbc781a101deadaacdc774bca8cd9934f8c180971fe1f3e6c10acba6cceb08f48ea5b508edc0f4ad02fc84e1e702f9eafc8f01e482edf156000601d40180f9fb22c6a09514ddacf30aedeced0f000501d401fb86b57eace77dcf8f69d691239cdb20b9e515919d09cdd306bee10399f11e000501d4013ac720af230bdb07001a01d4019b01010000010405261e047002181e0e050512000904e101108502000be72aa30986208d909bd2b713a1bcf6fea108e0d5f0a28f06b5e9d2aa8b02f5c7a5b68501e09196ba8375b3d4f3dd35aee0e3932082ba88a50ad693adb708fd9ec5e908f6cab2c102ff8a97a302fcee90eb01e5ecc195019597b0954cceeb8722e9d3c914f2cbdf0af8fd8106aa8dd702fe8ae97faea37ecfeb6ac2b523c0e720b9e515a6f109d7bf06bee1039d950193000601b8018320af230be706001901b8011084020005099f010bf32aaf098620ade1aa978313b58799a7b508e9c98bc0bb06bcad88b7e702f8c383eae901e1f582a6bf76ab819aa135e580c68f20a380aa890ae1808e830986aee69d08ffd3f0d503828fccdf02fff1a5c701e7d694b969a794f75b000501d5018d86fd03000901d50181eedb03000501d50180afdf6baed923e4f320b9e515bcc509e1ab06bee103a0b918000601d501bf20af220bf306001a01d501ef010100001b040518130104111d0130010c03040401011218000801d101e102000bfb2ab7098620c3c2899a8b13c28e85c2ed08efc0c8aa8306c0da81ebcf02fac0988e8101e38cf4eee776fac9b3f9368995ddb720b8d9eba10ae89df98b098cb9d1950985da9a8d0384939b870381f3b3af01e8f1f6d169edfbdf5e000501d101a4d3f503000901d101859ea303000501d1018186876bf6f123fcfb20b9e515cafd09e7f306bee103a2d118000501d1013be720af220bfb07001a01d101e00102000006220a30141804120a0f01020212000a01d101cd02000c872ac3098620e49397ded713d5d8a7ec8108f8b3e3c8af06c79db7f9ab02fdbbf6c2e501e4f0e0dba377f1f5dabd36bfb5c0b320d9a08d850af38ad9d70995c9f1c9098ee3d8a1038798d0c30384f6c88b01eadbc9f56ad895fb5e000501d101c887a903000901d1018aa5cf03000601d10187c36ce39524a18720b9e515e0d109f1df06bee103a5f517000601d101a320af220c8706001a01d101cc010200001a090f0a162b04192506020203010e14000704b0010fc302000c8d2ac9098620f4bbdf80fd13dfbdb980cb08fcedb197c506cabf93809902fef9e5dd9701e5e2d6d1c178adcbeddf36dac5b1f120e9c39df70af8c189fd099a9281e30993a8b7ab0388dbaba10386b892b901ebd0b3c76b8da3895f000501bb01d9e18303000901bb018ce9a503000601bb01c8a16d99a724b38d20b9e515ebbb09f6d506bee103a7c717000601bb01c120af220c8d06001a01bb01c201000501bb01bd02000c912acd098620ffac8ec2c113e680ef8ea708ffe98fcca906ccd5cfda8d02fff8afeee301e6aecff5d578d5affacb36eccffdc520f4affec30afc8fffc1099d97b79f0996abcc870389dd92b50387b999ad01ec9ea4d36bb0d6bd5e000501b501e5c7bf03000901b5018ec18903000501b50182f3b56dbdb324bf9120b9e515f2d709f9f906bee103a8d318000601b501d520af220c9106001a01b501bc010200000fb302000c972ad3098613efe680a2f10984a2dd9bbf06cff7aae0fb0381b69f899501e7a0c5ebf37991868ded3787dfef832184d38fb50b81c6afe709a1dfc7b9099af0ab91038b9fed930388fae3db01ed938ea56be5e3cb45cf96bd23f7a19912fea98509f9839b059184df02db98930183b4936df3c524d19720b9e515fdc109feef06bee103aaa501e2c976d73cf320af210c970ae50add0983038101e701a5694d372321150f0b07050301130fb2010201b8002d0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1381,2,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 223 0xef50201020114120406040f5921033c010b01101400052e01ed0100050601e90100050601e50100050601dd0100053801d902081f111f541e060f062602010a010e1100051c01d102411a040f0a29020101010101182504040101010116000571010ec50200050601ab0100050601a301000506019f01000506019d020100000e810700052501fd0215080501121b140811040101010f05041514070114050dfb020300000dfb2000050601ef0100050601e3020100000de1020a0806100913011c090806010f1d04040807020414050200000dd702012500430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1381,2,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block62 (.nil))
      36 332 0x10c10207270914030b081f18020c0305030e0510bf1500051f01bd0100051f01b50202012a06130572010527080202170e0510b31400052501b10100052501a9021204062d01022f01180e03090702010502020301140510a702030000109d020100001087021404021829070f0602012d03020a070201010101140510853f00051f01f10100055b01e3020e3406101d022a050202070806020e050fe11400052101cf02030729020103012d0101011811070f0201020101010216050fcd1c00051b01c5021b02030103111c031813022b0718010110050fc3020300000fbf1c00050601b50100050601a70100051e01a10212010616022c1505012b0f040401030410050200000f95020100000f8f023212020418090602070e0a11070409070102010114050200000efb02010101181602260702190e0705110202010112050ef902035400450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1373component_02Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1381,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block61 (.nil))
      28 2348 0x11ff02000af729b309861ddcc5e9a7c711eadd8bfe910cdec2bfb5c3088dcd9cdc9f05f8f4aed4db02d9ef89c9b501cfc2d2c5d36cd9e28c8d31b4b89ce31dd2d4f7d509f0f1d2c708a886ecd908a1f1eeb102e2d7cef302e0d0cfbb01d4e7e2c560dddbab46f7f697209f9eb913acabef0a9190f104cdcdbf02e1e1d975f5f3759ebb62cfe520eff720b9e513dce108fbcf06c9cb02fec501e5c376d736d32097240af701a4001a01c301fe010005038401e502000b8129bd09861df7dee08bb111fb85d3a0b70cea96a99795089582c8e09905feacc6b5bd02dcabc2f5b301d180c1e0856dbd9cac9b31e1d2d9f51dede4e99309f9f6f8b108afd4b2af08a9b9e29702e59c90e502e393a0dd01d6aabda361b69bed47b8e9e120bcdecf13be85c90a9ab3d704d1e8f902e4a5af76e1e57689dd63aa83218e8120b9e513eee70983e906cfcd0381a301e79576d7378520af240b8101a3001a01c101e4010200000107008111c102000b8f29cb09861e9de886b0df1291f1d0d0b9089fb3d398f70685fb9af09302dfe6c6b2fd01d38aaa9ecb6ec8bad99532a0f7e2db1e93e1bb9d0a86cb93df08baa7adc108b484ead902e8e2b9eb02e6d6f8f301d8bb898d62b28fe34893d8af20e685a113d6e9c70aa7b19904d7dc9702e7eac177f8eb779ff364a8ad21b88f20b9e5148889098fa706d88303858d01e9bb76d737cb20af230b8f01a7001a01bd01c001000501bd01b702000b9329cf09861ea8d8b5f2a31298b586de9508a2afb1cddb068891d7ca8702e0e590c4c901d3d6a3c2df6ef09ee68132b382aeaf1e9ece9be90a8a9a89a308bdace2fd08b787ffb502e9e4a0ff02e7d7ffe701d988fa9962d5c39748add3b320f1ebdd13ddf3eb0aab8bf504d9b3fb02e8ebfd78a3ff77cae764ccb921c49320b9e5148fa50992cb06dab703869901ea8f76d737df20af230b93019d001a01bd01b601000501bd01b302000b9529d109861eae90cdd385129bd6e1e58308a3eda0e88d06899cf5f78102e1a4b5cdaf01d3fca094e96f8490ecb732bc87d4991ea484cc8f0a8c81c48508beefbddb08b8c9c9e302eaa594c902e898c3a101d9aff2df62e79cf148bad0f520f7defb13e1b8fd0aacf9a36e000501bd01e9acdb78b9c977e0a164debf21ca9520b9e51492f309949d06dbd10386df01eab976d737e920af230b952a001a01bd01b20102000011a902000b9929d509861eb980fd94c912a29a97f2df08a6e8ff9cf1068bb3b2d0f502e2a2ffdefb01d4c899b8fd6fabf4f9a332ce929fed1eaef1acdb0a8fd0b9c908c1f4f39708bbccdebf02eba6fbdd02e999ca9501d9fde3eb638ad0a548d4cbf92183c5b713e8c3a10ab0d3ff74000501da01eaae9778e4dd788b956582cb21d69920b9e5149a8f0997c106de850387eb01eb8d76d737fd20af230b992a001a01da01a801020000030103010118051003018b03010118160204080b021a000807dd01119b02000b9f29db09861ec9a9c4b6ef12abffa987a908aba2ccec87068ed58dd7e302e3e0eef9ad01d5ba8faf9b6fe7cb8cc532e9a291ab1ebf94bdcd0a9586e9ef08c6bd83b108c091bdc902ece9d6bb02eadb94c301daf2cdbd63bfddb348fbc4bf21959f9113f392d70ab69c896f000501bb01ebf0b179a5bb78cbc365b8dd21e89f20b9e514a4f9099cb706e1d30389bd01ec8b76d7389b20af230b9f2a001a01bb019a01000604b701a729e309861edf8aa3b9f712b98695a2e108b19a89d5cf069382878bcb02e5de839cc501d6d281f7c370b793a69d338db7a8d31ed4edfee50a9ca4d4f708ccc7eea908c697e78102eeeda4e302ecdda2ab01dc8eafd556000601be01afbac721acec891481a79f0abdd1c10f000501be01edf3a979fbe379a1ab6680f52280a720b9e514b3b109a2ff06e6bb038bd501edb376d738c320af230ba72a001901be0111870101000010ff02000bab29e709861ee9fad2fbbb12bfc9cbb0bd08b495e88ab3069598c3e5bf02e6dccdae9101d79dfb9bd770def7b389339fc1f4a71edfdadfb10a9ff3cabb08cfcda3e508c99afbdd02efef8bf702eddea99f01dcdca0e161000601be01c9b5cb21b8d2c51488b1c30ac1ac9d0f000501be01eef4e57aa6f779cc9f66a581228cab20b9e514bacd09a6a306e8ef038ce101ee8776d738d720af230bab2a001a01be01fe0102000010fb02000bad29e909861eefb2eadc9d12c2eba6b7ab08b5d3d7a4e50696a3e292b902e79bf2b6f701d7c3f7ede170f2e9b9bf33a8c79a911ee5918fd70aa1db859d08d18ffec308cadcc68b02f0afffc102ee9eecd901dd8399a760000601bb01d6b38d21bec5e3148bf6d50ac399cb0f000501bb01efb5c37abcc179e1d966b7872292ad20b9e514be9b09a7f506ea89038da701eeb176d738e120af230bad2a001a01bb01fa01000504fa010bb329ef09861effdbb1fec312ccd0b7cbf508ba8da4f3fb0699c5bd99a702e8d9e1d1a901d8b5ede3ff71aebfcce133c3d78bcf1ef5b4a0c90aa791b5c308d5d88edd08cfa1a59502f1f2da9f02efe0b78701ddf882f957000501eb0149fdabd321d09fbd1496c68b0ac8e1d510000501eb01f0f7dd7afd9f7aa28766ed9922a4b320b9e514c98509aceb06edd7038ef901efaf76d738ff20af230bb32a001a01eb01ed01010000140a181264100a18100606090b010e00000014030101180f07021701160101300c0701020201142c000a0396010bbf29fb09861fa0acc0c38f12e09ad9f58908c380c092a706a088f3a78302ebd5c0868d01da99d9d0bb72a5ebf3a533f9f6eecb1f95fac2ad0ab1fe968f08dee8af9108d8aae3a902f4f88fdb02f2e3cbe301dfe1d69d57000501d4014acb9cdf21f3d2f114abe4f70ad3f1e910000501d401f3fc917bfedb7ba2e367d9bd22c8bf20b9e514ded90de9f106f4f303929d01f1ab76d739bb20af230bbf2a001a01d401d3010100001b040328060301161a210e0115040e14000701c30110bf02000bc92a8509861fbbc5b7a6f912f0c3a197af08cab5ec96a106a5c18b87e502ee91f9b28b01dbd7c8eaed7389a693b334a791abdd1fb18ab3eb0abb83bbf908e6b5f4e708dff2d78f02f7bcd1cd02f5a69d8501e1a4b0fb019597b0954b8c90a92291938714bdbed10add94cf06aa8dd702f6bfe77ceacd7c8e8568b3db22e6c920b9e514f0df09bef106bee10394fb01e2c976d739ed20af230bc90ae50add0983038101e701a5694d372321150f0b070503011310be010201bc00310101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1381,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 214 0xef50202011915031562051206141c05070801101400052e01ed0100050601e90100050601e50100050601dd0100053201d9021107161a140e070e0e1b090a05011000061601d10210050418171403100606191809100e050200000ec51700050601ab0100050601a501000506019f01000506019d020100000e810700052101fd0201045a0603030117190b01070201020110050dfb020300000dfb1c00050601ef0100050601e3020100000de1020d040401010d1d2c02010102010101010d0b0118140516050200000dd702012700430101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,2,true⟩,⟨1381,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block65 (.nil))
      36 328 0x10c1021418061106190d04060d160c02020f061300056701bf0100052501bd0100052501b5021a06290501012904010119110103010202100502140510b31a00051f01b10100051f01a902120209021702341301121e0216010e0510a702030000109d0201000010870218010d26180f020202030c23030f05010101120510853700051f01f10100055901e3021c15143714010201030d020102040e050fe11400051b01cf0206191d0104120215010101240506170310050fcd1600051f01c502040718120612061302011307110611020401010114050fc3020300000fbf2000050601b50100050601a70100052001a102020101030a0e18131607181501010a07010812050200000f95020100000f8f020f02020b0e13032f0318140d0c040e050200000efb021a0f020202021304021104050b040104020112050ef902035000450101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,true⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block64 (.cons fangEightIntervalAt1373component_02Block63 (.nil)))
      25 123 0x12810200050601e70100050601c30100050601b90100050601b50100050601ab01000525019d020301170403170f0a110401012f020c06010203011405119b02030000118b0201000011812600050601fd0100050601ef0201000010d5021a38021810010601260806050301040403011205021d002f0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block67 (.cons fangEightIntervalAt1373component_02Block66 (.nil)))
      25 117 0x12810200050601e70100050601c30100050601b90100050601b50100050601ab0100051d019d020619040243022a0203040a0f0c05119b02030000118b0201000011811e00050601fd0100050601ef0201000010d502230b0113061701120617011816010104050807011405021f002f0101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1373component_02Block69 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1373component_02Block68 (.cons (fangEightIntervalAt1373component_02Block58 hcut01) (.cons fangEightIntervalAt1373component_02Block57 (.cons fangEightIntervalAt1373component_02Block56 (.nil)))))
      23 109 0x11b702000506019501000506018d0201000011870700050601ff0100050601f10201000010df0207010618152c060f0a0a0b010c03030105010101140510dd0203000010d7021201180402110601160f04062f0b0103020202020301160502000010d1020146002b0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1373component_02_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1373,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (fangEightIntervalAt1373component_02Block69 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  change (rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1373, 1, false)] 1449 3 (10 ^ 21)) → rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1373, 1, false)] 1375 3 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (fangEightIntervalAt1373component_02_closed hcut01)
