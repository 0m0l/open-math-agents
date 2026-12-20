import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def cofactorEffectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 13 missing 0 + 1

def buildCofactorCover8192 (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 8192 ds
  let low := cofactorEffectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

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
  let data := buildCofactorCover8192 pre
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

private theorem prefixCoverFromCofactorData8192 {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCofactorCover8192 pre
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

set_option maxHeartbeats 0 in
theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCofactorCover8192 pre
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
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromCofactorData8192 hvmin hdata hpreT hC hG hlow hknown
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

theorem checkRankNineCofactorBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
        (cofactorPalettePruning (twoTailPruning B)) fuel b cuts count value = true) :
    b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block0 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩],615,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 275 0x4035eb881cbef038097a0b8fb01ffd8cfd0811fbdab99a503c1db9aefab01c0ddf99db7409fa8b4bd0744fe12cb0302008932000b018701d39b80eaf57aa1c9929901ec9084c59b02dad0bab8c703ccbef5ebc973c5be92ed01e5b3f9c5ef073edc12940302008903c2c0a3b09910d3bbb8cd5ba0cea8f7049aefbfcaf31eb5c4e2fd01b3cfeac3d101fe9cfdb3fb073d9f11ff5c000801840120018001040303d68f9384d104a7e8ba8a8502ace4c680ff04a1f0bb919b02a6ecc7889502f8c5ee8dc97dc1fa84c3073dc411fe0302008960d0f4d68552a8bdbb894b94a1edcb209afc9cd71986e0cf990adea9b49d03ca8de6df073c8911e903020089600018200104030303030304030800170101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block1 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩],601,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block0 (.nil))
      25 476 0x3030393b68ae5e902d7d3ffdbbd02b9e2fa96a70186bcd8f7a368cbd3b28d2ce9c8a7e10ef8c2e2cb074b9d13852e00066701048ad98abe8703e49c8de9f303d0fdcfbfe902ddc6d9c3ad02caa89b99a302a3eb9ec58f0290cce09b850748ed12f92f000502ec01f3bb92bfbb01e2f2e7e8b75aced2bcf502d999dda7e901d0f5c7fca703d8bfa2dda302d09b8db1e10746ac12e22d000e01ff0103df99b789f9609b88b88d01b9c1d88297019fdde7d8d301f984b7a2dd03abd1d6b6f10484f8a680fb073ffb12ab0302008902c9b4d4e5cd03c282fcdbf103feaa90d78302acb2b7a7ef02e8d9cba38103e1a7f399a5049dcf8794b7073eba129661003001fd0104030289e9eafce502d8bda3e6a902ffe7809b8b58cdf8fef77ff7d5b3d901cecb8e9d9d01f5f4ead1ff07489112ed030200896bdfa9918101c0868d88f503f8f590c2cf01d8b299aeeb0491a19ce8c54890dde4f90380ffe19ed30745d412d66000066d010303030304030403049c93a391bb7c86ada0b703e390f0baa502f18c8b8bf901a185d093b702b889d8b4e368839dbca1073fab129f0302008903fde9b885e702b1fdbcf4b301cc87bfabd901a9f8bdaccd4482bfe3f303b9cbb487cf02d3d5b6bef5073deb128a0302008904036d002f0101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block2 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨547,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 383 0x303040304000501d4010501d0010502b401c691a389af0186aca3f9bb66b9e4b1c102f7fbd585e502d88995bdeb0298a496adf701f8b1d6e5fd0754ee14940302008902a9809b88fd0194d6b1a2a14ac1bcaef363808982ff18eb948fd102d9fdb4b195028fe8bfbde70753be14875d0006640101bbb9d8b1d36b80f6bbef02afe898c79d3ebdf2e5f10283a594f19f01b2ecb2fbbb02f7d3d586e90750eb13fb2d000501d101d5efc0a4d72aa7e2e58302b7e1d29a9903dee3d49a9d0288ffe5bab302c0d5e68fdf6af1f7aff5074e8813e22c00086a0103030403040301e8b1a0d9cd2ffdc899f103cdf9c6a4a3039ef4a78faf02c2dabaefc1018aa6e2afe52e8cf68ff70746fd13a80302008901e5cd8cacd15188b7838506e68cae9f4cc4aee49b02a2848fb502f189d198c902a6e7a6c3e30745a61392030200890403030301d5eea8818b03a1aba2ccc7048789dff2a547a4e2d5d901ad839ffbb702f8c09ac6f303de9ed7ecd107419712f2030200890303019e00590101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block3 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨541,1,true⟩],559,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 427 0x40100060a010501d0010501ca01a1c2ec889101fdbeeed28501abbceff6ff018b96a482db3994a5a7d502e0f5d49fc9028ef3d5c4c30755e614a22d000502b301adb98bfdb303a1b5a8caff01b39eae96ad018f9383ff9102f1a69b81af02e5a2b7cefb778bbd9aa90754b414952d000662014cece9d3ad52eaa5bff102c0a0bed68302d298f29bcf6ae094f28170ddd0dec502de93e9f4d70751de14890302008902afcdd4d0a91cc18385bd0181f6fac8e70284c2878ba302e9f7fececd56ebad83e101bca1a4c78b074ef713f05c00086a0103030403040301b6fc9996d3019beec4edaf018ea7dad8dd3cfedddcf12fb7f3c89f14aa9f9efb06e3b58aa90747e213b60302008979a8eda0df54bbf4cfbb02c0f2baaed101d2abd0bae503bee29699fb0399f59dc8d70188d1df989d07468913a0030200890403030301f79d85ced571d8afb6b902b4ca9dffbb03afa4cee18766ee89ffe903ecd1e791ed01a49ba2b0cf0741f412ff0302008903030184de898aa3039baec7faef029a9bb690dd2c9fadd8e103c482feb3bf01c1dcdadf9b40c9c8f589073ed012e00302008901ce00590101000100
      (by decide) ⟨279, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block4 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨523,1,true⟩],565,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 424 0x501d7010701d301030302e28dc3e5e74793c6c4d302f699afa089039eb18694cd0290f487c48303b2bcf1ceef02a4fff2fea50758e014ce0302008901d7cff5c2a5038fe98eebc9028bbbc7deeb02f392ec97f701eee5a58b9903a6febeb4bd02a2d0f7a7df0757a814c2630006640101a5abaeeb02f2b9effaa765deaac6c502aed0a8f5f921f4e3c297039389a88dd30186ade2d9f10754c614b50302008902f5cf89accf03b68881e0db01efa089f7a103b0caf393c501e9e2fbaa8b02aa9bf3de9763b3fbf4dd0751d3149c5e0008690103030403040379d6baed9579c9d4eaf902ebc3b6a69b02eb9d849fc77996bce2897989d6dfed02eb83b89b8f074a9e13e00302008972c4dcc8b902f3aace8bed01fdabf29ab72696f49893039cfbc1ccfd01b0fe89ea913affadf8db0748bd13ca03020089040303032a838587e303d2e3f695bf03aa98b9e78d01b6d3cfd0e1018e8893a2af3cf19ac5cb14a5de979907449613a901950006320103a292cfbee51dae838ec95ec1f28deb03e5b98c89b71fc0d0d9f901a1e8aed8bd01e2fc9dd7df0740e413890302008903033200590101000100
      (by decide) ⟨282, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block5 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨499,1,true⟩],579,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 526 0x601d0010303018ea58db59f01d7bbf69eeb01fc87aad3d12fb784bcb55482b8f19b019d99a1dae701c1e4d68fcd075d83158d2f000502b401818da19cad02d7f59eedb16d92fb97a3039df7b987cf01b39595b1c10189fd9382c502cbc7b4a9d7075bc215802d0006630101b982b0d7c35dc3e0fddf2fe4b990ed01cdecf3aa8101a08dcbbd8f44cefbe3ab16efd3f6b90758cf14f32b000502ba01ea89dad5c70396b4fea1b303accad087a978d8c8f1ed018eee9ad7e301bb99bea3cf01d1af9089c50755c914d92d00086c010303040304031ba0b2969d02ba8083d2e101e2bab8cdb301a383ddf4bf4bbe92ef9102ea9de4abd50292d899a6a7074de7149c0302008945d6a7a8c101e9c0a9eeb502bbb5ab91af02d0d982c9ab03a2ce83eca5709dd698b901c292d7bbb3074bfc1485030200890403030302e3c2dbe8fb02aeecfdcff70294c28ec3b576c0f3f8a95c9684ebe727c0a6d2e30d95b7c6a10747ba13e4019700063201658cb580cd01c498b8f1b101f3debae9e321d9bcaaef519fbea3a101b0abc2948501dff1c48cb70743f313c3030200890303030302d1acf2ddf501f9b8ccdef901cdbeb9dfbb03c5e9e398e70399efd099a902c1fbaa9aad029681979aef073ff3139a0302008902fabbacd78b038ef097e6c703998acdaea503d6a98edcd903e0c3c4a4b703f4f8afb3f303ff92e4fbd1073f85139003020089019a005b0101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block6 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩],501,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block2 (.cons rankEightThird13component_63Block1 (.cons rankEightThird13component_63Block3 (.cons rankEightThird13component_63Block4 (.nil)))))
      27 181 0x601ba0102a3a08cbb8d01a085bff7f15eb899d6a3618ad9beaf1fbdb39ce102a8c58c8ba501e6f7e5e9d7076fcc15eb0302008902d69688f3b301f6fba29ccf038fd7e1d5bd7287add191028ae3ed89ff01abc986b39b02c4a5c5ec89076cb215db03020089620014590101dda0a6b78501bcbcd9d08901ac8af39ccb49e08ce7d739aea6b49918cad9cd9d0898f399df0768e415ad03020089033000091801030304030405000801010304030300330101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block7 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨487,1,true⟩],595,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 568 0x403030302eaaffc868b02b4d8a2c7c70299ecb5e8a578e5a9acd95df9bccdb728a1e38ef30db5f6afd1075fa815ae2f000501d101b5f9c0d2b10296eee7c9a502c7a9bb84df01c880dc8efb01f8bbafcab502d9b0d6c1a90389eba9fce3075de215a12e0006640101c3c9c3bbff03a0e1f8accb699ac8d7f102dad09d9cd52388edc7fb0280a1a2b8c702eeedbcf0ed075ae615940302008948f5e597d37def9bfaaf0198abf7abdd02b7989bd3f102d1d4f7859f0386ceade7fb03a18b8999a90757d714fa5e00086b0103030403040364cab792c134a5a9dcf51c92e3828f02ce83c1cfeb02b5f0faf5850285cbedbfb901edb9a6e4d3074fdc14bc0302008901b68af994b5798ee88ff95ad0dfcddb02eed2a093e702d09497d1c902939886cd8d01f4d9fe8aef074deb14a563000601cc01030301d9a2a0eb9702b39ea980c374d181d5d90382c59a95dd01c3f7f2eaf3029df3fb809f5fa6d3d5b507499c14832f0006320101f0bdb3fad10282c8d8d18519f2cdfaff5094bbfe9b02caf5ebaad502dd8190818974ab85ab830745c913e2030200890303030317879ed49902f3aae0e5ed02a7caf888b702d4ef97a4b302898faec6fd71cfdd8c9125eff4aedb0741bc13b80302008914dd9995a703d1c499ca9301b889cfe5c906f4b3878d01e5a7f3a1c301aaa0e9d7af0388d4a9f1e50740cb13ae03020089040334ebc89cbb02c9bcd08db701d3e398d3f511cec2dee9039bf98289a701b0c69396a33aecdbdce1073eb1139a0302008901c7005b0101000100
      (by decide) ⟨297, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block8 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨487,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block7 (.nil))
      29 223 0x40359f8f5bad701fd92e9ad8302cedfe3a699018fbbaac79d01e188a4c0b32fe98e97df0181b68890f507018da617c803020089340006019c0101e4ccd2b9df01cff995e4ab139d85c79102ba87b3abf57daba38edb68d7e6b9a70290e0ba818d077dac17820302008976d080c1d9019bdcd6e6ed01aea381f9b7029dc984e8f302b08faffbbd02d59c86a0d102e7e2b1b39b0777ec16d00302008956b69bb9e701c5ffc3c5d3439bf8f4891ce7b3e8cd028f94a6c68309cd91a2ef01fbfa8480a50774b316c0030200890303040304019600080101030100370101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block9 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨463,1,true⟩],613,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 568 0x1cbda884d901d7d3bc92ed6ebe8dcfb70292bfd8e4f301a9aaaaa1bd02e4c0beafd101fbab8fec9b0762d015e62d00066301018afcc6f4970381fda382c36c8bc5afd92ea9c2a6dd01a9e9f0adf30fb8c0e29f018af8eee9b5075fc1152b0005039d0175c4aaeb8b02e5dee9dcc70291a1e8e3a501afc8a3efd95b8ba2f6b702cba5e1e7f301f6e8e0eed1075c9d15be2d00086e010303040304030192c595dae902cb97d9efbd01d19bd99ba702cec8e09ca301d4ccdfc88d038d9fa3dce10293a3a388cb0753ed14ff0302008902fbfbb1f3fd03a4d1f593e104d09c9cd37ed3e5fbff0192ff87cbf101bbd5caebd501d080ecbbc70751f014e766000802b1016e889a98ef3cc9a8c2fb23e9efd88102cfade4eca502b6ceac81ab02858fbaabb701ecb081c0bd074d8114c42c0006330159828db4f901a0f9d7a88d03aadfc9949701b6f28d88d303c0d7fef4dd3cfbaf82f102c6e1a0eefb07499714a3030200890303030301c4bffee9c101a7b1e2c6f50198ead4b5cf41bfffcdeb32f8f1bcc515ead599f907a3c788d30744ef13f8030200895be2e3deff039fa799e9cb02d1c4a5cff102ddfd8af3d502909a96d9fb74d4aea6c726f1ba8ced0743f813ed019000076701e28bf99cb302e4c9fab68f32b2d19efd01a0d9a8b49102d5aed2e4ff01d7ecd3fedb038cc1feafc90741cf13d903020089018a9fcabf89019a8ef2a3dd01a286c6968701d1d4bdc48301d9cc91b6ad01e9bbb99b8101f1b38d8dab0740e013cf030200890403030368005b0101000100
      (by decide) ⟨306, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block10 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨463,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block9 (.nil))
      41 331 0x303040351b6c7a3db7fefa3add702b587b3a8d50184ba83dac902b9d293d5c72c93abf3c301e1abbbeec107019c8118bb03020089040301bb80a4e2af01b7a3ad82bb01b5b4f192c101aa9e89f2e501a8afce82eb01a4d2d6a2f701a2e49ab2fd070194d01895030200896b0006019c0101a59c98c1f74df5efc9a301cbf28cd1f902999df4f1fd43fbaef0d302bff3e981ff6ad1a380d5070183ec17cd0302008902a6f3c6f4811ea3f1e8b549b5a0cf8f02cc9db9b7ab18bcb5c5856edf9392b90199f0c1f993077e87179a03020089018ac0c0ecbf0293d4ffbf8b02d89f9ee8b12e95c0a49572dfdfcdbb01fbf49ea08702c0bebdc9ad077ab8178a030200890303040304019600080101030403030301cb8c93c78302f98ddee19f46beeddead01c6f3f8dd81029df4deaa8f42a6d2f4ab0199a7b8c1b90764a015f40302008936004f0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block11 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨457,1,true⟩],613,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 569 0x419b9ed5df0291c49fbabb01b5c1a3cb8115deb4f1f502c28ab1c68b018a84b9e7972e81bdf7dd0763f6152b000701d00101f2c3bffab11ec18488a502c0d9c29cbf50ebead3bb02f384a8e7d5019f81ecf5c93580cefcc30760e115eb0302008901e49ba3e7bd01a4beb3cca10184cffbbed302d9a8ce8dbf02b9ba95fff101f9dda5e4d501d9eeedd787075db815d05f00086b0103030403040302fbc0f0beef38f6b1ab8b6b93dca9c10398c3dea08523dbf48deb018896ca8ad701bab3f5898d0754fa15910302008966aaae96ab03969bb7c5a77fb99ff8f501b1d783be8902c9cfc895c701cae5f5a0d302e2deb9f8910752f914f963000802b50102fcf6d5bab90396b19ad7ed01c680f9e6970292b0c9beb34280a8ccdd5bbaedea9102c5a5d3f99b074e8314d52d0006340101cacfa9fcff018aff96cbeb6b978cf3a102f28284bdb502d299fae4eb0292c9e7b3d701f2e1dddb8d074a9214b4030200890303030302a495e3ddb7028aa181ff9312e3b18df9039a8bcbf79d01a2cdfb86830188d999a7df02e6a288bad50745e214896400056601cc9dd7d78903b8d2819cfd0282b3c499876edf9d9d830391b283e6ed24f589df8102c7c7f0a8eb0744ea13fe2c0006650102e48696b9d502d2f2e6f19902caa98f8cfb0296ef80b3c7028ea5a8cfa901fd91f986ed01f4c8a1a2cf0742bd13ea030200890283d0d3f69f0195b3f084ab5ea5be8bb101f880e0e0a501c0f2aee7ab52d5caf5b71bc798fcbd0741cd13df030200890403030367005b0101000100
      (by decide) ⟨306, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block12 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨457,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block11 (.nil))
      44 380 0x3030286b593d9b519eed3dbf901cc8cf2f09b57bcb19de70289dad0b2891d9490b4cd01cfb2afc8ef0701aee519a02f000802840102aaa4cbb9ad22d2df8d913ae08fd3e301cbb0b2fbcf01e3bde3c2a10293d8c4cfc502abe5f5969707019e8718cf0302008904033b92c2a7b901cc9cd5aeed7580d4cc9701e8dcf995d30191c0f8b2fd02a2cb8bbab101cbaf8ad7db070196ca18a903020089660006019f0101c681a6b3b1018fefc486e574e6d2f0bf02a19eceddfb028695ddc7d501d083fb9b8901b4fb8a84e3070185c917e12f000561018dad95b7019ccaa7e5a301e9a8e58d990184b9dcbd4de2f784b301e79ff1d49f02b3feaefc95077fdb17ae0302008902b8a087c0e913c7e3e2dd30a7eac0c701dce892f3c301f9c899d1ad02b388a78d8102cfe8adeaeb077c86179d0302008903030403046500080101030403030302d2849faa8539db9cbf8902b28af083cb01f29891b6d76683d0819901d29ee2909d468aa0dadf0765c91687030200893500550101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block13 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨439,1,true⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 510 0x1694b4e7c3698cc787df0192c8d097ed07b1bca2c130edc5b2cf0183e5d7d2eb01ada1e0e2f90761a316892b000a0398010403040301a899f89b9102b4ee89a0c501affdcfddbf01bfc4fee29b3ad4c59f9501c7a8d6a4c942b89ce1c30758b815c80302008956a287fd850186e4dcac89019f8686c3cb02b0ce83d0d702c8efade89902f9b282979d0391d3acaedf0756ad15af63000902ab019ae691b8c703e3e69cb301e18d8e8fa90296c5c4fded4b84afafe35cecc1d4cf02ba95e9c7c507519c158b2b000631013ba7f8a1a142d5cec09502a0a4f6b3af02b6adf9908b608ca7bbe567b9fddad902c589a5cdf3074d9714e9030200890303030301f3ca92b3a96badcff3fd279faed4a75198dbbbe30d8aba9c8d02c7bcec82a10283aecae2cb0748d114bd0302008902b594b1c0d75f8cd0978303baaf92bf9901febea1bf9d0193bab0eab30383d982bddf0298d591e8f50747d314b2019000066101019c9fda8fab029efec9f5e779c3a9d385348ac8dab902dca4d8e3d711ae989e9302b9c8a8a7b107459a149d0302008901ce81e5b8f101afbf9485e501a09debac9f44d5f792fb35b4ceb9b516f1fd86a907d0d4ace30744a614930302008904600005010103979ed6abe702c8fee4bfd32ffdd7ad8902a980aaa1cd0fff9d8f8303a5c1d3dbef018cc0c6c9a5073edc13e10302008931005b0101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block14 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨439,1,true⟩],461,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block13 (.nil))
      47 477 0x30301ddcee3e2cb3e97829e87028ba980ffe549efcbf699029781cad7f777c9e993b327edf8b1910701b5fb19e22e0008028601018bc7859f9301f0f7edb1ef018deaacaa9d0192b0fac0b12fa3b9b8df0194d4a1cbbb31c6e0c3e90701a4c5198f2e000602c20101eeb8c4da8701b4b0c5e7f30197acc6aee9029c8fb1a9ad01ff8bb1f0a301c583b2fe8f01a7ffb3c58507019ce018e803020089340006019f0101e4ed88c48f3ff1d0fc9b018ea0a6afe102a2dfc4b6852fb5b7bacb01cc92e2a1d7029ac1b7d59d07018b86189f030200895ae589e5e901edc6a9f9fd0190c7aae9a701fc8becf0a3019f8ceddfcd02b1ee8df3e101d4ef8ee38b070184f917eb0302008926c6b4ce9701a9f3bb85c343aecfdad97cff85f3dd16ba9ac8f30199e7a1809f33a2b5d5b50701819117da0302008903030403040199000801010304030303018898b7d2fb6698a7d9f7028fe987d9b501a9e8d7eea902d3b9b7ede702b1b9a7f4e365e8b7fca10769de16c0030200897898e99a8174accbf7f502aef384cecf02a3aeace8ab64fbd6efc5618fb9cdb9029bd5f2a49307688316b20302008904034b9aa899af408898e1bb3abf9185c11988e2dde513bfdb81eb08adcbc9f702e4c3edfd0764dd16a4030200890193005b0101000100
      (by decide) ⟨230, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block15 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩],431,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block12 (.cons rankEightThird13component_63Block10 (.cons rankEightThird13component_63Block8 (.cons rankEightThird13component_63Block6 (.cons rankEightThird13component_63Block5 (.cons rankEightThird13component_63Block14 (.nil)))))))
      44 240 0x303030300054c0169f9b7f0fd018ea99c9aa113f5f5f8d3018185a2f4bf06d1fcd2f12b81e0fc9501c9e4ebc7870701bae019f70302008930000e01be01060a010701a00105019e0101a4bca5b2a363beacb6ff01f9e3a282cd36e9b790e101cd8eacdcaf018c90b3e18b02a2b5a9acd9077aaa16de03020089029fcba2b3d514f4e3e1990289d8d5c69b01ddf3bbeba758c89cc28901c880eefded42d5cfd4cf0774fb16ad0302008901dadacdcd8b01d6d088b7c701d4cae5ece501c8ab96ac9901c6a5f3e1b701c29baecbf301c0968c81910771cd169d0302008903030403040303030303019e00550101000100
      (by decide) ⟨215, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block16 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨421,1,true⟩],649,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 471 0x403040301909dc5c7fb01dff5d98ae744efa9a98502b3f7e3f1c90198f1b48fe701e8c9c7d2d34dc397f0f1075c9c168231000502b001f6e3c5a3e730c4dad7c30193ebf8d9f902daea8697ad31a3fdc8d301f7f2b9cdbf02db99d7cff5075a8515e92c000802b00109b6a1eacd269ae7e4b134cd8ae1a3018afadccecf0199acffcbc101b691c5c5a501c4c3e8c2970754d915c42c00063401029cbe98bbcb57c0e4f5e7039788ccc4a501ea96f3a4a90187d899c1b702e4e1a7ad830282a2cdca910750bd15a12e000801fe012cf7d9c7c30396b7bad88f02f38bd6fcfd019f8580da917bd99cfeff3581d5c8db11d5f1edc9074bde14f4030200894abbbd9efd0392a9a0d4c102dcb2b1999318e994b4ff0396cde7a5f102aae088af9501f4e998f3e7074adc14e95c000664015ac499e1b902e3f4a2c8cd028b9aac80d701b1e2dac8935988e4809d02e2b8ece7b10289def69fbb07489514d403020089018bdda8c8db13ecc09ff703969c9be7f52ec9e2edc903b0f9beb5c702b988d68ce301fd90a1f8b107479b14c9030200890463000535015d9fdac2ed0182fe9fc7b102fdec8ab5a31f8ac8ebcf0299f8b3d9c102bfd6f8de856ac7d2f4d70741b4149703020089300005010103040303005b0101000100
      (by decide) ⟨324, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block17 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨421,1,true⟩],487,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block16 (.nil))
      47 486 0x1dba59eeeb101d08b9ae8a501cabe98e59f01a8f08cd2fb01a3a38acff501988986c9e90192bc84c6e30701abc919d330000702c20187c4a6b3cd01b4f09882f1018bc690eac301b9fda0adcf0190d39995a13dff8ae4c514d583cc970701a3ba19ac03020089310006019e0101f09babc2c5019ef5bcc0c976a2c4ffcb01b6f599e4b7018ea2a2a3b93cfcb3a1bd14a9bbe0bf070190ff182c0005028a0101fc8fe0add30deb8c87df36a199c29d02a8e5eaa191128b88c0df62f7a3b5db018badb0f09907018ad118ab2c00057501a2a7a3f5dd149ebe98a12ec4cfe9d301cca9b9d1ff01e6cfcba3b1029b9beec69502b5c28097c7070186d3189a030200890303040335000501d4010501d0010403030302d0eba59fa901f794b1bcfd17a9b290e770a3e1dfe301f6b7eda9cd019ce0f9c7a102a2f585918b076ea116fd0302008902d5b183af8b019cf4b2f3a740d68ad5b501eaa6e2d8e9018e88babaf702bf8f8edac301e2f0e6bcd1076cbc16ee630006630102c48a99848501ddfe8c888901aaf885ca8b01e5db9d96f701b2d596d8f94cc989dcfd19c3839eff07698416e0030200892ff8a9d1c101ce9cfc8cf5029dafa5aacf0ffdb8c5eb5f8fe1e3c501fdb4b49ef902ccc6ddbcd30765b716c40302008904030303030367005b0101000100
      (by decide) ⟨243, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block18 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨409,1,true⟩],661,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 567 0x298eadffb8f7f82cca79b328ec2bda102da8aac9ce5028d96a2b2eb73ae8edef726ba84f4fd075ef716ab2b000502b301e8868fd38b5cc0a7dd970197c1e8e7d57882859bd901b383c6a69702a986c8bb9302e48889c5d1075cd716922c000802b20135da8cfcc901ecace5e4bd0181dedbad870299e7f88e8301af99edd6cd02e5ecc6bec101fb9ebc878b07579715ec2e000702ed01f0fafdd1af01af96cfd5db018ea4b8d7f102df8ca087c502be9a8989db01fcb5db8e8701dbc3c4909d0752eb15c92e000801fd01028ece8ed18701b7eede94e302deb896a5995a9a84f0ad0280e3bd80e301aa848cc4bf02d0cdc4d4f5074dfa159b030200891fa399c7992aa980f3cd0283c0daefd702a4d290f4f356c09ea59d61c685d1d102badddfcddb074cf415905d000662013d8ef5fdc502a3879ecdc901bef7a0e18b14afd1ff9702deb7f8bbd9019697fce2dd3287fef69f074aa414fa03020089029ea4f8cbdf63aaed97bb01ded5cfc9915fb6fdc3f501dae1dff5cb1fe7d4c1a7019b92b6f2fd0749a714f00302008904610005350138eba2cc8901f8e28691dd02d8ddb7f4c712f98bc48372f4bda6ed02b2eba0ecc10392e6d2cfab0743a914bc03020089300005010103040302ecbba1c2ad01df96c7a89103849cb3c7a303b3ded7d18f0181b49197e103cbbfe9d685019995a39cd7073e85148203020089030301a5e8b995b748bacde30388e099f18902f3e7fce19d02a197fdbdb37bf7fef5df29a7ffd1f5073cdb13f90302008967005b0101000100
      (by decide) ⟨330, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block19 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨409,1,true⟩],499,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block18 (.nil))
      47 431 0x1a0e98abda909efbec5fd01dcb6cacd8735cdd8e9e3028894e4f0ed719b98f9c125deb2fdeb0701a8a019db0302008930000601980130e7adfec101e6a89fe7d501ab9887fdcf74989abecb398882d4c501eec8f4bdd901b3b8dcd3d3070195a0198e0302008953f7b5a4b747bfe6a3e341a3fee3b91bfd91e1bd15e1aaa19309a9dba0bf038df3e09507018eda18d8030200890af6a788b920c3befd8d2baa8af7b76c91d2d5b376f89ecfdd018cc5b6c4b10197ac82bedb07018acd18c703020089030304030191000501d8010701d4010303019a85a78cf50284859193b902b9858696db029b9cbce0a702d09cb1e3c95eb494a08d0193b489a3af0771bf17a803020089019ba8e0f6cf299fa8e4cb019feaa6b7f101a8edb1bab5029fb8af8ddb01adaef6fbd702a3f9f4cefd076fd31799620006660175bdd8bdc1088febc6d50182e4a4deef019db1bda1cb029885f6b9e501aad889c2f902a5acc2db93076c8f178b0302008902e6d49295ad01d3e58ad89102bf90a2bbe301f088c388cf02dbb3daeca101c8c4d3af8502b3efeb92d70768b416ee03020089040303030303040304036e005b0101000100
      (by decide) ⟨249, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block20 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨409,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block19 (.nil))
      27 267 0x30301bc99d9d79f7cc781e1ab5cddd5e6b1018f9a85e9a56fb0d9eeab2fde81f8b70ff4d5fdbd0701e8de1bff2d00066c01030301d3c2ddf1ad01d9bce2a0d101dcb9e4b8a301eea7f1c68f01f1a4f3dde101f79ef88d8501fa9bfaa4d70701d9921bb5320006019a0103031cc8d3ccb301ede8fac2ef50b8cf81dd01b898c5ecb11ae89aab9f01ec88c1a1db4ed895e0c90701c8b91aef2e0006320101b7cfffa0a54de380f2a918ecc1dbab01ee959ca7b701b99edd90b94fb1dee2bd1abb9fcbbf0701c3a71ad8030200890303040338e3f3c19d11ace8fac101899bf0e9f312f6d195df018ae5d9859163aecebeb501db9dd6ade70701b0ce1a830302008904036600330101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block21 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨397,1,true⟩],677,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 476 0x4030303018c82db9fe50285cd99f7a902c2b2b9a38b02aeee8dfdb702ebd3ada99964fa84d4bd01a1dfa4809f0759e81696320006320102fefb8a8ed34dfda7f1df7ad087ad9d0386c0c4929128f082b9df018295c1b0db01aee8a0ec990755ac15f20302008930000501c901d2fad1d48b7ad79efc9701daac9289f50380dcabe8f948e48683a702888dec9ee302e7e2dfacc10750a815c4030200896ea8b6bfb502eff6fba3b955e6c6ea9b24e2e7bfe701a5ca89f1e90ca0f7eacd018d889a9ccf074f9e15b95b0006630141e7b1d9f101a4a9c9a1e504e4abd89f02acaaf2affb018ce5d4e6b501efa7ecaea94fe2cee4e3074cc315a30302008901b785bd8c830289878dd8cf5fccadd5bd02d5d19fbba101ac96bfb88f01fe989084db54ddb081c9074bc21598030200890462000535010282f0edf1c509eb95e8e9688e8cf9cb01e89491b3f702c6b788c4d94db1b0bbfd01abd4a7ccdf0745ae14e403020089300005010103040302a3b295a2b90390dfffc18d01e2d1d7d3d76190dcb69302fccceec29d20b09ee7b102bbecb0f3bb073ff614a9300006340162fc85f7cb01dcefefd8870299e9e4c8a501bad0a9f8a901f7ca9ee8c702f1be88c98303aeb7fdb9a1073ec6149f030200890303030336005b0101000100
      (by decide) ⟨338, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block22 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨397,1,true⟩],509,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block21 (.nil))
      47 479 0x303030312ded5a9fd01b1cfd6acc16fc986a5f3069fc78dff01e7979897916389f889f52183a883a7070199e119bf0302008915b7c0b6ab078e9788d70196b8afedc56bbcb3e4c901fae6ccc9b701ecbda39be34ee9e189a10701938219885f000502c501f3a9d5cb950fd6858cf93680a9a5bb029bfe82b8c712808de1e95ed4d692ed0184fefaabaf07018ee518f6030200890303040333000501d7010701d301030301e4c99ed5e101a9d9c99c95018ca1debfaf02ada3e2b0cb028febf7d3e501d4fca29a9901b7c4b7bdb30774f617d4030200892bdd86bdd3029597fb999f01dfb7d4bc8d01f1f1aea39101bc9187c5ff50d0ba8bdb1af093aec907738317c66100066601029682eaa6dd029febccacc102a4dffdafb302c29aa3c0df02c78ed4c3d102d0f7b6c9b502d5ebe7cca7076fb117b70302008902b9e9e6e2b901caabd3c68d02c28a87f6d702d2caca9f936bae82d29d02daeaebb3b173cea3e6bb076bc8179a030200890403030303030403040301caebe5bcc33feefbefdf02e9fff8de9d02b8d8edcce101f39ab8e6af689dcf99cb22df9ab3990761e616d60302008901cbfd99cb9f3eee8d85eb02eecaf4a7e102bdc1fc9c9501f6fab5f9bb69eba9b48723a3e391ad075fbe16bc0302008901ce005b0101000100
      (by decide) ⟨254, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block23 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨397,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block22 (.nil))
      35 366 0x40301b4de9dccc701d4fec6858373a3968c9901d4848fb5cd72a8dfbce30192c987f59f30edd7fcb50701fdef1ce92f00063501769eb887e30187b893f7bf01908581efad01c3d295bec101cc9f83b6af01ddb8dfa68b01e685cd9df90701efe21cb42f000669010303588cc8a5b96699828d8d01e7b4fe81d71daeedb793019ecae9abdd01acd7a393b139c7e186bb0701dfdb1be92e0006019c0103030891a9c2d72cce80fcc33eecacd9b901aca2b386fd01bec0dee3f301e2fdb69ddf01f59be1fad50701cec11ba22f000632016df6dfa9d101b3c3ffc8c555bff4e7bf24d29fe39b01c8a3cae3950c9bb5a18901afece0a1830701c99b1b2b0007660104030282cda08aa93bd9f291fd01e79fc8d6a701b0c499eea34d8ac2f28d019596c2baa131dcebbe8b0701b5f91ab503020089040377b884e68501a3b8ff87c901b9b9bc98ab27e881ccd73de8beddb969e9b8fefd7fe9f68fdf0701adaa1a8c0302008903036600430101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block24 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨379,1,true⟩],711,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 422 0x303030325cbf0c9dd3cecf3eb8148bdb5bbd3018ea0bf9fbf0199f180f09101b1928491b501bce2c5e28707549016850302008901b19aff80c301c2c6d1cf9f078687e9ad3b88ffd5c10287f59c8a8f0299a0eed8eb5de0a4f2f90752ff15f903020089040301dae6bbdda702849ca9949351c9d3dcc901cdeb9c818d1b98c6c9c344ceb480af02a0d6f6eee507509415e3019200063b010401000601a301c3f092f89302d1e59be2ef02d8dfe0989d0382befad8b10389b9bf8ddf0397aec7f8bb039ea98cade90748d415a22e000a6a01040361e0efbfdf0183e8cef6ab02efa5a1879120cafabff5028c87ccd0db02ae8fac87a764dab9ad8d0742fa14e62e0006320102c8c1d78ebd0287c5ecd4810b83c8beb3028098e6ffdf03d6c2ea9102fae3b6a0b57ea1928ae70741c214dc0302008930000501010302b6ecd989cb0288e689c18701f1e2e1dce567cef3839950cbcb9ef722c4fbd6b30bc1d3f291073dbc14ad2c000633012f93bdabad02cda2d188f101f3c987e8a301aaf1f6c3af5198ada2e102efa7c180a50295cdf7dfd7073afd149303020089030333005b0101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block25 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨379,1,true⟩],557,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block24 (.nil))
      47 423 0x303040304000501d4010701d001030302b28de18bb70181b6b49ae301caa1fdb0b902bcf8f596bd43b5ff909301d58d91bbbf029df8dad195077abd189c0302008901b999b8a9d53da6f9b19902c4f3b296db0296e1cdcf8701d8e8ae92e95cf5ef9aad1efccfde8f0778bf188c60000664014adee1bcbb01ea8f8de4b702b9e7a3f8b50186bec6a1a901d696dcb5a72cea97b5e37cc2adc9e10774d617fd030200894cc3d6f09f01e2c3e9a2eb0185fea0e2d101f8f3b4c7b5019cadec879b02b2adfeb9e701d5e8b5f9cd0770d617e05e00086701030304030403028bdffb8bc57c8aedb4c934a0a6c98b02c39fbee3d701fbb4f7f8996bdfeaa19d23f5a3b5df0766b8179a0302008912fdeab7e902c0cafb99dd02a4dada9d877db994b18361c8f3b4ad29e8b1bb810df890beab0764831780030200890403030301b48e949ff31f90a8be8f018c8b81c3bd3c84dc8ad101a8ffb58fff1481c9ae9b0180fca2b3c9075e8a16d903020089030361c0e5deb501d0c5b2c6994beba4bb9b20c0a1f4e702949efce7c90aeae0d1cd01fec9bbc4af0759b316b40302008901c8005b0101000100
      (by decide) ⟨278, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block26 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨379,1,true⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block25 (.nil))
      48 555 0x30379d394f7ed0196c2d8acd101a4faba878328c6b1d2cf36fe93ad8153edd6e1e562a5b8bc9707029ea21df92d000601950178978ef9b10196d7bd98e501a5f7d4a8bf2887daa8bb37a7f1b89555e89fd7c96588b6e7a3070289f71dc02b0006330101a4ead7a2d5019cfeb1fad90199889fa6db0181c3afaee77dcd9cdae975e0f7b2ed71eae4deef0701fb941d8a2d000801f8017bc9c194df7ac68cfeab7a84b2f39176fa96aff576b8bca4db75b5888ea774f3ae838d0701eaab1cbd2900060197010303298ecdf4a12382fba0d51ffd91f6ef0dda99fc8b0ad4b0d2a504c8ddfed901c2f4d4f30701d8a81bf42b0006320173ded58bc759bdce97b301c7adfde6a978cae989ed01e6bb98d8e301cc9a91e4cf4488dba1c50701d2e21bdd2c0006640104036089bec4af0596dcf0bb01dabbf6afc101ccc29bdce5019f88eaf2eb4496899ef716dcd8b4fd0701becb1b8403020089040301e3f1e6c5b301fd85819c8f41d292fd4bfba2979158c4efc2bf71d88a999b7ea1d7c4c90701b5c81adb0302008962000501010371facca19b029080ad97d701d48eadad950182cc8ef9c946da8f8f8701e4dff085c301a8edf09b810701a1881a8b2f00053101e2e6a3b9fd01cbebebd68130d6f9f5d3028b96fea6bf70828cc6915987d4e29501dda28edec707019a8019d30302008901dea2a7b583019d879598df028ddceebbed4a8bb7e78101bae1918a8f79c5feedeb01ea9bd890f9070195c919c10302008962005d0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block27 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨367,1,true⟩],735,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 475 0x2ae8baec1df4ab28997ab0196c2eedf9101e3acdfd3f502afbdc59bdb4be49ff1a70197f585b98d0755db16a72d0006640101cdce8fa29301cbe0929eef01cae993dd9d01c59f9cd3b101c4a89e91df01c2baa18ebb01c1c3a2cce90752e41690030200896bbaecd0a921f0d593fd0382a5bb9ce701a5c6f4e7e30180e1e989cd3797d1cda112b2c5ef8b0751d916840302008904630005360102a7b096ffef65e1d2bdfb04fab09d8101e9a9f5bba50188c2d39aab02dbc1d88ab701fadab5e9bd074b8415ce2d00063a010701d50195bb96efab7ed5aab5e70286e89a9f8501e9c2a0feb902f1d590e7d701daefa4ae9302e3829497b107459215912d000633011de9c9fa810187f2caf8b503928287858f02a68792e5ab018680d7d78501f089d8d5b950839dc7930743d515870302008931000501010301c28ba9b1c702e9cbc6a3b303e285f6a940d98de5ed0194b99c9ee302bbf9b990cf038fd9c7c9c5073fbe14d82e0006330102cef7cdb59176ac9685850a86baacff0285f5b4c2db0199cfd8ead50383ecf1cdc90297c795f5c3073cf414bc030200890303030304030290acb78dd703b79add868338b5c8a4995ae492af9d01ae9ba5abb302d589cba3df03a8c0de9ff50738fa1491030200896800590101000100
      (by decide) ⟨367, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block28 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨367,1,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block27 (.nil))
      47 427 0x301000701cc01030302b1c2cfd8e3028fe983ddff62f0bfe8cd02b5fb97e8a1018982d3f2ef67a987f88b01f2c7fff2d9077ebd18ce2f000501ca0188d3e6c1f901beb5b4978d02b6f78ec197589bf7c0d301d0ddd1eadd0186bf9fbff101ff80f9e9fb077cb718be2d00065f0102bc89c9aef701c6c0dbd4a3018bdca4e6f969adede4fd2ec9b6f7d301f7acdbaaff01bcc8a4bdd50778bf182c00050195017f9ff882eb6cb2f4bba762fcb2d7c52ab5a880f920fee69d970e91e2d5d304dba0f1f10774ad189128000569010501d101040304035182b59b890190c6cebfdd01b0a8db92871b80e789833ae2f3dbad7aa78d8081019a8999d2ab0769e517ca0302008902d4859dc49d0294ecb4e481489bb5a9b301e4da919ddf188991e39102b2f9bf97f566a8bfdda70767a517af030200890403030301a1bae1dbcf20a1b4c8db02c2fcf5c1a102a2d985cac501e28caf818b60f381ee9720a6aba4dd076194178801930006350102c1fde5c79901f7a3c1daad01d1f6afe3f702deaedd8cb302b981cb95fd01eea7a7a99101c8fa95b2db075ca916e20302008933000501010301005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block29 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨367,1,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block28 (.nil))
      47 521 0x26f2e0e7c501bd89b696c935d2b3ed8b5391d9f897019e9d84cfd961f1acfddd01acfcd7d59f070292d01dfd2c0006330164fae3dab9768d97e4cd7ed6b1e9d701b28dce889301bad6e88d9d01cbe99c97b101d4b2b69cbb070283af1dc6030200893100050284019495e5e6ab01c194adb4e701d7d3d19c857cd9a3bbb9019398c7a2d701c0978ef19301d6d6b2d8b10701f1ff1cf82e0006019b0103036afa8c81d515b78d9b9901d5ead3e0fb01c0b6dda6c70195d59df3a940929f8ced15b0dfd9cf0701dfb11cae2e000632015885838bb330c394f18f0193f1f6a7fd1dacabd9910180db8d8fff59999ef5db01bcc880acc90701d9d41c972c000801fb0101a8bd8b9fbb0198e691e4b713d6a6a4f501df9a97b7e95a8aabf8a74ab3b2bda301bfeca4c1e10701c4e91bbd0302008904031fcbf3f78f01c688b4d69b18c9a1a3e10ac3fbfd855de29caccb03c1a9a9d756dfc9d99d0701bbc01b920302008961000501010301a3cfe098d74fcbf5b98325ca80899936c5a0889d0cc3aad8b301c5c6a096df019bc4aae6f50701a6aa1ac1030200894b8b9ef2a1028e8dec8ad559a9b18bef75e5d5bf8b01d7a6fc8ba5018483e7d8d901e5c58ea4f307019f841a88030200892dc888d39f0296c0b88eeb01fea4c9bfd16cfdb1e4b554e1c3959b24a9e5f6e70c8df7a7cd07019abb19f60302008903030403040303030199005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block30 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩],369,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block23 (.cons rankEightThird13component_63Block20 (.cons rankEightThird13component_63Block15 (.cons rankEightThird13component_63Block17 (.cons rankEightThird13component_63Block26 (.nil))))))
      37 178 0x801ac01040303030405000601010301fecfb3ce8101e2bf9febf552f2b9cb8f0281cbb784ab71fed0e3c555eebd81b901c9ab8fc0930701d2fa1b8203020089040303032593bcbe9f01fbb0e3978b58e9b0b3f101c095989f951dcde5bbfb01f3eb8c94e751a3d9b1cd0701c2de1abd62000633014784938b9901e8c3bc87ad01b0d680caf772dfbbd5b33af28098fd01dcb1a9959101a4c3edd8db0701bddf1aa703020089030304033500490101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block31 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨331,1,true⟩],811,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 380 0x30304031ebaf7decf028aa3cea4db01c1ab88d0a10189b1c8c4c540b982f08b02aca1d9b69701e3a993e1dd074cd516a031000633010197cdb8fcad56b6b2c5f101f689d0f7c332c4bdd48f01d297dc85e1019180d5cfa502b0d3f480f7074b831696030200893100050101033ac2a3b8fb238c8099b701dec983c1b50198a699e2e902d3e39d8ae702bcacf9eba369b9d3a3e10746b215e42d0006320141f684b0bd01ecf5c7c3a102c2b5a98cd315fcd6e5bf6bbcb8aef10296bbfbc1d502ebfbdd8b870743c415c72c000501a501056c0102a5b0c1eacb02d7b1a2c98702f0b1d2f8a561e5c0ce997ae5f0fdb701ace6d1dbf301c5e7828b91073f9315992d00073501a7faf793ef029a9dc5f8fb03a8b9e8f98103a9b7ccc3a5018dbdf8a8ab03a9f6bea8b7018dfcea8dbd073d8f1587030200890403030304030403030302ecb7a394bf02b6b8c8cf8b029bb99bacb179bd8bdc955ebddeb9bb28bf83f4870dbfd6d1ad0737c914c403020089030304036f00590101000100
      (by decide) ⟨405, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block32 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨331,1,true⟩],641,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block31 (.nil))
      48 424 0x602eb010403040303035f8ac5a3b97fa086f8cd018faae7e39701efebace2d301fff68dcd9d02a08bcfa2b102b096b08cfb0772c318ce33000802ae01068ba4c2e3649596fbff01939a9098cd6cf0e381e1019bf5dc9eaf01f9ffced7cb02a984c7f499076bdd18a52c0006320101bff897e6a51dc1a4f9c970deffe4cb029b9ef8a3f725caaacc9901cc85e0a29d029fa3bb8d9f0766ae17fd2c000802800101c6b3c1c68d02ccdbf8cad101e5efbd968302a4e7b4b5ef01bdfaf981a102c4a3b085e501ddb6f4d1970760aa17ca030200891eb1a2e6b36687c6f98f0189f2d982bd0a90b6a2912dfbc8abbf75d1ecbe9b0199bcfec7c9075f8417be5d0006630102cad0a7cb9701f2f8abcbc318f684d4d96e9ae2c3dd01f0c58dbaf30198ed91bb9f029b97bcb2b5075be417a60302008901f29d8384b5028faedcd4996eafafefdb01c5e4bcdf8724e58ffac941f6e9caad028087effecf075aca179a0302008904030303030361d5cfb1c301bfadb8a9df01ee99ace5ed019a9dcde08101c989c29c8f02a6e1ab94ab02d5cd9fd0b907539816e10302008903030303019d005d0101000100
      (by decide) ⟨320, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block33 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨331,1,true⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block32 (.nil))
      48 476 0x3030403019fdcb0d79f77a89ea2eb638e9588d101cbf8f580b501b7deebe69b018faad9b1e77b90d097cd0701da9d1cf731000602bf011cd9a797a33ae19bdcbf49e595ff8d01a3fcf3cee101b380edf1af01d188e2b6cb01e08cdcd9990701cff21cca03020089310006019b016c9e9bf2cb01e386daedc701a58c8ae0a5248a89a69901d8ed98aeb75cf7f893f31efda886d10701b8b61b2b000601a601af8185838d25bf9fa8b101dbe7afd0e33aab81d6af01f0d391fee16791aca48522b0b9b6d70701b0aa1bb90302008909b28cbcf311b3b9828f0194aac1c4fd01acaec794d131b8eb96ff39ba97dc9b01bcb1a09f890701aba21ba60302008903030403046400080101030403030301cc8ff9ada701c2dfc5929301be87ab84c901a1f68eb38d019d9df4a5c30193edc08aaf018f95a5fce507018c9e19f535000562019dfb8fb4c5089397c8c901d9d5aee9ab34d3dabc97028695f1dcf970adf9f0fd25b9fdfaff070189fb19e40302008904033993e1e4ab10e3a595a7018c98818ec51386cba1b9018ebba79ad7668aeacbd301e1bfc6c4f1070185cc19d40302008901deadafc48f3ba681df9b028ec3e283e14a8f8fec85029dacf090cb7aa5c2abd728e1ebb99d0701818119b5030200890191005d0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block34 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨331,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block33 (.nil))
      44 427 0x3030203060004030303040303031ccda490973e9fe0aec34f88febdd909c4b6dadd1aadd4e9f33c8091889f4ce9af97b50702fd9821aa3700060194011481cfa09b5fa48efe970184f5aeed9506d5efe0892ca78fcf8777c9cfad83019d9aef9c810702e7be20e62b000801cb0127c78689fd019ccdbde6a11ee1f6c0d30d97d7adff47daf39c9104b2c7e4d53ef5e3d2e70702c7e420852a00060199010195f4fea5c139aeae95b50b8b868daf71a3e1afcb4380b9a7c501a4b08f80d9768ce6f8d30702b0bf1fc92b000632010198e39e8be532c08bc189618db6bb8b01b59fcfd8b720af9293d97dc9e887dd01ac979381df07029fca1f8f2c00066a0103030194a592c7cf14d1b8dedb01a0d0d8a9a101b9a7e3ecc579bdf6f88b01c5d3a9ce970185e9bcd9dd07028ca81ebc03020089040303030186e3f0c3d17ad5eb91a50ac4d098bf01baaef0c0db4a9dd5c7f53e8fd095c901a292e5dc830701f7d71def0302008903033492b0b3b704cedee8e358a8fef8b901a0d69c82bd1db8aaa89301c4eceac7bf41cef8ed950701f1aa1dd603020089019900460101080a0104030200070101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block35 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨313,1,true⟩],823,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 430 0x2b4d5dceacd01a9acae92b10298988d96c301df9cedeeaf02ce88ccf2c101c2df9e9aa502b1cafd9eb707518916f12f0006330102daa7e7ce875cfe9bb9a301949289fbb973b7f7efad01aacbe6b1c30298f3c3b5ef02d087b1f885074fab162c000501a3010501010301acb195f7d101aee0d6e58501aff8b79bdf01b786f9e3fb01b89eda9ad501bace9b888901bbe5fbbee3074ab816b3300006340175faabd0c7029dd8a6c7a301b19cddd3c902a7e1c1d9cd01bba5f8e5f302e383f3dccf01f6c8aae8f50747b516952e000501a30105680178e896f3a10288fe93e8f5018a95b4e78f01aceff0ceeb2e8791cd8501be9d8ec2d93fb4afc0f30742e415e62c000632016dfbe09fad018abaf8f79102e29edf98a324d3f5b58f01fcb7dbd6a10298f6f4ae855dd2a6e4d70740d115d40302008904033200063901030301ebe19ee19d02f5cea8bbc101e6bee1d0f301dbf9e7b09f4ceaa0c5d101d6d7aa9ff547c7e3b5a7073ae2158e0302008903030403040302f5e599f9d5039effa1cf997e9ca7fb7cccb3a8c7019199b793a901bab3bee8ed01cf80c2d3cf0737ec14ed0302008969005b0101000100
      (by decide) ⟨411, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block36 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨313,1,true⟩],647,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block35 (.nil))
      48 466 0x303040304032ceed6cfbf029da492aa9b0284bce9e3e16fd0f6bd8556e9cdf6cb259afce9d70cb3d4a39d077c8619c4030200893ac990afeb68c9f2c7b702939ce6bfd575fa87adc902a0ccfba5e727a8d7e4c301d1fbcbdce107798e19a75f000802af0178f889a0a923d388febd02a89783f0a728a8838ae302acebfdfccd01d7c6fddae101acf4bdc9eb0771f618fd2c0006330138a9bcb58f018c92d9bf9b01b687a884a17abb8ef5f501a4afddbafb01f898fac58702a28dc98a8d076ca018d42d000801fe010284a5b3b7e702bd81c8f1d317e5f1bfb901c1fab1ecfd01dea8bcc9f3029784d283df02b3b2dce0d50765ef18a02e00056101ce97e8d9b943c9968ead01a0aefc8cd744dda2f39301a1c388f1bd16f4b6a6b173da9ca4db0764c018932a00066301028be6b5efa52d8bd9e0a962bbf7b5ab59a291fab7018ed2afcfb901f9b2eaf9bd02aee388cebf07618817fa0302008901c0abdde28f01edd2c1aabb0284a5f38ed1408ec9f68556e1fbda9b018488dfa2c7019adc9186dd075fe517ee030200890462000535010c86f4bee901a3daaba3bd01efc486d5e70482a6eaa34fec829ccd01e7bfb981a102b3a994b3cb0757fd17b303020089300005010103040303005d0101000100
      (by decide) ⟨323, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block37 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨313,1,true⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block36 (.nil))
      45 432 0x40301cac7c9b3c92adec5909d01b5f1afeda7018cc4fce0e33cd0bacf8d77eee39ac127faa188eb0701dbed1d2d000502c50106019e01018ae0b7a5c16598c9a3b552b4d2a2af01c7a6a6edab01b4c2afeca5018efac1ea997c96cae9930701c3841cda2d0005310183b8aac6d701adc3f7d2d34becb49b8901ca8f9bbefd68b7d887b30192c3a593af30ebe1dbe50701babc1c9d2c00057301c3ffd785b901c1d1c79dad48b4f78fb741aac7d79301b89987fcfd01b5eaf894f13ccea886fb0701b58f1c890302008903030403043500080101030403030301af8ef8aad5019888ee992fb4c7c4fb3aafd2e3c768cc91baa901c5858ee7ed01f3a1cdbecf070194a61ad33100056a01eda2fadfbf01f1fcd29dcb01f4a9bdfcd10282b6c4b6f50284e3b095fb0289bd87d487028be9f3b38d070191f31ac22f0006680101c6eaf8a08101bdbff2daf501b8eaaff8af019ce99fa98b019893dcc6c5018ee8d781b9018a93949ef307018da31ab203020089018fe6abe3cd65fe94e6f1518a89a8c301e8c3a2feef01d3cf97c0c101a9e780c3e50194f2f585b7070188b71a9103020089040303036a00570101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block38 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨313,1,true⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block37 (.nil))
      47 353 0x602c901030343d922a20082030303034dfe1d8a008212000501c801acbbd3b0977fc5a19fb311f2b3c0f939bec6badd7a9b8288b34da4cff7cf018e818bc5a50702dad020fa2a00060195017186d0e59301889c9d82cf0193e78391ad25d7c5ccb131a2abdb8f48b7f7f8cb5482de87a90702c28020bb2b0006310113e8ede0af40e8b9edcb01b3e0edbbc10181eeb6d4c53bf5cf93eb68f59ba18722fcb3e0ad0702b08f20802b0006670103037ec9b082cd019de6a687b14d83b8edc301aada9afbef59f7ade2817994a3e6e528b1b6ccf707029bdf1fab03020089040303030188ee8398e301a8cdcba9ef5493acc19d01b3b284f4c15ef7e68bef7ed7ae9cfb2a9d8fb4a9070285f71edb61000635017d8cdaac850188d7ac8d89018ebcd4fdcb01b19ccaa0d701b781f3919901c2ccc4f29d01c8b1ede2df0701ff9b1ec1030200890303040303030ca20b9e008203037cf70df7008247005b0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block39 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,true⟩],295,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block34 (.cons rankEightThird13component_63Block30 (.cons rankEightThird13component_63Block29 (.cons rankEightThird13component_63Block38 (.nil)))))
      35 175 0x20304030203050700052e010601000619018201000510010522010600040304001401b701030304030500030302030500040303030403030303036bde9d9aa754c69f999301aac1caf3c964f9d0f08d01baf4fccac301a3dcfec9af36c9d4ede50702c49c1f92420006330103035ddfecb8f10496888be501a3deecd89f63af96b3fb36caa49db501a9ae96d3a97cc9a4bce30702a7d01eb7030200893100122c011a1c0104030200190101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block40 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨283,1,true⟩],861,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 379 0x30301d0b1c19bcd0298cce8cbf102bcdabca48301b9b7bcf48f01ddc590cca102a5e0b7fcc502c9ee8bd4d7074eff17a80302008935000602a20101cdcd94efe301bcbbf3bfe10249ee16f60303008904030296f4b6c8df0886f8f3ab36f3e6c09102d080f88cf512a6cceadb7080a884a7019eed95d18d0747be16e30302008904034800063a01030302ffb1bb80af7fd999f2bb02ffb6ef98c102ffc1d7c8e501ffd5c781eb02ffc78be0f701ffdafb99fd074180169a3000060198010403040302def39fc89701c580bdcec302bcccd2e7d901f7ffb9a6dd02efcbcebff301d5d8ecc69f02cda581dfb5073de215f70302008902ded984c0b502e5a9fdcdf902e8d2ba94db02fcc5a5bda702ffede284890386bedb91cd0389e797d8af073cd515ef03020089289af1ddd922a0b1bced1fa391acb70db3d0c9f30ab6b0b9bd04bbf098d101bed0889b073bdb15de030200890196000501010304037db2d2ae810193bbe3cbab0238ee15be0fc00303008919005b0101000100
      (by decide) ⟨430, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block41 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨283,1,true⟩],685,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block40 (.nil))
      47 511 0x1f6a69bab934de49cc8af0182d0d2e39d01adc0acebf101e2ace386df39eae4a3fb6ed79abee9077dff1aa22c0006320151bba9e2d501ec8eefbc99208ceaa19b01d6dbd3a6870ad9ce8b8901a5ad93e4cd01f2d6f6d1af0777dc19f72c000801fd0101d2b8cba1fd01d3cac6bcc142dcfce6b34692eeb5ff01d892b3a6d101d9a4aec19548b6e4eb870770d519c00302008901d0dabaaee30482dca3ff01c2f4a5b58d01a7a7fbc1e140fc8cbcaf0199c1e6c88b3395f7c2d9076f9319b35c000664010193e587fb8702a3b8cae0f301d6a3a6b8e931a1d7fead028e8abf8ca373dff6bc8f26cad29485076bad19990302008906f8bab485029c83aedca90290b1ceadcb01cac78c959701bef5abe6b901a7d1eb88fd019c808ada9f0769f8198c030200890463000534014c8ad5b1b31e8f8186cf01a3a199bbbd19ae9cbb91019ec0b4efff70c4e0c59b01f5d6f8fa890761a618ce2b000a6c0104036382b6c4bf0184dcb7e38b0195c9b8b2b101fad7bc8e95028bc4bcddbb02ad9ebdfc8702be8bbecbad0759d5188830000632010195d1f1f5dd01bcb0a1b7e12ba6a4f7b3019fc1b3bdbf0eb7b6fd913595e6bf9501ecfe92c1c70757df17fd030200893000050101033effed95eb74e2fce8e702ba86c0fb850186cbf7a2b902cbefbbb4d72ceed2b69301f29296c8b10752aa17c70302008931005b0101000100
      (by decide) ⟨342, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block42 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨283,1,true⟩],523,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block41 (.nil))
      47 473 0x52e180c5fb01a4b6c6b740af80b6b51bcb8097a95ad5ca87a709998087e348a3c9f7e10701d7da1e982900050284018e8781d0dd698cf1998156cfe8fd9301bec492a4df01ac878a88f101878cf9d19574cff1b5a70701ce9e1dd80302008919e6c29de305f2aecfff01d58ba987cd0199aeee9ea1018fb4e4b7af7bc0d0e9cb71c6c782d90701c8a81dc3030200890303040364000501d3010701cf01030301cf82c2eb9721caa3a9c301bbe4b884d90195a8a2b7dd3ecc92d6f301828a97d19f2bae87f0b50701a4831c83030200895cd6f2c1952af3dadbd912828ee8fb6fff95c4a7578dc9d1c925aab1ec8d0cb8e5f9af0701a1af1bf15c0006670126a384a59b018de5d5a79701c1c6fde8950ce181b78940c2a9f88701a884fafa8301dbe6a3bb8107019ca01be02d00056e01dea599fdff01e2baf1eacb01e4c5dde0f101f186e5a6d501f391d19cfb01f7a7a989c701f9b294ffed070196f21bbe2f00086d0103030403040303bc91d2e577c5c5dde901b1ca9fe3ab019485f0f73b98dff6b901afa29481bd01e9a6ee86ff070189991aed0302008901d4aea8cc89028484b9e4dd10e5d487e7019fe887d1e301b7d3909e8d01e7a9a1b6e101ff94aa838b070185fa1acf03020089040303036d005b0101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block43 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨283,1,true⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block42 (.nil))
      48 260 0x702810182040200051f01318022d204000620013ac522910400060a0142c321d2008206000601d5014ddb1bf70082040303030ba1dcafa101b1d1c4d4b501aa8aaeedef7cdfac86cb759896a0856689ead2f95ec2d4ecb30702a1d920a6350006300159c090c3a701979385fa935a85a1f4c95b8fc4d78d1e81e0d1c35bd4d688af1ec6f282e507029aa2208b2a000666010403569f848a8f42a6f1c69b019982daa4e15d9aa2d98501b3f68bb7cb019ffdf8f3d735a9fdd19d0701ff9e1fa503020089040301c0afa7af9301a3efb4bfef0195cfbb889d408fe2bab131efe982df15aff693bb078ffcdbe90701f3941ef40302008964000501010301005d0101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block44 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨277,1,true⟩],909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 345 0x40301bddfd9f101d4ddd9a2e502beadd6879f01eeb2e8cefb02d882e5b3b501c6b5b1f2e902b085aed7a307498417830302008904033600063801030343cfa8a6e1028a99aadfd501b1e08ae5ef16c58db7cb02b5c8afeaa50184d5eff6d92c9ccffcf30742b416b82e0006019701040304030290c9e4e5f959d7b4ce8d02ff82a9c09701db8fa5f6d37fd68deadd02c9c7ead0f101ee8ed2c4fb073f8e1695030200892799a9f7db01f8b9e5f2c7019fc38486e50d88b8d2c902b79fd6b9970185b292e1d32cbbb0f5f1073dfd168d0302008901b1a09b99a714b3dde7e30189eeb1ccc93b8adeb38d01b0c5b297f313d8f4e6af018993c8cb95073d8015fc0191000a3a01040302f48ac296ff6cffadf5ab02fac393b1910387b4b5e5b50283eeebd4cb038ded86ffc7028aa7bceedd073a8c15db030200893400060c01098308d2008206000501010308d108c8008207005b0101000100
      (by decide) ⟨454, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block45 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨277,1,true⟩],733,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block44 (.nil))
      47 517 0x1fec190e6a379f3aea8ef01c5f9e2b38d54eb85cce101a0f1b9d6ff1ca3d799cb68aa8ba3e907738e19e3030200890197dbe7b4cd2c98ddd0f10295bbd685a301f1f6f680af01bc95b18ec150d2a7aae51af0e2b8f70771c719d65b000663010193f58fbb8901f4eba4e0dd0193ba9e8c870192c4bbae833193b4d9ad019289c9ff8130d8c3aaab076dd719bc0302008947afdfb9cb01a9d8f0f2a701daedb9ced501dbe6d8d5b9028cfba1b1e749a29dc7937ab6e6a3c1076c9e19af0302008904620005340128baf7abfd0188acf2fbc11fbc87bed30dbea7e3ff01d6a18ef0b104bfb7f6d501cda29f83870763b418f02b000637010701d301fbbaa2b59177c0938b8535c38bb5ff02a8f2e2bedb01e6f5dae9d562fbcbbfc920fec3eac3075bce18aa2a0007690188bbe8f9a3018096a08e8f029cfff6a4bd02848f9be3815efffce1bf56dab3f6ab01f3c48a8cd90759d3189e0302008930000501010302edffa38533edbb81894cad98f08b01dfabcc8a9701f7eba9f99902a8eae5d79d02c1aac3c69f07548e17e82d00063501019f9fc19fc301ecc7f3c8df02939c8cddad01a6cd999e9101cda1b2b2df029ac9e4dbfb02c19dfdf0c90750da17c80302008903030303040301d6fb9fb5b5019d83c4edb9018087d7c9bb02b2ba8fd2a70295bea2aea901dbc6c7e6ad01becadac2af074bbb1796030200896c005b0101000100
      (by decide) ⟨366, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block46 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨277,1,true⟩],571,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block45 (.nil))
      47 430 0x3030303000701d201030301a6a8ecd4f901b9ad8ba78d4cf9e99d97018686c593d319d3a389dd2cd7c1dbf101ac8f82b7fb0701a7ca1caa030200896494c6aaab01eba3a18ff701b7e0a3e5c570e389a1c93da08bf79701c4aee6dce30190ebe9b2b10701a4ee1c986000066601018989ef93f501bc839edcb901d5bff6c0db7dedbd8bc70197aa94efe901caa3c4b8ad01e3e09c9ccf07019fd21c86030200892a8bd181d10190e7b3a3c501c495a4b4bf0e83f0ab9b41b1e1bc9501a88dc3de8901dbbbb4ef8307019a941be46000086d01030304030403018f95d1cccb018cfdb0fca7018bf1a0d4950185a8bee3a901849caebb970182848deaf30180f7fdc2e107018c951b920302008901d091a094a70cd8dae2e32dd8a08d8901f3d5c08aed0f9db5af83519cc083cf729c85adf5070188ed1af303020089040303036284b6acdd5db9f293a101e1afa4889301d3cfd7bbdf4b8fe1adb146c59d93f501cabacf88e7070180dd1ac601990006320101a7df99b2db0289a5b28a9726d5beb5c537f588bbc968d894e7a701ca9eadbee301fb81b9eac1077aa81a9b030200890303030334005b0101000100
      (by decide) ⟨285, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block47 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨277,1,true⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block46 (.nil))
      47 313 0x303309922c00600060a0139942281008206000601860144a020ab00820407000579014e8c1ba400820303030350e419ff00820303040301b08afbc7c164f6a6f4b5019dfeb3b28f79e5a387ab01b2edafc58567d8daf1f901a0e0e7afd3070284e21fd00302008904035194e1bedd04bee6e7e13f9092f7f31b86f5ea9f55d8a1fab10982a7a3b543d3d3b3c70701f8b61f9f0302008974000501010351cfb985f5019feeb8ffb901c6fdf8fc9b1b9abdd7a742a9fdd4890190c8fdcdcd01b7d8bdcaaf0701dcb01ec2030200890190d5bb8d83359494d2cf70c2bc98ad309cbeaf816bcae5f4df1089bfbaab4bb7e780890701d2da1e800302008949f1c3cacd01ccd2faa6b139bbedba8318d0c198ef5a819cc6e1089aeb88a549cbc6b6970701ccd41deb030200890303040304030194005b0101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block48 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block47 (.nil))
      34 79 0x20309a906c8008208000c2401060801020304030205000d0e0104030603000946010303020306000600060801030100061401820403030303032687238200820d0020200104030200230101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block49 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨241,1,true⟩],1155,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 102 0x40303030efe0bb50082040b000716010de90b9f008203030dc80b960c000518010722010cdf0b86008203030cba0aff0082030f00060e01e90aec0300061801050a01b90ae20082030303030baa0ade00820403040303030afd0ad500821b00590101000100
      (by decide) ⟨577, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block50 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨241,1,true⟩],979,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block49 (.nil))
      47 349 0x40302b4dfa8e4bd01faccd6a2a13686a4cc9301d6c8bdefbf12828c99b102a6e9cac19562a398eb870748c417e2030200890daac5a2d702b6f2c8b0837ad9909cc904b8ecb69d01999cedfcf371e7b7b08f0286cbb8f6e507479f17d90302008953ffdbaec32ea5b0c4bf1bb89b8fbd01ffada68be101ecc090d6df01c6e5e5ecdb01b3f8d0b7d907468f17c7018d000a019f010403248083cfab45baebedd70284e0f7baa50c80819ab901cba68ce78701ece0f585b34ef5d1d7910742e317a42d0008350101a2d1a5a5f97db1a2fcad029caef6cd9701acceefd0b302cbccc3a19d02a6acc0f7d1628eeafd9b0740a2178a2d000833013be5dab2df01fbd3d2f3bb01a6f7fd868113f79e90f502a8c0ecbf8b7f89c0e4972aadeaf6dd073dd616f10302008903300005100113df0bfa00820303040304030303030311c20bdd0082030310da0bd80082030303030fe40bc4008228005b0101000100
      (by decide) ⟨489, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block51 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨241,1,true⟩],809,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block50 (.nil))
      47 369 0x601ca0124888dd2b51edc9ecaf91c86a7879b0c82d9f0e709ace2ad890480f3a5cd01aafbe1ef0769a61a8a280006300129c899af8f0292928ae1ab01faa6e2ef916ba2f3c1f553b7cbcfdb23e0fbeba70bf5d3f98d07678519fe030200892e00050101030b8ad8b5d934bb869bed49939d8ef701c5a4a6c1b301d9fcbdb4bd0283aceb9ad1029885828ddb0760d619c32d000632010bb7e59cbf01daaeb687db01adcc9ab1c101c9b9fcc3f5019cd7e0eddb4393a9c1a716b18deb8d075ce119a22c000501a1010567010ce9f4b4e943da81869d01f8b7f1d3876abcc2ff83029f9ab3cbed23beebd58101d89cdca1eb0756de18ec2b000632010181bb899ad501d5ea99add964d8cea2fb2b93d8b3c701f0d4b3d1a90eb19dbbed01d3f1f8d9cf0753f918d7030200890403030304030403030301bace98bf8562b7f791c901d9e39d8fcb02988da6b0d748cbdf859902b7a2ab819d67e0e3d5df074caa188803020089030304036e005b0101000100
      (by decide) ⟨404, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block52 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨241,1,true⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block51 (.nil))
      48 425 0x602ee010403040303034cf9168200820195aa82db935dbedd9baf41c98abbbd7dd1b4afc161dbe1cfcf29f0bc8feb0dfae9aff907019da61cec36000802ae0170afebd101d98cbc9ce501d0b0b7f3bf019c889dfbdb0193ac99d2b50181f490ffe979988cd6c3070193fa1cbb2d00062f0140e8a7a3e748fca2cfb34d86a0a59965c292a7fd69cc8ffde371e08ba9af75ea88ff9507018ccb1c8d030200892d000501cc019beca4dcaf01a9bcdfdffb01b0a4fda1e101d996aeacc501dffecbeeab01edcf86f1f701f4b7a4b3dd070184a71bd1030200894bb2f0dce1018aa1bdd59501a9d8e491af6cb5eef5eb018bed95b28501cadbe2aab901ea9388e6d3070182c31bc3610006600133a5c5f88d01b8e197b1b17cc4a99bc3118cc1fdaf01d2e581ccc15aaba5a0e51e8eb78af7077e881ba70302008901f7d1c1fad7749480b1a332b59fccc901a7ee889acd668fa7b5f301e2cabcc1cf01a0ebdbdcf5077cb41b99030200890403030303030198a1ddfbf101ccb5d8c53ba6b389df018bb980ab9b01c592fddcb52ebdd5b9896897d2eaa30772a11ad60302008903030195005d0101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block53 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨241,1,true⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block52 (.nil))
      47 99 0x3030200080801040302000558018201000823012acc20db0082030331cc20940082030333cd1ffe00820303041900060a0105060104030303030343e81b950082030345871ab600820403030345ef19de0082030348a618bf008226005b0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block54 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨241,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block53 (.nil))
      34 102 0x400062601020100054a0103030303060004030209000e1401ae0784008205000c2a01020307cc06df008202030600020304030211000d0e01040306030009260103030203060006000608010301000614018201000c0e0104030200350101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block55 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,true⟩],243,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block48 (.cons rankEightThird13component_63Block39 (.cons rankEightThird13component_63Block43 (.nil))))
      36 267 0x7f782f0db4a9bdcbae11ea3eaeef51fe7a7d0854c9088b49536948fce9f0acd8d9ad74cf1e6e4dd20f9f598f10afdfcb2fb0a1cb207d104f203020089030305003ce0f096cf11ce99f09d17eaf6b5dd49d0dae1dd4fedb7a79d24dae180eb37b0f6d1ab0c9ea0aaf912bafcf0b943eaafdcab0a19ef07af04e87a000753010559010500030303030507000701a70109f692c4e30d82c2d8a5139ba2ffa944e1a5b7c94afa85decd4e86b5f28f60d0d6e79b63dd86fadd69f5e7a1e16d8297b5a30a12bb06c004c403020089040305004100060801020304030205000d0e01040306030009220103030203060004030309000614018201000e20011e230104030203050500200101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block56 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨229,1,true⟩],943,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 466 0x403030301cf85a3c6d10280f3f489857ec28995ff02948dfadd9b0191dc8fea9501c3cae0acc94198f5b9c30750a918d731000802eb010403658cb2d7e9019189a0a7bd07f1ce88a7018be896f7a302d0c4d88d2ecdb2a7e101e3e1f296cb074cab18b10302008916f4a9f7fb01f4f1fb91a701c3dfbd9aa501dd9396d7c901ac80d8e0c749dbdcf2c318c99efbc1074afd18a70302008901cde6d0fce701d3a9dfb0e33483c58dd944ccf0a9cd01e9b69980d301eef9a7b4cf4fd38d91c50749e518950302008901910005010103040302b5ddf195af01b1e8e79fab0295e2f9d49101d5ed8ad1d502b9e79d86bb01b5f29390b70299eca5c59d0746a317f13200083701028cf5c6fcf501fe8b8195f901f6d5dea2bb01ca968cedc701c2e0e9fa8901b3f6a4938d01acc1819fcf0743d117d62f000833012880deb5e3489dd6ffef0284849bc0ed0daaf4e7a101c991b9a89f01e9aeb1f2ab4de4e5fbb90740f417bd2b00063101030317cfa7c2eb01fe9687b9c712afbb97c507efe2c0f97b9392bca702cff695d375f3a69181073ef3179c030200890303040324dac7acf77eadaee2a32ae888cbf937838b89fd63ecbee4d33d90cca8ff69fa8083d5073cf1178610d1030200896100590101000100
      (by decide) ⟨471, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block57 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨229,1,true⟩],761,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block56 (.nil))
      47 339 0x4030200060c0146b515a10082030308000701d201bcc6a4bf8134f19bdaf575a2a78ccf01ef91cbefab278bb7d9c501a7edcebcf901e89ed9eed3076ee81ae12b000632012fe6909dc314fea3c8bf07caad9dfd01c1c0c1dfe101b48ccbb59f0199a4dee09b018bf0e8b5d9076cb81ad40302008930000501010301b3d7ec9bb551c1eee99901aab5f0dffb0197f1f9e98701f0e5fbdfe9018ecffeadcd01e7c480a4af0765df1a982f0006320143bff48ca301a1edbcc7df01d184a0e5bd01d2abc88c810281c2aca9df468ec2d9ab75a5a6f7890761cf19f50302008903310005680101cd91f293e501cf9082e8c93eb69eddcb44b0d0dbf701d788c5bbd901d986d690bd48acf285bf075ba419be2c0006320101d1a08f8ba103a5d4dbd501c3c786a1af01a894f4cdcb4197d7b5e5019abbebe3d933bececbf30758ac19a90302008904030303040336005b0101000100
      (by decide) ⟨380, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block58 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨229,1,true⟩],601,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block57 (.nil))
      48 125 0x30303032cc61f93008203032e881eff10000612012f9f1e0300051a0132a41ec60400081a01040304030303389e1dec008203033a841dca00820415000515013ccd1bfc0400060a013eeb1a9f0082060005010103428018ad00820303429217f800820403030343c517960082030343dd16e9008221005d0101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block59 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨229,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block58 (.nil))
      42 77 0x203020306f706c20082020b000d0e01040100050e010638010303020306000600060c01061d010c0601051601820303040304060008010103040303001e01011a1c0104030200190101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block60 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],1621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 112 0x30313b20fad00820303138e0fa90e0006280112980f940400080c0111c90f8c040006420103030200060c0110b00ee9008203030800051a01f20edb0300050801e20ed7008203030fc30ed40082030303030f9a0ec70082040303030f820ec300820303040304032700590101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block61 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],1455,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block60 (.nil))
      48 83 0x3031d8310bb008203031bfc10af008210000830011ad5109d008206000a340117ba0ff60400050801f70feb0082030316d30fe60b000c100115930fce008203030309000704010403030304005d0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block62 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],1261,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block61 (.nil))
      47 107 0x303030331f112aa0800061801050a01c1128c03000638013088128300820407000516012ed911e7008203032da911de0082040f00071a0127fb119500820600060e0121eb10e20082030303030403030303031edf10c80082040303031dfb10c1008220005b0101000100
      (by decide) ⟨630, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block63 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],1071,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block62 (.nil))
      48 106 0x30100061001c415db0082030304080007420135c715800082030335a314ef0c00062a0136a814af00820600050e01be1482008204060007160136c913be0082030336c713a500820303030304030303030334fd12f500820303348712de0082030328005d0101000100
      (by decide) ⟨535, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block64 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block63 (.nil))
      47 98 0x403030330d21aaf008204030c0005100105290132e319da0082030304090005200133cc18fe0082030333b418df00820303348418a414000810010403030334b817b90800080c0134f916f0008206000501010335b716ad008207005b0101000100
      (by decide) ⟨454, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block65 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],733,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block64 (.nil))
      47 110 0x3031e9a1dc3008203031f921db40e0006120121851d960082030321f11d870082040f0007270125eb1cbf00820303080008300129d11bef0400060a012a9b1be200820600070101032ce11ba30500060a012e861aff008203030303040303032fe31ac5008214005b0101000100
      (by decide) ⟨366, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block66 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block65 (.nil))
      44 133 0xeb2dff98d34c4b6c89323f78c95bf58ede8a1df48a0bdef8b11c1bcedb13cca95a69505eb94a4bb528ec1c2c71bafc0c0ed0a0dbdba77cb0302008900000303044100050e01061201030302030600060006080112160103030403040500071001060a0104030200080801070a018203030303050032010112140104030200110101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block67 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,true⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block55 (.cons rankEightThird13component_63Block54 (.cons rankEightThird13component_63Block59 (.nil))))
      28 391 0x4030303050019d6fcc48320d5a5a4c12ed1f6e5bd0dfffdd8e51bfccf99e122faf7fa9f04d5a9f2f70bd3d2d3b519d0a494b120ceccf4ef0a2bfc08f9059d3f000802f60103030203000d530137ffe593f330a6cad4bd20f495d5d1418a80f39131d7cbf4a529feb1b4ef49bbdc82bb41e2c1c38532b08cc4992ad6f284e30a06a2e20182e939000564010a02a7010b5a0102030403060003030303060004030203060046b388d2b7058cb6c7a934f5e8f5ed4ed3cee0cd25a1d5ece13d96af84831a9befcaef3290c8e29108decfeea520d3a985c70a0db6d87a834a000c48010403060056bfebb5a91d93d889b705cd97cdb35acec6c0b343888684af09dbf2d8bd1e9a97c0913fffeaafff28b9a9f3fb4a9efce3e90a0ea3a078dd03020089004100077b01020100147b011969010303020305004dd990a9ab1cc28e958d0a98b8bc9d17d3e894b505aa92bbc52497bef6f33d9eecbbef0c87eaa7d149e2c39ead18cbc18a8f0a22fe08a40587030200890403054600060a01820303060400180101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block68 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨199,1,true⟩],983,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 131 0x40303031de61a930800050801931a89008203031eeb19f50b00071001053201208719ce0400080c0120e119b20400080c0121cb1996008203070005100122b218f300820303040304030303030323bc18c80082030323c918bf0082030303032496189f00824e87b1f48d3f9cfe95af023fdd189211b7030300893d00590101000100
      (by decide) ⟨491, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block69 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨199,1,true⟩],811,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block68 (.nil))
      47 57 0x303040300131401090801070c01030303030400080801071c01820403030304030403030303031cab1abc00820303040317005b0101000100
      (by decide) ⟨405, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block70 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨199,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block69 (.nil))
      41 319 0x401000502a6014d9183b9e51eccee8cdb0f8eb1af872eaea7bae71eefeadd933df5c3acc90fba8d93cd2ebfe5e3831f81a985af3e8781d4e50a04a1e00182f339000649010801ef0106004f8df3edab4df2b3cad54bbbb385a93883aedac935ccae959d34b0edf2c72d8beca2c32bf0abffed29b9abbac1289deb97eb0a05b9a10181c13b000654010a0c01020100070194010203060056e58980d133e2879caf45abe2b3ab22d9feac8b34a3d9c38711a0d7dee545fde9a3d922fae7bfb734c4c2d6b311c1c0f2910a0a84d27b923c000844010403060014fec097fb44e6ebe58547e4ebee99038295a6b9068095afcd35e8c0fcd73ee2c1989311f895d49d14f695ddb144dec1aabb0a0bf8ac77e0030200890000030302030600044900071201060c0104030200090a0182030303040027280104030200290101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block71 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨193,1,true⟩],991,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 78 0x606010c400105010103040200150a010a1e010814010403040303030600060601052701820303030319ad18ce0082040368d3d5c8db46fcefa6c90240db18b711ce030300892200590101000100
      (by decide) ⟨495, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block72 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨193,1,false⟩],331,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block71 (.nil))
      47 127 0x49c5ababdd3efdf1ebe329eefeebef34d5d2b98f1fc6dfb99b14ffa5f9a12fc1c2dfe524fa899feb0feb969ff705a3dcdffd0a0a86ce79cc0302008900000303020306000303034700092c010a24010303020009080107100104030200060e01030100060c018203030403040307004801010a0c0104030200090101000100
      (by decide) ⟨165, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block73 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,true⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block67 (.cons rankEightThird13component_63Block66 (.cons rankEightThird13component_63Block70 (.nil))))
      28 264 0x9c4ef84cf2fe1b2f4890fadca9d951c9f9decb932a1edb0b92287f984ff2dd9afb68b1dbfbb8ad133c28aced123a896a3970a4a990b8705e00302008903030540000901c50102c0d86e83008207000801010864010303060300085a010501a201040306000303030306000403020306004fa78c95910b8a9deaef278be7e0eb10bfbda0eb2cc18796e73ac1ec91e53ca8f6ceb94aa9dbc9b7148dd29a93228eb795910a08ce8c7f9048000c4801040306004dac82ecbf52dbfcddc109bb8793850bb9bbf6e51699afd8e91bc9a9c9eb3be984eff74198fee0f94bf8f2c2fd51a8ecb3ff0a09c5f97de203020089000042000a0c0102030200050901820203060400340101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block74 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,true⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block73 (.cons rankEightThird13component_63Block72 (.nil)))
      33 302 0xc08010601a0010401000501d50112b0ecc9b7119baebf9d0ef0b2aae923abbb8bf52180bef7c11feb80eda718ea8cb08b17d4cea5f115a9d291bd14949487a30a018bff0dfe06b50302008903030500098e9fc2db0ff897e4811dcc88a6cd0ceab382f11abea3c5bd21a89be6e320a3cfc6b3278dc7e7d90ae19ac29111cb92e3b70a7cd70da306a203020089040305000303030305000403020305000203040305019400073001030301d3c40184f50082020302c2ca6bf8008221f395eec73ec6a4f8ad0202f7b00183c00303008900002a000a0c0102030200054d0182020306004decb5fff719e1d1c1e906cbaaecbd1797ba8fbd048193ba9124f5d1a2f340b1ffc9df0ca79b8bd14e9096dd951a85b29f870a07f6b57d8503020089000003030403064800400101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block75 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨47,2,true⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 239 0xd8edcd1cf0ce2bcf4e50210bfbe54a8030300890af0efc0e514b68bf3b7021084fc53aa030300890d9be3dbdb1599dda789020fdfc75392030300890cc2c5fccd14fbfe87af020fb28752c94c00052801c58ba6f113d29595bb020f86975299030300891586b6a7ab17e7f8eaf9020ecb9651d20303008908ffaad39302ffe3c6b1020e9ac950f7370006200103f203df008203030600179f8fc1a507dfdac0b7020debf850b30303008903032000050a01f90596008204030303079d058b0d00051e0105200105fa04f80400050801cc04ec0082030305b204e80082030303030403030303031700590101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block76 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨47,2,true⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block75 (.nil))
      47 485 0x4e5adb4d712b2a0c4dd022987d369be0303008915eea5e1e507a4e1f5f70227efee698c24000502ba01c8c8cfdf04edc2eff50226ba9d67f90f00063401079a06930082030306000bf8e2fed114e3b2b2db02248cc666eb1a000501ca01d39ba5af17d6efeaa50221a3ab65890f00056601030dbaf7f6cd04bea7fcef021edff2628d0303008909d6819da30bcfc98e81021e95b261e50303008910bbb3b0c716a4a2c3ad021cc3b461950303008902d6cbbce111d7fff28b021aeada5f8c0303008905d8e88adb01f2f883c90219ccab5e9f6100056401b6a7d9b109c580ccdb0218dbd75cf00f00052801ecee82c714dfb689ad0218a5f45cce0f000501b401b7c888ab0af08bb1d90217cfa45c8a030300890bc2cddbfd0c9eb7f89f0216dbfa5b22000514011498dda5a50f90bd90d70215eee75aa71000053c0186bbe49f09b587a5d50215969859ca0303008906dce192911384dcb99b0214cfb658ef030300890ebdd9d9b504e9f39de702148bc958b30303008903fb85b5ef01a981e7a50213b0f257dc03030089048188fed709ddf6aebd0212e6d356ea030300890cb1c4affb0cc3b4e9c90212a08556b20303008907bba7d3e302beb7f1a10211bbd755c6030300890f94db81b915ecdab3d30210fbfa54c203030089019f005b0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block77 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block76 (.nil))
      26 168 0x1dc90908cc709c3adcecd49b085aeed0337bb05870299030300890403051e0005010106060105760182030304e6f22dfa0800052d01f6e81aa70082030308ef85179d0082030309a3b415fd008203030a87d413f1008203030b93bd11bf0082030307ea8d10ec008203030cfcfa0ea700820f81eb99ab15e6b590f9022ca4b06bf50303008915bcc59b9d0fc78ab7ff022aa7c26ad70303008964002d0101050401040305000400
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block78 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨43,1,false⟩],859,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 120 0x81e0108b9e8c2af02e8cdc0e50204d0b63fed10000766010b3c0102b6bcb3e907c8aed7a30204a9fb3ee510000a1a01018ec5a7f5079be8d9a7020498913eb01000062a010403060300062601062201051a0105f4f1a4e505c9a7a8f70203e7be3ce7030300890000030306000403061d00400101000100
      (by decide) ⟨429, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block79 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨43,1,false⟩],753,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block78 (.nil))
      29 233 0x1aeefdb9703a3a5919d02069ac744dd100006019d0102a7d3bafedd62c6beaa9f02028af68503c2d913000a4e01089006f400820407000b540107dc06ec040007018c0180bfacd102d5bfe49b0205d9df43b403030089040335f3f2909b11fbfbb0890201f5939c03ba8227000a5001079906dd00820600050c0105060104030200065e0104030600089fd48a9502dff1ae870205a0c141f503030089030301b3f0d0d78702c9e0f0c2ad0201e1f68d03b09f2e00062401052201dd06cd008203030600088ef9dcbf08f0f2d3950205928c41d603030089001e000904010303060300360101000100
      (by decide) ⟨376, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block80 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨43,1,false⟩],663,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block79 (.nil))
      27 333 0x2c899cfe305efb1d6a10207eccf48f210000701c401df8daba4e101b8daecd7cb0202d1bee303ddff13000a43010ca807b904000701f5010501800107a4b1c2f10580aeadfb0207b0fa47f810000601800149e2f9a2fb0189f0c9f2a90202bdb98303d7dd13000a3d010aca07a20400063d0103b1f5afa70190d1e58d020781f4478210000675017288e1a08d028ebf94b9af0202add28303d1da13000a750109d30793008203030600040303030600088deb8fdf08958adef50206cd8045ec03030089040301b8e4eba2f502adf6aecaa702029bef9103ca823a0008310102f1b380e103dbc7cecb0206c1d045c81000073d01cacc9193cb6e99b0b199020298868d03c8931200083e01030308d9078100820403060003e3d381ad0487ade78f0206a5914580030300890303028799feaa8f02cdfabbae8502028ebcfd03c4bf030300893a00330101000100
      (by decide) ⟨331, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block81 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨43,1,false⟩],589,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block80 (.nil))
      27 272 0x30323ce08a306000d01f0010501d801049b97b2dd03d5a4fe9f0209ce934ce010000632010286c988e59f029eccb68cb502039da0b203f7a814000931018b84ab8705ccc281ad0209ba9b4cb003030089030301d08ca3e4ed45aee1a1cf020396c78903f4ec28000a6901178607ff00820600067b0118a00aff04000601810100000403018abc819ac32e9480b3c1020389d7a103f2b41700093201b3d6c0d505eb9ad1c70208ebd54ba303030089040301d8f3e6e0c702979dec9aed0202fc95e103edd32900074c0107180104030200060c010fd607d900820307000b060104030600030317f60aa0008204030000040364c7c7afbd21c2c2babf0202d9d4b803e2a8030300892800330101000100
      (by decide) ⟨294, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block82 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨43,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block81 (.nil))
      28 263 0x3037d830a9506000701f601b09ff2b104ecaaf5bb020b978354d30f00074b01c982bfdcbb01e6dbf796e90203e0de9b04ab8e13000f01b0010901aa0177ba09b804000601c80101b78aa5e93d83b7a3020bb09d52d80f0006330101acd194c5a3018faa98c5e10203e999fd049e9d14000a320102c2ecd5df6bcef1f5020ba1ad51a603030089030366b48fb0b501d3ccd9cee70203e49aa904959028000a33010483ffb6a105b5fca48b020baaa050ed0303008904033380d1818b01c4b6ffedd90203e798ed049299030300892d00063501030100071e016d9008d8008206000606010403060003050005060104030303060003032a9508ac00820303061100340101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block83 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨43,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block82 (.nil))
      27 281 0x7390193b38dc702fa8ea3ad020a8fef5c940f00073f01ade79deaad7f82e5f08f0203b3aac904dcad12000b4001060601030303060004bf9583950391a2ef87020acbee5aa00303170005018101b2be8daa8701cbc7edb3ad0203c7be8f04cfea13000c4501040100050187010183b30bcd0500063f0102a9f28aab63a683b9020ae1da58ba0303008903035efafa84f901b5cec2ddd30203cee9a604c48728000e3b01e70b900300063b0101dfc1cdaf010af2af57f103040089040301e1a18efcaf4b8b84fee50203d4b68f04c0a524000a420103030180df0af400820303060003030403060003d3a8a8d7010b929e55d803040089030301abafe6ddd701d8f48e8f9d0203df90a404b1f4030300893c00330101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block84 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨43,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block83 (.nil))
      29 202 0x51e010701ac010401000712017487159404000567010a2e0195892ffc008203030195eedffd8f31fa9fff850202e5e6cd0587a51b000c2d01030100063301efc925f80082040364aced89b321b9cf83910202fbc48b04fcfb1a000c39017ff410a1008204070005060103030600030304e2ad1db50082040333abfc84c552a2e4c697020399809604eead21000a380103030403060002c5d0a8bb03f388efe90209f3b65dc00303008904034dadb9c3a919e4bdebe30203a9e3ab04e593030300893200370101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block85 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,2,true⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block77 (.cons hcut01 (.cons rankEightThird13component_63Block74 (.nil))))
      19 70 0x30007440104030000000011b1ced2d915f0ea8ddb0202f1fc148507c6030300891c00050a010d14010203020006040105000303040305000403050b00200101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block86 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩],1425,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 103 0x52a010553010fb40d880082040303030f9b0d840e00050801fb0d80008203030ed70cf800820d000830010ea80ced008203030409000720010daa0cd40400050801940cce008203030d890cca00820d0005010103040303030cc70cbb00820b005b0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block87 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩],1217,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block86 (.nil))
      47 109 0x303030304000614011c8a0ebd008203031adc0eb00082030f00050e0117fb0e910400061801050a01bc0dff00820303030316830dfa008204100005160114de0de90082030313ca0de4008204031000060c0111b60db7008203030403030310930d98008212005b0101000100
      (by decide) ⟨608, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block88 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩],1033,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block87 (.nil))
      47 116 0x30303bede10ff0082030a00060c01c08f10d90400090d01f3e710b50082030700051101018098108800820303040a00052c01030346a20fd6008203033ae80fcc00820303030330e10fa81800060a0129ee0f8f0082040303030403030321f60ee80082030320b10ed900821c005b0101000100
      (by decide) ⟨516, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block89 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩],859,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block88 (.nil))
      48 106 0x30303a2f915cd0700075901a5e714f4008203030800072b01b2d813f400820600051101b39213c6008204030303040b00080f01b8ed12a800820303040900061e01b9b211e50400050901b6de11d50400050901bedb11b70082060005010103040303005d0101000100
      (by decide) ⟨429, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block90 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩],679,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block89 (.nil))
      48 109 0x50b01c0c623bc00820600050d01d2a720df040008390102e7861ded0500051401ec901d9e040006140102f49e1c8d0082030302f6a31bca00820403031300060c018ad319aa0400081c0104030303039bb3179e0900070b019cee16f8008206000501010301005d0101000100
      (by decide) ⟨339, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block91 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨41,2,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block90 (.nil))
      47 100 0x400060601055c01820303040400060a01050601062a0101c7b740fb0500051401d29c3cf1040006140101ddc839ad0082030301f1db33c60082040303030303040304030303029d9529d60082030302aaf026f0008204032e005b0101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block92 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 381 0x40303030009039e01019db7bee701be92a1ad020ed0912b8c1000051301fdf2d8a954d0f2e3020ccef228d30e00051401d6ceffdd02daef98df020bd98228830f0005280184ef959f02bfcf9ff5020b82ee27920f00054d01c78781e501f6d7b7d7020a919d26ee0f00054d01ebe7de9b01d8a2abe90209aa9225c4030300893f8ebfa1019ed9f6eb0208eda525a40303008966e58da322a1d9e1020899ee24c80303008902dba7d0dd01fdb7d1ff0207daff23f14800055001b9d4f7b13df1d2bb0207a1f823b90303008912002301010701ab0125eeb187029ff9d3ed020a84eb258a0f00053a01a2e8b2ed02c9ccff8f0209baf224a10303008917e69adf029ba1ccb50208d9af24800303008921a4f581029eb6bfeb020880f222e20303008901e5e2e8b301d6a0d9f10207ccd522c5030300895edce7d901a99ed9d30207858721ef030300896000143c0103998cbd89a5d30299d5c7b6f8d10208fb038f029703030089190006060104030500030303030509001a0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block93 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 204 0x30310f5a4cf858505d1e1c581d70268a00dbd1300081901128c98b985f30fd8f2d8c991025bf70cf71100085a01068deeb9fb8f0c99fdf5aec502518b0cce0303008905b3dce1c70119ac079104d10304008925001c01920109a9a38ed3038de184f1025bb20cdd06c71100055901055b01040320bda88bd5f516c2aba5dab70246bc0be00303008901acfdc9970ce8e791ed02168306d304b6030300892c000e2f01030304030ce6d8c9990ae38d94cb023ee50b9d06a303030089030304030403030321002f0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block94 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block93 (.nil))
      30 179 0xa01c50106b3fec7b4b30fc09fb0f5d102019dc10fc81200062d0105aa8fe3c2d508d5a58a86c702018ed00faa030300890ba3a9a8cec112aee2a5f3eb027fa30ef227000819010affa48ea1d70bcba5fb9dbd02709e0ea5030300890303040313ebd3baefa30ef9d5c2dec10263800df703030089098d81cacb011ef907f004fa030400893e001e0101183801050601030303040303a8aa989106a98f86b3020181820e9406e1030300891b00170101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block95 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block94 (.nil))
      38 247 0x3030403000506010303050003030403050009e9ede306dbe88d0201fcce11f70303008906e783a505daefa30201edbe11cd2a0006360103c0b3f68f05a0cc92a50201d0e1118b07aa12001001b30103e498e704d9f6b90201e4b411a10e00084e0103030303040301fca5bd86fd078ca185d3cf0201a3c40fee1800062e0111d1aabe90eb1393df9fa7f9020194890fcf0303008914c58a8893bf14f5cf87fdd5020184920f9628000819010eb2c1c79c890cb7a2abd9f30274c30ec8030300890303040313e99ef6849d16d5f39fa1ff0266e40e990303008902c2c5e5df09ab88ccc502209008840582030300894300490101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block96 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block95 (.nil))
      42 342 0x996f7c109f8d9c30203aca315b40e000801c001060003030303060007d3e3bf09b7d2ed0202d5d014890303008907e187a10683c5f70202c49c13f82800057a0185b193089dc2890202acad13c70303008965afbbdbed04d69bd3cecf0201bbef139822000601c801019cc701028a8612fb0304008909f7d39706e0b4c90201f89b12d01b00061a010303040301b0eab5970af2a5b98d0201ca9411d11400062e010ea498e0e3e10a91dcb3d6cb0201b78711af1200055e01abc0cda49d01b995c4b6df0201a3ad10ef1100081a010ee897c085db11a79ab9bcc902019087109803030089030304030aff8e8488d703d584d6d89d027f880fe403030089019cbbfecd03ecd7c0ef0227db08f705b14000057e01a6f1a28fe704d8889ee6cd0277930fbb07e203030089160045010109250103c88484dbc79108878bd6c78e930202fe01e601c1030300890403051c00080101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block97 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩,⟨109,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 338 0x502d4018201aef2aacea303b4f090ace1024bf417bc12000602b9010692fd9b08f7b0e10203f380170d000501800109efe3fd06dde4eb0203d6a416cc0e000a6e0109e2d9990a91fa8b02038e8615d50e00055601ea98ef0894b9fd0202f9e115c30303008907fdafdf0102ddfa158e0304008905d1d59f08e1ce8d0202c8ff14db2d00055801a1dde703b5f4cd0202b5fd14bb0303008906dfa5b105d8a5a70202a199148e1f00061e01030306000303040307bfbbabd502bfe98ec70201ebc513851800062c010bb382f3db0996d58fa90201d5a412e0030300890ad2f9f4f4af0dacade8dfa50201beaa129a2600081a010ea9ebbecc890a8bc4ea86f30201a7ec11bd1200051a010304030be29e998bed03f68a88aecf02019486118403030089039e93a9d5012ea309d105d50304008975ecdab7ad05f3849699df02018aea10d90896030300894000550101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block98 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩,⟨79,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 470 0x2fb8fe8e70391da918d02279a9d3b881000056d019596b0ef0121c5f939850304008901bc94af853edc8fd7021dc7e3361c000501ab0131ede281019aa4ad8b021bebae35c60303008969839393238186b1021aa3c635200005130174c4e6af01b0c1aec50218eab334830f000501bf01ebd2cc994ec699b30217c1d133c50e00052701dbf4ec9573fca4870214978932d00e000501f8018daeaedb0184ba8fc90211b4922fe00f000501be01d1f8a29770d2e0dd021091c12f820303008939edecdd02a6cee7df020f9ad02dfd030300894aed94af01a2cee8c5020dfded2d3300055f013adefdb1019d9fb69b020cefce2c8b030300894295d3e302a9b1b4e1020c9bd42be5030300891ae886a90192cd8ec3020ba8c52af90303008947b7b0d701a1bcf1fd020ad1e62a47000601990192b1a9b330e5e391020a838b29d20e00051301a2e5cb9936a1eeb30209ad8828f50e00054d01f0b2ec875090f9ad0208f894289c0e000513018ffbe2d15ad3f69b0208b0a328800303008902bc8dfe9b69afaa890207edcd26f8030300890392dacfa501869e9ab70207cefd26de3500052601b4d992e13c9ddbcb0207b1ca26ab0303008925e0edb3029ff592d10206f2eb2693030300890104008129004f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block99 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block92 (.cons rankEightThird13component_63Block97 (.cons rankEightThird13component_63Block96 (.nil))))
      17 184 0x63a9fb88e1218dfeadcb0210b403c302860303008915000501a501f6e6abb2f502a9d4f7d5cb020cca039301fa12000a2101051b019ed4f582a505def7d5e5df0208d702d801e61200096301060601055d0103030403000a7401136c0101a0c2d39cd0f335c0f189c5d102319e068d02fa1400081b016fe6b4e5fbbb25a291ccd3e90225de05ba02e9130008230104030303050001888aaad4c4e301dabfffc188e1021a8604d502cc030300890303052200120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block100 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩,⟨73,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 501 0x2d9ceb49501fcef9de7021cb88037941000052801cda980b902d7e2c3d3021aefd1368f0f00056901d9c497ff0386c0f6950219b98035cf0f00054201a1c399e302c995f6e10215ebb034d503030089040374bbbad1cd26e993c5ef020bd98631240009038a0101a7da94f102cb9dcabb0211bba330f41000054d01e2d784bb4bc7d6e90210bad02fea0e000514018685ccf902ead6dd93020f90fb2fbd0f00051301f6ddbe877cf4bfad020df7842dee0e00052701c0c4cca56aec99b7020d9c962dc70e0005280193e9b18f01baf89ce5020c9fcd2cd60f0005270187ffffb101e1d58c9b020bc1dd2bec0f000539018db8f4f52f92fca7020aecc52ba90e00053a01a1a9adff01ea8dc6b5020a8fba2ac8030300895ab7a8a11e92b88b0209d69929eb2100052801eddfbbc701d8f4f5cd020988b429ce03030089028cc5cf8d01e396fc8f0208c0a128c12300052701dce9b9d302dcf881b102089f8e28a6030300897a8094d701b2aabdfd0207ffa627f12200051401d89eefb501d1dfb1c70207bbb327d70f00051401f38bbaa102e4ae81cb0206d4ca26c50303008901e6818aad02dffff1cf020698be25be0303008959c0b9d101a7bff4fb020683dc2594030300894df3aa9702ada5fc9d0205efec24ff030300895ea4fadb02b2e197890205d0b224d6030300896000530101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block101 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block99 (.cons rankEightThird13component_63Block98 (.nil)))
      31 139 0x606010501870182030303031d951682008204b99ff2fd0797afe3ef020286cd15b11b00081801019cef85b306cbeea9990201e7ca14c41000082d01058da6f5f70edbc1caad0201cca21481030300890694fa8b9d0286fe83df023fec0ba906a7030300890303040304030584b7e4dc9705dfadd9eddd0201a9c012f8098d0303008947003b0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block102 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,4,true⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 551 0x40320c3e291f913a2a2e6a7368696d2e319e2f8e3e33cc6ecd09f2fa5ada4cd1d83a3e2c10fe1e4b6ef32c5d8a3ab25a498f7d90a6ca10bde05c30302008921e4a0a4db37a5b2bb8d22cb84e8993c8e8dd08127b3dffd8d3cf4f293bf3ec2bb9abb14a6fbb1953fa99fddf9158ddff4d30a61f20ba605ba0302008906e195bcff02a0b1e9d50258eb0afa05b203030089030192000702c701040308b6def9b72dbdfed4a129adafa2cd08a8b495ad0497e4e3d9299f84bec31ced96a9c741f4b684b13de3e6d2dd14cbf7c69f0a37a509a2058c3b00067c0119a293d5a922b5b2add734dbefdeb325e5fe9dd3388cbbceaf419fdaa6dd27bea495d130d1c2edff42f8809edb4c8b9ef7890a2cd608e905850302008925dabec1d531d9dd92cb49d89ab4b7098afcf1e72189ba93d32d88d8e4c91fc3e3aefd2bc381fff343c1bfa1df4fc0ddf2d50a279508aa04f97600080182010b92a6e08337859aae853289b5fb910aab92e3f105afaeb0fd31a2a1feff22aef4e6a34ea1e8b4a549a68481b118b7ac80bb0a20e707e904e803020089020304033194e5e2e711cf92cbf93490f6e58523b7f8d9ad45f9dcf2b926b489dbcb2cacabe0870ce6d8c9992fa8bce2a50fe2e9cbb70a1af407ac04dd0302008903030403040303030203519aaecccb5ae48bbfbd6df7c5a5a126f484f6d13a87bedcb543d19bcfa70cfc81d29b16c5dec58d29d998aaf133a2f59de30a12ff06bd04c2030200890403040301c900590101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block103 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block101 (.cons rankEightThird13component_63Block100 (.nil)))
      25 207 0xb2b0192b58cc2b75bbcaeebbd0201cdeb0ab003db0303008904030500041b0005080103030200081f0102f587bdddf30285ea95a6dd0264de07f103a4030300891700060401050003035a863efd00820a00080a010303040304000527018204d0d2ff9101458c0be306bd0304008907e1a0dd830101cfa614b309ac03042000185a01030302f8dc148300820386d9a8eb01829de2f90224a6f03bab03030089019eaed5b302c88f8ad1021ffee238eb0303008935faa5d7019bd398fd021e909f37da030300894400270101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block104 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩,⟨43,1,true⟩],711,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 90 0x627010bf207e3008203030bc807dd0c000612010ae907d3008203030ac807ce0082040f00072701099907b60400081a0104030303089c079e0800060a010880079a008206000b010103078e06ff0082030309005b0101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block105 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩,⟨43,1,false⟩],557,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block104 (.nil))
      47 98 0x303040300060a0105060106260151950986008203033fc808fb0c000612012cdf08f10082030321fc08dd0c00081a0104030403030314e408b20082030312fd08a300820403030303030fcc088d0082030303030dd007fa00822a005b0101000100
      (by decide) ⟨278, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block106 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,4,true⟩,⟨43,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block105 (.nil))
      48 124 0x5160192bf129e0400074801999810e50400072501a0a90fcf00820600073f01a8e70e9e0082040700063201aeda0d9500820600052701b2dd0ced008203030800050b01b8de0be900820403030301ba990bb3008211000701010301bcb90ad70600050901bf830a9e0082030301c0b70a8d00820f005d0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block107 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,4,true⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block103 (.cons rankEightThird13component_63Block102 (.cons rankEightThird13component_63Block106 (.nil))))
      31 116 0x3050008019a01820403030348fe288a00820b0006040104030303030378a217fe00820303030301848415980082040319001e01011c4d012c98a3a3ac15d3d0bbaf2d89a5cffa0303a7fa0dfd04a9030300891b00060e01050100050f01040304030500040303030a001b0101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block108 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,2,true⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird13component_63Block85 hcut01) (.cons rankEightThird13component_63Block84 (.cons rankEightThird13component_63Block91 (.nil))))
      24 142 0x5ee9b894a40bd594d28d01a6a8c784ae0301949907b002d1030300891c0008040103030500000500052e010cbb8705ade90082040319ff9a02c6ca1000062501060e010303030347ea27ee0082030b00051901040303031c8a9528c500820b00060b0103030403060500061f0182030369a78eb2e3238d84e6a1020281f8d805a9ca0303008919002d0101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block109 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 374 0x5c2e19def03dd93f7c5058298add70311959430bf1500053101caf698c504fc8eb8d701d484e89d031096da2fb5030300893da59e870285fff7cd02c8f3c08f030eeff72f892c00057601bea48ed90386aa9d9304e59fe4f1030dd8d02dbc140005018f01ad91f49b05c7c2acc905d0a7ea83030cffa92d95030300890293eaa7f102cdc1d09b6f95f089030c84ef2ca52c000801900110018c013490d28903f4c1f6c301a6eba7c1030fd7bc2ed81400051901cfa1e6f3019ab5f7d10496ceaddb030eb5e62ead030300890384b2fd8d0181bbd4af029cdcdf85030da38e2ce20303008905a8e8b8d703d4c180bd019c95d5bf030cccc42cbc4600054201a081e8c503a6f490b7018cfc85bd030bd5e92bce14000559010f650101f7a093f104b5c78cbb01bcc2aee9030de4fb2da90303008904acc492cf059cd38c8505c282df97030cd8d92be3030300897a81ff9d28d5ffdf01ff909895030c85f42bbe030300894900080d01030303030505000e0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block110 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩],99,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block109 (.nil))
      25 559 0x1f5fab2a9d38b51fe90e39bd901b39ebcf8abd3032cc5068d038d1b00081b010cace9f993836db5dfe5bac10228bc05ef03881300062301050003030303050004b6dcf5af05a08682a505c393dbf7031981bb38ae1d00050182010304a084e4fca101b5aca1d48b03dbd2d29dd90315c9c8359419000603c90103fefdf49501aaa9fc8738e3a9ad0313fffe34ac140005029b01b7f9f3a701bda8d18d04a29fa0ef0312ecd3339714000501d0018399cbfd05b9c4f4bf05cbd3acd50311aaac32e8140005029a01db8ecda373da99e10489dab98b030ffa86318a1300051901a3a7a1f904eef4919301cfd1b0b1030f928030e01400052c01e8a8e3f901a2e2f6d3020e83a92fe80304008902c698d5d502dea6b4e774e291cd030d97e92ef60303008903aaef9be9018ea589a30492c8dea1030cb6a12eae400005018c010400810300240283010586978efd03c8fb9d9f04fbbae4f50314e7e7349b150005190193d2a0c105bf82bbab01eaabbeb90313a5af33b40303008905b0f8bf8b03d79bd7f9038ed28af3031297a032a22d000549019fbcb0c903a6dcfde302febd97c10310dbe931f40303008901a1d5aab735f1e3bd0283c48edf030fb1e2309a2c00054a01c7c0c0d502dedeade774f4e4cd030ecdb32ff11300051901f0a182df01d08b80f502b6f798c7030dc3e32efa0303008904d4ead1c103b8c1de8b0384b48cf9030cdc892e8b0303008902b592c88504ca97f39705a6c4ac9d030bfdfb2dc4030300894a002f0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block111 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩],229,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 213 0x15eea9a9d51291e683ff10f2faa28d030182f30fd107d11700071701db868ab1ef01c98283bba50273bb0f0f000701a201040304030303030318acfcadfbc1088efee4d3eb021df4088d03030089040316e4a4beedcf18ac82e1c0c5021c89088230000640012401880116e6e6aa991382b6cfdb11e0fc86f1036bb00ed707c01600062c010aa18eb39b03b5da9189021ecd0882058b0303008908f6cfdded02fceff4cf021d8207eb0586030300890303030321c5abb4f718a682b5f522aabe85970319a107bc04fb030300894800230101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block112 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 382 0x1cbe94f88909a1d1a797830201c58112e30303008923c6effec1df27d4aa93bdb52983bdc591a70301bff712d82d0006340101bdebbfc4f50a95a99c90a70201b1e612a50303008921bef3c986eb19e5c0e79099179d859be8d30301a9a6129c2e00062c0107beadbdb3a907d8f38fd5c30232c00a97030300890bc5dcc9888f0ebeb5ece6850230a00a882600084f011dfeab93ddc51ae6c5ceb0f708f7c1efbafd032bed09e70303008906899ab2a8b1028388e68dbb022af609de03030089279de5f3fbcb1e9fbabbc2d91ba081a8dab303299509da030300894b00050101032cd7d6f8eff121f09be9909b0ba5b3f8b0890322b3099d030300890fb6d795a59d11fad0ff9e9f0220c4099603030089188ce4c8aadb0884a1c2e3c902d6e0c0f6c3031ecd08fc48000617010fd8d5858dcb0c9f91a8efd9021c9808e20303008903030beabbccec89129af7c5ffc3021af808d80303008904031df6f39dcfa736bbfaf6d18d3ed2fdbefcaf0318f708c3030300894900590101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block113 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block111 (.nil))
      28 249 0xfa4e9a0febeed058ca38affbfcf15a096f3feb6ad0301f701d201c51c000601a701050002000501a301052201060007c3eeccc5059fc88ddf020285e013ee08b014000a01af010403030308a8d1f3af08e7f3afe50201e5ef12e7088e030300890cdfd7c0d90db3c0d3db16e38798990301dcd012c2088a0303008904030ad4b781ad16b6c09dcf0201b2a311cf07ff03040089148e90f7f906da85d2d302019ca410d207ec0304008903030ac0a9dab7bf03c08df3bd95020189e90feb030300890303040306f3cdc7b9ab098aa68490990279c80fb803030089029f9b9cd907f5d9d4d30225ff08de05a70303008901a900350101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block114 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 432 0xbe7ffc2ccfd178590f0dcbf119dce92eaf50371eb0d84030300890fbdf694db10ca919df10b9e90808f0302d5c216c930000802f7010d9490e904b1b0a30202f08216a60304008902b1f0c8a4a365faedb6e10272b90cd30303008902b4dbd6b106c1d3bdcf0295f194c50302d7ac15f43b000602b4010cde9eb710a9baa50bbdc0eb0302c89615c51200057d01cb8cc9079e86f708b9dab10302b3c715b60303008907a9ae9bbb08bdbce7e90202a0b714ed0303008914dc8ec3fd06f484ebff14cdf3a0a5030297d314df03030089040307f9abc788d30ea68696d8b110b4f9dbf2fb0301fd9c14b70303008919e2f48fcf8721a4b5b9d9ed0b8c91e8c8cf0301e1fc13eb780006340101efd3b1e9d709bcffa2cfdd0201ccc41390030300890acddb9dfff103c4c989fffb0196edd8d5a90301c7a213852e00053301030b87fffe87cb03d7ffffad990201b8cc12d20303008961d5e5d5d51cb8cf9ecfa725d5cd86f7ed0301afe212c80303008903ee99f4b7109990dded0ced9efae70336f80ac00680030300890ee294c9f4c504f686edfc9708d884a3ebb50301a4e9129808d4030300896a00390101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block115 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 370 0x11a0fd9b0be5acbd108194a70303affe17ba030300890c96c9851091c8bf0bb5c5c90303968f17822800062201028601e00082030306000dbb96af10c8b7cd05c2e7ef0302e4ff16ab1c0006018201040306000dc8d9cb04c2f3990dcb819b0302bfe315ec16000501cd01ecdfed04f9cacf0ddd9ead0302abf215a10303008919c5cbc5ef1ae98ae8f51b9fcac9f70302a2e1159303030089040314d2e38db119e0cef6fb08caefd2a9030287a414ea0303008905eb9abc88ad19d9e98cde8f08c8cdd9ca850301eaf9149d6100063301018e95e4cbbd2fb1f6eebf0201d4d513c00303008923f1b9c5a3cb18ecced3abd908a49a9be3f30301cf9813b50303008903030ac5caa5d8d90cbda8958af30201bff71381030300890fbfbbd5e1c7059593f1f5ed01dcb1a5fccf0301b6e012f7030300890eb388c3df0bfca8e1d50239900ada068a030400890cce8df697f7049a84d287fd08978ddcffdf0301abb012c608e2030300890198003d0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block116 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨149,1,true⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 195 0x303040304050005310107cefdb7e2f302c4ff92cbd1022ffd0aa111000632010bdbd789bbbd0991efb5df9f022d840a930303008915000501010309f1c5b793d70eefaca58dbd0225d109d31200064d010ce5bcfaffad04a1e9d3d58f0221bd09b1030300891500060401040303030fbeeec5e9c112dd9deaf3eb021ba308f503030089030303c1d4e9c79d0f96e4ab959f0219dd08e3030300890403030334005501010003b7d3b8d6e505cdb994c4c70201add612d608e703030089000000001d00
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block117 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨149,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block116 (.nil))
      31 308 0x586d3830de1cbe904cb99a30303d8c91889030300890e9ab2d510e896af11d7b7cd0303b5e417ce0303008907c48ab7ffa505c49fea95d7026cca0db0030300890ad7b2e8c703c7e6a2ed06f2d781e30302c5df179656000801d8010ce2bd8504a0e9d7020383e416f20304008911a59dbd0be6e1f309fcce850302e9e416bf0303008905f0e4e70e84fcb504d6fee70302d9e5168e3a0006310103030600069dddad0e93f9f70202aff515b4030400890acbc6c2cd15eb8992bf19caf4d7e50302a6d415a50303008904030992bbe1cb15f5ecbdd91a96fcdcb303028ae814fc030300890996f69cd3ff0387d289c6d50201ee8c14ae5c00081a0107e1d0a4e1d90b88b185edd30201d1fc13c6030300890303040309b6b286addd07cd83aeb6ef0201b99a13870303008930003b0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block118 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 371 0x7abdcd108bea1cf0204cca91a950304008910b4e49511c6a6ef05ece2a503049dc819a30303008939bda1adf502dd86dbb7e70268d40ebf3800055b01a3fbe5ef01b6d3f7a50bf2b0bedf0302b9fd198d030316000602970106b19bab0e9ab9a10203dc9018cf03040089059cab930de8e99910d7d39b0303bfcf18950303008907e7bfa30ed79ac904f2b3c30303a5df17f03a00054201f5da9d07d6f69308ccd4e5030389bc17ba030300890e88c2b304d8969107cd8a8f0302f88a1787030300890ca7cfe50a929dab09b5e1ed0302e0ba16f703030089040305c4d6a9a701ec9ce38d4edef6af0302cac516a957000630010392c996f78307d0a4c8a7e1026ae90ce91100054e019680afc10cbce9fc930494a3a9b10302c0bc169a030300890000040318e9aaa8af1b92e6d5a50986a29cb70302a29815ef0303008954b3db830a9cb9e3910db4bbe5eb030282fa159e030300890303040305f1ffdb0101e4ae14b10987030400896100350101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block119 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 403 0x403000003030600064e0100000fc8b3810b9d93df09e489a9030499c119d6030300890699d3b30e92cbf910e5c9bb0303f1f81997030300890d88e7c30ab2cff50203d48f18db03040089030301f401f000820303060004030f86a7eef310b7ccbbf905bd99bed30302c4bd17fe630008620103030403060011fee5b31289d1f90c889e870302f0cc17b90303008907e7bde4e508d297aaf70202bc9816ea2c00062e0105a38898fbe904f3e1ccad83026ecc0d8e1100057901d4f6b5df71d291f525f0dba70302cbe416db12000801be010ed8a9d310fce8d905d4a2f30302c58516bd0303008911a8b7bd8d0f9ad48dcf17f8c9f7850302afbd16ae030300890fe7b3eba90fa2e4bdf3058bcc94d103028ee815dc4400062b0105f0ee8de90990f5a5830201f59114f80303008902e9a0eaae9f78b5ce8fb50201eee914ec030300890303040308e8bab292eb02f893bbb0f90201d2d314a90303008904e0aab7f905de9daeb30241ec0bbf06b003030089059c98dbfabb01deddc9a8e90201c5c513f50999030300897000490101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block120 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 393 0x8898e830ee2b4e90205dcb11bff030400890cdf8de90aa4dcd70205b29e1bb0030422000502980103060009edf0c70faed5d50b94c9fb0304c89a1aa0030300890ddca9bf10d3bdfd0204aab81a89030400890791a3d79b11a4e9a9b905e1cde3930302ae9e19c9400006180107ac8b8508beb18b08ef938d0303e2ef198c030300891600067d01030306000acaf5ef09c8d4d90fa2a1db0303a8ba18ae0303008905bccba50df3c99f04d198b5030395d917f90303008907dbc4b70ed39ca504f189b70302fc9a17e8030300890fd4a6bd11a692a705e2868d0302e4c817970303008909b2f4adbf0390fc8f950185d485870302c2e2178871000b01880182040306000bebf191f916e8fea3931abdada8f10302b98416db030300890b8de2f6a503d9f6a7b7019dfce2bd030297ac168703030089030303e3eb83b504eca1a6d70201fced15a20303008915fb8294e307a980dca102b8aaf48b0301f6ab1596030300891092e591ef11bafcc3a50bee81cab70301ec8414ff09a5030300890181003f0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block121 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨113,1,true⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 258 0x30303e8ff8ea9e70cb692a9c0ed021ef709ec13000647010fedbbfcf3e310e2d5879c81021cdd09d91100076001b1c4d18fff0da4b186e7f5021b9109c710000879010abdd1efefcd0fe8fb9180ef0219a809ae11000649010303129eecf79ee312f4c9e8df810217af0996130006170109f7acf8d58509e7d881ccd70216e3098e1100063001040302d187ffedfd0ec69ca4b4ff0214cb08f103030089040307aefbf580a910bb9c84a8a30213cf08e3030300892e000501010307d5e79588a102c7a2b1d88b0211b308c90303008907e3dd9dfe9702cbf4b4d4dd0210d108b70303008914d0c7aef399169d99d0adf302109408b10303008940005b0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block122 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨113,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block121 (.nil))
      47 236 0x5e48e8baf01f6da83e5020280bc15fc0303008908ff86c0c10eb596d793109cc6ded90301f49b15f1290008670104010005300102e881ceeb8f7880c4f985023fa10be4100006320108edd1e896d102f9f0cdb29b023bb10b10000501d301050101030b9fe886c1c30cc5f098f7a10231d00b8b1200064d0109e7f288818103a2d0d880ab022c920ae30303008915000604010403030307a393a1c6a502b6b18b97b70223fc0a9e03030089030308b5bcf7e3910890bae4fdfb0221f60a8903030089040332004801010a21014dddf5cd9903cbe5b2d8a30201e58115b809d4030300891700090101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block123 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨113,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block122 (.nil))
      37 352 0x2f99fd4dedf04c8ddc1e4f5020186e41e9212000652010ec6838310f6dbe911dca48b0306b78f1dd703030089040300000303030306000403000006c091d3089ab3a508e393eb0304ef911bd23600054e01f0bbc3bdd501a5bec194c70201f8a21b8e110006180105d898eb07f7e0ad08d7cdc303049ed81acd0303008916000501db01820303060011c18ab50bf0869b1084dcf10303dd8519ea170006018a010403060007d2e6c70ed0a7d50203aba719a00304008905b8f7a29f07edaabfb502029fc218ca26000643010cceeecb0a9fa7cd020384c418ba030400890ae3bb850fd5eebf11a6d4fd0302f8e9189a0303008906c5f28dd70bcf92a8bd16dfb3ffff0302a7e0188a03030089000001eea5c68b14d088a0f91af0d3e9f30302b9fa17b15800062f01058db9b5cb08efe3dcf902029c9716c60303008916b0a2d4ad12a7e3e7c71be7a78edd030294ee16b90303008903032f00470101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block124 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨109,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 450 0x2b39bc3a9cd02d592ac89bf02019bbc1dc61200063a0103030303060006ffe8b90eb4d2fb0aebf3dd0305a8d71cab0303008906ece3efd4d30ece8190f7f10b849afbc0bb0301d0a11c93340006340111a18ea111eab4f31282ecb90304d6b81bcd12000502a201e4e2c1cca70aca89effced0a96c1d4e2af0301ecd41b8b1700066a010668010303060011d3bfb511fb9acf05feb3c50303eec61aa61600060186010403060006d4e0a508a1a2eb0eeabbe10303baff19da03030089108ad9d305ae9df10deee4e303039fb919832c00056a01d3fc8d08cbd6e30ef8cd89030392e518f211000901d601820403060011b7cfcd8305e7efef810bafe6f3cb030295ea18c21a000601b3011dbaec9ca709e8f9b48d0da3a6abbf0302c5bd17e81500062f0105fdedc89701ffa4c2dd0202a6ce16fa0303008907af98cfc90da7b5e5fb1a91ed8e9903029f8316ed290006490103c090ffdb0195b0aac9020289f116af030300891fa981d1e515edeab29f12da8da7dd0301fd9616a4030300890bb2e890ef0e96f3b5d50f8dccc1f7034f910ccd06420005200103030cd6a8f4e8fd049ce2fca2ff06a89f91d0ed0301e2ca15c909e30303008920004b0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block125 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩],91,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block123 (.cons rankEightThird13component_63Block120 (.cons rankEightThird13component_63Block119 (.cons rankEightThird13component_63Block118 (.cons rankEightThird13component_63Block117 (.cons rankEightThird13component_63Block115 (.cons rankEightThird13component_63Block114 (.cons rankEightThird13component_63Block113 (.cons rankEightThird13component_63Block112 (.cons rankEightThird13component_63Block124 (.nil)))))))))))
      42 340 0x1a1aca683c935e48cd6c302118603da029b12000921019de6f5b39d08abbed694f70ab086cbe095030eec03c202931800081b0102e6bac7cfa503c8baaeddef020dbe03b102901300060288010501000744010e88ced09acb04d89a9ade9901c888de9fb30364b41ed8170006170103b5a4e7dde702f68fbceaed027deb1e9c0303008915000c01ce010303030305000fc8bdfd0b9d97b309e48ac50302e2bc15f11800056b0191a1b70dbabba510c8999f0302cadb15c0030300890cbff9b70495a8bd0202bc8c15920304008908bab79b08edeabd0f83fea70302a89e15833900056601b8bbe1850495aacfd7020295e814bb0303008910e0e4c48b0edec4ffc1179c88d1bb03028dad14ae0303008904031092b2f4eded1dc7f3e2fecf2284b487d9c50301f3f314860303008902ebe2f7a2f979a0fd8bd30d90e9ccc0b10301d9d313bc0303008903036700510101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block126 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨79,1,true⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 103 0x303030304000814010c0e01040100071401000000000400083a0106480106220109d409c10400050801dd09bb0300050801e809b70082030309f109b500820d00050c018d09a0008203030303090005080196008203030aa40990008203030d00590101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block127 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block126 (.nil))
      31 28 0x1020010e1e010401000f0801030302001706018201003b0101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block128 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 634 0x6dd1c4af0487d7c7a50590aef2f7034385bc4d9f1400054b018bb1b28504e6f7c19701ccfd95dd0339aef44acc14000501ae01b7bbeddd02aedce7bf04c885fdd50332c6bd47ba1400053201a5a8dff901b78dcad302aecdb191032fcdc84683140006640185909b04eee8e0c905b2dfa683032cf7ef45ab13000501ae01d7e5a0f701c7f78afd04a5e489bf032abba044841400051901d6e4aeb102e3eaa7db02e896fae903289ad343b3140005019501f190d4ed04de97a28f03bbd0cea50322c19a42991400054a01a3dee2e3018bf4f6a12ed1d28b031de2a13eb91300051901daeabd9f04ac8ac4f503aaf784c7031bcc923dbe14000501ab01fbc8c4b502c5b6af8702de85d2cd031a80ed3c1300067a01ecfefd9701a4aaa9dd0499f593df0317f4e03bd8140005029201a8a8d4e903a9d6b4c3018df291c1031681c239d31400050292018ad1d0ab58f0c5b91dd097930314f1f939a20303008955d488e1028e8fc5eb04bd96f2b90313ad8c38952a0005490182dac29f03c7e783d50197f7d6c7031298e2378f14000549019ed6a6db02fbe5cfe97eccc5a30311929336ba130005018101b6bb85f13ce981fb03f7b4dbe9030fff8735c0030300890581f8a18f03c7c6a3a50389b5ced7030fa4ca34cc2c00051901b2d3a6e90382b9fac30180e8d3c1030ea9d434a703030089030302b291d2d9e36685f0f3a102cffd83f98b030db7d232f5310006640102e3879cbd76ad89bf048acbb3d5030d83a232d30303008901f8c2e4b952ebcc93028d97b1d1030cd18032910303008904c1b6929b05a3ceb6c903d2e2ffe3030be5db31f10303008902ff93fc8f02f1a4eca502ecd591d7030ac39d30b9030300896200530101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block129 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block128 (.cons rankEightThird13component_63Block127 (.nil)))
      43 243 0x1206010501ef018208dea0d6e8850fb592f2f6d70bb1f4fbfc9d0332cd1bfc18000601ce010ec2f8b90af0d5c709d59fa10303a1b61b9a030300890a94d9fae506fcc6a3e7020396be1afb030300891df9a0e8db14eae399811cd2fc9f9b03038c821aec3f00062e0106c6bcd8910297bef2db0202eeed1aa40303008905f6b8e4ff01fce8a1d554a2e0c70302dda81a9603030089030303036ed40bc70082030372ce0aec3c00081c017cb809c9008203037dc409a4008203037f99099300821600070101030189bf07d100820287b0c9eb9f04a0c1a2baf504fe9c95aae70301c9b016e80af1030300892600530101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block130 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨73,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 618 0x5d9387f104829888bb058ec4b3a9032df9fd46e21400053101aec2fae7038189ebed02f1f6e6ef032bc1d5468f140005018a01e5898b028ceac5f902cb9784f30325aca144ef13000601d301219703be00820392c1a6f8a5039dbe8182b70189ea80abbd0312f6a440fb1e000603d301000002d08bf4c902e1cce9e304d980d3e1031deeba3ffb1700056101ead2ffc301a3c6aac10499d3e9ab031c92ba3ec514000602b00189ec9101c5d8cedb41f2efc90319f0a93e8c0303008951bdf3af03fea6aca5039bd5d1d70317e98c3b29000501b7015a80b39d048191ec9f01ab85f9b50316cddd3bc9140005310190b9c6970185bdecdd2cbfa49f0314f8d83ab6130005018701eff6b1a902ec9afe8302eafcc2a10313d89539ab1400060280010acc02b300820303060003c7c9aea70389b6d2ad04e6a3f6cf0311a7a737d41f00057a01bea4d901feddcf9302c6bdb2d10310c5b236db1300057a01c3c9fecf05a4aab08503d381d2f7030fc0af36b50303008969a6e1c50294d5e3b704bfaea6fd030ec4fe34fc0303008902d8c3ddbb02e4b4e28976e6f683030e8ca734d94400054a01a3fcf2bf03d2f2beb504fee2c5a7030dd5f43494030300892794bb8d01fecfd6cf02c6b8dfe5030ce1e633f20303008904d1abf8d903b7aceb930192b9ceb1030bb1fb32b303030089059694a6e501dcdc8cf749c9aefd030acb9931835d00055701d58eabe902b8cdd1c36899f0c1030aa7d830cb030300890303028f01fa008201afd49285bf01c69aead9d502d9b197cdc7030a85da30b00303008900000191b5b8e30493ce98e103a2e2f5eb0309cff42ffa03030089010400815a00510101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block131 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨61,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 627 0x18fa5b4a50492f3c1f705948dc6bd0317c7f83edd15000501c101b0e692f9059e898c9301dfadd9b1031699ce3dfc140005018f01b0f39aeb049e8db9b90597ebc3d30314db8e3cf114000501a801b4cff6b566effce722a5a9cd0313e5f73bed12000502b901b5cbfa9305caab83f101ee8eabfb0312c6de3bc314000519018fa2afd104e89d95db05b0c68d890311b38a39f914000502e901e5f6eac50393c5e6b70210efa039d20304008904eaef82c305b1b6dc8101e5e7c9ab0310ae9339872800057a0199e4e6b902a4eabab304c4dfeed1030fa39938e214000501a801b7c092f503aede9ec704f2dbe5ad030dd0e337911400052f01ecdcc6d179c9c29b28c39689030cd5e535d00303008970bc99c5029787cbb704c0949efd030caba635932a0005019201a784f5c302d3f594e104d4b8e28b030c82d134f6140005028d01ddc5f2d702bbb5bebd02dadad7df030bc2a034bb0303008955ccbde11cc494cb03ecd38cd9030b91a833e60303008948edf6ff0289edbff558cf95a7030acd9633cb4200054b01d0c6f49d01c5c2a6df02b3b4a5950309f8d732c61400050194019cfaaeef05c28feae501ebaff8f70309bece31fa1400053201c383e4d904cee8a7b301c4f88d91030988b731b10303008904f1d2b28b01d0c690d902b78af3930308e69630ea2d00053001c498b0a16c88908b2482dad90308c5d330d31200056301c7eaaad30389c1d19102f4deddfb03089edd308f0303008902d582f4e704d4e8828d05aa89dbef030888af2fe3030300890585f4b09d03c8efd2ff0198a59bd50307de8b2fcd030300890183d48c83029dba9ca15f93b48b030790d72ee40303008903036400590101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block132 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block129 (.cons rankEightThird13component_63Block110 (.cons rankEightThird13component_63Block125 (.cons rankEightThird13component_63Block130 (.nil)))))
      17 360 0x303030305000303050005c8c7a39d8b03dee180ebed0582889592f70301aca10aa703f624000801fb010403050004000606010531018207c3d6a899068090adbb0276940fb307df030400890c8ea898b30fbaa1f4b90202e2be1ad60b9603042a000c6901030303b5c51dbb008203030ab9089b00820403060004988ac2db01b2d8ebc9049ed9ff830336daa74aaa0303008930baa2ff0281dca3f502c7bcf9c70333c2b348ec0303008902ec9196cd04dcc28daf01c9c0d9e50330d0cf4891030300895f001601b80124b29bc1f102d590a4dfdf03badaa7e9d9031c8804ce02ba180008450106d6ace889f50890dce7ce9f08ceece7baad0315c1048f02ab190005470109620102b9f490db02da9a9de904d6c58fe303549a07fe03c51600083e0140a8cebd8fe3018bc784f6e081029ae081ecaaeb0340c4079103b0030300890403050026e9cabaeef36ab1fd80b09102339406b50398030300890303053d001c0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block133 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨59,1,false⟩],179,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 589 0x19fb3eab30498a2fed10595f2dadb0314bbea3cee1500055d01030303060002d38da7d702e2cda5bd04d9abbcff0311fec93af61a000502e501c0f3b0e902b1efa8c302d7c3a5e10311b8b93ace1400053e0103099303d900820403060002fc8cc3af04e1eb9ca505aeb5b9f7030fe5bd39dc2000064b018585d3058e93b2b101da86bbbb030e8bf538871300050196019df7e8f70189fda2fd029fc7f99f030d8ce236c314000501ae01e9f992c302ea9bf3e102eaa7beeb030ce0eb3686140005190181eda495039ceda4a70189cf8c8d030cb6e535e714000519019891ada101b2db8f8b049edae099030bf49d35ac0303008904e8d6c0e703bf90aded04f897958f030bc1d134d62d000501c101bde2d3f905cd87f79301ef82d2b1030afb9734ba1400051801acb2a4cb018ee68c992fccd9b3030aa3e933b3030300890380c6e489018097cc83048deef4c10309e7e432e52c00052f019cecb5cf5ef9bcc51fd394970309afe2329b0303008951e9d8ad03feb4f8cf058da3ae8503098cac31d32a0005310191e1e6a702cce9baad6ef8be8f0308eadc31bb13000549018bd1c1850491d7c69701b0c7ecdd0308c2bd30f61400055e018accf09158eefadb1dcfd3c90308abae30ca0303008905b4afbaeb03d8ae8199019dba80b30307ffd330b42b00054701f5ffe8c704b591d3ad0207afcf2fc90304008903034de286df03fd87ddb5039ba0e2870306e7fb2e96030300890281eefff102c7c3989b02dedfa0a90306d7bb2e8303030089018394d79d0390b8b1dcdf0206a8f82dde030300895b00550101000100
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block134 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block133 (.nil))
      26 308 0x29597ecd0d301cec9c6d681021c900ef10bff15000d029c0182030301869e4dfe0082030302f2c91fcc008203030da309b3008256dcff8c971cf4aaaedd0207c79b48a12b000801e401049ad6bfa301b3c7bfe102adb682eb0324f9bd479215000532019cbed1c105c1fbf6ab01eba9a7b90322e9a345c91400056401a8e3f8bb049bb383a901b3e6abe3032082a6458814000519018dc7f3e503cbb6949701999286dd031dbccd42db0303008905988d959f03cef7f4d5038bf0e9e7031bfcaf42a22d00054a01a5e2effd018ccbcfff02a0b7b2f50319f4e440fe1400051901c5a491e304a4f38be103a8c4c6eb0318ae963fe40303008901a29785ef3687d7a503f594a2f70316f9f73f810303008903a0a3bbed04edf2ef8f01cfa6a5850315b4fd3df4030300894900310101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block135 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨17,2,true⟩],315,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 735 0x28d58ddc9b1faaecc79d0cd6aa9da10db6f7d5b145e4e5afad3cbac49aaf04bcfd9cbb46958c8bb533c0c9e1b92a96a8ccbb0a149d07a60595030200890e9489fa9dd511bd8bfd96fb188f908389c707bee0c7f7c70e90e4cdea9311b9e6d0e3b902bfcaeda7ed05e8ccf0a1930cbad0f693df0fe3d2f98d850a12bd078a058b0180000551010504010403030312d2bba881c90c8fdf838cb725ded8ee81d30adbf988eeb324aaf2f3e3cf1de896ceeebd1dac9fa68f9116e9c38199ff09e48ab7afdb03a1ae92bac90a0de506b104f50302008902031f85bca3a2d5168da199a6fb049ceb85afc714f0bc8dd7e7038085f9e0b321fdcbb9ddc914a289c7f09d0ba9eebdf4c321af98f3f5ff18b6fde9faa50a0cd5069a04ee019000064b01020319f2fed589eb2096d6eaa1bd02f6a1aaf1e913e1d8aaae9920a988d4ddbd26cce0e9f58f22bb8bffa48328dee494bbd50bbeaed58c8111e286eaa3d30a0afe05f604e545000601dc0121929f96dcaf1ee689f4ca811a8ddfb0a5a51fd49f8cf7ed1afbf4c8d39118cfdfa6c0e30ac6dfd9d2cf089acab7c0a103c29ff39bc501968ad189970a09f505da04df4300074901ad88aed7cb28e1b0aacc9d1af4fbfa929104e6dd9ee4e123a4eb82bcad1caed0ea9fa71f93f5ed82db189ddbd4e5d50ab1a7a4abc903bb8d8c8ec30a098d05c604d942000601950103030afba4a291f1028be8d6c28f1ec9b8f39aab1ba7d5d585ab09c8debde5e759a2f2968527f5cc94a6f91f8690c8d7970da799b1b7d304b7dde5e7f10a089805ae04d10302008904030303148985ddeef717f2bdeec2f91fc5ae8feafd2ccde3c6cdb50492879497d107fbbfa4ebd31ef49088e3df22ddc899b7e12ab0b8badfe52e99f0cbb3e70a07aa059304c903020089030314dddcd0c0a917ec81f8dd971e88ccc996f31f8dfdeeba9325aac8bef3ef28b8ede790dd0aafa9fa93b10dbdcfa2b09f13da99f2e9fb16e8bf9b86e90a06f4058a04c60302008901dc005b0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block136 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨17,2,true⟩],167,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block135 (.nil))
      46 866 0x3031cf084d2db22f7bcbe8d06809bc5b914eaf7dce920f9e7b3cd27819f9eff22a7ddd3f328af95bfa50bb7f4c6d111bfacb2830a7fd10db706a83b0006018e0102032cf0e0d8d926cfd0d6a71a8db0d1c310c6d9b7a30484b9b2bf2b88fdf68d05c29de7e12cc6e2abaf2084c2a6cb19e3b2a4990a62c10ca8068e030200894f9294bc8f04f1e9dcc10182fdbce5d529a9b38db51e8ef1f2b15d94dbb6fb3bc597e5ef7acb81aab9738ed5ede16fb0c08fb528eeab8e93259095afe767f494d2dd0d5ec60c8f068b0302008904030deddea7813daba6c6bf0ee0deeadb42dda9dcdb1492e280f743d0aaa0b545b6aba7e974f3f3c7a70185848be8af46a9abebc326fbfbed8d75e6f48b8156b9c48ccb0d4cb30bc40684030200892de78ebbbd20edb5f29306fa84dfbf63e8bbd9ff49f58ac7ab3cfbb1fe810185a5fecdf578aca684cb0386eff2f35eb8f4f1f7018c91f7b1b951bf9ca8cd7f989ee88f0d42fd0af305f502a5000601ce0132c395e0e722e2d0dbfd023b880aaf05e203030089289d8ae0bb0183d2e2b2ad0197dae5eac90195b7d5c0e106dcad8db5629284dfa7019eaa8f87fb56fcbaeea5019acdcbe2a56b84bea6c1539ff7c8cf23d6ea8ceb0bf2a3aef90d388c0a9e05e062000602e70109efc8f2db1694f0ee890231be09ec05d60303008940f8c0e0af0188dc9df1f16d81a4bc9d3acc8ce7d51ef193b28166d4f0c3c313c484a2c75ba7e1b4890fdfd4c8893fcce7feb557c3b1d9cb0187b0c58ff7019fa78eeb8d0d2e8209ce05d46000067c012aa991c88721c3ceaeb90ff8c7fb9d39ebfdcbd528a0f798b91fbbb3feeb27c8eeb39f1ee3ab99d10d98a4e6b504b2e1cce70a27ac098b05c40302008934f884acc13697bc859f38d6abb6db0ea9c2a29b10e8b1d3d71287e9acb519c4b7c0e91ae3ef99c71da2decb831ec296a3e10a25a808f105bf030200890303020341ce90eff957b9f485ab5eddeab7910320bd08bc05b30303008905e9f0f5ed2ea5c0b6bf021eda08b105b003030089018390f7e0b503b4b3cbcb0195f9c9cf9774a89ee4973deea5d193018790f0d2f901ace294b0bd2d85d09bd34bded9ebeb01bfcae69f9f019581a4edd13feea28ab515a4e0d8e70d1c8d089a05ae030200890203020303033a83cabc9513abee948750c2f0a9950315e407c0059703030089029f00590101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block137 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block134 (.cons rankEightThird13component_63Block132 (.cons rankEightThird13component_63Block131 (.nil))))
      25 273 0x3030303050003030500000006cdadede0950299e4cfa08706a1ebbcf0dd0340e212960bee25000801e20103030197944ef30082030303a4f01cb900820303049aaf15dc008201b585b8ff3cacbdd503f7a0c587032cd8d24bab030300896882e0b102949f8ddb02cdd39ce90326c6cd47884700054b019bb3eee504c1cdd5b703b28db4dd0323deb445fc030300890586c9969703c98bf4fd0389f7bf9f0321d79144b603030089049fb5f98d0598a3d8ef01ddb6c8a5031efbf743f60303008902f2e1de937bcb9fb129998abb031cc0f541cd5d00051801c49ef9890196dfd383329ff181031b86fe419603030089038097b5bb04e399c2a903bda6d983031988853ff50303008930002f0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block138 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨47,1,false⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 389 0x8badaa0d5bb0a81f197abe90ac4a3bef3a30303bdcd29ac0303008901d78091dcf705b2d889b0fd0203b2f129962e000501fd01cbf6b1868f13cdf3a8bc8506c4d18dbed70303a8c128eb1700087301040310c39fb7ded70d9e80dded9d04b4d5c9f9df0302f8ca27f20303008915e6feb38ae107a2aa9183cb0ab580c5d8d90302e887279c03030089199d8f949f109cec9a83b515c8dbf2fde70302dddb2781030300890403030304d582978be501c780dd83f70202c7f9269f030300896f000701010308b2fce6968b02e6a9ccdcd90202a7fd25a3130006019e011486edf79ee30fd389b0a2a11792cccbe68b03029ead25170005018001088cd9bfeab914e78fbba1930ffebdfc89f1030299db24ec0303008907c89eded1f502c2dfca9ba7020296fe24dd030300890e9daef4a0f71783a9b780fd10e8c5afe5ff030290e524d50303008911e4889d9aeb0f9fb7e6e6f917dbfcdcb3d3030287b724a9030300890695bfe398fd08aef4efbdff020282c22484030300890303018200590101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block139 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨47,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block138 (.nil))
      47 375 0x30304d0b7e1f4c704fba9a7a0ed0206efeb30fd1400076901fe87f7c7dd04e7b4fcc89f0206c8e530c711000601f40109f8c9fbdf930e959bca82b10a92f5a987bb03068aae2fd018000633010cb7db80a3a70facf1cadf8d10a9a3e3c8af0305de852eee0303008972b0b4e1c30489a1ece0c10205cb962ecf2d00075001dcd8c4f7f1019ef2eca7fb06a48c93c0e903059da72de51700053201b3a0d490ad01918af1b08f020589d52dc70303008909aceda9f185038ef9e3a5d70184fdf6b79d0304ede12d8e2d00071e01bde78793b90194cd82b1930ceab0de83b10304cb9b2cbb1700065301030311fcf8d3e8ab05fefdc6cdb90efcb9b3cb930304a3f12bc5030300892bb5d5c4e704bd8d84cbcd020497d72bac0303008904030781c6b8d995098bc695d5c709e49bb4d4ad0303f9e02ad64d00061e010287eddbd5b30eafaa8eaf910bd0e69283db0303ece52ab303030089030306d48c97a3e3029c8487e1a10203c8e229d80303008934005b0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block140 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block139 (.nil))
      42 422 0x903a30182030301a6a32fa1080005090195d11add0400050901b6d217c70400050901c68716a20082030302e2e21490008203030383aa11d7008205a8bfb1ed03d4b3a8ef04ffa2e8e5030de1b83ae22d00053201f6a4c7c701d28c97ed04a995e38f030cf3e339cb1400053201bde2c4fd04a2b2c7bf01b690ed95030ca8b438f41400053201dca49adb03baffcbe90193d599a3030be28b38a1030300890194fcebb10494e5fefb03a395c2c9030bb5d037d02d000501cd01ed9addd303c0d1e29104f8d7d19b030b8bb537b61400056901a5ffda89018cd59e83049283bac1030ad8f336e81400056b01a1f2b1c503d299d3b704fec4f6fd030abbf036b6030300890bc6a082928703ece080dbad05bc9dd3b08f0304c0ca369e3000067f0103c0b5fab904f8ceaed305b68195b10309a0c635a6030300890303029ad3c9ab04c1adc8f901c0b9edd30308c6cc33de0303008905c5988e8505cfc4b59701efec91dd0308b1f033c90303008957c6e5e11d97cccb03eceef4d90307f7bd339f0303008904a481d6b703a89edfdd018db4f59f0307bb9b3293030300897d00510101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block141 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨43,1,true⟩],771,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 119 0x30303030d8508b608000a20010ba60899008203030b9408970082040303030ae108921600081201060c01099907f0008206000501010308de07e90500050801ba07dd0300050801a907da00820303089207d60b00051201fb07d000820303030307e207ca0082030307d507c600821700590101000100
      (by decide) ⟨385, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block142 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨43,1,false⟩],609,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block141 (.nil))
      48 354 0xcd29aacfce50da296f7a8b716c3cecde0bd0302b3f626c30303008907ec87ebedf108d89eba80fb0202b0f826b3030300890fc6e5f0988b0ea9d9c2edd90df5aadeb4f30302aa9626ab4a00054b019187f6a4ef01db82d28ca54980f0d9b703029ff825fc0303008908f8db93d7d902fdc986c7f302029ac825d62c0008019c0109b09bfba4fd06abbfb3ddbf02028ed125a9030300890589fc9487a301d8d486d7e102028bae25940303008917fdc697b8b51bc1f4fffde70995fcaad4cd030285e6258c0303008906c9c6d0caf91688c5bcf4d31b9dc58bd7f10301ffce24e20303008901c7aaca9ea503ecfbbfc7f70201fbef24d40303008904031ac283b297831d9fa7c6f78113f9e0b2dfab0301f0b724a403030089030303031894098e0082040303030303139808f00082030312ae08e90082030311bc08e40082030310c708db01c400050801fb08d5008203030fa808d0008203030f005d0101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block143 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨43,1,false⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block142 (.nil))
      47 238 0x403030301eeb210d60900070b01f28c10970082060005019e01fbb70f870082030301ff9c0eca0d00050901828d0ead008203030281a90df800820303030304030303028da20cf1008215cd93f0b1ed0f98cebae88f0d878cd3cfc5030389c629810303008917f289b89d931085c9dd9db10db6df949dbb0302fe9f28e403030089040301d9bdbd8302e3afc08e810202ebc628996900051601abb38ac5e1018ebbd8eccb0202e6ba27fe030300891500070101030193f9f5cd8f31a8d1ef850202c3c126fc03030089030353e2c1bc871bf695e9ad0984e1babb8f0302b8ff26db0303008932005b0101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_63Block144 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨17,2,true⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block143 (.nil))
      41 126 0x9018001820303379033f900820303528533990f0006140160eb32e10082040303037ee426f40e0007140195d6208504000514019c821eaa0400071d01b18519df0400050901b7bc18dc0400052101c1c916fa00820600050d01cba114e9008206000501010301e0d112b70082030301e4811280008211004f0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block145 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,6,false⟩,⟨17,2,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 565 0x1798fad3e30102d87954440303008932b6d9f3a3bb10e7c8d18be929cef5c1accb0301c95d463c0303008905cfbdf58202d8b4d7f405ee92ba9c04f18fb0c201fa8693b40502e5cf0bba03c44c00054a01a6b0e6e405f3d193c404e0b8e09203fb84d08f01cae8a086050294d20ad903bd0303008901ece0c4a605c3cea1bb04cd9dffa801ebefb5e905c2dd92fe0501c9d009d103b0450005018a018bceaedc04b6aa979704d7c2cdba05bb8bf0a304169803a001d901980304008913adbecfc306b9ea9ac1128cc5ab8303019bac08cd039f370005680195ecfea905b1f9d4e309e2ceedad037af1088203900303008904a2aab2cb11afb088b10de1e0fec703668f07c3038c030300890eccb3eb9d14e888c5f716f1a4e4950355aa06fc02ff490005019001d480f5f508edfbf8b312f3a0caa90348af06d7021400050287011082b1d2ff05abbb9bd511dd8b80df033df406aa02f50303008907edee9faf9502cfa4dfe5876fe1caccad0332e305f802eb3200052901030402000801010313dfca8990b506cac3addae70ff386f9a49d0306a802c001e20303008903f88ccdeee103d7849ed9930205a002a801df0303008902c98ea3f3d708eaab87dd9d0af5b4d3d5df0304aa029301d7030300891290ebe0a30685cecae10203fa028901d4030300890cb1ebd3e7c50490cec6cd9710b9eba1c2b50303bd028101d101bc0182002640012d8990809b058cf5d2d7c901d9d1f0f2c30329ad05cc02e501f8030300891e002901010004030400030303000900
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block146 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,false⟩,⟨17,2,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block145 (.cons rankEightThird13component_63Block144 (.cons rankEightThird13component_63Block140 (.cons rankEightThird13component_63Block137 (.cons rankEightThird13component_63Block136 (.nil))))))
      28 628 0x9d8e4f6abc6d30ceda6978cb89117c3eb91d5a99b0375473b340303008905b387c5d502e5d5f1f4059ae3a7c204abd2e0f701dea18d960501d19008e102fa0303008906f98cf89206efacc3ce09919b9dfc05d9c4fc950401a1e3089702f4030400890987fcd9df02b881b2ac0382d49df5049cb6cbdf07e9ddd59d0575f307af02e90303008901e387b4ca0a89b089c009b787c09704a4c2f5cf03d29aaca604d7d0adfc0485a7e4d3099085cafc08bddd81d306c6e3a5d801acb7f6f109d2e0cbe70980b882be0294feeb9301c2d6a1ea03edf3b7f6039bcaeecd09e8fef6e001a4d192d207f2859ae5079fdcd1bc150cfd02be01b5018503020089259ecab8ab27d89f959128c0e689b3035aec06ca02db01d9030300890299001402fc01019f959285b4f0f305d0a9bcbca2a091078bb09ff99c859b0370483c03030089308d80b6d413e1b886e738d790dfda06cb92d7cd279be39bfd050bc28b17a105d503030089030305000303054c000901fa010203030305000403000023b2f2b4f14588898faf1ce8fdde8b1dcccd86cb60f6fabbc71782d8afe509eeef82992bc485dcd734c7e6b39f03a4faabb3569cfd8ddd24fa9185f10ca8db81fb0d01b9910fad06ce030200894bcdd2da833bc2a3a2bd1babc4b3b169b0c3d1894999e4e1fd398eb5aab748b395b9fb38a7e682b56db3f9f69d18918793a95da8cabed70885d7dbe34d9d9b87910d01a7b30ee306c30302008946bfc3c7dd17d7ebc8f32e90fc9ecf6dd1c0f8ff108290fbab55a2f9cff124c5eafdd569e6d3d29b04d9c8e2d30c97a3d4c749fab1b79951b88ca98d1b92d9b8af0d0197f50eaa06b90302008901f1003101010004030400030303000900
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block147 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩],25,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_63Block146 (.cons (rankEightThird13component_63Block108 hcut01) (.cons rankEightThird13component_63Block107 (.nil))))
      32 373 0x1000602fb010502ed010fcfc394fa96ab059ac186fe87b9024436312e13000501ad01abd8dfe001f9dfa59063f2f5a0037aa506d902bc1400053101d682de9203f2acf98f01c7abca86035ecd06a102b70303008901fddbc8d0aedb01ddcba5f5d1ad0201bb69532c00051a010501f60102e6c1d08777c0c5ad02358f058402a20303008904bef6bcbd1184f39887022a8204d802980303008929000501010309b7ecf589db0c90d488ce9902159503da0284030300890b8d9dd98fe508c7b1c6f6b70211ae03bc01fe2b00051701edf9cff908dcceb1f70204db01f101ad01900303008902fdc885cdab05eceaab8af9020e9203a301fa01bd030300892f002301010c430185e5fef3d6ab0181f7aaa6c7b902413733030300891584ae949b17a8efdcf31e96b4b6fb0306de8111e504de0303008903030500030305370006010106040107080104030400030303000800051d0124b2f3baf824d9a501aeea2195030400890303030003030400000000001d00
      (by decide) ⟨12, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block148 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩],21,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird13component_63Block147 hcut01) (.nil))
      11 451 0x98cafb61e9de5c104c697db0319b802bd018f03030089030303000d9e97e4b28f02f5de85a0d9068df7a4bec20baae2fac6c10386fbd29fa109a690c3dcab0182a99bb58b0c8d9295bea304ebd488cc8e090ef001f27757001801910116c593b4cecd04f6ab99c9dc0ab3cdf0f38613acdfededb20599e6f8b9c30ff0f0c89cb001ddf7d2e8c114d8ace4a8a208a3abc1dcf40908d901b9643c00083d01098597fcdc05e8f6a19d02ccd4c5de078890ccdf01a6aaa2ef09cdd59b9003ebeef1a00399f1deb001a3faa5e00913d29418d60595350008400100000403000501eb0104030403000601d801b2eba2d305d6f49fbd019180eaec6ce0d09148c0b5b602b589e7d60290e9ccfb073ff603f701c22700063901040019be9dd2da9b14b2ecedb8950fa7bc88968f2e86b1a1d2a41ed9cbc18c980a9c8ba2f48928fb80bcb09e0722f502f4019e030335000b5d01066901eacc958bdd0cc4a7f7e182159e83dab6a72581e0db9dd934e5bddc858b1df7dfbd8bcc2ddbbcbdf2fe07138a0293018103033200061a0107f9d494f207a1c7e9bf024eecb131b8089b030400891600060e010403050300050c0104030503000508010403040003030300000000000c00
      (by decide) ⟨10, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_63Block149 (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩],19,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird13component_63Block148 hcut01) (.nil))
      10 86 0x301000d5b010c4f01038de793b401aff89f9805bc85dcb705c7c3b1d805d38186f903de96e89b03e9d4bdbc070189970ae704cd030300892f000f0c0105060100000003000908010403040003030300000000000c00
      (by decide) ⟨9, rfl⟩ (by decide +kernel)
end

theorem rankEightThird13component_63_closed (hcut01 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩],19,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEightThird13component_63Block149 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  change (rawFangClosedBelow [(3, 3, false), (7, 1, true), (13, 2, true), (17, 2, true)] 53 4 (10 ^ 21)) → rawFangClosedBelow [(3, 2, false), (7, 1, false), (13, 1, false), (17, 1, false)] 19 4 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEightThird13component_63_closed hcut01)
