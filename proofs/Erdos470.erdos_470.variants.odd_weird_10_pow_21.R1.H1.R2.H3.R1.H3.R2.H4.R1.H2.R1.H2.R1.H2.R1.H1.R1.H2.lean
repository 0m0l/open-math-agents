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
  private theorem rankEightThird13component_62Block0 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],111,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 212 0xa01e80101888586c1cd6dd897898f021692c0378a030300891500050a010f14010604010601000501ad01060004030600030338bec78d01a3ce8eaf0211a5b3348d030300890000448ce08516d9cad7020ec5cc2fe42b00057201140d063903060a0e132519010d0c01100000000403080000180005180101ad040100003318130c03360301026208110c00000003030800000001a7020120000b010113440161caeed7d320c3cfc7f102149de635840eb80303008916000a0a0104030500040500050601030305000303050700120101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block1 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],109,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block0 (.nil))
      21 311 0xc66017fe6848d01a4c2c1af0221b9d842990f00067b011dbf99f772cdd4fd021cdaeb3da903030089399dc69583011cbe90d805b38f03042100070287018295e8899f01ac89ccbef50219e6ca3bba030300891500050a010f1401050401050a010403060004030600030301afce9d8501cba8d5d70217bce53cda1a00062b0132acf48779c7c8ad0210f98233ca0303008901a9f3d5b5a176ec94bb8b0213fee28a04f9e825000b4301de96998f4a87b3850215dfca3bc40e00062a0118cda8bf3ccbb3d5020f8cc631cd030300896aa6fa90a3648cf593e10212c2b28304edcb2400084301030301adfcbdf139fee9fb0214b8f23ab71100062a014b8b9aff4db5af95020dd5f92fe403030089689bb5d19d22debcc5df0211b4b9e104e2850303008900000000010400810303063300260101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block2 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨89,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 441 0x1eeac1a3b6888b18d883c9be8ff90201b0018577030300892babb5e3bb4a87d3d1a902559a905ce2030300893baa9ae7bf13e3b3cd9502509ee85a3b000502c0011cd4c4a8ad27ae8cfaef024bdef15a83100005018c01dce4b8b123b0ed809b0247c99c58a90303008955aa8cc08758879b9aed0243e2e457c10303008908dbc0cd8b20db8bdcb9023a95a455f9030300890db1c3dca504bb96c9b7023296a25189030300890eabf9f08940b2bfd5c3022ec1bf4fe90303008912f7f4d883248f9d8ae1022beaec4e8703030089039ce4e0b13cd88dfafb0228a6fb4dbf03030089109b8884af418299dca502258cfd4aec0303008932f7e292fd4ccbe2b6bf02239aff4aac030300894acf9ec2d754bea19bdd0220cf9848f5030300894dadeda1a937cbeff8c3021ed59747c7030300892dc2caaded0f9698e4cf021cf2a546d90303008941d39faba715f18ab98d021afaae45bb0303008953b7a4cab939cf82b0f30219e1ed44a40303008916ddd8b1af07c9f2e5e5021892d443f4030300894bb0e49ba536f7c2a1970216d2bf428d0303008954e5bfa99b3a898ba5e90215fa9c41e10303008902d300430101050401030305000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block3 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨83,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 480 0xea59beae7d39b0fd68b95ccf7a902028801a00183030300892fd6a2c3ab43e3f3d4f9026f96d767ec030300890683d8ccb302819dc4910261fbf463bc0303008924cee1c4d7269394cbbd025ca1b661bd0303008901f38eab9534c2ecf7c702578b9b60c4030300890dbbe3af9938b0b3f8f30252a5ce5eda7900057801d0eaecff179af8f9d5024df6a65deb030300893af3acc8c313d18eedc10242f0cf5c942300052801ccf88bcd14c4a883ef0239d8ad56f70303008916f0ffbed121c99ec9bb0235bdac55cc030300893d8ab89efb2ea786e9c90232b3af53d9030300892aa4af8bd9288583e393022eabe6538c0303008945df9d9387179fdf86ad022ad4b250a15f00057801c9aadce52e91acfe970228be944fdc0303008927f5908c8f4198edc2c50225c0d34e980303008941d4faadd149e3bbcddb0223a1984cde0303008940c7a5fbd549b49fbd8702219ca74be7030300891796c6f4ff3bced59095021eff9e4abe030300890bfbaacae137f0a1828b021dcff2499c030300893cb69dd7c74883f286ad021be1d448e8030300890fa4ddd4ad058c9f9c8f021a84da46f10303008909f1b1fff31d9eda89f102199f9946c2030300891198c8e9b705ddc2f8bd0218bde345e60303008901c7004b0101050401030305000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block4 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨241,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 371 0x1c986faf8ab4382a8fdb902188c06fa0303008903030600129885fadbeb11dcce899af10216bb06e5030300892d000606010403060003050005060104030303060006d9b9eda50edfeaea970201b9d51498030300893592bcf5ff11dbbefcd50204ad8022fb2a0006028301040346adeaf1c143f3c7f7f53eff8284dd3cc4df8b9130a1b0ab952de78db1c928f2c7beb126b8a4c4e5259b9387ff22e0f08eb31decaa9b9b1bb287a1cf0f8ed8c1d30cd4b5c88707dfefd4ef05a5ccdba32cddd2c3d32aa3afca8725aee9d6ef22f4c6dda316d197fda71496f583db0fa2af90c30ce88c96f70bcafada910990d7e0c5049c91edad01e1eef3e13fa6afa2bd3cec8ca8f137f7c6b5d935bda3bc8d34a091ffa731e5ef85db2cf1a992c32ab78698f72999f4dc9126dfd1e2c525c2c0a5df270d87803cc8030201cd0008320127d0dc8ab3a30d9af483bbe10211bb069b030300890403060029ed9a9106c09fd9bb02048aee22cc030300892c00210101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block5 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨229,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 498 0x30302000502b2019484a3d4dd1cc7dccca58f0259be0cfd10000802b20167f7a9f505b9acd7970201fbb6169a030300896dd0abcf72d2f7c50205f2a326ba21000802c70144e7e9aa991afcfaf6fd0dbacece8d29e390d8b92b86fa9185019c8bdde939ed8ff2c11082a1bfa541a09ae39f17b5acb08309f3808793269bc291bf27bfabca8b43e7edd4b736a5c1abc70cbad2f8ab3a90fdd5ab10a68fa28f02e3e2f99f1f8ca583cb20b08ebc973cd8d0c6c32f96a49dd305abb5eab736c9af8eb10cdec0db9545afc4efed1bc4d6bcd11ce8bff59d399181ffc92bced5d6d901e3e7a3bd3381e0c7b70996f2949b41e7f6a8f317fd87f5d70387d0dc891fb092e6b50abadbcce72711d6eb42ce0302008901cd000601d801000000001bdebdd888c713e8deb78d850219ae071400056f01030306001cf0d08285af09d09ad681e50217d106fc0303008919000606010403060003050005060104030303060005d7dcbdd101f2c9bf9b0201c3b214db0303008941f6fda4e315fcff8ca10204ca9823ef2a00061801040345ec95ddd117a4879f9b020ddec83e9112000a48010a87bffcb9f703ad95a9bdfd0212b006af03030089040306000ec29a98af04ebb3b2e50201b7b51428000515013cfeaabccd01c1d084baef0204a6a123be03030089150006090103030603002c0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block6 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 699 0x9d0dfcaa3039af598e1020290f01790030300895be2f0891ecbd0830206b2d0288822000802c5012acd89b4cf2babbcb6cb2ce8a2bac32dc6d5bcbf319ed4c6ab31fd87c8a733b9edcc9f3498a0ce9b34c7ba8f9935a5ed919536e2d3958d37c18697893b9985a0f53bf7b8a2f13db49ea6e93e92d1a8e507e7c980bd08c5fc82b90a82e286b10ae19588ad0eb99492990f97c7949510d4ad988d11b2e09a8911e1f9db8712c0acdd8313fd92e0fb14dbc5e2f718b3c4ece31991f7eedf1aceddf2d71bad90f4d31bdcaab5d11cbaddb7cd1df7c3bbc51ed5f6bdc11f858ffebf1fe3c380bb2092dcc1b9271397f045b201c9000802c5010303000000000ea6e3d9e3c904e2a19df6c3021bc307b7030300891b00052501d3fdcf9ad10be29cbde0cb0219d407a1030300891400060601040100090381010401000502fb010edcdcc6870ab1f9de8d0201d48815c90303008958a6fbd544beb3870204fc9825af2200080298013a89c4a38338ecd09ecf36b2e895e73595f491b32f85affbaf2de8bbf6fb2baed3ee932a91dfe9df29c3a5e7c528a6b1e39125ecc9daa924cfd5d5f51ebf91bff11da29dbbbd1ae8b5b2d519cbc1aea108b6e8f0c90799f4ec9504e08ce3ad03c398def93e87a78ce53ceab388b13ab0caffc93993d6fb9538c59cf8fb37a8a8f4c734eec0ebdf33d1cce7ab2dc188d1a72ca494ccf329eaacc48b28cdb8bfd727fefebdbd26e28ab98924a8a2b0a1238baeabed22bcf4a9d321a080a59f20d1c6a385270ef4ca40dd030201cb00085f0124c38ce8f5b118b1838effeb0213f806d103030089040306000594ca83e907a9868ce30201c78815ac03030089629ca095fb20dee087a90204d59a24fc3d0006180103030cd5adf6a119e3aae8db020dffce408503030089160006240111f099a3939905fadde186b30210f406af030300890303060003030303061e002c0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block7 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block5 (.cons rankEightThird13component_62Block4 (.nil)))
      24 134 0x40100051f010bd3d2d3b50dc1d7d0af0266cd0dd506f811000a6b01030305000c87eaa7d10482ce8d9b0251d20cd306da1500084c0104030403030303030bf7ceedd69f03fd9aa4c7b502139606be030300891d00110101052301048a8ae3d301ae83cbf102148f06c004b60303008915000606010401000704010303050300280101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block8 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨199,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 491 0xa8cceccebbd15e0abaea2ff021d9707d3110008039f010ef2f0949509d6c1f4cfe7021b9a07bc030300891400060601040100090381010401000502fb0149bda7930ac4bcd9b10201e0ed169b0303008947eca7b96686f6930205a2c726bd2100080299012ad880d2ef0ba691beeb09c2c789c32790ebe89f0497e7e9cb21e68cc8a72082c292ff50d2fefb0fb7e5aea92d868a8d852ba2bfd7dd0bf0d0c3d925f7e0b7e506c5f1a3e104e2a6eeb922b0cbcd9515f7c2d7fd33c5e7b6d931e29d81b112b0adedad2cb7bde1b90d85cecdb50ba284988d28f0a8f6e937d7bba69718a5cc929316c281dceb3490a6bbc71197a2bcf32ee5c79bcf2d81fce6a70dd08dd2a31cb7a081d13a85c4e0ad38a1faab8518f08b978127d79dc6af08a5aeb2ab178cc0e1d9270fe7d642d3030201ca000661010303000013e99faa9ac51dd294ab99d702159206eb03030089040306000aa9da97dd03b8c8dd9f0201d38915fd0303008908e4dfb49759c9f0a4dd0204f99b2689410006180104032cc5d792a50eecc7dbb7020eebd241f812000a4e0121eea4b7b0bd17e7aabaf49f0211f706c703030089030306000303030306001bc6c9c705f4f396ad0201b0b214f30303008901aff2919bd5019ab7a0c3c7020491962499030300894800060a010200008104002b0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block9 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨199,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block8 (.nil))
      17 859 0x72cdd7872699f2ad0279e60ed90303008911000604ac0127f3e6ff34adac950208dbf02c8b0303008912000601f80107bc9aa1993b88a983dd28a09ee3a51eec99d3892ce893f4dd23b48ee4c110cc84c4890797ffb3ed20fe86e58f17ca81d4f304e1f7b4bb38ae8696ff09a9ecc5f33cf5fba8b72a8df187ff20d9ebf7e31781cbfa9b0dcdc6e9ff37e5d0bca72eb1cbac8b3cadc5cddf32f9c0bdc32091b69d8b16ddb18cef30c3b8be91278fb3adf514a7a98dbd0af3a3fda118ef9e9ef50fbb998ed939d3a2e181309f9dd0e50d85918fa703d18bff8b2de995d1b324b590c197019b83ffd934e792e29d11cd86a0df271a93d24caf01c9000a02bd010621011ca1e0f2a503e6d283fcb70201ebb0e801e58d0303008917000604c00104010005029e014ee78ebe871aa2afbfad0278910ed40f000802a0010ab8d9ffe303bdc8d5a10202c88118b7030300893ff187e963b396a30207d8852aa922000802a001299fc3a1df36faa0b1db15afc6def3238aa3eeef2acfe1cbfb38aabedbf716dfe5898f24bac2998b0ce7e6e7d91ac2c3f7d532000502960106d2c7b4e90e988591f51bf2e2a1f137a89cc1e90882e5df8510f8c1e6ad1ed39ef6a93a88d996a10ae3a2b3bd12a8e090c92083bda0c53bb8f7c0bd0c93c0ddd931c0f99f87029bc2bca31dd0fcdc9b2babd9ec9732f197c9a303cbe0e6bf1f819b86b72cdbf896b315899ce58122e3f9f4fd0199a0a2950ef3fdb29134a1b5f3bf04fbff90db2aa9b7d2892717889049a70192000a02a00106029a0103030600058cb38697df0a84cb9aad950266fd0df603030089040306000496b6aaff0ab2d680d50202a1aa17e8030300893c9bd6fd14899cff0206e3fe29a0030300890000040334cde59c8b32b99abdb72e9085808f2bfbbaa1bb2194c4c8971efff9e9c31ad6e4ac9b18c299cdc735f7fe97cd33e3b3b8f92fba9dfbd12da5d39cfd22beddc3d920aa92e5851c80fda7dd19ecb2c98938ccb08ed136b7e5affd328ecff2d52ffa85948125938fbadd22fec4dc891ed5af9ee11cc0e4c08d39f6c98a9337e1feabbf33b8e8ee9731a49e8fc326bda8b69f24a8ddd7cb1fffc89aa31deafdbbcf3ba0e285d5398c97a78134e381e9d932ceb78b85138487e2ab10efbd83d72ea5a1cddd2714abfc47ba03020089000000000303029a001b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block10 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨193,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 700 0xefcd3dae9eb16e9dfdffc89021e8b07e211000804dc0106a4b19de78b14e59ba9d0c9021c8607cb030300891500060601040306000305000506010403030306000e8298f8c504d688a8970201e7eb16c7030300895abc8fcf6ca1c3c50205b7c32789280008029b013ac4edf6d129d9a8e7b508829ec8fd32acce83f919a8e9828508bda3f2e921fc8e9ec91190c98fad08dae6c7df33859682db11ae8be4a342c6d58722d4d69dab11e9918e8f2ba7fbb9ef1abcb6aad31bb2c0feab0ac6fbef8f2485e69aef139aa18bd335acb0d3f724c0ebc4db02e9e1a6a32d9490e19f24deae99d113f2e98ab52db1d3b6951cc68ea6f903c2a9a5852decd8e0810c95cec1c936bffdfcc52e8a9bb4f71d9ed6a5db36ddc0d1bb25f1fbc29f1dbc98fad10cd0d3ebb5049af1a3e72710a6cb43d701c80008029c01030300000f9da5c3bcb31bb5dcc0ea810215e606f8030300890403060008d0f7a7eb0d90a595b90201d9d116a803030089019996ab9ca101e0adafb08b02058cf326d443000602b3010303179bd287e73196d6dcdb29f6ebbcab08dbfbc7871497a9db9b2e92aeb08f26f2c38fdf05d7d39abb30a08fea810f859ff4dd07e5b4d4ad21e0b9a9a12d9be7bdb50c80f7c89104e18ca7e11edc90fcd5279396e49d05f8a6eef939eeb098e118d3c0a3bd248eeeb7d102f3fec2ad36ea87ec9515cf97f6f10581dffc9f1efce4d19317dcf9b0e331d7fe85d701fdb7cfd31bf8bca4c714d8d184972ed3d5d98b1e869ddeb93881a2b3ad30e1b792fd0fc6c79dd93a8f83ed9f18f493f7fb08a6dbfda9270fa6d942fa030201cd000862011c88f782df8321d2d0c8c7b10212be06d41100091b010308a1c5b7968310b7c2f397a902108c06a3030300890303060003dc8de4b106f3feaccb0201b5f0159c030300891088b3e3d3659481b0f10204a1d024e10303008942000609010403060300300101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block11 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨193,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block10 (.nil))
      17 662 0x1b0b2c6f1088e94f5bb027aad0ef60303008913000604a7013badcef93aeba4930208eaa62ce20e000a04f10115cd9c97ff05d590f8ab20faef839b1182e3e3c737d694d9d327de89b9ff07edf2fad7338bdca59b2b8fd6d5b11b97cbb5dd36bda9c0cd26c59ea0f91282dacced028acfad991db0adb8890db8a298b51afed785fd0b86cbe6a926aca9f19916b49ed1c501f1dafdb92d8fc4a7fd0d9fade8d538bd97939930c191c3af20c986a3db58efe4b32bf6d98ef717b495baeb07bc8a9b9722e1e8a68712e9dd86b30aedd7b6c9368bc0e18d169baaa1e506a39f829139bd8dfcbf29c582dceb21c8fd8d81271afbdb4dc601c8000c02b901030305b39bf9f30695b189a10201f2d9ba01e8d214000802ff0104010005029f0111af94bbf19914b181f0a5c3027bef0ef1110008029e0103908a86950185ae82870202d29b18e703030089328b86df37dfe1b50207f6d12afc220008029e01118886fac126a5cb979d15cadf86bd2ae8a3a3991ed08f9eb533edd3bb912392e7aab138b0abc78d25b493b0af3ad1d7cd8b29f6ebbcab03febb8eef32fc9bd4a30d83eba6e737bef3e09f11c6c3b2e312f6b7d1f32893fbeecf17b98fddef2cd6d3facb20bebff5e735dc8492c325819881e33a9edc9ebf27a2c487e101aa93daa52be59c93dd05ecebe6a134eaccabd50ef29bfe9939ada4b7d113b4f48a9538dbf3b715d6a0909304fbb3ffb31a98f89c8f079ce085b11cbaa4a28d09be8c8baf2717e3f34ab7030201ca00086601066001030306006bf0d99cc108af88d6cad3026a970e91030300890403060009d9bddab907cce6fee30202aaa91897030300895ea1b7ab46bcc6f90206fefc29f23e00061801030321f4f0e6d132e09dfeab0214fcf648c7030300890000000003031c001b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block12 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block9 (.cons rankEightThird13component_62Block7 (.cons rankEightThird13component_62Block6 (.cons rankEightThird13component_62Block11 (.nil)))))
      22 682 0x30302000802eb010501000502a301050004c7d4b9f5f90cc2adb09b830201bda2119314000602c501060006eae299cf09bfc2adc50202e9a41ace0303008962a19eed47e7948f0208bbee2e8d030326000804b5011293819beb09a3c29bbf32dab8e4ff29eaf9e4d338d3b3ad8f2fe3f4ace31e84f6ac8b1595b7abdf2ea8d290d525b99390a913da958fd10aead68fa519d38fd7e110e3d0d7b53a9ac7a0f531ab88a0c92bbdffb09122cec0afe510efc2af8d088083aee116e8bcf79d0df8fdf6f137aff4c0b12ec0b5c0850cbddbdae303ce9cdab72d8593a3f72495d4a3cb32fe8dec872a8eceebdb18afd0eb830fc091ead728d3accfcd1fe3edcfa10e84efcec90595b0ce9d1ea8cbb39315b98cb2e72ecca797dd271c8baf4fec01c9000602e2010802e00103030403049ede9fe3bf04e9cebcdfd502028ffc8601efc6030300891c000c02e40107dcf1b38909eabeae9b0201ad8f10f207d00303008903030500041b000502a0010fd98094e3cb0d9aa791e4e90271a70e9e11000802a0010d94a697970dbac4c99d0202b5ae17dd0303008928e8bec534d49ed70207a08a298d030300890000030302e1cada8303e98991bf05f88680b706ffc4b7f30ca4fccd9f0dacbb84db0fbbb7f3d310c2f6ab8f31b0fee8e532b8bda0a134c7ba8f9935cef8c6d53af4b0dc813bfbef93bd3e8aec82b53f92aab9f10da6c1fec90eae80b68510bcfda4fd11c4bbdcb916e9f3f1e517f1b2a9a11a80af98991b87edcfd53bf5f68dab3cfdb4c4e73f8cb1b3df4093efeb9b04e4d5bcd705ec93f49307fb90e38b0982cf9ac729f0d7d89d2af8968fd92d8792fed12e8ed1b68d0ea887aff30fafc5e7af309dcea5852715e09e47980302008901f700060601000000000303030306000a8ae2a9c2c30c99b3e583d102618f0dc2030300890403062200280101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block13 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨163,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 612 0x588b688b7c9169cadc6eda30215f1079f0303008915000604a90114c3d39d8fc112b48f83c7bb02138706e903030089030306000bfa89f6bb0dc8a3eda90201d7ac178c030300894efcb09dd11aa9badf9b0205868627ff3d00080289012ee8d3d59705d491a8a317b0bccd9b209ed29fd71ac2e6bcd323b0fc8f8f038acfb4d70bf8e5879310afeff0b1199e85c2ed2afab0e7e501e5eebaf12e8cdad79d04f898aaa916d4c3cfa11fc2d9a1dd05c180a6950eaf95f8d1208bc19dc928f9d6f085239deb8d812c8c80dfbd0be5d4858514d3e9d7c1198af4c0df21f98a939b01d2ddb8e30ac0f38b9f04e587a89b0dd39cfad71fafc89fcf289dddf28b2cd4e8dba903c0a6aeb5159cd1d3ad1e8ae7a5e922c1f28f872bb087e1c32fe792cae1270f929345a401c90008028901030300030007028d010a8ceef4a903aefaa6e30201bfc616ba030300890291b3e3c4fb01c0b6e082a90204bed426f2260006028201030314b2c0979d2180ce95f1089a9293e914e8a092bd21ec8e8cb12eba9c8b8515d3e088fd22a1ee87d128c8f586fb0394ab869f1cb0c783c728fed5829b03ffeafcdf10cdf8fbb329ea94f8db04b5caf7ff1ef386e7872bc194e5db12dad8e3d31fa8e6e2a72cacd4dc9b06f88adbbf2094a6d8e72ce2b4d7bb0186e3d7b50dd4f1d68926f18dd3b101bcc3d2d50ec0b1ccc91b8ebfcb9d02a883c9950ef691c7e9159d98c79321eba6c5e70984eac3df15d2f8c2b31bf9ffc1dd28c88dc0b12eef94bfdb270dbbfe43af030201cd0008310104030303000506010808010403060003030600029cf0b6875efae7ad0203d4a224f8030300891b002f0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block14 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨163,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block13 (.nil))
      24 883 0x602dd0108e6eb84cea310cdd8b8de81027ddc0fb111000802b80106c9cfa9f10298c58dfb0272ff0f980303008913000601ef016fce88994ca0e1f30208a3d82dca030310000801d3012afa9baaef20f09e9c8b0cdca3fec302d2a6efdf02a38da59b2a9be895e71687edf89f0bfdf0e9bb28000504bd012ef1cd92d51addd2f58d10d3d5e6a910a4bc9be5069abf8d8124899ceee919ff9fe08522fbd08f9d18f1d380b904ddd8e2f12cd6b3d3bd2ca79a88f9229d9cfa950e89a2dccd03ffa5cde930fcff85e726f381f78312df87d9bb08d58acad708a5f18093309ecbf0df1c8ad1d3971280d4c4b30cfbd5fd8102f1d8ee9d20e0b6d08516d6b9c1a111d1baf9ef07c7bdeb8b02c2bfa3d92718eb8a4efa019c000e04db01178a82bfb907d8d695930223d008ba03030089030306000bcda3d688a10be2cd9a9ffb02219b08a1030300892c000606010403060003050005060104030303060003e5998c9709dfb2e29d020292c118c60303008954ebb1e51ca3e5f70206b7c52ac228000802980115a6bba3d328abe0b19f1cb3d2cd872fb8f7dad32ace819fef0bd0ceae8b31db98c9a312dde5d7bf1ca0b89ea52fa5ddabf123adcfc7d904b09cd5f531c7fe9ac112cacba8dd06d2bdc4c519d7e2d2912a94b293c90b96ffa1e531a1c9bcfd12a496cb990db9a090b520bec59e8114c6b7b9e927cbdcc7b5318eaf8e9b1290fc9cb70698eeb89f199e93c5eb14b39d8b8727b8c298d31bc0b4b4bb2ec5d9c2870685d489bd198af997890d92ebb2f1209890c0bd29dae387a30addb095bf14a082dca52713a6cf49d201c9000c02980113f8a0a5f7d119c4b9a3d6fb0219e807c703030089040306000ab488cef903bc82efd3020281d818a40303008924a1a1ab5a98c9b9020685882a8803030089000003031fe7aeffbd2898e2e09106f8f2a2890faaa682dd079ed0e6d10fd084c7a520b2ec88cd28e49fe9a12cfcf9d9cb03abd5baef148ebcfc971cbff0dceb14b49bc0df1ce5cfa1b32dc8b6e2db03f792c3ff15a5b78eb71dd6eaef8b2eb9d2b0b304e8ae91d72edfb0f4fb058e8cd69f15f0f497c71ea2a7f89b22bb81e8c52aecb5c99909ccc58b9111fdf8ebe509f2a3cfd912a3d7b0ad2386bef1d52bb7f2d2a92fd0ccc2d305ffa8a3f716e28fe59f1f93c3c5f323ac9db69d2bddd196f12ff6ab879b27128f9948ee03020089000000000303029600290101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block15 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨163,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block14 (.nil))
      17 895 0x7a7ae9fc9eb02b7e4dfedf90201e08d1211000502a5010303060003eda3cae507b1bdb2f70202d2db1cfb0303008949f7feaf18d2d4e50207f893329526000a02a7010ac5f0caf918fe8fd3dd03ebf5e5f512a494eed928bad89b9d04f09fa4d121e0ddb6993098fcbefd05b2b483ff13ead38ce330db919eab0d90d8a7df23a79bd4a331dfbadd871ccda0ef9f2b85bff8832d8e92f5bb09c3d9feef26b49890b702e9df99eb1980a2c6af27b8c1cf9312a6a7e1ab20dec6ea8f27fad6aec104b09db7f521a0dbc9bd2fd8fad2a113ece5ffb522a58588990d92eb9ab11bcb8aa39522e799e7c7319fb8f0ab1c8d9f82c32ac5be8ba731e1cdcfd90e9794d98d15b3a49dbf2719e29456f101c9000e02a5010504e3010303dcf3fbe7f5019efbfecda70202c283960284d515000a02a50107f7d9d5d102d2c8c79b0202d9cf1c90030300895edbfff31fc9aad102088cee30db22000a02be0109bcb5e4b506fc8ff3c901fbc491f131bdf6a0b524fcb8ec9922bc92fbad1dbbc799d51afba1a8e919db8eb0b3179ae8bfc7129a9cddef0fd9f6ed830398b9b8e75893c7fb2dda9fe5d32b99f9f4e70895e7c8ff05d5c1d89354f5f6bb3097a884ff23d5ead0e32195c4dff71c94f8fe9f19d4d38db318b4c094fd15f49aa49110f3cec2b90eb3a8d1cd01f1eb9db131b49dabf52cb3d1ca9d29f3abd9b128d398e0fb2692f2f08f2192a78eb71ed2819dcb1db1eea5951af1c8b4a919d1b5bbf3271abc8e54b001c7000c02c0010665010303059693bfa3a104e484e6e9cb02029faf8301fd92030318000802980104030303060002ea8495d7bb78d6dcc7e9020192d61099030300890403060006fa84e50102e2e31a28000502820145af82d5659d94c70208a8ab2ee10303008912000601d5010799b3f2f313a7cd819f2bc3ff9df705cfc0acf31093e5f59f1ca1ff83cb02bbd9a0f30ec9f2af9f14d0fef6b520df9884e106f8f2a28913878bb0b51dcbb0f8e129d9ca878d0ff3a4a4b51c81bdb2e12fc094fdb909cbd68cb521e888a98d2df6a1b7b906b7ef80b512c6888ee12ae2baabb904edfbbab50af58881cb1783a18ff72f9fd3accf09ab94bbcb13efba83f71ffdd392a30697adafcb12a5c6bdf718acd3858d24baec93b90ad4c6b0e116e2dfbf8d1ce9ec86a328f88594cf2eff91dbe5271a91d550ff030201cb00081d0103030000030304b5dd899d0101fdb59a01f2ff030400891700170101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block16 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block12 (.nil))
      27 221 0x1f99ca5b503a190bffb0202c6d315af0303008907a78db79b07d3e7f9b10202b89b15812400051401bff9f0c9048e8583d70202a4cd14f20f000601be010990d8e89b990385c8a2deb302028a86149e1200062e0109badd99b68f0ba7bfe9b0c50201f0f413f60303008902e2bd84e0c3059fb886eed10201d6fd13ad2800081a0105ffd4bcb4f506d89298d49f0201bdca12c9030300890303040307afc7bf0101a79c128d08c1030400892a002b01010504010303050005c0c9c7c907b7d89d9b0202a2f714a408a803030089040305000403052100080101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block17 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨157,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 430 0xbebf788ccf70debabcaf6e50216dc07b1030300891500072101ebbd99d8a701cebf88c88d0213e406fa0303008903030617000d028c0107a5f8eab702b7a8a3bd0201c6ef16f010000502af01bb8cdec5018be3ede0970204d4cf270f000702af010403088bded7db1683fa89b701dbf896870fd493c7e32594e3e9c702f4c6c4bb1ee4fda7f32cdd98d9cf03c0eddbd511b9898db12da9bff0e90b89a2cbdd20c9f2edc12ec28e9f9d1a9a8cabed2892a7ddc92ac3c4bab108a3a795a52493ddf8dd01f3c0d3d117b490f5b525acaca7911184aab3e11efcc5e5bd25f8d3beab03d8b6999f1fc8ecfcd72dc188aeb312e99ff9af20e1bbab8b0cb9b9b7db1ab1d4e9b721ade2c2a52fa5fdf4811afdfc80d128f697b2ad2ff2a58b9b0dd287e68f14ce95befd270dfdef44d2030201cd00085e0104030303000525010403060004030303060002a2d1eee5af0f8db8c7d8ad020db1069003030089040306220005330105e6a0b7930cdffd9cb10201a28715dd030300897394b181b90286f89e9b930203e69525d125000a1e01030306001092d694f510c6cceae70203cabd2584030300891800370101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block18 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨157,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block17 (.nil))
      24 531 0x601b90101baedd9cba50dd4ab9694e7020182c30fd612000801930106a5f2c89d099b90ddbf0202d3d51ae81000061401188bb1e72f8ac58d020899ff2e0d00091a0104031fc49ae9b50ac1b3cde70219e4c950b912000c01a101040304ce8890970101e8899501f1ac03041100060186010a96d9f694cf0ad3eda4d5bd0224ff08cf03030089030306000f88ebd49aa70cd1b9da9ed50222bd08b5030300892e000606010403060003050005060104030303060005a3e2e5a905ec9db5f302029d801981030300894dd193db67fdefc90206d7812ba92800085f0113cdc6fbe906c4c2a9a3021485854b85030312000a029801118bc3d5c9a717f2b5ebb79d021ae607d9030300890403060004c6c6f38709eeda90ed02028bc418df030300892aefa0d535abea870206a2ce2aee030300890000040318e58df1bb19ccb9ffef1b9b929cd71c82beab8b20879af38f20eec781c322bd9f9eab23a4cbacdf0bcc8588c50cb3b196f90e8289b3e10ee9b5c29512ee928a9913d5be98cd15a496b5b5168bc2c3e921b2ac8dc12299d89bf523e8b0b8dd24cfdcc79128d4b98f9529bbe59dc92b8abdbab12bf1e9c8e51499a3a4cb1580cfb2ff16cfa7cfe717b6d3de9b1bbbb0a69f1ca2dcb4d31df1b4d1bb1ed8e0dfef07809abbd507e7c6ca8909b69ee6f10a9dcaf5a522ddbda7f323c4e9b6a70beca3928d2712e7ea4a9e03020089000000000303029600290101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block19 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨157,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block18 (.nil))
      18 714 0x2b3df8ae8d509e19281d1970201e8d51382030300890303060007dfadaedb05c2d8b5890202c1a11d29000504ea01698faa914a8bed9b0207c3e3338e030310000802a3011ae3cdfaf70adde39fb31aeac6bf930ae4dbe3cf1af8b7c7cb0af2ccec871affb08be70af9c5b0a302f6d082c123899dfde502fdc8c6dd239096c281038bb9cf95239e87cab90392b293b123a5808ed503b58ce8bd23c7dae3e103bc85acd923ced3a7fd03c9f6b59123dcc4b0b503d0eef9ad23e3bcf4d11be0c7c6ef0bdadcebab1be7c08b8b0be1d5afc71bf5b193c30befc6b7ff1bfca9d7df0bf6befc9b03f3c9ceb9248697c9dd03fac292d5248d908df91c8a9ae0970c84b084d30481bad6f127199a8258c401c9000e02a3010503b5010307c2b6fdfacb05a4bcceb7d90202ceaab60289cc15000a02a3010291a0ebcf06f8db9e850202d2871cd4030300892b9d82ef0107f69731d10304008922000601db0107b8b2e0cb269bbbf4cf03b0dcef872293e6838b2bb9e9e2e71a84baa08327b293f1a315fce4aebf0da28ccd8d2c8595e191099ab6dbc927fdbfefcd018b8af8c11fee948cc52d9beddde51be6be9b8118f5c0a69107c090e3ad14edeab4cd03b8baf1e90cdebed1c52bc1c7e5c908d6e8e08127b9f1f4851edf9a92d30da9eacfef1ad7c4a18f09a294deab12c898be870192e8fba30ec0c2ccc32da3cbe0c724c8f3ff951393c4bcb120c19e8dd10f8beecaed06b196e9bb25949ffdbf1cb9c89c8d27199dbb55fd030201cb000a01940108220102cbe9a3b89f03e7ce9ac7950202aaace00281f814000c5001030306000b8cf59dd7850fcafbf3b8c7020198a310c01600061801060005aae7d8a908c4fa89830202d8df1bc103030089040365fdb6f1eb21ff92a5f902088a9d2fd328000a1c0104032a9dfdc1992e9aa4faa3021ac0b752c303031400081d0103030000040304c999cdbb0102878ceb01f7cb030400891700170101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block20 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨157,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block19 (.nil))
      18 198 0x78496b39d02ac87bbdf0202f4b616b7030300891400093001f1cc8bbd06f2d989970202cfb415d403030089041400050e010600030300090a0104030200060401060003030403060004a1e2f7dd078fea85ff0202b9981dfb030300892fd7c7f75e8080fd0207abca332900091a01040329afdc9be51dedb1d0ef0218b5a959f3120006220106060100000000030301eecba0c104fec0ebbb0202ad8215c31600061c01030304b7e1efb78d04969fe9e3df0202f19ccc028dd9030300891a00190101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block21 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block16 (.cons rankEightThird13component_62Block15 (.nil)))
      20 383 0x49f58b8f18d1d9850202e6dc168203030089120008260108a3e3e0a305c7d6b88d0202c38815a003030089041500050e010600030300090a0104030200060401060003030403060002eed887837a9dad810202c8c21db403030089169aec8955c18d830207d9c732f8030300892d000601d50114fdd3bb9f16b2a3b59b199bc3a9931ad093a38f21d7a384fb238bf2fef725f592f2ef27a9e2eceb28848ae9e929b8dae3e52ca1fad7dd2dd6cad1d902db82b495048fd2ae9106f8f2a28908adc29c851c8ea1c7cd1dc2f1c1c920ac91b5c121e0e1afbd28e7f191a92a9cc18ba52d85e0ff9d2ebab0f9992f94d8f69730c9a8f09301aff0e4db02e4c0ded709ebd0c0c30ba0a0babf0e89c0aeb70fbe90a8b31098b8a5b111cd889fad14b6a893a515eaf88da116c5a08a9f17f9f0849b18d49881992719adce589d030201cb0008390103030000000001ddf181f949fb80d3020297a214dd03030089030301f9e6cba8b303b9aeaaabb10202e3d0f90288d80303008933001d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block22 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨151,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 627 0x6028f0108e187839d0ca7aed5df0201cee317aa10000502b401ded7c8d6d701afc2d7889d0204ecaa28b411000802b30117fa958ba11cc097bbe525cc9c9ced2a929ecdb112c29191e5178893c2a9209498a3b124da9ad3f50fe68f958714ac91c5cb1db896a6d321fe98d7970aae8b9bcb0ef48dcc8f188092ad971cc694dddb2dec9cd6f3048485d9970d908aba9f11d68ceae328b498ddb72cfa9b8dfb07d886c0e30c9e88f1a725d896e0d92a9e99919d04fc84c48509c286f4c920a092e79d24e69597e12df299f8e9048a82fb8d1dc490eabf228a939b832b9697fc8b01ae80feaf1ae88eede11fae919ea50aba85dfb7270ec4ff45ff0302008901cd000602b3010000040303050005250104030600040500051f0108b7fde5818502e7ffa1d5d7020df5069f0303008915000602bb0105028201b182d3f105d4ffdffb0201a8bf16940303008901a4acca87d336e498d7f10203f9bd26b0240006028201030327a58fe5850e8addd0d90a8492d6a11f97f9f0952c9ecb959913849980ed0efdce86b52491b5a0a92d8fbf8315c0f6d8f711baabdebf26ce92f8b305a6caef971abab2898b16b3e78ed32bc7cea8c70f99c1cfbf24ada8e9b320a6ddeefb078cabdacf1492fcffd329a6e499c725a0999f8f0c85e78ae316cfdad7dd2be3c1f1d127dcf6f7990ec2c4e2ed1bc99687f102aee3f3c52cd6b2a7ad13bc8093811e85f3dffb04ebc1cbcf64f6d19715f8ddeb8b20c2d1b88507a89fa3d911f292f0d3270becb942bc030201cb000733010537010192bedacd05e0c4f1ef02019ef315e70303008964fee6eae70195ccfa91cd0203dcd925e2030300892900060d010403060003030607002e0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block23 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨151,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block22 (.nil))
      26 730 0x12b786e893ed0692acf886cf0226bb08e411000804db010cb58ce18c8512e4d8f3a1970223ec08ca0303008915000606010403060003050005060104030303060008d8dac1c302f2f3c0c10202a8aa19c00303008952a2d1891bb69b830206f8fe2c9628000802980103ad81d5df22f2bfcf9b05a188e5d324e6c6df8f09899785bb28ced4fef70afd9e95af2ac2dc8eeb238eaeb4b914a5d2ffd52582b5c4ad1699da8fc928eac3e4951a81e8afb12adecaf4891bf5efbfa505f4d595ad25ba938ee907e8dca5a127ae9a9edd0bd0eac5892b96a8bec50dc4f1d4fd2d8aafceb925d681f48716eda6bfa327ca8983fb18e1adcf972bb297a3e31cc9bbeeff2da69eb3d71ebdc2fef3178995a4c108a0b9efdd18fd9cb4b50a94c0ffd102e093a59f22a5d19edb1af1a3c4a92714eafb4cc201c9000c02980105e4cbfa95950ad7a1ac8ea7021bef07ec03030089040306000ba9bdd7ed07e590f3cf02029695199d030300894696cec73eb8f9ad0206c2c02bda3b000802b6011efbd4cff10efeb8a7b51db29984dd0db4fcdca11a9fa1eeb50aa285c5f918d5e6a3a108d8c9fae517f188bdd707f3ec959b16a7ccf2c306aab0ca871394d5dc9b0397b9b3df11cb9a918701cdfde8cb09dbf099a3288ced9f870892b4ce8f26c3b1d3f304ffbdb7e723b0babdcb03b681ecd321e6fef2b702d1a487892182a18ced0187e8bbf51fb8e5c1d92ca38ad3ed1ca5eeabb12ad9cf88d91adcb2e09d29f4f1a38f19f7d4fad328abb5d7fb18ae99afbf27c6d7f2b117c9bbc9f526e1fa8ce72713c7c04bd9030201cb000a7d010e989de99dad04ddb4cddf8f0217d007c31100081b0103030ed1f08b87b504f0d083d7e70214c9078b03030089030306000a9ba9f7b707ec858ffd0201e8bb17ff03030089029d8cbf82e55f849580f70205b9b229c74000061801030309e1b8c5cf2294ceb6850210ac9747fd030300891600062c0123010107120103030287028400820303060b00060101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block24 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨151,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block23 (.nil))
      20 712 0x7fab1cda505d390e7b70202c4b01d9c030300896ee3f7ef4bfdb1e50207cd9032ce22000a018801138c85dc8d25a2e892ef021984d457d5030312000c02c1010502bf01e7f592b50583a290a70202b69a970287811100084a010401000502ba0106c0a8eddab70dccffd0a8fd02019eaa10ea12000802ba0108a7bcd1d309a2fdbaf10202c88a1c86030300893acb88f961d196d30207d8a030cb22000a02bc0107bfbbe68f228e958ceb28fdaeac83159deea4bf0f9ce0dbab29ebba828702acb9f2ff1cfb9399db2aa2bfed8916c2ffe5c532000502b10109d2d8fd9903d1cbb4851ea0a4dae1258fbdf9f911affdf2b5138c959ebd2ddaeec599069beeb69120eac7dced1ae9ba93d90789fa8c950df993abad28c7ecd28907c0fff797228fd99df328fef2bd8b159fb2b5c70f9ea4ecb329ecfe938f02adfe84871cfcd7aae32aa483fe9116c4c3f6cd1db3dd95e509d49d8ea116fbc9e1cf039c89da8b10c3b6adb92719c8c754930192001102bb01d3c9aae1010291c6ff01fcbb03040e00084c01030306000f8aeeb690ef0baed1848a85020187db0ffe030300890403060005b383b9ef059ca6f2e50202c6d21bac2e0006140141b2968d15e687af0207fde42fae0303008912000601d4011ff88bb8bb15b99ec2873bc4d59f24aaf18d8b1e9ee9eba713dffcf4f32d90bcb6ab22d1cfbff71db29984dd12f3ac8ea92ca3ebcfe121e4fed9ad1bd8f7b7c9119a8ac1952acaca82cd208bdd8c9918a6b49da10de7c7a6ed279886e8a51cd999f1f116cd92d08d0c8ea5d9d925bee59b911afff8a4dd15e0c1e9c30ba1d4f38f24d294b4c71a93a7be931487a09caf09c8b3a5fb22f8f2e7b318ba85f0ff139acfb5e508dbe2bfb1228ca280e917cdb58ab512adfecf9b07ef91d8e702cfdb9dcd2719cb925284030201ca0008260103030000030304030487b4a1c39f04cb92e2b9f50201f1a5c001f68c0303008920001d0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block25 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨151,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block24 (.nil))
      21 520 0x499ddd9af01b39f9de50203839d16f003030089140008240152ffb2d31bd590f10202dcde168a0e000503d501050e010600030300090a0104030200060401060003030403060019e29dff08cbb4d50202ad841ec70303008941efd3fd648884ff0207878c34f628000a019d011bccf485f718d3d9e6dd0217e6fe5bd5030312000c02d501051801ea96d8e105a7d9fe9b0202c5b516b00f00061c01030302c8ffe49caf03b9c7c48ea50202fff2c002938016000a02d00102d493efe3a771b1a5a18d0201f1f413b2030300890303060006a5c6c78907e0b5e9830202b6de1e8b03030089639af4db6f96bac90207a49c348f030300893f000601d40113abeaeafd04a7aefcd114ccd0ce9905c894dfed178e9c94d10889e0a6a518af81f7ed09aac689c101e8a892ab219285d29f03898df5c722b2ebb5bb05cad9bbff24f4b6fbf306ebbf9f9b26959cdf8f0d8fbc8fa72cb999cf9b0eb0a1f2c32dd9ffb2b710f1edb8fb01edb1cacf1292d39c97038e97adeb29fa92e4f51af5d6f6c92b9af8c8911c96bcd9e52ddcc48ec91ed888a09d4f90c3c51ff8ee83b918b6d08ca309b2949df719d7b5efbf0ad2fa81930390dc89fd22bab9c9f11af89bd2db271897b65aa3030201ca0008390103030000000004b9a2a7ef05fe82dbe50202a6d516850303008904036f86bad6d905d1aabbb8f30202dbceef028ee90303008933001f0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block26 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block25 (.nil))
      12 608 0x3bbcde9a10193efa38b0204caef3ad610000802bd0114fccbcbe72cddf6c3c32df2b384db17a5c4ce970381cf9a831ae2fa91df1bf7b6d2f705aac89cb328b2aaafb111e5bbf8ed12f9f8ba852adba3b1e116b7adfdcd2e98d8f5a97efc88a118e0a6fffd20efcec8a50aa2e091e10bb79cd2f92398c7cad50ef4d296c126d5fd8e9d27eab9cfb5119dcb98f105f793fdcf1dd8bef5ab1eecfbb6c308a08cffff22aab0fa8b0bddc2c3c70cf1ff84df24d3a9fcbb19acf2e19902e084aad503f4c0ebed1bd5ebe3c910afb4c8a72890dfc0831ceaa8a4e1271182a465d101c8001202be01048696b4cd01acdce6ef02039ccd18e8100008300101dc8ebed703ffaac9dd02038ceb18aa030300890398c79bccbb0396bed9e7a90203e6dfc002b0f428000c02bb0122b89adf04dd8aa6f5020596a239cb0f000601f30103031defca9699298ca885dd1197cab6c51cb4a8a6892695e4a5bd0384a8e6e119bde4c5e924dac2b5ad2aa8f1ad8f0797b5eeb31dd0f1cdbb28edcfbcff04a0f28e930fbdcffdd725f78bdcdf02e5d09e8314eda6acdb208a849c9f0895a6cd8713b284bccb1d93c0bbff28b09eabc310bbc0dcab1bd89ecbef21a6cdc3d12cc3abb39514cecde3fd1febabd3c129cce7d2f506bbac94991cf4e7f3a12891c5e2e52ddff4dac70aceb99beb2187f4faf32ca4d2eab703c4e8b3f90ee1c6a3bd14aff59b9f2712b28863df03020089000001d100060601000000000303038c8eea8302f0a7abd102038db518ad1600082d01379199b701edadf89d020384c017b8030300895aded5ee851e9fc7a4d70203eeddcc02ab9f0303008929000f0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block27 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨131,2,true⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 224 0x303019791eab39f03f1c7d0bacd0246b30cb7130006320105a6ffe9e2f108f3ffb2b8db02428a0ca60303008915000501010308f8e78e8ddb0aefe3c8c99902379d0bd81200064d0104e7c2ffdae109f9a18e86ab02318f0baf0303008915000604010403030306e2a085e0b506f0d9d3a2a70228830ae6150006470104a6c0c78bb1069ae0c8f5ab0225e00ad011000619010303088ba2a280ff07d9a5f783cd0222b50ab103030089040307c7e690c28b07d68dfbde81021ffc0a9d0303008903030abfc9cccdff08e6d5efd1ad021e990a8a030300894500590101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block28 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨131,2,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block27 (.nil))
      46 391 0x2a3f2b7e161a692cb0206dfa21ecf030300892ba4c5bf01dca9c0b9020699de1eb22200053b019082bafd3080e8ff0205dad41dad0e000501b20184dee28b02a4e7c9fd0205b5b71d940f0005280184bd82f5049da4a8ef020582b01ccc0f00053c01f98feba703eeeacbd50204dbf51c880f000514018ec0b4ab02d2ddbadd0204b9801bdd0f0005019e01e18ae5d502eea0f5eb020492ee1b9f0f00051401e2edc3d70299c1eac10203fbb21ae40f0005260195a2d7f931e0f2d30203dbc21ad1030300892999fbc703a9c3a6b50203bdf919f70303008901c2b2f1f9028ed8f9f70203b0af19e53500051301b2bb9dd16693df9b0203a3aa19c40e00051301e7a0c0ab77e095b9020387c119b30303008902f49b909cdb03d18af8b9990202ddb018d52400081a010896b4aa92d508c0dee988f70202b48c17d71200081a01078caed0cbe902aee4f099a302028fe1178a0303008903030403040303031e000f620196b38c97d104b7b3e6e3a30201feeb16cf0a8103030089170049010100040305000500
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block29 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨127,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 444 0x3030403060004818b97af069befcfe50201a08316f10303008901e7d998ee8d4d9dddcfaf0203e08a27d22b0006180104030ec9b6faa71ef1a5868d020ba0a044d412000634010848010c98cad58b048898f1d90201979116c70303008902b7d59699a101e8d1fabe8b0203c5b5278926000616017984a5dbe328ac8cc9a1020ad09f43d6100009028f010701ef014fe0d4e305b992fca10203a785260e0005028c0146adf2a99566cecbe4e920f68692f14196dfcec55ca0a6afc97cc0ffeb9d36e8ba99a5578993d4f9248cc48e9344ad9dc9e70184eed0c18f1ef5b1b3c339fef894c75a9fd1d09b14c78bfea334e7e5b9f765e3e0a1af018684b9dd8340abf48b8b60cccdc6df7bd694a7e315dcf59a97569ea891bf76bf81cd9343c2b286ad63e38bc2811e8ac5f0893eab9fabdd59b4e68ce179d5bfc8b533fcf9f6bd549dd3b29121a183ebab41c1dda6ff018283909ea71c89f190db6fa79a939509adfb85c95ccba488832709f59142a3030201ce000620010403060300051c0108e0faa89d08afd2eadf020386c125c01000081c01030306000ba6f9dcab03e2a8c9b90202fcc025a10303008900000000010400812000290101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block30 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨127,1,false⟩],331,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block29 (.nil))
      26 877 0x5b69c90e509dbacbaf70201f5ed19b803030089019d8beda8af0199d48df8e50205e1c72c8826000802b1011b8efedaa92085c1f0ed02edac91f507e3efa8b920b4bf998d25ab82afd10892ecd0d90d89afe79d0fc4d1b2bf14bb94c9831ea89af68b239ede8ccf14ea91f1a319e0d587e723cddbb4ef01bf82bfb31fb592eeeb24abd685af0793c0a6b70c8a83bcfb24dad3adcf02cbfab8930cb980e59b11afc3fbdf13eae5c78118e1a8ddc522ceaf8acd3fd695911990a685e51e86e99ca96ed3bdb105e596d3f508a0b89f970d96fbb5db178481e2e31bfac4f9a71eb5e6c4c923aca9db8d25e7cba6af2711a4d64ca901c7000c038001040303030005250104030600040500051f010b979fdd80ad1afce3cbb88f0210c606e811000e02ee0104c9c7cad905f482d8f30201c8aa1894030300890292fcb8d88b5bd492f2d90204d98029ec2500084e0123f5f98ca10bfcd3848b020e8b8248be030312000902860107029f0108bb85b59502e981e7870201bcf617e30303008928d3d5a1bf0dc6c78b950204b6e42997030300890000040317d7b29a991486e5e89d0ce5cd84a5099580d2a91e879ee4bd1ab6d2b2c11395b9cec90fc4ed9ccd219f9589cf1dcec8d7d316adaff3db12dce3c1df49e5c7f323feb5a1f71cdd9cbdff198cd08c830da9bedcbb09d8f2aabf02b7d9c6c725eca9a0cb13d9aba6df1088def4e308e7c690eb0596f9deef16f1a1cbf113a0d599f50bffbcb5fd08aef084811da18e969519d0c1e49912afa980a10ededccea520b984bba71ce8b889ab15c79fa5b311f6d2f3b723d0fae0b92080aeaebd0ad5ba8fbf270da4ac47aa01f4000802840103030000259eabecf1ed0cb4e3f9d0cf020cfc06a303030089040306000303030306000dd8b583010484e6289e03040089040323b2a8d7cf269cb182eb04eba5cda307d5adf8bf15e7d7d0cb18d1dffbe71ea5f0d29f218ff8fdbb0f82af8d8911ecb7b8a517c0c88edd1aaad0b9f901b7de868504a1e6b1a109f5f787d90cdfffb2f50da7d883fd1091e0af9915e5f185d118cff9b0ed26e2a388f902c78fa895089b9ffecd0b85a8a9e91ffcfac5b722e782f0d301b5f7bb8b049fffe6a712b2a9beb3159cb1e9cf1af0c2c0871ddacaeba30bcd80faf10eb789a68d148b99fcc516f5a2a7e104e7d8b7af07d1e0e2cb1cc9b2fe99270c8eb245d803020089028000310101000100
      (by decide) ⟨165, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block31 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨127,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block30 (.nil))
      23 707 0xbaca8d4abed108f869ec6cf022ad009ad03030089150006060104010005038f010503a40103030306000199a5affb03dae2dda9020298bb1be715000651013ddf909ff13bd18f9ffb0206c9b230951000061c0106620124a8cfe3d3269182d3f10215faec53b7030312000c029a0115f6ffdbbabd0ed79491cfbf02219108c7030300890403060001c9f7c0b543a7eae7020297a21bc10303008947b988df65f5ebf50206c5e62fd403033c000601d201040321d2f5f6b903d6fba5bd15e9be9bc51ef2dfd6c9259beaf1dd079ff0a0e119b2b396e922bbd4d1ed2780a5afaf0984aadeb31b96edd4bb24a08f8fbf03c3fe9ed30ccd9fd9d71edfe2cfdf63e7fee30ad5e8959b13df89d09f25f1ccc6a707f5d1f5ab0e9edd90bf17a7fecbc302b5a5b5cb0bbec6f0cf108397ce91198cb989950499dff39d0da381aea113cc8cc9b51cd5ae84b907e2d4eec110ebf6a9c515b0c787871eb9e8c28b09c78fac9312d0b0e797179581c4d9209ea2ffdd24e2f3dd9f2715f4aa52c501ca000602b4010802b2010dd0c79db5b50cc794fadde7021c8c089a1100081b010303088bdded96dd02d99fa4b29f0218ba07dd0303008903030600048feac4cf08ed82d1c5020294b21a940303008973f0b1ed26d090cf0206bd972da80303008900000403068ceada9b06f8e9bee708d0e787ff09bce5eccb0dd8dfe3c70ec4dec893109cdc91ab1188daf5f72581a8ae9d25eda792e94088d08101ac87b4cd05c881abc906b4809095088bfdd9ad08f7fcbdf914dfebbea115cbeaa2ed17a3e7ec85188fe6d0d11cabe0c7cd1d97dfac991eefdcf5b11fdbdbd9fd0ccf8d86a30dbb8beaef0f9389b4870fff8898d3149b828fcf158780f49b16defebdb317cafda1ff04beaecea505aaadb2f10782aafc8907eea9e0d51be6f798fb1cd2f5fdc709c6a7a9ed2713b7c64ebe0302008900000000030300000303040306029e002c0101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block32 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨127,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block31 (.nil))
      21 269 0x601dd010cd99d9bc3e7049ddf8996cd0201a1ae11b7120006680106000490d688870791ebfdad020286e61de80303008901cde6afb595018eb7c58887020694b333d22800081a010403238ceff0bf18dbaed4950214f1ff59b91200063a0106019f01000000000596869bf101dcd7b3fb0202a19317e703030089040304a6d398c4b706f0eaad91bd02029ef291028cac0303008932000676010efdcaccfdf504ff98eeffa7022ddd09ca030300890303061800054a01038802b60082030700050c0102ed02b20082060006060104030600030500090601060004030303029dd688e4eb07809de5e6f90201defacc01faa60303008900000000030302ab02a300820403062d00260101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block33 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨127,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block32 (.nil))
      18 569 0x4c2a28fa7059197d3d902029fd0159210000601d3010600019ebdce9334e9efb10204cde238ea1100083a01208e99deb90ada88ca930210e5c662b710000c018401067e01059fd7bcbf048083bbb50203a0c71a9a1000061b01040301f7df8ffe8152caafffab02039da7ac02a7a715000b7f01a2aff9ad06bca6f38f0201ddb51fee0303008901b99ca4873ddee1ad020598a0379822000a01a00110cbeef0951fc7b7d8870212a8985fcc030312000e02d90105cbe9e59304a083e1c10202f3dd19b90303008903034992d6a5bd18b0f28cbf0202f0e9db029ee52800064e01064c01030306000bfbeca2c18f03fecee0eb850201bc9f12ad160006029e01060005caabc3cb01ee8ec1990201fa811ecb030300893df6d0a6e15ae8a9e2cb0205ee8534fd260008028b01040305e3f6a5c705c8f9e6c3059380e8bb04f884a9b703f195eea303d699af9f03a0a0b1970385a3f29316bab3d8d1169fb799cd15e9be9bc515cec1dcc114c7d3a1ad14acd6e2a913f6dde4a113dbe1a59d10e292b2e510c795f3e110919cf5d90ff6a0b6d50eefb1fbc10ed4b5bcbd0e9ebcbeb50e83bfffb121b8cfe5ef219dd3a6eb20e7daa8e320ccdde9df1fc5efaecb1faaf2efc71ef4f9f1bf1ed9fdb2bb0b89f18cf90aeef4cdf50ab8fbcfed0a9dff90e91dd38ef7a71db892b8a309e88692e127148caa5be1030201cd000838010303000000007085ee9d02f0d9ded70202c7e718b603030089040329a3a692bb05a4bbaba0e90202c5a0800293a4030300893200190101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block34 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨127,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block33 (.nil))
      19 480 0x285cb8ae504cb88f8f70207c6a86ce10303008914000a039201019ec3c5a302a18e9fb10203c0fd1cfa1000082f0101eaacda8f03bef6c6850202e6ea19c70303008901e5a3bfa18d4cb6bfe0af0203c8f99002c6a527000c03910102b3f6c09f66d295b50203ccb318f803030089130008250102adf08aab64d083b902039ed2188a030300891300081e01030100060a0105100106040106000303040005040103060004b193a085068aaedad702049dd339da13000601f301040319bc84c3c302ae99b3af229cfbab870b8f909af30cd9ccee8f1cd0fde9fb15bac3d5d325b1f4d1bf19eaff89b502dd93f9a122cbf5f0f90bbe8ae0e50d88c7b4811cfff8afed15e9be9bc525e0ef97b11ac8f4959903bb89858523a9eafcdd0c9bffecc90de6bcbfe51dddedbbd116c7b3a7a926bee4a3951af7eedb8b03ea83caf723d8e5c2cf0ccafab2bb0e95b785d71e8ce881c316f6aded9b26eddee9871ba6e9a0fd0498fe90e92487e088c10cf9f4f8ad01b2ffb0a311aab0ac8f05e3bae485270fead963fa03020089000001d1000606010000000003030294dba5e102f3dcfcf30203cc841acd1600062e0101c6d9eec703b385cced0202aedb15ca0303008906b29f9ff98704a89ea5d0ad0203c8b8c202abee030300892c001d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block35 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block34 (.nil))
      16 236 0x3c387e4c704b292c9b50207b0ea1fe6030300891400050a010a140105060106040106000303040306000403060003bdf0ac8904e3f6a4830201fea971801c000e6a0102c6bec3ef04a2e5a0e50203aece1e8a1000083001029ff0a2d70298aeca9d0202f2b71bcb0303008902b9d6948cd1049ec2bbc49b0203b4ffa602d3812800083a01053601a6fec3db01e2aa96c90204ffa86ee90f00061e01030300000000030303ea91e8b5038780c9bf0203bbed1dc01800082f0105c2d78f01ba9fb1850202e7851ac40303008904abd585b1b301b99cacbb910203b8b1d302ccbc030300892b001b0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block36 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 981 0x40306000c95ceaefd0ea4f2f4bf0202fdf426de030300894eaacdf5bb7ba3edd4973cd5fbb2df69cf9b91bb19acd6ada746a5f68c8307d883eacb34d1a3c9a70197ae8ca88d2be6faa7f90185d9b9e5b11a92a7e59d62b094dff9018fa9b4bed550dbc29d9d7dd4e1fbf90190f4d7aec125adc5aead7fa084ebe513d8f2ebd15bf6dfe6ad0188efffc5894aa28da3d1779bad82ad41b7e482a36eb183e0ff2fe391bfc75cdcb19ea30cb9ecba8f39b38c98eb0193a5cbd6a327deb9d68f018abba2b4f51ef490b4e178e6cff2990d9fbdf2856ffca6d0eb04b594d0d76791fdafbd2708f9de438c01e8000701fb010804010505c8010eb6a4efb50fc3fec0a70202d2e525eb030300890191e398b4e33f89bdc29f39bfb6dea70186cf8aecf328e1a2b2bf75f0f6c18b70a6efdd931dcd94eacf4494fef1f50191a4d380c1018bdacc9cc93980f1aa857afcb7f0e128a2dcfe9d22d8d69aa56fe8aaa8f148e1faeda90195f1cefbf50190a7c897fd3dcdeda5b97fc9b3ec952cefd8f9d127a5d295d974b5a6a4a5019afd90abcb48a3b5b98742d9aed58f018fe982e3db31fb9aa9a77f8aeeb7f379c0e7d3fb26e78ce1b74daef6e8dd019abecaf7a90194f4c493b1429ae9a0ed68e2d3a8931688f8b5cf3cd0e2bcf52707f8b041c501e7000801e7017a9b859328deacb10202c3f6259a030300893edccd8d15e3caadf140ada5efb955d293d09d1ae2abb9a93087999a8d5ad0f4dbd56ff5e2bcb97ac899aceb018fed878dcf158ed5d4af2ab3c3b5930194ebe8998704e8c8ff832fb2a4c0cb44d792a1af248af8f6d739afe6d7bb63f9c29983799eaff9e73eaec7e2f353d3b5c3d77e9d91859f0193c1fee683019e94b5d6b50e9196bcb138daf1fdf94dffdfdedd138ff7c7e928b4e5a8cd52fec0ea9568a3aecaf972f5e5bbab01889ad39c8f0dbca1e2ef22e18fc3d32db3c6b48542d8b494e94daaeb859b2707cbe440b801df000801ee0102a0acd18d608ef0af0202bacf2580030300894480e990cb229cb8e8b70185e684bbbf6481d493ab629e8eedf740b9dec5e301a483aa98eb01829ef9f0d771ace1dccd4fc8b1b4b90bffd0e4910191adccdfad018fca87b9f96de5d791e52a9cf6c1bd08b8c699a924f2a6d1a1038df6a98d66d7c1fc9544f391d481438fccaecd21ab9c86b90184f4e7d9c16390b7b1ad529e9f9da330b9eef58f019483bac897729f8aa08370bbc4facf4ed794d2bb0b8eb482930190bcaffdaf7fca97e9a55de5e7c1911a9d86f0e9019fcb82ec85018ed8ead7fb6cf4baafe75c82a29bdd2707afef408b03020089000000000301ef0007040104030600040007010103010400810500370101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block37 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,false⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block36 (.nil))
      24 1291 0xcedfeb4b90cf685d0b30201b08c18ac100005028d0181a0bbf1fb01abeb8786a9020490a52a96030313000603dd0112b9bccdf501cc8684b901b7d783e91290deccd57aca81f911d3d1cae511bfa2ca9551ec80d919e1ceeea308f498a4e708dfe9a49719b8f0ed8308a2dca2a718fbe3eb9318e7b4eac307f9fea18706ebb59cd717c4bce5c317b08de4f306c2d79bb716f380e3830685ca99c705f19b98f716caa2e1e30e93c7bd851eeccf85f11ed8a085a10deae9bbe51e9b9383b10daddcb9f50d99adb9a51df2b5829115bbd9ddb304cea393f704b9f493a71592fbdc930cdca0b7b51db5a880a114feccdbc3270cb0ef498601c70006028e0108028c010506a10105028c010184ca88bb04ecbad1a90201a4a617ec0303008901e3e6cdf2f14bf7c4d0fb0203ecf329a625000704970188facc973b9db4f1f33de0a286cb01828ed4f5c745a8e9c4d303bda3eaaf068090ff874aaec3ee836cc5dda5c12ada97cb9d2d9d84dff571cbb7cef134e5cc9dfd7993ff8cf97bd6eca1d139eba6c7ad4bbfa2d89509d3dcfdf10c96ca92c950c4fd81c513df91d0d1588dc4bfcd5ad0b1d4a518e4ebfa813afc85b1bf7faab8a0bb0181eda5b5934081dfdaef039bf4a9fb47caa798f74a8d94adcf08a1ced3ab2ab8e88ae96ee79af9e571aa888ebd2fbec2b49951d5dbebd70fea9691b33281afc8f1270bc6db47c401ca000c029001040306030008028a019282949508b396eef7020197d517af0f0005028a01b9a8ebbb8f68b8a3e9850203c78028bd100006028b0128f8e5a0d93ce088adf564aecec8ad7895f1d5c94fc1cad4dd63a8ede1f9018af7b3fcb1138680c6d562e5fdaedf76cda0bbfb12c39093bb26aab3a0d70189aee2e2e311bdafad87398bf5c7bf4cf398d4db4ae7d787f35ecefa958f01869dc0afc70eac8cf9eb71b0bcbbf7018597dfc993218dcfa0d334f4f2adef0184d4ef95f90ce3bbe09d34b281fad54899a587f11fc4fe878533aca194a15afae7aed96ee28abbf532e9b0e18746d0d3eea36e9f9a88db018286bd95f7468de3bb8959f586c8a51dfcacedb7270ad581468e01cf000c028701030306000bb7a9cd830da795ed81020193e3179c0303008902bf93ecab890385c29689830203bbab2829000501f30100007dedad939f6fd6acfffb53a8acd9b34591acc68f018be1a1d19b7dcaa1bdf7619ca197af5385a1848b4bf9e0fab93de2e0e79521b4e0c0cd139de0ada959edd5b8b54bd6d5a5912fa8d4fec92191d4eba575d5beb4ad67bebea1894b90bdfac13cf9bde79d0183c9b2f2a975b2b2df855984b2b8bd4aedb2a59943e1f29bc735caf288a3199cf1e1db0b85f1ceb751d5e6d9c343bee6c69f2790e69fd718f9e68cb311eea682e103d7a5efbd74ec9bb4b566d59ba1915fc9db97bf51b2db849b4aa79afac9270ab28145d401cd000601f201030300000303060004030600049f90b4e10bb3a6f0cb020390f1279b0303008929e5f189e72be0a0e5832fd5809bbb31cfaff6d73bb39ebee33dadce99ff41a2add0b7439cddabd3018ecfeee0910190ca9ebbad0194befdf1e501cdbabfa10bb1a987ad0dabd8e2c911a0b89981139ae7f49d2ecc83f1a530c6b3ccc134bb9382f936b5c2de954099b1a6a14293e181bd4688c0b7f54882f093910193b681c7cf44be958b04b99dcbc306b3cda6df1097bbeeeb1291ebca871686cb80bf1880fadbdb63b48c909965aebbebb569a39ba1ed6b9dcafd8921e4e9a3e723df98ff836f92aab3c12709b2d443f50302008901f0002d0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block38 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block37 (.nil))
      22 689 0x6028901068a9fe8e309c7acf2a10201cfe51a8a0303008901f69bd690a952899cdae30204efb02d9625000a028a0108d1e8f68f1b87dafcf31ead80f8930f9cb4eccf06d6b4d7cb198ca6deaf1cb1ccd9cf0da180ce8b05d8dac8a9188ecccf8d1bb3f2caad0ca3a6bee903dda6a9e5169398b0c919b8beabe90aa7f2a0a521acfbff85129caff3c115c1d5eee106b189e39d1fb1c7e0c110a0fbd4fd13c6a1d09d04b5d5c4d91eb3edd19f0fa3a1c5db12c8c7c0fb03b7fbb5b71cb8b9b2db0da7eda79710cd93a2b701bcc796f31bbadfa3b90caa9397f50fcfb993953eed87d11abd8594970bacb988d303e49382f12710b4e24e9e030201ca001003bd010bb4d19ef703e6f0b4fd0201d4ae19d503030089028594c3cca502bef6f0f5b70204fd8b2cb926000a02bb0120e698a19314fdc0f4df1ef2d0ae9f1389f981eb1b8bc0c8b70fa2e99c831997f8d5c30dafa1a98f07baf5d2f51d98dcb8e905c7ade0811ba594c5f501e09dfa9917be84e08d21b39499cd15cabced9917f1acdb890c88d5aed515fde4e8950a958dbbe11296d582ad06adfdd5f910a38d8fb904bab5e385208cc89f9314a3f0f2df1e9980ac9f12b0a8ffeb1ab1f0c6b70ec9999a8318bea8d3c30cd5d1a78f06e1a5d0f51cbf8cb6e904edddde811acbc4c3f514d798eddb08eec1c1a702fa95eb8d270fbd924cff030201cb000a68010b8b98bfeacf03d98895a3c5020f8f06e30303008904030618000701990107d5eeea8106d0c5fcfb0201c8db19890303008957b6f9f6a3029080a0bae10204da912bb72500084f0106a1e99ca118baa1eafb020e8eb54b9d030312000c4a010403060005f785d1f50695fecd970201baba18da0303008976bcc2a2df02a1d6858af50204afae2ae5030300890000030316b6b69997010d8e8b4a8e03040089000000000303000003030303064d00280101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block39 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block38 (.nil))
      23 689 0x6038e0105c5f5a0d701ecd1e09d0201b8981dd9100005038e01d3ccb4edc546c491cf970204a8c833b810000a02bb010ed28fabab19918fb4870cc8d1b3971787d1bbf308b5d5c2ef12f4d5cbcb06ac97cadb10eb97d3b7168ad7d7e520c9d7e0c1148199dfd11ec099e8ad0fee9defa91aad9df8850de4dff79518a3dffff103b5aa9eb10df4aaa78d01abeca69d0beaecaef91edfaec89d07d7f0bed11cd5f0d08905ceb2c6bd0aedf2caeb15acf2d3c708e4b4d2d713a3b4dbb304d1b8e2af0f90b8eb8b02c7faea9b0d86faf2f712a6baf7a51ce5bb8081109cfcff911adbfd87ed1ffbbd8c9b08f3ff82cf0e93bf86fd270f9eb6598c01c9000e038e01000005b4d586d9e701e6f1d7c8cd0220dd08ee0303008917000602f90107c4e891ffe70aa2b8f19ce5021cbf08ac03030089030306000597c8a19501dd988b870201c8c71c9e030300896e97d8d9ff24dd9dc8d50204d9d730f53d000a5401069dbdca950289e9ee870210acf054dc030312000b028c010702920106f582aae702a780e3cd0201cedb1bbb03030089018288a691f501f5f8b587a70204ec912fc8030300892a000601d40107e0c6e6f30af9a1eed711aad7fe9f14c3b3868302f8bc9acf069197a2b30cc2cdb1fb0fdba8b9df44b6f4bd03dd91fca10a8ec88be90da7a393cd1da2eabac120bbc5c2a505a6bdbfc508bf98c7a913d2d5a1f916ebb0a9dd1d9ce6b9a520b5c1c1890eeacad5d51283a5ddb918b4dbed811bcdb6f4e50cb6c5afc30fcfa0b7a71680d6c6ef1999b1ced307cebae39f0ae795eb831198cbfacb14b1a782af059ab5bd8d08b390c4f10ee4c6d4b911fda1dc9d02e6b096fb05ff8b9edf18aed7ebe52710cc9d52b10302008901cc000634010303000300070c010303040306000403030306000bb8e2d0f9970de6f09089e50213a407ad0303008904030624002a0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block40 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 195 0x303069a038406000801920105b602fd00820403060900074301030100060601030303060004cfc0efcd01c595cfef0202b18719f00303008903035ad7d686e902f6b4d9c0b3020283e3b2028e972e000e710147ffb19306caa5e19102029eae19cd03030089040301cd9393868703a3ffaeb0cd0201f3edba028ba629000a3a01039502dd0400080e01030302ee02d100820303060b0005200102f3dc88f0950785b58391e70201cbe58b01fe950303008900000000030304030621002c0101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block41 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block40 (.cons rankEightThird13component_62Block39 (.nil)))
      24 714 0x3e28f83db03cdf7dcd90203cdc23997030300893195b8848d0da798f0810bde8b85b12e839caeed0782e1c5c129a7f2eefd27dee584ad03f0c5f0a1388ce6e3e3149ec7cfd712d5b9e58734facb8ec30dfa90a597309fa1ced32ed693e4830ae7f4cff745fbc4a38f228da58f8320c497a4b342e9a8cdef1be8ede4c33e8dff8dff3cc4f1a3af18d6d28fa306dfc2c59d2984d3eed927bbc6848903cda6effd22e09cc4994585adedd543bca083851fce80eef90dd6f1a4f32ffc82ceaf2eb2f4e3df0ac4d5cfd33ee0f6c3951af2d7af8908fbc7e583270ae8c763860302008901e10006060106380106a6dcdc9504d8a1adff0203bd821cbb1000061c01040301978efee4e904ebf19b96c30202fafb8102a9931600094f010701c1016ba7fcbead04eed7ffb1e70201bc8112e8110008019c0105d8e7e0b701f2f7f5bd02048db737df1000066b011ba6e8b48d098cf891af020ca8a760c6030312000e02e80104f1b5c6d101d0bcc29b020388c41bdf1000064e0104e6a5e8bdad03f8b0b1dabf0202cea2ab02a1d4030316000802ae010dbbc0a5929f0eccf499f0a50235a40aab030300891500052501a685ae9ddf01b7acba89f50231d50a8d0303008914000606010403060003050005060104030303060005c98cd0bb07c5f1e98902049a9933ff03030089000003031a9cc5e78d1ed2b9dfd105f7e3beb10aadd7b6f520bb9b91c903aad0f7e50c96b8e8ed10ccace1b112e7a6ddd3179d9ad697208982c79f02f8b8adbb1985fc888f1dbbf080d304e199dfb309978dd7f703fce8cadf08b2dcc3a3119ec4b4ab15d4b8acef0a9bbdf59b0ed1b1eddf17bd99dee71bf38dd7ab1e8e87d3cd7dbdb9e909e9a5aaf10e9f99a3b502e69eebe1079c92e4a51087fad5ad14bdeecdf116d8e8ca931b8edcc2d702b486a1b706e9fa99fb0984f4969d0dbae88ee10fd5e28b83270eff805a870302008901ea0006080103030200270101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block42 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block41 (.nil))
      14 664 0x303040306000403060001c8809df104c18f9ba504b98e9dfd01b7fea3a104a18ba685019ffbaba90197faae81049189abb502d0c1ae8705c9d0abbb05c1cfae9302c0bfb3b705a9ccb69b02a8bcbbbf02a0bbbe970599cabbcb04e1c3ceb301e0b3d3d701d8b2d6af04d1c1d3e301c0afdeb704b9bedbeb04b1bddec301b0ade3e705ea84dec902e8f4e3ed02e0f3e6c505da82e3f902c8f0eecd05c1ffec8105b9feeed902b8eef3fd78a6f6cf03f1b5f48303e9b4f6db68a4fbff05a1fbf6e102a0ebfc8560a3fed72703bd976bf201d0000e02ab0102bc94a7d10380effdc30203d3e51f8010000a03830155e8a085dd028ce59599cf020397d49502c3d613000c02ac0107a1b4b1ad09d6d4d8a70202cf9016e903030089030306000303060002fbd2cde779b88ba30386ebc2db0184d18097039d9dacc3019b82e9ff03a8b6a1b701a69bdef303ae82dbf101abe899ad03b99bd0e501b7818ea103cfcdbacd01cdb2f88903dae6afc101d8cbecfd0492e2f8850290c8b5c1049dfbecf9029be1aab504b4add6e102b293949d04bfc6cbd502bdac899104c593868f02c2f8c3cb04d0abfb8302ce91b8bf04e6dde4eb02e4c3a2a704f1f6d9df02efdc979b04f7c3949902f5a8d1d50582dc898d0380c1c6c90588a8c3c703868e8183058df4fe8127058ffc6aa0030201e6000c580101fbaff4a702f3f6a3ad0203dbb01ec4030300891400067a0105d7a683fa9b01f2b7abfe89020394e8d002bee114000d5801cafdef9701c3d4cfdd0207e9b467980f00061e0103030200061a01048da8faab01af8dd3b90203e2fd1dd31000081e0103030688cff4f9ef0489ac9de7850203a694c602b5c8030300891a000825010403030306000dcfd58b910e95d8b8a30201dbaa13e7030300890403061d00180101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block43 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,true⟩,⟨157,1,true⟩],601,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 163 0x3030303000c2301ef0401000006e30700065101e20100085e01083801050a0105018601053101c10401000400071a0104030303070500064a01063201052c01040307000107008106930a00060d019204020000068307000508010682040204000618010403070003030303070900062601eb0401000003030080030307001f04430f091a3c27104c0a1800050801080100050b01030305d704010600410101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block44 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,true⟩,⟨157,1,true⟩],493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block43 (.nil))
      30 169 0x17432147084830090d1a072304030e0f00050801040308030007600109ff0200052d0109fe0405810500062d01ff04040000030600157c0108f90200063f01f80404c1020100030304bc0404000015350d343d041301030172061818180c06040201142400090101050d01ab0401000008950700050801089404020000030700091a01040100092201030100050601040302000e080100800303070003030403070b00380101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block45 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,true⟩,⟨157,1,true⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block44 (.nil))
      28 179 0x301000d240112fd0409c1050005240109be02000524010706010303070004030007000522010fad0407d7050005220107d602000622010403070300061c010501800103030d870406c70700063501c304030300073501063d0105390104030803000b58010cbd0200052f010cbc0406a90500052f01069e0200082f01030307030009270103030803000523010ad502000003030ad40405ab020100030305aa04040000030300800403071e00320101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block46 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block45 (.nil))
      24 148 0x5019b018233bdf0e503d8b4c8a70203a5a422af03030089140006390107007be904000565017be8043df70500051e013df404040005000f260134b1041a9f05000526011a9802000626010080040307000303030900071e01000003031d8d040ecb09000521010ec6040300000303040307000403000016eb020000030316ea040bbf02010003030bb5040425002b0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block47 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,true⟩,⟨151,1,true⟩],655,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 139 0x303040307000600050d01d30401000007bb0700061b01ba040203000a520103010005300107990200050801079802000c150106fb0200063701fa0402000400064f01084101060a01d704010300071f01cf01000c1f0106c1020300050a01c0040200000000030306b90401000e00050e0104030700040303030700030300800303071100460101000100
      (by decide) ⟨327, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block48 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,true⟩,⟨151,1,true⟩],565,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block47 (.nil))
      30 133 0x922010d0183010e7b0104010009750134023f050f25343b181811080c0d0007320108e90200061301e804020000040600051b0108d50200062701d40402000400053301040100052b01080100050101050d01c104010000089f0700050801089e0402000003030403070004030e0006080100800303070003030303070b00380101000100
      (by decide) ⟨282, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block49 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,true⟩,⟨151,1,true⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block48 (.nil))
      21 168 0x801b401030100073d010edd02000541010edc0407b3050005410107ae02000e018701087f0103030703000508010303080004030807000973010cc70200052b010cc60406a90500052b0106a3040400000a18046d2e393b060b1c39010c13000746010bb30200061b01b20405dd0400061b01d904040000010700810b8902000003030b880405c5020100030305c404040000030303030700030300800403072d00260101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block50 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,true⟩,⟨151,1,true⟩],419,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block49 (.nil))
      31 202 0x3010009270130e10200054d0130e00418b1050005240118b00200054d010706010c49011ead040f9d05000529010f96020006490104030703000c43010016c3020000030316c2040ba70d000520010ba104040400072001052801063e0114e9040ad105000566010ab4040300050005080103030700030300800403070004030800671a1f3830540c1b15151b010f080c060403122300072801080003130a456007290f21181813110604031013001323010303109d04088f0201000303088e040310002d0101000100
      (by decide) ⟨209, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block51 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨109,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block46 (.cons rankEightThird13component_62Block42 (.cons rankEightThird13component_62Block50 (.nil))))
      18 265 0x60291010601e7010501fd010502910101e184bad74b81be9d02038c8c23860f000601c40103cbaf02040005018601cbae043014021502131d50070702100a14020110050100030301e5d70404000003030403070004030000568f0200000303568e042b8f02010003032b8704043f001801b10103989ade9504b5d38bc7020affa501cbac11000615010180a4c8bb2ae1c2e90203a3e721de0f00061c010303038d9987e7df02cfb8cab2d50202f6e39602e09a030300891a00085301059fb0b29d06fbf3cd87020498b71af603030089140008260107fec2f3d905bba0e99f0203e38e19ff03030089041500050e010600030300090a0104030303060003030609001e0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block52 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],111,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block35 (.cons rankEightThird13component_62Block26 (.cons rankEightThird13component_62Block21 (.cons rankEightThird13component_62Block20 (.cons rankEightThird13component_62Block28 (.nil))))))
      26 362 0xb22010a140105060106040105000303040005040103050004dd8bbadf06b2dda6b50201f8e720cd13000502a4010356bee0cadd4d84c9d59f0205eab538bd11000a02a60104032b8591e9f321e69af6e70fa8ad90cf0689b69dc308879cb4ef2f80de98cb1cc2f0b2b313a3f9bfa726e0dab1951dc1e3be890b83f5d7f101e4fee4e503e2e4fc912adca6dfed189eb8f9d50effc286c91e97ebbfd914f8f4cccd02bb86e6b529b4c8ca912bb2aee1bd2293b7eeb10fd5ca889906b6d3958d19f3b486fb10d4bd93ef2eaf8884bf25909191b3278df7a8df1def80b5d30bb192cfbb02929bdcaf15cefcce9d0cb085db912a8ad0cbe120ebd9d8d5049081f3db2b89c3d7b70eadebf2bd2713fd9361e903020089000001d10006060100000000030302c880809b04c5efbba9020388a217b51600082f01098bde9501e6d3f0df020386f716fe030300890481889092cf01ab82dadbc50203f1e9f902a5bc030300892b00270101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block53 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨101,2,true⟩],469,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 224 0x40309f5f7b8efbd06faff8d849f0226c60c9413000601980103d8d2fcb69908dbf4ffa1930224dd0c81030300891500064a0102c8a190d1d108d9e4c9a1bb0220ca0bde0303008905faadb5f0bf0685c6d2affd021f930bc4260005150183ade589c901818fa1d8c3021ea00bbc0303008903030403041900080101030403030301e78bc8a4950593dbcfd5870218e30af2030300890cb8d69b9a970492f28988dd0218af0aeb2b00062c01059ca08dcdb101dee084c4bb0217cc0ae41100051501fa82a5f8ed06b183a5ecef0216e50ad703030089040316005b0101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block54 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨101,2,true⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block53 (.nil))
      47 216 0x4939b8982c101b1898380eb0252d20ee003030089150006040105018d018cc390f4a559c185d1b70243ab0e810f0006450106b39dd7e1a1029189f2cb8b023fc00de41100085e0106e584cd89bf02a1d6ef83950239f30dbc11000645013c86c1ecab148295f9b90235e50da20f0006170107fabfd9b38705e7f6f686f50232e60d8a1100063201030303f1e98ab6ad01a5f8ae928f022fb30ce7030300890403030302b1ffcd829b049cf784b081022be00cc62c0006170102e1ddf1cf8507efa381b6d7022ad10cbc03030089030317005b0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block55 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨101,2,true⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block54 (.nil))
      46 368 0x2e1a5c1c302eb8dc3d90206d5cb22df030300895384ef991bd6fab302069ffa22c62200052201f7e7b7c50105ee9c21d1030400893ae7a785018ea2f9a30205d7af21ba1d00054e01e7ac8dc502c2bab2af0205c1b8218e030300893ecabe87018fc480f9020592d120f92200051401efddfdf701f59febc90204cbdf1fff030300890289b7a59358bd8cb10204a2a91f902200053a0189c5cbbf02a3989cad020494811eec030300894083a495019081cdd3020486a71edb030300892f90f2b9018ab0e7df0203f0cf1eb90303008901d49fcfff01c1b5dca10203e0911e884900053501ccc2dfc68903ac8cc6c3db0203c9971df81100063601040304030005310102dff9dea5df02ffdf839cfd0276b7108f110006320104f0a8dc9bb105f0bac1e7db026f960ff90303008915000501010301acee8fbbdb02e6c5fbb381025cf40f9503030089040318002c440101f3f6b4f0dd01c5a2cfd18b0203acdc1dab0bf40303008918002d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block56 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],101,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block52 (.cons rankEightThird13component_62Block51 (.cons rankEightThird13component_62Block55 (.nil))))
      23 287 0x2e9e0d38378caf181020cfea4299f0303008945e4abcf028ccd91dd020c84f928ce0303008970b2adc901a091a68f020baca127db0303008903030303060001cf89e5d501bfd98e930209cd97268a0303008902dec893ff02ea9989ed02098ec625e9030300896de5f08924ccd0830208b8d5258c030300894a92d78f028e87a09d0207f7fa24b4030300890cefbf977efb81a90207bd9d23fc0303008901d6c1c7b147c0c2bb0206fd8723ab0303008901b1000b01011b018d01080a010401000b0a010604010500030331d827e400820a00054b01053f017ffa93a58301c98ff5cf810201caa78b038f82030300891700082d010396c5d0b104a3a798830208ccee22a9030300891400080a0103030403060004030609001a0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block57 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨89,2,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 444 0x30100075f01030306c8bd86809d05dd9ca087df021ff30cae1300055f01a0a9d2d6af03b5b8c69ce5021fb10ca61000062b0178b68ee6d903f692c297c3021eb20c9e0303008909a3e4d8f6d50ab9e9819887021dad0c8f25000834010303040304030b98afe5a2c70bb887cbf5bd021ad70bec030300890aa693a3daeb07add095c0f1021a870bde030300890403030304d79de396e101c7dfa187cb0218c10bca45000615013de48ee9ff14cc84f8d50217a40bb803030089030303030ea595d6f99d088a89b7ecc50edfa4cef69908c498afe9c10fd3c2bef09109b8b69fe3b9108dd1b6ed8d09f2c597e0b510aad8f2ebcb0a8fccd3def310e4e7eae8c70ac9dbcbdbef11d985dae2bf0bbdf9bbd5e7129394d2dfbb0bf888b3d2e301aaabd5ada30e9ad38bc3cf01e4bacdaa9f0ed4e283c0cb02d8d8bda4970fc8fff3bac30392e7b5a19310838eebb7bf03afeef19fd110a096a7b5fd03e9fde99ccd10daa59fb2f904de9bd996c511cec38facf10598aad193c11288d287a9ed05b5b28d91ff12a5d9c3a8ab05efc1858efb12dfe8bba5a7068cc8c18db912fceff7a3e506a9cffd8bf72707a706bf069d03020089028c005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block58 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨89,2,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block57 (.nil))
      47 239 0x599fce0a9bb048fc1a69a810245a30f8711000617010182de80aca702e684faddf50241b60eeb110008770102d3e3d2db9571a19bc987023d850ec41000064801030303a58f90c1bb06b6f98b9b990238ac0e9f13000617010687f9b4e58d0282d391ccaf0236f40e93110008740102d9b386bee573918294f70231d30de60303008904030887f7d7dda102d7fd9d9f8b022fa60dd1030300892b00050101030984a9cfa6890687f4b3bfd30229fa0da80303008902b6d7b8b1d7078fa9a2bfad02288f0d8b270005150189a8f4cff107b3e7d5e1db0226fb0d820303008903030403040303031c005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block59 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨89,2,true⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block58 (.nil))
      48 161 0x403040304000616011a9712a50082040303031cf4128c008210000501010301cfdd82bdfb02af9ce2dec10277d3119b1200064d0104d2b1fa959905b4f5f4e3d3026ab710de030300891500060401040303030398a58bd8ed039aa8dcea8f0256dc0ff203030089030305d68fd3f8a9048d9a948cf30251e40fd22c00061901030306f7a3c2c1c702a7e19695ed024ac90fa403030089040319005d0101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block60 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨83,2,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 448 0x30100075f01030308efba8f8bc50684ebe9b4970224d70da00303008905ebe788f5ef0587c2a3b6fd02248b0d982800062b01028fca9fcd915ac3b599db0222f90d9010000562018e80d0c7bd0184d5c5c2bf0221df0d80100008340103030403040304bb88f39cb701beadd189bd021ed70cd90303008906ca9ed094cb09838a8d99a9021dfa0ccb030300890403030307c98ddfa9d90683f0a2cac3021c970cb6450006170107b0d4eeb49709d3f5e89c8d021ae30ca103030089030303030ff1cdf38ef909bcfeb287c50da2c6dbb2b906edf79aab850884b8abf9b901cfe8eaf28505b5b1949cf90fcfc8fecfa10cb5a19e8bc70680d1dd849309e69a86af8703b1cac5a7d304c88bd6f6870ee2a3c1a8af01f984bf99c70c939ca9cbef05bcc7f484e30fd6dfdeb78b02edc0dca8a30d87d8c6dacb0e9e99d8a8ff07e9ca97a1cb0bcf92c0ccbf059ac2ffc58b02809b9f81b10c9ab389b3d90ffffbb2decd09cbabf1d7990ae1ed83a5cd04ad9dc29e990892e5ebc98d01de96aac1d90f92d5f5b7db08de86b4b0a70cc3cedddb9b068eff9cd3e702f4d7bc908d0d8eefa6c2b509f4c7c5fedb2708b306fb06c30302008903030290005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block61 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨83,2,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block60 (.nil))
      47 239 0x2ed885dda30299bfa7da89024fd310921000061701059aa69ad6a703efe8a6ebe5024b9d0ff511000879010491dea5dfbd01b0ca8ccabf0246980fcb1100064901030302b0c4dca3bb038ec9fac1d10240e50fa31300071701c3e7bea0b503ee9d81f5a7023f900f96100008750105badc89d3ad04a5b78baeaf02398b0ee603030089040304d4b8a4b1b906cfb6e288b30236b10ecf030300892c000501010307d7f6b3e7f107efdcc7eadb02309f0ea31200052a01caabb8899f03f8aa8cefed022e900e8503030089019db7f5f7c905fbae93eae3022ce60dfb03030089030304030403030331005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block62 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨83,2,true⟩],211,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block61 (.nil))
      48 219 0x186e3d8a37ff9bbc50206e6a826f80f00051301bcfaa6d33efe8cf10206a8fc25f00e000544018ff7a0b70182fffea1020693e325c5030300895496b6af0105ffbf25b00304008953e6a49f0105dfb025870304008901a5f19bbb01ddabc5b10205c6fc24cb03030089018cdeb9b12ef4e8bb0205a4fd24b7030300890303035900053b01051a01070401040100080101031ba710e200820403030305e3a091908703f8c8b3aca50255df10b103030089040322002a01011a320101a1ed9cd18501d2f59d92df0204faea23d90dc9030300891800190101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block63 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block56 (.cons rankEightThird13component_62Block59 (.nil)))
      41 410 0x30342c32b9a00824aeed2d778ab84d9020bdeaa2af61600051301e2f685d94bd281f3020aefdd2a8c0e00051401f8b4e6e301b297e0dd020a9cb229a80f00061401aa809701aabee9990209d0e128e80e00051301e1e4a2b94ba1b6930208fe8f288d0e00052601ddb4e3df0288c8c8ed0208cba427b6030300896fbbb3c92593e6c30208869c279a210005018501a4878fb736d7dabd0207c69526950e0006019901bdd8d5029bf69abf0207a8de25fc0e000526018ef3bdc902998891bb02078cbf25ca030300897af9d68f28fdf2850206d09b25b22100055f0186b5eae357bccea10205f4f624a803030089398df5cb01d1e6a4910205bfc923a9030300890adcc0f762faa9b90205ad922381330005140192ea89f50190a9c1e302059bbf22ed0f00052701ccbdff954494d5870204ffc922c7030300890297c8c9d701bcc981d90204eaab228f0303008901a6e9dfa501f6afc7af0204cce321fd030300890303000001ebee8695b901a8e4c08def0204a88f21a50cfa0303008956003b01010b1c01080a0104030303050003030509000a0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block64 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,true⟩,⟨163,1,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 150 0x303030300083601f30100063601f20100100192011b0b1b10386a4c01870516323f08020e1000050801040308030005790102df0200060d01de0402000002bf0700064f01be04020000040600152001052f019d04010000030307000731010525010403070004050005210103030800030308000000028d0c00050801028c0402000003030080030307000303071100240101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block65 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,true⟩,⟨163,2,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 140 0x912010806010d48010107008102f70210370c79101a1c01180c0b020c0502f517000a6e0102e3021a093a76461a320216010a0502e10203000002c3170010120102a102010400083b010303040307003d14630732043608214369700c000000030308000000028f02463b250b181205312f19182c04010e05028d0203000003030303073a00360101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block66 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,2,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 97 0x3030200091201080601115d01050801890100092a010e1201f30100061201080100050101051901cf040103000e190102ab0200061d01aa01000a1d010303040307000106008102990c0005080102980402000003030303070b00380101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block67 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 257 0x2b193f784b502b6c0b2c3a70211acb736e412000c01c401029fc2f4d2fd01cfeca186df020fcfdd34f0030300891600051e010f0a010a0192010403060004050006018801c2f79a8b40fd88d9021beed84a8b030300891200082101028902029b34016071081824170604030c0502000001f7020100000303030307000107008125000e018601019090c4eda501a3c4b0f4b7021199a8f2059213000960016ccbf19eed2499a5dfcf020aeb962eb8030300891400060401060003030195c6c99d31eceddf02199dd148fb1300062b0142c6a7f53ca4a1a7020a828f2dfc030300894cd6a5fef30190cfc0bfd1020fc9a5bc0588c30303008929001d0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block68 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,true⟩,⟨151,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 127 0xc01990a262f185f0101010a00000e00083601f90100063601f804020000040600153601061910083d2f270e01d8010a0c0007620102cb0200062301ca010006230114250102b5020005080102b40402000500050c01030307000400061c01008002000a0a0104030700040500050601030307000303070700280101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block69 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,true⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block68 (.nil))
      23 194 0x38e7f0953984e4870217b0d93ccb0303008904130009480106ad0200060f01ac04020000000006950200000303069404038d1300056101038a040404000d6101055501051e010f0a01030307000400063d0104030700040307001f6c454b5305580401870a0a000016000e4701c30401e30400064701e104030000030300800900050401030700031b3506130609019e550505020c00000031013b08660d21181a1612070c21000b1b01030303a50401d3020100030301d204031000250101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block70 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,true⟩,⟨127,2,false⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 113 0x91d0107730104c5020300051601c4040200000306000b1601055e018304010300083e0104030403000638010a0601062601950100061301940100051301052b01038902000003030388040200000d00050801051201030307000107008102db0201000003030403071300420101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block71 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block67 (.cons rankEightThird13component_62Block66 (.cons rankEightThird13component_62Block65 (.cons rankEightThird13component_62Block64 (.cons rankEightThird13component_62Block69 (.nil))))))
      26 112 0x19e8eaebd34da8fbf0223ccdd45eb030300891300050a010e1401082d010559010600040300051f0155b8a3ad01ada1ad8f022cd89c53e1030300890000000004031900060401060100050c010a160100800200051e010f0a0106040107000303040307000403070b002e0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block72 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,2,false⟩,⟨109,1,true⟩],315,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 130 0x30304030007430104d5020300054801d40402000400120c01162e01fb0401000400081a01060100071a01e50100091a01072701010700810400051301cb0401000003030403070003bd0d00060801bc040203000520010307001b470e791301bf06018d010101010c1200050801080100050b01030303af04010600410101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block73 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,2,false⟩,⟨109,1,true⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block72 (.nil))
      28 142 0xb1d010570010e8d02000508010e8c02000776010b0601040100080601075e011f6c342b0f4b0d4c6c08045a06010e0f0009620107950200050801079402000633010401000533012c390d0f472b41312e0d0b1942070e0f0005070103030200082e0106d9020005080106d804020000060006080105010103070005990200000303059804020e00350101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block74 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block71 (.cons rankEightThird13component_62Block70 (.nil)))
      28 159 0x303040306000403060003035b92d2f55babe6a70231f9f95baa1a000601a701082c0104030403000a0601071a0104010005140106410108c7040100000403030307000303000007a9020000030307a80402000050019809262b0184103d242410150c2c00050b010403010600810600080e01030305e3040106001401010e240165fcd9969b488bdcb289021fcb8de106abe60303008916000d0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block75 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 195 0x3030403000601cc019104c1008203060007640108e2bcb0f1bf09aef7f4f595020184b6aa01f78a14000b2c01df04b800820500070188010304a1d7a6abd904d7d7ec8bf302018183db01f5bc15000a370105ad04b30400086801058604ab04000a2b0101ce85e09ff107b3be9c87fb0274d6a601efac13000a2b0104de04a300820403060900051f01098ef4d7c2ed0a89b1a2bfcf026f93b801ecb9030300890000000003031d00060c0104aa049900820600060401060003030400350101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block76 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block75 (.nil))
      29 283 0x6380101c2f3aff708e5a5e2fd0202ca9b1f8203030089030306eea19bf4f907bbbad2c1d30201cbe6e30293db2a000e01b401058cd6d4eb01d9c7c6f90202b7b41ec310000644010586ce9fe2b504add8f3eee70201c099a1028fa814000a44010fba058a008204030609000770010bd88584c50cedb9a4c702029bf81de91000073801a8e3a19b930884fec0fcb10201af9fce0289120008018901053e0106000d868adee908fbaef4ab020287e21db1030300890403078a94bed38f0890b2a9bb850201a2e68c0285962c00092501092b013eca98eceb0390eaecc9f9020199e0bf0281b61300082c010301000506010403030306000303040305a0f79b94c107f8d6b4feeb02018fbaa601fc8b030300892200370101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block77 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block76 (.nil))
      28 255 0x3030303000b02820102b99c088e008203030197a1d19cdb04a786c8efc90201cee7fe02bdae1d000c40015eb507ad04000601d90107e0cbd28b08fd94c1b90202d8fe23a91000064e0105f4baadedd503fbefa8c2c70201d4f5ed02b9fd14000c4d015df206f1008206000601810103035aa206aa00820303060007f4e3fdf109daaaa08b0202e89221cb0303008904030288cc93d0af5899b19ae50201dea3cc02aac63500093a0107400106d1c4f1ab05f9bdb0a90202e8aa20d403030089030304b9958ef88501bddcafd2d70201deb28e02a2a9030300892e00050101090c010403060004030303060003034fe905bd00820403061500340101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block78 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,true⟩],1581,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 1303 0x3030303000504010606bb010c85959ea70ac3b8d1a307bfffb79b05fea2ea9722d0c5aa83218ee8dcff1e8bafc2f71cc9d2f5f309dbabeef10899cfa1ed05969687e503d4b9bae120a6dbfacd1ee4ffadc91be1c693c11a9fe9c6bd0587d9908503c5fcc38142c3a8f9239bd89cf51bd3899be11a91accedd178df3b4d515cc96e7d102ddefe0cf019c9393cb22b3cbbac320f1eeedbf19a99fecab17e7c39fa714e48a859f13a2adb89b3486b199238d9ba5952089e28b8d1ec885be890bd9deb7870a9881ea831bc4cca481270196b92bdd030200890683cad3c90290a1dd8d1ed5d3fa951ae2ab83d907a1deb3ad03aeb5bcf11ff3e7d9f91c80bee3bd07f0e8a39f03fdbface320c2f1c9eb1ccfc8d3af098efc8383059bd38cc721e185a9cf1deddcb3930bcba3c2cb07d7facc8f249dace99720aa83f2db0ce9b7a2af08f68eabf3018fbcbefb21c897d2bf0db8c192a109c5989be501dec6aeed2297a1c2b10ed6d4f2850ae3abfbc902fcda8ed123b5b5a2950fa5dee1f70bb2b5ebbb03cbe3fec32484bf92870ff4e8d1e90c81bfdbad1c9deda58f270194fc2bd30394000601cf0112c6b7d9cb24befbecd723aea39bef10a586b7fb1ffc99a9b70cf2fcc5c30be2a3f4db1ddae887e7149699d5ed018cfcf1f924fe85989111f4e8b49d21cbfba5d90ec2dec1e50db285f0fd1faaca848917b5ddceb104acc0eabd039be899d51594acace124ebbf9e9d11e2a2baa910d1c9e9c122ca8dfccd1985bfcad305fca2e6df04ebca95f716e48ea98301b9c0a3bf13b284b6cb12a1abe5e32499eff8ef1ad5a1c6f507cc84e38106bbac929918b3f0a5a50eefa1f3ab20e7e686b717a397d4bd27018ffe2ba001c9000801ce0113f1f5bf970ea7fea8d303948ffbcb22ee9eee8706fccafdb301b2d3e6ef1bc2ebc2e715f8f4aca31393f8e1810dca81cabd02b6939db52290a28ff1069ece9f9d54d788d91ae4eee4d1159af7ce8d11d7ffa4d50c8e888e917a99e18920d4a8d3c504e2d4e2f124bce3d5ad19a8f5a8a513defe91e110fa82c6bf0bb08baffb1c9d82f31ff6abf5af0484d884db23dee6f79718caf8ca8f138181b3cb109c85e8a90ad28ed1e524e2a6addd1f98af97991cb3b3cbf716e9bcb5b31484c0ea9127018cb62b8c01c6000601d6010401000601010301abfedba9259a82d7ed1ff9b09cf51da986ffb91097b8ec8d0dc78fced108a6bd93d905d693f69d04adffa7bf01ddd68a8322fbb0e98b20ab87cbcf1399b9b8a310c9909ae70ba8bddfef08d894c2b30ab280bfeb07e1d7a2af02c184e7b726af88e3fb199dbad0cf16cd91b39311acbef89b0edc95dadf0db4818c810ae3d7eec505c385b3cd02f2dc96911c9fbb9ce519cf91ffa914aebfc4b111de96a6f510b681d8970de5d8badb08c585ffe305f4dce2a704ccc893c901fc9ef68d548aa7af270184f12ab5030200890303030320c6fbfea517edfbe9b7020181c72a8f0303008905cdd3f7970ef5f4d4dd020180d62a8603030089188caafded03c397dfc101d68df2e914b297a4bd23b48cfce10eeaf9deb50cfdeff1dd1fd9f9a3b115b5afd49b6c9cb5ef26a4af999711db9bfaeb20dd91d38f0c93feb4e30aa6f4c88b1d82fdf9df1087b980f722e3c2b2cb20f6b8c5f30cada5a7c71baf9affeb06e687e1bf04f8fdf4e717d587a6bb0db0bdd7a5208cc788f91e9fbd9ca109d6a9fdf518d89fd699048f8cb7ed02a282cb9514fe8bfce90ad9c2add31db5cbdfa71bc8c1f2cf06ffaed4a3248081d58d0fb6eeb6e10592a4e7cb277ef829fd0302008903c400590101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block79 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,true⟩],1425,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block78 (.nil))
      47 1488 0x80bc00119d6ceb4d51eaf9fbbc907b6eacdb10c8fbbd4a503a0f9fae907f9cb81dd11aaed8fc51683be96b918afe6d9f31d88b7e0e7069082f2cf0ae8d3f9c301fa92a08706d2e3a6fb108485b4e314dcd6bbd715e297a4af1abae8aba303c2b3bd8b089b84c3ff1fd699e6c3048593f1b70db6b5ff9f128f87869314bbafc9cd199480d0c1029bcbe2a906f49ce99d1eafb28be102deac96d50c8fcea4bd10e89fabb11394c7eeeb17ed98f5df74e487c705cdb58ebb07f9ddd1f50cd2aed8e90efed79ca32701bcfd2ea403020089040338a8e39f09d6cfe8fb1c939df4b304f6dbb58f12d3b58cdb1bf1dc92b70df3c0d8ef1791e7decb1be0fba1b904c4b8e295178186edcd209fadf3a90dc19e85f516dfc58bd108e1a9d28911ffd0d7e511bccd93ed1adaf499c90cdcd8e08115faffe5dd039ceff8a90cbb96fe851ef7e589bd07dba2ca990caab68d8715c8dd92e307cac1d99b10e8e8def71ec5c2b6c307a8fff79f19e5ce82d702c98bc3b307989f86a110b6c68bfd02b8aad2b50bd6d1d89110a5e59aff19c48ca0db1e939fe3c92701bb952e980302008918a0b0b2c112f9f0fde508acf294ad0386b2dfd10991f1e68503ebb2b1a919eaafd5f114c3f0a19501cad2bfe71cf08f998b12a390afd30cfcd0faf713889081ab0de1d0cccf0394d1e3971eba8ebcbb15b78ef6b31090cfc1d705c3d0d89f1d91a3c306a8d0a9f7018290f59b17818e99e311dacee5871fadad91d91a86eddcfd0fb9eef3c50a93afbee9109eeec59d0af8af90c12bb0a7891bd0ed80ad08d7cf9eff03b18feaa319b08d8eeb1489cdda8f0190aff8e11cb5ecd28509bccef0d72701b8f02e8c0302008916e3b08cc107cbe5aeeb0201b6902df3030300890304fa000601d401e2c5818302c0b3c9ef1cbfc2d1c7089db19ab306d7e4f7cf13d7acbbbb0cb4e2c89319b4aa8bff1ff48dedf50bd1fcb6e104afb2c3b911aefa87a50fe9ade4c11ce8f5a8ad15c6abb58501a499fdf110f5c6ccd91df58e90c516d2c49d9d02b0b2e6896ae6c3a50deaae879106c7e493e913c7abd7d51a878fb9cb05e4fe82b71fe48d8a8f0bc1fbd2fb09fcafb09716fbf6f4830fd9ad80db1cd8f4c4c701f6ffabbd0ef6c6efa907d3fcfc8114d3c4bfed1b93a8a1e306f196eacf0db0faccc52701b2bd2dd001c7000604eb010401000504eb011697bf8fe908c6b6caad0fbe80b9b501ecf7f3f9028b838ccd16d3d5c1911dcb9fb0990ffa96eadd1a9ec084ff0ccdb7bfc313c581aecb05f3f8e98f06928481e31adad6b6a721d2a0a5af148197dff312e6f5ab14dbb9a9ef1bd38398f70e81fad3bb0ea085ec8f4efda6d307c6c795db1c8f99ca9f0499e7eac118e2ba9f851fda848e8d1288fbc8d112a786e1a504d5fe9be90bcdc88af120969abfb508a0e8dfd71ce9bb949b01c7aa89a3168ffcbde720b4a5d88912e39d92cd1d87c6acef2701a7fb2cff030200891c97c9aab51ac2928ca91797a3d09115c1ecb2850d96d89bc90bc1a0fdbd0896b2c1a506c0fba39916f49fda93159ee8bc8711f3f9ffef109ec2e1e307f3aecba7069df7ad9b02f388f183019dd1d2f70cadccb9cf0ad8959bc307ada6dfab05d7efc19f1fe8dbb6e31e93a498d71ae8b5dcbf1992febeb3078aa2e9ad05b4ebcba10289fd8f8934c5f0fd1ac5b1e6c118effac8b515c58c8c9d13efd4ee9101e6f9998b11c1faff1fa2d3cae71dcd9cacdb0bc4c0d7d509ef89b9c91aa2adf0c32701a6812ce90302008910d3b4dbff1ec099a8db17cccfed9302eca1e4ef02f1f3babb10ded8879709eb8ecbcf17d7f398ab1ecea5bed909edf7b6b502faadfaed10e792c7c910ece49d951ed9c8e9f117e5ffaea90385d1a68517f6f4af8d0396c6a6e91ef08fc0a10a8fe1b7fd0a95b38dc9188297daa5118ece9edd1efbb2ebb903a4d2bce71191b789c30a9dedcdfb188ad29ad71890a3f0a303aff5e7ff1f89bf81b70aa990f993119fc39fc11f8ca7ec9d1898deb0d503b8b0a8b10aaee2cedf189bc79bbb1f91f9c1e92701a4f82cde0302008904e300050101030403030305005b0101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block80 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,true⟩],1217,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block79 (.nil))
      47 1701 0x3030303000503b7011aa69d8ba70bc1eaf9a309cad3d69b16b7eec59703e58ded8310d2a8dbff0edb91b8f71bc8aca7f31496939ef105b1e18ced03bac9e9e510a7e4d8e119a6d181cd0ac29eefc908cb87ccc115b8a2bbbd07f5ffc68514e39ab58112ec8391f90487d0fff50d86bda8e119f3d897dd17fcc0f4d509988ee2d101e5f5d9cf0ed390c8cb0cdbf9a5c319c99494bf06f6b3bcab13e3ceaba711ecb7889f038884f69b17a7b8ee9908c386dc9506cbefb98d13b98aa8890c86f19f8718f48c8e8311c1f38581270280e832870302008914d98a9cd302c4dd93ff1683e7a8d703efbaa08318d9a1c0df06c4f4b88b1a83fecce307efd1c48f0cdfb489a516bef993d10e8a9195a917e9d69fd510dfcbadb11abf90b7dd128aa8b9b51be9edc3e118dff9f5c906cbccecf51a8ad781cd07f6a9f8f96c9f86d50acbe491810296fc92d90bf6c19d8510e6a3e29b1ac5e8ecc7129180ee9f1bf0c5f8cb14e6bb86a702d28dfdd316919892ab03fceb89d708eccdceed12cc92d9990a97aadaf113f6efe59d18e6d2aab306d2a5a1df0bc287e6f52701fca931e80395000601eb01030303eab5ab8114a9f18eab0201f1e6319d030314000603a001030314b5d29cc3149ee3adaf13f185cf8713da96dff312e7ecb48f12d0fdc4fb12a39fe6d3128cb0f7bf03c2b692b503abc7a3a102fde9c4f902e6fad5e501f4d0aa8101dde1baed01b083dcc5019994edb11bd68bb4991bbf9cc5851b91bee6dd1afacff7c91a88a5cbe519f1b6dcd119c3d8fea919acea8f950ae2efaa8b0acc80baf70a9ea2dccf0a87b3edbb099589c1d708fe9ad2c308d0bcf49b08b9ce858716ecd9fafd16d5eb8be916a88dadc116919ebead07c7a3d9a307b0b4ea8f15e3c0e0852701eb9230f101cb000606bd0109c78ed6850e94e9e6b917b0a087a11bfdfb97d515f4a9c5d91ac284d68d06cfa1d2f50b9cfce3a90dc3eaabc31291c5bbf71bacfbdcdf02ecbdc99319f1859b9701b0c787cb0acbfda8b30f99d8b8e715bda1d6bf1a8afce6f3069899e3db0ae5f4f48f04dca3a29309a9feb2c712c5b4d3af17938fe3e319b9fdabfd79bf98b10a94f5b9990ee2d0c9cd08d8fef7d10da6da888516c290a8ed1b8febb9a128bfddbb04f69aedef0e91d18ed712dfac9f8b158699e7a519d3f4f7d91bfae2bff32701e8fe30e301c70006039d01040306b3b0cdbb1cc38cc9870ddfa2c29f06adadbeeb1cb786abe7158591a8b306a1a7a1cb1cb1839d9709f7a09bfd02c5ab98c911a39290e109f19d8dad02b9a4fba918c980f6f509e596f08d02b3a1ecd910feffb98109cd8ab5cd18aaf1ade510f8fcaab109c18498ad028f8f94f910ecf68d9109bb8189dd14c2ef87c30d90fa848f1beee0fca714bcebf8f30d84f3e6ef05d2fee3bb14b0e5dbd30cfef0d89f1886ded68510d4e9d2d101f0ffcbe91880dbc7b505c6f8c69b1bd6d4c1e7099cf1c0cd2701e2ac30b80302008907e5c5cbfd19f0abb29102e0afeeb914eb95d4cd16a8e7fbb10ae0ea99c511a3d29ded05dbd4bc811dcab9938b1282bbb19f18c5a3b5c70cfda5d3db0ebaf7fabf02f2fa98d309b5e29cfb1bc0c8838f0deed991a702a6dbafbb08e9c3b3e31af4a999f71cb1fbc0db10e9fddeef17ace5e3970be4e881ab0680e990b5188bcef6c97bd3b2f11386b9998514c48bbfe908fc8dddfd0fbef5e2a503f6f880b91be5dcd7c3109ddef5d716e0c6f9ff0b98c9989305b4caa79d17bfb08db111dbb19cbb2701dbd930aa0302008904030303040304b7d3bcf70bbea0a7b319cbb9fcab01e4fc8de70698f1c9930d9fbeb3cf1bacd888c703c69a9a830789c0cfa10e908db9dd1c9da78ed504b6e9a09108eadedbbd0ff1abc5f91dfec59af1069887acad0cad9af3f513b3e7deb102d3f6daa909dac3c4e50e8eb98091159585eacd04b594e6c50bbbe1d1810eff88869f1685d4f0db05a5e3ecd30cacb0d78f10e0a692bb17e6f2fcf7078781f8ef0e8dcee3ab11d0f598c918d7c2838507f7d0fefd0efe9de9b912c1c49ed719c89189931d8bb7beb12701cdaf2fb0030200890303040308b3cce5dd128c9daaf105d8b1dd990fb182a2ad21fbcc9109facc91a51dabed9bcd079fb188e11bfe9fd7ab05f1e3c4bf19a384cee70396c8bbfb13eccebddf1dc59f82f31191b3b59b1aea83faaf03c9ac8ac70da1fccfdb6e9182830ac6e1c7971b9ce7c8fb0590abb68f18c1ccc0b702b590adcb1793fefc950187c2e9a914b8e3f3d11e91b4b8e50f82ade2c918dafea7dd0ca792da8515ffe39f990af9c595e314d295daf7089eaa8d9f11f6fad2b306f0dcc8fd10c9ad8e9105c38f84db2701c3b32ed60302008906bd005b0101000100
      (by decide) ⟨608, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block81 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,true⟩],1033,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block80 (.nil))
      47 1891 0x39db089c70189e5aded0202f1d836e3030312000601d0010797d7a38901d6a3dccd0e91c9f9d508d096b39904c7a1fced16c3fbe0b10bc194d3b905ffe18cfd039f87a9df159be18da30a98fa80ab04d7c6b9ef4ed283c312cbabe78707c8c4da8f02879193d312ebf4e18b0daac19acf02a7da8dd714a4b3f19b109bbfbaef0ada8bf4b31795b291bb11d3fecaff0ef3a4e7e109b1f1a1a515ed97bead10abe3f7f10ca2efc1c506e1bbfb89139ce298910ddbaed1d50afad4eeb705b9a1a7fb11f4c7c5830cb393fec709d2ba9ba9049186d4ed01b0acf1cf2702e3e936a701c8000801d1010fb2ebeb9f03b9a1b1fb03b7d1c4b30fafcc908f03b2e1fbdb0faadcc7b70fa98cd9ef03afc2a0cb09abbfc6b915a3ba929515a1eaa4cd09a89feba9159cfadbf509a3b0a2d109a1e0b5891599db80e5158eac81ed0994e1c8c9099391db81158b8ca6dd098ea292a915869cde851584ccf0bd098b82b7990f86ffdd87038db5a3e3038be5b69b0f83e081f70386f5edc30efef0b99f0efda0cbd70383d692b308ffd3b8a114f7ce83fd14f5fe96b508fcb3dd910ef8b182ff02fee6c9db08fae3efc92702d5bb35ec01c9000601cf010303098e97a6d714fef7f39314aaa9e38b07e4fb86c712acbfb2f305e790d6af0592c2c6a71183a392e30ae0cbe4c116d1acb0fd15fcdea0f509b7afc4b113fef3f0dd07b9c5949906e4f7849112d5d7d0cd0e85b4e09501c08683d16bb7f3c90cdc98c08517a3dcecb10adeae8fed0a89dfffe515fac0cca10fd7e99dff0392bac1bb02bdecb1b30eaeccfdef4082819b0cb0e2cdd70bdc94bdcf17ccf58a8b11aa9ddbe904e4eeffa50490a0ef9d108181bbd909deaa8db715cf8ad9f30facb3abd12702caf635a001c90006039e01040304030303038895a9b151ffbe9514f1bffddd12bbaa92c106acbcfab503f6a78f991895e7cee115dfd1e3c514c4c6edf7128eb182db0da285aca30aebefc18717e8eebefb15b2d8d3df10c6acfda70e9097928b05a5d1cb8302efbbdfe7178efc9faf14d8e6b49308c9f99c870693e3b0eb01a7b7dab317fd8e859716e2838fc914abeda4ad0fbfc1cdf50d89abe2d97abecacd17d094f5b112e3e99ef910add3b3dd0f92c8be8f0cdcb2d2f307f086fcbb05b9f1919f049ee69bd101e8d0b0b54dc5bae72702b8f934c40302008905b0d6c5fb02defbd7c716d8c4d9df1486e9ebab06eea3c3a7049cc8d4f3189691d78b15c4b6e8d7149bc9b1bd11c9eec3890ca6b8e6a109d4ddf7ed15d996aee91387bbc0b50de485e3cd0b92aaf59918d4b0a9c11682d5bb8d10df9fdea50e8dc4eff174fec7ed17c0a2b8b9129cecdbd10fcb91ed9d0ea2a4b6830bd0c9c7cf06ad93eae703dbb8fcb30fdff1b3af0d8e96c4fb07eae0e893059985f9df03f098c2c5019ebdd491159886d6a912c6abe7f5119dbeb0db0ecbe3c2a70da2f68b8d2702b1ab34b303020089030312db94adf317efddc99f08b7a6fcf70dcbf098a30dd1959dff12e5deb9ab03ada7ed8308c1f188af0b8c95d68510a0def1b168a8a58905fcf1c0b5068296c6910b96dfe1bd15bff2989572f2b0c115cfe1a9a90182e1c1d50babf3f8ad10c0bd93d910c5e299b515daabb4e106a1f4e8b90bb6be83e50e80e2d1bb1395abece703dcf5a0bf08f1bebbeb08f6e3c1c70e8bacdcf318b4bf93cb03e7bfabf706b1e3f9cd0bc6ad94f915efbfcbd101a2bfe3fd03ece4b1d30981adccff0bcbd29ad52702a7f333ec04e5000601cc0159b8cba163cabdc577eea28d01828094b101b4d9cfe501beebc28901d38fa6d101dda198f50eeceac1870ef6fcb3ab0f8ba097f30f95b28a970fc88bc5cb0fd29db7ef0fe6c19cb70ff0d38edb10fecdced31188dfc0f7119d83a5bf11a79597e311d9eed39711e480c5bb11f8a4aa831282b69ca704fcfee6b9058790d8dd059bb4bda505a5c6afc905d89feafd05e2b1dda105f6d5c1e90680e7b48d1390b0dc9f139ac2cec313aee6b38b13b8f8a5af06b3c0efc106bdd2e1e513cd9c89f727029ef433b90302008904030303040312cf8fc1e316badffbcf03a7a3a4a70792f3de931aad85ffaf03adf8ee9b0b8599e1f30ef0ea9bdf03b1a3d395079cf48d810ef49580d912dfe5bac50b8f9a90e10efaeacacd16d28bbea51abddbf8911acb878bf903cbf9fae50ba39aeebd0f8eeba8a907be9ffec50ba9f0b8b1138191ac8916ece1e5f50bad9b9dab0f98ebd79716f08ccaef1adbdd84db138b91daf716f6e294e303e3a5bdbb07cef5f7a716fa8cf9dd1ae5ddb3c907d2a0dca10bbdf1968d1ae98898c303e9fb87af13959289e5270290ae32e6030200890af0c7e6ef018af8d08b08ccdcffc319f490c5df048587b0eb15acbaf78701e19cc9bf1388d08fdb4fa795e911f6dadc8519b8bf8bbd0fd2eff4d914f0e9bce50b8b9aa68112ccfed5b908e7afbed50799e8d0dd18c19c96f904f5fde9b1169db1afcd2ea89ad911d5dbe0f51997c090ad0fb1f0f9c91885cadcd70e9ffbc5f315e1dff5ab0bfc90dec7119a8aa6d307b4bb8fef0ef69fbfa70590d0a8c30de4aa8bd103fedaf4ed0bc0bfa4a501daf08dc10aaec9f0cf48fad9eb099cd4bcf927028ce432c60302008904e7005b0101000100
      (by decide) ⟨516, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block82 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],859,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block81 (.nil))
      48 1493 0x9cffcddc9079bdab78d02b395ea951398aecdd90793838dad04dee0e6f1138fd7a3f910dbb4fdbd05f4c6a59f03c0a3fee311f19abbeb0fbcf895af03b7ccd5830183aaaec70fb4a0ebcf0cfffec59311d794becb0fa2f2988f0abaadcb9708868ba4db0f9a9aeeaf0ce5f8c7f307fdb3fafb05c991d4bf0dfbde86a10bc7bbdfe506def792ed04aad4ecb10bbee4b685098ac28fc904a1fdc2d101eddb9c950aa0a7cdf707ec85a7bb0383c0dac34f9eb4870981eae5e906cdc8bfad0f8094f18f2704979e3c8901c8000601cf010deafca6df0e85fea0bb0ebc8293f30ed7848dcf0fde8dee9b0ff98fe7f710af93dbaf10ca95d58b10d7d6d1f910f2d8cbd511a8dcbf8d11c3deb8e912cae899b512e5ea9391139bee86c913b6f080a502e498c3ad02ff9abd8903b59eb0c103d0a0aa9d04d7aa8ae904f2ac84c505a8aff7fd05c3b1f1d905d0f2eec705ebf4e8a306a1f8dbdb06bcfad5b707c484b68307df86afdf08958aa39708b08c9cf308bdcd99e108d8cf93bd098ed386f509a9d580d109b795fdbf09d297f79b09dfd8f489270481c53bb90302008901cd000608a5014ff1d1b910a491f0bd0787b38ac502b983d7c913f6b5fcdd0fa886c9e1068ba7e3e901bcf8b0ed09a788c0af04d8d98db30fdec9f9bb0b909ac6bf08aafd99d303dccde6d70ee2bed2df0a948f9fe306b2e6cc9b01e4b7999f0ceaa885a7089bf8d2ab05b6dba5bf68abf2c30bee9cdecb079fedabcf0f89fdbb910abbce8895019eefa29d10f38fc1a10e8df294b509bfc2e1b922e3fbc10ff7849ac503bec4d8871392e4f78b09f686919305a7d6de970d91e6edd908c3b7badd10adc7ca9f2703e09a3abb01c6000601cf010ef1d08f8505818a8fb905e4f2f4a110b9a1d8d50890ada2d912e4dc878d13c8c4ebf509d7feeca90f82969ec30591d09ef705f5b983df10c9e7e89308a0f3b29712f5a296cb13d98afbb309e8c4fbe70fa3a2bdbf05b2dcbdf30696c5a2db10eaf4878f08c1ffd1931396aeb5c713fa979aaf0a89d19ae30fb3e8ccfd05c3a2cdb106a78bb29910fbba96cd08d2c5e0d113a6f4c585148adda9ed0a9a97aaa10fc4aedcbb05d3e8dcef06b7d1c1d7118c80a68b01f1a2f4a50cc5d1d8d911efe98af32703d0e03a8a03020089040303030401d2000504ff010b82e787f502b9b08fe906f4cbcbd113f99dffc514a69dff890bdce786fd109882c2e507cecbcad90e90f4e4d305c7bdecc70a82d9a8af01b9a2b0a301e6a2afe70eeaf4e3db13a6909fc30adcd9a7b714ad909e8f0be3d9a683109ef4e1eb07d5bde9df0882bde9a31587909d9703f4a2acff10f8f4e0f301ed94ceed0ef1e782e113ad82bec90ae3cbc6bd0b90cbc68102c794cdf50782b089dd148782bdd104fba2abcb11fff4dfbf6d86efa70df1d9a39b14b482bd950beacbc58912acf4df832703a6ca38cf01c8000603ae01040304030dc7cf8fed0dc3a6d9c10dbad5ece90db6adb6bd0da0e3a6e10d9cbaf0b50d93ea83dd0d8fc1cdb10d8dadb29b0d8984fbef0d80b48f970cfc8bd8eb0ce6c1c98f0ce29992e30cd9c8a68b0cd59fefdf0c98e9f6f70c94c1c0cb0c8bf0d3f30c87c89dc70bf1fe8deb0bedd5d7bf0be584eae70be0dcb4bb0bdec899a50bda9fe2f90bd1cef6a10bcda6bff50bb7dcb0990bb3b3f9ed0baae38d950ba6bad6e90ba4a6bbd30b9ffe85a70b97ad98cf0b9384e2a30b90f0c78d0b8cc890e10b8ab3f5cb270391cb37f6030200890ef19997b101038ab637e10304008910848994a3128ddfd58f16a18cd6e701e4d7ecd30c9588b0ef0e9edef1db12b28bf3b314bbe2b49f15c0cdd4d5018498eac10597c5ec9907a19cad8511d1ccf1a113dba3b28d01a8c588e503b29bc9d109f3cbaab90bfda1eba51090ceecfd129aa5ade90684cac785088ea187f10ca1ce89c90eaba4cab50fb08feaeb11b9e6abd715cd93adaf0190dec39b0bc18f87b70dcae5c8a311de92c9fb13e7e98ae714ecd4ab9d309fc18904c3ccc2e106cda383cd07d28ea48309dbe4e4ef0ae0d085a52703849937b60302008903ac0005010103040303005d0101000100
      (by decide) ⟨429, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block83 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],711,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block82 (.nil))
      41 929 0x303030306baf1d28b07cee29fd90202e3b6418314000601e6010ffed782b108948aa3950981b8badd0196ebdbc10bc9c381b503def6a29904cca4b9e10da49fb0c509aef980f701c4aca1db02b1dab9a30b89d5b08704f9e4fffb0dd1dff6df0ebf8e8ea706d4c1af8b0cd284d48304e7b7f4e705d4e68caf0eace18393089cf0d38732a3f3eb019fd28bb309f7cd82970682a6d2c90edaa1c9ad0fc7cfe0f507dd8381d901cd92d1cd0aa58dc8b10b92bbdff903a7ef80dd0ff590a78f088ac3c7f308f7f1dfbb018da5809f0ddac6a6d105eff9c7b501fad397e72702e69740e201c8000801e5010af2b988f10ee9b0f2fb0202ec8f409f10000601e8010eece983c701d0aabbc30983ac8dbb0cdcecf6b70ea6b1d2a30189f38a9f08bcf4dc970c96b5c5930e8395f9d166d7b1cd0899d983c50bf399ecc10dbcdec8ad20a080a907d3a1d2a10bace2bb9d0cafefe5e51089b0cee106c6b2efd90a9ff3d8d50be9b8b4c10fc2f99dbd05fffbbeb509d9bca7b10bc69cdbef0f9fddc4eb05dcdfe5e309b6a0cedf0affe5aacb0ed9a693c70596a8b4bf08efe99dbb0adcc9d1f90eb68abaf504f38cdbed08cccdc4e90ab9adf9a70e92eee2a30fffcf96e12702efa73ffe01c7000601f001040100051a0101d0e2dae545cbc8f70202f2b83ee1030311000a03a501040301989c89a50de2b9e6d90291ddf9c10edbfbd6f50484e1d9f910ceffb7ad04fea3ca9511c8c1a7c905bb84c2a31285a29fd706b4c6b2bf4c98bbf308a7ca92f702bf9c9cab09a18c839303b8de8cc70e80d5b49f0898a7bdd30efa97a4bb0991e9adef10ed9b84f30b84ed8ea711e6dcf58f0bfeaefec312a3bded9d0cbb8ff6d16ab489b90db4d1e6ed02ddb7e9f10fa7d5c7a503d6f9da8d10a197b7c10493dad29b10ddf8afcf058d9cc2b711d7ba9feb05c9fdbac512949b97f90686deb2d3270382803daf01c9000801d0010b94c8d0ef0fb3fdd78b05af89c6c309cebeccdf0ca7e9ceeb10c79ed58706c2aac4bf0ae1dfcadb0cf1ba8de91190ef9485078bfb83bd0babb089d90e84db8be512a4909281089f9c81b90cbed187d510ab9d87dd0286f3f0f90ac5ddfdb10ee59383cd11bebe85d9039a94eef50bd8fefbad0ff8b481c912888ec4d703e3e5adf30ca2cfbaab10c284c0c757d1a5d304f786abef0db5f0b8a711d5a5bec301a1a1e4d105c0d6eaed0dffc0f7a5129ef5fdc101eaf2a3cf068aa7a9eb089a81ecf9270385b83d9303020089000001ce000501010301003801010c0e01030302000b0101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block84 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],609,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block83 (.nil))
      32 160 0x9a1fbfd9307d494c7b10201fafd478e100010220106000af1f1ccbd0cedde85bf020283ea46e21200084301052101050801030304030403030328e727c30082030302b09f1ed8008200001900081c0108ce8e999f0cf3acaab50202bbe443ef10000c3c01040303030bb987c6850e8ecfa0d70202c9e842fd14000a1c01030309d385d9f308bffaebd10202d5ef428f03030089000003031a003b0101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block85 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block84 (.nil))
      33 474 0x1402910153eb4cfd008206000801df017fc94bd8008206000601d10132a1a8f17bf2afd5028f94bd9d02d8e5c48105c8fae5f50692cbecd907a5edfaa107efbf81850894a7c4b708ddf8cb9b09f19ad8e30abaebdfc7018d8bcbbb01d6dcd29f02e9fedfe703b3cfe6cb0bbabec5c30c848fcca779bca3ef01c38daad304b3a2ccc704fcf3d3ab069095e0f306d9e6e7d706fecfab8907c8a0b1ed08dbc2bfb509a593c6990c95a8e88d4184b8f101d4a6c6b9029df7cd9d02c2e090cf038cb197b3049fd3a4fb04e9a4abdf058e8cef9105d7ddf5f505fcc6b9a727018ce24ba301c5000b028a010a2401061e01120601060c01050601040306000303030306000286a398ed05aae0c6c10bf3dba1e901cee9bfbd04bbed93e107e0aac1b55ff68cdd0484b3bab105d6d2919b08fb8fbeef01fadb8a97059f98b7eb088c9c8c8f0bb0d9b9e304b0a5858b07d4e2b2df0cf7b081f702d2be9fcb099bb8faf30cbff6a8c701e3caeceb0588889abf0bd182f5e701ac9193bb02feafeaa506a2ed97f90cebe7f3a102c6f690f505b3f9e59908d8b792ed01d882de9504fcc08be906cedee2d309f39c90a702f2e7dbcf0697a589a307e9c3e08d0b8e818de10ce09fe4cb2701f4dd47bb030200890000030301da003d0101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block86 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block85 (.nil))
      30 56 0x3030200123e010403030300103e01121201082c010d14010303060300090e01061201030304030605000609018203030300390101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block87 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block77 (.cons rankEightThird13component_62Block86 (.nil)))
      30 188 0x601a30101e0f3b1a6e703fee2a299cd0201b2f68402d49e0303008918000a01bd0101c89601a3d90082030301ff9401a39d0082120010440102bd8ea1d303c89cedf10205b9af019f971100051d0107270106a4a9b4e704f687cfcd0207b194019cd203030089150006010108730103030600079a8f8db105aebc8bbb0209eba401998603030089001a00065601053601230101112e0103035fca099b0082030900050c01608408dd00820403060003030403060f00100101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block88 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block87 (.nil))
      23 207 0x70a010801e701820100063b012ae61bd20082060007018d010549012b91c61e8b00820700093501c5b79ca304e7c9adad0203ceb21ae70303008903030600031800095a0103035ec4b81794008200000b000c6701038692f5f0cd03ffe9ccaeef027e85e902ebcf13000c440104010005440109bcacd1f70ce4cafac50202aed017a21000074401052401040302bfcb9d85ab02b9cff8c7b90201a0f7ec02dd85030300891a00082501030303030600079fa2d28b07e0868fcd020283b4168c030300890403061d002a0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block89 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block88 (.cons rankEightThird13component_62Block74 (.cons rankEightThird13component_62Block73 (.nil))))
      31 185 0x6230147b8d989dd31e191e2bf020188c18f6e9c11001222011ec9dcf6b527ffeabfc7026cf7a366e510001432010e22016cf8fbae8d24a8a98faf024fd4945aca030300891400071001063e01820402000b0a01060401060100060e0105060104030700040005010103310c36600808620650203c0103010e10001351010303178f040106001038016ce6819d4aaee9df0221b1bc53f7030300894cc9bacdd95b8198c9f3021cb790de06eca30303008928001f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block90 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩,⟨193,1,true⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 131 0xc018b0102e90200060d01e80402000002c70700066501c6040200000406000b420108440124760612607826140c020b19243609080101120000000017000504010303080300050101052301a30401000003030700072501051901040307000403070002930a0005080102920402000003030080030307000303071100220101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block91 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,false⟩,⟨193,1,false⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block90 (.nil))
      21 123 0x30301f3e5a9bb028a86aee90220d18c5097030300891600053001085b01eb020100001a01932018292103372a019b242301010e1600094f0102c9020104000e250102a7026910231e1c0e3030170d080201020e0502a5020317000816010303040307000107008102950201000003030303071500260101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block92 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block91 (.nil))
      23 259 0x229c9e93a301dc98bfc8a10212e2f738fe11000c590101c48ab3c8db02a1afb099890210f48b37810303008916000901d801080a011501ba0133f4b8c5ab02b3c993fbf9020bdd9830a70303008915000a0193017fcacbed01e983d2cf021dc6ad4efb0f00062b012884f68353eab781020aebbf2fe90e0005450182e789dd952bcd839f870210ed908005a2d31200084501030301f397edf9029aff8ed3021aafa44cd71200062b0123b2cd9b2f85a1c902098fe02d8d03030089018fb6b398812fe7bbddab020f84fbf4058f972500082e0104030200050401050a010403060004030600030301b2e884df0296d789f50217a0c049cd030300891e002b0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block93 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩,⟨157,2,false⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 140 0x45620901d51c102d1324490a0c00080101056e01049f040104000511010a4001c50100060801c4040200000306000c21019d021658390c082d1a0828010a05039902031200084401040100070601040100090601030100052c016f2f351f6a021a3424490a00000003030800000002d11600060c010403070002c90201000004030303070f00380101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block94 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block92 (.cons rankEightThird13component_62Block93 (.nil)))
      25 265 0x30301bbc295fd0186f2d7ff0232b4ca5ad21200082c014eb289a33dafe0a10219a6d63f83030300893bb7f9cca53dd4ef95b7021deccfe80686be2400061c010701af01a7c090b701ceaa94bd0230bdfe58f30f0005019501052f01119f0200053101119e02000a310104030403000a0601071f01040100051901051d01cb0100061d01ca04020000040303030700030303030f0006110105830200000303058204020b001201010e680131d69ee6af67c88ca2e5021bd3acf105f7c61200084401030301deb4e68901989f8b83022dcaaf579f1200062a0135aea9bb58a2f2e90214b4f83ab1030300893090c2b2913d99a6eadb0219ffb4f605e9b80303008928000d0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block95 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,2,false⟩,⟨127,1,true⟩],309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 137 0x40100074b0108000200053001bf0100060801be01000a0184010198180c024d0162020d16012e1a1e0403100000000107008100000000048b1f00065c018a040203000928010a0c010d2901050801c50401000400081901b50100061901b404020000040600051901030303030700039f0800050801039e0402000003030403070b003c0101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block96 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,2,false⟩,⟨127,1,true⟩],223,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block95 (.nil))
      28 156 0x3030303000b560137680e2d3b4007491c070d010c0d000b0197010dd102000508010dd004020000030700081d0107710109f3020000030309f204020b00085a01040100060601053a010301000648010542015b560b0d3e07161d0331140c182446031000000000150007180100000200051401f1010006140104030700010600810000030305c90401000004030303070003031a00350101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block97 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩,⟨109,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 166 0x5b1020300051a01b001000a01a6010403030307050007420103030585040106000510010a018c01062c01e101000c2c01540904094c2e3d0b0a2519010c0d00073701010700810400073301d70401000400084e01092b011102440b2e180210050b0e0c3c01910e0000000403080000001900051501b30401000400051b010403070004a5060005080104a404020000030308000c08010303008003030707003e0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block98 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩,⟨109,1,true⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block97 (.nil))
      29 171 0x8100107010007019a01040303030705000f76012215241a2a120c221016483b0b030e0f0005090101070081000500072f0107890403c9020600053801c4040303000863011d1565018f1230220e18010a0c000508010800000300052b0106c7042808321a102031220e030a050100030303a304030000030300800403072000072301051301fb0401000003030403070005d30d0005080105d20402000003030303070b00360101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block99 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩,⟨109,2,false⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 112 0x72f01db0100062f01da0100072f01091601051901a90100093f010713010583020005080105820200073901081601f704010300062901070100071001050801cf04010300050b0103070004bf0500061301be0402000005000501010304a3020000030304a204020c00450101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block100 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩,⟨109,2,false⟩],293,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block99 (.nil))
      37 102 0x82b010a67010e8f02000a67010ae102000508010ae00402000500120c01062c01081301d30100061301d20402000400071901078702000508010786040204000816010303030300081001af0401000003030403070000000303068104011300470101000100
      (by decide) ⟨146, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block101 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩,⟨109,1,true⟩],261,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block98 (.nil))
      26 179 0xc36010a61010a49010601920123850411c3050005250111c204030400095a0105230100001a8f04000535011a8e040d9d05000535010d87040400000600080e01060a01030300800303070003090005210100000ca302000003030ca20406930201000303069104040000030304030700040307004b10170c42100221101533180c3000050901010700810400062101030309d3040446100b2b0c20080a1b02310c050100030304e904031b002b0101000100
      (by decide) ⟨130, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block102 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block94 (.cons rankEightThird13component_62Block96 (.nil)))
      14 111 0xe690100000000030326c704010a000c6e015a8e9d9341a3e6f1021cc0e34af8030300894caadbd38f011ca4a2bf06ccc0030400892300063f0106d0839dfb42c6c0d2c90226c3a048d3030300891400050a010a140105060106040106000303040306000403060b00160101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block103 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,false⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 187 0x40302000701b4019205a40300080c0105fe05a00082060006019c01060192010303060300051f0102bd99eff7af08dec2ca93e50251928601df8213000a4a01030307d8dcb588ad0ac782de86ef024fe9db01ddf61500082b01030305bd059100820403060b00051f0103e7d2d1eab305a6f7eac6f1024da69601dcec13000a1f01040305898da2eed705e6e082b5dd024ad2cb01dade0303008900000000041e0007040103010007040104030600010400810800350101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block104 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,false⟩],467,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block103 (.nil))
      29 223 0x303128f069a06000868010f85068900820407000868019ffeb4d4e7078cf1f5a6cd027ea1e301f8fe12000a2b010ccd05fa0082040700073d0103c0a4d2f4ab07d6a7f98bf90278a4e801f5fd1300107a010a8705e500820600066e0109b605d900820303060900051e0102f8cc98c5b37dc4889791026adab601f0a212000a1f010303059c99b4f8d501dedde6fdc70266839301ec9e1500081f0104030403079885c99bfb09c3c2dcd9e902638c8301eaf703030089000000000303032200050c0106f705b5008206000606010403060003030303060900360101000100
      (by decide) ⟨233, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block105 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,false⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block104 (.nil))
      26 252 0x30301bac607fc008204030aebbfdab5059acba894c70201a2ecc40293e21e00062f010c01990101faee07d70082040307d0bbe18189059afca6d3d30201a1c3d8028fd91d000d2e01056a010286c207b6008204030183adc7f5cd2be4c2d1ef0201a3adf9028be51c00063e01063c0108480106003fa0cdbf158aef950202909b1ed80303008904030887bdeacbd705c6a5f7a8dd02019b9fc302869f2a000a32010403060003031ff406b60a00082c01030307c387c5c08908bbf8b5a7a302018fa7c10281841600082c01030317ca06a30082030306000403040307fd87c681bf02d4ad97ab9502018bd19601ffae030300892800330101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block106 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,false⟩],307,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block105 (.nil))
      29 180 0x303030338ff0aec00820a0008019501048abff99ce901ae95a8b4a302018d9dab02b6ca14000928010b2e0101df90c883d302def2b2e2d1020194e6a902ae821400094501090c01040100061801050c0137d608c80400055b010927010303028bf0ef989f59a5cfddb502019df3af029ee9150009280107340104030403019ca587cec305ad8b9ef38102019fd2a6029a9f030300891c00061701030335d407d100820403060003030303061100360101000100
      (by decide) ⟨153, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block107 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],2801,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 88 0x40303031bd318c20800063201062e011ad118a5008203031ac318a100820e00061b0119e9189000820303040304030303199e17ff00820415000c010103188e17e200820403030317e217d20082040313005b0101000100
      (by decide) ⟨1400, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block108 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],2635,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block107 (.nil))
      47 113 0x30320c819ad0600062201050a01df199b0300070a01ad199203000620011f92198e04000836011ec5198104000616011ea818fd00820307000520011dd918f104000614011da018e500820600050c01d518d900820403030303031c8a18c9008203031bf918c6008219005b0101000100
      (by decide) ⟨1317, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block109 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],2411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block108 (.nil))
      48 99 0x30100070e012cf11ae2008204030800061e012ab01ac5008203032a801abf0c0006360127bd1aa4008203030403030325df1a841000081401258319fa0082030324a619f4008204030303030322da19d70082030303030403040322005d0101000100
      (by decide) ⟨1205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block110 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],2239,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block109 (.nil))
      47 106 0x6170147ed1cb5040006320144f11c9e0082040308000626013fdb1c800082060006060104010005130137bc1bc80082030336e21bc100820e000501010333c31ba60082030332f71ba000820403030332901b990082030331c91b9300820303040325005b0101000100
      (by decide) ⟨1119, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block111 : (⟨[⟨3,7,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],2379,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 73 0x816010a2a01030302000e24010401000d220108140103030403040008100103030200060601051d018204033ab1c7fbe340cefe83a10215a614e314cc0303008918005b0101000100
      (by decide) ⟨1189, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block112 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],2203,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block111 (.nil))
      46 42 0x80a011414010a0c010a20010403030303030407000f10010303030304000b0601820100590101000100
      (by decide) ⟨1101, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block113 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],2027,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block112 (.cons rankEightThird13component_62Block110 (.nil)))
      47 1278 0x601010803a20123a9a9c8c729a1ced8c30a8de289db10868799d702db89fae308d3af8adf14c3f9aad71abc9ebad31db8b182d123b0d692cd049ce9c3e50a958ed3e127eec8a3cd02e2b6c4e90ed380e4e114cba5f4dd11d6bff6e517cee586e123bfafa6d929b7d4b6d51c8cd797e12284fca7dd02f18fd8f508e9b4e8f10be5c7b0ef11ddecc0eb1dceb6e0e323c6dbf0df169bded1eb1c9483e1e72884ce81df02f8bca2fb05f4ceeaf90becf3faf517ddbe9aed1dd5e3aae920d1f5f2e726ca9b82e329c6adcae12762e3289001c8000601ce0114aa9ad1ed03fb82c7e10eb0f79fb9299684819d02beb0bad11da3bd9cb527d9b1f48d17aa99ea810f92cde4fb29f7dac6df0999aab2c723feb794ab28bb88b9cf188bf0afc322c1e5879b1292ccfd8f04e3b48b971fc8c0ecfb29feb5c4d319cf9dbac71e8beedfeb0ddcd6d5df1892cbadb707e3b3a3ab2ae08c8a951ab0f4808924e6e8d7e114b7d0cdd518f4a1f2f908c589e8ed12fafec0c502cbe6b6b925c8bf9da31599a793971fcf9beaef0fa083e0e30788b7dbdd21edc4bdc119d5f8b8bb2761f628890302008901cc00060401040303031dbde2acad2089dd9ac125a1d2f6e927edcde4fd08d69fb6f10ba29aa58510ba9081ad13868aefc114ac88a6cb16f88394df1c8ff8f1871edbf3df9b2bd7da85ff0290c09fa307a8b5fbcb09f4b0e9df0288d49b8704d4cf899b09ecc4e5c30cb8bfd3d719b4a5fabb1c80a0e8cf219896c4f723e491b38b258a8eea9527d689d8a95aeadfe103a6e5cdf510a2cbf4d912eec6e2ed1886bcbf951ad2b7ada91bf8b4e4b31ec4afd2c723dca5aeef26a8a09d8327ce9dd48d2a9a98c2a12bc095f9ab275dec27cf01cb000604e701209e87818b268cf88d9705c7d7d3af0bb6c8dfbb28e0fe9bf702acecd6830e8aceee9b13f9bffaa716f0f8c0ad1cdfe9ccb928bdcbe4d10289ba9edd1fb3efdb9925a2e0e7a504ddc0adbd0accb1b9c90496dbbef10a85cccafd15e3aee3951bd29fefa10cd9d2d9dd12c8c3e5e91ea6a5fe812495978a8d278ccfd09358be8a9f0cb6a0a2b712a591aec303acc498ff099bb5a58b14f997bda31ae888c9af1ddfc18fb523ceb29bc1038991e1d908f882ede50befbbb3eb11deacbff714d5e585fd275d8827c803020089040317e39fdb852a88d789a92280f99cc107d3e481b509e9dfd6891c8f9784ad1487b997c526acf0c5e91996a5f8a32bbbdda6c723b3ffb9df0986ea9ed30b9ce5f3a71dc29da1cb15babfb4e327dff6e3871bfcb2b2df01cf9d97d3269a8bf49b0becf6d98f0e82f2ade320a8a9dc8718a0cbef9f2ac6839dc31dafb8cffd0382a3b4f127cd9291b90d9ffcf6ad0fb5f8cb8121dbaff9a519d3d28cbd2bf989bae11ee2beed9b04b5a9d28f298098aed70ed38393cb01bcb8c68513e1eff4a906cba5a6e3275b9827b30302008920c2dfc2e71cb5c1f6e3149b86dedb108de992d728cdebd7a324c0ce8b9f1ca692f3971898f5a7931692a6c191128588f58d09eacddd8505ddb091811e9db2d5cd1a909589c911f5d9f1c10de8bca5bd01b1b4bde52aa6adb2c1228bf29ab91dfed4ceb509bcc0d2a105afa3869d2a96feaef52689e0e2f1248391fcef1ff5f4b0eb17dbb998e313ce9bccdf2c8e9e91ab288180c5a71fe6c5ad9f1bd9a7e19b19d2d8fb9915c5bbaf950dab80978d099de2cb89079793e5870389f699830183a7b3812759b9279e03020089030358a81cf6008204030303030350d91cdd0082040304fb005b0101000100
      (by decide) ⟨1013, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block114 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],1825,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block113 (.nil))
      47 1892 0x1481d6caa301c486ce8f02b392bda715dfeea8d30580b68aef18ad91f69b199c9de5b306decde99f23aa91d2d510ecc1d6c111dbcdc5d92588a9b18514a8f193a101eba1978d02daad86a5168788f1d11c90dbfbf909d38bffe50ac297eefd1deef3daa90d8fbbbcc520bc97a7f121aba397890eedd39af505ceeb9ceb18fbc7889719ead2f7af07ad82fb9b1cb7f6c4f709faa6c8e30ae9b2b7fb1e968ea3a714f7a6a59d02b9d6a98903a8e298a116d5be83cd0db6d685c320e3b1f0ef17c4c9f2e5277efc2ae601c80008088d0126969ab3df12e9e4b3bb12dab8899325f7c1df8f12acb38a9b25c9bce09725ba90b5ef128ddab5cb08b7bfb5b91bd4c98bb51bc59ce18d0898e6e0e91b9797e29507eae1e1f107dbb5b7c91af8bf8dc51a8d88e5ad06e0d2e58906d1a6bae119eeb090dd06a3a1bbe919c0ab91e519b0fee7bd0684c8e79922f7edbda70fcbb7bd830fbc8b92db22d994e8d70f8e8693e322ab8fe9df229be3bfb70eefadbf93059992bf8118b69c94fd18a6efead504fab9eab121eddec0bf0ec1a8c09b04eb8dc089277af62ab101c8000704f00181acc3f52484d7e78905b280da8109b5abfd951dc684acf921c9afd08d02f6d8c38506fa83e69908fbd9b7e30cff84daf71585dba19f198986c4b306c0b1a0e70ac3dcc3fb12cab38aa316cddeadb701c9e0f2ef05cd8c96830dd3e2dcab11d78dffbf25e7e6afa30391e3ff870b98bac5af0f9be5e8c3119dbbba8d15a0e6dda11da7bda3c921aae8c6dd0ee293a39112e5bec6a51aec958ccd1eefc0afe120f19681ab24f4c1a4bf06a1ea97b70aa595bacb0ca6eb8c9510aa96afa912abec80f3277a912aa901c7000606d60124b9baaef346f8f2df06b4ad9bb709ab87afe317fcca95bf1af3a4a9eb20e0d8d2c323d7b2e6ef2592dff18501a09eb4f1078dd2ddc90a84acf1f518d5efd7d11bccc9ebfd21b9fe94d524b0d8a98126c5aaf5a902d2e9b99508c09de1ed0bb6f7f6991a88badbf51cff94f0a122ecc998f925e3a3ada535b4e6fb03ac8efba70999c3a3ff0c909db8ab1ae1e09e871dd8bab2b323c5eedb8b26bcc8efb7018edaa98d0485b4bdb909f2e8e6910ce9c2fabd0ea4f084d3119bca98ff12d6f7a3952778fc2aa00302008901ca000604010403030310f4a7828903b4e09aed10adcc838502ee859be90fa09684fd01e0cf9de10ed9bb85f90199f49edd22b28aa1df14f2c3bac321ebafa2db14abe8bbbf20ddf9a4d3139eb2bdb720979ea5cf12d7d7beb31db5d7aabb0ff690c39f1ceefcabb70fafb5c49b1be1c6adaf0ea1ffc6931b9aebaeab0ddba4c78f06fbc193c121b3f3e2f506b4e694bd20ed98e3f105a7b096b51fdfe2e5e904e0d597b11f9987e6e518b9a4b3970af9ddcbfb17f2c9b4930ab382ccf703d39f99a91e8bd1e8dd17abeeb58f2771fc29d401cc000601cd0120d8dbaecb0982d7e0d701fe93f2ef12cfd3d2fb15988bd7b725e9cbb7c31ee587c9db078f83fbe723cbc5c2ed0bf5c1f4f904f0fe879115c2bde79d188af5ebd934f29de521d7f1ddfd0a81ee90890189d6bdb111db969dbd0ad6d2afd51ba8928fe11df0ca949d069ac6c6a927bdc686c10fe7c2b8cd03fcc0d1d314ce80b1df0dc9bcc3f71e9afca48320e3b4a8bf098db0dacb0288ecece312daacccef06efaae5f517c0eac68110bca6d899218de6b8a515a2e4d1ab25f4a4b1b71a89a2cabd276fc629bb0302008901cb00050101030ad189f4a111a2c584db026bf129830303008903031a97a393db0dc0efeaa71dbabcaebf10e489858b2480eee48717aabbbad327a487feeb1acdd4d5b714a2bb80dd07cc87d7a917c5d49bc10aefa0f28d1e8c86d18911b5d3a7d521af9febed14d8ecc2b908b8eadae12588eac8ad0bdc83f5c528ac83e39112a2b6ab8d05cc8381d915c5cfc5f108ef9c9cbd02c482c7e31f9482b5af05e79be2c722b79bd0930cadce988f28fdce85db0fd0e7b2f302fab489bf25f5cdcbe5199f9aa2b12998e6e6c91cc2b3bd95169799e8bb09c0e6bf870395cceaad276b9e28fb0302008904031ba1b5adaf0894b8d3eb0bc0ceb28321f9e0e9df15c58fcccb02b892f38705e4a8d19f1c9dbb88fb27ba84a4e914ad87cba517d99da9bd04cca0cff921dddec4850ed0e1eac111fcf7c8d928b68a80b516a59382bd039896a8f906c4ac87911cfdbebeed10c8eda1d92781ffd9b56886a6ad17a198de8922bde1f9f70fb0e5a0b312dcfafecb29968db6a71ce1bc999309d4bfbfcf0d80d59de723b9e7d5c30590a1e0911bc9b497ed1ef5c9f6850be8cd9cc1178596b8af03f899deeb0f94e2fad92769ee28eb0302008908ade79fb505a3cc829928e592d69125daf7b8f516a7efa6e9139dd489cd0d899dcf9509ff82b1f91da4f3aac31a9ad88da71486a1d2ef10fc86b5d301c8fea3c72894e094db2280a9daa31ef68ebd871dbd8eb2af1ab2f39593149ebcdadb1194a1bdbf01e199abb328acfb9cc72298c4e28f1f8ea9c4f308de9daf8d05d48291f12995c8e5e9268badc8cd16d8a5b6c113ce8a99a50db9d3deed0aafb8c1d11dd5a9ba9b1acb8e9cff14b6d7e2c711acbcc5ab24d2adbdf521c892a0d90b98868af327698328e40302008904fb005b0101000100
      (by decide) ⟨912, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block115 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],1619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block114 (.nil))
      47 1901 0x3030feac8a2e120c4c2d1b520b994e2cd0fd3ecc59120978b96950fb1e2f8d90fa6b589f12080afb8c517cddba9e706e8b38cab06dd859dc317b6ffcc9706bafbd18b1794f5ffdf1789c890f706a49ff3bb05d4deebe316aed99ab716a3ababcf05be838e931681a1df97059bf9c1db0590cbd2f315eac681c70db7f1f2e91e91eca1bd1e86beb2d50da19695991de4b4e69d0cff8cc8e10cf3ded9f91dcdd988cd159b84f9ef04b5dcdcb304aaaeedcb1584a99c9f0cd1d58dc11dabcfbc9514f8fbadb72701a2e72dbe0302008908f1d9e98f1c9285ddeb2183ccfe8312d4e8a9bf0e899295ab21a9be8a8704cbf4e0ff17eca0d5db21bcb6d089138dd1fbc517ff999bdd09d0b4c7990584deb38518a58aa7e11d96d1c7f90ee7ecf3b50fb3cf8bbd0184eab6f905f6b1d7911996ddcbed14cb87b7d9069ca2e3950b8dea83ad1eae95f88906af9ba99719cfc79df31ec18ebe8b1092a9e9c70bc6d3d5b31ee6ffca8f0289b6a18715a9e295e31ef9f8909110cb93bbcd15bcdadbe5078df687a110de8c81cf02afa7ad8b0bffbda7b92701a19c2db40398000601ce0114cabfadfd0fd4c5ef9105e8d2f1b972d9b2cd0ac3b0b3a105cdb6f4b51dfffab1cd198a80f2e116cf8493ab11d98ad4bf07ed97d6e702f79e97fb0cc7f598cf07d1fbd9e32084bf96fb1b8ec5d88f1ad88dde8715e2949f9b0bf6a1a1c30780a7e2d710d0fee3ab0bdb85a4bf01ef92a6e71f97cfa2eb1cdcd2c3b517e6d984c90dfae686f10984ecc88512d5c3c8d90ddfca89ed03f3d78c95219c9488991ee197a8e319eb9de9f70fffaaec9f0b89b1adb308ceb4cdfd03d8bb8f91019dbeafdb27019be92cff01c8000801d1010dc983a5a102d0edf1850f9ed5bddd04a6c089c112c9f9eed507d1e4bab9149fcc879109a7b6d2f503ebabf8e71bb1a8f9db05c0fe91a31d86fb929708eca2c29b20b29fc38f0ac1f4dad72287f1dbcb12ee8fd58307f5faa0e714c3e1edbf09cbccb9a317ef869eb70cf6f0ea9b19c4d8b6f30eccc382d70990b8a8c920d6b5a9bd0ae68ac18522ac87c1f90e91aef1fd039999bde10fe7818ab904eeebd69d21f0f3b19f16f8ddfd830188b394cb18ceb095bf1392a5bbb1089a90879502de85ad87270197fb2cea01c9000708a301060101030b88eac7ab03d8a3c2b902018fe72c8f03030089030303030497e5adb715b0f0d39313d6df8eeb63c2a4e70ec8aac1f31fe1b5e7cf1e87a4a3a70b9487b9a301dab984a112f3c4a9fd1199b2e5d522b2be8bb10c8afe98dd1da489beb91bc9f7fa9108d6db908d20ec88c1d50df8ebd7d10c9eda93a91db7e5b9850790a5c6b118a9b0ec8d16cf9fa7e503dc82bde11eaedc98bf0bbbbfaebb09e1adea931afab98fef04d2f99d9b15ec84c2f71491f2fecf019ed694cb1bf1afefa908fe9385a507a481c0fd18bd8ce6d90f83beb1d7209cc9d7b316e2fba2b127018c9b2be901e10005039701ff8cde9d17f9ecf9e11bd397a3f90bb1e1b2cd02c38095d116bde0b1951a978adbad09f5d4ea8101e4f9f1ab15dfda8cef19b984b7870997cec5db28eda8df14a3cdc4a317fcf7eebb07dbc1fd8f21cceaa4b711abb4b38b1584dedda304e3a8ebf72090dddbeb0fefa7eabf13c8d294d703a79ca3ab1fb2d7b7c50f91a1c69912eacbf0b102c995ff851df6caeef90dd594fdcd11aebfa7e5018d89b6b91d98c4cad30cf78ed9a710d0b983bf2f8392931cbabea6ad0c9988b5810488adbcab27018ba02bdf030200890ee9fc888b05c1a4a897179bf8f2af0df3a192bb03d3eebcf71ed79ae7830c85eba79b02dd93c7a722b4ebe1ad198c9481b906bae4c1d121be90ebdd179ede96990df686b6a51fd0db80bd16a883a0c972c2fff11bf5efa9fd09a4bfea9524a7ec94a11a88b9bedd10dfe1dee922bab6a9811991dec98d14bdb2d9930b94daf99f1cefafc3b713c6d7e3c309a7a58dff24aad1b88b11d9a1f8a308b0ca98af03dc9ea8b51edfcad2c10c8e9b92d902e5c3b2e522bd9bcceb1994c3ecf714c097fcfd270189af2bd503920006039e0122a0e4dd9314b6fcf2ff1dcee99d970fe581b38314aaf29d9f06c18ab38b0fd8f6dda301ef8ef38f0daff8fda524b1cd91d108ddfdbda91fdfd1d1d524a5c2bbf116bbdad1dd1fd3c6fbf511e9df91e108b9ddbc891fbbb1d0b503e7e1fc8d1ae9b690b91fafa6fad511c5bf90c11addabbad90cf3c3d0c518b4addadb0acac5f0c713e2b29adf05f8cab0cb0abebb9ae721c08faf9305ecbfdaeb1cee93ef9703c3c1faed1ac5968f9923dd82b9b115f39acf9d21b484d9b313ca9cef9f1f8b86f9b5270186e22bb003020089040317bba1eeb91aa3c0a5ed1ff3fd94d522dc9bcc890bea89e5bd0ed2a89cf114a2e58bd9178b83c38d0681bde0ff08e9dc98b30eba99879b11a2b7becf1fabcfd3d32293ee8b8702e980fe9f05d19fb5d308899fc1db0af1bdf98f10c1fae7f713aa999fab21b3b1b4af249bcfebe304f0e2defb07d98196af1bcae5aff11eb383e7a52483c0d68d01f0b591f10ff9cda6f512e1ebdea918b2a8cd911b9ac784c50a9181a2b70cf99fd9eb12c9dcc8d315b1fb808704a8b59df90790d3d5ad1b82b7eeef270185a22ba60302008903030403040303a2005b0101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block116 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block115 (.nil))
      48 1287 0x11f9dcc3c90bf3fdbfdd1debdad4d517e5fbd0e917ccbbda9d11c6dcd6b105bb9eced91db8dae7bd0bb49dd79f05aebed3b317a69be8ab11a0bce4bf1186fcedf30b819dea871cf8fafeff16f39bfb931cacbb9b9b16a6dc97af0a9b9e8fd70495bf8beb03fbff959f1bf9bbae830fedfda6ab09e89ea2bf15e6fcaef10fe19dab8503d5dfa3ad1bd39bbc911bb9dbc5c515b3fcc1d909a8beba8103a2dfb6950fa1bdc2c7099bdebedb1b93bbd3d3158ddccfe703899fbfc91b86dbd8ad09829ec88f2701cac6308601c9000601cf011ca698c7ab1abcb780b716e8f3f2cf14ff92abdb0beeaac9970a84c982a306b185f4bb04c7a4adc703d2b3ca8d01e8d283991cc7f489b11ade92c2bd11cdaadff90fe3c999850c90868b9d0aa6a4c4a90f90b3f7d10da6d2b0dd09d38fa2f507e9addc811d8bab8dbd1ba1c9c6c917ce86b8e115e4a4f1ed14efb48eb31385d2c7bf0fb28fb9d70dc8adf2e304b7c6909f02cde4c9ab1dad86cfc31bc3a588cf1aceb4a59518e4d2dea115918fd0b913a7ae89c512b2bda68b10c8dbdf970fd3eafbdd2701c58c2fe00302008901cd000605870113f9acb5c511a3d5a2c90bf8a6fcd109a2cfe9d51ad8cb96991882f4839d12d7c5dda51081eecaa91e889ac6c31bb2c3b3c71687958dcf13b1bdfad306858a9be703afb388eb1ce6b3eea31a90dcdba713c3c7dd8f10edf0ca930bc2c2a49b08eceb919f1aa2e6bde317cd8faae712a1e184ef0fcc89f1f31dd2b5ee8d1afcdedb9115d1b0b59912fbd9a29d05cfa5c3b102f9ceb0b51cb0cf95ed19daf882f108fef4f3db06a99de0df7defbae71d8ac7b39b0caec4a48509d8ed918917df998da32701c1932fbb0302008901cc0008058c011eeb86a5eb14e9bd89d90201b5e22ee70303008911cfd0c6c310f9dac8af0fcdeecc870ef7f8cdf30bcaaad78f0af4b4d8fb09c8c8dcd308f2d2debf08c7d7dfb507f1e1e1a106c5f5e4f905efffe6e502c2b1f08101ecbbf1ed40cff5c51fdbe6e8f116a8f382d915d2fd84c514a791889d13d19b8a8910a3cd93a50fcdd795910ea1eb98e90dcbf59ad50da0fa9bcb0ccb849db70b9f98a18f0ac9a2a2fb079bd4ac9706c5deae830599f2b1db04c3fcb3c7049981b4bd03c38bb6a902979fba8101c1a9bbed0196aebce340b8becf15bdbfc52701b3d32ed0030200890db4c6a6d904fde4ce9d14919c8bf50bdabab3b901c9cce7dd1993e5fdf108a6a2ccf91ff0bbe38d1bd58af6ef139ea99eb302b0e5edbb19faff83cf0fea91b7f307b3afdfb716c6e79d8f0e9085c4d3189599a8cb0fdeb7d08f1ef1ef8de716bb8db5ab0caa9fe9cf03f3be91931386f5ceeb0ad093f6af06b4e38a911dfefca0a50d91b8efad04dad796f11acae4b9e5129482e1a901a6bfb0b118f0d8c6c514d5a7daa70c9ec681eb1bb1fdbfc312fb9be7870edfeafae906a989a2ad028dd8b68f2701b2bf2ec403a7000c01d50105e7c2839f1dddbaecdb0ca8eaff9303cec388af19abbcf6fb10d19580971fece5f2ef1792bdfc8b12e5aa80d90a8b8289f519a6d2fccd10ccab85e905d98494951dcefcfdd10c9aad908903c08599a50c90d99bad03b6b1a4c912d28297a109f7daa0bd1fd4d48f8916faac98a505c5dcaadd1dbbd59499198ec198e710b499a2831fcfea94db16f5c29df70c829baca303a7f3b5bf12c3c4a89709e99cb1b305bc88b6811db2819fbd0bfdb1b1f503a389bb911fc6969fff16ebeea99b12bedaade92701abe42e8b0302008903030301d0000504010303040304005d0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block117 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],1259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block116 (.nil))
      47 313 0x30100050e01478e339a0400081801030349f032ec0082030303034ac532dd00820413000516014d8a32b1008203034deb32a20082040f000701de0153ea31a300820303040313acdacf9b0cb4a2c4e71bf7a7daff14feefd0cb0fd8ccc7c708e094bd9318a399d3ab11aae1c8f71cc8c0999d15d0888ee907df97fa8166dfefcd18f4b291c911fbfa8795048b89f2ad1ac6c792f911cc9682a10ad3ddf7ed1a96e38e85139eab83d10df887facd06ffcff09916c2d586b10fca9cfbfd1ae7fbcca313efc3c1ef05fed3ad871cba90cdd31793edc4cf109bb5ba9b02aac5a5b318e682c5ff06cfebeba51d8ba98bf10f9ab8f78908a280ecd513bfdfbcfb0cc7a7b2c717e58682ed2701d3ba30c603020089030303030403030316debfe1af1bc1de8ae50201ccc1309303030089040301f4005b0101000100
      (by decide) ⟨629, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block118 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,true⟩],1069,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block117 (.nil))
      48 86 0x400064401081401040304030400080e010608010301000908010534018204020007160139d834eb008203033c8334ca00820303030304030303030340b834880082030342c433e8008226005d0101000100
      (by decide) ⟨534, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block119 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,false⟩],655,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block118 (.nil))
      42 91 0x40303d9b0eb9f019de5ceb5020685857bb20303008916000a78010403030301a1d780b909f9a586d30206ded578d703030089000003031c000854010a180105010103040200100a0182030303002a2a0103030200290101000100
      (by decide) ⟨327, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block120 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block119 (.nil))
      37 134 0x3030194e00188b10082030301c2d60187d100821400092401061e01120601080c01072b0103030303060000000309000550010784db83cf06c99b90f50204caea0180901100062d0103030403060008d4cefcdb0104e5da7fc10304008900000bf3f1c9dd08a8e5fadf020597857ea503030089000004030303030304033500470101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block121 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,false⟩],227,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block106 (.cons rankEightThird13component_62Block120 (.nil)))
      26 180 0x303020005250105600127f8a933c900820700082b010631011fcc16fd008204070005019c0104030403030323b7b51e890082000000001100084a0128f515f10082030700050c012cae14c10082060006060104030600030500080601072c01028a86b791cd58d7bd85ef02738ca302ca9212000c2d0135a00ea10082040306000403030304d0f9d9b183059edd9792c10278e98b02c6d0030300892500061101030337d20cca00820303060b00320101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block122 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨73,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block102 (.cons rankEightThird13component_62Block101 (.cons rankEightThird13component_62Block100 (.cons rankEightThird13component_62Block121 (.nil)))))
      27 155 0x55901080101084501e7fcba9b01cda9be89020193dda172d5100012220112b1f3f68323f7f294e10275f1a66af710001432010e22016fccc380eb4bc4aaead902569a995e9d030300891400071001065401820402000b0a01060401060003030182f3d6ad01298c896ad8030400890000001600070601030303030007100137fd0401000003030403070000000303249904011400350101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block123 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block89 (.cons rankEightThird13component_62Block3 (.cons rankEightThird13component_62Block2 (.cons rankEightThird13component_62Block1 (.cons rankEightThird13component_62Block63 (.cons rankEightThird13component_62Block62 (.nil)))))))
      24 225 0x606010501860182019ecff9ed0187f2f1b3020aaab42b801100053501b2ada0bb018ebcd3cd0209effb2aa30303008954bdc5ff0109a0c62a851d000522019a8de7b733afa2bd0208d6f328f60e00052301a8a2fbe70108b58828db0304008901ebb1c3e501f4c0fdbf020894cb28a60303008901a497bc9301dce2faf90207cfa4288c0303008900000039001d78010a5401238b97c5b0d48b20819fdef9c7f902756e6a0303008916000a280160b0caf1c36ce5ecd081023ae8804fa91196030300891600080a01040100050a010606010303050003030507001c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block124 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨71,2,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 531 0x1bbcc6d29f2f9aabb7f5027e8ad871fa0303008913de9ff9ed2cd09ec58f027781dc70ec24000602c001f2f7f1058ba6a7fb0270bb956edb0e000502d401fe85fbc704ffacd3ed026abee96dd90303008909f4a8e18b03a6e2f5d9025bb2f26bde0303008910f3f288e505d1a682f7024eebb465d0030300890bccb3b4a916f1f0b58302498ae864880303008914a0bfa5a32ce6a8fea10244f0b4615e00050298012e9ee0b0910fb4f5badb023faaae619203030089369fac95ef3890cda3e5023aa6925de9240005280187e5b2bd29b3b5d7ff0237a9f45d9903030089039184b5b7278bead8fd0233a0c55bb3230005640182cfb08903abc59083023097d859da0303008911a6a1f18d18e5959ecf022db39758cf030300892be088b08734d0ec81ed022aadcd57890303008932a0d1cff910e09b9ad30228bdfc55cd030300892fe7b2decf0ff7e69fc50225f8b45590030300890a85ea86a529b2e1f3f70223caba52ef7300057801a1e98a9b188eacfca90222bfde52b8030300890de5e8f89f17cfd7cbd50221bacd51cc030300890ec299eead2af1c796cf021f9eb95197030300892daba5a5d93594cafeb3021bf08f4eec030300891ececa9b8530a0acd0970219f4cf4cd8030300890698a385c9288e9fc98302199ddc4c81030300890fedbd87bf18a7c8fbb50218cac74bd70303008918b3abdfa32e97a2bca10217c6f34b8303030089019f00570101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block125 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨71,2,true⟩],571,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 86 0x8540106260109d506b30082030309ad06ae0c0006120108e706a90082030308a5069f0c00081a01040304030303079606890082030306f906800082041500050b0106b805f500820600070101030100590101000100
      (by decide) ⟨285, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block126 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨71,2,true⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block125 (.nil))
      47 117 0x30301df9b09c10700072501e2ba09900082030700060d01e4ef08d1008204030800050b0197c8089d040006220101e7ff088d0500063501030301e6a507d700820403030351b407c0008213000701010317f0079700820303138106fd0082030310eb06f500820303040304031d005b0101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block127 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨71,2,true⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block126 (.nil))
      47 120 0x3032bd5299e008203033dbd28e1008203034dc528a70082030352c026fd00820303618a20c20082030369b71db100823000050101061e019f9b11bb040006290101b4b80ed100820700060401071801ceac0bba00820600050d01d5d80ae3008204030303030301dbf509fa0082040315005b0101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_62Block128 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨59,2,true⟩],167,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 508 0x6d2c3c2e50fb1f5c6970241dfb86ad31000053c01afeac08f25bce1cac5023daba368e40f000501b401fbcfa89102d3efe2db023ad0a167810f0005038801a3e8fad710cd8283bd0236f8e566b80303008921fa84dbdd25d5bfd3df0233c3c26322000502a40102888da1e31b84ed95e10231fad1639a0303008905d180db870f86dfa3cd0230b9eb6298030300890993b0aec51db3a3c4d7022d9eab61d93800056401b1b29ef10190bbb4fb0228af955ef00f0005019801e0b0b2fd25f7ce9bbf0225c2fa5ca50f000501c001cdf4e8e108c4d1cdcb0224c58f5bbc0303008907cddea8a70fdafebdad0223ccd65b890303008913c2d6988b13d7a6b7f902228e825aa537000601d40106eb02fa00820403060020e88db393188eb8ebd1021fb3a458e30303008918f29aacf922d2f1c493021db98756fe030300891b8a94e6e323b09aace1021c8d8a55fc0303008922dd8ce5a50bc9d9ccb7021aeccf54fd0303008917c2cf86af1581f9b285021a87955483030300890bc49dcecd1e98f2cfaf0219a6ec53dc0303008919b4b6d0d722e8fafadd0218b3cb52e7030300890ed1e78fdb1f9db5e5890217f1ae529b030300891fc9c9ab9924f08198f30216f49251f6030300890aa1cb92e710cca2e0ed02158ef650c203030089030310f4e88fd512e881dfe70213c1d54e930303008901e800570101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block129 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block123 (.cons rankEightThird13component_62Block122 (.cons rankEightThird13component_62Block124 (.cons rankEightThird13component_62Block127 (.nil)))))
      21 432 0x30327aba9dff3e30d8eb8cad1a102088d029301af0303008903031b000802e60121dca1f18adf1dfca293aee90205e301f101a2030300890ab0d886e4ed09e4c2d9e8c508cc97ffeff5088082d2f3cd058397f2868504b782c589dd039ed7eb918d02d2c2be94e508b897c7a4a707ec829aa7ff06d3d7c0afaf0687c293b387038ad7b2c5bf02bec285c99701a697abd0c75a81fed49f04c796c8a39b03fb819ba6f302e2d6c1aea30296c194b1fb0bb195f2dfdf0ae580c5e3b709ccd5ebeae70980c0beeebf02ced688e2d50282c0dbe6ad6a9681eddd1e80d4f1b509b8d5b39f9908ecc086a2f107d495acaaa10787ffffadf95695c9a28f0a809ca5e70b899581c8c30abcffd4cc9b048b959ec0b103befff1c48909a4d4fad3cb270af80885079e0302008903030289000945018201000a430106b6cd26b5008226efd5d0b33380db8cd1020197f7c879b3030300891ccdc89e9b1cc7ccd8a9020185f0fb74a40303008931000f010105040103030500000004030303030300800403070017f3dd020014d7030317f3da04010003030bf9ee0403000003030403070003030eaaf7298a00823900250101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_62Block130 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_62Block129 (.cons rankEightThird13component_62Block128 (.nil)))
      27 299 0x10f5849fb9830bbddff29ba5021de603e201ef030300891700060601030305000303050005cbc4d5eaab01eec1c7a3b902118b02fe01cf1b000601dc017ec1c593016eee1b9f118403040d000601cb0103030388b05ab90082030305fa872dcc008205cfdb84930f86a886d1020184addc0181d30303008923c0ac80dd0beae4809f027295ec7aa53800051401e0d781810f8bfc85cb0269eb9278b50303008905c0b5a6ab0f819bbcd90263dfba75df030300891699dcc2c907b39eebc3025bdb9974f20303008909c8f4e1970398a6f5dd0254b6a470f40303008911e8ebe995138ed8a8a702508fd27094030300891f9e9ef6ff24e1c8b295024a9cd06dff030300890299d699e15df288cb0245e3dd6bf903030089018a002901010504010403050300060101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
end

theorem rankEightThird13component_62_closed : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThird13component_62Block130

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  change rawFangClosedBelow [(3, 3, false), (7, 1, true), (13, 2, true), (17, 2, true)] 53 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankEightThird13component_62_closed
