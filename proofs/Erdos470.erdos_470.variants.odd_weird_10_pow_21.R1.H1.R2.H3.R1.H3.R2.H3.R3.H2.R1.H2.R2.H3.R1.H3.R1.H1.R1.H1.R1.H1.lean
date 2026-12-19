import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1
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
  private theorem fangEightIntervalAt1321component_03Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1409,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2300 0xce52b89098614be81bcac9b09a7e9b2d9f506ea80bee489038da390f3a701eeaed6f8b17cede4b2ef38e0b9a2e12286d5c8870bacf1edad09f6a8b8af09a6fd908703a7b892e5038cff85ad01fe888ba373bded55000601b601bfa4cf03000901b601bff2f903000501b6018ce3e573b3af26bbe5218e81178aa30f000701b601bfcf02000501b6013ff92183210ce507001a01b601f501000505f601db02000cf92b9d098614de85ef908709b6b19b9ec906f4d7a585ad039290b3dfc301f1a3b8d2f57eb185a5ab39b999d6e522bbf5e7a30bbed1f7e10a85eb80eb09b5c3cfa303acceaaf90391ebefe1028195b3af54000a0fb601fbbe8b03000901ad01c8bfdd03000501ad018ebff974e7eb26f7f9218e8117aeaf0f000701ad01c58b02000601ad01dd2183210cf906001a01ad01da01000505f0010cff2ba3098609bae0ade6af06f7f1aa8fab0393cae4cce501f293a2e1a37eebcf94bd39d3e9e6b322cbf2d7850bc3fbc7d70a8abefcfd09b9f2af8503ae94feff0393a68fd702828ccc994b000a01b4018dc5dd03000901b401cb89fb03000601b40181ff759dfd2789ff218e8117b9990e000701b401c6dd02000501b40140fb2183200cff07001a01b401d301010000010700810ecf02000d832ba7098609bdd58fc0f306fa82d895ff0394c78595d101f2dde9c0977f92d5dec939e5c9f0e722d6c5f6f10bc7c1fcfb0a8dcca58909bce6eef103af99b7830394a2a4fb0282dc87b558000a01df0199cae903000901df01cce68f03000601df01ae8375c289279683218e8117c0b50e000701df01c7e902000601df018f2183200d8306001a01df01ce01020000050b0404250c2c01032b020312010402100000000e050e0703301202010101012e02100104010102142e000b04b801852ba9098609bf8fc0ae9506fb8baf99a903958595ba8701f3838cefd17fa69983cf39eeb9f68122dbefc6e70bc9a597cd0a8f92f98f09bea18ee703afdbd3850394e0afcd028383e5834a00090af601279fcdaf04000901b001cdd49903000501b0018fc48575d48f279c85218e8117c4830f000701b001c8af02000501b00141992183200d8507001a01b001cb01000505df01af02000d9d2bc1098609d0cc8acdad0787f3c3c1a1039aeed8ef8f01f6c2b5a989018190c0c0973ad8fab4b9239be385ef0bdecbd7a50aa1e2e9d709cfdc8def03b5f6a39d039ac9afa50286e0c8ab77b7c3e553000501ad01c4d3bd03000901ad01d7fd9103000601ad01cc9d77acd727e49d218e8117efab0e000701ad01cef702000601ad01912183200d9d06001a01ad01ae010006078301a12bc5098609d3c0eca7f1078a84f1c7f5039beaf9b7fb01f78cfc87fd0181b7c78aa33aeadabeed23a6b6a5db0be2928cc90aa4f091e309d2d0cddb03b6fadba1039bc5c4c90287b083c777dbd3894f000501db01d080c103000901db01d9d902000604ac0191f8a177d0e327f0a1218e8117f6c70f000801db018301000601db01a52183200da106001a01db01a901010000210a160718181601011d120111010614000514011f0a2b1503060c01031a1d0c020302011011000a0aaa010da32bc7098609d4fb9d9593078b8dc8cb9f039ca989dcb101f7b29fb7b70181cb8aafa93af3cac48723abdff5d10be3f5a79b0aa6b6e5e909d48aedd103b7bcf7a3039c83cf9b0287d7e19577eddadb50000501a701d5d78303000901a701dac7af03000601a7018ea377e2e927f6a3218e8117fa950e000701a701d0c902000601a701af2183200da306001a01a701a7010006059c01ad2bd109860790b8fbdbf1039edfdb92bf01f8ecd0a4d90182acdae8c73b9ffade8923c6b0859f0bece5acb50aae988a8709dbae8d9f03ba8883ad039eba84b502899eb59b78c880f544abc1d525f287cd51000901aa01b0fb8903000501aa0192fcad78bd872894ad218e81188c9b0f000701aa01d3a702000501aa0142e121831f0dad07001a01aa019b010100000e8f02000db92bdd09860796ed85efed03a1d4bced8301facca4c1b50183a1eec6eb3bd59afda523e6a9e4e30bf7b8cca10ab7c082ab09e48bcce303bd95abb903a1aec4a1028b8ce6ef79b4aee153000501aa01948ed903000901aa01b5e6a503000601aa0180b979a9ab28b8b9218e8118a1ef0e000701aa01d6cb02000601aa019d21831f0db906001a01aa018e010200000e8d02000dbb2bdf09860797f5dcf39703a292cd91b901faf1c7f0ef0183b5b1ebf13bde8b82bf23ebd3b4d90bf99be6f30ab986d6b109e5c5ecd903bdd7c7bb03a1eccef3028bb4c4bd79c6b6b353000501a10199e59b03000901a101b6cdbf03000501a1019496bb79bbb128bebb218e8118a5bd0f000701a101d79102000601a101a721831f0dbb06001a01a1018c01000504fb010dc52be9098603a4c99ec7c701fcabf8de9101849782a58f3c8abb9cc12486a3c4a70c828bec8d0ac0e7facf09ece98ca703c0a2d3c503a4a3848d01fc9582bb7aa0dccd44000501a201b695e503000901a201bad1c103000601a20184c57a95cf28dcc5218e8118b7c30e000701a201d9ef02000501a20143d921831e0dc507001901a2010e8101010000000dcd2bf1098603a6c1dfd99f01fdc1869bf90184e58fb9a73cadfbb1a9249bca83ff0c8998d6d50ac782cae709f2d28bff03c2abc3cd03a69baed5028e9a8efb47000a019f01ccefed030009019f01bdeea9030005019f0195dccd7adde728f4cd218e8118c5fb0f0007019f01c0ed020009019f011e0dcd03001a019f01f9010100000df302000dd32bf7098601feb0f0aaa701859fd9a8b93cc8cbc0f724abc6f3e10c8ec2a6cb0acbd6c6f909f780ebe103c3f297d303a7d5cecb028f91a7e543000a019901ddf3b3030009019901c0a3f70300060199019ed37b93f92986d3218e8118d0e50e0007019901c2b30200090199011d0dd303001a019901f2010200000ded02000dd92bfd09860185daa397cb3ce39bd0c524bbc3e3c30c93ebf6c10ad0aac38b09fbafcbc303c5b8ebd903a98feec1029088c0cf0192b8d5ed44abc1d526eef6f912d1d7dd09e1d2c305c2d9c502d4e7fb0196e0d97bca8b2998d9218e8118dbcf0da6ed06cfcd03c3f901e795798b378521831c0dd90b810aa90983038101e701a5694d372321150f0b07050301130dec0102019c00370101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1409,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block0 (.nil))
      27 2257 0x2102012a1413060202020318100302050a0a01021400000001010201180807211502011817010c04030101010102162f00070aaf01010700810000000c972abb098620c1e5efebaf13c189f6a6e908ef84c1b4c706c0adfce2a302faac95e6ed01e380f3bddb76f4a48e853686a7d7eb20b6fe9b8d0ae7d4deaf09b9e4eac508ee9db38d0393a1ce9702fa89e6af01f1fac8c15e000501bc014bcee1a324d4c1a508000901bc019eadf303000601bc01899771cda924d197218e8115fdc10e000701bc01aaa502000501bc013cf32183220c9707001a01bc01eb01000502f401df02000c9f2ac3098620d793bcadf713cdf28acee108f4ee84e9cf06c4d0d8efcb02fca4d6f8c501e49680fbc377c2b1a29d36a9e7ecd320cca4dae50aeee1c8f709bfffbadd08f486b2e50395aabe9f02fc8290f701f399bef90192b8d5ed4c80b6cb24eccbbd67000901b801a1e69b03000501b80186e19f71cda924e99f218e81168bf90f000701b801acbd02000601b8019b2183220c9f06001a01b801de01020000000ca32ac7098620e1eaa2cf9b13d4a694e2dd08f7e2e6c49306c6e286f69f02fda0f7c1b101e4e0c7dab777e9b7eca936bbc7f78720d6f7fad10af2a7fe9b09c38ce2e908f6faf2d10396aef6a302fcfea69b01f3e8fa956ee9f1db44abc1d524f8d0c969000901b501a3c2af03000601b5018da371cda924f5a3218e811693950e000701b501adc902000601b501af2183220ca306001a01b501d7010100000fcb02000cab2acf098613e18ea98ad508fdcca9f99b06cb84e383c702ff99b8d38901e5f5d5989f78b7c580c136df888bef20ec9ebaa90af9b4e8e309c9a7b38108fce3f2a90398b7e6ab02fef6d0e301f587f0cd6fb290a35e000501b50190dae103000901b501a6fad703000501b50187e5ab71cda9258dab218e8116a1cd0f000701b501afe102000601b501d72183210cab06001a01b501ca01000501b501c502000caf2ad3098613e7c2b39ed10980c18bd3df06cd96918a9b038095d99bf501e6c09bf79378decbcacd36f0e896a320f6f1da950afcfb9e8709ccb4db8d08ffd8b2950399bc9eaf02fff2e68701f5d7abe96fd69fc758000501b5019cdfed03000901b501a8d6eb03000501b5018891af71cda92599af218e8116a8e90f000701b501b0ed02000501b5013deb2183210caf07001a01b501c401000501b501af02000cbd2ae1098613fdf8d6e4c3098ad9e1d0cd06d4d2f2a1c10383c8cb9aef01e8c593c3a979e7a2cdf737aef8bad9219c9589cf0b89b1d8c509d7a3a7b70989f091cf039d8be2bd0383a5b0c501f7edbb8b70d4d58558000501b501c6f1d703000901b501aed9b103000601b501abbd71cda925c3bd218e8116c28b0e000701b501b4d702000601b501b12183210cbd06001a01b501ae01000504de01a902000cc12ae509861484ace0f8bf098dcec3ab9106d6e4a0a8950384c4ebe3db01e98fdaa29d7a8ea9988337c0d8c58d21a6e8a9bb0b8cf88de909dab0cfc3098ce4d1bb039e909ac10384a1c5e901f8bcf6a770f8e4a958000501dc01d2f6e303000901dc01b0b5c503000501dc0189d7c171cda925cfc1218e8116c9a70f000701dc01b5e302000601dc01c52183210cc106001a01dc01a801020000230118110d210301030119160203140210000000031d09013a021a12050d0a030c26000b069301c72aeb0986148dfaf096b90991fdd5f2f706d9fea5b2930385ff9cd0fd01e9ffc4b0cb7ac8f3879537dba8d4db21b6e5999d0b92a1dddf09df84cbd5099193b19d039fd6eec70385dbe5df01f9b48f9171aefb9f54000501cd01e4feb503000901cd01b2ffe303000601cd0199c771cda925e1c7218e8116d4910e000801cd01b501000601cd01e32183210cc706001a01cd019f01010000100e03031206061218181c140c0504041016000704c7010f9d02000cc92aed0986149194f5a0b70993b886e09906db86fcb5bd0386bdacf5b301eaa4e7e0857adcb6ac9b37e498d9f521bc8ee9930b9484f8b109e0cb9fdb0992cdd19303a0998ac9038699f0b101f9dbecdf71c182f159000501b501eb80fb03000901b501b3eded03000601b501afc971cda925e7c9218e8116d7df0e000701b501b7fb02000501b5013eed2183210cc907001a01b5019c01000501b5019702000ccd2af109861497c8ffb4b30996ace8badd06dd98aabc910387b9cdbe9f01eaefaebef97b83bcf6a737f5f8e4a921c6e288ff0b97cbadd509e3d8c7e70995c290ff03a19dc2cd03879685d501faaba7fb71e5929544abc1d525f7868760000901b501b5ca8103000501b5018adbcd71dae725f3cd218e8116defb0f000701b501b98702000601b501812183210ccd06001a01b5019601000501b5018f02000cd32af7098614a1978ed2ad099adbfb82c306e0b2afc68f0388f3feabc101ebdf98cda77bbe86e5b93890c8f3f721d6def8e10b9cf4fdcb09e8acc3f90999f0f0e103a2e496d30388d0a5cb01fba2c0e5729ba98b58000501dc01898dd903000901dc01b8949f03000601dc019dd37290f92685d3218e8116e9e50e000701dc01bad902000601dc019f2183210cd306001a01dc018e010200000f0918121704010131020f0403010e0000000a030301120718107a01054403020e26000a02eb010cd52af9098614a4b193dcab099c96abefe506e1bb86c9b90389b28ecff701ec84bbfce17bd1ca8abf3899b8f99121dc88c8d70b9ed8989d09e9f397ff099bab90d703a3a6b2d503898eb09d01fbca9eb372adb0dd55000501b2018f909f03000901b201b982a903000601b201b3d572a2ff268bd5218e8116edb30e000701b201bb9f02000601b201a92183210cd506001a01b2018b01000501b2010cdb2aff098614adffa2faa509a0c5beb7cb06e4d58bd3b7038aecbfbd9901ecf4a68b8f7c8c93f9d138b48988df21ec85b8b90ba481e89309eec79491099fd9f0b903a4ed86db038ac8d09301fcc1b79d72e3c7d344abc1d526a197f112d1d7dd09e1d2c305bbccc702d4e7fb018bf5db72d991269ddb218e8116f89d0da6ed06cfcd03bcf101e795798b3fc72183210cdb0b810aa90983038101e701a5694d372321150f0b07050301130f83010101af00310101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1409,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block1 (.nil))
      33 2899 0x11cf02000ba729cb09861e96e7c0c7bf128dd7d9f7d9089dbf91cdd70684c7f3a7f302df9585ef9d01d2d9b6dcab6eaeebf3b53295a5b4bb1e8ce39fbd0a84a18abf08e2f087f5089cdfb7bd02f6a5ada702def592bf01e0c9ceb1668a97ff4697b6f32283b2d5139283ab0a83acb504ee99c302de80bd7cb8a771cda92280a7218e8114b3b10186000701ba018bd502000601ba01c31efb220ba706001a01ba01ce010005068c01c502000bab29cf09861ea1bea6e8e312948be48bd508a0b3f3a89b0686d9a1aec702e091a6b88901d3a3fdbb9f6ed5f2bdc132a785beef1e97b6bfa90a87e7bfe308e5fdb081089fd3f7a902f7a9e5ab02dff1a7e301e19989cd66aea7a346b0a1c7228fb7e11398e69f0a86f2c104eff5d702defca97ce4ab71cda9228cab218e8114bacd0185000701e1018ce102000601e101d71efb220bab06001a01e101c40102000006010d020c1701180f06033b020604021000000003100d0e2f0330180b0104090c26000a15f2010bad29d109861ea6e9d9f9b51297a5e995d308a1eea495bd0687e1f8b1f102e0cfb6dcbf01d3c9a0ead96ee9b5e2c732aff5c4891e9ce08f9f0a89cadab508e7c4848708a18e979f02f7ec81ad02e0afb2b501e1c0e79b66c0aef546bcd6f12295baa7139c97d90a88d5c704f0e3e102dfba9f7cfaad71cda92292ad218e8114be9b0182000701b7018da702000601b701e11efb220bad06001a01b701bf01000605e401b329d709861eb6ebf3abab12a0f3f8b3cd08a69db6dda3068afbfdbbef02e289e7c9e101d4b98af9876fa3ffd1d932cac5d3d71eacdcff810a8ef4aaab08ec98809908a5bcf78102f9b2d5b302e1e9d2ab01e2b8808566f6c5eb46e1f6ef22a7c1f913a6ac870a8dfed904f3adff02e0f4817dbcb371cda922a4b3218e8114c9850181000702f5018ef901e79571c338ff1efb220bb30e001a01ba01b101010000119702000bbf29e309861ed6f0a68f9712b49096efc108aefbdbecef0691b087cfeb02e4fec9a4a501d698df95e3709993affd32ffe5f2f31eccd6dec50a99c7ca9708f5bff8bd08ae9ab6c502fcbffdbf02e4de929701e4a6b1d967e2f3d747acb6eb22cbd19d13bad4e30a98d0fd04f8c2bb02d4e7fb7ec0bf71cda922c8bf218e8114ded90da6ed06f4f303929d01f1ab798b39bb1efb220bbf01a0001a01bb019601020000118102000bc929ed09861ef1c9a5e2b112c492b0a1b708b69fd08f990696dbbae0bd02e7b59adab301d7d390838570fae3e99b33ac968cf51ee7a6ee930aa2b7cfb108fda19cdb08b5bdd69302ff8b89c902e794c7b101e5ed85df60000601b801eac1bd22e9ddfb13cbcc850aa1c09b04fce8ed13000501b801aec971cda922e6c9218e8114f0df0e000701b80194fb02000601b801ed1efb220bc906001901b801118002000608e101cb29ef09861ef6f4d8f38312c7acb5abb508b7da80fcbb0697e491e3e702e7f3aafee901d7f8b3b2bf718ea78ea133b586928f1eecd0be890aa49aea8308fee7f0e108b6f7f68902ffcda5cb02e7d2d28301e694e3ad56000501b80147f6f6e722efe0c113cefdbf0aa3a3a104fdd6f714000501b801c4cb71cda922eccb218e8114f4ad0e000701b80195c102000501b80139f71efb220bcb07001a01b801fb0100050ed0010bcf29f309861f81cbbf94a712cde0bfbfb108bacee2d6ff0699f5bfeabb02e8efcbc7d501d8c2fa91b371b5add8ad33c6e69cc31ef7a3ddf50aa7e19fa70981f598ed08b9ecb5f50380d1ddcf02e8cee7a701e6e49ec957000601bc018fe1bb22fbe5cd13d5e0b30aa6e9ad04ffb38b02d4e7fb7ff0cf71cda922f8cf218e8114fbc926000701bd0196cd02000601bd018b1efb220bcf06001a01bd01f301010300070bdb010bd129f509861f86f6f2a4f912d0fac4c9af08bc8993c4a1069afe96ede502e9addbec8b01d8e89dc0ed71c8f0fdb333cfd6a1dd1efccdadeb0aa9c4b9f90983bbecf308bba6d5eb038193f9d102e98cf1f901e78bfc9757000601bc019c96e52381e89313d991ed0aa8ccb30580a19513000601bc0186d171cda922fed1218e8114ff970e000701bc01979302000601bc01951efb220bd106001a01bc01ef01000505ed01e702000bd529f909861f91cdd8c69d12d7aeceddab08befdf59ee5069d8fc4f4b902eaa9fcb4f701d9b2e49fe171eff7c7bf33e1b6ac911f87a0cdd70aad8aef9d0986c994ff08be9b95d7038298b1d502ea89879d01e7dbb7b35a000601bc01b581b9238ded9f13dff4e10aac92bf0581fda913000601bc01b2d571cda9238ad5218e811586b30e000701bc01989f02000601bc01a91efb220bd506001a01bc01e601000501bc01db02000bdb29ff09861fa1cff1f89312e0fcddfba508c3ad87e6cb06a0a9c9feb702ebe4ada29901daa2ceae8f72aac1b6d133fc86bbdf1f979dbdb90ab2b4bf93098b9d919108c2c9f5b90383df85db02ebc3a79301e8d2d09d5a000501bc0148daa1b7239ff4f113ea898f0ab1bbd10584c7c714000501bc0180f4db71cda9239cdb218e8115919d0f000701bc0199f102000501bc013ac71efb220bdb07001a01bc01da0102000010c302000be72a8b09861fc1d4a4dbff12f498fcb79908cc8bacf69706a6ddd492b302eed98efcdd01dc82a2caeb739fd594f534b1a6dafb1fb7979cfd0abd87deff0994c589b508cba7b4fd0386ecade702eeb7e6ff01eac181f160000601b901a4e1b323c4849513feb1eb0abc8df50589dc8313000501b90181f8e771cda923c0e7218e8115a6f10f000701b9019d9502000601b901832183220be706001a01b901c201000502f5010bf32a9709861fe1d8d7bfeb1387b59af38d08d4e9d285e306ad91dea6af02f1cdf0d7a101dde1f6e7c77494e8f39934e6c6fa971fd790fcc10ac7dafeeb099ded81d908d484f4c10389f9d5f302f1aca6eb01ecafb3c557000501bc0149efa1af23e893b91492dac70ac6e099058ef0bf14000501bc0182fcf371cda923e4f3218e8115bcc50f000701bc01a0b902000601bc01bf2183220bf306001a01bc01ab01010000109d02000bfb2a9f09861ff786a482b313949daf9b8508dad395baeb06b1b4bab3d702f3c6b1e8f901def784a5af74e2f687b1358a878eff1fecb7bc990acee7e9b309a487d1f108d9edf499038c82c5fb02f3a4d1b301edcea9fd60000601b901a0f6d724809dd114a0a0af0acdecb10592a8e713000501b90183d4fb71cda923fcfb218e8115cafd0f000701b901a2d102000501b9013be72183220bfb07001a01b9019c01020000000c872aab098620978ad6e69f13a7b9cdd6f908e3b1bacab706b7e8c4c7d302f6bb93c3bd01e0d6d8c28b75d889e5d535bfa7ae9b208cb19bdd0ad9bb899f09adafca9508e2cbb3dd038f8fee8702f699919f01efbcdbd15d000501bc014aebb6d324a4acf514b4c98b0ad8bed50597bda314000501bc0184d98771cda924a187218e8115e0d10f000701bc01a5f502000601bc01a32183220c8706001901bc011087010100000ffd02000c8d2ab1098620a78cf0989513b187dcf4f308e7e0cd929d06bb82c9d1d102f7f5c4b0df01e1c6c2d0b97692d3d4e735d9f7bde9209cae8bbf0adee4d99509b283c6a708e6fa93bf0390d6c28d02f7d3b19501f0b3f4bb61000601bd0190d6d124b6b4c707000901bd019a87c103000601bd019b8d71cda924b38d218e8115ebbb0e000701bd01a7c702000601bd01c12183220c8d06001a01bd01fc0102000001070081000c912ab5098620b1e3d6b9b913b7bbe788ef08ead5aeece106bd93f7d8a502f8f1e4f9cb01e29189afad76b9da9ef335ebd7c89d20a781abab0ae2ab8eb909b590eeb308e9eed3ab0391dafa9102f8cfc6b901f183afd70192b8d5ed4ba9c1a524c2b9d312d1d7dd09e1d2c3059be3d502d4e7fb0185c79171cda924bf91218e8115f2d70da6ed06cfcd03a8d301e795798b3cd52183220c910b810aa90983038101e701a5694d372321150f0b07050301130ff5010101c0003f0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1409,2,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 172 0xf990200050601057e010f8d0215140716021613020202010810150c04040815000558010f850200050601f70100050601dd0100050601d50100050601cf0100051a01cd0217052d030f12081e120f050c0c0f00052601b10100050601ab0100052001a9021902010c0c0f092209021b1805060802020212050200000e9d1b000506019101000506018d020100000e830700050601fb0100050601f5020100000def02010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1409,2,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block3 (.nil))
      36 169 0x10f10200050601e90100050601dd0100050601c50100050601ad01000506019f0201000010890700050601ff0100050601f70100051e01ed021e1b0f05060118110501013d05020401101300053a01e10100050601d90100050601cd0100050601c70100050601b10100050601ab020100000fa102110631180b010b011f110d0704010e050200000f9f02180302310618212006010b080202010110050f9d02033400470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1409,2,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block4 (.nil))
      25 130 0x128d0201000012830800050601fd0100050601f30100052401e5020303020301010101173f0a5c0101010f070330250b01161900052801d10100050601c70100052201c30211010303181105010112050c0c01111f0d050403140502000011b51d00050601990201000011830700050601ff0201000010f5020109002f0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1409,1,true⟩],1613,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 188 0xf99020005060105018d010f8d02042e300101031602180907010202030113000547010f850200050601f70100050601dd0100050601d50100053501d1021b1906062417310a090202020c050ecf020300000ecd02010506010d0b18186017010810180910102a00052201b10100050601ab0100051c01a902340f05062a301815020a030903010e050200000e9d17000506019101000506018f020100000e830700050601fb0100050601f5020100000def02010900430101000100
      (by decide) ⟨806, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1409,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block6 (.nil))
      36 178 0x10f10200050601e90100050601dd0100050601c50100050601af01000506019f0201000010890700050601ff0100052f01f90260190b010901021602010a050ff7020300000fed0213050e0c17312207100a02040c2400053a01e10100050601d90100050601cd0100050601c70100050601b10100050601ab020100000fa1020e050205020c08204418090708010e050200000f9f021205022c1d1102023511020101020e050f9d02033200470101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_03Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,false⟩,⟨1409,1,false⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block7 (.nil))
      25 122 0x128d0201000012830800050601ff0100050601f30100051e01e502041d02180e09010e050202010d2c0d03101300052601d10100050601c70100052001c302050207181601191106011206071a07070101120502000011b51b00050601990201000011830700050601ff0201000010f7020109002f0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1399,1,true⟩],1659,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2159 0xcff2b99098614d4e099cff709b294ba98d906f1caddeffd0390dc93b2f301f0b7a59ec57df8b1fddb399fb9d0b522acbc96d30bb9bedcf10a81aad19b09b9f2af8503ab8e9b890393a68fd70280a2909f52000a01b701ea82bb03000901b701c680ad03000601b7018089759dfd2789ff20eff717b9990e000701b701c6dd02000501b70140fb20e5210cff07001a01b701e501010300080ba601832b9d098614db8ebae49b09b586c9a1f506f3da93cc890391d7c38ba701f181a8a0b17e9f958aef39b189cae122b785e0870bbd81f5ad0a84b590af09bce6eef103ac91dae50394a2a4fb0280f183a350000a01b301f5fccf03000901b301c7daf903000601b301abe575c28927968320eff717c0b50e000701b301c7e902000601b3018f20e5210d8306001a01b301df01000601b301852b9f098614dea5cbaead09b6bfd0e6c306f4e1eeba8f0392959af7c101f1a6a9e1a77eb2c6d1b939b9f1c7f722bcaac4e10bbee3c1cb0a85faaff909bea18ee703acd3bad30394e0afcd028198bce550000a09e801fbf9d903000901ad01c8c89f03000501ad018ec1d375d48f279c8520eff717c4830f000701ad01c8af02000501ad01419920e5210d8507001a01ad01dd01010000000d9d2bb7098609c7ecab9deb0781beb0e2d70397f9b989f901f4e2bbecaf01809b99a0b13aa3d1a5ff22fbe3fd990bd3f6d4b30a98b9aaf109cfdc8def03b2e8b8fb039ac9afa50284f1eefd76cb83f356000501b001a9ca8f03000901b001d2e7e703000601b001c7fb77acd727e49d20eff717efab0e000701b001cef702000601b0019120e5200d9d06001a01b001bf01000505e501bb02000da12bbb098609cadebaa7870783cde6bee30398f4e8e2ad01f5acbeee9b0180c1fcadc53ab5a1a0ab2386adc6cd0bd7b9ecef0a9bc3ea8509d2d0cddb03b3ebf8d7039bc5c4c90285c0e28176eef2af53000501b001b4eefb03000901b001d4c2b303000501b00190f3d777d0e327f0a120eff717f6c70f000801b0018301000601b001a520e5200da106001a01b001ba01000501b001b902000da32bbd098609cc97c1ebd50784d5c1ace90399b2c0cec701f5d1c0af910180d5adf48f3abe899dc1238bd2aba70bd99bb98d0a9d8989cf09d48aedd103b4add8c5039c83cf9b0285e89bc37780e9cd53000501b001bac1b103000901b001d5afd903000601b00189c577e2e927f6a320eff717fa950e000701b001d0c902000601b001af20e5200da306001a01b001b8010200000ead02000dad2bc7098609d3b4e7c2db0789fc87d387039be6f7ebc901f78ac7f3df0181b6a5d5813aea918faf23a68aa2e90be283b6a30aa4e3a7c109dbae8d9f03b6f6b7eb039eba84b50287adbb8d77dabde359000501d501d6ddbf03000901d501b0fb8903000501d50191f6eb78bd872894ad20eff7188c9b0f000701d501d3a702000501d50142e120e5200dad07001a01d501ac010200000a051818186006060b010a091d17130006140111020612030f32021a1206090a0401011011000b04b101b92bd309860790aaa8e7ab039ed986f4e501f8e8d0f9a30182aacefcbd3b9f80feb323c5e6ff850becccffd70aae82e4fd09e48bcce303ba80f6ff03a1aec4a102899a949978c6899749000501aa01f8cc8303000901aa01b5e6a503000501aa0192f9ff79a9ab28b8b920eff718a1ef0f000701aa01d6cb02000601aa019d20e51f0db906001a01aa019f01000504ac019d02000dbb2bd509860791b283d5b1039f96dee0ff01f98dd2ba990182be80c3873ba7e8fbc923cb8be3df0beeaecbf50aafc884c709e5c5ecd903bac2d6ed03a1eccef30289c1cddb78d880b543edb78325fe9eb955000901ac01b6cdbf03000601ac018fed79bbb128bebb20eff718a5bd0e000701ac01d79102000501ac0143a720e51f0dbb07001a01ac019c01000804a701000dc52bdf09860796d8c9fbcf03a1cb95fe8101fac6d9fee701839ef8a3f93bd3f0edb723e5c3dba10bf796c98b0ab7a2a2b909ece98ca703bd8bb69303a4a3848d028b86eda547000a01d6019abac703000901d601bad1c103000501d60193fd937a95cf28dcc520eff718b7c30f000701d601bee502000901d6011f0dc503001a01d601910101000019021209062a130101150617010c02010103050114000000431d1818060e0202050a09120104010512021230000a0590010dcd2be7098603a3c1f5aee901fbdae082bf0183ecbebea13bf790e28f23fad6ee890bfe9cfa830abdb7a0e109f2d28bff03bf92b5cb03a69baed5028ca4d3ad40000a01a501b1849f03000901a501bdeea903000501a50194d4cb7adde728f4cd20eff718c5fb0f000701a501c0ed02000b01a501cd01001a01a50189010100000e8302000dd32bed098603a4fafcf3b701fcc9e4c5a10184a6d391ff3c91c8d9d1248ac59c970c83c1dedd0ac286ffbf09f780ebe103c0d7d59503a7d5cecb028d9afff349000a01a301c1fbc103000901a301c0a3f703000601a30196957b93f92986d320eff718d0e50e000701a301c2b302000901a3011e0dd303001901a3010e8202000901a301fd02000dd92bf3098601fdb8e988830184e0e7e5dd3cac80d193249ab3caa50c88e6c3b70ac6d6de9d09fbafcbc303c29cf4df03a98feec1028e91acb90191b3d1ab43edb78326d2f2e312c0e0bb09d8e3a505c2d9c502d2b2ad0195d7df7bca8b2998d920eff718dbcf6a0007019f01c3f9020009019f011d0dd903001a019f01fc01020000010700810df702000ddf2bf9098601fea7edcae501859afcb9bb3cc6b8c8d524aaa1f8b30c8e8ba8910acba6bcfb07f9e9b9ad03c3e294a902d3a3938f01b6e8f3f35cc3e2a730bbf0b918d293dd0d9bfbe10695cae903c2cbfb019699a9018de9b75d8ffb29aadf18e6b90da6ed06c9cb03c5bf01e5c3789d36d320e51c0ddf0af70aa90983038101e701a5694d372321150f0b07050301130df6010201a200330101000100
      (by decide) ⟨829, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1399,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block9 (.nil))
      36 2779 0xc8d2aa709862089e0aeacc3139fb9e8cdf508dfe08cd1fb06b593a2efa702f5a0849ba901dff9cfa9ff75a7a9c6e135a992f1cf1fff8baac90ad583e3c309a9bfc9a108e6fa93bf038deac38b02f7d3b19501eed9c1ed6cbffb835c000501bb0195a98103000901bb0195aab703000601bb01a28b70e68f24b38d20eff715ebbb0e000701bb01a7c702000601bb01c120e5220c8d06001a01bb019101010000108b02000c912aab09862094adbaf8ff13a5e889e29908e2d29bdb9706b7a2d8cbb302f69bb3f3dd01e0c3d2abeb75ce8cd3f535bae2ebfb2089d4f3fd0ad8c6fbff09acca88b508e9eed3ab038eee82e702f8cfc6b901efa8b4f16ce3e9bf64000501bb01a1a39503000901bb0197858303000501bb0184cde770e68f24bf9120eff715f2d70f000701bb01a8d302000601bb01d520e5220c9106001a01bb018a01020000108102000c972ab1098620a4a18debd913afadbbc0cf08e6fdb2a98106bab9e995c502f7d4bbb8ab01e1b2d6eecd7688a1a7d335d59ae3bd2099c3a28b0addebe0d909b199e79308ee9db38d0390b3a2b102fa89e6af01f09ee1b76d99cf9964000501bb01b39ab303000901bb0199ccf503000601bb018fb170e68f24d19720eff715fdc10e000701bb01aaa502000501bb013cf320e5220c9707001901bb01108002000502fa01f302000c9f2ab9098620b9bba784d113bc89fde99708ece1d0bbb906bed8d4cddd02f9cb9ae99301e2c6dcf2a576d5e7c1fb35f8bad89520aed6b4f30ae4f291d109b7aee5bb08f486b2e50392baa1e902fc8290f701f1bcc7bf6de1ac915e000501bf01cb8edb03000901bf019d828d03000501bf0185e6e970e68f24e99f20eff7168bf90f000701bf01acbd02000601bf019b20e5220c9f06001a01bf01f201000904af01ed02000ca32abd098620c488b3d18d13c2b89efdbb08efd3dfc4d506c0e88aa9e902fac6cac1c701e390dff49176fccacf8f368a8ad2c120b99ffea70ae8b5aa8d09bab9a4cf08f6faf2d10393bde1c502fcfea69b01f28bbac36e859acd5e000501bb01d788ef03000901bb019edcd903000601bb0192c570e68f24f5a320eff71693950e000701bb01adc902000601bb01af20e5220ca306001a01bb01ec01000501bb01df02000cab2ac5098620d9a2ccea8513cf94e1a68308f5b7fdd78d06c586f5e28102fcbda9f2af01e4a4e5f7e977ca90e9b736adaac79920ceb3918f0aefbbdb8509c0cea2f708fce3f2a90395c4e0fd02fef6d0e301f3a9a0cb6eccf7c55e000501b501eefd9703000901b501a291f103000501b50186e9fd70e68f258dab20eff716a1cd0f000701b501afe102000601b501d720e5220cab06001a01b501de01000502ee01d902000caf2ac9098613d5c382baa708f8aa8ce0a906c796abbe8d02fdb8d9cae301e4eee8f9d577f0f3f6cb36befac1c520d8fcdac30af2fef3c109c3d8e28b08ffd8b2950396c8a0d902fff2e68701f3f893cf6ef0e68143edb78324faf7ab60000901b901a3ecbd03000501b9018795d970e68f2599af20eff716a8e90f000701b901b0ed02000501b9013deb20e5210caf07001a01b901d8010203000708bc01c302000cbd2ad7098613ebe4f6c1a50982b9c1c0cb06cecca7c0b70380e8c0c09901e6f1f3c08f78f8cee4d136fcd2addf20fdfe9bb90affaa899309cebdbf910989f091cf039a94bfdb0383a5b0c501f68ca69d6feea8d358000501b501a4e2f103000901b501a9e9c703000601b501aedb70e68f25c3bd20eff716c28b0e000701b501b4d702000601b501b120e5210cbd06001a01b501c2010005049c01bd02000cc12adb098613f29397d5c90985abd0c9e706d0dbdd9cc30381e3f098cd01e7bbf6c1fb799fb1f1e5378ea2a88b2188c7e4ed0b82eda1cf09d1c7fea5098ce4d1bb039b97ffb70384a1c5e901f6db99a17092978f58000501b201b0dd8503000901b201abc49303000501b20188dab770eec325cfc120eff716c9a70f000701b201b5e302000601b201c520e5210cc106001a01b201bc010006049c01c72ae1098613fbd8c9b3ff0989d6e797d106d3f2ede6d503839cf7dd9b01e8aafb84dd79d9c6c5c337a8da9fcd2198b692fb0b889286a909d697dd83099193b19d039cdd9f810385dbe5df01f7d1c5e770c7fce954000501b501c2d4a303000a01b5018c8502000601b5019c8171a4d525e1c720eff716d4910e000801b501b501000601b501e320e5210cc706001a01b501b3010100000fb102000cc92ae3098613feefd9fe91098b8feedc9f06d4fac8d4db0383dacfc9b501e8cffcc5d379ecf88c8d37b1c29ce3219ddaf7d50b89f3d2c709d7dcfccd0992cdd193039d9efeef038699f0b101f7f8ffa970d9f4875e000501b501c8d1ad03000901b501aef9ab03000601b501b1ef71b6db25e7c920eff716d7df0e000701b501b7fb02000501b5013eed20e5210cc907001a01b501b0010200000fab02000ccd2ae7098614859dfb92b5098e81fde5bb06d789feb0e70384d5ffa1e901e999ffc7bf7a93db99a137c392978f21a8a4c1890b8db6eb8309dae7bbe10995c290ff039ea2becb03879685d501f8c7f2ad70fde2c35e000501b201d4cbc103000901b201b0d3f703000501b20189ddcb71dae725f3cd20eff716defb0f000701b201b98702000601b2018120e5210ccd06001a01b201aa01000602eb01d32aed0986148ee3acf0eb0992ad94b3a506daa18efaf903868f86e6b701ea89848aa17acdefecff37ddca8ed121b892ef970b92dbcfdd09dfb79abf0999f0f0e1039fe7de950388d0a5cb01f9be9ef371b3c89d54000501b901e6c2df03000901b901b39be903000601b9019f957290f92685d320eff716e9e50e000701b901bad902000601b9019f20e5210cd306001a01b901a101010000010700810f9f02000cd52aef09861491fabdbafd0993e69bf7f306dba8e9e8ff0386ccded2d101eaae85cb977ae1a1b3c937e6b28be721bdb7d3f10b94bd9bfb09e0fcba89099bab90d703a0a9be8303898eb09d01f9e5d8b571c5bfbb62000501b201ecbfe903000901b201b4898f03000601b201b58372a2ff268bd520eff716edb30e000701b201bb9f02000601b201a920e5210cd506001a01b2019e01000504ae010cdb2af50986149bbfef99b3099891b2c5dd06debffab391038885e6979f01eb9d8a8df97b9bb687a73880ea83a921cda681ff0b99e280d509e5cc98e7099fd9f0b903a1eeddcd038ac8d09301fadc84fb71fba59543edb78325feb7875d000901b201b6d18103000501b2018af6cd72d991269ddb20eff716f89d0f000701b201bcf102000601b201c720e5210cdb06001a01b2019501010000000ce52aff098614abb3c28c8d099faed89ce306e3e6c0d9af038aba9db4a101ecd691d2c77bfcade89938acf1f59721e7ddf9c10ba2c9fdeb09eda6b6d909a6fd908703a4b7bcf3038cff85ad01fca1a4c572d4f95a000601ca019ca8b903000901ca01baf3bf03000501ca018be3f373b3af26bbe520eff7178aa30f000701ca01bfcf02000501ca013ff920e5210ce507001901ca010f870101000002110a1711026511083013060c13000701bb010eed02000cf92b93098614cb9ae7f1c109ade9a3caef06eeb3cda5eb038fa38beea501efc8a0dbe37dbe9da9fd398581d8f3229ccde8c50bb499f89709fcdaf2bd09b5c3cfa303a9c8fbbf0391ebefe101ffabe3d90191b3d1ab43edb78326d88b9d12c0e0bb09d8e3a505c3b8bb02d2b2ad018dbebf74e7eb26f7f920eff717aeaf0da6ed06c9cb03c58b01e5c3789d40dd20e5210cf90af70aa90983038101e701a5694d372321150f0b07050301130eec010201b400410101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1399,1,true⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block10 (.nil))
      27 2462 0x11df02000bab29c509861e85ffb9db851283ccbc9d830898f49bb08d068199bedf8102ddd1b3e5af01d1e485bce96df1adc4b731f9abfc991dfc80e48f09fed5cc8508ddfebdf7089fd3f7a902f4d4e9fd02dff1a7e301dfccbfcb0196e7b5cf4ac4959921f0b89714a9eec10ad2f0df06b2f7b502f3d8f77bf2fd74fee366a581228cab20eff714bacd09a6a306c9cb038ce101e5c371c338d71efb230bab019f001a01bb01de0102000001070081000bad29c709861e8ba68081a31286e3cce795089aada2f4db0682a199cd8702de8f8bd1c901d28986fddf6e84df8b81328293f9af1e81a5c8e90a80b798a308dfc3ddc108a18e979f02f596c9eb02e0afb2b501dff3f98d65e39fe346bcd6f121f6b5a1139c97d90a88d5c704ecac9779000501d20188eb70e68f2292ad20eff714be9b0da6ed06ea89038da701eeb1789d38e11efb220bad23001a01d201050dd2010e0a180a0e2004090318180209030a0f00090bff0111cb02000bb329cd09861e9b99d2f3fd1290a8fec5cb089ed8b9c2c50685b8aa979902dfc893969701d2f88bc0c16ebef3dedf329ccbf0f11e9193f6f70a85dbfcfd08e493bc9f08a5bcf78102f6dbe9b502e1e9d2ab01e0eaa5d3669985bd46e1f6ef2288acbf13a6ac870a8dfed904eef48902d2b2ad7ccab570e68f22a4b320eff714c9850da6ed06edd7038ef901efaf789d38ff1efb220bb3019b001a01bb01ca01000501bb01af02000bbf29d909861ebb80f8d9b112a3b3e282b708a7aee6de99068be6cbabbd02e2baa29fb301d4d694c6856fb39d869b32d1bbdff51eb0f0d3930a90a5c6b108edb2f9db08ae9ab6c502f9e6a8c902e4de929701e2d6fedf5a000601bb01acb6eb22ac9afb13bad4e30a98d0fd04f483ed02d2b2ad7dcdc970e68f22c8bf20eff714ded926000701bb01929d02000601bb01bb1efb220bbf06001a01bb01ae01000501bb019902000bc929e309861ed5c1d898c712b3a7b4f59108aecc8cb59f06918d91d1db02e4eed9bcb501d68f9c8ad3709494e78d32fdc3d1e31ecba8cad50a998dc3c708f58d97cd08b5bdd69302fcaf87ef02e794c7b101e49c9ea95a000601bb01eac1bd22ca8cad13cbcc850aa1c09b04f8a6ab13000501bb01baef70e68f22e6c920eff714f0df0e000701bb0194fb02000601bb01ed1efb220bc906001a01bb019801020000119502000bcb29e509861edae89ebee512b6bec5bfa308b08593f9ed069294ecbfe102e5acb1a8cf01d6b49dcbc970a7c6add73386abcef91ed0cdafaf0a9aef8fe508f6d2b79708b6f7f68902fcf0e7dd02e7d2d28301e4c3d7eb60000501b80147f6f6e722d089b713cefdbf0aa3a3a104f993d114000501b801d0dd70e68f22eccb20eff714f4ad0e000701b80195c102000501b80139f71efb220bcb07001a01b801940100050c9b010bcf29e909861ee5b5ab8ba112bcece6d3c708b2f7a383890694a4a29bed02e6a7e1818301d6fea0cdb570cea9baeb3397fbc9a51edb96f8e30a9eb2a8a108f9dcf6ab08b9ecb5f502fdf4a7b902e8cee7a701e592caef57000601b8018fe1bb22dc83cb13d5e0b30aa6e9ad04faee9d02d2b2ad7efcb970e68f22f8cf20eff714fbc926000701b80196cd02000601b8018b1efb220bcf06001a01b8018b01010000000bd129eb09861eeadbf1b1bf12c083f79dd908b4b0aac7d70695abfd89f302e6e5b8ed9d01d7a3a28eab70e1db81b533a0e3c6bb1ee0bbddbd0aa093f4bf08fba295f508bba6d5eb02feb687a702e98cf1f901e5ba84b15d000601bb019c96e522e280d513d991ed0aa8ccb304fbdbc313000501bb0192a770e68f22fed120eff714ff970e000701bb01979302000601bb019520e5220bd106001901bb01118702000504df01ff02000bd529ef09861ef5a8fdfdfb12c6b298b1fd08b7a2b9d0f30697bbb2e5ff02e7e0e8c5d101d7eda590977188be8ec933b2b3c0e71eeb85a6f10aa3d78cfb08feacd58908be9b95d702ffb9c78302ea89879d01e688f7b55a000601bb01b581b922edfae913dff4e10aac92bf04fdb68f13000501bb01be8370e68f238ad520eff71586b30e000701bb01989f02000601bb01a920e5220bd506001a01bb01fe01000506b401f302000bdb29f509861f859cd0f0d512cff7ca90b308bbcdd09edd069ad2c3b09102e999f08a9f01d8dca9d2f971c2d2e2a733ccebb8a91efaf3d4ff0aa8fbf1d50982fcb3e708c2c9f5b90380fee6cd02ebc3a79301e6ffa3fb5a000501e80148daa1b722fff28713ea898f0ab1bbd104fffe8102d2b2ad7fffcd70e68f239cdb20eff715919d27000701e90199f102000501e9013ac720e5220bdb07001a01e901f2010200001701012e02170b08040219170d01040403011200000002020112060b15100a09030218240c01102c000a068c010be72a8109861fa583f6d68912e382adcd9f08c4a3fdbab106a180e4c4b502ec8bff93bb01dabab2d8bd72b6fc89e33481dba7ad1f9ad0b19b0ab3c5bb89098c9bf1a308cba7b4fd038489a5e102eeb7e6ff01e8ebfd8757000601bc01a4e1b323a3e0c313feb1eb0abc8df505858de513000501bc018182e170e68f23c0e720eff715a6f10f000701bc019d9502000601bc018320e5220be706001a01bc01d90101000010c302000bf32a8d09861fc4eb9cbbbd12f68d918a8b08ccfaaad68506a7af85d8d902eefe8e9cd701dc98bbde8173aba5b19f34b6cb96b11fbaad8db70abe8f84bd0995bbaedf08d484f4c1038793e4f502f1aca6eb01ead8d69360000501d40149efa1af23c7ceff1492dac70c000501d4018a9dc903000601d40185f570e68f23e4f320eff715bcc50e000701d401a0b902000601d401bf20e5220bf306001a01d401c2010200000a04052b38100a150101010b0b0101011016000702fd0110b302000bfb2a9509861fda85b5d4b51382e9d3b2d308d2dec8e8bd06abcdf190f102f0f4edcdbf01ddacc1e1d973f8ebcbc734d9eb8b891fcfc0a09f0ac595b5b5099bd0ad8708d9edf49903899ae4ad02f3a4d1b301ebf6bc9b5b000601bc01a0f6d723dfc3a714a0a0af0b000501bc018dd2e103000501bc0182ddad70e68f23fcfb20eff715cafd0f000701bc01a2d102000501bc013be720e5220bfb07001a01bc01b201020000109d02000c872aa109861ff9ecdbb9e91395f4b6efbf08dbb4f6849106b1fc92a59502f3e6fcd6db01df8acae79d74ed94f383358edafa8d1fef9cfcbb0acfdefee909a4efeac308e2cbb3dd038ca5a3c102f699919f01ede395a70191b3d1ab4aebb6d32483b1e312c0e0bb09d8e3a50592e2c502d2b2ad0183e0c170e68f24a18720eff715e0d10da6ed06c9cb03a5f501e5c3789d3ca320e5220c870af70aa90983038101e701a5694d372321150f0b0705030113109c010201bf00330101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1399,2,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 246 0xfa30200052501a102050101180c0c180f020102010101010e2e07020414050f9f020300000f97020100000f892600052701ef022108041601040f09140411020202011828010202030116050eed020300000ee72200050601e10100050601df0100050601c10100050601bd0100050601bb0100050601af0100051e01a102771918062307181502010311010101021013000528019f010005060193020100000e8b0278140d0f1809080202010101180b0a060c02070114050200000e85020100000dff020d22011c0a0e15111b0717020c050dfd020300000df902010a0d1c181001070b3c01010c050df702035300430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1399,2,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block12 (.nil))
      37 193 0x11810200050601f50100051e01db02090931040116021c25070c0106020301100502000010c51900051f01b50220141d015423270a02050e0201010e0510b302030000109f1a000506019501000506018d0201000010830700050601f50100052101ef02100e031902150316021601311102020410050fed1600052701e10100050601db0100052101c50215070a2629040101300d05020301010110050fc3020300000fbf1c00050601b50100050601b3020100000fad02010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1399,2,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block13 (.nil))
      28 184 0x12d102170401192e01010b0d01240d0c0512cf02151814062a02020311110c020d040701100504000012a92b00051d019f0208040d011826160b192609020c05129d02030000129902010000128f1e00050601ff0100051f01eb0205170212131b02040210060330010e0511e91400052301e10100050601db0100051d01cd023705301503042507031401010c0511cb0203000011b118000506019b01000506019701000506018d02010000118902010900350101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1399,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 228 0xfa30200051d01a1020d04060126023f11181502020c050f9f020300000f99020100000f8b1e00051d01ef021d010204592e01070a0406020c050eed020300000ee71800050601e10100050601df0100050601c10100050601bd0100050601bb0100050601af0100051a01a1020c13091379170139020804020c0f000524019f010005060193020100000e8b0202180b0d040d0302012e03090304050410050200000e85020100000dff020d0201011b141c240b0c0a031001070110050dfd020300000df9020f0c183c080102013e0303010101010210050df702035700430101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_03Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1399,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block15 (.nil))
      37 183 0x11810200050601f50100051c01dd020d060117180b160f2a0706030f010e0502000010c51700051f01b50230151a05020d0b110502031401010e0510b302030000109f1a000506019501000506018d0201000010830700050601f50100051d01ef02150401010118151803114d030c050fed1200052301e10100050601db0100051d01c5020b0a0710502d030a070202040c050fc3020300000fbf1800050601b50100050601b3020100000fad02010900490101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block16 (.nil))
      28 214 0x12d10212050801301f10011525070402020e0512cf020d080102062a183e02050c010e010e0504000012a92b000521019f02110118063d08031502190a06010106011005129d02030000129902010000122100067501ff0100052301eb0202070e021915020115031a08030404010201120511e91800051f01e10100053a01dd020e302a01020714161007010101010e0511db1400051b01cd0217010101181107200904020111280c04100511cb0203000011b11c000506019b01000506019701000506018f02010000118902010900350101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩,⟨1399,1,false⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block17 (.cons fangEightIntervalAt1321component_03Block14 (.cons fangEightIntervalAt1321component_03Block11 (.nil))))
      19 1352 0x22070f042f140401300d0a020c0000000b0a1605181812010401141c030c091f000909d50115191702012e01010e0a0a0e0c0d0e0f000b03a10181299b09861d96d5f5b88f11c0e6e088890cc0c9b2aaab07fac5fd8fa705eaf7cad88302d3c1ff858d01cbdae5e9bb6ada9cfaa530c0a4b7cb1d8cfca1ad09d9d48b8f08bdd0a6e508818cd8fb02e9f08cf702d5d9c8a901d99087e10192b8d5ed48b082cb20f2f5c513dec6c30aabb79d069b9d9f02e8f7e578a7f771cda963aa83218e8120eff713eee70983e906cfcd0381a301e79571c337851efb240b8101a0001a01c401cd01000503a101a702000b8f29a909861dbbe3e1c3e111d788d48f870cd0bd859d850884d5b1efc905f2adc6daad02d6f1e5fac301cdddf0aff56be1f7e8ab30fdfca3e51db1fde2a309e5ffa0e108c8b583eb088ba4b8b502edbcabf902d98c92e701dba49aaf0193f2f5e3498c88e5219ce18b13f7d3ed0ab8cab306a390d102ecc2eb79c0f972dde764a8ad21b88f20eff7148889098fa706c9cb03858d0198000601dd01cb1efb240b8f06001a01dd01a6010200002201160115041402010213020201300c0c011218000a07e1010b9329ad09861dc6b0ee909d11ddb6f5a3ab0cd582d3e2b10887c7c0f8e505f4bcfcb6b902d7ed95d2f701cea7f3b1e16c88daf5bf318fcc9e911dbcc7abd709e9c2b99d08cbbfc2ff088e98f8a102eebfebd502da88a88b01dbf38db30194a8919749a6af9121a8db9f13fee9f90abcaba706a5b1cd02edc5ff79ecd573878b64ccb921c49320eff7148fa50992cb018f000501c4019901000601c401df1efb240b9306001a01c4019b01010000129702000b9529af09861dcbd7b4b6bb11e0ce85edbd0cd7a5bb8587088980c8bdb305f5c4d7a4bf02d8aaedbf9101ceccf4f2d76c9c8cbc893198b49ba71dc1ec90b109eba485bb08cd84e2c9088fd3989702ef81cbc302dac6b2dd01dc9ac6f50194c2def149b3c2a721aed8a91482b4ff0abe9be106a6c28b02ee87c97a82c3739bdd64debf21ca9520eff71492f309949d06c9cb0386df019e000601c101e91efb240b9506001a01c1019601000504d5010b9929b309861dd6a4c182f711e6fca781e10cdbeb89cab3088bf2d7c6cf05f7d48d80cb02d9a69d97c501cf96f7f4c36cc2efc99d31aa8495d31dccb5d9e509eee79df708d08fa1dd0892c7d88302f0858b9f02dbc2c88101dce9b9f90194f7faa549cde8d321bad2bd1489cb8b0ac1fcd506a8e38702ef8add7aae9f73c5816582cb21d69920eff7149a8f0997c106c9cb0387eb0195000501be0137fd1efb240b9907001901be01128b0101000011fd02000b9f29b909861de69893f5d111f0c1d8e09708909dee94b905faeb9dcadd02dadfa4dc9301d085fcb7a56cfd849cfb31c4bc8d951ddca487f309f48c82d108d4df80bb0896f6b7e502f1caaae902dcfce7f701dddfe6bf0195c7e3b349f5a29521ccc9db1494ac9d0ac7ce8306ac94c102f0cfbb7aefe97482f765b8dd21e89f20eff714a4f9099cb706c9cb0389bd0199000601d6019b1efb230b9f06001a01d601fc0102000001041818160b0c01012e030e060202011016000701c30111e902000ba729c109861dfbb2ad8ec911fd9e9b88df0896828ca6f105ff8a8982f502dcd6848cfb01d19a82bafd6dcacab7a331e7dc81ed1df1b79adb09fb92b3c908daf3fee3089cdfb7bd02f3d1aaa102def592bf01defdccc70196b29a9b4aa9eeed21e4be8314a2d8b50acf8feb06b0d6b902f2d5e37bc7a174d5bf6680f52280a720eff714b3b109a2ff06c9cb038bd501e5c371c338c31efb230ba70af70aa90983038101e701a5694d372321150f0b070503011311e8010201bc001f0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1381,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 2402 0xcf92b81098614a9a6f4bac3099eb4cc9acd06e38cfc93c1038a91c488ef01ecbddc85a97befc8cbf738a789dcd921e49fb7cf0ba1b592c509eca4a5b709b5c3cfa303a48c8cbd0391ebefe101fc87a18b52000a01b30198afd703000a0de501abb102000501b3018bd5bd74e7eb26f7f920b9e517aeaf0f00081388018b01000601b301dd20af210cf906001a01b3018f01000501b3010cff2b87098614b2dccad9e509a2d8d0c08b06e69eee9df7038bc89aead901edaba9d9cf7ca8fdbb9138c1968f9f21f3f3d5f90ba6d19cd309f0ecb5d109b9f2af8503a5cee79b0393a68fd701fcfc8add51000a01b301aa8902000a06f501bcef8703000601b301969b759dfd2789ff20b9e517b9990e000701b301c6dd02000501b30140fb20af210cff07001a01b3018701000601b301832b8b098614b980aeeed109a5c5fe83df06e8aae4fa9b038cc1ffabf501edf4b2e7937ccfa0dacd38d2c986a321feabea950baa8ece8709f3f1eb8d09bce6eef103a6d0ceaf0394a2a4fb01fdc9fbe950000a01b301b5efed03000901b301bec6eb03000601b301c1af75c28927968320b9e517c0b50e000701b301c7e902000601b3018f20af210d8306001901b3010f01000511b401000d852b8d098614bc92a0f98709a6fcd4e5c906e9b0e0a8ad038cfef1ccc301ee98f7adf57ce2b2aaab38dba2c1e52283c7f4a30babeda6e109f5b4c5eb09bea18ee703a791c1f90394e0afcd01fdf0f4af52000a09cc01bbe38b03000901b401bfb2dd03000501b4018cd6f975d48f279c8520b9e517c4830f000701b401c8af02000501b401419920af210d8507001a01b401ff01010000010700810ee102000d9d2ba5098609b88ce5fbc106f5f8a8d2850392d9ccd3eb01f1cfadff8d7ec885e79339c3d48bfd22c298edcb0bc0ddcf990a87d586d309cfdc8def03ad9cacf1039ac9afa50281c49af7580009048b012782c9f304000901ac01c9c1b503000501ac018ed9f177acd727e49d20b9e517efab0f000701ac01cef702000601ac019120af200d9d06001a01ac01e001000609c301a12ba9098609bafa93bf9506f8849faea90393d3b1958701f298b78cd17eeea986cf39d587838122ccd181e70bc49b80cd0a8adabc8f09d2d0cddb03ae9e9485039bc5c4c90282928c8375ab918d4e000501af01b4eefb03000901af01cb999903000601af01858577d0e327f0a120b9e517f6c70e000801af018301000601af01a520af200da106001a01af01db01000509bf01d902000da32bab098609bcb0eaa0ff06f98a9adcbb039490a3b5d501f2bcfbd3b37f81bad6ad39dde0bec322d1ed8bf50bc5f9d9a70a8c9d96ed09d48aedd103aedf87cf039c83cf9b0282b984c975bceae752000501b001bac1b103000901b001cc858b03000501b0018f9acf77e2e927f6a320b9e517fa950f000701b001d0c902000501b00142af20af200da307001a01b001d801000501b001cd02000dad2bb5098609c3c29c8a9106fea883c3950396c0ded8db01f3f3d2b59d7fe192e5833a899fe88d22ebf9bebb0bced394e90a93eadcc309dbae8d9f03b1a3c9c1039eba84b50283fbdfa74e000a01b101d6ddbf03000901b101d0a0020006088b019086c178bd872894ad20b9e5188c9b0f000701b101b8cd02000b01b101ad01001a01b101cc01000501b101bf02000db92bc1098609cc8aa4d58d0784cbe7d8810399ae8c9caf01f5ceeddde90180d3fcc3b73abdb8cd99238ba1fb8f0bd98ba9850a9cfafcf709e48bcce303b4a8fefd03a1aec4a10285e5b2cb4f000a01b101f8cc8303000901b101b5e6a503000601b10187fd79a9ab28b8b920b9e518a1ef0e000701b101bbd902000b01b101b901001a01b101be01000501b101bd02000dbb2bc3098609cdc0fbb6f70785d1e386930399eafebcfd01f5f3b2a4cb0180e78e93953ac69288db2390be859d0bdaea81df0a9ebdd7d509e5c5ecd903b4e9f2c703a1eccef302868cab914f000901ab0125fe9eb904000901ab01b6cdbf03000501ab01919dc779bbb128bebb20b9e518a5bd0f000701ab01bc9b02000901ab01200dbb03001a01ab01bc01000501ab01b102000dc52bcd0986078aefcbeced039c9bb9e08301f7aa8986b50181c6e6a1eb3af1d1b2a523aacab7e30be3c3bda10aa68b9dab09ece98ca703b7aeb4b903a4a3848d0287cf85ef49000a01ab019abac703000901ab01bad1c103000601ab0189b97a95cf28dcc520b9e518b7c30e000701ab01bee502000b01ab01c501001a01ab01b001000503fe01a902000dcd2bd50986078f87b9a5b5039e8f82e2bb01f8bc9ba1bd018293ace0e33b94b7a0ad23bfbae09b0beabea0890aac9688a309f2d28bff03b9b282e103a69baed50288eae88749000a01a801b1849f03000901a801bdeea903000501a80192dfe17adde728f4cd20b9e518c5fb0f000701a801c0ed02000b01a801cd01001a01a801a801000603f801d32bdb0986079299abafeb039fc5d9c4a501f9a9e8f5e30182cce1cffd3baec3d2f323cf8efec50befdaaa970ab0de98bd09f780ebe103baf4ddbf03a7d5cecb0289dfd1d945000a01ab01c1fbc103000901ab01c0a3f703000601ab01a0bf7b93f92986d320b9e518d0e50e000701ab01c2b302000b01ab01d301001a01ab01a101000503e2019b02000dd92be109860795ab9dbaa103a0fcb0a68f01fa97b6ca8901838696bf973bc8d085b923dee39cef0bf4f6b4a50ab5a6a8d709fbafcbc303bcb7b89d03a98feec1028ad4bbab49000a01a501d2f2e303000901a501c2d9c503000501a50193e19d7bca8b2998d920b9e518dbcf0f000701a501c3f902000901a5011f0dd903001a01a5019a010200000e9502000ddf2be7098603a2b38787f901fb85849eaf0183bfcbaeb13be2dcb7ff23eeb7bb990bfa92beb30ab9eeb8f109ffdeaba503bdfa92fb03aaca8eb7028bc9a4fd018fc4968142fdd78926e3ea8556000801950105c58f9304000501950194a1fb7c809d29aadf20b9e518e6b90f0007019201c5bf0200090192011e0ddf03001a0192019401020000000df12bf909860184ebe9fbff3cb181cfd1249db496970c89e6dcdd0ac7c6e9bf0a8ceacacb03c2c2a39503aef8ee990282c8c28f7aef959d42fdd78924f889b912a2a3b109c8e7ef04acdde102ce85870195e4955d8ffb29e0f11986f70da6ed06bee103ca9101e2c976d735f920af1b0df10ae50aa90983038101e701a5694d372321150f0b07050301130e81010100000e01041d061218120618130515010102100000000203051719131901010101110716021502021201be00090d010dfb020104003f0101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1381,1,true⟩],1561,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block19 (.nil))
      26 2226 0x109b02000c9f2aa7098620848380d3f3139c81e6e5c508de988be8ab06b480ccf79702f4ddaecdb901dfd1cf94ef7592afc7f1359fcfe6bf1ff9aff0d90ad38ffaf309a7eab2b108f486b2e5038da3bbbb02fc8290f701eeaef0bd6caccab35f000501b8018eee9103000901b80194b4a703000601b8018abb6facad24e99f20b9e5168bf90e000701b801acbd02000601b8019b20af220c9f06001a01b8019a01000604d701a32aab0986208ebed2a1a713a2a5cafab108e185b9abff06b68cc3d3bb02f5d7938ed501e09ad8a2b375b8d2e7ad35b182ddc32083e884f50ad6cdaca709aaefe7ed08f6faf2d1038ea5a2cf02fcfea69b01eefce1c96ccffde75a000501e4019ad4cd03000901e401968c8b03000501e40184b5cf6facad24f5a320b9e51693950f000701e401adc902000601e401af20af220ca306001a01e40193010100000e0906131608101e0119041402150101100000001f1d30100601011806110612010127000c04d301ab2ab3098620a3b5f5bc8f13aeed93a48908e6e094b3a706baa4b18c8302f7cadc918d01e1aceabdbb768599a6a535d3e8cbcb2098d8adad0addc88f8f09b0fad2e508fce3f2a90390a8f0f702fef6d0e301f098c3e16d96e4cf5a000501bb01b2a1c503000901bb0199bbd303000601bb018bf76facad258dab20b9e516a1cd0e000701bb01afe102000601bb01d720af220cab06001901bb01108502000504cd01ff02000caf2ab7098620adf1c789c313b590f7b8f508e9cdc1f6fb06bcb0a7e8a702f8c4c0d2a901e1f5f3caff76abbcc5e135e59bc2cf20a390c1c90ae185c0c309b48088a108ffd8b2950391aad88b02fff2e68701f0e6b4ed6dba98835e000501b201be888103000901b2019b93b703000501b20185b78b6fcc8d2599af20b9e516a8e90f000701b201b0ed02000501b2013deb20af220caf07001a01b201fe01000607cb01bd2ac5098613cb8e9681ef08f3cca1a3e106c3da87aba502fbeee0b6cb01e3f5d3baad77b1b7f3f336a28de39d20c7d588ab0aed9cadb909bed383b30989f091cf0394f181910383a5b0c501f2f780d76eb68bf954000501e001e7aed303000901e001a186d503000601e001ce9170cab725c3bd20b9e516c28b0e000701e001b4d702000601e001b120af210cbd06001a01e001e701000607cb0104010116120804130160183002150e000604ca017302010118101c010410063217020e0f000a0bd9010cc12ac9098613d1b1fa96db08f6b9cee7b506c5e5fe87c902fce8c4f7e701e4bedcc7f177d7db93af36b3c0daa120d28d9cc70af0d9deed09c1d8b8ef098ce4d1bb0395f2e8a50384a1c5e901f3c4f1e36ed9bfad42fdd78924f3958f5d000901b501a2deb903000501b50186f9a570eec325cfc120b9e516c9a70f000701b501b5e302000601b501c520af210cc106001a01b501e1010100000fd902000cc72acf098613dae7d0b5fd08faddd38cf306c8f7f091ff02fe9f9bd9d101e5acaa9c9778919082c936cdcd8ce720e1e1baf10af5f5e8fb09c6a0c989099193b19d0397b5c3830385dbe5df01f4b9dbb56f8eccbb5e000501b50184eee903000901b501a5a28f03000601b501ba8371a4d525e1c720b9e516d4910e000801b501b501000601b501e320af210cc706001a01b501d8010200000fd502000cc92ad1098613ddf9c2c0b308fc94a9eedd06c9fdebc09102fedc8dfa9f01e5d0eee2f978a4a1d2a736d6a6c8a920e6fdc4ff0af7d4c1d509c7e3a3e70992cdd1930397f6b6cd038699f0b101f4e0d3fb6fa0a6955e000501cf018ae28703000901cf01a68e8103000601cf01cfcd71b6db25e7c920b9e516d7df0e000701cf01b7fb02000501cf013eed20af210cc907001a01cf01d4010200001d10150618052404020118062202040101011218000802ff01cf02000ccd2ad5098613e49da6d59f08ff81d7b2b106cc89e29cb502ffd5f2bbbb01e699f7f0bd78cac4f1e336e7d9bfad20f1b5d99b0afb91f38909cae8d9a30995c290ff0398f89de103879685d501f5aec5876fc3d9c958000501b20196c8c303000901b201a7e5e503000501b20187fae171dae725f3cd20b9e516defb0f000701b201b98702000601b2018120af210ccd06001a01b201ce01020000000cd32adb098613edd2fcf4c10983a5dbd7ef06cf9bd4a6eb03818cc99da501e787c5c4e37983f9e0fd3781e5f1f3218189f7c50b80adfd9709cfb0e9bd0999f0f0e1039abaf8bf0388d0a5cb01f6a3aed96ff8e6d75b000501cd01a8a29d03000901cd01aaa9bb03000601cd01bbbf7290f92685d320b9e516e9e50e000701cd01bad902000601cd019f20af210cd306001a01cd01c50101000003011b0413017813020201141b1403031016000704a2010fc302000cd52add098613f0e4eefef70984dcb2b9d906d0a1cfd4fd0381c9bbbdf301e7ac8a8bc579978bb0db378abfadb52186a681d30b828cd5f109d0f3c49b099bab90d7039afbec8903898eb09d01f6caa79f708ac0b159000501b601ae95bb03000901b601ab95ad03000501b60188d18972a2ff268bd520b9e516edb30f000701b601bb9f02000601b601a920af210cd506001a01b601c20102000001070081000cdb2ae3098613fa9ac59e99098980b6df9706d3b3c1dfb3038380929fdd01e899d7dfeb79d0c09ff537a4cbdffb2195fa9ffd0b87a8dfff09d5bbd4b5099fd9f0b9039cbec6e7038ac8d09301f7bf90f170bfcdbf5f000501b201bfef9503000901b201add98303000601b20191e772d991269ddb20b9e516f89d0e000701b201bcf102000601b201c720af210cdb06001a01b201b901000501b2010ce52aed09861489f3ffd2a7099091e8c8a906d8d1aac68d0385b0cdc2e301e9d0aec1d57ab098aecb37d08b89c521b086d2c30b90829bc109dd899a8b09a6fd9087039f8388d9038cff85ad01f981ebcf71988e8142fdd78925ddafab12a2a3b109c8e7ef05b1f4bd02ce85870189fdd973b3af26bbe520b9e5178aa30da6ed06bee103bfcf01e2c976d73ff920af210ce50ae50aa90983038101e701a5694d372321150f0b07050301130fab010101af00310101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1381,1,true⟩],1481,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block20 (.nil))
      27 2311 0x11c702000bc929d109861ea380e693d5129580bda5b308a0e8f8f9dd06878094b79102e0a2fdd39f01d3aecbb1f96edbb9e3a732a9c8e7a91e98f8bdff0a88a894d508e6b5f4e708b5bdd69302f7bcd1cd02e794c7b101e1a4b0fb5b000601d201eac1bd2291938713cbcc850b000501d201f0958102ce85877ceacd6facad22e6c920b9e514f0df16000701d20194fb02000601d201ed20af220bc906001a01d201c601020000121a111f0c0504021913050f0404010115000b0fa3010bcb29d309861ea89ecefaaf129892afafe908a29fcfdbc70688868fe5a302e0dfeff3ed01d3d38ff8db6eeecbb38532b2a2a2eb1e9e94c88d0a8a86edaf08e7f8cfc508b6f7f68902f7fdc59702e7d2d28301e1cba9c157000501bb0147f6f6e7229786a513cefdbf0c000501bb01f180f303000501bb0180976facad22eccb20b9e514f4ad0e000701bb0195c102000501bb0139f720af220bcb07001a01bb01c10101000011b902000bcf29d709861eb2daa0c7e3129eb693c4d508a58cfd9f9b068a9286c1c702e1d9d4b58901d49c99869f6f94eed2c132c3d599ef1ea8ccdca90a8dc49ee308eafe858108b9ecb5f502f8ffacab02e8cee7a701e2999acd60000601bb018fe1bb22a2ece113d5e0b30b000501bb01f2d8d703000501bb01abab6facad22f8cf20b9e514fbc90e000701bb0196cd02000601bb018b20af220bcf06001a01bb01b801000504ca01b502000bd129d909861eb7f889aebd12a1c885cf8b08a6c3d48185068b9881efd902e296c6d5d701d4c0ddcd816fa880a29f32ccaed5b11eade8e6b70a8fa2f7bd08ecc0dfdf08bba6d5eb02f9c09ff502e98cf1f901e2c093935a000601bc019c96e522a8dfff13d991ed0b000501bc01f3c4c903000501bc01c0f56facad22fed120b9e514ff970e000701bc01979302000601bc019520af220bd106001a01bc01b40100050ac801070081000bd529dd09861ec2b3dafbf112a7ebe9e3f708a9b181c4d9068da3f8cbfd02e390ab96f301d589e6dac56fcea3c1db32dde1ccb51eb8a0fad30a92e0a8f108efc6959b08be9b95d702fac2878902ea89879d01e38e849f5b000601d301b581b922b4c6bb13dff4e10b000501d301f59cad02ce85877dec896facad238ad520b9e51586b316000701d301989f02000601d301a920af220bd506001a01d301ab0101000003012e1b040d0202032e01140202011400090af101119f02000bdb29e309861ed28d95afff12b1a1c0839908add585ea970690b5ead6b302e4c781f8dd01d5f7b4aeeb7087d8b0f532f7edfefb1ec7f598fd0a97fcb2ff08f48ea5b508c2c9f5b902fc84e1e702ebc3a79301e482edf1018fc4968148daa1b722c6a09513ea898f6c000501ba01f7e08302ce85877eace76facad239cdb20b9e515919d16000701ba0199f102000501ba013ac720af220bdb07001a01ba019e01020000118502000be729ef09861ef1c08a989b12c48cecc1dd08b69d8eb5930696d9ceeb9f02e7b4afbcb101d7d2cfd7b770fac28fa933ac86e4871ee79dd5d10aa2b4c79b08fd9ec5e908cba7b4fd02ff8a97a302eeb7e6ff01e5ecc19568bcfadb42fdd78922e9d3c96c000801ba0104fce7af02ce85877faea36facad23c0e720b9e515a6f117000701bb019d9502000601bb018320af220be706001901bb0111840102000010ed02000bf329fb09861f90f2ff80b712d6f89980a108bee597808f069cfdb3808b02eaa1dd808501d9adeb808371edabeddd33e09fc9931f86c692a50aacecdbb70986aee69d08d484f4c103828fccdf02f1aca6eb01e7d694b969a794f765000501d1018d86fd03000901d10181eedb03000501d10180afdf6facad23e4f320b9e515bcc50f000701d101a0b902000601d101bf20af220bf306001a01d101ec010200001f010430141301030302271f02010e14000806ab01dd02000bfb2a8309861fa5eaa29b9f12e3bfe1a9f908c4bff287b706a195a0b8d302ec95a682bd01dabffd9b8b72b9f2acd5348385b79b1f9bb6badd0ab3e7be9f098cb9d19508d9edf4990384939b8702f3a4d1b301e8f1f6d169edfbdf5e000501b801a4d3f503000901b801859ea303000501b8018186876facad23fcfb20b9e515cafd0f000701b801a2d102000501b8013be720af220bfb07001a01b801dc01000506ab010c872a8f09861fc59d9783bb12f6ab8de8bd08cd87fad2b306a7b984cdbf02ef82d3c69101dc9b98c3d773acdc8b8934b79e9ca71fbadef7b10abe9fd2bb0995c9f1c908e2cbb3dd038798d0c302f699919f01eadbc9f56ad895fb5b000501bb01c887a903000901bb018aa5cf03000601bb0187c36facad24a18720b9e515e0d10e000701bb01a5f502000601bb01a320af220c8706001a01bb01c50101000010bb02000c8d2a9509861fd4f6d1b7c912ffe0e487df08d1abfef7f106aacaf6d7f502f0b9aaa7fb01dd88e697fd73e690faa334d1aaceed1fcab395db0ac3bbdcc9099a9281e308e6fa93bf0388dbaba102f7d3b19501ebd0b3c76b8da38964000501e501d9e18303000901e5018ce9a503000601e501c8a16facad24b38d20b9e515ebbb0e000701e501a7c702000601e501c120af220c8d06001a01e501ba0102000001051416250b0131020f020203010e00000003060603020118018429131106010c0b021029000a0392010c912a9909861fdfb2a384fd138684c89ccb08d499acbbc506acd6edb49902f1b38ee99701ddd1efa5c1748cb499df34e2ddc5f11fd4eba9f70ac6f98dfd099d97b79f08e9eed3ab0389dd92b502f8cfc6b901ec9ea4d36bb0d6bd5b000501d301e5c7bf03000901d3018ec18903000501d30182f3b56facad24bf9120b9e515f2d70f000701d301a8d302000601d301d520af220c9106001a01d301b3010100000130100c1102011602170607030405011016000701c00110a902000c972a9f09861fef8bddb98b138fba9ebbed08d8bdb0e18306afe8dfbecf02f2e9e5cb8101debfbcf9e774c5e988f934fce9f8b71fe4bfc8a10acc95988b09a1dfc7b908ee9db38d038b9fed9302fa89e6af01ed938ea56be5e3cb42fdd78923f7a19912a2a3b109c8e7ef059184df02ce85870183b4936facad24d19720b9e515fdc10da6ed06bee103aaa501e2c976d73cf320af220c970ae50aa90983038101e701a5694d372321150f0b070503011310a8010201b9002f0101000100
      (by decide) ⟨740, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1381,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block21 (.nil))
      25 2058 0x10f07040115036c1a180a0a0e190e000c10860181298909861ce6cfa9a2ad11a3fcb2ae9b0cabfdb6a18107edb8c5b7f505e1a9bbba8902cf92ecbda701c98ba7beb169aabfacef2ff0b488e11cdd85d28709c9d79bad08afd4b2af08818cd8fb02e59c90e502d5d9c8a901d6aabda35c0006108001b8e9e120bcdecf13be85c90a9ab3d7069b9d9f02e4a5af76e1e571cda963aa83218e8120b9e513eee70983e906cfcd0381a301e79571c337851efb240b813e001901c1011383020005059801db02000b8f299709861d8ba086f1a311b9f9d0f7950cbbd6f0d58f07f7b7a4e4db05e8d39afd8702d2bd8ca1c901cb8b87addf6ab0badb8130ada6a9af1d81ca98e909d5ee88a308baa7adc1088ba4b8b502e8e2b9eb02d98c92e701d8bb898d60000601ea0193d8af20e685a113d6e9c709ee87ed04d7dc9702ce858777f8eb6facad21b88f20b9e51488890da6ed06d88303858d01e9bb76d737cb1efb230b8f3b001a01ea01da010200001e140a15031219020c0c032508040e0000001b24010818181601011e060b01130526000d01ed0193299b09861d95dbd8bed711c09db58c810cc09581ad9307faa4d2a8af05eadf91d9ab02d3b6f0e2e501cbd490bba36ad6ddfabd30bed9a0b31d8c82ad8509d9abb9d708bdace2fd088e98f8a102e9e4a0ff02da88a88b01d988fa995c000601ed01add3b320f1ebdd13ddf3eb09f1cdf904d9b3fb13000501ed01a3ff6facad21c49320b9e5148fa50da6ed06dab703869901ea8f76d737df1efb230b9323001a01ed01cf010100000302020c0f150301860717100c0d030815000514010d021a010e0a1404130401300c0309011011000b0aeb0195299d09861d9af9c1a5b111c3afa796b70cc2b489d99507fbdba98a9905ebe58d87bd02d3f3e383b301cbf8d582856ae9efca9b30c7b2dbf51d919eb79309db8a92b108beefbddb088fd3989702eaa594c902dac6b2dd01d9aff2df5c000601c101bad0f520f7defb13e1b8fd09f3b0ff04da9fed13000501c101b9c96facad21ca9520b9e51492f30da6ed06dbd10386df01eab976d737e91efb230b9523001a01c101c9010005068c01bf02000b9929a109861da5b592f2e511c9d38baba30cc6f29ab19907fec8d6cded05edf183e3e102d4edc7c4cf01ccc1de8fc96b9092e9d730d8e5d2f91d9bd6cbaf09dec7c3e508c1f4f3970892c7d88302eba6fbdd02dbc2c88101d9fde3eb60000601db01d4cbf92183c5b713e8c3a109f6f78b04dbf7d102ce858778e4dd6facad21d69920b9e5149a8f0da6ed06de850387eb01eb8d76d737fd1efb230b993b001a01db01be010200002f170217010e1802030202010c0c1a1303011218000707d00112af02000b9f29a709861db58ecda6f311d388e1cac50ccdcfb3b59f0882ecdaf3ab05f182f5ee9702d6a49ea6b901cdafabe3ef6bc9c7d8f130f2f285bf1dabaae9d909e3e3cdf308c6bd83b10896f6b7e502ece9d6bb02dcfce7f701daf2cdbd61000501b80148fbc4bf21959f9113f392d709fca09d04debba714000501b801a5bb6facad21e89f20b9e514a4f90da6ed06e1d30389bd01ec8b76d7389b1efb230b9f23001a01b801ae01000604ab01a729af09861dca85f0c1db11dfd0a9f49d0888c7b5fad305f59ae3a6df02d897e7a8f101cec1bdfef76c968e97e93195d7f3c71dc09b929109eadeb0db08ccc7eea9089cdfb7bd02eeeda4e302def592bf01dc8eafd556000601b801afbac721acec891481a79f0a83acb504e1eaef02ce858779fbe36facad2280a720b9e514b3b10da6ed06e6bb038bd501edb376d738c31efb220ba73b001a01b801990100050691010bab29b309861dd4c1c28f8f11e5f48e8989088bb4e3bea705f7a6da838302d991cbea8d01cf8ac78cbb6cbcb1b7a531a78aeacb1dcad3a6ad09ee9be28f08cfcda3e5089fd3f7a902efef8bf702dff1a7e301dcdca0e157000601bb01c9b5cb21b8d2c51488b1c30a86f2c104e3c2d313000501bb01a6f76facad228cab20b9e514bacd0da6ed06e8ef038ce101ee8776d738d71efb220bab23001a01bb018f01010000128b02000bad29b509861dd9dfaaf5e911e9868093bf088cebbaa09105f8acd5b19502d9cebe8adb01cfaf8bd39d6ccfc3878331afe4a68d1dcfefb0bb09effabae908d18ffec308a18e979f02f0afffc102e0afb2b501dd8399a760000601b801d6b38d21bec5e3148bf6d50a88d5c704e4aec513000501b801bcc16facad2292ad20b9e514be9b0da6ed06ea89038da701eeb176d738e120af220bad23001901b801128a01020000000bb329bb09861de9b8e5a9f711f2bbd6b2e108918fbec5cf05fbbec7bbcb02db8594ecc501d09cd9a7c36d88f7f69d31c9f0d8d31ddfc3cee509f596c4f708d5d88edd08a5bcf78102f1f2da9f02e1e9d2ab01ddf882f95e000501e60149fdabd321d09fbd1496c68b0a8dfed904e6f29b02ce85877afd9f6facad22a4b320b9e514c9850da6ed06edd7038ef901efaf76d738ff20af220bb33c001a01e601fb010100001f0518110204191302072a01010c0104060212000000110102051833150f0915030c0b020e2a000a01bf010bbf29c709861e88ebda92931285a782f1a50899d7c790cb0681e2abd0b702ddf2c2b09901d1f7f4d08f6dfbe1d4d131fe89bddf1dfeec8bb909ffced99308dee8af9108ae9ab6c502f4f88fdb02e4de929701dfe1d69d018fc4968147acb6eb21f3d2f113bad4e309c8e7ef04ebf9c702ce85877bfedb67d9bd22c8bf20b9e514ded909b6d706bee103929d01e2c976d739bb20af220bbf0ae50aa90983038101e701a5694d372321150f0b070503011311dd010101b5002b0101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1381,2,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 147 0xfad02000506019101000506018901000506010561010f810200051f01e30218020c033108090807300c020a010e050ee1020300000edd1a00050601db0100050601cf0100050601c10100050601bf0100050601b30100050601a90100050601a301000506019d010005060197020100000e83020100000dfd02100104031c101419340b050901020e05021f00430101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_03Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1381,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block23 (.nil))
      36 236 0x10ef0200052101df0201020e340611350101020a0505010101100510dd1600053701c70100050601bd0100053101b502180b0841182d0305020e02020c0f00053b01ab020c071b04110718110b0f1d190c0510a902030000109d180005060195020100001087021a090541031601012d02010904040503100502000010811f00050601e90100051c01e30223094503181601010804010109020e050200000fdb1700050601d70100051b01d102081e053409370a0403080a050fcf1000052101c7020100000fc5020a03041814120a0b08022e051402010210050fc3020300000fbb02012400450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1381,2,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block24 (.nil))
      36 307 0x13a502020202031401021207185c2d04032a07100513a30203000013870205080201015e010116023c08010101011818230c1208160513853800055901dd0100053201d3020403020f08440501240c0d0503041000061601cd021d0513072c13020411120d100b010e0502000012c11700052701b1020f0a2f0514070e0101011701150201020a0601020301160512af02030000129d22000506019302010000128d0700050601fd0100052001e102150801060e22181403120403250404010201120502000011c91b00051d01c50204170c09072902023e0c01010c0511c31200052701bb0100050601b70201000011af0202010e0a1502181204021603170d0904100511ad1c00051d01a10204012c051204021719110601020a020307011205119f02030000118702012000450101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1381,1,true⟩],1629,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 151 0xfad02000506019101000506018901000506010565010f810200052301e3020b010130180b010903180a0c01011007010112050ee1020300000edd1e00050601db0100050601cf0100050601c10100050601bf0100050601b30100050601a90100050601a301000506019d010005060197020100000e83020100000dfd02070a021d271c010201260b090f010e05021f00430101000100
      (by decide) ⟨814, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1381,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block26 (.nil))
      36 248 0x10ef0200052101df023a200611072c010312061a1202010101100510dd1600054501c90100050601bd0100053f01b50209010101480d04030f1e0403090705010102121500054301ab0203040400050101020b020c481847180128201801140510a902030000109d17000506019502010000108702131f0c200411050109101e0304040701100502000010811f00050601eb0100051801e30215064f12160e0c0405100a050200000fdb1300050601d70100051d01d102300c10140f060202221102170c050fcf1200052101c7020100000fc502040204050119240c5e060c032124080110050fc3020300000fbb02012400450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,false⟩,⟨1381,1,false⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block27 (.nil))
      36 303 0x13a5020a07071617020118110501011701061210050202140513a302030000138702120c1a11062a0103020b0d1305010a0f100513853600055501dd0100053601d30215010518010e220a241a0901070403011200061801cd0206030a0d011816611801260c07010609100502000012c11900051f01b10217011a17110808102907030e01070e0512af02030000129d1a000506019302010000128d0700050601ff0100051c01e10202010a311a0301062e05070705040e0502000011c91700052301c5020a07041b1503290402011701180d04040301120511c31800052901bb0100050601b70201000011af02010401010a0804021c7e0d01181810050202120511ad1e00051b01a10208110101010c24111b011b18021301031005119f02030000118702011e00450101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1373,1,true⟩],1665,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2318 0xd832b83098614a9ebf0d6e9099ed3f984c706e3a3faf2a3038a9bfdd6ed01ecc3fecddb7bf2ecfe8538a8c8e7eb21e5928b8d0ba1dbaeaf09ecc5dac509bce6eef103a4979e970394a2a4fb01fc8df8c152000a01b60199b1a503000a0b8b01bdf302000601b601d99775c28927968320a1dd17c0b50e000701b601c7e902000601b6018f2097210d8306001a01b60191010100000f8f02000d852b85098614acfbb8e1af09a089c8aca106e4a992f5e5038ad8c2e48b01ece8a888ed7c85f0b5b338b19be9dd21eaaaa5eb0ba3b8e1f909ee87a4f309bea18ee703a4d7e1d10394e0afcd01fcb4d4975a000a01ad019fa09303000901ad01bba99503000501ad018beed175d48f279c8520a1dd17c4830f000701ad01c8af02000501ad0141992097210d8507001901ad010f8e02000602dd019d2b9d098609b18d8088d906f0e7b39ffd0390af8082f301f09c99cec57dea99cddb39998080b522a8cce6d30bb899ccf10a809aa19b09cfdc8def03aade8b89039ac9afa5028085a09f4a000a08a801e5d2bb03000a0dd501b0ad02000501b0018df08977acd727e49d20a1dd17efab0f000701b001cef702000601b001912097200d9d06001a01b001ef0100050aff01eb02000da12ba1098609b3f89ed88d06f2f1e3a7810391a88a9daf01f0e4ecc4e97e90a0bcb739aaa6849922b2fd9c8f0bbbd4b4850a839db5f709d2d0cddb03abdf91fd039bc5c4c90280d2d7cb4e000a01ad01b4eefb03000a01ad0186f102000601ad019afd77d0e327f0a120a1dd17f6c70e000801ad018301000601ad01a52097200da106001a01ad01ea01000605d001a32ba3098609b5adedffe706f3f6fbaac30391e4cfaacd01f18995fffb7ea3a3f3e539b2f9868b22b895b6ed0bbdb1e7cf0a84df80a509d48aedd103ac9fd5b7039c83cf9b0280f9b3a14a000a01ad01bac1b103000901ad01c7f20200060af8018eb0b777e2e927f6a320a1dd17fa950f000701ad01d0c902000501ad0142af2097200da307001a01ad01e701000601ad01ad2bad098609bcb9fac6a906f990f3bc8d039493a8ece301f2bee5a7d57f82b588cb39de988fc522d28ebcc30bc684e9c10a8ca6f48b09dbae8d9f03aee2a6d9039eba84b50282bafdcf4a000a01ad01d6ddbf03000901ad01cc8abd03000501ad018f9bd978bd872894ad20a1dd188c9b0f000701ad01b8cd02000b01ad01ad01001a01ad01db0100060ca501b92bb9098609c4fbd6b4c506ffb083d1990396fec7bc9701f498de8ac17ff4c9d4df3a928a9af122f19fdcf70bd0b59efd0a95b0b29f09e48bcce303b1e5bbb503a1aec4a10284a3a3d34a000a01c901f8cc8303000901c901d18e8903000601c9019cb579a9ab28b8b920a1dd18a1ef0e000701c901bbd902000b01c901b901001a01c901cd010100000504010115170578130518042603030115000809cc010ecb02000dbb2bbb098609c6b1a5dc9f0780b59bd4db0397bb8cc9b501f4bd87c5d3018087cd8c8d3a9add9ce322f6b7f7d50bd292d2c70a96f1fccd09e5c5ecd903b2a5feef03a1eccef30284c9ffa950000501a8010509b201fe9eb903000901a801b6cdbf03000501a80190b1ef79bbb128bebb20a1dd18a5bd0f000701a801bc9b02000901a801200dbb03001a01a801ca01000602d701c52bc509860785cf93e6a50399e9e68bcb01f5f2d6edad0180e6dea0f33ac5fca69d2390b0fdab0bdae5d4b90a9eb9f0b309ece98ca703b4e8d09103a4a3848d02868bc9d745000a01af019abac703000901af01bad1c103000601af019d917a95cf28dcc520a1dd18b7c30e000701af01bee502000b01af01c501001a01af01bf01000506c5010700810eb702000dcd2bcd09860789e3f3f4ad039bdbfac0c301f783fcd9f50181b2ebfeab3ae8c8ade523a591e8a30be1dba2e10aa4c099eb09f2d28bff03b6eaddf903a69baed50287a6b8af4d000a01a801b1849f03000901a801bdeea903000501a80191f2f97adde728f4cd20a1dd18c5fb0f000701a801c0ed02000b01a801cd01001a01a801b601000603fe01d32bd30986078cf3bbfef3039d91c9e89d01f7f0f98bab0181ebf6a4b53b82c1b3bb23b4dab8bd0be6f3bdbf0aa984f8f509f780ebe103b8aca8a703a7d5cecb02889acbb145000a01ab01c1fbc103000901ab01c0a3f703000601ab01b3a77b93f92986d320a1dd18d0e50e000701ab01c2b302000b01ab01d301001a01ab01af010100000ea902000dd92bd909860790838489b9039ec7998ff701f8ddf5bce10182a580cabf3b9cbab99123c4a388d70bec8bd89d0aadc9d7ff09fbafcbc303b9edf2d503a98feec102898edeb34f000a01ab01d2f2e303000901ab01c2d9c503000501ab0192f3d57bca8b2998d920a1dd18dbcf0f000701ab01c3f902000b01ab01d901001a01ab01a8010200000ea302000ddf2bdf0986079392cc93ff039ffce8b7d101f9caf1ee970182de8af0c93bb6b3bee723d3ebd8f10bf1a3f2fb0ab28eb78909ffdeaba503bbafbd8303aaca8eb7028a82f1b5018ed9df9942cc81e126e3ea855c0008019b0105c58f93040005019b0193b4837c809d29aadf20a1dd18e6b90f0007019801c5bf0200090198011f0ddf03001a019801a201020000000df12bf1098601fc91e782b9018489a9e2e73c849ecfe92482c5c9bf0c80ecc3950abfdcd4a70a8ceacacb03bff49c8d03aef8ee990282c8c28f7a9487d542cc81e124f889b94c001101c20194f58d5d8ffb29e0f11986f70c000701c201ca9102000901c2011c0df103001a01c2018f01010000010515031818050d060f0912060c03020602120000001702050513300c050601051318061003102c000a02a5010df72bf709860184c2b488f13c9e97d5bf24928e99d90c8684ddf30ac4a1b3b10a9199aaad03c1b5e6bb03b0b38e8f0283b8a2897ac8edb3380005018c018884ef030012018c01b5bb5d8ffb29f2f71991e10b0007018c01cbd7020009018c011b0df703001a018c0189010005018c010dfb2bfb09863cafbdd9a3249cbecf950c89bfc5870ac7a4c88d0a948dea9903c2b6edaf03b1afa3b3028482e2857aec86c742cc81e12592d7931294ddc909c1dbd704a9c0f902cc8daf0195e0af5d8ffb29fefb1998fd0da6ed06b9f903ccdb01e1a175ff35d120971a0dfb0add0aa90983038101e701a5694d372321150f0b07050301130e8501010189003b0101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1373,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block29 (.nil))
      29 2376 0x60a8001a32aa309861ff6d6dfefcf139480ecdcc908dac69a92e706b1aaf9c9c302f3c288dbcd01def4b8b6fb74e1c89ce53589b88d8b1fec8887ed0aced882cf09a3f9e9a508f6faf2d1038bfdf8b702fcfea69b01edcbc8a16bffb88f42cc81e123ffe88562000901b80192a19303000501b80183d3b76edfe924f5a320a1dd1693950f000701b801adc902000601b801af2097220ca306001a01b801a5010006079201ab2aab0986208bbec0b5f713a0bf8d86e108e09cd7b1cf06b5bfd9d7cb02f5b49d90c501e085dea3c375add5fa9d35ac8494d32080e8f2e50ad5cdd0f709aa8092dd08fce3f2a9038e80869f02fef6d0e301eee6b6f96cc5eab75a000501bb0197a3bd03000901bb0195ce9b03000601bb01a99f6fa881258dab20a1dd16a1cd0e000701bb01afe102000601bb01d72097220cab06001a01bb019701010000109102000caf2aaf09862095f2b0d98b13a6de9d9bed08e387f6818306b7ca89decf02f6ada7ab8101e0ceb199e775d3dce8f935bdaa98b7208b99a8a10ad988b88b09ad83a7b908ffd8b295038f818d9302fff2e68701efb3eea56ce983cb64000501b801a3819903000901b80197a4df03000501b80184d4936fcc8d2599af20a1dd16a8e90f000701b801b0ed02000501b8013deb2097220caf07001901b801109002000602ed01bd2abd098620baa7f9d49113bccb95e5d708ecffa196f906beeeb1f79d02f9d58b87d301e2ccd3b7e576d8f4ecbb35f9efa5d520afc2e3b30ae596a19109b7ceaffb0989f091cf0392c4e5a90383a5b0c501f1c2efff6de49bd15a000501b501cc899b03000901b5019d93cd03000501b50185eaa970cab725c3bd20a1dd16c28b0f000701b501b4d702000601b501b12097220cbd06001a01b501f901000505cf01f302000cc12ac1098613c2eaa5fae308efeabfe6ad06c0f8e1fea102face95a28f01e395a6ae8976fefbdb97368b95a9b920b9f398ef0ae8d188a509bad1c4d7098ce4d1bb0393c5ec9d0384a1c5e901f290a7ab6e87b4e558000501b201d7e6f703000901b2019eea9103000601b201959d70eec325cfc120a1dd16c9a70e000701b201b5e302000601b201c52097210cc106001a01b201f20100050dd7010cc72ac7098613cc98fe9ab508f48badddbb06c488aa88e702fc83e4c9e901e482a2dfbf77b88681a136a58eaf8f20c9bbe9890aede9a38309bf96a3e1099193b19d039587b6cb0385dbe5df01f384baad6ebc9ac355000501b201e9b3c103000901b201a1abf703000601b201d5cb71a4d525e1c720a1dd16d4910e000801b201b501000601b201e32097210cc706001a01b201e901010000000cc92ac9098613cfa8c6a4fb08f5c0fd859506c58dc28ca902fcc0a9d78701e4a6cc9ad177cb89b8cf36ade1b18120ced483e70aefc6d6cd09c0d7ee8f0992cdd1930395c7fa85038699f0b101f3ab96836ecde78d5b000501b601efa2af03000901b601a2979903000501b60186eb8571b6db25e7c920a1dd16d7df0f000701b601b7fb02000501b6013eed2097210cc907001a01b601e50101000001070081000ccd2acd098613d5c7d6ba8708f8ac9bd4c906c797f293ad02fdb9b3f1c301e4ef9f90f577f190a7ab36bf87b4e520d984b9a30af381bde109c3db82eb0995c290ff0396c980f903879685d501f3f8cdaf6ef180a142cc81e124fb808b67000901b501a3eddd03000601b50195f971dae725f3cd20a1dd16defb0e000701b501b98702000601b501812097210ccd06001a01b501df010005039701d702000cd32ad3098613def6aed9d908fccd89cbd706caa7ba9df302feef83999d01e5dc9bc2ab78aa9acdb536d980babb20e8cd89bd0af899d8bf09c89fe1f50999f0f0e103988acba70388d0a5cb01f4ece0b16fa5e5ff58000501e2018cccd503000901e201a6afc303000601e201d6a77290f92685d320a1dd16e9e50e000701e201bad902000601e2019f2097210cd306001a01e201d6010200001d0104141206290402240f0a03080114000503ab01400107150310080e080215020115031818011213000b039501d52ad5098613e285f6e49f08fe82d8f3b106cbacd2a1b502ffabc8a6bb01e680c4fdbd78bd9e84e336e1d3bcad20ede5a49b0af9f78c8909c9e1aca3099bab90d70398cb8ee103898eb09d01f593bc876fb7b2c954000501b50192bbc303000901b501a79ae503000501b50187ebe172a2ff268bd520a1dd16edb30f000701b501bb9f02000601b501a92097210cd506001a01b501d301000504f001cb02000cdb2adb098613ebb4cf83f10982a3c6eabf06cebc9aabfb0380e197ce9501e6edc1aef378f6a8aaed36fbccc28320fdadf4b50aff8fa6e709cea68bad099fd9f0b9039a8cd98f038ac8d09301f687cf896fec98a758000501e001a4888d03000901e001a9dccb03000501e00188ac8f72d991269ddb20a1dd16f89d0f000701e001bcf102000601e001c72097210cdb06001a01e001ca0102000001190a0d1702110202010101210e03171000000001010102022a731f020210110f130601102a000b01da01e52ae5098613fb82b7b8cf0989afd3b18106d3d692bdc503838ff190ab01e8a390d6cd79d5b9bfd337a6ebcbbd2197a6fa8b0b87e2a8d909d5edff9309a6fd9087039ccfaab1038cff85ad01f7c999b770c49753000601db01c1b2b303000901db01adf4f503000501db018997b173b3af26bbe520a1dd178aa30f000701db01bfcf02000501db013ff92097210ce507001a01db01bb0101000003030103010d170805185e1702061331100000000204130515124f0218010a24000a02f0010cf92af90986149a9e88a28b0997c7ecbe8506de8a82e0d90387eda494d701eb8eafa6817b93dbe99f37fda9deb121cb9985b70b9988acbd09e4fde6df09b5c3cfa303a1d4ccf50391ebefe101faccae9351000901b60125fc86ff04000901b601b6a5c903000501b6018aedf574e7eb26f7f920a1dd17aeaf0f000701b601c58b02000601b601dd2097210cf906001a01b6019f010100000f9702000cff2aff098614a3cce0c1dd099be8dab59306e199caeb9f0389a2f3bcb101ebfbabd7b77bcce68fa93897a2e48721dae1d5d10b9ea0c79b09e9c2c5e909b9f2af8503a39697a30393a68fd701fbc0c195018ed9df9942cc81e1268dd3c91294ddc909c1dbd705b8e7af02cc8daf018baea3759dfd2789ff20a1dd17b9990da6ed06b9f903c6dd01e1a175ff40fb2097210cff0add0aa90983038101e701a5694d372321150f0b07050301130f96010201b900350101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1373,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block30 (.nil))
      28 2402 0x11030702012f15031403010146030e0f00070be30111dd02000bc929c909861e8cc7c1d8cd1287c4c181fb089ad9a998950682c1c0aba902de9de3888701d291eed1d16e89ade1cf3284a0b8811e82c6d4e70a80ecf1cd08dff2d78f08b5bdd69302f5a69d8502e794c7b101dffdab835b000601b801eac1bd21f7ebaf13cbcc850b000501b801ecc69903000501b8018e8568b3db22e6c920a1dd14f0df09bef106b9f90394fb17000601b801ed2097220bc906001a01b801dc01000605e801cb29cb09861e91e1b9ea97128ad4898cc1089c8ef8bfef0683c6d8aeeb02dedaa895a501d2b6988ce36e9cb198fd328cf3b9f31e87deefc50a82caa59708e1b4a1bd08b6f7f68902f5e6e0bf02e7d2d28301e0a486d956000501bb0147f6f6e721fdda9d13cefdbf0c000501bb01edb1bb03000501bb01a3bf6ed9e522eccb20a1dd14f4ad09c0c306b9f90395c117000501bb0139f72097220bcb07001a01bb01d701000502f601cf02000bcf29cf09861e9c95aa8dab1290f399a1cd089efa978fa30685d188b5ef02dfd3b2afe101d2feeb83876ec2b887d9329e99bdd71e928fa5810a86858cab08e4b7b69908b9ecb5f502f6e7e7b302e8cee7a701e0f1be85018ed9df99488fe1bb2289b7f913d5e0b36b000601bb0187ff02000501bb01ceb36ed9e522f8cf20a1dd14fbc909c3e706b9f90396cd17000601bb018b2097220bcf06001a01bb01ce010203000804ac01d129d109861ea1afa29ef5129482e1ac9308a0afe6b6fd0686d6a0b9b102e08ff7bcff01d3a394be996ed5bbbf8732a6ecbfc91e97a7bfdf0a87e2bff508e5f980c708bba6d5eb02f7a8aaed02e98cf1f901e19899db66adf4b55a000501ba018fa6e703000901ba01eff3a102cc8daf7ce3ed6ed9e522fed120a1dd14ff9709c5b906b9f90397931f000601ba01952097220bd106001a01ba01c901000504ac01c102000bd529d509861eabe392c289129aa1f1c19f08a39b8586b10688e0d0c0b502e18981d7bb01d3ebe7b4bd6efbc2ade332b892c3ad1ea1d7f59b0a8b9da78908e8fc95a308be9b95d702f8a9b1e102ea89879d01e1e5d18766d18dc95e000501b7019b84c303000901b701f1c9e503000501b7018ee16ed9e5238ad520a1dd1586b309c8dd06b9f903989f17000601b701a92097220bd506001a01b701c001000507ce010bdb29db09861ebbb0faf6e712a3d0c9e0f108a7bbf2fdbf068bf098cafb02e2bed0ff9501d4d8e3e5f36fb4ccd3ed32d28bc9831eb1a0c5b50a90b5c1e708edc0f4ad08c2c9f5b902f9eafc8f02ebc3a79301e2d9e4896785f3a75b000501bb01acd18d03000901bb01f48bcb02cc8daf7dcf8f6ed9e5239cdb20a1dd15919d09cdd306b9f90399f11f000501bb013ac72097220bdb07001a01bb01b30101000001070081000be729e709861edacccbe0a312b6adfaa09508affdceebdb06928fa8e08702e5a9efcec901d6b2dcc8df70a6e1a0813385fdd4af1ed0b1e5e90a9ae5f7a308f6cab2c108cba7b4fd02fcee90eb02eeb7e6ff01e4c28a8d67efbee365000501ba01cfeaa103000901ba01f98f9702cc8daf7ecfeb6ed9e523c0e720a1dd15a6f116000701ba019d9502000601ba01832097220be706001a01ba019901010000118102000bf329f309861ef9e89cc9df12c98baadfb908b8bfaad9f70698aeb8f59302e8958e9dfd01d88cd5abcb7198f5ec9533b9efdfdb1eefc3869d0aa596acdf08ffd3f0d508d484f4c102fff1a5c702f1aca6eb01e6aab09168d98a9f42cc81e122f383b56c000801ce0104fe92e302cc8daf7fd0c76ed9e523e4f320a1dd15bcc517000701cf01a0b902000601cf01bf2097220bf306001901cf01118001020000020e0703172c02380c0401030c13000801d301f102000bfb29fb09861f8ecffd908712d5c9cb89d108be95e7f8df069cc399839b02ea87a2d2f501d99dfb989371e583c9cd33dcbbe7a31f84a3f1950aac8bfb870985da9a8d08d9edf4990381f3b3af02f3a4d1b301e7c59ee9699fbcc75e000501d3018abeed03000901d30181bfeb03000501d30180a6af6ed9e523fcfb20a1dd15cafd0f000701d301a2d102000501d3013be72097220bfb07001a01d301f00102000005260a270401030116020a0e040f03031016000707a60110d902000c872a8709861fadebcdf9c312e8a6fbc8f508c6d7c3e6fb06a2e2a998a702ecf2c1a2a901daf7f3faff72d79895e13490adf2cf1fa3b591c90ab6bcb0c3098ee3d8a108e2cbb3dd0384f6c88b02f699919f01e9adc4ed6a8988835f000501b801add88103000901b80186c3b703000601b801a78b6ed9e524a18720a1dd15e0d10e000701b801a5f502000601b801a32097220c8706001a01b801d801000505e6010c8d2a8d09861fbdb9b6aea112f1d5d3e8c708caf8b1de8906a5f1f1a2ed02eea890ca8301dbe4f0acb57390a2bbeb34aaa6f8a51fb2fde1e30abbd4cba10993a8b7ab08e6fa93bf0386b892b902f7d3b19501eaa1d7ef6abdede15b000501b801bfa4cb03000901b80189859d03000501b80181e7b96ed9e524b38d20a1dd15ebbb0f000701b801a7c702000601b801c12097220c8d06001a01b801cd01010000000c912a9109861fc7eda6d1b512f7f4e3fdd308cde3d0adbd06a7fca1a9f102efa19ae4bf01dcadc3a2d973b6a9aac734bbccfc891fbdae979f0abf8fb2b50996abcc8708e9eed3ab0387b999ad02f8cfc6b901eaef8f9b6ae186f561000501bb01cb82a703000901bb018adbe103000601bb0192ad6ed9e524bf9120a1dd15f2d70e000701bb01a8d302000601bb01d52097220c9106001a01bb01c50101000010bb02000c972a9709861fd7bb8f86931381a3bc9da508d284bea4cb06ab8be9b4b702f0d6ea8c9901dd9abfd48f73efb3d0d134d5c681df1fccf6e7b90ac4a7cd93099af0ab9108ee9db38d0388fae3db02fa89e6af01ebe3a29d6b95ecd364000501bb01dccef103000901bb018d9dc703000501bb0182d2db6ed9e524d19720a1dd15fdc10f000701bb01aaa502000501bb013cf32097220c9707001a01bb01ba0102000010ad02000c9f2a9f09861feca2efccbb138de1dcc7bd08d7dafbc3b306afa0c9c2bf02f2c8fec19101deabe5c0d774bbc1ae8934f89289a71fe1d7d2b10acb9d9bbb09a0f6d4c908f486b2e5038afcf1c302fc8290f701ecfe90f56bdc9efb42cc81e123f48aa91294ddc909c1dbd70590cacf02cc8daf0183a8c36ed9e524e99f20a1dd168bf90da6ed06b9f903acbd01e1a175ff3d9b2097220c9f0add0aa90983038101e701a5694d372321150f0b070503011310ac010201be00350101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_03Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1373,2,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 187 0xfa10202032a07121e1804140314020c050200000f99160005060193020100000f0600067201f10100050601ed0100050601e90100050601dd0100050601cf0100052501cd020d0305060104113309080403181c08070202010114050ecb1a00051d01c10100051d01b902221a2c0411020224020a021a0c050eb7020300000eb11800050601ab0100050601a5010005060191020100000e8b02034913010103090f110402060e02030110050200000e8702012100430101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1373,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block32 (.nil))
      36 200 0x10f302290103011a2607030f020304300c060202010101140510f11b00051d01db02171102081818090804011a0e060303110501120510d90203000010cf1e00050601c90100050601bd0100050601af0100050601a70100050601990201000010930700050601fb0100050601f50100050601eb0100050601e90100050601e10100050601d90100051e01d5022b11180819080202032c030d01010a0110050200000fcd020100000fbd02090609051414100c160101182504020203011205023500450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1373,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block33 (.nil))
      36 193 0x139f0200050601f50100050601eb0100050601e50100050601d90100050601c90100050601b30100050601a90100050601a30201000012950700054001f702040310190612061205011917010e0a01100511f51600051f01df020503010102031107305c1c11010402180a070404140511dd1a00052d01db0100050601d10100052701cd0242050111011d01210804010101180427120005010101160511cb0203000011c30b00050601b501000506019b02010000118302010900450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1373,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 185 0xfa1022e021601010e1b06060507080c050200000f99160005060193020100000f0600067001f10100050601ed0100050601e90100050601dd0100050601cf0100052501cd02100c0c170d0e0a1402010118070f01040d07010114050ecb1a00051b01c10100051b01b90207140b0e1208592037120a050eb7020300000eb11600050601ab0100050601a5010005060191020100000e8b0201091010200b0605010514210205080110050200000e8702012100430101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1373,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block35 (.nil))
      36 207 0x10f302020402020329040201762c0402181603100510f11700051701db020e242f0114031a030d0106020c0510d90203000010cf1800050601c90100050601bd0100050601af0100050601a70100050601990201000010930700050601fb0100050601f50100050601eb0100050601e90100051d01e3021e01011c080b014404220e010c050fe1020300000fd91800052001d502130c1904121601031503181503090107070112050200000fcd020100000fbd020605250a0318482d030410041c050a061005023500450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1373,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block36 (.nil))
      36 194 0x139f0200050601f70100050601eb0100050601e50100050601d90100050601c90100050601b30100050601a90201000012a502160401192e0204111a16140301040e0512a30203000012952000053801f702070106301f0e02011813040111080e0511f51400051901df0217040217012f010e2002020f07010e0511dd1400052301db0100050601d10100051d01cd0208150817161a0104141107190c0511cb0203000011c31800050601b501000506019b02010000118302010900450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1373,1,false⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block31 (.cons fangEightIntervalAt1321component_03Block34 (.nil)))
      30 2355 0x13fb021f1617110102020202330a0203060101100513f70203000013bf021e000b13f4010405141220025f140104141e08040704100008129a0113f702000ae528e509861c88b6cae9d910ebbaacf2cf0c83cea088dd07d3e0abd78105cebe8efbc504819a8ad89f02c6cae3f2ab01c3f9d5c4cd66d28291d32ed3e9d9bd1bff8c9c8b09aaaeded90894a3d19307ecdd9a8702dc8bf0b102cef4b3ad01d0edc3b75ef7cd9945cf96bd1fd2c4b312fea98509f9839b7b000501c101db989373ddb16facad61adaf20b9e520a1dd13bca308eced06bee102f9cf01e2c971c335f91efb250ae52a001a01c101f601000504c6010af728f709861cb7a08487f31187c6b5d1c50c97d6efba9f07e0c2f5bcab05d7ece79b9702caebd1e9b901c6c0cad8ef67fda183f12fa1d4eabf1cade68cd909b9f7aef308a1f1eeb107f9e9b9ad02e0d0cfbb02d3a3938f01d3c9fcbd5d00060efb01c3a9bf2087aa91139dffd70a89cf890f000501c401dfdbb1759ebb70e68f62cfe520eff720a1dd13dce108fbcf06c9cb02fec501e5c371c336d31efb240af72a001a01c401bb01010000139d02000b81298109861cd1a1dcdfe51197949e86a30ca2e9f0f29907e7cf8282ed05dd86dface102cd9aababcf01c7f69a80c968dcb298d72fccf3f3f91cc7df92af09c2cab0e508a9b9e29708818cd8fb02e393a0dd02d5d9c8a901d58bc6eb66000601c40183ecf920a4d4b713afcca10a92eaff0686f4c302e29d977689dd71cda963aa83218e8120a1dd13eee70983e906cfcd0381a301e79571c337851efb240b813e001901c101139c020005068201f302000b8f298f09861cf5d7a5daeb11ad8196d08d0cb2b7d9a6f707f1c6ad98e305e4ab87c5af02d0c28f88a101c9f4bc9ec769e1ca9c993089b981971cec88cdc109ced899eb08b484ead9088ba4b8b502e6d6f8f302d98c92e701d79ac8c560000601be01de989720cddcb913c89def09ee87ed04d49fbf13000501be019ff36ed9e521b88f20a1dd1488890da6ed06d88303858d01e9bb75ff37cb1efb230b8f23001a01be01f20100060abb0193299309861d808b95fdff11b3a0a6e5990cb6f2c0a3db07f4b1cbe89705e6b5b7ccb302d1bb99a2dd01cabd8f94eb6a87d18af5309adf84fb1cf6b982fd09d29380ff08b787ffb5088e98f8a102e7d7ffe702da88a88b01d7e7fff15c00060c8701f7fffb20d9ba9513cfa2f309f1cdf904d5f68313000501be01cae76ed9e521c49320a1dd148fa50da6ed06dab703869901ea8f75ff37df1efb230b9323001a01be01e70100050c87010b95299509861d85a58e8fc911b6afeeefdf0cb98ff3e28d07f5e79b8ff105e7bacfcff502d1f7deaffb01cae1b8cffd6a9ad4c2a330a3b286ed1cfbd19ddb09d3f0b4c908b8c9c9e3088fd3989702e898c3a102dac6b2dd01d88edbc75d000601c50184f3ed20dfa98313d2e5b509f3b0ff04d6e1a502cc8daf77e0a16ed9e521ca9520a1dd1492f30da6ed06dbd10386df01eab975ff37e91efb230b953b001a01c501e10101030007068101d702000b99299909861d8fd8feb2dd11bcceff84eb0cbdcadadef107f8d2b9dfa505e9c4ffd6f902d2f0e8cab701cbaa8bc6a16ac0dbb0ff30b4d88ad11d8681d39709d7ab9bdd08bbccdebf0892c7d88302e999ca9502dbc2c88101d8dc92f360000601c1019edbd120eb86df13d9eab909f6f78b04d8b7e913000501c1018b956ed9e521d69920a1dd149a8f0da6ed06de850387eb01eb8d75ff37fd1efb230b9923001a01c101d601000501c101c702000b9f299f09861d9fa6e6e7bb11c5fdd7a4bd0cc4a2f59a8707fcf3a7d6b305ecd4c7e1bf02d4a6b7f29101cc9787f7d76af9e5d78930ced190a71d95caa3b109dcc3b6bb08c091bdc90896f6b7e502eadb94c302dcfce7f701d9d0a5f560000601c101c5b7a720fcd3a913e4b1ff09fca09d04daf9cf02cc8daf78cbc36ed9e521e89f20a1dd14a4f90da6ed06e1d30389bd01ec8b75ff389b2097230b9f3b001a01c101c601000501c101b102000ba729a709861db48ec7ade311d2bbf7ced50ccd98c393cf0882c9e4f59b05f0e9a7efc702d698cca78901cda8ade49f6bc5f3b4c130f19d97ef1daaab8ea909e3b984e308c697e781089cdfb7bd02ecdda2ab02def592bf01daeb94cd60000504b00148f986ef21948ee113f2bc870a83acb504dea6d714000501ba01a1ab6ed9e52280a720a1dd14b3b10da6ed06e6bb038bd501edb375ff38c32097230ba723001a01ba01b00102000012a702000bab29ab09861dbec2b7d0f711d8db87e3e10885b583c4cf05f2f3d7f6cb02d791d6c1c501cdf180dac36bebfaa39d3182c39bd31db4dbc3e509e6f3ebf708c99afbdd089fd3f7a902eddea99f02dff1a7e301dbb8cbf963dfc5b746b0a1c7219fecbd1398e69f70000501be01dffd9b03000501be01cc9f6ed9e5228cab20a1dd14bacd0da6ed06e8ef038ce101ee8775ff38d72097220bab23001a01be01a6010200000107008112a102000bad29ad09861dc3dcafe2c111dbeacfeea70886ead2eca905f3f8effa8d02d7ce9bcee301ce95aa95d56bfefddacb318b969dc51db9f3dec309e8d19fc108cadcc68b08a18e979f02ee9eecd902e0afb2b501dbdfa7cf63f1928146bcd6f121a5dbab139c97d974000501b801e0e8bd02cc8daf79e1d96ed9e52292ad20a1dd14be9b0da6ed06ea89038da701eeb175ff38e12097220bad2b001a01b801a001020000000bb329b309861dd3aa98979f11e599a88df9088b8bc0e3b705f788b884d302d983eaf6bd01cf82a6c78b6cb88880d531a58fa39b1dc9bcaedd09ede9ba9f08cfa1a59508a5bcf78102efe0b78702e1e9d2ab01dcd3bad15d000501d20146e1f6ef21b7a7f513a6ac870c000501d201e3aaa302cc8daf7aa2876ed9e522a4b320a1dd14c9850da6ed06edd7038ef901efaf75ff38ff2097220bb32b001901d2011291010100000f08010118182d02190809070c0b01011017000a01bf010bbf29bf09861df2c5e980db11f7f6d8cd9d0893cd9cd1d305fda7c899df02dbef89c5f101d0dc9fa9f76daa9ccce931d981aec71de8cdcf9109f899efdb08d8aae3a908ae9ab6c502f2e3cbe302e4de929701debbe0d5018ed9df9947acb6eb21dac18913bad4e309c1dbd704e8adef02cc8daf7ba2e367d9bd22c8bf20a1dd14ded909b6d706b9f903929d01e1a175ff39bb2097220bbf0add0aa90983038101e701a5694d372321150f0b070503011311f3010101b500330101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1367,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2139 0xd9d2b97098614c6f091cfa509abed93d2cb06ecfadb9ab7038ecf86c69901ef95eaaa8f7da3e8bad138f980f7df2295b3e1b90bb1e6cb9309face959109cfdc8def03a8efb1db039ac9afa501fef6849d52000a08ce01cff8f103000a0cc901a3c702000601ad01a0db77acd727e49d208fd717efab0e000701ad01cef702000501ad0142912085210d9d07001a01ad01fb010006038801a12b9b098609aed6e78ae706ef83f6a1c3038fc7cd83cd01efde94cefb7dc9da84e5398a9da58b229fdeafed0bb59fbacf09fdcfd1a509d2d0cddb03a9eff0b7039bc5c4c901ffc390a14a000a01db01b4eefb03000901db01c3f99303000601db01cbb777d0e327f0a1208fd717f6c70e000701db01b5c102000b01db01a101001a01db01f501010000090402031811170805070704013c0c1400051401030401181008080c046f0301052d1b011011000b0de001a32b9d098609b08bd0e6f506f088c3e589039083f0a2a701f082a9e1b17ddcd2e9ef3992ebbbe122a4f3d7870bb6fbf2ad09ff90afaf09d48aedd103aab08fe5039c83cf9b01ffe9d6a34a000a01ad01bac1b103000901ad01c4e3f903000501ad018de0e577e2e927f6a3208fd717fa950f000701ad01b68302000b01ad01a301001a01ad01f301000609c101ad2ba7098609b793e1b3bb06f59fc7b6e70392b1a0bbe901f1b793bdbf7ebbaee3a139bdf2ad8f22bede9b890bbfca89830a86d485e109dbae8d9f03acf1accb039eba84b50281aab4ad4a000a01b001d6ddbf03000901b001c8f902000606ec018ecbcb78bd872894ad208fd7188c9b0f000701b001b8cd02000b01b001ad01001a01b001e701000505c101d902000db92bb3098609bfd0dbdc8f06fbbb98cc8b03959af3f48501f39092ac837fad83c1dd39f1c7b59322ddde86a50bc9f4d7b70a8fd8ba9d09e48bcce303aff2e8df03a1aec4a1028391d8b94e000a01b401f8cc8303000901b401cdfadb03000601b401cbdf79a9ab28b8b9208fd718a1ef0e000701b401bbd902000b01b401b901001a01b401d801000901b401d702000dbb2bb5098609c185c5b89d06fcbfe68fd10395d79792df01f3b4a7beb97fbffca6e739fa95cbe922e2f3adbf0bcbd18f950a919998a709e5c5ecd903b0b3888d03a1eccef30283b89ebb4e000a06d801fe9eb903000901b501cee502000601b5018fe18d79bbb128bebb208fd718a5bd0f000701b501bc9b02000b01b501bb01001a01b501d601020000010700810ecb02000dc52bbf098609c88dd684e30781d6e9e1af039884c7aca101f4e9919ac701809ed8a0993aa59cbd9722fcddf1c10bd49fa5eb0a98dceed909ece98ca703b2f4a4f303a4a3848d0284f8fcc559000a01a8019abac703000901a801bad1c103000501a80190cbf37a95cf28dcc5208fd718b7c30f000701a801bee502000901a801200dc503001a01a801ca01000602d301cd2bc709860785e99fefc70399f5d4a78901f5f9e5e49f0180eabbb4c13ac7d597ef2391b38ea90bdb9184e30a9edfe78109f2d28bff03b4f5a2ab03a69baed502869394cd45000a01ab01b1849f03000901ab01bdeea903000601ab01a1ab7adde728f4cd208fd718c5fb0e000701ab01c0ed02000b01ab01cd01001a01ab01c1010100000ebb02000dd32bcd09860788f788ba99039baabe839701f6e6a59bc10181a3a5e3df3ae1bfdbf123a0f383f70be0a6abfd0aa3a2819f09f780ebe103b6b680b503a7d5cecb028786e6d34f000a01a801c1fbc103000901a801c0a3f703000501a80191e1b57b93f92986d3208fd718d0e50f000701a801c2b302000b01a801d301001a01a801ba01020000000dd92bd30986078c84f184eb039cdfa7dfa501f7d2e4d2e30181dc9092fd3afbaa9ff323b0b2f9c50be5bbd3970aa7e49bbd09fbafcbc303b7f6debf03a98feec10287fab8d94c000901a80126d2f2e304000901a801c2d9c503000601a801a1bf7bca8b2998d9208fd718dbcf0e000701a801c3f902000b01a801d901001a01a801b301000601a801df2bd90986078f92d9cfbd039e9491bbb301f8bfa48a85018294fac29b3b9594e3f523bff2ef930bead0fab10aaca6b5db09ffdeaba503b9b7bcc903aaca8eb70288ee8adf018e89f68b4a000502e501eb93e903000801a10105c58f9304000501a10192e1c97c809d29aadf208fd718e6b90f0007019e01c5bf020009019e011f0ddf03001a019e01ad01000602e201f12beb098603a2b2cecfdd01fb84e2afeb0183bfb9cff53be2d4affb23eeb2cffd0bfa90efff0ab9ed84b50a8ceacacb03bdf9d6e703aef8ee990282c8c28f79cfddbf42a6e1e324f889b94b001201c401a1e75d8ffb29e0f11986f70b000701c401ca9102000901c4011d0df103001a01c4019901010000140103010b12182a031202011d01180110000000080b0102030212060828174701020e28000a03c3010df72bf1098601fbf1a1e78d0183f8a3ff933bfcbef3fd23fdf2c5cb0bffa697990abeaf9ed30a9199aaad03bfbab4f103b0b38e8f0283b8a2897a84a5d942a6e1e3258884ef46001101920194e1f15d8ffb29f2f71991e10c0007019201cbd70200090192011c0df703001a01920193010006019201fb2bf5098601849e95c9a73c8ddba1a924889d93ff0c82df86d50ac1b0dae70a948dea9903c0baf3cd03b1afa3b32e0006019201a7ab9503001a0192018ccd5d8ffb29fefb1998fd0b0007019201ccdb02000b019201fb01001a0192018f0100050192010dfd2bf709860184b18eaeb13c96a9b7ff248db2bb990c84bbbeb30ac2f1b8f10a95c88a8f03c0fb92fb03b1edae8501c6f4a5a97ab8edf342a6e1e31e91cfad128ac99b09bcb2c504a78bab02cad3cd0195a1fb5d8ffb2a84fd199ccb0da6ed06b6ab03cd9d01e0a375bd35b320851b0dfd0ad70aa90983038101e701a5694d372321150f0b07050301130e8d0101018f00370101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_03Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1367,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block39 (.nil))
      31 2481 0xcab2aa509861ff9c4f8d1a51395dcc8b0e308dbaa89d0ad06b1f49890a102f3e3adf08f01df88b5908974ec83b997358e98ebb91feef5a6ef0acfd1e2a509a4e4a2d708fce3f2a9038ca1b69d02fef6d0e301ede0edab6c898ee55c000501bb018384f703000901bb0192dc9103000501bb0183df9d6fa881258dab208fd716a1cd0f000701bb01afe102000601bb01d72085220cab06001a01bb01a501010000109f02000caf2aa909862083f2fff4e1139bf899c68708de93dd88c906b3fdb397ad02f4dbf4adc301dfd0dfb4f57591f583ab359fb598e51ff99ff5a30ad38ad1e109a7e5deeb08ffd8b295038da1f4f902fff2e68701eeadf9af6cac94a164000501bb018edc8b03000901bb0194b1dd03000501bb018489f96fcc8d2599af208fd716a8e90f000701bb01b0ed02000501bb013deb2085220caf07001a01bb019e01000501bb018702000cbd2ab7098620a89499b0f313b1d8f5d0c508e885c18dab06bb9dd1f09702f881eb84b901e1cdf3b5ef7696c2c6f135dbd8b7bf209db587d90adf91d7f309b2aaf1b10989f091cf0390e3d0bb0383a5b0c501f0bbe3bd6da6e7b35e000501bb01b7cd9103000901bb019a9da703000601bb019fbb70cab725c3bd208fd716c28b0e000701bb01b4d702000601bb01b12085220cbd06001a01bb018601020000108102000cc12abb098620b2c2a0d4af13b7f4c6e5e908eaef94c5c706bda6ecf7a302f8fab1c1ed01e2969ddadb76bcb4918535ecf4e4eb20a7dfd68d0ae2cac7af09b5acadc5098ce4d1bb0391e48f970384a1c5e901f188efc16dc9ecef64000501b901c3a4a503000901b9019bf2f303000501b90185ca9770eec325cfc1208fd716c9a70f000701b901b5e302000601b901c52085220cc106001901b9011080010204000705e601f702000cc72ac1098613c19e80c5df08ef8dd1d9f106c0b4d5c1f502faaf9b9dfb01e382dd91fd76f59ec0a33686dfa8ed20b79fcbdb0ae7dfeec909b9eec7e3099193b19d0393a4eda10385dbe5df01f1fcc1c76dfeb58958000501b201d4e78303000901b2019eb3a503000601b2018aa171a4d525e1c7208fd716d4910e000801b201b501000601b201e32085210cc706001a01b201f601000602fb01c92ac3098613c4abe990b108f0c2bbb5ff06c1b9a385bb02faebbebcd501e3a6f2a4b3778897a5ad368fadbfc320bcb4f2f50ae9bca6a709bbafa5ed0992cdd1930393e58ccf038699f0b101f2a387c96e8ff7e754000501c901dad2cd03000901c9019f9e8b03000601c9019fcf71b6db25e7c9208fd716d7df0e000701c901b7fb02000501c9013eed2085210cc907001a01c901f3010100006f05024a16280504011501030c1200070aa4010fed02000ccd2ac7098613cac7baa5d508f3ac8eee9b06c3c2be8cc702fbe484fa8901e3ef9cc99f77ae88efc136a0c9ecef20c6dfc1a90aecf595e309beb0e2810995c290ff0394e5cbab03879685d501f2f093cd6eb2fda359000501b201e6a9e103000901b201a0f3d703000501b20186caab71dae725f3cd208fd716defb0f000701b201b98702000601b201812085210ccd06001a01b201ec01000602eb01d32acd098613d3f0f485cb08f7cacc82c506c6d0a6d79902fd98eed69701e4dbdc80c177e6f39edf36bab4b0f120d69fb6f70af28abcfd09c2f2fc9f0999f0f0e10396a6a9b50388d0a5cb01f3e3e5d36ee7c5bd54000501b901f7ecbf03000901b901a3b48903000601b9018ab57290f92685d3208fd716e9e50e000701b901bad902000601b9019f2085210cd306001a01b901e301000902eb01e102000cd52acf098613d6fedcd09d08f8ffb5ded306c7d4f49adf02fdd591f4f101e4fff192f777f9ec83e936c382c7c720dbb4de910af3e6f4db09c4b3daa9099bab90d70396e6c8e303898eb09d01f48aabd56ef9889b42a6e1e324fdd88960000901b201a49eef03000601b2019fe372a2ff268bd5208fd716edb30e000701b201bb9f02000601b201a92085210cd506001a01b201e001000602eb01db2ad5098613e0a896b09308fd9df2f2fd06cae2dce5b102ff89fbd0ff01e5ecb0ca9978b2d6b38736dced8bc920eaf4d3df0af8fc9bf509c8f5f4c7099fd9f0b90398a7a6ed038ac8d09301f4fdfddb6fadd0b554000501b9018f9ae703000901b901a6dfa103000501b90187dfed72d991269ddb208fd716f89d0f000701b901bcf102000601b901c72085210cdb06001a01b901d701010000010700810fc902000ce52adf098613efeda1a5ad0984a683bfc306cff9e0b78f0381b7abeac101e7a19aa6a77991b2acb93787f3fcf72184df97e10b81cab2cb09d0b9caf909a6fd9087039ae8c3d3038cff85ad01f6bedbe570859e61000601b301acb4d903000901b301aaf59f03000501b30188cad373b3af26bbe5208fd7178aa30f000701b301bfcf02000501b3013ff92085210ce507001a01b301c80100050684010cf92af30986148ef7b78fe10992b6a4d8cf06daa7e7dacb0386928c9dc501ea8aeddec37aceea9f9d37de81dfd321b8b49fe50b92e6dff709dfc0f7dd09b5c3cfa3039feafd9f0391ebefe101f9c097f951000a01b601e6e8bd03000901b601b3a19b03000601b601a09f74e7eb26f7f9208fd717aeaf0e000701b601c58b02000601b601dd2085210cf906001a01b601ab010005039b01a302000cff2af909861498a0f0efd70996d4e1ecf906ddb5d0a59d0387c6f5f9d301eaf7ad95e57b87d4cebb37f7eca3d521c7f495b30b97fc879109e48391fb09b9f2af8503a1abdba90393a68fd701fab3e9ff54000901e50125f8ab9b04000901e501b5e1cd03000501e5018ae0a9759dfd2789ff208fd717b9990f000701e501c6dd02000501e50140fb2085210cff07001a01e501a201020000110404050e0430150404012c04100801100000006f0405181701111a02020118120401010c040801142e000a02f0010d832afd0986149ebcc284fb0999beb5a59506dfbeebaca90388bfbcb78701ebbfd7bad17badc698cf388988d18121d29ee3e70b9bb4f6cd09e784ce8f09bce6eef103a2ac9a850394a2a4fb01fb80f68351000a01b6018482af03000901b601b7b79903000601b6018b8575c289279683208fd717c0b50e000701b601c7e902000601b6018f2085210d8306001a01b6019d010100000f9b02000d852aff098614a1caaacfcd099af39f81a306e0c3b8efef0388fbdfd5e101ebe3eccd877bc0befdd93891d6e7d721d7b48b810b9d91aeab09e8c5ac9909bea18ee703a2ecb9b30394e0afcd01fba7bc85018e89f68b42a6e1e32689edf9128ac99b09bcb2c505b8a1ff02cad3cd018ba0b375d48f279c85208fd717c4830da6ed06b6ab03c8af01e0a375bd41992085210d850ad70aa90983038101e701a5694d372321150f0b07050301130f9a010201b900370101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1367,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block40 (.nil))
      30 2253 0x11df02000bcf29c909861e8ba1d1a1c11286e0fdc7a7089aac8ac3a90682a0a9ed8d02de8ed8ebe301d288e8c0d56e84cf8fcb32828cd8c51e81a19bc30a80b5dec108dfc2bb8b08b9ecb5f502f59693d902e8cee7a701dff3d8cf65e391815f000501cd01f6b0ab03000901cd01ecabbd03000501cd0188d96e9bef22f8cf208fd714fbc909c3e706b6ab0396cd17000601cd018b2085220bcf06001a01cd01de0102000010010118130a0f771d1602190c12000b039d01d129cb09861e90b8d4f39f1289eee691f9089be0f49fb70683a4f7b0d302decafc8abd01d2acfdd38b6e97c7f4d5328adaef9b1e86b6c2dd0a8292969f08e183999508bba6d5eb02f5d6b38702e98cf1f901e09a9ed165f4d3df42a6e1e321fc9bf562000901ba01ed96a303000501ba019e876e9bef22fed1208fd714ff9709c5b906b6ab03979317000601ba01952085220bd106001a01ba01d9010005039d01d102000bd529cf09861e9ae6dc96db12908ab7a79d089ecac7d7d30685ae92b7df02dfc3c2c7f101d2f5a7f7f76ebdb9bee9329bf79cc71e90e191910a85cb85db08e484d5a908be9b95d702f6d6f1e302ea89879d01e0e7aad56697d99b5e000501e30187f38903000901e301eeebef02cad3cd7cc8e36e9bef238ad5208fd71586b309c8dd06b6ab03989f1f000601e301a92085220bd506001a01e301d0010200000f0a16020f050307101801330a03091400050db1012d1b1305030e041b1305170108110e0f000a0db3010bdb29d509861eaaabe78bf51299b3f1879308a2e984ebfd0688bbfb82b102e0f8aca3ff01d3e1e7af996ef6a3ee8732b5e1e0c91ea0a186df0a8ae0acf508e8c6efc708c2c9f5b902f897cfed02ebc3a79301e1dafcdb66cca1b55b000501ba0199b5e703000901ba01f1aca102cad3cd7d88ed6e9bef239cdb208fd715919d09cdd306b6ab0399f11f000501ba013ac72085220bdb07001a01ba01c30101000011a902000be729e109861ec9b5fcf6a912ac86e4c6ff08aba5ff94d1068ed7cc97d502e3e1ffdc9b01d5bae69ddd6fe7f8ccc332e9b6e8cd1ebfa0f1fb0a958afba908f1cba48308cba7b4fd02fb998c8102eeb7e6ff01e3c2a0e767b5b1e964000501b701bcbba303000901b701f6ad8502cad3cd7e89816e9bef23c0e7208fd715a6f109d7bf06b6ab039d951f000601b701832085220be706001a01b701a801000507a1010bf329ed09861ee8c092e0dd12bed9d886eb08b3e2f9bda50694f39dacf902e6cbd394b701d793e58ca170d9cdaaff339d8bf0d11edea0dd970a9fb5c9dd08facfd8bf08d484f4c102fe9ac89502f1aca6eb01e5a9c4f3689ec29d5b000501b701dfc0df03000901b701fbade903000501b70189956e9bef23e4f3208fd715bcc50e000701b701a0b902000601b701bf2085220bf306001901b701118f0200050ac3010bfb29f509861efd9ca1a7d512cb90fab1b308b9b6a0addd069985d3bb9102e8bce08f9f01d8a4b9d5f971a5b0bfa733bfc4cba91ef2f5f9ff0aa6a7a8d50980d2d0e708d9edf49903809bc5cd02f3a4d1b301e6c3dcfb68e4cd9542a6e1e322f6ef8763000801bb0104fed98102cad3cd7fdecd6e9bef23fcfb208fd715cafd17000701bc01a2d102000501bc013be72085220bfb07001a01bc01ff01000a01bc01872a8109861f9ca6b7928912dde3edf19f08c1f39ad6b1069fa1a4d0b502eba6b3c7bb01d9fdb8c4bd7297859de333f399d3ad1f91f5e59b0ab0d1f7890989d785a308e2cbb3dd03839d81e102f699919f01e8ab818769cdddc95a000501bc0199f4c303000901bc0183d9e503000501bc0180dee16e9bef24a187208fd715e0d10f000701bc01a5f502000601bc01a32085220c8706001a01bc01e70101000001070081000c8d2a8709861fabebc287a312e78da7d19508c691d7eadb06a2af8d9b8702ecdb9da3c901dae9f7fbdf72cfefcd81348d8497af1fa1b5dae90ab5e79ea3098e999fc108e6fa93bf0384dddfeb02f7d3b19501e99ed38d6a82a5e365000501bb01abb7a103000901bb01869a9703000601bb019eeb6e9bef24b38d208fd715ebbb0e000701bb01a7c702000601bb01c12085220c8d06001a01bb01db01000502f301d502000c912a8b09861fb699c9aadf12eda8f8e6b908c8fbaba2f706a4b8a8a29302edd3e3e0fd01dbb2a2a0cb72f5e19795349ea0c4db1fabe0a99d0ab9a08ddf09919adbd508e9eed3ab0385de9ec702f8cfc6b901e9ebdf916aa5ab9f5e000501b801b78eb503000901b80187efe303000501b80181c9c76e9bef24bf91208fd715f2d70f000701b801a8d302000601b801d52085220c9106001a01b801d401020000000c972a9109861fc5ded49ff912f6d2b2c6af08cd99e8b7a106a7c690ece502ef88cdbd8b01dc9ee1d7ed73aecbc6b334b88b88dd1fbba09eeb0abeb5b4f90995dcf5f308ee9db38d03879efcd102fa89e6af01eadfb1976ad9f3b961000501bb01c8d19303000901bb018ab09503000601bb0189d16e9bef24d197208fd715fdc10e000701bb01aaa502000501bb013cf32085220c9707001a01bb01c90101000010bb02000c9f2a9909861fdabae2e6f1138389d4f0f708d2ed8fa7d906abd8c6fafd02f0f9dab7f301ddafb6a1c573faaedadb34dac3e3b51fcff5bbd30ac5a793f1099bdfee9b08f486b2e503899ffa8902fc8290f701ebf9c99f6b9ffeb164000501e601dfffbb03000901e6018ddbad03000501e60182df896ebbdd24e99f208fd7168bf90f000701e601acbd02000601e6019b2085220c9f06001a01e601ba01020000451b1206120b06080504141a040f031400051401140a18222201010101270603160101011011000a01bf010ca32a9d09861fe4e8ea8aad1389a5a6869b08d5d6e2dff506ade1e2828902f1f2a0f5a701ddf7e0c6b174a0a0a4ef34ebe090e11fdaa08a870ac8e083ad099ee1aaaf08f6faf2d1038aa0b8e502fcfea69b01ecc6d5a36bc383ed42a6e1e323ebd6cf128ac99b09bcb2c5058fb0f902cad3cd018389e56edfe924f5a3208fd71693950da6ed06b6ab03adc901e0a375bd3daf2085220ca30ad70aa90983038101e701a5694d372321150f0b070503011310b3010101b500330101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1367,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block41 (.nil))
      26 2234 0x190118020217111b04010e0a160f0b0f0005140104014c0f04051803100e03090101010f000d11b2018f298909861ce5c0dcea8111a3a6eaf2e70cabc0a7e4a507ed91d3bfe905e18cf8fbcd02cf85f195a301c983c3f39569a6b5ed8b2feec783851cdbf7b58309c9a7e78108afaaf8cb088ba4b8b502e58ea89902d98c92e701d6a2988f5c000601c101b6888520bbbdeb13bda58d09ee87ed04d1d1fd02cad3cd76dd996e9bef21b88f208fd71488890da6ed06d88303858d01e9bb75bd37cb1efb230b8f3b001901c10113850101000012fb02000b93298d09861cefeee48dbd11a9c2bc888b0caff8cfbcd107effba6f88505e3969482d902cffeb7d2d701c9cbee988169cca7b79f2fffe3b0b11ce6a283b709cce0d6bd08b2acb4df088e98f8a102e68ee6f502da88a88b01d6efa49367000601c501cfe1b120c794ff13c4a69909f1cdf904d3a7c913000501c50187f56e9bef21c493208fd7148fa50da6ed06dab703869901ea8f75bd37df2085230b9323001a01c501fa01000901c501f502000b95298f09861cf585e7df9b11acd0a4d2dd0cb294e3a8e707f1b090d49305e49ae1c69f02d0badaf1b101c9f083aab769dfa09ca93088b1c7871cebb7aad109cebd8e9b08b3ed92e9088fd3989702e6cf86a302dac6b2dd01d795ea9560000601c501dcce8720cd80c913c7e6df09f3b0ff04d492af13000501c5019da36e9bef21ca95208fd71492f30da6ed06dbd10386df01eab975bd37e92085230b9523001a01c501f4010203000706ad01e902000b99299309861cffb3ef82d711b2ebf5e8810cb6cd8b819307f499e48caf05e6a3fccdab02d1b3a1aee501cab8adcfa36a8591e6bd3099cdf4b31cf5e1f98509d1f5fdd708b6eecefd0892c7d88302e7cfc4ff02dbc2c88101d7e2f69960000609d501f6a7b320d8d7dd13cee7eb09f6f78b04d5e7fb02cad3cd77c7ff6e9bef21d699208fd7149a8f0da6ed06de850387eb01eb8d75bd37fd2085230b993b001a01d601e8010200001a040146010f08041a0115030e0b0e14000801d401d902000b9f299909861d8ef8f9f7f111bc95afc7f70cbda1c6c5d507f8b8a1a0d905e9b1e597fd02d2e88b8af301cba4ed86c56abdfc95db30b3b8b8b51d85a1eed309d78ba4f108bbb0e99b0896f6b7e502e990a38902dcfce7f701d8d6c89f62becfb145e5e1cb20ea9abb1384bdc370000501d401d8a8ad03000501d40188896e9bef21e89f208fd714a4f90da6ed06e1d30389bd01ec8b75bd389b2085230b9f23001a01d401d801000507ff01251717101011011a1402010c0c000709bd0112c302000ba729a109861da3d588bee911c8ccd1f2bf0cc69295f6ad07fe8bc8919105edc49ba69502d4d99885db01ccb5c1d09d6b89dfaa8330d5f1938d1d99f78bbb09ddfd83e908c1b3e1c3089cdfb7bd02eb91a0c102def592bf01d9f0e0a76384daa94697b6f32181c8e3139283ab71000501be01dbd3c502cad3cd78ddc16e9bef2280a7208fd714b3b10da6ed06e6bb038bd501edb375bd38c32085230ba72b001a01be01c201020000000bab29a509861dae838fe2a511cee8a387e30ccacabdced90880f59bc9ad05efcdb6ada102d5d1dec38f01ccfdebf5896bafd0f49730e78dc0b91da4a1d9ef09e1b5f3a508c4b59dd7089fd3f7a902ec91df9d02dff1a7e301dabdecab63000601c501b0a1c7218d9ff71398e69f0b000501c501dda99103000501c501889d6e9bef228cab208fd714bacd0da6ed06e8ef038ce101ee8775bd38d72085230bab23001a01c501b7010103000601d70112b302000bad29a709861db39a93b48311d1f68bd2b50ccce6d1baef0882aa85a5bb05f0d283f0e702d68e81e1e901cda28187bf6bc2c9d9a130efdbd78f1da9b7818909e392ab8308c5f5fbe108a18e979f02ecd1fecb02e0afb2b501dae4b2ad61000601d301bcd6f121938bc1139c97d90b000501d301de93f703000501d3019dcb6e9bef2292ad208fd714be9b0da6ed06ea89038da701eeb175bd38e12085230bad23001a01d301b20102000009144a022010020e010402020c12000c01d501a302000bb329ad09861dc2df9ea99d11db9fc5b2ab0886c8c2b9e505f3dfecbbb902d7c2ebbdf701ce8ec0bee16bfbb488bf3189c69b911db8f6f6d709e8a7d29d08cab895ff08a5bcf78102ee92dcd502e1e9d2ab01dbd884b35a000501d50146e1f6ef21a4ce9f13a6ac870c000501d501e0d4a902cad3cd79ddd566ed9922a4b3208fd714c98509aceb06b6ab038ef91f000501d50138ff2085220bb307001a01d501a20102000022021206041a2104052c06070e020e140005039101010700810000128502000bbf29b909861de1e9b493d111edf2b8f297088f85bce2b905f9fbbdd0dd02daacbef69301cfe7bfada56ced88e6fb31bd9ba3951dd7f6e1f309f2d2a0d108d3bccabb08ae9ab6c502f19498e902e4de929701ddbfa8bf018e89f68b47acb6eb21c7d3db13bad4e372000501ba01e5d58d02cad3cd7adde967d9bd22c8bf208fd714ded909b6d706b6ab03929d1f000601ba01bb2085220bbf06001901ba0112840102000011ed02000bc929c309861dfbdcc6aca711fdb7c3e7b108968dcdaeff05ff92c1a2bb02dcd9ef8fd501d19ca989b36dcbe4e0ad31e8a294c31df1e1a5f509fba0b7a708db80a0ed08b5bdd69302f3d5b5cf02e794c7b101df8086c965aec8e765000501d101e4edcd03000901d101e9eb8b03000501d101c8cf6e9bef22e6c9208fd714f0df09bef106b6ab0394fb17000601d101ed2085220bc906001a01d101ec010200001703183006090404190e0516030103011016000a01be010bcb29c509861e80f3c9fe851280c5acb2830897c2b78b8d0680978ee68102dd9692aeaf01d1c0be9be96ddeddc5b731f0f0ab991df6f6cd8f09fcfcef8508dcc0fef708b6f7f68902f495d4fd02e7d2d28301dfa6cccb65c08bc542a6e1e321ead997128ac99b09bcb2c504ead5f102cad3cd7bddfd6e9bef22eccb208fd714f4ad09c0c306b6ab0395c101e0a375bd39f72085220bcb0ad70aa90983038101e701a5694d372321150f0b070503011311e7010101b4002b0101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1367,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 218 0xfad0200050601a5020100000f9f022408170107030e1502150411070d0b0110050200000f9d1f00050601fd0100050601f70100051a01f50210140e0a151b0c0a013d010c0c0f00057e01e90100050601db0100053c01d9021702181813010101011904110f091000051b01d70100051b01cd020f081912310202151b010c030204030110050ecb020300000ec31c00050601bd0100050601b50100050601af01000506019b0100052401950241041605141404040f02020202011107180d0307010116050200000e91020100000e8f02012700430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1367,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block43 (.nil))
      36 243 0x11810200050601e90100052301df020e0703181008042801032907120201010102120510dd0203000010d71e00050601cb0100050601bd0100051e01b50201054409030401040219180d01030404100502000010a71900050601a10100050601890201000010830700052301f9020305030101010106100d247206013017010112050ff71800052301f50100052301ef0218181401020112170202010101160616160112050fed1800052301e50100052301e302040202020101080c051701602f011818180112050fe1020300000fd9020100000fcb020127050418090807180b0d070a080e050fc902033900470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1367,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block44 (.nil))
      36 291 0x13b302010000138902030117371502010b0c0115020a0404050201120502000012fd2200050601f70100055501ed0219031206180e22120611130a01020e0512eb1400051b01db0206151430040212060117010213020101100512d91600051b01c5020f0703151407082302010112061b0a0d100512c31600052701bb0100050601b50201000012a502020101010112050118170166103f010b100512a30203000012870203110403170115020115023103060808100512853700052101ef0100052101eb02080302011917010c6a0c0407023f0704100511e91600051b01e10100051b01dd021d190129061426030b020a0511db0203000011d31600051801c5020109060a172a1f25020a0a0502000011ab02010000119302011b00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1367,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 206 0xfad0200050601a5020100000f9f020d0401021c11195e1c240b0a080816000528010f9d0200050601fd0100050601f90100051c01f5020d041a0c08160775030c0c210e020e1100057201e90100050601db0100053601d902270c2504050101111d01011303030e050ed71400051701cd026f02043e03150b01191008190c050ecb020300000ec31800050601bd0100050601b50100050601af01000506019b0100051e019502090a37182e170201070204010304030110050200000e91020100000e8f02012100430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1367,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block46 (.nil))
      36 254 0x11810200053601eb02260d011827060e25150201010c0510e91200051901df02040304123a0b02031814041002070e0510dd0203000010d71a00050601cb0100050601bd0100051e01b5020b03021914041816010c0d120f0d0201100502000010a71900050601a10100050601890201000010830700051f01f90207020302180725044701110403010e050ff71400052301f50100052301ef021d1b17012e010129050101030d020102020212050fed1800052101e50100052101e3020422101809050402020201182904030110050fe1020300000fd9020100000fcb026b1a0b0f05042d010101181804100101010212050fc902033b00470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_03Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1367,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block47 (.nil))
      36 327 0x13b3020100001389020c0a0216020d3a181b070714000541010502980112fd0200050601f70100055b01ed02090101010117021878041216260b0301100512eb1600051d01db02120b15040218180d0a18011a0e0501010101120512d91800051d01c502060101061107180c5422020c06101a021601120512c30203000012bb1e00050601b50201000012a70201040101011941050116490101182e13110f120512a5022f13061701121003040402011821010a02010101140512a30205000012870220250b1502193009020502070c0512854e00052101ef0100052101eb020c07071c0e04012f0101181804110301100511e91600051f01e10100051f01dd020304040318080e7916012b1e01010e0511db0203000011d31a00051e01c5020a0602100e182d030c0c150102090808100502000011ab02010000119302012100450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block49 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block18 (.cons hcut01 (.cons fangEightIntervalAt1321component_03Block8 (.cons fangEightIntervalAt1321component_03Block5 (.cons fangEightIntervalAt1321component_03Block2 (.cons fangEightIntervalAt1321component_03Block28 (.cons fangEightIntervalAt1321component_03Block25 (.cons fangEightIntervalAt1321component_03Block22 (.cons fangEightIntervalAt1321component_03Block38 (.cons fangEightIntervalAt1321component_03Block37 (.nil)))))))))))
      24 1166 0x13fb020301021503181811060122070601090b02010101140513f70203000013bf0201000025000b088f01091d1201040f0a1719181104040e0e000a01c8010af728ff09861cccba9da0eb1194a2f7fa8d0ca0e28cc4f707e6a793cee305dc8bd2d3af02cce2b19aa101c7d4d0dcc768cae79e992fc4f4df971cc2f99fc109c0fddfeb08a886ecd907f9e9b9ad02e2d7cef302d3a3938f01d4e7e2c5018fc4968146f7f697209f9eb913acabef0a9190f10695cae902e1e1d975f5f370e68f62cfe520eff720b9e513dce108fbcf06c9cb02fec501e5c371c336d31efb240af70ae501a3001701cc0113a102000c07ec01128b02000b8f29b309861dd6dedaffe711e79f9cfff10cdc8482b6e3088c82c7aebf05f7dfdefffb02d9abc2ba9501cf9a8ea2f36cc4c4b6ed31aae4f6831dccefe0b509eefacae708d0a097ad088ba4b8b502f08add8f02d98c92e701dceceb890193f2f5e349cef98321bb948d1489f2bb0ac291a506a390d102ef90ad7ab08f72dde764a8ad21b88f218e81148889098fa706cfcd03858d0199000601be01cb1efb240b8f06001a01be018a01020000128102000b9329b709861de1b5c1a18b11edd3a793ed088ef7a9898305f9f18d86cf02daa7e3838101cfe4d581e76cebcb80f931bcc580b71dd7c380a109f2c1808b08d3adbfb9088e98f8a102f18f959302da88a88b01ddbca6a50194a8919749e9b7b721c7999914918f8f0ac5f5d106a5b1cd02f094b97adc9373878b64ccb921c493218e81148fa50992cb0192000501bb019901000601bb01df1efb230b9306001901bb01128001020000000b9529b909861de6e0f4b1dd11f0edac9deb0890b1d9f6a505faf9e489f902dae5f3a7b701d089f8b1a16cff8ea5ff31c5b585d11ddcecd09709f4a49add08d4f493bf088fd3989702f1d1b19502dac6b2dd01dde483f30194c2def149f6d6d121cd9bdf1494ddb90ac7e7e706a6c28b02f0d6bf7af295739bdd64debf21ca95218e811492f309949d06cfcd0386df0196000601be01e91efb230b9506001a01be01fb0101000011f102000b9929bd09861df1b7dad38111f7a1b6b1e70893a6bbd0e905fd8b9290cd02dbe293f0a301d0d4bf90956da694f08b31d79590851de7bff08309f7ead08108d881bbcb0892c7d88302f2d5e99902dbc2c88101deb3bf8f0194f7faa54a91958521d9a0eb149bfa8d0acbcc9306a8e38702f1dacb7b9e9973c5816582cb21d699218e81149a8f018f000701e90187eb02000501e90137fd1efb230b9907001a01e901f0010200004304010e070102301701130203180d0204030201140000000d0305031203130514611208310c020b102e000a01be010b9f29c309861e81b9f484f71280efc5cfe10897d5ce98cf0680a5979acb02dd9cc4ddc501d1c4a99ec36de0dedf9d31f1e59fd31df7bcdfe509fd949ff708dcd5b7dd0896f6b7e502f49cbd9f02dcfce7f701dfaad7f965c1f9b745e5e1cb21eba8bd1384bdc309fca09d04eae19b02dc88e57be09f71cda921e89f218e8114a4f90da6ed06cfcd0389bd01e79571c3389b1efb220b9f0b810aa90983038101e701a5694d372321150f0b070503011311e1010101b400270101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1361,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2089 0xda12b95098614c1c29bd48f09a9b5afbdc106eb96899c85038de78fe9eb01eed7bcd98d7d8393cd9338ea94c5fd228cbfc3cb0baeeac19909f881ecd309d2d0cddb03a880cef1039bc5c4c901feb3c8f752000a01b301b4eefb03000a0ad501ebb502000501b3018cfbf177d0e327f0a11ffdd117f6c70f000701b301b5c102000b01b301a101001901b3010f8101010000000da32b97098614c4cea4deed09aae9b3ce8306ec9a8c9fcf038ea3919a8101eefbbdc2e77d9681dff938f2ddf1b72291d1f7a10bb0c5fd8b09f9c1deb909d48aedd103a8c0ca93039c83cf9b01fed9f9a558000a01b401bac1b103000901b401c1d5df03000601b401919377e2e927f6a31ffdd117fa950e000701b401b68302000901b401210da303001a01b401ff01010300070d9901f302000dad2ba1098609b1edc8a0cd06f1ae9bb1c10390cf988aef01f0afc1d3a97df4a8bdf7399dcccad922abadf9cf0bb98fa8c50a818197b709dbae8d9f03ab80b2bd039eba84b5028099eb8b4e000a01ad01d6ddbf03000a0ac401e9b102000501ad018dfbbd78bd872894ad1ffdd1188c9b0f000701ad01b8cd02000b01ad01ad01001a01ad01f20100050fc6010db92bad098609baa5e183d906f7c6adc6fd0393b7a0abf301f287c6cdc57ee5bdaedb39d184cfb522ca9cafd30bc3b48ff10a8a80c29b09e48bcce303ae80968903a1aec4a10282808d9f4b000a01db01f8cc8303000901db01cae7ad03000501db018efb8979a9ab28b8b91ffdd118a1ef0f000701db01bbd902000b01db01b901001a01db01e3010100000f040512060f050427040530040b04010201010114000000080e0203260a121539050c080c2a000b01db01bb2baf098609bbd9e5949b06f8cab0cac70393f3a1dc8901f2abc7b79f7ef8abc1c139d9cdfaef22cfaee3a90bc58fcbe30a8bc0b48109e5c5ecd903aec091ab03a1eccef30282a6bdcd4a000a069101fe9eb903000901db01cbd1d703000601db0190ab79bbb128bebb1ffdd118a5bd0e000701db01bc9b02000b01db01bb01001a01db01e101010000410103020112063005131602110702130301120000000a03170105182b041306090f13060e2a000b039001c52bb9098609c2ddf9e6e506fddebfdcb903969fa8ccf701f3dfcbc7e17fd6d29fbf3a84bcd49122e98ae5d70bcdd8f79d0a92ffecff09ece98ca703b0fff9d503a4a3848d0283e6afb34a000a01ab019abac703000901ab01bad1c103000501ab018ffad57a95cf28dcc51ffdd118b7c30f000701ab01bee502000901ab01200dc503001a01ab01d5010005038b01cd02000dcd2bc109860781eecbeae103988fae8dcf01f4efceeec90180a28aead73aa6e281f922fdd4b4af0bd4c6e6e50a98ffb49709f2d28bff03b2ffe6dd03a69baed50284fff0eb49000a01e001b1849f03000901e001bdeea903000501e00190cfdd7adde728f4cd1ffdd118c5fb0f000701e001c0ed02000b01e001cd01001a01e001cc010200001b04010102011101060810181301010101013c0b01011600000004060303071317014835120106121206110105021434000a0987010dd32bc709860784fad4f5bf0399c3b29e9101f5dbd1abd70180dad5a3893ac0be84a7238d8bcfb10bd9d99abb0a9dbf89c909f780ebe103b4bfd8c303a7d5cecb0285f381f546000901ab0126c1fbc104000901ab01c0a3f703000601ab018fc37b93f92986d31ffdd118d0e50e000701ab01c2b302000b01ab01d301001a01ab01c5010100000ebf02000dd92bcd0986078886de809d039af7b6aed301f6c7d3e8e50181939fdbbb3ada9a86d5239cc2eab30bdeebce910aa1fedefb09fbafcbc303b5ffcaa903a98feec10286e692ff4f000a01ab01c5b9c903000901ab01c2d9c503000501ab0191cfa97bca8b2998d91ffdd118dbcf0f000701ab01c3f902000b01ab01d901001a01ab01be01000501ab01b902000ddf2bd30986078b92e78afb039cabbabf9501f7b3d6a5f30181cbea93ed3af3f6898323abfa85b50be3fe81e70aa6beb4ad09ffdeaba503b7bfbc8f03aaca8eb70287d9a489018dba8cfd4e000503e401d5f2ef03000801a40105c58f9304000501a401928f8f7c809d29aadf1ffdd118e6b90f000701a101c5bf02000901a1011f0ddf03001a01a101b801000502c601a502000df12be5098603a0c7c6f0db01f9f7dddd9d0182f5c9bd833bc18a908d23da9fd6bb0bf3b59ce90ab3fdb4c30a8ceacacb03bbff91c103aef8ee993e000601a5018bb3a903001901a50193cec15d8ffb29e0f11986f70c000701a501ca9102000b01a501f101001a01a501a401020000010700810e9f02000df72beb098603a1fbcb819d01fae3e09aab0183ae93f5b53bdae692bb23e9d6f1bd0bf8c7d0bf0ab8bd89f50a9199aaad03bdbf83a703b0b38e8f01c684c5af79bfddff4281c1e51e80d88b590012019b018ea75d8ffb29f2f71991e10da6ed06b2dd03cbd714000b019e01f701001a019e019e010005019e019b02000dfb2bef098601fbabe1eddf0183d3f09b813bebf8e9af23f3fbd8e90bfbfec8a30abbbcedc10a948dea9903bebef9eb03b1afa3b3028482e28579e2cfe3410005019e0192d793030012019e01b8eb6dddf929fefb080007019e01b9f3020011019e01fb01001a019e019a010200000e9902000dfd2bf1098601fbcfe2d7b90183e6deade73bf4c294e923f98e8cbf0bfdda84950abcfcdfa70a95c88a8f03befef58d03b1edae850284a8828379f488d54281c1e5259880a51280b4ed09b789b304a4d5dd02c999eb0194ce8d6dddf92a84fd1ffdd11398970bbbc506b2dd02f49301dfa574fb35951ff31d0dfd0ad10aa90983038101e701a5694d372321150f0b07050301130e98010201a100330101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1361,1,true⟩],1579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block50 (.nil))
      30 2650 0x1d0b33052a0804060203020203010e0000000a151b0524040219181502021e000c0bf501ab2a9f09861fe7cbb0ecd3138afa83dae508d6b7bbef8b06aea8d6c8f702f292becfd901de8b8bfccf74aab0f89134f0adc29f1fdd81daf90ac9d5f3d3099fc8b2d108fce3f2a9038ac2e69b02fef6d0e301ecdba3dd6bccb3935a000501bb01eee6b103000901bb018fea8703000601bb01959b6fa881258dab1ffdd116a1cd0e000701bb01afe102000601bb01d71ff3220cab06001a01bb01b301000505f201ad02000caf2aa309861ff1f3cf90b713919295f0a108d99fc4908f06b0b0dcd08b02f38ac1b08501ded38dd08374d08d9ddd3581c099931fe7a6c2a50acd8cebb709a2c8969d08ffd8b295038bc2dcdf02fff2e68701eda884b96befa4f74281c1e523fab6fd66000901bf0191bedb03000501bf0183bfdf6fcc8d2599af1ffdd116a8e90f000701bf01b0ed02000501bf013deb1ff3220caf07001a01bf01ac01000801bf01109502000cbd2ab10986209680b98dd513a6e6d5bbb308e38be183dd06b7ccf1e99102f6aecb819f01e0cf93b3f975d490a1a735bdc1c9a9208ba7abff0ad98d8ed509ad87b2e70989f091cf038f82bbcd0383a5b0c501efb4d6fb6ce9b3955f000501bc01a3918703000901bc0197a78103000601bc01d4cd70cab725c3bd1ffdd116c28b0e000812e401d701000601bc01b11ff3220cbd06001a01bc0194010203000801bc01c12ab5098620a0a8d7b1b913acfee7d0ef08e5f3e9a4e106b9d4f7f0a502f7a6cde1cb01e1979587ad75f9ecc6f335ced4a09d2095cc93ab0adcc486b909b08796b3098ce4d1bb039082b2910384a1c5e901f081b7d76d8ca4f95a000501bc01aee1d303000901bc0198fbd503000501bc0184ff9170eec325cfc11ffdd116c9a70f000701bc01b5e302000601bc01c51ff3220cc106001a01bc018d0101000001070081000cc72abb098620afe584e78f13b6a382f18908ea8ff5d6a706bce180fb8302f8dad1f28d01e28397c4bb76b2b6ffa535e8b0a2cb20a583aead0ae1d6ba8f09b4c6ebe5099193b19d0391c2a3f70385dbe5df01f0f4c8e16dc0cfcf65000501bb01c09ac503000901bb019bbad303000601bb01bef771a4d525e1c71ffdd116d4910e000801bb01b501000601bb01e31ff3220cc706001a01bb018301010000108102000cc92abd098620b4f993f98113b9af8bfbe708ebc3f9e6e906bde583fecd02f996d3a2a301e2a798ae9576c5a5928b35f0f9ce8520aa95e2830ae3b1f68109b686ddcb0992cdd1930392829f99038699f0b101f19af98f6dd288c164000501b501c682eb03000901b5019ca4fd03000601b501d49971b6db25e7c91ffdd116d7df0e000701b501b7fb02000501b5013eed1ff3220cc907001901b501108002000501b501fb02000ccd2ac1098613bfc79e91a308eeac8287ed06bfed8a85e102fa8ed682cf01e2ef9a81c976eb81b7d736828ca4f920b4bac9af0ae6e8ede509b986c1970995c290ff03938295dd03879685d501f1e7d9eb6df4faa558000501b501d1d3b703000901b5019df9d103000501b50185fedd71dae725f3cd1ffdd116defb0f000701b501b98702000601b501811ff3210ccd06001a01b501fa01000504c201f102000cd32ac7098613c8ebb9b1bd08f2c88eb9b306c2f99390bf02fbc2da939101e3db9cbed777a3cbf089369be8a7a720c3f1e4b10aebfba1bb09bdc696c90999f0f0e10394c287c30388d0a5cb01f2daeaf56ea9a4fb58000501d801e38ca903000901d801a0b8cf03000601d801bec37290f92685d31ffdd116e9e50e000701d801bad902000601d8019f1ff3210cd306001a01d801f00102000003270d1017041916041401020c00000012041a03090a1d4e0a0206010c22000a0ba8010cd52ac9098613cbf7c2bc9b08f3fc92c9f506c3fd96948902fbfedbc3a701e3ff9da8b177b6ba82ef36a4b1d2e120c98498870aedd6ddad09bf8688af099bab90d703958282e503898eb09d01f3819ba36ebadded55000501b501e8f4cf03000901b501a1a2f903000501b50186d3e572a2ff268bd51ffdd116edb30f000701b501bb9f02000601b501a91ff3210cd506001a01b501ed010005078301e502000cdb2acf098613d59bdddcb508f8989efbbb06c7899f9ee702fdb2dfd3e901e4eb9fe5bf77ef84bba136be8dd58f20d8bbb3890af2e9918309c3c5dde1099fd9f0b90396c1f4cb038ac8d09301f3f4acad6eef88c34281c1e524faadc160000901b501a3e1f703000601b50193cb72d991269ddb1ffdd116f89d0e000701b501bcf102000601b501c71ff3210cdb06001a01b501e4010005078401d502000ce52ad9098613e4d88b928b08ff9cb3ce8506cc9daeb0d902ffdee6c4d701e69fa3f68178cdab999f36e8fcaeb120f297b5b70afbb2bcbd09cb8596df09a6fd9087039981dcf5038cff85ad01f5b49e936fc6a457000601b30197b6ff03000901b301a7f5c903000501b30187fdf573b3af26bbe51ffdd1178aa30f000701b301bfcf02000501b3013ff91ff3210ce507001a01b301d40100050785010cf92aed09861483d0e5fdb7098da4dcf39906d6c5ccd4bd0384b6f4a6b301e987ac97857a89f8d59b37bed9e0f521a5cfba930b8cc593b109da8488db09b5c3cfa3039e81adc90391ebefe101f8b481df51000a01b301d1c9fb03000901b301b09ced03000501b30189d2c974e7eb26f7f91ffdd117aeaf0f000701b301c58b02000601b301dd1ff3210cf906001a01b301b701000501b3010cff2af30986148cf5819dd10991c0e9a4df06d9d1d5df9b0385eaf8b6f501e9f3aed4937ac2c38dcd37d8b5e3a321b586d5950b91d7c78709dec3de8d09b9f2af85039fc19faf0393a68fd701f9a792e951000a01b301e382ed03000901b301b2dbeb03000601b30192af759dfd2789ff1ffdd117b9990e000701b301c6dd02000501b30140fb1ff3210cff07001a01b301af01010000000d832af7098614938d93b38d0994a8f1c5e306dbd9dbe6af0386e2fb97a101eabbb0a7c77ae89fb39937e9c8ba9721bfabbcc10b958ebeeb09e1c3c1d909bce6eef103a0c195f30394a2a4fb01f9f3f3c557000a01b601eed3b903000901b601b4b0bf03000601b601bcf375c2892796831ffdd117c0b50e000701b601c7e902000601b6018f1ff3210d8306001a01b601a9010100000fa702000d852af909861496999cbdeb0995dcf5d6a506dcdddee9f903879efcc7b701eadfb191a17afb8dc5ff37f291e5d121c4bdf0970b96e9fadd09e383b3bf09bea18ee703a18191950394e0afcd01fa9aa3f35a000901b60125f4bbdf04000901b601b59ae903000501b6018ad29575d48f279c851ffdd117c4830f000701b601c8af02000501b60141991ff3210d8507001a01b601a6010200000f8702000d9d2b91098614bbaa89bed309a6cda79cbd06e98e8394f1038cef8d89bf01ee8fbb85d97cddb7a7c738d981ef8922829adc9f0babb3c9b509f582898709cfdc8def03a780d8ad039ac9afa501fde6e89b018dba8cfd4281c1e526ba9fa71280b4ed09b789b305bf96e102c999eb018cd1ad77acd727e49d1ffdd117efab0da6ed06b2dd03b4bd01dfa574fb35951ff3210d9d0ad10aa90983038101e701a5694d372321150f0b07050301130f86010201b900390101000100
      (by decide) ⟨789, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1361,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block51 (.nil))
      28 2118 0x11eb02000bd129c509861dffc287c7c911ffdaeaf7df0897928287f105fff3cea7f502dd8680d7fb01d1b6e6e7fd6dd9d4aaa331eec99eed1df5c5c5db09fcc1ecc908dc8db1e308bba6d5eb02f484bba102e98cf1f901df9ca3c765bbb3895f000501e501e9918303000901e501eab9a502c999eb7bd8a16dddf922fed11ffdd114ff9709c5b906b2dd0397931f000601e501951ff3220bd106001a01e501050ae901020202010217013e1d054301021a2a0c1415011300050f980102220d2408051824030801010c0d000b04d401d529c909861e89eaa5ebad1285f2fd8d9b0899fa8aa8f50681fbd4af8902ddfe83b8a701d1fee8bbb16dffb0cfef31ffdbf5e11dffeaad8709fff8e4ad08df8d95af08be9b95d702f584b1e502ea89879d01dfe984a365dea4ed4281c1e521f4e1cf62000901b701ec8df903000501b70182e56dddf9238ad51ffdd11586b309c8dd06b2dd03989f17000601b701a91ff3220bd506001a01b701e10100050f9d010bdb29cf09861e99a6d3a183128f9798adb5089e9696dabb068587ddb9e702dfb287c8e901d2eaeaf8bf6eb7fb88a13299b7f88f1e8fa1c8890a858b988308e3cceae108c2c9f5b902f6c4a3cb02ebc3a79301e0dc95ad6692cfc35b000501ba01869ac103000901ba01eeccf702c999eb7cc2cb6dddf9239cdb1ffdd115919d09cdd306b2dd0399f11f000501ba013ac71ff3220bdb07001a01ba01d3010005039d01b902000be729db09861eb89fae8caf12a1dfceede908a6ceafbdc7068b9fefcfa302e29a8fe9ed01d4c2eff2db6fa98ff98532cceffceb1eae8ffe8d0a8fafffaf08eccc95c508cba7b4fd02f9c4879702eeb7e6ff01e2c2b7c166fba4ef5e000501e301a98ca503000901e301f3caf302c999eb7dc2976dddf923c0e71ffdd115a6f109d7bf06b2dd039d951f000601e301831ff3220be706001a01e301b80102000019011719270202020222111303010e000000150201200e1901161a1403010c0a0226000c0ac8010bf329e709861ed79888f7db12b4a885ae9d08af86c8a0d30691b881e4df02e582988af101d69af4ecf7709aa4e9e93380a881c71eccfeb4910a99d4e6db08f5cbc0a908d484f4c102fcc3eae302f1aca6eb01e4a8d9d567e3fa9b5b000501ba01cbfe8903000901ba01f8c8ef02c999eb7ec1e36dddf923e4f31ffdd115bcc509e1ab06b2dd03a0b91f000601ba01bf1ff3220bf306001a01ba019f01010000118f02000bfb29ef09861eebe8c5bfa312c0d8a9d99508b4d6d8e2db0695c88df38702e6f29dcbc901d7aaf893df70e5ddb58133a2cdafaf1ee1c882e90aa0c2d6a308fbcb87c108d9edf49902fec3d7eb02f3a4d1b301e5c29b8d68a9dde34281c1e522e39fa16c000801ba0104fbf29702c999eb7f96eb6dddf923fcfb1ffdd115cafd09e7f306b2dd03a2d120000501bb013be71ff3220bfb07001901bb01118e02000501bb01f702000c8729fb09861f8ae1a0aacf12d3a0e099c908bd8ef1c5e7069be0a088c302e9daa5eccd01d982fd8dfb71d6f2a5e533d685b48b1f80b6b8ed0aaae7bdcf0984cab2a508e2cbb3dd0381c3bbb702f699919f01e7a8bda16992b38f5e000501bb0186918503000901bb0180f09303000601bb0196b76dddf924a1871ffdd115e0d10e000701bb01a5f502000601bb01a31ff3220c8706001a01bb01f60102000010eb02000c8d2a8109861f9a9dcde0a512dcc4fbb9e308c1aafdf7ad069eeca993a102eb8ea9fd8f01d9eeffcb89728fbcde9733efe1b6b91f8fedd3ef0aaff9f1a509898a87d708e6fa93bf038383ad9d02f7d3b19501e89bceab69c6dde564000501b80197c9f703000901b80183af9103000501b80180d69d6dddf924b38d1ffdd115ebbb0f000701b801a7c702000601b801c11ff3220c8d06001a01b801ea01020000000c912a8509861fa4c5ec848912e2dd8dcf9f08c4938698b106a0f4af9ab502ec86acddbb01dab7819ebd72b59983e33480f48dad1f9a92bb9b0ab3b0e989098c89eba308e9eed3ab038483a3e102f8cfc6b901e8e8af8769e9cfc961000501bc01a39ac303000901bc018583e503000601bc0180e16dddf924bf911ffdd115f2d70e000701bc01a8d302000601bc01d51ff3220c9106001a01bc01e30101000001070081000c972a8b09861fb48299b9df12ec81a8efb908c8af92c9f706a480b8a59302edbab0edfd01dba383dbcb72ede3bc95349ad08fdb1fa9c9d69d0ab8c39cdf0990c9c0d508ee9db38d0385c395c702fa89e6af01e9dbc0916a9dfa9f65000501bb01b4d3b503000901bb0187c2e303000501bb0181c0c76df3c524d1971ffdd115fdc10f000701bb01aaa502000501bb013cf31ff3220c9707001a01bb01d70101000010c902000c9f2a9309861fc8d2d681a712f8b1cd9ab108cdffa38bff06a890c4b3bb02efaab6aed501dcb38782b373b99c87ad34bcf5bdc31fbe93a4f50abfb18ca70996c987ed08f486b2e50387c382cf02fc8290f701eaf581c96ae3dde764000501ea01cbf4cd03000901ea018aec8b03000601ea0195cf6ebbdd24e99f1ffdd1168bf90e000701ea01acbd02000601ea019b1ff3220c9f06001a01ea01c801020000470712120501042203020201010116021b120301140000001b040301012a01010a0c1904010e3a01102e000a01bf010ca32a9709861fd2faf4a58b12fec9dfafed08d0e7abad8306aa98cabacf02f0a2b98f8101dcfb88d5e773def8acf934ce8894b71fc8b88ca10ac2e8848b0999c8ebb908f6faf2d10388c2f99302fcfea69b01ebc1e2a56b86cfcb4281c1e523d7c5991280b4ed09b789b3058cc0df02c999eb0182c0936edfe924f5a31ffdd11693950da6ed06b2dd03adc901dfa574fb3daf1ff3220ca30ad10aa90983038101e701a5694d372321150f0b070503011310c1010101b500310101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1361,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block52 (.nil))
      23 1875 0xb99298d09861cef8edfd2d111a988eccb970cafcfbba3b507efe18eb9b905e382f9c3dd02cff5da939301c9c6cfd8a569c9c89bfb2ffec3de951ce5c29ef309ccc0dfd108b290bfbb0892c7d88302e685bfe902dbc2c88101d6e9d9bf61d2fa9145c0c1cd20c6a8db12faa9956e000501d601d3988d03000501d60184e96dddf921d6991ffdd1149a8f0da6ed06de850387eb01eb8d74fb37fd1ff3230b9923001a01d601fb010100000f07201812061602180e0a021312000a01d601eb02000b9f299309861cfecb8d88a711b2ad87ebb10cb6a097f1a307f3fd9aeaff05e68f82cebb02d1a9dea3d501cab2d295b36a8292d4ad30989fe0c31cf4f9b9f509d1d393a708b6d094ed0896f6b7e502e7c5b1cf02dcfce7f701d7dceac96287a4e745e5e1cb20d7e1cd1384bdc370000501d701d5d78b02c999eb77c4cf6dddf921e89f1ffdd114a4f90da6ed06e1d30389bd01ec8b74fb389b1ff3230b9f2b001a01d701ea0102000009010e08023612320a0201040204130009058401d502000ba7299b09861d939bc9cfef11beddac96a90cbf8be8d98b07f9cdabad8705ea9f8edce302d399e3e4ad01cbc2d5bc9b6acdcb9fc530bac58eab1d89c388cd09d8c182ef08bccfdc85089cdfb7bd02e9c59ed702def592bf01d8f6ac8160000601ec0197b6f320ef82e5139283ab0b000501ec01d980b303000501ec0199d76dddf92280a71ffdd114b3b10da6ed06e6bb038bd501edb374fb38c31ff3230ba723001a01ec01d4010200000c0d031022150214030121100d090214000514013e05351517030113051106040c0603011011000b09bd01ab299f09861d9dc3e7f3d311c4f5beabe50cc3c1d18cff07fcb5b3ce8b05eca794e3f702d491e6c4d901cc8ad78fcf6af3a7c59130cbd7e59f1d93e7eff909dbf7fad308bfcfbfd1089fd3f7a902eac5959b02dff1a7e301d9c38cdd5c000601c101b0a1c720fad3b11398e69f0b000501c101dad58703000501c101c49b66a581228cab1ffdd114bacd09a6a306b2dd038ce117000601c101d71ff3230bab06001a01c101c90101000012c502000bad29a109861da2d7f785c511c881c7b6c30cc5dcc5a6f907fde9b7decd05edab97e7c102d4cde7f4ef01ccaed7f9a96b8695d7f730d4a190d91d98faa3cf09ddd3b6c508c18fb1b708a18e979f02eb8590bd02e0afb2b501d9e9bd8b66000601d701bcd6f12180bbd7139c97d90b000501d701dbbfb102c999eb78d9bd66b7872292ad1ffdd114be9b09a7f506b2dd038da71f000601d701e11ff3230bad06001a01d701c401020000070b011818175b171b040416140313000804c80112b502000bb329a709861db294a4bb9b11d1a5e2d6dd0cccada1f4e7088285c4909305f0b7a0f29f02d681ec85b101cd9adab6b76bbee090a930edfd93871da8b1bed109e2e5ea9b08c5cf86e908a5bcf78102ecc582a302e1e9d2ab01dadcce95018dba8cfd46e1f6ef2191f4c913a6ac8772000501ba01ddfeaf02c999eb7999a366ed9922a4b31ffdd114c98509aceb06b2dd038ef91f000501ba0138ff1ff3230bb307001a01ba01b401020000129702000bbf29b309861dd18cffa6c711e3ee999791088abddcf39f05f6cfb387db02d8e9f4a6b501cef2dfb0d36caff5818d31a1b597e31dc79ff4d509ed8ad1c708ceceb1cd08ae9ab6c502efc4e5ef02e4de929701dcc2f0a9649eb38764000501b701b4e6ad03000901b701e2fcab02c999eb7a98ef6dddf922c8bf1ffdd114ded909b6d706b2dd03929d1f000601b701bb1ff3220bbf06001901b701129601020000000bc929bd09861deaf1cb808111f3aac6cce70891c1f1c5e905fbe3c299cd02db95fb97a301d0a6e3c1956d8e9bdf8b31cca3f1851de0fbf78309f5d3fd8108d68deacb08b5bdd69302f284ce9902e794c7b101de82e28f64f5cfc162000501d001d1efeb03000a01d0018ffd02000501d00183996dddf922e6c91ffdd114f0df09bef106b2dd0394fb17000601d001ed1ff3220bc906001a01d001fd0101000002180211070611141d13071105010e14000701de0111f902000bcb29bf09861df085da91f311f6b6cfd7c50892f5f5d6ab05fce7c59d9702dbd1fcc7b901d0cae4aaef6da189f1f131d4ed9cbf1de68eaad909f7afb8f308d7cddcb108b6f7f68902f2c4c9bb02e7d2d28301dea992bd658788b35f000501dd01d7d89103000901dd01e7faa703000501dd0198bb6dddf922eccb1ffdd114f4ad09c0c306b2dd0395c117000501dd0139f71ff3220bcb07001a01dd01f8010200001b020f211917130a1003041203010e0000000c08090d3311062e0f0d0a22000a01be010bcf29c309861dfaadf8b5d711fccee1ed810895ddfdf7af05feefcba4ab02dcc9ffa7e501d192e5fea36dc6e697bd31e5fff3b31df0b3928509fae6b0d708dacdbffd08b9ecb5f502f3c4bfff02e8cee7a701def5f39965a9fa974281c1e521e3a8dd1280b4ed09b789b304e9cefb02c999eb7bc2ff6dddf922f8cf1ffdd114fbc909c3e706b2dd0396cd01dfa574fb3a8b1ff3220bcf0ad10aa90983038101e701a5694d372321150f0b070503011311ef010101b400250101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1361,2,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 212 0xfb90200050601b10100050601ab0100050601a9010005060189010005060183020100000f810700051f01f5021b0236012b0203071111071502020e050ef31400057f01e50100053401e302070602190f09101e021c140d07020102101300051601d7021805071e3b021d180c01040402020e1100052201cf0100052201c702110d13113301010101013004080103010402010114050200000ec11d00050601b90100050601a70100051d01a102152c04040405082e0904080d0c050e9f020300000e9b020100000e9902012000430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1361,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block54 (.nil))
      36 231 0x11910200050601f90100050601ed0100050601e50100052101db021e14081714040311050119180c060601100510d91600055b01cb0100053801c30206131e29040312150701010d09010101101300051a01b502052606250701071818090301040401010101120502000010af1b000523019702100d062d0409090613020101012d0f0b01011205109518000521018f0201000010870201191107181302020116020e02160a01100510850203000010832200050601fd0100050601f30100051a01ef021a0403240f1808340b0e03090c050200000fe7020100000fd702011d00470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_03Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1361,2,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block55 (.nil))
      36 317 0x13010005019a01139d0217010a0e1901170109080402121f18011005139b17000517019102080e2102190e07021f0c06190c05138f02030000138b02112c1c1502100603181701010c0513892900051e01ff0100054b01ed020a0102090e0101a61a0a13070d0c0512eb1300051901d7020402161a1701181f1103090606010e0512d51400053301cd021c2018300a0d18030b0405030c0502000012c71500051f01b7023204021c183018030607010502010e0512b50203000012990201000012812000053701fb0224121d1917250507030c020202040e0511f90203000011f3021a070219420201031128040401020104102c00051c01ed0100051c01e302151c0f061b090807220e0d0902010e0502000011d71700050601bb0201000011a1021e04021811040113072c0425050303011005021b00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1361,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block53 (.nil))
      20 1599 0x1070081000ad728cb09861bc4f6ec849f10c2fac0e8f90be6d7c0cafb07c1ac8698b705c0fe95cdd303f7c7eaeea902c0b9acddbd02ae91c08eff01c0a2b4b88b64db95afd52de3cfc49b1bbbe2f5dd0993f6a79f0880d4949507e2c5bacd02d5c6dc8702cbc1e8ef01ccf79dd15d93a4df44a7df9b1f86b6f512d0d49309e18dcd04b7e3a302d4d59571c7876e9bef60af85208fd71ffdd113a38108e1af06b6ab02f5e501e0a371c335b31efb260ad701b1001a01f601d3010103000503d30104180e07020118260816040d070401120000006a07061633300a2204010a1e000b03dd01dd28d109861bd4b399b9f510cc9edc89930beda89d98e907c5c892c9fd05c48a9ed8b103f9e2df88a302c1edb0edff02afbb9fb89501c18eb6f5996593dfe8872dfdabc6c91bcb9a90df099988daf5088593e9c707e6f49aaf02d786cded02ccfc88e501cdeaaedb5dc7cfb544ce8fc91f97efe712db8ff109e6cbaf7c000501dd01d694c77286ed6ed9e560e59720a1dd1ffdd113adeb08e6a506b9f902f7b701e1a171c335d11efb260add2a001a01dd01bd01010000190613161a0f040401300d0c0c12000701fb0114a102000ae528d909861be983d681bd10d8cf80b48b0bf693ee80d107cb98a38c8505c89aaae6d903fcdbfa809b02c3ddb6aed701c29eba9c8165df98b39f2e9fd0f4b11bdfe3dfb7099ff6cabd088b93b0df07ecdd9a8702d986baf502cef4b3ad01cf83f0935e8db2fd4581a5b11faf90ff12e98a9909edf3877b000501f501d893df72dbf56facad61adaf20b9e51ffdd113bca308eced06bee102f9cf01e2c971c335f91efb250ae52a001901f50114a0010200001a050101170417011813020101010c02140904010d0c1600000010011804170f1d04012d02010f05010430000b04e0010af728eb09861c97b8dea2bf10f4bbd294d90c8a8683ea9b07d7ecc8a0d705d1bec686f302c7f9c2e09d01c4e2c1d3ab6788f7dcb52eece4fbbb1c8e89b0bd09afade5bf0898d2b0f507f9e9b9ad02ddc690a702d3a3938f01d1dda3b15d000501c10145f4b6bb1fe3bbd51388bdb309feacad10000501c101dcd1f5749ba770e68f62cfe520eff71ffdd113dce108fbcf06c9cb02fec501e5c374fb36d31efb240af72a001a01c101e301000506b3010b8128f509861cb19da9fbf91183f7ffcaaf0c958cc8ebfd07def0dcf3a105d6d2d598e502caa5c9d18b01c696c5e3ed67e79ebab32f97d3d4dd1ca7e5b2eb09b7f790f908a091e9f308818cd8fb02e085f8d102d5d9c8a901d39d9597018dba8cfd46b4b1dd2080c5931399f6a50a87bdfb068091cf02df90f37585d171cda963aa83218e811ffdd113eee70983e906cfcd0381a301e79574fb37851efb240b8101a1001a01c401c3010005039b01070081139902000b8f298309861cd5aa93f9971199ccbf95c10ca4c8f6a1d307e8dcf9e6ef05ddeeeab1eb02cdc9d3a2a501c892cbc7e368eba1bdfd2fd3d584f31ccbe69cc509c3f7b49708aad186bd088ba4b8b502e3c5d7bf02d98c92e701d5a9e7d960fbddd74582b6fb20a99f9d12e9b1f374000501d701cf84bb03000501d7019abf6dddf921b88f1ffdd11488890da6ed06d88303858d01e9bb74fb37cb1ff3230b8f23001a01d7019801020000221a130302131a03150324020602010215000c01d70193298709861cdfd2b29cfb119fe4d1aafd0ca8feded5c707ebc58287f305dff6f0b8ff02cec1d682d101c8dacd9b976990fde3c92fe4e7dbe71cd68b83f109c7aeabfb08add0ea89088e98f8a102e4c5ce8302da88a88b01d5f6c8b5619ecfbb459ba1cf20b4efe912f094e76c000501d701d0d98f03000501d701c5836dddf921c4931ffdd1148fa50da6ed06dab703869901ea8f74fb37df1ff3230b9323001a01d7018d010100000101012d0201180f04050e092e0201011016000a01c4010b95298909861ce4e6c1aeed11a2f0dab5db0cab99d2efc107ecf98698b505e0faf3bcc902cefdd7b2e701c8fece84f169a3ebf6af2fedb187a11cdb9db7c709c989e7ed08af90dbef088fd3989702e585c9a502dac6b2dd01d69cf8e361b088ad45a7d6f920bad88f12f3c6a109b789b304d1c3b902c999eb76daa56dddf921ca951ffdd11492f30da6ed06dbd10386df01eab974fb37e91ff3230b950ad10aa90983038101e701a5694d372321150f0b07050301131387010101ba001f0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1361,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 225 0xfb90200050601b10100050601ab0100050601a9010005060189010005060183020100000f810700052101f50204060116021804140b0a02011503181910050ef3160005018901e70100054001e3020c05040101012b01040b1e0615041107090c0202141700051e01d702080504030b0123012c02010118180904040202010102161900051e01cf0100051e01c7020c051b04130513100d1623020601060110050200000ec11900050601bb0100050601a70100051f01a1020d09044c11020104080c15070c090e050e9f020300000e9d020100000e9b02012200430101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1361,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block58 (.nil))
      36 242 0x11910200050601f90100050601ed0100050601e50100051d01db020e0f4b080b02071202180f0a0c0510d91200055301cb0100053201c502060d043318080e010104121a090e0101101300051401b5020f0101140412171c023a0e020c0502000010af020100001097020f060601181815191a11040311050102100510953000051b0191021f2c1d0d060202012e020b06030103011005108f1600051b0187020117033004090402021b17010d040701100510850203000010831c00050601fd0100050601f30100051c01ef02030403182f0b0c01012f0a0802060e050200000fe7020100000fd702011f00470101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1361,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block59 (.nil))
      36 321 0x13010005019d01139d020a0803010215020141070a0e2c0201021005139b17000517019102191d2c02030a2016060101010c05138f02030000138b021505020a0e150e1e0501190f21010e0513892b00051f01ff0100054c01ef02120413010402180a0916071623100e0512eb1400051701d70204021c2a14120c21010608010c0512d51200053501cd0206010623040313051703070707020e0502000012c71700051f01b70219031602061127090117220d01020e0512b50203000012990201000012812000053901fb021701131c170216010118180702080701100511f90203000011f302130c0b2301082a18130e070204012b00081e01ed0100051e01e5020a0c021c142903032e0309010b020101120005240111d70200050601bb0201000011a10215034c080104043101010905050202021005021b00450101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block61 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (fangEightIntervalAt1321component_03Block49 hcut01) (.cons fangEightIntervalAt1321component_03Block42 (.cons fangEightIntervalAt1321component_03Block45 (.cons fangEightIntervalAt1321component_03Block48 (.nil)))))
      14 758 0x1e1e0114ab02010000148f0201000013d3020f0010069a010add28d709861be48181eed310d5cdb4a8e50bf480b7d3ff07c9e980c18b05c799e6e2f703fc8092c6d502c3a38095d901c1fbb3a6cf65ccea8e912e97a4cc9f1bdae2e0f9099ea0f5d30889d8c8d107e6f49aaf02d8c8989b02ccfc88e501cedec1dd5dfcb59344f4eb9f1fa9bcb112e5d7b709ec8fa904bce48702d7d5d172c79b6ed9e560e59720a1dd208fd713adeb08e6a506b9f902f7b701e1a171c335d11efb250add01a6001a01c601a701000601c601e528df09861bf8dd90b5cb10e284d6d3ad0bfcf18784d707cfbca7b1c305cbac9cf18f03fefb82ac9d02c5948d90c101c38c87f0a76698cda2b92eb9dda6f71befb7fde109a592d4cb088fdbc0f907ecdd9a8702dac995d302cef4b3ad01cff8d9e55ec2c08b45a89df71fc0ead912f3d9cf09f3bb9176000501c101d9d5f9739cd36facad61adaf20b9e5208fd713bca308eced06bee102f9cf01e2c971c335f91efb250ae52a001901c101148b02000501c1010af728f109861ca7acb1959910fe8183f38f0c90eeb9d29d07dc97deeec105d4d5d6d18502c9b2caa4eb01c5d1c6968d67c38cb0932f879cf2fd1c9df7decb09b4d2ca99089da28fd307f9e9b9ad02df8baff102d3a3938f01d2d3cff75d000601c1019beffd1ff5b2f313939ec50a83fddb0f000501c101de96d374dcf170e68f62cfe520eff7208fd713dce108fbcf06c9cb02fec501e5c371c336d31efb240af72a001a01c101cf01000501c1010b8128fb09861cc19fc3adef118dc68ee8a90c9bfb9cef8b07e39fefbb8705d9ecdaa2e302cbdffabead01c786aff29b68a1e8a9c52fb2a3e4ab1cb7e2a2cd09bda0e0ef08a4e5e68508818cd8fb02e1ccccd702d5d9c8a901d494ae81018e89f68b46dc8fab2092cce513a4e1a30a8d94bd0683c38902e0d78575c7d771cda963aa83218e81208fd713eee70983e906cfcd0381a301e79575bd37851efb240b810ad70aa90983038101e701a5694d372321150f0b070503011313af010101be00190101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1327,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2125 0xda32af509861482f8f4c293098cfce3c0fd06d6a8a6ebb10384a9cbeaff01e8ffadc0997a85e0fd8737bce6a1c921a4bdaddf0b8c94b9f509d9d9bec709d48aedd1039df394ed039c83cf9b01f8abbfdb70f0eeb556000501b201bd898d03001101b20189cded6aff8727f6a31f97af17fa950af1db069ea303b68318000b01b201a301001a01b201c701000601b201ad2aff0986149283e5babd0993eab9e0b306dbabf793bf0386ce93a09101eaaef1f9d77ae1da958937e6cbf2a721bdc791b10b94c2b0bb09e180fbc909dbae8d9f03a0aafec3039eba84b501f9e6cbf571c5f3fb54000501b201d7e6a303001101b2018ab5c36aff872894ad1f97af188c9b0af9f5069ea303b8cd18000b01b201ad01001a01b201b901000601b201b92b8b098614a490ecfe89099c87d4b9a706e1b0a4aa830389ad9c938d01ec81c48bbb7bd08598a53898dfb9cb21dbd2efad0b9ec6a58f09e9e3c4e509e48bcce303a3a196f703a1aec4a101fab5c2c772abfacf54000501b201f7efd703001201b201b1f76aff8728b8b908000701b20183e1069ea303bbd908000b01b201b901001a01b201a901000605bc01bb2b8d098614a79383c9ab099db798f2e506e2b18198b90389e7ddd0f701eca4d1e3e17be2b783bf38a18db09121e0d4e9d70ba09ca39d09eb9ed0ff09e5c5ecd903a3dfc5d503a1eccef301fadae2c572bcfbdd40aeb79b23fd9b5b001202de018bc6d56aff8728bebb09000701af0185b3069ea303bc9b08000901af01210dbb03001a01af01a7010100000f9b02000dc52b97098609a4a4ef929b06e7b4d1c0c7038c8ca5868901edd4969d9f7cbeb09bc138caf380ef21f9decda90ba8ca99e309f2c68e8109ece98ca703a697afab03a4a3848d4f000601af019281a303000501af0197f98b03001101af018caeab6aff8728dcc509000701af018dcd069ea303bee508000b01af01c501001a01af019a010200000f9102000dcd2b9f098609a9e380f89306ebb7c4fa9f038df6aafdb101eee0ccfeb77d87f7c8a938ecaadb87228de6b6d10bafa2929b09f8b2bee909f2d28bff03a890eaa303a69baed54f000501ac0173d685db40aeb79b2498a40b001301ac0181a36aff8728f4cd08000701ac019495069ea303c007000c01ac01cd01001a01ac0190010006048701d32ba5098609adf1cea4cd06eeb9dbc5c1038fa5efb6ef01efc9f687a97dbf8d89f73985b4bed9229ceca5cf0bb4a48cc509fce3e3b709f780ebe103a9cbf6bd03a7d5cecb45000601ac0189898503001a01ac01bfbd6aff872986d308000701ac01998b02001101ac01d301001a01ac0189010006048101d92bab098609b2809bd18706f1bbf290e30390d5b3f0ad01f0b39f909b7df6a2cbc5399ebea2ab22abf294cd0bb9a686ef0a8195888509fbafcbc303ab8782d703a98feec145000601af01bc8caf03001901af018dfdd76aff872998d909000701af019e8102001101af01d901001901af010f8102000503fc01fb02000ddf2bb1098609b68ee8fdc106f4be88dc85039284f8a9eb01f19cc8998d7eadb88d9339b7c885fd22baf883cb0bbea881990a85c6acd309ffdeaba503acc28ef103aaca8eb749000501a60174ef8fd904001901a6018ebbf16aff8729aadf09000701a601a2f702000f01a601200ddf03001a01a601fa01000509b6010df12bc3098606fdc4ccbdeb039693c5d6a501f3d8c3b3e37fd2f8d1fd3a82e5b0f322e889d0c50bcdadf0970a92da9abd0a8ceacacb03b0f3b3bf03aef8ee9940000601a7018899d703001901a7018ff6bf6aff8729e0f109000701a701b1d902001101a701f101001a01a701e501010000000df72bc909860780c6e3898d0397c38a8fe301f4c1ecbcd501808a8e93cb3a9bef94c522f78fbfc30bd2afeac10a978bbf8b0a9199aaad03b2aebfd903b0b38e8f47000601aa01bb9d8103001a01aa01b4d96aff8729f2f708000701aa01b6cf02001101aa01f701001a01aa01df01000504a701db02000dfb2bcd09860782c89ce5f90398b88d8bb701f58887eda10180aef1e9ff3aaccb81d1238193b4970bd5dbe6dd0a9a81d7bf0a948dea9903b3ab9d9503b1afa3b344000601aa01dd9f9d03001a01aa01de956aff8729fefb08000701aa01b9f302001101aa01fb01001a01aa01da01000504a101d902000dfd2bcf09860783c8f9d4af0398f2cec9a101f5ab95c5c70180c1a3d5993ab4f8f897238695aec10bd7b1e4eb0a9bbce3d90a95c88a8f03b3e9cbf303b1edae8544000501d30176eea0ab04001901d30190f2f36aff872a84fd09000701d301bbc502000f01d3011f0dfd03001a01d301d8010200002b1d1701091412011815020d08010101010112000000060a08062906010c06100502191701050113122e000a03ea010e892bdb0986039bd1d7bc9d01f6fde7d7ab0181afced8b53ae78cbfbb23a4a18cbd0be1b5d9bf0aa49facf50a9ea5c9d303b6dfe4a703b4e1edf13b000501a40177d4a6ff04001901a40191efa76aff872aa98909000701a401c5b102001101a4018901001a01a401cb010100000ec102000e932be50986039df69ef1af01f8adac90e901828bc7f0b73b90f2909923bdaaf08f0be9e3d0850aabc6e9f70aa5c8e9a103b997cdfd03b798a38b440005019e0178a9acc5040019019e0192d6fd6aff872ac793090007019e01cdcb02000f019e011e0e9303001a019e01c0010200000eb502000e9f2bf1098601f9fffea2cd0182f9f2f3d33bc385d7bd23dbb6ce8b0bf3e7c4d90ab4a9b3930aaea6a8e503bc8de6b103ba8ce2f701c18ba5d1798fb39940aeb79b1da0def511c6ec930998f5cd0496fba302c0fd950193d3b16aff872aeb9f1f97af12dae90bd7b7069ea302eaed01d9db728533eb1f8d1d0e9f0aaf0aa90983038101e701a5694d372321150f0b07050301130eb4010201a1003b0101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1327,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block62 (.nil))
      25 1944 0xccd2a9f09861fd7adc4dc9b13819ba99ddd08d280e4999306ab898ddf9f02f0d5cc88b101dd99e0ebb773ef81fba934d5afb8871fcce9a1d10ac4a38b9b099aecb1e90995c290ff0388f9bba303879685d501ebe2bd956b95bedb5c000501e401dcbfc903000901e4018d9baf03000501e40182d2a371dae725f3cd1f97af16defb0aab95069ea303b98718000601e401811f8d220ccd06001a01e401cb010100006a0d02030614110601020e05010101011500050cc2010406181817070a0813051b13030e0e000b03a301d32aa509861fe6b8b5d4c5138aa1ecffc308d68fb1c5cd06ae8ba4aac102f28590c1ef01de8389f4a974a697bcf734eeb99bd91fdbef90cf0ac9a585c5099f9dd6b70999f0f0e1038ab4c7bd0388d0a5cb01ecd2de8b6bc8c2855a000501bc01edc0d703000901bc018fd2b103000601bc0190bd7290f92685d31f97af16e9e50ab08b069ea303bad917000601bc019f1f8d220cd306001a01bc01c101000a058801d52aa709861febbc85fcd3138da483cae508d7bef5ff8b06af8c8198f702f2bfd1ffd901dea697cccf74b8c9a89134f6e7929f1fe0f18af90acafb83d309a0d8e2d1099bab90d7038af2f69b03898eb09d01ecf893dd6bd9c39340aeb79b23f396b162000901e70190ba8703000601e701a59b72a2ff268bd51f97af16edb30ab1dd069ea303bb9f17000601e701a91f8d220cd506001a01e701bd0101000005240c018501020201141c0d0a12000609b501110302031816020e0d10051701181402020112000c01ea01db2aad09861ffac6f6f4fd1396aac7accb08dbcdc3abc506b28e97e49902f3ef96b99701df8fc0d5c174efdee9df358ff0f5f11feff6f9f70acffcfdfd09a58a879f099fd9f0b9038cae82b5038ac8d09301ede8b4d36c8cc6bd5a000501e5018497bf03000901e50192f18903000501e50183e3b572d991269ddb1f97af16f89d0f000701e501bcf102000601e501c71f8d220cdb06001a01e501b3010100000606030101011e1003185e1e0d0717031007120000000302010112070e0a050a08492e0101182f022d000b0996010ce52ab7098613a5b5b8a4f508e2bb99cafb06b791e88ca702f693ddeea901e0bf858eff75cbd881e135b9d6c6cf208980ddc90ad8aaf4c309acb1c4a109a6fd9087038ee5ec8b038cff85ad01efa3c0ed51000a01b701a0c48103000901b70196f7b703000501b70184cb8b73b3af26bbe51f97af178aa30da6ed069ea303bfcf18000501b7013ff91f8d210ce507001a01b701a30101000001070081000cf92acb098613c3cb9a95c908f096c689e706c19988dcc302fadcecd8cd01e39e8e81fb7783cab1e5368da1e88b20bb94a4ed0ae986e1cf09bb80bea509b5c3cfa30393d5bfb70391ebefe101f299d9a15b000a01b601d99d8503000901b6019f849303000601b6019ab774e7eb26f7f91f97af17aeaf0acfa1069ea303ab9917000b01b601f901001901b6011083010100000ffb02000cff2ad1098613ccd1ddf7af08f4a593b6a106c49b9fa7e502fc8cb1928b01e487b78aed77badff3b336a6abcbdd20ca9a93eb0aee88dbf909bfb1e2f309b9f2af85039590cbd10393a68fd701f389fa975b000a01b601ea9e9303000901b601a1bb9503000501b60186d8d1759dfd2789ff1f97af17b9990ad497069ea303acdf18000a01b6010cff02001a01b601fa010200000ff502000d832ad5098613d2d68b8df308f7849ca99d06c69cd984d102fd81b48ddf01e4cdd2bbb977dfc3c9e736b787b8e920d49e88bf0af1b4d89509c2a7fba709bce6eef103968da98d0394a2a4fb01f3d4e5bb5a000a01b301f5c9c703000a01b3018ac102000601b301828d75c2892796831f97af17c0b50ad7bb069ea303ade317000b01b3018301001a01b301f401020000000d852ad7098613d5d8a1d99508f8b3e0e2db06c79db5f38702fdbbf5cbc901e4f0e093df77f1f5b58136bfb5afaf20d9a082e90af38ad6a309c3e387c109bea18ee70396cbd7eb0394e0afcd01f3fa9b8d57000901df0124fb9fa104000901df01a3f29703000501df018796eb75d48f279c851f97af17c4830ad98d069ea303aea518000b01df018501001a01df01f10101000004021b04140f07150101031404180a0f1000000011020318026012010513010301010e28000b01e1019d2aef098613f9f2b0e0ad0988ee9694c306d3a690a08f0382fa87b1c101e89684b7a779cecbbbb937a3dcbdf72195b7bee10b8792bfcb09d5a899f909cfdc8def039cb888d3039ac9afa501f7bb9ee550000a01e101a9ca8f03000901e101aac1b903000601e1018fd36aff8727e49d1f97af17efab0aece5069ea303b4bd17000b01e1019d01001a01e101cf0101000010130502560103101e01010315010e0000000c01030202013018170126030105010c0706122a000a01ba010da12af3098613fff6ddf6f1098bcd9f87bf06d5a7c9fcfb0383ef8aad9501e8dc9fe7f379f3af91ed37b4b8ab83219fbbb3b50b8abebbe709d89eb2ad09d2d0cddb039db4e68f039bc5c4c901f8868a890189f5e48340aeb79b25b4eefb11c6ec930998f5cd05ac8fed02c0fd950189b98f6aff8727f0a11f97af17f6c70af089069ea303b5c101d9db728533eb1f8d210da10aaf0aa90983038101e701a5694d372321150f0b07050301130fc9010101b000290101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_03Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1327,1,true⟩],1499,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block63 (.nil))
      34 2710 0xbdb29ad09861db8dee2edfd11d59fa1dbcb0883eba6ccc505f1dfe0c99902d6ceb7c49701cdc8d4c2c16bd6e99cdf30f8f5d2f11daef9e4f709e4fdf6fd08c7c3fa9f08c2c9f5b902ed96d3b502ebc3a79301db8dcbd363cbffbd5c000501ba0199aabf03000901ba01df868902c0fd9579b4b56aff87239cdb1f97af15919d09cdd3069ea30399f11f000501ba013ac71f8d220bdb07001a01ba01b701010000129b02000be729b909861dd6f4c4ded111e7aca99f97088c88c1a5b905f7e48ddfdd02d9adc0b79301cf9ba6d4a56cc5949ffb31ab899a951dcd85c2f309ef81ebd108d0a6c3bb08cba7b4fd02f08cebe902eeb7e6ff01dcee8dbf64b2869164000501ba01bbacdb03000901ba01e3f48d02c0fd957ab0e96aff8723c0e71f97af15a6f109d7bf069ea3039d951f000601ba01831f8d220be706001901ba01129a02000501ba01ff02000bf329c509861df58aa6cfa511f9b9b0e2e30894a5dbfead05fde8baf6a102dc8cc9aa8f01d0edf8e6896db3bfa39731dd9ce1b91deb91a0ef09f985e0a508d9898cd708d484f4c102f383849d02f1aca6eb01dececfab65988ce55e000501ba01ddaef703000901ba01e8e29102c0fd957bad9d6baed923e4f31f97af15bcc509e1ab069ea303a0b91f000601ba01bf1f8d220bf306001a01ba01fe01000501ba01ed02000bfb29cd09861e8998e7efdd1285c28b8feb0899e3ede4a50681ebaeaff902ddf6cfa1b701d1faafc7a16dfd86cfff31fed4bbd11dff998a9709ffddd8dd08def5bdbf08d9edf49902f4fcbf9502f3a4d1b301dfe4a5f365dc919d40aeb79b21f485df66000901ba01ec80e903000501ba0180956bf6f123fcfb1f97af15cafd09e7f3069ea303a2d117000501ba013be71f8d220bfb07001a01ba01ec0102000011d302000c8729d909861ea7aec9e0b11297cf92d3b708a28188bd990687efdbc6bd02e0d5d894b301d3cd81d9856eebb1d39b32b0e882f51e9da4e8930a89e1cdb108e7d886db08e2cbb3dd02f7f2d7c902f699919f01e1c4e7df66c297f164000501b7019687fb03000901b701f0eeed02c0fd957cfcc96ce39524a1871f97af15e0d109f1df069ea303a5f51f000601b701a31f8d220c8706001a01b701d20100060687018d29df09861eb6b9bad8db12a0d5d6b59d08a68fd5e9d3068af1f291df02e2859ccdf101d4b6aae1f76fa2c794e932c9f1e6c71eacaad7910a8ee3c7db08ec89aba908e6fa93bf02f9ade3e302f7d3b19501e2b588d566f59b9b5a000501df01a7898903000901df01f3a5ef03000501df01bae36d99a724b38d1f97af15ebbb09f6d5069ea303a7c717000601df01c11f8d220c8d06001a01df01c501010000080a2a2a1a1b150108000000090112060e3306191803100101040e200005010107079c0100000c9129e309861ec0c0dba8f712a6da83cbe108a8eededccf068cf3abeecb02e2fa9fc9c501d4fcc692c36fc7aaeb9d32dacdd3d31eb6aecbe50a928fc3f708eeffc3dd08e9eed3ab02faaac19f02f8cfc6b901e2fff3f967979db75d000501b701b2b4bd03000901b701f4f59b02c0fd957de49f6dbdb324bf911f97af15f2d709f9f9069ea303a8d31f000601b701d51f8d220c9106001a01b701bd01000604a8019729e909861ecfcbcca1a112afe0c7adc708acfdac8989068ff5c2b9ed02e4a9e4838301d5e5ef9bb56ffec0aceb32f3d7b7a51ec5b4bae30a9791bea108f3b0e8ab08ee9db38d02fbe5cdb902fa89e6af01e3f094ef67caa0e15a000501ba01c3b5cb03000901ba01f7ac9d03000501ba01a2b96df3c524d1971f97af15fdc109feef069ea303aaa517000501ba013cf31f8d220c9707001a01ba01b10101000011a102000c9f29f109861ee3da8dc1d912bbe9a1dacf08b2bbbdef810693f8b5f3c502e693e9faab01d6f2a5fccd70c887d9d333958f91bd1ed9bca48b0a9de9b6d908f99d999308f486b2e502fddf88b102fc8290f701e585ebb7688ea59964000501b701da8cb303000901b701facaf502c0fd957ef5b16ebbdd24e99f1f97af168bf90a85b7069ea303acbd1f000601b7019b1f8d220c9f06001a01b701a00100050aa9010ca329f509861eede1ae91f512c1edcef19308b59ac6e1fd0695f9efd0b102e788ecf5ff01d7b8c1ad9970ecebb08733a5eafec91ee3c098df0aa195b2f508fc93b1c708f6faf2d102fedbe5ed02fcfea69b01e5d0d6db68b0a7b55b000501b701e5b7e703000901b701fc9aa103000501b7019eed6edfe924f5a31f97af1693950a88db069ea303adc917000601b701af1f8d220ca306001a01b7019901010000000cab29fd09861f81efefb2ad12cdf6a99e9b08bad8d8c7f50699fce38a8902e8f2f2eda701d8c4f88eb171b6b2dcef33c7a2d8e11ef7c882870aa7edabad0981ffe2af08fce3f2a90380d5a0e502fef6d0e301e6e6ada368f4abed40aeb79b22fc8ecf69000801bb0104ffb8f902c0fd957ff1e56fa881258dab1f97af16a1cd0a8fa3069ea303afe120000601bc01d71f8d220cab06001a01bc018901000801bc01000caf2a8109861f8bf79082c912d3fad6b4df08bdb7e1baf1069bfe9ce6f502e9e7f5e8fb01d98b93befd71db96b3a333d7fec5ed1f81cbf6db0aab99a7c90984f5fae308ffd8b2950381d1fea102fff2e68701e7b198c76996ae895c000501be0187ba8303000901be018188a503000501be01809ba16fcc8d2599af1f97af16a8e90a92c7069ea303b0ed18000501be013deb1f8d220caf07001901be011181010100000107008110e902000b2a8f09861faf90c29bab12e989f4c3cd08c784c0cda306a383a6ebef02ed81c099e101db80f3a98772dbf3a1d93492c083d71fa4d9cf810ab6f39aab098f93d0990989f091cf038586c5b30383a5b0c501e9b790856a8db5eb68000501bb01af91f903000901bb0186ddff03000601bb01acb370cab725c3bd1f97af16c28b0a9e85069ea303b4d717000601bb01b11f8d220cbd06001a01bb01e801000501bb01e102000cc12a9309861fb997e2ebc712ef8ea1da9108c9e3c9c09f06a584e0c8db02edf6c395b501dbc78ed9d37380d6f88d34a39bf0e31faeddc3d50aba9f96c7099289e8cd098ce4d1bb038683a2ef0384a1c5e901ea81fba96aafb8875e000501bb01babdad03000901bb0188adab03000501bb0181d5ef70eec325cfc11f97af16c9a70aa1a9069ea303b5e318000601bb01c51f8d220cc106001a01bb01e00102000010d702000cc72a9909861fc8a2d3e3f112f894e5bbf708cdf296ecd906a886f793fd02efa687cef301dcb0b7e2c573b7ecb9db34bca5d4b51fbde3b2d30abfa190f10996bb8d9b099193b19d0387beaf890385dbe5df01eaf29c9f6ae2bbb164000501cb01cbbebb03000901cb018ae4ad03000601cb01948971a4d525e1c71f97af16d4910aa69f11000501cb01b501000601cb01e31f8d220cc706001a01cb01d601020000070e0c2c14173406080e000701c00110d302000cc92a9b09861fcda6a48bff12fb96fc879908cfa1dba69706a987d482b302efe0c98cdd01dcd3c5baeb73ca9ea4f534c4d3cafb1fc2e5acfd0ac0f78eff0997f699b50992cdd1930387fcdde7038699f0b101eb97d1f16af3bcbf40aeb79b23d1949511c6ec930998f5cd058bcc8302c0fd950182a8e771b6db25e7c91f97af16d7df0aa7f1069ea303b7fb01d9db72853eed1f8d220cc90aaf0aa90983038101e701a5694d372321150f0b070503011310d2010201b9003d0101000100
      (by decide) ⟨749, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1327,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block64 (.nil))
      24 2353 0x1f030217010e0a301e0f03020a0b01011011000701f00113fd02000b9528e709861c88dfe7f29310ebd38b91a50c83dff5d5bf07d3ebcaf0cb05cec6aeb0b702c6cec3d09901c3fbf5b08f66d398f4d12ed4ae9ddf1bffb5abb909aabcb9930894afcf91088fd3989702dc8fefdb02dac6b2dd01d0eff69d5ef8d8d365000501ef01d2f2f103000901ef01c2d9c702c0fd9573dedb64debf21ca951f97af1492f309949d069ea30386df1f000601ef01e91f8d230b9506001a01ef01fc01020000040e0119320218100817010d01050501100000000c040107120311020419170118180c0305010202142e000b07d4019928eb09861c92e788c2af10f1d7b8a7e90c8887cce5cb07d6cad3e3c705d0c7e88da302c7c3c6cbed01c4c290e0db66f7fccb852ee58a8aeb1c89b9a08d09ade8b5af0897a5e7c50892c7d88302dd8ccd9702dbc2c88101d1bae1c15f9adaef60000501bd01de9ea503000901bd01c4a8f303000501bd0188976aff8721d6991f97af149a8f0997c1069ea30387eb17000501bd0137fd1f8d230b9907001a01bd01ef01000604be019f28f109861ca1f1f9bad910faddfc89cf0c8ec38fbddd07dad9a1908105d3c9fed8c502c8f38b85ab01c5abb9e9cd67af928cd32efe93eebd1c98bf8f8b09b2eaafd9089bd78c930896f6b7e502dec7d9b102dcfce7f701d2ab82b75fcdde9940aeb79b1fef9fb368000901c401c6dff502c0fd9574c6b16aff8721e89f1f97af14a4f9099cb7069ea30389bd1f000601c4019b1f8d230b9f06001a01c401dd01010300060df70113c502000ba728f909861cb680badb911186e6d6b6d70c9792bdddf507e097b2f5f905d7ccf2929d02cadd90fcd301c6b7f0cae567f8d9b9bb2f9fcbc8d51cacc6f8b309b9c2a89108a1c3bcfb089cdfb7bd02e0c194a902def592bf01d3c0d8ff6091e2d165000501bd0185f69b03000901bd01c9fecd03000501bd0199a96aff872280a71f97af14b3b109a2ff069ea3038bd517000601bd01c31f8d230ba706001a01bd01c4010006069301ab28fd09861cc087dbabad118ceb83cd9b0c9bba94ee8107e2f6bbe8f505d9ceabef8902cbd293f8a701c6fe8bfbb1689dbd8fef2fb0a7b5e11cb6caed8709bceea4ad08a4b9d5af089fd3f7a902e1bdf1e502dff1a7e301d48bc4a360b3e4ed60000501bd0191a1cf03000901bd01cbcdf903000501bd01c2e56aff87228cab1f97af14bacd09a6a3069ea3038ce117000601bd01d71f8d230bab06001a01bd01b901010000000bad28ff09861cc58babd3bb118fed9a98bd0c9dce80b68707e4a680a2b305dacf88ddbf02cc8cd5b69101c7a199d3d768afeefb892fb8d5aca71cbbcce7b109bec4a2bb08a5f4e1c908a18e979f02e1fca0c302e0afb2b501d4b0f9f560c4e5fb67000501d90196f7a903000901d901ccb5cf02c0fd9575d7c36aff872292ad1f97af14be9b09a7f5069ea3038da71f000601d901e11f8d230bad06001a01d901b3010100003104270202020317010f1703010301010116000d06ac01b3298509861cd4969ccbe51198f3ddfaa30ca489c38e9907e8b4cdceed05ddd19fa8e102cdbc99efcf01c88ac2dcc968e784bcd72fd1df8ff91ccad2d6af09c3c69ce508aaa6869708a5bcf78102e3b7acdd02e1e9d2ab01d5a19aeb60f7e9a560000501c001a7f8b703000901c001ceecd102c0fd957695dd6aff8722a4b31f97af14c98509aceb069ea3038ef91f000501c00138ff1f8d230bb307001a01c001a101010000138102000bbf299109861cf2abfebcb911ab80e5bdef0cb180c8bebd07f0d1e8a7e105e3d5ccbfa502d09ba2e2cb01c9dd94eead69d5afbff33083f2d79d1ce8deb4ab09cdca91b908b388cfb308ae9ab6c502e6adc59102e4de929701d781dcd761ddeff96a000501bd01c9fad303000901bd01d3dad503000501bd0192916aff8722c8bf1f97af14ded909b6d7069ea303929d17000601bd01bb1f8d230bbf06001901bd01138002000507de010bc9299b09861d8bbe9084ff11ba8bd6b6990cbbe3e2a6db07f7bfbec79705e8d99ce7b302d2bfea97dd01cb8cd9a7eb6ab1a8d7f530add8a7fb1d81e897fd09d5f887ff08bab08cb508b5bdd69302e8e5aee702e794c7b101d8bce8f162b2f5bf61000501c001e6a79503000901c001d7e18302c0fd9577f9e76aff8722e6c91f97af14f0df09bef1069ea30394fb1f000601c001ed1f8d230bc906001a01c001e501000503a901e102000bcb299d09861d90c1e0ad8d11bd8ded81bb0cbdf7cdeee107f8ef8380d505e9d9f9d5e902d2faabd5c701cbafe780916ac3dac38f30b6869ec11d86ea92a709d7ce868d08bbeb98cf08b6f7f68902e9a3ddc502e7d2d28301d8e29ec362c3f6cd64000501e901ebfcef03000901e901d8c8d903000501e9018ec56aff8722eccb1f97af14f4ad09c0c3069ea30395c117000501e90139f71f8d230bcb07001a01e901e0010200001501020206080a43180525050201010101160005160104060301010f0c30600e0a0310011f0e07011213000a04b6010bcf29a109861d9ac980fda911c3929a97ff07fbce8bf3d105ebdbb3b2d502d3efaed19b01cbf682b0dd6ae8be99c330c6e28bcd1d90ee86fb09dafa82a908bee1b18308b9ecb5f502eaa0bb8102e8cee7a701d9ad89e762e5f8e95b000501ba01f7a8a303000a01ba01988502000501ba01b8816aff8722f8cf1f97af14fbc909c3e7069ea30396cd17000601ba018b1f8d220bcf06001a01ba01d50101000012d102000bd129a309861d9fccd1a5b711c694b0e3a107fcfdd0ad8f05ecdc90a18b02d4a9f08f8501cc999089836afaf084dd30cf9082931d95f081a509dcd080b708c09cbd9d08bba6d5eb02eadee9df02e98cf1f901d9d2bfb962f6f9f740aeb79b20fcfdfd6c000901be01daffdb03000501be01ccdf6aff8722fed11f97af14ff9709c5b9069ea303979317000601be01951f8d220bd106001a01be01d0010200000107008112c702000bd529a709861da9d3f1f5d311cc98ddf9e507ffdcd9a08b05eeddc9fdf702d59ef38ad901ccdfabb9cf6b9fd3db9130dfebef9f1d9ff3f5f909dffbfcd308c392d5d108be9b95d702ebdbc79b02ea89879d01da9daadd6398fc9340aeb79b2188a9b111c6ec930998f5cd04dccf8702c0fd9578f69b6aff87238ad51f97af1586b309c8dd069ea303989f01d9db72853aa91f8d220bd50aaf0aa90983038101e701a5694d372321150f0b070503011312c6010201c1002f0101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1327,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 172 0xfd1021303030201101f1104040e060201192104040701141800051601cd0209081f0f051517071702240105070e050200000fc91700050601bb0100050601ab0100050601a901000506019d01000506019301000506018b020100000f830700050601fd0100050601e70100050601e10100050601dd0100050601db0100052001cd02150103040f1d17010f02020202013d04070112050200000ec3020100000eb702012300430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1327,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block66 (.nil))
      36 310 0x11c1020f04100405176d24300e040203020e0511bf02030b111a1602610e07022f0f0b010e0504000011b32b00050601a301000506019b01000506018d020100001185021f08100423020301010117260c010e0511831a00051901eb02110403302108070b0d1105010d0d0e0510e91400052901e30100050601d90100052301d502030416021503175532040618020f04020101120510d31800053901cf0201000010c3021106020112020411072e01010f2d010a011900074701c1021d07151b180e05020240010501030e0510bf0203000010b7021701010f051d3e061b030b0c0c2800051a01a502081609187812040101120402180d0402050112050200001087026f1d04180410040e0703181503120101010412051085020300000ffd3800050601f7020100000ff502010900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1327,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block67 (.nil))
      35 196 0x13f302100404021842030113061306020a0101030104010101160502000013e12000051d01c9023301062906012606031402040c0513c71200052701bd0100050601b70201000013a5021007030e0a1016020815021818010217100513a30203000013832200050601e90100050601e30100052001d9020f0406121d191701111f020b010301030202120502000012d51b00050601c90100050601bb01000506019d0201000012810700050601ef0100050601d50201000011c902010900450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1327,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 184 0xfd10201030103020101183c080201010b0d300b0504020101124e090708011c2000051a01cd0215040203010118170111070b0c0130090f0114000568010fc90200050601bb0100050601ab0100050601a901000506019d01000506019301000506018b020100000f830700050601fd0100050601e70100050601e10100050601dd0100050601db0100052001cd0210141403250104050101181408050805010212050200000ec3020100000eb702012300430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1327,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block69 (.nil))
      36 323 0x11c10232170125040202010101131a010c07051300054901bf0206020202010a0e18116715181a01090c0202120504000011b31b00050601a301000506019b01000506018d02010000118502351a0d040202031107180b05010201020102120511831e00051d01eb02190501010b0c0118180d0404150622060801120510e91800052501e30100050601d90100051f01d5020a0a5f020e080511050103080d020e0510d31400053901cf0201000010c3021105020c361902011a0b0d09010706021800064d01c1020b06020318021107167a0c0c180b0707100510bf0203000010b702180102190b0d040e06150318160407070801123000051801a502190501123711010401012e0209010b04100502000010870206010102010101012e02741b25250e051085020300000ffd3200050601f7020100000ff502010900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,2,true⟩,⟨1327,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block70 (.nil))
      35 194 0x13f302120d0114040a0b02011818121b030207020b0201140502000013e11e00051f01c902130c1304022221020212071617040e0513c71400052701bd0100050601b70201000013a5020e0b020115031814040a0b1b1a0f0701100513a30203000013832200050601e90100050601e30100051e01d902120c0119040f050443180102070c0301100502000012d51900050601c90100050601bb01000506019d0201000012810700050601ef0100050601d50201000011c902010900450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1321component_03Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,true⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1321component_03Block65 (.cons fangEightIntervalAt1321component_03Block68 (.nil)))
      20 1756 0x15fb0200050601e30100050601c90201000015ab0204011204032a0402541a07180201042d100515a91c00051b01e70278121e29050211060112060409040107100514e30203000014c31c000506019301000506018702010000148102153316021101062306060e0902010e0513fd0203001d00240fef010601dc011adde4bd9eb71085898b92a10bbabdacc3f307a59bb3ce8f05acadd9868b03e8e9e496d102b789919a8502a5a5efa79730000601ac010185a8be9db906000501a6013e9bb6d28105006801a101280ad103001a02fb01f7010b81025099adb7dba50ad128a3098601bad2a3f68361e1fab7dd2cb894df931ad4f2eca508f1d0f9b707e2d6b09d07de96daeb02cbc7badf02ca87c8f901c6f7d6b95ab6b2f742a7f2931e9290fd128af0cb09bcc79558000501da01cad99d6e9ddf6dddf95ff8f31ffdd11f97af13989708dcb906b2dd02f49301dfa5728535951f8d1e0ad12a001a02f501fb0103000015df020009000601dc011aecefae96e1108e8fcef4870bc0f8ef9c8507a9aa80fac905afafefd1ad03eafdcfded702b8b8d5d3c302a6cbafec8101bbbbccfef50185f3dbc8af3c000501a0013ebec4aaa7050068019b01280ad703001a02f701de010af70250c6ce8ac4a30ad728a9098662998ff9ab2cd19ec2e51ae3f8dba308f6d2f3e107e787d4eb07e2c5bacd02cd82c6f902cbc1e8ef01c7e7f7af5ae9b6a142cda7e51ea3928b12958aed09c1f3b352000501dc01cc93eb6edbf96e9bef60af85208fd71f97af13a38108e1af06b6ab02f5e501e0a3728535b31f8d1d0ad72a001901dc010aef01040000000add28af09861afbfa9f8f8b10979692d5ed0bc7b4b1f49707adb8cea78305b2b2869ccf03ed91bba6dd02b9e89a8d8102a7f0f0b0eb01bca4f687e70186bef8f3a562d0a5baf93ee1d282cd2ceaa8a6b71af2fecaa108fbd4ee8b07ebb8f9b907e6f49aaf07c5b8bc9502cebdd39302ccfc88e501c8d898a55b9cb9cb42f2ddb71eb49399129fa58f09c79fd10194000501d901cdceb96f9a936ed9e560e59720a1dd1f97af13adeb08e6a506b9f902f7b701e1a1728535d11f8d290add2a001a01d901c5010ae502020600070581010ae528b709861b9088e0afc310a39eed82f50bd083e094af07b2f6e08cfb05b6b4f9d6a703f081a086e502bbd2a084a902a9cdc6b7a301bdb1ace8ff0187a3a081ed6399ece7e12d8be080cf1b8786b3c90982ace6c307f1a5aaa107ecdd9a8702d0b78e8b02cef4b3ad01c9edeeed5be0be8343a4cfcf1ecaea8112acf2e709ceaff90183000501e401cfc7a16fed8b6facad61adaf20b9e51f97af13bca308eced06bee102f9cf01e2c9728535f91f8d270ae52a001901e40115a5010100001502010218132e02021b0e070203130201011219000706970114e302000af728c909861bbda9b398c110beb2b8a8a70be3b6a89ce507bfa2c892a905bfbbbdb88d03f6bce2def702bfe0edb0e301bfeda883d564bfadaccb2dd6fdabc51bb49880c30991b2d5c107feb9988b07f9e9b9ad02d4e8b2d902d3a3938f01ccbed1cf67000601c70194f0c51efdedab12cbc1cd09deb4d30f000501c701d3f78b71a7d970e68f62cfe520eff71f97af13dce108fbcf06c9cb02fec501e5c3728536d31f8d250af72a001a01c701e201000504c8010b8128d309861bd6bbc4e18710cdbda9a0d10bee99c2858307c6909eb1df05c4bf8de09b03fa88c0d78102c285b4e5f501c19cecbd93659ba6c4cd2e80e2fca31bcda1e4950999e0cc870885e0d58d08818cd8fb02d7a09caf02d5d9c8a901cdf9dde90189f5e48344d39fa31f9a99ed12dcc2db09e7a98505ecf9b102d6ae8d728faf71cda963aa83218e811f97af13eee70983e906cfcd0381a301e795728537851f8d250b8101a7001a01c101bf0101000001070081000b8f28e109861bf9d4f6f9e910e2ccc7afbf0bfda4b2fdad07cfdcfdc49105cbc497e59502c59eff96db01c392cca79d669c83b3832ebba4ba8d1bf0afbcbb09a5babee9088ffeaac3088ba4b8b502dad4e3c102d98c92e701cfffd5a75ec5d5a96b000501c001c1f1e303000901c001c0a2c503000501c001a0c164a8ad21b88f1f97af148889098fa7069ea303858d17000601c001cb1f8d230b8f06001a01c0018f01010000148302000b9328e509861c83dc97ca8510e8d0f4c6830c81cc8a8db907d2bc86b78d05cdc5d1c28102c6948292af01c3d8e7d7e966c0e789b72ecc80a7991bfab3b18f09a8e6bb850892f4c2f7088e98f8a102dbd1c0fd02da88a88b01d0cac0cb5ee7d7c540aeb79b1fcd9d9711c6ec930998f5cd04c1f1f102c0fd9573c9fd64ccb921c4931f97af148fa50992cb069ea303869901d9db728537df1f8d230b930aaf0aa90983038101e701a5694d372321150f0b07050301131482010201c300230101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block73 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1329,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (fangEightIntervalAt1321component_03Block61 hcut01) (.cons fangEightIntervalAt1321component_03Block57 (.cons fangEightIntervalAt1321component_03Block56 (.cons fangEightIntervalAt1321component_03Block60 (.nil)))))
      14 166 0x969017602180a0e16021102020102150317010207090301031617000763010d0819170d020c1815031602090e01011011000a65013a0e0a0e181815020118061002020709030412130014630114d70201000014c10203041b11011205021a1b1106010d0b01190005350114a5021a04062e022605020311010402180d010a01120514a10203000013e70203020c0c12070214025e1901161a11081005023300190101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1321component_03Block74 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1323,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (fangEightIntervalAt1321component_03Block73 hcut01) (.cons fangEightIntervalAt1321component_03Block72 (.cons fangEightIntervalAt1321component_03Block71 (.nil))))
      22 129 0x15fb0200050601e30100050601c90201000015ab021204011306152c040113061910070101100515a91c00051d01e70201190a0b0201161304031818090106010701120514e30203000014c31e0005060193010005060187020100001481021a15090a0a030b0e110402191809010606010101140513fd02032200290101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1321component_03_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1411,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1321,1,false⟩],1323,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (fangEightIntervalAt1321component_03Block74 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  change (rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1321, 1, false)] 1411 3 (10 ^ 21)) → rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1321, 1, false)] 1323 3 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (fangEightIntervalAt1321component_03_closed hcut01)
