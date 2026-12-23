import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H1_R2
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
  private theorem rankEight1155Head1291component_06Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1373,1,true⟩],1695,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2247 0xda12b830986149cc1f9b1b90998ccc2e7f706deeba8bb93038899c0f7fd01eba8f3e1cb7ba1cef6953883d2b5db21cefea09d0b9aaa8adf0a839db5f709b6cbd6c103abdf91fd0392999ceb0280d2d7cb52000a01b301d4fa9d03000901b3019ccb9703000601b3019afd77d0e327f0a120a1dd17f6c70e000701b301b5c102000b01b301a101001a01b301ab0100060a8701a32b850986149fc8b7fdeb0999fe8296a506dfedbda9f90388d4d687b701ebccb3d1a17bb49b85ff388c8ca5d121d487b0970b9c82badd0a84df80a509b881d98303ac9fd5b70392d5f3810280f9b3a150000a01ba01dabe9703000901ba019db08503000501ba018eb0b777e2e927f6a320a1dd17fa950f000701ba01b68302000b01ba01a301001a01ba01a9010103000702fe019d02000dad2b8f098614aee8f0fbe509a0f5befe8b06e4f8a5d3f7038afcbfd4d901ecfdf2ffcf7c9197d59138b6add59f21edb4fff90ba4bcaad30a8ca6f48b09bf8fe5cd03aee2a6d9039585a1ef0282bafdcf018bbaf6db5900050b9401f691f903000801c70105a1a8ab04000501c7018f9bd978bd872894ad20a1dd188c9b0f000701c401b8cd02000901c401210dad03001a01c4019c01000501c4010401190612170154180b19081018011010000705d7010f8d02000db92b9b098609a99ebb949f06eb85a2ecdb038ddfbeb1b501eed2f29dd37d80e0b48d38e988f4e3228bebdfd50baececac70a95b0b29f09c7d3f4d903b1e5bbb50397f1a6f301f4ddcac576a7a7bd418ab7b322fb8ad35b001201b0019cb55b81a128b8b918a1ef0b000701b001bbd902000b01b001b901001a01b0018c01000809cd010f8b02000dbb2b9d098609aacffac2cd06ec87b7dbc1038e9ad3c0ef01eef6b28da97d93acc3f738f1c2e4d92290f4efcf0bb0a6fac50a96f1fccd09c989f79b03b2a5feef0398adfd8901f581fe9f76b8f48753000501a90180a4a903001101a90190b1ef5b81a128bebb18a5bd0c000701a901bc9b02000b01a901bb01001901a9010f8a02000609c801c52ba7098609b1c7b7aab306f192a085bf0390c2bd8e9101f0a7f1bbd77df0a99389399be494a722aaa2bfb10bb8e0eabb0a9eb9f0b309d09883e503b4e8d091039addabf701f6b880e17790f2f94e000501ac019aa4d703001201ac019d915b81a128dcc518b7c30b000701ac01bee502000b01ac01c501001a01ac01fd010100000ef502000dcd2baf098609b78db4e3eb06f59af3c0d70392af91cbf901f1b5f0faaf7ebad9d2b139bdcbd3ff22bec6ff990bbfc2aab30aa4c099eb09d5f08ded03b6eaddf9039cd084cf01f7c9cfc977d7a5a158000501d101af8baf03001101d10191f2f95b81a128f4cd18c5fb0c000701d101c0ed02000b01d101cd01001a01d101f401020000100d04020116021107062919131c0101100000001d051a21490c020c0b020a24000a0bcb010dd32bb5098609bba1f2eef506f8a1b28d890393e0d0faa701f2a0b0c9b17ef2be81ef39d6f9a3e122cde2af870bc4cbbaad0aa984f8f509da9295b303b8aca8a7039e86879101f8b6ead7788c8aff4f000501a901bed8b103001201a901b3a75b81a12986d318d0e50b000701a901c2b302000b01a901d301001a01a901ed01000601a901d92bbb098609bfb6b0f9ff06fba7f0d9bb03959290a8d501f38af098b37faaa2b1ad39f0a6f3c322dcfddef50bc9d4caa70aadc9d7ff09deb49cf903b9edf2d5039fbc89d301f9a485e578c0f0dd4e000501a301cea5b303001101a30192f3d55b81a12998d918dbcf0c000701a301c3f902000901a3011f0dd903001a01a301e5010006059d01df2bc1098606feaeafa5ed0396c3cfd78301f3f5afe7b57fe286e0eb3a89d4c3a522ec998ee30bcedddaa10ab28eb78909e2d6a4bf03bbafbd8303a0f28c9501fa91a0f378f5d6bb418ab7b323ddf2b550001101ab0193b4835b81a129aadf18e6b90c000701ab01c5bf02000b01ab01df01001a01ab01df01000906b601cb02000df12bd309860787c1eb8b83039ad88de28d01f6b4eed4bb018189b3efa53ad5ddb2cb2399eb9ead0bddf98a8f0abfdcd4a709efbcbb9103bff49c8d03a59493db01fcd8f29d7a9487d54d000501ab018cd9bb03001101ab0194f58d5b81a129e0f11986f70c000701ab01ca9102000b01ab01f101001a01ab01ca0102030007058b01c502000df72bd90986078ac8a9d7b5039c89cd90bb01f79faea3bd0181c1989ee33aef8b82ad23a986ce9b0be3829a890ac4a1b3b109f3dec2d703c1b5e6bb03a6ca969d01fdc68dab7ac8edb34d000501a4019ca6bd03001201a401b5bb5b81a129f2f71991e10b000701a401cbd702000b01a401f701001a01a401c401000504f9010dfb2bdd0986078cccd3b581039cfff7afaf01f7e6ae82e90181e6b0beb73afffee29923b398ee8f0be6b2fa850ac7a4c88d09f6cac7db03c2b6edaf03a7c3c2c901fe8ef4df7aec86c74a0005019e01a6d9e9030012019e01e0af5b81a129fefb1998fd0b0007019e01ccdb020009019e011e0dfb03001a019e01bf010005019e010dfd2bdf0986039dbb8cbee901f889edf2bf0181f8fccea13b88b8d28f23b8a1fe890be88baa830ac8e692bb09f880ca9d03c2f7b0e903a88098df01feb3a8b97afdd391418ab7b324abf3bf4c0011019e0195f5e95b81a12a84fd199ccb0c0006019e0103cd9d03000a019e010dfd02001a019e01bd01010000000e892beb098603a09e8b9bc501f9deed90c30182e8c5ad9d3bbb93f1d323d6d8dde50bf29dc9f70ad1efd0cf0a80c4d9a903c5fac5c503aaec9de301c39fa6997be79ecd418ab7b34e0005019901dff7eb03000d01990196f6c55b81a12aa98919b29f0c00120199011d0e8903001a019901b101010000010700810ea702000e932bf509860183c5c1fcaf3be5b5a1a123f086adc70bfad7b9ed0ad9b7c4b50a87d2e5f303c8bd96e703ad9bccd101c3d189e37cbf9dbf419b83a11dcac7dd11e4bb8909a687f5049cf7fb02c4c7fd0197e1e75b81a12ac79319c4a50d809706b9f902f7b701e1a175ff35d120971b0e930add0a8b0983038101e701a5694d372321150f0b07050301130ea60102019c003b0101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1373,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block0 (.nil))
      25 2232 0x107008110bf02000cc12aa309861fe691bac8bf138a8abcded908d684e1b6d706ae83bef4f302f281cb929d01de80f9f1ab74a588feb534edf8b9bb1fdbc8a2bd0ac9988bbf09bad1c4d708f2aadde10393c5ec9d02fbb8f4cb01f290a7ab6e87b4e563000501e101d7e602000a0fa4019eea9103000601e101959d70eec325cfc120a1dd16c9a70e000701e101b5e302000601e101c52097220cc106001a01e101be01020000360b34071a0f0708070a01010c0000004003053612090a02023001080b0623000c0c9801c72aa909861ff5b1f3c6b913939df8c3ef08da999fc1e106b189fdc1a502f3b38ac0cb01deebb9c0ad74dcedadf33587a6899d1feae3d2ab0acea19bb909bf96a3e108f6cce5a7039587b6cb02fceef78d01f384baad56000a01bc01e9b3c103000901bc01a1abf703000601bc01d5cb71a4d525e1c720a1dd16d4910e000801bc01b501000601bc01e32097220cc706001a01bc01b301000504da01b102000cc92aab09861ffabcdbf0b71396a4b790a108dbcadef08f06b28c92b08b02f3ee9fd08501df8ef9b08374efb9bddd358fdff9931fefece2a50acff9cbb709c0d7ee8f08f882e7e90395c7fa8502fdabcda301f3ab96835a000a01e101efa2af03000901e101a2979903000501e10186eb8571b6db25e7c920a1dd16d7df0f000701e101b7fb02000501e1013eed2097220cc907001a01e101b0010200001830060b010316051f040a01110006098b0105130a14071302161a1206190c0d000b08fb01cd2aaf09862084d2acc4b3139cb1b4a98508deadddcceb06b490bc8dd702f4e4c9eef901dfd5f98faf7594d1ddb135a0d3d8ff1ff9ff82990ad3aaabb309c3db82eb08faeeeced0396c980f902fea4f9cf01f3f8cdaf56000501bd01050aa601fb808b03000901bd01a3eddd03000601bd0195f971dae725f3cd20a1dd16defb0e000701bd01b98702000601bd01812097220ccd06001a01bd01a90101000001070081000cd32ab509862093f2e5c2ad13a5c4f08e9b08e2c29bd7f506b796fada8902f696899da701e0c0b8deb175ccb68cef35ba81a8e120899ab2870ad8b3bbad09c89fe1f508ff90f4b303988acba702ffdafc9101f4ece0b161000a01bc018cccd503000901bc01a6afc303000601bc01d6a77290f92685d320a1dd16e9e50e000701bc01bad902000601bc019f2097220cd306001a01bc019f01010000109d02000cd52ab709862098fdcdecab13a8cbaedacd08e3f3db86a306b8998fc8ef02f6d19eace101e0e3f8ce8775df829cd935c2bb98d7208ea3c2810ada8bebab09c9e1aca30980c6f6f50398cb8ee1038097d2a701f593bc8760000a01b60192bbc303000901b601a79ae503000501b60187ebe172a2ff268bd520a1dd16edb30f000701b601bb9f02000601b601a92097220cd506001a01b6019c01000501b6019302000cdb2abd098613b1deeabfe308e8889991ad06bb9fce95a102f882dddb8f01e1ceb89d897696e6cc9735dbe8e8b9209dbef1ef0adf94fba509cea68bad0984e8febb039a8cd98f0381cdd4e901f687cf8954000a01b601a4888d03000901b601a9dccb03000501b60188ac8f72d991269ddb20a1dd16f89d0f000701b601bcf102000601b601c72097210cdb06001a01b6019201020000108302000ce52ac7098613c0ffa3bddd08eeffd5f99306c0aab6bf9f02faaac7a8b101e2fff7cbb776f3e39ba936868a988720b6ecc1d10ae7ceeb9b09d5edff93098bf78b85039ccfaab10383fd83d701f7c999b7018bbaf65e0005038f0125c1b2b304000901b501adf4f503000501b5018997b173b3af26bbe520a1dd178aa30f000701b501bfcf02000501b5013ff92097210ce507001901b5011082010200000fe502000cf92adb098613dfc095b9d108fceecfc8df06cac087939b02fefa9ac2f501e5e2f6a89378addcb9cd36daccf7a320e9c7e1950af8c2cb8709e4fde6df099a93a49903a1d4ccf50388dbe1b301faccae9371f494fd5f000501da01e6ab9503000901da01b6a5c903000501da018aedf574e7eb26f7f920a1dd17aeaf0f000701da01c58b02000601da01dd2097210cf906001a01da01e401020000280c0905086f18330a0803020c0000001102040c0d1701121608301602010e24000a05ec010cff2ae1098613e8d3d19ee70981838dd3e906cdc6c5dfcd0380abd9f1a301e6cdb5f79578e5c0e98b36f3fac78520f8e391830afdcbdb8109e9c2c5e9099eb5abdf03a39697a3038a91e3f501fbc0c19572a8fadb418ab7b323f6f7835d000901b201b8e7af03000601b201aea3759dfd2789ff20a1dd17b9990e000701b201c6dd02000501b20140fb2097210cff07001a01b201db01000504b3010d832ae5098613eee0ceb7cb0983e68cb0c506cfcaefbd990381a284909701e794b5d6c1798ad988df3784eea6f12182f5b0f70b80fcbafd09ecc5dac509a1a1b0e303a4979e97038b8b90a101fc8df8c172cc93ef55000501cf0181fef703000901cf01babdf303000601cf01d99775c28927968320a1dd17c0b50e000701cf01c7e902000601cf018f2097210d8306001a01cf01d501010000020109120f092704051817100301010102021218000702ec010fd302000d852ae7098613f1e78d83fd098597cbdef306d0cd84abff0381dd999fd101e7b7f5c697799da598c9378da896e72187fec0f10b82d4eafb09ee87a4f309a2d7b3a503a4d7e1d1038bc7e6b701fcb4d49772dde0b959000501b20187c2f103000901b201bba99503000501b2018beed175d48f279c8520a1dd17c4830f000701b201c8af02000501b20141992097210d8507001a01b201d201020000000d9d2aff09861496b4fc98d50995e9c48b9b06dce6feddc70387a396d98901eae1f4829f7afcb6d6c137f2ded5ef21c4ec80a90b96f9aae30a809aa19b09b3dfd1bd03aade8b8903919ff0bf01f0dff6d974b0f7b1418ab7b324c9f2a911dff7eb09a687f5059b81bb02c4c7fd018df08977acd727e49d20a1dd17efab0d809706b9f903cef701e1a175ff42912097210d9d0add0a8b0983038101e701a5694d372321150f0b07050301130fb1010101b5002f0101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1373,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block1 (.nil))
      28 2241 0xbdb29bd09861de2e9f1eba511eebfc4a6e3088fa8c1faad05fa9596e2a102dab895fe8f01cfeec0b2896cf0ded79731bef0edb91dd8f6f4ef09f2fcfca508edc0f4ad08a9e7ddbb02f9eafc8f02e3a2c9e901e2d9e48958000601b80186f59522acd18d13b0b79d0a93a38304f48bcb02c4c7fd7dcf8f6c97ff239cdb20a1dd15919d26000701b80199f102000501b8013ac72097220bdb07001901b801128d02000507e8010be729c909861e81aae3e7991280e6bbf18f0897d1be90c10680a293fb8502dd9b94daeb01d1c3bfd08d6de0a7b69331f1cc8cfd1df7add4cb09fd8f9c9908f6cab2c108b2abecc702fcee90eb02e68eceed01e4c28a8d57000501bb0147cfdcc922cfeaa108000901bb01f98f9702c4c7fd7ecfeb6c97ff23c0e720a1dd15a6f116000701bb019d9502000601bb01832097220be706001a01bb01f10101000011d702000bf329d509861e9febd5e38d12938db3bbbb089ffabaa6d50686af9193e902dffe93b7c701d398beee916ecff0958f32a4a7acc11e95e4b4a70a87a1bc8d08ffd3f0d508baeffbd302fff1a5c702e8fad3f101e6aab091018bbaf6db4898c3fd22f383b56d000801b70104fe92e302c4c7fd7fd0c76c97ff23e4f320a1dd15bcc517000701b801a0b902000601b801bf2097220bf306001a01b801d60100050adb010bfb29dd09861eb496f78b85129fa7aded8308a5c0b7e08d068ab7e4cf8102e1eae7f5af01d4a6beace96f9aa0d4b732c68eec991eaa88f48f0a8e82fc850985da9a8d08c0c885db0381f3b3af02eaedacc901e7c59ee9699fbcc75b000501d3018abeed03000901d30181bfeb03000501d30180a6af6c97ff23fcfb20a1dd15cafd0f000701d301a2d102000501d3013be72097220bfb07001a01d301050de40101014e0b02020201200b03020c0902021011000701eb0111ad02000c8729e909861ed2d7e986f912b1cea5b7af08ade9b3f6a10690c4e1e7e502e4cde6d28b01d5fbbdcaed7089e9b3b332f8ea8bdd1ec8bfd3eb0a98959bf9098ee3d8a108c98c94e70384f6c88b02edd9b1cd01e9adc4ed6a8988835f000501ea01add88103000901ea0186c3b703000601ea01a78b6ce39524a18720a1dd15e0d10e000701ea01a5f502000601ea01a32097220c8706001a01ea01ac010200000706041b181701482d0102052711030715000616011401030104010f38012b1c010e05010301011213000a0be6010c8d29ef09861ee1f8a284f312bae1e19cc508b1fdf281ab0693cba0b49702e5ffa680b901d6e5fd99ef70c1cde2f1339297dbbf1ed7db83d90a9d9eabf30993a8b7ab08cdae9cad0386b892b902ef8fb48f01eaa1d7ef6abdede15b000501b801bfa4cb03000901b80189859d03000501b80181e7b96d99a724b38d20a1dd15ebbb0f000701b801a7c702000601b801c12097220c8d06001a01b8019f01000601b8019129f309861eec8df2d8ef12c0eedeb5a908b4e0f0de870695cfca91e302e6f5d09fad01d7acfcf99b70e6e682c533a38bbbab1ee1eda3cd0aa0cf8bef0996abcc8708d09aa1b10387b999ad02f088e0bb01eaef8f9b6ae186f55a000501b801cb82a703000901b8018adbe103000601b80192ad6dbdb324bf9120a1dd15f2d70e000701b801a8d302000601b801d52097220c9106001a01b8019701000508ef010c9729f909861efbaeabd6e912ca829a9abf08b8f5aee9910698d688de9502e8a78fcddb01d897bcc89d719ecab28333bcb98b8d1ef188d3bb0aa5d89be9099af0ab9108d4bca8f70388fae3db02f1bee2fd01ebe3a29d6b95ecd35b000501bb01dccef103000901bb018d9dc703000501bb0182d2db6df3c524d19720a1dd15fdc10f000701bb01aaa502000501bb013cf32097220c9707001901bb01118b0101000010fd02000c9f2a8109861f8fd9ccfee112d69c94cc8708bebbaca2c9069cdedc99ad02ea93e48bc301d9a5bc86f571e8faf1ab33dea0cae51f85ad93a30aacb9dbe109a0f6d4c908da94b2ff038afcf1c302f3b1bbd501ecfe90f56bdc9efb65000501bb01f48aa903000901bb0190cacf03000601bb01a8c36ebbdd24e99f20a1dd168bf90e000701bb01acbd02000601bb019b2097220c9f06001a01bb01fc0102000010f502000ca32a8509861f99ef9dd2dd12dca991e4eb08c19eaaffa5069ee385f6f902eb8a8eaab701d9ecbbe6a1728e9390ff33ef94aad11f8fbfb3970aafeabbdd09a3f9e9a508dd80b883038bfdf8b702f4aae88101edcbc8a16bffb88f418ab7b323ffe8856c000901b80192a19303000501b80183d3b76edfe924f5a320a1dd1693950f000701b801adc902000601b801af2097220ca306001a01b801f4010006038901ab2a8d09861fae9abefad512e8c38c96b308c6e4a8b8dd06a2ebd9b29102ecf6e2e89f01dafabba4f972d8c3d0a73490fbeaa91fa3e3f2ff0ab6cbfbd509aa8092dd08e2d8c28b038e80869f02f69dc0d901eee6b6f96cc5eab75a000501d10197a3bd03000901d10195ce9b03000601d101a99f6fa881258dab20a1dd16a1cd0e000701d101afe102000601d101d72097220cab06001a01d101e501010000210330271d1902010c03040301020e14000702f80110df02000caf2a9109861fb8b08fced112eed089af9708c9c7a795b906a4f0838fdd02eded8d879301dbc1bb84a572fddbeffb34a1efca951fadf692f30ab9fcdbd109ad83a7b908e5c4c78f038f818d9302f796ed8501efb3eea56ce983cb5f000501b801a3819903000901b80197a4df03000501b80184d4936fcc8d2599af20a1dd16a8e90f000701b801b0ed02000501b8013deb2097220caf07001a01b801de01020000000cbd2a9f09861fdbfbe9f4c31383fdbfc5f508d3a1e2d9fb06abff9597a702f18ba0f3a901ddb9fa91ff73fff0dee134dd84d9cf1fd1b682c90ac5e7abc309b7ceaffb08efbed8dd0392c4e5a902fabfc89f01f1c2efff6de49bd1418ab7b324cc899b11dff7eb09a687f5059d93cd02c4c7fd0185eaa970cab725c3bd20a1dd16c28b0d809706b9f903b4d701e1a175ff3eb12097220cbd0add0a8b0983038101e701a5694d372321150f0b070503011310c5010101bb00350101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1373,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block2 (.nil))
      23 2067 0x3041b1701186e1421030f0902010e0000000202010e06041818304503050f04121f1023000b0b92019f298109861ccaa5b7ffe11192fceeb3870c9febbcc98507e5dbd58bc905dbd4a4e6ad02ccc99caec301c7c5c49bf568c2f2fcab2fc1a8cfe51cc0e596a309c0a1dce108c091bdc907ff9391ff02eadb94c302d586b0d501d9d0a5f55c000601c1019af09120fcd3a912cd92f909dfa2a704daf9cf02d494ff78cbc36c97ff21e89f20a1dd14a4f90d809706e1d30389bd01ec8b75ff389b1ea1230b9f3b001a01c101ad01010000139702000ba7298909861cded0d9a7d9119f96e8e4cf0ca8c793fedd07eba1d2c58105dfdcf8a1c502ceb5f0ecab01c8d3c3dacd698da3bbd32fe3908fbd1cd589d68b09c7839cd908c697e7810884eb9c8702ecdda2ab02d6f989ad01daeb94cd66000601c101cbb58921948ee112dab1b109e699ef04dea6d702d6878779a1ab6c97ff2280a720a1dd14b3b126000701c1018bd502000601c101c31ea1230ba706001a01c1019601000504dd018b02000bab298d09861ce8e6a9fbd511a5a3e5fdb30cacf4ffd9c907ee84d1a1dd05e1e1a1ff9102cfac9b8b9f01c99ac3b9f969b2bbdba72ff483efa91cdf9bf5ff09cab3fcd508c99afbdd0887d7a18b02eddea99f02d7f2b5d901dbb8cbf960000601d701e3d7c5219fecbd12e180cd09e9d5d304dffd9b13000501d701cc9f6c97ff228cab20a1dd14bacd0e000701d7018ce102000601d701d71ea1230bab06001a01d7018a0102000021011022161304010233090702040e140007039a01138502000bad298f09861cedf192a5d311a8aaa4c9e50caf8bf5c6ff07efb690d08b05e2e3b6edf702cfe7b09ad901c9be83a9cf69c587eb912ffcbddf9f1ce4a585f909cc8cacd308cadcc68b08898da3cd02ee9eecd902d8af8bef01dbdfa7cf61000501c50144efe8e321a5dbab12e4a89b09ebb3c504e0e8bd02c4c7fd79e1d96c97ff2292ad20a1dd14be9b27000701c5018da702000601c501e11ea1230bad06001901c5011384010200000107008112f502000bb3299509861cfd91cba3cd11b1bde0aefb0cb5d0d78fa107f3cacedb9505e5e9f5baa902d198efc98701caa8c2f8d169fcec9acf3095ebaf811cf3c0b5e709d195bccd08cfa1a595088dafab9302efe0b78702d9e58eb101dcd3bad16b000601d501949cbd21b7a7f512ee9f8509f0cd9b04e3aaa302c4c7fd7aa2876c97ff22a4b320a1dd14c98526000701d5018ef902000501d50138ff1ea1230bb307001a01d501f4010200001305171133040626051602010c120008088f01d502000bbf29a109861d9bd2bd9fc111c3e4d7f9a70cc2da9a9fe507fbf3caf1a905ebf6f2d38d02d3fbeea5e301cbfdc296d56aecb4f9cb30c8c6cec51d91f795c309dba7dcc108d8aae3a90895f3ba9f02f2e3cbe302dcd193b501debbe0d560000501bb0145dd83f121dac18913828cd909fb80c704e8adef02c4c7fd7ba2e36c97ff22c8bf20a1dd14ded927000701bb01929d02000601bb01bb2097230bbf06001a01bb01d40102000012bb02000bc929ab09861db588c6f1b711d38590f7a10882eb87d98f05f181dafd8b02d6a3d7f38501cdaf81c5836bc9b1c8dd30f2e7fe931daba4e5a509e3e1ccb708dff2d78f089d81c6e902f5a69d8502df80c2a301dffdab8360000601de0199da8721f7ebaf1392d2df0a83d68104ecc69913000501de018e856c97ff22e6c920a1dd14f0df0e000701de0194fb02000601de01ed2097220bc906001a01de01ba010200002004160217151a010f041b0303160e0000003b010d1006170119130721000c01e001cb29ad09861dba93af9bb511d68bcfc3d308849cc787bd05f283efebf102d6deed82bf01cdd2c1b4d96bdbfdd8c730fba1ee891db0adf59f09e5b9fcb508e1b4a1bd089eb7c9ab02f5e6e0bf02dfbd98b901e0a486d956000601e001a5eba521fdda9d1395faad0a85b3f304edb1bb13000501e001a3bf6c97ff22eccb20a1dd14f4ad0e000701e00195c102000501e00139f72097220bcb07001a01e001b501010000070202010e35051104031806141501011000000028091316061e2b1701010a24000a04cf010bcf29b109861dc4a8ffefb111dc98ccdcb70886ffc5e49905f48899c9bd02d7d597a1b301ce99c194856c8195f89b318c95cdf51dbac0959309e8eadcb108e4b7b69908a1a3ceaf02f6e7e7b302e0b6c4e501e0f1be8557000601bb01be8de12289b7f9139cc9c90a88efd704ef87ff13000501bb01ceb36c97ff22f8cf20a1dd14fbc90e000701bb0196cd02000601bb018b2097220bcf06001a01bb01ab0101000012a702000bd129b309861dc9b3e899af11df9f8ba8e90888b18592c705f58aaeb8a302d890acb0ed01cebd8183db6c93e288853194cfbdeb1dbfc9a58d09eac38caf08e5f980c708a2d9d0f102f7a8aaed02e0f39afb01e19899db60000601d501ca9eff228fa6e7139ff1970a8acdc904eff3a102c4c7fd7ce3ed6c97ff22fed120a1dd14ff9726000701d501979302000601d501952097220bd106001a01d501a6010200001f03020e0a182701030409101602140201021218000701c001129d02000bd529b709861dd3c9b8edab11e5ac88c1cd088b9483efa305f78ed895ef02d986d6cfe101cf8480e3876cb8faa7d931a5c39dd71dc9dbc58109edf3ecab08e8fc95a308a5c5d5f502f8a9b1e102e1ecc7a701e1e5d187018bbaf6db46e2c1bb229b84c313a6c0b30a8e89ad04f1c9e502c4c7fd7d8ee16c97ff238ad520a1dd1586b30d809706b9f903989f01e1a175ff3aa92097220bd50add0a8b0983038101e701a5694d372321150f0b0705030113129c010201b900270101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1373,2,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 274 0xfd70200051f01d50213020319180f212c0102031402010e050fd31400052a01b30100050601ad0100050601ab020100000f9f0201810c1a19111d0221010707010c050f9d19000519018f0215082e08180c08020208043c01010e050f8d020300000f8d02070a0912183028050101010a0c01010110050f8b2f00054b01ff0100050601f70100051c01ef02010714161703181b0105070107010e050200000ee71700050601e10100053c01cd0202050105100e0e041413023708080101010212050ecb1800051901c70218042c04042501010118170104150e050ec5020300000ec11a00050601bf0100050601b3020100000ea90205011d3508072d030908030201020e050ea702031c00430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1373,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block4 (.nil))
      36 246 0x11a302080d0502480c1301250f010c0f000501db01119b02010000118f0800050601ff0100050601f70100050601e90100052101e102100d0601041c10181839030505010101100510df1600051f01c70100053b01c102040101010f4a02020201181415080e0510bf1400055701b702060203010101010e1a0606137602192508010201141700052001b30100053b01ad020a0705010118110729060107110b0d0c010c120502000010a30205110a16011916011912060908030401100510a102030000109f3600050601950201000010850700050601e7020100000fdd022808041030182203040502010c05021700470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1373,2,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block5 (.nil))
      36 250 0x13d50200050601cf0100050601c30100051e01b102021d02450306123f09184510030602011005020000139919000506018d020100001389020402110726681306011519020d010704100513851c00051f01f70100051f01d702051817121e1602011109100301030e0512d51400055701bd0100053401b9021615050c050e2204033d08040c0f00051a01af0224110717191106012d030d04010301010101120502000012a902010000129f0217190d0606191105010118160202100303011205129d0203000012913e00050601f50100050601d90100050601c90201000011af02110630150d080729160a0a0511ad02031800450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1373,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 278 0xfd90200051f01d5023f06021d3c010501191b0d070e00052b01d30100052b01b30100050601af0100050601ab020100000f9f020d021128181602180d0b0c0b01010e050f9d1a000518018f020a16040194371008010a0101010c050f8d1300051d018d0241030404141401030611011107301003020412050f8b020300000f811e00050601f70100051e01ef0214240a0e2c0201010f0504150305130110050200000ee91900050601e10100053801cd02031e3f012d05020f020301020c050ecb1200051b01c7020c0a022128160101230b01120303010110050ec5020300000ec11c00050601bf0100050601b3020100000ea902150406010f090d231301010317180104110412050ea702032000430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_06Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1373,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block7 (.nil))
      36 241 0x11a302011604180f02660c0a01023002070b05130005018a01119b02010000118f0800050601ff0100050601f70100050601e90100051d01e1021c180f051c07113002050f030c0510df1200052101c70100053701c102130607110304301303012b1105050202100510bf1600054d01b7021c080c28190301350701040703010e1100051e01b30100053701ad021104072f190c07020318111002030a110006490110a3020b0b1a20141719151602010101010e0510a102030000109f1b00050601950201000010850700050601e7020100000fdd02190e090206181811041b1809030b01011005021b00470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1373,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block8 (.nil))
      36 258 0x13d50200050601cf0100050601c30100052201b1020a070117050217010e0817010101151b09010c03140502000013991d000506018f020100001389020d0a080402172c0203181809080202010201120513851e00052101f70100052101d7020b03160227080e0a0130020b03010701100512d51600055301bd0100053401b902120403181503082701250a01090706010101121500051401af020b500c0102012910010605040c0502000012a902010000129f021501052e021916010e09110b16010e05129d0203000012913400050601f50100050601d90100050601c90201000011af0212060611140516010130020411020e0511ad02031c00450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1367,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2012 0xfa902000dad2b89098614a3b6de81ef099bded9a3e106e1929faba503899fc8b6cb01ebf9abbaad7bcbdff3f33896e5e39d21dabd88ab0b9e94adb90a86d485e109bf8fe5cd03acf1accb039585a1ef0281aab4ad018aecf5d15a00050b8a01e99aad03000801b50105a1a8ab04000501b5018ecbcb78bd872894ad208fd7188c9b0f000701b201b8cd02000901b201210dad03001a01b201a801000501b2019902000db92b95098614b5d3b786f309a48381e09d06e79be7d7d1038c8180cadf01edcdb3c6b97cbaea9ee738c9a4d3e921f8e2e5bf0ba8a0f7950a8fd8ba9d09c7d3f4d903aff2e8df0397f1a6f301f4ddcac575e590f740e683d922fb8ad360001201ac01cbdf5b81a128b8b918a1ef0b000701ac01bbd902000901ac01200db903001a01ac01980100050883019702000dbb2b97098609a5b3ddeaa706e89db3df83038cbbf4ce8d01edf0dfc8bb7ccdabfba538d1d9e6cb21fde98aad0ba9f8ae8f0a919998a709c989f79b03b0b3888d0398adfd8901f581fe9f75f6d3d552000501a90180a4a903001101a9018fe18d5b81a128bebb18a5bd0c000701a901bc9b02000b01a901bb01001a01a90196010006048201c52ba1098609aca7aa9cd906eda5b083fd038ee2b8def301efa1bbd2c57da9f4c9db38fbe3c4b5229788c2d30bb2adc0f10a98dceed909d09883e503b2f4a4f3039addabf701f6b880e176cea1ab4e000501a9019aa40200120a8b0190cbf35b81a128dcc518b7c30c000701a901bee502000b01a901c501001901a9010f890200050cd3010dcd2ba9098609b1ea9ac58106f1abe0a1c50390ce88ecab01f0aeebdacd7df3fbbbd3399db88fbd22aba1d68b0bb98b9cd90a9edfe78109d5f08ded03b4f5a2ab039cd084cf01f7c9cfc97794aca34f000501b001af8baf03001201b001a1ab5b81a128f4cd18c5fb0b000701b001c0ed02000b01b001cd01001a01b001ff010103000604ad010ef902000dd32baf098609b5fcaee39f06f4b0c4b7db0391fee4f6b501f198efe0d37eabc0d18d39b6d7c7e322bab4c4d50bbe91c1c70aa3a2819f09da9295b303b6b680b5039e86879101f8b6ead777c8f4bd53000501a901bed8b103001101a90191e1b55b81a12986d318d0e50c000701a901c2b302000b01a901d301001a01a901f801000508d9010dd92bb5098609ba8ec381bd06f7b5a8cdf10393afc180bf01f282f3e6d97ee385e6c739cff7808922c9c7b39f0bc397e6b50aa7e49bbd09deb49cf903b7f6debf039fbc89d301f9a485e577fdbcd74f000501ac01cea5b303001201ac01a1bf5b81a12998d918dbcf0b000701ac01c3f902000b01ac01d901001a01ac01f1010100000eeb02000ddf2bbb098609bea0d79fdb06faba8ce4870394e09d8ac901f2ecf7ecdf7f9acafc8139e996b8af22d8daa1e90bc89e8ba30aaca6b5db09e2d6a4bf03b9b7bcc903a0f28c9501fa91a0f378b284f140e683d923ddf2b560001101d20192e1c95b81a129aadf18e6b90c000701d201c5bf02000901d2011f0ddf03001a01d201ea010200000f1c302b160204040f0401020c0000000201131d051201304304012907040e0725000801d201010700810000000df12bcd09860783c8b9a6c90398f2b1a8e701f5ab83fef10180c19abcaf3ab4f4e1a1238692edc70bd7b0f9ed0ab9ed84b509efbcbb9103bdf9d6e703a59493db01fcd8f29d79cfddbf51000501ce018cd9bb03001201ce01a1e75b81a129e0f11986f70b000701ce01ca9102000b01ce01f101001a01ce01d5010100001302024b0a090301172d02040c000000060a060218060a1a1b0201180e0a18011026000a06cb010df72bd309860786cd9dbcdf039aa38db2f101f6958884f70180f8dfd1e93ace9499c72395a5dc910bdcb79edb0abeaf9ed309f3dec2d703bfbab4f103a6ca969d01fdc68dab7a84a5d94a00050482019ca6bd03001101bd0194e1f15b81a129f2f71991e10c000701bd01cbd702000b01bd01f701001a01bd01cf010100001b1b300c0602010101190e0a12070e140007058f010ecb02000dfb2bd709860788d0b5cbc3039b98f5b9cd01f6dbe088fb01819de38ae53adefebf8b239fb2a5ed0bdfe68ccf0ac1b0dae709f6cac7db03c0baf3cd03a7c3c2c945000601a701a7ab9503001a01a7018ccd5b81a129fefb1998fd0b000701a701ccdb02000b01a701fb01001a01a701ca010200000ec902000dfd2bd909860789d281d2f5039bd3e9bcfb01f6ff8c8afd0181b0a4e7a33ae7b3d1ed23a4b8cadb0be1bdc3c90ac2f1b8f109f880ca9d03c0fb92fb03a88098df01c2b28b8b7ab8edf340e683d91dba81d75b0011019e0195a1fb5b81a12a84fd199ccb0d809706b6ab03cd9d15000a01a1010dfd02001a01a101c801020000000e892be50986039eb5a1d18f01f8d394978901829faf92973b99f2c2b923c2dea7ef0bebca8da50acbf5edad0a80c4d9a903c3fccf8f03aaec9de302808dded57ba1fea740e683d924cb8dc311d6818156000d019b0196a28f6bdbbd2aa989090007019b01c5b102000f019b011e0e8903001a019b01bb010005019b010e932bef098601fa83f0a1930182fbf7e0cd3bc3fca0a323dbfde0950bf3ffa0870ad3b9c3df0a87d2e5f303c6bdebf503ad9bccd101c2e3d2e97bf9cbfd40f6c6a31dba81d711dac1db09a0ee9f049ac9b102c392b701978cf56bdbbd2ac793208fd713a3810bcdcb06b6ab02f5e501e0a375bd35b320851d0e930ad70a8b0983038101e701a5694d372321150f0b07050301130eb10101019800350101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1367,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block10 (.nil))
      31 2475 0x10cd02000cc12a9d09861fd4ace58cfd12ffb4bcd4cb08d197ed83c506aabc949c9902f0b2cf819701dd84e2cdc173e482f1df34d0afedf11fc9e9c1f70ac3a395fd09b5acadc508f2aadde10391e48f9702fbb8f4cb01f188efc16dc9ecef5f000501bc01c3a4a503000a11c901f2f302000501bc0185ca9770eec325cfc1208fd716c9a70f000812ff01e301000601bc01c52085220cc106001a01bc01cc010005098e01c302000cc72aa309861fe3c4d9fbeb1388c2e9978d08d5aa81a1e306adc0f8b2af02f1e3ab8ba101ddeee6d3c7749bc8879934e9cfa6971fd8fcb0c10ac8a9baeb09b9eec7e308f6cce5a70393a4eda102fceef78d01f1fcc1c75a000a01ce01d4e702000a0da4019eb3a503000601ce018aa171a4d525e1c7208fd716d4910e000801ce01b501000601ce01e32085220cc706001a01ce01c2010200002b24081a022b020206140a100008068401bf02000cc92aa509861fe8ccd6a0e5138bc7cdada308d6daddabed06aec2c4b9e102f29e9f8ecf01de9292d5c974ae89e3d734f284b8f91fde82d5af0aca80f1e509bbafa5ed08f882e7e90393e58ccf02fdabcda301f2a387c95a000a01b901dad2cd03000901b9019f9e8b03000601b9019fcf71b6db25e7c9208fd716d7df0e000701b901b7fb02000501b9013eed2085220cc907001a01b901be01000607ba01cd2aa909861ff2dcceead91391d195d9cf08d9bc95c08106b0c5dcc8c502f3948795ab01ded8ead9cd74d38d9cd33582eedebd1fe88f9f8b0acdafdfd909beb0e28108faeeeced0394e5cbab02fea4f9cf01f2f093cd56000a01b901e6a9e103000901b901a0f3d703000501b90186caab71dae725f3cd208fd716defb0f000701b901b98702000601b901812085220ccd06001a01b901b70100050bd3010cd32aaf09862081f4c3d9c7139adfc29c9108ddcea9de9f06b3cac0dedb02f4c4e39fb501dfc2eedfd3758ad2b28d359c8e96e31ff7a28dd50ad2b684c709c2f2fc9f08ff90f4b30396a6a9b502ffdafc9101f3e3e5d357000a01bc01f7ecbf03000901bc01a3b48903000601bc018ab57290f92685d3208fd716e9e50e000701bc01bad902000601bc019f2085220cd306001a01bc01ad0101000010ab02000cd52ab109862086fcbffec1139de4a6b2a708deff85e8a906b4cc8ce68d02f4ffd7a2e301dfe69ae1d5759d948ecb35a4c3a9c51ffca8b2c30ad48dbbc109c4b3daa90980c6f6f50396e6c8e3038097d2a701f48aabd560000a0a9101fdd88903000901d601a49eef03000601d6019fe372a2ff268bd5208fd716edb30e000701d601bb9f02000601d601a92085220cd506001a01d601aa010200001b0101010c0c35050b010119180c05020204121800070bd70110a102000cdb2ab70986209694b4edaf13a6f2d2f4e908e3919a86c706b7d0f0fca302f6b0b3aced01e0d09ee7db75d4d9a48535bde2e1eb208bbba18d0ad993e0af09c8f5f4c70984e8febb0398a7a6ed0381cdd4e901f4fdfddb5b000a01b6018f9ae703000901b601a6dfa103000501b60187dfed72d991269ddb208fd716f89d0f000701b601bcf102000601b601c72085220cdb06001a01b601a001020000109102000ce52ac1098613b68ac7e3d708ea84e6b8f906bcd8eda19d02f8d6f7bdd301e280faf1e576b1a1f2bb35e7ecbfd520a4dad9b30ae1c8f39109d0b9caf9098bf78b85039ae8c3d30383fd83d701f6bedbe55a000907850125acb4d904000901b201aaf59f03000501b20188cad373b3af26bbe5208fd7178aa30f000701b201bfcf02000501b2013ff92085210ce507001901b201109001020000000cf92ad5098613d4bab1c1b308f7ebff9ddd06c6e8e5eb9102fda3ffdf9f01e4e2b385f977eab38fa736bbfffba920d799c9ff0af2b398d509dfc0f7dd099a93a499039feafd9f0388dbe1b301f9c097f971b4b9b75c000501b501d9e5f903000901b501b3a19b03000601b501a09f74e7eb26f7f9208fd717aeaf0e000701b501c58b02000601b501dd2085210cf906001a01b501f101000505d301e902000cff2adb098613ddc8de83f508fbfe93bbfb06c9edca81a702fed4dbe9a901e5ccb78bff78a1f8a4e136d59fb3cf20e6acb8c90af7b9bdc309e48391fb099eb5abdf03a1abdba9038a91e3f501fab3e9ff71e981d158000501b501eaabff03000901b501b5e1cd03000501b5018ae0a9759dfd2789ff208fd717b9990f000701b501c6dd02000501b50140fb2085210cff07001a01b501e8010200000fe302000d832adf098613e3d2a6b0a108fedfcbd08f06cbf0e2908b02ffcac3f08501e6938f908378c6fbdddd36e689d99320f0b982a50afae8abb709e784ce8f09a1a1b0e303a2ac9a85038b8b90a101fb80f683728c878d5e000501b601f5b08303000901b601b7b79903000601b6018b8575c289279683208fd717c0b50e000701b601c7e902000601b6018f2085210d8306001a01b601e20102000001070081000d852ae1098613e6d78ac6b7098090a7da9906ccf2ae97bd038085b7f3b301e6b6bb928578d9bdba9b36eebeebf520f5bfa7930afcbfe2b109e8c5ac9909a2d7b3a503a2ecb9b3038bc7e6b701fba7bc85729dc9eb40e683d923faf28567000901b301b8a1ff03000501b3018ba0b375d48f279c85208fd717c4830f000701b301c8af02000501b30141992085210d8507001a01b301df01000504c8010d9d2af90986148b90bcd0bf0990d8f8d39106d985bef0950385c8a89bdb01e9decbaa9d7ab7d2908337d3bccd8d21b28ae1bb0b90d8f5e909face959109b3dfd1bd03a8efb1db03919ff0bf01fef6849d51000a01b601bd8a9d03000901b6019b81bb03000601b601a0db77acd727e49d208fd717efab0e000701b601b4bd02000b01b6019d01001a01b601bd010100000fb902000da12afd098614919a84fceb0993bab0e7a506db88d6fef90386be90a2b701eaa5a3aea17adcd5c8ff37e4a6f2d121bc97ab970b9487e3dd09fdcfd1a509b6cbd6c103a9eff0b70392999ceb01ffc390a15a000a01df01c88ea103000901df019ccb9703000601df01cbb777d0e327f0a1208fd717f6c70e000701df01b5c102000b01df01a101001a01df01b80102000031170910130101021814071201040e000000650e0101011f01121008180b070630011028000a01ba010da32aff098614949ee993810994eb8cf1af06dc8aa386ab0386f984a5e501eac8cfb0a37aef97a5bd37ecdc85b321c19dd0850b95df9ad709ff90afaf09b881d98303aab08fe50392d5f38101ffe9d6a3018aecf5d140e683d924cdd0a311d6818109a0ee9f059db08502c392b7018de0e577e2e927f6a3208fd717fa950d809706b6ab03b68301e0a375bd35b32085210da30ad70a8b0983038101e701a5694d372321150f0b07050301130fb5010101b000350101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1367,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block11 (.nil))
      31 2262 0xbdb29b709861dd296a2b0af11e4c0c7e9e9088ae39581c705f6eaeda3a302d8f6b1d5ed01cefa9de6db6cb3eb858531a399b0eb1dc8a8ea8d09edb8a3af08e8c6efc708a9e7ddbb02f897cfed02e3a2c9e901e1dafcdb018aecf5d14786f5952299b5e713b0b79d69000501ba01f1aca102c392b77d88ed6bdbbd239cdb208fd715919d16000701ba0199f102000501ba013ac72085220bdb07001a01ba019f01010000128302000be729c309861df0c68c8e8b11f6dda0eeed089387bdbe8305fcf4b5cfcf02dbd7e9ea8101d0cea5f2e76da2f5aff931d5d8a1b71de6cec7a109f7c4ed8b08f1cba48308b2abecc702fb998c8102e68eceed01e3c2a0e767b5b1e964000501bb01bcbba303000901bb01f6ad8502c392b77e89816bdbbd23c0e7208fd715a6f116000701bb019d9502000601bb01832085220be706001901bb011282010204000702f2010bf329cf09861e8ef5f5ebe71288f9f9f3f1089babe5fabf0682fdfdfbfb02deb9a1fe9501d2a2adfef36e91ffdaed32889792831e84f4a4b50a81d1b6e708facfd8bf08baeffbd302fe9ac89502e8fad3f101e5a9c4f3689ec29d5b000501b701dfc0df03000901b701fbade903000501b70189956bdbbd23e4f3208fd715bcc50e000701b701a0b902000601b701bf2085220bf306001a01b701e701000502f3010bfb29d709861ea395e6ffcf12958d8accc908a0eed6a2e7068784ae99c302e0a4f28bcd01d3afde86fb6edc86cce532a9ebdd8b1e998db7ed0a88af92cf0980d2d0e708c0c885db03809bc5cd02eaedacc901e6c3dcfb68e4cd9540e683d922f6ef8763000801bb0104fed98102c392b77fdecd6bf6f123fcfb208fd715cafd17000701bc01a2d102000501bc013be72085220bfb07001a01bc01d50101000001070081000c8729e309861ec1c5d0ddab12a7a9e3d1cd08a992fedfa3068d8df6c5ef02e386aa9fe101d583e693876fcb90f7d932dcaacdd71eb7b395810a92bbdcab0989d785a308c98c94e703839d81e102edd9b1cd01e8ab818769cdddc965000501b80199f4c303000901b80183d9e503000501b80180dee16ce39524a187208fd715e0d10f000701b801a5f502000601b801a32085220c8706001a01b801bb01000601b8018d29e909861ed0ddc5cc9912b0b890948f08ada592fdc1069092dadc8502e4b786a9eb01d5edea998d7082d68d9332f5ca85fd1ec6c683cb0a97c28199098e999fc108cdae9cad0384dddfeb02ef8fb48f01e99ed38d6a82a5e35a000501b801abb7a103000901b801869a9703000601b8019eeb6d99a724b38d208fd715ebbb0e000701b801a7c702000601b801c12085220c8d06001a01b801af0100060398019129ed09861edaedbe968d12b6c1d8c0bb08b086cb91d5069295f2eae902e5aceeb0c701d6b4c29d9170a7d9c68f3386b4abc11ed0d2cda70a9af0ef8d09919adbd508d09aa1b10385de9ec702f088e0bb01e9ebdf916aa5ab9f5a000501e001b78eb503000901e00187efe303000501e00181c9c76dbdb324bf91208fd715f2d70f000701e001a8d302000601e001d52085220c9106001a01e001a7010100000a0d31010f0202020315031a161200050398010e1f1d060d050a0e180610030c0d000b039a019729f309861eea85b384fb12bfd08582fd08b498dfaff306959ad780ff02e6ddcabad101d79ec6a39770df9edbc9339fd3e3e71edfe5bbf10a9ff793fb0995dcf5f308d4bca8f703879efcd102f1bee2fd01eadfb1976ad9f3b95a000501b801c8d19303000901b8018ab09503000601b80189d16df3c524d197208fd715fdc10e000701b801aaa502000501b8013cf32085220c9707001a01b8019b01000507f2010c9f29fb09861efea5a498e312cbe395dbd508b9dbcfd89b0699a1879ec702e8c99ac88901d8abf6ab9f71a9a5cdc133c1a8aeef1ef3fecfa90aa6d4efe3099bdfee9b08da94b2ff03899ffa8902f3b1bbd501ebf9c99f6b9ffeb15b000501e201dfffbb03000901e2018ddbad03000501e20182df896ebbdd24e99f208fd7168bf90f000701e201acbd02000601e2019b2085220c9f06001a01e2018b010100001918160204140f1f130707030e12000512011003133c120118151206010101010e000c04d801a329ff09861f88b59ce2d712d1ecde888108bcbd87ecaf069ba49fadab02e9bf82cee501d8f2ceafa371cea986bd33d292d4b31efe8b99850aaa83ddd7099ee1aaaf08dd80b883038aa0b8e502f4aae88101ecc6d5a36bc383ed40e683d923ebd6cf62000901bb018fb0f903000601bb0189e56edfe924f5a3208fd71693950e000701bb01adc902000601bb01af2085220ca306001901bb0111830101000010f502000cab2a8709861f9cd58df6bf12ddffeee0d908c1fff894d7069faacfcaf302ebaad2dc9d01d9fffeb7ab7298aff8b533f3e79fbb1f92a4acbd0ab0e1b9bf09a4e4a2d708e2d8c28b038ca1b69d02f69dc0d901ede0edab6c898ee565000501b7018384f703000901b70192dc9103000501b70183df9d6fa881258dab208fd716a1cd0f000701b701afe102000601b701d72085220cab06001a01b701f401020000000b2a8b09861fa6e586c0b312e489b78d8508c4e1b0a8eb06a1ade7d9d702eca0bae2f901dac6d6bbaf72bdb3b1b13484d1c4ff1f9cb0f6990ab490a7b309a7e5deeb08e5c4c78f038da1f4f902f796ed8501eeadf9af6cac94a160000501e6018edc8b03000901e60194b1dd03000501e6018489f96fcc8d2599af208fd716a8e90f000701e601b0ed02000501e6013deb2085220caf07001a01e601ed0101000006010301011e11130276020413061b090c0112000000191d0a1412130102310f040104020e2a000a01bf010cbd2a9909861fca9cecc38912f9aaf4a89f08ceb6b4efb106a8b8fc8db502efbce6fabb01dcbe8ac9bd73beffb8e334bfc5c8ad1fbfdcf89b0abff4a88909b2aaf1b108efbed8dd0390e3d0bb02fabfc89f01f0bbe3bd6da6e7b340e683d924b7cd9111d6818109a0ee9f059a9da702c392b701859fbb70cab725c3bd208fd716c28b0d809706b6ab03b4d701e0a375bd3eb12085220cbd0ad70a8b0983038101e701a5694d372321150f0b070503011310d3010101b500350101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1367,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block12 (.nil))
      31 2666 0x107008113f302000b8f28eb09861c91e7afb49310f18ae99fa50c87d0efdfbf07d6a7ea82cb05d0aea38ab702c7b7f8d69901c4bb959a8f66f4a9cad12ee3b5e7df1c88b9f1b909adbdfb9308afaaf8cb07f3e2fdef02e58ea89902d1a0ffa501d6a2988f65000601c101b6888520bbbdeb13bda58d09d1b39704d1d1fd02d0b0ef76dd996bdbbd21b88f208fd71488890d809706d88303858d01e9bb75bd37cb1ea1230b8f3b001a01c101f20102000013e702000b9328ef09861c9bf7a7fe8710f794b1cbd10c8bfca3b68307d989a296df05d2b1bb999b02c8ade0dcf501c581ed9e936799ad83cd2ef4a08da31c92c6bb9509b0ece98708b2acb4df07f6cf82f302e68ee6f502d29aabd101d6efa49366000601be01cfe1b120c794ff13c4a69909d4eefb04d3a7c902d1a9f37787f56bdbbd21c493208fd7148fa50d809706dab703869901ea8f75bd37df1ea1230b933b001a01be01e601000610f5019528f109861ca0ffa4a38110fa9995e1e70c8e91fda1a507dab9fea0e905d3b387a0cd02c8e8d4e0a301c5a599a09567abeee08b2efcd5a0851c97cce08309b2c4a08108b3ed92e907f88585b502e6cf86a302d2d781e701d795ea955c000601be01dcce8720cd80c913c7e6df09d6cced04d492af02d1e6b5779da36bdbbd21ca95208fd71492f30d809706dbd10386df01eab975bd37e91ea1230b953b001a01be01df01000601be019928f509861cab8f9cecf51180a2de8e930c92bdb0f7e907dd9bb6b4fd05d5b69fafb102c9debce6ff01c5ebf1a49967d0f299872f8dbfc5c91ca1d9a9df09b5f38df508b6eecefd07faf18ab902e7cfc4ff02d3d0ae9301d7e2f6995c000501be0147f6a7b320d8d7dd13cee7eb09da88d104d5e7fb02d2dfb977c7ff6bdbbd21d699208fd7149a8f0d809706de850387eb01eb8d75bd37fd1ea1230b993c001a01be01d301000603aa019f28fb09861cbaa791dbe31189b18ad0d50c98febeb9cf07e1adcad39b05d8bb83c5c702cb8f98f18901c6d5f5aa9f6888b7aec12fa6defdef1cb0ec98a909baf9b2e308bbb0e99b07ff9391ff02e990a38902d586b0d501d8d6c89f5c000601ec019af09120ea9abb12cd92f909dfa2a704d8a8ad13000501ec0188896bdbbd21e89f208fd714a4f90e000701ec0189bd02000601ec019b1ea1230b9f06001a01ec01c101010000042c0611011619300104090602010214000507ee0106031006031304011816012b010514051011000b0ddd01a7298309861ccec782efcb1195c49ba9ad0ca1d5a5e6d707e6f0bafbc305dcc1b3e38f02ccfae8fec101c7e3a5b2a768d2bea0b92fc8b3c8f71cc585abe109c1d78ecb08c1b3e1c30884eb9c8702eb91a0c102d6f989ad01d9f0e0a75c000601be01cbb5892181c8e312dab1b109e699ef04dbd3c502c392b778ddc16bdbbd2280a7208fd714b3b126000701be018bd502000601be01c31ea1230ba706001a01be01a90100050dd7010bab298709861cd8d6fbb9bf119bcde3d5d90ca680d9bd9b07e9d1f38fd705dec4cbf1f302cdf0d1859d01c8a9fdb6ab68f7c1d9b52fd99deebb1ccf91f5bd09c585fcbf08c4b59dd70887d7a18b02ec91df9d02d7f2b5d901dabdecab5d000601c101e3d7c5218d9ff712e180cd09e9d5d304dda99113000501c101889d6bdbbd228cab208fd714bacd0e000701c1018ce102000601c101d71ea1230bab06001a01c1019d01010000139902000bad298909861cdddef7deb9119ed2c7ebef0ca896b3a8bd07eb82cf99e105dfc697f9a502ceabc588cb01c8cda9b8ad698a83b5f32fe1d3819d1cd4989aab09c6ddb3b908c5f5fbe108898da3cd02ecd1fecb02d8af8bef01dae4b2ad66000501c20144efe8e321938bc112e4a89b09ebb3c504de93f714000501c2019dcb6bdbbd2292ad208fd714be9b0e000701c2018da702000601c201e11ea1230bad06001a01c2019801000804d601000bb3298f09861cecf6eccda711a7e0f4aeb10caed7c0eaa307ef94e3b7ff05e2cafc8fbb02cfdca192d501c9b7adbeb369c1c8cbad2ffaf2b9c31ce3ab88f509cbe3d8a708cab895ff088dafab9302ee92dcd502d9e58eb101dbd884b35e000601c101949cbd21a4ce9f12ee9f8509f0cd9b04e0d4a902c392b779ddd56bdbbd22a4b3208fd714c98526000701c1018ef902000501c10138ff2085230bb307001901c10113870101000012e702000bbf299b09861d8ba6d6ab8311b9fdcdb3b50cbbd9dbedef07f7b98bf4bb05e8d4c4bbe702d2bdd9a6e901cb8bb5cabf6ab0d2f6a130adb1aa8f1d81d0e68909d5f0a28308d3bccabb0895f3ba9f02f19498e902dcd193b501ddbfa8bf67000501d30145dd83f121c7d3db13828cd909fb80c704e5d58d02c392b77adde96bdbbd22c8bf208fd714ded927000701d301929d02000601d301bb2085230bbf06001a01d301e60102000015020102171f18020b051824070401011016000706830112cd02000bc929a509861da4cec3e3e511c995c2a2a307feacd8a6ed05eddcc0e0e102d4e49db7cf01ccbc91d4c96b8d9bc4d730d7bb87f91d9af09eaf09dea5b4e508db80a0ed089d81c6e902f3d5b5cf02df80c2a301df8086c95b000601bf0199da8721e4edcd1392d2df0a83d68104e9eb8b13000501bf01c8cf6bdbbd22e6c9208fd714f0df0e000701bf0194fb02000601bf01ed2085220bc906001a01bf01cc010200000107008112c702000bcb29a709861da9d6c088df11cc9aa6b8b907ffddb4b0f705eede8ce89302d59f91bafd01ccdfbdd6cb6b9fdda19530dff09adb1d9ff6c39d09dffcebdf08dcc0fef7089eb7c9ab02f495d4fd02dfbd98b901dfa6cccb64000601bb01a5eba521ead9971395faad0a85b3f304ead5f102c392b77bddfd6bdbbd22eccb208fd714f4ad26000701bb0195c102000501bb0139f72085220bcb07001a01bb01c60102000012bd02000bcf29ab09861db3e6b8d2d311d2a3eee4e50882beecc58b05f0e1a4f6f702d694f9c1d901cda695dacf6bc4e0da9130f0dac09f1daa838cf909e3abd9d308dfc2bb8b08a1a3ceaf02f59693d902e0b6c4e501dff3d8cf60000601b801be8de121f6b0ab139cc9c90a88efd704ecabbd13000501b80188d96bdbbd22f8cf208fd714fbc90e000701b80196cd02000601b8018b2085220bcf06001a01b801bc01020000000bd129ad09861db8eeb4f7cd11d5a8d2fafb0883efc8cf9505f1e2f0fea902d6cfedc58701cdc9c1dcd16bd7a2b6cf30f98fd3811daf89b1e709e58390cd08e183999508a2d9d0f102f5d6b38702e0f39afb01e09a9ed15d000601d001ca9eff21fc9bf5139ff1970a8acdc904ed96a313000501d0019e876bdbbd22fed1208fd714ff970e000701d001979302000601d001952085220bd106001a01d001b70101000010141718010b0c120402012b021c0e14000a01bf010bd529b109861dc2feadc1c111dbb29ba7a70886d180e3a905f3e6898d8d02d7c5d5cbe301ce9099e0d56bfca5efcb3189f9f8c51db995fbc309e8b1fec108e484d5a908a5c5d5f502f6d6f1e302e1ecc7a701e0e7aad5018aecf5d146e2c1bb2287f38913a6c0b309a0ee9f04eeebef02c392b77cc8e36bdbbd238ad5208fd71586b30d809706b6ab03989f01e0a375bd3aa92085220bd50ad70a8b0983038101e701a5694d372321150f0b070503011312ad010101b500350101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1367,2,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 218 0xfe50200050601e10100050601bf0100050601bb0100052001b70215042e0f0d0113020219170109030104070112050200000fab1b000506019b01000506019901000506018b020100000f810700052101fb02040d021d0f360101011107140316020210050ef91600055901f30100050601ed0100055301d7020b08191e18150316021804090b0f00071601d10217013f07012a0c070205030101010e050200000ecd026901070403181804140908050101181117030202010116050ecb020300000ecb3800050601bd020100000eb302010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1367,2,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block14 (.nil))
      36 208 0x11b30200050601a90100051e019d02160101111609150411060118160f0b011005020000118d0201000011870211190413131d04020107360503040e2f00052601f70100050601ef0100052001d50213040201180e07020f041b020118180c010c120502000010cf1b00050601c50100051f01c10243030119071118120501181802170e0510bf1400052d01bb0100050601af0100050601ad0201000010a302060206012e110602015e081101470101100510a10203000010932200050601f3020100000feb02010900470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_06Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1367,2,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block15 (.nil))
      36 222 0x13e90200050601e30100050601d70100050601c50100051a01ad02131d023612181408070208040c0502000013a115000506019b02010000138b020e07020108060a180e0a1404420202010101120513891e00052701e90100052701cf022a03011a0b0d18110304110718020708020101010102160512cd1c00052f01c90100050601bf0100050601bb0100052301b1021d05010f210d0c09081f1502100202020301120512af0203000012a30201000012852400050601e90100050601d90201000011bf024f110202032d0b0907010a0511bd02031800450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1367,1,true⟩],1667,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 262 0xfe50200051b01e3021e1022180b0d220a0b120a050fe1020300000fc11600050601bb0100052201b7020d0501191818040f05181501010104050a02030114050200000fab1d000506019b01000506019901000506018b020100000f830700052501fb020401010402010101010b0e1817016b0d1813190514050ef91a00056e01f30100050601ed0100056801d902240c3b0904180b0c010d04010401010110050ed702170105080c240c140103170118030105080812050400000ed102080a0a170e370201012415030407010110050200000ecd02190828040d0404010101180e0a030e0810050ecb020300000ecb6300050601bd020100000eb302010900430101000100
      (by decide) ⟨833, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1367,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block17 (.nil))
      36 202 0x11b30200050601ab01000520019f0203010302010110084106194402015c0e020e1205020000118f020100001187020c030307183412010b06052409030301103300052201f70100050601ef0100051c01d7020a07071806320c031525090303010e0502000010cf1700050601c50100051b01c10205180c120f03161d01150a0510bf1000052b01bb0100050601b10100050601ad0201000010a3021b030108262c07160217030e08010e0510a10203000010932000050601f3020100000feb02010900470101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1367,1,true⟩],1425,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block18 (.nil))
      36 268 0x13e90200050601e30100050601d70100050601c50100052201ad020e0707120617011f0e032f010901050502010101140502000013a11d000506019b02010000138b021307120402271a0617021107040d0701100513891c00052501e90100053e01cf02090d010201300a210203181106030e0302020101140512cd1a00051901cb020a0c1619150a14300b06050101010e0512c91400052901c10100050601bb0100052301b10276021503181807110611011a100202010101120512af0203000012a30201000012852400051f01eb020e020a02080e02062a18100818190e0511e90203000011d90201000011bf021207012e0206042507300e0603020e0511bd02033500450101000100
      (by decide) ⟨712, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1367,1,false⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block13 (.cons rankEight1155Head1291component_06Block16 (.cons rankEight1155Head1291component_06Block19 (.nil))))
      14 987 0x96c0104010111061b165c16062d01020a0b0102011213000d6a010f2f190215100824070503010c000b6a01010501181827070218220601010501011011001c6801a9020100001589021a370201270204140712040f02020701100502000014c70201000014a5021911041c012a061304270a020c0514a10203000013f702210329300202180f05070f0101080e0513f50203510016078a0115a502000add28b909861b93a08c98a910a593a0f4ff0bd1b2a9e5ed07b3e5ec86d105b786b5d1d503f0bbb8cccf02bbf7a4829b02a9f0bbc7c901bdc7c8e7dd0187b38fb7e763a5bec2c32d918592cd1b8a9cd7fb0983b49da90889d8c8d107d09cbefd02d8c8989b02c5b494ff01cedec1dd018bbaf6db44f4eb9f1fa9bcb112e5d7b709ec8fa905f5a7f902d7d5d172c79b6c97ff60e59720a1dd208fd713adeb08e6a506b9f902f7b701e1a16ef935d11ea1270add01b7001a01fb01a401020000031e420503010118180c010204020314000503c2010103130814010b6719030218180e07041011000a04f9010ae528c109861ba7bffdac9110b1a6b1cdd70bda899192f507b9a8dcaef905bb8ce5ef9d03f3addb86a702bde2f48fd302abced09db101bed4f8efe563efc5b4bb2db2d9ddd51b9eb5ebb3098a91f991088fdbc0f907d5f4c98502dac995d302c7a6edd701cff8d9e5018ca2f89345a89df71fc0ead912f3d9cf09f3bb9105f9dce102d9d5f9739cd36ce8d761adaf20b9e5208fd713bca308eced06bee102f9cf01e2c96ef935f91ea1260ae501ad001901c701158501010000000af728d309861bd587dbf8db10ccd1b7959d0bedccb9d8a707c5df9989d305c49b92b1df03f9eee8c88d02c1f588adf101c1938581f7659694f4e92dfeb886c71bcbeeb7910999a4e7db089da28fd307e2dadfd702df8baff102cbc8f59d01d2d3cff7018e8cfbb1469beffd1ff5b2f313939ec50a83fddb0683d3cb02de96d374dcf16e9e9d62cfe520eff7208fd713dce108fbcf06b6ab02fec501a2000501de0136d31ea1250af707001a01de01c3010100003c180e07030e091915030707080101011016000701cb0114a102000b8128dd09861beeafc9b1bd10dbe9ac848b0bf8b8faf0d107ccd2e5bc8505c9a38ed6d903fdbdd3d09b02c49bccbed701c2c3e18c8165f2ddc39f2ea8c1e4b11be58defb709a1d9fabd08a4e5e68507e9e8eca102e1ccccd702cdf8a48b01d494ae8160b7e6af42e4edcf2092cce5129bc0e709c5a1f904cbe6b302c392b775c7d763aa83218e81208fd713eee70983e906b6ab0381a301e0a36ef937851ea1240b810ad70a8b0983038101e701a5694d372321150f0b070503011314a0010201c400150101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1361,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 1962 0xdb92b8f098614aa9785c7d5099ee7c8ac9b06e3b2acc2c7038aa2c2e48901ecc7f4ef9f7bf4f489c138a9c0b2ef21e5d9eba90ba1f3a3e30a8a80c29b09c7d3f4d903ae8096890397f1a6f301f4ddcac575a2fab140c1cfff22fb8ad35e001101b2018efb895b81a128b8b918a1ef0c000701b201bbd902000b01b201b901001a01b201a501000504b201a302000dbb2b91098614ad9a8fa7cf09a097c1928106e4b3afe2c5038add95dbab01eceb8d83cd7c87abb2d338b1f0e8bd21eadda58b0ba3c9e1d90a8bc0b48109c989f79b03aec091ab0398adfd8901f581fe9f75b4b3a358000501a90180a4a903001201a90190ab5b81a128bebb18a5bd0b000701a901bc9b02000901a901200dbb03001a01a901a201000604ac01c52b9b098609a7879d8eff06e9b8c082bb038d82b4afd501ee9b85e9b37ce3c080ad38dbe2f4c32283eec5f50babfa97a70a92ffecff09d09883e503b0fff9d5039addabf701f6b880e1768bcfdd4e000501d7019aa4d703001101d7018ffad55b81a128dcc518b7c30c000701d701bee502000b01d701c501001a01d70195010100000b201312061304013309080103010e0000000d031d18361217010a02060302020e26000501010608a2010000000dcd2ba3098609acc780a69706edbccd82b3038eed808cdd01efa7e6baeb7dad9da4f538fda4cafb2297fcacfd0bb2d48eff0a98ffb49709d5f08ded03b2ffe6dd039cd084cf01f7c9cfc976d1b3a552000501ac01af8baf03001101ac0190cfdd5b81a128f4cd18c5fb0c000701ac01c0ed02000b01ac01cd01001a01ac018b010100000f8502000dd32ba9098609b0d6ead7c906f0bfd6e2ad03909cf8f2c301f091aef7f57de4c3a0ab3996b5ebe522a786daa30bb7d7c8e10a9dbf89c909da9295b303b4bfd8c3039e86879101f8b6ead77785ddfb58000501a901bed8b103001201a9018fc35b81a12986d318d0e50b000701a901c2b302000b01a901d301001901a9010f8402000508a3010dd92baf098609b4e6d588fb06f3c2e0c2a70391ccf1d8a901f0faf7b4ff7e9be99be139afc78ccf22b69187c90bbcdb82c30aa1fedefb09deb49cf903b5ffcaa9039fbc89d301f9a485e577ba88d14f000501ac01cea5b303001101ac0191cfa95b81a12998d918dbcf0c000701ac01c3f902000b01ac01d901001a01ac01fd01000502f701f702000ddf2bb5098609b8f6bfbaad06f6c5eaa2a10392fceabe8f01f1e4bff2897ed38f979739c8d8adb922c59bb4ef0bc1debca50aa6beb4ad09e2d6a4bf03b7bfbc8f03a0f28c9501fa91a0f377eeb3a740c1cfff23ddf2b55a001101cb01928f8f5b81a129aadf18e6b90c000701cb01c5bf02000b04a001df01001a01cb01f60102000002331805070304022102100b070501011000000009013506152d171105040a24000a098a010df12bc7098606ffcf87c28f03978cd4efc101f4a199a9a77ff98189b93a948c8ff722f2babce10bd0e8e9cb0ab3fdb4c309efbcbb9103bbff91c103a59493db01fcd8f29d798bb3a949000502d2018cd9bb03001101a70193cec15b81a129e0f11986f70c000701a701ca9102000b01a701f101001a01a701e101000505a401db02000df72bcd09860782d291a2890398bccdd5a701f58ae1e6b10180b0a784ef3aad9db0e12381c4ea870bd5eca3ad0ab8bd89f509f3dec2d703bdbf83a703a6ca969d44000503fa0179bfddff04000803fa011201ab018ea75b81a129f2f71991e10d809706b2dd03cbd714000a03fd010df702001a01ae01da01000901ae01d702000dfb2bd109860784d497e2850399b1f3c3eb01f5d1928f8d0180d595d7933abdfe9bfd238bcbddcb0bd9999f990abbbcedc109f6cac7db03bebef9eb03a7c3c2c901fe8ef4df79e2cfe34d000501ae01a6d9e903001201ae01b8eb6b9efb29fefb08000701ae01b9f302001101ae01fb01001a01ae01d601020000010700810ed502000dfd2bd309860785d59b82830399ecc6bb8d01f5f4aaa3bb0180e7cd80a53ac6aed1cb2390cf97ad0bdaefdd8f0abcfcdfa709f880ca9d03befef58d03a88098df01feb3a8b979f488d540c1cfff24abf3bf5f001101a10194ce8d6b9efb2a84fd09000701a101bbc502000f01a1011f0dfd03001a01a101d401000503dd010e892bdf0986039cccb886d901f7c7bb9dcf0181d698f7913af8d1939f23aee3f1f90be4f6d0d30ac5fc8a8b0a80c4d9a903c1fed8d903aaec9de301c1c4effd7adcde8140c1cfff48000501a401cc8a9703000d01a40195cdd96b9efb2aa98909000701a401c5b102001101a4018901001a01a401c7010100000ebd02000e932be90986039ef1d6db8301f8f7b483b50182b2adc4eb3ba2c39fa523c7f592e30beda786a10acdbbc3890a87d2e5f303c4bec18303ad9bccd101c1f69bef7bb3fabb40d289a5510005019801d0c8ad03000d01980196b8836b9efb2ac793090007019801cdcb02000f0198011e0e9303001a019801bc010200000eb102000e9f2bf509860183a0f9bbd73bd4e5e0f923e689edaf0bf7adf9e50ad6baeded0a9096f4ff03c7bea4cf03b087d1d501c39ad8eb7c9ccfe74188f2f91da9bbd111dfc2a1099bd4c904989ae702c1dcf10197b7cf6b9efb2aeb9f1ffdd11398970bd7b706b2dd02f49301dfa574fb35951ff31c0e9f0ad10a8b0983038101e701a5694d372321150f0b07050301130eb00102019b00350101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1361,1,true⟩],1599,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block21 (.nil))
      32 2606 0xcc12a9709861fc2c88fd1bb12f4debccabd08ccaaf8d0b306a6f4e9c3bf02eee3d2f09101dc88cba9d773a2fce58934b2e7a2a71fb88ae1b10abdaea0bb09b08796b308f2aadde1039082b29102fbb8f4cb01f081b7d758000a01d001aee1d303000901d00198fbd503000501d00184ff9170eec325cfc11ffdd116c9a70f0008138201e301000601d001c51ff3220cc106001a01d001db010100000a1008182d02012f010c09040c1200070ecd0110d102000cc72a9d09861fd1d7c0b19d12fde7d9eaab08d0bae381e506a9f7f3a3b902f093cbd5f701dcf293e6e173daa2e0bf34cbf8c3911fc7958ed70ac2b1da9d09b4c6ebe508f6cce5a70391c2a3f702fceef78d01f0f4c8e15b000a01b901c09ac503000901b9019bbad303000601b901bef771a4d525e1c71ffdd116d4910e000801b901b501000601b901e31ff3220cc706001a01b901d001000602f501c92a9f09861fd6dcd0d1931380eae3caa508d1eadbe7cb06aaf8f6c3b702f0ce9ecd9901dd95abfb8f73ecda89d134d4a8f8df1fcc98c8b90ac488989309b686ddcb08f882e7e90392829f9902fdabcda301f19af98f56000a01bc01c682eb03000a0ff901a4fd02000601bc01d49971b6db25e7c91ffdd116d7df0e000701bc01b7fb02000501bc013eed1ff3220cc907001a01bc01cd01000502f501c702000ccd2aa309861fe0e6f190ff1386f0f78a9908d4cacdb39706acfafd83b302f1c3c4bbdd01dddbdca3eb7491c8dbf534e589e3fb1fd69fbbfd0ac7b593ff09b986c19708faeeeced03938295dd02fea4f9cf01f1e7d9eb5a000a01b901d1d3b703000a0ff701f9d102000501b90185fedd71dae725f3cd1ffdd116defb0f000701b901b98702000601b901811ff3220ccd06001a01b901c601000511c3010cd32aa909861feff6a1f0e1138ffa94aa8708d8dab7e4c906affe86e3ad02f2f3bda1c301dec5a4e0f574c8eed7ab34fe9b84e51fe5a9e9a30accb8cde109bdc696c908ff90f4b30394c287c302ffdafc9101f2daeaf557000a01bc01e38ca903000901bc01a0b8cf03000601bc01bec37290f92685d31ffdd116e9e50e000701bc01bad902000601bc019f1ff3220cd306001a01bc01bb0101000010b902000cd52aab09861ff4fbb290d71392fd9e8a8108da8ab0caaf06b0ff8a83ab02f3ae9098e501dee8bcf5a374dba680bd3586cbbab31feaada3850ace8f8bd709bf8688af0980c6f6f503958282e5038097d2a701f3819ba360000a01bc01e8f4cf03000a0ece01a2f902000501bc0186d3e572a2ff268bd51ffdd116edb30f000701bc01bb9f02000601bc01a91ff3220cd506001a01bc01b801000501bc01af02000cdb2ab1098620848ae2f0b9139c86bba9ef08de9a9afbe106b48293e3a502f4de88fecb01dfd285b2ad7592cbfbf3359fdcdb9d1ff9b7d0ab0ad392c5b909c3c5dde10984e8febb0396c1f4cb0381cdd4e901f3f4acad5a000a08d601faadc103000901b601a3e1f703000601b60193cb72d991269ddb1ffdd116f89d0e000701b601bcf102000601b601c71ff3220cdb06001a01b601ae01020000109f02000ce52abb098613ab95ec89d108e589f6f8df06b987a4839b02f783a7d2f501e181fe989375eee0c9cd35c9cee7a32092c8f1950adbc2fb8709cb8596df098bf78b85039981dcf50383fd83d701f5b49e935a000907a0012597b603000a02eb01a7f5c903000501b50187fdf573b3af26bbe51ffdd1178aa30f000701b501bfcf02000501b5013ff91ff3210ce507001901b501109e02000505ea01ff02000cf92acf098613c9b4cdc99508f2e9aef2db06c391c4c38702fbcde4fbc901e3e1efe3df77a789e581369db2ffaf20c4ebb2e90aeca3e6a309da8488db099a93a499039e81adc90388dbe1b301f8b481df70f4ddf158000501b601d9e5f903000901b601b09ced03000501b60189d2c974e7eb26f7f91ffdd117aeaf0f000701b601c58b02000601b601dd1ff3210cf906001a01b601fe01000807a101000cff2ad5098613d2bdeae98308f6f999a48d06c694cea38102fcfddde1af01e4cbb8a0e977deafe0b736b6c4a09920d3f5e08f0af1a7a08509dec3de8d099eb5abdf039fc19faf038a91e3f501f9a792e971a988c756000501b201eaabff03000901b201b2dbeb03000601b20192af759dfd2789ff1ffdd117b9990e000701b201c6dd02000501b20140fb1ff3210cff07001a01b201f501010000000d832ad9098613d8c3fea8f708f9d98aefd906c896d4e2fd02fdf383cff301e591e8c9c578839eb2db36c7a58bb520ddfcd3d30af4d49bf109e1c3c1d909a1a1b0e303a0c195f3038b8b90a101f9f3f3c571cbfaab5b000501cd01f5b08303000901cd01b4b0bf03000601cd01bcf375c2892796831ffdd117c0b50e000701cd01c7e902000601cd018f1ff3210d8306001a01cd01ef010100000e020c1103181206182f1001030203011016000805f101ed02000d852adb098613dbc78888f108fb8983d5bf06c997d882fb02feadd6c79501e5b580ddf37895d5dbed36cfd5c18320e3808db50af6aad9e709e383b3bf09a2d7b3a503a1819195038bc7e6b701fa9aa3f371ddb39d40c1cfff23faf28560000901b601b59ae903000501b6018ad29575d48f279c851ffdd117c4830f000701b601c8af02000501b60141991ff3210d8507001a01b601ec01000501b601cb02000d9d2af3098613ffebfd88a9098bc8ad9b8706d5a3ff82e30383edb9dead01e8dba2d29b79f2edc9c537b49ac4ab219fa9c2cd0b8ab8c0ef09f582898709b3dfd1bd03a780d8ad03919ff0bf01fde6e89b54000a01b601bd8a9d03000901b601bf96e103000601b601d1ad77acd727e49d1ffdd117efab0e000701b601b4bd02000b01b6019d01001a01b601ca010200000fc502000da12af709861485f290c89d098ea89ee6d306d7a685c2df0384e2dfccf101e9a1d2faf77a97dc9be937c4fbafc721a9b0b6910b8de5bcdb09f881ecd309b6cbd6c103a880cef10392999ceb01feb3c8f75a000a01ba01c88ea103000901ba019ccb9703000501ba018cfbf177d0e327f0a11ffdd117f6c70f000701ba01b5c102000b01ba01a101001a01ba01c401020000010700810fc302000da32af909861488f59aa897098fd897ccb906d8a788e2dd03859db2c49301e9c4eb8fa57aaa93c4fb37cdabe59521aeb3eff30b8fbbfad109f9c1deb909b881d98303a8c0ca930392d5f38101fed9f9a55e000a01cc01cdd0a303000901cc019db08503000601cc01919377e2e927f6a31ffdd117fa950e000701cc01b68302000b01cc01a301001a01cc01c20102000030270807060c130202050b0405010e14000701bb010fb502000dad2b830986149884cb87f90996c7f3c9b706ddac9982d30387c2d198bd01eaf4e3f58b7b86a892d537f79df19b21c7c590dd0b97ecb09f0a818197b709bf8fe5cd03ab80b2bd039585a1ef028099eb8b018a9ef4c740c1cfff24e99aad11cc8a97099bd4c905a1a8ab02c1dcf1018dfbbd78bd872894ad1ffdd1188c9b0d809706b2dd03b8cd01dfa574fb35951ff3210dad0ad10a8b0983038101e701a5694d372321150f0b07050301130fb4010201b400390101000100
      (by decide) ⟨799, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1361,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block22 (.nil))
      28 2273 0x12b102000bdb29b109861dc1c2d2f5b911dac1cbacef08869de888e105f3c0c3e4a502d7b4cdadcb01ce85fb9bad6bf6f7b2f33187c1f49d1db7dadfab09e7f3cab908e3cceae108a9e7ddbb02f6c4a3cb02e3a2c9e901e0dc95ad6692cfc35f000501b701869ac103000901b701eeccf702c1dcf17cc2cb6b9efb239cdb1ffdd115919d16000701b70199f102000501b7013ac71ff3220bdb07001a01b701b00100050c9c010be729bd09861ddfe1b4b4fd11ecd485eccb088ebdbcebc505f9c6d7a49902da94bef99701cfd98c95c16ce5c3a9df31b9e4b5f11dd5efb9f709f1fabdfd08eccc95c508b2abecc702f9c4879702e68eceed01e2c2b7c166fba4ef5b000501ce01a98ca503000901ce01f3caf302c1dcf17dc2976b9efb23c0e71ffdd115a6f116000701ce019d9502000601ce01831ff3220be706001901ce01120100050c9d010c080a2e1e14180a020c18010c0d0008099601f902000bf329c909861dfe8095f4c111fee6c0aca70896dd91cea905ffcceae48d02dcf4b0c4e301d1ac9d8fd56dd48fa0cb31ec86f7c51df48494c309fc81b1c108f5cbc0a908baeffbd302fcc3eae302e8fad3f101e4a8d9d567e3fa9b5e000501ba01cbfe8903000901ba01f8c8ef02c1dcf17ec1e36baed923e4f31ffdd115bcc516000701ba01a0b902000601ba01bf1ff3220bf306001a01ba01f801000501ba01e702000bfb29d109861e9294d6f499128af2e7ac8f089c9cf4e5c10683d0f7e48502dedefca1eb01d2b8fde18d6e9decc593328dc8cdfd1e8891fbcb0a82dba99908fbcb87c108c0c885db02fec3d7eb02eaedacc901e5c29b8d68a9dde340c1cfff22e39fa166000801ba0104fbf29702c1dcf17f96eb6bf6f123fcfb1ffdd115cafd17000701bb01a2d102000501bb013be71ff3220bfb07001a01bb01e6010005068c01cd02000c8729dd09861eb0b3b8b3dd129d85a1ebeb08a4bcc9c8a50689d78ba3f902e1beededb701d48c8edba16f8cb8bbff32bfeb8fd11ea6a6d6970a8ce29cdd0984cab2a508c98c94e70381c3bbb702edd9b1cd01e7a8bda16992b38f5e000501de0186918503000901de0180f09303000601de0196b76ce39524a1871ffdd115e0d10e000701de01a5f502000601de01a31ff3220c8706001a01de01cc0102000001114402050533010e0302020c000000150105022b060f09050c4f010c22000b07e4018d29e309861ebfc2e993bf12a68ebf8bd908a8ccb3f9d7068cda9583f302e2eee6d39d01d4f5d798ab6fc3deb7b532d8fcb0bb1eb5b183bd0a91e5d6bf09898a87d708cdae9cad038383ad9d02ef8fb48f01e89bceab69c6dde55a000501b80197c9f703000901b80183af9103000501b80180d69d6d99a724b38d1ffdd115ebbb0f000701b801a7c702000601b801c11ff3220c8d06001a01b801bf01010000000c9129e709861ec9cd89d3ab12ac94d2cbcd08abaca5c5a3068edc9bc3ef02e3e48cc1e101d5bc87c1876fe8cd89d932e9dd9bd71ebfb7f7810a9592d2ab098c89eba308d09aa1b1038483a3e102f088e0bb01e8e8af8769e9cfc961000501bb01a39ac303000901bb018583e503000601bb0180e16dbdb324bf911ffdd115f2d70e000701bb01a8d302000601bb01d51ff3220c9106001a01bb01b70101000011ab02000c9729ed09861ed8dcbab38d12b59defebbb08afbc8ff6d50691dfa5a3e902e59485a7c701d6a5cffe91709ff3858f3382eebcc11ecec2a4a70a9a968c8d0990c9c0d508d4bca8f70385c395c702f1bee2fd01e9dbc0916a9dfa9f64000501d101b4d3b503000901d10187c2e303000501d10181c0c76df3c524d1971ffdd115fdc10f000701d101aaa502000501d1013cf31ff3220c9707001a01d101aa0102000011040301010f3915092e120101010e14000703a101119b02000c9f29f509861eecf0fbb2e512c1aa96eba308b4fbf38ded0695e3b2a3e102e6fed184cf01d7b2b0cfc970e9d0a9d733a4b092f91ee2d08baf0aa0f083e50996c987ed08da94b2ff0387c382cf02f3b1bbd501eaf581c96ae3dde75f000501b801cbf4cd03000901b8018aec8b03000601b80195cf6ebbdd24e99f1ffdd1168bf90e000701b801acbd02000601b8019b1ff3220c9f06001a01b8019a0100050696010ca329f909861ef6fb9bf2d112c7b0aaab9708b7dbe4d9b90697e5b8e3dd02e7f3f6f39301d7f8e0f8a5718ebefbfb33b590fe951eecd6fef30aa49cffd10999c8ebb908dd80b8830388c2f99302f4aae88101ebc1e2a56b86cfcb5b000501e801d7c59903000901e8018cc0df03000501e80182c0936edfe924f5a31ffdd11693950f000701e801adc902000601e801af1ff3220ca306001a01e801930101000019210f28070118170502010a0103010101011200000004101805182d030f03061707020b0501102c000a04b5010cab2a8109861f8b8fdcf2a912d3bcd1aaff08bd9bc7f0d1069be9c5e3d502e9dec2d09b01d985c1c9dd71d89ca0c333d6d2d4cd1f80e4e5fb0aaaf6f7a9099fc8b2d108e2d8c28b038ac2e69b02f69dc0d901ecdba3dd6bccb3935b000501bb01eee6b103000901bb018fea8703000601bb01959b6fa881258dab1ffdd116a1cd0e000701bb01afe102000601bb01d71ff3220cab06001901bb0111830101000010fd02000caf2a8509861f9599fdb29512d9c2e4eaf308bffbb9bc9d069debcca3d102ead3e8bedf01d9cbf1f2b971fd8af2e733e7b3bfe91f8aebd9bf0aaea3f39509a2c8969d08e5c4c78f038bc2dcdf02f796ed8501eda884b96befa4f740c1cfff23fab6fd6d000901bb0191bedb03000501bb0183bfdf6fcc8d2599af1ffdd116a8e90f000701bb01b0ed02000501bb013deb1ff3220caf07001a01bb01fc0102000010e302000cbd2a9309861fb8bdef91cf12eed8a98ac908c9cb8784e706a4f2e383c302edeead81cd01dbc29b80fb72fe8e92e534a286b78b1fae83eded0aba81a4cf09ad87b2e708efbed8dd038f82bbcd02fabfc89f01efb4d6fb6ce9b39540c1cfff24a3918711cc8a97099bd4c90597a78102c1dcf10184d4cd70cab725c3bd1ffdd116c28b0d809706b2dd03b4d701dfa574fb3eb11ff3220cbd0ad10a8b0983038101e701a5694d372321150f0b070503011310e2010201be00350101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_06Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1361,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block23 (.nil))
      22 2044 0xb9f28f509861caaa8ebb7e510ffe5a6eea30c9291c0aa9907dcffc09aed05d5a1e2a4e102c9d595b3cf01c5e6a6b8c967cdfbe0d72f8c95abf91ca0f39aaf09b5d188e508b6d094ed07ff9391ff02e7c5b1cf02d586b0d501d7dceac95e000601be019af09120d7e1cd12cd92f909dfa2a704d5d78b02c1dcf177c4cf6b9efb21e89f1ffdd114a4f926000701be0189bd02000601be019b1ea1230b9f06001a01be01d501000601be01a728fd09861cbebdacb7bd118bf1cdee8b0c9ae3b7ced107e2bfa3b28505d9a5efa4d902cbbfe190d701c6f3878a816897d9859f2fadd782b11cb58181b709bcab80bd08bccfdc850884eb9c8702e9c59ed702d6f989ad01d8f6ac815c000601be01cbb58920ef82e512dab1b109e699ef04d980b313000501be0199d76b9efb2280a71ffdd114b3b10e000701be018bd502000601be01c31ff3230ba706001a01be01bd0100060d9f01ab298109861cc8c7ccf7a91191f7e1adff0c9f8cb3a0ed07e59f94fdd105dba7f5e4d502ccb586ff9b01c7b9b7b2dd68bcc7d7c32fbeb7edcd1cbf87f4fb09bfd7fca908bfcfbfd10887d7a18b02eac5959b02d7f2b5d901d9c38cdd5c000601d801e3d7c520fad3b112e180cd09e9d5d304dad58713000501d801c49b6b9efb228cab1ffdd114bacd0e000701d8018ce102000601d801d71ff3230bab06001a01d801b1010100006c071d180c0c0b0a03090e011812000f06da01ad298309861ccdccdd979f1194faeb8df90ca1a0f189fb07e6cf8de3b705dca8f984d302ccefd9f6bd01c7dccfc78b68ceff80d52fc6e8a39b1cc48baedd09c1aeba9f08c18fb1b708898da3cd02eb8590bd02d8af8bef01d9e9bd8b5c000501db0144efe8e32180bbd712e4a89b09ebb3c504dbbfb102c1dcf178d9bd6b9efb2292ad1ffdd114be9b27000701db018da702000601db01e11ff3230bad06001a01db01ab01010000480e0a180e1902020201021107120602160112180007039301139b02000bb3298909861cdcdc8df781119e8488ade70ca7deaac5a507eadef894e905dfac82e4cd02ce9fd2dca301c8c69884956986a4fc8b2fdff9c4851cd395dc8309c6b1f48108c5cf86e9088dafab9302ecc582a302d9e58eb101dadcce9561000601be01949cbd2191f4c912ee9f8509f0cd9b04ddfeaf02c1dcf17999a36b9efb22a4b31ffdd114c98526000701be018ef902000501be0138ff1ff3230bb307001901be01139a01020000000bbf299509861cfafaefb6c511b096c2edc30cb4d99dbbf907f2feccf7cd05e5b296a4c102d0ffc4a7ef01ca99a8fea969f4f0f2f730929c85d91cf1aab6cf09d0b8e7c508ceceb1cd0895f3ba9f02efc4e5ef02dcd193b501dcc2f0a964000501d50145dd83f121b4e6ad13828cd909fb80c704e2fcab02c1dcf17a98ef6b9efb22c8bf1ffdd114ded927000701d501929d02000601d501bb1ff3230bbf06001a01d501f901010000022c1e050c0704141802140311000903bb01df02000bc9299f09861d9494c0d69311bfa5f3cda50cbfbfd2c9bf07f9eea8f4cb05eab7a6c4b702d3a4e2fc9901cbc9a1e48f6ad185c0d130bc8e91df1d8abbd7b909d8e99d9308d68deacb089d81c6e902f284ce9902df80c2a301de82e28f60000601e60199da8721d1efeb1392d2df0b000601e6018ffd02000501e60183996b9efb22e6c91ffdd114f0df0e000701e60194fb02000601e601ed1ff3230bc906001a01e601de01020000450905011415040219150307070813000603b5010b1003181e111006030315130515030f000d03b501cb29a109861d9999d0f68911c2a8fdad9f07fb9ea1dab105ebb8a9e4b502d3dfb5f3bb01cbecb9f8bd6ae3bce9e330c4bec7ad1d8fbf919b09dabfdb8908d7cddcb1089eb7c9ab02f2c4c9bb02dfbd98b901dea992bd56000601cf01a5eba521d7d8911395faad0b000501cf01e7faa703000501cf0198bb6b9efb22eccb1ffdd114f4ad0e000701cf0195c102000501cf0139f71ff3220bcb07001a01cf01d9010100000f162309110a032b071303010c12000701e70112cf02000bcf29a509861da3a3f1b5f511c8af90ed9307fdfe93a5fd05edbab0a4b102d4d4dbe1ff01ccb2eaa1996b88abbc8730d59fb2c91d99c684df09ddecd6f508dacdbffd08a1a3ceaf02f3c4bfff02e0b6c4e501def5f3995b000601e601be8de121e3a8dd139cc9c90b000501e601e9cefb03000501e601c2ff6b9efb22f8cf1ffdd114fbc90e000701e60196cd02000601e6018b1ff3220bcf06001a01e601ce010200001009140417010e0a17012f010d09010210000000020b010118031e1101170116121a0601102a000a02f7010bd129a709861da8a981d5eb11cbb29acd8d07ffae8c8be305eebbb3c4af02d58faed9a101ccd682b5c76b9ae2e59930ddcfe8971d9ec9bec109dfc394eb08dc8db1e308a2d9d0f102f484bba102e0f39afb01df9ca3c757000601b801ca9eff21e99183139ff10a000601b801eab9a502c1dcf17bd8a16b9efb22fed11ffdd114ff9716000701b801979302000601b801951ff3220bd106001a01b801c901000501b8010bd529ab09861db2b3a295d711d1b8ae8d8108828dfdd7af05f0bdba84ab02d684d4c7e501cd9cb2dea36bbfd1b7bd30eeb0d3b31da8d0b28509e2f090d708df8d95af08a5c5d5f502f584b1e502e1ecc7a701dfe984a3018a9ef4c746e2c1bb21f4e1cf11cc8a97099bd4c904ec8df902c1dcf17c82e56b9efb238ad51ffdd11586b30d809706b2dd03989f01dfa574fb3aa91ff3220bd50ad10a8b0983038101e701a5694d372321150f0b070503011312bf010101b500270101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1361,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 213 0xfcd0200050601c70100053a01c50216051d3a1001011810140c010c050fc31200051d01b7020b080403180f090f061402022f030d0b010112050fb5020300000fa71e00050601a5010005060197020100000f8d02040d04030414180f08011530020108050b0112050200000f872100050601ff0100050601f90100051e01e302011007072a110501011020090409010210050200000edd1900052101d902040101182808060b05012e010112070110050ed7020300000ed51c00050601c90100050601bf020100000eb102010900430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1361,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block25 (.nil))
      36 193 0x11b90200050601ad01000521019d02401108020202011701040d040204090d1005119b020300001195020100001187021505021419111308192b0a020c0502000010ff3600050601e50100050601dd0100051d01d3021e0234100c0e06181a1501010c0510d10203000010cf1800050601c90100050601bf0100050601bb0100050601b10100050601a10201000010810700050601f70100050601f1020100000fef0203181004042702070f21020e0601010110050fed02031e00450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1361,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block26 (.nil))
      35 278 0x13eb0200050601d90100050601c10100050601b50201000013af0202030503020118011812660a0c10061c0415120513ad02030000139d02130106181719070f0101180b0b02020708081205139b3b00052301fd0100056e01e1021502050e0a1403160317012d050c06020102120512df1800053301dd020919043d020202012d02010c010109021200063301d3026b0c012f1911060f071b0d0801010101100512cf0203000012cd020e030511370211071701130504090b01100502000012c33400050601b30201000012970700051f01fb020e030304040e470202032e0e0c010e0511f90203000011e91a00050601cf0201000011c30212170816022b0202011811140106010101021205021d00450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1361,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block24 (.nil))
      19 1854 0x15d5020004000601d8011af4f0a2bacd1092f6c7effb0bc4b08ee2a107abc1c3ca9505b0fceda5a903ec9084f68b02b995ebee8702a7a39cc6ed01bbf3c0dbd101869bd2e6833c006e019c01270ad703001a03b301d4010af70250ded0e7afe70ad728ad098662b6b497cf2cdec6a2811aebf6fae708f9a7d3cd0880d4949507cbfab7b702d5c6dc8702c3fe92bd01ccf79dd1018aecf5d144a7df9b1f86b6f512d0d49309e18dcd05f280ab02d4d59571c7876bdbbd60af85208fd71ffdd113a38108e1af06b6ab02f5e501e0a36ef935b31ea11d0ad7018200190297010aea010400001f0202010e0a17250304010102010e0a1503020a020b161d0008029501bd02000add28b309861b83ffd39aaf109bffe58fe90bcaedc89dcb07afd1adfbc705b3fff785a303eea4c2df9902bac5e4d3ed02a8c98eb98f01bcdd8998db0186e786c8c162edda93853ef4adddc92cf7d7c2eb1afb81a88d08feab8daf088593e9c707d09cbefd07c7d8aff102d786cded02c5b494ff02c2c88ffb01cdeaaedb01c39fa69901c1c4effd019382eac1018bbaf6db0195000506d80144ce8fc91f97efe712db8ff109e6cbaf05f5a7f902d694c77286ed6c97ff60e59720a1dd1ffdd113adeb08e6a506b9f902f7b701e1a16ef935d11ea12e0add3f001a01f201bc010200000902020101310c0c5f1602012606041404011218000903b501159d02000ae528bb09861b9894949a8710a88c8c8fd10bd3bfbfc28307b5919192df05b88484859b03f19595968102bcb0b0b0f502aaa6a6a6e701bde9e9ea930187cbcbcbe963b7b7b7cd2d999999a31b8f8f8f950985858587088b93b0df07d5f4c98502d986baf502c7a6edd701cf83f093018ca2f8934581a5b11faf90ff12e98a9909edf38705f9dce102d893df72dbf56ce8d761adaf20b9e51ffdd113bca308eced06bee102f9cf01e2c96ef935f91ea1270ae501b7001901c701159c02000503a5010af728cd09861bc5c2a6b9ad10c3a7e3ef9b0be6f7ebf48107c1c0d0a6f505c18da1a58903f7d2ced1ab02c0c09ae2a701c0a6c3a1b164dda9a9ef2de4ccfbe11bbcae978709948fb2ad0898d2b0f507e2dadfd702ddc690a702cbc8f59d01d1dda3b1018e8cfbb145f4b6bb1fe3bbd51388bdb309feacad0683d3cb02dcd1f5749ba76e9e9d62cfe520eff71ffdd113dce108fbcf06b2dd02fec5019b000501de0136d31ea1250af707001a01de01d9010005039c010418060d04013e0a170d0209020e0e000903980114b702000b8128d709861bdedbf7d8fb10d2b794cefd0bf1dea181c707c8b0aca3f305c692b1c4ff03fb9fb5d5ed02c2e5b9b6d101c1d6bc879765b9bdf7c92e8ebf87e71bd5bfb7f1099cbfe7fb08a091e9f307e9e8eca102e085f8d102cdf8a48b01d39d95976081cfb942e4edcf2080c593129bc0e709c5a1f904c99c9502c1dcf17585d163aa83218e811ffdd113eee70983e906b2dd0381a301dfa56ef937851ea1240b8101a7001a01be01b601020000000b8f28e509861c81ffe9b8b510e7ccd8eed30c80edd1e1a907d1fff9ecbd05cd99c8a4f102c5fffdf9bf01c3cce595d966bac197c72ec991ff891bf8d7cc9f09a89d99b508aad186bd07f3e2fdef02e3c5d7bf02d1a0ffa501d5a9e7d963000601d5018df7f320a99f9d13b2acab09d1b39704cf84bb02d0b0ef769abf6b9efb21b88f1ffdd11488890d809706d88303858d01e9bb74fb37cb1ea1230b8f3b001901d5011487010100002001411405071a121b040a11000904e70113fb02000b9328e909861c8c8a89f8a110edd2ecaec70c8596cdb3c507d4dfebb88905cf9bcee4ed02c6f5a3e88301c49395beb566dfafe9eb2ed9f2eaa51c82debfe309abca95a108add0ea8907f6cf82f302e4c5ce8302d29aabd101d5f6c8b561000601dd01a7c2e720b4efe913b9a9bf09d4eefb04d0d98f02d1a9f376c5836b9efb21c4931ffdd1148fa50d809706dab703869901ea8f74fb37df1ea1230b933b001a01dd01fa010200000b040702240c2f011503080b071201041000000019000701c7010013f502000b9528eb09861c918f9a989710f0d5f68ec10c87ab8b9cd307d68fe49def05d09cd284eb02c7aff6dfa501c4b6add2e366f1e792fd2ee2a39ff31c87e1f9c509ada0d39708af90dbef07f88585b502e585c9a502d2d781e701d69cf8e362000501c20147b4a8a120bad88f13bce88909d6cced04d1c3b902d1e6b576daa56b9efb21ca951ffdd11492f30d809706dbd10386df01eab974fb37e91ea1230b953c001a01c201f40102000001070081000b9928ef09861c9b99bad88310f6dc89ceb50c8bd486eeef07d8efd5e9bb05d29ed8c4e702c8a59ccde901c4fcddfbbf6796d5e5a12ef3848b8f1c91e8ed8909b0cdcf8308b290bfbb07faf18ab902e685bfe902d3d0ae9301d6e9d9bf018a9ef4c743f6bcb720c6a8db12c39c8f09da88d104d3988d02c1dcf17784e96b9efb21d6991ffdd1149a8f0d809706b2dd0387eb01dfa574fb37fd1ea1230b990ad10a8b0983038101e701a5694d372321150f0b070503011313e7010101c500230101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1361,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 255 0xfcd0200050601c70100053a01c502151d0c0e0c0c0d0406013a020407010110050fc31600051901b70218201818110205230d030e0401030e050fb5020300000fa71a00050601a5010005060197020100000f8f021a22020c18130202010e211101080e050f8d020e04041b0c0b01230802010101181404090304010402010118050400000f873a00050601ff0100050601f90100052001e3020b0d153e080201010c090418090a0202010112050200000edd1b00053601d9020f030703143411071701120618010e050ed71400051701d702270a180a07030416021804150c050ed5020300000ec91800050601bf020100000eb302010900430101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1361,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block29 (.nil))
      36 220 0x11bb0200050601ad0100051d019d020c2111177403111f0209020e0c05119b020300001195020100001187020301020403035b06184104030b55040507020502140502000010ff3a00050601e50100050601dd0100051f01d30217051305170f0a160105250a15010e0510d10203000010cf1a00050601c90100050601bf0100050601bb0100050601b10100050601a10201000010810700052101f902081305144303012e01020b0a0101010110050ff7020300000ff3020100000fef0205040d0131010414180c24030d06010210050fed02033900450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1361,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block30 (.nil))
      35 254 0x13eb0200050601d90100050601c101000506010501a40113af020e0519471501020b10170a0513ad02030000139f021a06230a021916010931070107010e05139b2a00051f01fd0100056a01e1021e010b0d01182a061602210403090e0512df1400053501dd021405063014030f0405010104141809070801121500053101d3020e0602100e0e0a290d11220706010101100512cf0203000012cd02060f152c09011502190b0d0207100e0502000012c33200050601b50201000012970700051f01fb020218040a210e040601181a0509090e0511f90203000011e91a00050601cf0201000011c3020e071f57091809010e010a05021500450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_06Block32 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block20 (.cons hcut04 (.cons rankEight1155Head1291component_06Block3 (.cons rankEight1155Head1291component_06Block6 (.cons rankEight1155Head1291component_06Block9 (.nil))))))
      21 1356 0x14f302051306110e2603260901090d02010e1200144101e301000d4101085901f30216070401100a171911050112011d01020f050201140514ef0203000014b102010000148f0201000013e1022d00130af80102033018130201161901020211010302101100070ad50114ef02000ae528c709861bb6ebe6be9b10bac0d78bdd0be0d2e2e3e707bdc0a7cb9305be95c7d99f03f5c6a0f6cd02bf95b7eeb102acf6fa93fb01bfc087f5b764a7d3b1a92dcc9aa2871baddcc7d1098f9eed9b0894a3d19307d5f4c98502dc8bf0b102c7a6edd701d0edc3b7018ca2f89345cf96bd1fd2c4b312fea98509f9839b05f9dce102db989373ddb16ce8d761adaf20b9e520a1dd13bca308eced06bee102f9cf01e2c96ef935f91ea1260ae501b1001a01c701ee01000504c6010af728d909861be4cd91b88910d5fb8abb9f0bf4a187bccd07c9fde1ecb105c7a983beb503fc8b82beef02c3a9f5f9bb01c1ffc6e2bd65cf80bfe32e98a391ad1bdbaed79b099eba9d8908a1f1eeb107e2dadfd702e0d0cfbb02cbc8f59d01d3c9fcbd018e8cfbb146c3a9bf2087aa91139dffd70a89cf890683d3cb02dfdbb1759ebb6e9e9d62cfe520eff720a1dd13dce108fbcf06b9f902fec5019b000501be0136d31ea1250af707001a01be01ad01000604bd018128e309861bfe839b89ff10e59bc3b9990bff93d4dfdb07d0f59ed49705ccb3ebe8b302c5d1dfc6dd01c3b18690eb66abfd8ef52ec2c4c0fb1bf4dca6fd09a6f48cff08a9b9e29707e9e8eca102e393a0dd02cdf8a48b01d58bc6eb5c000601c10183ecf920a4d4b713afcca109c5a1f904ceb0d102cd89a17689dd6f838b218e8120a1dd13eee726000701c10181a302000601c101851ea1230b8106001901c101148b0101000013df02000b8f28f109861ca1cef5aff110fac8f9cff70c8eb48dddd507dacfda98d905d3c2fdeffd02c8eff3b2f301c5a9c59ec567ae91fddb2efdd9d0b51c989c96d309b2dedcf108b484ead907f3e2fdef02e6d6f8f302d1a0ffa501d79ac8c567000601be01de989720cddcb913c89def09d1b39704d49fbf02d0b0ef779ff36c97ff21b88f20a1dd14888926000701be01858d02000601be01cb1ea1230b8f06001a01be01de01020000000b9328f509861cabe4c683ed1180d5f6e8db0c92e1f9b8c107ddb2d8f5b505d5c7a7cdc902c9e69dd1e701c5f0c4fdf167d3aa9daf2f8ecdb0a11ca2aeb6c709b68fbced08b787ffb507f6cf82f302e7d7ffe702d29aabd101d7e7fff163000501be0147f7fffb20d9ba9513cfa2f309d4eefb04d5f68302d1a9f377cae76c97ff21c49320a1dd148fa527000801be019901000601be01df1ea1230b9306001a01be01d101000601be019528f709861cb0efaeadeb1183dcb5b58d0c94f8efa5f707dee498a3e305d6c9bcbcaf02caa1b2e1a101c69484edc767e5f6ad992f9787a0971ca7b7c6c109b7e7eceb08b8c9c9e307f88585b502e898c3a102d2d781e701d88edbc75c000601be0184f3ed20dfa98313d2e5b509d6cced04d6e1a502d1e6b577e0a16c97ff21ca9520a1dd1492f30d809706b9f90386df01e1a16ef937e91ea1230b953b001a01be01cb01000501be010b9928fb09861cbb84ff81e71189e9b2cdf10c99a6db80e307e1c79780bf05d8cde699fb02cb97dd809501c6db84ccf3688b8ecced2fa7fb80831cb1c9e6b509bb98cce708bbccdebf07faf18ab902e999ca9502d3d0ae9301d8dc92f3018bbaf6db489edbd120eb86df13d9eab909da88d104d8b7e902d2dfb9788b956c97ff21d69920a1dd149a8f0d809706de850387eb01eb8d75ff37fd1ea1230b990add0a8b0983038101e701a5694d372321150f0b070503011313bf010101bb00270101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1327,1,true⟩],1725,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 1911 0xdc52af9098613faeecfedcf0989a6d2ec8106d3cfc5a4c503838cf0f9ab01e8a1aa95cd79d4c0e0d337a6b4dabd219786838b0b87d7abd909f2c68e8109d09883e503a697afab039addabf74d000504ae01739281a304001904ae018caeab5b81a128dcc518b7c30d8097069ea303bee515000b05dd01c501001a01b501df01000505dd01d502000dcd2b8109861486d49ff5e7098ed4ebcce906d7c6dffccd0384f1cec4a301e9aac8dc957a9cb2a48b37c78b9c8521aad3c4830b8e9bec8109f8b2bee909d5f08ded03a890eaa3039cd084cf01f7c9cfc973d685db58000501c701af8b02001302fc0181a368c88528f4cd08000701c701949502001101c701cd01001a01c701d40102000023120b13012d031206310a10000705f1010fcd02000dd32b870986148fc0bbfbf90992d7be95b706dac093fed303869d94dcbd01ea91bfd18b7ad2a7b6d537dfcc8d9b21b9add4dd0b938f9c9f09fce3e3b709da9295b303a9cbf6bd039e86879101f8b6ead7748989853ef3ab8123bed8b161001201b501bfbd68c8852986d308000701b501998b02001101b501d301001a01b501cc010005079901c502000dd92b8d09861498acd8828b0996da90de8506ddb9c880d90387c8daf4d701eaf8b6c6817b889cc99f37f88cfeb121c887e5b70b9882ccbd0a8195888509deb49cf903ab8782d7039fbc89d34f000601ac01bc8caf03001901ac018dfdd768c8852998d909000701ac019e8102000f01ac01210dd903001a01ac01c401000508c0010ddf2b930986099adce3a6d306e0b2fc82df0388f4a18cf101ebdfadbaf77bbe91dbe93890cdefc721d6e1f6910b9cf5fcdb0a85c6acd309e2d6a4bf03acc28ef103a0f28c9546000501af0174ef8fd904001901af018ebbf168c88529aadf09000701af01a2f702001101af01df01001a01af01bd010005038901a702000df12ba5098609a6e4db80bd06e99f9888f1038cf6f3d5bf01ee949299d97cdff193c738da90c3892282f0a89f0babd08db50a92da9abd09efbcbb9103b0f3b3bf03a59493db49000601da018899d703001901da018ff6bf68c88529e0f109000701da01b1d902001101da01f101001a01da01a6010200001101141c050128012b0504090b020e00000016010205302b030101180b05081003020202122a000a0ad5010df72bab098609aae7adc98b06ec98cc8af7038ea2b9edd901eefb898ecf7d95e6a69138f2d1b49f2291cab8f90bb0c3bdd30a978bbf8b09f3dec2d703b2aebfd903a6ca969d46000601af01bb9d8103001a01af01b4d968c88529f2f708000701af01b6cf02001101af01f701001a01af019f010100000f9b02000dfb2baf098609adbeb9f9bf06ee9499b6fb038f94e8d39501efbfd8b1f37db9df87ed3982fcd583229bb199b50bb3e5dde70a9a81d7bf09f6cac7db03b3ab9d9503a7c3c2c94f000601af01dd9f9d03001a01af01de9568c88529fefb08000701af01b9f302001101af01fb01001a01af019a010200000f9902000dfd2bb1098609aeea8091d906ef92808cfd038fce8085f301efe28083c57dcbdbb8db398b92a5b522a0a4c9d30bb5b6edf10a9bbce3d909f880ca9d03b3e9cbf303a88098df4f000501ad0176eea0ab04001901ad0190f2f368c8852a84fd09000701ad01bbc502000f01ad01200dfd03001a01ad019801000806be010f8b02000e892bbd098606f584e891890392a58cb6a701f1afededb17eb7c5ddef39bc9487e122bdd8eb870bbf9dcead0aa49facf50a80c4d9a903b6dfe4a703aaec9de301bcda818377d4a6ff3ef3ab8151000501a60193e8e903000d01a60191efa768c8852aa98909000701a601c5b102001101a6018901001901a6010f8a02000602d201932bc7098606f9f9e9bf930394c381b3fd01f2dbb485cb7f91b3d29539e58099db22d699dc9d0bc7b39edf0aabc6e9f70a87d2e5f303b997cdfd03ad9bccd101bd8a8f9178a9acc53f83afdb4c000501ac019898d303000d01ac0192d6fd68c8852ac79309000701ac01cdcb02001101ac019301001a01ac01ff010103000603eb010ef302000b2bd3098606ffecd1c39f03979a8de4b101f4a9a1efb77ffd9df7a93a9681fc8722f3cdfdd10bd199ff9b0ab4a9b3930a9096f4ff03bc8de6b103b087d1d501beaabe95798fb3993fb8ea8750000501a101a6e2df03000d01a10193d3b168c8852aeb9f09000701a101d7b702000f01a1011f0e9f03001a01a101f201020000000ea72bdb09860398feebafa901f5b2c0b5ff0180c58fbae13ab6d8bdcf23879bbec90bd7debfc30aba95e3fb0a95eeff8703be87a1a903b1faaaad01bf95b2ed79d3b7d13fdcbbcf4e0005019e01b0bee703000d019e0194a6a968c8852b83a7090007019e01ddff02000f019e011e0ea703001a019e01e9010100000ed902000eb72beb098601f7c4fdc38f0181d4f2c1d13af885c0df23aeb6c0b90be4e7c0930ac5eec5cb0aa19f939703c1fa979903b5dfdbdd01c0eb9c9d7adbc0c140a3dedf1ccbd9af11c3f6f708fe98b7048ae89902b9d88f0195cc9968c8852bb3b71f97af12dae90beb8f069ea302eaed01d9db728533eb1f8d1d0eb70aaf0a8b0983038101e701a5694d372321150f0b07050301130ed8010200000107008101a700350101000100
      (by decide) ⟨862, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1327,1,true⟩],1615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block33 (.nil))
      28 2283 0x119302000cd32a8709861f8a808cf49f12d2e6baf8f908bcf4b288b7069bcce8fdd302e9d1bbadbd01d8fdd6e88b71d48effd533d4e3f49b1effd5c5dd0aaac7979f099f9dd6b708ff90f4b3038ab4c7bd02ffdafc9101ecd2de8b5b000a01b901edc002000a11f6018fd2b103000601b90190bd7290f92685d31f97af16e9e50e000701b901bad902000601b9019f1f8d220cd306001a01b90192010005098b010cd52a8909861f8ef58ea2a912d5dfeefaff08be9ff8a0d1069ccacfd3d502ea8ad2e09b01d99ffeb9dd71e68bb0c333dcf9c4cd1f84c8f5fb0aac98a7a909a0d8e2d10980c6f6f5038af2f69b038097d2a701ecf893dd57000a068801f396b103000901bc0190ba8703000601bc01a59b72a2ff268bd51f97af16edb30e000810bd019f01000601bc01a91f8d220cd506001a01bc01050dd401118502000cdb2a8f09861f9dd492acc712decc8b819108c2a2cae99f069fc483d5db02ebb698f8b501da86f5aed3729c80c38d33f5bab5e31f93a386d50ab18bd7c709a58a879f0984e8febb038cae82b50381cdd4e901ede8b4d35b000a01bc018497bf03000901bc0192f18903000501bc0183e3b572d991269ddb1f97af16f89d0f000810cb01f101000601bc01c71f8d220cdb06001901bc011184020005039001f302000ce52a9909861fb69d9992f912edab8f8baf08c8fca9e2a106a4b98583e502edd48df68b01dbb2bbc6ed72f5eeb7b3349ea6c7dd1fabe3f7eb0ab9a1a7f909acb1c4a1098bf78b85038ee5ec8b0383fd83d701efa3c0ed5a000a01d401a0c48103000901d40196f7b703000501d40184cb8b73b3af26bbe51f97af178aa30f000701d401bfcf02000501d4013ff91f8d220ce507001a01d401f2010200001b0801050d062e1205010101181c110410160008038c01d102000cf92aad09861fe7afa6dfdd138ae9979feb08d6afe7d4a506aea387dff902f28ff7f1b701de89c7f7a174a9ca9fff34effeebd11fdce5da970ac9ccc8dd09bb80bea5099a93a4990393d5bfb70388dbe1b301f299d9a15a000a05ef01d99d02000a04b9019f849303000601bc019ab774e7eb26f7f91f97af17aeaf0e000701bc01ab9902000b01bc01f901001a01bc01d001000505ef01c702000cff2ab309861ff68eaae9fb1393d5b3a5fd08dab2ba9cf306b19cbbe1ff02f3bbbe89d101def0beec9774dfbfb2c93588bfdce71febbfeaf10acebff8fb09bfb1e2f3099eb5abdf039590cbd1038a91e3f501f389fa975a000a01ca01eaabff03000901ca01a1bb9503000501ca0186d8d1759dfd2789ff1f97af17b9990f000701ca01acdf02000901ca01220cff03001a01ca01c6010200000611200f08700831150201011100080ab50110c102000d832ab709861399c89baa8908dd89c6cda706b398898e8302f4adecef8d01dfb58e8fbb7583b894a53598eafdcb1ff5a6cbad0ad1e2998f09c2a7fba709a1a1b0e303968da98d038b8b90a101f3d4e5bb55000a01b301f5b08303000a01b3018ac102000601b301828d75c2892796831f97af17c0b50e000701b301ade302000b01b3018301001a01b301c001000607b801852ab90986139cc1cfac8f08deb58ce5c106b495efe48502f4e784a1eb01dfd7b5e18d7595b4c59335a180cdfd1ffa99fbcb0ad3b3a99909c3e387c109a2d7b3a50396cbd7eb038bc7e6b701f3fa9b8d50000a07b801faf28503000901b601a3f29703000501b6018796eb75d48f279c851f97af17c4830f000701b601aea502000b01b6018501001a01b601bd01000504cf019902000d9d2ad1098613bff2bfc4d708eebfd787f906bffbbfec9d02fa959d82d301e2f391b4e576ed898fbb36838492d520b582beb30ae780ea9109d5a899f909b3dfd1bd039cb888d303919ff0bf01f7bb9ee554000a01b601bd8a9d03000901b601adce9f03000601b6018fd377acd727e49d1f97af17efab0e000701b601b4bd02000b01b6019d01001a01b6019801020000109302000da12ad5098613c5e5a7c8e308f196e3b8ad06c1f78d98a102fb87cbe88f01e3b7e0d889779181f1973693afb3b920bee99eef0aeaa38aa509d89eb2ad09b6cbd6c1039db4e68f0392999ceb01f8868a895a000a01e301c88ea103000901e301af9dcb03000601e301b98f77d0e327f0a11f97af17f6c70e000701e301b5c102000b01e301a101001a01e30192010200001504051816022c010315030f17040401010112000000030105120106181828200c0702010102102c000a05ed010da32ad7098613c8dedbcae908f2c2a9d0c706c2f4f3eea302fbc0e39aed01e3da88a9db77a2fea285369bc583eb20c3dccf8d0aebf49aaf09d9d9bec709b881d983039df394ed0392d5f38101f8abbfdb51000a01b601cdd0a303000901b601b085a103000501b60189cded77e2e927f6a31f97af17fa950f000701b601b68302000b01b601a301001a01b6018f01010000108102000dad2ae1098613d7bddfd58708f99c88c9c906c7e9f59cad02fdded898c301e585cec1f577fcec96ab36c4b195e520dc9dc0a30af489eae109e180fbc909bf8fe5cd03a0aafec3039585a1ef01f9e6cbf55a000901b30124e99aad04000901b301b48bcf03000501b3018ab5c378bd872894ad1f97af188c9b0f000701b301b8cd02000b01b301ad01001901b301108002000502fd010db92aed098613e99697e1ab0981a1addae506cddcdda0b90380b5e4c8f701e6d3bcabe178e8d6bbbf36f5b2f89120f9d1e1d70afdf0cb9d09e9e3c4e509c7d3f4d903a3a196f70397f1a6f301fbc78de151000a01ca01f7efd703000a01ca0185bf02000601ca01b1f779a9ab28b8b91f97af18a1ef0e000701ca01bbd902000b01ca01b901001a01ca01ef010100000701014e09060b0f012c01040c12000701bb010fed02000dbb2aef098613ec8fcbe3b10982ccf3f2ff06cedac3f6bb0380eefbfbd501e6f5e3fdb378fad2ecad36fdc8c8c320fec591f50affc1dba709eb9ed0ff09c989f79b03a3dfc5d50398adfd8901fbecc3b30186e4eeb93ef3ab8123fd9bf51193e8e908fe98b705a6eaad02b9d88f018bc6d579bbb128bebb1f97af18a5bd0d8097069ea303bc9b01d9db728533eb1f8d210dbb0aaf0a8b0983038101e701a5694d372321150f0b07050301130fec010201b400310101000100
      (by decide) ⟨807, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1327,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block34 (.nil))
      26 2085 0x408021818150376021607130e0901011011000b0f9c018d29c109861dde80dda7c111ebcd9eb1a7088e8099b9a905f999dfbb8d02da8088bde301cfccebbed56cdf8dd1cb31b6eef6c51dd48fadc309f1afe4c108ec89aba908cdae9cad02f9ade3e302ef8fb48f01e2b588d566f59b9b5a000501ba01a7898903000901ba01f3a5ef03000501ba01bae36d99a724b38d1f97af15ebbb0e000701ba01a7c702000601ba01c11f8d220c8d06001a01ba01a10100050db9019902000c9129c509861de7eae083d511f1c086b5b30890d7a5e9dd05fb95ace79102daf2b7a39f01d091bae1f96d8386b3a731c79a97a91dddf68dff09f4d284d508eeffc3dd08d09aa1b102faaac19f02f088e0bb01e2fff3f967979db75e000501b701b2b4bd03000901b701f4f59b02b9d88f7de49f6dbdb324bf911f97af15f2d716000701b701a8d302000601b701d51f8d220c9106001a01b7019801000602f1019729cb09861df6c9e48df311faaca2bbc50894d9f8b2ab05fe8ee0e99702dc9dfdbbb901d0f8b1d6ef6db8fbc5f131dfdb88bf1decd09ed909f9c5b4f308f3b0e8ab08d4bca8f702fbe5cdb902f1bee2fd01e3f094ef67caa0e15a000501ba01c3b5cb03000901ba01f7ac9d03000501ba01a2b96df3c524d1971f97af15fdc10e000701ba01aaa502000501ba013cf31f8d220c9707001901ba01128b0101000011fb02000c9f29d309861e8a9de9c69b128691f2c3dd089a88919393068285fbc19f02de82db86b101d281d09db76e80ed89a93280b1ca871e809ddfd10a8089f59b08f99d999308da94b2ff02fddf88b102f3b1bbd501e585ebb7688ea59965000501b701da8cb303000901b701facaf502b9d88f7ef5b16ebbdd24e99f1f97af168bf916000701b701acbd02000601b7019b1f8d220c9f06001a01b701fa01000607d501a329d709861e9487eca2af128c84dac7e9089cdf9dc3c7068481c8eda302def589ebed01d2c69fc0db6ea4e5eb853290dceaeb1e8a84c08d0a83ac95af08fc93b1c708dd80b88302fedbe5ed02f4aae88101e5d0d6db68b0a7b55a000501d401e5b7e703000901d401fc9aa103000501d4019eed6edfe924f5a31f97af1693950e000701d401adc902000601d401af1f8d220ca306001a01d401f1010100000e02020611022e02060b040201182b02030112180008038d01e102000cab29df09861ea7dbf1dad71297eaaad08108a28db6a4af0687f8e3c5ab02e0d9e7b6e501d3cfbe87a36eecd7aebd32b1b3acb31e9dd281850a89f0d5d70981ffe2af08e2d8c28b0380d5a0e502f69dc0d901e6e6ada368f4abed3ef3ab8122fc8ecf66000801ba0104ffb8f902b9d88f7ff1e56fa881258dab1f97af16a1cd17000701bb01afe102000601bb01d71f8d220cab06001a01bb01e0010005038e01d902000caf29e309861eb1c5f4b6eb129ddd92d48d08a4e4c2d4e30689f4b0f1af02e1cc969ca101d4948daac76f90d0909932c1decd971ea7b8e1c10a8d92f5eb0984f5fae308e5c4c78f0381d1fea102f796ed8501e7b198c76996ae895e000501d30187ba8303000901d3018188a503000501d301809ba16fcc8d2599af1f97af16a8e90f000701d301b0ed02000501d3013deb1f8d220caf07001a01d301d8010200001f140917012a050118150309070502021016000704da0111bd02000cbd29f109861ed3f8fdf9b112b2aefee2b708ae95adfe990690e4ffcbbd02e4dcb9ffb301d684a2e685708eb6e69b32faf5fff51ec9e0b3930a98cae6b1098f93d09908efbed8dd038586c5b302fabfc89f01e9b790856a8db5eb5f000501bc01af91f903000901bc0186ddff03000601bc01acb370cab725c3bd1f97af16c28b0e000701bc01b4d702000601bc01b11f8d220cbd06001a01bc01bc0102000011b502000cc129f509861edde380d5c512b8a1e6e6c308b0ecbaaecd0692e0ccf7c102e5cee8e4ef01d6c8f289a970b2afc7f7338ba1a0d91ed3c793cf0a9bed86c5099289e8cd08f2aadde1038683a2ef02fbb8f4cb01ea81fba960000a01b901babdad03000901b90188adab03000501b90181d5ef70eec325cfc11f97af16c9a70f000701b901b5e302000601b901c51f8d220cc106001a01b901b401020000000cc729fb09861eecc284dfe312c18e82ecd508b4ef8cf79b0695da80f9c702e6faaefd8901d7afe8fe9f70e8a4dac133a3e291ef1ee2a1a4a90aa0e0b6e30996bb8d9b08f6cce5a70387beaf8902fceef78d01eaf29c9f5d000a01e501cbbebb03000901e5018ae4ad03000601e501948971a4d525e1c71f97af16d4910e000801e501b501000601e501e31f8d220cc706001a01e501a901010000120f0315030e390118170103030607040101120000001005030c03091334270a18010c28000a02fd010cc929fd09861ef1b7868ded12c487b6eedb08b69ad38fb50696d7e7cfc902e7b3c6afe701d7d290cff170faa18baf33abf7e2a11ee794d4c70aa2b1c6ed0997f699b508f882e7e90387fcdde702fdabcda301eb97d1f157000a01bd01d1949503000901bd018bcc8303000601bd01a8e771b6db25e7c91f97af16d7df0e000701bd01b7fb02000501bd013eed1f8d220cc907001a01bd01a50101000001070081000ccd2a8109861efba188ea8112c9fa9ef2e708b8f1dfbfe90698d3b4fbcd02e8a5f595a301d896dff395719e99ed8b33bca383851ef0fbb5830aa5d3e781099aecb1e908faeeeced0388f9bba302fea4f9cf01ebe2bd950186e4eeb93ef3ab8123dcbfc91193e8e908fe98b7058d9baf02b9d88f0182d2a371dae725f3cd1f97af16defb0d8097069ea303b98701d9db72853f811f8d220ccd0aaf0a8b0983038101e701a5694d372321150f0b0705030113119d010101c0002f0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1327,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block35 (.nil))
      27 2165 0x130103011740060318150f020304020210000c0def01b328e709861c80efa08dff10e6f5f9d5990c80afd6f3db07d1d8c2f89705ccfcd39cb302c5f2ebd2dd01c3c4f3e4eb66b6b0baf52ec7a1d4fb1bf7c7b2fd09a7ed90ff08aaa68697088dafab9302e3b7acdd02d9e58eb101d5a19aeb60f7e9a560000501d301a7f8b703000901d301ceecd102b9d88f7695dd68c88522a4b31f97af14c98509aceb069ea3038ef91f000501d30138ff1f8d230bb307001901d30114910101000014020101051330111e250c010c13000b0c9c01bf28f309861c9eada8a2bb10f8ceb1e1bd0c8d8191a18707d9dde889b305d2efbba0bf02c8c9f8839101c592e1ced767a29ae0892ef8a3b7a71c94fbd4b109b1d3f1bb08b388cfb30895f3ba9f02e6adc59102dcd193b501d781dcd761ddeff960000501bd01c9fad303000901bd01d3dad503000501bd01929168c88522c8bf1f97af14ded909b6d7069ea303929d17000601bd01bb1f8d230bbf06001a01bd01ed0100050fc3010bc928fd09861cb6f6af88ed1187adb5ebdb0c97c581f1c107e0b7c782b505d7e4bccec902cae7ed80e701c6bea7e6f167fc88d4af2fa18fc9a11cadbcc5c709b9e9c1ed08bab08cb5089d81c6e902e8e5aee702df80c2a301d8bce8f162b2f5bf61000501c001e6a79503000901c001d7e18302b9d88f77f9e768c88522e6c91f97af14f0df09bef1069ea30394fb1f000601c001ed1f8d230bc906001a01c001cf01000504bd01cb02000bcb28ff09861cbbebb0b6f7118aa6e9ede10c99d2cbceb307e1e38d9acf05d8e2a3a4cb02cba184b3c501c6e0cfb8c3688e85859d2fa9a599d31cb2aff5e509bbbad1f708bbeb98cf089eb7c9ab02e9a3ddc502dfbd98b901d8e29ec362c3f6cd64000501c001ebfcef03000901c001d8c8d903000501c0018ec568c88522eccb1f97af14f4ad09c0c3069ea30395c117000501c00139f71f8d230bcb07001a01c001ca0102000013bf02000bcf298309861cc5d5b3938b119099d1f1ed0c9deddf889707e4ba99cb8305daddf0d0cf02cc93b3998101c7a59edbe768b1fde6f92fb9d0bab71cbc96d6a109bedcf28b08bee1b18308a1a3ceaf02eaa0bb8102e0b6c4e501d9ad89e762e5f8e96a000501bd01f7a8a303000a01bd01988502000501bd01b88168e9ed22f8cf1f97af14fbc909c3e7069ea30396cd17000601bd018b1f8d230bcf06001a01bd01be01000602fd01d1298509861ccacab4c19511939385f3f30c9ffba8e58907e5e5dfe39d05dbdbd7a6d102cccccacbdf01c7c7c6adb968c3fa97e72fc1e68ae91cc18a86bf09c0ae829508c09cbd9d08a2d9d0f102eadee9df02e0f39afb01d9d2bfb962f6f9f73ef3ab8120fcfdfd68000901c001daffdb03000501c001ccdf68fbf322fed11f97af14ff9709c5b9069ea303979317000601c001951f8d230bd106001a01c001b90101000013af02000bd5298909861cd4b4b79da9119985edf7ff0ca496bc9eed07e8bcec93d105ddd7a4d2d502cdbef9b19b01c88c95d0dd68e7f2f9c32fd291abcd1ccaf0e6fb09c3d0a2a908c392d5d108a5c5d5f502ebdbc79b02e1ecc7a701da9daadd6398fc936a000501bd0188a9b103000901bd01dccf8702b9d88f78f69b699fff238ad51f97af1586b309c8dd069ea303989f1f000601bd01a91f8d230bd506001a01bd01ae01020000000bdb298f09861ce393bba7c711a1f289fe910caabf99b5c307ecbfbedc9f05e0d0d8d4db02ceeabfc9b501c8f38cc5d3699de88c8d2fead29ce31cd9caf7d509c8c3d2c708c7c3fa9f08a9e7ddbb02ed96d3b502e3a2c9e901db8dcbd363cbffbd67000501ba0199aabf03000901ba01df868902b9d88f79b4b569d691239cdb1f97af15919d09cdd3069ea30399f11f000501ba013ac71f8d230bdb07001901ba01139d0101000012ff02000be7299b09861d80d1c3bc8311b3cac28ab507f4c4e3edbb05e6c3c0d8e702d1c1cbf9e901cac0faafbf6a89d2b1a1309bd3ff8f1cf6ff998909d2aab38308d0a6c3bb08b2abecc702f08cebe902e68eceed01dcee8dbf64b2869165000501e501bbacdb03000901e501e3f48d02b9d88f7ab0e96ac2b523c0e71f97af15a6f116000701e5019d9502000601e501831f8d220be706001a01e501fe010200001503151f0e15040201012c050d0704011000000003030217011102050e03044b2f011732102a000a03ad010bf329a709861d9e8fcbd0bf11c5a2fa96d907fcca88fed705ecb6a8dcf302d498d8aa9d01cc8ee899ab6af5bcd6b530ccd5e1bb1d94b3babd09dc9193bf08d9898cd708baeffbd302f383849d02e8fad3f101dececfab65988ce55b000501ce01ddaef703000901ce01e8e29102b9d88f7bad9d6baed923e4f31f97af15bcc516000701ce01a0b902000601ce01bf1f8d220bf306001a01ce01df010100003f02072010170b0e18220e010c12000701e00112cd02000bfb29af09861db1e3d188e711d188ca9ef10881f8a1dfbf05f0adc3b4fb02d5fdb5f59501cd9886dff36bbdae99ed30edaca3831da880fbb509e2d5d3e708def5bdbf08c0c885db02f4fcbf9502eaedacc901dfe4a5f365dc919d3ef3ab8121f485df67000901df01ec80e903000501df0180956bf6f123fcfb1f97af15cafd0e000701df01a2d102000501df013be71f8d220bfb07001a01df01cc010200001806123e05052f06070108040c00000012040218210a0508010d040130190e24000a01be010c8729bb09861dcfa1d99da311e2e182ab950889fdc6f0db05f6a0abb98702d8d4c2a5c901cee5f4c9df6ca998bf81319eae85af1dc5b59ce909ecbcb4a308e7d886db08c98c94e702f7f2d7c902edd9b1cd01e1c4e7df66c297f13ef3ab81229687fb1193e8e908fe98b704f0eeed02b9d88f7cfcc96ce39524a1871f97af15e0d10d8097069ea303a5f501d9db72853ca31f8d220c870aaf0a8b0983038101e701a5694d372321150f0b070503011312af010101b4002d0101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1327,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block36 (.nil))
      18 1784 0x1a051306041618282f0103080c000000120405151605061218170b0e0c0d1e001003dc018128b509861b8681fe8e85109d9ae5a2830bcbdca3e1b907b097e89b8d05b4b3ccb68103eec9b6cb9302badda2deaf02a8dfa0e0a501bceb94ebe962f58af5b72cfb84fb991afd82fd8f08ff80ff850885e0d58d07e9e8eca102d7a09caf02cdf8a48b01cdf9dde95dcecdc742e4edcf1f9a99ed129bc0e778000501e101bacceb02b9d88f728faf68c885218e811f97af13eee70d809706cfcd0381a301e795728537851f8d250b812b001a01e101bd010100000103011404071212064826090117011a03141218000701f301158b02000b8f28c309861ba8b587d0cb10b1ecd1b0ad0bdabba7ebd707b9c8d3c4c305bba49b908f03f3beb7f99d02bdedc6c1c101bedbaaa7a763f2f1cbb92db49cadf71b9faacee1098ab8efcb088ffeaac307f3e2fdef02dad4e3c102d1a0ffa501cfffd5a767000601f601b9e6a11fc1f1e312b2d6890b000501f601c0a2c503000501f601a0c168c88521b88f1f97af148889098fa7069ea303858d17000601f601cb1f8d240b8f06001901f601158a0102000001051818090d110401011802190d070103011200000016020c0f172c04011216080e0a29000901e001010700810000000b9328c709861bb29f8aacdf10b7dfb9b4b90bded6bba5bb07bc9fdff4f705bd9fe8bc9303f4f293e1e902bedff5a6fd01bf9ff9cacb6496eaad952dc4c7cedb1ba991af9d098ddb8fdf0892f4c2f707f6cf82f302dbd1c0fd02d29aabd101d0cac0cb6a000601dd01d288dd1fcd9d9712b9a5a50b000501dd01c1f1f103000501dd01c9fd68c88521c4931f97af148fa50992cb11000501dd019901000601dd01df1f8d240b9306001a01dd01fb010100000c210201150313040118091215010e14000801db01f502000b9528c909861bb7948bdae910bad8edb6bf0be0e48582ad07bdcba68d9105be9dcf929503f5cc81d68f02bf998cd9db01bfc2a19c9d64a8e6de832dccdd9f8d1bae84dfbb098fac9fe90894afcf9107f88585b502dc8fefdb02d2d781e701d0eff69d66000601db01de99fb1fd2f2f112bcccf30b000501db01c2d9c702b9d88f73dedb68c88521ca951f97af1492f309949d069ea30386df1f000601db01e91f8d240b9506001a01db01f4010200000501052704600649070703010c12000703a30114e702000b9928cd09861bc0fe8eb6fd10c0cbd5bacb0be4ff98bc9107c0a2b2bdc505c0999cbe9903f6ffddbedb02c08bbbbf9701c086f0bfc164ccdfbfdf2ddd88bff11bb7ebbff70992cebffd0897a5e7c507faf18ab902dd8ccd9702d3d0ae9301d1bae1c10186e4eeb943f6bcb71fde9ea512c39c8f78000501c601c4a8f303000501c601889768c88521d6991f97af149a8f0997c1069ea30387eb17000501c60137fd1f8d240b9907001a01c601e601000504db01d302000b9f28d309861bcfdd92c19b10c9b7f1c0dd0beba7f5d2e707c4a585869305c392d0c09f03f98da79bcd02c1b781d7b101c0ede7b4b76582d4d2a92df5c9b1871bc6c5d0d10997c1f09b089bd78c9307ff9391ff02dec7d9b102d586b0d501d2ab82b75fcdde993ef3ab811fef9fb372000901d501c6dff502b9d88f74c6b168c88521e89f1f97af14a4f9099cb7069ea30389bd1f000601d5019b1f8d240b9f06001a01d501d2010200002e0418080f0117011a0a0a0101010e14000a04c4010ba728db09861be3b197f9c310d59dc1c8f50bf3de9cc6af07c9d39de6fb05c789eb98a702c39bdfa2a901c1f785faff65cac695e12e969ff2cf1bda9391c9099e86b0c308a1c3bcfb0884eb9c8702e0c194a902d6f989ad01d3c0d8ff6091e2d161000501c00185f69b03000901c001c9fecd03000501c00199a968c8852280a71f97af14b3b109a2ff069ea3038bd517000601c001c31f8d230ba706001a01c001b70101000014ab02000bab28df09861bed9b9ad5d710db90a9cd810bf7f9b0809307ccaaaa97af05c985b8c4ab02c48e8e87e501c2bbd59ea365eebef7bd2ea6cb93b31be3f9f28509a1a8d0d708a4b9d5af0887d7a18b02e1bdf1e502d7f2b5d901d48bc4a360b3e4ed6a000501c00191a1cf03000901c001cbcdf903000501c001c2e568c885228cab1f97af14bacd09a6a3069ea3038ce117000601c001d71f8d230bab06001a01c001aa0102000014a502000bad28e109861bf2909c83e110de89ddcf870bfa86f9dd8507cdd5f0afc905ca839f9aad02c4c7a5bac301c2ddfceff56680bba8ab2eaee0e3e51be8eda2a309a2f9e0e108a5f4e1c908898da3cd02e1fca0c302d8af8bef01d4b0f9f560c4e5fb3ef3ab812096f7a91193e8e908fe98b704ccb5cf02b9d88f75d7c368c8852292ad1f97af14be9b09a7f5069ea3038da701d9db728538e11f8d230bad0aaf0a8b0983038101e701a5694d372321150f0b070503011314a4010201c300210101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1327,2,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 229 0x10830200050601f30100051f01ef021a191c1904141c180309020205040e050fed1400052701e10100050601d70100052101cf020601190f08151506191305021102030110050fcd1600055101c70100050601bf0100050601a90100051e01a1020d072b04012706021d041c010207010210050200000f9d19000506019b020100000f8d020206010107220d011701773d0401070110050f8b020300000f812200051f01f502100503141c1512040417130711080e050ef3020300000eeb1a00050601db020100000ecd022c170104140b0a03240507190c050ecb02031a00450101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1327,2,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block38 (.nil))
      36 261 0x11f50200052101e30202180117011813040111041b0d0a0101100511e11600052101db0100052101bf0216061818180414181502010309060601100511bd1600054101b70100050601ad0100053b01a902030318010428041132050c0101030701100502000011a102100d030410084817010f08010c02030202041205119f0203000011953600050601910201000011870700050601f50100052101d3022a050517010e1b0402150418030f0601100510d11600051d01c90100051d01c30223015109021a02180202080d0c0510c10203000010bf18000506019b01000506019502010000109102120a070118180414140418180d08010101011205021d00450101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_06Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1327,2,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block39 (.nil))
      36 271 0x14bb021d61020116050711020a040701010e0514b90203000014af1b00050601a902010000149502640c050201181818180e04050118021002020102140514932000051d01f1021301041505110712061619010e0a16010101120513ef0203000013d31e00050601cd0100050601c30100050601bd0100050601b10100050601a10201000013810700057201e302100301060e1f0219110501010e070324010503020101161900053301cf02070c0f0a182f11081403010207030508100512cd1600053301b302100201030103120a2a0211171f0e0b01100502000012a5021604320f070215020118160411020301100512a302030000129b02010000128f0201000011fd02014200450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1327,2,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block40 (.nil))
      23 307 0x178d02050113060e0a11371708050105040201100517891700051d01f10207010218070e0219110403131c030a020a01120516ef0203000016d7020f37031206070a05010115031602020b0903120502000016b30201000015e9021a0301041a13051814010228090c07020301120515e7021a0a1206171911071101040217010d0206020101140515e50205000015c302030401025e13066424230c0e0c0515c1020919151b060f01011813080b070201021005040000158f0219150119160304141107030f03040e05158b01b000053901ff021a07031818181203032902050206040101030602140502000014f902020203172708025e061103151b0d01072e00051d01f50100051d01eb0202020119012a770401020e0802180d080202120514e70203000014d7020120002d0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1327,1,true⟩],1701,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 237 0x10830200050601f30100051f01ef02140b0802031701110402010405100e050fed1400052901e10100050601d70100052301cf02240a01190b0d290502181305030a0403010412050fcd1800055301c70100050601bf0100050601a90100051e01a3020633040722040101190c0a02090b040110050200000f9d19000506019b020100000f8d023804080b2c020101010b030a17010214010212050f8b020300000f812400051f01f502100102161b140417011c130115040e050ef3020300000eeb1a00050601db020100000ecd0205040318230d6c05072903041005020210050ecb02031e00450101000100
      (by decide) ⟨850, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1327,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block42 (.nil))
      36 250 0x11f50200051f01e3021602180d010816150202330909070e0511e11400051d01db0100051d01bf021c151a0e040414150a03070f0c0511bd1200053d01b70100050601ad0100053701a9020d1807181815010101101f0a0a0610000501950111a102670a1f1808100c080404101c0a0608011005119f0203000011951d00050601930201000011870700050601f50100052301d302080e1d011816060e0401010a090518031006120510d11800051d01c90100051d01c302111704301302070f16090e090c0510c10203000010bf18000506019b010005060195020100001091020b01190827010b250b0c0109040c0e05021900450101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1327,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block43 (.nil))
      36 265 0x14bd020406161b0d7508151a05040e08010e0514b90203000014af1b00050601a9020100001495020c08040101180a0b0318110717011802080f120514931e00051901f1020c0d02011c3018101d020b0806010e0513ef0203000013d31a00050601cd0100050601c30100050601bd0100050601b10100050601a10201000013810700057201e3020d2514150303010c0c18020701070701101300053901cf020b0f02300b0d150219140303080803010201120512cd1800053701b302170b020c17010d1b01040201181802070a020301140502000012a5021b17020b080401111806190c0c021502100512a302030000129d02010000128f0201000011fd02014600450101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1327,1,false⟩],1329,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block44 (.nil))
      23 336 0x178f020311052c640c0b021918110601010e05178d0211012f07181104010220050308090f01100517890205000016f302070d03081206181501020f091802080f100516ef0203000016d702150601121706013018160407010f0e0502000016b30201000015e9021601181a29041b110104040f01050101100515e702153b0a0e1202031204031809010c0201100515e50205000015c3020c190b1808045e1005051a180a0f0e0515c1020e261701180d0202140b17030709040101011205040000158f021d010c0c1a2d020116110909010608011005158b02030000158102600c020d054b02014018050318010e0514ff02070202010101111d0410641510350801100504000014f9020d09140617010a2102031107170a0c010102120514f502a100051e01eb020701040218018c1501060d05061602090c0103120514e70203000014d7020121002d0101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block46 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1329,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1291component_06Block32 hcut04) (.cons rankEight1155Head1291component_06Block28 (.cons rankEight1155Head1291component_06Block27 (.cons rankEight1155Head1291component_06Block31 (.nil)))))
      21 292 0x901c0010b02191416065e140501150d17100e0f000a01c2014e5c29091901021103030a0b001001ca010e05071818160c180d01180e02090e0f001001c6011301040216020a0b021911340d07040102011213000a01c2010711041b0c0a02750307101917020e0513f70215091616110404023109010803040e22002501bc0115d90201000015c1020e03151c1e18120604120202090c0101100515bd0203000015a1021505020e0a1503121b021009170d060501011205159f3a00051b01dd0201000014bb0203501819070f0f0606010a0514b902030000148b0201000013ff02040130020e08026b03080a360a010e0513fd0203000013f90203031e061f1c0118151c0a0513f7021e36260422170906030201010c0513f502055d00270101000100
      (by decide) ⟨664, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1321,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 1917 0xfe302000dcd2afb098613fb86e698b10989b1d1adff06d3d7ccddbb038390c5e4d501e8a3c3bcb379d5d48dad37a6f7d7c32197ae9af50b87e4dea709f2d28bff09d5f08ded03a69baed5039cd084cf50000601b901938cdd03001a01b901afd5688bc328f4cd08000701b901949502001101b901cd01001a01b901e201000901b901db02000dd32b8109861483edf2fbef098db1fa89e106d6cfa6a9a50384bba8d8cb01e989fee8ad7a8baa85f337bfaab19d21a5ffeaab0b8cd5a3b909f780ebe109da9295b303a7d5cecb039e8687914f000601b901c5f2c303001901b9018cedcb688bc32986d309000701b901998b02001101b901d301001a01b901da01000902ee01d302000dd92b870986148cd4ffdfad0991b2a2e5c306d9c6fff58f0385e68bccc101e9f0ba94a77ac0fffeb937d7dd8af721b4d1b9e10b91c5e8cb09fbafcbc309deb49cf903a98feec1039fbc89d34f000501b50173f8d8a904001a01b501abc1688bc32998d908000701b5019e8102001101b501d901001a01b501d201000502e801cb02000ddf2b8d09861495bc8cc2eb0995b2cbc1a506dcbed9c0f9038790eec0b701ead6f5c0a17af6d5f6ff37f08fe4d121c3a389970b96b6addd09ffdeaba509e2d6a4bf03aaca8eb703a0f28c954f000501b30174abbe8f04001901b3018de9b7688bc329aadf09000701b301a2f702000f01b301210ddf03001a01b301ca0100080cb2010fb502000df12b9f098609a1b3c5d4cb06e5a5e6a4b7038b91979c9901ed8aa7c48f7c97d7e0d138b9a7f1df21ef97f7b90ba587fd930a8ceacacb09efbcbb9103aef8ee9903a59493db4a000601af01c3efc103001a01af01a399688bc329e0f108000701af01b1d902001101af01f101001a01af01b401000501af01ad02000df72ba5098609a5b3eeb0ad06e89dbff0a1038cbbfa908f01edf0e2f0897ccdadd99738d1dacbb921fde9c6ef0ba9f8c2a50a9199aaad09f3dec2d703b0b38e8f03a6ca969d49000501af0175f6d5a704001901af018fe18f688bc329f2f709000701af01b6cf02001101af01f701001a01af01ac010200000fa902000dfb2ba9098609a889b4989906ea97fbcdbd038dade6ddb301eeb58ab8857cf191d49b38e1fcb1f52287cad1930bad98f0b10a948dea9909f6cac7db03b1afa3b303a7c3c2c94f000601ac0198c3eb03001a01ac018ab3688bc329fefb08000701ac01b9f302001101ac01fb01001a01ac01a801000505d7010dfd2bab098609a9b4978c8f06eb9599bc8b038de6dd848501eed79e9c837d8383d1dd38ea8da593228cbb96a50baee987b70a95c88a8f09f880ca9d03b1edae8503a88098df46000501ac0176a9bb8d04001901ac01909f85688bc32a84fd09000701ac01bbc502001001ac010dfd02001a01ac01a501010000000e892bb7098609b1b4e8c3d306f184ccd3df0390bca2ebf101f0a494f3f77deeafc2e9399af2d8c722a9deb5910bb8ca91db0a9ea5c9d30a80c4d9a903b4e1edf103aaec9de301bbece5f5778f86d93ecef7a759000501d60189f1ff03000d01d601919af1688bc32aa98909000701d601c5b102000f01d601200e8903001a01d60197010100001316190629012c020609020702020e0000000c041a16071310072a0205041101020110280005010106059f010000000e932bc1098606f5f6e1fce50392d8f2ad8b01f1cef7e7ed7ec7e9b6b339c3c798dd22c2918eeb0bc0db84f90aa5c8e9a10a87d2e5f303b798a38b03ad9bccd101bc9cd89777e3db833edef2dd50000501a9018e9fa503000e01a901828b688bc32ac79308000701a901cdcb02001101a9019301001901a9010f8b02000502cf01ff02000e9f2bcd098606fbe69594b90395aeb894f701f39beebfe17fb395a7bf39f4accc9122dfb4add70bcabc8f9d0aaea6a8e50a9096f4ff03ba8ce2f703b087d1d501bdbcaab378c9a6cf3f948e4f000603e6019ce0f903000d01a60192fdf7688bc32aeb9f09000701a601d7b702001101a6019f01001a01a601fe01020000000ea72bd5098606ffdb8ccef103979291afbf01f4a4bdcfd97ffadd9dc73a94f0998922f2f6c29f0bd0fcebb50ab48fa8bd0a95eeff8703bc858dbf03b1faaaad01bea6e19b798d83d73fb7cb8953000501a401a6b7b103000d01a40193d0bf688bc32b83a709000701a401ddff02000f01a4011f0ea703001a01a401f5010100000ee502000eb72be50986039ad9c3e4cf01f6b5dbefc9018189ed89d73ad5f7b2f92399faebaf0bddfea3e50abfe1a7ed0aa19f939703bff5e2cf03b5dfdbdd01bffbceeb7a94bde73ffec4f9510005019c01b9e4a103000d019c0194f5cf688bc32bb3b71f85a912cfff0beb8f069ad502e99b01d8dd1b0006019c011e0eb703001a019c01e4010009019c01d702000ec52bf309860182878af8a53b8eedd9cb23bc8ecfad0be9afc58f0ac9f987a70aab99a4e503c3a8ad8d03b988b6f701c1b5eee17b8b80d53f819a911cbb93a911cadbc308f8fee10488b9cf02b8a2c90196868d688bc32bddc51f85a912def90bf6cd069fd302e99b01da8b71c333cd1efb1c0ec50aa90a8b0983038101e701a5694d372321150f0b07050301130ed601020000010700810ed102280d0201100d031f0c060a050ecf020301ae003b0101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_06Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1321,1,true⟩],1627,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block47 (.nil))
      27 2177 0x119502000cdb2a8909861f8bcac0afd112d3dff3b69708bdabcbdeb9069bf5a6bcdd02e9e3eeca9301d988dbf9a571d9f39afb33d7b4af951f819fb5f30aab8abcd1099fd9f0b90984e8febb038ac8d0930381cdd4e901ecdee3a55b000a04ca01efaa9903000901d2018ff3df03000601d201979372d991269ddb1f85a916f89d0e000810e101f101000601d201c71efb220cdb06001a01d20194010200000404052c761812081811050101120009099501118302000ce52a9309861fa485aafcef12e2b6b3b1a908c481baa28706a0e7bbe5e302ec80be8bad01dab3beed9b72b3ad8ec5348088efab1f99d28fcd0ab39bafef09a6fd9087098bf78b85038cff85ad0383fd83d701ee99839b5b000a01bc018bc6a703000901bc0193f7e103000501bc0183fead73b3af26bbe51f85a9178aa30f000701bc01bfcf02000501bc013ff91efb220ce507001901bc01118202000501bc01e102000cf92aa709861fd4fb8097ab12ffe3b3a7cd08d1ad97a9a306aacbe6b7ef02f0b9dd8de101dd8984d58773e6a0f5d934d1b1efd71fcab7c3810ac3bd96ab09b5c3cfa3099a93a4990391ebefe10388dbe1b301f18dc3875a000a068701c3fec303000901bc019bffe503000501bc0185cce174e7eb26f7f91f85a917aeaf0f000701bc01ab9902000b01bc01f901001a01bc01e00102000010d702000cff2aad09861fe3d1c092bd1388cac08b8b08d5adc0858506adc3c083d902f1e4c081d701ddefc08181749bf6ee9f34e9e4c9b11fd98992b70ac8addbbd09b9f2af85099eb5abdf0393a68fd7038a91e3f501f1fda38160000a01bd01eaabff03000901bd019eb5b303000601bd018ad7759dfd2789ff1f85a917b9990e000701bd01acdf02000a01bd010cff02001a01bd01d60102000001070081000d832ab109861fedb5eae4c9138eb9f3a2df08d88385ecf106afbdfbe0f502f2d6accefb01deb3e7c8fd74bfdae9a334fa86afed1fe2ea9cdb0acbce89c909bce6eef109a1a1b0e30394a2a4fb038b8b90a101f2c7e2fd61000a01bc01f5b08303000a01bc0183e702000601bc01b3fb75c2892796831f85a917c0b50e000701bc01ade302000b01bc018301001a01bc01cf0101000010cd02000d852ab309861ff2a8808dcf1391b1cceec908d9ade8e0e706b0bb99cfc302f38fa2f5cd01ded5fbacfb74d1cce6e5358297a38b1fe7dae1ed0acd9ea0cf09bea18ee709a2d7b3a50394e0afcd038bc7e6b701f2ed82fb60000a06b801faf28503000901d201a0eb8103000501d20186c8cd75d48f279c851f85a917c4830f000701d201aea502000901d201220d8503001a01d201cc010200000303070005010101180b04090414720319260c01140e000801cc01a702000d9d2acb098613b4cdfffcc108e9af8bcfef06bc99fffeeb02f8baaec5a501e1efe8dce376a8a4c8fd35e3e289f320a2a19fc50ae0e0b59709cfdc8def09b3dfd1bd039ac9afa503919ff0bf01f6ac82e354000a01cc01bd8a9d03000901cc01aac1b903000601cc01c0a577acd727e49d1f85a917efab0e000701cc01b4bd02000b01cc019d01001a01cc01a6010200000d04011404181503271f020c0c12000907e00110a102000da12acf098613babdb3949508ec84d1b7db06be94bbdc8702f9ac9b92c901e2b490a4df76cc88c48135f483f0af20ac82a9e90ae480e3a309d2d0cddb09b6cbd6c1039bc5c4c90392999ceb01f6f6c2df55000a01b301c88ea103000a01b3018fed02000601b301e9c977d0e327f0a11f85a917f6c70e000701b301b5c102000b01b301a101001a01b301a001020000000da32ad1098613bdb58cdfff08edafb4abd106bf91d9cad502f9e591b99b01e2d6a488dd76ddfac1c335fc94e3cd20b0f2eefb0ae5d0faa909d48aedd109b881d983039c83cf9b0392d5f38101f79be2dd57000901e70124cdd0a304000901e701acf78703000501e70188fe9b77e2e927f6a31f85a917fa950f000701e701b68302000b01e701a301001a01e7019d01010000020d04051411010501181601011816020f030106140000000e19061404060c061502012b0b06040305011230000b04c501ad2adb098613cc8bccdb9108f485a2ef9f06c483eef3db02fc81e0fab501e48186fcd377b7b4b58d36a4e9a3e320c9a5c8d50aede1edc709dbae8d9f09bf8fe5cd039eba84b5039585a1ef01f8d682d350000a01b301c392d503000901b301b0fb8903000501b30189e5b578bd872894ad1f85a9188c9b0f000701b301b8cd02000b01b301ad01001901b301108f02000601b301b92ae7098613ddd9e6a28d08fc85f4a6e306c9f3a28baf02fed7a6e2a101e5cdfdd4c778a2e0a69936d5ced79720e6c8e7c10af7c2f7eb09e48bcce309c7d3f4d903a1aec4a10397f1a6f301fab5c2c750000a01b301e389c103000901b301b5e6a503000601b301e1a179a9ab28b8b91f85a918a1ef0e000701b301bbd902000b01b301b901001a01b301fd0100050391010dbb2ae9098613e0d1bfedf708fdb0d79ad906caf0bff9fd02ff909d88f301e5f091b8c578b4d2a3db36dddfcab520ebb9acd30af9938ef109e5c5ecd909c989f79b03a1eccef30398adfd8901fadae2c5018696edaf56000501de01e8b2d303000801de0105b6cdbf04000501de018af5f379bbb128bebb1f85a918a5bd0d8097069ad503bc17000c01de01bb01001a01de01fb01010000140b2f0513170501110818040e01050110000000010103021811077d3a01070712010e28000a01b9010dc52af3098613efa7ffe989098486c5dea706cfe2d5a3830381acecca8d01e79af4acbb798e8c97a53786b48acb2183ec86ad0b81a4828f09ece98ca709d09883e503a4a3848d039addabf701f6b880e172cfafd53ecef7a7239aa4d71189f1ff08f8fee10488b9cf02b8a2c9018bdd8d688bc328dcc51f85a912cfff0b8dcd069ad502e99b01d8dd71c333cd1efb210dc50aa90a8b0983038101e701a5694d372321150f0b07050301130fed010101af002d0101000100
      (by decide) ⟨813, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1321,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block48 (.nil))
      29 2255 0x21d14041312041b110601070509030f00051401660d0a131701181815030b0c0105130110000c1295019129bf09861dd6caabc0f311e79380c0c5088bfd809dab05f7dbd5c09702d9a9d5b4b901cf998085ef6cc3f9f6f131aac387bf1dccdbb7d909eef3e7f308e9eed3ab08d09aa1b102f8cfc6b902f088e0bb01e1fcc3ef66dbc1e15a000501e7019ec0cb03000901e701f2899d03000501e7019bb96dbdb324bf911f85a915f2d70e000701e701a8d302000601e701d51efb220c9106001a01e701ab010100000501101a04060e301812050e0104010610000000031a0317012d010101061213010412030202122c000b10ae019729c509861de5a0ebbc8511effa8da483088ffda8f98d05fad3af8c8102dad4b8a8af01cfffbbb1e96cf9cfefb731c2f5e1991ddbad878f09f3e4ad8508ee9db38d08d4bca8f702fa89e6af02f1bee2fd01e2eca3e9678ea7c75a000501ba01afb7ed03000901ba01f4beeb02b8a2c97dd9af6df3c524d1971f85a915fdc116000701ba01aaa502000501ba013cf31efb220c9707001a01ba019d01010000128d02000c9f29cd09861df8e9c0e09d11fbd8f3d3ab0895a8b4c8e505fec8a6c6b902dcb891c2f701d1888ac1e16dc197e5bf31e3b9ae911deeef9bd709faa5899d08f486b2e508da94b2ff02fc8290f702f3b1bbd501e481a3e167d284cf64000501bb01c681c503000901bb01f7dbd303000501bb01abf76ebbdd24e99f1f85a9168bf90e000701bb01acbd02000601bb019b1efb220c9f06001a01bb018c01000a0bd401a329d109861e82cdebb2a91281c8a6eaff0897fdfab0d10680c2e2a3d502dda9fe909b01d1ccb289dd6de4fbe0c331f3db94cd1df8d0a5fb09fdc5b7a908f6faf2d108dd80b88302fcfea69b02f4aae88101e4cbe3dd67f3f3935a000501ba01d1a6b103000901ba01f9aa8702b8a2c97ed59b6edfe924f5a31f85a916939516000701ba01adc902000601ba01af1efb220ca306001901ba01128302000505e501f302000cab29d909861e9696c0d6c1128da78d9aa7089da98680a90684b7d9de8d02df8dd7aae301d2d58199d56eacc3d6cb32949ee1c51e8c92bac30a848693c108fce3f2a908e2d8c28b02fef6d0e302f69dc0d901e5e0e3d568b7d09b5e000501ba01e7f08903000901ba01fcc6ef03000501ba01a7e36fa881258dab1f85a916a1cd0e000701ba01afe102000601ba01d71efb220cab06001a01ba01f201000505e701eb02000caf29dd09861e9ffaeba8cd129396c0b1fb089ffecbe8950686b295bba902dfffc3f88701d399a8e1d16ed0a7d1cf32a4c0c8811e95f3c4e70a87a6c1cd08ffd8b29508e5c4c78f02fff2e68702f796ed8501e6aba3d168d9bedf3ecef7a722f394f566000801b70104fe95a302b8a2c97fd1876fcc8d2599af1f85a916a8e917000701b801b0ed02000501b8013deb1efb220caf07001a01b801ea01020000000cbd29eb09861ec29a80c7f712a7dcb3c4e108a9aa8093cf068d9ee6c1cb02e38e8086c501d588b39dc36fcdc5c09d32ddb6eed31eb887a8e50a92d7e2f70989f091cf08efbed8dd0383a5b0c502fabfc89f01e8b083c369d081cd61000501b9019ad5ef03000901b90183e7d903000501b90180e1c570cab725c3bd1f85a916c28b0f000701b901b4d702000601b901b11efb220cbd06001a01b901cd010005098f010cc129ef09861ecbfeab9a8312adcbe6dcb508abffc5fbbb068f99a29ee702e3ffecd3e901d5ccdae5bf6ff1a9bba132edd8d58f1ec1e8b3890a95f89183098ce4d1bb08f2aadde10384a1c5e902fbb8f4cb01e8fac3bf57000a01bc01a5fadb03000901bc0185b68d03000601bc018ae970eec325cfc11f85a916c9a70e000701bc01b5e302000601bc01c51efb220cc106001a01bc01c50101000011bb02000cc729f509861edad4eb959512b6b2f3bff308afffeed79d069290fbead102e5aacfc7df01d6b39691b970a6ffb3e733868baee91ed0ba82bf0a9ae8d695099193b19d08f6cce5a70385dbe5df02fceef78d01e9eaa3b960000a01bc01b6f1fd03000901bc0187ebdb03000601bc01c8df71a4d525e1c71f85a916d4910e000801bc01b501000601bc01e31efb220cc706001a01bc01ba01000501bc01b702000cc929f709861edfc780be9b12b9aacd8bdd08b1aad1cb9306938e99d99f02e5e3c5eeb101d6d5a9f5b770b8f1b1a9338e9ca2871ed5aac7d10a9cb8ed9b0992cdd19308f882e7e9038699f0b102fdabcda301ea8fc3b75a000a01bc01bcc4b303000901bc0188d2f503000501bc0181ddb171b6db25e7c91f85a916d7df0f000701bc01b7fb02000501bc013eed1efb220cc907001a01bc01b60102000011af02000ccd29fb09861ee9abab90a712bf9a80a3b108b48097b2ff069588d5b6bb02e6d5b2bbd501d799d1bdb370dcd5acad339ebe88c31edf8bd1f50a9fd99ba70995c290ff08faeeeced03879685d502fea4f9cf01eada83b360000a01bd01c7e99f03000901bd018aa1a903000601bd0186d571dae725f3cd1f85a916defb0e000701bd01b98702000601bd01811efb220ccd06001a01bd01ae0102000001070081000cd32a8109861ef881eb8bb912c8818d86ef08b880c08ee1069880af82a502e88095afcb01d8808ce9ad7192aba4f333b6f0e29d1eeddda1ab0aa4c9e0b90999f0f0e108ff90f4b30388d0a5cb02ffdafc9101ebc9e3ad61000a01e501d8e0c103000901e5018cd6f703000601e501c4cb7290f92685d31f85a916e9e50e000701e501bad902000601e5019f1efb220cd306001a01e501a3010100000c0503180e22160d0d150303090d0e000000110e1d2d1701021504100701050e01051028000a01c0010cd52a8309861efcf480b4bf12caf8e6d2d908b9aba382d70698fdccf0f302e8b98bd69d01d8a2a0cdab71a49da2b533bf81d5bb1ef2cde6bd0aa699f7bf099bab90d70980c6f6f503898eb09d038097d2a701ebef83ab018696edaf3ecef7a723deb2f71189f1ff08f8fee1058dbe9102b8a2c90182d99d72a2ff268bd51f85a916edb30d8097069ad503bb9f01d8dd71c33fa91efb220cd50aa90a8b0983038101e701a5694d372321150f0b0705030113119f010101b600330101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1321,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block49 (.nil))
      29 2479 0xf02030510020105260a18300c0903011011000b10d001ad28db09861be1fe81bcc710d4b280f1910bf391b7bec307c9a2aef99f05c6e680a5db02c38bbaa8b501c1eda2fed365c5b6f38d2e93f685e31bd8e0b6d5099dcae7c708a18e979f08898da3cd02e0afb2b502d8af8bef01d3b684d3608cf6bd60000501c00184a7bf03000901c001c9e18903000501c00193b5688bc32292ad1f85a914be9b09a7f5069ad5038da717000601c001e11efb230bad06001a01c001bb0101000014a902000bb328e109861bf0d4c1b7d910dd998dd4cf0bf9b6c0cedd07cda2d7d58105c9ddd9f1c502c4b69d9cab01c2d3deaacd65fb8cebd32eaca8dfbd1be7b2868b09a2bbacd908a5bcf781088dafab9302e1e9d2ab02d9e58eb101d4a5e4cd60bfdca36a000501bd01959ee103000901bd01cc96d702b8a2c975d1ab688bc322a4b31f85a914c98509aceb069ad5038ef91f000501bd0138ff1efb230bb307001a01bd01a801000607b701bf28ed09861c8e81c1adfd10eee7a79bcb0c8680d2ef9107d5a3a98cc505cfcd8d899902c78be3849701c4a0d582c166e6b8dcdf2edd8e92f11c84d5a4f709ac9cb6fd08ae9ab6c50895f3ba9f02e4de929702dcd193b501d685a4c161a5a7ef60000501bd01b78da503000901bd01d181f302b8a2c976cd97688bc322c8bf1f85a914ded909b6d7069ad503929d1f000601bd01bb1efb230bbf06001901bd01148302000601bd01c928f709861ca6bcabfb9b10fdbde796dd0c90beb7b4e707dbf997d09305d4bfa2b29f02c9a8b2c5b101c5cbb7f6b767bff2d0a92f85e2d3871c9d87fed109b4adaa9b08b5bdd693089d81c6e902e794c7b102df80c2a301d7bfc4b761f9fc9960000501bd01d3a9b303000a01bd0185f502000501bd01b4b168b3db22e6c91f85a914f0df09bef1069ad50394fb17000601bd01ed1efb230bc906001a01bd01e501010000000bcb28f909861cabaec1a4a11180b5c0e2c70c92cae58fc507dda3fac48905d5bcc0a0ed02c9e1a8ec8301c5edcbdab567d1e4cdeb2f8df3c6a51ca1f8c3e309b5fdc1a108b6f7f689089eb7c9ab02e7d2d28302dfbd98b901d7e4e4b5628af3bb67000501c001d8fbe903000901c001d5ed8f03000501c001c98368c5e122eccb1f85a914f4ad09c0c3069ad50395c117000501c00139f71efb230bcb07001a01c001df01000504bd01d502000bcf28fd09861cb592ebf6ad1186a4f3fa9b0c96e3c0c58107dff9c0abf505d7b6fbfe8902cad395b9a701c6b1f3a2b167f5c8c8ef2f9e95ace11cabd9ce8709b99defad08b9ecb5f508a1a3ceaf02e8cee7a702e0b6c4e501d8afa4b162ace1ff64000501c001e4a0d503000901c001d7bbc302b8a2c977f2a768e9ed22f8cf1f85a914fbc909c3e7069ad50396cd1f000601c0018b1efb230bcf06001a01c001d401000504bd01cf02000bd128ff09861cba85819fb311899ccdc6850c98efee9fdf07e1a4a39feb05d8b499ecd702cb8c8bdff901c6d48786af6887bac6b12fa6a69fff1cb0ca939909baee86b308bba6d5eb08a2d9d0f102e98cf1f902e0f39afb01d8d4c4af62bdd9a164000501bd01e9f38b03000901bd01d8a2dd03000501bd0186f968fbf322fed11f85a914ff9709c5b9069ad503979317000601bd01951efb230bd106001a01bd01ce01000604bd01d5298309861cc3e9abf1bf118f8c80ddd90c9d88c9d59b07e3f9e987d705daaed5c9f302cbfdf8ad9d01c798aeceab68ab9ec1b52fb6c886bb1cbaab9dbd09be8eb4bf08be9b95d708a5c5d5f502ea89879d02e1ecc7a701d99f84ab62dfc7e53ecef7a720f597f768000901c001d9f19103000501c001b09d699fff238ad51f85a91586b309c8dd069ad503989f17000601c001a91efb230bd506001a01c001c30101000013b302000bdb298909861cd2bfebecd11197f38dc1970ca3add2e5b507e7fa91e3b905dda6af95dd02cda8dba19301c7fee9faa568e0f4b9fb2fcefae0951cc8fcecf309c2fef9d108c2c9f5b908a9e7ddbb02ebc3a79302e3a2c9e901da8ee4a56392adcb6a000501c001868f9903000901c001dca6df02b8a2c978ee9369d691239cdb1f85a915919d09cdd3069ad50399f11f000501c0013ac71efb230bdb07001a01c001b201020000139302000be7299509861cefecebe2f511a9c1a788930caff7e585e907effae39afd05e395e2adb102cffea188ff01c9cbe0d29969cca0ab872fffe093c91ce6a08bdf09cce083f508cba7b4fd08b2abecc702eeb7e6ff02e68eceed01dbeea49963f7f9976a000501b701a7fddd03000901b701e191fb02b8a2c979e9ff6ac2b523c0e71f85a915a6f109d7bf069ad5039d951f000601b701831efb230be706001901b701139202000506be010bf329a109861d8d99ebd99911bb8fc0cf8f07f7fbb4d2c105e98595c58502d2d3e6f0eb01cb98d7aa8d6ab7cc9c9330b0c5c6fd1d83c3aacb09d6c18e9908d484f4c108baeffbd302f1aca6eb02e8fad3f101ddcde48d64ddc4e35b000501df01c9eca103000901df01e5fd9702b8a2c97ae5eb6baed923e4f31f85a915bcc509e1ab069ad503a0b91f000601df01bf1efb220bf306001a01df01f3010100001d1201010e1a030401340801040403011000000004230e291f15021603010a24000a04e6010bfb29a909861da0e2c0fdb111c6eea6feb707fda6c0a29905ecfa8cffbd02d4b7c08bb301cca1a6ba856aff94929b30d18993f51d9785bf9309dd81eab108d9edf49908c0c885db02f3a4d1b302eaedacc901dee2e48565a1a1eb3ecef7a721e0b5f963000901d401e999ff02b8a2c97bb8b36bf6f123fcfb1f85a915cafd16000701d401a2d102000501d4013be71efb220bfb07001a01d401df0101000010070d0c0f06020118170102020d0202030117000901d401c302000c8729b509861dbe8fc0f3d511d8bcc0c5b30885a791d9dd05f2e9c0979102d78d85f39f01cdee9d91f96beac083a73181eec7a91db4a8ddff09e6e2f4d508e2cbb3dd08c98c94e702f699919f02edd9b1cd01e0c2a3f96686edb75e000501d40182a4bd03000901d401ee859b03000501d401b49f6ce39524a1871f85a915e0d10e000701d401a5f502000601d401a31efb220c8706001a01d401c2010200001c0503180e0801012f0129090a05020301021218000701bf0112b502000c8d29bb09861dcce680eee711e1a3cda8f10889a7bab5bf05f5e199e2fb02d8b7e8e79501ced4d8bdf36ca095fbed319aa1a1831dc2faadb509ebd3b9e708e6fa93bf08cdae9cad02f7d3b19502ef8fb48f01e1b283f366b9d39d3ecef7a722939bdf1189f1ff08f8fee104f0bae902b8a2c97cf2956d99a724b38d1f85a915ebbb0d8097069ad503a7c701d8dd71c33cc11efb220c8d0aa90a8b0983038101e701a5694d372321150f0b070503011312b4010201b800330101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1321,1,true⟩],1369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block50 (.nil))
      23 2298 0x1a35011c1305121a0906020c0c00080ef20116ef020004000601d9011a9ea7acd2d70fdefe8198810b9fa39391930793f3badcaf059fd4d5ddab03dfe186b0b124000601b501029fedb783b706000601af010182ebf68d9906000501a9013d87d99fe105006501a401270add03001a038d01ee010bbf024edaf685f8850add288b098602b1a6be9ee501b7978bdfa35ff9e7d6bd2bced284b31a95cae98508dcc3cdd707e6f49aaf07d09cbefd02ccfc88e502c5b494ff01c7e485a35ae7d3ed42cc81e11ea2c6cf1294ddc95a000504ff01a9c0f902b8a2c96ed9e5688bc320a1dd1f85a913adeb08e6a506b9f902f7b701e1a171c335d11efb1e0add2b001a038e01b7010400000006000601ee011ab1f081f6ef0feadce7c7a90ba7d4c9fc8b07999ec6ac8705a3c9cd97e303e2c6edfed924000601ca0102a1c48ee5cf06000601c4010183cdc0f48106000501be013db59ea58905001901b901050392010a01b401050392010601af01c4b0f5810400050392013e01a5012b01001b01a50116cb010ba7024f95d085e4cd0ae52893098602b38a97b9ad01b89fdaef9b60c1afccc52bef95d1ab1aa98cfdcd08e384a9ef07ecdd9a8707d5f4c98502cef4b3ad02c7a6edd701c8f9859b4b000603de01fdd7891eb990a712a2a3b109acffbd04acdde102c6ba856facad6ce8d720b9e51f85a913bca30d809706bee102f9cf01e2c971c335f91efb1e0ae53b001901f1010ba50103000001070081000af728a509861addf3c1e8a51085928df1e30bbac3e5acd907a59fc0bfad05acb0d9fba103e8ebf78ef302b78ac0958f02a5a794a2c501bad38cf3890185a9899bab61e2b1b6973e9bd9d1832cb8addeb91ad581ebef08f1d5f9a507f9e9b9ad07e2dadfd707ab9ffdc902d3a3938f02cbc8f59d02b98ad4c301cbc8a58901c6f8c6ab01bbece5f50191b3d1ab5cc3e2a742a897b91eebf68d128afae101a8000501ed01b3fecb02b8a2c970e68f688bc320eff71f85a913dce10d809706c9cb02fec501e5c371c336d31efb2c0af72b001a01ed01ff010b81020200001a0a1219040118130202190a050b16011019000b06ef018128af09861af6aeacb5c31093e8cdecf50bc581c9f2af07abf5af82fb05b1a2efa4a703ecab98d0e502b9a78fd6a902a7b3c1fda301bbfdefe6ff0186a386dbed62bbeba9e12ce1829ecf1aedb4c5c908f9e6ecc308818cd8fb07e9e8eca102d5d9c8a902cdf8a48b01cd82c4ff6e000501ca0142e4edcf1f88929b129bc0e70c000501ca01b882cd02b8a2c971cda9688bc3218e811f85a913eee70983e9069ad50381a31f000601ca01851efb260b8106001a01ca01d701010000000b8f28bd09861b98cdc1d4ed10a8aec0ffdb0bd3d889edc107b5a0e3aeb505b88fc0aac903f19dadf9eb02bcb5cbe4e702aaab9bc98d01bdecfaa2f163b98998af2d99f8c5a11b8fc8a9c70985988ded088ba4b8b507f3e2fdef02d98c92e702d1a0ffa501cf87a4f1018696edaf43b9e6a11fafd39512b2d6890180000501da01bdd58302b8a2c972dde7688bc321b88f1f85a9148889098fa7069ad503858d1f000601da01cb1efb250b8f06001a01da01a3010005039d010f1d120a6e092b1a0509000a03c101159502000b9328c109861ba2b1eca6f910ae9df497af0bd7f0e5a2fd07b7f6a996a105ba89fc87e503f2d0a1e0ff02bda7b8b28b01beb1a1eaed63dced93b32daa9aabdd1b99a9b3eb0988b8bbf9088e98f8a107f6cf82f302da88a88b02d29aabd101cfd1e4ed5eb0e8836b000501c301baf88103000901c301bfa3b703000501c301878b688bc321c4931f85a9148fa50992cb11000501c3019901000601c301df1efb240b9306001a01c301940100060584019528c309861ba7a481cfff10b195cde3990bd9fd92fddb07b9a18c8a9705bb8799f6b303f3a9dbd4c902bde0aed8dd01bed3b5ceeb63eedf90f52db2ab9efb1b9e99f8fd098a88d2ff088fd3989707f88585b502dac6b2dd02d2d781e701cff784eb5ec1dfa566000501fb01c0cab703000901fb01c08ad103000501fb019bdd688bc321ca951f85a91492f309949d069ad50386df17000601fb01e91efb240b9506001901fb01158d010100000a171806180c04023e0803010c0000000f08100139160209240317020c230007120103160c0f1702130548010a0b000a068d010b9928c709861bb188aca28b10b78580faed0bde95eeb39707bbf6d1f28305bd81d5d3cf03f4dccfbbdd02bed29ba68101bf97dd96e76492c38bf92dc2cd85b71ba7fb83a1098da9818b0892c7d88307faf18ab902dbc2c88102d3d0ae9301d0c1c4e75ee3cde967000501c601cbefa303000901c601c1d98502b8a2c973c581688bc321d6991f85a9149a8f0997c1069ad50387eb1f000501c60137fd1efb240b9907001a01c601ff010005038301eb02000b9f28cd09861bbfdeec9d9d10bfec8ddeab0be4baf7c3b107bff6facde505bff9af9fb903f6e8fd96bb02bffcfe99f701bffe98c2e164c89984bf2ddaffdf911bb6ccd2d7099299c69d0896f6b7e507ff9391ff02dcfce7f702d586b0d501d1b1a4e15f96b3cf6a000501bd01dce6c503000901bd01c48ed303000501bd0182f7688bc321e89f1f85a914a4f9099cb7069ad50389bd17000601bd019b1efb240b9f06001a01bd01ea01000502fd010ba728d509861bd3a7c1c1b510cbcaf48dd30bececaeaea907c5a2869dbd05c3eea6d9f102c1e0d7b4bf01c186e7d2d9658fe0fac72dfbc3ac891bca8ee79f0998daa2b5089cdfb7bd0884eb9c8702def592bf02d6f989ad01d2c6a4d95fda90d761000501c001f3b09d03000901c001c7abbb03000501c001d5bf688bc32280a71f85a914b3b109a2ff069ad5038bd517000601c001c31efb230ba706001a01c001cf0101000014c302000bab28d909861bdd8bec93c110d1baa7a5a70bf18589e3e507c7f7cc85a905c5e8e2b78d02c2d2c481e301c1cb8f9ad565b3c4f5cb2e8be592c51bd3eff1c3099bfad0c1089fd3f7a90887d7a18b02dff1a7e302d7f2b5d901d390e4d55ffbff9b3ecef7a71ffed5891189f1ff08f8fee104c8f9ef02b8a2c974fee3688bc3228cab1f85a914bacd09a6a3069ad5038ce101d8dd71c338d71efb230bab0aa90a8b0983038101e701a5694d372321150f0b070503011314c2010201c3002b0101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1321,2,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 264 0x10810200050601fd0100051c01ef020e6203020101010e20020d0a01010e050200000fe51700054201dd0209060203011b0f0108137604031804130111030514050fdb1a00051d01d5020206020619140417651113160a0f0404010112050fd31800051b01cd0100051b01b7020b10141b1a03300412030a050fb5020300000faf1600050601ab0100050601a7010005060199020100000f8f02260a202102021b16110a0a050f8d021903160217012a040112210b0701030110050400000f812e00050601f70100050601e7020100000ed9021103180f040431180a1f07010c050ed7020300000ed3020818110204011304121f0f0d0d02050110050ed102033500450101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1321,2,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block52 (.nil))
      36 259 0x11f50200050601ed0100050601d10100050601c90100050601bd0100050601b90100050601b10100053901a70205111b17012b020101010f06020124060304120511a50203000011a3021b02052c330314040e17050402010e0502000011970201000011850215030614261308020512061605140101100511834f00052501e30100050601d90100051f01d302132117190f0106010117052903010e0510d11400051f01cf0100053a01a9020d0f2514140430050707020201010e0510a71400051b01a3020f0514081805141601161e1003010101100510a10203000010a102010000109102140a1812060907010501012c030a040405031205023800450101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1321,2,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block53 (.nil))
      36 251 0x14c70200051d01bf02010818170130080906011a170c0514bd0203000014ad0201000014871e00050601e90100050601e30100050601d70100050601d30100050601c70100050601b70201000013950700050601f7010005018001e3021a0307102029180716020d0402030102101300054801c5020213051618020f063c0404080c0512c31200051b01b70216032807020e1a050318250602020101100512b50203000012af020315041e181818080e0204090a020e2c00051a01a10211030e3505100403150418020704040106011205020000128f020100001287021001071215091316062f020e040402011005128502033800450101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1321,2,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block54 (.nil))
      27 239 0x18df021a09010e04050126070311040201160119020c080201160518db0203000017ad02010000178f02180b01460b08010303181a0c08030e05178d3c00051b01f3020e07010432290502160112070d040701100516ef0203000016d102010000168502260634031602180c040205020c0516833300051701dd020604322a06151e06080501020c0515d91200051f01a70100051f019902060205011702341102194848121f0e05159702030000159102010000158302100703302d1105041b0a04090c051581020319010a0e020c69171a0c05070e0a01100504000014ef0201000014d302015100350101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_06Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1321,1,true⟩],1711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 276 0x10810200050601fd0100052001ef021309043023081d0b0801030a02050304010112050200000fe51b00053e01dd02041f14030114040b0b0101230a070809010312050fdb1800051b01d5021417010c0c11040a1114060a0407010110050fd31600051d01cd0100051d01b702191807170d0a1304010131190c050fb5020300000faf1800050601ab0100050601a7010005060199020100000f8f020614042808590a09050101020c050f8d022014100c170b09020201181308060403010812050400000f813200050601f70100050601e7020100000ed9020f0c010c0c110303010b0d16010118181102020414050ed7020300000ed30214140411370420080103100701010e050ed102033b00450101000100
      (by decide) ⟨855, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1321,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block56 (.nil))
      36 253 0x11f50200050601ed0100050601d10100050601c90100050601bd0100050601b90100050601b10100053501a702120b011a1c1f0a022e1a01010c0511a50203000011a3020e0b13360410030d0c100a070206070110050200001197020100001185022350040d2101010105060b030c0511834700052501e30100050601d90100051f01d30219041a19151404020b0e280701010e0510d11400052501cf0100054201a9020301010101012308037a11040313052107010701140510a71a00051d01a3021902141d0b0d0b08020313051602090e0101120510a10203000010a1020100001091021f1f14171d12050504010f010c05023400450101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1321,1,true⟩],1451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block57 (.nil))
      36 246 0x14c70200051f01bf020401010112040237281b080608010e0514bd0203000014ad0201000014872000050601e90100050601e30100050601d90100050601d30100050601c70100050601b70201000013970700050601f70100057c01e3021408030118300d2019020207070302010102121500054801c702090401131b0c0c6c0d2f0b0106090e0512c31400051701b9020f1f1a0d041f2107020501010c0512b50203000012af021a050d0c14040c0408151b1a07080701102a00051401a1024e1702061911060307010b040c05020000128f0201000012870203040201030b0e121d017c2a17040e05128502033000450101000100
      (by decide) ⟨725, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block58 (.nil))
      27 245 0x18df02040e11010302012e1714061b0e090e0518db0203000017ad02010000178f0205021107305e1206340511010c05178d3200051d01f5021207021d161a301104010b05020101040201120516ef0203000016d1020100001685022f17022e020d040601220806060c0601100516833900051d01dd021901240b020114041719150201050c040301120515d91800051f01a70100051f01990207070a25012d0317010c170508010e051597020300001591020100001583020e0c10140e18110301030a0e1802080d010112051581023411072e010112041309070904030e0504000014ef0201000014d302015500350101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1319,1,true⟩],1735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 1974 0xdcd2af9098613f797d2f99f0987d0c8ceb106d2b2c6a8b50382c5c2efbb01e7f6c1dcbd79be8a85e3379c9bebad2190f78d9b0b85d2af8909f0dcd0b109d5f08ded03a5c9c5bb039cd084cf4d000501b20172fce4b304001a01b20194bb67f7ad28f4cd08000701b201949502001101b201cd01001a01b201e701000601b201d32aff098613fffd85a6c1098bd08e85ef06d5a9d78ceb0383f084d7a501e8dce99ae379f3d5cafd37b4c9e7f3219fc5f1c50b8ac1fb9709f58ac3ef09da9295b303a783c1a5039e8687914b000601b201afc0ad03001901b2018cd2a567f7ad2986d309000701b201998b02001101b201d301001a01b201df01010000000dd92b8509861488e2b7d3e3098fcfd3bdad06d8a0e7f1a103859ac6bf8f01e9c390d9897aa9a1909737ccf7e4b921ae94d5ef0b8fb1c7a509f9b8b7ad09deb49cf903a8bdbd8f039fbc89d352000501da0173e29ca704001a01da01908f67f7ad2998d908000701da019e8102001101da01d901001a01da01d70101000005010319110705121701012b1108010410000000070a50060d2f06050f050a24000a0b99010ddf2b8b09861491c7ea81850993cf98f4eb06db97f8d5d70386c588a6f901eaa9b897af7adeecd5b137e5a5e0ff21bce3ba990b94a193b309fde6aaeb09e2d6a4bf03a9f7b8f903a0f28c954c000501af017494f8a104001901af018dcdf967f7ad29aadf09000701af01a2f702000f01af01210ddf03001a01af01cf01000502db01b902000df12b9d0986099fcde99ba506e3fdab82f9038ac4cddeb701ecdcaed2a17bffcfa4ff38aeafd6d121e8cfe7970ba2eff7dd0a8af085a509efbcbb9103aea5acb703a59493db49000601ac01ad8c8f03001a01ac0187b767f7ad29e0f108000701ac01b1d902001101ac01f101001a01ac01b8010005048a010df72ba3098609a3cdaed2e306e6f4bbe7af038bef8fc6a101edc2d690c77cb59aea9938c6ddd39721f79ecbc10ba7dfc3eb0a8f9df8e309f3dec2d703afdfa8a103a6ca969d46000501af0175dfe88904001a01af01c5a167f7ad29f2f708000701af01b6cf02001101af01f701001a01af01b1010005048a01ad02000dfb2ba7098609a6a2b2a2b706e8eec6ffd3038ce0e68bbd01ee86f0ba8b7cd8f7edd538d6fca69b2280fde3dd0baaffa19f0a9291f0b709f6cac7db03b0dba5bd03a7c3c2c949000601af0181d08503001901af018feebd67f7ad29fefb09000701af01b9f302001101af01fb01001a01af01ac010005048401ab02000dfd2ba9098609a7ccf48aa106e9ebcccbe5038d99d1ae8b01eea8fdceed7ceae6afb338df8bcfdd2285edafeb0baccf8ff90a93cbeca109f880ca9d03b199a48b03a88098df49000601ac0192c48303001a01ac01838b67f7ad2a84fd08000701ac01bbc502001001ac010dfd02001a01ac01aa01020000000e892bb5098609afcbfef99d06efd9ee94d1038feed4fddf01eff5cccbb97dd5fdb9e7398fe7c8e922a38af8bf0bb6aea8950a9ca7d39d0a80c4d9a903b48d9bdf03aaec9de301bbc8b29b76f7fbf73ec2e68959000501a90186cab103000d01a90190fedf67f7ad2aa98909000701a901c5b102000f01a901200e8903001a01a9019b010100000f9102000e932bbf098606f4cb8a91ab03928aedaae501f1a08eb3a37eafa682bd39b8b498b322bbb8f5850bbebdd1d70aa3c9beaf0a87d2e5f303b6c394e503ad9bccd101bbf89b9977ccbfed3ed2deb356000501a9018af6eb03000d01a90191e5e567f7ad2ac79309000701a901cdcb02001101a9019301001a01a90190010200000f8302000e9f2bcb098606fab9abda970394dff0fab901f2ecddafef7f9abd8cf139e99091bf22d8d6bdd90bc89ce9f30aaca5a5ab0a9096f4ff03b9b78cb903b087d1d501bd97cebd78b1f7e13f87efbf56000501d60199b5d703000d01d60192e1b967f7ad2aeb9f09000701d601d7b702001101d6019f01001901d6010f82010200000501051318180f041409110a09090301100000001719110106050d76070118061204020c0601122d000a049b010ea72bd3098606feadc28adf0396c39e84f101f3f59282f77fe1f793e93a89cdb7c722ec94ee910bcedca4db0ab28d94d30a95eeff8703bbaf86f103b1faaaad01be81f0d578f5c7d93faba5c74d000501a401a38a9f03000d01a40193b3f167f7ad2b83a709000501a401b10bddff0699bb07000501a401b301000601a4011f0ea703001a01a401f9010100000ee902000eb72be30986039a89f899e101f685fba9870180f0eba1d93acac883d7239391cf810bdbdb9aab0abddcf3a30aa19f939703bf9efbe103b5dfdbdd01bfd6b58579fce7c93ff291d7510005019801b6b3af03000d01980194d8e167f7ad2bb3b71effa712ccf30beb8f0699d102e8d501d8b91b00060198011e0eb703001a019801e8010200000edb02000ec52bf109860181edf0edeb3b83b3a6a523b59ee3e30be78aa1a10ac7f2d6890aab99a4e503c2d0f28303b988b6f701c190b0ef7af393bb3f819a911cb5d1a711c7a7ad08f7a0ef0487d4e102b7e6870195e98367f7ad2bddc51effa712def90bf6cd069fd302e8d501da8b71ad33c31ef51c0ec50aa70a8b0983038101e701a5694d372321150f0b07050301130eda0102019b00062c010ed5020429480c04140f0602060a050ed10218100c070d0d13041008010201010e050ecf02050000010700812c00390101000100
      (by decide) ⟨867, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1319,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block60 (.nil))
      26 2318 0x1405011818040216080304021b15030202120201140000000f1806011b1305170130140301010e27000a14f8010cd52a8109861ef6f3d18ff112c7abe3eff708b7d9dbf8d90697e3f6cffd02e7f39ed2f301d7f8abfec5718ea39ddb33b584b0b51eeccfb6d30aa49abcf10999c6cad90980c6f6f50388c298f3038097d2a701ebc1a8c557000a01d001d7bcb903000901d0018cbfbf03000601d001bff372a2ff268bd51effa716edb30e000810d0019f01000601d001a91ef5220cd506001a01d001050c920117160313040a2401010d231a0c0d000707d501119b02000cdb2a8709861f85c7a585ff12d091969d9908bbd9a1b097069adb87b4b302e99de0badd01d8ded3bceb71c3eee2f533cdb2acfb1efb9e9afd0aa98a88ff099df4be970984e8febb0389fc94dd0381cdd4e901ecb0f2eb5b000a04b201e8b0b703000901bc018ef4d103000501bc0182fddd72d991269ddb1effa716f89d0f000810b301f101000601bc01c71ef5220cdb06001a01bc019a01020000118902000ce52a9109861f9dfdb0f5c112dee4ea93a708c2adeab7a9069fcca3b18d02ebb9f8e7e301da8995a4d5729d97abcb33f5fefcc51f93cc97c30ab199b2c109a596a9a9098bf78b85038cb28de30383fd83d701edeaeed560000a01b90184c78903000901b90192f7ef03000501b90183e4e373b3af26bbe51effa7178aa30f000701b901bfcf02000501b9013ff91ef5220ce507001901b90111880200050dc4010cf92aa509861fcee9c8d4c512fc8c91ffc308cfd6fcc5cd06a9aedbaac102eff2a9c1ef01dcde98f4a973cfe8bcf734c7989bd91fc4a890cf0ac1b885c509b3d9ffcd099a93a49903919dffef0388dbe1b301f0dee6a957000a069601bcf4ad03000901bd019afeab03000601bd01b2ef74e7eb26f7f91effa717aeaf0e000701bd01ab9902000b01bd01f901001a01bd01e50100090696010cff2aab09861fddbd9ccad31384f1c4ace508d3d6c1fd8b06aca5ec8ef702f19ceba9d901ddc4c0b2cf7485b4829134dfc6989f1fd2f6f4f90ac6a7d1d309b887f38b099eb5abdf0392d7fbd9038a91e3f501f1ceb0cf57000a01b901eaabff03000901b9019db3bd03000501b90185f0d9759dfd2789ff1effa717b9990f000701b901acdf02000a01b9010cff02001a01b901db01000603a601832aaf09861fe79fd4c487138adfe5f5d108d6abc5ccdf06ae9ff7a79b02f28ec1eef501de88dadc9374a99185cd34efe4eba31fdcd68d950ac9c7af8709bafbeadf09a1a1b0e30393d3f8f5038b8b90a101f298e29356000a01ed01f5b08303000a01ed0181c902000601ed0199f575c2892796831effa717c0b50e000701ed01ade302000b01ed018301001a01ed01d5010100000a0d17084827070101030309020101020301120000000e010403021701141b0f07024502022a000704c1010702f20100000d852ab109861fec90f0c0e1138dd6f6da8708d7d687b4c906af9cfcf3ad02f2c7ad91c301deaae7f0f574baffc7ab34f7f494e51fe1c5d9a30acb979de109bcb5e6c909a2d7b3a5039491f7c3038bc7e6b701f2bdfaf559000a05f201faf28503000901b3019fe8cf03000501b30186aec375d48f279c851effa717c4830f000701b301aea502000901b301220d8503001a01b301d101010000000d9d2ac9098613b0ecc08f8f08e7d49d92c106baf9c0858502f7f1b4b0eb01e1c485ea8d7691addc9335d9ac86fd209c80eacb0aded5ce9909cdedb4c109b3dfd1bd0399f9e6eb03919ff0bf01f5fca48d57000a01b701bd8a02000a07a801a9bd9703000601b701a5eb77acd727e49d1effa717efab0e000701b701b4bd02000b01b7019d01001a01b701ab0101030006038501000da12acd098613b6dae1d7fb08eaa9a0e29506bcf3cb9da902f8e38af68701e288a093d176b58adfcf35e9cada8120a5e082e70ae1f5abcd09d0e1ac9509b6cbd6c1039af5e4870392999ceb01f6c6d5d152000a01ce01c88ea103000a01ce018ba302000601ce01cf8777d0e327f0a11effa717f6c70e000701ce01b5c102000b01ce01a101001a01ce01a501010000152115010218090d011918060c0501011016000707930110a302000da32acf098613b9d1f2bcb108ebd3e2c9ff06bdf0d0e9bb02f99bf698d501e2aaada8b376c6f9a1ad35f1da83c320aacfcef50ae3c59aa709d29ba7ff09b881d983039bb3e2d50392d5f38101f6ebeeb355000901ba0124cdd0a304000901ba01abf2a903000501ba0188e3d577e2e927f6a31effa717fa950f000701ba01b68302000b01ba01a301001a01ba01a20102000001070081109502000dad2ad9098613c8a5c6b2bf08f2a8abd19106c2e1ece69502fbb88ec5db01e3d4ef909d77a0a1ea83369aa6d38d20c2fdcbbb0aebd4c3e909d9bd939109bf8fe5cd039de9dbdb039585a1ef01f8a5ea9d5e000a01b601bca1bb03000901b601aff5c703000501b60189cadb78bd872894ad1effa7188c9b0f000701b601b8cd02000b01b601ad01001a01b6019401020000108302000db92ae5098613d9f0ab8d8308faa7b6c08d06c8d08eaf8102fe8d9295af01e5a1be8ce9788bb8f4b736cb82cc9920e09b948f0af5b3dc8509e298fa8d09c7d3f4d903a0ddd3af0397f1a6f301fa84fee95a000a01b301dc928f03000901b301b4dfeb03000601b301c6af79a9ab28b8b91effa718a1ef0e000701b301bbd902000b01b301b901001901b301108202000502e8010dbb2ae7098613dce7bbf1b908fbd1f8a7f706c9cd93fb9302fec5fdb7fd01e5c3cba1cb789da7b69536d391f5db20e58ae09d0af783cadf09e3d2f5f709c989f79b03a19bd1fd0398adfd8901faaa97cb0185fced8156000501b501e1ba9d03000801b50105b5c6f104000501b5018adafd79bbb128bebb1effa718a5bd0d80970699bb03bc9b18000b01b501bb01001a01b501ff010100000ff302000dc52af1098613ebbb8fe7c70982a6c1af8906cebeaff7ed0380e295e58301e6ee8d89b578f6cffeeb36fbdec5a520fdb8dce30aff92f4a109eaf4e18909d09883e503a3d1cb83039addabf701f6b880e172b994bb3ec2e689239aa4d71186cab108f7a0ef0487d4e102b7e687018bc28367f7ad28dcc51effa712ccb10b8dcd0699bb02e8d501d8b371ad33c31ef5210dc50aa70a8b0983038101e701a5694d372321150f0b07050301130ff2010201b800310101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1319,1,true⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block61 (.nil))
      27 2260 0xc8d29b909861dc787e286c911ddeb87d0df0887df9adef105f4cead9af502d7f588f4fb01ceacd292fd6c8b98dfa33190dcd9ed1dbd9e82db09e9dfabc908e59fe0f108cdae9cad02f78acafb02ef8fb48f01e186acfd66a5e5f35c000501b7018cccd103000901b701efc1e702b7e6877cd9fb6d99a724b38d1effa715ebbb16000701b701a7c702000601b701c11ef5220c8d06001a01b701bb01000512c1010c9129bd09861dd0ea99fffd11e3d9a999cb088ab49eaec505f6c8b8b39902d8e6dfba9701cef0ecbcc16caef5e2df31a0fbacf11dc6fd9af709ecff88fd08e893d8c508d09aa1b102f886c89702f088e0bb01e1d0dec166c7cdef5b000501ce0197efa503000901ce01f18ff303000501ce0183976dbdb324bf911effa715f2d70e000701ce01a8d302000601ce01d51ef5220c9106001a01ce01b10101000006032d0318080d0207281a010c12000704c30112a502000c9729c309861ddfbdedf68b11ecbedbc6ed088eb3e3e68305f9bfc997cf02da91a1a28101cfd793fae76ce4c1a7f931b9a9a9b71dd5cbffa109f1eed58b08ecc1cc8308d4bca8f702f9c0c48102f1bee2fd01e2c0a8e766faa9e95f000501ba01a8e3a303000901ba01f3c58502b7e6877dc1816df3c524d1971effa715fdc116000701ba01aaa502000501ba013cf31ef5220c9707001a01ba01a401020000129302000c9f29cb09861df382dde8f311f89b9ed8c50893ddeb85ab05fdb3dfc89702dbf4ceacb901d0dfc8cdef6dabfbaef131d9e6cfbf1de98aafd909f8ae8ff308f2a9bbab08da94b2ff02fbb8beb902f3b1bbd501e3d58bef67bdf9e164000501b701bfa8cb03000901b701f6e19d03000501b70193b96ebbdd24e99f1effa7168bf90e000701b701acbd02000601b7019b1ef5220c9f06001a01b7019201000604c301a329cf09861dfce595e2a711fe89c0a1b10896b2eed4ff05ffadeae0bb02dce6a4f1d501d1a3e2f7b36dcfd8b2ad31ea85a2c31df2e9c7f509fbcdeda708f59db2ff08dd80b88302fcb4bbd502f4aae88101e49fbdb367dfe1dd5a000501d201cacb9f03000901d201f8afa902b7e6877ebcd56edfe924f5a31effa716939516000701d201adc902000601d201af1ef5220ca306001901d2011289010100001403011419100c0f0402032f0113020416000804da0111f902000cab29d709861e90aa85d58f1289e683b389089bdcf5f4a70683a281918302dec9d1fc8d01d2ac97cabb6e9792b9a5328ac2c8cb1e86a7f8ad0a828da88f08fb85a2a708e2d8c28b02feacb68d02f69dc0d901e5b4a0bb68a3b1d55f000501ba01e190c703000901ba01fbcbc103000501ba018f8d6fa881258dab1effa716a1cd0e000701ba01afe102000601ba01d71ef5220cab06001a01ba01f8010005088401f102000caf29db09861e9a8cbdcec3128fd4a4fbf5089eb1f9c3fb06859c8ca9a702dfbba8c1a901d2f0b1f3ff6ebaefbce1329ae19bcf1e908790c90a85ad85c308fdf999fb08e5c4c78f02ffa8b3a902f796ed8501e5fed1ff68c599d13ec2e68922ecb39b66000801b70104fd99cd02b7e6877fb8a96fcc8d2599af1effa716a8e917000701b801b0ed02000501b8013deb1ef5220caf07001a01b801f0010006088601bd29e909861ebca581b7b912a4969abaef08a7dbc69ae1068c87b3bea502e2c997b3cb01d4df8e85ad6fb7f588f332d3ccbe9d1eb294a5ab0a90dc8cb909888efce108efbed8dd0382daa9cb02fabfc89f01e882ffad69bbc5c35a000501e90193ecc103000901e90182eaf703000601e901c8cb70cab725c3bd1effa716c28b0e000701e901b4d702000601e901b11ef5220cbd06001a01e901d3010100002010100817010512011502012f01030b08031200000006100815181013070401011818030e082b000c01e901c129ed09861ec687b9b0ed12aa84bc83db08aab0c9eab5068e81bed6c902e3baedf8e701d5a3a8aef16fdbd28caf32e3eb91a11ebbf3bdc70a93fbe9ed098b82f4b508f2aadde10383d6a6e702fbb8f4cb01e8cdb0f156000a01e9019f8f9503000901e90184b98303000501e90180f1e770eec325cfc11effa716c9a70f000701e901b5e302000601e901c51ef5220cc106001a01e901cb0101000017012a061e090402022c050409040401010212000000070a03021b08013c0318170112030202102c000a05f5010cc729f309861ed4db8da6fb12b2e9eeb0fd08aeb08fa1f30690f8cfbaff02e4e5afe0d101d689cfed9770919dd1c932fc998de71ecac2a1f10a98ebb5fb098fb0e7f308f6cce5a7038590a2d102fceef78d01e9bcfb9757000a01c001b0839303000901c00186ee9503000601c001afd171a4d525e1c71effa716d4910e000801c001b501000601c001e31ef5220cc706001a01c001bf010100000107008111bd02000cc929f509861ed9cca9a3d512b5e0ff95b308afdad189dd0691f5d5879102e59e9b839f01d6abdd81f970a38c93a73384a8b7a91ecfb1edff0a9abba4d50990eae3dd08f882e7e90385cea19f02fdabcda301e9e293f964000a01bc01b5d4bd03000901bc0187d59b03000601bc01c49f71b6db25e7c91effa716d7df0e000701bc01b7fb02000501bc013eed1ef5220cc907001a01bc01bc0102000011b502000ccd29f909861ee3aee19d8912bbcfa0de9f08b2afd4d9b10693efe09fb502e68ff1c8bb01d6eff7abbd70c6e996e33394c78aad1ed991869b0a9ddb82890993dedbb108faeeeced0386ca9ebb02fea4f9cf01eaacc5bd60000a01b901c0f79103000901b90189a3a703000501b90181edbb71dae725f3cd1effa716defb0f000701b901b98702000601b901811ef5220ccd06001a01b901b401020000000cd329ff09861ef282b5939712c4b4d38bc108b6af9a90ef0696e6f183eb02e7bab3b0a501d7d69ee9e370fcb4dbfd33acf586f31ee7dfeac50aa2cace9709988cceef08ff90f4b30388849aa502ffdafc9101eb9c8fe30185fced813ec2e68923d1eb8f1186cab108f7a0ef058bd8b902b7e6870182aba57290f92685d31effa716e9e50d80970699bb03bad901d8b371ad3f9f1ef5220cd30aa70a8b0983038101e701a5694d372321150f0b070503011311a9010101bc00330101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1319,1,true⟩],1447,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block62 (.nil))
      31 2653 0x219305e150710081a0d06060c0000000b010603180f080b111518180c0b01011021000a15ad010ba728d309861bcdf9cfaedb10c8afafcf9d0beac6b4a6a707c3e6feafd305c2e58fefdf03f8ece6e28d02c1a2aa8ff101c0e1b2eff764fc94c6e92df2cf94c71bc4e2d9910996f69ddb089b93b5d30884eb9c8702deb191f102d6f989ad01d29dbdf75fc7cad967000501c001ed98f303000901c001c6bab503000501c001bef167f7ad2280a71effa714b3b109a2ff0699bb038bd517000601c001c31ef5240ba706001a01c001d70101000014cb02000bab28d709861bd7dc87a88f10ce9dd198890beedea7daab07c6bc81ffa705c4df9b888302c29480d58d01c1a5cd99bb659ff1caa52e82ede7cb1bcec1f1ad099a95fb8f089e87ada70887d7a18b02dfad8f8d02d7f2b5d901d2e7efbb5fe9b2d56a000501bd01f8bbc703000a01bd0188c102000501bd01e88d67f7ad228cab1effa714bacd09a6a30699bb038ce117000601bd01d71ef5230bab06001a01bd01070c8e01ad28d909861bdccda3a4e910d194e1fcbf0bf0eaa1b4ad07c7e6c3e79105c5dca0d49502c2ccebf7db01c1c7daae9d65b1e08c832e8afd918d1bd3b1bdbb099be5e9e9089fc1a99108898da3cd02dfeb8ddb02d8af8bef01d38d889d5ffaa6d33ec2e6891ffe8cf168000901d601c8efc702b7e68774fcdb67f7ad2292ad1effa714be9b09a7f50699bb038da71f000601d601e11ef5230bad06001a01d601c301010000100604161a0b1b200218020a020b0e14000710d50114b102000bb328df09861beba0f79af710d9fa94a9e10bf78e8ec2b307cbe6899ecf05c8d3b1b8cb02c3f7addfc501c2ae81ecc365e7abd19d2ea3ab8dd31be280a1e509a0d5b5f708a3ef9ccf088dafab9302e1a589c502d9e58eb101d3fcd2c360ad82cd65000501c0018f80ef03000901c001cba4d902b7e68775bac567f7ad22a4b31effa714c98509aceb0699bb038ef91f000501c00138ff1ef5230bb307001a01c001b001020000148b02000bbf28eb09861c88c89f879310ebc4f984a50c83d5e8debf07d3e5948dcb05cec1d381b702c6ccb1af9901c3fad0e98f66d2c2dbd12ed48786df1bff9deab909aab4ce9308accb83cb0895f3ba9f02e499819902dcd193b501d5dbe78f6192bac16a000501c401b0e8eb03000901c401d08efd02b7e68776b69967f7ad22c8bf1effa714ded909b6d70699bb03929d1f000601c401bb1ef5230bbf06001901c401148a010204000608f80113ed02000bc928f509861ca0feaaf6d510fa98ccfab30c8e91c9a0c907dab9dd94dd05d3b2eefe9102c8e8c9dc9f01c5a592d0f967abeba4a72efcd3d6a91c97cbe6ff09b2c3f7d508b3eceedd089d81c6e902e6cefa9f02df80c2a301d795e2f961e6feb765000501bd01ccffbd03000a01bd01929b02000501bd019d9f68b3db22e6c91effa714f0df09bef10699bb0394fb17000601bd01ed1ef5230bc906001a01bd01ec01000605f701cb28f709861ca5efc6f3af10fd8fdddee90c909dc2facb07dbe49efcc705d4aff4caa302c9a1b4feed01c5c79fe5db67bdd9e6852f84e2ffeb1c9cbbb38d09b493e6af08b5a6eac7089eb7c9ab02e78cf8ed02dfbd98b901d7bafbdb61f7f2b560000501bd01d2d0e703000901bd01d4f9a103000501bd01b1ed68c5e122eccb1effa714f4ad09c0c30699bb0395c117000501bd0139f71ef5230bcb07001a01bd01e701000601bd01cf28fb09861cafd1feece31182fdffa7d50c94b5b6aecf07deb9a2cc9b05d6a9ffe2c702ca938bc48901c68bba8f9f67e1b6e9c12f9581d2ef1ca69acba909b7b3c3e308b89ae29b08a1a3ceaf02e888f68902e0b6c4e501d885ad9f6299dab160000501bd01ddf3bb03000901bd01d6c7ad03000501bd01db8968e9ed22f8cf1effa714fbc909c3e70699bb0396cd17000601bd018b1ef5230bcf06001a01bd01db0100050ad0010bd128fd09861cb4c39ae9bd1185f5908c8b0c96c1b088d107dfe3e4b48505d7a785aed902cacbf6e6d701c6adc7a48167f3a5ab9f2f9d90fcb11cab8a97b709b983b2bd08b9d4de8508a2d9d0f102e8c6f4d702e0f39afb01d8aac68162aaceaf61000501c001e3c4e503000901c001d7aeb302b7e68777efd768fbf322fed11effa714ff9709c5b90699bb0397931f000601c001951ef5230bd106001a01c001d50101000013cb02000bd5298109861cbea5d2e2f1118be3b1d4f70c9ad9a3bcd507e2b8e883d905d9a190c6fd02cbbdcdabf301c6f1e1cdc5689782aedb2fadafcfb51cb4e9afd309bca38ff108bcc8d5d908a5c5d5f502e9c2f1f302e1ecc7a701d8f4f7c562ccb6ab6a000501bd01eee7b903000901bd01d8fcbf03000501bd0198f3699fff238ad51effa71586b309c8dd0699bb03989f17000601bd01a91ef5230bd506001a01bd01ca01020000000bdb298709861cccf9a6d8ff1194c8e482990ca0fd90cadb07e6b8adbb9705dc98a1abb302cce88f93dd01c7d8898beb68cccdf3f52fc5ddcbfb1cc3b893fd09c192dbff08c0f6c99708a9e7ddbb02eafceddd02e3a2c9e901d9e4c1eb62ff92a53ec2e68920ffdbb76f000901c101dbb1d102b7e68778d6dd69d691239cdb1effa715919d09cdd30699bb0399f11f000501c1013ac71ef5230bdb07001a01c101b90101000001070081000be7299309861ceaa0cec59b11a693c8dcdd0cadc4eae6e707eeb7b8aa9305e286c2f49f02cfbd92e3b101c9a4d888b769b7e4fea92ff6b9c5871ce0d5dcd109caf1f49b08c9d2b09308b2abecc702edf0e5b102e68eceed01dbc3d6b763e4ca996b000501ba01a1c3b303000901ba01e09bf502b7e68779d2b16ac2b523c0e71effa715a6f109d7bf0699bb039d951f000601ba01831ef5230be706001901ba0113990101000012fb02000bf3299f09861d87c7f6b1b711b7deadb7a107f6b6c3998f05e7f4e4bd8b02d29296b38501caf1a785836aa2fc88dd30a795be931cfdf3a5a509d4d18cb708d2ae978f08baeffbd302f0e4dd8502e8fad3f101dda2eb8364ca828d65000501ba01c3abaf03000901ba01e5869902b7e6877ace856baed923e4f31effa715bcc509e1ab0699bb03a0b91f000601ba01bf1ef5220bf306001a01ba01fa0102000012e702000bfb29a709861d9b8ce6a49f11c3baf0c8f907fbe0cab8b705ebe8faedd302d3f5c3bdbd01cbf9dbd88b6aeab68fd530c7d2e49b1d91b1d5dd09db90c79f08d89686b708c0c885db02f2dcd7bd02eaedacc901deb7ce8b658dd28564000501e101d9f0d703000901e101e8a2b102b7e6877ba0bd6bf6f123fcfb1effa715cafd16000701e101a2d102000501e1013be71ef5220bfb07001a01e101e601020000110601011020100818131d030b08010210000000071a010a0e603014041b0c0a0c26000a01be010c8729b309861db8b48e90bb11d585d5a3bd0883dfd5a7b305f1d79cb6bf02d6cac78d9101cdc6aad4d76bd5cd9a8930f8aedda71daecf9eb109e4efdfbb08e0f1edb308c98c94e702f5d0cf9102edd9b1cd01e096e2d765f389f93ec2e68921fbd8d31186cab108f7a0ef04ed8cd502b7e6877c9c916ce39524a1871effa715e0d10d80970699bb03a5f501d8b371ad3ca31ef5220c870aa70a8b0983038101e701a5694d372321150f0b070503011312c9010101b400350101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_06Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1319,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block63 (.nil))
      24 2370 0x1070081179502000800060284011a8ac8f0b2cb0fd392909ead0b96e8b095d7078ec2b5f6c318000601ec0103dcf890879d06000601e601029e94f084ab06000601e001018289bec7e506000501da013cd9e1bb8d05001901d5010503c4010a01d0010506dc010501cb0101c2b28b8b05000606dc018deeb1e5018aecf5d109000506dc015aa3aba958ae858555a0f3f50c003901aa013001001b01aa011794010bcb024e9fdad197e10ad728830986059bdbb08a8f02afc0e7a7c101b68da4b1a75fb1d081b92badea97f71a81f2f4e108d5fbd1cb07e184dcc307cbfab7b702cb81c9c102c3fe92bd01c6cddfa75aa3aba94299f58d1e8be3e3128788d561000501f401a6a0c503000501f40186c167f7ad208fd71effa713a38108e1af06b6ab02f5e501e0a371ad35b31ef51f0ad723001a039801ca0104000006181805116205132d030213020213000b039801f9020003000601de011a999cc4a8d90fdbf7c2cbcf0b9d8c9da3dd0792c1fbae81059ed2c0eec503df8489e19f24000601ba01029fb5d2d3f906000601b4010182d2c8bdb706000501ae013cfbeecfef05001901a901050398014c01a401280add03001a03c201f8010bbf024ecbd5ccfa8b0add2889098602b0eba98fab01b6f3cbefcd5fe79bc6d32bc69894bd1a90c1d98b08daeb9dd907e5b2d08107d09cbefd02ccbbc5ab02c5b494ff01c7bda9cd5ad687a342bf8def1e9cd7e112919b875a0005059a01a8d5d702b7e6876ec4ab67f7ad20a1dd1effa713adeb08e6a506b9f902f7b701e1a171ad35d11ef51e0add2b001a03c301bc01040000030a260e08561a2015050211050113000a08940116d502000400060288011aace1b49bc10fe7d485dda70ba5bc848be50797ec82cda905a2c6d79f8d03e1e9ac83f724000601e40102a18c80e8e106000601de010183b480afcf06000501d8013da9aaebc705001901d30107a9e9fb8705000a01ce0102b8cdfead05000601c901c4b0f58101bbc8b29b018fa8adcf018ca2f89313000501b5015b99d79b59a1efaf55a0f3f542f0d9c741bafcab14003501a501310ae503001a02fc01d4010bab024f86a49cd2c30ae52891098602b2ced699e301b7fc80c2d560aed5cdcb2be6d5bac51aa48089c308e1aad8c107eb9abfa907d5f4c98502ceb3bfe302c7a6edd701c8d28cd54a000604bd01f0d9c71eb39d89129ede9f09acffbd04abf1ef02c6ba856f96e36ce8d720b9e51effa713bca30d809706bee102f9cf01e2c971ad35f91ef51e0ae53b001a02ea01aa010400001689020009000601d9011ad8dcaffdeb1082849ce58d0bb8a7cbb5f707a3ead2f3e305abac89ccaf03e88d9991fd02b6ce9bd1a102a4eea8d7cb01baaef6fdc701858f9e90c561cfb89d993e8fd2a9ed4600650193012701001b0193011688010b8f02508a958ff9c10af728a309862cafdfb0971acfecb6c108eff9bceb07f8a499e307e2dadfd702d2e1b3a102cbc8f59d01cba0ebc75cb1eb8942a897b91ee5f983128afae14a000501d301b391a502b7e68770d0a167f7ad20eff71effa713dce10d809706c9cb02fec501e5c371ad36d31ef51b0af72b001901d3010b840104000015e102000b8128ad09861af192bbedad1090d7f0db9b0bc2e3abf88107aabf9bfaf505b09da5c98903ebcbe3fdab02b8eab3fea702a6faa2b1cd01bbd9b8e5b101868983ffa362a8e0e5ef2cd8abffe11ae89ab38708f888e6ad07ffc684f507e9e8eca102d597aca702cdf8a48b01ccdae7b10185fced8142e4edcf1f828fd5129bc0e7018a000501f501b794c302b7e68771b7a767f7ad218e811effa713eee70983e90699bb0381a31f000601f501851ef5260b8106001a01f501e001020000130410051a022b0401141c0904070203100000007305050a1e0101301603181403020e28000b01dd018f28bb09861b93aaffd6a310a599e69a950bd1b6ffee8f07b3e8e8d1db05b788ccde8703f0bcfffa8502bbf8a2f0c902a9f1b3968301bdc894f6df63a5e6b2812d9197a2af1b8aa7c7e90983b7eda30889dbe7db07f3e2fdef02d8c9a2c902d1a0ffa501cedf94df5dfcdaf16c000501d701a9c8fb03000901d701bce5ed03000501d701c7c967f7ad21b88f1effa7148889098fa70699bb03858d17000601d701cb1ef5250b8f06001a01d701ab01000504fd01010a5b0c09290703010a0a000501010601df019328bf09861b9d8db7cfd710ab8887e3810bd5cef3a29307b6bdeca1af05b982d7f6ab03f1efd18bb102bce9f9b5e501be8cafa0a363c9c3b5bd2da1b5f5b31b9486e0850986d7cad7088ccfdfaf07f6cf82f302d9c59fe502d29aabd101cfa9c6a35e9ec2ed66000501df01b4ebcf03000901df01beb3f902b7e68772f0e567f7ad21c4931effa7148fa50992cb19000501df019901000601df01df1ef5240b9306001a01df019d010100000e0a29360105111903020d0601010e00000017000601cb0105039f010b9528c109861ba1fed3ccb110adff98c7b70bd7daecfc9507b7e8ae899905b9ffddc2bd03f2c8f9d48702bda2e4d8b301beaebcb58563dbb1f79b2da9c59ef51b98f6ac930988a7b9b1088e89db9907f88585b502da839eb302d2d781e701cfcedf855eafb6eb67000501c701babcf903000901c701bf9aff03000501c70185b367f7ad21ca951effa71492f309949d0699bb0386df17000601c701e91ef5240b9506001a01c701950101000001070081000b9928c509861babe18bc5e510b3edba90a30bdbf2e0b09907babdb1d8ed05bbf9e8dae103f3fbcae5b302be94bb9dcf01bef2d6dec963ff8efad72db9e3f1f91ba2d5c4af098bc796e50890fdd2ed07faf18ab902daff9bcf02d3d0ae9301d09990c95ed19ee771000501e001c5dfcd03000901e001c0e98b03000501e001aecf67f7ad21d6991effa7149a8f0997c10699bb0387eb17000501e00137fd1ef5240b9907001901e001158701010000020f0a182b03020f1a060112020201021017000901cd0114f302000b9f28cb09861bbab4dfbbf310bcd2ecbdc50be296cdbe9f07bebcf790ab05bef0f9bf9703f687c4bfb502bfbefd85b901bfd8fe9cef64b4dabff12dd291eebf1bb1a4a8d90990b6e2f30895abc6ab07ff9391ff02dcb997b902d586b0d501d188daef5f83fae13ec2e6891fd6d3cb1186cab108f7a0ef04c39e9d02b7e68773ecb967f7ad21e89f1effa714a4f9099cb70699bb0389bd01d8b371ad389b1ef5240b9f0aa70a8b0983038101e701a5694d372321150f0b070503011314f2010201c400290101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1319,2,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 193 0x10830200050601f50100050601e90100050601e10100050601d90100051e01d1021b07011304020428190326160106020410050200000fbb1900050601b30100050601af0100050601ad01000506019d010005060193020100000f850700052001fd020b0701330814111f1105020409030302030112050200000eeb1b00050601dd020100000ed7022319041001020113050908050101111e0512010214050ed5020300000ed3021c083010110805011d0f050c0b020e05023800450101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1319,2,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block65 (.nil))
      36 334 0x11f30200050601d70100055301cf0226030403130517011811040101011107180d05050101161900051801c30217131e2603020201020f030617030b0c101300053d01bf02022b0c18040e0401012a06190c0511bd1200053d01b70100050601ab0201000011a9021001050116034701111d01010c01010703011205020000119d0202111c031303011d140215020c05119b02030000118b3800050601e90100052001df02030104020113060f0805018c141c190e0510dd1500054e01d70100053101d5021107020e0a2a02170b12150219010e0510d3021b01011a0401110716180101121e0d0c100504000010af0201000010a90203212903130603230d1404010c0510a74300051d01a50226041b0318181701180f0801030f03020101120510a31800051b01970212070e210510150203011917010e07041005109502030000108502011e00450101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1319,2,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block66 (.nil))
      36 233 0x14b5021819012a061102220702030501020e0514b102030000148f1b00052301f1020304030c0b01120618303e09011818110107120513ef0203000013eb1e00050601df0100050601d90100050601cf0100050601bd02010000139d02710712051021110202191a09080403011005139b1c00054901fd0100050601e90100051e01cd021301180617010f050418280105020d0c100502000012bf1900050601b50100051f01a70209012e290105020110220a0308020e0512a502030000129502010000128d0201000011fb0275132e13080615041106010313030e0511f902033b00450101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block68 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1319,2,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block67 (.nil))
      31 286 0x198d0201010101061105024701601206300c0e0c040601140519890203000018e92100050601b70201000017990201000016fd02021d0e09011878181a08040404030e0516fb2000051d01d9020a0e0703113717011802040602041000065a0116d702030000168d0800050601e50201000015b102010201010116030f0b155f1a151a0119100502000015a1021404182603020207070d180215020e05159f02030000159b0217032d02010e0a1104021207151503020101120515990213011e11041b111f090f021203020e05159702050000158b6800053901f70207181502170b0d011915110301070e0514f50203000014db0201121e180e07011405010e0c0a0101090101120502000014cf0201000014c702013c003b0101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block69 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1319,1,true⟩],1723,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 204 0x10830200050601f50100050601e90100050601e10100050601d90100051a01d1021f04083b0d0c140d010706020c050200000fbb1500050601b30100050601af0100050601ad0100051d019f02011f1015055e0f190c2d03010c050f9d020300000f93020100000f851e00051c01fd021e08081c1815020b2603060b01040e050200000eeb1700050601dd020100000ed7020a0314041304010c0819010119111403010812050ed5020300000ed3020c11030c1d04160401181811070c010407011205023a00450101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block70 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1319,1,true⟩],1581,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block69 (.nil))
      36 334 0x11f30200050601d70100055101cf02540c1e3b0402012f014a070705021000081801c3020209011a3017131b0104070b02010101101300053d01bf0201011404340e1748051a3c0e10050101100511bd1600053d01b70100050601ad0201000011a90216030605361f1e011701090705040e05020000119d0215010101141c160f04070427050216011005119b02030000118b3800050601e90100051f01df02080301150413350a0a1c100503010e0510dd1400055601d70100053501d5021103031205021816020c0702031206181801120510d3020c1e04020b0d16021601010c26070f01100504000010af0201000010a90212030102300123080218030b09150701100510a74b00051b01a50201011e122a0302191601010901090204100510a31600051b0197020c0d06191304141b01110107170104151005109502030000108502011e00450101000100
      (by decide) ⟨790, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block71 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1319,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block70 (.nil))
      36 237 0x14b5021a1601151506012d0307020906010e0514b102030000148f1b00052301f1020204010a0e180c1d07150317010a0a020102120513ef0203000013eb1e00050601df0100050601d90100050601cf0100050601bd02010000139d020707180f50121702040101010c05139b1800054d01fd0100050601e90100052001cd02071804110318111f0c0b0109020303050201120502000012bf1b00050601b50100052101a7021e120230170115031b04050802010101100512a502030000129502010000128d0201000011fb02100f010a250c0d1403192101060302020101120511f902034100450101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_06Block72 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,false⟩,⟨1319,1,false⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block71 (.nil))
      31 308 0x198d02020401035508030162182f1b0d0a0e0519890203000018e91b00050601b70201000017990201000016ff0207040b0318151b15030a04071902020e0801120516fb2400051b01d90207011e16020c641d01021c0c080f00053f0116d702030000168d0800050601e50201000015b1020a08050d101429040219170307070207100502000015a1023a260a0b1b16020410010317010216011005159f02030000159b020c061204240e15020112040230010e05159902191811150a1302141c02010313030e05159702050000158d0219021304061301301818100106020e05158b7900051f01f702710105171a250401050117011101060a08040201140514f50203000014db021d03181104030c1d040212030415030207080701140502000014cf0201000014c7020144003b0101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block73 (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1321,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons (rankEight1155Head1291component_06Block46 hcut04) (.cons rankEight1155Head1291component_06Block45 (.cons rankEight1155Head1291component_06Block41 (.cons rankEight1155Head1291component_06Block37 (.cons rankEight1155Head1291component_06Block59 (.cons rankEight1155Head1291component_06Block55 (.cons rankEight1155Head1291component_06Block51 (.nil))))))))
      20 2196 0x1a0701020e1d010319180e0603190211010512000a06c20118d9020004000601e00119ade5c2a2cd0f9bbcf4c7fb0aef86f7eaa112000c01ce0103cfd7d2ce8b06000601c80102969afeaeed06000601c2017ebae7fe8305000501bd013b81eca19b05001901b80105038f014f01b3012901001b01b30118d8010caf024c89b0c6e7e70aaf27dd098606f59bd7f295058994a6eda902a7899da68701b185c4e3d15cdeaa8fcf2a93cdaa8119a5aeb2e708b78fbbcd07c5b8bc954300060f8f01c1e89487040006129901c18ba5d157e29cdf40aeb79b1da0def511c6ec930998f5cd0496fba302c0fd956aff8768c8855dc68d1f97af1f85a912dae908c0c7069ea302eaed01d9db6ef933eb1ea1210aaf47001901e7010cac02000506ba010601ec011a80faacdcb30fcdafe7d1850b92d980f0df078bf2e9a4eb18000601d40103dbc8aafaf506000601ce01029dabb3b09306000601c8010181d9c5f2fd06000501c2013cc3b1d7e505001901bd0107ab9ffdc905000a01b80102b98ad4c305000601b301c1c4effd04004101ae012b0ad103001a03a501a7010bd5024e82ef8695990ad127ff09860599e5a2c5d702aed0f8b6f901b5ca9587af5f8ebbe5b12b9decd0ff19f8a7ca9908d2e2c3b307de96daeb3c000605aa01ca87c8f904000705aa0184c5af03000601f70181c1e51e80d88b1280b4ed09b789b30f000501f701c999eb6dddf906000a05aa0185a902000f05aa0171c302000706d8011a03a501d30103000004011801181854240e1b050202060a040216000b0a8201178b02000ad706000503b3018fd0ecd7c50fd696f4b4c30b98fe8a80f9078ff39280cd17000601c50103ddd4d8d5d306000601bf01029eccb599e506000601b9010182a2de808b06000501b3013ce5c5bbe305006901ae01280ad70aa905001803b3018a01000503b301aef2c686cf0ad707000603b301dcfc91c102affbdbaaef01b6b0d0b3a95fc491ddf72bb69faad91a86f999cf08d7d388c507e2c5bacd29000605a101cbc1e8ef04000605a101c6f4a5a9018696edaf42a6e1e31e91cfad128ac99b09bcb2c505d8d0d502cad3cd6e9bef24000a05a10185a902000f05a10171c335b31efb200ad70aa90b001803b301c501040300120f84011a072a341b1a0a020106020b00090d8501010700810000178902000a000601dd011a9089ddbc950fd6b984f0f30b9996baac89079082d3d69d18000601c50103dddce8e48306000601bf01029ed1a5a2b506000601b9010182a4f9d5bb06000501b3013ce6c9ec9305006901ae012801001b01ae011788010bc9024eb09d98b4bf0ad128850986059ce8aca5d102b080f19cdf01b6b3ddc4b95fc5e1e0e72bb6fdf1e91a87b1f7bf08d7e5fd9507e2d6b09d07c7d8aff102cbc7badf02c2c88ffb01c6f7d6b951000601ee01a7f2931e9290fd128af0cb09bcc7950f000501ee01cad99d6e9ddf6b9efb5ff8f31ffdd11f97af13989708dcb906b2dd02f49301dfa5728535951ea1200ad12a001a039601c40104000007011a1701141919021703170c12000a03b0010601dd011a9ee8e1c6b30fdfa5a0f7850b9fbf97c2df079485a69eeb059fe1e0a7d703dfeab2c0f524000601b901029ff384da9306000601b3010182eebca8fd06000501ad013d88f1bde505006901a801280ad703001a03b501ed010bbf024edcbaa4d3990ad7288b098602b1acb7b4f901b79ad4b9af5ffbd6f3b12bcfbee2ff1a968c889908dcd9adb307e787d4eb07cbfab7b702cd82c6f902c3fe92bd01c7e7f7af4a0006028d01cda7e51ea3928b12958aed09c1f3b30f0005028d01cc93eb6edbf96bdbbd60af85208fd71f97af13a38108e1af06b6ab02f5e501e0a3728535b31ea11f0ad72a001a03b501b6010300001a4e0414010318150102020b0105010510000000010302020116020e071b6015181217060401122c000a0892010601e2011aadc7e5d0d10fe891bcfd970ba5e7f4d9b5079887f8e7b905a2db94a9dd03e1f7fc9de724000601be0102a194e491f106000601b8010183b7fefcbf06000501b2013dab998fb705001901ad01050385015001a801290add03001a038c01d1010bab024f88d7b0f1f30add2891098602b2d7fdcd9301b881cbaea560b1cc85fb2be7ffd4951aa4e698f308e1ccddd107ebb8f9b907d09cbefd02cebdd39302c5b494ff01c8d898a54a000501e70142f2ddb71eb49399129fa58f09c79fd105dbf8a302cdceb96f9a936c97ff60e59720a1dd1f97af13adeb08e6a506b9f902f7b701e1a1728535d11ea11f0add3f001a038301a8010300000006000601e9011ac19beb88f90ff3f78d85af0bae9e9bccfd079db691c8a105a6d2af81e503e4dfb3eeff02b4bcdb988b02a2ecb8dc9930000601b90101849a82c19706000501b3013dd8f8d1cf05001901ae0107afc2858f05000a01a90102bac0d78505000601a401c4b0f58104003e019f012a01001b019f0116af010b99024fc3d3c19aeb0ae52899098601b98ae9f4ed60f9bdc9b32c88d695dd1ab8b3d9eb08e8919df907f1a5aaa107d5f4c98502d0b78e8b02c7a6edd701c9edeeed0186e4eeb943a4cfcf1ecaea8112acf2e709acffbd04afa1b702c6ba856fed8b6ce8d720b9e51f97af13bca30d809706bee102f9cf01e2c9728535f91f8d1d0ae5018600190283010b97010300001d0531190e0f0f04160f0703011300071401110f0102090e0248151b150102010e0f000901de0115e502000af728ab09861aedb8f7a7d3108ebbe197e50bc198b390ff07a9be89a28b05afbecb87f703eb889185d502b8bfade0d902a6d1d783b301bbbfced3cf0185f6cabbdd629b9d81913ebfefc6c52cd298e99f1ae4c28bf908f6ebaed307feb9988b07e2dadfd702d4e8b2d902cbc8f59d01ccbed1cf5cf9c88142a897b91efdedab128afae108fe98b704b6c6bd02b9d88f71a7d968c88520eff71f97af13dce10d809706c9cb02fec501e5c3728536d31f8d270af70aaf0a8b0983038101e701a5694d372321150f0b070503011315e4010201d5001f0101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block74 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1307,1,true⟩],1755,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2096 0x3010b23021760190e2410070c0000001605181812160201050b15100c0d1e000b0df2010ddf2aff098613fa8e9af6a10988fae9aa8f06d3afb3d28b0382fea38e8501e898c8a28379cff58bdd37a4a9cb932195e5e0a50b87a1f5b709f296a88f09e2d6a4bf03a687b88503a0f28c954c000501af01738dd58d04001901af018ca98566fea929aadf09000701af01a2f702000f01af01210ddf03001a01af01eb01000505ba01d502000df12b9109860994ebbec3c106dc8ac7ba850386f994ebeb01eac8d9a78d7aef9cbf9337ecdeb3fd21c19f85cb0b95dfd79909ff90e5c109efbcbb9103aab0a1eb03a59493db49000601b301a4b7e303001901b3018de0eb66fea929e0f109000701b301b1d902001101b301f101001a01b301d401000906e901cd02000df72b9709860998e6b0a1a706defea3b2830388a2908b8d01ebae89d3bb7ba4a9d0a53884f081cb21cfdce7ad0b9ac9cd8f0a83b9cfa709f3dec2d703abe8c58d03a6ca969d49000601ac01d6d8d503001a01ac019e8d66fea929f2f708000701ac01b6cf02001101ac01f701001a01ac01cc01000506e3010dfb2b9b0986099bb8a6dfeb06e0f68bacd7038992e29ff901ebf1d4c6af7bc7dd86b13894fbdfff21d9b0d3990b9de5c6b30a86aa95eb09f6cac7db03ace3b1f903a7c3c2c946000501ac0174f899a104001a01ac01c6f966fea929fefb08000701ac01b9f302001101ac01fb01001a01ac01c701010000000dfd2b9d0986099ce1a1ff8d06e1f1ffaa810389cb8baaaf01ec93b9ffe97bd9b6e1b7389d81cf9921de9ac98f0b9fb3c3850a87e2b98d09f880ca9d03ada0e8af03a88098df4c000601af0188f9c703001901af018edbaf66fea92a84fd09000701af01bbc502001001af010dfd02001a01af01c501000505b101b702000e892ba9098609a4d785bad906e7d9b799fd038c9d81e8f301edde9ad8c57cc3d183db38cda4eab521fb968cd30ba987aef10a90b48cd90a80c4d9a903b091aef303aaec9de301b9edfbff75edbbab3df9fed556000501af01f2dcdd03000d01af018fd5f366fea92aa98909000701af01c5b102001101af018901001a01af01b6010200000fab02000e932bb3098609aba3edd78306ecc4fb8ccf038eb6cf9d8101ef8795f7e77d9c91caf938f5c296b72293a7daa10bb18d9e8b0a97cdbd830a87d2e5f303b2c4bf8103ad9bccd101ba9dada576c19ce93e89e4b71c94c59b10f7848f64000d01ad0190bc8166fea92ac79309000701ad01cdcb02000f01ad01200e9303001a01ad01aa0100080abf010f9d02000e9f2bbf098606f2acb2fccb039188c5dbc501f0d1f6d0c37e86abed9d39a5e5b1d322b0a39de50bbae189f70aa09f90cf0a9096f4ff03b5b585c503b087d1d501bbbba6f977a5decd3ebeb7d351000501a60185b28b03000d01a60191b6c566fea92aeb9f1edb9b12b6dd0bd7b706929f15000501a601b701000801a6019f01001a01a6019c01020000000ea72bc7098606f69c82f1f30392e9ea859d01f1d98cb6ab7ecd92d9b539c5fceebb22c3caf5bd0bc198fcbf0aa6809dd70a95eeff8703b7aadf9d03b1faaaad01bca4cdb177e8dfe53ee1c4bb53000501a9018efbb303000d01a90192889d66fea92b83a71edb9b12b8a30bddff0692e102e5b101d6c91b000801a901a701001a01a90193010100000f8302000eb72bd7098606fdfba2dcc30396acb2d8cd01f3e7b881fb7fdae0b1e53a86abe88b22ea9aa4ed0bce88e1cf0ab1c2b7e73a000601cd01bb9692cd04000601cd01bdf79aa178eee2953fa7de8b0c000501cd01a28e8303000d01cd0193abcd66fea92bb3b71edb9b12ccf30beb8f0699d102e5b101d8b91b000601cd011f0eb703001901cd010f8201020000650c072b0401131c0118130515020101100000000f09131233021e0d1209010101010e29000a06a4010ec52be509860399b6d2a1c701f5d3fe94910180d6d4af8f3abed4f2c1238bffdea70bd9aaca8d0abbccaed52c000601a201bec48fc704000701a201afbdc379e4849f3f819a910b000501a201b2eea903000e01a201bac766fea92bddc51edb9b12def90bf6cd069fd314000501a2018b01000601a2011e0ec503001a01a201f3010103000604f6010eed02000ecb2beb098601f6b9aec0bf01818be1c0a13ad6e6c08f239abdc0890bde94c0830abff598bb2a0006019e01bffcb2e9040006019e01bffebaad7a96a5913f9b9abf0c0005019e01ba85a703000d019e0194f7e966fea92befcb1edb9b12e6d70bfbc306a29d02e5b101dae51b0008019e01cb01001a019e01ec010005019e01e902000ecf2bef098601f6fcf9b3b30181af94f6ad3ae6f29ec323a491abf50be1b0b9a70ac2e5deff290006019e01c0f79fd5040007019e01b38dc97ab7e5dd3facc5b30b0005019e01bee9fb03000e019e01a0d566fea92bfbcf1edb9b12ebeb0bfee706a3f9140005019e01a1010008019e01cf01001a019e01e8010005019e01e702000ed12bf1098601f79edeeced0181c0eed1b33aeef88ddd23a8fba1eb0be2feb5f90ac49e82a1290006019801c1b4d68b040006019801c0cdb7977ac8c6833fb59aed0c0005019801c19ca503000e019801b58b66fea92c81d11edb9b12eeb50c80b906a4e7140005019801bf0100060198011d0ed103001a019801e6010200000ee302000ed52bf509860181e4a287bf3aff83ec9123b2cf8dd70be69aaf9d0ac78ec8e507a1a5ebfb03c2afc2f702b5e1f9a901c1828ab37aea86cf3fc6c5e11c94c59b11c680f908ecedc30482f7cd02b4fafb0195ddf766fea92c8dd51edb9b12f3c90c83dd06929f02e5b101dbfb70a933871ed11c0ed50a9b0a8b0983038101e701a5694d372321150f0b07050301130ee2010200000107008101a100370101000100
      (by decide) ⟨877, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block75 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1307,1,true⟩],1639,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block74 (.nil))
      27 2173 0x118702000cf92a9909861faa80fbc3e112e680ca8f8708c5d1dbefc906a28098daad02ecc5f3fac301dadd92aff572c995e8ab3489fea3e51f9fcbe2a30ab599a0e109a8e0a1c9099a93a499038dcae0c30388dbe1b301eec6b9f55b000a01b901d9e5f903000901b9018ce9ff03000601b90197c366fea926f7f91edb9b17aeaf0acfa106929f03ab9917000b01b901f901001901b90111860200050c91010cff2a9f09861fb8c3c79bd712eedbddf78108c9cccdcdaf06a4f3f4d2ab02edeeef99e501dbc2c2dca372fea2f9bd34a28ff1b31fae89c4850aba8396d709ad898baf099eb5abdf038f8383e5038a91e3f501efb582a357000a01b901eaabff03000901b9018f98c903000601b901d4e566fea92789ff1edb9b17b9990ad410000504d201acdf02000a01b9010cff02001a01b9010710d201832aa309861fc29acf80fb12f4c395e6fd08cc9ec48bf306a6ebdcccff02eedfc1aed101dc868dcf9773a1d6afc934b29bcfe71fb7ddaff10abd9f8ffb09aff9d1f309a1a1b0e3038ffdf0d1038b8b90a101effedd9756000a01e301f5b08303000901e30190e2a503000501e30184fdd166fea92796831edb9b17c0b50ad7bb06929f03ade318000b01e3018301001a01e301f501010000020402110206090f16025e12083003161000000011050513043a0d0218260a010c26000b04cf01852aa509861fc78692f3cd12f7b6f1defb08cdc7bfab9506a7e7d0caa902ef97eab98701dca7f388d173b3b08acf34baa1bf811fbcc7a5e70abeed8ccd09b1b1f59509a2d7b3a50390bba787038bc7e6b701f0a3cad156000a068301faf28503000901b60191c79303000501b60185928766fea9279c851edb9b17c4830ad98d06929f03aea518000901b601220d8503001a01b601f10101000010cb02000d9d2abd0986139aa3c0fee308ddb386a2ad06b3b6c0aaa102f4bbd7b68f01dfbdb4ba897587e4cf97359ae7f5b91ff6beacef0ad294e4a509c2d59cad09b3dfd1bd03969cb48f03919ff0bf01f3ddec895a000a01b601e8eaef03000901b601a3a3cb03000601b601878f77acd727e49d1edb9b17efab0e000701b601b4bd02000b01b6019d01001a01b601ca0102000010c502000da12ac1098613a08af8eedf08e084fce0f106b5aea8a4f502f5aca9cafb01e080ffacfd75ab9885a335aaf3d3ed20809298db0ad5b0ddc909c5c5e2f109b6cbd6c1039797a0fb0392999ceb01f4a7c6fd5a000a01dd01f3aedb03000901dd01a4efe703000601dd01affb77d0e327f0a11edb9b17f6c70e000701dd01b5c102000b01dd01a101001a01dd01c401020000170d260a2b04131d01020d05041200050698011e0101034314010306111f0c04090e000c068601a32ac3098613a2fed4e6dd08e1adf8809306b6aa9ca29f02f5e4d2d5b101e0a2e4e6b775bcf1e0a935b2f9c3872084fc8ed10ad6feda9b09c6fe869309b881d9830397d4d7b10392d5f38101f4ccb4b750000901ba0122f8d0d104000901ba01a5d5f503000501ba0187c4b177e2e927f6a31edb9b17fa950f000701ba01b68302000b01ba01a301001a01ba01c1010103000701ba01b302000dad2acd098613b1c1a0bed308e7fae09cbd06bb95e094f102f7fea089bf01e1cbe085d97695b2a7c735db96ef89209d8ddc9f0adf84c9b509ce97b6bd09bf8fe5cd039a87e7bf039585a1ef01f684d7d90184e0eaed3df9fed52392fa9f61000801b90105a9d4bb04000501b90188aabf78bd872894ad1edb9b188c9b0d809706929f03b8cd18000b01b901ad01001a01b901b2010203000604cb0110a102000db92ad9098613c2f7c88ec708eff0c3d88906c0fd9884ed02fad096c88301e396c0deb576ffccc9eb368bba8aa520ba899fe30ae8d8b5a109d6e98a8909c7d3f4d9039cf8ae830397f1a6f350000601b201cfafbb03001a01b201a58366fea928b8b908000701b20183e102001101b201b901001a01b201a001020000000dbb2adb098613c5eba486c508f199bef7ab06c1f98c829702fb88bfd2b901e3b8a697ef7791a6a4f13693bff9bf20bef395d90aeaa6b1f309d8a1adab09c989f79b039db5e4b90398adfd8952000501e00170e08fe104001901e00189b9b966fea928bebb09000701e00185b302001101e001bb01001a01e0019d0101000015010313150912060f0404011811070c0c01120000000f0f1638060f03150324050205010e2a000a05d3010dc52ae5098613d4adefdebb08f7e6a793d506c6e4cff4e902fda28d86c701e4e1a1b79177e9e6ec8f36bbdda5c120d784e3a70af2aca18d09dfbaddd509d09883e5039fe8f4c7039addabf74c000601b601b3f19f03001a01b6019fc766fea928dcc508000701b6018dcd02001101b601c501001a01b6018f0101000001070081000dcd2aed098613dffcdfbeb308fd8a9490dd06cad49fea9102ff83b1b09f01e5e8b79cf978b0cdd8a736dbf4e2a920eaacbaff0af8e493d509e59beadd09d5f08ded03a1dece9f039cd084cf56000501b20171f6f2b704001901b2018af19f66fea928f4cd09000701b201949502001101b201cd01001901b201108302000601b201d32af3098613e8d7f3a6ad09818585eec306cdc7fbe28f0380acaccfc101e6cde7c9a778e5dae9b936f486aff720f8ea9ce10afdce89cb09e9c4d4c309da9295b303a396f1c1039e8687914b000601b201a993a903001a01b201aec166fea92986d308000701b201998b02001101b201d301001a01b201fb01000501b2010dd92af9098613f1b3878ea70984fff7cca906d0bbd7da8d0381d5a7eee301e7b397f5d5799ae7facb378c97fdc52187a7fec30b82b7ffc109ededbea909deb49cf903a4cf94e3039fbc89d301b9edfbff72dbb49b3df9fed51c94c59b10f2dcdd08ecedc30482f7cd02b4fafb018bebe366fea92998d91edb9b12b6dd0b9e8106929f02e5b101d6b770a933871ed1210dd90a9b0a8b0983038101e701a5694d372321150f0b07050301130ff3010101af00330101000100
      (by decide) ⟨819, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block76 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1307,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block75 (.nil))
      22 1925 0x14161901181105012c1202070c00060ae8011405010103280107051201181e12150410000c04d501ab29cb09861ded9fa3cce311f4dfc8c7d508929495ac9b05fc9fedc2c702dbb1b1e48901d0b79def9f6d96eb89c131d099b2ef1de3a8eba909f6b8a3e308f0cdc29b08e2d8c28b02faef968902f69dc0d901e3a98d9f67a9fab15a000501b701b8d3bb03000901b701f5e7ad02b4fafb7dfb896fa881258dab1edb9b16a1cd16000701b701afe102000601b701d71ed1220cab06001a01b7019d01000604d601af29cf09861df6f6abb28711fac780b7d10894e68beadf05fe97d5bd9b02dca283f8f501d0fae8e2936dba9ebfcd31e0a591a31decfcd79509f9d49d8708f3be88df08e5c4c78f02fbea82f502f796ed8501e3f2e89367cbbafd5a000501bb01c3e8ff03000901bb01f7b3c902b4fafb7ea3f56fcc8d2599af1edb9b16a8e916000701bb01b0ed02000501bb013deb1ed1220caf07001901bb01129502000a04d801bd29dd09861e98e786d4c5128ef183ffc3089e84eac5cd0684fb81aac102dfaca3c1ef01d2e7aef4a96eb692bcf73298ce9bd91e8ee290cf0a84f685c508fdc7ffcd08efbed8dd02ff97ffef02fabfc89f01e5f4e6a968c0dd875a000501e401eaf4ad03000901e401fcfeab03000501e401b2ef70cab725c3bd1edb9b16c28b0e000701e401b4d702000601e401b11ed1220cbd06001a01e401f701010000241818062302032d080309070212000509b1010107180f010803141801060d1d0c0c0f000d069301c129e109861ea2be8eb9e91294d8bbefbf08a0d6e184910686f2e9a59502e09cf5d6db01d3aaf9e79d6ed9c5f38332a8d9fa8d1e98b5fcbb0a8891fee90980b8c69108f2aadde1038092ecdb02fbb8f4cb01e6bec19d56000901b80122f689f104000801b80104fecac702b4fafb7fdbdb70eec325cfc11edb9b16c9a717000701b901b5e302000601b901c51ed1220cc106001a01b901ef01000602f601c729e709861eb180da91df129db3cfd7b908a4d1d2e1f70689e6c59d9302e1c5f0f5fd01d490aa93cb6f8ed3849532c0ebc7db1ea6f3de9d0a8cfbf4df0984e1aff708f6cce5a70381cb8ffd02fceef78d01e7ad89cb56000a01bd0186ea9703000901bd0180fcf103000601bd0198fd71a4d525e1c71edb9b16d4910e000801bd01b501000601bd01e31ed1220cc706001a01bd01e30101000001070081000cc929e909861eb5ec9e84b112a0a7abcfb708a5face8199068ae2b99abd02e1fe9a80b301d4b28fcd856fa0acdf9b32c8f1b6f51eabddd4930a8ec9f1b1098699d39908f882e7e9038288c6b302fdabcda301e7d1f78561000a01b9018cb4f903000901b90181e2ff03000601b901adb371b6db25e7c91edb9b16d7df0e000701b901b7fb02000501b9013eed1ed1220cc907001a01b901df010006039e01cd29ed09861ebfc3a5e9d512a68ee3bfb308a8ccc4bfdd068cdaa1959102e2eeec959f01d4f5dabff96fc3e095a732d8fd95a91eb5b1bfff0a91e5ead509898a99dd08faeeeced038383b39f02fea4f9cf01e89bd1f956000a01e50197cabd03000901e50183af9b03000501e50180d69f71dae725f3cd1edb9b16defb0f000701e501b98702000601e501811ed1220ccd06001a01e501d7010100001603580701290205070c020101020e000000080c0202020f030619181b2d150201011028000a0684010cd329f309861ece85f1c1cb12aee9f7a7ad08acc7b69dc3068fcdfd8d8f02e497e7b4c101d5db8aeca76ff8eda6b932f18ee2f71ec3efa1e10a96cfe0cb098db383c308ff90f4b30384bbd6c102ffdafc9101e98a9aa757000a01b901a8aae303000901b90185e1c503000601b90193c17290f92685d31edb9b16e9e50e000701b901bad902000601b9019f1ed1220cd306001a01b901cb01000504c4010cd529f509861ed2f1b5b49d12b1ddd39fab08adf0b1bce50690c9f18ab902e4d090bef701d5fcf0a5e1708ac781bf32f994d2911ec8d997d70a989ddd9d098eeba6e50980c6f6f50384f98cf7038097d2a701e9af87e157000a01d201adf5c503000901d20186c7d303000601d201a7f772a2ff268bd51edb9b16edb30d809706929f03bb9f17000601d201a91ed1220cd506001a01d201c7010100000d03021201241a09041b180c0c010e14000702fa0111bd02000cdb29fb09861ee1b4818c9312bab8e787a508b1eba39acb0693bdcd82b702e5f98bde9901d6e2a0d28f70bfd492d13391a69fdf1ed796f9b90a9d87d39309939490cb0984e8febb0386b1b0990381cdd4e901ea9dd08f5b000a01b901bed5eb03000901b90188f9fd03000501b90181e59972d991269ddb1edb9b16f89d0d94e706929f03bcf118000501b9013fc71ed1220cdb07001a01b901bc01020000000ce52a8509861ef9cdd4c9ad12c8fbb2df9b08b8b88bb6f50698a990f58902e892d992a701d88b9bf1b1719894d9ef33b9c3cbe11eefa8c7870aa58dc2ad099aadc0f5098bf78b850388e4c0a70383fd83d701ebd5f3b10184e0eaed3df9fed523dacbd510f2dcdd08ecedc3058cf8c302b4fafb0182cba773b3af26bbe51edb9b178aa30abeed06929f03a68501d6b770a933871ed1220ce50a9b0a8b0983038101e701a5694d372321150f0b070503011311a9010101bc00290101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block77 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1307,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block76 (.nil))
      25 1867 0xbdb28fb09861cabd287e3931180caeb88a50c92da83aabf07ddadd3c9cb05d5c3ceadb702c9e4c6c39901c5efc3f58f67d2e6cfd12f8eaed2df1ca29bfeb909b689aa9308b782bfcb08a9e7ddbb02e7d6959902e3a2c9e901d7e6f38f628beec162000501c001d9a4eb03000901c001d5f2fd02b4fafb77ca9969d691239cdb1edb9b15919d09cdd306929f0399f11f000501c0013ac71ed1230bdb07001a01c001e50101000013c502000be7298709861cc8d79f92ff11928192d8990c9f938dacdb07e5a3b7859705dbab869db302ccb6bd81dd01c7baa4cdeb68bd80f1f52fbed1edfb1cbf97c1fd09bfdd95ff08bfd4939708b2abecc702eac6dbdd02e68eceed01d9c483eb62f0b0a53df9fed520fae5b772000901ee01dad7d102b4fafb78c4dd6ac2b523c0e71edb9b15a6f109d7bf06929f039d951f000601ee01831ed1230be706001a01ee01c4010200000e040111020546020612480413012e1a0c010b0114000000020302130195090f01020f261201010e2d000b01e101f3299309861ce5dcb6c2eb11a3b7baa88d0cabcc97aef707ed999ac0e305e192be8daf02cf88b3c0a101c98585a6c769a79b94992feef589971cdc9385c109c9b181eb08c8a5e6e308baeffbd302edb7a2a102e8fad3f101dba194c763d4f28960000501db019ca68303000901db01dfbca502b4fafb79bfa16baed923e4f31edb9b15bcc509e1ab06929f03a0b91f000601db01bf1ed1230bf306001a01db01a301010000290732200919091302010a0000001a1330111f110703080a03011f000b01dd010bfb299b09861cf98ac68db311af86aa888507f2bd87bdeb05e5828e82d702d0e9d7e9f901ca8c9b8caf69ee8280b1308f8cc5ff1cefbadd9909cfe8f4b308ce86f3eb08c0c885db02efacfbf902eaedacc901dcb4caaf6497f3a15b000501dd01b2d18b03000901dd01e2d4dd02b4fafb7a90f96bf6f123fcfb1edb9b15cafd09e7f306929f03a2d11f000501dd013be71ed1220bfb07001901dd01138f02000504f80103310e0703111f1a1501010c000000040e041203062b011c18260b0c1c000b039b018729a709861d968fddbd9f11c0bcd1d7f907fab2eaf9b705eae9c5f2d302d3bbcea8bd01cbd6fbe58b6ad89ca2d530bfafe19b1d8cb6a0dd09d9bce09f08d6d8c7b708c98c94e702f29dc2bd02edd9b1cd01de91db8b64fcb5855a000501ba01d491d703000901ba01e7b9b103000501ba018bbd6ce39524a1871edb9b15e0d109f1df06929f03a5f517000601ba01a31ed1220c8706001a01ba01f10101000012e302000c8d29ad09861da4d2a9959511c997e5bff307feaddcd79d05eddda1ead102d4e4c9c7df01ccbcac91b96b8da9b3e730d7c1aee91d9af482bf09dea6d69508db81b19d08cdae9cad02f3d5e5df02ef8fb48f01df80a3b965aed5f764000501e101e4f1fd03000901e101e9ebdb03000501e101c8df6d99a724b38d1edb9b15ebbb09f6d506929f03a7c717000601e101c11ed1220c8d06001a01e101e201020000050c05120828020617330d0405010e0000002d011103061601011808103016030e26000b04e1019129b109861daea9b0fab911ceff9dafef0880ffd395e105efd589e5a502d5d59bdccb01ccfff784ad6bb0dce9f330e7cd8d9d1da4c7eeab09e1c2cfb908ddf1f7e108d09aa1b102f4d0d2cb02f088e0bb01dfc9fead65d096c33df9fed521f087c162000901be01ebb7f702b4fafb7bf1cb6dbdb324bf911edb9b15f2d709f9f906929f03a8d31f000601be01d51ed1220c9106001a01be01d9010100000107008112cb02000c9729b709861dbcebfcd2af11d7dab197e90884fac4f3c705f2c8e5dda302d6fe96fbed01cde5a7b0db6be5e9fb8530ffdedaeb1db385d08d09e6acc5af08e29ae1c708d4bca8f702f688f5ed02f1bee2fd01e0b8c6db6682b7b568000501ba0180e7e703000901ba01edeaa102b4fafb7caeed6df3c524d1971edb9b15fdc109feef06929f03aaa51f000501ba013cf31ed1220c9707001a01ba01ca0102000012b902000c9f29bf09861dd09a8c9cf711e3a9a0f7e1088a9eb1f0cf05f6b8b5d2cb02d8dfbba5c501ceecbd96c36cacd0e79d319ff697d31dc6ada7e509ece4b7f708e7fbeecf08da94b2ff02f7fecfc502f3b1bbd501e1cbfcc366c5b8cd64000501e9019792ef03000901e901f182d903000501e90180c56ebbdd24e99f1edb9b168bf90e000701e901acbd02000601e9019b1ed1220c9f06001a01e901b80102000008090601062a18160101330c0202021400071601140203100818110718181403010c090201011213000a01be010ca329c309861dd9f194829b11e990d8e7dd088cf0a8af9305f8b09dcd9f02d9d08dbab101cfb08889b76cd0849da931b081f6871dd08193d109f080b19b08eaecb59308dd80b88302f8f9bcb102f4aae88101e295d7b766e6f9993df9fed522a2a8b310f2dcdd08ecedc304f2cef502b4fafb7da9b16edfe924f5a31edb9b1693950d809706929f03adc901d6b770a93daf1ed1220ca30a9b0a8b0983038101e701a5694d372321150f0b070503011312af010101b400290101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block78 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1307,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block77 (.nil))
      23 2087 0x50783010b9f28bf09861b9ab892f3f710a9bba4f8e10bd4bcd19fb307b5e0e29fcf05b8beb6fdcb03f1bef0b59102bccaf68ac501bdf9e0b9c363bfe3a49d2d9cfecad31b91b2ace50985e68ef7088bea9dcf07ff9391ff02d9a3b4c502d586b0d501cf959fc35e95a5cd67000501dd01b1e1ef03000901dd01bdfbd902b4fafb72e5c566fea921e89f1edb9b14a4f9099cb706929f0389bd1f000601dd019b1ed1240b9f06001a01dd01a50101000015061902170106081f032b02190101011016000b01ef01a728c709861bade6a2bebf10b58a94d8d90bdce2d7f69b07bb84cf9cd705bcae86f2f303f4a0f2d28902beac9ab49d01bf80f69fab6486ca90b52dbd9687bb1ba4da84bd098c9e81bf0891cbaad70884eb9c8702db998e9d02d6f989ad01d0a8d5ab5ed8a6e566000501ef01c88cf703000901ef01c1949103000501ef01b79d66fea92280a71edb9b14b3b109a2ff06929f038bd517000601ef01c31ed1240ba706001901ef011589010100000a1d013f191a0b02020801010c0000001a06020218300e0901170f031801030201011229000b059f01ab28cb09861bb7bdaaa3e310baf1ccc8d50be0f5dba1cf07bdd6c5db9b05bea5eeedc703f5d1f3e0c502bf9cecc98901bfc4c1929f64a9fdc6c12dcda1e5ef1baeadf0a9098fb9fae30894bbf19b0887d7a18b02dc93fb8902d7f2b5d901d0f2b09f5ef9e7b166000501de01d3a2bb03000901de01c2e0ad03000501de01e08966fea9228cab1edb9b14bacd09a6a306929f038ce117000601de01d71ed1240bab06001a01de01fb0101000013010104302b0233020d0401010201011500080b990114f502000bad28cd09861bbca8ee96b510bde5a8c0d30be2ff9cf7a907beffc0fabd05bfa1e2eaf103f6aab4a7e302bfd595d3bf01bfe6a6cbd964bbd7a1c72dd5a7d5891bb397e69f099187f7b50895f494bd08898da3cd02dcd1b1bf02d8af8bef01d1979dd95f8ac7d76b000501d801d8ed9d03000901d801c3c6bb02b4fafb73f4bf66fea92292ad1edb9b14be9b09a7f506929f038da71f000601d801e11ed1240bad06001a01d801f4010200000905130b0c1915072c0215020c12000501e80101070081000014e102000bb328d309861bcaebb9eeab10c6c0bca8cd0be99be1f8b707c2fab2d8a305c295bee2ef02c0fe90f2e101c0cbd6f88764f0e4b2d92dedb9a2d71bc1d5c8810995f1edab089a9cfea3088dafab9302de89d4e102d9e58eb101d285e6875fbce8c93df9fed51fe9cdc373000901e301c5f8e502b4fafb74b1e166fea922a4b31edb9b14c98509aceb06929f038ef91f000501e30138ff1ed1230bb307001a01e301e0010200000b010f01023010021d011d200b010e00000031060110080e09012a1f0a22000a099c010bbf28df09861be7f0d19e9710d7f6e3f8c10bf5d4ebfad307caf09693ef05c7fcf6d2eb02c3d087b1a501c296b7d0e365dafed4fd2e9ddcbdf31bded18bc5099fc5d99708a2eed1ef0895f3ba9f02e0fa9ba502dcd193b501d3e2f6e360a1aaad61000501c0018b8e8f03000901c001caddb902b4fafb75aca567d9bd22c8bf1edb9b14ded909b6d706929f03929d1f000601c001bb1ed1230bbf06001a01c001b901010000149b02000bc928e909861c808aa4dbb110e6b9afd0b70c8084b4a79507d1bcfeb09905cce8bac5bd02c5e9d4e5b301c3bfb2f08566b3bf9c9b2ec5f9e9f51bf6e2d99309a7cbc8b108aa888299089d81c6e902e3adabb302df80c2a301d59b9a8560f58beb6a000501c001a783f903000901c001cedbff03000501c00192b368b3db22e6c91edb9b14f0df09bef106929f0394fb17000601c001ed1ed1230bc906001a01c0019a01000501c0019502000bcb28eb09861c84f5e8ce8310e9ad8bc8b50c828df5fcef07d2e5f9cfbb05cde4aec2e702c6a1fdefe901c3e198a9bf66c598f7a12ecdffd98f1bfbcccf8909a999c58308abc0a5bb089eb7c9ab02e3eae1e902dfbd98b901d5c087bf6185ec9164000501c001accedb03000901c001cfc28d03000501c001a6e968c5e122eccb1edb9b14f4ad09c0c306929f0395c117000501c00139f71ed1230bcb07001a01c0019401000501c0018902000bcf28ef09861c8eccf0b3a710ef94c3b8b10c86a0f9a8a307d5b7f08dff05cfdc96bdbb02c792d084d501c4a4e39cb366e8ccadad2ede8bb7c31c85a0baf509acb5bea708aeb0ebff08a1a3ceaf02e4e5ced502e0b6c4e501d689e2b361a7acdd64000501c001b7e49f03000a01c0018ea902000501c001cfd568e9ed22f8cf1edb9b14fbc909c3e706929f0396cd17000601c0018b1ed1230bcf06001a01c0018801020000148302000bd128f109861c93b8b4a5f910f2889fb0af0c88aabafdfd07d6e0ebada105d0d88abae502c7caf98f8b01c4c6c8d5ed66faa688b32ee691a6dd1c8a8ab0eb09ae83baf908afe98fa108a2d9d0f102e5a3858b02e0f39afb01d6aecfed61b88d836a000501d801bdaf8103000901d801d1f4b702b4fafb76e48b68fbf322fed11edb9b14ff9709c5b906929f0397931f000601d801951ed1230bd106001901d801148201020000150108142a061501011816050d0402041017000701c50113f702000bd528f509861c9d8fbc8b9d10f7efd7a0ab0c8cbdbea9b107d9b2e1ebe505d2cff2b5b902c8bbcba3f701c58a93c8e1679dd9bebf2ef69d85911c93de9cd709b19fb49d08b2d9d5e508a5c5d5f502e69df1f702e1ecc7a701d6f8aae161d9cdcf3df9fed520c8c4c510f2dcdd08ecedc304d3c0d302b4fafb778cf7699fff238ad51edb9b1586b309c8dd06929f03989f01d6b770a93aa91ed1230bd50a9b0a8b0983038101e701a5694d372321150f0b070503011313f6010201be00270101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block79 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1307,2,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 244 0xfff0200050601f70100052201ed0213010401292908071811010401010d020203030214050200000fd71d00052101cf021d34141503410601110304480215010110050fcd1600053301c90100050601c70100050601b90100050601ad01000521019f0209100410072a05011d1004030e02030310050f9d020300000f95020100000f852200053d01f5021206180410131a0717260b010c050200000eef0205020102010810014008183c050302010110044c0311040118050eed020300000eeb3800050601e90100050601e5020100000ee302150701032d040219340f010411040101010112050ee102032000430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1291component_06Block80 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1307,2,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block79 (.nil))
      35 289 0x11e70200051d01e302221404290202030a0e2f01010c0511e11200053b01db0100051c01cf02170212060c28140e02220b02090110000501c70111cb0200051f01bf0211050318181f10191308100302010e0511bd0203000011ad0201000011892000050601ff0100050601f70100052001f502210201170112062b02010118011107020b0c1400062601cd0100050601c70100055401c50208071503041314641006021702180d030603121500055001b50201011e0c040918160101171911030302100510b31600051901a30212041b190e0a0f091514050412050e0510a10203000010a1020100001091020c0817120403302e0f02040202020e05020000108702030310090a0a04041418181c080b01011005108502034d00430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block81 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1307,2,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block80 (.nil))
      36 295 0x149902000506018d0201000014870700052501fb02040101010f07021008186e04050118180d010407140513f70203000013e92000050601c70201000013a7021a0701021404101c1c0e020811090b170006018101139302060118110712061204020f09140411000501b601051401f5020302052b130802541b192d0d00076701e50100053501dd02030501170117140517190f090d0407011200063501cf02100f092b010e3a10060101190c0512cd0203000012bb0201000012b3023e0307181818110205260601030b020c103000051401a1022c130417171b0e0406020b0c0c0502000012990201000011fb02050805010118041202175f1220181504100511f90203000011f3020503061916021401631304010e220d0209011205024c00450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block82 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1307,2,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block81 (.nil))
      36 359 0x19b10200052301f702061602110105012906010e03011e0c06050212051717000501ec0117d90201000017bb020e1c360413011a09010d0a0517b90216081e11030429061207150f01060204100517b7020500001795020806041e1105021826081a020f040301100517930203000016c702010000169d020901040112060118018e021c1417020e05169b6700052d01e50100050601d50100050601cf0100052101bf026e071906111b150213120c020c030107100515bd0203000015a902010000158d02230118261308040310081503020a020b1005158b3700053301ff0205301404041201011205011a0b0605011200066701f9026e2218160204110102151b0d03010701100514f50203000014e5020f2118181302010101120611040309080701120514e30219151c1809080105011503180d0206010102120514e10205000014bd022c0613021505010129040201020b04081005020000149f02016a00450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block83 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,true⟩,⟨1307,1,true⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block78 (.nil))
      29 3285 0x19dd020004000601db0118f884a995bf0efb9c98d9d90ad881ed899b12000c01c90103c880cf838906000601c3010291cd95e89f06000601bd017caedbafb105000501b8013a84ddebb905006801b301280aa703001a038401dc010005038401e88cfbc0bd0aa727c7098606e6c6ffcbd704feb4889df302a297d5999d01ae8e99c2ab5b99dccdb529ba9ebabb18efdf89bd08a59fd8bf07b5b9d9d707a9e9fb8702bcbdf39d02b8cdfead01bdf1f8ab56a893e53fa5fdb91ce2dbf711a1d0e10985b6bf048e8d9102bbd4d7699c9d67f7ad5cfdf51effa71edb9b12ccb108b9ff0699bb02e8d501d8b36ef933c31ea1210aa70193001a038401ee01000509e9010601d60118fcefed88910efe8ff4d1d70ada8baedef512000c01c40103c8d98fcaa706000601be01029282a2f9b106000601b8017cc6ecfcff05006d01b301270aa903001a03c801cf010cf9024af6cfc798b30aa927c9098606e7effaeaf904ffaffc9b9d02a2cffea3d301aeaffefbe55babb6a8bb29c2a4a9d518f4c8ffb308a6edd59107b6f1fcf907ab9ffdc902bcfba9d302b98ad4c301be96e5e556b8f48b3fb2a1f71ce8a6d911a4fdcf09879791048ef39f02bc91f969b0d3688bc35d8ffb1f85a91edb9b12cfff08bbd1069ad502e99b01d8dd70a933cd1ea1210aa90199001a03db01e7010300000006000602ad01198bb2b8e0870f86eb88b9d10ae0a7f3e08312000c029b0103cae2d1a0810600060295010293a1caace7060006028f017d8fa1e5e9050005028a013ab1e58db10500190285010503e3010a028001050a91010501fb0101bcda81830500060a910188bad7e90186e4eeb90900050a910156eb94fd55e38c8d54bdcfd13fd78fb13ef3ab813df9fed52dbe9da32cf6fa932ca0a3cf24003801c6013601001b01c60119ab01060404130a16050403020101100e01090106010114054ba297aaa0950aaf27cf098606ebeaecc8df0582a3d8939b02a3f8f9c2f501af95afa8935be0c3b9cd29dab5f7a3198386e19508abd7cb8707bb9ae6df07afc2858f02beb3ccf502bac0d78501bf85ae9356eb94fd3fd78fb11cf986ff11af8499098cb98705d0f49f02bdc9df69edf568c8855dc68d1f97af1edb9b12dae908c0c7069ea302eaed01d9db70a933eb1ea1210aaf01ad001901e0010cd502000810a10117f1020004000601de0119ddd6bafcf90fb89aa3b1af0b83c9d090fd0782a39bdca118000601c60103d6c39adaff06000601c001029aa8a9d09906000601ba010180a9cd8d9706000501b4013bf1a3fdcf05001901af010506ae014c01aa01280ad103001a02fe01f0010bfb024d9983b0f6eb0ad127f109860592de8be5e502abb6b3f48b01b3d3ebf8ed5e8db8c5b32ae399d9dd19d58fb5eb08c78591f907d3d7bea107c7d8aff102c6c7ea8b02c2c88ffb01c3f7f2ed5987fa8341a7fbcf1dd7fe8111e7fee760000501d4019eedb702b4fafb6cc98b66fea91ffdd11edb9b13989708dcb906b2dd02f49301dfa570a935951ed11f0ad12b001a02fe01f80100050aa3010601d90119ec9986d4ef0fc0f5b799a90b89e695928b07869e8dba8718000601c10103d8ccdcb0d906000601bb01029bc7d183cf06000601b5010180f281f68106000501af013c9389b78905006501aa01270ad703001a03ce01d3010bf3024dc4cb93fecd0ad727f709860595d1e7dde302acdfaf93ad01b4b99ca59b5ec2c5d6c52afbaba7ab19e3cd97cd08cbef87ef07d880a88707cbfab7b702c8808dad02c3fe92bd01c4e6bb9b59ba9af541cce9891de8dea711f285b160000502a401a19fe103000502a40186ad66fea9208fd71edb9b13a38108e1af06b6ab02f5e501e0a370a935b31ed11f0ad723001a03e501e9010300001901061218181610210103010e04010215000603e5010f071a15171c171917020a0b000a03d501b7020003000602930119fadbd2ace50fc9d0cb81a30b9082da9399078a98ff97ed18000601fb0103dad69e86b306000601f501029ce6f8b78506000601ef010181bab6deeb06000501e9013cb4eef0c305001901e4010503d5010a01df010503d5010501da0101c39fa69905000603d5018d9894eb018bbaf6db09000503d5013d01c1012e0add03001a03dd01b6010d0404230a0603020402020101010f0e010104020405010218054df092f786af0add27fd09860598c5c3d5e102ae88aab2cf01b59eccd1c95ef7d2e7d72b93bcf4f919f28af9af08d0d8fde507dca991ed07d09cbefd02c9b8b0cf02c5b494ff01c5d583c959ecbbe741f1d6c31df9becd11fc8bfb770005029c01a3d28b02b4fafb6dc3cf66fea920a1dd1edb9b13adeb08e6a506b9f902f7b701e1a170a935d11ed11f0add2b001a03c001db01040000050518150115051502191613020213000c0df801179102000400060284011a8e89e1f7ad0fd59fbae19b0b98a8e0ea81078fbcec94f5059cb593cb8903ddb8a0a3ab24000601e001029ebbacfbcd06000601da0101829afd95a306000501d4013ce1f692bb05001901cf0107a1a5ebfb05000a01ca0102b5e1f9a905000501c50101c4b0f58101b9edfbff018e81bba3018ca2f8931400050385015aafbcff59a1efaf54bdcfd10c003901a4013001001b01a4011790010bc9024eaa9da5e6870ae52885098602afe9cedca701b6a5e2b7b15fbeb9d3ef2bb3d4b1e11a85b2d18708d790f0ad07e28a9ef507d5f4c98502cbae8aa702c7a6edd701c6e8b9b15aafbcff41bafcab1e8fe9d511ed96a35b000501d501a6eac302b4fafb6e95a766fea920b9e51edb9b13bca308eced06bee102f9cf01e2c970a935f91ed11e0ae52b001a02f401c8010400000006000601da011ab9d1c4ff8f0fefb0f699890baafeafedab079badc1aea705a590a7b38303e3d4e5a4b902b3e4c0ba8d02a299a395ef30000601aa010183f49bcfe106000501a4013dc7a6bee9050066019f01270af703001a02f701c1010ba7024facf4cefdad0af72897098601b8d5f3bcbb60dde187a52bfc899acb1ab0ebf6ad08e5ced28f07ef84dca707e2dadfd702cfd6f48d02cbc8f59d01c9b492bb0184e0eaed42a897b91ec28ac7128afae155000501d801ae81c102b4fafb6fcd8d66fea920eff71edb9b13dce108fbcf06929f02fec51f000501d80136d31ed11d0af707001a02e601a00103000001070081000a000701d901d1eb98bca90ffdf3c1f0ff0bb5adf899ed07a1faa9cad105a9fbeba5d503e78fa888cf02b5fe8dee9b02a4a2e4ebc901b9feeedbdd0184ecf3d3e761b6a1cec33dffcfc99f2ca4a6c6cd4a0060018e012701001b018e011697010b8f024ff5c1c9b4fb0b8128a109861ac8fdc3fb08edd4c1a907f69e8cd107e9e8eca102d28a849b02cdf8a48b01caecb5dd5c9a81933df9fed51ede80b141000901cc01b2808702b4fafb70b39b66fea9218e811edb9b13eee70983e906929f0381a31f000601cc01851ed11a0b8106001901cc010b8b0103000015e102000b8f28af09861af3dbf3dee710929dc5b8f10bc3f0c3f1e307ab9988a5bf05b0df9792fb03ebfaebfba102b988adb79502a796c0e3c701bbebb4edf362b295cbed2cdccfd1831aeae2fdb508f8f6a9e70880a883bf07f3e2fdef02d5b8819502d1a0ffa501cceeb3f35d8fa39d77000501c901858bdf03000901c901b7cae903000501c901c29566fea921b88f1edb9b148889098fa706929f03858d17000601c901cb1ed1250b8f06001a01c901e001020000000b9328b309861afdb2fbc48b109884fda8ed0bc883c79d9707adeafee48305b2d6ff8dcf03edabed89dd02b9f8ffcc8102a880db85eb01bcaeffe0e762d5c981f92cecdbafb71af4b6e9a108fc92a38b088398ca8307f6cf82f302d6b2ee8102d29aabd101cdb88ee75db0e3e973000501c90190a1a303000a01c901978502000501c901eb8166fea921c4931edb9b148fa50992cb11000501c9019901000601c901df1ed1250b9306001a01c901d101000503ac010b9528b509861b829ebfb6dd109af8d9a0eb0bca8d88f2f107af93fa83a505b3d2f38af903ee84add0fb02bab1a8d6b702a8b5e896fd01bcd0e59aa162e7a2dcff2cf4e19ed11af9a0df9708fde09fdd0884d0eda507f88585b502d6f0a4b702d2d781e701cddcfca15dc1c48f6d000501e30195ec8503000901e301b9fd9302b4fafb71ffb766fea921ca951edb9b1492f309949d06929f0386df1f000601e301e91ed1250b9506001a01e301c901010000120d0329080d0c12050f0729060103011016000a01d0010b9928b909861b8bf5c79c8110a0e09190e70bcea08c9ea507b1e5f0c1e905b5cadb85cd03efb5aedfb702bba1faeba302a9a082b9a101bd94b08d95638ad6938b2d84ecfd851b82f4cb830980fc99810887c1b3e907faf18ab902d7eb91a302d3d0ae9301cea6d7955de384db3df9fed51fa181c910f2dcdd08ecedc304bbc9af02b4fafb72a8a366fea921d6991edb9b149a8f0997c106929f0387eb01d6b770a937fd1ed1250b990a9b0a8b0983038101e701a5694d372321150f0b070503011315bb010101c600310101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block84 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1307,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 276 0xfff0200050601f70100053101ef02030514231f020103141c18010c050fed02060d0402190a020c141702020d0c18090e0212050400000fd72c00053c01cf0215030114080f35072903110301010e050fcd1400051d01cb021d0318131d14020101240c0d040401011200052f01c90100052f01c70100050601b90100050601ad01000523019f0273030101242011041f18030806020202010112050f9d020300000f95020100000f852400053501f5022508330e0407180b160806020c050200000eef020d01080404142424181701030904010810050eed020300000eeb3000050601e90100050601e5020100000ee30202010301020402020318341f04692e150114070214050ee102032200430101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block85 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1307,1,true⟩],1603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block84 (.nil))
      35 299 0x11e70200052301e3020d2f011c110101010d0b1303010112030301120511e11800054301db0100052201cf021503040f030217010a1f05010114041802070709140502000011cb1d00052101bf021f4d0d0203010b0b0314030103070b04100511bd0203000011ad0201000011892200050601ff0100050601f70100051c01f50217013b0703020d051f0207020c020e1100052601cd0100050601c70100055401c5020c0d040201041346020104080c150c07071300075401b50204040201181204022d030a3d01010e0510b31400051b01a30224180a0a040a07062e02010211030201100510a10203000010a1020100001091020f0a0201300b200301191502010907050202120502000010870215072f010a0d12041b13050c09040e05108502035100430101000100
      (by decide) ⟨801, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block86 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1307,1,true⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block85 (.nil))
      36 299 0x149902000506018d0201000014870700052301fb020c0c01300429010211071401030907020304120513f70203000013e91e00050601c70201000013a7020e15031813050b09041e0e0607030a17000601a1011393020104020203121d14016404140a2f0f1200073a01f50219060118171801110402160311060109020b0201141700051e01e70100053701dd02410516041305161a1812060405081000083701cf0204031c120c0e75021603160e04090e0512cd0203000012bb0201000012b3022a0e13050c0a180218180207020607013100061801a10212180806170c0d140331020709030103120005370112990201000011fb020c0704010926031818240b1108010e0511f90203000011f30207064904100102011103041507050f011005023500450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1291component_06Block87 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,2,true⟩,⟨1307,1,true⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1291component_06Block86 (.nil))
      36 359 0x19b10200051f01f702120c020b070617160317310b0a040e051713000501f70117d90201000017bb021a1b03160212060b0a021602190208070107120517b90212091b020a0d013a0806100809080107100517b7020500001795020b0806110106180a0e1107180c0c02080e01120517930203000016c702010000169d02120e18110403290601041415156b0006720105169b0300052b01e50100050601d70100050601cf0100051f01bf02240e0c0c1d040d260209050701010e0515bd0203000015a902010000158d0212020b011806400118011a1401020e05158b3300053501ff021d021912051911040f1d030607070108101300056201f902030101010112061602483a0b02011128010f120514f50203000014e50203040103015a05030a0b018b3503010e0514e30209030c3e0c0a01010a0e101101080601100514e10205000014bd020c090544011901011121070107080e05020000149f02016500450101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem rankEight1155Head1291component_06Block88 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons hcut03 (.cons (rankEight1155Head1291component_06Block73 hcut04) (.cons rankEight1155Head1291component_06Block72 (.cons rankEight1155Head1291component_06Block68 (.cons rankEight1155Head1291component_06Block64 (.cons rankEight1155Head1291component_06Block83 (.cons rankEight1155Head1291component_06Block82 (.cons rankEight1155Head1291component_06Block87 (.nil)))))))))))
    18 841 0x71201d702010300093001e30201000019d5020109000c09c4011f03020e091914041404090d011902171011000909a7011987020004000601db01199a9cecfeb50f8fde8e98d30ae6d5c0ffa912000c01c90103ccf1eaffe306000601c3010294c4a6ccd506000601bd017dd99d979b05000501b8013ad4a79bf305006801b3012801001b01b3011986010cc7024bced6c6fb9f0aa927d5098606eff0cca2bd05859fafb2f102a5a5c48bbf01affcf5d3d95c96e299c729f389dd891991ec9e9f08b0cedfb507bfcfbcbd07ab9ffdc902bfefe9bf02b98ad4c301bff6a5d9579ebfd73ffce1f31d8a959d11b9a6ab0991e9b50493debb02bf85bd6aacbf688bc35d8ffb1f85a91effa712cfff08bbd1069ad502e99b01d8dd6ef933cd1ea1210aa9019a001a038901c3010400000006000601db0119a8f0c0f4c30f98c3c0c5f50aecf9ae8daf12000c01c90103cefde4d9e506000601c3010295e5899ca306000601bd017ea2a78ced05000501b8013af6b4b0d505006801b3012801001b01b30118e3010cbd024bfad1c2ddc90aaf27db098606f3f091d9fb058896c097a702a6d085f3a901b0e39d91ff5cccaddee12a8bb7d9cf19a0bb82c908b5beabc307c3fdaffb07afc2858f02c1a9e5a902bac0d78501c0e5efff57d19bd140a1fad51d9b899b11c3b8dd099791c3049693cd02c0befb6aeaa968c8855dc68d1f97af1effa712dae908c0c7069ea302eaed01d9db6ef933eb1ea1210aaf019a001901dd010cb1020005038b010601e20119fbf59cbcbd0fcaacddf18b0b90c4c387d1078ac2f0bf8518000601ca0103daec96ad9b06000601c401029cf48db4dd06000601be010181c0b4d29306000501b8013cb7d4a6ab05001901b30107a9e9fb8705005001ae012901001b01ae0117b1010bdb024df3dfd5b5b70ad127fd09860598e49fa5d902ae96a5bfd701b5a6fcf3815efc84bc9f2b95bc9bb119f3a490b708d18c85bd07dcd6e98507c7d8aff102c9c7cdd702c2c88ffb01c5de95810185fced8141f4dcab1dfaefe511fcf6a309b59fbd05d7c3bb02c8da856dc8d76b9efb5ff8f31ffdd11effa713989708dcb906b2dd02f49301dfa571ad35951ef5200ad10aa70a8b0983038101e701a5694d372321150f0b07050301130bd8010301b200210101000100
    (by decide) ⟨646, rfl⟩ (by decide +kernel)

theorem rankEight1155Head1291component_06_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1291,1,false⟩],1293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1291component_06Block88 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H1_R2.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1291,1,false),(1297,1,false)] 1299 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1291,1,false),(1301,1,false)] 1303 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1291,1,false),(1303,1,false)] 1305 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1291,1,false)] 1375 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1291,1,false)] 1293 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1291component_06_closed hcut01 hcut02 hcut03 hcut04)
