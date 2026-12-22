import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
  private theorem rankEightThird11component_78Block0 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨281,2,true⟩],559,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 413 0x636013fc1a8d5cb2bfeddf48701aaddd8bce57095f8989901eef4f2e0f701dbb2a7ffb34990e2d591070196f61aa72c000e019f016fc5fd96af028091be87bb01b7b6e09bc12597a9dce501febdc8b9eb6d888ce1f724adaef5fd0701879319c32c0007028401b686b091e14f9495f29501ae90f6e3af019ea68486cb01fda2e4f7e50196b0cad89901f5adabc9b3070182ef19b303020089028ee3bd8c8d018e9bbf84b14df7c080c302a1a1fbd1af01e0fdfccdc160b5fec5e52091ffc1f7077eb01994030200896200090101030190fcd5819f0286bbc096eb08c3fdd0d130a9c780b56b88fccb9b01e0c7e7e0e7029ba79dabcd0772f418ca0302008974c3e6beab0186d1d3f7e702aeeee6968526ebf7bfb901cf8989ddd701e196f797934b87d2b2b107709818ae5d000635010303028becf4a0c946e68ac39d0187d980abc701c69dedefc3028790e3d7ed4289f9fac10182fcefe2eb0769c3188503020089030301bceac3be8f02b5f3b8e19b238affd9e13ef8ebea857bbda6bbcb01f4c69bded702b18ad6b09d0764a317dd030200896500590101000100
      (by decide) ⟨279, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block1 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨281,2,true⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block0 (.nil))
      47 505 0x192d1939ef71bb7f08ea3019be9af8af901ae99e6e2fd72cd959ad301b7b282ceff7be5b186d50702c18c1fdb2d000730018bfdc18bc336d8c2f2df6cefebc1ed2ed4c0aec164ebe8fdcf0fc6eae4eb45de93b3f90702aaa41f9f2900063501018cd78892ef01b2f2e5a0fb01c680d3e88171aadce9a50184b8cbb0ab01aad4a8beb701bde29785bd070299db1ee62f00086a010701cb01c4f3b8d9b301a7ddccdf8f019992d6e1fd41d192f39133869cf5ff15f0b0fbdb07a5bafec90701f2d11dc72b0006300125809cae8501b1d08ec3891ce3dd95cb0caadee4d752d2d7ef99048e9fcc9d4ab698d6df0701ecb51daf2a0008650155dc93acbd1eab8984a175f297fe9301b69ea1a1bf27a687ffb101d6b4a5f39547bc8cd1870701d5e31cd12b0006320178d390b7895e83d683dd01c6e6acb18776f7fd978301dfdad3c4ad01c58b99918141d988b0ab0701cbd41ca5030200893000050101030194b8bcf08101beceef99b557fa95f58f01d6bdacf1ab6fe8d3cd850199ff85f6b933aaacd2930701b4d51bd10302008901d3ede3adc701858896b4b301ddd5b1c6a901f1a4cdf7ed49f1e5ece301fb8c9c90cf53d9b485c50701acde1b95030200892f91a5dbf90191cd98f68d41b5e1989765fed890d315e7a0b2dd78a393ccf1288bdbeefb0701a7e31b820302008903030194005b0101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block2 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨277,1,false⟩],659,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 543 0x5a1d0b4add70da4cec5832bbbcbf49901e0c5bc8f9d01fedcb9beb302bb8ab49cdf02d9a1b1cbf50732e110980302008931000601df019e82a32df297bf48b6b38d5b9bb6e175dfd2af1eb3e7cb38f8839907059cbe3ba4030223000501c701e3ced9af0124c7b5019ced0b0007630105019c0102b9968aadb3029b83c3a38f30c8cacdfd038cf49fcf9101a2b9a6f9ff0184a6dfefdb02d0cf91bac90701fff3f3039eff31000a01a80168e3d3ed01058cd83ae00a000664010489e3b8fb0123d8e9019bb903030e000902980194f091dfc70284b1af8cb304b8b78399a90186fadb9fed03bb80aface302aac1ccd9cf04dec7a0e6c5072ec60fe10302008932000601e501030306000185d7cebf0104e5f639fe03030089030303e087868303f0f9b09f03f9b2c5ad04ac89c48104b4c2d98f04c5b583ab04cdee98b90721c9bb0199b43f000a0196010697a9f090f7069af2ddd6a3069cd794b8f906a7b1dd88fd06a99693ebd306acdf81b0ff06aec3b893d50729e90f9c2f00062901060068ebc7d57598ff99308a81fb5592a8c71083aba91cb0e2ed6ded97cf0753ab15d10302008903030000030302898bd6c5028de9c7c9029098c08b029eb2939702a0e18bd902a5befcdd02a7edf59f071ff3c00197b9030200895b000501010504010303060047e4f8eb549be1a75ab795c57fdbcef90185f783970192adebd30198c99ff10704a4fe38a60302008900000000010700813500270101000100
      (by decide) ⟨329, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block3 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨277,1,false⟩],595,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block2 (.nil))
      21 496 0x506010d03c70157fed589010692a03dc80a000702b001b7b0bea503cea694a903d9e0ffab049ec281b704a9fcecb904c0f2c2bd04ccadadbf072affe601a2f003022b000a01b10135e8de82830280eeaeb89f02e6b196d3ad0199cbf7b68101ff8edfd18f3399a7e7ab0198dc9082b90702acfeca03aef830000b01fd01c69ee8e2bf04be93e38d8b02a48f81b102ea82fe819503a5fdbb96bb049df2b5c18704d9ecf2d6ad073deb11a52d000802c80145ddc1dd6c8da6c17fa598f36ef4c39f01828cb5d124fc96b5389488e70705f9ae3da1230006029d01029f86a1d10129d1c201a28b03030089100008018a0101eea9eccccd42858cbef101b9aee2d8834fb8ceeeef01c6e2a588811abdc4faa50191e79b93b70702a3bad103acec2f000a4d0132ebaf9b0105df9d3cd603030089030303030eedb7dddaef01cfb5a2d8fb06bb86d1cc810ccbc9d296a511b79b8189ab049998c687b70984e9f4fabd07289acd01a0c543000e3e01619397d48902abfaf98edd0391aee9ec8701ac81e49c830291b5d4f9ad39aba1b481019edf9291ab070299ba9c03a8df030200893400064e01030302000a3d0101e2ececccdf02a894f3d8ab02cae8f79e91049ae18cc0f504bdb59086db0582dd9792a705a5b19ad88d0735a710be030200890303060003030303063c00280101000100
      (by decide) ⟨297, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block4 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨277,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block3 (.nil))
      19 537 0x30c9f2bd589bc0a132c78a9336c1b9bf10ed83b138bed19512ea9b8707018fc718e222000a02aa010294e9aed70136faab01adb0030300891000096901d891b8d5e1010380d8b203cadc03030f00084d0170daa68f0107d0854195030300890303030310e99af6b49302c780ac88ef0fa5a996df9d0c9dc5d7b5b1058cb8b29fdf0ad9d3f7e0bb03c8c6d2cae90735b0a301acb643000f01ea0199b2a0c185699788e2891189bcf2cb01d6efa8d5d77ee1dce69902b9e29ec79d01e1d4d2d7df0702f5d1f903c8992e000901ad0107390177ccecaa970295a293c1c35d82f0d9d927eef9b8dd02fde3c3b7f30da4fde89f02e399c7e7b50750e512f9030200892f00090601052f01060073e1dda979a8b2fd3ee5eae74fb9ebe314f7a3cd1abdf9a15ac7978b077db617fd23000601b501063f011186fcdb92d902f19a8387ed06a3d380c5b705d7d49eb0f3098a8d9beebd0feeff96e9d113a1b894a79b0730828201a7f131000a4001030303030282bef484ef02cddacae2fb02f3a8b6928101d5eecbcca501fbbcb6fbab02c6d88dd9b702eca5f988bd0702d08e9403bc97030200893a0006710102ac83ada9e70195d5938fd302e8b9bad28903e1a5d5a2cd789393c683049ddbe2caef01b4c9a0eea50747a812962e0008360104a38cf0f6cf21d9d7b3db02e8d5e9dba104bbbdbaadc502bae3edcc8b038186b392970180ace6b0dd07459611ff030200890303063500220101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block5 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨277,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block4 (.nil))
      21 615 0x303030306002ea4e4ecef01deeee2dffb78d4fbe081028db5a9c6a501a79bc2c6ab02d7e5c0b9b701f1cbd9b9bd070182b416a334000a01b5013ef091c92df2ba9d25b3cec759fb80c351bc94ed40bebdc137ffd1eb0709c7db458803022400081601029ee3eced014481c901b6de0c000c01b70102b2a3cfb4f902c0e6ccad8d01a6abb3a99701d1f4aa91d337b9918ddd45fc8e85f101eefaa481fb0703dc8b8503e3be30000a01b60101c2aad689a711a4f1d49302c986f8f8c901c69ac5988d6dd7d2fdc302ccf6e887af01f4b3f5ece507799015dd2d000801b601030352e48db35a94878f28e8f5fd3ef8e3910dcdd1ff14fdcbdb4dd8d6c90701a9a019e5240008029d0105029b01bdf9c0f90140e5c401b4c30b000c029b010199889bdfd502bac082a99901e5c299edfb3382decac702a9b8adcfa97fbcdcd8ed2abef49dcf0703c5c6dc03ddd12f000a029b010296febbbfff01fd9bbe81cb1ea5a6acf102f585dfdcd501968fc887fb7caccac9c702c1bfe4dfed077193159b2d000834015e9281f8f770879ea0a37981ecb3f901aee1c1a9fd01b7dc8fbdd301c9d1abe4ff01d2cbf9f8d5076bf914fb2c0008350102d8e4edbeff01e2f98b8fcb01a88399f7f1028992bdaad501ce9ccc92fb58b0e9e3c71dbaf8cbed0766d214bd2d00062a0106006bc99edb42f888d72ecfbdd523eddfc90fc594c75685e2c341dd97c10701969219980302008903030000030304a3ce9ef10139bd9201b0ab03033c00063b01030303037c9480d1ed02848fd4f59102c88dbf86e329b1aaf0cf6daf9582a101f5aae9a5c502b9a8d3b797070392abfe03d2c6030200893700270101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block6 : (⟨[⟨3,3,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨277,1,true⟩,⟨421,1,true⟩],775,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 155 0x13a9020005080113a8020006150106360110ff020300052301fe0100065d011f1901d91c05471c14400808010c0e0007010106560110d502000810010636010fa5020008360117014d0b01b90740182305100828010e10000942010ecf020300050c01ce040200000303000003030eb30d00061001030300000400050801d30401000003030dc609aa008203030dc309a9008215003f0101000100
      (by decide) ⟨387, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block7 : (⟨[⟨3,3,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨277,1,true⟩,⟨421,1,true⟩],633,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block6 (.nil))
      43 108 0x3030303040006680130850200054b0130840200084b01299b02000c1a01229d040100000600060e011dbf0401000006000633010303198f0401060006190118a104010400050701df020200050a01de04020000000003031687040100000f00050101030100530101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block8 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨277,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block5 (.nil))
      20 369 0x11060105018201060052b684a8af6bb4d5edbb029fa79b8cc11bbcd6e2e501cfaf9c81eb01e8adedc6f74db9f9ecfd07019e9417e12e000a01ba0159d996a15eb2ecd53096d8ef3ea3dc8b1087c8a514e19ed947d788f30701abea1af9220006018e0109180183c0bd830144a6ef01bcd2030300890f000a01c7015df1ebd4b717e1e9f3e3018cbdf5f3b901e9d68ab1bd2ee9fcd1930298a294d0bf5db686f09507049cadb403f38d2e000a01890102cbe5e7a39701f3b6e094c316e4d6e2d96ecccd8bdd01f2efcfaef3019ac0c8a09f029ee3cac3b50701948b17920302008903030600030328b0f0e30109a39c46eb03030089460008410109d785ece29707cfdcb6bcc30f80eb9ee1d908eaeefbf0dd109bfde495f30e94d4adf09f04dc9c8fa5b50743b5c901bbb531000c4101030303036693eeefa10184cacb97d50193e5f9abef01ef8a8ea58b01fea5bcb9a5029cdc98e1d902abf7c6f5f307048ebffd03efed030200893900210101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block9 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨277,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block8 (.cons rankEightThird11component_78Block7 (.nil)))
      28 343 0x303030306004b96e9d109a4f3c513e9afbf5384979b06cde5951bd6dd89269b99830701a4ce1cbe28000601b4010841010aa69dc1c48103e8d0b9e9b50881a596c38f03b7b4c0c1ab07d0899d9b850192bc95c0b905ab90f29a93074294c901c7b33100063e010a01d50128b8d7b28701fff09de5f35bec899fe901c2d2ecfbad1eced8b5a301f6869ee98f52828aa3850704ade5af048fc92e000c01d601019283dda1b71b98f2a7e371ca81b6b930d6c9e0bd018787d8ef93109cedf5bf66cdfd84950701c59319bb03020089030306003300050101030100050901a4cf04010400060801ef02000003030181ee04020b00062201568104010400160101081e0106180102e9afd0ff0142f9b201c4c503030e00083d010303030337cfa2acc301abd8c884df01e5dd9af0ed12c58bb9c14cc9dea5cf01c0d383fdeb01fad7d6e9f90704b4c2b6048880030200893700150101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block10 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨277,1,true⟩],1573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 344 0x30306bf9bfedf309997ceab10d7f2e6912589a0b4f505c7fbccdb2fa1f79ca70fe0d2b48d0702b2e93dcc2b000a330110d4bc8e9902b697f7ad30a1d5f3f705c6e9afb333b2a7abfd25948395911e84f189db0702abfa3da02900063b0108010105019801a092fca11dbf8cf8d526cec9f6ef27cb80c48b30dabdc2a50d998096d916a8bd94f30702a2e53ce528000c0197010eb6cb82dd0ca582a3c10b9c9df3f304e7c3d69f03dedfa6d101cd96c7b544b297e7070296a83c90280008310113a8adf18b0499c0eec733e4d6ada506b88fa5d93683a4e4b726f4b7e1f31fad81a0d1070294d23c8329000a32010bb9d8bbb12ac6c0caa502e0eee9df28dba1aebb75cfcdf52082b7dce92fc8ebe4a307028fb53bf528000c350128b9cbbb8722bac582f31fbb81e6e90dbdeebead0abeaba2a304bfa4ea8f01bfe1ce85070288903bb10302008900002f00050101030100470101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block11 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨277,1,true⟩],1447,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block10 (.nil))
      37 388 0x30308be87a4831ae3cbe29f0bf798d1ad12e9bbac8103fd889b8f16a2ccd9ab07b699c8b90702eda240ac2b000a0193010ebad5cee913ba9ef8bd15fa83cda724f8dfcaa327b8c49f8d2cb88dc8e12ef7f29dcb0702e9e2409b290008300106c4dcf9b725e9cbdce3058ae4deb90296f4a8bd11e9abda935cfc8dbf10afb3bf950702e5ab408a280008300167a4c0cb14c7f2a48706869095e510c3e7c099028285b1f715e2d395b307a0f187910702e0843fe928000e370107f3bdd7e5019fadbfe916cdc58feb02d194c7f717ffac97f911ab9bfffd26d9b3cfff0702d8fd3fb72900083901080199010dc884b7cf23ffe9f4db15eab2cba126af8ef2c51899d7c98b2ed1bd869720bc85dcdd0702c4d23ec729000831012ef2b2a8a31ad78ee3bf2a94a0f18d20d7fe82e130959090af1bf9eccbcb2bb6fed9990702c0ef3ea82900083101119ce28d890aef8cabdd07d8a1bb8727fea1df8324e7b6eead1eb9e18d811ba2f69cab0702bee73e980302008900002f00070101030100470101000100
      (by decide) ⟨723, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block12 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨277,1,true⟩],1281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block11 (.nil))
      40 252 0x3030303040009019c01d2b3f7d329f78182af0dede8a7dd12a4d187f121b6f7cd9f14c085b7fb23d2abfda90703c2aa43e728000c65010d96d6d9ed2bd6e1bd910f8efa96e312ffc190cf229fc6c2a114f7e4cdc52497e9ff970703b5c043ac2900093001bddbda9b11d1b9e29702dad5c6950194c99e891e9f8bc28731c38a831dbc85ae810703a8d2439827000e6c010baccca4d1179eb2b4c51d97a5bcbf1386a9849b18ff9c8c9524f1829c892ae9f5a48307038cfa41ef29000c350127e2c092bb25afe6a7b72496b9b1f51cfeabf0e91be4fefba719b2a590a31898f89ae10702f9d640f10302008900002f000701010301004d0101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block13 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨277,1,true⟩],1125,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block12 (.nil))
      37 382 0x30322c2f8d9ad16bccf9ad1239693e7a324bcca838f0bdcdbf7e1258fe591850caff785d70704ce9648ec2b000b330186fcb8f50c9ffa93b90cecb980db10b7b290a71183f0fdc9129ceed88d12e9adc5af0704bbf7488b28000a33010be1fb86d719eca78b830dbbd9b59910ef96929d04bec8bcb312c8f4c0df0698a6eaf50704aac747c329000e680120efc6c7850edccdb88919c8c58ccb0afac297d715e6b9ec9903d3c0dd9d0ebfb8b1df07048eb846d029000831010ae1e5a5990ad4b3e2ad1edcc984f71eb4b4bcb30a9eedd6fd0a91bc94911e99d1b6db070487c246a429000b6a01066501c2929ba1159dbbd3d51e8b90afef019686898b0a83dae5a51bdf849dd924ccd8f9f30703f0b145cc280008310109fed8c99528ddaf88d923b1beecbb03aa9dc38727b4e49ee91cdd83e6ad17b193ca8f0703e7db45a129000635010501010325ffc0d08b1a8acb99c7149090bea51ae7889ad914eccdbfb708f7d888f302fd9dadd10703d3ae44b8030200892e00470101000100
      (by decide) ⟨562, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block14 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨277,1,true⟩],1011,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block13 (.nil))
      35 348 0x60101076c01a8dc91bb17a1b1f2b71b9ddce2f510cc8ec5e914c8b9b6a71cc18f97a320bdba87e1070581a64bf82800083501053701b8a0e4af0bee99b8bb1bc0b7aac110e2a1a6e520b4bf98eb1ceab7ecf709ce92cefd0704f9fd4bc0280006370108019d010fcdeffde902e58593bd1febc0a6a71cebf0afa316b7bafa8d09ced08fe1039a9adacb070582a34aee29000a330117bb9c9fcb07fbf1cf87129feba6e507e989b599128d838cf702cdd8bcb30cf1d29491070585c14a9f290006350106330109beb3b5f122f884c6e50bb495a79f0f9fd989fb1bfcc1d2b51195bafba91df2a3c3e30704ffd04a28000768010701010302a280c6f919a186ff8d129daad7970d8dbfefd30689e3c7dd1d88e9fff116858dd7fb0704e3b2499e2a00063101030304bebae5c70c8cf2efb30ff48ef4a901bfbea1ed05a6daa6e30cf592b0cf10dcaeb5c50704dcf24985030200892f00430101000100
      (by decide) ⟨505, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block15 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨277,1,true⟩],879,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block14 (.nil))
      38 293 0x303030304d4f793f709b2f5c9a31ab4ecfbf90ba8f7ebfd1caaef9ed303e2fda3ff14e4f4d6d50704e0d352af2d000c35010a83e0ceff17848adbcb0ebeb3f9f117b3dacfd50eee83edfb1beeadfac713a8d798ed0704eac651a329000c350118fbd5c6d308eca5bdaf1083f388dd1cd2f9acf105abfbd89f13db96eefb1af2e4baa90704e59550df29000845011301010320a28dcfab1cda8bd1e70abe8a938520d6859ab90eba83dbd70af281de9319c6819fb10704fdff4de02a000a330111ba8eebd106a5c99fc511a083edbf10ebedf19b1be6a8bf9510d1e2f3891bcc9dc1830704fa944dc2290008330103030bf695d6c512eaeaadc905c6fdbd8b1aa4fbc2970d818ed1d913f5e3a8dd06d1f6b89f070580ab4d87030200892f00490101000100
      (by decide) ⟨439, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block16 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨277,1,true⟩],753,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block15 (.nil))
      35 296 0x30305dce0e8810bb1e8ffb501d4d3f78f12d3ecbdab08f6d7b5850ecbdfccb904eecac493070487e758fb2b0010390113a7fccdd70dc6acde8317dceebe9906b7feef9d10cec0cfb30aecf0dfdf1583b2bff50704a4b257a029000a3b01086e0119ff90dab3189591d48f17a09290fd11e294fe9110ed95baff0f8396b4db0e8e96f1c90704bfca55a929000c350104caf4849908fffaedad18faf2a5f70ad99ed9b31ad49691fd03c8b4f39113c3acabdb0704c3a455812900083901070101030cdfd1afef15b586a9fb19dfe0e781179ff6c5a51bcad182ab07dffcecb70c8ad7a9bd0704d5ff53c22a00083501030303031ac7b5e9a908cec7dcfd0e98abfae712c6cee5e31890b383cd0697c4f7a10be1a9958b0704dcac52d3030200893100430101000100
      (by decide) ⟨376, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block17 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨277,1,false⟩],631,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block16 (.nil))
      38 235 0x303000004000a0101060401096c01d0ffe7b70bcf8ee2e309ce96a0b914bff9c2bd12bf8180930ebd8ffbbf0cbc97b9950703aeac5d8f03022a000b018101a7ceccf111bac8e9e5148485f89f0bf990e6fb0ec2cdf5b513d5c892a9169f85a0e30703caf75bf62800083701050101030fa2fbe5f9048094e28d16d8aca8970d99c2a4d307c88ee2dd14cef2e6f10efdbfa4fb0703ebb85ab403022c0008150115abb48ac50103f2d95a8503030d00063501030303030c91f8f8db13c998b2d717a4e88fd514d4cdfdc918b09ddac706f1c4d4c30acd94b1c1070481f859a9030200893100490101000100
      (by decide) ⟨315, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block18 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨277,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block9 (.nil))
      18 344 0x14f2d6a731ccd79318f6afc920fde28d08a7bac32581bbaf0cab93e507019a911e8922000601c1010841010b97eae0b4f7028ee9ddbea304a0a8daaaf903dda3cae6fd05eee2c7d3d30a91e0c1acff0ca39fbe99d5073cfa8301d2c03100103f013fa7f4e2c17e99f4d3f5019dd2f4cccf66b49aa0eb0185ed9a99c501c4df9a8af901e4989a83d3070499cc8004acf92f000e0194010a390175dfac8eaf019abac090bb01ace88a91c1279fe484e539cdae85eb5ea8c287f770d68c88fd0701ffae1bed030200890303063200055501060033b6d3810109a38d4cbf03030089030303030ab4a1d2b2bd0abc91dbc0a103a4bb80929303bc8b9bbbbf0adbd1fff7b10ae3c289859503cbebadd7870740f5e001cab245000c3e010303030301b3b0b49fab01d3b6b2a1e701e3b9b1a3853be5bc8ab94be8bb8bd76beeb98e937bf1b88fb10704a6b1be0497be0302008936001d0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block19 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨277,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block18 (.cons rankEightThird11component_78Block17 (.nil)))
      38 56 0x12060103030303060500062f018201000b1301888b65f2008206000b01010301ff954cc60082030303030c00470101000203000000000700
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block20 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨277,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block19 (.nil))
      15 248 0x3030303060003030600000043f7d481010184dc1fd516000e019b0102d5a4d8e6ab0b9891cb84e703b4d48bb08504f3b2f0c3b90994e9a9d2d705d2e2a38d9309f498dc9cb10735bba401ddd4310010019a010199a596ccad0192f0df91d1018fd6c3b4a37cb99d848f799f81a6e172eac9ec856fd0ae8ed70703ead08804caba030230001279013dc5c1db010189961fb0030300890303100008400108efd7f7bfc925e78af09d08a1cf8dfec70785bdbafcc302e0c584d4ed06b7b4d1bbc10292bc9b93eb073783ab01dbd6030232000a1d01030303037ea2df9ced0103f5f89c04c59a0303008915000a0c01020302000d0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block21 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨277,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block20 (.nil))
      17 216 0x3034dde1e8900820a000c01b3012194bb1b8405000e01b301018ca3aabac70102f288c604fa9e0e001001b2010501ac0196e6d0e705e98294f30489addde95cf7c5cd068ee7c0e302cfbed2cf6fea9bc50704a8f024b5030200890203002d00060e01051001060401060002030303060003030600000040b2d0b111edcda51bf1b2df15bbc5bb1fbfaaf533c6f5e93dcadba30774da20c803020089033400053a01050101032fc4e1118800820800081d010303030346ecf0a4e50103ce92b204db8a0303008915000a0c0102030200110101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block22 (hcut01 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],279,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons rankEightThird11component_78Block1 (.nil)))
      38 297 0x382e19bd10bbff8c505aaaf87bf039f8afedb01e3baad9505c6d8eac9048b8899830704e8bd25c8030200892c0005029601090601020306030007370101c99dc4a3068186ebdf04c2afd88d02ffbcb18101c0e59daf05f8cec4eb04b9f7b1990704839823dc290008370102030303060007e7f8f78104cfcebdf506f99fb6cf059becb5eb07c5bdaec504ad92f5b906d6e3ee930703caa122de2f0008310105c9e5f09b05abddded7059cd9d5f504c2c1a1a904b3bd98c70495b587830486b0fea10703b59122b603020089020300000303330008390101a4cbb9f6a50192d2aec0a932e1cf91ab01aadee097b74aee80e8b938f4f5b2bd0186ecc9abbf0702f5b520fe0302008931000701010300000300202201020302001f010105040103030500000000000800
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block23 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨271,1,false⟩],663,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 453 0x4ee6a4ff01059b913bb30a000701be01efaaafc303d180d3df03c1ebe5ed02e6eed2c102d7d9e4cf02b9b088eb02aa9b9af90724bdfd019d942900073d0105750101c589dedcd536c7dfca9901c9ecb180fb01d3b1d5c9c702e6d6a780a901d894a7eded02ebb8f9a4cf0701ffb1eb039fe70302330008630104ccd8fcd8fd03879e83bee102a4c0c6f1d303bca4d0daff02d9c7948df101948c9af3d531aedea6c7072fca0ff703020089320006018e01030306000185d4b8a50104f3c13acf0f00075d01cef1da830122a8cd019b8c0b000a5d0101be83a6df8d01bfb68dfbb104cf8480c5c304d39cb69aaf01c581aaecc101c6b49288e504d68284d2f7072adf0fb103020089030306005cac94d30104d4a239ef03030089030303d3c4a0c50120cdf401998f030300890000590007018801050184016fed97eb0104b19238f50303008904c1d5dfff08eb90c7cb04efcac7f105cbb497d501cfee97fb05f9a8ffc701fde2ffed071ed7fe0196cb38000840016eb4b7d50104a9cb38d70303008908e6beacc102bbab83f505bcb9b0cf0b95dfbaeb01e9bde5c507ebdabef90aece8ebd3071ea38f0195fd0302008900000000030306000201008148002b0101000100
      (by decide) ⟨331, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block24 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨271,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block23 (.nil))
      19 586 0x384b59dc0a502f8d58caaa902f2e583dfab02cfc4d09db702c9d4c7d2b902bdf4b6bcbd02b884adf1bf073f9a11bd2f000802e30170a48df95af0fa8d0fed809750a8a4d305a4aadd70c5f6f125c1fcfb076f9617b421000601a601063f0110f9f6ecaba915e2fa8c9efd0d97dcb7e8e705d3a7cee3e31387c8c38dcd01f18d9aa1a10fa5ae8ecb8b072ac7c201a3ef3100063d01097d019be5c0cf9f12b0af98eb56da9cbdd15eccc09ab501a2f6adbf9b02abca8888e702eff3f5adcd0702a9f4ce03b12d000b0397013e8a9cc50182cd93c921db8f8b6c90b4970b9eafd94fe1a6dd7282e29f076bad179722000a01f90101ecffe5ef01298cc601a2a703030e000b029701ed90f9bcf302b784fab8cf029bfefaf6bd79dafde9d15ed4fea7bf28c8ffa39b0dc2ffe18907029fd7ec03adb62d000601dd010601db010b3c01cf848adb8503a3cdffdc893a84f998cb04dfbedaa3d701f5f5d3e09901cabfc8e19d0488d2c4a5df0736be10d62d00073c0105019901060003a3eca4dead60bdcc9bd104fff980a2a302f6ffd7828f01d5a8aae0e104d38cb2c68503b1b586a4d70733f110af30000629010600319ff48761f5fff335c8ede93e9ae1ad11edcfa342c3db8f1696c9850761ce16d30302008903030000030302aef9aed702d897838302ece5ed9903e8beea9d03fd8dd4b304a6aba8df04bafa92f50725af82019eca5700083e010303030302d5a1998ee102c2c0aedd9502b98ff9c4af0280edbaafcb01f7bd8596e501e4dc9ae59901dbabe5ccb3070285c99003a3c8030200893a00230101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block25 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨271,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block24 (.nil))
      24 414 0x63a011dc5cbf4ed3fa6b5a4915096e9fbe301b5b9a689cf01c6a9dae1a101e88ac490c501f8faf8e8970752ca13942c001401fe014ab2849f010781b840930a00070284010305b7c2a7b1e311c58dceaaff0dabc2be9fcd08d2e1a4eba104b99694dfef10c6e1bbd98b0cad96abcdd907318a8c01a9dd3200063e010801f90102acadffacb501bab9b0ecf902bcf4aacd9b02de81818ee769d1b8ef8902eec7acafcd7a97e48fef0702d7c6d603c18930000a01f80114c1f4acdd0386c48cc5c10ffaafe9f306eba6e49f01bfecb2f0d102a3e2a1b501bba4eeade70748f212b02b0008340102d5a3f5c6d524f4c4dc9903c7e692fefb71e1a797c70494d2f5baa901e4a3c4cfed4c8bec9acf0746da12980302008930000f0601054801060070d3e5f30106a3d53e9e03030089030303e9e1f2e703cca1ddd303bdc1d38902e58193cd02d6a1898302b8e0f3ef02aa80e9a5072bf9d301a4d63c00083b010303030312d193cbd102a889a987c501ebda80e5bf028fd4f5999b01d3a5ccf7955ac6fcb3891e97d491830702b3d3c803b3d70302008937002d0101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block26 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨271,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block25 (.nil))
      20 584 0x2dda4e69f9d028cc3edda8101e493b1b7b302f9c3d6cfdf02d1939aad910280b2a1e7f501d881e5c5a7077be715fc2f000801b70103034990a2e50109acdf44fe03030e0009340199ba8f910387ecf18502ff86a1ff02ca9ec7db02c1b7f8d502afeadac902a7848bc307429d9301b6c2030200892d000902c0018be1e1c9f7029f97fca7a324d395d5f9019ad5f1edfd01e4b0ff9cd333c7a5f9ff7da2b3a8d50703cfcc8803e2f22e000a02830101a3b8ebcbe5018b9dbabbe97f8fe1f3eb36bdcec3f72aaff5fbf91294c4ebfd0686eca3ff0773d315b92a0008330153c3bb8a8d01d3b8a3a2b140fbcab2c31bebe983af02ae9daa8bc109a3f8abe5029bd5b9b3f7076eab15982b0008350101f3a5b883e503939ba4b3e92aa0c9b3eb518cbdabf701a187b3c3f902c0fd9ff3fd0390f8968bff0768f514da2d00062a01060025cc969950adafad65ddfbf70cc487b321f4d3fd4cd5ed916286b9db070199bc19bb0302008903032a00063f010cb9d6a0dfc90fb6bf83909d07cf90daf8c710c5cb828ac308de9cd9f2ed0bdb85bca3c103f3d7948beb073ae08301b2a331000f0193019ec1babcff01ebdbabf1cb0292a8a4cbf101a68dece9d501ccdae5c3fb0299f4d6f8c702c0c1cfd2ed07039ba09a03d7d731000a53010514010040eef2950107e5d341f1030300890303030306eebfd6e98104b481e9acb50396e2f2ce8f0f9fed82b8ab0e82ce8bda850bc8909e9db90aaaf1a7bf930736c7c501aea903024600081c010303030301abb6aefa850102fdf4e903cd9c030300891600230101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block27 : (⟨[⟨3,3,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨271,1,true⟩,⟨457,1,true⟩],759,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 117 0xa12010fa3040104000a2101050801e304010300050701c901000508010dc80200081701071301d30100061301d20100061301030300000c970600060801960402000607018501000508010c840200070f01c10100060801c00402000003030bb708e2008203030bb408e2008215004b0101000100
      (by decide) ⟨379, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block28 : (⟨[⟨3,3,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨271,1,true⟩,⟨457,1,true⟩],631,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block27 (.nil))
      39 131 0x30327bd040100000a00090101031cfd03000527011cfc040204000653011aab04010400084101030317a7040106000507018101000508011580020008240112d90200061301d8040200000500061501129b0200050801129a04030005170103030200061901030311ab0401000010f9020000030310f8040213004b0101000100
      (by decide) ⟨315, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block29 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨271,1,false⟩,⟨457,1,false⟩],459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block28 (.nil))
      29 147 0x3030200050185019ceb0200050901019cea0402000007000901010333cd030005080133cc040300060701dd02000003032edc04020a002a0101081e0106180102ff99add10142bfd601bedc03030e00083e010303030301b0f8ccc8cd028fddf2aaf101aacfe09c83019dfe87c2ef38eff5b4810197d59b96a532c78987b70704a8a8df03f8cc030200893800050101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block30 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨271,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block29 (.cons rankEightThird11component_78Block26 (.nil)))
      26 424 0xe060106029801053501b6ca8a87f501a7c182deb95ffcbf89db02c1f4b0bda701faafece8c96ba6e5bf8d23e2a1eaaf0701a1d418832c00083601028aa2d0f4ed5692dabc9101a8dde7dbe302befaa6a1cf389fa2c9a101ddb5bd88c502b080caa897070197af17b32e000801a7013e8399f101099ad347ce030300890e000641010c89d9be9bed02ae9895c79105ddfcabdce309c1cbdbdecf0cf1aff1f4a10395eec99fc506c5d2dfb5970742aec601bdbd31001001c20102869aedf4a101049a948603f5a80303008912000801a601053401fdfd80b502b38fe1e0f955f7c7c99b01f9eadcdae71cd2c2c38902cbe4a7a3cd6ecc8d8bef070185a516c2030200890303060003033f99c1b353ebe78f5e94f9fd36e9ab914192bdff55e4e3db608df6c90709adfe45ea030200895b000840010abe8eb8c9e509c9ade491e93af9bcd5eb0f84dfb9edf705f6ab92b1f90581cabdf9fd0d9b9e90fdff074387d201b8e030000c3f0103030303019d8e8684c302a9f6eabcdf33efb4d8ed019dedfa81c101e4a2ac9dcf34cfa8d5eb7b83daf1f90703e6d09f03e8e70302008937002d0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block31 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨271,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block30 (.nil))
      22 477 0x63a0135d4fa90f5489ac083b901c8d9c4a0db11f1d3b0a70192b0d7cdc901a4f69dc08d36fcdf95af070285821c952c000702d20107680149a18c9b0108f1d54dab03030089030303c6a585bd013e9bd501ccd01c000e02ea0126b0dcbb890189ecbce1dd3ac3e5f58762e9f8e98313c1a1fcad76fd82a38127d4abb6ab07049de396049d2b000901b201093201003a928d8b44b7dac749cac1a513b0d9d918c3c0b722e98df327fbf4d10701a2cb1ce623000601ba01084101068ed7f2819b0ce091efd59701c381adef9506f1c1e69b890a9a9ee5858702a5eba2898305cec8a0f381073fb3f401c9cc3100063f010b01bb0199e7a198bd01f998bfc4a11efff4da9333a2b5ddbf62fb84f3b101c2aca39f9501f284f2b5870704a288c20495b12e000c01ba010181a49180cd01c2d59382f101e3add48483018a999ae2ef01aaf1dbe48101eca2dde6a5028cfb9ee7b70701c9c119df3000062a0106001f9a92d731a4c7830ec5899944e4a69d2284e8b3348f9cdf11afdef50701a3ba1cb10302008903032a000618010484e0cae50141869b01c6da03030e00083c010303030301d8aca2e7915d89a3f98501a8a2b7c1ff488ee0f7db0193a7f4c0d51884f5d2c9639e899bc30704a9f1fe048ddd030200893600250101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block32 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨271,1,false⟩,⟨367,1,false⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 174 0x3030303040007050107018a01062a015ec304010400050701ad010005080149ac040300060701b1010005080144b0040204000656010303369704010000030312c60bbd0082030334b50cc4008218003201010a46010840010bcbfe80e68d1aa1bf86b107c8c3dd96c30cc8dfd4f7af06eff1b487c108c5a5b1a7e502ecb790b7f7073af39b01d4e9030232000a1e0103030303018af1ae87c101048aaba604b38a030300891600070101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block33 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨271,1,true⟩],1583,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 346 0x501d40196f8bea326a2d291bf07f4aa9b8d20ffe0d4e102d1b8deaf2dc5bbf1cb0f9793fb990702b2cc3df628000c3b010635012ae280d1fb3481d88cf70485ccaab51fe4d2dba924b4beb8e72dd495f3e332a481d1a10702a99d3dbb29000c019901178c80dccf0bdacfaddb0681f6d6a119cf8f89c513f6b6b28b08c585839702ecacabdd07029cbd3ce529000831011ea3c29aa911e69bf9fd0bc7c8e9e71c89f688e315eba2f8cd09adfcd8a1038fa9c88b07029ae23cd729000a33012fe9cdc2ab1edb93e0e7319dc0d0853485a6ebb910b4c09ad735b999f99311e8b3a8b1070295b63cc929000c35012bc08afbbd08bcd8c3a12e8ad4a793339fe6febf21de8de2b135eab0aa9524a8d78e8707028dfd3c8429000635010501010324c694a09514e48683d928ecd0b5bb31b9c8e0870dcef091e935e084f5ad11f5aca78f070286c33bcf030200890000030303033400470101000100
      (by decide) ⟨791, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block34 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨271,1,true⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block33 (.nil))
      37 355 0x30301b69e8f9317f4e8dfef0bcae3a89d1ff3eddab113c9e8a2df2a88b2f3bb1ddeadbbe90702f1e340f62b0008310102f780bfcd2eaa94cdf12cadfa958320c4dbbfef1ec8c187811ad08c95a518d3f1dcb70702eda040e4290008310111d8a7bce902d8f8debd1387f9afa715e79d94a326969de58d1796ef86e127c5efd7cb0702e7ea40c329000e01b4012c8ee8b0e50102e0cf409003030d000e019b0121b0c7e6d50bf08fdc9919fb8d96fb0b9097f7c7199b95b2a903dadda7ed11e5dae2cf0702cbea3f9f290008310125cbf9f4b129a5e397a5128ecae8df1d9c86d1bb0684eea2f509ded7c5e924cfd997a30702c7fd3f80290008310106bde6b7f31ddca4efcf109afdabbd23d5ab92d1169483cebf2db2c2869b1ff19ac2890702c5ee3ef02900063901090101031aaa8eb7852f8c9ad0891feeb99ccb2af78ee7d71bd9adb49930bbb9cd9d219dd899df0702b9cf3ea3030200892e00490101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block35 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨271,1,true⟩],1291,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block34 (.nil))
      39 295 0x8019d0126b389e3c10cad8b88f514bc92dbcf1af2b2cbeb2381ba9ec508fbbbc3f9118ac396d30703cca644c729000c66010fa5f2fcff21d5d1f1cb15b68d8bf121d6c1a9d515b6fcc3fb27e6dbb8c71bc796d2ed0703bf97448b290008310129e4e3a0d918b7b39bed25a4c999b71ca4958af32991ab88bd17e3fb83d124d191819b0703b28543f729000e6c011995c8f48b04ebf58dc727bef6daa517a9e6e6d90d94fcf3b725d394ccf31bbeaad9d1070395df42cb29000c350121bfc7efb923aff989cd24a891d6d729f9a5a5932af1bdf29d2ce1ef8cb12dda87d9bb0703828541cd2900063901090101030abea6c1d11aa9a3f5c5229ee2cfbf22e5f8eb9b2adbb7c5950bccd2f98913c291d3830702f5ad4187030200890000030332004b0101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block36 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨271,1,true⟩],1131,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block35 (.nil))
      38 344 0x501d401d9cbabd713edebc4831f92def099188585f99d23a9f9a5b314be99bddf1fe38ce9f50704c8cb48f028000a330117a8cf85ad0bb5c0ded105bbf9cba307e2efd78f01e9a8c3e11bf6bb9d8515fcf489d70704b6ea48a829000e680119bbb2c987149fe0a8f32590a8b8e915bdb1d8ad26adf9e8a32192a7c88f0b868d988507049a8c47b4290008310110dbb5dba31badff92bf0cffff8e8d05c991f3e11ec9dbafaf01eddba6cb1aeea4e29907049382478729000a690106650122f1c8befb19a18bddf72fe1cdb50bd0c2eaa91af1b099e711a0f3b8e320c1e0e8a10703fbb046ae28000831011eea97a2b7029f99b9e31cbdd985b917e4dccbbd09bf9dd79315b89eaebf0792dfba950703f2c146832900063501050101031b9ce59fa91dabc882fd1eb2f9b4e724dfa1dfe325e6d391cd27f5b5f5a128fce7a78b0703dddb4599030200890000030303033400490101000100
      (by decide) ⟨565, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block37 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨271,1,true⟩],1031,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block36 (.nil))
      32 352 0x66b0114afee94b911adc1b2cd0fecab81d706e5a4dc9305a48eab9d02a1e1c9b160cb98bb0704cee94ce328000c35010ccc90cef506f894d1b91595a492db0499b09aa712b6bfdbc90ce2c3de8d1affd39faf0704d5954caa2900107e011a9e11ad0082030300000a000701a101ef8bc1e922f7d9e7bd1cea98faa71bbce3eba315afa2fe8d0994a1a3e10386e0b6cb0704d8bc4b8728000c3501119389d5eb048cc4eaa72185e5f4c51daedaf1f916ebb8bc9709e4f3d0d303a1d19af10704d9964aed29000839010701010304fecf9ac30efeeecadf13fefea2ed0ddfcaf3c112dfdacbcf1cdff9fbeb21e089d3f90704dbb74a852a000a33010b9cbfa6fd14adf584e118f6cff3d30ff1ec8cff14bac6fbf11dcbfcd9d52294d7c8c70704d89a49ec2900083301030320ccf9b7bf0a90cece8b119bb5b9b1178aa5fd951e958ce8bb07d8e1ff870ee3c8eaad0704db9f49d3030200892f003d0101000100
      (by decide) ⟨515, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block38 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨271,1,true⟩],885,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block37 (.nil))
      39 257 0x30303030985fdede509f1cac5e90aa7b0f1eb0cea96f9f70d9ffda5f90e8bc9fdfd0ec1b0a9ff0704b09052952d000c35010b9ade98c113befc81f508dbf3f6cf03de9fb2eb16e5c5a7c5019fb590f914a6db85d30704b98551d129000845010e010106019c010ddeb9eb891cb0e3d1dd03c4e0c5870fa6c5f98316cfdaecad058cecd3810cb681c6ab0704c59a4ece29000a32010db3cac18b0bb5b5fec70ab6abdda504bbee95d903bce3f4b701becfb1f33fc590d10704c1da4eb028000a330114cea6bbc70cdab5ddb308e0bdaea911e4ddd3ed0deae5a4e305f6f4c6cf01fcfc97c50704cd824df4030200890000000031000501010301004b0101000100
      (by decide) ⟨442, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block39 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨271,1,true⟩],759,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block38 (.nil))
      36 296 0x8390116d2fac2ad039aa2ffd106a197dea318cad4968f028b87f4e10898f1b2850b9fe690d70703e1b6589b29000a3a01086d010ebb96cde10ca8f6e8950b9fe6f5af04e987c4cb03dff7d1e501cdd7ec9944c7f9b30703ffe856a128000c35010fa5a9b8a306869fd3bf0ef18fc18d0e88dbd2e116f3cbc0af0dd4c1dbcb16bfb1c999070486da55f929000839010701010319d1cbf5b518f88389f90ad2c9949b08c5eed1e71691dfdc8915b896f0cd0792dcfaef07049b8354b72a000c35011286958ad304eaa2f1af1ad8afa4dd0fc0de98f108f2e58c9f1892f8b2fb11c4ffa6a90704a5b153c82900083501030303031bd89d9b8d0f8c87ffb108e5fdb1c31cabafdeaf1685a590c109b98ff4e5039385a6f70704a8b853a3030200893100450101000100
      (by decide) ⟨379, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block40 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨271,1,false⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block39 (.nil))
      39 214 0x60101080c010608010a060100000303000568010da7dfb7c30686aecbdf02b5d695ed04b7f592c1679cdccf11ac9db0eb0ddbc4faf90703a29f5bb328000a330105a8ce83fd1798c7c5e11490f1e6d301e2efabff16dabeccf110cb938ed50dc3bdafc70703a7e55b8429000a3501030303b1a29899129e9b99ad0dbc91d9f709a0e4ddb304bedb9dfd13abd49f910ec9cadfdb0703b89e5aa62b00083301030310fda48f9b14eaf8db970abce3a1951685e185890bd7cbcb870fc5a0978305978add810703c0bd59f9030200892f004b0101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block41 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨271,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block32 (.cons rankEightThird11component_78Block31 (.cons rankEightThird11component_78Block40 (.nil))))
      31 75 0x110601075d0103030200052d01820100080101050b019f8963f800820303030301b18c63ba0082030301d4a95bb400821a00110101171c0103030303060500160101000203000000000700
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block42 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨271,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block41 (.nil))
      15 190 0x303030306000303060000003695e39b017d8720811500106e0132d6cc0fbd05000e6e0164b0f3e8bf0185adbfb38b0195ebe598b121bafbf89531f9a1ddbb52f5eda88763b4938dad0703dfcc9404d0f42d00146e0124ded599010182821fdd03030089030f00055a010501010334b5d10ed900820800083d010303030352d3d6c1e57f9ea1a9e927f79dddeb01add6fe95f756affac9f90182fac5b1fd2bd3c1e5ff0703e7809b04cbcd0302008935000a0c01020302000d0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block43 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨271,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block42 (.nil))
      19 246 0x4e8e6e8c505c4928bc905f1e7dd8b01cdccf89701fba2c9d902d6cdecdd0384a3be9f0704e6b526b1030200892d00064a0107018f01050e0143c022ce00820600080194011d9ad81fae00820700080187017b9f93fdfd0102df909405819c0d0014019d0105849baefd04e6fdf0e104d8af91d30480d6d6ff03f287f7f103d4eab9d503c69bdac70704b58f24e8030200890203003000060e01051001060401060002030303060003030600000022a7e7b1016cd120f503030089031c00053b010501010311f49e12d800820800081e01030303030188deed84a70103bb8cce04e1dc0303008916000a0c0102030200150101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block44 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨269,2,true⟩],589,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 468 0x8019c015d89c4e9a73bcca6c8932aedd7b7c901d09dcbc18d01bfbefcb0c3019e81de8faf018da38efee5070193bd1ad42d0007028301b4eed4f4e94ac5ad86bd15b0d98fa701ef9cf9d8a301ba88a5e18d4fdefdf2e11acaa9fbcb07018ee71ac40302008901dae8fcd9f501c4c4c9a4b930cbeca7db01ffabd8cba76bb2fbcec9558ec8998d01d2e2f1e0af070189f41aa303020089600006010105630187f194e3973ed795b6c301a9aff28ad901ecadacd9dd38bad0d8f3028dec8a819f59f9ae80b5077db119d62b00052f01cff1ff830286b9df919f648aa2cbad019ad0d5810182cfc79e8f61d581a1ab01e389f7eab9077ab619b92a00086c0101c9d6a794910284c7d8da8502a280b1bcff01a78adba8db01c4c3b48bd501ffb4e5d1c9029cedbeb4c3077393198e2f00063501019fb6c5c48701b5abfdfbf301c0a6da97e902828783bfad028d81dfdba302a2f798938f02adf1f4af85076db618e52f0006660103034694ecc0bf02a792d1a78b59f0aca9b10181a7abfb9501f1e69eaebb019582ebe4870285c1de97ad0766fc18b0030200891e94e2be8101b3f8a2c7b55ed398a58f01dfd083f3ab018aaaf9d18502a08eb9dab901cae9afb8930765cb18a403020089030366005b0101000100
      (by decide) ⟨294, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block45 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨269,2,true⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block44 (.nil))
      47 408 0x30302000902e20180a9a789cb41a08dfb8721dbc1b3e52ae38d83990b9ec0bbf70192b8bea8b372f3f1e191070288e21ef02a00086501e0efe3ad3286a29cd150d0e5c5a33fa0a5a18f5deae8c9e1019affef9b8501b9cab2c3d7070281fd1ed62a0008650115acd3ada57fddafa3a901b4f5dd9eab4dc4dee8b70182dd8ce3b919ec9fcdbd4f84cdc8bf0701e9a31df42b0006320101bdeed78cd10181d5ceb4c563c98a88bf0187b8b3c69b69abef9a952d92e6c2890f86a296830701de9e1dc62c000a01940167c7f48d8971b6abc5dd04f7ab858722c2d1af830198f089a8ad01a2dec0e181369fc0a0ab0701c5921cee03020089278eebf6ff0189cdbd97cb01baece5e7f10d84f9a7d53ea4a1f7fb01a0e2f398c701d2829be8ed0701bcbf1cb0030200895295dfa6c17adbd1e3f5018efecb82cf1bb1f58ceb2fd4eeabc5589ae0e8f96cbdda87d30701b78a1c9c03020089018e00070101030184bbd0bda3149597dabf01d69edae88d7fc88ffee147b4f3cdaf01d1ab9aa9cb019997fdf8990701a4d81bbd03020089030334005b0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block46 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨269,2,true⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block45 (.nil))
      40 371 0x203020306050007350103de87e69b14c9ef970595e8fdb5019fada28906a0ccb0a702d78eb9a372afbde10704b29725a82700093701030303060004f3a198c903d298f29d0381d4df8706b6a9c0c305e5e5adad04c4dd878103f498f3eb0703f48724a42e00082d0102f9f4ff9302c1f6cfef02a5f7b89d7dfcaab161fd92df29fee3bb0dffcbe90703dd8023fa030200890203000003032f0008350165c5949dcd3ef2cee3f12bc9ac878356f9dca1ef43d0b9c5811cfdf48ba509d4d1aeb7070397bd22ba030200892d000701010323fb8789af5eb9b59fbb7bd8ccaac17eeda493e5019c8cbb9eeb2aa4b6dbf747c3cde6fd0702deb121902b00073301a4d3d4cadb0192eae695d73196d8b1d501ad9bbaa5c94bc7acc1c739debe8cc30189c9ddbbc10702c5bf20d2030200890303019cb1f7eae701a786df98d35184ff89897183b592cd1b81d5838325d6bcb0ef0186ad83eea50702b3b420960302008962001a01011a1c0102030200190101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block47 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨257,2,true⟩],617,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 518 0x30379c2e1d8d101cbacc8aac579df8eeabf7a97e98e9b28caafce957ab496a08928e6dce08307019cba1be22c000502bc0180b6e0dbbd01e5d598efa1019bb2c4af9301d1aa8bd6bf018787b796b101eca5efaa9501a2839aea870701978b1bc02f00086c0106039b017794cdc6af01f6ee97e7bb01b3f2a2fbc127dc99ece501eab1d8f9eb64b9efa1f721bdfab5fd070189af1af0030200891dd487cbfb01e8b993c3f701c8d3bbe2b509f1ad99a901f4bc90f2e701b4f0e1afe301958b89cea1070186901ad15e00086a0101d8f7c0f2b901e1a88490cd01e5c0a5dfd701fed1efba930282ea91899d028b9ad4a7b1028fb2f5f6bb077e941aa42f0006330101f8d4b3c19f01aa9ff9e6eb018385dcf9d101b0b681ebb501899be4fe9b3ae7aba3e713cd8eb6cd0777f019f92d000801c9015deac29b970185d3b7b4c308c281bed97ffce18add02ebab94f32ad4a0ae9f01cfcecbbdb50770e819c22a00056701e7a0c4d1a90290e8dbdafd0193af94ece7029087da89e30192ce939bcd01bc96aaa5a13edce3b78b076fa619b52d000665010299e5a1a1d5028687cf839901fc98e5f3fb01c0ffef98c701b7918689a901a3b3b3eaed0199c4cadbcf076bbf199b0302008901ead1c7b18f16acd4bc9b01d7e48b8ae101b28992be8547f6d983cb019f9bd697d735899cdd9d076a8a198e0302008963000501010301005b0101000100
      (by decide) ⟨308, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block48 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨257,2,true⟩],451,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block47 (.nil))
      48 466 0x37c6abc58328ceeaa29f7bd3e3dcad4eed9ff48101a1f299ae8f0192fad88bab30fe9daeb90702a28820a92b00076601b6be8af6b513cea29ef979c7a5eb9b01b78ad3cce765d2dfa1897a93eec1cd28dbfa95ef07029ad0208e030200892e00056701b2a2ccbded65eddbe59101a08ae6f6e37bdb9be8cf01b5f8a6faa169c3b6a1c501a3e0c1b3970701ffc81fa72c000630010191c4a7fef97bfcc7ff8d7198d7ff9730c1b7ffd325ddc7ffdd1095e7fff105b1f7fffb0701f3bc1ef7030200892e0008019d01f48b88f101bd85f1ade501becee4c09f01c88497aefb01c9cd8ac1b501ccdef0e6a901cea7e3f8e30701d7fd1e9b030200894298c3fdd701b7a9c3ee831bd79b819901a4efb1ed9d099d8980b37eae88f0df01b8f6c8e8f50701cec01dda0302008901a1dc80b1e931c385f1bd65dbdef4a701c6a5c8bfa321f3f4fc8d018aa5a781e101bebe8084cb0701c8c91dc503020089019300093a01b98597b89b019dd0a29897018ff5e7c8953dd787e8892ffccd988714c7d7f88306ed9da8810701b4b61ce1030200892f000901010301d19dfa9ebf01d697f4ed8b01d8d4f294b101e7c2e2809501e9ffdfa7bb01eef9d9f68701f1b6d79dad0701a1c91bf40302008935005d0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block49 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨257,2,true⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block48 (.nil))
      44 319 0x2030303060003cb97a8b106bacbaca501aac3bfdf03b0fddcfb04e8d7def50190a9f4a902c883f6a30704a3ec25fd2f0008300101a0c4e3ab02a789e4870695e8c1a502d2bf89d906c19de6f770eaadf304dfc98b9107048acb25d1030200890203000030000a01d00129d9f7a2d569c6cea09940e0dbeafb6eeea4fbc74688b2c6a90185f589c3ed5d8f978ecf0703beb524882a000c019801798aba8987048dad81f318a1ede4e901919cf2b6ad088ba4cca330b4a6928f44c8e6f5850702ffef2229000762010184bc9897930ae8f3daef1f81ecc49d019897c1bcb10aaba496df32dd95e9bb46f68ed2e90702e4cc22952b000631010ef8ebcbff25b89498cb30d7e8bef17495e2a4d57fb5b6cafb0195f4df97c701a194b3bded0702d0e521d6030200892f00090101030100360101101201020302000f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block50 (hcut01 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],259,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird11component_78Block22 hcut01) (.cons rankEightThird11component_78Block21 (.cons rankEightThird11component_78Block43 (.cons rankEightThird11component_78Block46 (.nil)))))
      17 296 0x203020305000203050003c6b7abed3495bf9104dcd3cee30197bd8ecf05bffb9ea102add9b1c564c8bb97070589a7288c31000b3201a48bf5f703a3fe87e303e3f790d961aed1fd01a1a7daf302a199ecdf02e192f5d5070587c027d427000c3e01108d04e10082030306000485d6bf9904cad9b9ed01e3e3c5f703b2ecb5f34bf6c1fd0190f9bcd104bcf2ab9b07058284279e320006019601065a01020100120198010504010303050300050e0138f822fe008203070007680119a7db258400820700065b0103031be8e6c1b30102c5f2990588900303008900001500090a01030100084101029481bbdf06babe98cb05a9c5bbb1058c9fa3b503fba6c69b01d9b58be748bcaecd0704d98e25fc03020089020300000031000504010303060300120101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block51 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨251,2,true⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 470 0x30303030400060395011ff0b1ae870180eba6d0f334c3a5bae95de98dd4ad11c18cbea372bc81e18f269480cb85070190821bc22a000502ae01b684a6c4b375b5ddea8f558eb9bcfd0191b0e3cb917189bf9dff30baf6c3db1093d296c907018cce1ba2030200892e000502b401f7f0babca101c9bf8db2d52fed8ba4ef01a9cbdb9a8b0ff9d98ca501e6bb8394d94ce98186f3070184a11af42c0006310129a5e48ff701adfcefeba301f0a8b5d8f966ff84dcfd01a9aacacad322aaac9eff64d5f28cd5077dd61ac82b000801cc010acda1ecaf0198c2f3eebb01dfbddcefc15fe3ccafe501a6deb5b0eb1ff6c48ff766f1ad90fd0776a31a900302008946aab1c0910294f3fdbc8501f0d99ed4ff17b8e5eadb028a9d90cdd501c1e7d2ffc9019dccf498c30774d71a835c0006680101d29d84f49d01dd8aeb838101e2c1de8ab302838b90b6df0288c283be910293afe9ccf50298e6dcd4a70770d819e80302008901bcb0e1d6e701cae7dc95d301d28399b58901fda888f1cd0284c3c691830292fac0cfef029a95fdefa5076f9b19db0302008966000501010301f0c184e68169ecbbf7b501bb87f5c18f5095d6f7ab01a1b190c1851adcc7d2b96bf8819c93076692199c03020089030332005b0101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block52 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨251,2,true⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block51 (.nil))
      47 459 0x303030365be85ebf501a89ca1e2b911cdaef9db21ea81f9a743998ff4c90185f7abeb8d01a7a6b9e6af07028bf7208730000702ba01bc94b292e122cea1e5950192aca780af3edc90dbcb01aeba95f6e514f485c9990184d28ae4b30701ffa01fd52c000a019501058ec5ea99728e89e9ad45ea98c1f701da97a3b3019afdccc9fd42b5e9fb911691f8d3db0701e2b71ef7030200895bb3d7ecef029781b0fb01a1f4cfd68162cac5e5a535fc9ac7ab01a98bbdceb77cbd92b0bd0701d8bf1eb5030200891380d29ed1018acfd496c501c6b79592bf0190899ba69b01cbf0dca29574f29eb08901b0d9dfac830701d2a31e9f018b000c390101d8c489c5d32796bf8aaf01a8b4f999dd4896d8c1f101c9b592d19f1887c895fb0199a682a5a90701bd941db90302008931000901010356f9f4849701c28d81fcc3109883e1d96a92e8b3dd019fdcafaff323b0f8919f58fabf8db50701a9b21cc9030200890303019acdcab5f969ddab948d01c695a1a29733c4c3bcd3018ffcb9cadd5f8c9aa8f101bbc490b6fb0701a4831cb70302008914d9fc86c501c291afd5c92ac9f1b18b56a9dc869701ad85b5edd96c99d1b0dd01c2f5ab989f07019eb31c95030200890193005b0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block53 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨251,2,true⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block52 (.nil))
      45 365 0x2b59fdb830497a4ebff01f0c3aaad678ac98104eff19bcf22ae98ab04ab94eaf90704a3ef26c403020089020300002f000a01cf011fb1cee59d48fe8b908118b4e7f9b30abb9aa1df64d0f9e39103beb3b5f55dd492f7a70703d48224f7030200892d0009019a018ce4e8969f359edcbfeb09bbd6d4d12ef6f887b50393f29c9b41d4c8e0e715f1c2f5cd070392b823c029000631017cd2b78f8b018cc3d5e6c70194bca592a529c692afd931bee1dbb741b080b2f349a8cfded10702f5ed22fd2b00063101019ad8dd9dd748ecdacc831ff6d9a39968ccc89c9d3fd6c6f3b3018cf7bfd8df6481beaff50702e18a22bd030200892f000901010301a9f8bdf7fb7dca8b91f71187e18eb538d2e9fda978e6e19ae74cb8aeb4e3018ccca5d2a10702b08d218c03020089030368c887e6fd11e6d2fce13df1ecabd30197bd9cfcff14d0cee3f16ce781c1d50198f29af0c70702a8a720f0030200896100480101080a0102030200070101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block54 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨251,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block53 (.nil))
      27 232 0x203129a05ea00820309000b760111c705bc0400072801035bd527ff0082020309000601f5016cd1219c00820600093c01ed059700820303060003d5b2b3a9038feda6fd02ed8ae0e7019cbbbbe379d8f5cd3493e9a111b1a38b0705abf92a872f000a7f01020310bd04f800820800060601020306030007350101c4e0ffcb04e8cbab8744ece7c504bad890d916f9cd9703bae3f8d3058cd98eb1070585da27fe270008360102030303060065c8f5990191eeabad01a88186b702acf1a8f302c38483fd02efa9ba910385bc959b0704bead26f103020089020334002f0101050401030305000400
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block55 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,false⟩],799,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 332 0xc01a9015bfe93ab010490c03ab70a00050293018ba2f6bf0ba7bb858b05c58eceb10c99d6fa9506b7aac3bb08d3c2d28702f1969bad071cf3c4019acd29000c5d017dd4f59b70b8b7972180f395018afe83893bc6bf872eaa818370c58781070485963a9c030200890dc6c29ebd04aded9ca10dcf9cf2930de0d299bf0994a7d8b10de9aced95099d82ac87071ca49d019a85510007720108040105260121c597c70103e59d399903030089039ec880f1011ac4d00197aa03031c000a440158c8d1910103d1c838cd030300890babd7cc8d0beacb98b10c8a84fec30dc6dfe3af0de699c9c10ea58d95e50ec4c6fbf70719baf80195e238000c440157bc8e8f0103cba238b50303008909b5e8c493098f8e94ef08fbe0fd9d0887d1efb107f4a4d7df07cdcaa8bb07ba9d90e907198ef30195a1030200890000000003030600010400814800310101000100
      (by decide) ⟨399, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block56 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,false⟩],735,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block55 (.nil))
      20 539 0x37ffe1855fe5ea8973d8eecb699dfdd77d9182992389ff9d36fd83df07058f8f3dd522000601ae0103030af1f3bdeba30db1cdead6bf03c4d8efa68d0b83e7f5e7e10196f2fab7af03d6cda7a2cb10839ccfbe990723e9eb01a3933300083c010601b10102958ad7e2f573e6baf5b92394acbedb02eaf1c0f6a7029a9fb2bfc978fb95d28d28a9879baf0701fae4f203afd52e000a01b40104a1bbe8d0af04c0f6e6a8bb04d0d4a594c105af859e9ce505bee2dd88eb05de9ddae0f705edfb99ccfd072ac10fe52f000601a601060078aae6930104f8dd3d960303008908d4b2928708a79cd5f30890d1f7e9078991c3ad06f2c6e5a306c5b1a98f06aee6cb850722cd8e01a1ec03023c00087a0101ff8ed0b6b1018cfa9ec1a502a287d2c6df02e7f9d6e7bb60d7f0ecf5038af2d8f7e90183d0f2fda30701f29be303ac9a31000a7a012bd6c9d57483bb991398c1fb679de4c706b2eba94edfdced72f695cf0759991783030200890303000004daecbe9f012292f401a19935000a7d01039fa38ec0e37aeaa7f5ff01b8b88ae0cd018ab6afc0a101c88492aaef02c39fd8808b0380edbaead90701ef84ae03aac0030233000a5901079106c304000512010532010600030306e906bb080006470141f2b1ef0104bdbd3be00303008909e2839d89011faeb1019e8c1a000617010303030329b6f5afbf0101dbc4db03a2a5030300891500061101030306b406ae00820303060b00240101000100
      (by decide) ⟨367, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block57 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,false⟩],675,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block56 (.nil))
      20 501 0x3a6d2d4edd702a28ed0d183049abcfea599018cf0f1cf9d03859f9fa3b30280db9b86df03f989c8daf50738a711aa2f000e02db01699be1cf0105e6cd3fe20a000601bf0103030dc4ff9495d301c4ed8fd4af05f5b28591dd0bb7b3d6c5f10fe7f8cc839f03e7e6c7c1fb0898abbcffa90728ce9e01a8dc3300063d010902ca01c8c1b697c53aafc08ac902eee2a8c48b02bfe8a9dd9701f8dfaed6d96acdb8c9dd23c4bdc39f07029ca3d603beb42e000b019701f58685e8872af7b2e6f301d7989cd4e904be8cf18bad47ddb49ca303a09f87f88f04ccbff1e6850732cb10de2c00080196015783c3990105c1d13efa03030c000501b401e1c38baf0126cbb701a6c90b000c01b40102b3dbf683b301be83f7b18f02c5edc597fd02ea90e3c1916ccf9787ff02fca2b2d5db7ee0e69cc907028e908503b8da30000a01b50102b6a3d1ce9f1bdfd0caeb01f1a9f8aed167b6c5efb502bd80edd39b22bceccfe701f88794b3cd072ef210a92c0006300106010005420106007cadeebb73bcefb76f84aff554b1b2e94ff8f3a74787f4a342cfb4e1070598873df503020089030302d2cca9a70124a8b301a3e903033800063d010303030301e4ddbaaccb5abf89e08701decfe389e501d2b4b4c49902d6c58dedf701cca6dda1b302d0b7b6cb910701fe9aea03b1b6030200893900250101000100
      (by decide) ⟨337, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block58 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,false⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block57 (.nil))
      19 487 0x5faafeeb0106f9ab42de0a000603830102d59286ed0130d1ae01b0c80303008910000902a201b182eab3f902b0e9d6f88d1694e09a973b80f8e6d37af4af88dd01fadb9bccf102baced1eefb0702d4b9c803d3932e000c01e5010a3b0101b7fabd97ef029cb6f3e7fb02ced58f90813da8e9dda56fc78585ab01d483bbd5b70286a1d6fdbd0740bd12912d00073c0105650106004cbbaefee701f1e79e91d302c4bd95db8901e09f84c4cd02b2f4fc8e8303d8a0eba0ef04aaf6e2eaa5073db311e7300006290106002392d6b5229ef4f95befcd9b5994a8e71ecfef891ddc8dcd57ace5ef0773c118d20302008903032900063f010fb28e9ea2a50fa8d8a2c6a905acfbfd9fab0590da8a8bb70f8380b3d6b90ef9cab7fabd04fdee92d3bf072c9ca001acc131000e018a0101b2cab3d2832cc8a0889f02d4c99ec3ad02adc4ec868101eac3e2a18f64c1ced7ab21c0c4f2b90702b5c5e203c8b62f000a4d016c86a79d010695bf40cf030300890303030305a6e9c5c1e903e2b3c1a5bd0d8e9eed92a708c0fce0bda311ece88caa8d10a8b2888de105b890d884cb072b96bd01aafb43000a3d0103030303028fabaad6df02909ab7c6ab57ebe7ce915ab98e9cf50293d6eb84db0294c5f7f4a75c97a7fc8d0702ae9dae03c4ab030200893700210101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block59 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,false⟩],569,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block58 (.nil))
      23 473 0xc01b80147dcd8fd0107f2b345e40a000701be01c5aed9eb0137a0e601b8d203030d000d03970190a6eeb5ed010396c7f303e8c203030f000801dd0101bde3c2d7f77eceacc3a35f83e1b8f902fadb84e1fd02db90b9d7d3029bfba3c2ff01fcb0d8b8d50756a113fe2d000835013cefb7a6df02e3f2d8b9ab0285fb9b829101b5a0c6b7f557a98980db02feacaa93a702a0b4ecdc8d0753d613e40302008931000f0601052a0106004a85fcf90107b78743da03030089030302bea4aecf013481b701b3910303008922000801db0172d6fbacd302cecfe29baf02949fdac2dd0286d8a2cef101cca89af69f57c88bc4fb1d9883eca90702ec8a8203d9fa2f000b019e01849e8e8bcf01afeae190db45d18ad3a103ddf3c594c502f3d9eed78b019fa6c1dc97358ceb9edd074ae613822c00062a01060063cd91cb3cd5e187299a88e52199db990dde82f753ccb6b34090de91070183c819bb0302008903032a00063f010db89a94e9db0880bdc4bbd70ecafeecf6d510f0c89d90c904eeaaa4a7c71283acf59dc306818efcb4c10732aecf01b2a231000a3d010303030302bfcd80c7fd46e3f6d9e1029eadbaa2d301dbeeadd7ff5fb9e8e0f101bacee7b2d53e9aa2bbc70702e0c6ae03d7d3030200893700290101000100
      (by decide) ⟨284, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block60 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨541,1,true⟩],947,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 101 0x130e010e3d01092f0109950200060d019404020000098d0700050d01098c0402000008fd0800063f01fc04020300062a010f06010d2b01051501d704010000030300800303070008cb0f0005080108ca040200050007060103030303070500420101000100
      (by decide) ⟨473, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block61 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨541,1,true⟩],823,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block60 (.nil))
      34 128 0xc8902000508010c8802000c15010bf50200062901f401001176010b6801080000000b9906000508010b9804020400081001051301e90401000003030700051501db0100061501da01000d1501a50100061501a401000c15010a8d02000508010a8c0402000500050e0106060103030700030300800303070b00420101000100
      (by decide) ⟨411, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block62 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨541,1,true⟩],711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block61 (.nil))
      31 182 0xe019b011f50150326070917401210020c010e0f000901c9010fd7020300051401d60407f10400061401eb04040300067c010fab0407d70500064a01d501000c7c01010700810400052a01db04133e200f01120b450d03050503010e051200051d01ad04030004000733010eb702000003030eb60407a10c00053201079b040404000f32010b240108010007320103030d990406d5020100030306cc04030000030300801600100601030303030705003a0101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block63 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨541,1,true⟩],641,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block62 (.nil))
      26 162 0x3030200090e010e6d01095f012909182c065a1904050c4a0a020d0e00000012000543010901800116a9040b9505000527010b940403000006000501010b780114dd020005350114dc040aaf05000535010aae02000e3501082f01030308030009420112e7020000030312e60409bd0c0005240109b30404000003030080030307000303081100071701030311a30408d5020100030308d1040310002b0101000100
      (by decide) ⟨320, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block64 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,false⟩,⟨541,1,false⟩],543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block63 (.nil))
      32 152 0x303030301dda3070005700101dda2046edd06000532016ed10200066f011434010c5d013c81041e870500053d011e8004030400093d0105350112060108230121db0200053b0121da0410f1050005200110ed04040400052001800303070400051801000003031fc7040feb0900051b010fe304030000030300001c8b02000003031c8a040e8902010003030e8504041f003d0101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block65 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨499,1,true⟩],1035,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 128 0x51501bf01000c3e010aad0200061f01ac01000673010c3d01080000000a910600053d010a900200093d01f70100081201094801ef0100084801090601072a0109d10200061701d00402000400061d01c90401000009c3020800051001c20402000003030700061201030309a704010000030300800303070f00400101000100
      (by decide) ⟨517, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block66 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨499,1,true⟩],919,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block65 (.nil))
      35 99 0x10700810cd106000508010cd004020005002a0e010e4a01093c0110450c79451811090f0315010c0d0005080108010005400103030b990401000700071c0101070081000003030af50401000003030080120016060103030303070500420101000100
      (by decide) ⟨459, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block67 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨499,1,true⟩],811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block66 (.nil))
      29 219 0x30302000a61010ff10200063c01f00407fb0400063c01f801000e3c0108000196321d0a09261f2b182a1a0418010e12000901c2010f010006018c010fcc0407f10500062a01e604040300090182010622010b018d0103030eb10407a10201000303079804031000082f010de50200064501e40406f3021211181106020f09040a021f071e0b1018040401140506f102050000030303030700233c0105580a1e0b350718240c0d0e36000734010dcd02000508010dcc02000c1901010700810cf706000508010cf604020000030300800303070d00380101000100
      (by decide) ⟨405, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block68 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨499,1,true⟩],735,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block67 (.nil))
      23 198 0x6a2d3b0c0d35021204121e0c06070e0f00070c010c36011687040b8f05000536010b83040304000c6901120f293c40190b1830010a0b000d0101053301e5040ad10400063301b204030000030323290310686f090f1a0403050c010e16000b7e01149d0200054f01149c040a910500054f010a8e0200114f0109410131010c09030e262218070530541818011011000508010303080300092d0111f3020000030311f20408ff020100030308f904040000030300800303070003030303072400280101000100
      (by decide) ⟨367, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block69 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨499,1,true⟩],643,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block68 (.nil))
      32 181 0x50e010e4c010d6401288f0200051b01288e0414930500051b0114870404040006018601239f0200054901239e0411db050005260111cf02000e49010620010657011e81040f8b05000523010f8004030400092301053d011aa702000543011aa6040d9d05000543010d930404040005220180030307000303030307000f06287d0a1b0b3c0c1206141c010e1a0005070103030200081d0116e3020000030316e2040bb302010003030bb104041500350101000100
      (by decide) ⟨321, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block70 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,false⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block59 (.cons rankEightThird11component_78Block64 (.nil)))
      17 535 0x3db1a18f8f02c2cd83bf9b0297b896ede114bb8b858502c4ebda86cb01eec280e3d701c3ad94929d070188ee17aa2e0008350127aad7a58702ddebbd9cf301959beefbe90d8e9d8cad01a8aed088a37affb4e38f02969fe7df85070182ca17862d0008340105c5cec98f02ebdffbe29b01aa8292b5e17e909a968502b19db0e2cb02a2ccde82d760eef4d69d077c9416c22c000803a20146a1d4b1010188d31bda03030c000c01d3010e90e5dee2bb0bbaa6dcebb702a0ffffadf509f9d1b2cce960aad58fa70de5fa8c9ca304ccd3aedee10735d48401c1f830001001d30101c68d80999d01c8d786cc813aa697c5b34284aadddf01d2ffa0979101d5c9a6c9f54798b7c3a70703d8d9a704818f2f000c019401599acca10107dbfb488903030089030302a891e0e7013683e101bed803031e000a6c015eb689d313f1d8af1ed9e5dd5fcab5f10a9df79f1fee91fb2ad69fa9070189c51b8b22000601bd0108400146da8d80e302f3fcc6e5ff048acde3d8cd0b92b59188a10ca986adfaef0ed6a8e7e08b0fecfa84d2d90736c99b01bdd130000641010a3f016ce481edb501edad89a1f90197b1b69c9b01eccc9ef9e70196d0cbf489029799d3a8cd01c19e80a2ef0703c3facc03f5de03020089350006410103030303060069978781a7039c8698b293018296a89bc901b494ead08d02cdccb3a8c301cd948beaaf02e6cbd4c2e50761dd14eb030200890303063b00200101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block71 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block70 (.cons rankEightThird11component_78Block69 (.nil)))
      27 257 0x282ecb7eeb70192f3eed7e35af7ca8cb956a492cfbd1ea7ee849301f9c5c8f4bf01c1c9a4a995070192c217f32d00062a01060030bdf68350a5ec9f08bbabad1094d2812088cd8f3ff0c3ab4fe4beb90701859c1cae0302008903032a000841010ea4ebee939309f9bbc6a3ef07e3e3b2ac9d09e1ccd9dab107cbf4c5e2df03a0c49df3bb018aec89fbe9073587ba01c6c60302008935000601010675010708010531010f0601075501668d0200000303668c0433930c0005200133860404040005200180030307040009180154d1042aa905000518012aa802000618010000000003033fc3041fe902010003031fe10403000003030303071b00320101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block72 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block71 (.nil))
      27 407 0xe06010a3b010193bdd88abf4aab9dce8b01b0a1c7e8b101e9e9a7a4953ae0c2cdbb0286cd97828757c4b2abad0701bfa71a912d00073a010701e40157f2efd2a70196c9bdd49323f689dec901dff9f3e48d6da6bfeec301abfd8df0af39a9d9fae50701b39019ba2c000801e4010ae48dd721a7ce832cc9ae991eddff9d29ffdfb340c39fdf4be4fff5077ec61db921000601bb01083f010293df85eea724f6948f9306a8afd797c95bf581fa8d06dfaec582c304f0c5d3a3af0af3ff96abe50732d28001ce902f0010400101eca1bbf491019a9289aa8501f0a6c784ff01f8b0dda6db508ced81d501fcb5e8b7c95491f892c30703cbd6fc04a1ad03020089000036000a7e01060048b387bcff018fb291f8cb15a4eec8f101eaa28dfbd57094eacbfb01b793f587c73d86d1d7ed07019ddf18bf2e00062a01060046b0e2bf0cb0dd8b1a9996b117baf69525a3afbb40f4a2874edcdbad070182b71cdb0302008903032a0006180102c7fbd69d0134c3c301c8fd0c000a1b01030303034d93fda5cb0103d1e9cc0493df0303008915002f0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block73 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,false⟩],383,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block72 (.nil))
      19 344 0x189cc84ccbf018492c4a98b0181b5e497b17189a3ad956eacc39bbb68f382f8876696a2e6ad0702b4f11ed12c000701cf01074b011bc9f8c70165ae1fe603030b000e01e10111ecfe12d805000e01e10121c382c2a101039db5aa04ccf80303008911000c01c40106001997ebd3016ba51faa03030d000b01960199dedce3012bcdc401dba7030300890f000b019301cde1b3cfb50103a6b7c504c49e03030f000a01b701019d8a9292c7018edf96adb30ef9bbaba901d599829aed55b3a798e34788abb3cf01b8c38ad0c50701eebc1c802d00062901060015f5e6a525efc2a908e98fab38d6a3b71bcff0b92bc9ccbd0ec399bf0770a51ef0030200890303000000002d00050101032de1f70ffa008208000842010303030301d8d6c7ef9301a7b7d1bfef018ee896a89d01e2bfe1bab101c9f0a6a2df0198d1aff3bb018081f4dbe90703b3c3f004bbf4030200893a001f0101000100
      (by decide) ⟨191, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block74 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨367,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 118 0x30302000b1b01cb0100061b01ca04020300066e010a3c0113990200050801139802000a130112f5020300051001f4040203000d2601dd01000916010c1001a70100061a010303070300060a019d040100000000030312890401000e000b0801008003030700030311d80fe800820e00410101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block75 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨367,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block74 (.nil))
      36 114 0x30300800400080e01123b01168702000508011686040204000a1201052f01cf04010004000e14010e2101071301158b0200050801158a040300052f010303070300081c01060a01ab0401000005000515019d040100000303008003030700148f0200000303148e04021800450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block76 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨367,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block75 (.nil))
      35 173 0x77c01081d01ad0100061d01ac0100091d019601000a4b011a8d02000517011a8c040d9d05000517010d860200051701ed0100061701ec040cf90400061701f60404000019b10700052b0119b0040cdb0500062b01d80100092b010f250118dd020005330118dc040caf02010003030cae04040000030312000e080100800303070003030303070017af020f00050a01ae04020300060a0117810200060a01030316eb04010600450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block77 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨367,1,true⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block76 (.nil))
      36 156 0x50e010b330112680123bd020005270123bc0411e1050005270111de020008018b010c410121ef020300051401ee0411830400061401f7040400000000030321af0410d90e00052d0110d7040304000f50010942011dd302000523011dd2040eed05000523010ee902000623010a25011bb702000003031bb6040ddf02010003030ddb04040000030300800303070003030303072400440101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block78 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨367,1,true⟩],1129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block77 (.nil))
      36 203 0x4cc502000563014cc40426a70500051a0126a20404000003030800081c0140eb0420b90500051c0120b504030005000d01aa013ab1041d9b0500052d011d9802000e41010c01800132af020005450132ae04199d0500051401199702000845012fe90417040006450117f402000845010c0601063901030307002bc902000003032bc80415e5100005140115e4040400050005240129e10414f5050005240114f0040300050009080103030080030307000000030325f9041385020100030312fc04031a00450101000100
      (by decide) ⟨564, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block79 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨367,1,true⟩],1013,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block78 (.nil))
      34 194 0x2000c06011001a40102b3a5030005230102b3a4040199e107000522010199d203000c750101d6cf020400052101d6ce046bb705000521016ba70404000500115c01019589044acb06000514014ac40403000500054701738b04390400061f0139c5040304000a1f016b910200053f016b900435c9050005280135c804040000030300800a000a06010303030307000000030354b3042a9f0f000517012a990403000050a1020000030350a004289b0201000303289004041b00430101000100
      (by decide) ⟨506, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block80 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨229,1,true⟩],1657,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 37 0x303000004000c16010e14010e0e01080601060401000002000501010301004d0101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block81 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨229,1,true⟩],1491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block80 (.nil))
      44 31 0x801010a040100000200121401080101060601030303030400550101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block82 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨229,1,true⟩],1319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block81 (.nil))
      42 31 0xa28010e14010a1a010806010a040100000200070101030100510101000100
      (by decide) ⟨659, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block83 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨229,1,true⟩],1153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block82 (.nil))
      45 63 0x30301abc1499800820900050f01b3d744f204000a180101bee23efc0082030301c3df3cf900821000101a01080e010b010103000003030500570101000100
      (by decide) ⟨576, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block84 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨229,1,true⟩],977,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block83 (.nil))
      47 106 0x303030304000c060100000000040006120108380169d953c10400060a017283538404000820017e8a52aa040005230189a251d200820600050f018ce351b600820600070101030199ff50c506000509019d8250a900820303019fd2508d0082030311005b0101000100
      (by decide) ⟨488, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block85 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨229,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block73 (.cons rankEightThird11component_78Block79 (.cons rankEightThird11component_78Block84 (.nil))))
      27 68 0xb06010d65010d01010301001801010a2b014fef1ba70082030308000811010dfcb218e4008207000a0c01070101070601030303030605001c0101000203000000000700
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block86 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨331,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 188 0x303409d04208f0900052301208e02000601a9010a5e013bc502000531013bc4041ded0500061a01e201000e6c013ad9041db105000517011dac04030000398d0800053b01398c041ccb0500053b011cc604040400065501110e01083f01071d0131f9020300051a01f80419830400061a01fc0404000003030700081c0131b30418db0500061c01d901000c1c010000030330ef0418c1020100030318b704030000030300800303070003032f8616c900822400410101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block87 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨331,1,true⟩],1609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block86 (.nil))
      35 198 0x50e010f01a00167f1020005250167f00433fd050005250133f80200095b01093601589702000517015896042c04000617012c8b04040000560700061f015688042b8f0500051f012b84040404000a3f01548902000545015488042a8505000520012a840200094501095c0103034bbd0425df070005250125de04030000030300800303070d00071d0145f90200051d0145f80423810500051d0122fc02000a1d0142b1020000030342b004219d020100030321980404000003030303071c00420101000100
      (by decide) ⟨804, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block88 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨229,1,true⟩,⟨331,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block87 (.nil))
      37 182 0x8290102fc89030005370102fc880401be89070005360101be840404000600061601135901056101c8bf0200066101c8be0464a90500051501649f04040400071501b1b10458d9050005150158d8040300000600053701a7e9045481050005370153f4040304000937010e4e010921010184ed03000520010184ec0442c10600051f0142b602000c1f0176bd020000030376bc043b9f02010003033b9e04040000030300800303070003030303072400460101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block89 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨229,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block85 (.cons rankEightThird11component_78Block88 (.nil)))
      24 282 0x303030306000303060900050e012af622e804000a01de0113e8c92ed405000a01de0138dda702000ba7030338dda404010003031caed3040316000873010fc58b03000527010fc58a040807240a1605050929081c231d010e130005460107e2c5040400000984b10a00051b010984b00404c2a1020100030304c2980404000004f8f7020000030304f8f6040108040d09170502170230060a102008040512050100030302bcbb0404003d000606010549010701001901010b6001070e01329a22c0008203030800060d0116d193289b008200000000030303037d889bc28f55f8cb919b019f86faa8e129d889968572e6b8adcb4bd6e7fcd70194e597949d0702ac9da504ff9d0302008940000a0c01020302000d0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block90 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨229,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block89 (.nil))
      20 124 0x622013492eb0194f700820800100191010833010847010854015890fb569e008207000a6001063b013bb1288500820600055201060e0105100106040106000203030306000303060b00070f010a929360d4008200000000030303037bf7fcf5950101e3eab70597a40303008920000a0c01020302001b0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block91 (hcut01 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],231,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block54 (.cons (rankEightThird11component_78Block50 hcut01) (.cons rankEightThird11component_78Block49 (.nil))))
      30 225 0x30100080a010501af010501000702810106040105010009018f01118405a60400064c0103036cfe20a3008208000732019ee9df8f0390cc90db03c9bda9c15fcdf5850198bf8deb028aa1bfb702c392d89d07059ac229c227000c3d0110af05830082030306005bb1d0c105ccb19df502b6c3f08f1ebb9aeb02d6fb81c501f9cdbab904b28da19307058cb1298931000944010906010203060002030303060004cd83cab301ed82bfef03ca9180fd01c4abee9103a1baaf9f41b9a4db029ec7e5e90704e7f4278703020089020338002301010504010303050300120101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block92 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨227,2,true⟩],729,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 504 0x18aa9e98bdf6db9a1ceab01d09cf0d59179cb9a9cf501dcaee9a3db01bfbea1e6a73fea8ba28d070190cd1cf20302008927cde8bce101e49abaa59501d0aeb59caf59a696e7cb45ba91dee51de287cd9909f682c4b307018ed41ce35c00065c0124fcb6e2ad01ba93daafd11ce0e3bea30ca9bcf68f56f58edce1048de9d2854ed9bbb8d7070189e41cc50302008917c3b48d971485a2f3c312a69aa6d907ebe6d9dd068cde8cf302ceccf39f6fc4a6b5070187fc1cb7030200895a00073801d5fbaefed15c9dbefac51faec6f8bf0198ad94d09b5bbe9cce9501d4ecbbbc890197fdc3ba83077cf01bf12b00063801066b01019bbd90f59555afa9a8d901b1b5a088bb01dda5beaf873b91e082e901f39dcdc2ad5189ef968f07738b1ba22c0006350101ee9eb8f0bf01b7fd80998b019ceca3edb101fa8ec5a29501defde8f6bb01a8dcb09f87018dcbd3f3ad0770cf1b950302008933000501010364b0b292f910dcd7e58d6bc6b8a19779f2c4bdd301d4dca4f9dd018188cacbf101dbf2ab87fb0769d51ad82c0006320178a0ebe0af52b0a382bb3fb7fed3c101dcd4a2ece501c9dbfebdeb01a3ebb5dff70190f391b0fd0765b01ab52c000632014bb3b6a0b101a59e88efa501d293b296df01cef8b5a1bb01fbeddec8f544fdbcb5e971f2e5dda30764811aa90302008903033200590101000100
      (by decide) ⟨364, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block93 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨227,2,true⟩],569,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block92 (.nil))
      47 356 0x3030303138f8494c3458f8d84df5e8f91bced41e7cc88c15ae7d0c0cf018ce7d9b0eb01a5e7dde8f90701e7a220c82f000e0198010bec82f7c70389b9fcb35db2e8cea9438b8ddced019db4bcaee30194d1f3b3cf31c5fbe6c50701cf8d1fcc2b00065f01639ac5afc93fa183e29d018cf5b1a2c72188ecbac36edd99faed4ae3d8adc10198b885edeb0701c8c51fb8030200892cfac8e5d558ec9183990da6f0bbfb0190fbc994c745b6a8cda971a7f0eaed25e2d0a3cf0701c1d41f92590006680108019a012d91efafb726b9f1eae3238df388b90f85fababd0bd9fbd8930581fe93bf01d5ffb1950701b08a1eb603020089018cfbc281a3018f97c9bdbf28aaaaa18d2efec0d5e1019887e7aeaf019aa3eeeacb33b6cfce990701abf51e935a0008340165e9a5f2f146f6abbbe537bceea09f01b0a1a7fcfb01a0e7eae1b50181f4f0aaa972bbb38ee30701a1da1de10302008930000701010301005b0101000100
      (by decide) ⟨284, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block94 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨227,2,true⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block93 (.nil))
      48 441 0x3033faa8bcffb5bb697baf769bc9db0b53fa2d390a94da8d985e769b4e4f0e377baeae6a10703c98a26d72b00062f015d99b2e28740f6c78ef373f0fec4e91f88bbcbad5282f381a335e087ae8f68dabee4850703afd8269029000867010601c60148ed928beb33cbfee2a728fbb58dc576bd9be9f96becd2959756cbbeebd34bfaf596f10702f3e724cb29000630013d81efa98d78f2d29db14fa1f893c373e289e8af4a91afdec101868292d2e55cb1b8c8f70702eaa224ad2a000863010db7aaf5854399ce9e895e8adff2cb68ebd9a9d70183dceafe9922f99de39d3deaafb7df0702c7ca2329000701c1015bff88b7b10fc2efb4a536b4d1c3df0185bfc0febb1291c5ebf55ff58a8ae90186e6ec9aa30702b88a2382030200892f000501010320dfcdc7e91bf2d0a5bd19bc91d4a70af599eda308bedb9c8d03d1ddf9e1019b9fa8cb070294ec229a2a00052f01febeac9f019cc1d1e2eb0196968ec8d17090fbabb569e5b8919b5d8eb1dce756e2eec2cd070288d921d1030200890191ad9aada143bbeb8fd57186dbcdef30b9de8f8b5e84cecda510939fafd93dde8fedf30702818c21b9030200890303030360005d0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block95 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨227,2,true⟩],281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block94 (.nil))
      37 274 0x20311ec068300820303060b000501010a260111b305da0082020700050c0102030603000814010372ec21f10082020309000601f9010303060003f7cda6a903f5ea83bd01ad98f5a701a7ef8ce303eedcf88d03ecf9d5a101a4a8c78b0705be9c2aff2d0008300102c0e3a4d301c78db38f03d7f88bbd6af6b6f102fbe18f9f02828b9ddb0492f5f68907059dec2ace03020089020300000303320008350165ccf1e3ad49f7d1fcd103aba9bda321eefba18f4ce683f9e13190e493855c87ecebd70704bc9b28ea030200892d000701010360c6c5a0cf09bebab1db58deb5fda1498e97b6c51dca91ff8b41a688939715e282dbdd0703ec8427a10302008900000000320022240102030200210101000100
      (by decide) ⟨140, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block96 (hcut01 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],229,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird11component_78Block91 hcut01) (.cons rankEightThird11component_78Block90 (.nil)))
      19 103 0x30302000a34010303060300061601162a01101a0105060102030600020306000800073f01050401030306004883a6c2d169c6a7aac57aa7e7debf49dd84969b5abec4ca957c81c5b289018ce385e683070ceb9b05c8ea03020089000002033700210101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block97 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,false⟩],919,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 164 0x18a91babf6ad38d8b5af3f6b101919fde950181c0c7bb62829a8752a383ad0703c9a339cd030200890681d287bb011980f50198b535000747011c04010a5f0181fbcad501038b9037bd0303008901f7c3bad30115cdf30192e31a000822016cf7deaf0103848a37a7030300890e9ad0bdc901159cc70192aa1a0008120146fa9bbb0102fdf936fd03030089000000110005040103030600010400810800390101000100
      (by decide) ⟨459, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block98 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,false⟩],839,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block97 (.nil))
      21 443 0x303088207a306000512010701a801030307e0079900820303060051a1a89d0cc6cf812fdfceb377e8f2df0ff59a9156a798f579c098a7074b9d16c22d000902fd01d4a5cb8d08b8f193b105eb96f7c304c6e1eeaf01f987d2c10b8bbbb8e508bde19cf7071ce6b2019dd303022b00096301e2b988a5db01f1999583d71f9db1f2d54bbdd88cc902ac99c7fbc702baf9d4d9c368fdf1c8c10701c9ccde03a18e2e0010640134e5dcd70103f9a33afc030300890bc4ebf3e1011bd0fa019c831a000b7f0194bfd3ef9d02b3a6949a8101a4e7a7cfb301c5b6cf8fdf36f7e2c59101d5dea2eff5479fb6a5a70701c1b6da039ce72f00087f01064101060042b4ffb572e9e3f943c5b29b45e697e716c1e68946f6cacd17d298ef07479a169b2300087d0106abe6eebf011ba194019bbf0c00067d010303030301baf3edf7834cbcb3b19f01f4d4eecead02e896effd8151c6fa9a8f03a1f7f0d4ab018ba7faf1b90701bee890039bb30302008900003a0008410133b1c3cd67cdd9f138a4c983428ad3ef12e1c38146fdd9a517d4c8b70743bf15f503020089030300000dd0dfbb870119ebac0199b603030089000000000303064000280101000100
      (by decide) ⟨419, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block99 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,false⟩],759,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block98 (.nil))
      23 496 0x5cced6fea90588e7eceffd04b0c4b0d9e71eefc7d4e305a3ac99dccd03f2e5a1b0a1039ac1e59a8b072afa10880302008931000c01b3010a8c07d204000601a10147f6c0d571998699468da4fb42baedc717af8ca940d1d1ed15c5f0cf0758f517c321000802b5010aaae4b4c501fdd487c90afb85cb8b0c9bc7f8970884ffe1d90cebe98edd08d5a0f89f072284ec01a4da2a000a02b50127b2d9d3e302e68c8984ff7793a7ddcd0296d4c3f1a127dbe2c9ef02e6b591fb8b77bcb0d3d90701eea1f603b3e22e000c019401099c07c0008206000f0601053e01060057a0d59f71e8d6eb7f8cd7d149c1acb556e5ad9b71adaee77ed1afcd0704bdcb3cf024000501810188a9959b011faf9101a18803030d000801a301018ac8b5c0ef039b8fd0cefb02d393fb968102c3ecc0c0a501fbf0eb87ab6bf9c095b723fdeadcbd0701dbc9f703aa9130000a01a201030308bb07ab008203030600489fcafb749ea5f7478dedb544eab2a917d9f9e743d8d4e316c89ca107509716f6030200890303000009ecb6e98b04e5ecd3c70999b4d4a507f3b0aad90ca6f8abb707a0ae95f30bd3f696d1071ed98701a0bd5f00063901030303030294ba91e3cd029a8ea381f14b96fcf1835c93b0cbef02b0dee7fb8102b6b2f999a567bbd388b70701d6efb703a8cb0302008937002d0101000100
      (by decide) ⟨379, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block100 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,false⟩],711,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block99 (.nil))
      19 592 0x18f81c092f902d3f083e18d6f9dceab972fd5eadbd303d996e3dfdd0ff1f8f3f103b9b2f1f7fb0732f311802c0007029c01052a0106004bedb4870105d0da40c00c000603b10102b9b892b10127b4f901aad50c000c7c0102d5ced0a8ad2bd68a9dd10289d9ccd8a371efc5b88f02cff387f2e125fac1e8850283fe84a2d7070293f2d403c3c42f000a7e0161f5bfa538e895a924a1c0ab20d1eab70c8b95b95ad693bd468fbebf0765c918a4030223000902b9019da2f68f0126f18601a9fc03030d000b01d301978edfb493028ba0ffc8ef02c5aa8fd39d02abdcf391b102e5e6839bdf63f4a6b0bb019dfdb6bae907029097ad03c1d930000a01d30101fcba82e5e904a7b0a0c1bd02dfca908aa704a5eaaad3a302de849a9c8d0588fab7f7e103c194a7c0cb072e9210ba2f00062901060029ded7a1558dffd52dfda3ef36babd8b0fa9e1a53ad989d913c8adf307628c188b030225000801840102898ce7d103bbfac9c502b2eeddbf0386b2c99b01fda6dd9503b094bf8902a788d3830725c6f901a8cd030200892e0009018e019faea1a9b70294c3d7ace302cf8eb2aeb902b2c2a8b8bd02ed8d83ba9366968dbdbf01a0e0e8bf95070286f0d203be8c30000a4f0112a0aac90160e717fe0303008903030f00063e012b88e4e0c301ebb5cab0df02cbcbfd98ed078cd2ae89c107ece8e0f1cf09ad95c6c1eb0a8dabf9a9f9072587e401a7f830000a3f01030303030183f989e7d501fea693919902bbbcd7e5fb02abb3b0a2c702e8c9f4f7a963e6bae0ed01a0fcffb5cf070283b6bd03bca9030200893900210101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block101 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,false⟩],655,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block100 (.nil))
      20 604 0x1afc0c2fff101be9bbba4e501c5c8f7b79f01f1d9e0a5fb01f9879cb8b50287e294dda9028f8fd0efe30742d112c62f000802a701538e9c9f0106e0de43f60a000803c50108f8f8b2c1e304f49998faff02f1e9cc97cd098ad699bfa10788a6ccdbef0383c7b3958b018197e6b1d9072fa59601b3dc3100084101096301bc90fcd8b50191afad88f93bfec5a19b01d8f4edb2e70183c485cb8902a7b081bbcd01d1ff99d3ef0702cff9e903dbbf30000a64014fb5d2ab0106d8ec43a80a000702b7019e8aeead012eedf701b28e0b000c019f0102b1cdb8deb901eb8c9984cd01c7ebc997d702c8fde4ca9302a5dd94dd9d01df9bf583b101bbfba596bb0702c881c403d79e32000b019e01fcdf99eb813dd6a2b503c6ae93e48f0295cae8b0ab0197ba86cc8503df99e2a9b902e18980c593073d8d12872c0007019e01052a010600518fa2c90106a5fa42b70c000601980102a8b785ff012c89d801afe30303008910000801c10101f9fab9e0c37a9faec8df01e9a389bced01c7f4a8f5c102b6f883e9cf01b79cf8d1eb02a6a0d3c5f90702b4c3eb03d18731000a01820101efb28295d158e2e38fc502c4b0a6c7bf03eeacefab9b6c908ced9504c3ab93dd8901c18eb19f830736f311b803020089030306004e92c18f0105fdea41cb030300890303030309a78bd5b79311b0cac0abef0bccebe5f89d1098ac86fab10ab4cdacc6df12be8c97bbbb0cdaadbd87e90729f0e701adc378000a3d01030303032ba7d0d68501c4b1f7bb890290f78aedcb0eb7f09cd75afd83cf9901f487aab49d02c0ccbde6df0702a595d303cb8f030200893700230101000100
      (by decide) ⟨327, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block102 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,false⟩],599,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block101 (.nil))
      20 380 0x1203990160feffaf0106d99346c40a000601990102c0ec9fc9012ef08801bacf0303008910000b02a501fde695eee559e1c0bae901a2f59dc0eb02a3bfbca4f736a789eaf901c8cec3f6fd0291e2a0fcff07038b91c603ede12f000a0198010180f7b0fec902b290e6b99d0199e8cdf7c701cbcb87e9c333a2efa7ed01e4bca4e2c14c948ca0eb07519613e803020089030306002f8d99e10106dcb646983f00076301b5e28ca7012f86fc01b9db03030d000c01c80149999a9dcb01c9d0eee5870289ecd988e518b388df9958cef382f701d986c7cab30299a2b1ee910702fed08103ebae2f000a4d0129abf88d0106dcbf45c303030089030303030cb796ceeb9903bc8f8e98ad07dd84e986f70fe5d493eeb302c9d6f8acfd0b8bc2ae8a910facb888f8db072f87bc01b7f84300063e010a3c0101cef3faeeaf69a284fabb36b98a80c144fbfea4e5129383aaeb01ebf9e3b6f701b990e8bcfd0702f1bf8a03e6d503020089320005010113060103030303060500240101000100
      (by decide) ⟨299, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block103 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,false⟩],543,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block102 (.nil))
      18 443 0x4498a9e515fd89e92b988deb51e8fdf70eb2d9f938e8e1fd4e83e5ff0770b41c9c21000601910100000000040005010103049a9d0dc4008208000c4001028dfd9dadd301b2d888b0af028fc4c4b1dd0292d392b9f15ac1c1bb9f02949ab9bdfb5c88e8bfa9070395fbe8048ad930000e01ad0105029b01bea2ddfcb101989df98fa5459bc6d8df02f5cae2f5bb02a2c8b0bef57cc3cbd1e929c1999ba3076a8815db030200892f00090601056d0106004e8cbde92aa58fbd4790d2a73998fba35684be8d329d8fe14f88d2cb0706c4ab48da24000601b10103030fb7c5c9ecdf0ae3e5c684ab08b9f5c490910abcb888caf50892c886d6db03bee882eea70194f880fa8d072ddeb001c0ad33000c3e010303030301c593b6d999268ceb8ead01fadcc7e8f741dbe7c8b30296abc4a2fd77a4f8d89127e1d2f2db07039abcfe03fcf703020089360008730102a293a0ebe11581f68a9502c2cc859baf0383bdcdfacb01fcf4f8c9e503a3f6b2aa99029daddcf9b3075dcf14e92e0008360102dcddf8eab9039cbbd5a6cd01dde48a8dd7039cfd9fc29301dea5d4a99d029e83b0e5b15fabe5ccbb075ae814ce030200890303063500200101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block104 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block103 (.nil))
      20 450 0x7ed3908ea1018de6f2f4d502ae8196a8ef2a9bdada8b01cab5fe8ea501d9c9e0f4d948c3a0a6f307019f8218f22d00080195013698b7890105f6eb4e970a000a01ff0106d78e0ffb05000f01ff01d792d08a837f8e9fa09f538c86ebad47dbc5ae811bd9acf98f01c0b1cd8fab0194afb4dab907038ee69204a3a12d000c0283014f85849e89018ac29b94dd01a8a0e6d0871aacac8a83388af7c5ad73c88ebc810191a6d9f7ab070194c518a62c0008340102c48da3e4d10182a6b29cc521b2f9b8bf6c84b6cc9b0b90fde8950191ad95968930b9dcb28307018ddc18822c000836013a93a794890289f4ebc8dd01c5fbc3e4870185f7e9868341fec1a1ad0291e085d68101cde6ddf1ab070186df17bb2e0006018f01060037bcf48101069cd24cae03030e00087d0110b7d00ecb05000e7d0101df8ffbceab01d1d8899ce701cafc90848501a2d4b8efb9019bf8bfd6d7018ec0cda5930187e4d48cb1070397d1c60496c7030234000a580137acaefd498fcce152819bd32fd5e8ff38c7b7f14aaad5d5539ca4c70706b19e4b8a030200892600050101031ea2eb0de300820800081d01030303037693cbe79701039abc8f048dcb030300891500210101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block105 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,false⟩],449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block104 (.nil))
      21 431 0x1edf59eb4d901a4ec8e97ed0180a7c689b701a4b4c4c0f37feffcb2bd36e6ec95d112a2a4879b0701cfd01b9d2d000801930138b5d2b30105a6c351d8030300890e000602bb01258dd513d305000e02bb0142f4c6e59101cae0c0cf85019af6e7a3ff63bbfbe1db33d2a2b6d501bbbe9ca0c9018bd4c2f5c30702f4f1ca04bbed2f000c02bd0171b7b9dcb106f5c9ada5589cf480df25e7e8c9bb778f939cf50ccda2ede95df4cdc1a30701c2b41a280009019c014ab0f98142929cb518bfde8f4ae9e8ab2197aa8518f8cdb93aacaf93075cef1ed603020089250009018b01b7bc80a30125f1f401d6de030300890f000a1d0164d3a0cbf50102fab4c804b89203030f000a01ac0105580100028be9cfbd9917d9b698ad2ef3b392f701ba8fa0f2b301d1a99decfd01ffdd97e2910296f794dcdb0701ab9919c2030200890303060003030e9b0ba60082030363bf11f70082470006060100000000040005010103069f8010e7008208000841010303030301dfa599d6bf7ea1c5f98b01c989ed8ab1019cd393f29501e7bbbb83bb0186b7e7a68701d1a08eb7ad070385f7b204a9fb0302008939001f0101000100
      (by decide) ⟨224, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block106 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,true⟩,⟨397,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 217 0x30302000c01eb0121bb02000501860121ba040f11080715131c090330010d0e050e051300052201dd040403000901b7010b1a0120a90410950500051a01109402000f1a01c5040feb0400061a01e20100091a010554011f85040fc305000523010fc204030400072301081d01f50100061d01f4040f8b0400061d01fa040400000303030307001dd9020e00051401d8040eed020500052101ec04040000000003031da3040e18031d011609111838130404050e05010003030ed104030025000b080100800303070003031ca7138000820e00410101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block107 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,true⟩,⟨397,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block106 (.nil))
      36 200 0x1370010d270129af041229110f1c2d280f0b0508090f0006270114d702001001ae0127ef045526160b54050b0128080e020c051100053901f704030004000e14010e2b01071d012689020005250126880413850500054e0113840404000003030303070b0009480123df020300052901de04122e110f120e1107050701070202020f130c0117040516051a00051401ef0404000400061c01b10411db0400061c01d80403000003030080030307000000030323850411c3020100030311c204031f00450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block108 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,true⟩,⟨397,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block107 (.nil))
      35 185 0x12019d013bcb041ded0500061a01e504030004000b0183013aa9041d9505000514011d94020008018301398f041ccb05000517011cc70403000036f1020000030336f0041bbd12000528011bb8040404000728010b220108300133f10419fb050005300119f804030000030308000e080100800303070003030303070b000514012e9d0417930500051401178e0200091401f10416bf0400061401b8010006140103032c9f0416910201000303168f04031000450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block109 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,true⟩,⟨397,1,true⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block108 (.nil))
      36 149 0x50e010b3501126a01018ecd0300052801018ecc0447a7060005270147a604040400063b010c410177e1020000030377e0043bf50c000514013bf00404000500052a0171e50438f30500052a0138f20200114a01053c010820014fd10427eb050005200127e802000620010c2201030341b30420e9020100030320d904030000030300800303070003030303071f00440101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block110 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,false⟩,⟨397,1,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block109 (.nil))
      21 144 0x3033990218f0082030900074e0118fd9a21cd00820000000a00050a01000002000c0601064801030307030005230104b38b04043c02022504044d1c0612040a010e05010003030299c5040300000000030302e98d0401b4cd2a00052a0101b4c60403000600090801030300800303070001c1b1020000030301c1b00460d9020100030360d804041f00270101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block111 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨211,1,true⟩],1695,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 116 0x303030347db448408000820014bbe43c70400060a014e9c439a0400060a014ff442fd008203030800050a018542b4030006120154e542a60082030356a0428a0c00080c0159ea41c400820600050101035de640f30500060a015ebe40e50082030303035f8240d8008203031200590101000100
      (by decide) ⟨847, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block112 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨211,1,true⟩],1501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block111 (.nil))
      48 32 0x103c010e16010e28010801010a1801080e010d080182030303005d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block113 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨211,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block110 (.cons rankEightThird11component_78Block105 (.nil)))
      27 214 0x30301ddd44af7008203030f8ccb3c9a00821200081e0101849cc7f0950101faa4ec04fe910e000b0188010d3d0174b9f2bfd947d5baceed31a39ed6b764e1fdddf34eafe1e5bd21cba9f4d10b998dfc9b0702cf9e1ff52900147f013afacac3010480f356ad0303008904bedea7d5011c86ab01e4bc1a000719010551014fc7c5bbd30102c790a704dcbd0303008911000859013698d19f9125f6e2fb85018cfdda91ff5c988fa5db01c39f86bcd501b2fd9898c93bd4b2ddc3070282e81d960302008930001c060103030303060500340101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block114 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨211,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block113 (.cons rankEightThird11component_78Block112 (.nil)))
      41 43 0x1406010303060004000a0e010e20010c0601080c01090a01820303030305004b0101000203000000000700
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block115 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨211,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block114 (.nil))
      22 94 0x20304000b3501060e0105100106040106000203000f230146ccf369d300820700082b01080e010600030306050005120106250174f0de30d4050019260182010005010103019b9a8b29d8008209000a0c01020302001f0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block116 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨211,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block115 (.nil))
      23 63 0x30302000a34010303060300061601162a01101a010506010203060002030607001020010d0801061301020300000005000504010303060300240101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block117 (hcut01 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird11component_78Block96 hcut01) (.cons rankEightThird11component_78Block95 (.nil)))
      26 98 0x3030303050003030509000944010303020006180103030600030500081e01e6079c0082030600061201de06f60082030600050601020306000203128a06b6008203030600000012000b0c0182020303002701010504010203050300080101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block118 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,false⟩],1041,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 292 0x303060068efb5a50102f39a37bc030300890303030309dc08f9008200001e000c01c50170a9b8f153cbb5e5459cb49f0192a4e2fb0183f5e1b56797dea958e8dce30702e49d3780030200890992e1f79702bfe7fdc31184f5cfd90efad2b1dd0bd195b4f304fe9bbb9f01d4debeb50713bdcd0191c252000801ac0135cfb1e36b94faff0185f7dfcd0180c6bba1019ba99fef2aece98b45cfcdd90702dd8536c5030200890286b3bfef01138ba90190a735000c26015dadebbb0102d99d36b203030089069d88d49d0112f0cf018ff403031c000549010b040106000303099308fa008203030c000637014a83b5bf71f0a48b0185e6dbb151ec979565e2cebb018dcfbd8701a1c5f4ad0702c6be35d403020089000000000104008131002d0101000100
      (by decide) ⟨520, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block119 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,false⟩],943,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block118 (.nil))
      31 366 0x81201088607e50400081201060c0107e707dc008206000c01ff01019382cfc355ffc3df018395bded63bb9ac10190d194cf53ce88eb0180e482f90703a2fa3990030200890db9f0d4cf0116f4d801979103033800065a012b95a9993baabead43b588f773f4c8b37bff92fd018c94a89101949ef2db07039bbd38f90302008910d4cdacaf0abedceabb07b3e4c9c105c6ef8ee502bbf6edeb0cfae2b6f709efea95fd0716c0af0196d75200085b016da4edab79d1bfe732e0c58557e6bcb910f5c1d71da2949370bfe1b10739ed15b203020089030300000d85bd8ebb0cfdfbccb704c383caf504acbf84e90cdff5c4a70cd8b482a3049dbc80e1071692f00195e45300077001110401030306007093aad3018ec791af019de184dd5aa3f8f169bdec9f0187f1d2fb01978bc6a90702fbe537e50302008905b5e7d2c502d88ab9c90a80ba918b01e7a2c697098fd29dd906b1f584dd0ddaa4dc9f0714e2c50193cd030200895c003b0101000100
      (by decide) ⟨471, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block120 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,false⟩],861,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block119 (.nil))
      23 465 0x6650122eeeba3010497df3cdc030300890bf897d1f5011da69e01a0d41a000a02ed010397bcaebae101cfc6c4f99502bcf687d8af0187e9ba93cb01f598fcf2e52da393b199019ad2d690b30701cd8bd803a9893100090282010702f801328fbeef52d4e4fb62f7b8813dd5daa54df8adab6ebdd3b77ee0a6bd070490c13cc20302008909d3daf8890c86b4b4dd05ef9ace870d87a7848306f08d9dad09a2e6da81038bccf3ab071cf3c801a08e50000a66010299b585edad0101caa8f803a7cf030310000b018a01be088e030006018a017bf0f6950103f4fc3bdb03030089028cff918109d3a2d0b50db6b4b08f05e0bb82ab09c3cce28501f5beabb905d8d08b93071bb2e4019dfd03023a00096c01c1d894eb8701e591cdf2f301f6eeaab6e902e19ad5cead02f2f7b292a30396b0eb9a8f03a88dc7de850701bfe3be03a1fd31000c6a01098007fe0400066a016da2f1b10103e4ec3ba90303008903b8d0b1d7011ac1f7019cf903030089001f00054a01018fbd97d5bb018abc9186b702e3a7e3def502d4a4cff1e976b7f6caa771b6effba302caa2c2d3e10701b9cdc5039f9f030200893400062301030308ca07f30082080006060103030600030308ad07ec00820303060f002a0101000100
      (by decide) ⟨430, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block121 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,false⟩],775,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block120 (.nil))
      24 510 0x5bd889dd010593f8408d0303008905fff2d0a90787cddffd07cbbba7e70ae2ccd6e30ba6ba9ecd0cae95aea10cf282f68b07248bc901a9cc38000a029a010287e995c49f02ebf3c6d1eb26998598d102d2b898c1b50cddd7889b70e88895e701a2eda0dccd0701fcd18003c0db2f000c0193010df108d704000e029a010a028e0152cfd78b41dcecc77892a7a545b9e7d97befa2b76afcb7f323d492d10704e0963ed7030200890be99b9ab70121a1a001a5ec03033400080187017194a5cb9b02f4f1e9879702b2a68ce59502abd4df998901e98982f78763f1cab38321a5ee91810701e8e8e203b6e52f000c0187010c9f08bc0400060187015b88aef30104d3923eba0303008904a88ac3e702d2f488d301e8a8eb890ad6bfd0cd09ebf4b3830896ddf7ef07ac92daa50720c5fe01a59f38000b01b101ce8c8696d166a2c88ec501f89fb4cabf02ccc691b29b52dfe6ee9502f6d9bfe6897cf395a2830701e3e9f703b59a030230000801900103030baa08b20600051201056801060003030ae808a400820303060077ca96a76fcae7936bcb8fc953cd828d4fcdaac347cdfbaf43cea3e50704aeb13dad030200890c8cfaa2910dbff18c850e99acc0ff0484a8e0db04dde495d50690daffc906ea96b4c3071ec4d701a2ab0302008900000303030301e7f9a7c9d50101d5e0e603adc0030300897a002d0101000100
      (by decide) ⟨387, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block122 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,true⟩,⟨757,1,true⟩],1041,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 182 0x86d0131253c290c240a24060824310c00000023365529141e2a1206190a1b00060101083701ff04010004000c5801062101e50100056e01a710016c2c0729032706230e0c000f4d01cd04010300091901064501c70100064501c6010006560100800200090601074801592722421305130b261b07010c0d00050801080000000400051101a904010300071101a30100061101a20402000001070081099d0b00050801099c0402000003030303070b00360101000100
      (by decide) ⟨520, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block123 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,true⟩,⟨757,1,true⟩],937,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block122 (.nil))
      35 109 0x210e010e4b01093d01461812252b02190d364802190c0d000766010ae5020300050a01e404020300070a01d904010300074001c3040100000303008009001606010303030307001c14471b0115240711240a0f0c1300050801080100050b0103030a91040106003f0101000100
      (by decide) ⟨468, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block124 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,true⟩,⟨757,1,true⟩],829,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block123 (.nil))
      28 235 0x601a60103030ee704081d04090e060b0f212e01200817011110160005430107b30403040009018f01063b0109018101030308000000000700062b01db04281809080a0505031503011f010235091f0112050100030306ed04031e00071001053c010d950200063c01030307004b49072f261749021018061802170e0000000d0b1465240416061b31030a0c2300075301010700810400074f01ff01000c4f010cb1020300053a01b0040203000a3a010b2b03042e141129120828010c0000000b231c1f11431d0c1210021848010e1f000b1a0103030c8d04010000030300800303070f00340101000100
      (by decide) ⟨414, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block125 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,false⟩,⟨757,1,false⟩],759,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 118 0x609010501ba010622014bc302000508014bc2040300060701cf010005080145ce0402000006000501010332d1030005080132d0040300060701ed01000508012bec04020400080c012a8304010400066801030324990401000003030c9f09aa0082030323b20bed008218004b010100030300000500
      (by decide) ⟨379, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block126 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,false⟩],753,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block121 (.cons rankEightThird11component_78Block124 (.cons rankEightThird11component_78Block125 (.nil))))
      26 208 0x30302d3bafbed0127a5eb01acf6030300890000001500050c010d43010935011f06154e013c1f05461a24010c0d0009610110ef020000030310ee0408bf0c00053a0108b704040400063a010f060105018d01070003030800010700810a00061f0103030f870407c7020100030307c3040300000303008003030719001a010111570101deb5e8e3dd04bdc1adf4c10393b5c8c6f34a91f8a19f04d3a9a2dfd101ff91d884b55585f2d6e7072dc510c50302008931000606010303060003030ffc08f000820303060f00100101000100
      (by decide) ⟨376, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block127 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,false⟩],703,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block126 (.nil))
      18 427 0x33f4e8bb0105e5ec43c40a0007019d0198ee839d0128c8f901b2d70b000f019d0181ba8ec1e93c8fa4e7bd19b9effaa7019c80adeba379aaf8fe8d34808fa3e111aadab6cb0702b6ecc103d8e02c000a02f20101f4bded9aed018bd8edae91038beea3f9e351bfa4b3cf02d1d4daffa101e8efdb92c503e98591de970735fb11c12e000701c201052c010600479de2930105effa42b60c000641010381c7db8501298fd901afde0c000e4701018ee2aaa9a30102a4c49703d0fa0e000a2b0121cb89ab0167c219800303008903030f000618010292a3d9bb0128e4fa01af820c00061b0108018b010ff3a7c29d0102a0cc9c03cf8703030f000801ae0104cece8df19d01d29ddbb4811485c295b301c4efafa5df06d7968791029da4a5edf55f8c8ccfa70730f610f82c00062a0106005cfedbf3609ba3cf61e9c7bd6bbf9ed16d8dc2bf70aa8a9b71f8ae890705d88e41cf030200890303029c8feebf0127e8e801adce03033800063c010303030302e085f0d7830284869c919f22e195eead75acd09d8101fad281fa8f019ed2adb4ab02a3f7df91b9070296ddda03cbac030200893800210101000100
      (by decide) ⟨351, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block128 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,false⟩],643,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block127 (.nil))
      21 485 0x303020005360197ebb3bddd03dcffa68ec10285d6bce4f303d59294d79f01fde9abadd102c2fd9dfeb56bd4b4d4e7074a9913ba2d000e02b40141ba88a2c503de9dbbb9c901a690b7d18b02efbd96ae9737b092c5d903d493c5dcdd019c86c1f49f0746d4138d2d000801f9012f9c968b0105de9345f90a000a630104e0c60d9705000f6301f58090c3d901b9a999daed019bbddea6b702a48e9cebf30286a2e1b7bd01cacbeaced101ace0af9a9b0702e49af303e9cf31000a600152cdca870105e7dd45a8030300890e000501010314cfdd0cf2008200000a000a01bd01019d99f29ead629a828bd101e5b2f6c2a334b3a68a8f01b7cc9ac0e17cccaaae8501ffe59ee4d70702dbe5a903e59e2f000a01800101f3a5bd9c9502dd8e94dbd90180b7869dbb03bdf18cdc8701e199fe9de902cb82d5ddad6eabc79f8f0740e512cc2e0007019c01054a0106004fe9bcfd0105e4bc44b4030300890303039ee79cc903a0d6819d03a1cdb3c703a799e1c303a89193ed03a9fff8c103aaf7aaeb0728bfa901b4ff03023e00091c01030303029be7e19bed0102c791a003def0030300891500063b0103e2f7fd89a50196d597c7a904bb94dfc2ab01a0fda9d8b704c5bcf1d3b901f99a8c91bd5388d9b0bf073a9b11fa030200890303063500240101000100
      (by decide) ⟨321, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block129 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,false⟩],595,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block128 (.nil))
      19 416 0xb06010703ba010b9bcddf21ec81ab5c80a7914299a9f51ed5b7db35a5eba711e1f98d0761ab1bb9210006018d010718019f82c9fd01279f9f01c0950b000e02af010282b5f7e9c923e5e1c29d46efbbeec70299a9d9f8c317cfe9a4ed5de39dfdc10180ecf8a9eb0702ecccde03fcb72e000c01ae0102acacb0dcfd03b985849ee1029c8df8e9d301fbd18982ff5ed9fdcdf101ebb2d18fd54ebbc5dac707568914b32d00062a01060055c8c9d756f3fa8357c9d2995bcbe39d5ca1bbb35dccebdf5ea2c3f50705cfea48a30302008928000501010309f6ea0eb7008208000c01c3013acff8aaa752e4f1eb9301f2d8a1cbc913c5a88e8d01b3b8d7eec301cbcdd1afaf43ef9b8fe50702ed97e703f9fa2e000c0185015ef9cf9d3f839a815fa3efb35ff8afdf1fe1a59160a2cff5208bc5a70762fa1b87030200890303270006180102c8d6a7f70127c6f101bdb40303008910000a420101949abec6db028face8d8d701b69eefe1d501faa7d297c901a199d9a0c7029cac83b2c301c39e8abbc10702efd7ab03f590030200893600080d01030303030605001c0101000100
      (by decide) ⟨297, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block130 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,true⟩,⟨541,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 121 0xdff0200060d01fe040200000df70700062b01f60100082b01080e011256010dd10200062d01d001000c2d01015f012b0518080b1d1503030a0b0c0d101100074d010dbb020300052c01ba04020004000e14010b1e0106160106180103030d9f04010000030303030700030300800303071500400101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block131 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,true⟩,⟨541,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block130 (.nil))
      36 120 0xfc10200063901c00402000400050e011872010513019304010300082d010f890200050d010f880200050d01ff0100060d01fe040200000eeb0700062101ea0100142101052701cd0100062701cc04020004000906010608010080030307000303030307000e8f02000003030e8e04021700450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block132 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,true⟩,⟨541,1,true⟩],1261,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block131 (.nil))
      34 102 0xc490112b104010400077d010b2901124e0111e50200062b01e40100082b010c3101051101af0401030005110100119f0300050801119e0402000500080e01091b01008003030700109908000508011098040200050007060103030303070500400101000100
      (by decide) ⟨630, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block133 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,true⟩,⟨541,1,true⟩],1131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block132 (.nil))
      32 197 0x65b01178102000563011780040bc90500063601c001000c018d01063c32211659181816020c0d0c0d00070a010801b60103031691040b8f0700052d010b88040304000f570109490114f10200061d01f0040ad1020500052a01b80100072a0100000014b70500053e0114b6040e030d0a10351b011310100e02210e05010003030a9b04041b00063e0110060103030303070013cf0800061701ce0409eb020100030309e704040000139f1100050801139e04020000030300800303070d003c0101000100
      (by decide) ⟨565, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block134 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,true⟩,⟨541,1,true⟩],1053,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block133 (.nil))
      26 214 0xc0196012b1e15311207011216021226101818011011000501010801c0011ce3040eb70500051d010eb1040304000801a6011b9d02000537011b9c040dd30500063701ce01000c3701044e14040313151b321804080c010e0f0009018a011ae10200052f011ae0040db90500052f010db00200075201800100090601052101070100053e01198902000523011988040cc70500062301c4010006230103010009370118d9020300051a01d8040caf0400061a01ac04040000030600071601030318a9040c9702010003030c94040310002d0101000100
      (by decide) ⟨526, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block135 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,true⟩,⟨541,1,true⟩],973,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block134 (.nil))
      30 182 0x55901084b0105140127bb0413e30500061401dd040303000601880126a504139b0500051b0113920200070188010024970200000303249604129d0d00056d01128b04040400066d0118060106550101c20d3f0f08291a090f4206190c0e00051a01065a30232e27250b020401050a020d0b0c020a011415000501010e2c011ff90410850500062c01fc0403000003030080030307000d000501010d1c0103031ec9040fb502010003030fa4040310002f0101000100
      (by decide) ⟨486, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block136 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,true⟩,⟨541,1,true⟩],841,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block135 (.nil))
      36 163 0xe01b00101b5a9030005380101b5a8045ae10600051a015ad4020006370108580174d7043ab50500051d013aab0403000500076f0168cd0200051f0168cc0434ad0500051f0134a602000c1f014ad702000003034ad60425af020100030325ab04040016000b5501030341d304062412011907200d0211090522110a1610050100030320e90403002000210e0106060103030700030300800303070b00440101000100
      (by decide) ⟨420, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block137 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,false⟩],543,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block129 (.nil))
      18 331 0x3030cbe0afc0082030357b213a00e0006019f010601880106b6dc90fb0123faa201cbb7030300891000081d014fe1cee0dd0102e0ed83049a9d0303008911000a6c010501d80195988d9d8574beb2897484c396cb31ddaf89d701a4edb3ee9910c9e5839d0183d9e9e7df0770bb16ad030200892d0009060105190106001dddc6e1015db61ca50303008903030000000015000501010317c0a1109800820800083f01030303031ef79b908d0180b6dab8b101b196ba8cc301c286cf85af01f2e6aed9c140d7c581e571b7a4d5f70702eae4d6048c86030200893700086f0141f38be9f502cab8d1a0b933a0d0a7db15fbd9a3a7019a9ebbfec907a99de18d018bcc80bcaf0763a215b82b0008350101c7e8cb9cad02d5a4e6edd101ca88f3d0a301cec9c4b88f43add19ae101d0e9ecec8545cdf9ced70760a5159d0302008903030634001e0101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block138 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block137 (.cons rankEightThird11component_78Block136 (.nil)))
      22 476 0x7996bdd4b5479cfa80f901be9edfc19b28b294c6e7019fb3fa87896dbab6b3cd01e4bc9bf3ef0701a8cd19d12c000801940103034b8618c80082080006029a0106eadaccab011facfb01d4fe0c000c029a010183b7c397bf01a4f8eaee8b01b5d9bed9b12be7ebdd953cc8bfc8bb5e89e79f876eeabb8aad0702cd9bff04b3c22e000c029a0142bb9aacbd43e7cad4a101dbcba3da9301dfd0b4d1bf49998bf3b14ac5bc9b9501e2a995a18707019dbf19832c0008340101b6b5d588a511ede892a901f584aab3ab3ce79cadb7029ffddeceb97bb5f1d8bd2991fb9dbf070196a118dd2c000835014c98a2e0bd01d0ff94dca10293b2cdda9319b2e0f5bf5be699f3b101e0cd8bef9502a380c4ed8707018eef18942d00062901060021df97d113ee93c534f2e9bf0b9fdd9b2ca4b3951eb3af893fb885830753891ddc03020089030300000000048fefbc930121f2c301d086030300893d00085d013698ceca8701e79fd39df345f4dfc7e965ad81c3ad01bdf0c3eda3758992c18f01cdccd4eb850702d9bda604a6b8030200893200084a0132ada8d3010587ef4da8030300890303030313dbc412b100821900062901030303033caf87020001c703033caf8504010003031e97c304030000030300800303072300280101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block139 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨199,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block138 (.nil))
      23 397 0xb06010702b001568a8bf7cd01b4b09f95f101e3c3a8e5831cd8d9a7ef4bebe2f78101aa91f695a501d9a4ffe4b70701dc931c842d0008019501448397af0103cb8a548f0303008906c3ddf4c901198dcc01dec81a000d02b101afd7ded2e501c6989faee901d1b8bfdceb3ac7f4f0f745e8959ef95ca8d5fafd67c8f6a8ff0702acddbe04ccec2d000c01950140fd93dd8501cde7b6ee8916a9f89acb01bef691b1d707b8d2de990194a2f5ef9d01dad887b7df0701ce911ba72d0008019c0103033da81fca008203030a000811011aa2ec1d8000820000090009019f01c5eab6f4a335e6acffbf01cb84d0858d01d5b982a6e1018db6fdacaf01dad39bb7cb0192d196bd990702b2b39804c98203023200066201085e0106000191d1c7808d71f4bbdcb101eb8bc0acc3018bf49ec1af02858ba391c101e5ae97ede54cba87f9f70701b5c31aa3030200890303060042f0e5810104a3a851be0303008905f7a8db87011df79901d7cc5200081a010303030301a8db8695b10102c2bdb704bab60303008916002b0101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block140 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨199,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block139 (.nil))
      26 146 0x8018e010554018fb3882f84008207000701010f18013ccf20ee0082060012060106400101cd9f4cf2008203030e84de3dbb0e000a45010184f1dbd9cf0101ecd6a504eeb80e000e44014cbb17c4008203030600030325a4218f008203031400060d0111b48c30a100820700081d011de89da0ab0101fff08104e5c1030300891100080d01030303030605002a0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block141 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨199,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block140 (.nil))
      23 118 0x72401060e0105100106040106000203000812010f6001066e010187baf3d9c70184fdd993b334cba0f0a92d93d19ded7b88eefae378cbd4b4cf28999c91c50711c7ff05b3f40302008930000a1a010616012ab6c901ad80008208000b2c01130601030303030605000f1101020302001d0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block142 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨199,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block141 (.nil))
      21 56 0x2030303060500061601162a01101a0105060102030600020306070010200110080108100105040103030600000002030800250101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block143 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,false⟩],1095,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 419 0xc03a8013883cc877fb3a9f350ace1e90180ff8dad51f8c5a30199a8a38f6aa1db850702d4a036d1030200890e87cbd2b108c2c694a50f8acdc8df1190d1b5bb0583c4c2f51293d3abe90686c6b9a30712cde00190c7520008400137f0b9bb0102d0d136be0303008905a6d9e48f059b8ee19b0ec6a880e10ea3c6f88504ece2d5cb04e197d2d70e8cb0f29d0712b4b801909538000841010190c9e9a90102c8b936ac0303008903c8fe88c505eb848bc906fc878d8b0de29996970ef39c97d91195a29add12a6a59c9f0711fb8f018fe439000763010601c901aaa3a88b01aaada9c701aab2aaa501aad0aed901aad5afb701aadfb0f301aae4b1d10702bea535e3030200891396bca2cd06ac90f2f1139986e483139e9be6ef0ce9868f8113a0e6a8a50cebd0d0b70711b484018ea356000c5e0128a6c6a91bf3f9fd6cb8cde747a0e8e30197e5bccd018bb2f0a12ebbd08b0702b4cf35ae030200890bfd85e29f0d8cfcbfeb0dd4f7eed11184dc87b511ccd7b69b12dcce93e713a4c9c2cd0710f0ac018d9703020089000000590009040103030600010400810800310101000100
      (by decide) ⟨547, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block144 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,false⟩],1011,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block143 (.nil))
      26 276 0x30308b3089600820800120601086b01018d99db9f010387cc38d3030300890ae6e0c6d90115b5980195f11b000c40014ca8d0d12496ccc55dfae8bf01819f989b1fa8f8950192f1b08930fb90830702fedf38a9030200890f89bfde950114f79f01958303033600096a0105660123e1dab50102efa637ec030300890c9690b6f301148b900193e103031c000640012a9dbeef0102e7f237b10303008901e9cca9f306a1e3e9cf11c8b2d9bd0cdbf2f8d105edbbc8bf0aa5d3889b03b79bd8890713d7a30192c438000844010303060049a7899d0102e3fb379d0303008906a9ede0e910f1efc3bd0d84f8d7a708999f89a304aca89d8d0ef4a9ffe10b87b393cb0713bbdf019291030200894000310101000100
      (by decide) ⟨505, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block145 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,false⟩],921,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block144 (.nil))
      28 399 0x3030aad08c906000e12010a8208c104000f1201cb08b903000e1201099f08ae04000512010550010600030308fa08a700820303060036f6f3cf0103affd3a17000501a4010e8bcbbbd302e6d5e6af05b894b3dd04d99993f107aad7e19f0ccdd4fbfb0f9f93c9a90717cfee0199bc2a000b01e901e0e1f9e1c502b6b693dcc97beb82da8b02fce7d0cb9701c29cbfc8d90297f0d9c3dd5da5c8c19f0701a5af820396852f000a01e9011faabbaf25d0efbb28e489c13bd7a5e53eeabfeb4590f3f748a48dfd0703a8a339ea0302008907aabac9eb011799f50199800303340008730103b9fb9de6ed0101a2b5b40394e8030310000801950173f8eabb52948db7018c818ff526d2f8e960bffba73edb9ea378c8a0e10703a1c939be03020089098a9be09d06be949981059890b5b30ea2a8a0df0cfca4bd910ab09cf5f5098a9992a70716eb8001988c5100063a010303030301d888aba6cb02d3e393a28701a886be8fe54882e3e29902efbaa0eff71880f6cbb302bfb8b3d99107019fed860392b3030200893800350101000100
      (by decide) ⟨460, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block146 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,false⟩],861,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block145 (.nil))
      19 494 0x60183014aabfdf50104a8b33dd4030300890dd7d0cee105d7dbfe950981f3cdaf0eaaddb9cb0380d199e509d580b8990cff9887b3071e9aea01a39138000a02850169b9a6d2a70195fecfb39301aca1a3e3c902b1f19e868d02c893f2b6c302f4d99b97af038afbefc7e50701d3bbe703afd03100067c01083d01060066e5c9ef22a197fb41b4e98179befba515e6f8ab548e9ab773a1ebbd074dec179c0302008903032900060e011bd70b8b00820000080006018901028aa0d084b901978bdba2cd02a9f9bc91d702e9ab94ac9363a8bedb9d03898480b9b1018381aae8bb0701d0ce8303ae9431000c0189010bd808e90400060189017a9fee93010484c53cd0030300890a96ecb28709e5c8a9f309ccf6a5e908b98a8dad08a0b889a307ef94818f07d6c1fd85071c9fe601a0b538000a01a201018e9ba0aeb102b3e6cf99a50386cca6cedf2fb3e08fbb018299b7c4f502a7e4e6afe902facabde5a30701c5ded003a8b603023300087e0103030afb08d600820303060035dc9aad41f7d7d14885b6a36cd7ee8f72e5cce17f818a8501858ee8d70703f3f53c9e030200890eca97dcbb0fa1e5cdb707f6caaff509fdb482e902d298e5a703a9e6d6a30baccfe4e1071babb9019faf030200890000030303035ec9cfa1a70101bfb08f03a5d3030300897800230101000100
      (by decide) ⟨430, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block147 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,false⟩],789,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block146 (.nil))
      22 412 0x303139809c106000e02a1010a0295013bcce1b70104f38b3fd3030300890d889bd69b088996969705c9d3b69504adb3f28901edf192870acfdcce83089099ee810722a5cd01a8b438000a01870102bbf0eddbbd0f8082a3a101f5d7e3c79369a5cf9ebf02cffdb0c2b1238cc58a950289e4a6ae870701f0879b03bdc82f000c018801109809a004000601880158cab1a50104e5d23fb50303008906f1db89d106f2bcc7c506f2eda6bf06f591e09b06f5c2bf9506f6a3fd8906f6d4dc830721c7c001a7e538000a019a0150cad1a5b702ef9e89f8e302bece8cb2b91aee9b8cbd02ea91d1a6930288f1d699bf01d8a1d8d3950701eaf4c203bbf930000a019c0103030ed109940600051201055001060003030de3098300820303060033bd95c30104bfdf3ea60303008905a1b8b7f703f9cdb3a30abccbfff906c58af1fd0d8889bed30be09eb9ff03f5b4e8d5071fbe9901a4eb4600063c010303030301c7f6e1f3c102a095cfd8f502cca586cbcf01c79e8cbbeb01f3adc3aec502cbccb193f902f7dbe886d30701dcb3b203b490030200893a00290101000100
      (by decide) ⟨394, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block148 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,false⟩],735,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block147 (.nil))
      20 569 0x61b2a0b936c8dacd57f5d9d744fccc9366a9cb9d3bc085b15ced84bb0705a58a43960302008906829be99d012583c601b1dc0303008936000903de01ebc1dde901bf95e9b3bd0287eafd9ea70fa3eb9fa357f8ff8a8d01e9a3a6dfe102b1f8bacacb0702a9c8d003d69a2e000b01f801bcaeb4cecb04cfccfee58702d9cee1e7e501948fbc9a99049daca3adf731afe9b3b303baccd0c7910732b8119a2d000801f9014deeb1bf0105af9a42d10303008909c8f492b90125cab801b0a51a000c60013280aa869501def9aca1d902b5b5edafbb0184cdf8828701db8ab98fe92c99fdabad0182d6beb98f07029fb2ee03d2b730000a62015cf2feed0105aede42af03030089068685f9fb0125c79801afcc030300891e000801e90102b399d5dacf029fd4b883db0295f1e998a101dba29093c501d1bfc1a88b01bdfaa3d19701b497d4e5dd07029bcfba03d0ca32000601e6010501a9019c8583ac8b02ada9eed3c701f5fca4a7a504c8afb6f0d9049181ecc4b703a2a6d7ebf302eaf98dbfd1072efa10e52e00073d01057201060002b8bbb4c5d303d794d6d0af04a6c1a7d5dd02cee290cef1039e8ee1d49f04bce883defb058c94d4e4a9072cbc10c43100062a01060048d6cba94f988efd52b8f0e765fdbbe3699e9dcd6fdfe1a17380c38b0705a8ba418b030200890303030303cb9e0ca5008200000000030303032d919486d969f8d8f9ed02becaf0d3b70188c4d4ecf302dd96ecc6bd2dc1c6f9d1028293ded39b070284bea503c7d1030200896e00250101000100
      (by decide) ⟨367, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block149 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,false⟩],663,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block148 (.nil))
      22 554 0x2dd6dfb101059dd746b103030089058fc3f0d70124cfe101ba9d1a000d019d01cc82c3bfbb2ee4d9d8b77c85c8f4f50293eb9bffe929acc2fca701c3eea1b5a302918f90d1e10702d6b5c903ecdc2e0006019d0107019b019fd8b0829303ebdb9291ef0288abd3d69d03ecb3fa85b1028984bbc9df02d5879dd9bb71d7df9de90742e712f02d000e02b4016289adeb0105a08d45bb0303008908f2fbfaed0124e0e001b7e51a000c019a0101a0d7da98f901c493c4a18d35ecea859701a0a0a89dd311f9ce81dd35b5b889f101e797fcadfb0702d1a78103e6a12f0006019901055d019aa987e78321b3c7ae9f0181baf9d9ad0188e382cd8101e8eab4f88f03a8f999ceab048980cbf9b9073c83129e2d0008019901208c89bb015cc919f50303008903030f000550018dc5a0cb01258edd01b5b803030d000a01b80178fec8dbdf739d8e8fab0294c5eb99910283a1bbb3f55c97a3dddb56b5e991a701f7dec69b8d0702c0c1ba03e0862e000a01ba0104a8dbcfb0fb02d1e7adf5f701e6ad9d98b501b89ec590a94ce4b4b2e703ccbe9fa0e302e1848ec3a10737d211e30302008903030635000546010600408cca850105aacf43b9030300890aa382c6b10ac8caa5a50adbae94df0bcc85b1bb0bdee9a0f50c84b0ffe90c9794efa30725aaac01b2b93a00083c010303030302bd89dcbfd712cfc4a88301d0f29ffc9902cc838ed59d01b6e682c9b301dfebd291df4acec685f50702add0a003d890030200893800290101000100
      (by decide) ⟨331, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block150 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block149 (.nil))
      21 460 0x388dd9bb7eb01ecc8a59ea7019ebdea91c50182f4b3e7f934e9f8db9702d1caaee4d30283bff3d7f10758df14db2e000802a101528582b30104faa949b20303008907b6a9f2e50122d8a301c2971a000c7c0101ada9ddc991029ddcbd838501c6c4c9ffff01f8faa2eddb01a1e2afead50292958fa4c901bafd9ca1c30702cfb29c0481e132000c7c014be9df8d47c2e3b145afa5c338bab2af36a6f4c131fff8e52fecbaf7070584e648d803020089068cbbacc10123a1d001c0aa030300893600084201029dc4f1fbfd0288f1ef9de101fec8adeed301c0cfa5d3ff01b6a5e4a4f101a1d2e1c6d50197a9a097c70702d4a0d203fced32000601d90108019c010a3b0132f0b3c98b01a983e1dbc703d6c0ce9da502d494ade3d9019ceaefb4b70292fe9dc6f35bd4df97d1074cc113e02d00073c01055b01060002d49c8e8ce31d84c3ffff02f8b0bc8ecd03c0d99892a102a58db38bef03e4edc6948b02c9a1e18dd90748ed13b203020089030306004daccfcd010594f3478303030089030303030a8df60f9700825100063b01030303032b959bb8ef3bb9ede6fb43cc96fe8174ba8e88a57cccb79fab018cf189cdb7019583b2e4bd0702d480b003f196030200893500250101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block151 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block150 (.nil))
      25 367 0x63b0102cab5edfaa309bed591bf01d8999ad28d02e2f685f6e101c2bab9c2af01f0d9b2cecb509de69a990773fa16da2d001401d80134cde0910104d5fd4c820303008902f0d8d9f70120d9ee01c919000e01f6018db2c9bbdb0182acdaf1d70282bfe1dcd501e1ae95fec95695a0c9c74b8fb1ffc301cba2b8eac10702cab5aa0494912f000c01f50101d8babde6b333acf2b18f01a8adbea4fd4893bfa29101bd948b95ff1886bfe0db018d878bd4c90766ad15e32c0008360101fbafb1bdbb018ad9f6c9b7029e82fdfcf502e3aa96fbe95fabd4d4a70385fde3bba30181ffa193e10763a415c70302008932000f0601054001060059f9d4af5a8ba0bb5a9486c15ac8eae55ad1d0eb5ae39cf75aec82fd0704f79f49e0030200890882cbcaeb0122c2d901c39003033600063b010303030301e4fc9cf1ff59eee8aacb14a88e86f101aafec1f0d565b7e7ccfb01f6a9dbe5c701b0e381c1ed0702ceb6c00484a20302008937002f0101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block152 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,false⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block151 (.nil))
      17 398 0x1fed0e69fab0197e1f2efe764aab9988554f0a28ab921b8e8b2d701dfdcb8849301aca4feacb10701a2b219b42d000836010194fbe8b58301f998b5869f01959bd387ad0195dba8ac8131dec6ad8f0195fb92feab31feb0ffb907019af7198e2e00083501028986d098ab4aaf9e89e70188a299848501c196d2deb901ff89cdd8d740b29bca937ea596c4b1070193a8182c0005029301030306004ab185930103ff804fec0e00085d010dac9a18e305000d5d01ec9bf987b142c9c9c6a566f7eec5df4eded382bb738cf881f501bbe9c280e901e097e780a30702b4b2c904aef72d000c5d013bdbf9c50104a19b4ec00a00085d0113879116c105000c5d0101cbcd9484973e82d196c301f1f5ffbfd943ef86d6dd01f7e2b4fff36a97f2929f23b2d0dbb50702bcf3e304a5c62e000c5d0148c791fb0104a9e34e8903030089030303030cd69e15ef00821900063c010303030320cf9ba2a901d7c592a1fd35c4a1a1e75faeada0e301bae9a8e0cd74a3b3a0a101cfdeaee08b0702bee3f204a2c40302008936001d0101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block153 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,true⟩,⟨457,1,true⟩],1657,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 245 0x47ed020005170147ec0423fb0500061701f60404000046b90700051f0146b80423a10500051f01239c040404000a4101458d0200057b01458c042204000601c50122c6020009018801051c010822013f97041f04000622011fcb0200062201008002000e64013ba1041dd10500051a011dd004030005000b4a0138d7041caf0500054a011cab02000a4a01378f0200054a01378e04120c0d11040b0632081b051030010e05010003031bc704041b00072001071a010000030333cf0419eb0900061d01e70403000003030303070032ff020000030332fe0419c7020100030319bf04040000030331e215f800822a00410101000100
      (by decide) ⟨828, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block154 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,true⟩,⟨457,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block153 (.nil))
      36 146 0x1849903000501a201018498044205000601a101428c02000601a1010832017593043acb05000532013ac90200083201115a010d1c0162fb0431c10500051c0131bd04030005000b5b0103035ae1042db507000539012db004030005000e14010e2b01071d0151f9020000030351f804298d020100030328fc04040000030303030700030300800303072400460101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block155 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,true⟩,⟨457,1,true⟩],1405,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block154 (.nil))
      36 202 0x6290106b0f1030005370106b0f0040398c107000537010398b804040006000b0e011201bd0102f0a90300063801f0a80401b89d0600061d01b89404040400085d01051b01c4d50401a2b5020700052b01a2aa0403000002a2c3020000030302a2c2040408050f0e051b20110916180602200804051205010003030191a10404003000062901f0c50478a9050005290178a202000929010b2301063101030301bfff04608102010003035fff04030000030315000e080100800303070003030303070b00440101000100
      (by decide) ⟨702, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block156 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block152 (.nil))
      20 299 0x30347a115c100820303060041d3d7df0102e1a954ee03030089030313a9a528e121000a019501018bf4c0b2f50196fd9085b9019cc1b7eedb01bddba6e6a701c39fcecfc901cea89ea28d01d3ecc68baf070283a4d104d28503020089000038000a01c50106000188ec80f1db74c985bfd76ab7c7e6d52dced5d0c923bd97f7c70f9a9cc5c30588deecc10701bb951ad72c000a6e0135d51fa204000a6e0117ac9c1ff50082070008610131d6ac9cd701029c8a9404c39c0d000c720101df9f8dfdf3019f90f9d8cf028adfc1c4bd4ab584d4d101b683ccc0bf75f5b89b9b01e1c48087890701adec1a84030200890303060003033adb1ef100820303400008110119919e1cff00820700061b010303030379e4eff3bb0102a5918404bc9b030300891500210101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block157 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨193,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block156 (.cons rankEightThird11component_78Block155 (.nil)))
      25 115 0xa5b0105d0f1019e9806000c30011e949c22a205000c30013cb01ebf00820600082a0109a88c5ceb05000611010501010336a5a81dde00820800070101150601060c01459a17b0008203030600030327ca20a3008203031400060d01128f8c2c81008200000000030303030f002b0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block158 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨193,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block157 (.nil))
      32 104 0x824010601000508010701990107220109beba05ae97008208000506010f23010811014ed9b358b20500073801090601060c0128b621ae00820303060003030303060f0006150182010005010103019da1c728f1008209001e0101101201020302000f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block159 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨193,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block158 (.nil))
      20 51 0x201000852011820011118010f2c01082401060e01051001060401060002030303060003030600000002031000250101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_78Block160 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block159 (.nil))
      24 60 0x201001050010b2201104601112601060a01051001030306030007160102030600020500151001020300000005000504010303060300260101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block161 (hcut01 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],183,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block160 (.cons (rankEightThird11component_78Block117 hcut01) (.cons rankEightThird11component_78Block116 (.cons rankEightThird11component_78Block142 (.nil)))))
      18 64 0x30303030500030700050601020305000203050700051201223e010d1c011331010303030306000307000a1001050401020306000000020308001d0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block162 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨173,2,true⟩],1155,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 396 0x30301828183aab109bfd0aba536b1ba86df71b7adf5bb019ea997d0f525e7e4d1e952d9ceada30761c21dff2c000a630157ebc3cd9301bad488fbef14b2a4ec9d6595ee91b10196ca90e8df21dccfb0bb5390f287e9075cc91dcf0302008912d0a4fadf01b19c91d6ab26d8b4a3914ee8d2f3f5019e8ec9a1db62f0e29ca701b296d8ca8d075bad1dbc59000c0197011caa8cd8976ab3cb90c30191b8aaacd9019dc3f880dd01c4c8d79cf334c1a8809f5bc6879cb50757a51d9703020089389cb7eb8301c5b5a2bf9f2bdd9d9aad12dee7f98159ab9da38f069fcda8ab4cec82d2b90755e11d85580008330173dfc18bdd0583f080c140c0e4faf301bfd8e7d99f15c0a1d3d1018cba8bc8b501c7f780c2e70752971cd9030200892f000901010312fd928bd55e949481990ee1aac1fb06a9dbaec701a0f3c6e3a9028df3e4ed019cd7df99cf074f981cb7030200890303030301de9b88c9eb01a2f7dbdba70ed9818ec54a8982edf901a384b0cc9767e183ddd301c0dcb1bbf1074cf71c9e030200896300590101000100
      (by decide) ⟨577, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block163 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨173,2,true⟩],979,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block162 (.nil))
      47 591 0x3031090e892bd5cecdac6a101839ad3e09305b0a2dbbf2bde9bf5b178ba8ea995019ee887c387070188bf20cd2d000503c001cbb786e701ada6f5f9d348cbeae68905c3e7d7cd53f1c791833dc49bb6ef018bf1faf0a50701868820c10302008931a48ac5d34bc59881af01b3a3fac2dd4ceaebaef101b4c9cdf09f19cea3e4fb0181ad86a6a9070183f820a85a000a01fd010564018c819ccfad0199e9bab8d143b6edb1a36cefc6ed8f16bcf9e5e124a597cf850188c082bfd7077bde1fec2a000702d60183a598959901b5e08896ad129cbba4f701a9cd8ba8b30689beb6fd38c4aeb89151e1e6b8db0778f81fd42a000801930101a4fefbf48f01a1f0dcec9b40aab193e136ffd3fc850195b7e0cccb0192a9c1c4d730e395ec9d0774871fb2030200891fcad2a09d01b2dedc9f81019adaebaeb30ac3c68adf01b5dbc0fa910185d3df98f56dcfeea8a70771dc1f915c00062f0167bdb39ac72cc3d29eb30f86e1e0a922bf9188ed0582a0cae3018eae91ebcf70f1a1adc50770bd1f86030200892d000501010311adfdf4ff01aae7d788cb01939e8dc9f105e4d4d1d501b6e7f7a3fb0187d4e4a6c7708b9ae7ed076bc11edb0302008901b6ffb1c8c17e80eec9f561c1cd8acf01809cd6dceb63ddb59dc52adef29ef90e9fd0dfd3076aaf1ed00302008910a7cfc7ab01bacdfdf0e701aab0f8c0854982d89bb938e5d2ead718abc88993088ec2d8b10767e41ec60302008903030194bbb8b8a331e3f9d1bf389a9e8d76c183e7e14595a4b4af01b1c5b8cccb018099d999990764c91e9d0302008901bd005b0101000100
      (by decide) ⟨489, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block164 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨173,2,true⟩],809,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block163 (.nil))
      47 345 0x6620130fee9faf565fbec91b936c485eadb41cebdcaa71296d7a3c94793d9ba8d17dbf393af0701c69223e32900062f0121cf8da9df3dddd9c7ab4be4ffd6910b9aaf8df519a1d59cdb35b0a1baa743b7c7c98d0701c1f323d329000a01f70145dfb9b7d94190b2f4ed018bfccabcb77e8fb6f3f32ed498e9bd2a8592a6d174f1a9ee9b0701b5f623822a0007300189e3808bcf5e8383bcdb48938595a162b7f8b1c54cc7fa8a8b20e7fdbb970af7ff93dd0701aec622d4290007620192d2c1e19142969ac78519f886f9ff65e0b0b7db3dc29cead5018bd4c596c963b6b1c9c30701ac9822c52a000631010d91ecc1c90183effb929d1ca99980c73ad7f1fec37686f9a6ed49ef9ebdc101859ea5e5eb0701a39b228a2b000631010190eef7c8d52bf6b3fa994bfeedacfb67a88fa9c70187b0c8dca922b8858ded42c0bec0cf07019dfb21ee030200892f000f01010301005b0101000100
      (by decide) ⟨404, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block165 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨173,2,true⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block164 (.nil))
      48 392 0x303020008610134dae4a8d774938f835de4eab7993994f6df9d1fa1ce92b3629efceddf48abd4a0f50702af9427f60302008972839e96c310c19facdf58d7ece6ed26818a87c16e97d7c1cf0cd5d8d7eb54eca691f90702a7ff27c855000635010601ed013385beaac73099c0bfb36ebcdbb8a965f8e1f6ed24e9c992e321fdcba7cf60a0e6a0c5070288c726c629000801ba0118a2fcfeff4aaaccbccb21c1cdb2f133feee9ad50b95ef90fb3d9dbecec714b4bfc4ed0701f8fc25f40302008921f6fbc1c130c9b3a6f537f2cf99cf63e9f6c9eb6b9392bcc579e5caa1f901818ee694d30701f5cf25e15700065b0101d588fe8d79adc1beb12ea2dcd6c34782ffaf3cb39f9fc12d94d6d7e56980f2f7f70701ed9c25ba030200892bd1ecbcb70bfebb80e340959685b9699be997bd15b1dcd7937ddf92e0bf29f586a0950701ea8d25a7030200895900050101036cbceeb7b1018187efc4a544d4bc8fdf0182b5bfb6bb46828c81f55acd8d8ee91e99d9daa30701d78124cb03020089030332005d0101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block166 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨173,2,true⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block165 (.nil))
      47 244 0x736019e2ec00300060a0147ee2df804000a1e015cba2bc70082030369912580008203036ce023a8008216000835013ca1a6d0e33eedc8ccff0ca6a6fbcd148b8cf0a1499ed0bdef4beaf2ba8b19a3d0e8d907038e972add030200892d0009010103599ede94e71f91b19ad33995c0e4896798d28fcd138795cc83478fb4deef6193c4a8a50702e4c929ba0302008903031ec980d8a90dd792d5fd3cedf4f9e70a98aaf2e339af8d96cd28bd9f94a157d481b88b0702d9a429a00302008932d2bfdfb501929a83f959e586da9b36d7958be71df7829e895de9dc86cd4589c998ef0702cdb728ee03020089018a005b0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_78Block167 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨173,2,true⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_78Block166 (.nil))
      32 79 0xb1401b609d4008205000820010630010ef009a1008202030600030302030600021100090e010818010601000508010e300103030200080801030100061e0182010016180102030200270101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem rankEightThird11component_78Block168 (hcut01 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],169,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankEightThird11component_78Block161 hcut01) (.cons rankEightThird11component_78Block167 (.nil)))
    28 111 0x20301c4ac01baf900820a0005180106530182020200074401066e0106180103030600030500071e010bd60ae70400080c010cb50ac700820307000506010203060002030dbe0a8b0082030306000000020314002301010b26010e0a010606010303050003030507000a0101000100
    (by decide) ⟨84, rfl⟩ (by decide +kernel)

theorem rankEightThird11component_78_closed (hcut01 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],169,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEightThird11component_78Block168 hcut01)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  change (rawFangClosedBelow [(3, 3, true), (7, 2, false), (11, 1, true), (19, 1, false)] 283 4 (10 ^ 21)) → rawFangClosedBelow [(3, 3, true), (7, 2, false), (11, 1, true), (19, 1, false)] 169 4 (10 ^ 21)
  intro hcuts
  have hcut01 := box_closedBelow_iff_raw.mpr hcuts
  exact box_closedBelow_iff_raw.mp (rankEightThird11component_78_closed hcut01)
