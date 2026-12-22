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
  private theorem rankEightThird11component_77Block0 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩],481,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 507 0x2d5afccf1d501d4dcdc9f9903f3ddebc7fb71e599d0c70390e6a8f9a9029093b8a6ed04af94c7cfcf0744f210b12e0009019601aea49dcf6499d2db019c9eb5a17892e4c501b097c78b668cfc97019e91dedd0705a1f233ba250006680101bec48ba902bce6cefd02fbf7f0e705f6dfbbe306b5f0ddcd07b493a1a107f3a4c38b0724eda1018893030200892e000601a80101c9eac793dd01fdeecdfcc10588c9f4eaf343a3c2b19f03cdfee99fd1048282f088b501ababd082e70740ad0fff2e00093601e99caf89c5029ac8d090c905ace3bfba8b4ddee5839703dff9d4acd90491a5f5b3dd01b0b7a7919f073db30fe72d00083701018ebbefffdd01b3fad8acc101c6da8cc2f302b796c5c99f02c9f5f9dfd102efb4e28cb503829496a2e7073ab00fb80302008933000801d00110460135c2afd7c101cdc9f390f50299cdd4edcf11ebbac7eb5def9ca4c501f5f6dfddf902c1fac1bad30742da10980302008930000501010301000c01010801880104f6a994bda902d5888996fd04be99a5e0e703cdf9c8a7e305b78ae4f1cd0395e9d9cba104fefaf6958b073ee70fe62f00093701a69a9c99f1058698a6cee505f697abe99f0590bfbda1fb0680bec2bcb501daeabf8ba902cae9c4a5e3073bf60fcf030200890303060003030639000901010606010000000003030500010700810c000f0101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block1 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨463,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 583 0x303030306002edabddff501fbdfe18eb924a9f791db0fc8e9f5a703b483f7a0c90598a3a78d03a9d3b0d2af074e82119d3100080198010187b0dc890105e88535b60b0007019701e1b8bcbf0128d8a6018dac030300890f000801c0014398ba918302a9968f939f039c94f9d4ad16b2e8db810189b1d39c8f02efafa89eab03e2ae92dfb907029cea9002f5fb30000b01c201f2ebeebadd3fe9f1b3c174afe593f303afd39bd69f03e4998fb6d104cda4f6f7b50581eaead7e70748bb10e72c000801c40135c5f2a50105c4e934e3030300890303030307b4eeb780d10e94bdb0a0c502b3d1cee0bf16d2bebac09b0af1d2d9809511d1a1d2a08905f0b5f0e0830726e1e5018bd143000a40010303030303a68a9cc4b702818f8ac3e303c399f3c3b903fdb9a1c1bd0196b3a6c193049ac8f8c0bf01b3c2fdc09507028facc302f1b836000a0283010484b883eba504d3de8ad1a904fbb18e84ab01ac92d6ceb701d3e5da81b902a38be0e7bd02cadee49abf0743d810b42f0008360125e2a2f5cd02f9ecb5a3f101bcf5afef8303eb9bc9e1ef02aea4c4ad810582aed6dba503c5b7d1a6b70740ca109b2e0008360104f2b38df3a573de89d1a901ecbdc59cab01d0e6afa6b702c9c5eaf1b904bb84e287bd05b3e49dd2bf073db40feb2e00062a01060069aef3d97c8deaed28ddb6b760fa9bf30dc9e7bd20a8ded10186b88a9b0759e913be0302008903030000030307c9b6b58903a5eafbdd0583e9b38707d897d78301d6cde6ad0592cad58106f0c98cab0722b1c90188b2030200895c00270101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block2 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨457,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 698 0x3030200053601a69fb0e6c376afa7bfdf0398a1beeaed0288d1a2f6c104aac3baa1cf03fad3b0faeb01a8f190a8f9074f8511ab2d0009049301a19fb0954a99e3d91ed6fdbb6ecba8874388c1e90196c5bdad6b82d78f0705f1e735e223000701d50180a9fd9303fcf6d3ef03fb9cff9d03f18383b103efa9aedf03ebf685bb03ea9cb0e907299cd7018ea229000d01d50188aa90f88502b9bf93c589039289d4ebcb0390d8dbd2d703e9a39cf9990185c89ec69d01de92dfecdf0702a0c8e502f8b431000a01d40104a0c8a08f9b049994e6c49701cbdd8ce69501b5c2e0858903fbc780988703f493c6cd8301a6dbecef810749b510f52f000801d40165df808170c6dfb575facf8f0196b1edab019be5dd8501a6cdbcb901ac81ac930705ce91358f26000702bf01f1c4e88703a88eeef306ace3b8e901d0c1cdad04d59697a3038be09e8f0690b4e8850727a2f7018cc62900083d0103030303019afbfdf4b103dbe392d7a502eb988ce8df01e9d38a91bb798884a2f503b9ef9985e902c9a49397a3070292f4c302f3ee35000a02820105b1ddd58b9302b1ccbeb6ef03cbc7f9cf9d05b3a4cfdcb1019997fdefdf03cd8ef4a0bb04e78aafb8e90744ca10c12f0008370104dffcea82ab04d4d2bcd3e701ecd3abb78501cad4a3abb904a7a98799d7049bfed9eb9301b3ffc8ceb10741b710a82f0008350102f4838dbf930eb88ad0ef01ceee8aa19d04eafb85f4b144fa83b5df03c5e682d6bb05869c82a6e9073e9b0ff82d00062d01060001a8adcdb944e8e3cd6eccdcd701b297d79324eef49d78b6e6b101a29adfbb0704fd8633f10302008903030498f9a28f07a0d2dc9b04fb8ff2e106bfbd94850499faaacb07a1d3e4d704fc90fb9d0722ebae0189a457000a2f0101b2f4a4cf01bbbcefdb6188a2a17ae283c520adb68b28f68197018bf399dd0704e18c3382030200892900290101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block3 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩],459,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block1 (.cons rankEightThird11component_77Block0 (.nil)))
      22 345 0x3b9abd98ad1ccfa285d102b3ec88c8a301d88ab7908f03efa79dd2e103d0dc82c085019af480ead70757eb11f32d0008690101e6b5cb8aa53aced894a904d09bf1e5ab4ce79983b704e2b4b2d4b903b6cdbfdebd02e0da86a3bf074fb611ba2d000634015ae4cf93d101abafc9b7c501d3d586c9bf03c5b5f5b59b03eddbb2c79504bea6aceb8904e6cbe9fd83074bd5119f2e000a01ce0104a3f3dadc890192b9b4c0dd0296a9bb90870394afafb28304989fb681ad0186e58fe681028ad596b5ab07439010eb0302008933000c01011c018f0103030303050001919bc5b3ad62f7ada8d1039a96dbcda3028faa93ad8f04c6c9c1d1e10498a5a9c78501b2e1e397d70749c910e6340006350102bedaecc0b903c192a0a0cd01abe080bbd704b3869bdc93029dd3fbf79d03a08bafd7b1018ad98ff2bb07468b10cc0302008933000501010301000901010f120103030503000e0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block4 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩],431,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block3 (.cons rankEightThird11component_77Block2 (.nil)))
      32 453 0x1106010503b201050002b58c91888302c4cbb8959f38c690b0ad678485d8810382c8d4ca8f039287fbd7ab018682d3f2b9075f8412c02f00076701ad86faf7b50387defed3f902b58b80c29b02f3f9f7cfe702a1a5f9be897bfdfd9acd29a9ff88ef075ccc12b02c000867013a99eb86ed01b49794a69101f195e8f5e313b3a3d7cf50b1f8a7a101caafa1c6c50287adf696970753dd11f52c0006330104cbbf9883f9208ea6e68d37c083f69701c3eab2d6d301db9c8fe6dd0289ffca86f102a1b1a796fb074fe211da2d0006019c010501df01d1ed93a9f10288b6e184e5049f9fc8939f02c2fcb1a3fb04d9e598b2b50490aee68da901b08fccd9e30746e111a5030200893200280101067c010500039f87d99fcb038cd1d491870383b6d1c9e502cc94c29e9902c2f9bfd6f702b0c3bac8b302a7a8b881910759e112823100062b010600019db9aabb2084efb732b399f501a0c998e910e6b3a735c388a347f1b2e107778b14ec0302008903030000030301d5abf191012dcbb80191f403033d00063b010303030302a5fd8f948d02d8a0ac8cb1748799c8c3028af0f0b1af26d7ddedc158fafae5e502efb7aaa1f70702bf908b0382850302008937001f0101000100
      (by decide) ⟨215, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block5 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨421,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 587 0x4d5e7a0f0f702c99a8692a301c2f3b8e2f904dcaddc94fd03d6878ee5d301c9b9f486ff4393a6d7d5074fd911d02e000902a50191fbc4d5019498a2990195a6d0fb019bfce9c7019d8b98a9019fa7f5ed01a0b6a4cf07068bc537ac28000703d2018fb189a9012ad0e50192b7030300890f000603d401030301b1efafe0c501bce49ba7c901c29ed18b8b01e2fd93e09701e8b7c9c3d901f3acb58add01f8e6eaee9f0702aab5c30383b70302360009039401a9e7f7a9cf66f89afbdb0284aaf6fea104b7868adac556e3d2aa8b0391c98aaf9704aefbe6b1dd074ab9119a0302008930000502e301c1e786cdc7058997dce4b303a6b385d1a902efcb83d8ed018ce6acc5e302d49782dccf71b2abc9c507478311802d0008370104adf687aacf038fa194c2db0595fbb09ba101b9fcd7e3c503c0d6f3bc8b02a28280d49704a8dc9cacdd0743c410ce2f00062c010600019ff8beed01a7bec29156f4a1e36dc6abcf1cfc8ba124c28ec57cd2b2970705b3c3368826000601b20103030ffbe3cfd7fb09aa88a19af706819ac9fcb50ef7edc8c9a90bcefff1aae704fda4c2ede301d4b6ebcfa10725e8d7018f8403020089370008019801689688e1010595973593030300890303019f8df19d04b9df818102c493d3b3058e9f97df0398d3ea9106b3a4f9f504bdd9cca7072494a5018cd103023c000845010187abb285018db6d7890190bca9cb01a2de98d701a5e3eb9901abef909d01aef4e2df0705829834ee0302008903030284e1889901238fac018bee030300893f000501010504010303060300260101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block6 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨421,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block5 (.nil))
      24 560 0x1106010702f401318e868bff02b1add5f6cb03b1bdbdebf101b9e3bf89d502b9f3a6fefb3df6bfd8c701be86a7cded07688813a32d00080195016c8ccd950107a0dd39ea030300890303049b85d0930132e59001998203031e000a03ac0116f1a2d48757e1c6aff37899d89de902baeac3b1ad02dba2d59fa3039c92f8fb8f03bccb8ae9850702e3c3f10394ec2f000a019a0123e99bfde74699abe2d357b1b3d58901bec1e383cd01cfd9eaf68301f289fadaef0283a282cda50761b712e32c000801e1016b8baca1509498d542d8ceef0187a5848b79e9baa55ef2a6d951b6dcf3070788f539ba23000601b601030301e08dbe85e7088eb8aaccd3188891fae88911ce8a8ccccd0882dba8f8830eb18695beef04e5d7b1eaa50731beb701988233000e3e010382bad6f8d179dc8fd8c503c898da88bf0180e8f2a89b03cfa5bcd89501c6c6f5b8894297d1e8830702dab58503929b30000601990108019701060001ddd3bc91bf02e895e1b88b03adb6f48bb1028ad4a8849502cff5bad7bb03dab7dffe87049fd8f2d1ad0755e612883100062a0106002ea3c9f92d9eee8d7ba3fc977895e8d3298bfedd2887a2f1768cb0fb0706b2a2388303020089030305b98cc2cf05b6839edb01f1cad7a101e8aeebc505a9de8f8b05a6d4eb9701e29ca3dd072cdff201949d5400083d010303030320b982c7a9028885a2cafd0186ac878ce702d2929097e301d0b8f4d9cd03b88594dda102b6abf99f8b0702b99fa40388960302008939002d0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block7 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨409,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 622 0x70d2d8eaab08bfddfce704a2e3c4ff8501eaaad4b6b901b6a196ffd74e8e9c92931a84dedbb107528411f12b000801b40160ffcbb10180fbfaa50190fa91df54bbdabb64b9f1f50184b6a0e90194b4b8a30706a2b4389326000601860105b884a1f5012bf0f20194c80303008910000803ce0102afc0cdd5e10294d2aad09512ead6edaf03ab80f29ccb01a9999eb9e5018eaafbb49902f5a4ac91b30702b3969e03898931000a02ae0167e58591a341bbebe9bf02e489aacc8d01f18dded4e10493db9db7af03edb2848fcb01a4bbac8599074cd011ba2d00093301bbfeaa9abb4293d9ebb7059eb1d3f502928ff4e9e901d59accd2a75baffca3a31ebad48be107498e11a02a0008370101a2f499f8a304ad9ebde8bf03a68bf3fd8d0293ebf0bfe1018cd9a6d4af049783cac4cb038ff180d9990745c210ed2f000802ac012afefecb0105c7e836ec03030c000501ac0186ac898d0126f6da01918f03030d0008690161decfa90e97fcfd39979ee70191cdd3e31387dfcd6986a3a1019485c58b07619c14b12300066d0106019f010484f2eccad90d8cff95dfed039283ff8fb701aca6a498f314afade3febd39b7b6ddd113bcbef6c39b07259c8b018ed70302008934000801a601018ad1e9a129f589d501a4fc8def2e9ba38b01a9a2a7a548c5c7d9189797f30705958435d12500066e0104a3effde704d4c1b0d304ecea8a8905fedea2cd069786fc8306c7d8aeef06e08188a50724939e018df3030200892e00064501030302000536018cdf99dddb068188edc8d704b79ed9d5d501849fddf4c905c2b3c5d2c702aedf9decc364f589f9c10736db0fcc030200890303060003030638002a0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block8 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨409,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block7 (.nil))
      23 544 0xb06010702dd0101c7e9efe8933cbfc4deef03e4ccfbe99d42cdfacdb103eadbb1d7df02dfb186cebb0299dbf189e9076b8e13c72d000801980153c5fbf10107bbfd3ad60a000701980193b38f970134a3ef019b9f030300890f000801c10112bfa482fb01b5c8fdf1f702878deae9b502b0d18496a9038295f18de765c5d6dce301b78ac3d4a10702edfb8a039ade30000b018301cbe1b6f6db039af6bdf1d77ea1f5c5d503f49fa289c901d7cad9ddc701a6dfe0d8c30392c9afffc10764a513862d000801c70120d2daf70107a3bc3aa5030300890303030315b5a1b791db089196f6cfd70df398beb6d517d7949d90c904d18894e7c710958ba4b5c315f78cec9cc10732f8a4019a9e43000e3d01028fd4d6cbfd0d83fcade16ebff89ed301f1df8dc3ff02d39b89b4f150caaf96d501b286ab87c70702e4ca800398892f000e01a501060002d2f0fbded301b8d0929aaf0384b7fc8add03e7c5fce2f10181bda9ae9f04998cfd8efb01b384a9daa90758a912aa3100062a01060079cbae930183ec82ef3cd2e99d5bb4e7b1149bcddf1ebca2bb6ff690e90778a915bd0302008903032a00063e0103f68ddec5a30c8597c19cbf0386c3c9c48d01a7af9fc1e112b58cf9f1af37e58ac0cb11c5c2e4f099072e87fa0196b130000a3f0103030303019eee8bf4f502dbab9cafb903b9c9e4ccdb34fa83fca7019398cc99c902cfd5dcd48d03adf4a4f1af0702c2b7d6038df1030200893900290101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block9 : (⟨[⟨3,3,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨409,1,true⟩,⟨421,1,true⟩],573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 174 0x789020104000c530154156e32177e120a161019080c0d000701960106bd021955553d131d0f01510817110c0506bb1300061e0106b302010000069f02053c402901841f3120020f0a05069d020300001c00060101053701f302450b1b29353760101c040f0110080405100502000005e50224224b142c370925220f2110100b0511100505e32e00061b01030305d10228104d3330261a10210f10010c0505cf0203000003031b004b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block10 : (⟨[⟨3,3,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨409,1,true⟩,⟨421,1,true⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block9 (.nil))
      40 124 0x63f010c8302000508010c82040300060701c301000508010bc204020400061d0109fb020300050c01fa0402000517010000030309af040700093a0108b9020000030308b8040200000000030307f3040100000d4d01931c34530c043010070910010e270007150107df0201000006000701010301004d0101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block11 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩],411,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block6 (.cons rankEightThird11component_77Block4 (.nil)))
      42 426 0x380e4ed838702e8c98bc4f302dcbb9ae5e90293e7f6abad0287da85cca301efbea48e8f01e3b0b3af85077eda14d32f000901d3010601ce01d4d180dceb19c6f6e6a72c9c8ab7c5019c9b809ef901aef093f09701d49abb92d301e6efcee3f1076d9013e92c000769018098ebe48d5b96c984b102bc82b598c301ccfbccf9af03ade7b98dc10388e596ade50182f787b9f7076aaa13d9030200893100056601e0f1fffc853693acfd8901a0dc94dfcb02a0a0e0ead7038ae9c8cd99608af5ce9d01cad3ddb0df076093139a2c00062f010189d0bd88b1759ed0bba56b85da94df2df094adbb23d79e86f50fa5b1b9e9058cbb93a3075bcc12fc030200892d000501010302f9e2b9dce93994e7ccbd01abd6edb3a702b591b2bea303a7d3b8a58d6785e694e101d9c7ebfbcb0751a012c403020089049aa5dbc49f01cdefd085eb27d4caa6d101b3b79ec1b50d9c98e29b01f9a8c8cee7538dc2efcd074dd8129c030200895e9af5faa1028fede1bcd549a394d0ef1fb3d1fe8b0397d18aaca50abbf0d4d90382d9a982f3074bba128f030200890303019300430101090c010303050300080101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block12 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨397,1,false⟩],499,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 593 0x6184f4ad6993e9d16d9ba4a30185c8848f0189cfbee10191deb4850195e5eed70706bad538ff26000601a50103fccf80bb0391e280b70685ccfff503c585ffe906b8f0ffa705ce83ffa301efabffe1072d9ad50196e62a000d02a1019e91838d9d63c7eb908146a39f91b302f181d4d9df02d3dd88db91029993f0ddf501fbefa4dfa70702bcbad9038efc030231000903890194f4eae4d702968d9fa2830483b38694990186fca3cc9d02f4a28abeb301f5babefbdf03e2e0a5edf5074ef911db2e0008350104b2d0f09a8f03c8bca2fe9b5fbdcaabe10388e8c6e1851fe9ee8ecb049dbe84fbd701b4bfaca99d074ba911c12d0008350169ca99f9d74285c2fb8302f0edf9f69901fa9ff4fa9d04a988abf5b30481c3d4f6df01ab96c6fcf50747cf118d2d000802a1015bbc8fdf0105ddaa37d60a0007018101aaa19ea302fc89e5bf03a4fe898d059ab7dee105c3ac82af069594c9cb06be88ed9907288da80193a5030200892d000801a60101cde6bafef503e8b0d581b902fd87a0e2db01eaabe9eaa77f82b5cbc90399cccfce8d02aea39bafaf070298dd9e0385da0302330008260139f4f1d90105bd9336de03030089030302f3d7faef0126ac8b0190e91c000a41015cafa4fb29dac3f710b093b51ee58ca905badbe7799996e35feee6a10761a414c9210006510100000303058ddae7d101259f8d0190830303008914000501010739013381c480af02a6c5e8a5bb27d6c38ec11180c1aae50483b48ae6eb05d5c0b8f703f88989f4fd0738af0fea030200892f000606010303060003030600010700810c00250101000100
      (by decide) ⟨249, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block13 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨397,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block12 (.nil))
      23 562 0xb06010702b601198cc9c68702e6d6e79ef3029de7c584e902c7f4d9f5ad01ff85b7dba36da6f3a78f24b7d18d85076ead13ec2c0008019a0173e9ceed0107d8f03bc70a0006019a0105e7aee5fb0135ee92019dc90c000d019a01ad80fdbecf03adeb80f7db03aea082d4a103b0de8cffc503b1938edc8b03b1fd92959703b2b293f1dd0702f982fe03a0f331000a01980102bfa9d687af03938199a4bb01c09ce9e6c103bba3b3bde501e8bf83ffeb02bc96c79cf769b297defd0767a913aa2e0008019d01498fbcdb0107bfcf3b9503030089030302d0f8e8fd0134bdaf019cc6030300892000083e0103b2ae8380c902b0e484859d01efff84c7c702a3c6bdd5c301e2e1be97ed6197bf9cc120b2bfdeeb0702efadcd039e9830000e01a001060003e2f79dc8c75895a3beb303b49be588a902d6e4f487ed0191b3f782e302a889bbc7cf62d8bec2c5075afe12cd2f000801db0153e3b7b13cb1e6a530d8fddf7edba2bb7382b9f55bd0e8e94ff880a30706e3de39d822000601b101030313a7c8bccbd717828b9b9c830c9a84f0b89917a9cd8ca99d0cc1c6e1c5b3109c89c095df05b48395b1f5072fba950198d233000a40010303030301c3a6cdd1e101eafc9bbc9501fee782b1af02f5e7ebf0cb0389d2d2e5e503b1a8a0d09903c59387c5b30702cc97970393ed030200893a00063b0104a8d5adefbf02acfee09e8b01af93b9b5b104b6a2eed79503b8b7c7eebb01bce0fa9d873ef5d3b4ad0754c112930302008903030635002a0101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block14 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨397,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block13 (.nil))
      11 294 0x602aa0171d9b0dd0109bae23efa030300890e0005029601f3deafb9a902dd9ad69cfd51f8e9cee709b2d8a8dfe307a7b6bc91cd0390f2e2f5a10185d0f6a78b07429bb201a6c82f000e01d80101ebcfa0ad9f029f95c8ceeb02b8f8dcdfd14ec58ae4b568a89ef59b019beec796e701b5d1dba7cd0703cfbfe203b8d830000a019a016fb48194cf02a7f493eadb01b3b5f5f4a102bbb9dfb3c501c6fbc1bd8b02ffbbd49397028afdb69cdd070189c715a203023100051201006f8deab10108f7c13e8603030089030306b386e0d7013ec4c801a496030300892100083f01038acaabeebb02fccf85d3b701adb5abf5f50183c3b9a4e902c4e1ece7a702b6e6c6cca367cceceee10703b5dffd03b2ae030200893500060b0103030303060500120101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block15 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨383,2,true⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 461 0x1a0ed8cf0ff02adb887c1cb01e5eccef135cf84a5d57bf4c1cdfb0288bfbc9ec702cee4f9c6ed070197d216cc2d00053a010902eb0177abf1a2831ba7f4959f01b685c0bdad02b3b8def4813cd795bf8f02f292ae8fab7bb0e4dab9070182cd15d82c0007690182d696e8b501ebb5a3d0f914b4cfb19b02e5b2ab92e7018eb1d6f3897790e3dbcd02b6f0c4e3ef077fa115c62c0008670102c7ae8583ed3985cd879102ddd6e4dce3038aa8a48ecf0283948890a103a0d183e7c50299bce7e99707738915812e00063101029aa1f6eef901f0b9acaf8d01dbc5878f975e8ba7cfd3499782afdd1faeb7eff10aba92cffb076dd014e02b000a01980101bb8cf198f14aa8cbbbe501f7ccf1989f02f0ccf196fb52c4a5ddb503ad8cf196a9018f84a5dce307619f14a32d00056101b98db2add702e694a399834f8fb3d39902b1b4d68c9d1aafe6c6b303a2c7a7a8df018bc2b7e2f5075cfd13f703020089029dc9b4b3e90188c1d69dbd3dfde792a75f98bc91a314d4cd868d02dffedeb1e10295baefa6cb075aa713e903020089600008010103da9fafeb9b01c5c7b69e9702b8c7c0949503efefee9f896897eadc8702ce97fec88303c19888be8107519e13a6030200893200590101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block16 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨367,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 500 0x298789e92e9fafbd30ebc2a740b4b3a34380c68d4898ebe14ae4fecb0705f6bc38f7220006019b0101c09adcdf05eaa1c4ab01ecf0809102c69ac6f504db9dfadb02f2efeaa70587f39e8d0729bda60196d003022c000a7d01039dfdced19903a78cf9e6ad03abd4cfb0f703c782d0f0b303cbcaa6bafd03d4d9d1d09103d9a1a79adb0702a2ad8b038ec332000a7b016cf39fd77efac8830187fe9c9924a6b59d2daa89b33fb1b1df48b585f50705e0d738cf23000701c301e490f1b30128a4e40195e6030300890f00083e0101cfc8b8d0a702d18ad9c99301a1b8ac85c9459892f08d02f6ace1acc3178886a5af02c89cd4e1e507029a81c1038caa0302320007018701073a0174efba8acd02ffa887ecf101a8a4e7d283028f8fc2e0ef388ca2c68102c2c4f0a8a56bc1d08db7073cfd10bb2c000a01b7010601b1010303060044e7faa50188e0aca959cacdab01838ff3b753fa94b90197f2c6bd68dce7bf070596d83790290006490102e8e4c4b901249ee90191ed03030089100006770102eedec8f6bd03fbc4e2a101c98fbac49304f2fc8db7bf438593c1b103cdacff85950592c0f4e7870735e90fe52d00083501029ffdc392b503f6ee8182f901dffe89c79b5fff96b0e704cddfcbdd891fffdce5cd048de09291ef07349b0fd00302008931000804010303060300280101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block17 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨367,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block16 (.nil))
      22 668 0x3030303060001bda5a6d49502eedb93bfd901cba1c8f9bb01e79a8dc48743e0c2fde901f596afe9ad51dce5a38f0762b613ad33000801de017fbc83d30180f0feaf0181cbbbdd0185eaabf10186c4e99f0187f9e3fb0188d4a1a90707aad53c8028000803db0101ccffb9d9c506c8f2a7b4c90986ebdea28b44aabdf3970382a3f4e0d907fe96e2bbdd0abc9099a99f0733aad8019ee130000f03dc01ebbfb6b2e302c5c0a3afff5cb6adeecd0396cdcce6a101adc3d7a4ef0187c4c4a28b02cacfa6e0d90702e7aaee03a48530000b039d01f9c0af98fd39de9c86e162e5afa9d302d990a2faff038297b69df103d4a5dce3d503fdacf086c7075bb612f02c000801970159abb2c50106fe9f3ba303030089030302b995a1e30130f3d9019ceb0303008920000902c401fcc3808f9701b1f5d9ddc302a7fb9cc4d97eebd5afdd01f4f19896f32aa3f1e59f01a0a9b4ccb50702d6a9ef039efa2f000a0286012bb5a883c503d5bdd9aec90394bdc2a88b0ebcb8819703f9c580b2d902f7c4d2a5dd02b6c4bb9f9f0755b312b62d000834010283cc99c7ed1fab8ccb9101c9f493f0e356c488c2cf02818d8fe8a11cec82ebc501c7b58a91970751bd129b2c00083701049593a0a3c502abc0f7bec903e0fa96a08b02f8c882999704ae81a0fad902c4aef895dd03f9e896f79f074dbc11e52f00062b01060036deaacf2996f3db6bfae8a143a4c3c5018688b88b78c181972895d5dd070699a339f303020089030303030ab09bc3caa903a08392a9fd18eba7d4f9e703badec198e319868383e8cd11f5ead2c8a10eaddeb9f88b072bb0f80199995e000a40010303030302a5adacc89f0182d9d7a5eb02979fd6d4d101fb84aaedb5038fcaaa9c9b01ecf6d4f9e70381bcd4a8cd0702afd6c80395a9030200893a00270101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block18 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨367,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block17 (.nil))
      22 565 0x7aff9ceead12ff96ebd102e0fff182a328ffdefa8f02f780b990e1028f80b38e8501db80b08cd7070194e6168f2d000801f10131cf9fc163a8a4f540f5ffcf5fc3bfeb3d919ac56eea9ff94cb7fad30709d4fe40c422000601c70103030e9bdeb4ccc711aeaaa1f2b308e7a2f6dda9129f86beceed09d7ff93b9e30ceacb80dfcf04a3c3d5cac50743d2f201aae033000e400102bd86aea7f101ae8b9980e5029fddf3ad9f01e58cfdb7fb02d6dfd7e4b501c7e4c2bda902b9b79ce9e30703d9c4a003c3e232000901ad01120601055e0106000193d5d3d5038af6ecad990194d09ff1fb319cc6c701c5a2e7f3a90193ede6e4ed02d8dfb291cf0777af14d22e00080197012bc5ba870108a9b13df8030300890303048cada6b1013aa1d801a3f10303008920000801db0101d4fbf2c6ad11da95d3d178ff8a9aa302d2f0ffc28f28aaae88e101f6f497968502de998bdcd7070397ebee03b1cd2f000a019e01028eb9c8bacd39ade9d4f103a1fdb6ea8301f5efd780ef018ba9e7ce810389b3c5b0a5029eedd5fdb7076fe2148d2e00062a01060038948edd17db9fc148d0a7f369c8da9f189ae2d17a84f3b528d6fbe7070194a517a10302008903032a00063e0103d2a198d1cd0ac3b7c087f102ead2daa383019bb5ddc5ef0fe5b0eae18133e79f97a50efde2acb2b70738e2bd01a2e930000a3c010303030324bfa3bb9b79c78cb79701a48b80f5950c958be98936d980a787018be0e9a38301b6a4dde18107038db1ab03aee4030200893600270101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block19 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩],369,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block14 (.cons rankEightThird11component_77Block11 (.cons rankEightThird11component_77Block8 (.cons rankEightThird11component_77Block10 (.cons rankEightThird11component_77Block15 (.nil))))))
      24 310 0x30302000c0189017ee2e4a9875f88e58bf301fdd592b4e9019ec794ddad02bd93c286a3029db9c2e98f5f9396a3850701aceb17a22d0006360101a5b4aab79302b9faabbaef01d0c2dfba9d02a6dfc9c0b101bda7fdbfdf02d1edfec3bb01e8b6b2c2e90701a0c816f63000065a011401ea01090601053e01050001a98fa08dfb02df90ddcff701e38dcba0b502d78aa1c5a901db878f95e7039188ccd7e3029585baa8a1070185c214fa030200890303063900050e01084301077b01faf58edbb107ccf388dea507f5f285dfdf09ebebf3e8bb0a94eaf0e9f50ae6e8eaece90b8fe7e7eea3073cd9db01a1df30000e3c0117fd818fd702e4c5e5f8836ea8d6cc99029b8081c59d24e2f299b302f1abd781df7b8ec7d5f50703a8f48103abf8030200893200060b0103030303060500260101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block20 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩],741,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 38 0x30303030400162801162401062201000002001a1e0105010103010300810500170101000100
      (by decide) ⟨370, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block21 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨733,1,false⟩],735,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 127 0x30320e798a2ef1bf98b98fb19c284d4810af7ddb6a508c0d6f1ab03d2c9e7b7019bc3a2bd07048fea37ad030200892f000637010dc5d4dee312ecd28bff36b3a882cd04c1f1caa12888c7c0ef2dafc4ee8b0f8feca4d90703fde536f403020089000003030000330007010103000003030303010300810b00270101000100
      (by decide) ⟨367, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block22 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨709,1,false⟩],711,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 212 0x601ca0121efa9c98928add1ffdd0cc4e8b7871fffe1db830496f892ad0ad5a0c9812cfcb2c8ab0704a99238c129000831012aeeb8d1b72993be94e328a680f6b9239591c0bd22a7d4a29320ccd9e5bf1fdf9cc7950704a1d938a429000a64012ab2b5a08b248ec0a9c720fcc5eea50e90e78ad90afeeccfb704daf7d8f301c8fd9dd107048f8637ea29000831011aa1c9d4912780cc92850da68efcff33c396b6db19e8d9a1d526c7dbdfc90ced9ecac30704888f37cd0302008900002f000a0c010901010300000103008107003b0101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block23 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨691,1,false⟩],693,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 261 0x303030335b193daa73693bf9b9336c4d4fbc938ebd7be8d399ced9ec339ff98dfaf3ab0aebfe50704db8a3a9a2d000c01ca0119f082d2df30f9fad2ab3cbef6d29108d080f0f51494fcf0db2b9ef4f0a736e3f0f08d0704b7c6399f29000831012ae4da8ee128fc919d952887ece4af22ce928fcb21d9edd6e51ff1a4e5991efd80acb30704aff4398129000a64011fd7acaead38eddcdbd126b6d9b2a333f5b3ba8f21beb090e13ad4e0be85289ddd94d707049ce338c6290008310121a39efa972eefde84c335d5fdc9d91ff7d6b8dd26ddf5fdf334aab5889f3b90d4cdb5070495d538a90302008900002f000a0c010901010300000303010300810900470101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block24 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨673,1,true⟩],703,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 260 0x3032cfccbd6a523e6d8a922fdacd1ab0efeeec7b731d8b4c0b904ffcfc2bd27d995bbbf0704eb9b3afd2a000c01c90137b9b1bacd35e4d69cf117bbf7c28312bde5e8ef2f91e9a6812dbd8e88a50f94afadb70704c6dd3a8029000830010bc7d889f32d8ab1a9cf02b1a1a9bd2bbef0b8d165e0b8bf22a8b9d89b3389e6a8890704bef139e228000a6401188fcae497078fc2f6c33b85b0bfd9088598f6dd3bfb86bff32afafed29f22bafadbb50704ab9e39a629000931019fc9a3f522ac959ab931f2bb95db15b18789a724f7ad84c90790ad838d16d6d2feaf0704a3f839890302008900002e000a0c01060101060601030303030000010300810a00450101000100
      (by decide) ⟨351, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block25 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩],673,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block23 (.cons rankEightThird11component_77Block22 (.cons rankEightThird11component_77Block21 (.cons rankEightThird11component_77Block20 (.cons rankEightThird11component_77Block24 (.nil))))))
      38 133 0x6470135a78c92a32bacd785bf0ac987f78d24a6d1e0e103c382d2af3195b6d5cb10b1e7c79907058bd43bde2900084f010e0101084101083b0116c6c2acdd188feed5c118f4c4e9f31dd0c9e49f1eb59ff8d11ffecca1b520e3a2b5e70703f9d336d703020089000003030000330007010103000003030303010300810b00490101000100
      (by decide) ⟨336, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block26 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨661,1,true⟩],711,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 218 0x601ca0108e9a5bef930a3c1878d2785b7a79729c7abefd320a9a28fdd0ded8ecff104cf84effb0704d1a73ac329000831011df4e7bbc710ea969db30aa4edcea91db7f6e3ed16f2ce94e309e7fcf6cf03a2d4a7c50704c9a93aa529000a640122a3afebdb16cdafc1d72eb8bbccd50bb6bacec923a1c6d9c717cbc6afc32fb6d2bac10704b5a939e929000831011ac5deb98128ab86bcb52f9ddabe8f1ce4eca0ab23d7c0a28531bce8a5b938afbca7930704adf239cb0302008900002f000a0c01060101080601030300000303010300810a00450101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block27 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨631,1,true⟩],733,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 233 0x3032289dafcbb12e4dcb9b726e5b4e7f5309ce8bee90cf791cda734f8c2aaa311d2ebb8e10704edc23bf32b000846010ff887d5df0104e5933bd403030d000864010da0caa88128d5c0f7b536affc9f8f17a6ec8dab2581a7b58507e2a484b915bcdfac930704d0993b9729000831011be9f0e7d33399de92af22aae0d7dd2facc0b7f11ebdc2fd9f35edb0a7fb24feb2eda90704c8b53af829000e370127a2eb88b539d287b8f925928df19b20f0d3c2e70cb0d9fb891edff6abcd0a9ffce3ef070498df39e7030200890000030331000a1001060a01070101030000010300810700450101000100
      (by decide) ⟨366, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block28 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨631,1,false⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block27 (.nil))
      28 234 0x30303030400067d0109d2f1ef016c8e17eb0303008914fd9e9cf311efb698cf10a8c296bd06ff8a89d105b89687bf02aaae839b63ba81890705f4e73f8a3500063c01058accbb0169c717d0030300892ba6fcef8f08d6e8e29b10e0cf8be10eb7d4a58516c1bacecb26d587a1d72edeedcb9d0705e2f63ec2360007350105340120c284a1d525ad9ed3990dda968bfb1c9be5a0c704c8dcd9a909b3f78aed25f29a83cf0705b7843dd929000a3301038dc3eca310c1e1f7bf31fbac8d8d24d9908ee110d3e484af1e88828fcb0a82d68599070594b73cf4030200890000030303033300350101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block29 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨619,1,true⟩],735,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 217 0x3030bc89f86b92ea88d8ccd08ffa6afd703edb58293159dac859d01a4bcabb112d4b3aebb0704f1853c9d2b000a64012ef096bea527f7a1b0a924bae6e9ab0fd087bfb70c93ccf8b9059ad7eabd01de9da3bf0704dbd63be0290008310108c7998cff09aec4f1cb25e3dc8bf12899dfb9d50ccbf483fb0db39fe8c729e8b782ed0704d3df3bc129000e37010db5d3a5a92df8eec0fd03fbd1aee72ba6b8a1e301a99b8fcd21ecb6aba1328e83f98b0704a3933aaf030200890000030331000a1001060a010701010300000303010300810900470101000100
      (by decide) ⟨367, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block30 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨619,1,false⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block29 (.nil))
      32 324 0x99cac9101799b18d10900057f018eb6dd8d03b6a9e9b117b7e3cfc303afbcf4af17b0f6dac110d8e9e6e524daa3ccf70706d0c0419728000c7f0106790105e605c100820303000002a9c0df9f12a584d8eb01e7b2add16395cab5219cabef9b218798e720da9dbdcd070683bd3fd83100063c010799ca87016bcd17ed030300890a818899ab0ff3f5e3e712edacc98524c5f5a8b927bfac8dd72db299d89330abd0bdb10705f19f3f8f36000c680129feaeebc93183b88c9d1afcd4acc7308bf08ec31a858caeed218a95cfc10b83b1efeb0705c4c13ea529000a33011297eef88f26e8a5df9b3190c192e10687faa88510b095dbcb2580ccc2d72fa8e7f69d0705a19e3dbf29000635010501010306f399bf87348bcba6f32fc7e692e914b1879aad0feda286a306e5d7de8f02a1f2ca850704f9c83cbd030200892e003d0101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block31 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨613,1,true⟩],741,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 173 0x30303030ef3dbe3ab06caa2b5e71df89fff8504fbf3f6b91ca9f1bfd71480b892932baeb5dbb10704e1cb3c852d0008300119a38df1f115c3ead2e513d499839f08b6afa5fb06c6ddd6b502e7bab7a977e8e7e30704d9c93be628000e370113acfbc0e732d4f7d3d308d29dad892cf3b9b5cd02f0df8f832298dba1ef31ecd9aba50704a8c13ad3030200890000030331000a10010a0a01060601030303030000010300810a00470101000100
      (by decide) ⟨370, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block32 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨613,1,true⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block31 (.nil))
      35 429 0x8e093db017ee018ff030300892a8a89f2af2c9fe9febb16d2ac9cc11d93ccc0e507c68edeeb09dbeeeaf721bf8cd8fd0706f7a142913600063b010db0b6ff017ab318e10303008913e0c199c310e9f595df0faecf93ed06caeb88c1058fc586cf0298f982eb5dd380f90706d8e741c035000c018001067a0105ed05c50400063b0118be8bf3d121b5e1d7c50dd4bf95bf28bbc0c19b14da9dff951dd1f3e38909f0d1a18307068b8440802900083b0105dc05be008203030000318aefef8515dbb9b08920d986eccb31a0869fd70af382a49920ee9d9d9d2bebead9df0705f8cf3fb633000c680101869dfec72a95829cb30c8990fba9228ef6f4ed048385d3e32d91e9f1cf0f85f8d0c50705cbb83ecc29000a3301339598f0e12084ded79516bcc1caaf118788a5cb07beeb98e528aaa6a7991ee2899ab30705a7e93de52900063501050101030dc8e5a8e925b6c3b2bd16bf8193a728abb8e8a319b3f6c98d31a1d4d2e122aa92b3cb0704ffe23ce32a00063101030325c48ab1d715f8bdb283299d95ea9930cfacdb9d0ddf87a3b334a8b893df11b892dbf50704f7943cc3030200892f00430101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block33 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨577,1,true⟩],757,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 214 0x30321dbfdc3d52c99b1dd9931b88be9fb1cd389bec721f1e3cba92caf97e4ed31cdf1f1cf0704ff8e3dd22b000e370105cdc1efe306e4cf80ff22c38ad1cd2688b285a10bc183c5ef0cd890d78b28b6cca7d90704cafd3cba2900083901086a0101c0a39cef05be8e9afb07bd83da8113b6c4d4a515b5ba93ab19b3a591b71bb29ad0bd07049cf83b8f29000a33012cc3fb87cd01f6bcedf1099beded8334fc93e7ef0389a4cf8111d486cda518f9b7ccb7070491ac3af3030200892d00060a010e0601030300000303010300810a00470101000100
      (by decide) ⟨378, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block34 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨577,1,true⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block33 (.nil))
      36 375 0x30303030400060195010ae5d9a305b4ceff0a829fcd08bbaca10d88fcef07d7f2cb0ca5c39907769d18f7030200890880a9fcb508c0e8e4f91fc8ac959b2189e8cee70ac2e487890b83a2efcd228ae69fef0706bbd141fb4e00083b01068905d40400063f012ccdeccab929b8a2d0cd27edbdd3d71eacdfe6931ce1fae99d19ccb0efb11881cbf2bb0706a88941b029000c720105db05cb00820303000009d1c5ccc327ffc884df07bfb690ed039b9799c112b298b5cf018987ddeb10a088f9f90705f88a40c233000a330101dd96c28525daedb78906e3e5b9cb10f183a8d722efeee39915f7d2a09d27f6bddadf0705d29e3fd829000648010501010302b4b7ced70105a7d73ed203030e000631010e9e8580932aabd484ef05b3fcf79d26deabb5b101e6d4a7df1df4a3acbb2bfb8aeee907059ec43eb129000633010303030315e1d9a5b70aeeb7d8e305b4e6f2b918c3abccbd1389dae6930896b999bf02dce8b395070587cf3df1030200893100470101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block35 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩],579,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block30 (.cons rankEightThird11component_77Block28 (.cons rankEightThird11component_77Block25 (.cons rankEightThird11component_77Block26 (.cons rankEightThird11component_77Block32 (.nil))))))
      40 168 0xc100100000000040008010106350114f7fffcd51bd7e0f29904bbbef0fb18dae1d1c701bebfd0a9089ea0c5ed269aa3bccf0705c1b13d8a29000635010501010328a68f86b722a9f9ede31fabefa1b90db7afd7bd0ab9a58b9304bd8ff2bf01bf85a695070597be3ca32a000633010303030322f2d6c5f119c9d8c6e514f599c79f30fe97b1fb2ca9d8b2b52380dab3a91eac9bb3e30704f6ba3bc10302008931004f0101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block36 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨547,1,true⟩],789,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 96 0x3030200084c0123f2dcafdf0104bace3cdb03030d000833011bbefce68f01aa8eb59b0fadeaf4e12da7eec285058fa3d1cb2196dcd0d72f9ab9909d0704aeb03cbf030200892d00060a011a0601030300000303010300810a00450101000100
      (by decide) ⟨394, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block37 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨547,1,true⟩],661,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block36 (.nil))
      37 549 0x7a4c08108a0e3b508def58f0bd3dfab0c91f1850d8e94b90dcca693077cdb19cd0302008940eaef872a89dde6f313ced4b2e90ecae4caad23af9e86a321d8ce8e8f0b9dc4da850706e98343e04d0006540105cbdaf508f885b90ace9adb06c7dda7089df2c90bca9d8d0da0b2af0779e219b00302008915e2cff3b324bdf1918f15e9cab7fd15f7bfc19107a398e7ff15feba85db07aa93acc90706d4b243924e000a0195010bb7dbb50172c41985030300895cd1afa102a59cb7d519d6da8bef1eb0bba58b08c7c8d9a50a9093e1d921c1d1b5f30706a1e242a135000856010a8eeb910d81f5850ebbb9ff08a8f0db09e2b5d50cd5bfc90e8f84c3076cea18dc0302008910b8998cf70ac8d8e6a307d0f8d2f924b3a9cefd21bbc9bbd31bcc8994ff18d4a981d50705f9ec41b54e000c01ca012ae8e9caaf02dde8d6bb06d58cf4c11ea0e6a8e522988ac6eb2a86d382f72dfdf7a0fd0705ccfb40ab29000831011789ecef9127ad96c18517a8fbd9ff17e799afdb07e2fec8d51886a89ac908828db3c30705c3a8408929000a640128a4dfeb9d1cee8e86812fdaead3b30db6f5a3df20a3d1f19114ed808bf527d9dcd9a70705ab913fc729000831010184e7b6e71e9d91c1d32ce9a6c78921ade387cd2ff9f88d831bd081a7ef2a9c96ada50705a2943fa729000637010701010326e7c3b3812cbfebfeb52fac80a48f0cf7ebe6ab0fe4808c8515bca8d7b918a8bcfd930704eb963e8b030200892e00470101000100
      (by decide) ⟨330, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block38 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨547,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block37 (.nil))
      35 273 0xa450106fb06a3008206000602930106c6bae9d32093aaecaf1a899ac5dd1badc9adf115a3b9879f098f98b9fb03858893a90708fad348c129000c01d601055901e3a6f108c39fe508f39c9f0b9386fb0bc383b50ca2fca90cd2f8e3070192d81acb0302008909c6b9dd971482ca83c319a0d296d910c6ef99dd15e4f7acf320a187d39f25bf8fe6b5070882ea46ad4e000a7701078106880400063a0107e0c5f2f91ecdd9838d01c3f8eb971dcb88bbd341a8a3dd17aebbb3f122e584fbfb0707e2a846812800083b01078b0680008203030000288f899dc51f8eeec8c91acee19e8b28f2e6df9724b2d9b4d91bb2bedfdd16f2b1b59f0707c09845ab0302008900003900090101030100430101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block39 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨541,1,true⟩],797,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 170 0x30302000869010ccf8583bb0adfe38cb709e89290f5049aacabe903a2dbb0a701b3b9b9a33be8bde10704c0f83d8628000a33010fa2afd7b120ef96c6a529d5c9fddf28ebd5e2bb31d28999f50dcec7a0e916b4fad8a30704b4c93cea29000637010701010313f7bf92970ef6898cc32899c9b1d91995a7a0dd32b8e7c5f32db7b1c09f0f92bb95b5070491d93be1030200892e00180601000003030303010300810a00470101000100
      (by decide) ⟨398, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block40 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨541,1,true⟩],675,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block39 (.nil))
      34 334 0x67c01068c05e20400073d01b1be939f14b8a2dceb038e93c9d121a2c1a6b50ff8b2939b19ff96dce708d587c9cd0706aad442d028000a3d0105e505d90082030300000aa182c4c90ab7fcf19d21bbb2ebc72280a1f1c30b93e6a3ed0baae0d0c122ae96caeb070682a641e3030235000a01ac012f8d9de39129f0ebdd850fc7bae5ff2fa8d4bbdb14ffa3c4d50fe2f1bec924eff0afc30705d4f540d829000831012bfbdeabaf2091ffebbb02a990f3c10ed3f4e3e520d3859beb14e9a6dbf726e8b793fd0705cb9440b703022b000846012cbf839da327d9d4bcbf0d81adec8d2f9cc089e114c499b9af0fdeead8cb25d1e2c8990705b2db3ff403022b000613011580c9af9b0105a9d13fd40303008900001100070101032dc89fafbf128992f68b1de48ad1b13190dd859509f6d8f0bb21acc8a7872d87c082ad0704f2853eb7030200892e00430101000100
      (by decide) ⟨337, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block41 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨541,1,true⟩],559,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block40 (.nil))
      38 342 0x63d01099a98eb08dcfaa708beab850786cfb906e8809706aae1d3068c92b10701a5cf1bc7030200890ad9969397010987af48f531000801a5010a01a3010786069004000601e101000005a9a4dca91ac9b7cbfd11aec4dfe701e38c9ee3209e91facd0de8aca2a104cdb9b68b07088e9c46df2b000801a4010acadfd301018fcf1acd030300891fb9e0ebc707c0c2ddb30fc7d7dea917eb8dd3ed1ff2a2d4e307f984c6cf108099c7c50707edac46b337000665010baa9f9701018ad81aad03030089098befd8a10107caeb45dc0303008900001f0009010103089dcbed017e8c19df030300890a8fd1c2b90784f5a0cd1af181d3d711d0ecee9325bcf9a19d22b29cffb10bbbb4aabb0706f2da44903700063b01030306bd05ec00820303000007e1d0ec8d19fbeaa4b12388f780c302cb9af9af0bd8a7d5c11df2c18de526ffcde9f70706ddec43c2030200893900470101000100
      (by decide) ⟨279, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block42 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨523,1,true⟩],813,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 215 0x30303030fab9399ed1e9cb89d910bf6f2bee3058eb188cf26a59beaa101da90adc522f0fb8f970704d4e53e8c2d000a33012bcaefa0c715e285c6b30aedd0d9a9318bedeaed2697b8fde310aecfa3cf05ba9ab6c50704c8803def030200892d000b7c01b7f4a9b1059a81d0a5078b88a3df12b1b098bb14a2b6ebf51884c492e919f5cae6a30704a3f73ce328000a330113d58bffb706cc958ae31bbde2d8b92b8f908abd0994cbc89332f7e6e3bf10fda2a19507048ddc3c93030200892d001206010000020007010103010300810500470101000100
      (by decide) ⟨406, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block43 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨523,1,true⟩],675,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block42 (.nil))
      38 370 0x303030305a9979d0177e519ce030300890985fba7e90af4a1c5bd0bebb4d4a711b6a7ada312adbabc8d149be0d9e11592f3e8cb0706c6c743e23a00083e010886c89b0171ea19a40303008919b59281ef1deebbf3fb09f4d8c58117a0d69ba503a6f2ecab07e09cdeb72093a9ffbd07069ce742f336000c01ca0114cef5f6e718adb5c1d31a9cd5a78925b89487cd27a7b3ed832b85f3b7ef2cf5939da50705edee41e6290008310107a2d5fed90187b0b1ed15888dbbb702b69cd4f316b6f9debd109bd491d1249cb19b9b0705e3e241c329000a640129cbf0e9c52defa884c90184aad28b0deed0a3971080abf0d914a3e38bdd16b5bed99f0705cabe418029000831012b9ad1b2df2be994b2ab2c90b5f2912dfbfef0f52ea3a0b0db2ef1e3b0a72f9984f08d0705c18c40df290008360106340107cbf1d9c902e999b29d37ed9ec723aca988c320fafcf4ed1c98a4cdc119e6f8b9eb070587cb3fbf0302008900002e00050101030100490101000100
      (by decide) ⟨337, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block44 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨523,1,true⟩],565,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block43 (.nil))
      36 341 0x501ea01baba870101aba91c830303008919d9a4baab1b9ed2b8e71c81a9b88520d1b3b3b921b48ab2d722f9b8b19323dc8fb0b10709afa24a9436000847010a01a10106f6069d0400065e01000015a5c6b48f06e3948b9b25efa1c6e120d5b19c8519b49887cb0af1e5ded703d0ccca9d0708b1f947f92b00085c0108f6b095010194c81b8703030089119ebfb39301088ff947cc03031b00063b01078006920400060182010fe5f4f2ad0988f3afd119b980eea305a1fca68f15d289e4e10ef588a2851fa595e0d70707eca046f529000647010901010309d4a5eb010182b81a980303008909f5d8dcff1aea89d1cb23a4a28bf103a79dc9d50be1b683fb1cd5e6f8c7258fffb2ed0707918b45a43800063b01030306d905f900820303000001eae7b28b09adfef3c722968d8ca50ed2cee0d927badcf9b704f0efcaf31dd8fde3d10706fbc144d5030200893900430101000100
      (by decide) ⟨282, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block45 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩],525,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block38 (.cons rankEightThird11component_77Block35 (.cons rankEightThird11component_77Block34 (.cons rankEightThird11component_77Block41 (.nil)))))
      31 309 0x6dca59b0101b49d1ca70303008920b494b2ef1e9daa88fb1d91f4f48116cdb5f6a515c280e1ab13ab96b7b7129fe1a2bd0709edd14af1030200893b00060a01080281011101010308d1cf8901018b8819f2030300890c9ce9b2e510d7a0aee912f4bbeceb20a3e0e0f722c0fc9ef926fbb39afd2998ced8ff0707cdb844c0380006570103030cf4a79d07b9ef810bc7c6b308ee84df0cfbdc9107c1a3f50bcefba7070186d419e10302008929e9b8f9cb10d287b1870486aecce50df8bdd39901ace4eef712f1c596b306a5ecb2910707aecf44955100065501098bd3990befe0ad0da1e6f707d6b8b30988befd0beccc910d9ed2db07018284192100052d0104d1958aaf0f9eb2a6bb2aa7ffa4c11ec9da98e50e8daab6eb18dac7d2f7089e97f0fd07078ea243c2030200892d003b0101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block46 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨499,1,true⟩],831,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 165 0x901a901cd99dfb90ebaf7f9cd13f1e786d70199ddf59306d0cd829d11beab9cb116f59aa9bb0704bea43e9c28000a330124d2fbb7ef17bbcfb1fb10eff9af811dd4c38da51788ed8aab09f1c184b703a5eb81bd0704a7803dca29000a33010ecdf2a8f127e1faf5e534abff9c9f16b7b6c2fb2381bae9b507bd9296a9148796bce307049fc73daf030200892d000c060100000200110101030103008105004f0101000100
      (by decide) ⟨415, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block47 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨499,1,true⟩],703,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block46 (.nil))
      37 405 0x30306a305f70082030300000f988f95e722f0ecccd302b4abf8891395d4eccd1d8283c88306b1f1ceef109ea0aaa50706c39144be35000a700108beae8b0170a319ba0303008918ac899a9f14deb79feb12f7cea2d1088ed8b3b506a7efb69b02da9dbbe773b4becd070691f643ae350008310118c89097a10ce0e8ffd51cf485c3ef25cbf09d8b09d1acc1a529f7e5c9d90dfda1edf3070687ac438b29000a630128d6cbbced0eddaa9c9101e0d9cbe30dc7c3e9cf4af399a113baf8f8c506bea8a8970705eced42c6280008310119a9929dd724d0d5ae8313d8f1de9908b8b0df9d24d7d7bfb302e8909fdf1f87b6fff50705e38142a429000e37012686b7b9910887c9b38528848dcfff2bffb9fddb1d8082fad52dfd9094c91efdd991c30705a6dd418129000b39010534010cd6efe7d52f979a91990fa8dfe5fb14ccbfe2c725ecd4f7a9179eafe0ed28bec4f5cf0704f1bf3fc929000633010303030303a3b9e1ff2cf7c9cacb2983b886f111cacef0d50dd6bdacfb05ee9aa5c701fa88e1ed0704e48b3fab030200893100470101000100
      (by decide) ⟨351, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block48 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨499,1,true⟩],579,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block47 (.nil))
      37 378 0xa01c30109ed99930101a0e61beb0303008908fbedda8716c6a49df30b85a2e7e90f988d83ad03d78bcda311a1c2918f05e0c0db850708e5cd49d43700083f010a82b6bd01019bda1bda0303008919f0d3888901c1fdf2dd07e7e1d88708d09bd8830ef5ffbdad1bc1c7888121e7aaedab0708c1fb4936000901c10106ee06a4008206000601f901179dcbc4951ae1fdb7d909d9a4d1bb14a6baac87039de1c5e906e293b9ad1baf9e938f07089cc648cd2900064701090101030881a2c3010188db1ae7030300891fbac9f9f70f8dc797a306f785e5f924e5a69dfd1ccee4ecd30ca1e289ff048ba0d8d50707bd8046f73800063d0109bbe59f010185bd1ac90303008905d2a3abe30f9cb88cff288cd085cd1cd4f399a10daef081ef16f984e38b07d381cbd90707a6b146a6370008400103030c94d085017dc71a9c0303008910e9a299b10ba39880a508c092f3df218db9c8bb1eaab4bbf518e4aaa2e91681a596a30706eef245b003020089000003034000470101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block49 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨499,1,false⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block48 (.nil))
      23 236 0x601bd010c7b011cf8eef4a907a6ffbbfd0c8cfb8fe709d2faa6e30eb8f5facd1884eda2a11ceae8f68b0709d39c4fdf2900083e0108df9acb0101b2941dd1030300891fbea3fadf3feafaab11a7dfaa9115a1e6f8f505e2cab8db078ba2a8a717f396d88d0709df8e4eb436000d018301820303000000001798f9d7e133c3fa9515d5ddabaf12cfa4d2cb079cc9e3e5118c88a69905d9adb7b30709d1b74dfd2f000847010701010307b4e3bf0101b3c81cd90303008906fde6e68304d687fc9f14df8b8fad0de7eed2811df0f1e58f1bc992fbab0998b0feb90709e8f94bf6030200893c002b0101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block50 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨487,1,true⟩],861,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 170 0x303030315c5d0e99b2af8f8dd971c8dd6e795299de2e3891ab2c0ed872fe5e8e18320fac6eb810704b4ca3eab2d000a330107c395c6c508a8a385c922b68b858b24e5b3c2970bbcd981d90ca1e6c0dd26afcec09f0704acfa3e8f29000a330106b0f391dd1390e4fec133f5acd4f325abe4db9f11a78ef1d11e8780deb50a82aaf4e707048ff73da60302008900002f0006160113010103000003030000010300810b00490101000100
      (by decide) ⟨430, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block51 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨487,1,true⟩],735,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block50 (.nil))
      36 322 0x30305fc05f0008203030000238bf3f4b50995ad94f911dd9a859b1a8686e6e722cdf3d78908d7acf7cd119f99e7ef07069aba43f435000a64011cdd95b9f118bcb3bae516ac82bb9f09c9dcbdfb07b9abbeb50398c9bfa9018898bfe30705ffa643ae29000831011b8bf083a32985d1fabf19fcb0c68d17ddb1cbe108d49097af16cdf28ecb07c4d0da990705f59c438c29000e36011de2afbbe52aab8aebe902e3e283eb28bdf493f776cbabf90dbfa6dbfd13e3d4b3ff0705b7ba41e72800083901084c012ac8bbdcf917eac4f58d26b7b981971e95b3c9d32ce2a7d5dd1a84b0edf128d1a4f9fb070580f440ac03022b0008150114dca5e2f10104f396408e0303008900001100070101030ed082a0ad1d91a4b5d10bb081e0a304f080e08f2592c5cae101d080a08521f2c58ad70704ccb73efe030200892e00450101000100
      (by decide) ⟨367, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block52 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨487,1,true⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block51 (.nil))
      33 418 0xaacbc8101019fc51c850303008911fdf4f5bd13a9edc5a101fbbd8d9305ffa6fcbf18d9d084b11a85c8d49508d7989c870708dce84a99370009018401e106ae03000601840100001abdeab3b90fe0929dcd1ce2a9d2d721aba8919309cbb8c69d23cfe7b0b10beff7e5bb0708b6be49be2b000a018101067d01088e97ff01018c8a1b91030300891beeac84c31c81db9cdf08ead6b8ed09a4e481c11ccf97fdcf1ce2c795eb09cbc2b1f90707d4cb47e63700083a0106e306940400063e0116c1c1eb9f1396cfe4eb11c196e1d107c0c0ceb505eb87cb9b02c095c4e76adcc1cd0707bdb447942800083f01053d01e2068a0300063d0127afdbc18503dc96e2891a939ef2cb27fb9095d71691ade6991aded3c79d08f4f197df070784c6469d29000b3d01b706800082030300001394ccfdf308d69a8dcf188ab885bd21f68e94d10883bdacbf26ebf99c9b0cf9a8b4890706d7db45aa3200064001030303030697dde701738519e2030300892389b0db8b1df0a4e0c71ba3dee3a50bd8baf3d9098bf4f6b703f2e8fbf301a6a2fed10706a5a54497030200893e003f0101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block53 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨487,1,true⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block52 (.nil))
      34 266 0x8019601000009d1e8f6dd03d8fda7c15cc7bff30daff2929f0ab3bcaad104bad0dbb501be9af3e70709d08050dc2a00143d0119f4bec5cb1bf4c5cd870d92d0a0e51392e5b79904b0f08af706b0f792b31792f3c6910709d2e54faf030200892d000901b3018201000601a7010adcba8faf0109dc8d4ef703030d000e47010a9899ab0101b1f61d86030300890af6bfb2bf04a9d8858b0183a4aeb10eece8c6950bc6b4efbb04f9cdc28701d399ebad0709ddbe4ced370006490100000200090101030999b38f0101a4e11c97030300890ef5fa979320c781a7ef17c1c3c09d04fcd3b2b11fd398aadf0dc89cdbbb04c2def3e9070981ab4ac703020089000003034000410101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block54 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨463,1,true⟩],885,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 125 0x30303031c8db8dda528d7b29ba915ee81baab09af92f4b728e2bd93b9038fdbd1bd22c385f0bf0704aba63eee2d000a33011db487b28117959689b52dbec8b58f1ae1f4bbab318ba6e7852aecb5beb90ea491ea93070499b63eba0302008900002f001201010a040100000200090101030103008105004f0101000100
      (by decide) ⟨442, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block55 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨463,1,true⟩],753,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block54 (.nil))
      37 342 0x30308ad80dfdb1cedaf85d7278dc698d510e19e8ac91b81b59dc705cb8a83c30feba196c107069cbc44e82b000e370114b9c9dded14d386f19114dfe5bae315ac9cf4cf15b8fbbea115d2b8d1c515df979b970705dbc043be2900083901086a012681e7d7a112f0ae9fd509a7d1c3ef2b87a19d8b21bec4c1a50ead8b89d904e4aeadf30705a29141ff29000a330119958494e310aaf3b9ff22f088eccd08b1d6dca11af6ec8eef128cdbb48b24d1f0e6d9070593d741e02900063701070101031afaac9cf51abe9af7b91aa092a4db18ebdeb4a718cdd5e1c91891c4bc8d17f3bbe9af0704eaf840cc2a000a330109a4deef9304a894ffef01e9f0889d23bcb9fab120fe9582df1c81cb93bb19c3a69be90704d1ec3ff72900063301030303030bfed9c6cd06cbdcc0f103f29dfe8324cc8becef21f2cdaa811cbfd0a4a519e691e1b70704c9e93fdb030200893100470101000100
      (by decide) ⟨376, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block56 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨463,1,true⟩],641,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block55 (.nil))
      36 373 0x303030304000662010aeac197010193ac1bea0a000501dc01ff8694a1010887b549d203030c00063d0106d506a9040006410100000f99d4e4b701f3bfe3e320c4b1e3b91df5efa1bd17a2e4e19309fccfe0bf03a9c5a0950707ef8548fd2b00083e010501d901d2069e03000601d90121b59fc58d24fcabb1b13cbca7c30b91dfecaf0cf5a5e2c110bcb1cee5129ff7c4f70707b39d48832800083f0108a1e587010180ca1af003030089159e88ebab14ffe09de714f0cbf7851495d28eb91486bde7d713e8959a9313d980f3b107078488478d37000a5e01099bdfbf0179801ab70303008912888fe8b90106cf8445f70303008900000984d6810177b01aa90303008927eca8d7bd1ef4cfcfa11ab8e38b9328c8f8f2bf248d8caeb11b95b3a69516d9c6e2870706c3d145d25400063d0103030303068805fd00820303000024d5f9b5d903c188f4ed1cc2ecd4b70c9cd391f3259eb6f1bd0489c6b0d11d8baa909b0706a789458b030200893b00430101000100
      (by decide) ⟨320, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block57 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨463,1,true⟩],523,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block56 (.nil))
      32 397 0x303000002e7ca8aa512bfb2eca90beca9ddab77ee83b717a2dff4b909fccdd6bd03a9c4c7bf0709acee52e42c000c35010be2fbf2c31cf3edc2df16bdcccaed0df5babbc107bf99c3cf18d08b93eb1299ea9bf90709b9ee51b329000635010601c3011c87d0c5fd09a7b8efe10f8ba5c4d313bac0c1ff199ead96f106be95c0d50ca28295c70709bdf450f9290010470109ffb2a30101afca1de5030300890980befdd712a9ecbe830780b0fe99038094ff9d17d2fdffb3018086ffdf15d2effff50709cd864ee837000801c3010901010306cde9a70101ada61cf30303008915919b86cb05b6b0a2871fc490afe512aee5c2990ac1b08ff71ce1daebb314f4a5b9910709bd904cbc3800063d0103030200057601820303000000001cff908785169495e08912ded8cccb20c3bcd7d71d8dffc49916a3859d9d12edc889df070996db4c8c3000063d0109e3b9f50101a2871cbe030300890ca097d1e101afe3bc950db4f0b1af0fdea1f0cb1be3aee5e510f2fad0991cf887c5b30708eeb24baf030200893b003f0101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block58 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩],465,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block49 (.cons rankEightThird11component_77Block45 (.cons rankEightThird11component_77Block44 (.cons rankEightThird11component_77Block53 (.nil)))))
      26 209 0x3030303050500054b0107e6e7a90101abe31f9e03030089088daabbc51891fafec9038990e08b168befe997018385cad91187d68ddd1989feaf9f0709b2ba52d2030200893b0008010108018401090180018201000678011f84f593a708f1a388931fd58992c920f5b1918d15ebc88bc321c5c590af16bbdc8ae50709e5b94ccb2900083f0109b98e8d0101b2f21ce4030300891cf6a2fb9912a6b0f8ad1e8d9de6f720bb93beb30a84b4ccfd21d28eaa910b9bafb8db0709e49f4c950302008900000000030303034300310101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block59 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨457,1,true⟩],909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 81 0x53301b2c0e3d71b89e5bc830de6dbb89922cf90e19d15ac86ddb32d83abb5df1fe0a1b1f50704a0bd3eee0302008900002e001201010a0401000002000b010103000003030103008109004f0101000100
      (by decide) ⟨454, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block60 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨457,1,true⟩],759,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block59 (.nil))
      39 343 0x8370113dabfa68b1dc4bde7c722b9bd88a514f4bdfcd919e9bd9db723d3bbdef328c8baffd10705e58e43f729000c6c0105019d019ea28cb72ad2baabe32aecc6bbb92c898f99bd2ca39ba9932cd7b3c8bf2cf1bfd8950705aafd42b628000a3301219edcc6a513f69dd0a923f69cd1ab29a59ce7b70bfcdef0b92bfcdcf2bd0ed49efbbf07059cab429729000637010701010301adccdcc32eafb594df15f698c0ed108d9f99c126ce93b5cf24d5eafdeb0c9ccea9f90704f38841822a000a33012adb9f8cf514b3fcbfb9219ca6b4db0e9eb584a71b86def9c904dfbcac8d11c7e6a1af0704d9d240ac29000a3301168fdabfab04c5dc81e72c82cab38527c6bccab91ee1bdabd70d97beee9304b2bfcfb10704d1c1409029000633010303030331c2e4cd9322ebcfb5ef1bc084ea9d21848fd4b119d8c588df0b81aff1bb03d5e5a5e90704b2cb3fa30302008931004b0101000100
      (by decide) ⟨379, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block61 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨457,1,true⟩],643,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block60 (.nil))
      36 505 0x70101030aa986d1010195a31c820303008923d4c4a8cd13d5c2caf10bd681dc8323fde3f2ef1bfea384810bffa1a6a503ffe0b7b7070894fa4a8f3800063d0108b1c485010191e01be10303008912baaaa4b12089e7a7a5028ba3e0df0693b8e1bb0cfb97a2f51acad4a5e921b2b2e7a30707fca149ba37000a41010bac92c70101898c1bb3030300890df5bd9ceb07d49bcda717b5cecdc504d1e9def914b39cdf970e91fb8fd31df3ae8ff10707bfd548bf37000a3d0106d106990400067b011ae1c5a99d1186fbbc810c99d6c5b315ebe695df10fec19f9107a3f7b1f502b6d2bba707078ff147c8290008400103030cb6fda9017acc1acd0303008913a0cc9d851de1aa96890efcf496cb06b5c489d71fdad882990291ec839d1bb6fffbdf0706da9446b13800083b0106ae068900820303000003eb958bbb0f9ed9b4b714f8bbc8f50edfc7b3e914b9a9c8a71fecedf1a325c6d085e10706cecd468d330006550103030ae5b889089c9add06f7cc870cadd0830b8981ad08bfe481079b95ab0774e71aa40302008972fb9cbf229c8af78b09e9a3a4b11bd5f3b49503a38be1bb24cc9bbc870c99b3e9ad0706b1d645c54f00063b010a91f10173a31a960303008910a0f5dded04d3bac191289e83cae305b5d1f4cf29809afea11db2dfe1c517cc8293970706a6f645a1030200893900450101000100
      (by decide) ⟨321, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block62 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨457,1,true⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block61 (.nil))
      32 358 0x8d78ba90101aadc1efb0a000501c501d9c9d2c51c9db2a1c903f3c2d18b05f398c6970b958cedd915d8f5bcdd1afae9e49f0709ab8751f728000c01c5011cbfacb8fb13ebd19ff70fc1e3d3b513bcad98a90f92bfcbe706bee4b2e30294f6e6a10709aecf51bd290010470108c1d9e50101aed21dfe0303008908d08bd99116c5b3cb850ddcafffff17f4f8cddb0f8bf582d51d819cf4c9149899a9c30709c6c24faa37000849010901010309bef6810101afca1d8b0303008911cf97e3fd0cc39e95e109fda1aed31c9caedbff19d6b1f4f114cab8a6d51284bbbfc70709cd864cfc3800063f01097a0182010006720109cdf4fdb319deb1b38f21e6cfcdfd0ebea28f9116c6c0a9ff04ea8bafdb0cf2a9cac90709a6914ccc2900063d010a92b5c30101a4971cd60303008906faa6cdf7198c93dba310f4dab1f902a8e299fd1cd288d0d30ca395fdff048bdcd4d50708fda44bee03020089000003033f003d0101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block63 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨457,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block62 (.nil))
      24 183 0xa410104e792a2df08e4c0e2ab17b8c3a2910a85f8a0f518d9fae0db03acd2e0a71280d5a08d0708c4bf58c82900074001060601053a010600030300000ce4b48d870af1fcfcf309f8e1b4e904a1bc84ad03a8a0bca301b5e9ac8f3ccde4850708f1d856ad2e00085101061a01030336870e86008203030a00063d0107010103000011b2d0b89317a5e59cef1a9fafcf9d0faaefcdb112a4b9ffdf1897cee4bb1b919996e907099fc253aa0302008930002b0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block64 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨421,1,true⟩],973,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 175 0x6019701138accdebb0781e9e3b719f7a4e5f527d0d4f4e908d2b6f7a72ebdacfca30fbf8efee10703fedb3f8929000831011ba5c597810a9df2aab51ae79e888f19eacfeaab2ab3fbc88519aca8dbb929f5d4b9930703f5cd3ef0290008310124f4c791b508ee90f5f92dd2c2e09b0ca6ed85e7318b9ef0891584e8d4cd0781cdc6ef0703edd73ec00302008900002f000a01010c1201060a01060601030300000303010300810a00450101000100
      (by decide) ⟨486, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block65 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨421,1,true⟩],825,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block64 (.nil))
      40 296 0x30303030eb9dee2c90dedd3a79d22b7f0adc720d3cdfbc30bbda5b9ed0af199fec11fbbb784eb0705d5bf44fa2d000e0283011ebf848cbf0592bfb78b0e8d8b94b118caf5b49521c5c191bb0898fcbc871193c899ad0705a8d743df29000a33010bb08985d91efabcbced12d4ee94b7219eb8b1f314f8ea89bd28c39dc0d11c9dcf989b07058d8b438529000a3301259aacbbc705abcfddb321f0c2dea91b9cefa3ed0ba5c0f4e317f385c6cf07fbd797c5070584a242e829000a330122c4e981cf14fb92a6db2581daa1a129fbbce0c50cab9e8b8b2cb8ae80970ee88faadd0704e2d841f629000a33012dde9bdce317c49e81ff23c9a3e4cd0f9fb3f4a11ba4b9d6ef058abbfc8b118fc1ded90704cf8541bf0302008900002f000d01010301004d0101000100
      (by decide) ⟨412, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block66 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨421,1,true⟩],693,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block65 (.nil))
      36 387 0xe3f0102c49deca113adba90d509f492ceef18d3fc948b0f9ad4d2a52083f0f6d916cac9b4f30707ddee4ac829000a01f6010502df01820303000000000fb6d5d8a91ae8d1bffd20c1cfb3e71de192a2e323ba9096cd09f5dbb6a10fced9aa8b0707a3c549ab3000063d010ad7cfe3010183a41bcd0303008901f4b4f2971ffae7bcc309e0fef1d919ba92f0dd03a0aaa5f321a6dcf09f0b8cf4a5b50707978049843700087a0109e49dc7017ee61bb10303008915b8e8f9eb21d6fb9ea714f0f290c513e184bdf906fafbb09713998dd4d306b384c6f10706f7cc48b93600063c0108ba8a85017d911ba3030300890ee2cea5b108ac9994a51899b9bfdf04f69a8cbb14e3bab7f50ead85a6e91e9aa5d2a30706ebf7489536000e37011fe2d3c9a712a0cdf6930bbfcb8cc90acbc6c38d03eac3d9c31dfacab6af1799c7cce50706a4bd46e32900063801090101031db286a4c33cbbdcdf1bbbcad8ed17ced3c1c10993ee9dcf15d897f5eb079db2d1f90705e5b1459a030200892d00450101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block67 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨421,1,true⟩],593,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block66 (.nil))
      35 286 0x801950107f0c6d50101a7e01ea70303008913df83e6810db1ade5b519d3adf98f06caabf7ab12ecac8b850cbed68ab918e0d69e93070996a350983700064e010801b2011ae5838ebd01099bdd4fe603030d00083501000005e3daa48310d9afc29f16949a91ad178fcfcc811ccaba9b8f07dac599ab0d95afe8b907099d9c4f852b000801a501060101105e01079fa8ebc30108eea84d9d0303008900000a9288a901019e9b1cf603030089028bbbb0c519d1f7afc914bb93d38b17a6c0e097128fdd83d907e295cadd02cbb1ee9f0708d3c04c4700073f01030303030400053901820303000000001db89e87870dbcd5aef316f2ecdae909e88a82ad139ea1aea303a2d8d68f0cd8f08285070891dd4bc40302008934003f0101000100
      (by decide) ⟨296, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block68 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨421,1,false⟩],469,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block67 (.nil))
      32 317 0xa3b0113e5fdf9d311e2fb8caf04bea4a5dd16fbc6bdf109d6efd79f07d3ece9fb12f5c0e3a9070895c759fc29000c3b0106010005790101b5c8b2c718bfe490b317bb8ba7a9119ef6b0ed109a9dc7e30e90ebf5cf0d8c938cc50708b2d058f129000e01ad0118d6fb01019d9420e803030089058c9cb8cf05a8c8a9db12cde7caa113a2eb9dc50699f7ee8b06b6a3df9713dbc2ffdd0708cc9256e836000c35010bc4de9be914f7ead1bd0c80adc8a70cf7cca1a304808f988d0db39bcde104bbdec4cb0708f08a55ae29000c710107d4bdcdd718f3d7ae8305faccae9902c6e9ef9d0b96b6dfb36cf8cfdf09bcc5bff50708f4a454f22800083d0109010103000017f1a3b4a51298d3cea90facabdbab1bacaae1b718c082eeb912e7b388bd0ffb8b95bf07098cbe52d40302008900000000030336003d0101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block69 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩],423,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block63 (.cons rankEightThird11component_77Block58 (.cons rankEightThird11component_77Block57 (.nil))))
      31 130 0x220601050100060601053b0106000303000011df8f87d1078ef6f3c501e6eae9bf17f4b6ad9b12ccaaa39507fc928f8902d48685830708fbc855e52f000837010639010dbdca83cd0dc494e1f10dc7ba91830ddb9aabef0ddebfdb810de58ab9a50de8afe8b7070990ad54e0030200890000000031000501010301003b0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block70 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨409,1,true⟩],999,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 129 0x3030eb9bd859111e5c6f7852c92f6b3ff04e8bf81db1f95eebed522c1f8b0c90bc0d2e5c30703fc953fb52b000a3b01084f0116e08f92ef1792d2c8fb17abf4a48118c3bec6a518dce0a1ab198fa3d7b719a8c5b2bd0703dcc73ebf030200892d000812010c1401060a0107010103000003030000010300810b00450101000100
      (by decide) ⟨499, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block71 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨409,1,true⟩],859,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block70 (.nil))
      40 307 0x30311efefc2d32582d7e9af04c7ec8cdd13fc8590f11dc5b9a49f06d481dafb109db5eea90705bcd344dd2b000a330102f0f3ebe50485d8c3e91a8ac1ebeb1dc8eff3f708d8eba3f909edcffbfd1ff2b9a3ff0705a0a0448229000a330109b3f4a4bb1eb59581b728f5e5aff511c4e2a6e91c85b2d5a705eca0e2a310acf190e10705979543e529000a320121f0f4b1a375e290bf06d0bbd88d28f0d585e1029ae99daf0dd09caccb13aaf5f4990704f4ce42f128000a33012689f2bda70fe4909a9304d19f88c91bd795df8d10c4a4cdc3279a918aaf1c879ff8e50704e0b142b929000643011301010328ee88bd9f1bcfe9deeb1580daafd11de48594b51794f5e59b09f6d786e703a7c7d7cd07048dd93ffe03020089000003032ebac9ca97010484a93fe60303008941004d0101000100
      (by decide) ⟨429, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block72 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨409,1,true⟩],735,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block71 (.nil))
      34 313 0xc3d0117d8f186cb209eded28712b6f4afe507f2fb82991ea0d2eff702d0feabb318fed699910707b1fb4a8c2900087501063a01060294012bc0b58f1fccd6809b1cecfb85e10caed9a78509cefeaccb048fc8b7d701afedbd9d070791d149c0030200892c000701e40182030300000bcda6d1dd1febb3fec104f4aabcf31cc8c2ab9f01d1b8e9d115efc696b51ffeccece7070785d0499b2e000e370123caa2cf9b15e086bb970eeaf8b1950bee8bc58904f8fdbb871dd0c8f78316dbbaed810706bc8b47e729000a390106680126c980aa87038386fdf319c38e87e927daada3ad15f7b0cda31ad4bb818f08f1beab850705fb91469b29000a33010597bdc7950ab6bab6d90d85f8eebb1ce2efbd871fb2adf4e924d1aae4ad27a0e99c8f0705eae345fb0302008900002f00050101030100410101000100
      (by decide) ⟨367, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block73 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨409,1,true⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block72 (.nil))
      34 326 0x30300000693b893c71eb4b8d5b30bd38b96a916d2b19bed03f183dce31c92849ecf09b0d6dfc50709898050982d000849010901010308cab6c10101a5e81dce030300890ccbc598bd1f8cb78ca118968dba930efdd8e5bf0887af93b11ac8a1879513d1f7b587070988d94ead380006350106720118dab2a5e11dcb8b88950fc79095af1e999abccb10959fc9e51585f8ac990781fdb9b30708f4804d2800177c011ce4c699fb01fcc594f716b1e1a2b509cc97b3a91e81b3c0e70399b2bbe317cecec9a10708b0a54cd02900063d010e3f0111bbe2bf8d1ea6d8d3b10282a985c305e9a0eaaf0c9edbf4c11989d288e51fbf8d92f70707faf34bd32900063f01030303030400053901820303000000001dd5f6c9f517f999a0b90392ebefdb15ecd1aba70186a3fac91f99c4898d0ab396d8af0707beef4ab30302008934003d0101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block74 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨409,1,false⟩],509,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block73 (.nil))
      34 313 0x801a60103a6e7dca375abe7bf19aae79d8d1296b3bee110fdd5c4af0ecc99cfcb0db3bbd5990708ad84588a28000c35010183c187b502eb9993f903df859a9b09968dbfe70a89f9c6890bf1d1d2cd0ce5bdd8ef0708c6df56cd29000a3501000005f2c19c8b0ef8beb5c713bbbd82a513e988bed918ac878bb706cdd894f30b90d6e1d10708d48056902b00083d010c3f011a99e8bec106d086b7f50afb9798cf08ddf894eb0d8988f5c515dfaab6f91a8abb97d30708e9bc53ee2900083f010b010103000002d2daeded04bd88d19105b29fc2e30af1a8eccf0be6bfdea10dd0edc1c50ec684b397070983fb51ae2c00084101030307c0f6ff0101a4f11ecd030300891cfbadbdc306dbca89df19f2bcdfed13e0dba4c108d0e9cacf10d7eac6eb05c7f8ecf90709829a50fb030200893d00410101000100
      (by decide) ⟨254, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block75 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨409,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block74 (.nil))
      31 259 0x8380108ee97ebad0eb697c4d106f292c5a302fa87f98f10868cd1e17e82d3850e8a87abd70705ffdd62270008028201120601107801b384abf90799cce08d05ccf0fa9712b1effed310e59498dd0dcbdcccf10bff80e6fb070796e65e9d280010390115bae9c7af0985a0a7bb0e95f0f7c116a2ea97e504dcd0a7eb0efdf1c7f7148ec297fd0707acac5dcf29000d3f010939010aefcab8d705dd90b5830393f3b3990bc9c2c89d0980a5c6b303edebc2df01a4cec0f50707ed9d5ba429000a390103030600030311a1a68fbb0bfeb7b8b715c983b4f505e0b7afe90fab83aca70a8894d5a313d2e0d1e1070887ce5a960302008900000000030339003b0101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block76 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨397,1,true⟩],1023,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 127 0x77a01dfc680f329c8f18ccf23e7cbf2bd019fecd5d12ceabcfbbf21a7f2c79b1bc6cdad890703eafb3fb728000a33011ada9284870dc0d1eff31feea4cde92a96c9e1ad0acfb6efa32faadcab8f0fe3c9b9850703dfef3f88030200892d00060c010e18010601010a04010000030303030000010300810c00410101000100
      (by decide) ⟨511, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block77 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨397,1,true⟩],881,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block76 (.nil))
      40 299 0x303030324ceb6aa8f28c192d99b41fd80e10c9a928e850e93c0a5cb12869cd4d713ffcaec9d0705ab9b44e72c000b6601cac987d71e96cbc08315f7bad4990fc6f9dd9d07a7e8f1b321f3eba9df19d4dabdf5070587ce43f228000a33012ab8e7edcb0f91eb958717a7f6f8e51cd9a9af9924efb592f709c8b8bab311dec49e910704f2e243b929000643010e01010601960104b7caf9e30cbf90e2ff28878e97cd1195aad3a12cdda887ef05dcb8f18b21a4b6a5d907049dcb40f9290008310109e8c6dbf90a8eefd88d21f8bada9722ebb5ced30ba893c8dd0bcebcc4f123b887c6fb070493f740e029000830010cf6a5e78d0b819bbbb10a86d6a5c304a7b7a2af03acf28cc101b7e7e0e53da2caf707048bc340af0302008900002e000501010301004d0101000100
      (by decide) ⟨440, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block78 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨397,1,true⟩],745,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block77 (.nil))
      36 378 0x5038e01820303000000001bebdeaa9313e0abf6ef21c68bfd9d09a3f4e3b11789d4e9df0efea2b6bb1ce482bce90707ada04ace3000063d0109afc6dd010184d91c8b0303008909c2e89fa9108d9b92fd13b2b4cce70396a2dfe306bbbc99cd0d85ef8da110ab88c78b0707a0f14aa837000c42010795d39b0179ef1bc6030300891ebfa189ef15e9a2fbfb249785ad810a958b83a518c2edb4ab0fecefa6b71e9ad1d7bd0706d58f48f13600083901086a0104e2ccf7ab1b9dc899e726bb85eb851bd3d192b926f18ee3d7169ff6e69321bdb4b7b10706929a47a229000a330105b8c6cb8120acb89eb51a8e8bb48f1c88c9deab15ea9cf48509adc39fb9038f96b593070681ad47812900063701070101030ac2d88bc70abcceddb31eecfbeea91edadfe3ed0aa4a9a4e30a9e9ff6cf1ececd87c50705d1ea45e12a00063301030303032785c58d911e9698e78519dec2d3ff28e4c9c9db24acf3b6d51bbdc790c91785f0fdc30705b4c94585030200893100470101000100
      (by decide) ⟨372, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block79 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨397,1,true⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block78 (.nil))
      34 363 0x601010878010184ff9b89039b8bf1dd04a6929d870ae8b8a1830bf3beccad0e89cba3810f94d1ceab0708f5e74fc32900083f0107fab1e10101a2841de5030300890dc0ebcd9d109f8ef08111cea0c1b319e98aa9df1b989bfb911df6bf9df51fa5d0efa70708ee9f4ee837000638010a018d0143c3b9cf158fc6bedb0f80a789a10b8facb8c505808d838b19cc90889713bcf0d2dd0708d0da4d270009570107afa2df07eff8ab0890a39109d2a3f509f2cedb0ab3a4a70ad3cf8d070195fa1d82030200891edc9dc79917d6a4a4ad1493a7d2f720d9a5f2b31d96a9a0fd1690affe9112cdb3acdb070899da4ce44f000637010501010300000cb4c6d2e10eb8bfd99520efa1b0af0491c29bcb16c8a3f2e518cc9cf9990899b4a8b30707dbed4bc2030200893000073f0182010006350119f7b1abdf0cfec18fab18898a999114acbbf3f51fb784fddb12be94e1a71dc8ddeb8d0707cec74b9b030200890000030331003f0101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block80 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨397,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block79 (.nil))
      33 276 0x3030000178ebfd2a10ef6d3bed517d8c1c8ef18ecc5b68b07f2eb98a519b6c7acd908bced8ef307089fce57f32d000c01e80111b4829b9f0599acb4eb198c81f1d10ebc80eeb508aed5fb9b169480c4e71086d5d1cd0708a8bd57b62900083d010c3f01038b8afafd03d2c7f0e111d1b2d7d313a7e9b8ff05f0bbc7f106b7f8bdd514b6e3a4c70708bf9b558f2900083f01080101073701f787b2f916dba8ab8d05c584a3971382d093d301ecac8bdd19e1b68bf108cb9283fb0708d59852ca28000a3701030300001bb9aca2f70dc9e1e4a315accd8cf909938ee0fd10f5fa89d30386afcaff0ae99af3d50708e493529703022f0006170103030000148bcf99f10108e99a51b20303008913003d0101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block81 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨397,1,false⟩],431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block80 (.nil))
      33 257 0x1106010f780114a5aff6d50a85b7c4990fe49786fb06e1e5a7c70cc0c4eaa902a0ccb7ed07ffabfacf0706dcaa5fd229001039010a8ee883b30a9fdc918f0aa89697fd0adaf2c1910ae3acc7ff0af4a0d5db0afcdadcc90706ec9c5f8229000d3f0109390102fbeaf3bb13d6ebbcb704f0dc80f508dabe9be91187fec0a70acfafa9a312fcefcde10707bad15cd329001039010fe89b898f0f9da0c49b0ef7e3a1e10d96f3d3850cf1b6b0cb0ca6bbebd70c80fec99d0707dac45bc32900073d01050601060002000501010309c2fad6d71394daab8317fdca95990396a8f29d07ff98dcb311d0f8b0df16b9e89af5070888b859b3030200892e003f0101000100
      (by decide) ⟨215, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block82 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩],391,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block75 (.cons rankEightThird11component_77Block69 (.cons rankEightThird11component_77Block68 (.cons rankEightThird11component_77Block81 (.nil)))))
      27 222 0x8390107a48ae9c506f69becc910bc9fea8b0fb2d2f39705bedff8d90590f0fbdd0ed6f4f99f0704f48c658c29001001a6010ba4a2aab907b1c5f8cd0fb9cba3d703e1b68e930be9bbb99d07f6df87b10ffee4b2bb0705b99c63d3030200892d001301010b060105010018060109390106878689bd11fad2e1a10cb1ef81930282acd8bf13bedd90b108ad95d09502e4b1f0870707bfa75cf029000e3901030309a49ecd8b02dc9ffac716e48691a5038c8a99d91793f0b0b710cbf1ddf30da7f2b4d10707dc8a5ca3030200890000000003030303063800320101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block83 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨367,1,true⟩],1111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 217 0x3031ea291c8e30295c3fdff0cd292b8cd1ab7fed8a124f4cd92ef08e7ffc88b13a4ce82d90703cdba3f2a000901950124f4c9c8dd10eac7a1c106e5c68df32d96c5989f2391c484d10f87c1ddb50582c0c9e70703c8c63fba29000831012cf89cf2df0cc9f7b2ab2dfc8092913083c6d0f51fecb3f0db3187a9f0a720f097908d0703bdb93fa529000a33011eb8fc98f70797d382a32e96fbf6f91b82fdf2fd0fb2a9a7d32ae0fdd0ff1f90a985d50703afd63ed00302008900002f00060a010e100109010103000003030000010300810b00430101000100
      (by decide) ⟨555, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block84 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨367,1,true⟩],985,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block83 (.nil))
      36 360 0x30327c7f785e929e1a0fbbd158ce1f6a71bd8dfd7a30784a0d28d099dcac7e1208bb3c2cb0704c9ee43c62b00083001019db885ab19afb9bfe70fc6b9fd8534bdacb922afbea9d70eddbfa49304f4bfe1b10704bfb443ac28000831010be0879ce71dd9ecdfd326d6dfc18903f5ad89cd0cf29feb831eec85adef27e8f88fa50704b6a942f929000c5001064a010d85bda0db0104938c41fc03030d000833012185e2cad522fea4909923fac4f2fb29e489c3c72ae0aaa6a92cd8ebebed2dd58ccecf0704878c41cc29000c019901258cbed6b303e4c4c08f2288edf4fd1c81ccb2910badcfa6ff18fdfbd0db08a9fec5c90703f293418529000831011c8de0e4c922c6b2b99d25e2dba3c709afa0a1c30ccbc98bed13849ae0c116a0c3caeb0703e88d40c029000a330122c4cce28b22e0a193c70aeec78ca50bc1c4a0d923cef2d9b723eac78af30bf8ed83d10703e2e240a90302008900002f00050101030100450101000100
      (by decide) ⟨492, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block85 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨367,1,true⟩],831,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block84 (.nil))
      41 221 0x801e5011bf9dbfa8f01068ceb48c703030d00083301159dbec4f320acf1e0cf25f4cbaebd20e0cec1d126a8a88fbf0af5c4eb9b10bd9eb9890705ed9847e729000a330117e1db88ed2485b3d89116e5a8bfe314ecc3adcf07ccb895a113f090e4c506d085cc970705e38847c829000a33011ce2c6bdc515c7a7e8c911f9d8be8b2492cdbf9720c4fe94d919a9dfbfdd15dc90959f0705bcc646ce29000a330110a5969da101f5cb9dd5238be7ddef20ab88df8b1993a39fa50ae3d89fd903cbf2dff30705a68146930302008900002f001101010301004f0101000100
      (by decide) ⟨415, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block86 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨367,1,true⟩],711,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block85 (.nil))
      35 300 0xa01a0011ef0b685dd0bf08bc2c102aff6a0f30aa5bcd79f65a7b5d10ea09ff2b504e08ad0e707089e9c4e9d2800063501066c01018dabdef91285f6df8d1ac29c9f970baed59fd313eafadfdd03e4f1dff10ca1979ffb0707fa984dcc2900083301000015febddfbb02dc95d8b709db97f4f512b4f8dfe919b3fafca70691d2f5a30d90d591e10707ece84da52b000e3901000010bcd5e88d10cc84f0b110d3dcb4c31181e9cdaf1189c191c11198f099e511a0c7ddf707079aed4be62b000639010901010302d6ffcac104faf5dbf5068cf0e4cf0cf8d398eb0e8acea1c510aec4b2f911c0bfbbd30706d2bc4a902a0006320103030303149f838ec3119f95cedf0fdf9eeeed06dfd6afc1059fdfcfcf029ff28feb5ffbaff90706c09e49ed030200893000430101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block87 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨367,1,true⟩],609,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block86 (.nil))
      33 359 0x303000017cee2b2ab0593c490e709b1e5a08507efcbbbb90c8deccad714caaee99318e8cff8b10707f8ba552c000b02a20108cdba89010193a420a7030300890aa184bfa51aefbce5a907fd9ff8ab03b5d6eab70bdcf2fdb90191f2a3bd09b98eb6bf0708878255bc37000d740182e9d58107bbb3c8b50e868dc28f19e9bf9cab04d7af968511ece389b918b7bd839307088ef354d428000e7401086e010ed5d4aadb10e6998cd711eebbbdd518a089e3c919a8ac94c71bb8f0f6c31cc193a7c1070893e152db29000a3501000016d9d5af971d98e0bdc311d3fba4d907c8c78fdd19ccb7b6f302c2ed859f14c6ddacb5070897d051fc2b000a380106360112c7aa97ad10f7ac98d178bdd9a31ab6a2dd8f0ab7b49de108e7b69f851796a6dfd70708a8b550f228000837010303030300000ba5ab8f8b08bbc6e4c716d088efa50e92dbefd91ca79dfab719bdb9cff308bf939ad10708a5d74fee0302008933003d0101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block88 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨367,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block87 (.nil))
      34 259 0x8390101c79be5ed0f91bb99910afae3b2e307eaa3cccf03d3cbe6a1119deb99c50d8793b3970706bd965f9929000741010b060106010005019b0105e1b18ac50bdbfad9c90ed99fc18b09cacbae970cc7f095d912c2b9e4dd15bfdecc9f0706f6915cfe29000a330101e28284a317c2c68fbf16c18af58d10b8a7d6e10fb6ecbcaf0db3f687cb0cb2baed990707a1cc5bb629000a330117c9f2849d07cf9eb38117d787cab317f1b2d6df0ff488ee9117fec89cf510819eb4a70707aea95af62900123a0116f89d90b71996bcffe377ffb7b907d2df85bd08e1eefd930b808eecbf0c8f9ee4950707d8c058c303020089000000003000090101030100410101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block89 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨367,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block88 (.nil))
      34 227 0x30301ddff68db008203030b000a430108390100000aebce88eb0e84b1b9a706affaf1c50ffaa582f908a5eebb970bbed1ebd303ea9ba3f10703d8d367d22b000751011206010f780113d5caefbf048dabe68b06af8e81b113f9dba595028fda80bb06d39eb78708f580d2ad07059ec363bc29001039010abef2dad90efbf89ded119abaffb70aa48fc8f30cc2d2aabd10ffd7edd1139e9acf9b0705baea62ea2900073f0109060103030600030308fee796f1099fa5fbe509afc5ae9f0a9181dcfb0aa1a18fb50ac1dff4a90ad1ffa6e3070692d160ae030200893300410101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block90 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩],367,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block19 (.cons rankEightThird11component_77Block18 (.nil)))
      19 313 0x30302000a3b01019cdcf78cd502ace3ecea99329aebe0fb019fe39181c701e7e6cbf0a935a185d5ed7da4c0c4cf0701c0de18992d00063001060100070188011db88bbf67db828b54fcf5b154a7b99541c9acbb1c8d938709af86ad0701c0e1198f220006018801071801f0d1879d014bcca201afeb03030d000c3e010283cc91d5e94eefba8bbd01a38ddfa6a702bfaa9cc7a336af9fe28d01deebea97e102b38a8fb2cb07049bdd9703d19c30000601860108460106005880c1ab68e7dbe737d491856a89e0b938f695d749ddb09318c9e5b10701bb8d18df0302008903030000030304ab90a7e10147d09a01ad9e03033c00063e010303030301efb5e8ca9d02b6c4d1b18102da8c85e4b301c7dbca98df01eba2fecc9102b2b1e7b2f502d5f99be6a70703f5b1b903caac030200893a00230101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block91 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨337,1,false⟩],565,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 437 0xc01f9010182cccfcd11b3d7f123aabd83018ef39bef0be3bf812fd189a541c7eeb707678c15df230006018d01051601dcfeb3870127bbe301989a0b000702dd010501ac0102c980b483ab01f5e19ad5e701cc91cdff8503a498b096b902fac8e3bfd702a7a9ca929301fdd9fdbbb1070294a2b60392da32000b01c20184efabc38303f1e9ccaf9f03a8a6dce5ad05a6c4acef8104dd81bda58f03c9fbde91ab0380b8eec7b9073acf10bd2e0008350104d1cad9b08b558ef9e9c7049cc39cf9a503b2b4a48bd901b496b4a8b702fdace7d4f37f8ef7f1d10738ee10a70302008931001006010303030306005d92e2ad010586a237e81000067b0101b6c2b3b90286bea9cd02aebca4d7049eb0879304c6ae829d0596a9f8b105bea7f3bb0723abf20193d52a000a018b0105a4d1bb83bb0487bee6cab703b8f5bcadf505e1d6bcfde905938d92e1a703f5fabea8a303a7b1948be10732e90fd603020089030306004cdbcb830104f1e737c503030089030305b1d5dd9501229cd20192f903035500082e0101a0ee82bd2ebe9ea146e4e89335cfabbf4df5f5b17ec389950196e9d3870704dca937810302008928002d0101000100
      (by decide) ⟨282, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block92 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨337,1,false⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block91 (.nil))
      17 532 0x3ccde0cdfb02e2a4e3e8f703f590a5b6b502e8d8e3f5a903fbc4a5c2e702a2bd8394e303b5a8c4e2a1075d80139d2e0008360103f69080a0d301fdb4abd2af0386c5aaeedd01a7b0808af102b0c0ffa79f37e5aad8fb01c0f6a9f5a90758dd138003020089320005039201868be8d0fb03aa98cde1f703fc9f80aab503c4d1a882a90496d7dacae70196f0b880e301e8f6eac9a10754af12c82e0008038f014eb0ade30106dff23cb60a000701f201eef4e0b5012f9fa1019fef0b000d01f20195e4d59aa103989d99fed50399b9bcb0ef03a0e38ade8b03a1ffad90a503a4b7f1f4d903a5d494a6f30702cadaed03a6fd31000a50013ce6d0a30175ff16ba090006018f01063f0111d5fceea9e102d4fcff88951386fdd9f5af15e8ffb18ccb0ea8bfb9bbe5179a809cd8990fd9c0a587b3072d95f7019d9831000e01a1013be1aec0a773ced1f993018fc5a3d5c902b78d8e808d02d383dfdcc3038af18395af03a6e7d4f1e50702bc99c7039ff130000a630136bde1cb0106a2a13b8a03030089030304b6c3f98d012befec019ca9030300892000083f0103a99084be9901e7a5fef7ad0186b0fc93f703b48eccbfb302d399c9dbfd0191afc4959130bac1b1db0702b38ef8039dcc030200893500063f0103030303060002dccddea1f353dcd482cf028f91e5e1bd7499f4e0d102afcf86bfbf26ddfca09b01e2938dff890742b411970302008903030639001e0101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block93 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨337,1,true⟩,⟨463,1,true⟩],579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 132 0x30300800400110182010f68010800000005f90600064901f8040200040009550101113c070a4330120303035d180d000512015f4a2201241903150605181206010e0f00090101050d01ef0401000005df0700062f01de0100062f01110e01071b01030300800303070005bb0a0005080105ba0402000003030303070b00380101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block94 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨337,1,true⟩,⟨463,1,true⟩],481,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block93 (.nil))
      28 162 0x1f0d174d201017490e230a000000000f00062b01df0100062b01de0404b30400062b01af04040004000d3b01030308030005018c0108a50200063d01a404049d020100030304920404000e000d08010b4101081301c70100061301c6010006200108000000078f0600050d01078e0402000006ff0800062701fe0402000400090e01008002000a060103030303070006b9020000030306b804021100350101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block95 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨337,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block92 (.cons rankEightThird11component_77Block94 (.nil)))
      17 530 0x1a6d2adc2f3028d8bd89ecf02c0a8adccbd01c6c9d6e8d101f9e6ac96bf02e09fd6f29b0393bcaca0890779dc14fd2f000801c20144bbc8e354f4ddff5d91a8cd16e998a11f85e2ef2fbef88b37dbc2d90701a1bf18a3220006019801063f010dbaedca9df30998d8acfdcf11a4e49b95bd04bea4c3b4d10ccab0b1ccbf08a89b94ac9b10b4a782c489073de9ac01a9f531000a01be01070101030700030300800303070a000901010a019e0106003cbd90a1ab01f09dd9bce762c0dbba8501aec7f1ebb920eaf3e8d701d4cbbd849346eebf81b1076b9814982d000801d7013ad6d4ed57a2d49165c8d3e33dc0e9cf4be6e9a168b2e8c576d8e8970707fe9d3ecf22000601ad010303098da4a981fb0daacbf284f704d8adc792b511b0a4a29ba908de85f7a8e70cfbadc0abe304a98f95b9a10737f3cf01a5d63300063d01080196012b8deec5dd41ed8882c14d9cd4e0f30191baa1979f019ce9edf5d101b3c987b2b501bef8d490e7070387a9ae03b6ab2f000a0198010284feb3c6c34e8fb8eedf03d9af9fe7ed039bb9d485c102c08296d9cf0189939c81eb2ddbded5f90763c713d9030200890303060054a99cfb0107cdec3dee03030089030304c8ebb5dd0135a0f801a3d503035300063d0103030303029ea5ece7a901a9a1fbaafd02b89bafece702ec86b5f7e368898ff9cd0385fbf8fda10181fed2ff8b0702f4e6c903b1840302008939001f0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block96 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨337,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block95 (.nil))
      18 396 0x28d93bae99347daa3adef02c7c2c3bd9d59dbe8f8b102d9c48987df01948af1ccbb31aea5eee90701a286178b0302008931000601b1010aefc4c925bcd79d6997f3c74c9685c32387fbed3dd58ec114c784eb0701c0b819ba22000601cd010a3f0103fbbbd8fff90aa2a284a88d0db5d599fc970ddcdc83aed310f08f9982dd04c9c9abe4f107dcfcc1b8fb0749d5db01b2983100063c010901ca01d982d7adcf47c1d1d2db01a8e5d295a148abc7e4c501a9cfc8a78b188ec2cc9779b2c38edd070483d88003d7b92d000901cd01120601057c01060043cbc882eb0184fad598a702f19682c4c5019e9bdcc1f9038ab789ee9734dec9c0d302a0f9f6ecf10701828015c53000062a01060065ebf0a53cc196a927ebe9ab21f9a5b70da3f8b95a86e8bd45b1bbbf0701a5df18b70302008903030000030302b5eb948f013fb9ca01ab8303033c00063d010303030301eb89dd999302a7f883d1ef018de9fb9e9d02c4b4eec8b101aaa6e694df01e7958ccdbb4d878499e90703bc938c03c4bf030200893900210101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block97 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨337,1,true⟩,⟨397,1,true⟩],655,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 137 0x81b0107a3020005080107a20402000500060e010f4101213c111829050917401a12070c0d00077f0106ed0200063b01ec0100083b01091801d10100114c01063401b10401000400061901ab0100061901aa040203000a230101070081069d020700050a019c0402000000000303069504010000030300800303070003030303071c00420101000100
      (by decide) ⟨327, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block98 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨337,1,true⟩,⟨397,1,true⟩],563,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block97 (.nil))
      31 137 0x104401055c01a502151e062719072918074001181801101100080101052f0109910404cb02020700062c01116c010d52010519019504010004000948010107008108850600052301088404020000024807010a5e0f6b2e11030204010e1500072d0107e5020005080107e4040200050009060106080100800303070003030303070b003a0101000100
      (by decide) ⟨281, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block99 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨337,1,true⟩,⟨397,1,true⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block98 (.nil))
      20 136 0x834013d6d07102c11073c18190a000c00066c01010700810400063a010dad0406d90500053a0106d6040300050013080100800303070003030809000632010930010bc50405e30500061401e204030300071c01c70405a50400061c01a30100061c01080100071e0103030aa3040593020100030305910403000003030303071700240101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block100 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨337,1,true⟩,⟨397,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block99 (.nil))
      31 194 0x30302000601900124b304129d0500053b0112990403000500120601064c010d230113bd020005230113bc0409e10500062301de0404000400052901072101001299030005770112980409930500057701098c04040000030303030700030300800303070044082c14530e1d38050501010c2100091a01020a060c023140202f1948180c050107101100051801030308002c3b0e16250f20012a05311812070e13001328010ecb02000003030eca0407a9020100030307a5040415002b0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block101 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨337,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block96 (.cons rankEightThird11component_77Block100 (.nil)))
      21 287 0x30302000a3b0116b480baeb01cdd2cc96a701958ee383c56a9e8a93f931daa1819701e8f8ecdcd301b0b583c9f10701d1f219a003020089030306340009710143fba285010ab7c945ad0a000a7101048190ffa3014afef201b7bf03030e00080198010701010307000303000035eb020000030335ea041af902010003031af5040400000303008003030725000b01010c5b01060003032c80fae9010ab38444aa0303008912000841010ad4a3e5ef8506b3b3dfb08904a2fbdc90cb09c9fc8ecdd707b9c48bae990398d484ef9d01889c81cfdf074ab9bf01b4e431000c3f010303030302b9ceb3dda3019d82a5dcbf01f3f5efac8d68c4e6c9e101bfb8b099af22eca298cb79dfebe8990704a282c903dea7030200893700210101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block102 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨337,1,true⟩],1233,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 130 0x3032afff5fda528a9be8ba926fea292ab1efafabcb71dcfdec3b91af9a6d1bd19ce8ad8bf070398813f8c2b0008310125f6dfeee920a7c3b8bd1dbff59da70cd29ffaa309ead1df8d049bb5a8e101b3e78dcb070390f03ee50302008900002f000c0e010a16010a0e01000002000701010300000303010300810900470101000100
      (by decide) ⟨616, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block103 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨337,1,true⟩],1095,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block102 (.nil))
      37 340 0x801fe0117c4a7c7dd17b193fcc117a7ca96f316ee8fb59f16e4c5cfd116d1b284b516c7e89ee70703f6c442b3290008310111c89ecee30bcde19bff08d0c2c2cd248689faa12188eba0ef1b8eadee8b18918f94d90703f199429c290008310129cfd6c7e12a99e58a952abeecabaf2c9d97f2cb2cc29f93e52d8cadd6992db1b4f7b30703e58d428529000a3201029dd2e5c90c9df7be9d119e89eac75f9bccc305dfadf8ed0fdfd2d1c114dfe4fdeb0703d68d41ad28000a330123c587e4b325a2cee68f2691b2a6fd2baa87ac912c98eaecff2df6b1eedb2ee595afc90703c7e940ec29000e680110f5ece49901ede1cdad12c5adf5f715e4b099b326bbfcc1fd17b3f1ab91288bbdd3db0703b0db408429000831011cdae08efd26f9c0cce12c88f0ebd319effcccff1effacebf1299e8da9d52eadbdc8c70703ab823fdb0302008900002f00070101030100470101000100
      (by decide) ⟨547, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block104 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨337,1,true⟩],969,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block103 (.nil))
      37 389 0x80199011dfbed83d703a99ebc8309fe84d89909fecf819d10d3b59db31dfd81d5df24d1e7f1f50704fe8246bf29000831011ebfb5cf9506ceeff6d90ee49786bb17c8eded871fde94fce907edcfa4ad1082f6b48f0704f2d146a429000831011f94fdf9d9258cc290ed13dbe1a8b725c2adedf31491cd85bd1a89919cd108d8b0b49b0704e8de45ee29000c6d0106670123929b9ea711c2c5ef9308dadb97c927d3a08a8d1eebb5b2c30d9be083af04b3f5abe50704c2b044ec29000a32010cfba2a0eb2182e0d1a754ebb9c512b9d29af91cbdb1b39706939bb3d31096facbf10704b5a744ba2800063501050101030f8ed9aa8d19d397dab11ef5b6f2c313b4b2ebaf18d6d283c1239b90b3e528bdafcbf707049ebf43ef2a0008310122f6bbb4f718f0d8cea329e3bc9af90bd293e6fd1cc4f7b3d312bf94ccff23b1f899d5070493c743a72900063301030303031c87b5a2b5099accb2f915e9a9b79b09ad91e0e715fbeee589038f85f5cd0fdde2f9ef07048ddf4390030200893100470101000100
      (by decide) ⟨484, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block105 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨337,1,true⟩],825,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block104 (.nil))
      38 290 0x602bd0117b5edf9fd11bcd2a3e10ec084b8d31e8d8b8dff1b90bda2f11597a1ccd5129ad3e1c707078aaa4d8929000e0280010da1a3aaab11db99f8e702ceba88850ffc9df3b96fbe82d705a9b4d19318f08b90b10706d2ac4bdb28000b6601a2b293cd0bbfdce1f10f8eb2898301b690dbef0584e683810ca290d1a50ff0e5f8b70706aff04af728000b6501f3fea6d31da6889daf22bf8d98dd1e8690ecf1239f95e89f0a8285cefb0f9b8acaa90706a4ed4a27000b32010482bda5fb5bafd0f723d2e6d6b519ddbdd7a91889f6ece714e2e997e3138fa2ada10705faf549d728000a320112b7d8c09f07bbd8bdeb01fdd8bcd10692c895b554c8949b1ae1b7f1e715a3b7f0cd0705e2ae499a0302008900002e000b0101030100490101000100
      (by decide) ⟨412, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block106 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨337,1,true⟩],703,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block105 (.nil))
      34 367 0x30317c682ddb50bcac2d1f905cce2cc9b1af5f099e714f890948908fcd088cd02fef082ef0707b0ed53ac2b000838010801e001079fedfadd59aed3c10c9af4abf31691818e9f0488fc8ed11b8c87bfb5098482bfe70707b49751fb28000a3201078ad181e341c6daff0c91a3afcd169ec88ba10485e18fef1ba59ab98b098cb3bdd90707acbd51d128000a400108bac0d3010188dd1ecd0303008910c9fcc2c70e8fcdd0b30cf2b697a905c3a9c0ed04a69287e301ebe395cf4ecbdcc50707bd8e50fd36000a340100000beab4ad850fde81868902b59096cb0e8ff6a1d76785b29904dad28b9d15f78fd3df0707b5c350d42a00103b0100000df4d6d7b303cf9ca58f0eacc4d3fd0f9ca0cd9119f9c8fbff0fd48ec9db1ab1b6f8c90707bad94f8d2b00084701070101030896adeb010184a71d9e0303008908a0a5a2ff05e6b3efcb1596abc5f10de8d7abd51d98cf81fb1adeddcec708f4f4c4ed07079e974dad030200893c00410101000100
      (by decide) ⟨351, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block107 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨337,1,false⟩],579,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block106 (.nil))
      37 226 0xc018701159b9e9d8f0106e2ac59d003030d000a68010cf890e49b18f39ee49712b1fdac9504a885cc8916e4b5848709e1f2948303a0d0dc810706ebd3599929000a330116f08e98bf098eaec38b0efba088b118cd86c89504feb5adbb10d898b88716c589fdad0706f9cc58ac29000c3d01083901058888f9e51095c0a1e915dc9bf5eb01d882fdf7079eded1f912ac95f9fd17f2f1cdff070795f056a82900083901070101031bd0f4e89315bcc7acef12b2b0cf9d1be6a4adb118dc8dcfdf12c7e094bb0fbdc9b6e90707a5df54b6030200890000000003033400470101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block108 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨337,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block107 (.nil))
      33 301 0xe78010dd3c4becf0de8a597db04889fb4a104c6c1bfc50ebba7fc8b0ed088d59704f082f1dd0704a1f764c7290010390107d2d5c9d312b9e8fcaf03dad4c5dd0ffdb0cdf1019e9c979f0c85afc9fb11b8f9a3a90704d1af63ac29000745010c060105019f0106000303128380e8fb13a1d8dff709a9e3e3b50d85ebc8a9038df6cbe704accec2e30fc39bb6a10705a6a461842d000a33010cabcb949d1583bdeb810eb9e0eab312d68c96df0c8caf969114e4a1ecf50e9ac4eca70705d9d05fb429000a33010ae0bda3a307c399dabf05f4c7f68d12a782ebe110d8b187af0dbb8dbecb0becbbda990705eaf05ef12900083b0109010103108bc5fe8906e79580dd0294fcc28714f1ee9a83109fd5dbad06fba4de8102a98c9fab0706a2dd5cb1030200892e003f0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block109 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨337,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block101 (.cons rankEightThird11component_77Block108 (.nil)))
      31 209 0x60601113c0105010105090188dd6cb40400050901998b6c930400050901e5f763af0082030301f3b45d8500820f000b0601090a010642010600030304001001011a01a2012eafd3cf010a9cc04891030300890e0006410107968ced9bd304a7ace086af0afea4cbf3dd02b284a4b3f10988fc90a19f069a9c838bfb0cf193eef9a90748ff8d01beec31000c3f0103030303239afb91c549f6e8ccc95da4dfaa8b01d1b8a7db9701e4e69eb8d9028bc28bf3dd029ef082d19f0704ddcef703f8f803020089370019010100020300000500
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block110 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨331,1,false⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 503 0x2c95b9d30105dee13a860a000602800105c583d1c703d8cd81b305c590c4a905c5aaa9ed01ecb096e305c5b79ccf01ecbd89c5072897ac0199ca2a00063d010603860103be9c88a0f101e3cde0cde502db87cdc49f0194ded88afb028c98c581b531ca9daea901a9848aa4e3070299a3b70396ab31000a01c3010591f3b7faf936bf84e38d03b3e7d8a59705a2d38687d302f4f8ecbbdd03c4c7a6b1f10196ed8ce5fb073bd710d02e00093701d5ba81ea91028ee9a09a85048883dcd2ff04ed9792a4db01adabf49bd5059fe0ed8dc901dff5cf84c30739f210ba0302008932000f06010501ce0106002ffff197010591fe38a80c0006770102cacb9afb04a0b0fdf7058ba3efb504c797c2a905b28ab3e701c2b2c0e302ada5b2a10723fdf201958003022c00095901f9cbdea5a101d4cedec5d501c2909ed5ef53999fb78b40dadfc7a51bdddfe7d9099f9ff7f30733df0fe82a0006510106006a8b96f90104fd93388503030089030304fa99d8cf0122ec860194a303032000086a01018f9b9ac11599fbf5289ed4cf019abae8eb0db4f1c533bea2f946c2fbd30757f214fd0302008903030000030303030bcca8a5c2f10bf3f3c5f7e50c87d996929f0cfebaf7b0fb0d92a0c7cbb50db9ebe880a90dcdd1b89ae30721d2fc0192ee03020089640008100103030600020100810800270101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block111 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨331,1,false⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block110 (.nil))
      20 560 0x77d58d96e1029fdee5b99502f3e3d1caaf02f6aaf3cbcb03caafdfdce57ce3d1999901d0e8bdaab3075ed813b32d0009049501fcf7eed0e96e8cd694bd01a7c3dfb3a704808e96eca337ebf5918d01aada87cee101e49190edcb075aab13960302008930000503ad01c6899a82e126c9b5d99503b180d1f6af6cd8b3abcb03f78fcfc8e501d7cfeb9f9947eff98ab30755f212dd2b000803ac011febf6856ed8f38953e0edcb36edd4d71bf5cf996ae2cc9d4feac6df077dd31785210006038301063f010fffd7c1eff51598bc97feb90cb8d2a581db05aac7eba5a713a396b4b0c901e3c2ceb78d0fdc9197c2af07308cf001a1a831000f01cc01ead588e8c90102d0da9603aae603030f000864013cb0e2ef0106c8fb3bf90a00066401058af1c289012dfedf019ecd03030089100008018c0102c992adb5a502d7f8a7d3a902dfaba4e2ab038bdd93bcb703939090cbb903a1f68ae9bd03a9a987f8bf0702c1f79b03a3d132000a4c015b8fdbd10106b0e73bcf0303008903030303159791cfe6cd1285beb5e0f110bcd4e8de830787db9accef05bef1cdca8102ad9eb3c4a564b4e6c1b7072cd5d2019dde42000e3f01018783d4ce9b02b3e7e2a697038a99e992952d819c9a890183b3a3868702b097b0de830386c9b7ca810702b8d7c303a1aa03020089350005010107390102bdae81fec9028eabf89b9d01f6eaf3a9c769e4d5ffc352a3d18ded23a1c7aac10be0c2b8eb0743ce11ab030200892f000a060103030303060500240101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block112 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨331,1,true⟩,⟨487,1,true⟩],559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 84 0x14290106970200050801069604020400062c010b4c010f3801091201db0401000400082801060a01d3040100000000030305c30401000003031100140e0106080100800303070003030303070b00420101000100
      (by decide) ⟨279, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block113 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨331,1,false⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block111 (.cons rankEightThird11component_77Block112 (.nil)))
      24 309 0x60a9c2f5010890e13f970a0006028e0104e7a0aeb30138f5aa01a7950c000c028e0108180107ed020300055701ec0403f70203000700110801030300800303070030071a0c02011847011502240d30250b0c0606011400000023051f111511073307080c1560240c01103100070101060a010797040100000600050d01e50401000006d7070005080106d604020400060187010701001701011201a301718ef48db902d89ddfcbcd03cbe595aad701c586e4c99302b8ce9aa89d41d7cc98b101b59f81f7bb0765ae13f0030200890303060063b9a3e10107dfc03eb503030089030301e2c2e6a701369cc101a59303035300063c01030303032bb2a9e3cb01e3c2f5e38779d9d0a2e50296a89da19901acbef7e0f702e4cfc3e0b301fae69ea0910702fbc7c703b4f8030200893800110101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block114 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨331,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block113 (.nil))
      20 380 0x1106010702cf010ff286eeb101a1cfe495a501eabed2e8df028fed92bbbb02d8dc818ef55acf8693e901a3bdf4e7a3070184ad15de2e000801950148bde4fb01099da0419c03030089030303b398a4dd0140cce601acc91c000c01b1012a9f9bf3a94ca290a6fd0292c5bea0e70e8ab3fbe301d4ade1f5cd01f6b0d6a9a152909ce38b0703c499d003c8ca2e000b01b3018aa4fbd0c936f2f7d99d02b2d5d1f7c70183b6fec5c302ff99d8e3ed2be7d4ecc102a7caaf8aeb077bf615962c000801b8014ee7b49913a085ad309e9df768cfd1b3108a89fd4a86bb916784d3db0701a4b618bf220006018e010516019e9cffeb013ef8e401abb9030300890f00083e0101c79f9c8eff02a493c4ebcb019afbeb99f142b589afd502a8c18bddfb1691d8bac701fc9ddae8ed0703b8cdc203c5ce030200893400063f010303030306007cda9e92f102e6fff785e501f8d3e0c49f29c8dfb0fb03829acee5b501a5c2a1e2a937968ba0e3076d9114b0030200890303063900240101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block115 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨331,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block114 (.nil))
      19 499 0x1f695cba7b1259dd486a501dfe6d6ebdf01b388edf4bb4accf2a3f5019cd9f9b8e9349dfde8a30701d5d919be2d000702dc010901b4010fa691d3368d98af178ce1dd26da81f107d9cb9f2ec0d1fb0fc09ba90701bafa1ab922000602aa010a40014f8d8c84e301958baf85ff0a878db1a0cd0bd9889aa4a103ad84bb8aef03f382de8c8b0ce584e0a6d9074aaebf01b99330000840010901fa01b6ace99db570d88891f901abb084ec9b01d0bb96c9e7028b9393a48945beb298cd018096aef2ef0704d6b6fd03e9ef030231000a32010601a2015b989c8b010ab3b844f90a000a01a20104b2cbb2cd014a8e9301b6b50303008910000b01cb01a2ea9ba9d901a2dfc6f8ed01a2da9ce0b701a2ba9fcdf301a2b4f5b5bd01a2aaa184d101a2a4f6ec9b0704abf5bc03e2d031000a01890117b6f397a902a2e8a2bcfd01fab1a990e707e7d187e302bbcff9d9cd01eae28781a101c2ab8dd58b0701a4fe17a50302008903030600030363a495d7010ab6af43fa03030089460008410102f4f3eabdbb09f6cee292b704a5f7c99af50787ff86d5e901b7a7eddea708b982e5b3a302e8abccbbe1074b80d201b3e631000c40010303030301a3c4c9e69d0293b2dabd8101a4a7ccc8b301a5edd28cdf36e2c4989101a6d0d4eef537c5c6faa707048d84c203dbd90302008938001f0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block116 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨331,1,true⟩],1285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 81 0xa5701178e99bf8d15ccceb3b12ed2e68dc32a8e84eaaf0fc6a284c10e84d6f8e5278aeed2f70702f8ee3e84030200892d000c1601000002000a1401080c010901010300000103008107004b0101000100
      (by decide) ⟨642, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block117 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨331,1,true⟩],1129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block116 (.nil))
      37 386 0x3031dc5fffff3238de7f7cf25f1dbf3bd09ecd5aad10cd0c9a6bf1298b19e9b14fca59a890703edf242d22b000a33010ffcfe9aab01e2b0a8e711c08de88514c6ad83b924a48ac2d71689bcd19325e79a90b10703decf41f829000a33012c92a3998901c3aab7dd03b4beb7870edbb6b38310cccab2ad14aef2b18116a086b0ab0703d08a41b729000e67015dc0d09b1ce88b90972aedb0b0951ffad490892dfff9b0871ac1a6808328c6cba0810703b8c74027000901cf012ce9cde7872f8abe8ef31897f4dae91efac5d2ad0887fc9ea30aa8ecc68f23bca6a2850703b2e140a529000a690106650112f58bbaff0cbdeca7cb09a29cddf126fc8cf3d523e0bda9fb1da99e96c71a8dcecced07039fb33fd5290008300104adacb28b24d8b083c703b1befca501b9e490d911cfa5f9b73df6daf310d3b8c3d1070398923fae28000635010501010332b19be4d512c3d5f2991bf78af8fb21d799a1c72b8acea8a90b9d88b5ed14d0bdbccf0703878f3ece03020089000003033200470101000100
      (by decide) ⟨564, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block118 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨331,1,true⟩],999,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block117 (.nil))
      37 387 0x30321e1c880db0fb7e78ad71aa19bc7d50ba0c2d5c91689f792c703e0969cc30ec9cad9c10704f3f546bf2b000a3b010802830122b3b5afa50cc4ce95a91697be88ab26f496bab707b2bfadb91ad89f93bd24ab8f86bf0704ccee45bb29000a330120b8edc1b11bd1cf88a5199dffebdf0ae8a4c0bb08b4d5a3f503cdb6eae90199e7cea30704bfc6458929000c01990110de81eab728f5cdd1e31feb91bdb913d8ecd3bd0aceb0bf9322e5fca6bf19dbc092950704a8a944be29000831010adcdd859512da97ecd916d8f5a0bb03c9c9d78707c8a78ae90fc5e1f2ad13c4bfa68f07049d9843f529000a33012ad699acaf1caad5a0bb2ae7fac2c12b8bbceee50ea2d3c0eb2b9d9e84f70eb4b4d6fd070497a343dd2900063701070101031480a4dda72ba19ffa930ad284b8c924959cff8d03c681bdc31ae6fcdaaf26b7baa8e50703ffd242ff2a00063001030322d2efe6991beefb9fad029dfb8bf71ab0a997b35fa983fd26b9c09d910ce8c089db0703fa9a42e8030200892e00490101000100
      (by decide) ⟨499, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block119 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨331,1,true⟩],859,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block118 (.nil))
      40 335 0x3031ade8ab5f11884bbc6e505d5a7ff9f1fcd93d1fb0d9e808ab50ac4b19ba91a99f5f3e30706e1e14cb32b000a33011cc7a6e6f710cdae88a30ad0b1d8f909c2b7ccfd03c5bb9dd31aabb2ceff14aeb69fd50706bed54bce29000a330111f4cee3e91ee7a7f1bd02a2b1d8a705fc9aa1a30cb5c6e88d19a89ff5e11fe1ccbccb0706b3b84b28000b33010ded81dae10991ced99506e3f598af1cc9c9b3cb1a9beff2e515c0bcf1991392e3b0b3070688df4aad29000a330112fd81f08d15c7d098b116ecf7acc31ecce2a5af1ff289b9c122bcd7e1e523e1fef5f70705efdf49ee29000642011301010302bbd38db520d1c381f91c8be1fc9b699bd9e723c4ecd4891ab9aac8cd15f3c9c2ef070589ca47902900063101030309a8869ecf26d3dd87db21c9d694a1038dacdfc525c38abc8b1baefcd59716a4f5e1dd0704fdff46f5030200892f004d0101000100
      (by decide) ⟨429, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block120 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨331,1,true⟩],735,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block119 (.nil))
      34 320 0x30305a6d6ff9912cf8d8cad0ad0f6a2f715a5b4eab30da79e80fd1acfd48e9112d1bda4db07079eef52af2b000c680112eeceb08513b096dd8904e096b3cb06a4efbad715b6b8919915f880be9d07a88094df0707a1f651da29000a330109919d8e9f05c7c8c3eb03e2de9ed11785dc8fb515a0f1ea9b11d79d9fe70ff2b2facd0707a2d451b129000a3b010801b4011a9789b28911d79c84dd0db7a5ae87138fd686830eefdfafad06aff28281028ffbabab0707a1f14fe829000a460106790105f4b1010186b11dc003030089068cfcd4ad12bdf5f9d108af9eaca30cf3e1dc8f02e58a8ee10f9683b4850587abe6d70707acd94e863600063701000002000637011fbad4f08713bfdedbf30dc2a3d1e90abe9ca5ad04c0e19ba319b2c6978f13b58b8d8507079ae14de20302008900002f00050101030100410101000100
      (by decide) ⟨367, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block121 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨331,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block120 (.nil))
      36 296 0x303030315f7fcb9c111e3d2f6f503b786c5cf0fbef99deb0192acecc515c2f2c9f90796a698d30706be915a802d000a33010c9df1cced18a8cdac9111ed90fbe30489fb99cf16d093a9a109d99ac8c5039dde98970706cef359922900083e0108010106360108979e83cb0fee9dd38706aec282e502dd8a819913f3e5a0f774ae80b3128b89a0910706fc8c56a828000e6c0109afb6b0a91a9ee7c7fd07a4f1b3e7038fe7bae30bc7c086cd0185a2bea109bcfb8a8b070784f0559729000c35010edd87f5af16f9f8cdbb1b88b0f9c117d29cb1e51be0d4ddeb07f0dee5f70bff9791fd070791b9548c29000837010501010319d0eac6a703c5ca8793078392afc91bf4c4a28d02abdbbac309a6ec8baf0ce4b4b3e507079ccb52da030200892e00450101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block122 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨331,1,false⟩],493,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block121 (.nil))
      36 300 0x303019f82bce91197ad9ebd05aec7efa70dcdd2d4a301e4eda58d11dd9886e105f4b2d7cb07049ab0649e2b000745010c060105019f01060003030ab1a6c3e112eabdb6950cd7e69faf11a4e5d6cb0b928ebfe513cba5b2990db8ce9bb30704edfd61f52d000a330114daf692e7139dcaadd312bef4bb890e86f18bcd0da89b99830beaefb3ef0b8c99c1a50705a9b460a229000a3301109ec7dbd9089af1f2ed0f858eeeb70cd29d93f313bcba8fbd0bb8e4a6d112a381a29b0705b5855fdf2900123b010984e48beb14b490c8a70ed3e0aec50381cc83f91491a8da9708d0c8a6d302f0988cf10705fecb5d9c2900083d010b0101030d98e597cf0c91e6d4db17e1c5dba114ccca92c507f5ecc98b06eeee869712becd8cdd0706b3f15ab8030200892e00450101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block123 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨331,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block122 (.nil))
      28 80 0x606010000000004000509019a916bed0400050901a9ab6bcd0400050901d5826aee0082030301f0a65df900820f00120a01071c010716010708018203030300060b0103030303060500340101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block124 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨331,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block123 (.cons rankEightThird11component_77Block115 (.nil)))
      20 261 0x4ca98fa30109ea844bfa0c0007018301f1c2d4f50144e6a201c8fa030300890f000a01ac012586edbee101dbeafc8d9501b1ba9cd4af01bedbadbfcb0194aace86e53fc98f95991598afdcb30704ce96d80493d80302008933000c01d3010d01a9010d019d012c91c89d010ab49c48e403030089030303030ef1b2f4b2e9058181a0ecbd0884d98ad9a70aa386dec6a30da6dec8b38d03b6acf4ece106ba84ded9cb0748edca01c0c9430010420101add2f8c3df01ea9dc1f7ab0288c2e6d191019afdaeebf501b9a2d3c5db01f5ed9cf9a7029492c1d38d0704daa4f603fdbf03020089360007010107060103030303060500130101080a0102030200070101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block125 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨313,1,false⟩],595,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 403 0x506010d02d00162d8ade743dcf6d37de58a8920f2e4cd5afaf8833bffc0ef7687d4a50705b7e939f5220006650101cb8abcd1059e85d8c501e8c1a1bf02a3aeeb9b048cecb99502c0e5d08904aaa39e83072686e201999d2a00080197010104008100005aff938303dcafc5b79f46e2f2ad1eaab18101ee88cdc38f0a8e90ab01edf4b1a2b90736dc10a22d000801f6015adde2a93ce4e5fd788a95e71e9fa0e359c4d0cd3bcbd4a176f1848b0705a1e539d103022400064e0134c4e8ec9f15858bedd1eb05fb91bfe8d11188aaede1b501feb0bff89b16cef7c4dde707c4fd96f4cd0724ecc50198bd30000c4f012387eeef01058ad5398a030300890303030314aff29fb1f3028298fdf1cf12dcbeb5e9bd0fb5d6e2d8d1069eea91f8bf0de2a2f9909b04cbb6a8b0890723cad4019783030245000a6101030302000b3b0199b0bdb5a3749df3bcbf05f2ab89ad8d0593c9e6afe1048180c1b3af01dbedf7bacb49a4d2be99072f960fc103020089300006060103030600030306005ecf95f50104cfcc37e20303008916002f0101000100
      (by decide) ⟨297, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block126 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨313,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block125 (.nil))
      19 484 0x7bd6fbad0106f9a93dd20a00063f0101eeca9dbb0130d1a301a38d0303008910000867013bc2b4a49d0102d4b8fa03afc403030f00084c013c9cf0930106dfe33da70a000801d201058bffd2908713a6ccaa93f303fb8df8e1e901d9aac685ad08e6d0f287a348b8ecd78f07d5df98d985072f9eba01a29a30000e3d0118c5f5e8b133a69f9ba540d6b3f4df0190f7b08dbb019ea7c4e6f501b987ee99e901c6b882f3a30702cad59903ad942f0009019601073d01029e9c95a6fb01dde79af2f703e6dfa7c9b502a5c0b8ada904aeb8c583e703ee83cacfe301a4d6c3c5a10747c011ea030200893300090601055301060021a2f0d9010689823bd8030300890303030309b19ca5adb505aecbb9a7f90f98a6d0ca9b0390b48cb9e70cfa8fa3dc8908f7beb7d6cd12e199cef8ef072abf90019df745000a3c010303030349bad5e3f301eeeedeebcf699ba5dfbd01a8dcc5d6d123898ccabf01c8bd95d29b42e9dcc6890702a9b9f503a1ed03020089360006700102a0dc9cc28b03b5ad848bc703ffd5b7f0a502b7c982e3d90381f1b6c8b70496c29e91f304e0ead1f6d1073f8e118c2f000834011fe8c5e9d304ccd899d7af0499bfeaf6dd01e6add2b2f101b395a3d29f4ce4c690fb19cc97b0a9073d9c10f6030200890303063300220101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block127 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨313,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block126 (.nil))
      21 601 0x564010075c49af3f334a7b08ecf01eaed9ed6bd2796dea6d101dddccceebf019cbfe2899b02d385d0d1890773b4142c000902f7013ed3c6b364fff88f3ddc8cfd3bed9a9114c9aeff3af5e0db13d1f5c907019d9d18c722000601b401063f0106a8c4efd1c307cd80c8f5df129eaea78bed028dc1cff0c10cdeefae86cf0e83ab87aaeb04d6b982b8f9073c98a601abf43100063f01090199019bf185cad501c99df6909902d6c9daf2fb5ed0acc3c701ebfc91a6a90199a981ebed02a6d4e6cecf0703a5aa8a03c6ea30000a01980101d8e3e2c3cb01a7f5cad88702f1c6bbc6e501defbf4849903a8cce4f2f702f7decd87b37d9fc4ad91076b9914b82e000801990130d9c0c3010898c240980a000602840103ac8c9fd50139abd201a9ea0c000d028401d6b2d8c4c11ca1c9ddf53aada8cacf01eef3e1d6eb028cffc0c3c502c996fe9cf902e7a2dd89d3070391b1c003c1aa2f000a02830102f0cafcddc30380a2f0c5df03888eeab9ed03b796c5f2c103bf82bfe6cf03cedab3ceeb03d6c6adc2f907649113fa2f0008370101a9b5b296db02a0a2f7b0d702dbd9d9fdd501dab5f6f8c90295ecd9c5c7038cda9edfc303c89181acc1075fc413dc2f0008340103e3819dc4c3039bb9f7fcdf02f7d6a598ed01a180b4c1c17d9ce1ddcf35d5bc95eb11f1e9b1f9075aeb13a1030200890303060038f0dceb0107a2913ed903030089030302e2c89bed0132eef901a5f103035200063b010303030302e5b9aaf1f902a1fbac8e8d3c8a92fc9701f9f4ca90d31483b0fedd02d8e9e5daf172f8ccc8fb0702e488d503b6f3030200893700270101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block128 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨313,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block127 (.nil))
      19 337 0x110601057f010600029adcdd90b3019ce780b48f5dec9285fd5e9ef4b0911fa48681ff029bc2a1e4db01dcc7b3b6c907018bfc16ad2f000a01bb014fd8b0dd2bc0a5c119b49ff31ac8909f08bc8ad1528091b53ff48be70701b2ba19ad220006018f01071601d6b08eb70144a8a901b1bb0b000c01a301728eaaa19b0286a5d4b59701a4f9adaf95028acfb3cb8901a9a38cc58702bdbab6d98301dc8e8fd3810703de9aa403d5c331000a01a30101ebc6f4bcfb0283db8697f7028fe58f85b502d8a1c496a902e4abcd83e702fcbfdedee30388c9e7cca10701838715e20302008903030600030352aeb8f10101adf019970303008903034a00061601028fc3aea10142c88f01b0a703030e00063d01030303034da6b6f7dd01e98cd2dcc10189a8a7cef30281ac88fd9f01a1c7ddefd102bdadf9d4b501ddc9cec6e70703d1f8e903d2bc030200893900210101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block129 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨313,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block128 (.nil))
      22 417 0x638012fb0e9e7b30198c0cfaa8f43b7f2a0fd6bc683949116bda68aff7fcd8bcddb2ac4aec4c90701e1ff1a9a2a0007028f01076b013ef1e4bd0109f8b047fb030300890e00056f01c7dca2ab0148d3ac01beb30b000e6f013dc6d6febf01ade9aca18b50fdbbc2b177eb84ca951aff93ebbb018ba1e98e872eb5f8afad0704cce5d903f7e02d0006710108320106019e0138ece681010a89c046f3030300890e000701ba0195e48d870148a0f601bbcb0b000f01ba01ef9ca1e0ab019ea7b7d6e775ed82d28501b686eed5b9018dccb9d0d73cd7cfc793149d9ac2b10704cbf1cc03f0a72e000a01bb01018ca0a4b69b01c0d5a0809701daefdde5952ee08c928948fac9f7877dafc5c1830197ca83a6810701aebc17fa2d00062c01060003030bbfd1e149b9969535efe9af25c3facb11facde54ff492993caae5b30701bab71ab40302008903032c0008180104cb8d9ec301499a8d01b8f203030e00083e010303030301c9b496daf702aca3dd8ca301bfe0b1b4f901acb8e6e8fd3ff5bb91d301a2e581c2ff36a1d5ebd50704ab9da803e997030200893800230101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block130 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨313,1,true⟩],1449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 29 0x141e010c14010a04010000020007010103010300810500450101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block131 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨313,1,true⟩],1285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block130 (.nil))
      40 210 0xa01de012192da91c706c5adabb32a86bdd8a90b869e85ed2ec7aeb2e313fa81cccf06d3ab99c507038ec43fe529000c660112b8b3f9f913aff3e68d13ebd3dc9716d293a0d3178df396dd1885b382f118c192f8fb070383973fad29000831012ad4bff5ef19a5cac7fb10ce8ff1810e9c95a7a505c4dad0ab25f0cae2b71d99908bbd0702f7e63f9b030200892d000a3f0132d1ebffcd10a8989df132f0f1858333aefb8fef229a919f8133ce8095a522b996a4b70702dfa63dfb0302008900002f00080c010901010301004d0101000100
      (by decide) ⟨642, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block132 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨313,1,true⟩],1129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block131 (.nil))
      37 389 0x30320f9a7f3b920e28c85cd0bc3b69ad70afde2d19320859cce9d1fee80e0b10acfaaf5bb07048aa644c42b000a33010c9fbfb8e112b797c7952b8fcaf2af12bdc4d5cb2b95f880e50694c1c7991eecf4f2b30703fa9343e829000a330124a089eabb2aa0beefb717a982c9f529aaa1d8e916b2e5b3a71cb39ab8a309bbde92e10703eae343a52900063701096901abf0feb104e39b99a52bbdfcaedf05e3faffbb2cbedc94f51ff686afe919d1dbbda30703d1f242b9280008300108ffedb9f522cc89f8b901f9ccdfdb21a5d6e3a75399cac91a9fb6898d2785c4a8af0703cbe2428e28000a6a0106660111ecd0dbdd28f9bec8c11daa90b2f305f9c5c99f28d5e1cbd111b785a0b505e7d78ae70703b7a541bc29000831011380c2b88115b1cccfb52dfcd6bf8f06aaebbdab1ef5f5ad8521a6ffc4b90b8cffec930703afcf4194290006350105010103148ce2bc9f2dc1f0a9eb0aa7cfa0d126d290e9b503b7efe09b1cecfdcde729c7c4c4cd07039dce40b103020089000003033200470101000100
      (by decide) ⟨564, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block133 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨313,1,true⟩],999,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block132 (.nil))
      37 386 0x30311d2b0d7f10aea8fa8e51aa9c9d59f05f0e5c7fb15b09ff4b50ec7fec5a91e87b8f1e30705988348bf2b00093a010902830117c0e5c08f15bbccc79b7dc5eae121e4efc0850da6e8e3cb0ba1cfead71ddabdce9d0704eedc47b828000a330110c3f9e5b30fc594ab8f22ddfbc5fd1fe1cb97910bc9fec1ff0acb9987db1de480a2c90704e0d3478329000c019901048dd6e08513e8b7c58907d2bebbcb0edc8df2d702c694e99912a0f5ce9d068afcc4df0704c88b46b629000831012689e8eddf0ba8e5a9ab26d595c79127ebeef9f51abbad97db28b79bd3a71b86d9f18d0704bca845eb29000a33010fffc1dbed07c7d1e79103abd9ece312fddbe6cf0ee1e3eca106a9f3f7c5028dfbfd970704b68745d3290006370108010103ba88ccd51da5a2a29915a4c6f0fb0f8cf381c7078c97d0a920f7b1a5ed18f6d5f4cf07049d8944f32900063101030314b8c9d5eb17d2e2aaa7199feed4c522eeb8d1f924bbc4fc9727d5ddd0d329a2e9faf1070497a944db030200892f00490101000100
      (by decide) ⟨499, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block134 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨313,1,true⟩],861,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block133 (.nil))
      39 296 0x303030311c2978dc51dc3d4d8c902d5d6c68b05ebb2af970bec9194d917edcedfdd1deeadc59f0706d5a14de02d000c350102b69ba2db0ea8f9c4d714a2a8d5d516ef86ebc91ce8b5fcc707cfd7cec30dc986dfc10706cfbb4dbf29000635010633011fd692edc30d918fc9df14edebcfed219bd8c4c106f9f99acf16b3b1a6eb1e908dacf90706b5b54cba29000a33010ab4dcc4c702beff9ab30fe08df5a91ab6f0d6ed05a084d1e31fe2a287cf0acbb682c507069afd4bfa29000643011301010312ccf1aebf1c9cbcb18b0ebbe6b2b10699d0ba951dc9f1bbbb0288c5be8719b8e6bfad0705aef849922a0006310103030eb49ebacd1a8e8194f11ffaf2c2831ddac3f8ef23c7b5a68109f3c1a8a50fe0b2d5b70705a2d748f6030200892f004b0101000100
      (by decide) ⟨430, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block135 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨313,1,true⟩],741,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block134 (.nil))
      35 293 0x303030301bbb6faaf0bd68ef6bb10e3baf4c113a0bfa8e518adeba6eb06b5bfe2f70bc2ebe0fd0706bcaf54832d000a320112fdfb95bd1ad788f5a10293eccd93199f95ecbf5bf9c4b108b587a4950ca1ce94870706b8e953d82800103901168cc9c5bb0b96d8a6b714bbc0bef51199aeb1e91abe96caa70fc8a5aba318ed8dc3e10706c4bd528a29000a3b01086e010bb6fdf9a710cbca86931395f08cc903e7d4d38d06b1fad9c30bc6c6e6af0e90ecece50706d1a850a229000c35011cc09bb4f519b78397b908ae87acdb1e9b9e8ca70d92a2a1c90a898a848d1888edd1af0706ced34ffc29000839010701010317f8f0d2f31bc6bea6cf1dada590bd07fdd09bd109e4b785bf0db284d99b0f98ebc3890706d2c14ec8030200892e00430101000100
      (by decide) ⟨370, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block136 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨313,1,false⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block135 (.nil))
      35 316 0x3030bdd8b92e7108fe1add306bf87cb8913d78a9bcd0a86b0b9830eb986d3ef04e8acf1a50705c7ed5bd52b000e7001066a0113d394c49d0d88d2d38109e3b1dab30ee7d49edf0bc2b3a69104f7f1b4f501d2d0bca70705f2b959c829000a330112eea2d4c1018ef7edf511bcca82cf0ed998deeb05e9c3abc50da7c08cf904b7ead9d30705fccb58e103022b000c4e010bfea6c89b17d296889703c8c798950cd0cf888912bac6e887049aefd8830a84e7b881070692b457cc03022b000a170104f6c8ee970106a2b556bd03030d000637010501010316abfe97d507ebc2c9990ea9d6fdfb19e1ed82c704e39cffa911dfc5e8ed189dda9dcf0706a4bb55862a0008330103030dea82c0eb11f7d8b1a713fec3a9c504ce80eaf906d4ebe3970ae2c1d3d30ce9accbf10706b69c54da030200892f00430101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block137 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨313,1,false⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block136 (.nil))
      37 230 0xb06010601c901000303000003030f9693ed9506f4feb4d902e4b3d8bb12cad09f870eba85c2e90698f08aad0288a5ae8f0703f59c632f000b018c010dd7b4f4b101048a8062ba03030d00103b010fa0b6f5a113b3dd95d515bdb0a5ef0ca5f6bf8b0eafc9cfa512c2efefd914ccc2fff30704dbc45fee2900083c010b01010305f5dcedcd12d4e3d3f10286bcaf8311a5e689ef57bee5810db6c5cba513e688feb70705abf05d8029000835010303030306dbb0d1e31686bccaff128eddafcd11daecbba10de38d9fef05f3cee98b01fbefcdd90705b6b45cc6030200893100470101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block138 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨313,1,true⟩,⟨337,1,true⟩],937,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 115 0x210e010e3d01092f0108d30200060d01d20100050d01cb0100060d01ca0402000008bd020800055601bc040200000303008009001606010303030307000b20052b01042f0e223e23181818180110000000221e3f120f080c122e680c0606010e29000b11010303089b040106003f0101000100
      (by decide) ⟨468, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block139 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨313,1,true⟩,⟨337,1,true⟩],811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block138 (.nil))
      33 122 0x30302000c32010800000000050006120197040103000e58010b8502000b5801061b01053801052301b70100062301b6040203000810010513018d0100062501030307000a8106000508010a80040204000a1201051601d101000c1601010700810000030309bb04010000030300800303071500400101000100
      (by decide) ⟨405, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block140 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨313,1,true⟩,⟨337,1,true⟩],711,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block139 (.nil))
      28 166 0xa7201106c010e9b04078f0500054801078d0403000008100545272415292342181206010e000000420912390d1f5434050118190c2500091001080100066c010a2401f704078b0400062401fb01000e3801080000000400071401b50406db0400061401da04030000000003030d970406d5020100030306cb040317000f240109160101070081000003030c9304010000030300800303070003030303071b00340101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block141 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨313,1,true⟩,⟨337,1,true⟩],615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block140 (.nil))
      31 189 0x74701051b011a9302000559011a92040d9d05000518010d89020007019b01000000030317db040bf30a000541010bed04030400074101143b010c690105400113bd020005420113bc0409e1050005420109de0404000500060e010b3c0103030700151f11018c04120a2c11070d0d16010e140007450110df020005290110de0408bf050005290108af040400000303008003030700030308000107008100000fc302000003030fc20407e5020100030307e104042d00370101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block142 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨313,1,false⟩,⟨337,1,false⟩],523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block141 (.nil))
      30 158 0x303030315bec30700051e0115bec2040adfa907000541010adfa1030008280175e3020000030375e204090b0c30070a1f050a3810100d040e05010003033af104040023000932015a9f042d9305000532012d8f0200063201083401183a012b870415cf0500053a0115c30403000500050801071a018001001206010303070003050005140103031bcd040df102010003030de604031000370101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block143 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block129 (.cons rankEightThird11component_77Block137 (.nil)))
      30 222 0x1106010701fa01060601053a0182030377a36b9e070005090184b76b8104000509019e996ac60082030301e5f4609b008203030291fb4fbb008218000601bc01030302000f01011701aa0152bd80f7010a87b74aec030300890303030307c5bf89dfdb07c5adefa5d707c5a5a288d507c4f1d2dac907c4e985bdc707c4d7eb83c307c4cf9de6c10746b48201c6834300103f0101a6be838dfd01acb795d7e125d3f3fcd337bfabd9ff01c49bdffef101ca94f2c8d543b1d0edc70704cbe9d9048bf8030200893300080d0103030303060500160101000203000000000700
      (by decide) ⟨169, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block144 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],315,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block124 (.cons rankEightThird11component_77Block90 (.cons rankEightThird11component_77Block82 (.cons rankEightThird11component_77Block89 (.cons rankEightThird11component_77Block109 (.nil))))))
      27 58 0x80c01050100203b018203037cc56d9c0082030301a4e16cd3008212000b010113060103030303050500130101101201020302000f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block145 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨293,2,true⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 422 0x190cdede0af70f0ace9bb01ec949db2c1018cfbdacde502889fcb96eb01e8c28a9ff74dc0d8dffd07019ef01a8703020089029788aeb491018ff7a1808501d986c0c4ff5d82e4e6db01a69284abd51f80f6f7c9689096bcc307019aa819f4030200896300093c01b18dd9bf9301e3e7e2f2ef68e397a99d0280f1b3c4b10185ece7fadf01b8c6f1aebb3dc2a5e4e907018ae8199d2d000f01a1019fcc8fadd701fcdbb0a48302aba380df990287afc4bd9d02b5f794f8b357e596e9df0186ace7a4f5077ca718bd2d00066501018ac9acd3b901c8c9e3dfcd48b49ac8d70282b5bfed9301829ff6d69d01c0a0ade2b1408ae4cbbb0778af182c0005019f014dea8d9a8501dec5958b890184d2c9f1cb01f2a3c3a0d70198b0f8879902a98bfff89d01cf99b4dedf07749e18900302008932000901010301ccdcf5b1c701959bf39db379bbb293a902a6ec9e83ed028b8bdcf9e301d3cadae5cf01b7ea99dbc50769d817c903020089018db093e4f36bced0cbcf0287e292cabd01a2bdc8fed102bed18afdbf029cefc7e49b5efac2cc8907679817ae03020089030303036800590101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block146 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨293,2,true⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block145 (.nil))
      47 414 0x601990154e0daf5df22adc682ab6faacfd19101a4beb987f5258e9ac5db01bf88ade3a73fd88fa18d0702a7aa1eb52b0006320155c3c7d6cb609fd9958701ceeee0b1e51cc197f299018b909f8ef70195ecb0cdb331f9baef91070292ad1dfb2c00063201718d85f29750a5f0dec33ff2a694d901b693b8bedd01a5dfedf4f30184f8d8e19f74c58e97b50702838e1dc42c00086f010701d201dfa6a6bb73c89390b736b2a1b3f5019dd897cee960c2a5f2a701d1ab92dca3019495a0ffe10701df951cac2b0006350101d7b0b1b2bd3bf7fdb6a101dcbade909301e6cfb7cbbf0198f39dcdb101ebd9e4a995019dfdcaab870701d9b91c952f0008670101dff6d6d7b501ed93d5a7f976be82ba9b019e94feabe727bfabbe8934dcaa8ecd01b8cefbccef0701c4d01bbb2d000632012ca1f0f8a1429ddadad501cdca8c96ef0ee0d0a88b019a8d81e4a501b088ebc6d93ad8a3ecf30701bba81b9003020089300005010103028592e3ebd948fea5a0ed71b797b0b75786a1a3f37fbf93b3bd01d0b0f7d2d101f8e9e9e29b0701a6951ac00302008931005b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block147 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],295,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block144 (.cons rankEightThird11component_77Block143 (.cons rankEightThird11component_77Block142 (.nil))))
      20 263 0x303020006040105000203040006040105010005500106000303060000003cf1afef07d6fdfb14ec838114a5e5a521baeaab3be4f4b748f9f9bd0701a4b01de42a000d018a01d987f1ad0140cdf301d0c2030300890000110008720101dee794a2b96af9b8d8cd01ada5c8d3d74aa2b1b693018ccec1b19d18e0e5e7b15b8cf5e2bb0704b2cdf104a7d903020089320010790123fda8f53fd1cdb924fdc2db26fdf6a70ca9ebc927fe908d0daa85af0701a5e21dc203020089032700054d010303030305e986f8bce506bfc6f0eae90de0e0c5ceeb01f8acfdbef70999c6d2a2f909f086cad0fd03a5acee9aff0742b5d101ced40302008939000e100102030200170101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block148 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨283,1,false⟩],641,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 445 0x30302000b3d0182c7cab89101a3e4ee928501b4b3bffeff02988bab8cdb02a8d9fcf9d502c9f7a0d3c902dac5f2c0c307349610a82e000e01dd010184c09d9699039ce9fdf5ad01b8eebdf1f702a1caffa9b33dcfbfa5fd02d5f9a0859171fde081db0731d710822d000801a2013ddb9c91015dbc169503030b00084301049f9af4c10123e49a019b970c000a43011cbcb9c7018f9febb336ccc8a96aece5ed1299c2e30184fcf4cf2ca9d1c5075ba115fc2300064e010000030301fd88cbb50122f7fa0199e510000a7c0105ccf8d8a6a903b68894d1fd02aacff2e7e701eefdc88ce363c5a6a2cd04d5d482f0a103ca9be1868b072dc70fcb2e00087d010303030306005e82ecab4ac58ae7018be2a68551a981b90192c69cd77f88bb932aadbeb10704d8f439ae2a00064b0102c5c2e8d70120eeac0197e30c000673010571019fb5cef9f903dda4c4ce8d03fc9bffb89705b5e8e0b4d305d4e09b9edd0692cf90f2f106b1c6cbdcfb0728f70f87030200890303060043bcaddd44efc2c145c98cf349e2cb9f4abc95d14befaab54cc8f4e70704bafe38d10302008905ddda80d1011f9cf60195eb030300890000000003030673002e0101000100
      (by decide) ⟨320, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block149 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨283,1,false⟩],579,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block148 (.nil))
      20 477 0x489ea8b93894cd2d597dd019298af858704b3baca958330ddbaacad01bbe8ee87810281aec7f4ab0745e611fd2d000833017ad68ae1a102afa0c9efd55fb4ddd9ef28f283cb8b03ada8aeefa50dd0d6c3d903928781e7f30743db11e6030200892f000f060105450106002bc2e19b73f4d5971388db956799c38906adc9874edfbd8372f8b781076df817822300066901051601c28ddfb1012a8b8d01a1920b000c01900101e890f59fd70102a6cde103aaac030310000801b00101b3fcccd6b104f7b7beb9a501d3d9a880df029392ded5bb03f4f097c6f502b2efb9ffe90494ccf2f1a3073cc3118d2f00062b0106005083a8f32ba5bccf5c8c9abd749dfdd11ed9b3bf0180a6ef9b2ae2a5890705e99b3cce2500067d0103bce1e5bf0128e0c301a0ae0c000e7d01c2bdd48374a3bef29f2193ffc1ad02f685dd9c8102a2f69deb8f7cd79f89ab29c7dfd8b907029da3d703a8a32c000a0180017dd9e3b77faeeee3018099b4b9018598d6bd0186839c930187d8a7bf0188c2ed950705cfd23c8403020089030301d981be930127adbe019eea03033b00063d0103030303029ab4f2b88702dfc2c3e3f301ac8dd3b9e902fbb6c7bdad01c881d793a3028d8fa8bf8f59dab89585070293beb403a49c030200893900270101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block150 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨283,1,false⟩],523,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block149 (.nil))
      18 500 0x30b791a9010884de41f80a0006400102d89bc99f0138a19401aeba0303008910000901f601aeb191d0d9010389e88e03cdc903030f00084d015d88b9df0107d7cc40ea0a0008018d010ab3fdb5f9a311e4e88a98bf01b3aea4e48d03bbff91fde10794b4bc8daf0ec59f90accb129dd4babc990735e59a01abc431000e018d0101d696cbacf501ece8b8c7b901f891af94db02bc86f6e4a702c7afedb1c902de81dacc8d02e9aad199af0702f8c4b603c5ea32000a4d0152b0c4e10107bbac40bd0a000601d40103031192f4d1ab9d05caf7a0e681148da18ffbb305dbd1c5e3df149dfbb4f99108d5fe84b3f502f1ffac91a707349fb601aacb33000e3e010282da9d8ecb02d8888fca8701c99bc1a7e5569e89da9902bab8cab7f71cdfadf3b30280f9eed1910702eddbfb03c3ab30000901ca01083d01e7ecd6d4d902bc84cec5ed03f2f1a491b70488fabf8af301a6a5e1b0bd0493ff8cc7d101b1aaaeed9b074f8a12df03020089320009060105480106006ea1b1830106dbb13ee303030089030301edd1a3b702fea0bee303c6c88cb90299c1e0bd02e1e9ae9303f2b8c9bf04bae09795072effdb01a68c3c00083d01030303030381a4c2a6816ee3d8cdb501a99af1c18f0180b6ebb7ab01baee84ab8502afdcb692b902ea93cf86930702c8fe8303b7b9030200893900210101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block151 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨283,1,false⟩],463,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block150 (.nil))
      19 556 0x3032a8eb4cd0109d38d468a0c000601c4010601c201eaf1d903c68baced03849bcab704d7f0f9f304968197bd0392a1d2d102d0b1f09b0744f38101b9b528000e3f01588dc697ef01a892a7d1fb01d094d8af8101868c90dda501ae8ec1baab01fe93a2f4b702a695d3d1bd070483ab9603eac931000901a0010703c30102be9dc99a817ef7e9cdb51fa4f9e78f01ebe7f1bdab018c9581d78502d289ada8b901f2b6bdc293077fd216842d000a019b014593c4c50109c1a444aa0a00061401030304c9a0d9e30142c98001b4e50e000c01b7016494aeb59701e896e5bbc302aa9880fed921b1ba91dd63b2d5d4f301e7b58cdb9f02a9b6a89eb50703d1ff8603deaa2f000a01ba0101cbc1d6edc9018f899cd29d70ecffc4c702d4bab588c302b69e97faed01f9e5dddfc101dbc9c0d1eb0776c715bf2e000a01ed013eab85fd619ec7e13cc2dcd338f289ff14969ef13789e0d512adf5c70701a5d519c1220006018c01071601e196f697013fb5d901b2cd03030d00053e010501a90102cc8b92c9fb02b3fbe4e4f702a7f48df2b501dfc684c3a901d3beadd0e701bbaeffebe301afa7a8f9a10703bbf7f003d8c5030200893600067401058dfacdf101f2e1d6b4e5019382cc819f01d9fe99fb02cf8ce4b4b5018fcecfcda92fefc599e3076ee014fe2c000835010194fdfde0f92dc4dc9b8d01d5c3c0c19702d6cec681d34796c095dd03979488e1f10187dc82f5fb0769d414de030200890303060003030303063a00220101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block152 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨283,1,true⟩,⟨457,1,true⟩],721,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 119 0x64b01010700810400050d01f30401000007e907000615010d7e0107d30200060d01d20402000007c9020800052001c8040203000f20010b4e010303079b0401060006270110060103030200051501ef0100061501ee01000c150106e9020005080106e804020000030300800303070d00420101000100
      (by decide) ⟨360, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block153 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨283,1,true⟩,⟨457,1,true⟩],621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block152 (.nil))
      28 174 0x303080010195f0939621e060c11110f0c11000901c1010a950200055b010a9404058d0201000303058a0404000003031200090e010e4501093701052501a5040100001b19330a230602220618550b0c080401101600076401098102000508010980040204000c2e01030307002f015b0c01233608041206070c00001300071801051b01cf040103000a1b0103030800000008a5080005080108a404020000030300800303070d00340101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block154 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨283,1,true⟩,⟨457,1,true⟩],543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block153 (.nil))
      27 156 0x303080300053f010107008104000601b7010eed02000539010eec0407b9050005390107b602000639011a3b01080100057d010c01000658010cca0406a9050005390106a502000b390105310110060103030200051f01e90100061f01e80405bd020500052a01b40404000003030080030307000acb02000003030aca040d071a30081839050110220f0c050100030305a504042d00330101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block155 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨283,1,true⟩,⟨457,1,true⟩],459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block154 (.nil))
      29 185 0xa260106018c01288304140400064c0114810403000500065c010d230119f7020005230119f6040c04000676010cfb02000f23010016a5030005530116a4040b9305000553010b9204040005000b080100800200060601030307030005180117051112074d2c010d23760218010e00000012000525010b470111d5020005270111d40408ff050005270108ea04040005000504010303080300091e010fb902000003030fb80407df020100030307dc040415002d0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block156 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨283,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block151 (.cons rankEightThird11component_77Block155 (.nil)))
      21 375 0x29f1cde9b90dcee6e7cd02a9b086acd701d4c7d1a79301c6b69de69d01aa93b6e4b1019c8283a3bb0701c0fc19982e000801b40157ede5c70109d9a249bf0303008903030397b782f10143f0f101c2b90303008920000a3e0138cb98b4ed01c4aee4f491028aa0cb93e3728dfbd1cf01b7ffe1f1a12684d3f0c56bf6ba90970704bbd2c60482bb2e000b01c101120601056e010600018391c2b3c101a2b0cdd0f501b280939fcf028fddb4f7eb029facfac6c502becc85e3f902ce9bcbb2d307019ae717c132000801b00103032696caef4cd090fb5fecf4810cdceea51ff9d1ab46b397b759cffabd0701aed21ad42400060184010a410107bfd8cfd8bf0f97c2fd9b8b0287ed9390b10893e19aec950bffd6b1cdbb02dbf5dea48706c7eaf585ad07459fdf01bad0030200893500084601030303030400063a0101a8819be4d902afadc0b7ed0abfccafb73880b3f6f37bd6c6a0bd028382eaf3d102c6d8fd9d9b070190f916f2030200890303063400200101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block157 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨283,1,true⟩],1561,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 302 0x6680106c690da913194f8888510fdb5beff25ebff88db05d4bcbfd530a3a3edc9108be1a4c30702aca83cf829000a33010ac9c1bff71984e995a320a2bcfff915c7bdaffd1ce5919ad32ba0b8efff32be8cdad50702a5cc3ccc29000c3b010635012c9783daef31eb9dd0fb34d5aacc810edd819ea511c78e99ab179ba88fb71a85b58abd07029cd03c9329000c0199013687a3d7f30adaacffcf118cadcbbd37b8b192d105d9b9eebf12bdbb869b18efbbd289070290b53bbe29000831012fbb8ed1a50fb29e9fa937d8de86ab0fe984f0b7388fc4d7b91886d4a5bd08829c8cbf07028ee33bb129000a330131b1fcb5df0eecf7a1ab19ecf0df9123a7d1c1f52ea7caffdb0be2c5eba716e2bfa98d070289d43ba30302008900002f0005010103000003030500470101000100
      (by decide) ⟨780, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block158 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨283,1,true⟩],1433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block157 (.nil))
      37 389 0x601ca010fb8e6b5ad0efcac8ed1279fc8dba325ea99e78f0d8ac2f3e10cce88cd8524f1a599d70702e5c33fd429000a0195011fe5a189a722afefd69323d596fcc92bb582e38d2cdaaa89c32fa4f8d6af30ca9ffce50702e28c3f28000902b30117e7c7a2b926cbaed8cd2dfda2b3d728f1e4f69330a3d8d19d0dd0cca7b11582c082bb0702dde23fb329000831011eefc2b9e50bc48881e901eeaae5eb2bc1e3bdf721ec86a1f90ec0cbe9fd04eaeecdff0702d8c93f9229000e370119fdcf83eb18808a80a7309de1d6c52aa592cbf91089f5f2970e8cb0eed326aa88c4f10702d1d53ee12900063901090101032be1aebfa1298fa6e7d527e6a2fbef1ff08bf58b1ec78889a51bf580b1d91acbfcc5f30702bde13df22a00083001309680f58d11e6e4a1b102cf95f7c31087aafcaf6fdcd2c116e3b5bee507cbe794f70702ba893dd32800083101168db9978703a4898ef32eaca6dae92aad8c92ad20f8b48ea30e8f84868f04daac82850702b8863dc3030200890000030303033300470101000100
      (by decide) ⟨716, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block159 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨283,1,true⟩],1261,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block158 (.nil))
      39 301 0x30303030cdefce2a529acdaa4a921fe9185ab2191c9cbb719e380acb90b85edeebd03d7a4cfbf0703c9ba43db2d000c3b01073501c1c4abdd05b9cee0c110bf8c9af326cd8cb99f05bfd9b3d11bcad4a8b526d091e2e70703b8e4438b28000c66011b9ed3b2e32b8ca3efff06a29b9ecd098a9be6a111818484ef20eed4c28b28e5bce0d90703ac9c42d029000831012c8eb2aa95229fcd95d91da89acbbb2cd6dc8e8727dfa9c3e91df0c4afad18f991e58f07039fd142bd29000837010635010983aae8bf2aacb1f38b0c9c83a8b112cdb4a89523a1f7edbb15e68ce88726bad0adad070384c4419529000634010501010360d3d5f51effdbc4b91681e5fbdb10a997c7a707aba1fec925caa9ed8d1cccb4a4af0702f1d640990302008900000303030333004b0101000100
      (by decide) ⟨630, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block160 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨283,1,true⟩],1117,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block159 (.nil))
      36 430 0x3031c91d7c3970bad93b1c315f1a7d0d909b0c7ebdd13f4dc8af3039097f99f0dd4ac98b50704d6b648ba2b0008310114858ed8a919c3c18ffd1ca2daabe706d784f2e309b69e8ecd0ef4d0c6a111d3e9e28b0704d08848a129000831011e938583a319d7aa9abf17b9bce68d0a86acabe107e8bef7af03ace48ecb018ef6da990704c1d5488929000a33010fed9b9cdb01f6eda6d72284c3dbd51faaa7a9c918af90aec70ab8e2b8c303bdcbbdc10704afe747a829000a33011ba3bfc99908c596fead26ecf0b8f716a8e4b8b30cf9d092fd21f295a89118c38182db07049ee646e229000e670119dda990cb24fed0d48701f6b685e523daacd099529281f70bf3b9c5b311c48da791070483a345f0280008310111c192b8f713bdd4f2a32982adb6f905eb8692fd1bafded7d31daca190ff09e48b85d50703fcc045c42900063901090101030d9b8d83ef03bf89bdfb13cbbfa38120aca3e1a506c3eab6ab26dcd680b70cf49cd5bd0703e5ee44ed2a00083101159ff3d0bb29cea9edb71ed18da3f5078ad19ae926b6a481a710bbeaeea305becea4e10703ddaf44c203020089000003033100450101000100
      (by decide) ⟨558, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block161 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨283,1,true⟩],993,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block160 (.nil))
      35 349 0x3032085a8a1bf0ee3f6a08b06939d9fb115f8dbbb950da882babb1debbac987159ae1c8ad0705aace4cd92b000a330114fd81898b02d5fca6c71bdba4a5a506ff80add92084a8acb70ddda3c9f304c9e198d10705acb64c9e2900063d01087001066a0110e7ee86f51baea1e9b920d1bbdadb1d89ec82a722ad85f3c909d8ced68d0efbe8c7af0705a8f94b90290006350106330105ef83cec103d6f5cff514b2a4a0cf0de9faa4eb1ec5a8f5c51cad9af6f909b9dea7d30705a1964ad929000c01990116a2e4c2a701c3f2b39309a2ef93c913bff0868d1b9eece6c306bffad7af0e9ef7b7e5070586814a88290008310108a785cae51a96a586e9238df4e4eb0f85fb98f717fdcaf6f90581feb2fd0df9ce90ff0704f8fd49b929000a330123e8eccb9f1d928394eb07a498b1d118a4c89eb502b6ddbb9b20e4e094e70af6f5b1cd0704f28849a00302008900002f00050101030100430101000100
      (by decide) ⟨496, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block162 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨283,1,true⟩],861,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block161 (.nil))
      38 213 0x601b2011cba12e00082030300000a0008340112f9ce9ff94ff5948d15b1f0ae971aa2b4cad3118dc884dd1cdad6d8f113c5ea92fb070593c351bf28000c350115ded28df10dfbbb9ee50a89efe79f11bf93b9fb0dcdc882b505eab193a901f8e5dbe307059d8850b429000c350101ece1ecdd1eb597d5c11d8ffea9f315b0e6a49f148bccf8d111c19aa1b5109c80f5e707059f974ff12900084501130101031dfc98b7851785b7d08913ca879ccb20b0cee7d71cf59eb49915febdcd9d12c38d99df0705ab844cf6030200892e00490101000100
      (by decide) ⟨430, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block163 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨283,1,true⟩],741,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block162 (.nil))
      35 236 0x568019fdab3d505cc9acd9913bfed99fb018ac8e6c70efe9bb3a911aadbcced05e3c999cf0704c0e358af28000a33010d9fbdcb8f01e3daee9b15dacecfe10cfc8bc985079e9a9acb15b79ccdd70fd9ab9f9d0704c8ab5882290010018a0114e0ccaddb0104e0d956a903030d00083a01086d0105e1edb4fd17c189eae104bdf1c5d301f5f9e6ff0ae5c881f151fdf7d509c1cc92c70704f9ec54b528000c3501109bc491f707c8e0efa3039faf9df905b3ec85fd018abab4d314c4bde1ff109b8c90d50704fcaa548d03022b00061b01070101030b8cc0a5930105828b52d0030300891000430101000100
      (by decide) ⟨370, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block164 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨283,1,false⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block163 (.nil))
      36 300 0x60401087001066a0115b08cb9af0bc8df81bb06d588a5c11688c69de51194efc1eb07adc289f702b9ebadfd0703c2bc5e9829000a33010ecae3e9fb07ad94a4f703deacc2b504eea1a3a9019fb9c0e710eacdabe30d9be5c9a10703dab75dac29000e6c0114aa85d4b90b9f8c92cd12b581a1d70ecaf8bc9315e0edcb9d0cd5f489b113ebe998bb0703f6da5c902900083501053701b499d49f11fafcf1eb0c9bfcb8d101e6ddf1b5148cc1c89b08cec0d5e702efc09ccd070492965af9280008370105010103058a978c9715e8988ec311e0e6a7d912a1a08edd0e99eea7f3068b8ada9f0283d8f3b50704afa759b92a0008330103031583b3c1a903ff90acfd0880b192e707819195e30b82b1fbcd1384f3c7a1178694ad8b0704b481598a030200892f00450101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block165 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨283,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block156 (.nil))
      22 410 0x40f5b6ed0108fbe44edb0a000601d90103030cdb85a4bef902e081a2bf8d0bb3acdbdf9708e3fbca9fd303e6b9c99fdd07bca381bff102bee180bffb073ee2bc01d0a1330010420101dfdb86b8cf01d183b0b9db01c9d7c5baa1019dd0c3bdc50196a4d8be8b0187cd82bf970180a197bfdd0704a18bc204a78132000e01fe010a3c0101ad8b92dcc101e6b79edff50186cfe3f2cf39d9869eeb01d2eccd8fc5139dd7b4f901acb19ea5d30701f9f91bc72e000679010601000749012e91e88f0109c3f84bd703030089030304adb5a4e90142dbc901c89e0303008920000a1d013c8ddcc9df0104b2bc800491e403030f000e730106001af489bf2ad4e08b32c58bb108fc839510ecaebb20cd858728bdb0ad0701abb91c970302008903032a000841010e97becebd8f0de2c3c0d49b05fc8698f9e104dd94efbf850c8ed789b0cb0bd9dbfbc7d703f39ed3ed9d0743b9e701c5a331000c4001030303030282e68dd3e9028fef83e1bd018bcc9488a701b2e6f6b1a32ec486d88d3bccfce5e101ccf8e2cccb0704b8e1c50489fa030200893800250101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block166 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨283,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block165 (.cons rankEightThird11component_77Block164 (.nil)))
      39 60 0x1206010303030306000600060601052f01820303738c67c407000c110101e7af57b3008207000b010103000003030500470101000203000000000700
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block167 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨283,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block166 (.nil))
      17 216 0x30303030600030306090008190113d90bea008203030189f20e8e00820f000a01b00107360186b4b88503a6bded8903b6c2c7cb0496dee6d704a6e3c19904c6ecf69d04d6f1d0df0737fe8701dba5030200892d000a740101b6af9df1990103feea9804c49a0e001473014295ccd301089c84529203030089030303032bacbbb2c703ffe2ffa0b305e9fea197a904a4d3ca84ed068eeeebfbe309e3a5afe9cf0bcdc0d1e0c50739c49f01d9aa030244000a1d01030303031ebdb2a7e3010483e9bc04bf820303008915000a0c01020302000d0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_77Block168 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],285,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block147 (.cons rankEightThird11component_77Block146 (.nil)))
      29 234 0x203020306050007370101aaffd6eb02d0dfabc707a7c4c3e50390f8e69907e7ddfeb70185d2f7b305dcb88fd10703d9ed22a0290008370102030303060006c28b93990697aac3ad0681fa9bb70581d8abf304eca883fd04c1c7b49104ac978c9b0703a5bf21a72f0008310105e3bccea303a89ea69f06b5fbf8cd07dafacda10291fed2ef08adb9f7cb02e4bdfd99070392872181030200890203000031000901010327d0dcc0dd01bbdc8589c148e885a5f3018b96d6f09f18a2d78cd101acadffd5b539b9fff1e70702d7ba1fd10302008903033300181c0119010105040102030500000000000800
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_77Block169 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_77Block168 (.cons rankEightThird11component_77Block167 (.nil)))
      17 177 0x384a4e3a905a4b4d9fd06b4bcd5a705efccaae306ffd4a68d01fac48ea1038acc89cb07049d942483030200890203003000060e01051001060401060002030303060003030600000043ade0db010799d3559e030300891c000501010332b3c90fe00082080008410103030303018397e3b8c901aedfcf9d9d01c4c3c58fc772ccdafdc30188b0d0efed01b3f8bcd4c101c9dcb2c6eb0703df918704d4d30302008939000a0c0102030200110101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
end

theorem rankEightThird11component_77_closed : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThird11component_77Block169

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  change rawFangClosedBelow [(3, 3, true), (7, 2, false), (11, 1, true), (19, 1, false)] 283 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankEightThird11component_77_closed
