import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
  private theorem rankEightThird13component_46Block0 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 144 0x6018a0106010007018a0106010005018a010600139aeba128febdcb0203ecb722f603031200061e010ef5d3950dc6ad9b0ae7e1a709b8bbad0403d1d322d91600082a011bf7aee309c9b7bf1be8f98d1bcc8de12debcfaf1bbdd88b2ddd99d90703b68221fa0302008926001901010508010203050001030081030900050601020305000203008108000d0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block1 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 197 0x3c0e4d90159d60e8a0303008921a8d1ba870fadd2c3e91af8beb1ad08fdbfbb8f0404f3dc25a027000a7f012488e3b51baacbc70204da81258f0e00072c010508010203060001030081030306000203020306000edfe7af15ebf8b50203f78c23a620000853010fbe878d089dfde30af08dff03d084d50443fb0da0030200892ce39be0db34d7a891d50ef6b3f5c916eac0a6c30403dbde23890302008937000620012ecca7c50fc48d970203bfc022a90303008900000000020300811a001b0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block2 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 228 0x178591d71be2f7830892c49916abf49d02dbc1b307b9a6df1fe7bef5075dd20eab030200890303049202ef0082148ed79901058fc125f7370008220106620104e9038504000662010fb4b795010581cf25d403030c0008720122abbaf71ab6c2fd0204e7ab25c30e00072c0105080102030600010300810303060002030203060027dbf6f50d9ed2a70204829e23d720000846010303038c02e80082030300001e8f95ce992389b0a3f72cfde5cfb331f880a5910403e6a323ba030200892a00061f0110ebed87179086ad0203c9b522d903030089000000000203061900240101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block3 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨263,1,false⟩],277,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 187 0x7f593e70160bf0ec603030089030304b302f7008203030303051a00080101055b010dd6e2ed01059591269d030300890e0008018a010acd98c9015aca0eb30303008926edc7f734d78da33bcbeff922fdc1fd29f2a4d337dbe9ff3ed0ccd50704fa87268c03023100083f010103008102030600030303030600020f000531010cace2cd010491f0249c030300890e000619010000000007ba96b90143aa0da8030300891100061001030302030600020300810a00250101000100
      (by decide) ⟨138, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block4 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨257,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 199 0x70101030502000901c501068db8df015cd80ec80303008920869fc118ed9af536a697cf20db89eb3e9486c536fb81f912a980d3070588ee26c52f000a5101010300810400067301030306000205000567010facbab506d9d2cb058ee8e70c96e6ed044dbb0dec0302008914fbe1dcb305b2fe92fd17ad95ae9107e4b1e4db04049ea024d2030200893700050101052a0100000a96abd10bcdb1ff0ebbbedb0ff2c5890403e2aa23d1030200890000000003030203060003030000020300812e00250101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block5 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],259,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block2 (.cons rankEightThird13component_46Block1 (.cons rankEightThird13component_46Block0 (.cons rankEightThird13component_46Block3 (.nil)))))
      24 183 0x201000501840105cad08508fdf7cb01ee9ad705a1c29d0464860edb03020089030304e002fc008210d8b5cb0105bcb026f703032d0011018c01053f01050006dec0f70154e30df7030300892185b3fde91f8be2a2a71b98beeba3199eed8fe10404d1b824ed29000a4b0101030081020306000303030306000203020306000bf4ce830103eff82385030320000623010303000000000d83e2d90691970ab2c4d30fc8deb10403b991228a030200891f002d0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block6 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨241,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 239 0x701b4010501ac01030306000203020306001fcdf4b5238eaca90ee1b5fb19a2ddd704f5e7a908b69f9d20a3cdbf0752cd0ea60302008976e6f0aee303ff8291ff0fd494a0cd55d380f8a161a89386ef78d2b7a48b0184a7c9b2d90704c2a025eb5900062f01066a0103e5038900820303000001d2d3b3e720afa1b689469be6cd1fa2e9e8ef0404a2e725cd03020089270006590114bbddd925fdd6b3020482ad24e603031000062501010300810203060002aea9e703d3b3a9069dc6ad07c2cfef0443d70dca0302008900000000030306000a85dcc30103c4df23d1030300890000020300813d00250101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block7 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨241,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block6 (.nil))
      16 420 0x9d6eae30173ed0fcd030300891ab8f0f4cf07d4ecf6a108e8a5d1c51cdfe2ab97042ad709bc030200890ea4dc9d0eb2d1f30ecebd9f0edcb2f50406aafe29a44000084e0130e9fe970ab997d901b5bae8dd018f8a829f0402babb19da180006650125a2e3dbc136c8f9d2b501cdbb8ecf35bffcf3ab44beafc511ead4a6b91abddfa1f30711999f448128000c018e0102030000030303030600259380d31085d6af18d1dddd25f4d0f1089b9f9f19b3adfb21ffb5a9076d980faf2b00067a01068303970082159492dd0105fca828d5030312000a41011bb5a9e11697d0db0269a60f9a03030f00054b01bc0391008203030df8d7dc9f308bf1aad104d2f2c9b526e68c97e70405e18e289d21000e019c0106bec8f506c29acb06c9bdf706cd8fcd0467880f8c0302008903030598038d008218eaf2c319f189ed1bfdb8c11d83cfeb0405d1be27f837000c57010303059903a900821382f582a71c82b1f6a906abd1d68d0fab8eca8f0462ec0f852100062a01030304de038b0082030316c485bdd136e2f8bdbf07c1acbf9b27e09fbf890405b3f827e60302008928001d0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block8 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],243,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block5 (.cons rankEightThird13component_46Block4 (.nil)))
      18 442 0x2d8e58cfb16ac9cc7f772f784a907b9b497fd0adcd2e1e70503afef1de4030200890e86b9889502b49693e904d7bdd887099e8ce0c30bc1b4a4e105039ccd1db941000602bb0137a0a0cee31b8b88ed9d30f9b9d4d143baffbaf10b90cff7e53d9498c0df30c6caccbb14b1b2eaf52a9fe3d2a90e8acbf0e30a0384ee1d81030200894dc4fe90e916a4afc0af47ce9af6ab42d1a0ccf32485c7d7b73cdabdb2b530ecf6fdb949c1ecd8b72af693e2fb43cb89bdf90a02f7821cd80302008911c78eb4b3138db7f8970eee80ebd906af92d2dd028fdbc69f0502ef891cbe030200891c9bdeda872e989c9ec93eeefb9d2b8fcebead4f88c9c7b10fb2dedfc329cba7ce9f3bc7e592e10deeb7efb51feaf5b3f70a02e0841cb10302008902030103008101dc001c01a801030305000303030313e4baa50105f8bf27fd030300891600050801010081000000000203030306000bddcba304cba58d03f4c3e10ab088cb0466b10ef1030200890303058303830082030302e402b9008203030539000938010cb9c6d10162df0edc03030089030304d102fd0082178189af1596f58111c2cca50fd8b7f70405b39c26fa030200892f001d0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block9 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨239,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 195 0x303059f03ac008208000601b00104eb038d00820e95d9970105b9dd270f00056c010801a6010103008104000601860103030600020500057a010be88fdb05f8b6d508e7c5c902f7ecc30453a60eae0302008925d1b5b1fd22acaea8d31be2a095ff18bd998cd50404c78b26803300093701053d0100000db6cee1014a8c0dfb03030089149fecdfdf0582bab59116ec8bbff507ced995a7040486d424fa030200892d00061c0103030203000708010303060003030000020300810c00270101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block10 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨239,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block9 (.nil))
      14 161 0x30303030400055f0109018e010cedefdaff10e595b3f104a4cff3d5089bf5ccc70411abd544a603021c000a64010203000002030303060006beba8d0c8a8ac30acd83af03c4abe5046e8c0fb70302008903030698039a00820303030305003100092b01e584ff016a970fa203030089030305cd0393008218a5aaf90105e7a428b21e000c1a01030303031bb5a7b50105d7c3288d030300891200190101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block11 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],235,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block8 (.cons rankEightThird13component_46Block7 (.cons rankEightThird13component_46Block10 (.nil))))
      13 540 0x6b5ca9b010188d010af030300890488b1f2e71ec4d1fb890d8b90ebcd04aeb0a3ef0432ab09f7030200890fdcade519aeafeb0f8bd8b718dddabd0407bcb62ba7410008410101d3c08aef01bdc3d0810191cadaa57bce9fb70402f2ed1afb1900067a0110dea5ca890fa3f4b8870caf9294830af4e182810414a48047ac1a000c01960103beffcad4bf7183d2acb10194ffee9c950486f882b48704018dfc8201bce21f001003930107b985a0bd10aacbb9d10a92f78eff14e3aec69b0ecbda9bc90503db9e1ef11f0007019e0105160117ffd3ad0106d7fa29f703030c000a26010bfc90daf902c2cebd9703fedaf3d30ef4a9c7f1041293a7458b1a000d01f70193028d008203030608001502980138a8deeffd17c680a8bb1bc9afbf9f3be4a8f5bf3fe7d88ca31f84f9c4e12b8f87898d0aaca8c1cb0eafd7d8af3395e5b6d50a03d7a51ee13800066601060002e3cead03c0e3d304fb8e9f05d8a3c50479a10fe403020089249594c2a9078dfc83e718d5acb2e321b984caa1042cd609ca030200891bccddf30106d0ed29e103034400064d011ac8c1a12fc8d5af59c8fdcb6ec991d90402c9921a800302008903033b9ecfb2c72bcefdeb9304fff0a7e913dfc590ed2adf818ce31b8fafc5af328eebc1a50712808344e64500083101030303030291028b008204dffba1ffd101dcd09d89bf01cad3e0d59b04bc82a99789047e809901b685030200892d00080a01020302000f0101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block12 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨229,1,false⟩],293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 271 0x701af010501a7010303060002030203060005afe9d1099fb9b520988edf01e5a39b18ddf8c51ccdc8a909c4c2e30756f70ed603020089030303ec038100820dc4e1d7b702bcd3bdb934ebf3c4bd29e3e5aabf0404e0c626e9510008320106018901049e039b00820303000023b2ffa0ab1bc48dd2850be6aab5b903f7b8e7930404bfba26c90302260008018a0123b5c2950be7968702049da725e00e0008580101030081020306000de38eeb03e8acc50ef893b904fdb19304479d0df7030200892fa8b787ed0f9fa5c0e3308ddaaacf1084c8e3c50403f2cc24ef03023d000a15010990efd10144880de80900081a01030306000ba6c9e924cbf1a30203b98b23ed0303008916002d0101000100
      (by decide) ⟨146, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block13 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨229,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block12 (.nil))
      13 388 0x303030306000c9ff6ef048ad2a50272f40fe20303008902b6d9928b1babd5a3c727e693aca567c8b0d90da286b9b7269782caf332d1c0d3d1072aaa09c9030200890f8a8bd112a5e4bf18dd969b1bf8ef890406a4ae29dc580008660105bbc8d1f301dac1b9cf05c1ede9bd05ceb898d103ddf4ccbf05d4ddb09b03e499e4890702b7f219fd2900066601029f029a00821fde87aba516d9869ae91296c5d2cb31cf82e8f72d8cc2a0d92487c1909d1fc580c7ff071187a344de2f0006590107570103000007b3afa504f6d6f916a4f4eb0eeeebe7209d89d91de0b1ad09f5bb8f076ee80fcc24000601830106b903a3008203030995cbef830790e5d6ad038799a5810182b38cab040687de29a2030224000871010201008100000000030305da03c000820303000003030688039e0082030302d902b70082030306270009440117a6baeb0e9c84a709d6e98514b7bad90ff29fb706e7e8f302a2cdd10768830fb703020089030305b9039c00821b96d5850105d89928e9030300893b00190101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block14 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨229,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block13 (.nil))
      20 452 0x18f7d186a5048cceccd11adedfc1e31eacfcb8df34ff8dadf120948af49d36e69be9af0746ed0bf60302008902032e0005038901000297b29904a0ce9708b386930abca291047fcf109803020089049b9a83a51f9fa4e2ab0db1fdbcb704bba9e9bd042f8209ea33000701c401bc02d5008205000801be011ba5d8bd48afb79301a2c2f4bf01cfccd3950402dab21ad618000601980116e0c8918b0f85ece8870b98bf93c52ecfede0992ae2c08bd72387e4e2d31f9ab78e910712f8e146ca29000a01f001078da297ad07a591e8d107b189d1a307f8d8c58f0884d0ade1089cbfff8508a8b7e7d7070184cdac01badf03022d000c01d60104abffb70179f610800303008910d0ec97f321b0a7f3bd1e89bbe2d10a8393f69b042cf509db0302008903030303060000003200052401b50201ce0648126105140710100d0308060102100502b30203000002ad02010000030302a70243025829312601a0340c1f01010c0502a5370010640106330117908f81dd06d7f4fb813983a8bfb307dadaab9f3a868defd129cdf3e8f521b1e6e5c707128ccc45e303022b00061b01030306a4d1f29304f181efb1027ed89501b8cd030300891700060801020302000d0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block15 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],229,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block11 (.cons rankEightThird13component_46Block14 (.nil)))
      12 481 0x303020306000203060007b79a8f010195e110e5030300891d9de19bab07efa8c7852085d4feb90ad79caa930437960a9831000625010303060300057b0101a090a9934cfc969d7cde9cb129ca89bb040396be1bd517000602830128d1e7b6e517e38ec2c92ccfc2acab34caf897b70eefebb9b938c8d38cfd12edc6aeff07169db3499829000a028901030301d8ebe1dca303d1fed09d8d02a7a483dee104a0b6f29fcb04019bcde601c1d322001002a60117e5a4891bbb93bd1da68b9707f78c8309e283dd0db7f3910fa2eaeb07018ecc10dc030200893d95a8fff546ebf5d0b9198ba385db368f88f7a708aeb6acc9128582fd8d49bca298af0734c40a93030200891482dfef12edc6c110c393e50fadfab70407e6972c9f68000865017cdaf1cd0481fdaab10380e8c1830281b7d4af0180a2eb810485c5a3e50384b0bab7070383861bc603020089030302fa02ad008206c3c0e6db019cc0d2973990c18fd5299bc0d28926c880c7e721a180b3a31ecdc0a981071595ae48f15d00084901080801030302cd029e00820490b0a282fd4baadb88e106dcd6e9c7d30bf5a3f8d0ff029ef2a397f10ec1cac095d504eb98eadcc707019495c701c0ec030200893d00080a01020302000501010710010303020305000203050900060101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block16 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨223,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 234 0x203060006ffc1f8c509a7cd9e9b0df7e3e9c7109fef8f9d0463810db61d0006019001000002030007160109c1c4ef0104e3ac22cf030300890e0006040106000303030314baf8cfd50ed3989ac914c5bdb3c70bdfa8808311d1cd99810503ecd220d3030200890ef5bcb6f730fa94c312ffde99ad0e93c88df10bddbd88930503db8e20a54700064e010890ccc8d112eafb8aa509efeea88b0db8d393a704bdc6b18d0503bdfe1ff90302008902030303020304f082c0fb05bdf9bd8f11bbddb0f911d5daafd505f1f3bac70502f4db1eb00302008903030103008152003d0101050401030305000400
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block17 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨211,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 461 0x5ee86970adda3c30d94f2991be2ca9d1e9a98f32389b69f25c184f5075ead0fa4030200891da9f7a113c981d50ed8c6ef3abeab8b35cdf0a52becfad926fcbff3070594bb28b84700067c010501b301f288ab08eb8b8505d3e6990acce8f304599c0f9814000602d70104a2039c0082030308000802dd0111baebbd28d3d1e11fe3c59313bbf8ff0acbecb121e4d2d518f4c6870753f60eee03020089298ce2eb3fcfefa74af1b5c5419a84f94cbbcb9715de81d320ffc7f10704cbbe27aa0302490008028a0101030081020306000ab2eee5014da60ec20303008909e7f2c8db16c4a697d503a2d0edc90fff84bcc304049d9026b42f000c3f010c92addf069affd108f3859502fbd7870449ef0eb20302008912fc81b9f92882b5c09724d28c90d30c9baedaf10404858e268a03023500060192010303060029b6dfd106dbb9c50c86b9bf2c88b99b048293950ed89389148393830744b10e8e0302008907cae2d7b70bdba9d2e354d8d0c0b9618aa5b2bd1c9dc5c09320ae8cbbbf69abb3a9950703dedc25ac0302008900000af5a2f52bbbceb90dcee2bb1381e1c723a4f7a915dba18d25feb6ef0703cfc725860302008903030db5b3af0103b7ed24c703030089018e002f0101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block18 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨211,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block17 (.nil))
      13 489 0x19d9e1c305b1b1bf0cafbcad13ffb7e11afdc2cf06d592cb0dd39db90778a3109f0302008937e6d4ab97638fcfcdc3439b80a0d95a83d88bdd3a8f88def365b884819f45c3b4d4b5072ca709ee4d000651012e9ef49eb529b3dc919b1fddabf6e71af293e9cd0406c9f52afe1a000a600103d2bf8b9f058bacdeeb3a88d5d104e4d1d0b513adc79b01cc9b9ae702a8d284cd0702c6ba1ae227000654013599f7899911aad4b1ad35aff699f735dbf4bbb323e4a38fbd35f1f3cc9123faa2a09b0711ed9a46ea29001001860109e2ddf706a7f5990afe96bd07c3addf0475dc1091150006320108c303c10082030302f702c40082030f000701f6015692a8c30fbcf6ed6a808ac123aad8eb0402bfc41aca1600066001118d81f1952cc6ff9b991fa5c4a5fb05d9d5fb872eb58e9aa913f298afed06d0ddbacf0711bce046a929000c53010203000010c6e3cd07ced3b114d49c831cef8cef06f1b48120fcc5a50afeecb70770f3108903020089030307ae03bf008213c2819b1ca88d9510adc9c91993d5c3040696a82ac4030200894b000855010ba7a1d9ff33e8fdd18131ecbcd3d52288b4e8f5208bf3ebc948cdcfe2cb42d88ceac71899eff699169daef8ed3edf8aefef0a02cad91c940302008902030600010300810303060002030203064d00160101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block19 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨211,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block18 (.nil))
      15 666 0x1284bed723cc9da921f5dab914c1c3b912eb80c924b2df9b1faf96cb0c90f5890abab2991c8290eb0a049aa620f02e00063f0106000303060006a6fcbf09cf83b105d1c3b508f9caa704018ac010ef030200891dfbd59ae30ff8c1cecd1584ddb2a10781c9e68b0433830a9e3900062c0103e202e30082030306000a000501d001c5b5d78b6ab4b1a50188c1f8d92dc0d2f30402f7f81be517000601cf0121b39eb88d1ab9fdfaf131fbe7a6c31d9085eeef34d1ef9ac12dd8cedda50f9dc4f4b70714c7ce49c429000c01cf0102c502a200820ccce0d99b03c3ddabd7950499caf38903bbaa95f18304018ff5a701c2c624001001cb0106c0cfa909f180e705e4cce30994fea1040184a910d60302008912f4f2bdc50edaf5be8b06a6fbbf97028cfebfdd0430e00a8f0302008911c1fae701079ea52c8f030343000701e201c8cdc8dd0ba985f342ef989f5ed2a1b50402e7961bbc16000601f40111859bcecb14c1dd9ac7319eb7cae505d7899a9922b3e3cab725f0a596b30cd08cb2910713d29c48d82900062c0106340101f888d7e7cd03eeb4eded8302b4e5bcb7ef04ab91d2bda5040189bfc501c0a820000668010801e2010501c00103060016ff9ca912ecace3027cdb10b6030300891788aaaeed13d2f9b69111f8a0f9e307d88e8fcf05fdb5d3a102c884dac56dac9e97072df909fc0302008914dabfd71d9eda9910e0b3dd19a4ce9f0406e8fe2bbb550008600101f0d0cfc502b0b082c902d09fdc8b048fbdf59704afadced904ef8d81dd058efcdb9f0702d2c01b880302008903032db5bc89e316d99186ff0baafbc5cd338fe0e6a127e1cba4ef1185a0a28b05d78ae0d90712c1c347cd03025a00061c01030303a3f7bccd069dddeeef020181cadb01bdba03030089180006080102030200130101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block20 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨211,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block19 (.nil))
      11 455 0x303020306000203060003dfd689010198b511bf03030089028aada7cd169697ed8358e4b7ef14e4cefda50438930acf30000602a30103030600000006000651016def8aa529cd8dab66b2fbb72290febd0403b9941ce9160006310103030be08ef58329ffb99f9f03929b9fed27f3a78a810186898acf1fa5b3b4eb2eb588c9f9071890914ca02b000b01f901c2add09503c8dca3d903cbf3cdbb03deffc88703e296f1e903e8c5c5ad03ebdcef8f0701a8f0f901c9df030200892e000a028a0114b585b71ad9ebfd02019ae111b5030300894598b9d59311bebecdef54f3e2de9d1788939cb15abdb7acdf26e3bca5bb0cf6bee1e90739820ac9030200891ca7fbe91ccb9fa71d91e6a31db589e10408bbab2e8b54000a01a6010188a49bbb01ccc390b701eed2caf503bbafa9e903ddbee4a704a1ddd9a304c3ed93e10703a4891cd903020089030329f1e1f1dd2dd6edba8114caf9d3f31ffa9cacdf06eea8c6d10ad3b48ef527c4b3bda70716fcbf4bf758000844010303030302fc02ae00820eb7c9b6b2cb08c29fecee870ceca1d8d3e509d5d29d96990dffd488fbf7088aaabfb7b30cb4acab9d910701a0e7bc01c8f3030200894000080a01020302000b0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block21 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block16 (.cons rankEightThird13component_46Block15 (.nil)))
      34 522 0x2f9dded0b514ae9ad91edce4b8a333e7fec0b71ca3a6a5c923a784a8a50be2ac8db7075fc60d98270008540110cbd9eb19cd9bf1020580f222cb030300891399b2ed1abcb9c70204ebce22930303008928c9dfbeb11eacc8cbb5199dfd91f733bceeccab2eaea392ed24918c9ff11f82c0e6b30754a40ced4c000602b40100000dcd8b9518cdd6ff0204a9a121aa0303008903d2d4ebcb04b9f4d19f019bc6f9990efc9dbf850bddefe6ff0504908220f80302008965acaaa50c95bfbfd90794fe88d711edc98ab30ced87d3b10503f8bb20c703020089030319a7a5d093338dbfe2ad26dc9ad0a103cfcaf681379bff9ab51184bff68f2beea9f6ab05d6ead28539a39ef6b9138bdfd2930a03dbb720890302008926cfdcc3c121b4c19ddf16fe8ad29b04fd8399f33bf8f9f2a736dddeccc517babae9f9129f9fc49707e8e8f8d302cdcdd2f10a03cac11fdd03020089158ebaefbb0c9ac2cfaf0eb49eeef112e7d7adf51581b3cdb70503c0e51fc00302008922d2ea8ae73ba39cb6c929dcfffcdd22f99ed0dd11b38296f12a83b4c2d33897e0a6bf0e8191c0f13fa1f698b5158ba7b2e70a03aeb41fb1030200890203030302030a84adb6d51e96f988bb46bc90ac8717be94c1ff3fe3abe5cb0a87d382e93988f4b98503ad9bd6a32bd2b2f9ef3fe4fecbd50a02e7d81dec030200890103008102f8003501010504010203050300080101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block22 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨199,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 286 0x119b99f912cec1d30258fe0fa7030300892b9ddfcf0eb4cac50204eef428bf0303008923000601fa0101030081020306000da4e29104ab82ff0db6cedb04bcefc90451fb0ef90302008919c3d5f710edcff91ac0cdfd11eac7ff0404bde127c637000c32010303048f03b200820303000021b6e1dfed19fff6d8e30b92a0cacf03dbb5c3c50404a4a6279b2600065a0100000303060019e4f1a50e84fba91dc99eab2591f8b709eddfb928f6a5bd0dd28cbf0748c10ec4030200890be3e8dd836d92dacf9f1883d888ad30c3b6df81619aefd88f3ce3a68aab6dbadf83b90703fbcb26ba03020089000022f4f2f10bd1d0fb0203ebc126930303008903030da4a98d0142d00e9d0303008900000303030301030081018500310101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block23 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨199,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block22 (.nil))
      17 532 0xac995c30ad3c6ed0ae8a9c10af2daeb047ce910ce1500051d01a88ca0f711e294cef90cbfccb2fd1af9d4e0ff042dfe0a8a1800062b01038e02ce00820303060900050184016ae897ff0a959ef123cdb2d5019dd8bfc70402d2e71baf17000601d0012e8bccd5f932c9feec8d01f3adda970faec49cd311cddda7dd168c8fbdf118aba8c8fb0712c3d148b42900083501030305d8f0c7cf02fbcac4db059ea9eba104a99cb2c506cbfbd98b03eed5d6970691b4fcdd070181d9b901bfca0302008931000a01a3010eeb8c8904f984830277da10c60d000601f1010a8703dd00820fe5adf719b5aff90f8ed8bd18dedabf0406c5fc2be61c000864017eb5c0a503c2add2a904e4a9dbab0286b6b9b703a8b2c2b957bce8bd01f9b8f1bf0702c4f61ba227000601e70102bb02b000821ff4c0b58317b4cbb99f1394d0fbad2ccadca58128aae1e78f1feaecebab1bcaf2adb90711e2c048932f000d0191010300003eebd6e4cb22b3f5d7f537eafeeca946d6b1b4890de6ef9add3fd5d9bbe731d4a9cba3159cc8becd2ad3d1d3810e9bf0c6ab0a02ded21cff030200890203060001030081030306000203020306000ac9e08b1bf0e1d90264850fde03036000054701d803b9008211e1e293b505e1b7b39b36a09eade72a9ff3cdcd0405bca5291e00052101082b0102c4c5e704db9d890988cbcd0b9fa2ef045ecd0fd2030200890303058603b50082030323001f0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block24 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨199,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block23 (.nil))
      13 705 0x303078803f700820309000505d10107d1a1dfa917dbacd4e717f087dfe307fad7f5a10433d80ab6030200891d0005018c01057b012da9bea101abe29cef0f8dea8b018dc6c8d90402fcea1ca518000601be01049182f2e712cdede5d319eca39f8912acf9dacd19cbaf948328889a86ef2fa6cfc0a50714e9ea4aec2900062b0106330144c5ceead102d1dc80b6bf01ec93ccce9b03f9a9fe9a89040191e4e901c6841f001002b5010303030306001fa5f9c51beac0c90aa3b28b1fc3eb970dfcdcd90ac1a3dd18ccf99f0701849d10f5030200894ccf83a2f13dcda5b7e504d38aa29f3ac0c9a0fb01c6ae8bb555b7a8e0a91cbd8dcae30730db0aa2540006530121afdbf6e305b7c7facd29f49dfaa10dfc89fe8b04079dd02ce01a00066801056601b187f1a903fdc79cfd04a3e6f2e70190ada5e301b6ccfbcd02838ca7a102a9abfd8b0702e6f51bef280007029a01e302b7008225d2c5999f03e3d5a1eb0ca792b4d10cc69788b51589d49b9b2690cec0e72ed48bd3cd0713d0b549de2e000b029a01bb02a60082030302ba02a600820f99f4bbb0d9068ac6c5ebed01c2efcb89b70588d1bebaf340fac3d8bd06ebc2b893d102a3ebbdb19b070189b2f501c38b3e000601d1010a01f1011fbffcdf08eec8eb0ddbf7d10abffef50fadaddb19888ba71df5ba8d077fc310dd0302008935d9e893e356f6bd9cff34ffecb5cd33cbf4f9a111d5a491ef32f1f99b8b10fba8b3d9072efd0a930302008918b686d10106fcd72ca203035d000766018b8afa8b0380bcbfc702fb95a2a502dba9f2d902d682d5b702cbb49af302c68cfdd10702da921bc803020089030302d302b3008218d997b8cd04889ffbf1139ad9ac83089ddd92ef17b096c38102df9f86a511f1d8b6b70712f78048f703025f00062201030302ae02a3008206c2bcfa8304ccb5ee81020184c18601c0fb030300891e00060801020302000f0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block25 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨199,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block24 (.nil))
      11 488 0x30306fc048d00820ba5ef80fb0bf1f0cef50d89f3eae90dd5f5b8e30401869411f8220008500153b4adf18f548b998c9b54b6ced9e156bb90ab8556e6c5f8cb57bdb193d757e8e6e19d0737ff0af1280006028d0128fcf58d9d2a90e989b32cb8d181df2dccc4fdf50408a7f22fba1a00085301064f0102b993a6df68b18cf50203bdb31dc6030300891300053801f902cf008205c8c58ce126d899b19504aa99a6af01edc1d9cb12b5abebe54f95f39911978085b30718ade74e982d000b01f401ab02bc008204d48ad0af06b39bfae50201aac0d701ceef030300891b000a02850134d9fca4af119b9581db1c9bb9c08124dde496c52fde88d4eb0c9fa1b297179fc5f0bd0751c40ce5030200890203002f000504010303060005c6c8cb09f099a508c2d99902ebc8b3040192ed11af0302008939abd79f11dc92add114ffaf82b506ffe580e704368d0ac53600062b01048002ed008203030609000501800101a5948de753fe848979e18ecd28cb84ef04038ece1ccf03020089030319b782eed131f9e88fc524e0a5d1bf08bd80fa9b2e99a8d99513e6a3dd8906cce19f830715e6a74bdb46000831010303030302e602af008202be888cbeb703c7ebc089b96a82d9bfbd01f3e68d8abf040198cc9201c8aa030200892d00080a01020302000b0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block26 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨199,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block25 (.nil))
      16 522 0x7bff7f5f707c1effcd907c5e08a9d07c7d890ff0474f90eb319000737010504010303060001c7fededf169eddfbab20ca8dc9d142d4f4f50aee84c39b1fc4e3dfe729f093ae8d076ff00e92030200890203000033000802990104f8a1ef089685fb09e4f88113bea4a5158d96ab18aafab719f9ecbd070193f812b303020089299f98e2b30aadc2fc8f4ec4dda0fd45bfe186913686f692ff1795a0acdb07dcb5b9c90736c00b954e000601f2012bdd9881c90dbebde6c72dae87a8c30f8fad8dc104088bc930d81a000538010901d60103030387efc9db03ecb2c7d707ba98d502b58392c902e7a4d1c703cbe7cfc303fe898ec10703f8fa1ea82a000a390105ae02dc00822bf0f3dafd25b0e2c8e12290d9ffd30ed0a6c8ff0bb09dfff104f08cedd501d084a4c7071bced6509b2f000a01bb0104a702c700820485c9d4d3069986a6f10201c1a6db01d49c18000e01b5010303020306000203060003f0c0bd010195f712810303008905d9c8cad11b879c96bf0bcc9eae9b03eedfba8904379e0af70302008903030303060000003d000652016db18b8940b2958701a0c8b98373c9c3810403d3e11dd61700063101030321c384dcbf0293db958b25b1f0ceb12d8fc8b2951db7f3cebb30feb4a48721a6dfc0ad0719caad4ec203022d00061c01030306b787b3b104c8ced6bb0201b388be01cfde03030089180006080102030200130101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block27 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block21 (.cons rankEightThird13component_46Block20 (.cons rankEightThird13component_46Block26 (.nil))))
      15 563 0x13dac9e912ceddbd1288e7a70ee5a2a30e9fac8d0d93bfe10ccdc9cb07018e90139503020089030333b7059e008216a0f8a70107e2f132dc38000f02e301e293ca9d02e58b9d8101aff2e4b34bb198df0383c1a4911990b2f502d1a0bea70704bccd1fca26000a390108df02f40082139383d8cb1fb38fd48725c395d1e517adcfa7991dbdd5a4f729dde1a0b32fede79e91071fa89e53c82f00064201056f019f02dc008203036dd9b2cd8d07b5f38e99b104d798d1dfc324c8bbc4af09cbbcd3cac1048e87dad6e501afad9e9cf70701db99d401dd8b37001402e10105b1e19dfb09c4ffda8501e5f5dfa905f9949bb3046ea60dfe030200890203002000050401030306001c95b7dd13b6bc9b0205e2cf24ac03030089020306000203060009f4b0b30cd2af8f0e81aebd169baad117caa9ff1aa8a8db1bd7a889070197fc11ef030200895389a9e3a708b1ccbc930faeeff6c9399ec4d58d409be88fc34e96af84af5593d2bee50737fe0aec03020089138ad6fd0108a7e82fa403030089000001800008680101bcfe9daf01f584b9bb029187c7c103b99a9be503d59da9eb048da3c5f704a9a6d3fd0703dc9e1db829000a330120c4b48dc929dad3dcdd13a7a9fa872eea88e7c318b6df84ed21ccfed4810b99d4f1ab071a85d34df329000844010303030303db02b800820bfef9feecff01bfa7ced1cb0395f5a0dbf10d9dc78d99d50187a78af3fb04b4c2af88c7068b908192ed0701b6a7c501ce8d030200894000080a0102030200110101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block28 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨193,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 413 0x1ce296871ba3f6b31ac4e6c9168a87cd15aaf7e313ecd88f138dc8a5075be00fc52100074f01fa03b8008201bc9e90f1239b84bc9f1a859be8fb3be48294a9040582a3298f0302008923000802d601010300810203060007fef0f70aca92d902d4fafd05a09cdf0454c10f9703020089030304a503ab0082030300002d000823010bc1edc50150e10f860303008919d7d8e30104b5ab27e8030300890000000003030600030303f703b00082119b8b858324a3e6d5ad219adafd810b88f3d4ab044ae20ee14400062f012e96ece09527ab95c3d923f5a9f5bb0fb2a4a0870bfcb8d1e90590e1b5ad01daf5e78f07048bae2786290008560103e703ac0082078fa29db921bab8eab702afe0df931cdaf7ac910448b30ed21f00062f0145cfb3b0cf0fabacefdb36938bc2a1179abbe5c53e829ab88b07de93f7972ec5f2c9dd0703fae526de03020089000003030d95fafd0103e0f0269d0303008903031992a5e72686f6f32cc19fb926a9dbed2ce484b30ce39ecf139dc7950703c28425c6030200890ba7ded30103b4ea25ae03030089010300817900350101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block29 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨193,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block28 (.nil))
      16 504 0x30306e303ee0082030300000bffbeadc10d81e1cfcf0f86a893eb1088cbb5f9042fb50a9e2500062c01039a02d300820303060900056c0158fbaef901bb88d6d701ab8d98d33984b2f10402ddab1be51800067a012897eaacaf2d9ade9efb2fdc9898a10db2ce8ee50ff488888b14f6fbfad717b8b5f3fd07138dae49c329000801bf01030304a2c790a103e391ec8b020185ddc701c2c50303008918000a01a5011b8e97971194aba31c9adc991eb3e69d09b3c9b31fc0ab9f0ac08eb5077bb710e721000645010cc903f0008219adc6f90106e0832cbc10000801f10101f380a38304caefdd9f75e3a7ad03fcadc38127a18d8f02ff90c7ab04ab88a4b90702cf831bd80302008903031fd9be9e951ceac4d1b902d9f4fabb2bbfadf5c711aede9ec90ebfe4d1ed25e1badc8f0712a99b49a2030258000a01c001020300002898d6a88d29a5c1cae32bbf98908f3d8cccbaef3fa6a3809b40b38ea2f1478091f2f5488cfd95cb4aa6d3daf74bb3befdcd0a02e9c51db903020089020306000103008103030600020302030600030305b603d4008209edfcfbd52381faf5cb0f80ebc4d70580a3ec9d0467930ffd03020089000039b3f59b1391a7890205d2882aa40187000a2d010acdb0d106f5ccef0bc1a5fb07e9c2990461c50ff00302008911f2c8bf0105aae62a820303008927001d0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block30 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨193,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block29 (.nil))
      13 754 0x99f85cb08a5b2a506b28bd905b8b8b3040190d511b70302008906a0c4ea9f19c784e2d1028aeca3b515b1ac9be70435a60aca03020089119d918d13fbdac319b8edaf1c97b6e50407f4d72e904d000841012cc883ef010388d61cdd03030089030318dc8ad19106b687ad852ed5abbc9f2995c7b19b2082c5df950ddcc2bb8904c9c0e9830715bcda4c8039000b029901b7a099b703b98794e303b9fad2b903bfafc4bd03c0a3829303c289fdbf03c2fdbb95070196a8f901c98b030200892e000802aa010601de0106001284bce318bad9ff1bd5e8cd109f9fa113baadef19f0cb8b1d8bd9d9070188ab1196030200894789f39b9715bbc4c9c32ccfe8e8d957d2cb93dd0eeff8a2f33d98c0e19f54ace580b507329d0ab650000653011bf5afeeb529cfafa79b189e97c1e725f896facd0407bab32db91a000a01a60101dbfdb89f03e2ffa1eb02b3c3ccd103e2cff5b502b394a09b04ba9689e7038adab4cd0702f2891ca629000601d10108d780849926bf8ea98d1cda82caf713ade1f79309c8d698fd27b0e4bdf11dcbd8dfdb07149ec24aef29000d02a401ca02ad00820a8cf5c5f3ef05ea8abb9dfb0b97fa9d93810dae83cbd1a503dda8df86ab0eb988a2f0b704e8adb6a5bd07018dd5d401c68c370010029d011eb38de902d3f0fd149499f71f86a9c31196db8d14e7b5d106f7e79b070183be102100057f0120f983f3b56187cf95f9508c82a49b4cac99ffe73bb0cd8e8919b9b3aacd08bde6b8ef0730b80aa8280006530104989fb5ef218f99ab8101b2dfe7a51ea9d9dcb7040798b82cf91a00066201056001b4cc9fcd02c5b7c8f1028ded9dc304b3edecef03fca3c1c1038d8eeae502d5c4bfb70702e4f31bfe03020089030307cce89fbb21f58a9cd716b088aad502c4a2dfe928b1c6cf8711a7c2eb8305e2c0f9810713c2aa4a875700083d010303030302c480ecfcbd0e8993d680a10c97a39886936c80a4a9bf0ea383cba7b10abfa2cfb39508cdb291b987070188d0aa01c3f8030200893900080a01020302000f0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block31 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨193,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block30 (.nil))
      12 424 0xafe979503d4dd8702019791129b0303008910eb9dcae924bca08ebd03ceb8cfa73ec1c09aa31dd3d8db8d31a4db9ee110b6f3dfcb0737d70b390005028d0118c09fb30108a1f730980a000c01dc0168bfd8a10388bda1950287ad9aaf22eac88b03c3f897e501c1d88a9940c883b30703cb9f1e8126000801cd0116bbe485a730b4a4be930bfe9ef9a928b5bac2cd03ffb4fde31df7f5b6cf2af495d38507198ede4fb229000a01cc0106938fdfc904b3aa86c30201afe79601d288030314000c01e5010ce285e710c2d7a90204ccc022af03030089120007040100030306e904840082030a000501bf010a8199a9d90b93edb6b70db995cff30ecbe9dcd10437e40ada0302008919a3af830108a3fb2ed50303008900002d000651012aa0efd101b7ec95ff4ee59bdb1aa1dec904039b801d871700063001030305a7c1e9f714fea3bd830490c1b5f901e2c0cdfd22a784a8934bc099ff219083f4950716bd864cf12a00083501030302d18b9e8105d1ee91b503cee8b18f05caa2d7ab03c79cf78506c7ffeab904c4fa8a9307019dabae01cbb5030200893100060801020302000b0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block32 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨193,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block31 (.nil))
      16 538 0x6cacfcc90c89efaaef0596c2808b01dcebaad90478cb0ecf030200890203001f000504010303060012949cb3108bb38d0206a7c026810303008916000802b6010b90a68906cc8fad11a7a69703dae2830eb5f8ed09f1e29114ccf8fb070191ca12d703020089309dded3e55092a5dde937c58eb7eb4693edfff72dc6d6d9f94dbb9de3fd34ee86bdff0735d10bab4e0006029b011082d2d6ff02c0f493f114a2cde4d506e0efa1c70407fb8931b81a000537010b01ff0101df83d0fd03cb96a1e13a8cf2d301f7b28dbf02edbbb5f152bbaf9501c8c4d7c7070488d31ee427000a33012b879cbaab1685bcbae70bc4ccbb852fa3f7fef924e387ff970fe1a7ffd305a0b7fff1071cbcc751b9030200892d000801990104d802cf00820b97f4ecf9ed02fac8e98d910bc29d98cee30c96edeff8cf088897ee82a10cc1969bcdc508b2c099d7970701c7a7f501d7bf38000678010a01c501030302030600020306000386af8303b083ad0483ac8104ad80ab0401929312a50302008916e5ec91b7028789b6b91180b7a0bd18bd8e95bf0435ec0b8d0302008903030303060000004900062301030329e884bf01acfbd8b14a90b89518dae8870403e2a71e9119000a330124dad4a7b914a5cdd38d0c8b8aa8f70c9e9c8d930483d8e2fd2580f7eff11ce6b4c5db071ab0934fdd03022b00061c010303059d85fed706b8f6a29d0201b8d18501d2f803030089180006080102030200130101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block33 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨191,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 210 0x30304f003c90082030300000303059003bd008207f48dbc8f39a091cae102d1af948533fdb3a2d70405898029ab030200893200050101050e010201000e0c01057201050000000303060008ad86fd01f6f3d302e4acff0a87f9d5044bc60eeb0302008914a19790eb22e4d7a9c515839bdaf923c6dbf3d3040490ec27a03b00062d0109b7878f0149940edb0303008906dad584b11db29998df1f9fb881bb0ab592d5e90404808d26f80302008900002d00050101030bfadbb10103c6df25df030300890303010300811500350101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block34 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨191,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block33 (.nil))
      14 233 0x30306c803ef00820303000019f1d790e5098fbcfeeb08d0c7daf718f3ecc8fd042df90aa00302008929000a01c6010501010302bf021b26314d7040200f1120100906020e0502bd020318000a010108018f0137c0e1eb0d81b1c0c505c9deadf901edf4e4d30412c1e249d3030200891d0008750102030000018ac7aacd0ee48adaa108dba1c2ef15d0ecb28b0fc8839ad90502eda91dcc030200890203062a00053d01060002030203060005adcdcb09aea8e505d7ab9909d886b304689d10880302008940f29fe515d0dff70205d9d02ac1030300893300060b0103030303050500180101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block35 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨191,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block34 (.nil))
      13 411 0x3030303060002b0ddf5010189e211a20303008912cdaabfe90afa87dca71ba6a695a313d383b1e10432e00abd0302008914e8c0b30107c4b22dd73b000801ba0158c4fae10188b098af1dc1d3cb4dacf1990402f5f91cb917000601b9010c96dfe3a735d19ac909bee8d98d0e83b4b8af0414b9d34ba119000c02a70104e0a489ff9103d98deba9ff01cae1adffdb43cb8faac904018f93c501c7901f001001c00102bbd0a707d5c1c907dcb88d02c9bdaf040184ef118a0302008910ac9cb9cb0cdba4ace505b9b4939901e8bc86b30430f90aae030200891282adc90107a2892d970303430006430128d9e1b364d4a9fd0dc8cb9149c393db0402e8d21c91030200890303030342f597a9e504abaef7e5eb0bfca2b8ddf70fe4dc9999fd0413dcbf4ab83b00062c01096601b188caf4c35dc2c1e8ed02bda98dd1c169e384c5eb04018a87ba01c4fb1d00053c010b4c01070101030500030008260108d5f1ccb10c96bdc8df02f1fb99bb06b2c795e90413a6fc49f403020089000000000303030302ba02a900820303062f00070901020302000f0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block36 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨191,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block35 (.nil))
      12 180 0x20d1e0e30e8af3b10de398e10ba5c3e10afde9911d9cfbf31ca5ec8309defed109b7a4811bd6b6e30a04d2d522c60302008932000604010601000a5201073e01064601030305b691c5c902b491eac70cd5ecdcc309d3ed81c10416db964da41c000d4c018302b9008205000e460103030200063201050002000826010fe2c5e9af0ca1fdb5c105a0eccde501e0a499f70415d9be4cb30302008900000000220005010103060200070901020302000d0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block37 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨191,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block36 (.nil))
      12 236 0x3030203060002030609000510010877010b2e0105240102fbf1edc705f6faeca90bed8ce9ed0ee895e8cf041ad3c050921a0008018c01050101030602000b01ad010485ea8b010192bb12a7030300890eed9fe4970295b4ffd904f9dff6dd14b5f5d29f0435fa0b8e0302008903030303053000050101051f01ac98e99f0de5e3d139b2f8b54f99c2e70403d0871e951600062201030301dcfad0d908caeb89b70680f1d2f30ceee28bd10419b0b34fe71c00082b0103030303019999f584ef04ad92b8928101eee3aaaca54fcbe3b9b70401b1d2e701d394030200892700080a01020302000b0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block38 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨191,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block37 (.nil))
      14 347 0x5b7c6a103acdcef0789b28b04fec8d904018da013c816000601df01319a05d0008206001001d70151a3b4b53f9bc59b1b8be6e70983f7cd0404d4cb209e16000b01d90187a7c59b0120d08f55a603030c000a01e80121caa3c8a550f794ffab01afd0f7edb701defde9a4bd0401e4b0ec01e1d61e000c01e901052f01056201030100062d01000ac899d58706c5cd82e90dc7b298ad09c4e5c68f0474c80eb803020089020300210005040102030600030306cf04a60082030d000501a60111d9c7f39b0ae5c1fd9517dedbd18910ead5db830436990bb30302008903030303050000002500084801019ef2f68342bfefad34fbd2810183eabbab04048e8d1ef918000a240109d2b3da9505d8acb3bb0e89f88e870a8ff0e7ad041ce2dc51f01a00082b0103030303038baa93f79345ce97c09d03e8c9fad2b101a2edfe9bbb0401c9b38701d8cf030200892700080a01020302000f0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block39 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block27 (.cons rankEightThird13component_46Block32 (.nil)))
      13 438 0x203030306000303060013cb9bcb0cc0dfc714a08be515c9ec9906e083f7169edcb307b4f491070189f114850302008903032fdd06910082030316f7feaf8d2adcd2b8c325c0e3f4af0cc0a1a6e50407c59a358454000655010a53010183a784af01c29fb4e5020595ce218310000c01c501118492e9b11295bdbfe512de92eaff169292ee9b16dae899b517ec92efe918b4e89b83072497a357af03022b000c0190010e8602f9008204f4dd8699f7069ce9f097a301afc284c5f905a7e8c2bdfd3ac0d6ecd301e2cdc0e9ff07f88296b8d50701fda2fa01e796030200893b000a01dc010501ac019e04ba0082098cbea2bf11d098e1b10af98380b513bcddbfa7047ed313bb1e000a500131e305c200821a958cd10107efc6330f0007018501063401030303b4cfa1cb6a8be48701b48b91e50191c58b9901dbc4b8f702efc394b303b9c2c2910704ceb420892a000a330126a6d891cd22bac2ffd107eba5c6832dd98bf1af1389eeb7e10f9dd9a5e52680e1cdb70720a4ec54ed03022b00061c01030306a996e2c304bad787c10201e281f501e0c0030300891800080e010501010710010203030305000303050900060101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block40 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨181,2,true⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 227 0x1bee483e90597d8d19f3fcc81a30498c0ced9040184c8108f19000731010c040105460105b8ead5e707a08dd5890aeed3d3cd0cd5f6d2ef046aea0f9a190008210105a09ebcb50aa091c8fb06b085c7cf0baff8d4950467830f851900062b0100000303060007e786d18901a8fee6fd02cd829b83059589838f06b98cb7950505a4fe27ae2500084e01020302dcc480b30eccd7adaf0690e698e904eef2b9e50c88efefa70504b5e025b70302008903030c8ae5a1b909f4ef85dd0f89bfccb308e9f3f7ef0dfec4bec50503f79e24b303020089024b000a01010301004b0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block41 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],183,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block39 (.cons rankEightThird13component_46Block38 (.nil)))
      15 295 0x30305c504d7008203030a000614012de706d804001301ba018fbaccef1fa9ba815ffcb4a50180a5f1b704058c9d21da17000c2601098a88ba890cbf889e870383adbe8306b8ada2810425d9a159971a000e01ba0102cee782b6bf02e8dcb2aab1039cc792929503b6bcc2868704029ad19901ebfb20000666010c01b7010203030306000303060004ba92b506e3879b03fbe0e706a4d5cd040187d814930302008903032ee806a3008203030303050032000a4c01019187cfd91e8b9ab761ffaff30183f9bad104059cc5219918000c26010b8cbfadef01b1ecd9810ec7fbffa504eda9aab70424c7e357ea1a000a2d010303030340eba9c18903d08eb5cf8702cbeffdeb830289e0e1f9810401fff6b501e8b0030200892700080a01020302000d0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block42 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨173,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 251 0xb0c010561010500000003030600030304b103c80082030300003a82fdc14cb6f9eb0204c7ef299f03030089000008fedee50150e20fbb0303008916f1c6ab3db389e72592828541d2f9b929b1f1d74ff3b59337d2adb10704b5b128f557000c0192010680e19d0147dc0efe0303008928f7d2938324c08f88ad1bd188f3811799c5e8ab0403f68727d42700083b0104ac9b8906ba8da70ad5f1e30ce3e4810442d00ee2030200891bf3efddbf1ac0fae5b117db90f59516a89bfd870403d2b2278933000a240118fa8dd7db04c9e7f6d508a8d9f2c920b7f1cfc30403b8be26c103020089000020000501010300000103008107003d0101000100
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block43 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨173,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block42 (.nil))
      16 251 0xabc85b1f70afcdfcc830b87c3fb850b9d8cd9890ba7f1888b050393ab1f8d03020089020306260005018e0106000203000501cd010303068703ee00820303000003030ccb0492008231acc6b6df2eb7f6b19128ced6a5f525da86a0a70406a5c52cd52e000846010193e9a09d2cabdef331a38adf019dd7f7f50402b8ad1be803020089030302cd02c4008201bb97a7cb02e3cdb98505b4b9dbf906dcefedb304118abc49cb3e000647010a4501030305030005380109cf89ab0166ae10b503030089030307fb03fa008249b5c8ba9530cb87e1bb4bc9bbda8732defb81ad0405ccc32bb7030200893300080d01030302030605001e0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block44 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨173,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block43 (.nil))
      11 452 0x2c9a99d0695e0f303fdfeaf07cab68504018cd711f9030200891da1868fe91a81da8aa713c381ffa310a3d5f9e10433ea0af20302008919c3f0f30107d8e52fbd030300890046000701900101b2c0b6e16192e9af7a84b48b28d6e6d904038e951dc8030200891b00052901ca02dc008266aa96a70ddfdef1c90a8e9ccfcd08a5bbbecf0415e3944e9c0302008922000748018902c700820303019ca2d4c59101bad7b39bff01f7c0f0c9db0295f5cfa0c9040198b68d01cefa27000e029201050e01050b0105000200062c01030303ba02d9008208bafa94eb0bc0adb4a502e8fe86f905eeb1a6b30415a8884dd422000b019e01fe02c50082030302fb02c4008203030610000b01ba0104a6d3bb010189d911e0030300890eb8c5eea71bef98a3c918e3c0828d08a195abaf0432dd0ae32700062b0105c903c80082030305090005780107f2f2af5ba8f8c142c1fde50195f883f70402f5e11da0030200890303039f02d70082079380bf890abddcffe702b180958305dbdcd5e10414b8ab4db13d00083201030302ea02c30082030303c499d297ff03a2a0e490f102deaf8882d502bcb699fbc704018f8aad01cce0030200892e00080a01020302000b0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block45 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨173,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block44 (.nil))
      12 275 0x60101080197010648010500030304a102e8008207ca9b90f50cbad7d9db07b9baff870ca9f7c7ed0417fabd50a324000b01b101c802d2008205000510010901d201056f0103060008f3a88f05f3cde1098af685068b9bd704018fe61292030200890fbce6b4930c84cfd39d0594a291b101dc8bb0bb0434fd0b8103020089030305c603d200820303050000004800064a016499efbb01b3f498f5019be2a7e933f68da304039ced1df2030200891c00052a01e702e1008209fcaea19d0198d394b30d95c8d39f04b1edc6b50416ca804f8a1f000831010303039f02cc008203030189a6f6a9cb2b87c7fce503ac959fe39902cdf5f1b6b304019e868401d19e030200892d00080a01020302000b0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block46 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨173,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block45 (.nil))
      12 274 0x303068c04b3008203030a00061c0130cf05c4008216dcb9df0107bbe032f30303008914000a01b2016694a1c573dfcb8b018ef69e97019cc1c7dd040480ab1fd918000a2a0106b3038000820bf1c2a5c3099fb3c7ed03fb968cc101a987aeeb041c82b153ee20000a01940104fa02e70082030301c7eeaef2b5028cedc2f79b0396ebeb80e703dbeaff85cd0401c490d901ddf028000562010b78010fa78a9711af83b9020590c524a7030300891200060401060100051001060c0100000200073001030500030304da02ee008204c4ffccb301f1ef84dd0bade3e1d108dad399fb041989d4519a0302008900000000030303ef02d70082030303eb02d600820303064000070901020302000b0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block47 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨173,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block46 (.nil))
      16 311 0x201000501f5010301000501e70106000cd39fbf9508a9b09ab30da7fc9db708fe8cf8d5040180d80f96030200890203000024000801b90104bc9ad5010187ee13de0303008903032f9c05ff008218a6b5830107b782349b0303008924000a019f012be5eb91019ae3fcbf42aaec9b168ea4890404c4eb20c217000a2a010b9c039100820afb93b49703cda4a0f903d3dbe6dd0b8882bfdf041fe1f256832000053001065c01b502f60082030301b4bb92b48120c9d7a38f01ddea98d9ab49f8ddc8b90401deada301e3ce25000556010b66010303020306000203060003030c00060e01050000000400063401053a01052a0107d4038300820cb5ce99bd0ba6b183b30987f6d79f07f8d9c195041db6ba549b0302008900000000030305d502e900820303030306350007090102030200130101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block48 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨173,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block47 (.nil))
      14 328 0x203030306000303060005e8d0df0175e8159603030089030328c9088200821cedafd90106b8dd3882030300892d000a01b2013e8cb6e33fa5cccd41d7f8a142f18e8b04059cb422f016000c2c011b8503ce00820986e1bbd50785a191fb0382a0bec70180e094ed0424c6ec5ca420000c01870125f503aa008203034fd3ecd5f302a8a28d8dbd02b3dd81dcd166c9d5f49b04028bacce01f49526000655010c01b201030305a104da008203030a00061a012cb306ff04000508018a0490008203030500090008250103033799dd974adcf0d971e397dd0185a6ab9f040592d421ef19000c2c011ad303b1008209cb9de3e10cb0c98e8f039989f6cb05feb5a0f9042482d059cf20000a330103030ff6039200820303039082e7c4e770b798d98903afb1b6a1cd018fe5e7b5ef0401fc92b501ed8f030200892d00080a01020302000b0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block49 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block48 (.nil))
      16 258 0x62201030100050a0103030503000504010203060300050801050100050c01053e01080192019403e5008208b6d2d1cd0ee185a6a30cd3d4e3af049bf1cbe50424e8ff5e991f000c660167e303be008203030303060b000d01b50105b6c2890171c615bf03030089030326db08db0082030304b604a80082030305002100082501030378b282b57addb09b7fb48be70181dfb9cd04059aa723b519000c2c011afa03df00820897f0dcf301b8fb87dd02dda5c9d10ae0c5e0db0424df985dda20000a35010303019ab803b90082030301d1ddc7c6a501d0caa9e9ab01cea3eeafb701cd90d0d2bd040293d4bb01f7f7030200892f000a0c01020302000d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block50 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨167,2,true⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 502 0x39aa7f1a103db8ca8c704dcd59793059db9ceb904018baf10f61a0008220106c291888702c9cb84a905f4e985cd01fca381ef0401859310dd1a000834010303060016daf3f99f0e9ac594eb09faade2d11390e9a1f50ef0d1efdb06b0a38ba702908bd98d077dbe10bd2c0008300109f4c6c98d16f19cf6c90bd2e8c89b0f8facc6b703f0f8988910edcec5c505cf9a979707798310a628000820010ac2e69fa118d5e29f03c0f7b58b0595889ec10476ba109718000830011cd4eaedf31b8cd5c8ef1aa8caf6ad15d08b87a114ec80b4df13a3eb8fdb12bfe0bd990771cd109028000601a701000002030600030302030bd7cae2ad25e880d08b09fed7b2f71bd2ccb3c727eeadd2db19f9d9849116c7f2a5a508d39dd6db14eefef5ef06faaaa7a50a0598cb284100057e010bcbb9c99f0ae19fb7830ceff384a503cb8abd8105d9de8aa30504f4b928a8030200890ee5e0acbf12f38780911b8dd4a7b5088cdeb6f510a7abde9914b4d2b1eb02d9ca92a706e6f0e5f90f81be8d9d138ee4e0ef0a04cf9327b9030200890203088da5e39301afd5f1ad02d9e1f6b10ae1bded9b044de40ec87a00061f010ef489d7d90ef88791e70f808286830f83ffc091044aaa0eb803020089030322f3ee92f3cb1b9380ab92e50bd1a4dbd19903f0b6f3f0b30403cf039f038e030200894200450101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block51 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨167,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block50 (.nil))
      29 377 0x2fae294ed549ce89303b9e883870193a2d6ad0401cab614d01900066b010502e8010b01d30105cabae4ef04abd8b28101ee93cca54fb199b70401ffc513d019000677010702c0018231e59ba3f103bdc6bc9ba50194d68883df02dab7e1c3bb31c7adabf503bda8cea3a90194b89a8be30701d1bd13c3030200890000000037000a6601109ce5a1a715b0abf49317fa8f9dc90df4b28ded10be95b7a315d1dc8a8f189bbfb3c50701e0ac139d2900092f01c3da838b1496ca80a701fbe2bba56bf3abd909d5abaaa723fbe3f3098db3e2c10701c89a12d626000a3d0103030603000737010cfba99a9d1aa084cff103c8ad8e830e8cba92a714dee7ed9104d9be868d0babebe0f70701b0c611f6290008270102030203060007c9e691ff1cef9ab105f6c2989508e3abd7870401a3c611c61f0008310114b8a5a09918a2b9b8bd1a97c3c4cf06e88cb5b308dd96c1c50cc7aad9e90ebcb4e5fb07019bdd11bc03020089020300000303063400320101050401030305000400
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block52 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨163,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 465 0x30304c103d20082138ba2e7b30af4e89edd1dfbbcccd115e58283fb0455dc0ff721000802dd01068303fc00820ebaa4efa531cfb1dcab21ccfc89b744e288f6bd0404d8892a93200008700103030895c5a90151ab0fdc0303008919f3d59f0104b9b029cc03031b000602940104dafcab0dedddc725b5a4851af19bf90cbcb6d715cf97f3079ab2d1074c8f0fb8210006019d0104f003e800820fd6c883cd49b9f4e783059cedabef3f809a8fa5040494ee281f000701c50100000abcf89f03f1beb103befdb509d7f6a70449f10fae030200890afaf3e7d91aa3f5f2b710fc9bbbf320a59dc6d10404859d28d3350006018a011cd2e5e916cb9d830203ef8128a00e000601ae010dca97951ef9f9f913c18ffb1faf81c713f697c925a5faad19ed90af0703d3c12721000570010303030329ca88c2e91bdb82f0a729d099aca31be193d9e1043ea80ed70302008961f19480df44e7a3a8ab77ee83b49120d0b1aaf553d791b6db36cda0dea769d480ea8d0703b49926ed4a000822011df2d79bab08c5d1cf8509fbc7deb920dec3ba930403aabd26d6030200890000030325a9c6f91b80efb3020392d3268a0303008903031697aacf24f3ffc5020388aa25ea03030089010300814c003d0101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block53 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block52 (.nil))
      20 339 0x5d9fe830173bf11a4090006760111da04c1008203030000000044c39ed7629f9f99019dd7a09d01bbb3a0df0402b9be1cbc2400060285010de3eb85a11febeebb9513ffc8baef20b783a68b14cadda5e526d2e0dbd91ae6badbb3071192b54baa29000c43010203000009a2bda50dd2f8f7026cd210f40303008903030cb804ac008205849daa9b1dbbc5849501d6df8e891a8e86e8830405f8be2cdf37000c01b801010300810203060009efa4dd03feaeb303a58c9f08bce0b504648810c20302008912a5c6f30105bcbd2bd903032d000a2f01059db097015fd010b00303008918b2fc891683bf8711a4c5830ef5888104059db22baa23000852010303060010a193e11386ce9514b9abaf1ce9dacb1e9cb7e52181f29922b4cfb30758c3108703020089030306ba0482008259eb82a72fdfdadbc938f093868d12fadbd7af0404ebd82abf030200894e00250101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block54 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block53 (.nil))
      14 499 0x5bac5dd05d3c18113a68ab313f0fc9f06b7ae9106d0a9b514a2f2e7070189d812a522000602a3012fd4058800821c83cfb30107c3eb30b210000602d2010703ad01a5e2e4e102ade3bb9502f1e3e6af01ebf293cb02aff2bee503b7f3959903fbf3c0b307038cd81e912800063101030315d0f8b0e71ee6a8dfd323b180f7891590c2cd8d19db9ae4c322f0cb93af27bba3aae50715d8ec4fdd2b000a02c9010303039b02d600820880befa8b910bdbf5caad852c97b5ddff0bbebba6c3db0edd91f4d503ea93e296c905d7ef8aa7c3070197edf701d2f8030200893c000c02910111b6dfcb20a7e4e50bfbb4dd31d29e8d1da5ee852c96f39f21a09dc33091a2dd1be4f2d52ad5f7ef0a03ac8a2085030200890203060011f1b38b8104a7cb91950de5bfbbfb09a29ce8d712e09193bd050380f51eca5500062f0106000203020306001498f9e7108bfcf31d82e18910dbeaad1dd2cec319c5d1cf08c1f0c5077a9111b229000644011d9404c8008216cda4a90106d6fb2e8103031200065d0101fffac0930181a398ef41f7c59d029d84b8b101ddd8e4df5f81bdbb1fd5e9e90702cbc21cd303020089030309a4de9b8528b1c6f5c92387d3c7cb038c9fb3d727c2fbbc991cef94e09d17c5a1b29f071290ce4be703020089000000000303010700816300080a0102030200110101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block55 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block54 (.nil))
      11 384 0x11eefdfb0ee5fbc90201849612be0e000601df012fea05990082149ac0dd01079d9b30f4030312000a6f0102b3d2978f01dee2f09b01b4ab9ce103c897c785039ddff3cb02c8f0ccd7029eb8f99d0703a6cb1eba030200892d00063e0147e884f3bbe943f28c9ba3bd41f78fef97a73695a5e6cea3349aa9bac28d30a4b0e2a9e12ea9b4b69dcb07178e9350ca30000640010801c1010addbaaa9ddf0b87c7f4d9ab0b9cced9f7910c9af7b9a9f50caffe9ec7db0cda8be983a70cef92cea18d0701a1e38501d59a32001001b40103cba98f010189e412ad0303008903033080058e0082030303b102f100820303060000002400065301018ee088f30182fac5bd6bafbed15fc9fb9b04039dd11e9e180006310103031091f1d7e512b1d6daa928b1f0f6eb05b0d0c7f71bb0eae4b91dd0cfe6fd09f09accff0716cfb750812b000831010303030303b502d7008202eaf6c3888303d58ea5ddad78fcebd88101e394ceadab04019eac8301d3d7030200892d00080a0102030200090101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block56 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block55 (.nil))
      11 362 0x2fbccb1010184e512fc0a000701ab01a405c60082050006018b01084c015f9df4ad0194d9bca357dbd08f018d9798850403d0f81fa1030200891c00062c0104f4a9d9c2bb0db1c0edd5f501d1b8c8c0e90a8ecfdcd4a30419b6cd52d91e00062d010801c80153d7acb59d02aaa6b2a9b301cae6fad1df03a1b680c5f50401b1fe9d01dae71f000e01e10106019501060003fb97b909fca3930201878c12d80303008903032fbd05ab008215eda88f0107b1d931b90303008900002c0006610159b0dc9572cadfd97f97e1bb01cae5ec8701d7b2ede901f0ccf1ad01fd99f38f0703b6971ee52600063101030320f4f5819312e18af4ef0bd795eedd0afca780b103f2b1fa9f1fbf97a4bb18b5a29ea90717fba751bc2b000844010303030303e102df008205d7c9de9c850a80c7c6b98905ea8d9887cb068f948bded701f8d9ddad9906a1d7c5ca9d028b9d9798df0701a7df9201d7c7030200894000080a01020302000b0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block57 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block56 (.nil))
      12 418 0x38fc0bf08d2c0ab16f9d2b110b7add507d39bbb0d969ba704b2898d070181a213e92200060281012da506aa0082168fcdf1010788ee34b810000602b90108650101d4fbddeb029c83eca702bfc7f3c546fec9f96ac2d19701b1cadfd301d58ee6f107049fe220d327000a32017cc7c2ed16bdb1fb91219de797a30e9f87d38f18ffbcefa104dfd7f1850fc08d8d97071ddeb456b203022a000901d2010306a602fe00820984c8dee7fb038daac1caf705e39bffe4b50ac3c3dbada901f6b3fff6e707a296fca9e309f888bac3a10701d094ee01e4ca39000676010a01c10114fe8a851fc3ae8f0205b8e925b303030089120005040103060003f5c0af06d8e9c104859f8506e8c8970401878e13980302008903032fab05dd0082030303d103940082030306000000330006380141dcddbb0ed3c8f54ccddee919c4caa30403e6d31fcf1600064d0103030e84ea8ff512ccbdece7021acec853d4030314000635010303039fc9c0cb05d1bfbc8703eceae5e50587adb09903a2d8d9f705d4ced5b303eff9ff910701baa5fe01ddac030200893100060801020302000b0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block58 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block57 (.nil))
      16 436 0xa90fdd1eb06c0a0a9950bd3b2a2990882d4f9c304018ee30ff4030200890203002100050401030306001188c4d10fdceb970207bc9029ad0303008916000801e50115ee8ac309d79fff0ec89a8d15f5988104edb3af0ecfa7cb13c0a1d9077ea614aa0302008903032bb606f80082030301c285d9b51ab5ff849b40d79de719b4d0c8cd0406f48c3547000601db010b01b30131f7869f1aa3d6eb01e9f1b2d101a2f7a4b502f2c5809b02daf1d0e773d0c5cd0704e8bd21bf26000b3301e195e4991dbf8298ed15bdd0d7f70f95f788f30794c5c7fd20f2b1fcd118f180bbdb0721dbab58d028000b01a501d9a0b5b7059acaacbd0201ebffae01eabf0303008915000a01b50103030203060002030600078b8199010182ac13f30303008903032cca06b50082030303030600000028000857015a9e82f5688daedb0183ec86a70191dbb28d0404bb8920e518000a3301288ee4c0b320d090a6cf0880bebebd1ba591a7d102d5bfbfbf24f7badc9b0ca7e8f489071f9dc356e02900082a0103030303149ddaaee50298e099c0eb02c4e1cee4f76ca0c4f6fd0401daced601e5c4030200892600080a0102030200130101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block59 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block58 (.nil))
      15 462 0x20303030600030306000cbdb7f110f0ddfb0269c515e7030300890f9e97edcf08c7f3d2db059ce1c5a12ceaae84c529bf9bf78b22e8f7dc971fbde5cedd0705e2e539da03020089480008690102a8d8aded01a7f7999167c6cee362f2e4cf22c29aa1029fb0d9c501df808f970705839523f726000c350118bc82a3bb0a82afdbf717d5ee93b51689c5f3a923dd84aae715a3b1e3a322f6f09ae1072481e25f8929000e01a0010192ea03cc00826ecc99f2dd04c489a593c101dac3afc3f303b2b1dae69f48ebe596d1049ea8f0b7b501b4e2fae7e7070294a8b501fbc6370017028401820ca9dbe5d512c0e0fdfb0ae691e58710fd96fdad045ecf1597030200891e00062c01278e08a7008217d0d587d317e8d28ddd1898cc99f118b0c99ffb0406a5d8388520000e69011d91f3f901ccce808d02a4ac869709dba6d361b9acdd0290f5b8f102e8d3befb07058ca222f326000c35010fe0d7dacf05d8968a9b15c49cfda1218ba7c2c50796deff8b26eeece5970cfaa4a1dd0724cbbc5caa29000a40010303030303c5cccdc9a905f8fa8db4fd0792d0edaae704bcc9becde305d6a09ec3cd0889cddeafa109a3a4bea58b07028bceb801f4a5030200893a000a0c01020302000b0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block60 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨163,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block59 (.nil))
      16 423 0x303030300061e010005cfa687010281ca13cd03030089020300120005040102030600030306ffb2bcd703a985af990f86dc949d0bb0af86df0405a1fa3af320000c01de010fdd8f855089e4cb56d3efd71cf1a59d0405809a24d716000c350101d590d8a31bdad7f6ff13ed93eb8d0ebccadaa106cf86ceaf20d4cded8b18e789e199072381bc618529000e01f0015edfdd80f5019ebfdb80db029dffd780a702dddfd5808d040291c6fc0280e11f001202820108ce9b86af0eedfeb7c108fef888850f9edbb997044cbd16921900062f012d8c88d4a937c6c8dbfd02f8ac9be722a7ecb2e327c58cb6cd31ffccbea1379cecc28b0705add93acc030200892d00086b01118dd5fb01e9f7d0f702d6acceb501fcbe85a902e8f382e701cfc6e0e302bbfbdea10705888324be28000c350115fe8093dd1f8cda84c123d486fcf3159fc598df19e6f2919122f5cc81f527bcf8faa70723b89a60c529000a3f010303030302d09e83de8b4899e0cfc70486caacb0a506f3a2fdd4d901acee8ee5b708a9cfa6a6f302e39ab7b7d1070290fe8d01ffb60302008939000a0c01020302000d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block61 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block51 (.cons rankEightThird13component_46Block49 (.cons rankEightThird13component_46Block41 (.cons rankEightThird13component_46Block40 (.nil)))))
      28 177 0x30303030500030305090007280109d5838e9909d5c3cdc709d6c4cca309d7858bd10401d2f512821a000e4a0104abe3f88f06da92eec101b9a1a88503e7d09eb70401befe11df1a0008220103c5d8bef309e7dcc19d01979dbfd107b9a1c1fb0401aab7119d1a000a2e01030306030007280107cb92c3e503aceabcfb06adbc8a9f028f9483b5040196a510c503020089020300000203020306000303062b0022010105040102030503000e0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block62 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨157,1,false⟩],373,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 500 0x17bedca51edfd797025980109d0d000601d10107ad049c00823c8ddaa99b11fbe4d8951484c8e389409fa2bf830404ef802af920000670010000030303cdf3970154b9100c0005019801119bf6a10104cf912ab103030c000601ec0108b484950df7e0c922fef0ab0effc2b72486d29904ffebbd1a86fb9f074f840fde0302008959b49af345a6d4cf3b9ff1bd5bc5ddd151befabf3db1b49b33aad1890704a99d29d0470006019d0104de82b106b5d7ff09e5839b0bbcd8e9044cdb0fd415000601ce0105b50482008203030000000017a3a8d720f0f4bd020481f629821a000614011f96bde324a08b810203e5b028b60303008903030303268abcebd70be4bfb29927b8fc969d0d92fedcdf0440d80efb030200894685ffa2e11fcae5f1950cad9998af17acd58bcb048f88b2e55c84f7899948e7aab0b30703c4ee27cb5c000822010ee183ee951099ebf3bb138bbbfe8714c4a483ad0403bae327b41a0008760127c0d7cf19edd88b288ab481299dece50dae91ab29e7c9970df7eddd0703a28526e603020089030308e0df9bff109baa86f11f90bfdcd526cb8ac7c7043a980ec90302008932d0b9e3f9358086888d3697ec9a973da6d186d33ebeb798dd40ee83bcf14285e9cefb070397a926c603020089000003030cc19f810102f9c625f30303008901030081018800430101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block63 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block62 (.nil))
      17 295 0xfc4e8f316a3c2cf19d2efbd0facf9b112dca69f19bafffb1ceaace90770e5119d030200894385eda54d9299a92bc884ab49ed88b728a2f3b932af9fbd10e58abf070695c62dcb470006600118de9aef028ddc81fb5786d58101d3d7c9a51d829cab02928083b75baad6bd0702b2931cb225000601820102e902dc008205da9499a90ca7c2d29d23dcdfac870fa7dfdc8326dcfcb5ed058d9ff4811cc2bccdeb0710df884b8e030231000a018401020300000103008102030600030305bb03ed1200060c0103030ca504bb06000e2d0103d3fe9108efa18f08b9c2bb02e8c0e90463a410d70302008903030a9c04b3008203032300062d01030306001d8fa5a709dab78d025bf410ae030300891dc9c49126b3bedb020583af2ba6030300892700210101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block64 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block63 (.nil))
      16 446 0x14a8e9eb0fbcdad9020183f612d10e00060286012eb305be008218fad58d01079bbc31a703030089000016000667010285b6e5df30d682ab01cbaacf915792a1f501f1e6eedb1d868ba701b7dad88d07039bed1eda2600063701030304a802fe008205b29fef9907c9b3d4ed08d4fdc7d70f9ab8f8d310a682ebbd12bd96d19113c8e0c3fb0716c2fc519e31000a02a00103cd02e600820483b4a1af0590f6a9bb05d7d7adc103a0f4b9e503e7d5bdeb04f597c5f705bbf8c9fd07019dd4e401d6f70302008935000a01f10129fdc0e39d31c0f9f19135a2d6b88b0dff95cbdf11e0f292d919a4aba0cd1d8687e7c7073fbe0cab280006420100000203060007efa2a701038fd01f941000063d01060002030203060001d2bcd1ef0488b0c19346949ba51184f9a2810dc2dcfc930502f9961ec8030200890203060005ca9f9d0177f411cd03030089030325c504eb0082030303030648000559010188a7fae96a82d1a72db7fea30f92d4e10402c5bb1d810302008903031dd7f0acdf19a4f7b4ab178bbaf89109f2d08ef507d993d2db03a69adaa7018cde9e8d0711e6a34ce003020089000000000303010700815400080a0102030200150101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block65 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block64 (.nil))
      11 417 0x148e849d0ac0ddf112bdb8830f9c9fcf1798f9e10dcbd3b515c8adc7070182f212210005280103032dcc05d1008203030c99cbdbbb15d3808bf50488c3f3e90dc1f8a4a3040794a431eb24000535010901d1010199929ff123e8bda501e8d6d69f0387dfc2fb4dc7c7b503d7a3f9a9019d8bfde30703b6df1f84030200892b00053901f5038400820180f9b8b7149d84b78309dcc4b8f91b93dab9fd10d39abbf323efa5babf19aee5bcb50717ff99528e2e000a01ba01048102eb00820394bb85e103c5bd909503ddfe95af04f184b4cb0589c5b9e505bac7c49905d388c9b30701a7fab201d99f31000c01b401057901e104a4008203030700061a012df905c400820303039b02f80082030306000000140006510148be868d71fd8a831894d7af41d3dba50403adb81ee81600063101030325adb998bb1fe98ae5b71d86f3cbf50cb9e8b2e909d7d199a70493a2e6a301b18bcce10717be8b51c32b0008350103030599cf85bd02f8af99a104d7b3e99303d2fdb0bf05b28280b10390e2949504efe6e4870701a4b2cd01d7d803020089310006080102030200090101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block66 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block65 (.nil))
      12 399 0x6b3decf010180a013aa0a000701b501a7068600820500050191010901d1010c80fe93519eb19d39f6c5b17f93f8bb0403e2db1fec16000801e10124c5fcb7a520cfd2d9c90ac5f8adab2780868ef710f6abe2d90d808284fd1f93b2d3bf071ab2fd54a22900062c0106340103dadf86cda303a9b588dc8d02c6e18cf9e10295b78f88cb0401b8e4f101def9200010028401030303030600030306000dfcc08704d495ad020183c213850303008903032ded05e60082030312c3c18db91ac8f7ebd70696c0af930e9bf78db1040798d332b14000086b0106670110a8feab02ede298e702a2bdd08502d2e4c7b90287bffed770f6ed9325d2a4b10703c6f71fb02600063701030305ae038a008207ede8de8d0e92abebd125b392efe31083d19dcf27a4b8a1e105abf0b4c51cccd7b8d70718f0c353813100084901030304a602f000820303049e02ee008209ccf9b5fabb03d49490afb757e1bdc9f507a2c09fe8e904a68dcd83a70ac7efd0f8a307cbbcfe92e10701ae93d901dbd1030200894500080a01020302000b0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block67 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block66 (.nil))
      11 466 0xf8fe6a10ab4d4e51396d6bf0585a28b0de7a3e5098c92a911ee9483077990149921000602a3012aeb06fe008203031dbb8997c716f58792a909e98387ed03a38182cf0406cff335b722000839010802e00102baa9df9501eae795d901c385f0fb0391adb68702e9cc91a9029a89c7ed01f2a8a38f0704b4c621a229000a39010cbc03b20082278696fbd321a1dad6af1eafbcc3dd0d8287d3f10a8fe9c19f04abad9bfb01b98f89a9071eeff058832f000a01f20107f803920082030307e10390008201ffeff0d1c505dceea6dcc907cbadc1e28b07f48d8bab9709e2cca6b0d902d1af83e3dd04bfee9ee99f0701d88f9101e8f440001001d90116dcddcb13ebc9f50205d3b9268e0303008903030600030306000790f29104d5cdaf07d2eabb0597c5d9047fe913c70302008903032cfd06a2008215ecd29f0106fee133df0303008900004b000651014be980c53afcab8b19a3809708b6aadd0403f9a0209c160006310103030da5deefc305aee6f2df01b3aaf4ad11ebcdf8e10df091faaf05f999fdcb01fdddff99071bd0e0559f2b000831010303030305b202fd008203aeb7e0d0f5739ad390db03d8ebd4a0a7019dcec6e08d0401c1b5a601e1c5030200892d00080a01020302000b0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block68 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block67 (.nil))
      16 466 0x6b2f48cf57ee2a8a30290fc84a708d7a7c4fd0401949e109b1900073901050401030306000ab0cce08516cddbc2d91cdca2f4831c9eaf84e722acf6b69109b4e581cd0fc3acb2f707018de70ff6030200890203000035000901da019c99c50fc086f70275d314db0c000601d60128c807df00821eb0f6fe8b29aab4d7a50a90a7d4d91589e5adf30406b7c536e820000e01d20121d19ca16af9c89502e381c6af019892f9cb03909af7e532dbd39902aae3d1b307058084229126000a39011cc403c7008214aeed89a70fedf8f9f321dc84afc91499a881ad2687b3b78321c6bfa7cf0b97bfe2c5072380a05aa72f000a018b0110fc03a50082059995928903d2ea8a830201f581e401eef7030300891c000a01c8010303020306000203060004b1b4a7017a9214a30303008903032ab8078d00821baad0991be9e0f71ce882b31da793910406d6ff35d335000626010957018ff4bbcb2ec8dae5019281d19930d5f0b30404d0f321b417000a33012496d4f9ad12f2fe80d10aa192c4a326f0a3cfcf1e9eb893a10cfae19ac504a8f5de970720b6a658b22900082a010303030301e1918b97db48fcf5a0d501e49ea0f2c94c8a8afbc30401e2fc8a01e9f0030200892600080a0102030200130101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block69 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block68 (.nil))
      15 465 0x203030306000303060009bac3c38707adc2dee90393c196ad0186c0b28f045df8169c03020089338fbce5f131f78c8ee514cea6a79f118594a1fb2d95c9b2b52bfd98dba90ed4b2f3e3070591ce3ae60302008954000801e70101f6f3ccfb52a6c4a90204fdfa24ce030311000b01fd01b80497008216d0aca08502f1bdd6a90d90cbeeeb22ae96879704b099a4f918eeb5d5fd238dc3eebf0722f1d860f02e000c018f01468503e8008203033dd303e600820299f7bfefe307ee908190ff01dba48781cd5dfd95a5a103c889b5f5ef1fa9dcb78b0389b5fd87d9070285ddcb0280a73e001201fa01119feed312dee1b10269f415ca030300890303249809be008223b8f8a7ed26b8fdbce32cb987e6cf2fb98cfbc50405e5b2398d33000c3301030302c193cec70291c9ccb301f9e4cba96b86c4ed53a1c3e323d7c1cf0bf2c0c5070584e923c727000c3b011ce003f1008209c2cfe1f10293a191e526d8d4e4bf10cac8f49b0cf2f1cc9505c3c2fc8901ebebd4830723a1e05e8a2f000a4701030301dcca03c80082030307a4ea88ef9701d09fd4adc303c6f2be84d905ccf3b09fdd07c3c699f6f301eefbe5b59f03e5cecf8cb5070290f8ee01f8f50302008941000a0c01020302000b0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block70 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩,⟨191,1,false⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 183 0x30310f6f78ae911a0a4c1a711f2ffaea3129cace4e10404c9f43c821c00080192010f010103008003000649010fe90401000003036d87b3ad06b1dda324ad918f33aaeb850449ce0e9003020089030323001e010108350110b588d19d1feea3f78127caf1c9f305bcadc5df0d98fb98d11cd296beb524aee491a70722e68562f129000a2b01030303030189e9b3cdcb6b998bd8e52df8bbef990fa893fab304028aa9f20285cf03020089250009010100020300000500
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block71 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block70 (.cons rankEightThird13component_46Block69 (.nil)))
      18 445 0x303030310950eba008203030c000a590158f895b915e4e2d764dd8c9321c9d9b10404c9e127a216000c350111f1f4e0af03a981b2bb24a1d2d6a120e483c7a519bfc9f0ab0af6d6c2b703d29cebbd0720ced367f329000632010801be0155a704d50082018eaae6e9e924d4dae2a7019ec1928ba334eb8683e10401f693860292f224001002c201060184010600030306000497ae808d07d18fefbb06d3aad2bf029be3c6950401b5e213fc030200892400050294010504010203060007a8c6d4b10fc2c5c4af0e9df5ec9b04dfa7a4890456e716c80302008907998cd69731bc9da2c32adfbea1d902b3849cdd33b2f3e9f325f9b5e89f1f9cd6e7b50704dfd13bda030200894e0006350103030f8b898501b8c880c95afe8dcb01f2e496d701959aa3d902bed79b9d01e18da89f0704f5d9259729000c3b011c8904ae008205e9aaeca313edfdf1ff1af0a7b4ed1ce195cba123e3bf8e8f09cb87998b10cdb0dbf90722f7c562af2f000a4601030301a0a003fc0082030304fe9eb4a3b530aec2aff906e3f2edce9b01d4dfbc8be70888a3e7aa8903bab3f5b6cd0193bbfcbcef070287c8d10284a10302008940000a0c0102030200110101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block72 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block61 (.cons rankEightThird13component_46Block60 (.nil)))
      16 199 0x7cdcce707fcf7d90202ce87159f0303008912000501c2010704010600030358c5edad0ff4ac83a30be18fc78f09d7c1a9850403e19a3df20302008921000859015ae69c876bc1b8e91ea289ad2efda68f0404dfba26c516000c350112819883f10c9fe3f5e509af89eedf21ebbcfafb1efae2f3f51999aee5e916a8d4dee30721efa965fc29000a34010303030301bfd304ae00820197bdd2bdd701e98cf2ee9932bf9bbf9d01848ebbefdf040286e1fe028de4030200892e000a0c01020302000d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block73 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨149,1,false⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 263 0x303048903d2008208000601ff0106ba04ac00820ee2e2ca874089ff86e94483f6f5ad16d6d2a78f04049dc22a8d20000662010000030305bbf5bd0149880fd70303008957b08beb1d9083f90203ffb829bf03032100083d010483a0af05fce5c109efefe50be9b4f70444950fae0302008919b5ad84c90fa9c98bc72391aad1c31985c6d8c10403dd9728d133000c490109cb90d8b70c8ac2a9b91189a5cbbd13c8d79cbf0403b8be27ea1a000a23010cf9afd1a159b1c9ef12affd8b8b068fff83d90403ad9827c91900062601050101030dc9e2c6f92399f6ff97228cba87d30baee8d7f10403848c26ca030200891f00060601000003030303010300810a00410101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block74 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block73 (.nil))
      27 224 0x3030203060006000a01ac0102c8e28f8103b4e185af058cdef28b05f8dde8b904109ff94ba71a00087e01087a0106010007019e010104008100000303060005ece4f703ae93f9098b80fd06ccafff0460ec10e6030200894ea4fcf91a8ca9d30205a5f52cb93100076101dae9fd015de310d40303008903030ae804d3008241d3c0d4933cd490b89d32d5b080b12dd5ffe4bb040590ba2c8b03020089000000000303380005280105220104b103d900820303000020fdda9348de9db10204c6f72add03030089000003030303052300230101080a0102030200070101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block75 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block74 (.nil))
      15 392 0xea9978b0103a58a1ffe0a000702c8010002030203060003b6edc103d79d9f0497fcdb04b8acb9047dd712981c000638012c9a05be008214fae3af0106efe4309003031200086c0130b9bbf5018b95809b0189f6dca72dfcf48d0402ead51dfc0302008903030c8582cdf30ae3cfd2dd08a0e9dcb106ffb6e19b0413ead44fa538000d01ed01ffb8d7d2e547e9dacceb0293b6bbc8f75be7bec2fd04018aeacc01d1e41d001001ed010303020006340105000000040008260108b2aff0d709addcf5d90ba4b6ffdd0c9fe484df0412e0cd4ee51a0008018501050101030602000b01a50108f2f68b0988c1e509b3d99909c9a4f30476ec11d80302008921a89aad228cfbd122bfaca324edd08f25a080e12684e28526b792d70706bff82ee63b0006300115ec848f0102c2cb1d9203030089030306cee4e5f103ddc7f1ff0ad8c8d1bb07e7abddc90411d2914d8d2a00082a010303030301cec49ca8d702e9e9a0d39944ec89b89d01e0918de2df047bbef701cc80030200892600080a0102030200130101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block76 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block75 (.nil))
      10 265 0x303030304000c6f01066301030307bcefacf30a87b19e9d02befab9d10589bcaafb0418dfbe53d703021e000a790104c802fd008203030609000b01930105e089fb0892b9b504d5e8c907889883047bcd13900302008903032b85069d00820303030305000000290006340113938af733cdeaf974c3aafd0194fe8aff0403b1fb1fc2030200891b00051501d2b1f0990117dde153b103030c00062a01030303034ea98dc4c703cebdb185a901c69aa7a6ed4288e2b7cf0401a690a901dccf030200892600084101020300002299ccd91da5bdfb13bda0bf2998a9d71fb08c9b1abbfdbd2f91dfc52a9dd0e720b5b3ab1bc1a4cd0a03d4a721c10302008902030639000a0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block77 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],263,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block76 (.nil))
      12 341 0x50801072a01050003030cb8ae81ad0482a69aa30cd18bdacf049b83f3c5041be8b356c01e000a0182010510010b01a1010303020006040106000303058f04bd0082030b000502a4011aa0e69932f9a7b30206c5a133dc0303100008420157e0bea378ffd78d1da094e13ebfadcb0403dfad209a16000801a80108f6bfdaf509e2db819b0bbb91cde70ca7acf48d041a9bc1559b1a000c01a801019fd7e2a3b37c99ccb7fd359da0e19111df8af5db0401b7c0c801e1ba03021f000e0199010696c2bd017b8413ab0303008903032a8a06b600821cca88b31ce5e1fd1d9d95911db8eedb0406dd9e33942b000622010642012ddfe8997db6f3b77b88b2b32982e6910403cea61fed1600062201030307f9dfda8f03adbdb6a106f2b3b5e502a69191f70419a48c54a403021e00061a010303030302998490d3c10101b0fcd601df80030300891600080a01020302000d0101000100
      (by decide) ⟨131, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block78 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block77 (.nil))
      11 248 0x532018203030300062c0125bb089f008201f5fbff9f3394afc5d125f1e4d4b51fa0bf9be7040683d636ec20000624010846012f8de4dd72ecfab36dc7a39f24c2b6b50404d2ee229316000a240108dbd7efeb02c4cda2e502f3f2cff909baa2ca930420c4875aae1a000c01800102fcfe9280cd01f7b8a2bc8303a4a58b9aef029edf9bd6a50401e3dcb301ef8920000554010b64011af49df321c08a890205faa5278f030300891200060401060100060801072a0105000303098281cddb05ccc1edb50bbefcf4890889bd93e3041d8ed357c00302008900000000030303030786039700820303063300070901020302000d0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block79 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block78 (.nil))
      16 286 0x201000501f7010301000501ed01060008dbe8bdd502ee84e3c302f3f894c708e7cf9fdd040195b610ac030200890203000024000801bf0105e4d9ad0167f715a203030089030323cd09a7008214a0abcf830fe0a1f6ad06e08ec58102a084ecab0405d7c638a22f000e4a013a9ba98959f0a5c713b3e3833388dfc10404f284238416000c260101a3dfa5df0af2db9bf104d5ddf9d501c79fa8c704229ea15cd91a00062c0108720152f4f1d7b902a8e3f586d702b2b1e1ed936690cba4b104028295d101f5a11e00054801095201051c0103060002030606000508010501000a2e0105240102e9b6def509a2aed4fb09b6e3f9e70392a1a8cd042295905ade030200890000000022000501010306020007090102030200130101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block80 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block79 (.nil))
      15 285 0x20302000604010600030303d3b0dcd910fdb0d5b707a3b9b6f302b6bde7d104049cae3cad1e000c01a2014ce0b58b6fb491a540aeffd96382dbf30404cd8025ca16000c260106a2c5fdcd02868cfcc306aad5c1cf028e9cc0c50421e08363b81a000f01a201c4d0fed99b1fdee3d79541c5d4f38902889ee19183040281aa9d02878c1d001201a201030308b9fdf1b502a5b4f09b099eedc1e7038aa4c0cd0404f3b43acf030200892000084a013489bd9f0d8c9dd13abbefb513becfe70404e7d524c016000c2601078fadbbd90cce8b80d70aee8bc3b303cfaec1910422d5ed60c91a000a2c0103030303018dab8d96ef18a4a2808101afcaa0e2a53ac3b5cbb70402848cdd01ffc10302008926000a0c01020302000b0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block81 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block80 (.nil))
      16 225 0x3030200060401060100051201050100050401020306000303060009320107260106dde0cf850888adbf8b0addc79f970c88948f9d042190bb65c01a000a5c01050101030602000d01a4010303058594bbef0fd6c7f78101d786e9a50ca8baa4b70403e2a33da5030200892000084a016baed1cd46fbd0c36f83b4ef4ad0b3e50404d7c0269516000c2601018fd0defb06c3f5a2b504cf83e2890a83a8a5c304219b9964fc1a000a2e010303030302d6d29d8dbd01e3a886cd9302ddaae9f4bf01ea80d3b495040281d5ad028b940302008928000a0c01020302000d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block82 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block81 (.nil))
      17 212 0x542018257cfe58f4ee0a2e13d819e853491dbd70403f6ef29c3170006220103030593f3c7e90cbfc883e701dbfbeda30987d0a9a1041c81b86df01c000e018d015bd79780df01cbe8ada4910181f8bc9af501f289d2bea70401e2c8df02a2da1f000560010f73010de693e90a858faf0202cb81169c030300891200055b0107040106000303000006000501010306020007260108b1eeaaa702a489b3e902e5fa8e8d09b5cfdeef041ebfbe6ad3030200891e000614010303030301aee8059900820303060e00090b01020302000f0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block83 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block72 (.cons rankEightThird13component_46Block71 (.cons rankEightThird13component_46Block82 (.nil))))
      19 345 0x303020306000207000502ee0129d69ba90103debe2aa803030089030302eba2b6ff011a95b86ffa03031d00062c010666014fd5cafae101ddc58590af01da85f2e3cb48d7a6a1990401d6c2ee02a89a1e001201f1010a600102030500020305000b9bdcb6bd0787fafbf30ddaeca8ff09c78aeeb50401d5bd40fc2200066d010303030301b68285d141dcc1c507c9dfbf0285d4b99b01cbc1d795579c93891d89b183074e920fa503020089030300003000083b0118b105f8008213dd959fc118a0cd829506b3e3b68f13fe8ade8b0291a1928506d4d8f4d91d84faa3b3071e9dce6b852f0006460106680101c284059d008203030794b5918e870198c88b91f305c8e29bc3e902b1bcb0afad06e1d6c0e1a365e9bae58f059683cb97850701f2a7ab029b99030200893e000a2f0106180105ce86e10ce093e30202cf9915d303030089020300000017000504010303060300120101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block84 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨137,1,false⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 212 0x506010524010580db8eab21d7acce850eb7dca1b904e7f48b930403df8929c41a000a24010da2c1d1cd1ff0aa93831ea5a4e5ef0a8cb6f7a50403d2e429a21a000c490123c8aaa9c53aa9828b0bedb8e39711c780d3dd0403a68b289e19000a240127ddcebbf110fbbc959f0d9f9a93fb20a58ab9a90403928e27e01a00062801094c0197f08aa927efea99e71dcdf3d0e318bcf8aca10402e4db26ea190008220107f59998df109da4b09120edbadef52995c5f6a70402d5872696030200890000200009010103010300810500490101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block85 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨137,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block84 (.nil))
      26 317 0x3dfbfd30169aa11c209000602920126e705dc008245d6a1e3ed3fd0e5dce333c5edcecf2dc0b1c7c50405e1a62ead20000901a8019296c90165ff11b00303008932dba8df10f3e2f50205c9f92dfd1a000801b601053c0105360104e203ed0082030300003df3938f1cdbfb9b3ab7cee133c0c685519c99cb308581d74de0d59d0704f9fe2cc803022e00087801050003db88cd08fdd9f308c6cd8f02ecef8504549110cc0302008903030cbf0598008220d2fe8bbb4dfddbc7f549fed5b5e918d4f1e7a30404ccf92bf43d00066901052f018ebaa104f7908f08c8bbeb0ab191d9044fbb10ad030200890ee087cf46b0f4c50204ac9e2ba30303008900000303030309a3a4ab014a91108203030089030308bd04f500823adcb8d2d542fcdafb57a699f3c71d8cddfbed040486fd2ab0030200896200310101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block86 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block85 (.nil))
      19 237 0x3030203000d400101f891f8ed0acefbc78304c6b4f9ef01c291d3a50411d6914ec41a001b40010506010501000526010ba9ffdf9f08e7e3add103e3aacab501a18e98e70410f1df4d1900053201060e01060c0108018901030306002686d6c733bdb7a94eaaf8ed5be1d9cf04029df21cee1a0006430104f6eb9cd1019dc2a6ff05c5fdb0bb01ecd4bae9040fd19e4cae1a000a4301018ec2fe8501c7e897cb729db29701abc2cbdd040294eb1cd00302008903030685b4f88307a6d6daed09e99aa0c10b8abc83ab040f91ef4bdf030200893d000609010303060300130101080a0102030200070101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block87 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block86 (.nil))
      15 379 0x601c201060002030203060005deeee5016df812fc0303008942c0a2db43bce0d743faffd546f0b9c947aed8c748ab96c348e9b5c1070681cb329837000a41011de882d129ee8dff41faa4db4e80b08904038ab71fa0160006210103030887ea93f706a2c4abf902d7f8dbfd72d2f3ff0415c98252d81b000c640126fdf8d2c103b6e4ade4cf01bc86b898eb3ed7bdb2f9040196ff9201dae31e000e01f001070801072a010500030305df88d8eb08afb5dde501f582f2f904c5aff7f30414b2ef52951e0009018b0105018a010601000b01ac01049aa2d7016ffd12b903030089030326a606b500823ebfdcf2e9288becffa747f7c2c2a331c3d2cee104068fee30e72f000a6d0161d3aebb73b7f7f50197818ae901a8e5d4a30402deec1eb203020089030305d28bfb9d06fee1c0f309d88ccc9f0b84e291f5041397f650b43800082b010303030303959ffea5cb06daeeb0e502c096a2e79903dcf3fd82b3040186a7be01d4df030200892700080a0102030200130101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block88 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block87 (.nil))
      11 370 0x6b3a2990166a11495030300892cbdbbff39fa80d50205cbec35ad03031d000843010190d594e5018186a7ab61e8ccb75299defd0403f6e5219c03021a000601ea0153c5fbc3038e8ecfad08839ff7810abde8caeb041bbfc657f319000d01ea019fdca7f5d50daf85c7fb018ac9b7fcc701c996d196ed0401c0bcec01e8c81e000e01ea010708010729010500030305fd9cb1d704d3968a9901ff89bb9d558393df041af4f757a21d000c01860106f803ad008203030609000b01a1010680c2870168cf1308000501a60103032483088f00821fdfee88f92ec6b4eb970acacfadd319b1968ff10405dca934e42200063701063501359af5d30103d7fd20ef03030089000003030598bbbdad0484e793a301ddbebf8f49ea95850419e7eb56fb2b00082b010303030303bde1958bfb01f192f5b0b502b2f5afc9a966a78fede30401b4d6f101e68a030200892700082101020300000eb4889315c0ebc50203fda922f90303008902030619000e0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block89 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block88 (.nil))
      29 258 0x303030306000303060002cfb30162ac14b103030089030322b908eb008238918cb68d39ced8b6c33cc9f0b7af3e87bcb7e50405b0b535f838000601bc010801ba01008002000630010efb0200060c01000003030d87060005240105019b0132019b362c0191311a340c050a0d000b5d0108ad04010000030301b71f0c302c0459634f0908010c160009230107870200000303078604020000078eaf0103acc321cb030300891a001e01010623010699badc9104e9919cff0288be9edb5894dfc9041cc1b658ef1900082b010303030303c1b6ce83f760e8f6fbf902adb9c3ebfd0393e1eaa3ff0401c7c9fa01eb8f030200892700080a0102030200070101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block90 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block89 (.nil))
      13 276 0x30301a59583f30c9fc7d5bd0df5fccad104d1feee9b0404de8839991c000c01ce015d8f9d993a84bbb775b1adb352a6cbd10404ca9f23cf16000d260190e9accf0bc5dbfdc104f9a7b5e501d38d91f7042181e05e9e1900062c010801840101ced3c2e88946e4cee88701cbe6ae808343f7ba80810401f7d5c601f9aa1e00075a010b68011aecc0a321bdc0990206bd8828e6030300891200060401060100064e010a780105240108c5ab9aff01b88dd2f10ad3ecac9503c6cee487041fd5895ba01a000c4a010ef603ce008206000c4401070801072a010500030309c0cc8e8904e58dd4c707899dd6a302addf9ce1041ea0a25a9a0302008900000000260005010103060200070901020302000f0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block91 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block90 (.nil))
      19 248 0x20303030500030700052e01060003aedba4a908d0bab0df08aaf5d7f302e3d1f2d10401a2c11186030200890203000024000a01ac01108ea7e987068fb09ae905afb7f8ad0eceb7a48f040498ea3a1900054801084a016ce9bed51df79cfb76abb2c727b990ed0404c7a224c516000c2601049bd4bfb304caa6dadd05a7cb91b105d69dacdb041ff2f460d603021c000c650102d8cbe2c08561869d83cb02f3a8a89ad77be2e2de9d0401f8e0c101ffe3030200890023000a4501050e01020306000203060003030a0009230107170106e199a5e9012185d55ed0030300890f00060d0105010103060200090b0102030200130101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block92 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block91 (.nil))
      15 287 0x20302000604010600030304d9b2f4a50ee6fae3ab01c8bbd1b70bd683c0bd0402a3a83ef91e000a200149dd81ef21c799813ca0dda5148af4b70404a3e7279916000a7e010483c6cca90784d7d48701abeceee304acfdf6c1041ebbe967da1a000e01a20102a1fca0c1bf728492afb160d48aeb9501ff9c91b9870401f0c3ba0292b01e001201a401030308a48ba4d10ab0e5b4bf0eca99d49b10d6f3e48904039ba63d90030200892000084a010ce3b8f348fcbdbd4ff3a7d11ad18d9b0404b0ad268816000c26010a97a3b3a50ac2e5c1eb0b99e9def70bc5abedbd041ed2bf64db1a000a2e010303030301d2c5b8fc8302c1abecd9ad01bcafc3a48102ab95f781ab0401f2aac3028abb0302008928000a0c01020302000b0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block93 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block92 (.nil))
      16 226 0x6190107fdfbdc830119e9f56f9d03030d000d01c30198f506b9008206000e5e010648010604010601000612010504010203060003030600062c0105000303058783bba106c4b09daf09bf89e1cb0afcb6c3d9041dc8b769ed1e000a5e01050101030602000a7e01050401000003032aaed88943c7d8c70e8fc88327a8c8c10404978327e6030200891e000626010196fd9cbf029bffa39104a683b0b505ab85b787041dddba69a71a000a2c010303030301abfb89fbb90185dfdd8ad739a983a993138dd6b8b10401eac2a50296ce0302008926000a0c01020302000f0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block94 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block93 (.nil))
      14 229 0x303020306000207000501f30126bdbff50102f2b22c90030300890e000501010302adbe0aab008200000a000b780198b2defd8d1eb8feb7c332e69fd4af01c18da1b6e50401b0b1b602b4f41d0010780106400148c8dda311b7a08d52da9be11bc8decb0403a08e2ba7030200890303088a8aae9507caed869b06ccb2b6a7068d958ead0416e0e572cb3600062c01064e01030301bc9ee0c8b318c0a0a2fd01f5cde0b89151efa092db0401bff18f02af950302008924000a2f010618010cc0cea109cdf8970202b4ab179603030089020300000017000504010303060300100101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block95 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨131,1,true⟩],469,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 171 0x303030319d0a2fecf0ba0fff4a115c6f4cfc50797d1c5970403b9b629931e000a24011de2baa1d31793d7fddd09f693b5f103a7b191fb0403a4c428d31a00062a010a62010db9fdd09d18f58cfab304bdff9adf0ff98ec4f50402e4d727851a00082201219088eba31ed1a0968d19d3ceebe11794e696cb0402dab726e903020089000020000816010cb8a1c10102b7d125e6030300890e000b01010300000103008107004d0101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block96 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨131,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block95 (.nil))
      32 262 0x30302000801a30102ffe2ab06ee858504b2cb9908a0edf3045edb119c030200893adcc78551a8c1d7020597832dc927000d6e01848daf0157fe10fc0303008912aeafe925f68ca30204e7f62cf31a0008230109bfb1cb01538d10dd030300891c95d5ed2a8fd5cf0204c5db2ca01b0006240105010103048a03e000820303000055f78dc73ee2eded02049edf2bab03031b00084901050003030bada6970a9189b907d8cffd06bcb39f0447c910870302008952d6ab810f9594b557fe968f62cdecab40eda18567f5d7b946958c930703f5812abd3f00082401030323afc1c6e723e18ef78924c4a9d7cd24f5f787ef0403e8952a99030200890000030324003d0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block97 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block96 (.nil))
      15 357 0x802c90104b3048d040008380152aeddc72ffb8fb349c9e4a937fff1ed51cec6e32f9af8cf48e9cdc50705d4ba2fb322000a6e0104af048800820303000000004cf9f49d19d3a6df0205d7ba2f82030300891e000a02a9017ae881d520dcd3fb28f880c7018b9edaed0402aafe1dc203021900056a01e203a4008204b0dc8fd375bbd0dd0598f0deb101ddd09fbb0410acf24e8c1e000b6b019b038700820303039efbcca1c53d8cb09a8b0492e6ea8b9701b0f7ce83dd0472baa201cecf25000a6b010195c686d70102a1c21da303030089030303ce03a0008204c6ba95e909e1d2b3e708fe8ce4a302ffaef6e1040fead04dbb0302008935000732018d0383008203034cfbe3d0df01c0e9b3b49103a8c4d2faf5049cb2a2dea7046eeab401ccf925000f3401052e0103b3039a00820ac1fde68306f7c6bfed0afccdff8107b296d8eb040f82fd4cb9030200892400061001030303030600010400810a00190101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block98 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block97 (.nil))
      15 258 0x39cdac50165ba12ee0303008934d9c4a34588fae10205c69c31f4030300891f000801b50179b7fd8f0132f30bdf030300890303000000120009019801059e03c000820587d999d705978bb1d905b5efe1dd05c5a1f9df041488b4529d20000a01a501049c039f0082030301c2de98cee101d2bcf1a4af01f1faa2cfcb0281d8fba59904018cbaf001d9c8030200892c000c018b0103030203000e3401c103b20300071201081401de039303000e4b01053f01050601050003030303049903ae00825bb8dfdd09a2b2d3b303fcbaa3df01a9be8bf50411d4e04fd00302008900000000030303c2038f008203030303060000003d000c0e01020302000b0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block99 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block98 (.nil))
      15 253 0x27f7a2cd0da7e0ef020494d323df030300890203060016000601b30106000203020306000303000025958ec93d8cddc30205b4ba33aa03031c0008480146f993b313bae1fd4d9dca9119df98db04039cbf1ffb1600062801030306f303d2008202b9eee6a50393b8d0eb04c6cca5f705a09690bd0416c7bd54c822000a7001059f03ae0082030301c79ad7d9c3639081a3ed0391a5aee8c102ad9ad8b2eb04019df4ad01dfde2700053f01094f01070801052f0103030500030305fe03ce008202f0dae9c105fcdfe48f7af3cdeb0486f8c8b90415aaba54830302008900000000030304d903ab008203030303063a0007090102030200130101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block100 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block99 (.nil))
      11 378 0x3032197cefd369886ff0204f3e236c703031200083b0160858cf701048de921fc03030c000602900118ed0484008206b9dda5c905829df2c702939f8cc35bdfd9c1041ce0e059f21f000a72010bd103d90082030302e6d7c0caff01e5c7decdf103a0878ba3d5029ef7a9a6c70401c9a5a001edea28000e029101070801053001030305000303148003fd008207d6afc3c5029e8be9cb02c7bac19708a98cf2dd041c92db599f26000a019f010ab903d30082030309ec03ce008203030611000b01bb0105d1dad5015ae214b30303008903031f8e09e8008238dd97beeb3ad8d6bfc53ecfd4c0f940cb93c1d30404fbb235fd2f000622010648016acabfc122b7c9cf23c3bfeb6ce2abf90403edcc21ce160006280103030eca03fa00820b8da885870b908edbe90b95dc89ad0b98c2e08f041aff9458f72200083201030308df03d00082030303a384fea1f101aebcbdf39f018bd6ffb5fb02ddba81a7a90401bcfa9101eba5030200892e00080a01020302000b0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block101 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block100 (.nil))
      14 336 0x1597c4d7158cc8bd14f6d08913c78ce913b194b513a6989b12e4aeff12d9b2e512c3bab112b8be970a06e38429dc0302008932000701a101105601a404ad008207b7aeabbd04c4cfe7d309f988ebbf0786aaa7d5041fb8bd5da9030221000a470134c103fa0082030328e503f500820e000f4101073d01050100051d011e82049f008204e6cba883011fd1cf5ca0030300890000170006460118a403ef008206000510010b01af01030302000604010600030309f9dee4a713e9ee91c911e9988c8d05f8b2d9af0404dfd037941e000a480135b6edf50186b1b3db11e7cfa762e2958d0404a19c22ac170006270103031d91048f008204ddf3f2f303d7a1a0bd01c9fbfbd143a9a99b041de8c95af0210008310103030eb903e2008203037be6aad1e502a1d7d9cdeb01baa898c5f702e099c7c1fd0401d0dc8001f0b9030200892d00080a0102030200110101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block102 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block101 (.nil))
      14 239 0x3030203060002030600030b00054d010303050003031de704de008208f180ebd30ad2a8829d02fb80a3f104dca7babb041ec0d760e326000d018a01a1c804a3008203030303060b000d01ac0103030b8095a7d91194bbb2b70a8fa79bf310a3cda6d10403e2f13abf1c000a200120e3998b50c6e1a5349ca2d963ffeaf30404a99724b6030200891a00062b011dc704d8008202f9f1a6cd09e1edfb837dfb8cef07e5f7e1a5041ea0a460af1f000a3501030301eab3049e0082030302ebf197d29b02c684e8be9501faac8a968901d4bfdb82830401f1d78a01fefc030200892f000a0c01020302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block103 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block102 (.nil))
      16 310 0x303000003033f8980d961a591b73999ccf35bb5ddd1040490c426f603021e000901c8019f05d80082048194eeef06ed8cf6c101ab86faa50496ff81f7041dc69a66ff1f000c01c8015eca05840082030302b584b58289029685d1fe8701d8888bf68301b989a8f2810401ea9fa10290bf28001201c701020303030500030700051e01060018ba84f9129880cf0209a5d72e91030300890203060002030600030304fba9b5950c84e180bb07e4deb3870eee95fead04039cd23c8103023a0008140128dcb48701049bfa25ae030300890e00062c011ced0581008208a5b6a4b901bca0b3d70a9de0e99303b4caf8b1041eead262ee20000a330103037ca104bf008203035ea792f28f019b8eebf8e10294de9e868502d1c5f78cd70401f1e1ca0285c8030200892d000a0c01020302000f0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block104 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block103 (.nil))
      15 327 0x400063b010500030319c006f900820ae1d9e9c304d1c995ad03cb9df8c108d583afeb041ad8eb6ca024000d6f01cdd005ff008203030303060b001402a8018203035da7b39b27bbf0951f8d91894cc9f5830403e9e028da19000a019a0119e706e400820280b48dfd07e486ca930891b5b6ff02db91e7d5041af4996bd820000d019a01d1a505ef0082030301ad86e8c4ab0186ccb4ee8539d7cdc1b9139d99eb930401d9d2a4029cf626001201990102030200060401060003030181d33ff30082030317e3d5cd1defbb832a8785ef3092eba50403f6ee288a030200892700062c011aef06ad00820ab8dd989b05d183c995079bc6b6c902b3ece7c3041c86a06a8620000a3201030301d6a505c6008203033df2d4dabd02a8ffd1f8937fa4b5b3bf2ab6e791950401e1ccaa0298cc030200892c000a0c01020302000d0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block105 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block104 (.nil))
      15 292 0x4be59de10102e2932ca503030089030312930a9d008205ded3ecdf05dadcc7d105d2edfdb505cef6d8a70413af88759732000d01a101a0800990008203035bf2f2c79901f6b1b6daf71ed0fbc2b301b98fbfd6910401a8f79e02b6842600056e010f01880105a88ab305de8ae705f98b81079b8c9d07b68cb707ec8ceb08878d850702ba8217d9030200892600065c01075e0107520115c4099300820890a7cd9108e7e3daff0a96dbf6db0aee9884c90416debd71df030200890000260006240101b5da07c800820303018bf207bd00820311000b4c01020300000000030303030600030306001abc98b988bb58b3b6afa0c762dcd0d8a4c977af85aaaccd0181d89fd3b0cf0511900587030200890303053b000504010203060300120101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block106 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block105 (.nil))
      17 206 0x62a013dda1c9504001256010550010542010303060300052e0103030bb80ad900820991b0e9c908acebfe8706e3e2a78305ff9dbbc1040ccbdf7ac8030224000a5f0174cf0ddc008203030303060b000b7e01064301020306000203060000004bfcbcd7328d8e994f9fda9d35b0abdf0402b1ce2d900302008903030fad0ab6008207d7eefe990110dba777b30303390008310103030190840ac8008203034d8df7c9a75887c2acc96dfad7f38d78f4a2d6af040198e9e002bbf3030200892b000a0c0102030200130101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block107 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨127,1,true⟩],511,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 333 0x303030337bbceb98f5cb4ac949b6ef0db81e163e3be9385769fed80cb21a194dbd733ddc3c99d070380e628aa2d000867010d94ed9fa906c5ab82fd42a5adb4e72eb6e6dfe36a96e991cd63c7a6f5a12197e2a78b0702eff527d329000636012785989f0d81ddb50202e5ac27b7030300890303030325b8eda8c721fdfa91a91b8893e2ed17cda0cbcf0402d3ef26ef30000c36017ac2a7a9e540c282b1e923c1eff5eb0182c0d38df765c0c0d1f92bc09bd9fd0ec0899dff0702c1ba26b22a000c26012bceeb87e32ca1fee9cd2dc8a6ada12e9bba8f8b0402aeb725d703020089000003030303240006540100001ffe97af12d9a7bb2391c7c129b8a7e50bdb97eb2ccbd7f70eeec7fd070296df2588030200890b91aac32cac9adf0df1f2ed13b383c12480bbcf1693cbeb26e183f907028d9724db03020089030300000303010300815800450101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block108 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨127,1,false⟩],419,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block107 (.nil))
      32 436 0x3030303049403f108000601d90100004de2b5b95bb1d9930204d8842cf910000a01d70115c3f4bd0796d1bf024ffd10d10303008919b39e831d9cac9f1f90f3ad2acc9e812cc0e58f30a9f3ab329ebab90704afeb2c823300062901048281a1014e9910c70303008918a8939f229be1d113cae4b51dbeb2e70404a3af2be82300084f011dc7e2db0f89e4d707eae5d520cbbbc919acbcc70aeebec303cfbfc10749e910a7030200893198e9fd2ded9ae161bc99d357b9abff20beddf11d938ed550e28dc7070484e52b9247000a01ca0103e403da00820303000060ebccb368a1b4910203f7c52aee03031a000801a8010ee9bb9cfb24acf1cfb504f8beb4a91abbf4e6e30403d2de2a911a0008310143d382d89367f1f7bcef419de7ef9d3cb3b29db115dfa2cfdf39fe97b4bb13aa87e6e90703c7a929e5290008220123b7fff4af17a99fdac125a0c1a6e51991e18cf70403bcb029cf1a000831013fa8acd787479681cef34b8cec8ae962d5eaf2ad66ccd5aea36ebaaaa68f72b194e2850703b1e329a429000623010303030301eda2a6c90ed0af81c74f8bb7c30db29892c104039ac728f00302008921003d0101000100
      (by decide) ⟨209, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block109 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨127,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 636 0x30304a203bb008201ffaab781019cce92b502fda3808f558e92ab02b5e3808501d386dbb903b3dbc9930702b4b31dfd030200890f8da2a18706eaaff0f312fed180e91ae1aec0ad06aa9b80a31ed2dda08f0a9bc9e0850710eee84fa85d000b01a601c8039a0082030306fe8ffb87b102fd89b786a57cc69585df02aa85a982bb29c28781f509d98ea380e907d8cb8180a3077687d901d1ec36000c02aa01048903b70082558ac2d304a2f8e9af03f3b18cdd01d682e0f101a6bb849f47abcafb17e3eea90702aad11dde0302008919cddda2c51ad29091c91b94a9c98b1ea1c296971ee3dbcdd91fe88ebcdd20aaa7f49f0710aaba4ed659000b019401b70397008203c6cfb98b04a4d6bdd90272a99c01d0930303180006730102e2c7feab971bc398a8d903eac79983dd01a3c2b3819f0425cd0acd0302008920000601880101afcdd7910188cad1ff3ac4c7db13c1c2c904029bae1dac180005019e01edae91f705d8f7afa31eda90cdf911e8a0f5fd0a9e85c4d31bd583b1ff148ae880d5070fbfc54dd2030200892c000833010395038c008201cf9bbeadc102a5c5e9b1cf03d29abfb9eb04a8c4eabdf9046cbce601cdb525000c6d0103030600030303c103a7008203cff7d0eb03a19481a761b3e9c504a5e5daf901e685c39701b7a1f3d303c89ebbf1070289981ce90302008914e3a4c5ed1cc7e4e9911094aad2e306f6b6eccf1b8eb1a6a102a7bcf9c516bfb7b397070ec0aa4ca161000a5101030353f6aeff0199fbf9f15ebfafd501a4c4fac7040281b41cd60302008916c2b5d8f90bf8b5818d06d3b4d59707c0e79dd3029be6f1dd189d9ae9f112f89abdfb070e89ee4bf0030200894b00060a01010400810400190101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block110 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],353,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block109 (.cons rankEightThird13component_46Block108 (.nil)))
      22 425 0x7cec2fb0160b512c609000701e601aa07ce03000c01e60175a8d9970102cd911ec8030300891c89b692a905e7cec1fd0afcb581e709ade7b0e30ec2cdf0cd18ec9af0a11e8181b08b07129bfa50ef030200893b00082f010480d489c09f02d1dbc0dcd10498ffab95b502ea86e2b1e7047fc3db01d5fc1f000659010876010303060011d0e8bd0cfed4a10ad5ca931892cdbf15e9c3b11197af950eeea5870760c51299030200894ef283ab46affde717a6bf8553b1a6b924a7e7d71be5e29342ad9bb10705a3e330924b000801890118e8d3cf11c78ec50260df128603030f00052b01ce078b03000c2b0107c1a08d02d4fcc302c0b5af079891e50460f611e703020089030321e306ef1f00064d01063d0106d7edc70c8de1ed0261d911bf030300892f8ae2f916fad28d3999e9974db7f5d31388cddd57c6fbf11d97d3fb0705abf42ea4030235000659010303048b03fe00820303000000001ce9deed010597ec2e87180006390110d6d1eb14fee6a71792f0c505c7c5f907dbd0970c83e4d30e97eef1075ae1119e030200892a9da1c52df0b2970204fba92dcd0303008937002b0101000100
      (by decide) ⟨176, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block111 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block110 (.nil))
      14 542 0x303000003031ee50983008203030e0008049f0139b0cd9b72e5839547dfcf890181948583040392ac20a0030200891dc1e78cbd09b9d698a10fdba8869314d9dec9bf1afbb0b7b106f39fc3950d94f1b187071680ba55ab44000c03a50101d3f2a087ab01a4e78adb8546d0e082b917c5cad69304019a839701e1e51e001001e90111d7faf90ca8fb8d15ffd39705f2d3d30fc9abdd0a9aabf113f183fb075db513940302008944aced974aa4dddd02058df832d8030335000662017afaaef1c54dbb91ebcb019680ffb29768c1e2ac9d0414ee07b40302008902cbb6b2c56ebce6970202fabc1fc80303008910f8deaffb19a5f4f2f70d96e5ecb505d2f4e5a91a8f9aaee701f0fca1e316ada1eba10714d9a753c25a000a01890104ee03b50082030309edcdeccfdd0291c4ea94c10aaccde0f6f30baacdc9c59f07bcc988a7d10be9cdbdecb507fbc8fccee7070190f19201dcfb3a000545010b01c6010a9199950102efb91fc7030300890203060007f8e7c1015ffd12db030300891692faff179ce1f119b0afd51aba96c704059fef31c135000a4d0156d9ebfd7d82bed31cf3a3ff439bf6d50402dccd1eea0302008919eaf883eb119784b0a70ced8ac6c513bce49bf90f92eab29706bef6ded30294fcf4f1071388a051c8030200894700082c0161fccaaaed4c99e4bde320d498e3cf0af1b2f6c5040185b9e401d7e703020089200008160103030303060500070901020302000f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block112 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block111 (.nil))
      16 717 0x30302b2cee9ed15a798eee30fb0def8cf0cb5c1fdc50404b7a537821c000a4e01388580c74ad8f9a97080eaed0182d4e3cf040492f122a10302008901dffeb3f10dc7e2dce513bbd4f19f16a7cd9bfb1c9bbfb0b507b7ef89a90dabe19de3071d84975ad244000a01e50103030e8b03e9008201c6d0aadb9701fbda87b8d902e5edc0f3dd039af79dd19f0401cb9da501efe828000c01fc010602d20121f0bfbfbf10cfc9b68b2984cdb1b137ace995950dd6ef90bb3ec0f7878714eafd82ad0704bbd336e929000878015d97a6c99538f79ed7fb7ca988de87588980eced041c8808810302008954d38fbd02b38aa7a101cee993931c9bdabf02def486b10196b1de953290ca870703fd92229143000502d201c094fcab1bfcdee2e7078fcf86850caec399b9188ce88cd70efdfda3931adca296b1071bebfe5aa928000a02d1010c8003ec008203030b9403e60082078c85aeb6ad02fdf2f183d176e9d2aaa3099fe9ca928f0798e0abb8e1038acdee86850183c4cfacd70701c2f3f301eefc3f00060288010a02c1012cee81e32d82da952dac8af92ff7919930a0c1fd30b59aaf31b1acdb31c6858d31efb5f132848ea30a04a5b724a62e0006200106007a9689a702e3e6b8c906b787978d08a0d7c6af0446c90d8c03020089020320000501aa010002030203060007f8ccf3129e89d1025aec13da0303008937cc9aa52af1cab70204fbf534900303280006790178e1b38eef2aafa3e9e128a0bbdaa574c3e2eff70417b907cf03020089039b90c0e7019fdab3d3028be7bd8903c0e5d5cd59a2bf8302b1bcd1ef039dc9dba50703a9be20bb0302008904e69dc5d119e896a9c503ddde8bbf01ccdf979b0c8ddbc995449fdd890b859c8f830717a2b655f17100083b01030306a203c6008203a2ce87b703bceca2e303c9fbb0b90498d682bd04a5e5909304c083abbf04cd92b9950701a2f0fb01e39d03020089370006080102030200150101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block113 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block112 (.nil))
      13 639 0x30313dad29cf303f9f296bd0db2ca89d1128ef6839b0403f89e38ef1c000a04b90157c3f3d96199f6b774c5fbf37e9bfed10404a3ed23b40302008912fc8f99ef0ddfb3dbfb0b9185fd811c86a893a519b7fab4ab149b9ef6b711ccf197bd071dfb815dd84300082e0106340101a9d7a2a58901b1bdb5ab8701c189dbb78301c8efeebd810401e4b89701f7f2200012028a010604010600030331b7bfd78b10a9ba8cc71fb59ba7a53ad69ac7d90abcb3e2b728d3f697f337dfd7b2d1070496fb38832d0008790142c7f0c59960b783b6f71697faecb334878dde91041eff0898190005028001ccf68aa10288caaed502a6b4c0ef44a7ae8b6291c0a5019de5e4d901bbcff6f30704b2b222f1030200890e8aa6f7e71283e3e6d303dae7f6890fc79ec2cd019ea2d2830597dfc0ef17ba98a0a5071ee0e35ca65300064c010601fe011a9804800082030316c803f9008203f097c1f6d104b3a9efeec509cdead6eabf01a5b2c0d29b06bff3a7ce95078385d5c68902abd79cc2830701d7a5b901f49a40000e01f8010501ac0187f5bdd13fa6f9a1c5159e9893bf1bcaddbf9b329a9fb1951ee180958935b0c287830704aab037b528000879017fffa8a8fb63c6ca83b52ad58db8a90e9caf92e3041df2088c0302008901badc97f30394b38fcf639cebbd02d29ff2d12189cebf01fae0c69b02e7cc828907049eb122c0030200890caec6f7a51f86c5eda9188ceb80ab0efdfec2b70884a3d5b91adca2cbbd13e2c7debf071dd4d75ba571000844010303129a03f500820303089ee1b9938308f28bdcfd9f0494ee90f2ad068eecfcb18101b1cfb0a68f0284f9d490ab07b5c1c485b90701cfd0e101f1c5030200894000080a01020302000f0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block114 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],239,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block113 (.nil))
      14 597 0x3030fc4aba0ab01ded9d2850bb186b5b9109a9ce7930402ffe43bd41c000a03d9014fdcb2b9010495d425930303008903d8e5ba8704ad9fbdf314fd96e7e916fac4f3ad06ff87cda307d3c1d18f18a3b8fb85071d97d162a437000e03e50101b7b9c5e6b102ddc38f96df02b5ae81f7bb678faba7e90401e6e4e90284851f000e0285010602b50133a7d394f50cb69bcfb91591c0acdb118d9bdca719e8c0b9c92b9f89f48d33faaed1af070388c03bb42900087b016fe5f5858756f9f7bce925a1fcacad0cb5fee48f041d9508d719000501e101cce099df01be82a5ab02aaecfb9101e786bdf502d3f193db01c5939fa702b1fdf58d0704919d24ff0302008919b7ca94991abfa185ad1b838cbdf71e9a9191b31eddfcc9fd1fe5d3bb9120a9bef3db071cf8d061f055000c02800101d2bc04c4008203035fef04bc008204c4d9a58daf078fe698e5bb08b5acd2d1c107b0b399d9e508d5f9d3c5eb02bae6b39df703e0aced89fd0701e4efd50282fa41001201e5011fdbb8899718a593a7c314ca80f6d9238d92e5dd1fb280b4f317fbdbd39f14a0c9a2b5077fe11082030200890203002f000704010600030313e2a7e6a50fb082c1ab06cbb7f7b7029992d2bd0403e0ef39c3030200892200064f012ae4ddef68b7a98163d2dfa5219bcab70404978a23e9030200891bb3afb1890dd7e4cfdd06e9ff9f871eee889b831880a2eaad0aa4d8898103b6f2d8ab071da1c95ee443000a32010303030374b704950082019bbb9397bf1ffcc8d9b101b99defdd953ddfa59f870401e9e2ea01fae2030200892c000a0c01020302000d0101000100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block115 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block114 (.nil))
      15 547 0x3030195ce35e8008208faafe1cd4ccac8c48302fe8ff5ef46cea8d8a5041be309a422000502d9019fc399f501ce86d8b901e5a8b7db3596b3a74cb892c97afbd18d01929db0af0703f7fe27c403020089078f9495b31be58eab8f05c4d6e5fd02afdc87910cdad991ff659ed7db0b909be2c9071bc7f468cd51000d02dc01dad805bb0082030306e68de0f5e503c0eefaede901ee9fc7e9eb07b3e5a5d1f705e195f2cdf902bbf78cc5fd69a7d9c1ff0701dcdde00294e039001202e40173b1d5ff59dfc2f126bb9cd50ce989c70401b7a01283030200891a000502c601053d0106001cc99393c71df586a1b30fc481aea913c7dad7ed0596d5e4e306c2c8f2cf169fc0f3c50701afa711da0302008902030000330008028f0103031a98b58cc12893a585f514afb7c2cf08ddbcaeeb2abc99ebc502f4bee4f924d39ca1d30702b8963cf92b00087a015fdaf6cceb0bc09ca9a545d5b4a4d962e080a2b3041da408f40302008901f4aef4c377ae8cdf01e48fc8ed01c3d0f1c102b0b2adcf01b3b1c5eb02a09381f9070493a425f9030200891ccefddfd50ff6ebd99919f0bcfdfb14b3bbbac71ead8cdfa911d4fad8ed1bcecbfdcf071d86fe64b472000a4e01030301e4db04eb008203030180bf04e300820888e9deedd304daa6def0af079a9f8cf1dd05bd89e8f9f107fd8296fb9f04cebf96fdfb078eb7c4ffa90701e5f0ec0289d40302008948000a1701020300000303020306000203060d00140101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block116 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨193,1,true⟩],685,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 153 0x91601c901000c1601010700810400051a01a70100136501052a0107810401000006f90800061301f804020300082e0106f3020300050a01f204020300072101e70401000001f00d7a281a6f0616017318010c13000e3e01df0401000400100801092e01020b253b250b18154b180828181808220601121300050801080100051401030306bb04010000030300800303070f003c0101000100
      (by decide) ⟨342, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block117 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨193,1,true⟩],609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block116 (.nil))
      26 269 0x20b241a4112170712307e7830190e000a7401099b0200060d019a04020000098d020800050a018c040203000622010985040100000a2f29019001a21e05010c181e190c15000e7801dd040100002a01ca0736032018182f3117010103080d100000002f01981224160840480216181202050e2a00060101084001bf04010004000908010303008003030700089f0a000630019e040200001a170184042c7818093f18021204190e15000608010000000300050d018f04010000088b0700050d01088a0402000007ef020900053201ee040200004a0211036d0221074c018413370c0000004d0b030a227601d3110f0414190c24000b1801030307e50401000003030303070d002e0101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block118 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨193,1,true⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block117 (.nil))
      27 266 0x801cc013301a54d2b270f050d1d0630010c0000000012000728010ddf0406f10500062801ef040300000d2f723f141b612a66010a1000050801080002000614010caf04069d05000514010697040300000600053f01fd0406810400063f01fe04030300083f0127092d1253045c1808103008101701181204020114150005650101070081000000000b8d0a000561010b8c0405cf0500062001c60100126e0103030abb0405a10201000303059d0403001100050801064c010080030307001f662a020a114330131b32240604020110170009380109d3020000030309d20409281f010b1d03052818654a0e030e050100030304e9040400230007060103030303070500320101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block119 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨193,1,true⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block118 (.nil))
      27 263 0xa20010601a8011ad7040dad05000523010dab040304000661010303070300053e0118ab020005230118aa040c9705000523010c9502000901a30107380113f10200051b0113f00409fd0500061b01f80404030006500112a50200051d0112a40409930500051d0109920404040005350180000011cd050005390111cc0408e9020600054801e60100064801234214177c1f18141f2d030f060d00094f010303020008480110b30200054b0110b2043e1d2c2015231d3f101009050e0202011005010003030899040400000303030307000303370198092906013010031d010d0a1206011039000b20010f9302000003030f920407cb020100030307c9040415002b0101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block120 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨191,1,true⟩],685,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 118 0x7ff0200062d01fe01000b7d01062501d901000e4801051f01af0100061f01ae040200000500051501a501000c23010793020300050e01920402000400074b0103030789040106000f230109150106e3020005080106e204020000030300800a00100601030303030700010700810a00450101000100
      (by decide) ⟨342, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block121 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨191,1,true⟩],595,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block120 (.nil))
      30 118 0x303020016640109eb0200062701ea0404f7020100030304f504040d000666010c3f0109d3020300050a01d20402030006320109a504010005000c14010533010c0601062701080100050101050d01c70401000008a9070005080108a804020000030300800303070003030303071300380101000100
      (by decide) ⟨297, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block122 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨191,1,true⟩],493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block121 (.nil))
      28 197 0x303000012bf0600054c0112be0409a30500054c01099f02000e0180010e780101981a2e23342601951e018c04181701010e12000b7d010f990200051d010f980407d10500051d0107cc040404000578010000000dc30500061701c20406ed0400061701e1040400000d8902000003030d880406c7110005440106c40404000500060e010b3e01063801030307001f18481d4d3b5072063513190c11000b2c0103030ba30405d7020100030305d10403001100090801030300800303070700340101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block123 : (⟨[⟨3,3,true⟩,⟨7,6,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨127,1,true⟩,⟨191,1,true⟩],619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 138 0x30313e30401080006210112ad040100000600090101030fdb0300051b010fda02000854010ef30200081d010df1020300050c01f00100062a01000003030d83060006370103030c8d0400050d010c8c040200000bf30800060801f2040200060701c3020200050a01c2040200000500050801ab0401000003030b9c07e200820d004d0101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block124 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨127,1,false⟩,⟨191,1,false⟩],413,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block123 (.nil))
      41 129 0x30300030006200105420130890200000303308804020b000676012adf0401000006000c14011c91040100000600090101030000030314cd0401000003030d004001010639010303000000001cd783cfb703f4dd9ae307e9a4a8b91fa4cefabd02cde1b8930ab6efd3bf0eabb6e1950718e9896df8030200893300050101000100
      (by decide) ⟨206, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block125 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block115 (.cons rankEightThird13component_46Block119 (.nil)))
      23 442 0x30318e007ca008201d6c7e5f7028890e1fd0203c8d529ab030300891792fbe5c914f6c0de9d03c2c8f2c71db8ccacc30c84d4c0ed09e899b9c118ffd69deb0718fcd56daf47000d02c501c9b606ba04000502c501d5b50203000502b401d5b4046ae50500051d016ada02000a1d0149cf020005520149ce0424f1050005520124e70404000003030800080801030307000303008008000601ee0126b7041a202720222e0541011f1c04100c0401100501000303139b040300000303000022f5020000030322f40411bd020100030311ba040438001a01010c01e1010601db01030306000303060700067b01824eda87f3d15e86d482bf1a9e82d19b29cacee089041ad109c7030200890286dca3993aa9e0ad6986fef757c9b6b30186a6d4fd01e3e192910292beb0db0703e3a0284300052d01178dbda6af168ca9f2bb15cbe098c112c8a5fce51287dca2eb1186c8eef710c5ff94fd071ab6e26bdb29000a4d01030301d2b50688008203030188b105fe008205ede5f4bcc903afefedf19d0290f4eacbc701f9f7a6e9c35afca3c3ed05bfeaecf8c104a0efe9d2eb0701d485d3029cfd0302008947000a0c0102030200090101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block126 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩,⟨191,1,false⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block124 (.cons rankEightThird13component_46Block122 (.nil)))
      34 175 0x62301061f010195e503000501a5010195e4044af306000524014af2040404000a24010c260134a9041a9f05000526011a94020009570111200120db0410b30500055a0110ad04030005000a37010501960103031d9f043710210e0d0908183b1010011f10072702011205010003030ecf04030000030303030728000923010303000014f7020000030314f6040ad102010003030abb040400000303008003030722003c0101000203000000000700
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block127 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block125 (.cons rankEightThird13component_46Block126 (.nil)))
      15 378 0x3030fde0ac6008224daf6dd5dd3929f0202afd12cfd030300890eceb8e7e301caefb8ff0baee589cd04efbdcda10ed3b39def01cfe9ef8b0bb3dfbfd90710cdbb778145000c01dc010192a70ad10082030303abfaf686b503f9f3a08ef901a39fe1939b038d88dface736b5a0b1890184adcab9cd04a8f9b3bdef070197eb8f02baf03a001401c901078dffd5af098a89a9bb01f3c181c107e7ddfde55195d5eb02cd9fa9f70bdff1a5fd077980188927000c01c60107019801054f0126ccc18b4e80fda546b9d5d917bdf1f30402f2a72bd40302008918d8ead7cd1ed8c4c5f1018cfced83138c8ab7ef168bf7af811c8bd19da51f8bbe94b70714a09273c24300063301083d017fe108b8008201c2f9f7d59b79d1d1fb9501f4f7eac78901abcfc4ed830401acd6d502b1d20302008929000801010830010303030306000303060002b6a9d8f702cc9beaf902f8808efd038df2a0ff040183e9169a03020089000002030000002f000504010203060300160101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block128 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block127 (.nil))
      19 288 0x3030596fc02df9d00820a000d02b701820100050101032c88c229e5008208000c4c0106460103030600030500074c0115f511e3008203070007320109a5e41a8100820700062501030301cfc9b3cfab0167b38902c9ab030311000e01c6010670010203060002030607000564010cf00ae000827db0c9fb0184f9c4f7138ad2b529e5c3a901a39db0e701aae6abe338f7b9a10701fbc52dea0302008906ef92d5dd0182f592c11ed89b80f30d93c2b79f0a9db3d5d104b19692b501bb87b0e7070de0e779a258000a4c01030301809f0cd10082030369a60cb6008203ff9ff1a88b1affcbd1c70198c3fee6a501aab5a5e2d902a7f9d8f7b704a382bfa0f305a0c6f2b5d107018595bc02c0eb0302008946000a0c0102030200170101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block129 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨109,1,false⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 421 0x78fdc9da38506d3bce0cee90ea7bcc9f9eb0cf2de93fd9704e2beedfdf904a69fb1a9dd0bfa9f9ad4df071a94092e000501f3010601870102def7b2cb0484858f870cb795e503fbe0ab990492b1f701a9a08eb301fbe6fcd10721ad0afa0302008903030000030304de048b008200003800067c0104d0adcb8cfd0aa6dbb882e10d91f2aebdd301c5b9eeaeff04b0d0e4e9f10a86fed1dfd50cf295c89ac70759b0ca01cafe3100087a01053d01ec03dd0082050006720104c4f6bc9d049aecf3810485e88eb30387cbb2df02f2c6ce9102c8bd84f502b3b8a0a7070cb8bb4c9c29000639010303030316bee5edcb089a918cb58704fc89f7f8e507bfcccf990ba99987d2f704ed8adedab301cf83ca9e9107578b9f01c9d533000628010626010600030301a5c8f3ed01c584ace33798a6cf56d3dfc5040bc4874af81c000a32016597f1950382f4aad901d9bef0bb03c28cef870298d7b4e904b6b3eead038cfeb48f070b9ffd4aa903022a0008140150b6ec91010afdad4a820a0008190103030293dfb9b95bf59393020adbe949b60303008900000000010400811d00210101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block130 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨109,1,false⟩],401,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block129 (.nil))
      17 711 0x3037edaa3a575cda4eb63b3a7f75aa6a9bd0402abf51efa0302008916cefef7e3129daad6df02848cf7ed10eff7b1c156d9d2cf18a5ecceab088cceefb90710b3b551f344000a7b0102f4dcf9ed03d1c3f0cf0272e7f901d8d903031300096001c1c4c6bd03f3c5d9a1048cc6a2d30195ec97bf01aeece0f101e0edf3d501f9eebd8707029f841ed30302008906eb86a28b1ac8e9c0c708b6f3f3850bcecf94f915bdc0e4970d9abce5f31789aeb591070fd99d518c55000c01a801058f03ff008207d3d797eeed08f29abbfe91038dc9fcc9e306e993e8f7cf0184c3a9c3a102a386cdd2c509a69ab19697076df0cf01d6c837000c01a8010701cb01ef8492d102afd1be8541f2bdbf0283dabfdb15fbbf9556c8eac90384f596c307028f8b1e9b030200891baaa1fff7128c93aa831bbdbfcdb91be3fae8bd0994bfef931bf798b5ff09a7ddbcd5070ee9ce4ff752000d01cb01d903f600820481b9b9f38106acb8e98eb507c1f8c0dc8f01ab9393a6ab02c0d2eaf48504ebd29a8fb9068191f1dd930767e3a601d3be36000601880108018601060001e399b3c78525c3ab9f8b029cc18cbbf75eeb8493fd041da40a820302008903030600030301b8d7daf302d9849ccf018fd2b8bd3dc7f3d103a7a699bf14c2d19b02fea0f7890701fcf71dcb030200890283fcc78511a582a1e90af591c0eb56d497d716a7cad3b909c7e991bd0397f8b0bf070deac14ea37a000c01900104a403ea00820ce9a5b5d88304e882b7c69f67b0f8bdad04a38cbcc88122bafdbf8f0680fa9ecdab0280a8dfc4b90760e9cb01cf8d3500064f01064d017bc4facf7590efa168a8d8c561f4cd970401f7a61db9030200890dd2c9c78904aeb6edfd0ddce18fe70df190a1a3179fbac38d0dfba7ea8117a9d28beb070dc38a4df643000829010303030302a0c085859f1b8abd97d16095acacb503aad5e3aee7045ed5c801ce950302008925001f0101000100
      (by decide) ⟨200, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block131 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨109,1,true⟩],727,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 286 0x3032bbdbffb0ebf95a90201ea9724e210000677010bc907dd00823dfd8cb6ad19b291dfd1518bb4a2a377a883fa8f1b83e6e0e1018ab6abe6852e928eccd70701e78424cf3000067d011ec8f90101e3ab24c203030089119cd88125e9a3ab0201df9124a90303008910b4a4a325e79ec10201dc9a2497030300890db5e9970101d8e2248b3b000816010c93f79525d5cdc70201ca9f23be0e00063a01064c010d95cb96ab16b5c7f88528f5c1bbb93295be9d930401bbdf22df03020089000023f499c90bfc88c30201bab122d92e000614011ee3f78b0aa1a7d90201b6b122c90303008912000501010326d080dd0cf0809f0201ab8f21fb0f00061401218583ab0b81d6b90201a49721ce030300890303010300811800550101000100
      (by decide) ⟨363, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block132 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨109,1,true⟩],601,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block131 (.nil))
      36 563 0x30303031be9e9cfad04a8c7dfe323a1f2e7af0be0d0f7e5042ff50f990302008952b8abbedb149a8ad6d732bd8effd56daaffbbc910e9daaac74dafe2fcc36bd2e7a5c10702cfb3289a4a000801b9016fc48dcf09eac0b9a11be0b990c524dbb5bc970402cc93288a1900064c012588a1f1e30fdab5cfad0cadb5fba11eaea2c9cb042eb20f8f030200894096e0d4f56de385dfb908cba4d0db15b2a09ca72c98b2e1c959e4d7ec8d70caeab1af0702c4e428814600064c01189df4fee724d7aebd8915ba85ce8d21f3bf8caf042ce70efd0302008934b596829164e983b0857d82fa86ff11bcb280db29d6a8d7d55a8a9685c972a48cdcc30702b9d127d046000822011ecbf8bee71cc6aeb98918bb9aadcd16b5d0a7ef0402b3e427a91a00062801070101030b87a085dd21859cf4f32181f5ef9f0b80d1fab50402a39c26e31b00064c0121c698dadd07b4e78eb3279a8ab2bf0d88d8e6950428de0ed1030200891ca99b858b499486fec75fc9bcfba561d985ddd9788ebbdab720c8acc9f336fde2c6d107029d9526dc4600060196011cfef08715c096d311e0e9f926b5b4cd22d687f31b97aebf17b881e5070296b626af030200890dd98e93010292ac26a103030089030316b5e5fd16b0c0a116adedb3169dfc9f169ba9b1169683d51693b0e7070285f125ef03020089030303030dd107fa008233d9b98fbb018ad8e8c4b7289af3c4f5119de8afe93cddc08aa705dfa2e5a3319efabfe10701f8ec25b10302008900000303019800450101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block133 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨109,1,false⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block132 (.nil))
      34 427 0x12e4f8bdb70b95ece3f91af5cddbbd13a6c281ff043e8f1186030200891896a9ba811be996c1b51dd2cd858f28cb949bab2ab4cadf852e87b7e6b92ff0eeaa930703b2ee2d8e46000a5e0113c295e3f51de0ddbddb11b880d5a71bd6c8af8d0403b3d82cf61a00083a0116b8dbb51ce7f0a70203b18a2cc8030310000801f70110d887b7b301d2f3d1fd05c882bd9118c2a58ddb0403b6802c901a00085001030311c9dbf8c302caa3c6cd05edf3fdc11890fce6ab043e9a10ba030200895c8fa6e09510b09c83d953a5a789bb41d1a7dc871be1e2ade938e7a885ad12f7e2d78f0703b3bb2bc348000801bf0101a6efa6a510a7bcd0eb0bf3f1d3871af4befdcd043d9e1096030200895497b2afd353e0c38caf1dacb3f9dd1c87e68ff1528585ff9f51ce96dbfb1b9a87c9a90703acd62ae646000635010efae6e51caed7b70203a0ae2ac80e0008390119d4e8fd08c1aa99d31990d4faff21b8aaabd504038bff29fa1900063c01030303031cffe8ff22a9c0f50202f6c529b8030300891600050101030cf295bff105cad39d9f1efaf88ffb17d3b5eda90402e0b028d6030200891f00410101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block134 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨109,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block133 (.nil))
      32 343 0x303030326fd129e008226ea9494c335db83e6df15addec6ed4280adbdc121d3889dcf30c3f7efeb1096d2cff9070382b031fb33000a01970106b79aadf70df7cb8ff90292b3b9fd09d2e49bff0403878431db1a0008730114d2d9f718afe09d02038a8d319c0e000a01d4012ad40fd000821c95f5b78309b1fcbd81020397de30c203031800063d01050101032cf50e9f00820ca4f484d12ea8a89cc513aae1c4bf21b6bcc49b06b8f5ec9528bcaa84890dbee3ac830703a2972fc130000a240115b58f89c5179de9ca8b1aef9ecb971cd7f98bdd0403a3a12fa61a00063b010651012ebe0d95008232bad4eaaf1a82ecfcbb3bccc990c14df0b1dce513eeeddaeb5782a682f71d80e280fd0703a98b2ec82f00083c0103031890aee111f8a8cb0203abb82ea203030089000003030303189ca1b3f912eba89a970889b5e6d302d8bcccf10403b0842dbe0302008938003d0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block135 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨109,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block130 (.nil))
      15 593 0x3034a92cb9b038acbbb9702bfa9a99502d2d9d1890287b7bf8770f39b8325d189810702e7aa20ad030200891b809d9fdd1884fbc6e108c6f78bf31bd5f99ddf0c97f4e2f1099cd389f515dfb5ebe70713d3a855ce55000c019e010381a5faf9ab09e6f49cc3e707b9e7e6898504eb84ade8b902bdf7f7add709a3c698f89306f6b9e2bdb1070189c79a01e2c132000d02c30180bedec108b6a4f502ab8690cf018094f4eb03a2e4e0c52adca6f902cdac92d30702dbfa208c0302008905bc81e6c71088e4bd9307aee29a890b94a3818d02baa0de830d8783b4cf04ad8191c5071383d654f653000c01b20101c7c59b8df107b1caa4eee50aa6cce9df9f04b58ed1f1fb07aa9196e2b501bcafc5fba904b1b28aebe307018599dc01e0d732000a01a50101a6f3f2d4cd01ecbdf196c302f7d1ee9aaf03bd9becdca5042be70bb90302008921000601860132c982cb5df893e510edd6993c9ce7b30402ca941fd603020089149f91d18d12a484cfd103a68ac0c319b5cad8ef0ab7d0c9e108bcc3c8a515bfb0d5f70712878c53e7030200894700093301d20495008202ee98dd9edb01e3f7e089d503cfad91dfc902c58c94cac3047eb1da01dddd240006019001084c010600030302d0dbac8962969bdd03e8a3ae87029a83d7c301a2e18fad03b1cbd9c102baa991ab0702b4fd1f8e030200890896a495870c87d990cd0210f2f052a8030342000642010303030305e70488008208efdaa1dff90bda86a58c8d06f3a9e1ae9702fac8e0cad30acbd1a7d4dd7e98a098f108cfa0e7a2fb0776a49401d9e4030200893e001d0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block136 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block135 (.cons rankEightThird13component_46Block134 (.nil)))
      22 450 0x11f1c88f0103ac90228803030089020f00050198010485eefce548efe6eb10e88c86f70dab8cf0fd0402b5c635b819000a410165b696f70103969621a3030300890fc895b3c9088996e8fd12aa8b928717edf6cf83068e83dbad1acfecadc108eff9b9eb07169b9d588537000c01a60107a3ecdeff399b81b9f1019d89aaefd501cf80bfcac704019bbed001e8f91e001401a6010dca91ccc70d97be87a90cb296fced0bffc3b7cf0402c1dc34fe1a000a4e01529c8ed52f95cabb01808b8ac75d84c6ad0403849320ff0302008914d8eec5d301848e84af139ac580bd109df1f69106b3c1d5bf0edfc8b0fb04f59890a907159d8657a544000c01a6012dd180b4c502a9d781df8b02c9eb81ec976df980cedd040194cbaf01e61d0009430108780106000303208013d1008214a3d7a8890be9b292dd07cc9fc88737e8f7988333cbe4cdad2b91bfb88126f4acedab0702dad933fb33000a390121e113bc008249bdeeaaeb12a3b7a3a741bbad89c531b6aac6f915e98f839729b3e9a5d30de6cde1f10702e4ef33c52f00082601030303030df19cd99907fa9fa8f715d8d3c8b30fe1d698910402ed9632ef0302008922001a0101080a0102030200070101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block137 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block136 (.nil))
      18 525 0x2bb2b5eb1f95d08d02058094279703030089020306000affe2df0104bfcd25b203030089030306000203020306000bd4f5c1ef098994a58103f1d1eba501a5f0ceb70401d9e438a24800065c01030368b881dd0382d2c0c17df0e4b301a8e2a9df02b5efc99101be9b8cb502cba8abe70703b5e023850302008915c6a8b08b0b8ca489e713efd5c58510c2afeef919a5e1aa970eebdd83f317cf8ebf910717f8a35cda56000e0195014dce04f8008208888bb1c6cd04d88eb5d0f103808ff7d68302d883e5ecef018085a7f28107b7f38df4a505dff4cff9b70701bde3f501f5a33800064f010979010504010000030374dcbbd10103b7c922e8030300891aebf9ad8f028fc0eb9b11e28be7811bcf97f7c50fa0fbd6cb12c5aab1b706978e90bd071885855c8f03023d000c01ae01029799e2f4891cdeabec8702f7d992cc837d9ddbc4810401b3baf301f3dc1e001501c0018234a1beead525929cdc993ee3d0cefb11b5eaa3c72b879e96a91bf7fc87ed35c9affacf0702908036dc030200892e000645014f92e8ff5394a8cb02a9cef4f102b5d3b3d5639aa6fb679be6c702bdd6b2ed0703b8fc2289030200890c80bf8af116d684c1bb02188ee75a9303033b00083e010303030304d2cfeeb2cf03fac483fbdb03cebe8ee0a101c69acfbbc5019a94daa08b4288efe9971682facddd0701a8e7d201eec1030200893800080a0102030200170101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block138 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block137 (.nil))
      13 427 0x4000502a001ade8a9e102a5829cd501aedcb5ef01b0c4ce8b3a9ee7a501b1b8da993b92f3b30703a7e8259f030200890693e1b58f14dcbacfc5021796d962c503033c000c019c0103829990f7d102c8fddaa3c502acaffef9bf0180dddafd9b648fffd3952af4c8ff890ea6edd5830701b99dab0284dd2f0014018c014fe33bb0008203034fb5ecfd15d5e6931abcceff5983bed50403abff24fd0302008915db81b9cb18dbf6fec71a9cb1e185079eab939908dee5f5d70bdfdbbad30da0969d910717b3fc61eb4b000e019f01029e86aac3ed018af88ee4e301dcd5a9cecf49c78defc50401bad4d40282ee1f001201b80103035ab63b950082030301cfbac8ef02dfdd99fb01f290a88102b7bbe6a501c9eef4ab02da91c5b701ecc4d3bd0703a8fc24ec0302008913fcd99da90ceeec8ffd09a7f5c9a70fff95be830cb89ef7ad05aab1ea8101e3bba3ab07179ee661bf60000a46010303030353ea05c5008207effce1a5bf038bf28d848b0591e395dbb108c59ce4979501dba1879ebb05e78398cd8707ecf4a1a4ad0701bcbf860281f90302008940000a0c01020302000b0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block139 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block138 (.nil))
      17 431 0xad1afacc5039a8fa2e10fa6a9a6bb18d09d9aa7058ce38ce91da597949d09e1dd86df070194ee11a40302008902030000310007028d0105430130c9fecd01038fc926d50303008917d0cab2f308dc82adef0fa291f9dd1ac688a491058bb0d39f1297cfeafb18dddfb6e90715ed8566a737000e018b01599c06ac008201edf0a4a0a52092e787ab02b4cc9be5b766eedeccbd0401b392a0028ed7240010018401064f0156f0dde311c2abcd6885cba122d7998b040399a1269c0302008911d4b6d0d5108aa8f0b901a4eeb1fb18c7acae8709e1f1efc90897e48fad15b390edcf0716b0e7659143000e018a011dded3eaf3018cb9b588bd09f4f1a3d178cfd2c19b0401b4acb6028bc91d001001a501065701060003030605000648018203035b9e94e31eb4dca10203a39825d40303008912ffe6edbd1bcc81d68111f1dbbbf30fd5c4d8df05fb9ebed10ec7b9a79504ed938d870716f6ab63d03e000a46010303030356cc05ef008201a4e0d2f58b06b9a5c882c704e3d19be9a503a1c4e091d901cbf0b3f8b706e0b5a985f3058ae0fcecd10701b7aafa0287cc0302008940000a0c0102030200130101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block140 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],227,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block139 (.nil))
      15 478 0x693e0b48519af87a8b11684da8cdb0286cae6d718cc9ef6d911f7c4bfad0ecd97a3d70759e3138e030200892c000601b9010c01bb015ef8fce725a2c9d308b7b0890181e2b38d64f799c32ba0e6af0eb5cce50730d00fbd030200890327000501f80111bbfedbb7189bd5bb830dcb8d9cb905e9aa9ebd1799c99cd301f8b8dfbf13a8d7ddd5071394ed6cb129000f02a701a607f10082019bc4d2eec101a6c88fe7f504f8828ae8cf05998cc1d4eb01d2d683cdc501ddd9c0c6f905af93bbc7d30701a3bce9029ee0370012750103030203060002030609000536011381849b5eb5c09528bbc0890dbec0830402f1c0288c0302008918f8f1dff508a8a5f5a702149ac16a8b03032c000c0197012489a7beab0294f4e7d48576d6d0ffb927c7c5d5930401aaf3f60298d81d001001b201066201018aa2f785028af4dec901b0afcfcb01fcc980d701a283f1d902a2d5d99d01c890ca9f0702f9a227f7030200890eb284b9c304ffdfc5ff0ea780dacd0e90f99ce117b89ab1af0e85f5bdeb17ad96d2b90714d0f469d356000a4601030303035ae7078c008203c1e1a6cef504d69b8d81b905a0b8809adb0195f5e29aa701e092d5b3c902f4ccbbe68d03bee9aeffaf0701aafca20297c30302008940000a0c01020302000f0101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block141 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block140 (.nil))
      14 345 0x20302000702ee0106019801a89e95cb388a87990201f4812bf80303008910a6d8dbd5179cbec9b90cd6fdf1fb05b7c89ec716f2eee3e901e7edb4ed13a393fa8f070dac8874a23b000e01af014ffd0beb00820485d0fec5b337e7f99b8f01e0ecd4f5fd03b796beb79104e09b9a91ff0192b294e7db02bbb6f0c2c9077dffd902b3ce36001001a901085f0101b8aa9bd701cfa295835389b2990197f19e9d1bd8bbb332d0b4df01c5e190f50702a89b2ad60302008915f0c196e1048eeaa5d5179ee689ef19fbaff08b118ac4b7c51ba9d4e39912b8e9aad3071099c370f45300063e01066d01030304ae8cdbe6a70695b9d5f793399ebe8fc905efa5acc28d138a94dac301fab78eebaf02ee8dcbf3e5070190d1f202aade03020089360008010108250102a9e487ed03d4b285b306a9ce80bf07d49bfe850459cb13ba030200890000020300000024000504010303060300100101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block142 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block141 (.nil))
      17 191 0x3030200060401060003033bee138e00820a00055d010504010203060300051f0113c7baf30101c7e52ced0303008903030af6c7148915000c550169e3e0b69b01a7cc92aa9523a1a092896189d28683046ff3dd02b9fe1c001069010a1f011c8910ed008203030800060f0107bced12e200820700063e010303030305a1c2c6d2e505ea94cbdee906caddcceb01e0c0ecf0f70284e9efb6f902cdbbf4c2fd02f1e4f788ff0772b0cd02b8ad0302008938000a0c01020302000f0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block143 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block142 (.nil))
      22 112 0x2030400063f010751010b3301020306000203060700050101082b010840011be8c540e805000a4801080e011ea819fc00820600053c010504010303060300070f0103d6d142880500061701030303032d8819890082030313e9bc1aa8008213000a0c01020302001f0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block144 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨103,2,true⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 349 0x303408deb81f56ba3d8b0db40b7a7c4876bcd94f2ed04019bc616891c000620010980b78f997da6a1a8f75bdccb9af34af7e093f1040190c015df1a0006200141cfd3e0dd60d9bd9dd315eff1a09f34f9dadd95040188bc15b71a00082201018da7c2e1b70ed8d5d0b92f8d96a0bd3fa7b6c8bf047faa14ff1a00084001778cfcd6a95cd199ede727d9d49ce30d9df1b4a10475c514c91900061f0119cfc7cbdf24d4e5ff913adfa2e5f545e4c199a70472c314b819000841012fd393de8701ee91fde944d7c2d0ad16f2c0f08f0467c813f719000620010192fa99faab72a694988530fe88d3b910aa82f1930462d413d8030200891e000501010347ecd7c9d370ca82dd9d17f9c7edf140d6f381bb0457c2139d03020089058c888cc5018ce5f7eaeb3cabd7f6f7148ec7fcfd0453d712f4030200897afc8ed8fb10cb89b5b5019fc9c7f5a93598c2d1e30451a312e7030200895a005b0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block145 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨103,2,true⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block144 (.nil))
      36 224 0x2cca78b8501c2a5a38303efe3e58702e5e1fd850402be931ab61a000e5a017784929302a19eee8d27d6dbb101d1f1b7ab0402aad31a9218000d5b01062e01074f0104c383baa1048aeac6e7039ab8dff302e29fecb90401f9ca18ee1a000a270103030600558091a302f4d2b0cd02829de09104a1efffbb0401de80189603020089020300000203020306002b00090101035cd58688bf12fdedf0b16ec2e4a49524ebcc8c870401b4f316fa0302008918afced9ad2df7bbbde359879586cf6ecf81eb850401af9616e30302008903030340001f200102030200270101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block146 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨103,2,true⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block145 (.nil))
      29 192 0x614010303489a1bc900820800051b01087701eead81af010390901f9703030c0009018501c3efdbfb698cc9e56bfac9a902c9cbdb83040390c71ea317000b34010763010ce5048a00820600052801ec87b1bd7bf1e1fb79ad90bf02e6fe8ec504039b961d8817000a2f010303020300092f01018adce5d903f2f4b8df01d5e8e1bb47a2f5e9040399b01caa1900093a0113060102030303060008fdc49f03bebc979101bfac89f53fe483a70402c9f11adc0302008902032400370101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block147 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block128 (.cons rankEightThird13component_46Block106 (.cons rankEightThird13component_46Block83 (.cons rankEightThird13component_46Block94 (.cons rankEightThird13component_46Block143 (.nil))))))
      23 106 0x203020009018601050601060100050801126001083e0106040105000203000536010303060300082801a0f480830aabd4cded018afc80810895dccdeb0410e1b177ec030200891d00060d01050101030602000b0c010a13010203030305000303050900180101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block148 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨101,1,false⟩],493,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 286 0x30306c404f4008201a2edc7e901aacfa6a701ba92e3a301c1f4c1e1040bc8be4ca30302008926000501a2018304b40082030301cbcde594df59d7c3809103dff7e7e6f502ee81c5d2a70450fbb201c9e625000501b501072a01073001fe04ec03000601b101030304d904ae0082030304b904a00e00061001073a01a90499008205000601810105bc04e2008264b586d72084d79966c8c79d229897df0401bbcf1c94030200890303058f04d000822800072601b004a600820500061a01059504d600827ff2cdaf0109e7da49a00303120008290104ff04d3008201b5b4e3d97581c1b701ccfee9f3018ccbc7d10409c3d148ec0302008900240009120104dc04ca008203030500000b0005040103030600010700810800270101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block149 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨101,1,false⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block148 (.nil))
      19 408 0x387eed8b88d02f6959cbaa302d2e2a4becf02c188e8c0e5041c9d0a851d000a01980109b3059a00825fdde4950186ecfafb1ff4cc874783e2ed0401fbfc1e8f0302008906d9d1add3059b86b1dd029df0b9f15fa5bdfb040de3e94fd9030200893e000702a101c904d30082030303bddb9a98c5029be0e9cb8b048e8389b89702ec88d8eadd0460bae201d2ef26000a6d017ccdcda7e560f59fd7eb29c4c4b7f70dec96e7fd041ab709e3030200891d0006520108e7059400820185ecd1fd010db6cc4f970303008915000501b401a304ce03000501830183ebe8e4c303a59ae0b8ed03aaac9ba1c1018e8edeb5eb045dfe9801d1c01e000c01810103030600030307bb05850a00097b01c704c20300056f019b04b30300057b01075701078e04fe008268e8c29d7cb690b301a3d1acdf01b79efaf5040c92854d9a1e00062d01030305af04bc0082030301c0dfa6c7cb0fed9dbee50289ab8dcd9958b984c4b30454fea301cca3030200892b00062501030306e704fa0082030305000303059804b90082030304f104ab00820303061f00220101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block150 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨101,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block149 (.nil))
      18 364 0x30316b705e606000c02f9010cec058f04000702e90107760115bc05d900826588998560d0978b57e0939753a8919d0402b5e21feb03020089669a96e304bbf9d7cd0393b4dc8106e9949ceb0410f8b0549f39000a01e3010af605840400056e01a0a7bbcdb503f9e8e6e49b03b1ffd7c9e70190d59d98cd0476cad301def31e00126c010fea05c7008231b5a8f970d0c397488f88930187aaa2b10402a4c71fb1030200897cbfc8d7010ffff5538503032d00087501099704f60400057501ecc3cac1e96dd0cb92a779c198eba30384a4e5f3e1046fffb801dbda1c0009750107060106770103030bfa05af008213e89f93010290fb1ede0303008904bca0c28d04b899dde304b08c958f04ac85b0e5040ef6e051a83000052f01064101dd04e40082030302b0f088fcbb37e8ba87f565d082fee9038cbf9aeaa30468bfa101d793030200890000002b000510010b8c05aa04000a1001030307ae04e0008203030303060d00200101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block151 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨101,1,true⟩],813,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 192 0x303030318f99ee7b91edcacced72aa2c89d933085d684b10401c99224861e000838010bf1cdb30101c4ea23f50a000c700128fac7d4ed25e1c6cfe31fafc4c5cf1c96c3c0c50401b8d623a41a000a240106c6d3d8db239fb6f5d526aec2f1c90ce4ebd0c30401b19822f61a0006500106240110ebaa950101a5d822ab0a000610010eee91910101a0ad228e030300890e000b01010319ff9cd8c935bac8d7c730c6dfcdc31097cac4c1040191e621a0030200890000030323004f0101000100
      (by decide) ⟨406, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block152 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨101,1,true⟩],673,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block151 (.nil))
      39 253 0x30310ffe2a8df28ff9fc89105d5a0e2f51dd4de82a70402acbd271b000d01ec011f93d5bdc5189dc2be8b0ab19cbf9703bb89bfdd04029ad027ab1a000a240112b9ea93b31cfdb4b9fd0693a3b19110d6edd7db04028cc726eb1a000c7a0125cf9f90cb2cb0f4ffe50cc58ab09913a6e09fb30401fcde26991a0008220125fde8c4f50490eac8db1bf493d8a727e5e8a08d0401f9aa26851a000832010be5fee90101f0e825de0303008903030abeb4dee32cccbcdccd138ebecca106afbfc48b0401edd325cb2a0008280106260110f5e7b0a50d94c297ab05d1f7e5b701f0d2ccbd0401daa124ee03020089000020000501010301004b0101000100
      (by decide) ⟨336, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block153 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨101,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block152 (.nil))
      38 168 0xa2c010ff08dc1ff10a8d0f8f11199d7e6d511d29b9dc70402adbe2b861a00157801a3f3aed307bb91a8dd23dd9388f10bf4b182fb0402b39929e219000c4a010192a291fd1ed8f9ecd30d93eb89ff04b1a3d8d50402b3cd29c81a000a240112e6b3b5f912fb9cb09713a4eea4d313b9d79ef10402b5c029951a00082e010b0101031fa0e8de8318a7dfd7ad0ab5cdca8103bcc4c3ab0402b3e0289c030200891f004b0101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block154 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,2,false⟩,⟨101,1,false⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block153 (.nil))
      33 241 0xa01a90117bad8fac70bfa998ba911a0dfe6ed05e09ff7cf0401f69330b01a000c26011c8994f6911c9abbc2ff1cbd88dcdb1cceafa9c90401faaf30881a0012550108c7a4b0e910daedb3a702ed8c90a30b80d592e104028bfe2eee1a00082901082b017abaf4850ebdb2ffcb0acfb7c2d71892afce9d040293972ea61900082d010501010305000303030306fbddd39d05b5c8ebb302a99f9bdf638ab3f504029fab2d9c20000a24011b9a98998b18f0ea83a5149e8dd7d911f4dfc1f30402a59d2cbb1a00082401030313d7efefb50fa7f3ba9b06c7facfe70297fe9acd0402a5b42c9c0302008920003f0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block155 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨101,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block150 (.nil))
      15 535 0x1b5b0a9fca10180fd9aacd566e3d2c4ef02a29be2d08b0288829ae8a501d3cf8b98d901b9b5c3b0f30719a008ec0302008977adeb932ca7c89d27e4ceb16ea7f7bb0402ecac21ce030200890794ffcfc501dce1bf8b0894ad98d702dc8f889d0413f6b858f866000c01a201378505c4040005039101f48cc7b6a302d3fab7a38d0293d696fce101f3c486e9cb040194b9eb01eba81f000a6e011aee90f1f3018bd18382af14f28d91bd08fa85d0d101f0bbedd1ff02fe81f09b01eabfe9f1c90719ad08e3030200897af6b9e91deda4a7018bcde0a32ec4cae10402edee21ac030200890888f9f5df03b28895b102d8a8d1f506d5baeee704148183589c64000c330122a105ba0082030301bd9d80cfd95fe789a2b702f3a6cbbff30295f0d492d104018fe09801e9b427000501be010b49016d8bcc94b147c3da98df74a3dfd1bb4edbedd5e90418d808d403020089030306c104b8230005160105180115af05a9008203031191059500820303060012000673010303060040de8ec58b02a1e9fddca701d88188bea50191e9a2ddb94880adbfb702a98c9cd6d301dfa3a7b8d107178e08300005380168a086b12e8cabdf579dc7fb1d89eda90402cdba20a90302008906c7aa96f70783859fb907fabbb0bd08b696b8ff04129e9955c1340008300103030ed005940082030302fccfeae8a1018484effaef7eeff8f88b02f2a5fce2d9047fd3b001e29f030200892c001b0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block156 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block155 (.cons rankEightThird13component_46Block154 (.nil)))
      33 144 0x84b0145e53784008206fec1b2ef05b7ddc48102aa95e6a563b1f7b70419bd098303020089220005130107170101c3cc05e100820700050e01070101062401060003036bc435fd0082030379c92f88008203031400050c010b100105000200080601000002000501010318d19aacb90a8c8ec1d7089b88e49314ef8ef1b10401e49031ae030200891f003f0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block157 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block156 (.nil))
      16 202 0x30317a107d608000f01c601c1f306c404000701b3010b0181010646011880079a00822a8fd8972fadb2d939e8e7dd3f86c29f0402ea8323b20302008905dfc4f9e103c0fca68f07d7eefc8b05b9a6a8b90413e6995dd33a00053101096301fe06970082030345bdaface7368588b1891794bab9cd07dc93bdef0401a0a6b401f7e30302008927000e47010cfb8fc30103ce8523b203030089020f00082701820303189306e207000c1301030301c3ea05ee008203030303060e000b0d01020302000f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block158 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block157 (.nil))
      18 333 0x53b01ad09c900820303088206870b000519010969019b07ed0082030343d207c4008203030610000b01840106460115b509b700823eabba8749b9ede95fd6d5ad6ae5898f0402c8c126a41c000501b201a9d984d101cffdd99f06f0caffdb0596efd4a90411fbcb65a419000d01b201b6af07e104000501b20190feaefad749e191a199029ab1839e9d01d393e5c4df040195f4ea028bfc1e001201b30129efa3eb1ed4ca8d0205b2ef28da03030089020306000fc083e70104ed9926ec030300890303060002030203062d0005460117af07ea00826591a3a56aa1ddab74c2d1b779d38bbd0402e28924b3030200890399d6a8c306ab8c81ed03f9f3b7a1078ba990cb0413aec260a73a000a3501030301bef406d20082030301d5b283bb9501fc9db7dabb02c9f4a0998702f0dfd4b8ad04019edf8201fee7030200892f000a0c0102030200150101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block159 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block158 (.nil))
      15 267 0x303139f0ab90800071301086001a9db08f9008206000512010d0182010303030306000303060900067801960aa5008230c2939b0102b6b8278f0303008902c1f1a9857f9ee7ab06cdfde197058bab9fbd0410fd8867c02c000d018501afd408b40082030301d69db8f88301cbfdfb9dad01b7beffe88101ad9fc28dab04018ff7900291eb28001001830106460114dc09f100825bea908916c5f28767f6ad8322d28f810402bff826d80302008906aaf6d3df0380befad104ffd3c5d501d59becc70411bfc966af3a000a3301030301b2ba08880082030345c2c2dfb902c1aed9eed70189dd949d932df4b1b4b104019382dc028eed030200892d000a0c01020302000f0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block160 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block159 (.nil))
      17 261 0x303020306000203060900063101b80afa0082030307000b01ea0193810bb80082030308000e01f001083a010fe40af4008229aa98a50101fa8329bd0303008903a5dccb9b03c38fc8b503fdf5c2e9049ba8c083040dd6956de02e000533010801910194d00b940082030301ebf0e3abfd11a1d1b6d301b2acb89bff0282f1ebced5047da5c702a2b103020089002b000f770114c6f3d518b9d2cb209f90b714fefeef1ce4bcdb20d79bd113a1d5811794b3f71ef9f1e322ecd0d90a08e4c92fc20302008903030600030306390005180112ce0ac80082030307de06cf0c000a1901030301a58b09b60082030344a008fd00820303061400090b0102030200130101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block161 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block160 (.nil))
      17 293 0x303030303f3b53aaa0b00084c01448a1dcc0082030303033fe4b718ff008211001202910123adabaf2e9195c143d8e9e54ebcd3f704018af62caa16000601ab0107ccba1ca5008207000601ad016393139d008203030192c4dbafff71fcc788f130ec9ebad510a48a93c70457a8d502b6ab24000e01ae010838010ce704b30082030305090005040103030600028fe8a2bd059ab2c1b303afebe8b706bab687ad0401bbd413ed03020089220005760105040102030603000531010d9f0b99008227ada3f932e9f19749e38bd3559fd8f10401d5a12ac70302008903030bd4e810f60082290006310103030183ec0d99008203031ab88ad9a93493e892e767cba385e30181a780bfa10470e18f02a9f2030200892b000a0c0102030200130101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block162 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],157,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block161 (.nil))
      21 120 0xc08010c4e01071201053e01054001066c010510010ddc069e00820303050900050401020306030005200103032ad020b906000627010601000b2e01062201030301d7e37ad10082030331d420a300820303030331b4c621a300821c00060101060601000000000203030306000303060d001e0101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block163 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block147 (.cons rankEightThird13component_46Block146 (.nil)))
      27 92 0x20361d5a8c1010499cb67a10303008910000601010740010706010528010a34010708010606010000000002030deb06fa0a00060c0102030de906b20082080006060103030600030302030609002c01010504010303050000000600
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block164 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨97,2,true⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 260 0x30302ebd8a2af1ff4d3f0c15a86cb8ce5778fc6daf70401819115da1c000841016c97cad7d70182fffeaf992487ee9d9d3af0a1f4df0474e215951a00061f0142b0a7c7fb43d0cef0f546919dc2e947b1c4ebe3046f9f14f419000a5f0113ef9e98e3209ce2cc8d38f7ebb2e145a5afe68b0462d714b603020089018d8fdf98b51783b0e5bb638ac8bd8701898e94a8ed045ead148a030200897d97c69b8b61aee1a3a529dd97b3d90df4b2bbf3045bd213fc55000c250141e9d1f6c16ad985c2af15f8c5fceb3ee7f9c8d90452b813b8030200891d00090101035c8cebc3cd6ef7f4acc30194ce85feaf01a7b98ee7a50449e912ee03020089030322005b0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block165 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨97,2,true⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block164 (.nil))
      44 289 0x2f5ed8ec3019ae1c48d02c8d1afd16dc5e59b0401faa819d50302008902030000020302030600030303032b00064201339beea98f4b95e8d3e11189a4e38529839f8dd70401cbfc18b003020089669c96e4bd4fc0cace932289b2a1bf0bade68b950401c5c11897030200893c00050101035fd0d0bac5578effbfeb468bddcab73dca8ccfdd0401afb217b81b0006200152bd83c2e918e48292c71bbf8196a357f381caa10401a2f7178c1a0006200139a589f3ed47c994f0a36491aae98f72b5b5e5c5040199f016e11a000822012499af9f8754be81eee936a895cbad66cce89b8f04018fc916a5030200890303030309f596c6b95fd581b19703a787c2935986f2acf1040184c415ec0302008940003e01010c0e01020302000b0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block166 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨97,2,true⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block165 (.nil))
      31 213 0x4593a3d535e4a9fb1786b6c707d7bced04038d951eee0302180008210103030203000a2d018cee9cc901038bb61e8a03030c00063c0100010010060109750103b6f7f9ef029dd780c103e0cddea502c7ace4f70402f3fb1caf1a00092101c2ce96951791f6db03c19aaf970195de8fdd0402e6dc1c881800072601082c01ab97e0e33a96e8fd63dda0a102fea4cfab0402d0de1be11700073401060c01072e0102030203060002a5acf1d104a5e0ed8703e3d9a58b01a19de1d9040299b41ab3030200890203000002030303062d003a0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block167 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨97,2,true⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block166 (.nil))
      31 96 0x878010f340105080106410106420102030bad07b200820800064a010bf8079100820600050601110c010303020300052601030100072c010a0e0134ef2092008202030000000003030303060002030c9904ed00820203061d003a0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_46Block168 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨89,2,true⟩],613,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 767 0x2b99e93e1dd659eb4b18103baabb1c1f301fdb98098ff0193b990c0d102fec69df9950294c6aea0e70757d814c7030200897c93e1bac9719dd3dfe75bb1b8aaa350bbaacfc10456eb14bf4b0005058901efb7e283b367d1c7bc8f23deba98bd4fe7f681910bf4e8ddbf02c7cad9d4db0283d7ccb1890754f514ba0302008967bbb690f701beb3e49ca301e9effba1f922bebcdafd4dfad3e0d301a4f381ebff01d0af98f1d507528014a10302008965ef92b3d10194bec582bf55f38f94fb0184c2c1e3e90450bc148d79000802a50110a598ded541caea999b05b7889fc736dcd9da8d044d8913f50302008977b8e8b38b15d9e299a50192cec9a6d930efc38cf3044c9213ea3700057f01b49eaa95cd0288bea189b101b2ce9cc3a30191b4e3b1ef3bc4deebe102f1ebb7f2e5029bfbb3acd7074ac713e62d000502ea01c582f6fd91049aebc8a55999b5ccdf6cabd2a9db01c1aa9cae9502eba7b0b78903c0a5fabbc30748e513cf0302008905b7aee79d71f7fbe5f301e7e4f7df6ea8b1f6b50447dd13c8480006320102a9ada6f2ab55aaf7fca701e7a39ea085638f8cfbb901f587b39f97218584a99301b2fdaaccf10744bc13ae2c0006350101edbc9d979d0296f184d18102abcbb8adf303a7e9eedb9f03bcc4a2b89103e5f989f1f503fad3bdcee7074188138f2f0006028401030356bcf5c48503c1e481bda902ec98deb0eb038192ddf89702abc7baebd90180b0f4d2dd2ae5d1c69f073d9d12e6030200894b8aab91fb01a3dfabb5b703ddc0a3faf501ccd2b3fde90486b3acc3a7449bbbffa302fdfcb4c4e1073cb312dc0302008934b6fbf68779858a9fe94dd688daad0192a497848f043bb812d60302008906aea0bcbf01a7d5b7c78b01f8a9838cb101b8d39a9a950289a6e5dfbb03aacdfcea8703fba1c8afad073aab12c90302008902be9cfce28d03dbc1acd3f10298f7e5c303da8687baef5dd2ccc1019e8282bea501ecd49ab7970739c912c00302008901868aad91d93f97c09ff76aaca3aad323b9b6b8f10438d612b90302008903030284005b0101000100
      (by decide) ⟨306, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block169 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨89,2,true⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block168 (.nil))
      48 557 0x303029bdcef8bc901e5abc3fdfd23b2c6d6e701cddf94eee30be697c7cd02a2f5bbfae160fcbed3cb07019db717e72f00062f013fcbc2dcdf3695d5a4ab31badec8911599969ef510be9fc2db0788b28aa702adbbae8d070199b217d4290007019d01fabbc2cf2da6cca8a155feedf3c56aaafed99704018e971718000501cf0165b4f7978763c6b9fff30294a5cfe9e9028eda98a4ad5c8cc5a3a35a9e888c8f028afd9df68507018ada1788030200896782c099b31b86b8d3fd71fa8ba89125fe83e2db040187af16fc0302008910c9a583eb5f83a883a70186a0a9c38505c38cabf92ce08debd77b9a90eb9301a2b792aaf10701849216e47900061f0118adf1cdc565bcb886cb088fa5ef97559deca89d047d8916c819000601950160d7b3bc9302ecfffd86ef75cc8181dd019fb59c8cf102a5c9c0f29f01b4a9e9d2bb02babe8eb7e907759c16a1030200897c9aa88ee502999bb8bbe902e7dc80d2ab29b3b884f777f4809bb90294f590c8bd02e3b5d8deff07708a15f10302008946c3daa1bb01fc9b8086f7018fc48599f502a1c4db8ae901b4ede09de702eac58683a301fdee8b96a1076cee15e1018f00061f017bbfea93ab148088ccc556e69cc7f97899a6c5d30467c415ba19000836010381d38df7910299e08fbda513adf5ebbf0180c6afa7db029f85cabfd501b792cc85e902d5d1e79de30761f615982e000821012bcbb8b497328ae9a6d93f89cb8bdd45c8fbfe9f045c9014e6030200890303030321005d0101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block170 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨89,2,true⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block169 (.nil))
      42 585 0x1ba6989d4c8fb4ab01ade1ecc701decb88d50402bc8c1ccb18000831010aa2e4f3b307b48bc9ff0c82adcdad03b6a1d1910884c3d4bf0595eaab8b09e48caeb90702a9ab1bfd2900056a010300000203020306001adebaa301c8ffb7dd08f4e8e101b795e69b040291f01ba921000702f601ae80ac811cf7e7e702c6d1fec303dbbf89f1040285dc1b8b1800060184010dd58489fecb0debafe4ace50e98879989990eaeb2f3b7b3040ce0068c04de030200890288c9b5f7bf38d481888b56d7a8b1b1028aeb94a9951cf2b890bb58f986e38776fcae8cad0701f2a51ac90302008922e28ec2ed01fbc2d7d0d157c7da80a301c192f0fb8f1d97f3aae101f5f8bcb8c551fdbee8970701eacf1aad7e0006200134efc1f7af0a86e7b7c111cfeba7e54481c9d7f70401decf1a811a00060181011ac7e080d501cd8cfbd2f90195bbbb85fb69bad4a4a731e993d7a901e4aeafa9cd01acdceedccf0701d0ab19c60302008936e1bfa98135b7c999af32e3dcfa8b31b9e6eab90401ca9d19b50302008970efb5dbb907d897e3cd01fdd3a2feb701ecd4a3add301b888d4b1dd4ef1b6b9f11aa5e7bdfb0701c1c519957b000632016df295d0dd01ada3e4afe133a9fffed301f1beec9bdf77c587ead101b6f6d6c9d53cfcf298c70701b6e518e7030200890303030301edd89393b73c89e6bae302a3d5c3cfb94f9db186bd02b6e98e9b9301859ae1c2bf2cb3cb96950701aac518a50302008908bcfcb0a312c8ccbecd26dfecdba130ebbce9cb0401a6df189703020089018300320101101201020302000f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block171 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨89,2,true⟩],233,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block170 (.nil))
      27 153 0x3030203060500070c010a01b10110220127d91fdf04000a220131e91fb0040007140107440103033e841edd06000a0e0146881ac804000a0e014ba918b80400080e0103034dc817c200820800064501020302030005060103030600020302030600069fb59ae902adcccbe50690aea2df05f2a0b2cb09d58289c505e399bac109c5fb91bb0702cea31ce20302008902033900330101000100
      (by decide) ⟨116, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block172 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩,⟨89,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block171 (.nil))
      32 231 0x20302000601890102030190d06dcb00826ab182a904d9c6b0b7779c8a8305a6c8ded301c49eb89f05b3b3e6ad05cd89f5e103dbf4e2c705d9f4fdbb03e8dfeaa10a03feba6b3e00073e0105cbd7edb704faefe5d903d99fd69d05c4e9ff9d04a399efe103d2b1e88305e9e78bff0598ff84a103f7aef4e503a6c6ed870a06b5f469be030200893c000601010655010197cd96d30109d2cf66b203030089000003031300063e01088a07b700820207001516010301000a2801062001051a010a9b068400820303060002030aa105f6008202030600000002031a003b0101050401030305000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_46Block173 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_46Block172 (.cons rankEightThird13component_46Block163 (.cons rankEightThird13component_46Block162 (.cons rankEightThird13component_46Block167 (.nil)))))
      21 72 0x2030203030305000303050b000816018200000004000504010203050300100801061201050c01030306000305000512010203000000000303020306000203060f00260101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

theorem rankEightThird13component_46_closed : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨19,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThird13component_46Block173

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  change rawFangClosedBelow [(3, 3, true), (7, 2, false), (13, 2, true), (19, 1, false)] 83 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankEightThird13component_46_closed
