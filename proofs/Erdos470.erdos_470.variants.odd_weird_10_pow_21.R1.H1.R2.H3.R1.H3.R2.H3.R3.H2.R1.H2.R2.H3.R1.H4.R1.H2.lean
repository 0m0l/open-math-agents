import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1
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

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

end OddWeirdSubproblems
namespace OddWeirdSubproblems

def fangFifthBandClosed (slots : List Slot) (lower upper remaining bound : ℕ) : Prop :=
  ∀ xs p e ys, p < upper →
    (⟨slots, lower, remaining + 1⟩ : Box).Matches xs ((p, e) :: ys) →
    PrimeCoordinates (xs ++ ((p, e) :: ys)) →
    number (xs ++ ((p, e) :: ys)) < bound → (number (xs ++ ((p, e) :: ys))).Weird →
    (∀ d ∈ (number (xs ++ ((p, e) :: ys))).properDivisors, d.Deficient) → False

theorem fangFirstBand_of_heads {slots : List Slot} {lower upper remaining bound : ℕ}
    (h : ∀ p, lower ≤ p → p < upper → p.Prime → Odd p →
      (⟨slots ++ [⟨p, 1, false⟩], p + 2, remaining⟩ : Box).ClosedBelow bound) :
    fangFifthBandClosed slots lower upper remaining bound := by
  intro xs p e ys hu ⟨hf, ht, hr⟩ hp hlt hw hproper
  obtain ⟨hlower, _, hpprime, hpodd, he, htail⟩ := ht
  change lower ≤ p at hlower
  have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hpprime, rfl, he, by simp⟩
  have happ : xs ++ ((p, e) :: ys) = (xs ++ [(p, e)]) ++ ys := by
    simp [List.append_assoc]
  rw [happ] at hp hlt hw hproper
  exact h p hlower hu hpprime hpodd (xs ++ [(p, e)]) ys
    ⟨List.rel_append hf (.cons hfit .nil), htail, by simpa using hr⟩ hp hlt hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def rawFangFirstBand (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

theorem fangBand_iff_raw {slots : List (ℕ × ℕ × Bool)} {lo hi remaining bound : ℕ} (hi0 : hi ≠ 0) :
    fangFifthBandClosed (slots.map fun s => ⟨s.1, s.2.1, s.2.2⟩) lo hi remaining bound ↔
      rawFangFirstBand slots lo hi (remaining + 1) bound := by
  simp only [fangFifthBandClosed, rawFangFirstBand, Box.Matches, Slot.Fits, PrimeCoordinates,
    number, List.forall₂_map_left_iff, rawTail_eq, hi0, false_or]
  constructor
  · intro h xs ys hu hm hp hlt hw hd
    cases ys with
    | nil => have hr := hm.2.2; simp at hr
    | cons y ys =>
      obtain ⟨p, e⟩ := y
      exact h xs p e ys (hu (p, e) (by simp)) hm hp hlt hw hd
  · intro h xs p e ys hu hm hp hlt hw hd
    exact h xs ((p, e) :: ys) (by simpa using hu) hm hp hlt hw hd

end OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightBandAt1471Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,false⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 530 0x292801bb0100050601b50100050601af0201030005048c010101001204a1010cb902000c8d2ccd098603cab584aacf0293869c99c9019089ad9fd741beb7bcf927a5baf1af0d8cbea5e50aa4ac859109e6f5e79903b6e481db03a2a7a2b30287a2b49d77d5bad357e0e6df27f1e8f117f7bef70cc4d7e905d9b3c703b5d2910191f0db018b89b36d99a724b38d24a18715ebbb09f6d507a3e903a7c701fe917eb53cc122bd1f0c8d0189001a01a801b801000502ce01b502000c912cd1098603cbccc798fb0293e1918efd0190b8fce3a341d48a95ed27b2b9a6db0d90e8b7c90aa7df91e509ea94cd8d03b7f585f703a3b1c4af0287f9b6e177fd81cf57fde7cb27ff80c517ffb3c30cc8ea9d05dba4d303b6e2e50192a0f7018bb7af6dbdb324bf9124a18715f2d709f9f907a69d03a8d301fee57eb53cd522bd1f0c910188001a01a601b401020000010700810caf02000c972cd709860294e9c0bf8b019180b488d541f4c69b9b27c5f6f6dd0d97a7d29f0aacebe4e309ef82e5fb03b9cecca103a580f7a90288fbfac778b8ac8958a9a8ed2892e483188ba2b50ccf85eb05de8ea503b8bbe30192e9a1018bfca96df3c524d19724a18715fdc109feef07a9eb03aaa501ffe37eb53cf322bd1e0c970c870bbf0983038101e701a5694d372321150f0b07050301130cae010200000ca7020d32010a01020201230203010202030110050ca3020301c400150101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 1057 0xccd0200050601c70100051a01c3022305141205191719180c010c0c050200000cbd1500050601b5020100000cb1020702010101270603291f180c0601020410050caf02031e001801010601b2010ccd02000c872cbb098607e4e5b3ccc703c58b97ba89028fed8e899f018eb387afc140dd83acef26eb8281a90cf980d5e30a95868c9709e287ceab03b1d7aedd03a0d7efb902849ae8eb76a3bba556dea2f927b6beb717d3f2a10cb284ff05d0f6d103b0c797019097dd018ac4b96ce39524a18723fcfb15e0d109f1df07a09b03a5f501fd937eb53ca322bd200c87018f001a01a901cc0102000001070081000c8d2cc1098603c6ecd9bfa30290f4b5d995018ef9f7c78b40fd9f898526feac9f830cffb9b5810a9a8dd5bd09e6f5e79903b3af9cbf03a2a7a2b302859caad976deaad75789b8f327ca8e9d17dfd5ab0cb89ab505d3ddbb03b29ebd0190dfbf018b89b36d99a724b38d23fcfb15ebbb09f6d507a3e903a7c701fe917eb53cc122bd1f0c8d018f001a01df01c501010000040216033016010113140405070a040201011200000003020402031308010113030101160254220101172508020101011a000000390008048001912cc5098603c88385c2df0291ced08eb9018fa997d6e74192dc9be9278b9dddbf0d83df9f950a9dbdb18109ea94cd8d03b4bf90ab03a3b1c4af0285f2d6cd7785caa357a69cef27d798e117e7c2870cbca8d905d5ccd703b3ae8101918fab018bb7af6dbdb324bf9123fcfb15f2d709f9f907a69d03a8d301fee57eb53cd522bd1f0c910184001a01a501c101000601a501972ccb098603c9e4c7c7f90292d5f7deaf018ff087eeb141b2f7f7ff279ec7fb990d8a97feb30aa2c4faa709ef82e5fb03b696fe8d03a580f7a90286f498bb77c0b9d557d1b2e927eae8c717f3a5910cc2be8f05d8b3c103b585a70191d78d018bfca96df3c524d19723fcfb15fdc109feef07a9eb03aaa501ffe37eb53cf322bd1f0c970184001a01a001bb01010000000c9f2cd3098602948aacc8f70190cec88de941ddf29dc727b8aaf8910d92e3d2db0aa9a4b1af09f5c0b1e303b8b6e5e503a795bba10288a0f0a340000601b4018afae12884fdcf1882fec90ccadad705dc91f903b7a4af0192b6e5018cd8a16ebbdd24e99f23fcfb168bf90a85b707aed303acbd02818b7eb53d9b22bd1e0c9f40001a01b401b301010000010401090f0117018f0113320103010e15000701a2010caf02000ca32cd709860190fde89dc541f3afb0ab27c59cb6cd0d9789bcef0aacd48cf309f8df97d703b9c6d9d103a89fdd9d0288f79c9701b198baf958a7dedd28928893188aeba50ccee8fb05de819503b8b3f30192e6d1018d869d6edfe924f5a323fcfb1693950a88db07b18703adc90281df7eb53daf22bd1d0ca30bfb0bbf0983038101e701a5694d372321150f0b07050301130cae0102019b001b0101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,false⟩],1533,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block0 (.nil))
      12 460 0xa14010b02e201af020103000501b4010101000a02ca01010700810caf02000c912cd709860294eab1cf9f019180efa9c141f4e192ef27c6878ba90d97ad83e30aacf0829709ea94cd8d03b9d080dd03a3b1c4af0288fce6eb78b8dda558a9ccf92892f4b7188baca10ccf8aff05de90d103b8bd970192e9dd018bb7af6dbdb324bf9124b38d15f2d709f9f907a69d03a8d301fee57eb53cd522bd1e0c910187001a019c01ae010200000ca907000501bc01dd09860191c8ca95e74295adace927d9ceb4bf0d9defbc950ab1ff9a811d000601bc01bbaab3ab04000601bc0189ffebcd78f4a5a358d5a3ef28a6e1e11897a1870cd5a9d905e0fbd703ba97810193b2ab24000b01bc01b38d02001901bc018d01001801bc01a801000a01bc01130a010101000601a0010ca502000c972ce109860191f8d8f3f342ab9ce39d27e6de88ab0da29fadb90ab5b6e89509ef82e5fb03bcbcf88703a580f7a9028ad7e1d1799ca0df58f2cb9b28b48af5189fa0930cd9c1cd05e2efa303bba9950193e387018bfca96df3c524d19724bf9115fdc109feef07a9eb03aaa501ffe37eb53cf322bd1d0c970c910bbf0983038101e701a5694d372321150f0b07050301130ca40102019a00150101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1523,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 1202 0xce302000bfb2ca7098607d7efcfa6b303bf9bbba8dd028caa89feeb018cc6e6e0f53ff1d1cefb26aacac8fd0ce3c3c2ff0a8497c2c309d8ab9ccf03ac87ebc1039db989c50280eb8da774df9da955ceaf8d26f589e317acd2d50c9dbdcb05c7cac503aaf9c3018ea8c10189bac56bf6f123fcfb23e4f315cafd09e7f30798ff03a2d101fb977eb53be722bd200bfb018f001a01e501e2010200001704020202020118161a08070202020315031516051a00051a0140030201011914030118140202180310020314020201160018000a08b601872cb3098607dfcada9a9f03c2dc91ddb1028eb7a49eb7018dd3e8a8a940b1ddfb8726d18596d10cf0acb29b0a8e9ff2ef09e287ceab03afb5a6a503a0d7efb90282ece3e375d4adad56a4a1a1279c8f8f17c489890ca9e09705cd94b903aea5ef018fb7a5018ac4b96ce39524a18723e4f315e0d109f1df07a09b03a5f501fd937eb53ca322bd200c87018a001a01ae01d5010100000ccf02000c8d2cb9098607e3b89fd49503c4bcbcf7db028fbdf1ae9d018e9aa98c8340d1e4918d26e4a2bdbb0cf6e0e9e90a93a48b8509e6f5e79903b18c83d703a2a7a2b30283edcf81768ef5af56cf9aab27afd1e517cfe4a30caff1bd05cff9b303affc85018ffed7018b89b36d99a724b38d23e4f315ebbb09f6d507a3e903a7c701fe917eb53cc122bd200c8d0194001a01a801ce01000501a801cb02000c912cbd098603c5d284b3f7029097cfb8e1018ec9a9cebf40e792f59126f18bacd70cfb83e49d0a96d1c5e909ea94cd8d03b29b97a303a3b1c4af0284c3c19576b5fadb56ebeb8727bcd3c917d7cbdf0cb3fd8105d1e7af03b18ae90190aea3018bb7af6dbdb324bf9123e4f315f2d709f9f907a69d03a8d301fee57eb53cd522bd1f0c910188001a01a801ca010200000cc502000c972cc3098603c7b2afcea102919e9cc8c7018f8feab2994187998b972784a8d3c10d81b89beb0a9bd5ddff09ef82e5fb03b3f1f4d503a580f7a90285c4acb376f0c2dd5796e49127d0969f17e3a6f90cba8ea705d4cca903b2e0ff0190f5d5018bfca96df3c524d19723e4f315fdc109feef07a9eb03aaa501ffe37eb53cf322bd1f0c97018e001a01a101c401020000000c9f2ccb09860292d1d8ddcf018fedebb79141b1f6d39f279dfab1f90d89fe90d30aa2b0d3c709f5c0b1e303b6909bed03a795bba10286f090db40000601a101d085c927ea99e717f2f5f10cc2a5af05d8a8a103b4fec70191d4ed018cd8a16ebbdd24e99f23e4f3168bf90a85b707aed303acbd02818b0182f13d9b22bd1e0c9f41001a01a101bb01010000000ca32ccf09860293abb6e89301909cebf9cd41c7a5b7a327aae3a1950d8ea18b870aa5de8eab09f8df97d703b79fafb903a89fdd9d0287c682ef01b0a1f9a157ecd6a527f79bcb17faddad0cc6b0f305da969d03b68dab019284b9018d869d6edfe924f5a323e4f31693950a88db07b18703adc90281df0182f13daf22bd1e0ca30bf30bbf0983038101e701a5694d372321150f0b07050301130cb70101000015020201010218300a050104030101131a0f030402041600000002030101010301010102010202301d01cf0005090104014b0203020402030301012b052b04012d0202281500090d010caf02010400210101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,false⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block3 (.nil))
      20 163 0xce50200077a010c0204041407150318130202121d021910110005018401d101001f0184010103010202020101022809011401045e150202012d1c161700247c010ce30200052801d702100203010101190f0801210204020101020315160202011502021a050200000ccf2300050601cb0100050601c50100050601bd0100050601b9020100000cb1020602041a011829071514100806020e05021900250101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 1459 0xcfb02000bf32c9309860aac8f81f2f307cb82bd8fff03b9afd5fbd10288e9b3ca97018adbe494c93f86e7dae725eabe9cf10cce94defb09f3b49ccf09d1edd0e703a6bc89c5039ba4c5cd01fdbdd2c3739c82cd54bf9bc126b480ef1785cda90c8983f705bea4d903a5afcf018cbac50188decd6baed923e4f323c0e715bcc509e1ab07949703a0b901f9ef7eb53bbf22bd210bf30195001a01b401fa010005048f01f102000bfb2c9b09860ab389a5dafb07d08facdca703bbd8b79ea9028a9bbadeff018bb986b1e13fb19a96cf2683f68dc90cd6d284c309fa88aff709d8ab9ccf03a8d88ffd039db989c501fee889cb73e9bec554f8839926cdea9717958cc10c9192df05c1fcf103a7caf7018d98fd0189bac56bf6f123fcfb23c0e715cafd09e7f30798ff03a2d101fb977eb53be722bd210bfb0194001a01ac01f0010006048a01872ca7098607d7e2d48ee303bf95c992ad028ca6c5be9b018cc4f9ddc53ff0e5f0ab26aa89f6cd0ce3adfcef0a8486ccf309e287ceab03ac8299d103a0d7efb90280e7dc9774ddd8b955cd9edd26f4c89317acaba50c9da8fb05c7c19503aaf3f3018ea6d1018ac4b96ce39524a18723c0e715e0d109f1df07a09b03a5f501fd930181ed3ca322bd200c87018b001a01af01e301000505e501dd02000c8d2cad098607dbcca7e88103c0f4928caf028dac8aede9018d8af3b3b74090cbdd9926bd93eb8f0ce9dbf9850a8985dbb109e6f5e79903add79ebb03a2a7a2b30281e7c5bd7597e5b355f7ecbf2787f79117b7fad70ca3b48905caa3a703acc8b1018eedbb018b89b36d99a724b38d23c0e715ebbb09f6d507a3e903a7c701fe910181ed3cc122bd200c8d018f001a01af01dc010200000cd902000c912cb1098607de92dfce9503c288c2dddb028e858eb89d018db9c4c28340a5e4fb8d26c9efe3bb0cedfacbe90a8cafe58509ea94cd8d03aee5a1d703a3b1c4af0282bce18175bec3af5694a0ab2794ebe517bfdaa30ca7bbbd05cc8fb303add685018f9cd7018bb7af6dbdb324bf9123c0e715f2d709f9f907a69d03a8d301fee50181ed3cd522bd200c910195001a01ac01d801000505d3010c972cb7098607e1fcb3a7b303c3e78bd7dd028f8ad3e7eb018dffbe97f540c5cae7fb26dcf9d7fd0cf4a8c7ff0a91aef3c309ef82e5fb03b0baa6c103a580f7a90283bccaa775f8d0a956beee8d27a89ae317cba9d50cadc6cb05cef1c503afaac3018fe3c1018bfca96df3c524d19723c0e715fdc109feef07a9eb03aaa501ffe30181ed3cf322bd200c97018c001a01db01d1010100000301161604011203026113021605171405011200000023011619270203010101010110081304011601021430000a03fa010c9f2cbf098603c68fecfab50290bcdafcd3018edce0b58d40effda3e326f6b1c8d50cfce5edc70a988386eb09f5c0b1e303b2d6acf903a795bba10284e781af40000501aa0156f7d5e527c2848b17dae8ed0cb5d5b305d2c9dd03b1c5eb0190c1f9018cd8a16ebbdd24e99f23c0e7168bf90a85b707aed303acbd02818b0181ed3d9b23b51f0c9f42001a01aa01c9010100000cc502000ca32cc3098603c7a49dcbe1029195dec787018f8bb1c3d9418596c1d727838dc1810d8184c0ab0a9bad90bf09f8df97d703b3e4b09503a89fdd9d0285bc9cf349000601a2019489d127cef8df17e2c8b90cb9dce70f000501a201b2d3bf0190f195018d869d6edfe924f5a323c0e71693950a88db07b18703adc90281df0181ed3daf23b51f0ca32d001a01a201c401020000010700810cbd02000cab2ccb0986018fe8d3e0f141afc8fdbf279cc5b1d90d89c1e5f30aa281a3e709ff9ce3bf03b680b6cd03aab4a1950286e6d3fb01aef096dd57ccf1a927e8e28717f287d10cc1ebcf07b5d0ef03b4eee70191cfcd018de2956fa881258dab23c0e716a1cd0ee89b07b5ef03afe10283870181ed3dd723b51d0cab0be70bbf0983038101e701a5694d372321150f0b07050301130cbc010201a500250101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block5 (.nil))
      21 78 0xcfb0200050601f30100050601e50100050601dd0100050601d90100050601d30100051e01cb021518040201240c110402011c2601020410050200000cc7020100000cbd02012100270101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1499,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 1781 0xbe72bfb09860a97a096badb07bbdbeeab8703b2b5b293c90284d39e8bdf0188c3fdbd813e87d0a7af259e96cae90cb4dceea309dfb7e2d709c8919f8b039fe7f69d039885dfd901f9beadab71b3cee55394e4b925e6c4f716d78fe10bf0d7bf05b39c91039eddd7018a9f9d0187d4d96ac2b523c0e7239cdb15a6f109d7bf078cfb039d9501f7f37eb53b8322bd210be70192001a01b50197010100000d8902000bf32c8709860aa1ccfed4f707c3a7b29c9303b5eeffc6fd0286dc99aacb0189cee2cd953ec6dbaedb25c483cf9d0cc1abefdf09e9abeca309d1edd0e703a38ecee1039ba4c5cd01fbbbfc8772a6f2c953e9a9ad268cfbc316ee96f50bfce1ab05b8dae503a283a3018babe10188decd6baed923e4f3239cdb15bcc509e1ab07949703a0b901f9ef0180e93bbf22bd210bf3019b001901ee010d88010200002704051815030e0a0504060402010101110716011901160000000e050201010116010118240602010101011619010c0403061839000a0c93010bfb2c8f09860aa8c099bbdf07c8af8a929b03b895b393f502888cebbf93018aaba682cd3ef0e2dea325dda1d2950cc9e0c68709eff99dab09d8ab9ccf03a5a8b4b9039db989c501fce585ef72f3dfe154a1d7a526a6cacb16fdc6ad0c84e7f305bcaf9d03a49cab018c89b90189bac56bf6f123fcfb239cdb15cafd09e7f30798ff03a2d101fb970180e93be722bd210bfb0192001a01ac01ff01010000000c872c9b098607cfface83a703bbcf80c7a9028a95e6ddff018bb68b92e13fafede5cf26838ed6c90cd6afc7c309f9eda6f709e287ceab03a8cf8cfd03a0d7efb901fee2d4cb73e783c554f69c9926cd81971794cdc10c90f1df05c1edf103a7c1f7018d95fd018ac4b96ce39524a187239cdb15e0d109f1df07a09b03a5f501fd930180e93ca32391200c870192001a01af01f1010005048a01eb02000c8d2ca1098607d3e0affbed03bdabe7a183028b9aa4adb5018bfbbddaeb3fcfb3a9a526968598e30cdcd788a109fee7abdd09e6f5e79903aaa2b99f03a2a7a2b301ffe1bbf974a0d5b755a0bed326e09cbd17a0918b0c96f6d505c4cd9b03a994dd018ddc9f018b89b36d99a724b38d239cdb15ebbb09f6d507a3e903a7c701fe910180e93cc12391200c8d018f001a01af01ea01000505b301e702000c912ca5098607d6a49bf6f103bebf8187bf028bf2cdb7d9018ca9dfb5c73fe4b7818926a2d49a9f0ce0f1b3b50a828e84a109ea94cd8d03abafac8b03a3b1c4af0280b680ed74c78c8355bcd5cf26ed848117a7e8e70c9af9f905c6b7b703aaa1a1018e8b8b018bb7af6dbdb324bf91239cdb15f2d709f9f907a69d03a8d301fee50180e93cd52391200c91018f001a01ac01e601000506d0010c972cab098607da89fdefb703c09be7e199028cf78b878f018cef91fdd14083fcc4df26b5cadcb90ce798f4930a8788898709ef82e5fb03ad82d8ad03a580f7a90281b4e89b7580ddf555e6f88927809fa717b3acb10ca0feef05c996e103abf487018ed1ad018bfca96df3c524d197239cdb15fdc109feef07a9eb03aaa501ffe30180e93cf32391200c97018c001a01aa01df010100000cd702000c9f2cb3098603c2c29bae91028ea7dd9bd7018dcbd5b38940ae83f4a726cee8dfb10cefcdcabb0a8dd5ba8f09f5c0b1e303af9cbe8503a795bba10282ddf28349000601ae019fa6812799eeaf17c2dbe90ca985b70f000501ae01ae8d8f018faf85018cd8a16ebbdd24e99f239cdb168bf90a85b707aed303acbd02818b0180e93d9b23911f0c9f2d001a01ae01d601000902d201d302000ca32cb7098603c3d5b594cd028f8086a5fb018df9f78de540c387cc8b26dbb7e0ed0cf3e7f5cf0a90fc92d309f8df97d703b0a9b0f103a89fdd9d0283b2b6f743000601a401bbbcfd27a6d5f317cab3c50cad88db0f000501a401af99d3018fddf1018d869d6edfe924f5a3239cdb1693950a88db07b18703adc90281df0180e93daf23911f0ca32d001a01a401d2010200000ccb02000cab2cbf09860290b0d8bac3018ed6bac39d40ed8efbd326f4d5e3e50cfc9ccbf70a97c9c3db09ff9ce3bf03b2c396c903aab4a1950284dbc0df43000501a80156f3eaf527c0a4fb17d9e2fd0cb58fa310000501a801b1b2db0190bbc9018de2956fa881258dab239cdb16a1cd0ee89b07b5ef03afe10283870180e93dd723911e0cab2d001a01a801ca01020000010700810cc702000caf2cc3098602918981c4e7018f84dc9df9418292d3b72781a4e5a10d80b6f78b0a9af09c9f0a82bbc9b303b3d089b503abbec3910285b085d301adbeb499579081f127cd8cbf17e1bad90cb992c707ae8bc303b2bf9f0190eab5018e90916fcc8d2599af239cdb16a8e90ee89b07b8a303b0ed0283db0180e93deb23911e0caf0bdb0bbf0983038101e701a5694d372321150f0b07050301130cc6010201ab002d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightBandAt1471Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block7 (.nil))
      25 94 0xd9902000506018b020100000d81020602041b1602181701110106110202030c05070114050200000cf32300050601eb0100050601e70100050601e10100050601d90100050601d30100050601cb020100000cc7020109002f0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,false⟩],1501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block4 (.cons fangEightBandAt1471Block2 (.cons fangEightBandAt1471Block1 (.cons fangEightBandAt1471Block6 (.nil)))))
      23 159 0xcfb0200050601f30100050601e50100050601dd0100050601d90100050601d30100052001cb0219050118012219020402020216022d03010112050217000638010656012878010ccd0200050601c70100052401c3021201022c1f0d0301020101010101080c1a010a08070116050200000cbd1f00050601b5020100000cb1020604040201860b2d01012f2f03101b020410050caf02031f00270101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1493,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 1945 0xdaf02000bdb2be909861690ffd9c49f0a87dcfa93b107b0aac8c1b503ad9efe86bb0281c5e59dbd0186f3e5e4e33da8ffdcad24e5b3849b0ca1e6ac8909d0c9d4a509beb4edaf039aedf1b70394e6f9e501f6c1f7a17086d98f5295fd8b25acf38516b4c5830bdec8dd05aafe930399e5a50188ccb70186cae569d691239cdb238ad515919d09cdd30785df0399f101f5f77eb53ac722bd220bdb019b001a01b201ae01000505cf010be72bf509860a9284bbccd507b7f29ad1e903b0d6e999c70283cdd8dc910187fe83e78f3de7eabac1258b8cd6a70caeaef28d09dab8d49909c8919f8b039e92f1b3039885dfd901f8bec48570f9c1eb52ea96d725d395f916cbc0af0beaccb105b0b9ff039d89990189d8b30187d4d96ac2b523c0e7238ad515a6f109d7bf078cfb039d9501f7f30180a73b8322bd210be70192001a01b5019f010100000d9102000bf32c8109860a9cabfd85f907bfb9ece29d03b48ed4acd30285d5cc9ae5018988a1e9bb3ea6d598d525b0e6a8b30cbaf7b89109e4a7d48d09d1edd0e703a1b7f1af039ba4c5cd01fabb90e971ecaac753beb0a325f9b8ed16e2bbdb0bf6d08505b5f5eb03a0ad8d018ae4af0188decd6baed923e4f3238ad515bcc509e1ab07949703a0b901f9ef0180a73bbf22bd210bf3019b001a01b50190010200000d8702000bfb2c8909860aa39bd3ac9107c4bef8ed9503b6b3f18edb028785c3ef9d0189e4b5eb833ed0c7828d25c9f7b4bb0cc3a7e6e909eaf1d48509d8ab9ccf03a3d0c6d7039db989c501fbe3c48172b8f0af53f6c1ab2692fae516f1e3a30bfed2bd05b9c8b303a2c585018bc1d70189bac56bf6f123fcfb238ad515cafd09e7f30798ff03a2d101fb970180a73be722ff210bfb019b001901b3010d8601020000010700810cf902000c872c95098607cc86cafdc903b9ebdca1e702898db7adf1018aeed3edaf3f8fb1e0a125efd186c70ccff0aced09f4e0d3f909e287ceab03a6f5c6d303a0d7efb901fde090e573abd98b54cadaf726b99dd91788decf0c8ad69105bf849f03a5e8f9018ccdd3018ac4b96ce39524a187238ad515e0d109f1df07a09b03a5f501fd930180a73ca322ff200c87019a001a01ac01f801000605b7018d2c9b098607cfeab485e303bbc7d1ebad028a91b18d9b018bb3e2eec53faee78fab2682bdefcd0cd694cfef09f9d893f309e6f5e79903a8c886d103a2a7a2b301fedeb79773e58db954f4e7dd26ccaf9317949ca50c90d7fb05c1e29503a7baf3018d93d1018b89b36d99a724b38d238ad515ebbb09f6d507a3e903a7c701fe910180a73cc122ff200c8d018b001a01ac01f101000605b201912c9f098607d2acfa8b9f03bcdaa09cb1028ae9acf7b7018be1ecefa93fc3e08487268f86b5d10cdaace79b09fcfd93ef09ea94cd8d03a9d4b1a503a3b1c4af01ffb2d0e3748bb0ad5590f0a126d9908f179bf0890c94d99705c3cbb903a8c6ef018dc2a5018bb7af6dbdb324bf91238ad515f2d709f9f907a69d03a8d301fee50180a73cd522ff200c91018b001a01af01ed010100000ce702000c972ca5098607d690e393b903beb695e5f7028beda6d6e1018ca6fbf0bf3fe395b39126a1f39ed70ce0d18a9d0a81f4d3e909ef82e5fb03aba6f1a303a580f7a90280b0f79574c4e4db55bafd8726eca1c917a7addf0c9adb8105c6a9af03aa98e9018e88a3018bfca96df3c524d197238ad515fdc109feef07a9eb03aaa501ffe30180a73cf322ff200c970195001a01b001e6010200000cdf02000c9f2cad098607db95ef9eb103c0dbb2c7ff028d9d9eab99018d838ff287408d879cc926bb84aadf0ce981b8f50a88bed3e109f5c0b1e303adbfc6cb03a795bba10281d9aaad4f000501a70155f38e8f2785e3c117b6d5a70ca2ddb910000501a701acb0e1018ee5cb018cd8a16ebbdd24e99f238ad5168bf90a85b707aed303acbd02818b0180a73d9b22ff200c9f2d001a01a701de01020000000ca32cb1098603c1ee80f983028df59a95b5018db199f2eb40a28091a526c7ccf0e30ced99d0a10a8be3d3dd09f8df97d703aecbf19f03a89fdd9d0282adc3f946000601a7018f96d32792c4bd17bea98b0ca6ded50f000501a701adbcdd018f949f018d869d6edfe924f5a3238ad51693950a88db07b18703adc90281df0180a73daf22ff1f0ca32d001a01a701d901000502fc010cab2cb9098603c4939ddb8b028fa591e9ed018e8dadf4b340cbf1fadd26e0ddfceb0cf5c9fef90a92add3d509ff9ce3bf03b0e4c6c703aab4a1950283d5f79140000601d501c7a7db27ac86b517cdd0d30caee18d0f000501d501afd4d5018ff1c7018de2956fa881258dab238ad516a1cd0ee89b07b5ef03afe10283870180a73dd722ff1f0cab2d001a01d501d101010000020201120102034813480101020115035b010104140000001d0631181003020201111a02030a040203061230000a01a8010caf2cbd0986028ffd8dd489018ebbb7f59740e0eaefb926eda6c2ef0cf9e296a50a95d2d3d10a82bbc9b303b1f0f19b03abbec3910284aa90dd01ace5c2f756e3b09f27b8e7b117d5a4b70cb2e2a907aaa8ed03b0e0d10190a09b018e90916fcc8d2599af238ad516a8e90ee89b07b8a303b0ed0283db0180a73deb22ff1e0caf0bd50bbf0983038101e701a5694d372321150f0b07050301130ccd0101019e00310101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block10 (.nil))
      27 119 0xdaf0200050601a1010005060191020100000d890700052101fb0201010117011104031678010f1b041b0110050cf9020300000cf31c00050601ef0100050601e70100050601df0100050601db0100050601d3020100000ccf02151f1502011811060107100a081b010101021205021d00330101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,false⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block11 (.nil))
      27 117 0xdaf0200050601a1010005060191020100000d890700052101fb02010201121f110711030415031815030110050cf9020300000cf31c00050601ef0100050601e90100050601df0100050601db0100050601d3020100000ccf020f02020203550404030f0911180501021005021b00330101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1489,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2181 0x14051319031913020227170a01010e000000160128091701100301010101040c200316011225000a0fca010bd52bdf098615fe8ccc9b9d09ff91aea3d307aa8499b3df03aab0ba8bf101ffe9efd3f7018680cce2e93cf4d1b8c724c5fdd5910c97a9f1db09c8ad94af09b9c6d4c103988f86e5039397c6eb01f4efb7a36fa781ed51cfe7e1258d80cf16a1b3c90bd4c5d705a6b6f9039787af0187d7e5018685eb699fff238ad522fed11586b309c8dd07829103989f01f4f97eb53aa922bd220bd50197001a01b701bb010006049c01db2be509861689b495d3930a84a3acdffd07ade6dcc6b103ac8be49fff0280edbc93990186c5c48a873d93fc84c924d8e482df0c9dcc80f509cda2fbe109beb4edaf0399e0fecb0394e6f9e501f5edb2ad6fe0a2c351f9e68f25a08bc116aceda70bdac5b905a993f70398d8e101889dcb0186cae569d691239cdb22fed115919d09cdd30785df0399f101f5f77eb53ac722bd220bdb0196001a01b401b3010100000da502000be72bf109860a8ec7a9d8d107b5abe2ebd503afc2b8c89b0282f4d591dd0187cfb2d8c33dd2d19ccd24feb0ddfb0caa909fa909d78ecac509c8919f8b039d84ee97039885dfd901f7e9a8c170d2e3ef52cde2eb25c6a1a516c3e0e30be6c4fd05aecdf3039bfbc50189a9970187d4d96ac2b523c0e722fed115a6f109d7bf078cfb039d9501f7f37ffb3b8322bd210be7019a001a01b101a401000506ef010bf32bfd09860a98eba6d1a507bcf0e990f903b2f98cf0b70284fbee90a10188d9a1a6ff3e91a6b4d125a3fdb9970cb6d4bddd09e0fa99a909d1edd0e703a0a8dde3039ba4c5cd01f9e59ed571c5a59b53a1dfc725ecb78916dad49f0bf2c4c105b487ef039f9ea9018ab4e30188decd6baed923e4f322fed115bcc509e1ab07949703a0b901f9ef7ffb3bbf22f3210bf30191001a01b1019501000501b1010bfb2c8509860a9fd8cfa1dd07c1f497ff9103b59dc58b9f0286aba9b9f90189b595dba73ebb89efa925bd85f5ff0cbf81fcd509e7c1f8c109d8ab9ccf03a2c0d2eb039db989c501fb8d988d7291d0e353d9ddaf2685f0a116e9f6c70bfac49905b7d99703a1b5c1018b91eb0189bac56bf6f123fcfb22fed115cafd09e7f30798ff03a2d101fb977ffb3be722f3210bfb0191001901b1010d8b02000609ec01872c9109860aa9fccc9ab107c9b99ea4b503b8d499b3bb0288b2c2b8bd018abf84a9e33ef9df87ad25e2d2d19b0ccbc69b8909f1adc7a509e287ceab03a5e4c2b703a0d7efb901fd898ea17384928f54adda8b26ac86851780ea830c86c3dd05bd939303a4d8a5018c9db7018ac4b96ce39524a18722fed115e0d109f1df07a09b03a5f501fd937ffb3ca322f3210c870190001a01ae01fd010005048701f702000c8d2c97098607cd9be1b78703baafc3c7c90289b68ef7df018b83fbd1813f9989d3af25f5b8fee90cd1e8aaa309f6a3aed709e6f5e79903a7b6ba9d03a2a7a2b301fe8789ab73bdb2e554d7d8b926bf90f7178ca3e10c8cc3bf05bff09103a6a9d7018ce39d018b89b36d99a724b38d22fed115ebbb09f6d507a3e903a7c701fe917ffb3cc122f3200c8d018e001a01ae01f6010005048801f302000c912c9b098607cfddb8ee9303bbc1dfd4fd028a8deccccb018bb1f5eb953fadfbb0db2681fd9d9d0cd5ff89df09f9c79ea309ea94cd8d03a8c2b4e103a3b1c4af01fedb868773e3c8c954f3d7ad26cbedc31793f4f50c90c3ab05c1d8e503a7b5a3018d91e1018bb7af6dbdb324bf9122fed115f2d709f9f907a69d03a8d301fee57ffb3cd522f3200c91018e001a01ab01f201020000000c972ca1098607d3bffc80e503bd9d89e98b028b91b98bed018bf6ed92b33fcda5fcdd2694e3caeb0cdca198f909febd85d509ef82e5fb03aa94acc703a580f7a901ffd98191749ce99f559dd5db26def8b5179faed30c96c38d05c4b5e303a986d5018dd7c7018bfca96df3c524d19722fed115fdc109feef07a9eb03aaa501ffe37ffb3cf322f3200c970191001a01af01eb01000505da01e302000c9f2ca9098607d8c3aaeefd03bfc1c283f3028cc0f4b5c5018cd2e1c6db3ff789b7b526adec87d30ce4ced7f10a8584e4ed09f5c0b1e303acaca1cf03a795bba1028180fac949000601af01d5d3c326f8b1cd17aed0fb0c9ec2e50f000501af01ab9ded018eb4cf018cd8a16ebbdd24e99f22fed1168bf90a85b707aed303acbd02818b7ffb3d9b22f3200c9f2c001a01af01e2010200000cdf02000ca32cad098607db8582a68903c0d3de91a7028d98d28ab1018d80dbe0ef408bfb94e126bab0a6870ce8e5b7ad0a88a8d4b909f8df97d703adb89c9303a89fdd9d0281d4f7a54f000501d60155f1d2b727858e9917b6a28f0ca2c2d110000501d601aca9b9018ee393018d869d6edfe924f5a322fed11693950a88db07b18703adc90281df7ffb3daf22f3200ca32c001a01d601de01020000040202011d1201160101482c0102010627030d0c1400000013061832161912020202010d05070e2c000a02f2010cab2cb5098603c2f896ac8f028ec88db489018ddcd0959740b5decfb926d3b8e2ef0cf192f6a50a8ef0b3d109ff9ce3bf03afd0919b03aab4a1950282fcf0dd40000601a601a9d09f279ec7b117c5c4b70caac2a90f000501a601aec0d1018fc09b018de2956fa881258dab22fed116a1cd0ee89b07b5ef03afe10283877ffb3dd722f31f0cab2c001a01a601d501010000000caf2cb9098603c48ab2b9c3028f9feb88f5018e8acaafab40cad0ace526dffd81a30cf5a9d5e10a9294a39d0a82bbc9b303b0dc8bdf03abbec3910283d0edb901acaaa28b56c5cf9327aba3fd17cd95cb0caec29507a7e78903afcc9d018feedf018e90916fcc8d2599af22fed116a8e90ee89b07b8a303b0ed0283db7ffb3deb22f31f0caf0bd10bbf0983038101e701a5694d372321150f0b07050301130cd1010100000cc30212010201011020010a01b70005010101101009040414050cc102030c00390101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block13 (.nil))
      31 136 0xdbd020c06020202011613071217030201011813020f010405010218050200000db52200050601a5010005060197020100000d8d0700050601ff0100050601f90100050601f30100050601ed0100050601e50100050601df0100052001d702100d06012c04110416020329070c010a010112050200000cd3020100000cc5020123003b0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,false⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block14 (.nil))
      31 128 0xdbd02110508013d04050101181602090e010110050200000db51a00050601a5010005060197020100000d8d0700050601ff0100050601f90100050601f30100050601ed0100050601e50100050601df0100052001d7020d020202021a01181713020101010129101012050200000cd3020100000cc5020123003b0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightBandAt1471Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1487,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2372 0x1070081000bd12bd9098615f2e582e3a709f9ffafe7a907a6a1d6a18d03a8d58ff7e301fee6a394d50185bbd5bbcb3cd5a6ecc524b397a7c30c9187e2c109c3b7acfd09b6a7eecd0396bd8eff03928da4ef01f3f1bc996eede19751a5e9b324f9f5dd1695f9eb0bcec5f505a3d9fb0395b5fd018791ff0185d7ef68fbf322fed122f8cf14ff9709c5b906ffdd03979301f4a57eb53a9522bd220bd1019c001a01ba01c301000504a501bf02000bd52bdd098615faa8e3938309fdb5b8da8d07a8e2f6b18103a9e792f3af01ffbdf1dee90185e9c7e2b73cea94fe9924bfd9b28f0c959de68509c6dad4b109b9c6d4c10397c8f1bb039397c6eb01f4c5aabd6f93f0b351c1e3bf2586d091169dc9d70bd2c58905a5c2a70396c1b10187c0bb018685eb699fff238ad522f8cf1586b309c8dd07829103989f01f4f97eb53aa922bd220bd5019a001a01ba01be010005049f01b702000bdb2be309861685ceb3dacd0a82c6c686a307acc4e6c8ef03abc297ace10280c1a7ce870186aeb39cd93d89ba98d724d2bcc2810c9bbeebab09cbcfcfbf09beb4edaf03999ac5950394e6f9e501f5c38ff36fcd879d51ebdad12599d7df16a981b90bd8c3e705a89ee9039892bf018886950186cae569d691239cdb22f8cf15919d09cdd30785df0399f101f5f77eb53ac722bd220bdb019a001a01b101b601020000000be72bef09860a8ce8e0decf07b488c6f8cb03aef8a09fc50282c893acc30187b88a919d3dc884cdd324f882e1e50ca880f5f709d5b9c5db09c8919f8b039cbdecc9039885dfd901f7bedadf70bfb4f152bfc8f525bfe6fb16bff0fd0be4c1a305add7ed039bb4db018991c90187d4d96ac2b523c0e722f8cf15a6f109d7bf078cfb039d9501f7f37fe53b8322bd210be70197001a01b401a7010100000d9902000bf32bfb09860a978afbb6fb07bbcca7a8a703b2aea992a90284ceff8aff0188c1e185e13e86cf82cf259dc981c90cb4c380c309dfa3bbf709d1edd0e7039fe193fd039ba4c5cd01f9baa5cb71b1e2c55393b79925e5f69716d6e0c10bf0bedf05b390f1039ed6f7018a9cfd0188decd6baed923e4f322f8cf15bcc509e1ab07949703a0b901f9ef7fe53bbf22ed210bf3019a001a01b4019801000501b4018f02000bfb2c8309860a9df78d9cc307c0cee7c88f03b4d2af89c10285fe9c9fa701899dc5d3b93eb0aba5f725b6cd96e10cbcef87cb09e5ea8adf09d8ab9ccf03a1f8d8f5039db989c501fae2829371fe80fd53cbabb125ffaaff16e680990bf8bd8705b6e1c903a0eddf018af9f50189bac56bf6f123fcfb22f8cf15cafd09e7f30798ff03a2d101fb977fe53be722ed210bfb0194001a01b4018e010200000d8102000c872c8f09860aa899a7f4ef07c892c7f7eb03b888b7fca502888587fde3018aa79cc7fd3eeef5daf325dc93b6c50cc9b1929709efd480fb09e287ceab03a59c80a903a0d7efb901fcddccff72f0aed1549f99d526a5ba9b16fcefdd0c84bac305bc9acd03a48ffb018c85a9018ac4b96ce39524a18722f8cf15e0d109f1df07a09b03a5f501fd937fe53ca322ed210c87019a001901e9010d80010200001b0403010118430202010f0810040201010111040101011d00051c01070101012707021302025e0610030119170118011812000b04b7018d2c95098607cbf4b88fd903b9e3bcb5d7028988bded81018aec88829f3f8e9af5b125eef6c6b70ccfd297bd09f4c8fc8909e6f5e79903a6edd48303a2a7a2b301fddbb2b573a9c5bb54c990e726b8c1e91788a7bf0c8ab9a105bef78f03a5e189018ccb83018b89b36d99a724b38d22f8cf15ebbb09f6d507a3e903a7c701fe917fe53cc122ed200c8d018a001a01ae01f901000504b801f502000c912c99098607ceb5d89fcd03baf5bfb1a30289e08cb795018b99faa98b3fa389878525fbb8d1830cd3e89b8109f7eca3bd09ea94cd8d03a7f9b6bf03a3b1c4af01feafa0d973cfd4d754e58af326c59c9d178ff7ab0c8eb8b505c0dfbb03a6ecbd018cf9bf018bb7af6dbdb324bf9122f8cf15f2d709f9f907a69d03a8d301fee57fe53cd522ed200c91018e001a01ae01f401000504b901ef02000c972c9f098607d297c8b7bb03bcd0c3ead5028ae3c2a6b3018bdee5e3ad3fc2aea1c3268e9be0f50cda89a0a709fce19ecb09ef82e5fb03a9cb8a9903a580f7a901ffad868f7488ebc1558f828526d8a3eb179baf8d0c94b79305c3bbfd03a8bdcb018dbf99018bfca96df3c524d19722f8cf15fdc109feef07a9eb03aaa501ffe37fe53cf322ed200c97018e001a01dc01ee010200001d0201011b130b120f04180415010214050112000000100201010116170102185a1d141d1603102c000a05cf010c9f2ca7098607d79a88d7a303bef4c9e1ed028c92dfbadb018cbacab1853fec8ac4eb26a79ff68d0ce2b5a7af0a83a7edb309f5c0b1e303abe2cf9103a795bba10280d4e2d746000601af01c6f69d26f1d8d317aacee50c9cb5bb0f000501af01aad4b3018e9c91018cd8a16ebbdd24e99f22f8cf168bf90a85b707aed303acbd02818b7fe53d9b22ed200c9f2c001a01af01e5010100000ce102000ca32cab098607d9dba8e79703c086ccddb9028ceaae84ef018ce8bcd7f14080f8d6bf26b3e280d90ce6cbaaf30a86cb94e709f8df97d703aceeb1cd03a89fdd9d0281a8d0fb4f000501a90155e2f0a926feb38717b29ed10ca0b4cf10000501a901abdfe7018ecacd018d869d6edfe924f5a322f8cf1693950a88db07b18703adc90281df7fe53daf22ed200ca32c001a01a901e001000502d601d902000cab2cb3098603c2aad2d4d1028e99cb9997018dc4a1a5c940aad4f9e726cce695f10ceef7b1fb0a8d91e3cf09ff9ce3bf03af85f6c503aab4a1950282d0adc343000601ad019ae4c12797e7ef17c1bea90ca8b2f70f000501ad01adf6cf018fa7c5018de2956fa881258dab22f8cf16a1cd0ee89b07b5ef03afe10283877fe53dd722ed1f0cab2c001a01ad01d801020000010700810cd502000caf2cb7098603c3bcd5d09d028ef199e3ab018df293ccb540bfc38bbb26d9a8a0bd0cf38db5bf0a90b58b830a82bbc9b303b091d98103abbec3910283a49be701ac8cd1d556b6decd27a4c2a317c98e950cacb28b07a6c69703af8283018fd681018e90916fcc8d2599af22f8cf16a8e90ee89b07b8a303b0ed0283db7fe53deb22ed1f0caf0bcf0bbf0983038101e701a5694d372321150f0b07050301130cd4010200000cc502140c0414011901011d1101020c050cc1020301c7003b0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block16 (.nil))
      32 138 0xdc50200050601bf0100050601b70100050601a901000506019901000506018f020100000d810700052401fb0215080302010110010730090602040101012907160102161900052401f70100050601ef0100051e01e7020a08071811030103111c1b240407010110050200000ce31900050601d90100050601d5020100000cc7020109003d0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block17 (.nil))
      32 144 0xdc50200050601bf0100050601b70100050601a901000506019901000506018f020100000d810700052601fb020f04010102010101161a1f04020405011603110711040202181b00052801f70100050601ef0100052201e7020204061911010611075f0e040601300a0607010114050200000ce31d00050601d90100050601d5020100000cc7020109003d0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1483,1,true⟩],1511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 2086 0x10700810dad02000be72beb09861694c6adb7a50a89abceeacb07b1c28f92b703ade3efce990281ef8fe28f018789b982d13db2ebafdf24eba6e9b90ca3e2a39309d28fbc8709c8919f8b039bafe9ad039885dfd901f6e9bf9b7098d6f552a3958925b2f2a716b891b10be0b9ef05abebe1039aa7870188e2ad0187d4d96ac2b523c0e722eccb15a6f109d7bf078cfb039d9501f7f37fb93b8322e1220be7019f001a01e301ac01020000041d1817100405180f040201010106030604050114000000042d1c03100203300c020328001006b7010bf32bf709860a93caa582a707b983a3d78303b198e1d68d0283f5a180bb018892e0c3a53df1a09ecb2590e092ad0cb0a0868f09dbf6819309d1edd0e7039ed280b1039ba4c5cd01f8e4b3b7718add9952f6e6bd25d8f4b316cef9850becb39b05b1a2f5039dc8930189edb10188decd6baed923e4f322eccb15bcc509e1ab07949703a0b901f9ef7fb93bbf22e1210bf30191001a01b1019d0100050af0010bfb2bff09860a9ab489928f07be8486da8b03b3bc8386850285a481ea830188eea5c3dd3e9aee939325a9dbd8a50cb8c99db709e2baaf9b09d8ab9ccf03a0e8e589039db989c501fa8bd69f71d6e1b153aec7b525f2a0bb16de93bd0bf4aee305b4f2ad039fde9b018aca890189bac56bf6f123fcfb22eccb15cafd09e7f30798ff03a2d101fb977fb93be722e1210bfb0191001a01ef0193010100000201010201010113340c060401010113160401011204031c00051c0104010007010101140413051304015d180201301305011811000b039701872c8b09860aa4d2dfa9eb07c5c59b9ed703b6f0f58df90287aa9388af0189f7cd84b13ed9a381ff25cf9581990cc58780b309eca0f4a709e287ceab03a48afc8d03a0d7efb901fc86cabb72c8e7d5548298e92698a2c716f4fb910c80a88f05baa9c103a2ffa7018bd58d018ac4b96ce39524a18722eccb15e0d109f1df07a09b03a5f501fd937fb93ca322e1210c870190001901b2010d8501010400060bbc010cff02000c8d2c91098607c9a5e5c0fd03b8cbae91f30288ad9bd7c5018abca0e4db3ef8bdb9b525e1f1d5d30ccba5f1f109f19496ed09e6f5e79903a5dc87cf03a2a7a2b301fd8484c97381eae754ac81c326aba3cd1780aefb0c86a4e505bd858b03a4cfed018c9acf018b89b36d99a724b38d22eccb15ebbb09f6d507a3e903a7c701fe917fb93cc122e1200c8d018f001a01df01fe010200006b06040201180414280302010101170117010d080301160000004219321403021a17030e0102010202011030000b04be01912c95098607cbe69782c103b9dcfee9ef028984cc8ca9018aea83a4f73f8da4b3d925eeafb8cf0ccfbabdc509f4b6adf109ea94cd8d03a6e7b9fb03a3b1c4af01fdd7d5fd73a7ecf354c7f1ff26b7f9d11787fc970c8aa2c905beece703a5daf1018cc8fb018bb7af6dbdb324bf9122eccb15f2d709f9f907a69d03a8d301fee57fb93cd522e1200c91018a001a01af01f901000505e501f302000c972c9b098607cfc6e1a4e703bbb7b7ede9028a87d4dbbf018baed785a13facbeeb8f26818c8d890cd5d9af8309f9a9d0b709ef82e5fb03a8b8c5bd03a580f7a901fed5908b49000501af0154f1dad926cafad71793b0810c909f9f10000501af01a7abb7018d8ebd018bfca96df3c524d19722eccb15fdc109feef07a9eb03aaa501ffe37fb93cf322e1200c972c001a01af01f201000505df01eb02000c9f2ca3098607d4c7c4a7ef03bddad99de1028bb6b5c587018c8a9c85d93fd68cdfd7269a87d3810cde82c6ab09ffedfebf09f5c0b1e303aacfaa9503a795bba101fffcb2f349000601e101a9bbd126e4a6df17a2cab90c989ae70f000501e101a9c1bf018deb95018cd8a16ebbdd24e99f22eccb168bf90a85b707aed303acbd02818b7fb93d9b22e1200c9f2c001a01e101ea010200001b01011801130515170102011815010f0b01120000000603010101012b040116010101a303040a080201021431000a05a5010ca32ca7098607d787f5e9b303beeca9f5dd028c8de5f9eb018cb7fec5f53feaf3d9fb26a6c5b5fd0ce29791ff0a839095c309f8df97d703abdadcc103a89fdd9d0280d084a746000601a601c5ac8d26f0fce317aa97d50c9c98cb0f000501a601aaccc3018e99c1018d869d6edfe924f5a322eccb1693950a88db07b18703adc90281df7fb93daf22e1200ca32c001a01a601e501010000000cab2caf098603c18fcba5d5028dbcc6e3b3018d93c3c6ad4094c1cec326bfc0fbf50ceac0a9a70a89d4c3cb09ff9ce3bf03adf1c19903aab4a1950281f7a78f46000501a90155fd8d85278aa8eb17b9b28d0ca4949310000501a901ace2cb018ef699018de2956fa881258dab22eccb16a1cd0ee89b07b5ef03afe10283877fb93dd722e11f0cab2c001a01a901dd010100000cd902000caf2cb3098603c2a19bfdd1028e93f79897018dc1a686c940a9a8c8e726cbfedef10ceed4f4fb0a8cf6dacf0a82bbc9b303aefcf3c503abbec3910282caf8c3490006019d0198fdc12796feef17c0ffa90ca891f70f0005019d01adedcf018fa4c5018e90916fcc8d2599af22eccb16a8e90a92c706fc8f03b0ed200005019d013deb22e11f0caf07001a019d01d8010200000ccb02000cbd2cc10986018ee1bee7ab40f290f4e526f7d6f9a30cfd9cfde10a98aeab9d0a8de7ae8903b2e4e3df03afa2ba830284efd5b901abd1b0e956fac79327c3abfd17dbcdcb0cb68a9507a484b303b1d49d0190c6df018fb18370cab725c3bd22eccb16c28b0a9e8506fc8f03b4d701f3a77fb93eb122e11d0cbd0bcb0bbf0983038101e701a5694d372321150f0b07050301130cca010200000107008101a6002d0101000100
      (by decide) ⟨755, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1483,2,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 206 0xdcd0200050601cb0100050601c50100051c01bd021a0307301818080f1909040901020e1100052201ad01000522019f02020602030201011810070104721003072e02180114050200000d95020100000d87020d080501190e0a170a2d00054a01013009060400051f0101180200052401ff0100052401fb02140201191804100b0202040202020201210814080301161900052201f50100050601eb0100051c01e7023c24130206020202111f0d0308040e050200000cdf1700050601db020100000ccb020109003f0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,2,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 190 0xdcd0200050601cb0100050601c50100052001bd020b0703020112072c04150219130203090f01121500052201ad01000522019f020d0406012d030a0e0704020404010113171e010114050200000d95020100000d8702045a0204071107130101030a08030301103500051801ff0100051801fb020b2329221118060a010f0a0d00052201f50100050601eb0100051c01e70201010203180b255c1507182107090e050200000cdf1700050601db020100000ccb020109003f0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,false⟩],1485,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block18 (.cons fangEightBandAt1471Block15 (.cons fangEightBandAt1471Block12 (.cons fangEightBandAt1471Block9 (.cons fangEightBandAt1471Block8 (.nil))))))
      32 88 0xd9902000506018b020100000d81020204340b21041a1205010e0406020e050200000cf31d00050601eb0100050601e70100050601e10100050601d90100050601d30100050601cb020100000cc7020109003d0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1481,1,true⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2485 0x10700810dcd02000bd12bd3098615e7bdb9abb109f4edb1aaff07a2bf938ebb03a6f9e5e3d501fde2d6d5b30184f6de94ad3cb5fca0c324a0b0f9f50c8ae5d3a709bec1c5cb09b6a7eecd0394eb979903928da4ef01f2f3c18f6eb4c0c150fbeb8524e6eaeb168ac08d0bc8c69305a0fcfd0393e4cb0186cc990185d7ef68fbf322fed122e6c914ff9709c5b906ffdd03979301f4a57eb53a9522bd220bd1019f001a01ba01cc01000501ba01c702000bd52bd7098615eefda7fab509f8a1d7fdbb07a4ff8da8e703a88b9da9e901feb9f7ffbf0185a4b8e1a13ccadfcf8f24acecc9890c8ef9c38309c1e394b709b9c6d4c10395f6b1bd039397c6eb01f3c7848b6edabc855197d6d924f3bed716928c810bccc39f05a2e4b10394efb70186fabd018685eb699fff238ad522e6c91586b309c8dd07829103989f01f4f97fa33aa922bd220bd5019a001a01ba01c6010200000dbf02000bdb2bdd098615fa9d8df0fb09fdb091f99507a8df84d0a903a9e5b0d38701ffbce9fed10185e980d4cf3ce9f4d58124bfc5ffe70c9597aacd09c6d5cad909beb4edaf0397c798f30394e6f9e501f4c4a8c56f93b5ab51c1b8972586bcb9169dbdef0bd2bef105a5bfbf0396bfd90187bff30186cae569d691239cdb22e6c915919d09cdd30785df0399f101f5f77fa33ac722bd220bdb01a0001a01b701be01000504a0010be72be909861690dcd9de870a87cd85f0c907b09ef39fad03ad99d7a5c30281c2cdfcf50186f290bbab3da89ee0e524e4f8eda30ca1d2f9e109d0bab79d09c8919f8b039ae8e7df039885dfd901f6bef1b97085a7f75294fb9325acb7fd16b4a1cb0bdeb69505aaf5db0399e09d0188cadf0187d4d96ac2b523c0e722e6c915a6f109d7bf078cfb039d9501f7f37fa33b8322db220be70197001a01b501af0100080e8a01000bf32bf509860a91e9f9e7fd07b7dee1eeb103b0cdfdf7ff0283c8b1fb990187fba0a2873de6c8ecc9258aabdadf0cae8ec8f509da9fa3e109d1edd0e7039e8ab6cb039ba4c5cd01f8b9baad70f79ac352e8be8f25d2b3c116cb85a70beaadb905b0abf7039d80e10189d5cb0188decd6baed923e4f322e6c915bcc509e1ab07949703a0b901f9ef7fa33bbf22db210bf30192001a01b4019f01000502e5019702000bfb2bfd09860a98d2c78cf507bcded6a38903b2f0ed84a70284f6f4cfb10188d6d5bbef3e908fc9e125a3a2f9870cb6b6a8ad09e0e2c1b909d8ab9ccf03a0a0eb93039db989c501f9e0c0a571c391cb53a095b725ebdb9916da9d8f0bf2a7d105b3fadf039f96b9018ab2930189bac56bf6f123fcfb22e6c915cafd09e7f30798ff03a2d101fb977fa33be722db210bfb0194001a01b10196010006049301872c8909860aa2efbb84a907c49ec4f28d03b6a593d6e30286fcd8cdd50189dfe5a2cb3eceb9d5c525c8d5e6c30cc2f1f7c109eac7adfd09e287ceab03a3c2b9ff03a0d7efb901fbdb899972b5849753f3d8b32691d6dd16f180eb0bfe9ef505b9b0fb03a2b6fd018bbcff018ac4b96ce39524a18722e6c915e0d109f1df07a09b03a5f501fd937fa33ca322db210c870190001a01b40187010100000d8102000c8d2c8f09860aa7fdf5808307c7febc99cf03b7ffa780810287ffcacce7018aa4ad95f93eedcedbb725dbaf9da10cc98fdf8b09efb9e49f09e6f5e79903a593a1b503a2a7a2b301fcd8add372edfdbd549db9f126a4d4bf16fcb2d90c849ac705bc8c8903a4879f018c82b5018b89b36d99a724b38d22e6c915ebbb09f6d507a3e903a7c701fe917fa33cc122db210c8d019a001901ae010d80020005048901fd02000c912c93098607cabeb6b3fb03b990dec6950288d6ebf6f3018ad287e2ed3f82b28a8325e7eaecb50ccda3cee709f2dbb38b09ea94cd8d03a69ebbd903a3b1c4af01fdabf0cf7393f98154b9a5c526b1a8ab1783fecd0c8897d305bdf3bd03a5928b018cb0d9018bb7af6dbdb324bf9122e6c915f2d709f9f907a69d03a8d301fee57fa33cd522db200c91018e001a01ac01fc010006048a01972c99098607ce9eaddbbd03baeaf1efb30289d9ddf685018b96cfd69b3fa1c78ff525fac4a3930cd3c1b6b109f7cde9ad09ef82e5fb03a7efa38f03a580f7a901fea9958945000501af0154e3878326c4a68d178fb0bb0c8e93a510000501af01a6e2ad018cf68f018bfca96df3c524d19722e6c915fdc109feef07a9eb03aaa501ffe37fa33cf322db200c972c001a01af01f5010100000ced02000c9f2ca1098607d39ea2909503bd8de0fbdb028b88a0ca9d018bf284f0833fcb8ded8d2693bbc1bb0cdbe995e909fe91878509f5c0b1e303aa85d7d703a795bba101ffd09b814f000601af019adeab26ddcde5179ec8a30c968dbd0f000501af01a8f885018dd2d7018cd8a16ebbdd24e99f22e6c9168bf90a85b707aed303acbd02818b7fa33d9b22db200c9f2c001a01af01ec010200000ce902000ca32ca5098607d5de9caac103be9f98c1ef028bdfc1f4a9018c9fdfbcf73fdff19bd9269ff790cf0cdffd85c50a81b2d5f109f8df97d703ab90f1fb03a89fdd9d0280a3ddfd4f000601a601b6c9ff26eaa1d117a694970c9a8ac90f000501a601aa82f1018e80fb018d869d6edfe924f5a322e6c91693950a88db07b18703adc90281df7fa33daf22db200ca32c001a01a601e801020000000cab2cad098603c0c287ce97028d8e84c8c1018cfb94d6df4089b7f8f126b8eeaef70ce8a4e4fd0a87f5f3c909ff9ce3bf03ada7a6c303aab4a1950281cae3f546000501de0155eea1a72783c9a917b5abff0ca284e110000501de01ac98c9018eddc3018de2956fa881258dab22e6c916a1cd0a8fa306faf503afe120000601de01d722db1f0cab06001a01de01df0101000017020101020115023a0501040202160210040e030304050118000000191d1305080d031003052d010101060e02031234000a02f1010caf2cb1098603c1d3bf94ab028de5a5f2cd018da8efa3d3409e9ba7bd26c5a9fe8b0cecb8d4d90a8b97c2b50a82bbc9b303aeb2c0e703abbec39102829ea6f140000601a1018a8cfb27909d9517bcf7f30ca681ed0f000501a101ada3b5018f8be7018e90916fcc8d2599af22e6c916a8e90a92c706faf503b0ed20000501a1013deb22db1f0caf07001a01a101db010103000701a101cd02000cbd2cbf0986018ec8ecb0e940e6f78ac726f0fad3910cfafe9bdb0a96cd96af0a8de7ae8903b299dce503afa2ba830284c2d1a301abb3e0b356ebc5e127bcc2cf17d7c1c90cb3f7d707a2e3c103b189af0190ade5018fb18370cab725c3bd22e6c916c28b0a9e8506faf503b4d701f2fd7fa33eb122db1d0cbd0bc90bbf0983038101e701a5694d372321150f0b07050301130ccc01020000010700810cc9021e01110f01100d0101010d030f0103050402010214050cc7020301bd003f0101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightBandAt1471Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,true⟩,⟨1481,2,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 140 0xdd50200050601d10100050601cd0100050601c90100050601c10100050601b10100050601a1010005060197010005060189020100000d830700050601fd0100050601f70100050601ed0100050601e90100050601e10100052601dd02020204020201010101051102181602015e13043f0902010118050200000ccd020100000cc902012900450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,2,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 136 0xdd50200050601d10100050601cd0100050601c90100050601c10100050601b10100050601a1010005060197010005060189020100000d830700050601fd0100050601f70100050601ed0100050601e90100050601e10100052201dd021504043201170c0201010202020201111817080114050200000ccd020100000cc902012500450101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1471Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,false⟩],1473,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1471Block22 (.cons fangEightBandAt1471Block21 (.cons fangEightBandAt1471Block20 (.cons fangEightBandAt1471Block19 (.cons fangEightBandAt1471Block25 (.cons fangEightBandAt1471Block24 (.cons fangEightBandAt1471Block23 (.nil))))))))
      17 1052 0xdd502000bcb2bcd098615dc9dd3b4eb09efdef7afa5079edf9be6f903a59fd2bab701fcdfe4d6a10184b296a0ff3c96e79ad1248dd7c3970c84c7ebdd09b9cf8fa909b1b9d5df03939aafe30390bdf1f501f1f69cd56dfbc79b50d289c724d3ed8915ff8e9f0bc2cac1059ea1ef039294a9018686e3018592f568c5e122eccb22e6c914f4ad09c0c306fc8f0395c101f3a77eb539f722bd220bcb019b001a01ba01d4010200000dcf07000501c801d1098615e3ddc283ef09f3939e81e107a19f9681a503a6b18a80cb01fdb78680ad0184dff0edf33cabcac99d249a9392ab0c88dbdbb909bcf0de953b000701c801a5ca8703000701c801c9dfd16ea1c2df50edf59b24e0c0f51686da930bc6c7cd05a089a303939f950186b58723000b01c801e6c902001901c801c901001801c801ce010203000a01010602f5010dcd02000bcf2bd3098615e7bfb29bdd09f4eea2bb9307a2bfe6899f03a6fa8bbeb101fde2eda5b70184f6ea81a93cb681d28724a0b497d10c8ae6dd9b09bec2b1ef09b4d8bbd30394ebbba50391c893f101f2f3d6e36eb4caad50fbf2a124e6ee8f168ac2890bc8c79705a0fdb90393e4ef0186cca50185c0f168e9ed22f8cf22eccb14fbc909c3e706fec30396cd01f3fb7eb53a8b22bd220bcf019b001a01b701cc01020000000bd12bd5098615eb9ffcbe8309f6c8dbbf8d07a3dffeea8103a7c2f3eaaf01fe8ec5bfe901858ddba1b73cc0b58f9924a6d3898f0c8cf1838509c093bdb109b6a7eecd0395b194bb03928da4ef01f39dbfbd6ec7cbb35189eabf24ed9991168ea8d70bcac68905a1f1a70394aab10186e3bb0185d7ef68fbf322fed122eccb14ff9709c5b906ffdd03979301f4a57eb53a9522bd220bd1019d001a01bb01c90101000001070081000bd52bd9098615f2e19182cf09f9fdcdc78107a6a0b0abc503a8d4c4c2ab01fee5f5f4cd0185bbbde1d33cd59c89bd24b390ec8b0c9185ced909c3b5d4b509b9c6d4c10396bcc6e7039397c6eb01f3f190f16eedcdbf51a5dafb24f9ef951695f5f30bcec3ed05a3d9830395b5b5018791e7018685eb699fff238ad522eccb1586b309c8dd07829103989f01f4f97fb93aa922bd220bd501a1001a01e901c301010000131a0102131d090603010301013d04040301120000001a1908101813010101020f080116020d0804122e000a01be010bdb2bdf098615fe82efe9c109ff8cf8d2ef07aa80facdeb03aaaefdc6a501ffe8fec3e301868091c1fd3cf4b6c0f324c5edc0c50c97a4c09709c8a8f6fb09beb4edaf03988dd2a90394e6f9e501f4eecaff6fa6d0d151cfc3d5258cf09b16a1a9dd0bd4c0c305a6b4cd039785fb0187d7a90186cae569d691239cdb22eccb15919d09cdd30785df0399f101f5f77fb93ac722bd220bdb0bcb0bbf0983038101e701a5694d372321150f0b07050301130dbb010101b4001b0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
end

theorem fangEightBandAt1471_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1471,1,false⟩],1473,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightBandAt1471Block26

end OddWeirdSubproblems
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightBandAt1481Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,false⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 569 0xe38010603010201010111061602011106017104031503290818050216000f3b01af0100050601ab020100000ca50203020301010101173d0801010101540503020101114c0f0506021a050225000501010b02f4018d2cd709860294f5c78eef019186dc8df141f7b5c0bf27c7d3a6d90d97f18cf30aa4ac859109efb9e49f03b6e481db03a593a1b50287a2b49d77d5bad357e0e6df27f1e8f117f7bef70cc4d7e905d9b3c703b5d2910191f0db018c82b56d99a724b38d24a18715ebbb09f6d507a3e903a7c701fe917fa33cc122db1e0c8d7e001a019f01ad01000502ee010c912cdb09860295d18b929b0191b6d589c5428d9b84ab27d4dd82cd0d9c9f80ef0aa7df91e509f2dbb38b03b7f585f703a69ebbd90287f9b6e177fd81cf57fde7cb27ff80c517ffb3c30cc8ea9d05dba4d303b6e2e50192a0f7018cb0d96dbdb324bf9124a18715f2d709f9f907a69d03a8d301fee57fa33cd522db1e0c917f001a01cf01a90101000024130202011821050d000801010114100c190116000000060102010117181401710702021702181603121d000a01a0010c972ce109860191fecac38342adf3aa8d27e8abccbb0da2e3eee90aacebe4e309f7cde9ad03b9cecca103a7efa38f0288fbfac778b8ac8958a9a8ed2892e483188ba2b50ccf85eb05de8ea503b8bbe30192e9a1018cf68f6df3c524d19724a18715fdc109feef07a9eb03aaa501ffe37fa33cf322db1d0c970c870bc90983038101e701a5694d372321150f0b07050301130ca30101019600110101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,false⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 785 0x154a0112262e110301010101012c02020a040f00054c010301160300144c010b04fd01c1020103000501f80101010005039a010100000cb102080b010101012a0628020302010129060e0202010102020218050200000ca9020127001605fa01010700810cc102000c872cc5098607ebc8e2aa8103c895b8aaaf0291d9d4ffe9018faefbe1b74195accf99278ce7c98f0d84a2c3850a95868c9709eac7adfd03b1d7aedd03a3c2b9ff02849ae8eb76a3bba556dea2f927b6beb717d3f2a10cb284ff05d0f6d103b0c797019097dd018bbcff6ce39524a18723fcfb15e0d109f1df07a09b03a5f501fd937fa33ca322db200c870193001a01a801c001000501a801bb02000c8d2ccb098603c9f8becdc50292e1f2aec3018ff6a9cf9d41b5e4afd327a0a2cfe50d8ae0eff70a9a8dd5bd09efb9e49f03b3af9cbf03a593a1b502859caad976deaad75789b8f327ca8e9d17dfd5ab0cb89ab505d3ddbb03b29ebd0190dfbf018c82b56d99a724b38d23fcfb15ebbb09f6d507a3e903a7c701fe917fa33cc122db1f0c8d0188001a01a801ba010200000cb702000c912ccf098603cb8fedbaa90293bcdba2ff0190a5f2ede141cbb49acf27ad9fa9c90d8f8ab8c30a9dbdb18109f2dbb38b03b4bf90ab03a69ebbd90285f2d6cd7785caa357a69cef27d798e117e7c2870cbca8d905d5ccd703b3ae8101918fab018cb0d96dbdb324bf9123fcfb15f2d709f9f907a69d03a8d301fee57fa33cd522db1f0c91018e001a01cd01b60102000005010201010119090a021803730203300c010701020216000000231730010113033f05070a2a000a01bd010c972cd509860294c4f8d1d90190eda0dbc741ebebfb8927c0dab09f0d95c8e5b50aa2c4faa709f7cde9ad03b696fe8d03a7efa38f0286f498bb77c0b9d557d1b2e927eae8c717f3a5910cc2be8f05d8b3c103b585a70191d78d018cf68f6df3c524d19723fcfb15fdc109feef07a9eb03aaa501ffe37fa33cf322db1e0c970bfb0bc90983038101e701a5694d372321150f0b07050301130caf010100000ca7021515470e01010f10010504080c050ca3020301b300190101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 1066 0xcd70200052001cb02020602150207120619541b0204020116023112050200000cc502011d000504e70101010005068a010101000507ad010101000508c4010101001401010b01e101d702000bfb2cb1098607dec7defdb503c2a0ce8abb028e93c8b9bd018dc18dc8e340a99db8ad26cbf8889b0ceed2d8890a8497c2c309e0e2c1b903ac87ebc103a0a0eb930280eb8da774df9da955ceaf8d26f589e317acd2d50c9dbdcb05c7cac503aaf9c3018ea8c1018ab2936bf6f123fcfb23e4f315cafd09e7f30798ff03a2d101fb977fa33be722db200bfb018e001a01dd01d601020000041d1302020b0e0906020202030827011702120000001c0102010215030130011303160418170101122e000a06e2010c872cbd098607e6a9c4e6e903c5e4aaf4c70290a2ccf991018ecf89ea8f40e9e1c7c126f2d491a70cfbc6db8d0a8e9ff2ef09eac7adfd03afb5a6a503a3c2b9ff0282ece3e375d4adad56a4a1a1279c8f8f17c489890ca9e09705cd94b903aea5ef018fb7a5018bbcff6ce39524a18723e4f315e0d109f1df07a09b03a5f501fd937fa33ca322db200c87018b001a01a801c9010100000cc302000c8d2cc3098603c7c699a9cd0291aa8f98fb018f9687fae5418a83cf8b27868295ed0d8280dccf0a93a48b8509efb9e49f03b18c83d703a593a1b50283edcf81768ef5af56cf9aab27afd1e517cfe4a30caff1bd05cff9b303affc85018ffed7018c82b56d99a724b38d23e4f315ebbb09f6d507a3e903a7c701fe917fa33cc122db1f0c8d018e001a01a901c201000501a901bf02000c912cc7098603c8dce2f7d1029284bbae97018fc5b1b0c9419fc4fee72792f698f10d86a7b2fb0a96d1c5e909f2dbb38b03b29b97a303a69ebbd90284c3c19576b5fadb56ebeb8727bcd3c917d7cbdf0cb3fd8105d1e7af03b18ae90190aea3018cb0d96dbdb324bf9123e4f315f2d709f9f907a69d03a8d301fee50182f13cd522db1f0c910189001a01a901be01000501a901b902000c972ccd098603cabed1acd702938bfdce8101908cafc19f41bfe786b127a6a49db70d8ce1b4bd0a9bd5ddff09f7cde9ad03b3f1f4d503a7efa38f0285c4acb376f0c2dd5796e49127d0969f17e3a6f90cba8ea705d4cca903b2e0ff0190f5d5018cf68f6df3c524d19723e4f315fdc109feef07a9eb03aaa501ffe30182f13cf322db1f0c970189001a019d01b8010005019d01b102000c9f2cd509860190eb82ace741eae9e5e927c08ca3bf0d95aee1950aa2b0d3c709fe91878503b6909bed03aa85d7d70286f090db77becdb557d085c927ea99e717f2f5f10cc2a5af05d8a8a103b4fec70191d4ed018dd2d76ebbdd24e99f23e4f3168bf90a85b707aed303acbd02818b0182f13d9b22db1d0c9f0bf30bc90983038101e701a5694d372321150f0b07050301130cb0010200000cad0217011d1e01010101010f10010f020e050cab020301b3001f0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 1326 0xbf32c9d09860ab58f9a8cf507d1cfb5a38903bcafde84a7028acfebcfb1018bd4bebbef3fbdd6c9e1268bb3f9870cd991a8ad09f3b49ccf09da9fa3e103a6bc89c5039e8ab6cb01fdbdd2c3739c82cd54bf9bc126b480ef1785cda90c8983f705bea4d903a5afcf018cbac50189d5cb6baed923e4f323c0e715bcc509e1ab07949703a0b901f9ef7fa33bbf22db210bf30192001a01b201ed0101030007048d01e502000bfb2ca5098607d6e0dcfca103bedac1c48f028c838ddc89018cb2b1ed973fe8adf7b926a581faef0ce1d5fea509fa88aff709e0e2c1b903a8d88ffd03a0a0eb9301fee889cb73e9bec554f8839926cdea9717958cc10c9192df05c1fcf103a7caf7018d98fd018ab2936bf6f123fcfb23c0e715cafd09e7f30798ff03a2d101fb977fa33be722db200bfb018e001a01ac01e4010006048e01872cb1098607debad8c28503c29ad6e3eb028e9080ef8d018dbf9ef79340a8b0fbfd26cbb6fdcb0ceebcff990a8486ccf309eac7adfd03ac8299d103a3c2b9ff0280e7dc9774ddd8b955cd9edd26f4c89317acaba50c9da8fb05c7c19503aaf3f3018ea6d1018bbcff6ce39524a18723c0e715e0d109f1df07a09b03a5f501fd930181ed3ca322db200c87018b001a01af01d7010005078501d102000c8d2cb7098607e2a7d6a4f703c3fae1b3d9028f96bab8cf018e85d5bc9140c8b2be9f26ded1bef90cf4f0bfd30a8985dbb109efb9e49f03add79ebb03a593a1b50281e7c5bd7597e5b355f7ecbf2787f79117b7fad70ca3b48905caa3a703acc8b1018eedbb018c82b56d99a724b38d23c0e715ebbb09f6d507a3e903a7c701fe910181ed3cc122db200c8d018f001a01b301d001020000010700810ccd02000c912cbb098607e4f0aa91c303c5909393cd028ff08bbefb018eb4cf94e540ddde958b26ebb8bfed0cf992eacf0a8cafe58509f2dbb38b03aee5a1d703a69ebbd90282bce18175bec3af5694a0ab2794ebe517bfdaa30ca7bbbd05cc8fb303add685018f9cd7018cb0d96dbdb324bf9123c0e715f2d709f9f907a69d03a8d301fee50181ed3cd523b5200c910199001a01a601cc01020000000c972cc1098603c6f09de3bb0290f6c588bd018efb85d9e340fddfd7ad26fed3819b0cffc6ab890a91aef3c309f7cde9ad03b0baa6c103a7efa38f0283bccaa775f8d0a956beee8d27a89ae317cba9d50cadc6cb05cef1c503afaac3018fe3c1018cf68f6df3c524d19723c0e715fdc109feef07a9eb03aaa501ffe30181ed3cf323b51f0c97018c001a01dc01c501010000030101010201010201181701130401541d020201012c1107020201011c0000001605152b1101020202020130000502d50148011203000a02e3010c9f2cc909860292a9e79595018fd8f98b8b41a8b785852798a183830d888b81810a988386eb09fe91878503b2d6acf903aa85d7d70284e781af76c68ca156f7d5e527c2848b17dae8ed0cb5d5b305d2c9dd03b1c5eb0190c1f9018dd2d76ebbdd24e99f23c0e7168bf90a85b707aed303acbd02818b0181ed3d9b23b51e0c9f0180001a01a101bd01010000000ca32ccd0986029383b89bc1019087f2e3df41bde2dbf127a58883f70d8cadabfd0a9bad90bf0a81b2d5f103b3e4b09503ab90f1fb0285bc9cf301b088acbb579489d127cef8df17e2c8b90cb9dce705d4b5e903b2d3bf0190f195018e80fb6edfe924f5a323c0e71693950a88db07b18703adc90281df0181ed3daf23b51e0ca30be70bc90983038101e701a5694d372321150f0b07050301130cb9010100000cb10201010101011c04010f3917210903030210050caf020301bf00250101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block3 (.nil))
      21 80 0xcef0200050601e50100050601d90100050601d10100050601cd0100050601c70100052001bf026908062e1b090804141f090802010102010112050200000cbb020100000cb302012300270101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,false⟩],1513,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block1 (.cons fangEightBandAt1481Block0 (.cons fangEightBandAt1481Block2 (.nil))))
      19 349 0xcd70200053001cb0203010202060007010101120403150101011701700103020119170e030104020222050200000cc51e00050601bf0100050601b90100050601b1020100000cad0208001b02ad010a22010302010117012f59150402020101011811170503011605021800075501a502010101025c0402011647144c1b010e050213000637010402160313020212020203541b04051602270406140000004203021913030101161501020101130526020201020201011831000a01a0010c912ce109860191ff8697b742ae8eb99927e8bbef8f0da2e9a5850aacf0829709f2dbb38b03b9d080dd03a69ebbd90288fce6eb78b8dda558a9ccf92892f4b7188baca10ccf8aff05de90d103b8bd970192e9dd018cb0d96dbdb324bf9124b38d15f2d709f9f907a69d03a8d301fee57fa33cd522db1d0c910c8d0bc90983038101e701a5694d372321150f0b07050301130ca30101019600190101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1499,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 1689 0xd8b02000be72c8509860aa08e9acecd07c29bbe97c103b5afb3c4ef0286b685a9a90189bae4a7f73ebdd0c0d925bec9f3cf0cbfc3a6c509dfb7e2d709d0bab79d039fe7f69d039ae8e7df01f9beadab71b3cee55394e4b925e6c4f716d78fe10bf0d7bf05b39c91039eddd7018a9f9d0188cadf6ac2b523c0e7239cdb15a6f109d7bf078cfb039d9501f7f37fa33b8322db210be70195001901b5010d8a02000501b501fd02000bf32c9109860aaac483ced107c9edcfb9d503b8ec819a9b0288c0e78fdd018ac6c29ac33efd92bacd25e4d7effb0ccc9da5a909e9abeca309da9fa3e103a38ecee1039e8ab6cb01fbbbfc8772a6f2c953e9a9ad268cfbc316ee96f50bfce1ab05b8dae503a283a3018babe10189d5cb6baed923e4f3239cdb15bcc509e1ab07949703a0b901f9ef0180e93bbf22db210bf30195001a01b501fc0100050ab801f302000bfb2c9909860ab1bd9ef9a907cef9dafb8d03bb94b4fde30289f2d2fed5018ba3d691cb3fa7beb6c525fe8bedc30cd4d9a4c109eff99dab09e0e2c1b903a5a8b4b903a0a0eb9301fce585ef72f3dfe154a1d7a526a6cacb16fdc6ad0c84e7f305bcaf9d03a49cab018c89b9018ab2936bf6f123fcfb239cdb15cafd09e7f30798ff03a2d101fb970180e93be72391210bfb0195001a01e401f201020000020203150102130202011305541b04021b130515031a000504e001171504012c04100102010202181402020a0603061415000b04c801872ca5098607d6cbec9da103bed182d38f028bfdb4e589018cafb484973fe780b0b926a499e9ef0ce1b3a3a509f9eda6f709eac7adfd03a8cf8cfd03a3c2b9ff01fee2d4cb73e783c554f69c9926cd81971794cdc10c90f1df05c1edf103a7c1f7018d95fd018bbcff6ce39524a187239cdb15e0d109f1df07a09b03a5f501fd930180e93ca32391200c87018b001a01af01e501000504c801df02000c8d2cab098607dab4f4eeab03c0afa9bde5028d82e5d8a3018cf5a2fdbd4086e1adb326b7a0e8850ce7e0a2d709fee7abdd09efb9e49f03aaa2b99f03a593a1b501ffe1bbf974a0d5b755a0bed326e09cbd17a0918b0c96f6d505c4cd9b03a994dd018ddc9f018c82b56d99a724b38d239cdb15ebbb09f6d507a3e903a7c701fe910180e93cc12391200c8d018f001a01b301de01000904c201db02000c912caf098607dcfafacf8703c1c3c3afc9028ddbdbcfdf018da3ecf981409bf7abaf26c3fae6e90cebfea2a30a828e84a109f2dbb38b03abafac8b03a69ebbd90280b680ed74c78c8355bcd5cf26ed848117a7e8e70c9af9f905c6b7b703aaa1a1018e8b8b018cb0d96dbdb324bf91239cdb15f2d709f9f907a69d03a8d301fee50180e93cd52391200c91018f001a01e601da01020000100b02020101031503182d0317010b0803011403010216000000660a0303021b151810020102020117120402011701011636000a05ae010c972cb5098607e0e483a09103c3a1ea9a9f028ee18cc2f9018de9dbf2a740bbd8a8a926d781e4ff0cf2aba1d50a8788898709f7cde9ad03ad82d8ad03a7efa38f0281b4e89b7580ddf555e6f88927809fa717b3acb10ca0feef05c996e103abf487018ed1ad018cf68f6df3c524d197239cdb15fdc109feef07a9eb03aaa501ffe30180e93cf32391200c97018c001a01a901d3010100000ccb02000c9f2cbd098603c5ca9dfde7029092f8b1f1018ec6efe9af40e684a4a126f0b5e2c70cfae7a0ed0a8dd5ba8f09fe91878503af9cbe8503aa85d7d70282ddf28375cdcb8d569fa6812799eeaf17c2dbe90ca985b705cceb9903ae8d8f018faf85018dd2d76ebbdd24e99f239cdb168bf90a85b707aed303acbd02818b0180e93d9b23911f0c9f018f001a01ae01ca01020000010700810cc702000ca32cc1098603c6deb7efcb0290ebeea9ad018ef5b9e4f340fb9aa29d26fd8fe1ab0cff85a0b90a90fc92d30a81b2d5f103b0a9b0f103ab90f1fb0283b2b6f74d000601a401bbbcfd27a6d5f317cab3c50cad88db05ced5b503af99d3018fddf1018e80fb6edfe924f5a3239cdb1693950a88db07b18703adc90281df0180e93daf23911f0ca341001a01a401c6010200000cbf02000cab2cc9098602929dda98a5018fd2cddbfb41a5c69e952796c3def30d87c19fd10a97c9c3db0a87f5f3c903b2c396c903ada7a6c30284dbc0df01aed5af9f56f3eaf527c0a4fb17d9e2fd0cb58fa307b4bfa503b1b2db0190bbc9018eddc36fa881258dab239cdb16a1cd0a8fa307b5ef03afe10283870180e93dd723911e0cab0bdb0bc90983038101e701a5694d372321150f0b07050301130cbe010201a700290101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block6 (.nil))
      23 104 0xd8b0200050601fd0100050601f50100051e01e7021d041b151b090818180203010a080503101300052601df0100050601db0100052001d5021506021c142a06020219021106011003020412050200000ccd1b00050601c7020100000cbf020109002b0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightBandAt1481Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block7 (.nil))
      23 110 0xd8b0200050601fd0100050601f50100051e01e70201010201010217190b0d6d0702023319101300052c01df0100050601db0100052601d50213020405010c0a1b180d040501011502180111040101010118050200000ccd2100050601c7020100000cbf020109002b0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1493,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1888 0xd9302000be72bff09860a9aedfadf8307beaec0b4cf03b3cfa8f5810285afcbdfe70188f4ade2f93e9dcefeb725abafb2a10cb98fe68b09dab8d49909d0bab79d039e92f1b3039ae8e7df01f8bec48570f9c1eb52ea96d725d395f916cbc0af0beaccb105b0b9ff039d89990189d8b30188cadf6ac2b523c0e7238ad515a6f109d7bf078cfb039d9501f7f30180a73b8322db210be70196001a01de019201020000011b30360c03030d0b010a00000002030202011602170130170110030811010101021428000a04d2010bf32c8b09860aa59eb8afbf07c5fcdcc4fb03b78a92e5950287b9a4eff30189ffc489ed3edcf0b38325d1a9ebb50cc5e3a3e709e4a7d48d09da9fa3e103a1b7f1af039e8ab6cb01fabb90e971ecaac753beb0a325f9b8ed16e2bbdb0bf6d08505b5f5eb03a0ad8d018ae4af0189d5cb6baed923e4f3238ad515bcc509e1ab07949703a0b901f9ef0180a73bbf22ff210bf30192001901b5010d83010100000cfb02000bfb2c9309860aac948c8fe707cb8699fac303b9b1aedacd0288eab5cffb018adca8a3e53f8786d68b25ead0e6ed0cce9af7cf09eaf1d48509e0e2c1b903a3d0c6d703a0a0eb9301fbe3c48172b8f0af53f6c1ab2692fae516f1e3a30bfed2bd05b9c8b303a2c585018bc1d7018ab2936bf6f123fcfb238ad515cafd09e7f30798ff03a2d101fb970180a73be722ff210bfb019c001a01af01fa010200000ced02000c872c9f098607d2d4b68aef03bcec98cae1028af48ee087018be7becad93fc6a88ad72690cba0810cdaeeb5ab09f4e0d3f909eac7adfd03a6f5c6d303a3c2b9ff01fde090e573abd98b54cadaf726b99dd91788decf0c8ad69105bf849f03a5e8f9018ccdd3018bbcff6ce39524a187238ad515e0d109f1df07a09b03a5f501fd930180a73ca322ff200c870195001a01e801ec01020000090604030101170118180f04020201130401150311040301180000001301020102190118170109010402030301141d1304021638000b05e1018d2ca5098607d6bbc4938503bec9cdc2eb028bf8fba88d018cad89de933fe5f8e4fd26a3c8bccb0ce198949909f9d893f309efb9e49f03a8c886d103a593a1b501fedeb79773e58db954f4e7dd26ccaf9317949ca50c90d7fb05c1e29503a7baf3018d93d1018c82b56d99a724b38d238ad515ebbb09f6d507a3e903a7c701fe910180a73cc122ff200c8d018b001a01ac01e501000605dc01912ca9098607d980a2ede903bfdd9bbdc7028cd1c3d891018cdbbbeb8f3ffb83f6c126b09bfaa70ce5b3fe8d09fcfd93ef09f2dbb38b03a9d4b1a503a69ebbd901ffb2d0e3748bb0ad5590f0a126d9908f179bf0890c94d99705c3cbb903a8c6ef018dc2a5018cb0d96dbdb324bf91238ad515f2d709f9f907a69d03a8d301fee50180a73cd522ff200c91018b001a01b301e101010000010700810cdb02000c972caf098607dce7b0f5ff03c1bad0b5d1028dd6b0a097018da186fec9409ad4d0e726c39996f10cebdddcfb0a81f4d3e909f7cde9ad03aba6f1a303a7efa38f0280b0f79574c4e4db55bafd8726eca1c917a7addf0c9adb8105c6a9af03aa98e9018e88a3018cf68f6df3c524d197238ad515fdc109feef07a9eb03aaa501ffe30180a73cf322ff200c970199001a01a601da01020000000c9f2cb7098603c3e1ecab89028f87c1809f018dfdeb98c140c4eaf3ef26dcc092a90cf495b0e30a88bed3e109fe91878503adbfc6cb03aa85d7d70281d9aaad7591aac355f38e8f2785e3c117b6d5a70ca2ddb905c9fbf703acb0e1018ee5cb018dd2d76ebbdd24e99f238ad5168bf90a85b707aed303acbd02818b0180a73d9b22ff1f0c9f018c001a01d701d101000502f801012c0516021103012a060101040e030104120000000604060303052d140e0603290a0101191026000b02f801a32cbb098603c4f5baa5e5028fe089b0a3018eac9da5bd40d9f685b326e993d0850cf8b19ad70a8be3d3dd0a81b2d5f103aecbf19f03ab90f1fb0282adc3f93f000601a1018f96d32792c4bd17bea98b0ca6ded505cbe59b03adbcdd018f949f018e80fb6edfe924f5a3238ad51693950a88db07b18703adc90281df0180a73daf22ff1f0ca341001a01a101cd01000502ec010cab2cc309860291919a90ab018f8981bfb541848ca8bb2782bacbbd0d80e8eebf0a92add3d50a87f5f3c903b0e4c6c703ada7a6c30283d5f7913a000601cb01c7a7db27ac86b517cdd0d30caee18d0f000501cb01afd4d5018ff1c7018eddc36fa881258dab238ad516a1cd0a8fa307b5ef03afe10283870180a73dd722ff1e0cab2d001a01cb01c50101000004021b1417591e01010102192704040210000000060303021830181646020212040240081405122c000a01a2010caf2cc70986018fb7b3ccb1419997b9ff278f8e89990d8584d8b30a95d2d3d10a8b97c2b503b1f0f19b03aeb2c0e70284aa90dd01adfbf0d156e3b09f27b8e7b117d5a4b70cb2e2a907b0d9ab03b0e0d10190a09b018f8be76fcc8d2599af238ad516a8e90a92c707b8a303b0ed0283db0180a73deb22ff1d0caf0bd50bc90983038101e701a5694d372321150f0b07050301130cc101010198002d0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block9 (.nil))
      27 427 0xda3020e0102030201012a062b02010101171911051500070196010d93020100000d8502010701021b1601180171041b1104030c01040107141e00052201fb0100050601ed0100051c01e7021b18162e0201010f0a110a1302010e1100053001e30100050601db0100050601d30100052401cf02021904350305020101010119130201010c020601010416050200000cc7020100000cc302083711071503290202030b01053300050101010214050205002801010a3901270405150201181305050406040401140413051204010101180000001d0e0108010315100303021815031601010112000031000801bc010bdb2bf3098616a4a0ecece90a90bdbd8ec707b6e0a4a4a303b094bf84ed0283a5f2cfdb0187e997bc853ddeadc9eb2585b4f98d0cacbca8af09d0c9d4a509c6d5cad9039aedf1b70397c798f301f6c1f7a17086d98f5295fd8b25acf38516b4c5830bdec8dd05aafe930399e5a50188ccb70187bff369d691239cdb238ad515919d09cdd30785df0399f101f5f77fa33ac722db220bdb0bd50bc90983038101e701a5694d372321150f0b07050301130da1010101b400070101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,false⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block10 (.nil))
      27 180 0xda3020e0304030201010a0e15180317172403040812050200000d93020100000d850218220e17100202020201300906040204103400052c01fb0100050601ed0100052601e7022e011918270102010a0005330115031301010101060c0701180c00053001e30100050601db0100050601d30100052401cf02181810200b020301020101010101291006030102030116050200000cc7020100000cc30204061904131913021915021c0c05023500330101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1489,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2188 0xdaf02000bd52be9098616919da6c3fb0a87eab4b69507b0b4b7c1a903ada3bc92870281c8bdd7d10186f59a9bcf3da9d1de8124e5e49ee70ca1f6dfcd09c8ad94af09c1e394b703988f86e50395f6b1bd01f4efb7a36fa781ed51cfe7e1258d80cf16a1b3c90bd4c5d705a6b6f9039787af0187d7e50186fabd699fff238ad522fed11586b309c8dd07829103989f01f4f97fa33aa922db220bd5019b001a01ba01ae01000508dd01a702000bdb2bef0986169ccedbcad50a8d80efb99b07b49a9ec3c703af80a593890282ccfcd89f0187bacdc0c13dc997cbef24f8dafaa90ca89ea8e309cda2fbe109c6d5cad90399e0fecb0397c798f301f5edb2ad6fe0a2c351f9e68f25a08bc116aceda70bdac5b905a993f70398d8e101889dcb0187bff369d691239cdb22fed115919d09cdd30785df0399f101f5f77ffb3ac722db220bdb019a001a01b101a601020000000be72bfb09860a97ade5bfa707bbe5ecc88303b2b9f7958d0284d5fad9bb0188c5b48aa53e88a3a7cb259ec8b1ad0cb4edbb8f09d78ecac509d0bab79d039d84ee97039ae8e7df01f7e9a8c170d2e3ef52cde2eb25c6a1a516c3e0e30be6c4fd05aecdf3039bfbc50189a9970188cadf6ac2b523c0e722fed115a6f109d7bf078cfb039d9501f7f37ffb3b8322f3210be70197001a01b40197010100000d8902000bf32c8709860aa1dadbc5b307c3b1baccbf03b5f3c997910286def8dad70189d09ad4893ec7af83a725c4b5e8b10cc1bccdbb09e0fa99a909da9fa3e103a0a8dde3039e8ab6cb01f9e59ed571c5a59b53a1dfc725ecb78916dad49f0bf2c4c105b487ef039f9ea9018ab4e30189d5cb6baed923e4f322fed115bcc509e1ab07949703a0b901f9ef7ffb3bbf22f3210bf3019a001901e5010d880102000015051301043c060103010113051601060e03010214000000011f3a022200050a890119100302021301050109000b0aa3010bfb2c8f09860aa8cdffc9bb07c8b999a4e703b899ffede902888fccdbbf018aacdf85a13ef1b6eb8f25ddd48d890cc9f1af8309e7c1f8c109e0e2c1b903a2c0d2eb03a0a0eb9301fb8d988d7291d0e353d9ddaf2685f0a116e9f6c70bfac49905b7d99703a1b5c1018b91eb018ab2936bf6f123fcfb22fed115cafd09e7f30798ff03a2d101fb977ffb3be722f3210bfb0191001a01ab01ff01000604b401872c9b098607d084e7a9a303bbd3d1efed028a98cadcdb018bb7c5cf853fb0c2c6eb2683c1c48d0cd6c0c1af09f1adc7a509eac7adfd03a5e4c2b703a3c2b9ff01fd898ea17384928f54adda8b26ac86851780ea830c86c3dd05bd939303a4d8a5018c9db7018bbcff6ce39524a18722fed115e0d109f1df07a09b03a5f501fd937ffb3ca322f3200c87018a001a01ae01f101000504b401eb02000c8d2ca1098607d3eaceabc103bdb0baf0ef028b9d89dda9018bfcf8f3f73fd088b4d92696b89fcf0cdce88ac509f6a3aed709efb9e49f03a7b6ba9d03a593a1b501fe8789ab73bdb2e554d7d8b926bf90f7178ca3e10c8cc3bf05bff09103a6a9d7018ce39d018c82b56d99a724b38d22fed115ebbb09f6d507a3e903a7c701fe917ffb3cc122f3200c8d018e001a01db01ea010200000d060202022a07290202022c040e0514000505d701140000000318021007150162170119180d0c0e13000b05e901912ca5098607d6aebdd7d503bec3d69c9b028bf5b3dddd018cab9b8cc33fe58ca8cd26a387b1fb0ce182bba909f9c79ea309f2dbb38b03a8c2b4e103a69ebbd901fedb868773e3c8c954f3d7ad26cbedc31793f4f50c90c3ab05c1d8e503a7b5a3018d91e1018cb0d96dbdb324bf9122fed115f2d709f9f907a69d03a8d301fee57ffb3cd522f3200c91018a001a01ab01e501000605de01972cab098607da94a4d9f303c0a0bf9d9d028cf9f2deab018cf0ceb1b54084d296bb26b5fe8dbd0ce7aa84bf09febd85d509f7cde9ad03aa94acc703a7efa38f01ffd98191749ce99f559dd5db26def8b5179faed30c96c38d05c4b5e303a986d5018dd7c7018cf68f6df3c524d19722fed115fdc109feef07a9eb03aaa501ffe37ffb3cf322f3200c97018a001a01a801df010100000cd702000c9f2cb3098603c2c6f5f3f5028eaac6df93018dcd92e2cd40aed9fea326cf9cb2950cefdee6870a8584e4ed09fe91878503acaca1cf03aa85d7d7028180fac974e994e755d5d3c326f8b1cd17aed0fb0c9ec2e505c8878b03ab9ded018eb4cf018dd2d76ebbdd24e99f22fed1168bf90a85b707aed303acbd02818b7ffb3d9b22f31f0c9f018e001a01ad01d601020000010700810cd302000ca32cb7098603c3da919fa1028f82f0dfc7018dfbb4fb9940c3ddf29726dbebc4c10cf3f996eb0a88a8d4b90a81b2d5f103adb89c9303ab90f1fb0281d4f7a54d000501de0155f1d2b727858e9917b6a28f0ca2c2d110000501de01aca9b9018ee393018e80fb6edfe924f5a322fed11693950a88db07b18703adc90281df7ffb3daf22f31f0ca32c001a01de01d2010200001301010216031817010c0303110005010101181304010b020402010103011e000000031a43020218060f0101010c0204010202031224000a02c7010cab2cbf09860290b3c4e0af018ed7f9acb140ede5d9ff26f589e9990cfcadf8b30a8ef0b3d10a87f5f3c903afd0919b03ada7a6c30282fcf0dd3a000601a001a9d09f279ec7b117c5c4b70caac2a90f000501a001aec0d1018fc09b018eddc36fa881258dab22fed116a1cd0a8fa307b5ef03afe10283877ffb3dd722f31e0cab2c001a01a001c901000501a0010caf2cc3098602918beee0e3018f869bc4fd4182e9cdf32781d8fbc50d80c8a9970a9294a39d0a8b97c2b503b0dc8bdf03aeb2c0e70283d0edb901adc09c9d56c5cf9327aba3fd17cd95cb0caec29507ae95af03afcc9d018feedf018f8be76fcc8d2599af22fed116a8e90a92c707b8a303b0ed0283db7ffb3deb22f31e0caf0bd10bc90983038101e701a5694d372321150f0b07050301130cc50101019d00350101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block12 (.nil))
      29 156 0xdaf0200050601a7010005060199010005060189020100000d8102010106010102020115181404010260090804022a0601110403011a2300052a01f30100050601eb0100052401e70212020201010111011e21020402010102031811140b01161900052c01e10100050601d70100050601d3020100000ccb020908041206300e070101010101182609020112050200000cc702012300370101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,false⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block13 (.nil))
      29 152 0xdaf0200050601a7010005060199010005060189020100000d810204020407184712044506170159060101101900052a01f30100050601eb0100052401e702050101301c0702040501011615020201040508020204161900053201e10100050601d70100050601d3020100000ccb02020301030201191701601c0c010302010116170309020d0118050200000cc702012900370101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1487,2,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 90 0xdb70200050601b30100050601ab01000506019b01000506018d020100000d830700050601f50100050601ef0100050601e90100050601e30100050601db0100050601d50100050601cd020100000cc902010900370101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightBandAt1481Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block15 (.nil))
      30 2215 0xdb702000bd12be309861685ebf1bda10a82d3f9b38f07acced0bf8b03abc6d391850280c3fed7830186afe6f6dd3d8a8bf09324d2edc3a50c9bcf96b709c3b7acfd09bec1c5cb0396bd8eff0394eb979901f3f1bc996eede19751a5e9b324f9f5dd1695f9eb0bcec5f505a3d9fb0395b5fd018791ff0186cc9968fbf322fed122f8cf14ff9709c5b906ffdd03979301f4a57fa33a9522db220bd1019b001a01ba01b6010200000db102000bd52be70986168db698bbe50a868cffbe8b07af928893f703acd9d594d902819c99bfcf0186de8195913d9f8c959f24dfbabff90c9fe8ead309c6dad4b109c1e394b70397c8f1bb0395f6b1bd01f4c5aabd6f93f0b351c1e3bf2586d091169dc9d70bd2c58905a5c2a70396c1b10187c0bb0186fabd699fff238ad522f8cf1586b309c8dd07829103989f01f4f97fe53aa922db220bd501a0001a01b701b001000509d1010bdb2bed09861698e5d2f9cb0a8ba2c8cec507b2f79bd39903aeb6989a970282a0c1dcc10187a3a8c2df3dbeccccf124f2adfaf70ca68fa8fd09cbcfcfbf09c6d5cad903999ac5950397c798f301f5c38ff36fcd879d51ebdad12599d7df16a981b90bd8c3e705a89ee9039892bf018886950187bff369d691239cdb22f8cf15919d09cdd30785df0399f101f5f77fe53ac722db220bdb0197001a01b101a901000601b101e72bf909860a95cddaefb907bac1c2d1dd03b1ef9ea5930284a99296a50188adf79dfb3dfdcdbc95259894f0f30cb2dca5d109d5b9c5db09d0bab79d039cbdecc9039ae8e7df01f7bedadf70bfb4f152bfc8f525bfe6fb16bff0fd0be4c1a305add7ed039bb4db018991c90188cadf6ac2b523c0e722f8cf15a6f109d7bf078cfb039d9501f7f37fe53b8322ed210be70190001a01b1019901000601b101f32c8509860a9ff8ed90ad07c28be9d0a103b5a8a4b08f0286b1e2d0890189b8c5f9973ebcceabb925bdfbe6ef0cbfa9a2a509dfa3bbf709da9fa3e1039fe193fd039e8ab6cb01f9baa5cb71b1e2c55393b79925e5f69716d6e0c10bf0bedf05b390f1039ed6f7018a9cfd0189d5cb6baed923e4f322f8cf15bcc509e1ab07949703a0b901f9ef7fe53bbf22ed210bf30190001a01b1018b01000501b1010bfb2c8d09860aa6eaf9a6a507c792d8f9f903b7cea8b7b70287e298a1a1018a94fab5ff3ee6cef5d125d795e0970cc7dccadd09e5ea8adf09e0e2c1b903a1f8d8f503a0a0eb9301fae2829371fe80fd53cbabb125ffaaff16e680990bf8bd8705b6e1c903a0eddf018af9f5018ab2936bf6f123fcfb22f8cf15cafd09e7f30798ff03a2d101fb977fe53be722ed210bfb0191001901ab010d8102000605b201872c99098607cedcfff8bd03bb87aec2b30289eae8db85018b9fc9919b3fa5cfe4f525fcfcd6930cd4a9c7b109efd480fb09eac7adfd03a59c80a903a3c2b9ff01fcddccff72f0aed1549f99d526a5ba9b16fcefdd0c84bac305bc9acd03a48ffb018c85a9018bbcff6ce39524a18722f8cf15e0d109f1df07a09b03a5f501fd937fe53ca322ed200c87018a001a01ae01f3010100000ced02000c8d2c9f098607d2c293b7df03bce3f1c7f1028aef90f7f7018be4f0bee93fc5909cc7268ff091910cdad085db09f4c8fc8909efb9e49f03a6edd48303a593a1b501fddbb2b573a9c5bb54c990e726b8c1e91788a7bf0c8ab9a105bef78f03a5e189018ccb83018c82b56d99a724b38d22f8cf15ebbb09f6d507a3e903a7c701fe917fe53cc122ed200c8d0194001a01ae01ec010200000ce902000c912ca3098607d585cb8ccb03bdf6f3cbc5028bc7abe0c3018c938add9d3fda90c1d3269cbd8de50cdee9d9f709f7eca3bd09f2dbb38b03a7f9b6bf03a69ebbd901feafa0d973cfd4d754e58af326c59c9d178ff7ab0c8eb8b505c0dfbb03a6ecbd018cf9bf018cb0d96dbdb324bf9122f8cf15f2d709f9f907a69d03a8d301fee57fe53cd522ed200c910194001a01ab01e801000506d1010c972ca9098607d8eadecbed03bfd3b6d183028ccbd3fdb5018cd8b28aeb3ff9d0f9a526afb0c8e30ce59098a109fce19ecb09f7cde9ad03a9cb8a9903a7efa38f01ffad868f7488ebc1558f828526d8a3eb179baf8d0c94b79305c3bbfd03a8bdcb018dbf99018cf68f6df3c524d19722f8cf15fdc109feef07a9eb03aaa501ffe37fe53cf322ed200c97018b001a01a501e101010000000c9f2cb1098603c1f9bad8ab028dfc89cecd018db4e6c7d340a3d1c3bd26c8cac28b0cedc3c0d90a83a7edb309fe91878503abe2cf9103aa85d7d70280d4e2d774d589f955c6f69d26f1d8d317aacee50c9cb5bb05c78cd503aad4b3018e9c91018dd2d76ebbdd24e99f22f8cf168bf90a85b707aed303acbd02818b7fe53d9b22ed1f0c9f018b001a01ad01d9010103000701ad01d502000ca32cb5098603c38cbcdbff028ed4a4b799018de380e68740b8d1e8c926d597bedf0cf1dd94f50a86cb94e70a81b2d5f103aceeb1cd03ab90f1fb0281a8d0fb43000501ad0155e2f0a926feb38717b29ed10ca0b4cf10000501ad01abdfe7018ecacd018e80fb6edfe924f5a322f8cf1693950a88db07b18703adc90281df7fe53daf22ed1f0ca32c001a01ad01d401000901ad01cd02000cab2cbd098603c5b2c0e3a7029084da88b1018ebfb5a2ef40e2d2b2e126eeb1b8870cfa90bdad0a8d91e3cf0a87f5f3c903af85f6c503ada7a6c30282d0adc343000601a7019ae4c12797e7ef17c1bea90ca8b2f70f000501a701adf6cf018fa7c5018eddc36fa881258dab22f8cf16a1cd0a8fa307b5ef03afe10283877fe53dd722ed1f0cab2c001a01a701cc01020000010700810cc902000caf2cc109860290dcf4f0fd018eedcfc1a340f7d2d7ed26fafeb4db0cfeaa91c90a90b58b830a8b97c2b503b091d98103aeb2c0e70283a49be701ada2b28356b6decd27a4c2a317c98e950cacb28b07acf3b103af8283018fd681018f8be76fcc8d2599af22f8cf16a8e90a92c707b8a303b0ed0283db7fe53deb22ed1e0caf0bcf0bc90983038101e701a5694d372321150f0b07050301130cc8010201aa00390101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block16 (.nil))
      30 90 0xdb70200050601b30100050601ab01000506019b01000506018d020100000d830700050601f50100050601ef0100050601e90100050601e30100050601db0100050601d50100050601cd020100000cc902010900390101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1483,1,true⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 3725 0xdbf021b0202010d0102100e020b0203100a060504040414050dbb020f02021b080d010b02010101200d010310050db90231000507c201036d0c02020b0608190e050dad0212020c02100d0a0402130b02030a041d000507f4010da302020400080e013f01011d1504010108000602fc01212015040601011e050da10207040e000502ee01070d0201100e01010e02100502020202041812000606bf01010b060504070e51230b03010e050d8510000502d8011010120a0201010f0c0201010305040f000502a0010d83020211021009090504010c000504b7011d01010212050cff02110a15031502010102031f0b05020e050cf902101e0210090709040804040302060202022d0006029301e5020b020309071d0a0900050a80010a070b02020b050208000506c3011101011001021e090601100d0308030f000502eb010506c3010804d2010317014e1106010f10100a00054f01d3020f0101100907090709030c000507fb010201020504020407000506c5010b05011009071801030201100109040208030102020216050cc9020f040211020920020201011109020208040601012f000506c3010a15010e020304070005028601210b020410050cc102152201090c0404110f0d010203010e050cbd02020109070b02030904420627000508830101080302030116050caf0a000601b4010501c80135010a2f040005039b01111812041318050cab020c0201010a0413090c13000606a8011c140200062e01a3020202023c041c1c0404170c200811070110050c9f0203021a061105031e0005028d01101502000b06cf0117010d0c06010f06040611031d010e050c91020b021c0403090c040202020e010209070d0412050c8d021410020a0103024c02131e030c050c87023b00050695010d160204020201010a060a040206020210000702fa011c050bfb04000670011f0e03030202020700060599010c040505020407011a050bf30205010110090413000505c001034d02010f0a06090914050be70202100c06100103020317000501a7011109040206040202030118050bdb020d10030f01100201020402011b00056c01010906010116050bd50201010c000605e701030d020604040349070d0201180916054200000c1818270405290410010104052000051201030c010302010128061a2c3203010e0f0009188d010dbb0201013e020f0e0302070c000502dc010e050db90212030101011010020e08040201110905010c170006018f0118050dad020103070007049501010d030f0148040201030b1308070218050da302341b0217000504c1010102050406010208060112050da102030102030f0a01060a063c0f02022a0810050d9d020402030e040205074818101906020e050d85023700050195011e0302000564011905010e0400060396010d8302130202201306040101011c020305020113000703cd010218050cff0213020101110a1f040201100e0b04010310050cf90202011d0302170501100604040e28000502890112050ce504000503c8010710020d0a05000503970111100d0300066801db020f03091601170202020b000566010c0104030006029b01d5020e01010d03090403050404034906010e0209060c020416050cd302010301020c010f0403094709020202110f09050231000502b801cd02110f01091e020202030904030f010902020214000501b301c9020202010f0109040310090202150b02010704020414050cc7020d020310040b11020703020120010504070112050cc102180d012236000632011d0b0406010110050cbd020c0201110f0e01071300056a010a100202030302040816050caf020c0202011f110515000501fe010101100105040901020405010c00056c01ab0100050c010a1402010e070600074d011d0804070116050ca3020d060906010907380d13000501e001070f010f04000519019f020f10032302020202021c0202010504040101010114050c9702071c000701c5010d080402010500054801060e0101010f01011a050c910213020201190715040402100a040201050405010214050c8d021301010101310302040403100f080301013700051d0116050c870201020101010a00050401090402010105044f0301010101010d0c04030805030120050bfb1a0005230101010916010d0350090610010801040414050bf30215030904020123020202010102020b0f040308010302010218050be7020401010a3402010d28040401010a0532090812050bdb024704020201100907100302040302010109040c060109020203011a050bd5023f00000db702000bd52be309861685e7fcabb90a82d295cdf707accda9b99303abc68799fd0280c3d18fcb0186afcf88953d8a8183db24d2e7829d0c9bcd80df09c3b5d4b509c1e394b70396bcc6e70395f6b1bd01f3f190f16eedcdbf51a5dafb24f9ef951695f5f30bcec3ed05a3d9830395b5b5018791e70186fabd699fff238ad522eccb1586b309c8dd07829103989f01f4f97fb93aa922db220bd50286001a01ba01b6010005049f01af02000bdb2be90986169193c1d7b70a87e5faf99907b0b195f2bd03ada1fea8b30281c7cbe5850186f4dec79b3da9b6cef524e5d3fc930ca1f1a9b109c8a8f6fb09c6d5cad903988dd2a90397c798f301f4eecaff6fa6d0d151cfc3d5258cf09b16a1a9dd0bd4c0c305a6b4cd039785fb0187d7a90187bff369d691239cdb22eccb15919d09cdd30785df0399f101f5f77fb93ac722e1220bdb019a001a01b101ae01000505cb010be72bf509860a928dc5cfdd07b7f8eee59103b0d9ecc59f0283cfc18ff90187fefdc5a73de8a1e5a9258badefff0caeb9fad509d28fbc8709d0bab79d039bafe9ad039ae8e7df01f6e9bf9b7098d6f552a3958925b2f2a716b891b10be0b9ef05abebe1039aa7870188e2ad0188cadf6ac2b523c0e722eccb15a6f109d7bf078cfb039d9501f7f37fb93b8322e1210be70191001a01b4019f010100000d9102000bf32c8109860a9cb590a6a107bfc0c7d7e503b491dae28b0285d7b6baed0189899cc3b33ea78cfbdd25b187e3eb0cbb82cbf909dbf6819309da9fa3e1039ed280b1039e8ab6cb01f8e4b3b7718add9952f6e6bd25d8f4b316cef9850becb39b05b1a2f5039dc8930189edb10189d5cb6baed923e4f322eccb15bcc509e1ab07949703a0b901f9ef7fb93bbf22e1210bf3019a001a01b40190010200000d8702000bfb2c8909860aa3a4ecdff907c4c5d8a49d03b6b6f9cad3028787aface50189e5b197bb3ed0ff8ad525ca9986b30cc3b3829109e2baaf9b09e0e2c1b903a0e8e58903a0a0eb9301fa8bd69f71d6e1b153aec7b525f2a0bb16de93bd0bf4aee305b4f2ad039fde9b018aca89018ab2936bf6f123fcfb22eccb15cafd09e7f30798ff03a2d101fb977fb93be722e1210bfb019a001901b2010d86010204000709ad01f902000c872c95098607cc8db196f103b9eee7e7bf02898fa4d7d9018aefd095c73f8feaa18925eff2fa9f0ccffbd3b509eca0f4a709eac7adfd03a48afc8d03a3c2b9ff01fc86cabb72c8e7d5548298e92698a2c716f4fb910c80a88f05baa9c103a2ffa7018bd58d018bbcff6ce39524a18722eccb15e0d109f1df07a09b03a5f501fd937fb93ca322e1200c87018e001a01ab01f80100060484018d2c9b098607cff19dd09b03bbcadef5f5028a939fad93018bb4dfd4cd3faf9feca32682dff4950cd69ffc8709f19496ed09efb9e49f03a5dc87cf03a593a1b501fd8484c97381eae754ac81c326aba3cd1780aefb0c86a4e505bd858b03a4cfed018c9acf018c82b56d99a724b38d22eccb15ebbb09f6d507a3e903a7c701fe917fb93cc122e1200c8d018a001a01ab01f1010006048401912c9f098607d2b3e5f6b703bcddaeaa99028aeb9be68f018be2e9fed13fc498f3df268fa8c5b90cdab8979309f4b6adf109f2dbb38b03a6e7b9fb03a69ebbd901fdd7d5fd73a7ecf354c7f1ff26b7f9d11787fc970c8aa2c905beece703a5daf1018cc8fb018cb0d96dbdb324bf9122eccb15f2d709f9f907a69d03a8d301fee57fb93cd522e1200c91018a001a01ae01ed010100000ce702000c972ca5098607d697d2afe103beb9a5b8cf028bef96bbc9018ca7f9bdd73fe3cebef926a295bfaf0ce0dcbfe509f9a9d0b709f7cde9ad03a8b8c5bd03a7efa38f01fed5908b73e0f08554f1dad926cafad71793b0810c909f9f05c1c8b103a7abb7018d8ebd018cf68f6df3c524d19722eccb15fdc109feef07a9eb03aaa501ffe37fb93cf322e1200c970194001a01ab01e6010005059e010c9f2cad098607db9ce2fc9903c0dec4a197028d9f8fadc1018d848e91df408dc0cdf126bba6e1f70ce98cf5fd09ffedfebf09fe91878503aacfaa9503aa85d7d701fffcb2f374acf49d55a9bbd126e4a6df17a2cab90c989ae705c597e903a9c1bf018deb95018dd2d76ebbdd24e99f22eccb168bf90a85b707aed303acbd02818b7fb93d9b22e1200c9f018b001a01a601dd01000601a601a32cb1098603c1f193d5bb028df78be6bd018db298bbe340a2b9d5ad26c7efb39b0ceda591890a839095c30a81b2d5f103abdadcc103ab90f1fb0280d084a73f000601a601c5ac8d26f0fce317aa97d50c9c98cb0f000501a601aaccc3018e99c1018e80fb6edfe924f5a322eccb1693950a88db07b18703adc90281df7fb93daf22e11f0ca32c001a01a601d901010000000cab2cb9098603c496b2be83028fa784d8b5018e8ead8feb40ccabe4a526e180d5e30cf5d5c7a10a89d4c3cb0a87f5f3c903adf1c19903ada7a6c30281f7a78f46000501a70155fd8d85278aa8eb17b9b28d0ca4949310000501a701ace2cb018ef699018eddc36fa881258dab22eccb16a1cd0a8fa307b5ef03afe10283877fb93dd722e11f0cab2c001a01a701d101010000010700810ccd02000caf2cbd0986028fff8191b1018ebcb7b9ef40e1a4ebe126edc9a7870cf9ede2ad0a8cf6dacf0a8b97c2b503aefcf3c503aeb2c0e70282caf8c301ace6ddcf5698fdc12796feef17c0ffa90ca891f707aaafb503adedcf018fa4c5018f8be76fcc8d2599af22eccb16a8e90a92c706fc8f03b0ed01f3a77fb93deb22e11e0caf0bcb0bc90983038101e701a5694d372321150f0b07050301130ccc010201aa003b0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,true⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block18 (.nil))
      32 147 0xdbf0200052a01bd0217020318181809020601010201010117010e03010302010d050501011c050200000db72500050601af0100050601a1010005060191020100000d870700050601f90100050601f30100050601ef0100050601e70100050601df0100050601db0100050601d3020100000ccf02010231110461060d041a25050202030110050ccd02031e003d0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,false⟩,⟨1483,1,false⟩],1485,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block19 (.nil))
      32 145 0xdbf0200052601bd0276012e02011106010d0202020101010101180d04010f0f0118050200000db72100050601af0100050601a1010005060191020100000d870700050601f90100050601f30100050601ef0100050601e70100050601df0100050601db0100050601d3020100000ccf021a0116031c10040b0602010102011813051912050ccd020320003d0101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1481Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,false⟩],1483,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1481Block20 (.cons fangEightBandAt1481Block17 (.cons fangEightBandAt1481Block14 (.cons fangEightBandAt1481Block11 (.cons fangEightBandAt1481Block8 (.cons fangEightBandAt1481Block5 (.cons fangEightBandAt1481Block4 (.nil))))))))
      31 79 0xcef0200050601e50100050601d90100050601d10100050601cd0100050601c70100051f01bf020102040202031c0198040104331302020210050200000cbb020100000cb3020122003b0101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)
end

theorem fangEightBandAt1481_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1481,1,false⟩],1483,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightBandAt1481Block21

end OddWeirdSubproblems
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightBandAt1483Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,false⟩],1533,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 616 0xcad021318440202010102020e08031601150201021216000b4601a3020103000f03ef01ad02020101030101010900061301140201013c05060005410154050200050101010d0c2c31030126050200000ca9020110000603bb010e03a501131c191305120301010118110202030c0603010101011600000015020101181601190a04020301020101160213050a040203030101011c37000b02e8018d2cd909860295a5b68cdd01919fe5bdc34282e8a7cd27cebecafb0d9a94eea90aa4ac859109f19496ed03b6e481db03a5dc87cf0287a2b49d77d5bad357e0e6df27f1e8f117f7bef70cc4d7e905d9b3c703b5d2910191f0db018c9acf6d99a724b38d24a18715ebbb09f6d507a3e903a7c701fe917fb93cc122e11e0c8d7e001a019f01ab01010000000c912cdd098602968189f9a10191cfe6ddff4298d1cdd127dbcac8970d9ec3c2dd0aa7df91e52c000601db01b7f585f704000601db0187f9b6e177fd81cf57fde7cb27ff80c517ffb3c30cc8ea9d05dba4d303b6e2e50192a0f724000b01db01a18702001501db011e0c910c8705001801db01a701010300052b010201200b024b03020201100d0b01060210050c9f020316000c0101130a010101000601a0010ca102000c912ce30986019298a4adb542b9cadabb27eface9bd0da58ef8bf0aacf0829709f4b6adf103b9d080dd03a6e7b9fb0288fce6eb78b8dda558a9ccf92892f4b7188baca10ccf8aff05de90d103b8bd970192e9dd018cc8fb6dbdb324bf9124b38d15f2d709f9f907a69d03a8d301fee57fb93cd522e11d0c910c8d0bcb0983038101e701a5694d372321150f0b07050301130ca00102019a00110101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,true⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 1038 0xcd50200052801c9020503020118010c080201127303020102010101012906011601021a050200000cc12300050601bd0201030005068e010100000caf0206001908bf0107039101d502000bfb2cb3098607dff2fbdbcf03c2eeb89e81028ec2a1dee7018dd9c8c3f940b4accdb726d2cdfba10cf0efa98b0a8497c2c309e2baaf9b03ac87ebc103a0e8e5890280eb8da774df9da955ceaf8d26f589e317acd2d50c9dbdcb05c7cac503aaf9c3018ea8c1018aca896bf6f123fcfb23e4f315cafd09e7f30798ff03a2d101fb977fb93be722e1200bfb018e001a01df01d4010005038b011302032b0a0402040202020317012d0202120000000202181501011405700305161503020c04030402142a000a06c8010c872cbf098607e7d68da9ab03c6b2e392e50290d1d58ba3018ee7ddaabd40f4fbf0b326f9b0dd850cfde5c9d70a8e9ff2ef09eca0f4a703afb5a6a503a48afc8d0282ece3e375d4adad56a4a1a1279c8f8f17c489890ca9e09705cd94b903aea5ef018fb7a5018bd58d6ce39524a18723e4f315e0d109f1df07a09b03a5f501fd937fb93ca322e1200c87018b001a01ac01c7010103000701ac01c102000c8d2cc5098603c894f8cd970291d9aee1c1018faee7dddf4195a3c1f1278ce28df70d84a0d9fd0a93a48b8509f19496ed03b18c83d703a5dc87cf0283edcf81768ef5af56cf9aab27afd1e517cfe4a30caff1bd05cff9b303affc85018ffed7018c9acf6d99a724b38d23e4f315ebbb09f6d507a3e903a7c701fe917fb93cc122e11f0c8d0188001a01ad01c001020000010700810cbd02000c912cc9098603c9abdc9ee30292b3eac5d5018fde99aacb41aae8cdc52799d8aec30d88c88fc10a96d1c5e909f4b6adf103b29b97a303a6e7b9fb0284c3c19576b5fadb56ebeb8727bcd3c917d7cbdf0cb3fd8105d1e7af03b18ae90190aea3018cc8fb6dbdb324bf9123e4f315f2d709f9f907a69d03a8d301fee50182f13cd522e11f0c910193001a01a301bc010200000cb702000c972ccf09860293bbc49bf30190a5a3dded41cb909f8327ad89dfb50d8f839fe70a9bd5ddff09f9a9d0b703b3f1f4d503a8b8c5bd0285c4acb376f0c2dd5796e49127d0969f17e3a6f90cba8ea705d4cca903b2e0ff0190f5d5018d8ebd6df3c524d19723e4f315fdc109feef07a9eb03aaa501ffe30182f13cf322e11e0c970189001a019a01b601020000000c9f2cd7098601918486f7c541f69ab6ab27c6f6a0cd0d97d28aef0aa2b0d3c709ffedfebf03b6909bed03aacfaa950286f090db77becdb557d085c927ea99e717f2f5f10cc2a5af05d8a8a103b4fec70191d4ed018deb956ebbdd24e99f23e4f3168bf90a85b707aed303acbd02818b0182f13d9b22e11d0c9f0bf30bcb0983038101e701a5694d372321150f0b07050301130cad0101019d001b0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,false⟩],1525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1483Block0 (.nil))
      16 667 0x343201050601b90100050601b50100050601af020100000ca7020109001605c0010cbf02000c872cc7098603c8e4a5a79d029288fce4ab018fc7dfebb541a0cebcbb2793c8d7bd0d86c2f2bf0a95868c9709eca0f4a703b1d7aedd03a48afc8d02849ae8eb76a3bba556dea2f927b6beb717d3f2a10cb284ff05d0f6d103b0c797019097dd018bd58d6ce39524a18723fcfb15e0d109f1df07a09b03a5f501fd937fb93ca322e11f0c870189001a01a501be01020000000c8d2ccd098603cac7d2e9ff029391b1d99901908f9a848741c18beac927a7878cdf0d8d82aef50a9a8dd5bd09f19496ed03b3af9cbf03a5dc87cf02859caad976deaad75789b8f327ca8e9d17dfd5ab0cb89ab505d3ddbb03b29ebd0190dfbf018c9acf6d99a724b38d23fcfb15ebbb09f6d507a3e903a7c701fe917fb93cc122e11f0c8d018b001a01a501b701000601a501912cd1098603cbdf9bebeb0293ecaaa78d0190beebbf9341d6dfb3fd27b48685cb0d91acd7990a9dbdb18109f4b6adf103b4bf90ab03a6e7b9fb0285f2d6cd7785caa357a69cef27d798e117e7c2870cbca8d905d5ccd703b3ae8101918fab018cc8fb6dbdb324bf9123fcfb15f2d709f9f907a69d03a8d301fee57fb93cd522e11f0c910184001a019f01b301010000000c972cd709860294f4df9bfb019186a5d7e541f79ce28b27c7c4baed0d97ec93cf0aa2c4faa709f9a9d0b703b696fe8d03a8b8c5bd0286f498bb77c0b9d557d1b2e927eae8c717f3a5910cc2be8f05d8b3c103b585a70191d78d018d8ebd6df3c524d19723fcfb15fdc109feef07a9eb03aaa501ffe37fb93cf322e11e0c970bfb0bcb0983038101e701a5694d372321150f0b07050301130cad010100000ca5020c0102130a06100b020f040e010a070110050ca3020301bd001d0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 1291 0xbf32c9f09860ab6f5d2928f07d2f8b3da8b03bcfcc68685028afdf6ea83018becd0c3dd3fc8d393932691fed8a50cdbaa9db709f3b49ccf09dbf6819303a6bc89c5039ed280b101fdbdd2c3739c82cd54bf9bc126b480ef1785cda90c8983f705bea4d903a5afcf018cbac50189edb16baed923e4f323c0e715bcc509e1ab07949703a0b901f9ef7fb93bbf22e1210bf30192001a01ae01eb01000508b401e302000bfb2ca7098607d88acd82d303bfa7dd98bd028cb1b7f58b018ccad492d53ff3b1f19b26abd190dd0ce3f0b09f09fa88aff709e2baaf9b03a8d88ffd03a0e8e58901fee889cb73e9bec554f8839926cdea9717958cc10c9192df05c1fcf103a7caf7018d98fd018aca896bf6f123fcfb23c0e715cafd09e7f30798ff03a2d101fb977fb93be722e1200bfb018e001a01b301e201000808a9010cd502000c872cb3098607dfe5f2ffbf03c2e8bff491028ebed9c5d7018dd7d9c98940b3bffea726d28ce5b10cf0d9ccbb0a8486ccf309eca0f4a703ac8299d103a48afc8d0280e7dc9774ddd8b955cd9edd26f4c89317acaba50c9da8fb05c7c19503aaf3f3018ea6d1018bd58d6ce39524a18723c0e715e0d109f1df07a09b03a5f501fd930181ed3ca322e1200c870190001a01af01d4010200000ccf02000c8d2cb9098607e3d3c5fdf503c4c8f1a1fb028fc5aaadfd018e9e9ca4a340d3c784ed26e5aacfdb0cf78e9ac90a8985dbb109f19496ed03add79ebb03a5dc87cf0281e7c5bd7597e5b355f7ecbf2787f79117b7fad70ca3b48905caa3a703acc8b1018eedbb018c9acf6d99a724b38d23c0e715ebbb09f6d507a3e903a7c701fe910181ed3cc122e1200c8d0195001a01de01ce01020000180600050d01052c27020202330d050301010101140000001402150518180c06030201151702020d0303010202011629000a059c010c912cbd098603c5debceb9702909f8af3c1018ecd9e8bdf40e8f6b3f126f293ebf70cfbb1a3fd0a8cafe58509f4b6adf103aee5a1d703a6e7b9fb0282bce18175bec3af5694a0ab2794ebe517bfdaa30ca7bbbd05cc8fb303add685018f9cd7018cc8fb6dbdb324bf9123c0e715f2d709f9f907a69d03a8d301fee50181ed3cd523b51f0c910186001a01a601c901000601a601972cc3098603c7beee99810291a5dbdbe7018f93e0e6f94188fdbab72785b1d6a10d81e5f28b0a91aef3c309f9a9d0b703b0baa6c103a8b8c5bd0283bccaa775f8d0a956beee8d27a89ae317cba9d50cadc6cb05cef1c503afaac3018fe3c1018d8ebd6df3c524d19723c0e715fdc109feef07a9eb03aaa501ffe30181ed3cf323b51f0c970185001a01a001c301010000000c9f2ccb09860292d99ce6ef018ff1e4b5f141b3dc98bf279f848ed90d8aac84f30a988386eb09ffedfebf03b2d6acf903aacfaa950284e781af76c68ca156f7d5e527c2848b17dae8ed0cb5d5b305d2c9dd03b1c5eb0190c1f9018deb956ebbdd24e99f23c0e7168bf90a85b707aed303acbd02818b0181ed3d9b23b51e0c9f0186001a01a301bb010100000cb702000ca32ccf09860293b2fdacb30190a0e69dad41c98bc7c327abedaaf50d8ecf8ea70a9bad90bf0a839095c303b3e4b09503abdadcc10285bc9cf376ecea9d579489d127cef8df17e2c8b90cb9dce705d4b5e903b2d3bf0190f195018e99c16edfe924f5a323c0e71693950a88db07b18703adc90281df0181ed3daf23b51e0ca30be70bcb0983038101e701a5694d372321150f0b07050301130cb6010200000107008101ac001f0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1483Block3 (.nil))
      20 91 0x1b5c010d0b2c01370a22090e020a0b003662010ced0200050601e30100050601d50100050601cf0100051e01cb0230170802060204181a0802040202060210050200000cc51900050601bd020100000cb902010900250101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,true⟩,⟨1499,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 1671 0xd8902000be72c8709860aa1f181ec9707c3c1e7e0b303b5fb80cedd0286e3b3c8eb0189d2c5d6f53ec8b6f8fb25c587aefd0cc1d7e4ff09dfb7e2d709d28fbc87039fe7f69d039bafe9ad01f9beadab71b3cee55394e4b925e6c4f716d78fe10bf0d7bf05b39c91039eddd7018a9f9d0188e2ad6ac2b523c0e7239cdb15a6f109d7bf078cfb039d9501f7f37fb93b8322e1210be70195001901ee010d88010200000501030101011502191854110e04011502260b011400000003020202020224000501010114041813641701011817140302011a10000a04c6010bf32c9309860aaca8d1b3e307cb95a28caf03b9b89b91a10288eec3bdc7018adebbdd993f8883f09725eb9bf6c10cceb3fceb09e9abeca309dbf6819303a38ecee1039ed280b101fbbbfc8772a6f2c953e9a9ad268cfbc316ee96f50bfce1ab05b8dae503a283a3018babe10189edb16baed923e4f3239cdb15bcc509e1ab07949703a0b901f9ef0180e93bbf22e1210bf30192001a01b501f9010100000cf102000bfb2c9b09860ab3a386b8eb07d0a29ea9d703bbe18292f9028aa0ce8baf018bbbdfe1b13fb2b794ff2684d4a6990cd6f1b7b309eff99dab09e2baaf9b03a5a8b4b903a0e8e58901fce585ef72f3dfe154a1d7a526a6cacb16fdc6ad0c84e7f305bcaf9d03a49cab018c89b9018aca896bf6f123fcfb239cdb15cafd09e7f30798ff03a2d101fb970180e93be72391210bfb019b001a01af01f0010005079001e302000c872ca7098607d7f5d8d5d303bf9e9cd5bd028cabde808b018cc7d5e7d53ff2848c9b26aae8eddd0ce3cdcf9f09f9eda6f709eca0f4a703a8cf8cfd03a48afc8d01fee2d4cb73e783c554f69c9926cd81971794cdc10c90f1df05c1edf103a7c1f7018d95fd018bd58d6ce39524a187239cdb15e0d109f1df07a09b03a5f501fd930180e93ca32391200c87018f001a01dc01e20102000004181a0e0a0201541b04053c01060501100000000906010202301108541210022f010d090201122c000a0883010c8d2cad098607dbdfb5ebd103c0fce9f6df028db1a5fab9018d8dd0eae74091eac7e926bdf391bf0ce9fbdb9509fee7abdd09f19496ed03aaa2b99f03a5dc87cf01ffe1bbf974a0d5b755a0bed326e09cbd17a0918b0c96f6d505c4cd9b03a994dd018ddc9f018c9acf6d99a724b38d239cdb15ebbb09f6d507a3e903a7c701fe910180e93cc12391200c8d018c001a01ac01db01000601ac01912cb1098607dea5f3faa503c2919db7cb028e8aaba1ad018dbca2ecf340a7849a9d26cacfa9ab0cee9ab8b90a828e84a109f4b6adf103abafac8b03a6e7b9fb0280b680ed74c78c8355bcd5cf26ed848117a7e8e70c9af9f905c6b7b703aaa1a1018e8b8b018cc8fb6dbdb324bf91239cdb15f2d709f9f907a69d03a8d301fee50180e93cd52391200c91018b001a01ac01d701010000000c972cb7098607e28fd190a303c3efead8ed028f8ff39bdb018e829df08540c6ead5eb26ddd9cd8d0cf4c8c4af0a8788898709f9a9d0b703ad82d8ad03a8b8c5bd0281b4e89b7580ddf555e6f88927809fa717b3acb10ca0feef05c996e103abf487018ed1ad018d8ebd6df3c524d197239cdb15fdc109feef07a9eb03aaa501ffe30180e93cf32391200c970192001a01ad01d1010103000702d601c902000c9f2cbf098603c698d1dac50290c1fde9c3018edfc1f49d40f19dfad326f791fce50cfd85fef70a8dd5ba8f09ffedfebf03af9cbe8503aacfaa950282ddf28375cdcb8d569fa6812799eeaf17c2dbe90ca985b705cceb9903ae8d8f018faf85018deb956ebbdd24e99f239cdb168bf90a85b707aed303acbd02818b0180e93d9b23911f0c9f0189001a01a901c8010200000cc502000ca32cc3098603c7ad859bb102919b8390b7018f8e93f6a94186b7cd872783ee94d10d81a4dc9b0a90fc92d30a839095c303b0a9b0f103abdadcc10283b2b6f775f481d956bbbcfd27a6d5f317cab3c50cad88db05ced5b503af99d3018fddf1018e99c16edfe924f5a3239cdb1693950a88db07b18703adc90281df0180e93daf23911f0ca3018f001a01a201c401020000010700810cbd02000cab2ccb0986018febb7fac141b0eaf1ef279da6c4a90d89e296e30a97c9c3db0a89d4c3cb03b2c396c903adf1c1990284dbc0df01aef3c7ed56f3eaf527c0a4fb17d9e2fd0cb58fa307b5e39f03b1b2db0190bbc9018ef6996fa881258dab239cdb16a1cd0a8fa307b5ef03afe10283870180e93dd723911d0cab0bdb0bcb0983038101e701a5694d372321150f0b07050301130cbc010201a500290101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,true⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1483Block5 (.nil))
      23 109 0xd890200052201fb02030502010218150318751802011104020a0404081600062801f10100050601e30100052201dd020a08050117021823070b0005010101111c030d0c14050200000cd90d00050601d30100050601c90100050601c5020100000cbd020109002b0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1483Block6 (.nil))
      23 104 0xd890200052001fb02010501181106120758201817010904040404121500052401f10100050601e30100051e01dd0204180717490e0306010702080302010210050200000cd91900050601d30100050601c90100050601c5020100000cbd020109002b0101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightBandAt1483Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,true⟩,⟨1493,2,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 78 0xda1020005060191020100000d830700050601f90100050601eb0100050601e50100050601df0100050601d90100050601d10100050601cd0100050601c5020100000cc102010900310101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,true⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1483Block8 (.nil))
      27 1868 0xd9f02000bdb2bf5098616a88df0dbab0a929dcac0e507b884d09eb903b0df98eaf70283d2dbd9e1018880d4cdbf3de983c691258be8c3d70caecdc19d09d0c9d4a509c8a8f6fb039aedf1b703988dd2a901f6c1f7a17086d98f5295fd8b25acf38516b4c5830bdec8dd05aafe930399e5a50188ccb70187d7a969d691239cdb238ad515919d09cdd30785df0399f101f5f77fb93ac722e1220bdb019b001a01b2019e01000509cc010be72c8109860a9ccfede2d907bfd494e1fd03b49acfa0f30285dce2e0c501898c82fbdb3ea8aff2b525b1e9c4d30cbba396f109dab8d49909d28fbc87039e92f1b3039bafe9ad01f8bec48570f9c1eb52ea96d725d395f916cbc0af0beaccb105b0b9ff039d89990189d8b30188e2ad6ac2b523c0e7238ad515a6f109d7bf078cfb039d9501f7f30180a73b8322e1210be70192001a01b2018f01000601b201f32c8d09860aa7829184cd07c7a3d9a5c103b7d685d6ef0287e6e9e7a9018a97b1a9f73ee7dc9ed925d7eac5cf0cc7f8ecc509e4a7d48d09dbf6819303a1b7f1af039ed280b101fabb90e971ecaac753beb0a325f9b8ed16e2bbdb0bf6d08505b5f5eb03a0ad8d018ae4af0189edb16baed923e4f3238ad515bcc509e1ab07949703a0b901f9ef0180a73bbf22ff210bf30191001901b2010d8102000501b2010bfb2c9509860aadf8fdf0c507ccae86fd9903b9fdd4d0970289989996c1018af4a5c8df3f91f9e6f125f195f0f70cd0b1fafd09eaf1d48509e2baaf9b03a3d0c6d703a0e8e58901fbe3c48172b8f0af53f6c1ab2692fae516f1e3a30bfed2bd05b9c8b303a2c585018bc1d7018aca896bf6f123fcfb238ad515cafd09e7f30798ff03a2d101fb970180a73be722ff210bfb0192001a01ac01f701000601ac01872ca1098607d3fdcbc0dd03bdb98b8693028ba2a09da5018bffd3f6fb3fd1a69395269796f1f30cdd87d0d109f4e0d3f909eca0f4a703a6f5c6d303a48afc8d01fde090e573abd98b54cadaf726b99dd91788decf0c8ad69105bf849f03a5e8f9018ccdd3018bd58d6ce39524a187238ad515e0d109f1df07a09b03a5f501fd930180a73ca322ff200c87018b001a01ac01e901000605b0018d2ca7098607d7e5ade2bf03bf96e6a191028ca7a3e0d7018cc5ab8e893ff0fca9a726aa97b2b10ce3b2bbbb09f9d893f309f19496ed03a8c886d103a5dc87cf01fedeb79773e58db954f4e7dd26ccaf9317949ca50c90d7fb05c1e29503a7baf3018d93d1018c9acf6d99a724b38d238ad515ebbb09f6d507a3e903a7c701fe910180a73cc122ff200c8d018b001a01af01e301000506cb01df02000c912cab098607daaac4ceab03c0aacddde5028cfffbb8a3018cf3e59dbd40868b8db326b6ed88850ce7cf82d709fcfd93ef09f4b6adf103a9d4b1a503a6e7b9fb01ffb2d0e3748bb0ad5590f0a126d9908f179bf0890c94d99705c3cbb903a8c6ef018dc2a5018cc8fb6dbdb324bf91238ad515f2d709f9f907a69d03a8d301fee50180a73cd522ff200c91018f001a01af01de010200000cd902000c972cb1098607de92a6f08d03c288a8f8e3028e84fefbd5018db9bcb4cb40a5e1a3c526c9edc8c30cedf9edc10a81f4d3e909f9a9d0b703aba6f1a303a8b8c5bd0280b0f79574c4e4db55bafd8726eca1c917a7addf0c9adb8105c6a9af03aa98e9018e88a3018d8ebd6df3c524d197238ad515fdc109feef07a9eb03aaa501ffe30180a73cf322ff200c970195001a01a601d8010005058b010c9f2cb9098603c4aff7f28b028fb6aeaaed018e96b0d3b340cffeebdd26e398f3eb0cf6b2fbf90a88bed3e109ffedfebf03adbfc6cb03aacfaa950281d9aaad7591aac355f38e8f2785e3c117b6d5a70ca2ddb905c9fbf703acb0e1018ee5cb018deb956ebbdd24e99f238ad5168bf90a85b707aed303acbd02818b0180a73d9b22ff1f0c9f0186001a01a601cf01000601a601a32cbd098603c5c3dfaedf02908f8682b9018ec4eae2e740e58dcfe926efeec9bf0cfacfc3950a8be3d3dd0a839095c303aecbf19f03abdadcc10282adc3f975b7cdb7568f96d32792c4bd17bea98b0ca6ded505cbe59b03adbcdd018f949f018e99c16edfe924f5a3238ad51693950a88db07b18703adc90281df0180a73daf22ff1f0ca30185001a01a101cb01010000000cab2cc509860291c0b5b1d1018fa1df81cf418fab9881278999f4e70d8388d1cd0a92add3d50a89d4c3cb03b0e4c6c703adf1c1990283d5f791400006019e01c7a7db27ac86b517cdd0d30caee18d0f0005019e01afd4d5018ff1c7018ef6996fa881258dab238ad516a1cd0a8fa307b5ef03afe10283870180a73dd722ff1e0cab2d001a019e01c3010100000cbf02000caf2cc90986018fd099918341a4b9fc8d2795efcabb0d87a598e90a95d2d3d10a8cf6dacf03b1f0f19b03aefcf3c50284aa90dd01ae99f9e356e3b09f27b8e7b117d5a4b70cb2e2a907b1fcd103b0e0d10190a09b018fa4c56fcc8d2599af238ad516a8e90a92c707b8a303b0ed0283db0180a73deb22ff1d0caf0bd50bcb0983038101e701a5694d372321150f0b07050301130cbe010201a100330101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,false⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1483Block9 (.nil))
      27 78 0xda1020005060191020100000d830700050601f90100050601eb0100050601e50100050601df0100050601d90100050601d10100050601cd0100050601c5020100000cc102010900330101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,true⟩,⟨1489,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2646 0xdab02102f010d010b0418040403010c050da3020e031f01100704020201100902020b0402012600052801a1021e0c010d0402021a06120a050d9d022a030309170d0b040201010f01020b020e02010114050d85020c020c070f0e0307030102021a02020b3a00050395010216050d830201010217060f3a15020e0310020b1400051501ff02100d0309060a04010d020211100d10000501d301f90203010101010b05105a04020a0719070110050ce502040101010a070d010110013810240005128001310114050cdb020e01010f011d0c040201090c0404020d17000701d101d502130202200117020202020a04030504060604050314050cd3020c0201011009060110490402030b030f0c02020214050ccd02010336000502ba0105024f0a060e0309070803020414050cc9022d01010109161107020202100c070921000511820114050cc7024d021a0402110902020d160f01010e050cc10201010a07090601590202050c021d030110050cbd020402011e0c0501014005040501011d03100112050caf4300050193010f27041004130907000501860110050cab020b02100310060f040709060a04020a030201010114050ca3020201011f011502020202100305040402010302040202030118050c9f021047260801010504061918110c050c970208040201010a14030d030503010601091c04070114050c91640005540102011e021907201504020202011a1f04030e0b0818050c8d02021a00055001010237060e3002010f01400112050c870211012013020406010d02010f010c0201010112050bfb020201010e0b0813020202010102030d0c1202030114050bf3020f0201010e020123020402010101010a04010704070d030118050be70220120a370e010a043319041101020e050bdb0239000013020101190f09180f040103011404120401010d0b0116000000191503111f0c06010202012b050d010203061201a1000a0e97010bdb2bf1098616a0bab6afaf0a8ee0affea107b5be928fe503afcae5aa8b0282f9d6b2ed0187d282cbb33dd3e9f3dd24ff8cabeb0caaaee3f909cda2fbe109c8a8f6fb0399e0fecb03988dd2a901f5edb2ad6fe0a2c351f9e68f25a08bc116aceda70bdac5b905a993f70398d8e101889dcb0187d7a969d691239cdb22fed115919d09cdd30785df0399f101f5f77ffb3ac722e1220bdb0197001a01b401a3010100000d9502000be72bfd09860a998f8b878507bd8b888dd903b38583d7d7028583829b810188dd81949f3e9380c3b125a580a8b70cb7808dbd09d78ecac509d28fbc87039d84ee97039bafe9ad01f7e9a8c170d2e3ef52cde2eb25c6a1a516c3e0e30be6c4fd05aecdf3039bfbc50189a9970188e2ad6ac2b523c0e722fed115a6f109d7bf078cfb039d9501f7f37ffb3b8322f3210be7019a001a01b40194010200000d8702000bf32c8909860aa3bde68fe907c4d7fe8bcd03b6bfa285a302878cae83950189e7ffdd8b3ed297938525caf4a5830cc3d1b78109e0fa99a909dbf6819303a0a8dde3039ed280b101f9e59ed571c5a59b53a1dfc725ecb78916dad49f0bf2c4c105b487ef039f9ea9018ab4e30189edb16baed923e4f322fed115bcc509e1ab07949703a0b901f9ef7ffb3bbf22f3210bf3019a001901b4010d8602000501b401fd02000bfb2c9109860aaab2a2eb8107c9e0ccdfc503b8e68bceab0288bda0c8cd018ac4d48dd33efca69dbd25e496f88b0ccc87d2d909e7c1f8c109e2baaf9b03a2c0d2eb03a0e8e58901fb8d988d7291d0e353d9ddaf2685f0a116e9f6c70bfac49905b7d99703a1b5c1018b91eb018aca896bf6f123fcfb22fed115cafd09e7f30798ff03a2d101fb977ffb3be722f3210bfb0194001a01ae01fc01000506de01ef02000c872c9d098607d1adc2ddb903bca0a9fbf7028ac6ccb0e1018bcfd2d6bf3fbbbced91268a8af4d70cd8d8fc9d09f1adc7a509eca0f4a703a5e4c2b703a48afc8d01fd898ea17384928f54adda8b26ac86851780ea830c86c3dd05bd939303a4d8a5018c9db7018bd58d6ce39524a18722fed115e0d109f1df07a09b03a5f501fd937ffb3ca322f3200c87018e001a01ab01ee01020000000c8d2ca3098607d593fddcb303bdfdb992dd028bcba2a4eb018c9591faf53fdb8894fb269d84f2fd0cdf81d0ff09f6a3aed709f19496ed03a7b6ba9d03a5dc87cf01fe8789ab73bdb2e554d7d8b926bf90f7178ca3e10c8cc3bf05bff09103a6a9d7018ce39d018c9acf6d99a724b38d22fed115ebbb09f6d507a3e903a7c701fe917ffb3cc122f3200c8d0191001a01ab01e7010006078b01912ca7098607d7d8a586af03bf90edf7a1028ca3dbc7c7018cc3bc93993ff08fda9726a9d69cc10ce39cdeeb09f9c79ea309f4b6adf103a8c2b4e103a6e7b9fb01fedb868773e3c8c954f3d7ad26cbedc31793f4f50c90c3ab05c1d8e503a7b5a3018d91e1018cc8fb6dbdb324bf9122fed115f2d709f9f907a69d03a8d301fee57ffb3cd522f3200c91018a001a01ae01e3010100000cdd02000c972cad098607dbbee085a903c0edfd8e87028da8b1bbd1018d88fbb7cf408fdb828126bcd09ae70ce9c5b3cd09febd85d509f9a9d0b703aa94acc703a8b8c5bd01ffd98191749ce99f559dd5db26def8b5179faed30c96c38d05c4b5e303a986d5018dd7c7018d8ebd6df3c524d19722fed115fdc109feef07a9eb03aaa501ffe37ffb3cf322f3200c970194001a01ac01dc01020000010700810cd502000c9f2cb5098603c394e6d78f028ed9a48189018de5cfe89740b9ea8cb926d5f2edef0cf1fbcfa50a8584e4ed09ffedfebf03acaca1cf03aacfaa95028180fac974e994e755d5d3c326f8b1cd17aed0fb0c9ec2e505c8878b03ab9ded018eb4cf018deb956ebbdd24e99f22fed1168bf90a85b707aed303acbd02818b7ffb3d9b22f31f0c9f0192001a01a801d4010200000cd102000ca32cb9098603c4a89bbbd3028fb1dda3e5018e93fa80bb40cef1d1d526e2c497b30cf696dd910a88a8d4b90a839095c303adb89c9303abdadcc10281d4f7a5758faacb55f1d2b727858e9917b6a28f0ca2c2d105c9efdf03aca9b9018ee393018e99c16edfe924f5a322fed11693950a88db07b18703adc90281df7ffb3daf22f31f0ca3018e001a01de01d001020000030105010405171405110463151a0104111a010114000000020102010101030101010201020218430302520603160743021605011c3a000a02c7010cab2cc109860290e2cfe99d018ef0ceb18340f980dc8d26fbe6eabb0cfeccf8e90a8ef0b3d10a89d4c3cb03afd0919b03adf1c1990282fcf0dd3a000601a001a9d09f279ec7b117c5c4b70caac2a90f000501a001aec0d1018fc09b018ef6996fa881258dab22fed116a1cd0a8fa307b5ef03afe10283877ffb3dd722f31e0cab2c001a01a001c701000501a0010caf2cc509860291bb898bf9018f9ef8c9a7418e88a1a92788b893ff0d82e886d50a9294a39d0a8cf6dacf03b0dc8bdf03aefcf3c50283d0edb901adde9b8756c5cf9327aba3fd17cd95cb0caec29507afb89d03afcc9d018feedf018fa4c56fcc8d2599af22fed116a8e90a92c707b8a303b0ed0283db7ffb3deb22f31e0caf0bd10bcb0983038101e701a5694d372321150f0b07050301130cc30101019d00350101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,true⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1483Block11 (.nil))
      29 126 0xdad0200052401a5020602020101012d01022106020302011204011a0d040816050200000d97020100000d872500050601fd0100050601ef0100050601e90100050601e50100050601df0100050601d50100050601d1020100000cc9020802010118041301160101710440080410050200000cc502012100370101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,false⟩,⟨1489,1,false⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1483Block12 (.nil))
      29 126 0xdad0200052401a5021003071818230204060125040709020204030101010216050200000d97020100000d872500050601fd0100050601ef0100050601e90100050601e50100050601df0100050601d50100050601d1020100000cc90201011106161b110717120b050c02010110050200000cc502012100370101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,true⟩,⟨1487,1,true⟩],1491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 2714 0xdaf020304000602b7010a03030d033c100201010e220114050dad0201100e031b0202010d03091007010e050da3020d020201100f11100d030904010203020404030114050da13d000537010d320109010f060a06020e050d9d02020a27080314000502de01040201050406010112050d8502170110022e1d0201020517000701aa010212050d83020b03142504400101011504080c050cff020301020312070402010d033f0e021e0e0202010114050cf902010111101735000803a2010e0c050d02050005029901e5020201010a06011009450b070a05010d03100112050cdb0201030d0e13081f000601a501100b020410050cd5020f02010101021b0319020202010d010210050404030116050cd3020105011f102a1202232a0f1501020e050ccd36000b01a6010901000602f3013f10010204000501c101010904030d0420050cc9020b06014f080205010102170710010e050cc702020120000502e401011f1a04031d1a0402022119040b0d030107011a050cc11700050bc701090402010102060103020110490d00055f01111807021a050cbd02040201100e0804073f060414000564010112100114050caf020e021b0516020f0007019e011a0311030005018e01ab01000901a5010f01402e01300a05020d030114050ca30207100a0401400604010301010109072110050c9f02032700055f01100905010105040745030a0005019a010d030d01131a050c97020d0309055d020c172d1c050101010e050c9102020101031704030d033c0904030102012d0412050c8d02010a060a040210014504040c04100c04030112050c87024b000a010105170101180103020135020101020b000609d1011e01190402011604020203012c050bfb02021003101316000632010a090906040204060214050bf302010302010109070d03500d0101131605020212050be7022b020c04121103020202010102020e0c060102010202020202041a050bdb023b00000da702000bdb2bef0986169cd0d999b10a8d81e2dcff07b49af388bb03af80cbc9d50282cd93dfb30187bad9caad3dc99d8ac324f8de9ff50ca89fb5a709cbcfcfbf09c8a8f6fb03999ac59503988dd2a901f5c38ff36fcd879d51ebdad12599d7df16a981b90bd8c3e705a89ee9039892bf018886950187d7a969d691239cdb22f8cf15919d09cdd30785df0399f101f5f77fe53ac722e1220bdb01e2001a01b101a601020000000be72bfb09860a97aed9d99b07bbe6c1e3c703b2ba9df3890284d691f89f0188c5c0a0c13e88a8ebef259ecbdaa90cb4eec8e309d5b9c5db09d28fbc87039cbdecc9039bafe9ad01f7bedadf70bfb4f152bfc8f525bfe6fb16bff0fd0be4c1a305add7ed039bb4db018991c90188e2ad6ac2b523c0e722f8cf15a6f109d7bf078cfb039d9501f7f37fe53b8322ed210be70197001a01b40197010100000d8902000bf32c8709860aa1dbd0d5b707c3b290bed303b5f3f09cbd0286df90918b0189d0a6f6d53ec7b4cd9b25c4b994dd0cc1bddc9f09dfa3bbf709dbf68193039fe193fd039ed280b101f9baa5cb71b1e2c55393b79925e5f69716d6e0c10bf0bedf05b390f1039ed6f7018a9cfd0189edb16baed923e4f322f8cf15bcc509e1ab07949703a0b901f9ef7fe53bbf22ed210bf3019a001901d9010d88010200002d1e0213020101061317011503010e000000090602010201774616055b060c25000a04be010bfb2c8f09860aa8cef5a89f07c8b9efd0db03b89aa78db502888fe4a1d3018aacebb08d3ef1bcb8e325ddd7bbd50cc9f2bec709e5ea8adf09e2baaf9b03a1f8d8f503a0e8e58901fae2829371fe80fd53cbabb125ffaaff16e680990bf8bd8705b6e1c903a0eddf018af9f5018aca896bf6f123fcfb22f8cf15cafd09e7f30798ff03a2d101fb977fe53be722ed210bfb0191001a01ab01ff01000604b801872c9b098607d085beabe703bbd3f9b6e9028a98e2babf018bb7d286a13fb0c89a8f2683c4f6890cd6c1d28309efd480fb09eca0f4a703a59c80a903a48afc8d01fcddccff72f0aed1549f99d526a5ba9b16fcefdd0c84bac305bc9acd03a48ffb018c85a9018bd58d6ce39524a18722f8cf15e0d109f1df07a09b03a5f501fd937fe53ca322ed200c87018a001a01ae01f101000504b801eb02000c8d2ca1098607d3eba5d9ad03bdb0e2cbc3028b9da1c6f5018bfd85b1ab3fd08e8ae52696bbd3a30cdce99be109f4c8fc8909f19496ed03a6edd48303a5dc87cf01fddbb2b573a9c5bb54c990e726b8c1e91788a7bf0c8ab9a105bef78f03a5e189018ccb83018c9acf6d99a724b38d22f8cf15ebbb09f6d507a3e903a7c701fe917fe53cc122ed200c8d018e001a01df01ea010200000302180f0918420608050b010c000000170218182202041c00060101012f01010a03030301020101011a0e000b05da01912ca5098607d6af95a2b103bec3fe83ff028bf5cbcf99018caba7ce873fe59280c926a38ae6df0ce183ccf509f7eca3bd09f4b6adf103a7f9b6bf03a6e7b9fb01feafa0d973cfd4d754e58af326c59c9d178ff7ab0c8eb8b505c0dfbb03a6ecbd018cf9bf018cc8fb6dbdb324bf9122f8cf15f2d709f9f907a69d03a8d301fee57fe53cd522ed200c91018a001a01ab01e501000605cf01972cab098607da94fccff703c0a0e798d9028cfa8adbcf018cf0daf9914084d7f19f26b681c3f90ce7ab96d309fce19ecb09f9a9d0b703a9cb8a9903a8b8c5bd01ffad868f7488ebc1558f828526d8a3eb179baf8d0c94b79305c3bbfd03a8bdcb018dbf99018d8ebd6df3c524d19722f8cf15fdc109feef07a9eb03aaa501ffe37fe53cf322ed200c97018a001a01a801df010100000cd702000c9f2cb3098603c2c79e89d1028eaadeec97018dcd9fb2c940aedfdce726cf9feaf10cefdff8fb0a83a7edb309ffedfebf03abe2cf9103aacfaa950280d4e2d774d589f955c6f69d26f1d8d317aacee50c9cb5bb05c78cd503aad4b3018e9c91018deb956ebbdd24e99f22f8cf168bf90a85b707aed303acbd02818b7fe53d9b22ed1f0c9f018e001a01ac01d601020000010700810cd302000ca32cb7098603c3dab9c28d028f8388f4bb018dfbc1cfa540c3e3d2cb26dbeefead0cf3faaa8f0a86cb94e70a839095c303aceeb1cd03abdadcc10281a8d0fb74fb999555e2f0a926feb38717b29ed10ca0b4cf05c8f58103abdfe7018ecacd018e99c16edfe924f5a322f8cf1693950a88db07b18703adc90281df7fe53daf22ed1f0ca30192001a01d001d2010200001302021806102e1a03170e0501010104100000000c0d01010101190e22121e180d0403020102122c000a02c7010cab2cbf09860290b3dd8583018ed88688dd40edebbe9326f58da5a50cfcaf8cb70a8d91e3cf0a89d4c3cb03af85f6c503adf1c1990282d0adc33a000601a0019ae4c12797e7ef17c1bea90ca8b2f70f000501a001adf6cf018fa7c5018ef6996fa881258dab22f8cf16a1cd0a8fa307b5ef03afe10283877fe53dd722ed1e0cab2c001a01a001c901000501a0010caf2cc3098602918c878da7018f86a8a5b94182efb3f72781dcb8e10d80c9bdcb0a90b58b830a8cf6dacf03b091d98103aefcf3c50283a49be701adc0abd956b6decd27a4c2a317c98e950cacb28b07ae968303af8283018fd681018fa4c56fcc8d2599af22f8cf16a8e90a92c707b8a303b0ed0283db7fe53deb22ed1e0caf0bcf0bcb0983038101e701a5694d372321150f0b07050301130cc50101019d00350101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,true⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1483Block14 (.nil))
      30 868 0xdb50200050601af0100050601a7010005060199010005060189020100000d8102080202010112060111071871020201010f09161602041e00062a01f30100050601eb0100052401e7021d07140418120f0201030c000602c0010f1b070d0b01160700052c01e10100050601d70100050601d3020100000ccb02060202022e02145b1d042c0708010301040812050200000cc7020123003201010605c2010db30210032007040202031a0201080402030110050dad021101010110200a050a0709070d040e050da30220080401010111020734000503d901051501a102101d030920070d02011a252a0501010110050d9d020b0215080609060c022000056c0107030102010314050d8502111906011a0302200102070402020e050d83020d021c1e04020101030b030d030b2c000602840114050cff02150101111f0102050301020201100d0101010d0414050cf90215020e031a0f050101020d0a060f020110050ce532000602d00110101905010109060105040b000502bf010901000701cb01db02071d12010e1b0113031039280c050cd502041400051901061109050209060006018e012d0414050cd3020b010101010a042a02010112000502bc01020109050106040818050ccd020201010910040101011049151f040e050cc9020f21000501e201200101020210010f010702020201020116050cc702050704030f4109042c080a050cc1020116040304090738110103021119040410050cbd02030f0e0d460504070f01090709080e050caf4b000501860105018201032f013e0101090402011c1c0104020f00057b01ab0230010d08040202050c0205040202021210050ca302020d010a061504020203101009010401010112050c9f02170a07100d03050301030201010f030b02010c02010216050c9702051a0720103009360109060e1001010210050c910202020e02010907156600052b0101010e021301020404010101011a050c8d02120401010f0a0715041709050704070110050c8702020201010e021e01420b020c2002020410050bfb020b020101010d130f0402020202020309070906010502020202041a050bf302011029061119200402202e1201010e050be702012904020e0201200e011a163a04030110050bdb0201021c0402090b0204030101010a070d030302040101020418050bd5023d01a100050101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightBandAt1483Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,false⟩,⟨1487,1,false⟩],1489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1483Block15 (.nil))
      30 163 0xdb50200050601af0100050601a7010005060199010005060189020100000d81020401010115010218180a031300050701013d0402020101020800065a01f30100050601eb0100052201e7021137180b0204020202010a0d010d0407090a0204141700053201e10100050601d70100050601d3020100000ccb020e0402020f0b01300f01030101010118121004040301030118050200000cc702012900390101000100
      (by decide) ⟨744, rfl⟩ (by decide +kernel)

  private theorem fangEightBandAt1483Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,false⟩],1485,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightBandAt1483Block16 (.cons fangEightBandAt1483Block13 (.cons fangEightBandAt1483Block10 (.cons fangEightBandAt1483Block7 (.cons fangEightBandAt1483Block4 (.cons fangEightBandAt1483Block2 (.cons fangEightBandAt1483Block1 (.nil))))))))
      26 60 0xcd50200051e01c9020402021802120403157b11181d01010110050200000cc11900050601bd0100050601b7020100000caf02010900310101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)
end

theorem fangEightBandAt1483_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1483,1,false⟩],1485,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightBandAt1483Block17

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H4_R1.H2 := by
  change rawFangFirstBand [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1471 1487 4 (10 ^ 21)
  apply (fangBand_iff_raw (hi := 1487) (by decide)).mp
  change fangFifthBandClosed [⟨3,1,true⟩, ⟨5,1,true⟩, ⟨7,1,true⟩, ⟨11,1,true⟩] 1471 1487 3 (10 ^ 21)
  apply fangFirstBand_of_heads
  intro p hlo hhi hprime hodd
  have hidx : p - 1471 < 16 := by omega
  have hvalue : 1471 + (p - 1471) = p := by omega
  have hpossible : ∀ i : Fin 16, (1471 + i.val).Prime →
      Odd (1471 + i.val) → 1471 + i.val ∈ ([1471, 1481, 1483] : List ℕ) := by decide +kernel
  have hmem : p ∈ ([1471, 1481, 1483] : List ℕ) := by
    simpa only [hvalue] using hpossible ⟨p - 1471, hidx⟩
      (hvalue.symm ▸ hprime) (hvalue.symm ▸ hodd)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact fangEightBandAt1471_closed
  · exact fangEightBandAt1481_closed
  · exact fangEightBandAt1483_closed

