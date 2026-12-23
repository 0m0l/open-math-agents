import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
  private theorem rankNine315Late3Block0 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨601,1,true⟩,⟨607,1,true⟩,⟨613,1,true⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 2414 0x5bb020004f71ab102be05b78ddecd89bdc502a9f3cd8edfbef901b2defb88ecbfaf63a6c4afcabfd33bcaa982f9bfe513ee8dd6a8bff70ab4b1ab8e99b50aa79bc6c2c8b30a9aa6e282b7e903bc90b984dde703b7dec2969891028abd88cfd1f1019485bdd6f4cd680007029e0188dcd4c2c7159388e7ec8b0cd89ef1c0ed049db4fb95cf049887f8f2e90298fbb7a2eb5dd3e7e0f95cdebce2db3898d7edaf1f9bf7f5d311ebc9b38b0883c3b49904baecc7d502d6c191b37295db917186d6a33ad5bf8f13c7958513aef3ab0bddf38306c2b1d703dcf69701d6c7a57799b147c2b717ebbd17cdf30c90ed0485cf03fbe302b6c901a4ab49f92caf17db3104f701930017029e01ba010005029e01af010005098f01bb02be05c28fe494a3e6a302aecff488d8be8f01b5c9c5d281f28964effc82f2ea853cc3979baba6831496b2b3e3e2810ac9c08ee4d1b30abc8fcec4b7a50aaf80d1a8b49f03c395afcc9b9103bedac4ec92b7028ed9cfe0f6d70196b1e599b3db610007029e01d5f98decb115bdfc95f58d0cf1fdd9f9bb04a5ff9dfde904a0c7ae919f029db5b084ad5f91e5ac8f5e9accabbd398ad6b4891fdba1e485370006029e0193e7e2ef04c3f2c59302dbf7f6a573fda7b772ec80b53bccc0a913eeeae313d697ed0bf5d9d506cfcea103e1cbd901d9fac3798b9748d3c1189beb3b000909870103fbe303000c098701310581030017029e01ae010005098701ad010005098701bd02be05c4a9e5a2c2d4e902afc8e2a18aa4ad01b69287e0d2fc9b6598a0e0ae8c8f3cdbada09bd489149eb9e0899c830acddcd5f5f6990ac0a6e9deb3ef0ab392cdfce6dd03c4c9c7a7a7b303c08cf8ca91a5028fc5ddfdfe850196eded8d8d9161000602930126e5b1ffdb9315c6c6b8dda70cf790d59eb104a7daf1dfbb04a2a0ebfddd029ea7aecb875fb7e4eead5ec09ca0b739a1bcc29b1fe7f6fa8f3800060293019788d2cd04c5da91b902dd82f0ef74abd0a57399ef9f3be4a6fb13f6e2a913de85c70bfabaff06d2a0e32a0005029301dad1c979bbc548f0c318a5c10c000908ff0103fbe303000c08ff01310583030017029301ac01000808ff01c102be02b1babed1edf0e901b7a38bfdf590bf65e8ea9ba4d0a33d8bd9a9fcb09514aec8b8d490870ad695e498bfe50ac8d5a092ad830abbb6c7a5cbd903c7b1f6ddbff703c2f1e0868f8102919dfab88ce10197e5fcf4bffd590007028b0184a3e3b8d715d7dafeaddb0d81b6cbe89d04ab9299a2df04a5d3e7d6d902a08babd8bb6083e3f2e95f8bbc8aab39cf88debf2081a1a6a3370006028b019dcab28904c9a9aa8502df98e6837588a28173f5ccf33c93f49f1486d1b51e000508f70183fdd306d7c5e7070005028b01dbffd57a9ca149aac718b8ed0c000908f70103fbe302beb901a9a109000608f701300587030017028b01a701000508f701058d1ac702be01b8fcd2a9e8aef566e1d8b3d6b6c13dd49bb8cdbaa714c6debdc4be8d0ae2ebb9ccae970ad59af1e0a2e10ac7ecbda2e39303cbcebdeee4dd03c788fba08bcb0293e2a58fa2eb01999a94cfcc9f54cd9189a19527b2ceb984fd15f1b9e6e6a90d90efbdd6ff04b0a594c7d504aae0a19c9302a2e1a7acc960f5e2b9c35ffcabe9993a93bb88f520a7a0e8c11282afc19d08a7ad81a304cee08ef702e2b9d5e176939ccb74ff99b13cdba895149eb8871485aa890c92a1d106dfbdad03e6ad8301de84e77badab4a81cd18d5ef18b7a10cc6ff0497d503fbe302c1b301a9a14cc32df517f92f058d04eb01f0001502cb01a10100050981019b020606040402020404034001942507211c7f65130a0101011605021c000b01010e06c201a1020005811ac702be02b4beec97dfe4ab01b98c8ddb86a2cd66eaa487f5a1b93dd9af9eace0ef14c8bab4e4a0a50ae3dedcb4c5df0ad68d82dc8bd90ac8ddbf9fd6fb03cbf4f491c1f503c7af80f483f30293f9ac8ac1930199a6fc85eba757ce81e0ecff27b5f481c09515f3a480eae10d91fc80c08704b0d48095ad04ab8ed1c7fb02a2f9cedf8160fdefcaab6084aee6d13a98a9accd20a9fac3b912bcddffe108a885f48b04cf91c0bf02e2d7a6d9769d8cf37588fda93ce0b1ed14a090cf13d697ed0c93a3c906e085c503ede3cd01de97af7bb7d34a87e518d7f717fde50ca9bb048de90485cf02bbbf01a7cf4b8f2d8917f930058101f90017029601a001020000059f020005831ac902be02b5ba86a499ff8101b9d683e2c2e5e76793ace1b3aaab3df281a0ebcccd14d0d5e0a3eeef0ae885e0f29b9d0adaaece81a98b0accf9deffb6f103cdaccafbb3df03c8e4efab8dd90294e7c6ca85b90199e498febbf565000604a00127c5d39ceebf15fc83c8f6a30d979bdefa9504b2b3f4fe8704acecab89f102a3ede8938361a4cdb18160aadc89f33aafc883e720b6ef90ab12c48eb5a308abaeeea104d0fdcbbd02e3e4fa8b76cca8d975b7ddfb3cf8d3c714a89bed5c000504a0019890db06e2decf03efa8e701def08d7be8f94aa5af18e1e518000a04a00185cf02000c04a001300583030017028b019e010200000005871acd02be01bae9eff1bbec9b67e5be94afbc8f3ea3a5a5e9a48914e18cb7a38c830af0d3e9edc6990ae2f1e4cbe3ef0ad5b29ebef6dd03d09bf8cf97b303cbd0cc99a1a50296c3fbc98e85019aded2efdd9158b6fdca98f927e591d3cb93168dc2d98da70da1db9beeb104b5f3decfbb04b0a7de8ddd02a5d69afb8761f288fead60f7b6d0b73ade85b29b20d0d8aa8f12d2efa0a708b280e2cd04d4d5e1b902e680a0ef77aae0a576959f9f3da996fb14b8b2a913ede0fb0ca1eaff06e890e303f2b39b01e0a1c97ccbc54ae0c318f5c1189ac30cb89d0492df0485cf02beb901a7cf4be92dbf17f92f058704f701f6001502950199010103000d02b40105831ad302be01bcced5e48ad39168e4cc8cf7d8ed3eefc7a1ae9bdb14fac2b5e4dec90afdfdaa84ba8b0af08ab6f3e08d0ae2baad96f9d703d4d4b8d6e8d903d083bcfbf5af02999988b48bcf019c9c92f2a2f357f180aed0fd2895eef593f916a8cbebe0b50db1faa786d304bba8e2acf104b5d5f4fed702a8bdedb9d562e9f9e8c761ee91a1e53ba5fca59125bec186c712dbe5d5c508bca485a704dab0bbeb02e9b6d78d78bcf2af77a5fa9d3df4a3b114d1b6bb13de85c70cb0edbd06f0bce903f2dacb01e2b49b7de48f48968d1994831887af0caeb1048fbb048de902bcbd01a7cf4bad2d9b17f92f0583058104e504df04d902bb693f2d23150f090705030111059301010000058f02020501020406380901be013201bf192008040b011205058d020302a700110101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block1 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨601,1,true⟩,⟨607,1,true⟩],615,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 3005 0x4f71ab502be05bbd2a8dc98e4c902abecb682f8ab8d01b3f4a0b4fbb3bb63f9bcd6a88eaf3bfc8ae6febbe913fed8f7d4e9a30abd8a98e7b9f90aafe9b497fe8f0a9aa6e282b7e903bf83b2f7e8d303bacde6ddaa85028c9bd1e1bee501958190fda2f1650007029301a8c2c4e4b315a4ddeda9c70ce2ebc1cc9104a0f995eedb049bc7d7b8bd029ae68d9fa75ea284b58d5cdebce2db38c7cfb9bb1fb681bcaf11fabcdcc7088a9dd1ad04bec9ad9902d8df9b8f72f589857186d6a33ad5bf8f13c7958513bf89e70bddf38306c2b1d703dceaaf01d6c7a57799b147c2b717ebbd17e1cf0c90ed0485cf03fbe302b6c901a4ab49f92caf17db3104f701930017029301b5010103000608f801bf02be02b0ccd5db9d919b01b6e199e9f7f0dd65c49cc989db893cf5ddf8d2d09f14a79fa89bc5b50ad2aacdf8db8f0ac4eef7acb9a90aaf80d1a8b49f03c68e99fdc98503c1cfd2b9bde30290bbdcb1df830197afb3a9edd759000602930126f69fbdfba515cff585fdb10cfcdfe9feb704a9cacdffbd04a48e98f6eb029fa3e285d15fe1a0d79b5e9accabbd39baad9add1ff5e09d893800060293019acfccfb04c7d6f1ef02de9ac4a974de96e372ec80b53bccc0a913eeeae313e6cf910bf5d9d506cfcea12a0005029301d9fac3798b9748d3c1189beb0c000908f80103fbe303000f11b50117029301a901000808f801c102be02b1c6a8ecf1a5d101b7aa98c1aab09765ece2f9d0b79b3d8e8895e3badd14afadb1f6be9f0ad6cad8c8fbad0ac989d1ca91fb0ab392cdfce6dd03c7c3c898a98f03c3839b98dba90291a8c4f4ff890197ebedb2e38559000702960185e5a2ffef15d8c6be8e930d81f78bd5a504aba7d99cb704a5e98cb6c102a096bfe6f36087bff7d15ec09ca0b739d1a6ae972082bffd9b3700060296019df398f104c9bfffcd02dfa6b2fb758ce6a97399ef9f3be4a6fb13f6e2a913eec3b30bfabaff06d2a0e303e1cbd901dad1c979bbc548f0c318a5c13b000908f00103fbe303000c11ad01300583030017029601a701000511ad01a301000511ad01c502be02b3b9cf9099cebd01b8bc95f08faf8b66bdefdaddefbf3dbedcd0858fd914bfc9c5acaff30adf8aede9bbe90ad1bf8685c39f0abbb6c7a5cbd903caaea4cde9a303c5eaacd796b502938295fbbf950198e4e1c4cde1590007028e01a4f0ed898315e9e9aeafd70d8ca5cf838104aee1efd6ab04a99ef3b5ed02a1fbfba9b760d3feb8bd5f8bbc8aab39ff98d58b209bffbdbf370006028e01a4bab0dd04cd929b8902e1be909f75ea85b573f5ccf33c93f49f1486d1b51e000508dd0183fdd306d7c5e7070005028e01dbffd57a9ca149aac718b8ed0c000908dd0103fbe303000608dd0106119d01300587030017028e01a2010005028e019d0200058d1acb02be01ba9791f6a6edb967b7c2ecb283f53e87dba7b7cf9314d7f3e2bd9ab10aebeb8dda9cc30ade8f94decd950ac7ecbda2e39303ceceaf9e89c103ca8586f4ef870295c8cfc59fa7019a9a8fdfadeb5593e5faf4d927d3c29c96e11683ddd6e1fd0d9bebb487cb04b3f991ad9904aeafcdf4ef02a4d494cd9d61c6dc99df5ffcabe9993ac4848fb920c29eddf51291b5f08108aea594bf04d2cdc4a302e4e1dc9576f5f48774ff99b13cdba895149eb887149688dd0c92a1d106dfbdad03e9c39f01de84e77badab4a81cd18d5ef18cbd50cc6ff0497d503fbe302c1b301a9a14cc32df5188d2f058d04eb01f3001502c1019c010200000597021c080807390601be400201018c7301010e051a000b08c7011208bd01cb02be02b6c0c185a8eee701baa6da9ce5a8f167c095d78dcfcd3e8cf3b4a1e2fb14d9d191b5f6a90aecdf90e695ab0adf828584aeed36000808bd01cef585ccdcb903caabacac8fcf0295dfe9e19def019aa781eef4935897988e95cb27d6eac4dfd91685c9b4b5950d9cf8ec9ff304b4a8a48ad104aedea4fef702a4ecd0a6b561cef08ce74a000608bd01c8f6baf120c4fad9cd12cc958e9508aefed1c704d2ff9f8b02e4ffc5ed76ffeccf21000d08bd01e6cf9103001a08bd0191e902001308bd01188d300581050017028b019b01000808bd01cd02be01baf18e83a990d367e9c0d796ece73ea5da818ddaf114e1f3ab84c8fb0af189e1c392810ae3a79882cac72e000808bd01d0adf5ebdbab03cbe2b2d698ed0296cee0a783cd019ae4d1f99eb91b000604930127e6d6f3a58b168eb0a3cdbf0da29cfbe1d904b689d3f5f304b0bdb7d6e502a5e1cae19f61f5eea0b529000608bd01e0a8c6d320d1fa8ae712d3cbd8bf08b2aaaed504d4ecefa102e68e8fc777afafed21000d08bd01eec3b303001a08bd019bbb02000908bd010c0493010608bd01e901001a06b201871ad102be68bc96d7a9a79b3ed7a79ae5cadd14f2b7dea1ee9f0af9df82fd8bad0aebf1bdff81fb28000808c001d39fd6a9d98f03ced0bfaaaba90298accdb2cf89019bdff28df3855980ebcdcd8d2886afd0afef169ffe81fe930dace59ae5a504b9ccb3ccb704b3fbdd86c102a7cbbfd6f362c3eac7d14a000608c0018f8cde9720ebf8ed9b12e2b8ed9308b981e8f104d8c88fcd02e8aba2fb788eb6a921000c08c00113feabf704001a08c001aedf02000d08c001a8db4be92dbf188d08000508c0011502900195010103000d0293018f020005831ad702be69bc8ee591c4913fa488eff0f5d7158c82fad0a79d0b8793d3d3cfc70af99592dca4b10ae2baad96f9d703d7dbf19befed03d387869ee1bb029b83f790dcdb019d9ed0b3facf58bab3f8d2e128b7b5cbc48d16bb9de2ecf90dbd91eec1af04bf85fa95e504b9aeb1878302aab5bec79963bcbfc2b361ee91a1e53bd7bfdb8525dde8f8b312ebb6dcc908c3add69304dea7cca702ebe4c7b179a1c2bb77a5fa9d3df4a3b114d1b6bb13eec3b30cb0edbd06f0bce903f2dacb01e2b49b7de48f48d2b1199483189bbb01d1000704aa018de902bcbd01a8db4bad2d9b188d2e0583058104e9150013029f018e01000506b0010d06ad01811acd02be02b7c1abbc8db48501baf480bdd4ec8367eb8ebed9e6d73ea6d5bf9ca48114e29cbfdee1ab0af19faafefd910ae3bcc698c0b70ac8ddbf9fd6fb03d0b58eaaa9db03cbe9c28895bd0296d388cccc9d019ae784e3b8c958bbe3a4e9f127e7a5e6afbb168edc8e9aaf0da2b7a28fe904b692b685a304b0c68edab502a5e6918a8f61f7b0ae856084aee6d13ae19d828320d2bae4d712d3f0d5af08b2bb80a504d4f68eb102e693d5b777b19cbd7588fda93ce0b1ed14a090cf13eeeae30c93a3c906e085c503ede3cd01de97af7bb7d34a87e518d7f7189beb0ca9bb048de90485cf02bbbf01a5fd4b8f2d8917db30058101f50017028b0199010100000005831acf02be01bbbed393dca6896894cad288ce853ebfc6b19ee28314eac290b4f6810af5cbe1ebcdb30ae7e3bd839ba50accf9deffb6f103d1eecba3ef9103cda194abdeb70297c2ad95c2d7019ba4eeb6cfdb58df8dddd3d327f798dec0b11697c6d0f98d0da7ddca95bb04b7f4c3b1e904b2a5fdfd9f02a6dbbc88ad629ebed88f60aadc89f33af8d8e88920dfbfc88512dbaaaa8d08b5e88eef04d6e4c19302e7a2daa577e0f3b775b7ddfb3cf8d3c714a89bed13f6e2a90c9890db06e2decf03efa8e701def08d7be8f94aa5af18e1e518a5c10caeb1048fbb0485cf02bcbd01a5fd4bad2d9b17db2f058301f4001702860197010100000593020005871ad302be68e7c2f8e69ce13ef1a895a3de8714fb8db1e19fad0afea4cfc4edf70af0b1aad8d1810ad5b29ebef6dd03d4e1c596f9fd03d090b8f2f0ab0299a0f6a7afcb019ca0c1dcfdff59a5e2cfa7972896fecee29d16a99bd6b6c90db2aa9aa0df04bbb8de8af504b5e5dcc2f302a8c69284e962ecdbaca360f7b6d0b73ba7d0b49520f9c98ee112ea9dd3c908bcc2ac8304dac1a6d702e9c0e48178c0a1ab76959f9f3da996fb14b8b2a91486d1b50ca1eaff06e890e303f2b39b01e0a1c97ccbc54ae0c318f5c118b8ed0cb89d0492df0485cf02beb901a5fd4be92dbf17db2e058704f704eb04df04d902bb693f2d23150f090705030111059201020289000c3201058d0201a9030201020302010301020340390101020101060202081007090f011c05058702032600110101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block2 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨601,1,true⟩],609,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 2236 0x4f71abb02be05c2c7c4a9d3b8d302aee7e6b6b685ff01b5d7f0d3ed9d9964f7f7bce7acd53cc7faf1a4b4b31497fea5e1bc910acaaafdb6f5e30aafe9b497fe8f0aa79bc6c2c8b303c3b8ff92a7a103bacde6ddaa85028eeeffbe97c70196bdd5868d8b65000602960126d8fff6ccc115bfd5a5b8dd0cf2fffceeeb04a6aad4a4f9049bc7d7b8bd029ae68d9fa75ea284b58d5dd3e7e0f938c7cfb9bb1fb681bcaf3800060296018a9dd1ad04bec9ad9902d8df9b8f72f589857295db913ad5bf8f13c7958513bf89e70bddf38306c2b1d703dceaaf01d6c7a57799b147c2b717ebbd17e1cf0c90ed0485cf03fbe302b6c901a4ab49f92caf17f93104f7560017029601ad01000506b401a301000506e401c502be02b3ce87d8e0d8b901b8c8b7e8ba81ef66c4d7f2f5c8933dc2e7f893aba514c0f7fdb18eb70adfe6a4c4fcf50ac4eef7acb9a90abc8fcec4b7a503cacce1c1d4a703c1cfd2b9bde3029394bac0ffb10198eef5eb9c8d590007029301a7bf9bc98715eba38fa8cb0d8d958998ad04af8783888f04a48e98f6eb029fa3e285d15fe1a0d79b5f91e5ac8f39baad9add1ff5e09d8911fabcdcc7089acfccfb04c7d6f1ef02de9ac4a974de96e373fda7b73bccc0a913eeeae313e6cf910bf5d9d506cfcea103e4e3f101d9fac3798b9748d3c1189beb78000906dc0103fbe303000c0ba801300581030017029301a20100050dae0105831ac702be02b4c8f4dfcfcfab01b99292ecc9afcd66edd1cac59ab93ddbb0f9c38fef14c990a8c185a50ae48bdfc7e4df0ac989d1ca91fb0ac0a6e9deb3ef03cc83f597f6f503c3839b98dba9029482acdb94930199abfcb2d2a75c0007028b01b798d6959515f3ffbe8be10d92b2f2878704b0e6a682ad04a5e98cb6c102a096bfe6f36087bff7d15fb7e4eead39d1a6ae972082bffd9b370006028b019df398f104c9bfffcd02dfa6b2fb758ce6a974abd0a53be4a6fb13f6e2a913eec3b30bfabaff06d2a0e303e6ad8301dad1c979bbc548f0c318a5c13b000906d70103fbe303000a0b9b0117f9300583050017028b019f010100000005871acb02be01baa5c8f4e88b8967bfc4f9e4bf853e8cc2fca2d98314d9c0fee0f3810aecd6d5cdb4b30ad1bf8685c39f0ac8d5a092ad8303cef29cc4bc9103c5eaacd796b50295de918fbdd7019aa689c1bedb55ffc4e7a08327d6cbcbadb11685b89bd28d0d9ceec3e4bb04b4a4ebf6e904a99ef3b5ed02a1fbfba9b760d3feb8bd6083e3f2e939ff98d58b209bffbdbf12a8af83bb08a4bab0dd04cd929b8902e1be909f75ea85b57588a2813c93f49f1486d1b513feabf70c83fdd306d7c5e703e9c39f01dbffd57a9ca149aac718b8ed18aedf0cb89d0492df03fbe302beb901a9a14be92dbf188d2f058704eb01f6001502be019b0101030005300106080c020101807b0202017c01037f01530e20120505930203001a001408f1019501000504cc01d102be01bc92b680b2ef8b68c38fe3e3afbf3edbbcd5bbcfd914f3e9c793eff30afabc9cc7fbe927000708ec010804cc01d3bedeeda9a303caabacac8fcf0298bf9fa7ff95019bea9fcf8de15986e18ceac9288984bcc98316a1bbafefd70dadd6e9c38104b9f2a396ab04aedea4fef702a4ecd0a6b545000508ea010604cc01c8f6baf120c4fad9cd12cc958e9508aefed1c704d2ff9f8b02e4ffc5ed76ffeccf21000d04cc01e6cf9103001a04cc0191e902000f04cc010508e5018d2f0581040017028e0194010203000702be018301000602be01ddc7f8e7dfa168ecef8a9d98bd3ef4c2d2f7f58b14fc969bd2d1d90afeecab83d9bb0ae3a79882cac729000804c401d4f9b9819de903cbe2b2d698ed0299afa29aabbf019ca8bdd5dfa359aaa9bee5db289984f1bd8916aaadb0e9850db381d0bf8304bbd5f0958104b0bdb7d6e502a5e1cae19f61f5eea0b54a000604c401e0a8c6d320d1fa8ae712d5e8b28708b2aaaed504d4ecefa102e68e8fc777afafed21000d04c401eec3b303001a04c4019bbb02000d04c401a8db02000504c4018d2f02000504c401e901001902be018f0208040407390401b40c0310306059060129080708011405058d02031d001304a50193020005811ad302be01bce0be87eefeb168eebef692ff8d3ef5bfada4ffbb14fcbfe4b6ffe90aff828fe5b9eb2d0008049901d68d82dc8bd903d580daccbdf90d000804990199b3cffad8af019caaf3c494d359abdac8ea8b2899d4c8b19916aad9d2f0d50db39c9890b304bbdeddb0912b001104990160fdefcaab0500230499019d8cf3030035049901a7cf4b8f2d8917f92f05810b001702860192010200000591020005831ad502be6998afc5cbfba73f8ecfdcfab0b11584eff4a8e5bb0b83b486d3ffc10ae7e3bd839ba50adaaece81a98b03d6bc829bffeb03cda194abdeb7029aa481aab38d019ce9abb3fff959cfb1dbd0a128a9dbcf99cb16b3cfabffff0db8c99ab39904bdc388e6b304b2a5fdfd9f02a6dbbc88ad629ebed88f61a4cdb1813af8d8e88920dfbfc88512ddc7f9e508b5e88eef04d6e4c19302e7a2daa577e0f3b776cca8d93cf8d3c714a89bed13f6e2a90c9890db06e2decf03efa8e701def08d7be8f94aa5af18e1e518a5c10caeb1048fbb0485cf02bcbd01a7cf4bad2d9b18972e058301ef0005029301e501001102930190010203001302b40105811ad702be69c689f0b98fb13faa85f6d5bcb7158e81fcf1e9bd0b8899a8a9e2a70ae3bcc698c0b70adf828584aeed03d888b88df68d03cbe9c28895bd029b9ed4eee0bb019dadbdafa7af59f6aa8bbfc728bb9eb4b2ad16bdadabaa990dbeb4e6e68f04bfbca2a28504b0c68edab502a5e6918a8f61f7b0ae8561cef08ce73ae19d828320d2bae4d712d3f0d5af08b2bb80a504d4f68eb102e693d5b777b19cbd76ffeccf3ce0b1ed14a090cf13eeeae30c93a3c906e085c503ede3cd01de97af7bb7d34a87e518d7f7189beb0ca9bb048de90485cf02bbbf01a4ab4b8f2d8918972e058104f704eb04e904d902bb693f2d23150f090705030111058d01010000058b020602060301023d03020101872a08281f01b90601380914050587020302a100150101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block3 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],603,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 1591 0x4f71ac102be05c9ceb6a7f8879502b1eae0b5d8838901b7c086d3b4e89f65f8f5bcc881833d95acf191cdb514b1e4a5db99e70acaaafdb6f5e30abd8a98e7b9f90ab4b1ab8e99b503c3b8ff92a7a103bf83b2f7e8d3028eeeffbe97c70196bdd5868d8b40befff0aa9726d8fff6ccc115bfd5a5b8dd0cf2fffceeeb04a6aad4a4f904a0f995eedb029ae68d9fa75ea284b58d5dd3e7e0f938c7cfb9bb1fb681bcaf11faf5d4ef088a9dd1ad04bec9ad9902d8df9b8f72f589857295db913ad5bf8f13c7958513bf89e70bddf38306c2b1d703dcf69701d6c7a57799b147c2b717ebbd17e1cf0c90ed0485cf03fbe302b6c901a5fd49f92caf17f93104f701ff0017029601a501000508bb019b020005811acb02be02b6d792d0f4b2ff01bab4a4e3dfb89967c7dbc5d1bbd53e91b6f6cabdb314db92a7c3bf910adfe6a4c4fcf50ad2aacdf8db8f0ac9c08ee4d1b303cacce1c1d4a703c68e99fdc985029394bac0ffb10198eef5eb9c8d5f0007028e01a7bf9bc98715eba38fa8cb0d8d958998ad04af8783888f04a9cacdffbd029fa3e285d15fe1a0d79b5f91e5ac8f39baad9add1ff5e09d891291b5f081089acfccfb04c7d6f1ef02de9ac4a974de96e373fda7b73bccc0a913eeeae313e6cf910bf5d9d506cfcea103e4e3f101d9fac3798b9748d3c1189beb78000906a50103fbe303000c06a501300581030017028e019a010005028e0199020005831acd02be01bafede80ceaecb67f189c7b9e0ff3eaa9faaefba9914e3b58ea593b30ae48bdfc7e4df0ad6cad8c8fbad0acddcd5f5f69903cc83f597f6f503c7c3c898a98f029482acdb94930199abfcb2d2a7570007028601b798d6959515f3ffbe8be10d92b2f2878704b0e6a682ad04aba7d99cb702a096bfe6f36087bff7d15fb7e4eead39d1a6ae972082bffd9b3700060286019df398f104c9bfffcd02dfa6b2fb758ce6a974abd0a53be4a6fb13f6e2a913eec3b30bfabaff06d2a0e303e6ad8301dad1c979bbc548f0c318a5c1189bbb0caeb1048fbb03fbe302bcbd01a8db4bad2d9b188d2f058356001702860198010200000595020005871ad102be68c3e5cb8aabd33edbf093b9b3e514f3fadbe8bbf70aecd6d5cdb4b30adf8aede9bbe90ad695e498bfe503cef29cc4bc9103caaea4cde9a30295de918fbdd7019aa689c1bedb56edb781b4e527d6cbcbadb11685b89bd28d0d9ceec3e4bb04b4a4ebf6e904aee1efd6ab02a1fbfba9b760d3feb8bd6083e3f2e939ff98d58b209bffbdbf12a8af83bb08a4bab0dd04cd929b8902e1be909f75ea85b57588a2813c93f49f1486d1b513feabf70c83fdd306d7c5e703e9c39f01dbffd57a9ca149aac718b8ed18aedf0cb89d0492df03fbe302beb901a9a14be92dbf188d2e058704eb01f10015029101940102000005001202a901d702be69c8d8c882cdc93fabcedeb4e1df158ec4f4e6f5f50afabc9cc7fbe90aecdf90e695ab26000802a901d3bedeeda9a303cef585ccdcb90298bf9fa7ff95019bea9fcf8de158c4fa85af99288984bcc98316a1bbafefd70dadd6e9c38104b9f2a396ab04b4a8a48ad102a4ecd0a6b561cef08ce74a000602a901c8f6baf120c4fad9cd12beb6a6a508aefed1c704d2ff9f8b02e4ffc5ed76ffeccf21000d02a901e6cf9103001a02a90191e902001402a9018d01000602a901e901001302a9018d01000502a9018b024701c040611e3208040236020971100e12000502b2011002b501811ad902be69f4bf9084a38b3fc5f2d6b5e1ed1597a69ce7a0cf0aff828fe5b9eb0af19faafefd910ae3dedcb4c5df03d580daccbdf903d0b58eaaa9db0299b3cffad8af019caaf3c494d358e9d89ac5fb2899d4c8b19916aad9d2f0d50db39c9890b304bbdeddb09104b692b685a302a5e6918a8f61f7b0ae8560fdefcaab3ae19d828320d2bae4d712d4abe99708b2bb80a504d4f68eb102e693d5b777b19cbd769d8cf33ce0b1ed14a090cf13eeeae30c93a3c906e085c503eaf6dd01de97af7bb7d34a87e518d7f7189beb0ca9bb048de90485cf02bbbf01a7cf4b8f2d8918972e058104f704eb04e504df02bb693f2d23150f090705030111058b010100000589021008040201320801b8080302012119060101a9231518040416050587020302a20012320105870204080c43404039020202013108473f40017d03210808070503011a05022000170101000100
      (by decide) ⟨301, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block4 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨599,1,true⟩,⟨613,1,false⟩],615,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 2393 0x5b1020004f71ab902be05c09ac8ffc79ebd02ade6e8b6d5b1d101b58abed480849764ccf8929cbb9b3cae94f1aad6dd148fb1d0b8f29f0acaaafdb6f5e30aabb3e7fdbfc10aa2e9cfd482dd03c3b8ff92a7a103b991a2d4bfeb028eeeffbe97c70196bdd5868d8b68000602960126d8fff6ccc115bfd5a5b8dd0cf2fffceeeb04a6aad4a4f90499e1eda6b3029ae68d9fa75ea284b58d5dd3e7e0f938c7cfb9bb1fb681bcaf3800060296018a9dd1ad04bec9ad9902d8df9b8f72f589857295db913ad5bf8f13c7958513bf89e70bddf38306c2b1d703db9fa101d6c7a57799b147c2b717ebbd17e1cf0c90ed0485cf03fbe302b6c901a3e549f92caf17f93104f7560017029601b0010005029601a501000508cf01c302be02b2cb848684e4f701b7f9e8ea82efe1669981acd6f6fd3da8cdce80facb14b899efaafe990adfe6a4c4fcf50ac0b0afe8ae870ab7d4e3e4aecb03cacce1c1d4a703c0908ff88fad029394bac0ffb10198eef5eb9c8d590007029601a7bf9bc98715eba38fa8cb0d8d958998ad04af8783888f04a2a4dcc9a5029fa3e285d15fe1a0d79b5f91e5ac8f39baad9add1ff5e09d8911f2e9d689089acfccfb04c7d6f1ef02de9ac4a974de96e373fda7b73bccc0a913eeeae313e6cf910bf5d9d506cfcea103e4e3f101d9fac3798b9748d3c1189beb78000908c70103fbe303000c0dc801300581030017029601a4010005029601a301000508c701c502be02b3c5bce2db88e501b8c3a4bb9d85a366c1e9cbc982f73dc18c93df81e114c0aedbf580cb0ae48bdfc7e4df0ac4c9a4cac4950abbea9b819de103cc83f597f6f503c1c38c98ec87029482acdb94930199abfcb2d2a7590007028e01b798d6959515f3ffbe8be10d92b2f2878704b0e6a682ad04a3fef2e9ef02a096bfe6f36087bff7d15fb7e4eead39d1a6ae972082bffd9b370006028e019df398f104c9bfffcd02dfa6b2fb758ce6a974abd0a53be4a6fb13f6e2a913eec3b30bfabaff06d2a0e303e6ad8301dad1c979bbc548f0c318a5c13b000908bf0103fbe303000c0dc001300583030017028e01a201000506b1019f020005871ac902be01b9d69bddd1b0a76793ba89ad9aeb3df2899f9b908d14d0d8b58985af0aecd6d5cdb4b30accfb8e8ef0b10ac49589bafc8d03cef29cc4bc9103c4a984daa5bb0295de918fbdd7019aa689c1bedb57000602830127d6cbcbadb11685b89bd28d0d9ceec3e4bb04b4a4ebf6e904a7b39fab8302a1fbfba9b760d3feb8bd6083e3f2e939ff98d58b209bffbdbf380006028301a4bab0dd04cd929b8902e1be909f75ea85b57588a2813c93f49f1486d1b513feabf70c83fdd306d7c5e72a0005028301dbffd57a9ca149aac718b8ed18aedf0cb89d0492df03fbe302beb901a9a14be92dbf17f92f05872700170283019e0102000000058d1acf02be688df2e683bed93ebbc4f0b5a5cf14e996fae78cc50af9c786d5ebf10ad9c5ecb5b2db0ad0d5af91c9cf03d397d7c7a3fb03c8c1f9bcbbc90298a7e7ddfbfd019bdd9d97e1a955daf489998d2885d7fb91db169fcda7fbcf0dacc7feb0c904b9c2d4e5c304acc1e28ce102a4d494cd9d61c6dc99df60f5e2b9c33ac4848fb920c29eddf512a8af83bb08aea594bf04d2cdc4a302e4e1dc9576f5f48776939ccb3cdba895149eb887149688dd0c92a1d106dfbdad03e9c39f01de84e77badab4a81cd18d5ef18cbd50cc6ff0497d503fbe302c1b301a9a14cc32df5188d2e058d04eb01ee001502a00197010103000601010f05810197010005058101cf02be01bbc2a3f7b9dd856896cced83d0913ec0e1a7e8c9d714eaf5e2cdc39d0afabc9cc7fbe90adab8abe3e2832e0008058101d3bedeeda9a303c8e88ecbf6810298bf9fa7ff95019bea9fcf8de158e0e9dcb8e7288984bcc98316a1bbafefd70dadd6e9c38104b9f2a396ab04acf0a5a5d902a4ecd0a6b561cef08ce74a0006058101c8f6baf120c4fad9cd12c49fa1db08aefed1c704d2ff9f8b02e4ffc5ed76ffeccf21000d058101e6cf9103001a05810191e9020013058101188d2f0581050017028e0196010203000702f3018301000602f3018d95ef84e58f68c09aafbbc6b33ed9dccfd6f78514f39eeff2a7d70afeecab83d9bb0adedbd4ed8889290008058101d4f9b9819de903ca9ec6f9d8830299afa29aabbf019ca8bdd5dfa35984a2fba4b5289984f1bd8916aaadb0e9850db381d0bf8304bbd5f0958104aeced8f78b02a5e1cae19f61f5eea0b54a0006058101e0a8c6d320d1fa8ae712d5e8b28708b2aaaed504d4ecefa102e68e8fc777afafed21000d058101eec3b303001a0581019bbb02000d058101a8db4bad2d9b188d080006058101e901001902f3019102250405010402040401010202010110000605a6016c0804040711100d03040402010102022411001204f3018b02010301020101320c01be0203380761601110021a041418000704fc010d04c70195020005811ad102be01bc908adede9bff68c1e9c2ed9de33edad8f4f4ded514f3c8a6fc9fc70aff828fe5b9eb0adef0f9f6ac990ad1c78fbecdd703d580daccbdf903caa5d3a7b9b30299b3cffad8af019caaf3c494d35985d3b9f2852899d4c8b19916aad9d2f0d50db39c9890b304bbdeddb09104aed7aca1bb02a5e6918a8f61f7b0ae8560fdefcaab3ae19d828320d2bae4d712cbf7c4a108b2bb80a504d4f68eb102e693d5b777b19cbd769d8cf33ce0b1ed14a090cf13eeeae30c93a3c906e085c503ec91a301de97af7bb7d34a87e518d7f7189beb0ca9bb048de90485cf02bbbf01a7cf4b8f2d8917f92f058101f10017028e0194010005028e0193020005831ad302be01bcdb9bdfd0ddfd68ebc8a6f3fba93ef3decac5c9ff14fbf4ee9798d50b83b486d3ffc10ae396868b8acb0ad5e6f2b1838503d6bc829bffeb03cbdcd7aeae99029aa481aab38d019ce9abb3fff959a99bb3a48f28a9dbcf99cb16b3cfabffff0db8c99ab39904bdc388e6b304b0b6bc96b102a6dbbc88ad629ebed88f61a4cdb1813af8d8e88920dfbfc88512ddc7f9e508b5e88eef04d6e4c19302e7a2daa577e0f3b776cca8d93cf8d3c714a89bed13f6e2a90c9890db06e2decf03edd5e901def08d7be8f94aa5af18e1e518a5c10caeb1048fbb0485cf02bcbd01a7cf4bad2d9b17f92f058304f704eb04e504d702bb693f2d23150f090705030111059201020000058f0204040804040402020401845e257f0181203811080f011405058d02aa000e33010589021b020d010205090005030101010223110c340202030103010101360404041e05058702031900110101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block5 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨599,1,true⟩,⟨607,1,true⟩,⟨613,1,true⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 2949 0x5bd020004f71aaf02be05b4e5d3d1dbd4ab02a8f4dad9f0b6b701b292e9cfc3baa162fc9e9dfae7bd3bb0f8c596be8b13e5d2ecb294d90ab4b1ab8e99b50aa2e9cfd482dd0a95faab95e7c703bc90b984dde703b6a39ac6d69f028abd88cfd1f1019485bdd6f4cd680007029b0188dcd4c2c7159388e7ec8b0cd89ef1c0ed049db4fb95cf0496a3cdbcc70298fbb7a2eb5dd3e7e0f95cdebce2db3898d7edaf1f9bf7f5d311e3fcd9850883c3b49904baecc7d502d6c191b37295db917186d6a33ad5bf8f13c7958513aef3ab0bddf38306c2b1d703dcf69701d6c7a57799b147c2b717ebbd17cdf30c90ed0485cf03fbe302b6c901a3e549f92caf17db3104f701930017029b01bc01000606cf01811ab902be05bfe380c9f0feed02adcf809fd4ffc101b4fc99dfe699a764c5808ac6ffeb3ca9b39ff7b38d148de6b5a7e6af0ac9c08ee4d1b30ab7d4e3e4aecb0aaacbb1deafb103c395afcc9b9103bd9ca1a1ba99028ed9cfe0f6d70196b1e599b3db630007029e01d5f98decb115bdfc95f58d0cf1fdd9f9bb04a5ff9dfde9049edfb3c2b1029db5b084ad5f91e5ac8f5e9accabbd398ad6b4891fdba1e485370006029e0193e7e2ef04c3f2c59302dbf7f6a573fda7b772ec80b53bccc0a913eeeae313d697ed0bf5d9d506cfcea103e1cbd901d9fac3798b9748d3c1189beb3b00090aee0103fbe303000c0aee01310581030017029e01b10101000005af0700050aee01bb02be05c1fc89c8a8bac702aec7bafab5f4c301b5c4bcfcd3c5f564ed93d3bcd1c13cc1befef197a71495eaaaa5dd8d0acddcd5f5f6990abbea9b819de10aaedbccd3a49303c4c9c7a7a7b303bece8980b4cb028fc5ddfdfe850196eded8d8d9161000602960126e5b1ffdb9315c6c6b8dda70cf790d59eb104a7daf1dfbb04a0b894dd93029ea7aecb875fb7e4eead5ec09ca0b739a1bcc29b1fe7f6fa8f3800060296019788d2cd04c5da91b902dd82f0ef74abd0a57399ef9f3be4a6fb13f6e2a913de85c70bfabaff06d2a0e32a0005029601dad1c979bbc548f0c318a5c10c00090ae60103fbe303000c0ae601310583030017029601ae01000508d001ab0100050ae601bf02be02b0b8b0aff7dec701b6d583b6ae9f9165bdbae5a7f4ed3cf1d6bce4dfdb14a5f294a1cac90ad695e498bfe50ac49589bafc8d0ab6fc82bd8dd703c7b1f6ddbff703c1b1d8bea9af02919dfab88ce10197e5fcf4bffd590007028b0184a3e3b8d715d7dafeaddb0d81b6cbe89d04ab9299a2df04a3e9d792d702a08babd8bb6083e3f2e95f8bbc8aab39cf88debf2081a1a6a3370006028b019dcab28904c9a9aa8502df98e6837588a28173f5ccf33c93f49f1486d1b51e00050ade0183fdd306d7c5e7070005028b01dbffd57a9ca149aac718b8ed0c00090ade0103fbe302beb901a9a10900060ade01300587030017028b01aa0102000000058d1ac502be01b8aded8cf6a4fb66b5f5c088e9ef3db9f9d9d28ca914bdfdf39baee30ae2ebb9ccae970ad0d5af91c9cf0ac3acd39bebfd03cbcebdeee4dd03c5c78fdb98c50293e2a58fa2eb01999a94cfcc9f5a0007028301b2ceb984fd15f1b9e6e6a90d90efbdd6ff04b0a594c7d504a8f3fae2fd02a2e1a7acc960f5e2b9c35ffcabe9993a93bb88f520a7a0e8c1370006028301a7ad81a304cee08ef702e2b9d5e176939ccb74ff99b13cdba895149eb8871485aa890c92a1d106dfbdad2a0005028301de84e77badab4a81cd18d5ef18b7a10cc6ff0497d503fbe302c1b301a9a14cc32df517f92f058d270017028301a30100060bb101931acb02be67aeb09ae9def13e829cf6bfb8f714d689d29592fd0aefc18f809cc90add95d4e897910acfdda3facaa303cfeb858089c303c9dcc6f887db0296a6cfe6b8f5019aceacaad8c154a98caa9edb27e0f98ed1a3168b98cf9ef70da0a8afc5e104b5b88feccb04adfe9eb3a302a5b7a380d761e7e1809d60ed9bc8873ad7edb3ab20cda0aadf1282afc19d08b18fd0bd04d496f3e902e5dac5bf779e97957688e5ef3da2dc8b14b69ed9149cf3970ca0c5cf06e7b4f303e6ad8301e089f97cbeb54ad8d318f2f118d3ff0cd5e1049ccb03fbe302c4ad01a9a14d9d2eab17f92e059304eb01e7001502ac019d0100090bb10112078e01a3020005811ac502be02b3bbb8bfdae3e501b8bda1f383a2a366bebdbff3cbf73dbf8ba6abe0e114bfd98ce3f5cb0ae3dedcb4c5df0ad1c78fbecdd70ac49da586ef9503cbf4f491c1f503c5ed8594ef9d0293f9ac8ac1930199a6fc85eba757a8d9899ad127b5f481c09515f3a480eae10d91fc80c08704b0d48095ad04a9a297ae9502a2f9cedf8160fdefcaab6084aee6d13a98a9accd20a9fac3b912b4eedccf08a885f48b04cf91c0bf02e2d7a6d9769d8cf37588fda93ce0b1ed14a090cf13d697ed0c93a3c906e085c503ec91a301de97af7bb7d34a87e518d7f717fde50ca9bb048de90485cf02bbbf01a7cf4b8f2d8917f930058101f90017029601a2010005029601a1020005831ac702be02b4b69e8ee4b9af01b986f8bc8988e966e7b4daa1bde53dd7d2e9add8a314c7f0f8b9f2e10ae885e0f29b9d0ad5e6f2b183850ac8b7ded6fbbf03cdaccafbb3df03c7a2a690abd70294e7c6ca85b90199e498febbf55f000604ec0127c5d39ceebf15fc83c8f6a30d979bdefa9504b2b3f4fe8704aaff92b8bf02a3ede8938361a4cdb18160aadc89f33aafc883e720b6ef90ab12bc9bffed08abaeeea104d0fdcbbd02e3e4fa8b76cca8d975b7ddfb3cf8d3c714a89bed5c000504ec019890db06e2decf03edd5e901def08d7be8f94aa5af18e1e518000a04ec0185cf02000c04ec01300583030017028e01a0010005028e019d020005871acb02be01ba9aa5ce94d5f567b9a38efda1c13e88e1efb1c7a714d8a0cfe5ed8d0af0d3e9edc6990adea6b895ede10ad0ecd1f7949303d09bf8cf97b303ca8ce887a4cb0296c3fbc98e85019aded2efdd9157000604e10127e591d3cb93168dc2d98da70da1db9beeb104b5f3decfbb04aeb988cd9302a5d69afb8761f288fead60f7b6d0b73ade85b29b20d0d8aa8f12caf6c6a908b280e2cd04d4d5e1b902e680a0ef77aae0a576959f9f3da996fb14b8b2a95c000504e101a1eaff06e890e303f0def501e0a1c97ccbc54ae0c318f5c118000a04e10185cf02000c04e1012f058704f705001502de019c0102000005970208040201320e0101b10a456042023c10080801120505950202210005050105010204040402020405010171018404067e02018120410305070110200505930205220009010109049301831ad102be01bbfeaa86a0ab9f68b7faf5a098833ed4e3ace08eb514f1cbe4a084e70afdfdaa84ba8b0aebb9bb98ece30addef98afaef903d4d4b8d6e8d903cebde988a4a102999988b48bcf019c9c92f2a2f357cbc8e3a5f32895eef593f916a8cbebe0b50db1faa786d304bba8e2acf104b3e4fb99f902a8bdedb9d562e9f9e8c761ee91a1e53ba5fca591018c0006028301dbe5d5c508bca485a704dab0bbeb02e9b6d78d78bcf2af77a5fa9d3df4a3b114d1b6bb13de85c70cb0edbd06f0bce92f0005028301e2b49b7de48f48968d1994831887af0caeb1048fbb048de902bcbd01a7cf4bad2d9b17f92f05832700170283019501000502830105871ad502be698b8fb1d9dc873f86d6849c9dd115829cd6dedf9b0b86dceec9e0ef0af48a9f8ca1e70ae6b5949299c503d7c9cfc3a0a503d1ae8aaee0cd029af8fcc1f9e3019d98c596b5b75891a897bcb728b5ed9bdac516baaeba87d10dbccf899e9704beefd8b4dd04b7a5f1e8c502aaa9f7d7f163b8d2c7fb62bc87b5c13bd597f7fd25aec58c8912ead9aea108c383b5db04de908fcf02ebd6bcc9799ce9c37884f9993ea5c99d14e1eddf13ede0fb0cbadbb907e6d1d503f2dacb01e3e8bf7ec8a348cfc919a887189ac30cb89d0492df048de902beb901a7cf4be92dbf17f92e0587058104e504df04d702bb693f2d23150f09070503011105910101028000083101058f021a010102080401010204010102020201010203380829080a02031011100807012005058d02032900110101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block6 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨599,1,true⟩,⟨607,1,true⟩],615,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 3216 0x4f71ab302be05b9a8a6ba9e9ee702aaecd9cfe8b1e301b3a7cfaff1ead563cef39acdbba13be2c58ffba3c713f69785a98bed0abd8a98e7b9f90aabb3e7fdbfc10a95faab95e7c703bf83b2f7e8d303b991a2d4bfeb028c9bd1e1bee501958190fda2f1650007029e01a8c2c4e4b315a4ddeda9c70ce2ebc1cc9104a0f995eedb0499e1eda6b3029ae68d9fa75ea284b58d5cdebce2db38c7cfb9bb1fb681bcaf11f9b1cd9b088a9dd1ad04bec9ad9902d8df9b8f72f589857186d6a33ad5bf8f13c7958513bf89e70bddf38306c2b1d703db9fa101d6c7a57799b147c2b717ebbd17e1cf0c90ed0485cf03fbe302b6c901a3e549f92caf17db3104f701930017029e01b701000506c401ad010005098b01bd02be05c4aee998f0a29102afcaf69cf9a0f501b693adaafbfa936598fcdefde0a73cdbe4b8fed3b1149ecc92ffc6bb0ad2aacdf8db8f0ac0b0afe8ae870aaacbb1deafb103c68e99fdc98503c0908ff88fad0290bbdcb1df830197afb3a9edd761000602930126f69fbdfba515cff585fdb10cfcdfe9feb704a9cacdffbd04a2a4dcc9a5029fa3e285d15fe1a0d79b5e9accabbd39baad9add1ff5e09d89129de5f4fd089acfccfb04c7d6f1ef02de9ac4a974de96e372ec80b53bccc0a913eeeae313e6cf910bf5d9d506cfcea1680005029301d9fac3798b9748d3c1189beb0c000909830103fbe303000c098301310581030017029301ac010008098301bf02be02b0c495c5fcd0df01b6dc8cf6e4b0b965c1b1ecd49af53cf484a7cc909314a6d6e2c485b10ad6cad8c8fbad0ac4c9a4cac4950aaedbccd3a49303c7c3c898a98f03c1c38c98ec870291a8c4f4ff890197ebedb2e38559000702930185e5a2ffef15d8c6be8e930d81f78bd5a504aba7d99cb704a3fef2e9ef02a096bfe6f36087bff7d15ec09ca0b739d1a6ae972082bffd9b12a589fcf7089df398f104c9bfffcd02dfa6b2fb758ce6a97399ef9f3be4a6fb13f6e2a913eec3b30bfabaff06d2a0e303e1cbd901dad1c979bbc548f0c318a5c178000909830103fbe303000c11c501300583030017029301a9010008098301c302be02b2b6d49883b0b301b7edcc8eb59d8566929c888190913da4c484e789d714b6ec81cd839d0adf8aede9bbe90accfb8e8ef0b10ab6fc82bd8dd703caaea4cde9a303c4a984daa5bb02938295fbbf950198e4e1c4cde1590007028e01a4f0ed898315e9e9aeafd70d8ca5cf838104aee1efd6ab04a7b39fab8302a1fbfba9b760d3feb8bd5f8bbc8aab39ff98d58b209bffbdbf12b3d28ceb08a4bab0dd04cd929b8902e1be909f75ea85b573f5ccf33c93f49f1486d1b55b000508fb0183fdd306d7c5e7070005028e01dbffd57a9ca149aac718b8ed0c000908fb0103fbe303000608fb010611b501300587030017028e01a5010103000702c7018d1ac902be01b9c7eaf1eebff7678bbbb184bffb3deda3d0cfbffd14cf8bf09abfff0aebeb8dda9cc30ad9c5ecb5b2db0ac3acd39bebfd03ceceaf9e89c103c8c1f9bcbbc90295c8cfc59fa7019a9a8fdfadeb54efc38f94d727d3c29c96e11683ddd6e1fd0d9bebb487cb04b3f991ad9904acc1e28ce102a4d494cd9d61c6dc99df5ffcabe9993ac4848fb920c29eddf512c9bea4d908aea594bf04d2cdc4a302e4e1dc9576f5f48774ff99b13cdba895149eb887149688dd0c92a1d106dfbdad03e9c39f01de84e77badab4a81cd18d5ef18cbd50cc6ff0497d503fbe302c1b301a9a14cc32df517db2f058d04eb01ef001a02cf01059902040c040701070103010101016b60260c01010101fd2331101708011a0520000a1194011008ce019f020005811ac902be02b5bc9fcceeafe901b9d7acc7dbe9bf67948ac4a4e5a33df2b9c2c9a39514d0e8c0ede1870aecdf90e695ab0adab8abe3e2833c000808ca01cef585ccdcb903c8e88ecbf6810295dfe9e19def019aa781eef49357f1d0a0eec527d6eac4dfd91685c9b4b5950d9cf8ec9ff304b4a8a48ad104acf0a5a5d902a4ecd0a6b561cef08ce74a000608ca01c8f6baf120c4fad9cd12c49fa1db08aefed1c704d2ff9f8b02e4ffc5ed76ffeccf21000d08ca01e6cf9103001a08ca0191e902001808ca01170293019e010203000504a8010606b701b7ebe3eef5bb01baa1c0d5c2c6bd67bda3f6cfd1e93e8b95c79697bf14d98797dcdd950af189e1c392810adedbd4ed888931000808c201d0adf5ebdbab03ca9ec6f9d8830296cee0a783cd019ae4d1f99eb91b000604980127e6d6f3a58b168eb0a3cdbf0da29cfbe1d904b689d3f5f304aeced8f78b02a5e1cae19f61f5eea0b529000608c201e0a8c6d320d1fa8ae712cbd2d79108b2aaaed504d4ecefa102e68e8fc777afafed21000d08c201eec3b303001a08c2019bbb02000908c2010c0498013001000508c201e901001406b7010808c201cf02be01bbb5e8f19080b9688fd6dba5aaf53ebccdd0b0809314e9c4c5bad5b10af9df82fd8bad0ae7a2a6ffd4952e000808ba01d39fd6a9d98f03cd8bb7d59c870298accdb2cf89019bdff28df38558daf6dfefe32886afd0afef169ffe81fe930dace59ae5a504b9ccb3ccb704b28bc099ef02a7cbbfd6f362c3eac7d14a000608ba018f8cde9720ebf8ed9b12dab9c1fd08b981e8f104d8c88fcd02e8aba2fb788eb6a921000c08ba0113feabf704001a08ba01aedf02000d08ba01a8db4be92dbf188d2f058704f70d0015028d019701000c028d010604a201d502be698f98a9cbea9f3f898ecc93f2f9158384eedbfbd30b8793d3d3cfc70af4c0a7df95ff26000808bd01d7dbf19befed03d1c08d9fdcd5029b83f790dcdb019d9ed0b3facf5894dd8b99cf28b7b5cbc48d16bb9de2ecf90dbd91eec1af04bf85fa95e504b7bbee828d02aab5bec79963bcbfc2b34a000608bd01d7bfdb8525cddfd2dd12ebb6dcc908c3add69304dea7cca702ebe4c7b179a1c2bb21000d08bd01eec3b30cb0edbd06f0bce90b000c08bd01d2b1199483189bbb08000d08bd01a8db02000508bd018d01000608bd01e9010013029f0191010005029f010d06aa01811acb02be02b6bcd393b895eb01baa4b1f2888d8d67bef186bdb1f93e8c90d0d884af14d9b09af2d6e50af19faafefd910adef0f9f6ac990ac49da586ef9503d0b58eaaa9db03caa5d3a7b9b30296d388cccc9d019ae784e3b8c958968becd8bf27e7a5e6afbb168edc8e9aaf0da2b7a28fe904b692b685a304aed7aca1bb02a5e6918a8f61f7b0ae856084aee6d13ae19d828320d2bae4d712cbf7c4a108b2bb80a504d4f68eb102e693d5b777b19cbd7588fda93ce0b1ed14a090cf13eeeae30c93a3c906e085c503ec91a301de97af7bb7d34a87e518d7f7189beb0ca9bb048de90485cf02bbbf01a5fd4b8f2d8917db30058101f50017028b019b010006028b01831acd02be01baeee4e29fa5a767e89bc4e6dbeb3ea4f6f68ab78d14e1d2a7ae92af0af5cbe1ebcdb30ae396868b8acb0ac8b7ded6fbbf03d1eecba3ef9103cbdcd7aeae990297c2ad95c2d7019ba4eeb6cfdb53000604930127f798dec0b11697c6d0f98d0da7ddca95bb04b7f4c3b1e904b0b6bc96b102a6dbbc88ad629ebed88f60aadc89f33af8d8e88920dfbfc88512d3ae82e308b5e88eef04d6e4c19302e7a2daa577e0f3b775b7ddfb3cf8d3c714a89bed5c00050493019890db06e2decf03edd5e901def08d7be8f94aa5af18e1e518000a04930185cf02000a04930117db2f05830500170283019901000502830105871ad102be68baf0c1b9afcf3ed6c3c0ef9cc914f296c0a589c30afea4cfc4edf70aebe09eb4c7af0ad0ecd1f7949303d4e1c596f9fd03cecadfbc97e50299a0f6a7afcb019ca0c1dcfdff58ffde8489b92896fecee29d16a99bd6b6c90db2aa9aa0df04bbb8de8af504b3f4dc809d02a8c69284e962ecdbaca360f7b6d0b73ba7d0b49520f9c98ee112e29affe708bcc2ac8304dac1a6d702e9c0e48178c0a1ab76959f9f3da996fb14b8b2a91486d1b50ca1eaff06e890e303f0def501e0a1c97ccbc54ae0c318f5c118b8ed0cb89d0492df0485cf02beb901a5fd4be92dbf17db2e058704f701e8001502900195010103000c029001058f020005831ad702be69bae783e1d3ad3fa3a49bede59b158be1b3f9f7890b8bdee8bb9aa50af983de82aacd0addef98afaef903d99fcdbeb3b703d3819fabb8ef029bf9aebf85a1019ddfef94e6bd58b9a79f93bd28c898f6dc9716c4c6deb39b0dc2ddd29edd04c0f4c68a9f04b9a7a7b69702abb1a78dfb63e5e2afa961ee91a1e53bf0a1b5ff25ddacf68712f39fa08b08c6f2bec904e0a394c502ecfbbfc379d3eac177a5fa9d3df4a3b114d1b6bb13f6e2a90cb0edbd07e6d1d503f2dacb01e2b49b7de48f48f0c319948318a5c10caeb1048fbb048de902bcbd01a5fd4bad2d9b18972e0583058104eb04df04d702bb693f2d23150f090705030111058e0102028400110101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block7 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨599,1,true⟩,⟨601,1,true⟩,⟨617,1,false⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 3287 0x4f71aad02be05b2b683f4f59f9102a7f2cae8fbb1f501b1c4e08be3d19362d0eea2febba73b96f5aecbf0b113dcfcba99a5bb0aafe9b497fe8f0aabb3e7fdbfc10a898b86d7ccb103bacde6ddaa8503b991a2d4bfeb0289c8a484e6830193c4ccf4b8d7650006029b0125f88592fca51589e6b59ab10cd2d786a9b7049bc7d7b8bd0499e1eda6b3029ae68d9fa75ea284b58d5be991e4bd38c7cfb9bb1fb681bcaf11fabcdcc7088a9dd1ad04bec9ad9902d8df9b8f72f589856ff7d1b53ad5bf8f13c7958513bf89e70bddf38306c2b1d7680005029b01d6c7a57799b147c2b717ebbd17e1cf0c90ed0485cf03fbe302b6c901a4ab49f92caf17bd3104f7270017029b01bf01010300060afb01b702be05bdaec8f98083b702accae8b3eddcf301b4acf1ebf584c56498f891a4c9d13c8efba3fcac971484feb6d48edd0ac4eef7acb9a90ac0b0afe8ae870a9dc1ffd8b09703c1cfd2b9bde303c0908ff88fad028de2fea2bed50195eff0e8bfa1610007029b01c4ffe0adc315b4c6fcd2970cecaacae4c104a48e98f6eb04a2a4dcc9a5029fa3e285d15fe1a0d79b5da3b3aaeb39baad9add1ff5e09d891286dd8dab089acfccfb04c7d6f1ef02de9ac4a974de96e371dad9b33bccc0a913eeeae313e6cf910bf5d9d506cfcea1670005029b01d9fac3798b9748d3c1189beb0c00090af30103fbe303000c0af301310581030017029b01b30100080af301b902be05bfc6d6e09be4a502adc2eea99e98d901b4f4f5b2abdbcf64c0fa8ddfb2f33ca6fcbbb99ec5148cfee9938a970ac989d1ca91fb0ac4c9a4cac4950aa1ccfea5aac503c3839b98dba903c1c38c98ec87028ecedd8ee9ff0196abdeb2f3e3610007029301d4b1efeac915bd8dbe90c50cf1bba5a3c304a5e98cb6c104a3fef2e9ef02a096bfe6f36087bff7d15dc8d3d2c139d1a6ae972082bffd9b128df7fa81089df398f104c9bfffcd02dfa6b2fb758ce6a972888e993be4a6fb13f6e2a913eec3b30bfabaff06d2a0e303dceaaf01dad1c979bbc548f0c318a5c17800090aeb0103fbe303000c0aeb01310583030017029301b1010103000613a701bd02be02afb2fa93ff90a501b684fcbf9989e36590fe86d585b73cd6feeab383a1149cffce91818b0ad1bf8685c39f0accfb8e8ef0b10aa9e2fbbf9fa103c5eaacd796b503c4a984daa5bb0290a69ae7c0d30197a3b9c7dce759000602960126f3968ee4d515ce9ac18da10cfbdcdaa1c704a99ef3b5ed04a7b39fab8302a1fbfba9b760d3feb8bd5e9394a1ed39ff98d58b209bffbdbf129cadd3ad08a4bab0dd04cd929b8902e1be909f75ea85b572e2f7e53c93f49f1486d1b55c00050ae60183fdd306d7c5e7070005029601dbffd57a9ca149aac718b8ed0c00090ae60103fbe303000c0ae601300587030017029601ad01000508d801a70200058d05000604af019b8bf490c3d701b7dd8792bd8f81668983fc85c19d3d9f82b0e9daab14b580e5cdf3b90ade8f94decd950ad9c5ecb5b2db0ab683f7a68eab03ca8586f4ef8703c8c1f9bcbbc90292e9b7acc2d10198d782a6faad540007028601a1acbd9be715e7ee85c8ab0d8b8ee9decd04aeafcdf4ef04acc1e28ce102a4d494cd9d61c6dc99df5f82f598ef3ac4848fb920c29eddf512b1fe99af08aea594bf04d2cdc4a302e4e1dc9576f5f48773eb96973cdba895149eb8875b00050ad60192a1d106dfbdad070005028601de84e77badab4a81cd18d5ef0c00090ad60103fbe302c1b301a9a14cc32df517bd30058d120017028601a601000508d001a1020005931ac902be678189f1b5fd833de785f7a0b1b514cd81fd8ae5e70aeadfa3b7d78b0ae690cadbf5850ac2a4f38cfdb503ce9fe192c7d903ccdaee9ed1d70295acd3f1c4cf019a8acb8697f35484929590a127cfc2ebd2f91681c1ca83b50d9ac0f99bd304b3c0a8b3f104b1d0a4eebf02a7acadf18362b9b9fb815ff2d68ff13b88efc9e70188000604bc01c7cedfb108b88ff8a104d888edbd02e885a88b7881e2d974f3b4c93da2dc8b14b69ed914ade5c30ca0c5cf06e7b4f303e9c39f01e089f97cbeb54ad8d318f2f118e8cb0cd5e1049ccb03fbe302c4ad01a9a14d9d2eab17bd2e059304eb5d001502a901a001000b08d0011108c701811ac302be02b2b4d8d2d1ef9f01b7ecb597fdf5f96691c89bc5fab53da491dda9fcd314b6db9f8dfef10adf828584aeed0adab8abe3e2830ab6f3bacf90d303caabacac8fcf03c8e88ecbf681029380b49abcc90198e3e48edac55782b6e5a4a327a4d0ccf6af15e9d7b8fad30d8c9aeefce504aedea4fef704acf0a5a5d902a4ecd0a6b561cef08ce75f8aee82f73ac8f6baf120c4fad9cd12cc958e9508aefed1c704d2ff9f8b02e4ffc5ed76ffeccf73f4eddf3ce0b1ed14a090cf13e6cf910c93a3c906e085c503ede3cd01de97af7bb7d34a87e518d7f71891e90ca9bb048de90485cf02bbbf01a4ab4b8f2d8917bd30058101f50017029301a50100050cd20105831ac502be02b3af88b9ab97dd01b8b5ebbc80a7eb66baadbde3dd9f3dbccebed5b7f914beefbfc792d30ae3a79882cac70adedbd4ed88890abb88cafcf3f903cbe2b2d698ed03ca9ec6f9d8830293ee9eb3dbdb0199a0e69cddcf5c000606b00127b4a8f58d8d15f2b396b1f90d91b8a784af04b0bdb7d6e504aeced8f78b02a5e1cae19f61f5eea0b55fb0eae2e53ae0a8c6d333000b06b001b2aaaed504d4ecefa102e68e8fc777afafed74a3939d3cf8d3c714a89bed1e000506b0019890db03000906b001def08d7be8f94aa5af18e1e50c000a06b00185cf02bcbd01a4ab4bad2d9b17bd300583110017028e01a301010000059f07000506b001c902be01b9c8d884858bcf678bf8829fa2f33dedc881acaec514cf9880b9ba970aebf1bdff81fb0ae7a2a6ffd4950ac3b2ebd8bac503ced0bfaaaba903cd8bb7d59c870295c9f2e699ff019a9aeab8e3e351000606a80127d3d9c5bac91683ead1a0c50d9bf39793c304b3fbdd86c104b28bc099ef02a7cbbfd6f362c3eac7d15ffce4a2c13b8f8cde9733000b06a801b981e8f104d8c88fcd02e8aba2fb788eb6a974ffde993da996fb14b8b2a91e000506a801a1eaff03000906a801e0a1c97ccbc54ae0c318f5c10c000a06a80185cf02000a06a80117bd2f05870500170286019e01020300070294018d1acf02be6886a7e8f8cbb13eb6fea5aee0b714e7d4e1e4f5bd0af8e0f6f9d5890af48ca29bc6a70acff29ce1e4b703d2f5d2a8c78303d1aee0dec28d029893b1b1f7b5019bd1f0e2ed8158d2f9a8a3c72882e2bdfee3169dfde9c6b70dabcbbfaaa104b999958e8b04b7a6db8e8502aaaaaf87b163b8e582bb60eedac28b3bd5a381bd01840006029c01f8dccc9108c385809b04de91808f02ebd78089799d8083768aced33df1fc8914d0d483149688dd0cb0b2b52b0005029c01f782e901e2abe37ddfb74bb9a119938b18cbd50cc6ff0497d50485cf02c1b301a8db4cc32df5188d2e058d04f72d0016029c010904a2010a049b0199020005831acf02be01bbabf8c486e7ad688a98a5e7ab993eb9a896d7cd8f14e8b887c7ef850af99592dca4b10af4c0a7df95ff0ad0a4f5c5f18f03d387869ee1bb03d1c08d9fdcd502989dea92babd019bd7d7b4f5e957a5979b8ee92884a1b9bf9b169ee7f5a38f0dac8b93958904b9aeb1878304b7bbee828d02aab5bec79963bcbfc2b360f2a8db833bd7bfdb8501900006028601d3cbd8bf08c3add69304dea7cca702ebe4c7b179a1c2bb768f828b3df4a3b114d1b6bb13eec3b30cb0edbd2b0005028601efa8e701e2b49b7de48f48d2b1199483189bbb0caeb1048fbb048de902bcbd01a8db4bad2d9b188d2f05832b001702860198010200000595020005871ad302be68dd88a99d90e53eeb84ff91bda314f981d585e9e10b81f0eccef69d0afd98a6b2fcd30ad8e0899891a303d5faf9c4fcdf03d4b2e290fef10299fcfc8fe4b9019cd3d396fef5550007028901a491ddd7bf16b0c2dedba30db6db9f9d9504bcf3dfdf8704baffdbcbc902aca38dfce5648bd9fef761bfbca3873c8782e5e132000b028901ca92d7d704e28ab0db02ee869d9d7a8289df76ed88ef3ea5c99d14e1eddf1e0005028901badbb9030009028901e3e8bf7ec8a3498c9d19a8870c000a0289018de90200100289018101001502890194010203000902890105871ad502be6986f1fde9c0af3f849198a5d9e91581b0b2e1f3a30b86a3f5f8c0d70b81c9bff0b7f90add82dbf1d5e903d7b6d1fdc09d03d5edead092d3029aedcae4f3ab019d929ba9eadf57ead886e3f528b49cfc90bd16b9bae1b3e90dbc89d485bf04bed8c6d79504bce3e188db02ad9b8484af64b3d6d6e561e6b4a3953c9f80e7a3259e958dcb12e2b8ed9308cdc9a18504e3fe849102ef98b5d77ab2e79d779cc4cd3ebeb9d714ea939d13feabf70cbfd8ab07dce29303f2b39b01e4c3bd7efae9498c9d19b29518aedf0cb89d0492df048fbb02beb901a8db4be92dbf188d2e0587058304e904d904d702bb693f2d23150f09070503011105910101028000110101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNine315Late3Block8 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨599,1,true⟩,⟨601,1,true⟩,⟨613,1,true⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 3657 0x4f71aa902be05adf98d9ccea7ed02a5fd85d5b3ecc101b0b1b6ccebf4a761ff81f1e6ceeb3ae5e7c4a3fc8d13cccd96e1a9af0aa79bc6c2c8b30aa2e9cfd482dd0a898b86d7ccb103b7dec296989103b6a39ac6d69f0287ebf4c0c1d70192ca9687b2db650006029e0125d8c7c089b114f8a7dcbe8d0cc897ead8bb049887f8f2e90496a3cdbcc70298fbb7a2eb5dd3e7e0f95be991e4bd3898d7edaf1f9bf7f5d311ebc9b38b0883c3b49904baecc7d502d6c191b37295db916ff7d1b53ad5bf8f13c7958513aef3ab0bddf38306c2b1d7680005029e01d6c7a57799b147c2b717ebbd17cdf30c90ed0485cf03fbe302b6c901a4ab49f92caf17bd3104f7270017029e01c501000508ed01b90100050d9901b302be05b8e8c887ae8abb02aad1b195b8a98701b3979dc08898d163c5e5dcbdb8ad3bdd89ead8889b13f4adf8f2d8890abc8fcec4b7a50ab7d4e3e4aecb0a9dc1ffd8b09703bedac4ec92b703bd9ca1a1ba99028c838fdabea10194f3c1cedbbd610007029e01a5829f9b9715a2e4e6d69b0ce1d68ab3dd04a0c7ae919f049edfb3c2b1029db5b084ad5f91e5ac8f5da3b3aaeb398ad6b4891fdba1e4851286dd8dab0893e7e2ef04c3f2c59302dbf7f6a573fda7b771dad9b33bccc0a913eeeae313d697ed0bf5d9d506cfcea103dceaaf01d9fac3798b9748d3c1189beb7800090d990103fbe302bbbf01a4ab0900050d9901bd310581040017029e01b8010005029e01b70100050d9901b502be05bafeedb6a7d1b102abc8d3bbecb59501b3dee5a3f49ff363edc6becee7873bf4f78bfc8ad113fca7d9a9ae9b0ac0a6e9deb3ef0abbea9b819de10aa1ccfea5aac503c08cf8ca91a503bece8980b4cb028cee9592f0e30195aefdc3b0b7610007029e01b4a7cbebc515aba49bf4d10ce6e2c3f99704a2a0ebfddd04a0b894dd93029ea7aecb875fb7e4eead5dc8d3d2c139a1bcc29b1fe7f6fa8f128df7fa81089788d2cd04c5da91b902dd82f0ef74abd0a572888e993be4a6fb13f6e2a913de85c70bfabaff06d2a0e3670005029e01dad1c979bbc548f0c318a5c10c00090d910103fbe303000b0d9101bd310583040017029e01b601000506bf01b301000513fd01b902be05bfabb8949adf9d02adb79888d4cdb101b4edf4ebccaeb764bd8882f1c4bb3ca4d1cec48fbd148c9b9a96dabf0ac8d5a092ad830ac49589bafc8d0aa9e2fbbf9fa103c2f1e0868f8103c1b1d8bea9af028ec4a083d5e70196a5f5acdaab61000602930126d2f2a58ca115bca386b1bd0cf0fbb7848b04a5d3e7d6d904a3e9d792d702a08babd8bb6083e3f2e95e9394a1ed39cf88debf2081a1a6a3129cadd3ad089dcab28904c9a9aa8502df98e6837588a28172e2f7e53c93f49f1486d1b55c00050d860183fdd306d7c5e7070005029301dbffd57a9ca149aac718b8ed0c00090d860103fbe303000c0d8601310587030017029301b201020300060d8601bf02be02b09cfefbf0f1db01b6c4cc9790c49d65b4aaa9a5d0c93cec99b2b096df14a488bbbadcf50ad59af1e0a2e10ad0d5af91c9cf0ab683f7a68eab03c788fba08bcb03c5c78fdb98c5029185b0acedad0197d8a98ad999590007028e0180e2aafdab15d5e1a68cdf0d80a0e3d4b904aae0a19c9304a8f3fae2fd02a2e1a7acc960f5e2b9c35f82f598ef3a93bb88f520a7a0e8c112b1fe99af08a7ad81a304cee08ef702e2b9d5e176939ccb73eb96973cdba895149eb8875b00050cfe0192a1d106dfbdad070005028e01de84e77badab4a81cd18d5ef0c00090cfe0103fbe302c1b301a9a10900060cfe0130058d030017028e01ab0100050cfe01a5020005931ac502be01b89ba3c2d4da8366abcccfd9dcd73db3e1969c9e8114bbf5dcdedfab0ae1e0c3ae98bf0add95d4e897910ac2a4f38cfdb503cba096ba889503c9dcc6f887db0293c6c0d684f301998adce8d887570007028601aed2b0eeb515ef9fc5e8810d8fc690a4e704afecdae1cd04adfe9eb3a302a5b7a380d761e7e1809d5ff2d68ff13ad7edb3ab32000604bc01c7cedfb108b18fd0bd04d496f3e902e5dac5bf779e979574f3b4c93da2dc8b14b69ed9149cf3970ca0c5cf06e7b4f32f000602860189f97cbeb54ad8d318f2f118d3ff0cd5e1049ccb03fbe302c4ad01a9a14d9d2eab17f92f0593260017028601a401000504bc01a3020005951ac702be66d3adb1eb8bb13dcbceb7c0a0b714c3efbd95b5bd0ae5f7dec895890ae1ab8c8586a70ac6aff1d9f7e303ccd2ca98878303cb8eaed7828d0294b1c68eb7b50199c698ddad8153beb4be88bd27bdf7ddbee315f7defb86b70d94d2c9eaa104b1c698ce8b04afd6ffce8502a6a9a1c7b1628de0c2bb6097f6b7c73aeed3c1bd25adced1f112cee9cc8708b4b0c09b04d5fec08f02e6e5c08977ccc08375a0e9af3dbac2dd14be969f14a4e0f10ca5a6f906ea87b503e6ad8301e0e0ff7ceee34af5d518fcc718ddc90cdad7049e9d03fbe302c5ab01a9a14dbb2ebd17f92e059504eb01eb001502b601a20100080dc60115098a01ab020005811abf02be05c6a9d4b4ffb58702b0b6b6bba4a98301b6d3edbd95e5b565bce7beb6e3813cf1a4bf87a1e714a5e1bfd7e0cd0ad68d82dc8bd90ad1c78fbecdd70ab6f3bacf90d303c7af80f483f303c5ed8594ef9d02919c9a92b5c50197e580a6d6d156ba9bf0eef7278483de87d315d7c997e7e70d81abf4d7f104ab8ed1c7fb04a9a297ae9502a2f9cedf8160fdefcaab5f8aee82f73a98a9accd01a00006029601bcddffe108a885f48b04cf91c0bf02e2d7a6d9769d8cf373f4eddf3ce0b1ed14a090cf13d697ed0c93a3c906e085c503ede3cd01de97af7bb7d34a87e518d7f717fde50ca9bb048de90485cf02bbbf01a7cf4b8f2d8917f93105815b0017029601aa010005098201a901000506ec01c102be02b1b080dbe8dd8901b79ce6eaa59e9f65e5aaf3f89f833d89ccf8e1dfb514adeefdcb9fe70adaaece81a98b0ad5e6f2b183850abb88cafcf3f903c8e4efab8dd903c7a2a690abd7029289a999eecf0198a1cfe3d9f359000706ec0193cf83d8f915e09dd7b1b50d86c5819dd304acecab89f104aaff92b8bf02a3ede8938361a4cdb1815fb0eae2e53aafc883e732000b06ec01abaeeea104d0fdcbbd02e3e4fa8b76cca8d974a3939d3cf8d3c714a89bed1e000506ec019890db03000906ec01def08d7be8f94aa5af18e1e50c000a06ec0185cf02000f06ec0117029301a801000508fa0105871ac502be02b3a3959cf1c59501b8aed9c4c48ff366b6b1defb97873dba9dec96dad114be89f9b29e9b0ae2f1e4cbe3ef0adea6b895ede10ac3b2ebd8bac503cbd0cc99a1a503ca8ce887a4cb0293e3c7a8e0e301999aeedde0b75c000606e70127b2e5cefbc515f1c6d6c4d10d90f79aa99704b0a7de8ddd04aeb988cd9302a5d69afb8761f288fead5ffce4a2c13ade85b29b33000b06e701b280e2cd04d4d5e1b902e680a0ef77aae0a574ffde993da996fb14b8b2a91e000506e701a1eaff03000906e701e0a1c97ccbc54ae0c318f5c10c000a06e70185cf02000c06e701300587030017028b01a30101000000058d1acb02be01ba89c5cbf2bab167affbffbfcb8d3e839799a693bb14d6b2b38cdbe90aefd6c6bbbc850aeb85e0ed8deb0acff29ce1e4b703cff297bebed703ceaccaf9d9f90296aaf4bf8c81019ad0dd94ea9d5889b1afbe8b27e1c7bfefb7168bc495a1bb0da0c2bffabd04b5c0ead3bf04b3cff9ec9102a8b2e7978d62e6a2b2af60eedac28b3ba3e1b7e90193000602ce01e980c0ed08bbfbd18f04da9a82b302e9a99b8578b8b3d7768aced33df1fc8914d0d4831485aa890cb0b2b52b000502ce01f782e901e2abe37ddfb74bb9a119938b18b7a10cc6ff0497d50485cf02c1b301a7cf4cc32df517f92f058d04f72d001502ce019d010103000504e2010102090103010202030900050301010102023001102d0804040222100f011e0512000d06ca010904aa019d020005831acb02be02b69bbbe190a8ff01ba90bdbaa3b29967b3e9a0b08dd53e85bf93b6bbb314d79586bce9910af08ab6f3e08d0aebb9bb98ece30ad0a4f5c5f18f03d083bcfbf5af03cebde988a4a10296b5a4caace9019ad6befed1e556dcdfbba6e527e3859cf48f168cadc8f9b30da181defc8504b5d5f4fed704b3e4fb99f902a8bdedb9d562e9f9e8c760f2a8db833ba5fca59101980006028e01c48eb5a308bca485a704dab0bbeb02e9b6d78d78bcf2af768f828b3df4a3b114d1b6bb13de85c70cb0edbd2b0005028e01efa8e701e2b49b7de48f48968d1994831887af0caeb1048fbb048de902bcbd01a7cf4bad2d9b17f93005832b0017028e019c010200000599070005029401cf02be01bba4d88ed2cbe5688694c1839bf13eb6f2da9bc3f714e7d0f3b3ebfd0af8def2fbd1c90af48a9f8ca1e70ad8e0899891a303d2f4fbd3f0c303d1ae8aaee0cd029892fdb2a9f5019bd1d3f1a5c151000702940182db8798a3169df9d9a9f70dabc982b2e104b998abbbcb04b7a5f1e8c502aaa9f7d7f163b8d2c7fb61bfbca3873bd597f7fd24ffa284ff12d2efa0a708c383b5db04de908fcf02ebd6bcc9799ce9c376ed88ef3ea5c99d14e1eddf5b0005029401badbb9030009029401e3e8bf7ec8a348cfc919a8870c000a0294018de9020010029401810100150294019801000a0294010597020005871ad102be01bbefbe9dbbf1af68afdbbb84e9d33ecfea89e9a5e514eff8d8cde1f70afd8ea9859adb0af8b7e6f0dfb50add82dbf1d5e903d4afb8acb3c903d2e7f7d09fe7029982eecdebdf019c8fe88ee6c357a1e6d096c12892d8f8eae916a6eaa6d7e50db0f2fdcea304bafbd4c4e104b988ba87cf02aba18a9dd363e0ae89f161e6b4a3953bed8285f727fadc8eaf13f9d681fd08c6b7939105e0ccb3fd02ece7dbdb79cd9ec9779cc4cd3ebeb9d714ea939d13ede0fb0cbfd8ab07dce29303f2b39b01e4c3bd7efae948cfc919b295189ac30cb89d0492df048fbb02beb901a7cf4be92dbf17f92f0587058304e504d904d702bb693f2d23150f09070503011105960102028c00110101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block9 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨599,1,true⟩,⟨601,1,true⟩],615,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block7 (.nil))
      14 1459 0x5811ac502be02b3b3e9dea8d2ad01b8b8d985b1fe9b66bbf8ca8dc68f3dbdc8acbbaa8914bf988ee98e830ae3bcc698c0b70adef0f9f6ac990ab6f3bacf90d303cbe9c28895bd03caa5d3a7b9b30293f2c19ec08b0199a39682dcbf57a6c49fbef927b4f784addd15f2dec9c4890d91d2ac8f9f04b0c68edab504aed7aca1bb02a5e6918a8f61f7b0ae855f8aee82f73ae19d828320d2bae4d712d3f0d5af08b2bb80a504d4f68eb102e693d5b777b19cbd73f4eddf3ce0b1ed14a090cf13eeeae30c93a3c906e085c503ede3cd01de97af7bb7d34a87e518d7f7189beb0ca9bb048de90485cf02bbbf01a4ab4b8f2d8917bd30058101f70017029601a30101000005a1020005831ac702be02b4aecca88cb58701b982ade4edecd166e4eee2d9bcad3dd68fa1cfa49b14c7afe0c58c890ae7e3bd839ba50ae396868b8acb0abb88cafcf3f903cda194abdeb703cbdcd7aeae990294e0d980d2a10199e0b1b99fbd65000604f00127c4d5ede79715fbbdf5f29b0d96f1f9f7dd04b2a5fdfd9f04b0b6bc96b102a6dbbc88ad629ebed88f5fb0eae2e53af8d8e88933000b04f001b5e88eef04d6e4c19302e7a2daa577e0f3b774a3939d3cf8d3c714a89bed1e000504f0019890db03000904f001def08d7be8f94aa5af18e1e50c000a04f00185cf02000c04f001300583030017028e01a0010005028e019d020005871acb02be01ba95d7a3e5c9bd67b6db93f1a8e93e879d8bf798bf14d7df83fd88950af0b1aad8d1810aebe09eb4c7af0ac3b2ebd8bac503d090b8f2f0ab03cecadfbc97e50296bd88c4f6cd019adae8a6a5b957000604e50127e493c0da8b168cfccecebf0da1b195c8d904b5e5dcc2f304b3f4dc809d02a8c69284e962ecdbaca35ffce4a2c13ba7d0b49533000b04e501bcc2ac8304dac1a6d702e9c0e48178c0a1ab74ffde993da996fb14b8b2a91e000504e501a1eaff03000904e501e0a1c97ccbc54ae0c318f5c10c000a04e50185cf02beb901a4ab4be92dbf17bd2f058704f713001502e2019c01020000059702040401010604040110000605b3010805d3013907310804000505a9011a070907010a020301280505950202018e2c0401012e136030201011101f011005059302050026001104de01831ad102be01bbf9d688f8c1f768b5afe8c2f9fb3ed39cd8a895fd14f189c88db1ff0afddac0d0c6c30af983de82aacd0ad0a4f5c5f18f03d4c8eaf097c103d3819fabb8ef0299928cf6c1a7019c98a3d087eb57c9b38b82eb2894efc7e4e116a8858bb7fd0db1cfeda1cb04bb9acf8b9904b9a7a7b69702abb1a78dfb63e5e2afa960f2a8db833bf0a1b5ff018c0006028301dbaaaa8d08c6f2bec904e0a394c502ecfbbfc379d3eac1768f828b3df4a3b114d1b6bb13f6e2a90cb0edbd2b0005028301efa8e701e2b49b7de48f48f0c319948318a5c10caeb1048fbb048de902bcbd01a4ab4bad2d9b17bd2f05832b00170283019501000502830105871ad502be6988c29daa8b9f3f858e91ccb9f91581da85eee8d30b86b9e9b8c8c70b81dfaa86aa890ad8e0899891a303d7bdf8bdc2ed03d5f58e828e83029af1fbbec1db019d94d2e9ebcf588f90e28acf28b4ed88f78d16b9e7a1b3f90dbca4add2af04bee1b9f0e504bcecd0bd8b02ad9fd98f9f64b59ddab561bfbca3873c9ff89cd325adced1f112ea9dd3c908cddaa8d504e487c1a102ef9e8dc77ab4d9ed76ed88ef3ea5c99d14e1eddf1486d1b50cbadbb907dce29303f2b39b01e3e8bf7ec8a349aac719a88718b8ed0cb89d0492df048de902beb901a9a14be92dbf18972e0587058104eb04d904d702bb693f2d23150f09070503011105910101028000094b018f010007080103020203000a55010864018001600907010701030900053501f108072041100c03013005058d0d0012570105890247030102050102020b00050b01061e01020100050501010102030103020109340201012010010202021300080101012908070302010101013e05058702031000110101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block10 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨599,1,true⟩,⟨601,1,true⟩,⟨607,1,true⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 2511 0x5811ab902be05bfafdce39fffa502adb983989fffd901b4ef81f4f9cccf64bdd6b2dffff33ca580d1d399c5148caaf0c6b3970ac8ddbf9fd6fb0ac49da586ef950ab6f3bacf90d303c2f4bfdff2a903c1b4b782a587028ec5f386aaff0196a6eacad0e355cdf3c29ef526d390b7e1c915bcb3e68bc50cf185bda0c304a5d794b5c104a3ed82baef02a08d8cb3f36084aee6d15f8aee82f739cfb5d797019e0006029b01a5cbaa93089dd0e7f104c9acf2cd02df9af7fb7588fda973f4eddf3ce0b1ed14a090cf13bdc4f70c93a3c906e085c503e689cb01de97af7bb7d3479f9d18d7f717dfdf0ca9bb048de90485cf02bbbf01a5fd4b8f2d8917db3105815b0017029b01b1010006029b01831abb02be05c1c8d1a4a18bef02aeb1b58fc5858b01b5b79fefdccfed64e5e7859781d93cbd8acff49acf1494ae9ad1b3c50accf9deffb6f10ac8b7ded6fbbf0abb88cafcf3f903c4a8caaabcfb03c2e7f4f2a995028fb1f9b38afd0196e2ee8e94a963000608cf0126e2c899cadb15c4fdb8f0cf0cf69888c3c904a7b2d896c304a5c7e8dacd02a180949dd960aadc89f35fb0eae2e539e6b79fc533000b08cf01a0f5cdd304cb96d5e702e0a799f175b7ddfb74a3939d3cf8d3c714a89bed1e000508cf019890db06e2decf070005029301def08d7be8f947bbd718e1e50c000a08cf0185cf02000c08cf01310583030017029301af010103000608cf01bf02be02b0a298fe8f8fef01b6c7dbe5a2d6a965b688aa8585a53ced9eccb69ce314a4b4eee7b4a10ad5b29ebef6dd0ad0ecd1f794930ac3b2ebd8bac503c790dfbfd29f03c5cef0d2b1b102918a868ccaf90197daf5959bb559000708cf0181b7dd9cff15d690debae30d80bd9f89d504aae9dfd8c704a8fdb59a8902a2e6a3f1a560f7b6d0b75ffce4a2c13a94bab0a1320006028e01bbc0ed8508a7bf999704ceea9c9b02e2bfdddd76959f9f74ffde993da996fb14b8b2a923000508cf01a1eaff06e890e3070005028e01e0a1c97ccbc547f4cb18f5c10c000a08cf0185cf02000f08cf0117028e01ab010103000704a6018d1ac502be01b8a0b5d5cbe08366aebaa1aa8ad73db5bcc799a08114bcbeed88b5ab0ae286fdde96bf0addbbfee7b9910acff29ce1e4b703cbacff9fb29503c9e9aaa2bddb0293ce9992eaf301998effdfe68753000708c401afdf82d8b515efedd6ea810d8ff580f2e704affcaafbcd04ae8de7f9a302a5bfbbaed761eabeba9d60eedac28b3ad9bf89ab32000604ae01d1b6aff708b1adcabd04d4a7c5e902e5e4c3bf77a1c195768aced33df1fc8914d0d48323000508c401b0b2b5030009028601e2abe37ddfb748c9f919938b0c000a08c40185cf02000c08c4012f058d04f705001a04ae01059f020005931acb02be67a6ec98cf90893dfddac1fca39f14d4c8eba9b6b50aeedbdcfdb6a10aea8babd7de8f0adcb1cdeb8ea903cfc99eff928b03ce83e3f2ca85029692ac998aed019ac38aaab0d95881ceb6a9af27de86a893eb1689cacf999f0d9face2dbf904b58ef69ed304b39e9ad8bd02a898d2ec8962ddc6a48361e0d0e1d53b9ec3e2b526cbb4c6ed13dfc1a0e708bb9bfbe30198000708d30189a9a178ade38b7795bf8d3ebae19714e8f5dd1483c7d50cbef9eb1b000502a801eaf6dd01e4b5fd7ef3a9499fa719b0d518b58d0cd5e1049ccb0485cf02c4ad01a5fd4d9d2eab17db2e059304f72d001502a8019e010203000701010e06b701a5020005831ac502be02b396e888d7e48d01b8a7a4ebcea2bb66b2a2d89da1af3db7e1cec4e0e914bda0c4eca0a30ae2baad96f9d70addef98afaef90ad0a4f5c5f18f03cbbe8f87d39d03c9fab2e58fd30293d8bc9e98ab019994daad9bdf55f08bebcadf27b19af283bd15f0d686bae90d90b3d0d6bf04b0919af29504aea2cefddb02a5cab3e5af61ee91a1e560f2a8db833adbd794a324d0f5b88d12acf2c0b908b1d5cc8504d4bde39102e5f1eed777a5fa9d768f828b3df4a3b114d1b6bb13c5a8e50cb0edbd07dce29303efa8e701e2b49b7de48f47bbd719948317e99d0caeb1048fbb048de902bcbd01a5fd4bad2d9b17db30058301f90017029301a4010203000604a001c902be02b58bb4ae9585c901b9ba85e8bfe9df6783e6e4dcacc33de8d7a2eacdf514cdc7e0f8efa70aeb83fcbedacb0ae6b5949299c50ad8e0899891a303ceabfeea9e9903cce786dbb3970295b3ffa6928f019a8ed4f8dfb3590007049801d0c985b9b916828c919ff50d9aedd7939304b3cf9d86b104b1df9393ff02a7b496a0c362bc87b5c161bfbca3873b8ab7d3a727b7e6e4d313d8e7f18d08b8acc2e1410006028301e88eebcb7884f99976ed88ef3ea5c99d14e1eddf140005049801badbb907e6d1d503f2dacb01e3e8bf7ec8a347f4cb19a88718000a0498018de902000c0498013005870300170283019f010008049801cf02be67fe8cf7bafda13eb287e1a3b1c714e682cb8be5ed0af7f2b3baabf90af39e8de6b9b70ae5b8e6d3c1c103d2d0e6be8ed303d18a84cce8bd0297fda3f288e5019bc5ccea84f149000604980127ffcea2cab3169c9da1b7c70daac4e0ee9104b8eca0a4db04b6f9f9b5b502aa92e9f9a163b0f8d38b62b399cf8d3bd0c8b1ed27e6ceced113f09890cf08c2aef4eb420006029501ebbaa6f97993b7d377fa93853eefc1ff14fac0d5140005049801c9c0b3030009049801e5f6f57fdec148c9f919c68d0c000a0499018de9020010049901810100150295019901000f04990105871acb02be01ba848e9cac879d67acf9d6ede7c93e81afb48ed7df14d5e591afc7f50aefadf5d8a1e10aeadda1b19acf0add82dbf1d5e903cfe4d1f2e0cb03ce9f8b90b3c50296a2e4aba0ad019acc9ba6a09956b4bcbea2b327e0b2f3f2ab168af1cecddf0da090fbfbb904b5b0a9a99304b3bfbfc5fd02a8aa93c3c962e3b196c361e6b4a3953ba283f3f527c8d48e9d13e0d6d1a708bbdbfea3019c0006028301e99ed4e178b4f1cb779cc4cd3ebeb9d714ea939d13d4f0c10cbfd8ab1c0005028301f4a1e101e4c3bd7efae947f4cb19b29517fc990cb89d0492df048fbb02beb901a5fd4be92dbf17db2f05872b00170284019d010005028401058d1ad102be68a7d0d5beade33ecafd99d8ced514eea9ddf2efc70afca1be99c9eb0af7cbaab386a50ae9e0c29dbac303d48b94ddedf903d2c3e3bbd7b70298ed8cb8a8af019c83dc9fa4d3579b85baa5f1288fcaf5e19916a58d96e0d50dafeea7a0b304bacfb7e09104b8dcb08e9f02ab89f3a1e363d8d18ba162dabfeba73be8b0d3c727f7cff8ff13f8909bed08c5e2b0c105d9b1c7a702eccbbaeb79c3e8f978aa878f3f88cffd1582efff13ec9c8b0ccec39907e9fcbb03f782e901e6d2df018091c348c9f919d0a71898d30cc6ff0497d5048fbb02c1b301a5fd4cc32df517db2e058d058304df04d904d702bb693f2d23150f09070503011105970101028100130101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block11 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨599,1,true⟩,⟨601,1,true⟩,⟨607,1,true⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block10 (.nil))
      17 3942 0x5e1020004eb1a9502be09abbef6b6c8a5bd059894de9ea894e9029cd283e8b5e4ad01aae4b5bed3bc9b5ef0d6cdbccc8f38f6e794f1948912fcf7dca5dc8309fda8f9b3d6b709f988eee3b69909ecbe90bcf3ef03a9e2fde6c7bd03a8adcfcbe7b301ffbbb1f0de8b018df6a9f7c2bf3ce9c8ea8a9b24bfabd99fdd14a398a3ae890c958ec8b59f048784edbcb50485a7e29fbb029085a8908f5ad78db08559e4afcee336b4a1d0831e9d84bad7118c94d5f507e2f2c2a504a8dc88b102cbd0ebb76ec5cebd6db9dfeb39aef0d1138fd09b12e7fabd0bbcc9dd06aff08903d3cb9301d1e5fb74c6ef45f7a917a7e316f7b50bf3a903fbe303fa9102b0d501d9cf65c748c52bc317bd3304eb028c001702a601e00100050da301d1020004f71aa102be09c2d5b8e9d588d105a584e6d792e8ad02a294ac80e3bf8101ae8c9ab3d5a5e760dc8ed5cbeaab3a8488e6c78ccd13ac82f7c2aeef0a968ac2a2d7f30a91dff1c5db9d0a84f5f6a9e98b03b283c0e0f2d103b0cad0c1f3df0284b5a6edab970190d6c0a0a69b6f0007029b0199f3a1f3f114d5c084cecd0cb3a6b5fbfb04918ce7a9a9048fabb7be870295a8aebeab5cb88fbfb95bc39584cf37bba2f2ef1ee8859593370005029b0107f697a2d904b3b7cc9502d287e0f370d7f5d16fc9abf73abd9db513bf89e71f00050fc801d985f106bfd8cd03dba59501d5eec776e88b47a4ed17e1cf18000a0fc801fa9102000f0fc80117029b01d001000606d401811aab02be05afe298b196adfb02a6e0f89589cac701b0edaebfec939162a0a8878398ed3af9e4eacedbdb13d3a1ce9a9ec90aaadbe9d4c3e50aa6a8b3ecfa8b0a99a4b5efa08d03b8f3f8c6ebf703b7b891a4a8d90288c5c8aac0e10192fbfdc2a3fd630007029b01e5aef3e4d714ffb6c0a9db0cccbaa6cc9d0499be8ceedf0497d993ecf10299daf3e4ed5df3d1a1cf5cfce9c6e938abe3fac91fa6c5e0c5370006029b0186a0c8af04bcaec4d302d7b5c2e572bcc0f771abd6813bb3edb313e6cf911e00050fcb01f0e2d706ccefdb070006029b01a0b178d98d48b5bb1891e90b000a0fcb01fa9102000f0fcb0117029b01c3010100000005830800060db001f4ef8ffdbbf102a7d6d4999199d501b1b3ffa8d78fb362c7c6dddb88c73b91aab89d859113db8e92df81db0aaeec8b91d9af0aaab6f4a880a10a9daddc96dea703baa483db9de503b8e7d1b8808b0289af9be9f8a30193b6d6c989f75c0006029e0125f4baeac8851587e7e5ef910cd1bea3c2d7049b94e1969d0499af8cdcd3029acbb4ecc75e9991ceed5da1fababb38c2a495db1fb385efcf380006029e0189bc838d04be938ff902d8bed6af72ea9ce571d8f8833bcbca9913eec3b31e00050fce01f5c28506cfc191070005029e01d9f7937989a748d2b1189bbb0c000a0fce01fa9102000f0fce0117029e01c101000504b101bd020005871ab102be05b69a9ccdcbd7dd02a9c28ca1a0b7f101b2c1a0faad87f76396848b8ae7fb3bc0b5d3b9d7fd13eae79be8c7ff0ab78cce8c84c30ab2d3f59e8ccd0aa5c0a8e5dadb03bd849a8481c103bbc6d1dfaeef028b82c2e8e7a70194ac88d6d5eb67000702930192d2d88ee11598cab0f9fd0cdbc69dafcb049ec289e599049cdafebc97029cacb6fbfb5ee492a9a95dec9ca1df38efa4cbff1fcc868de33700060293018ff2f8c904c1dca6c502dad0fdc373c5d4c172b3bc873bfb83e513feabf713d4f0c10bff80e106d4e3fd2a0005029301dba4d779e9db498c9d18aedf0c000a0fcb01fa9102beb901a8db0800090fcb0117029301bc0100060db0018d1ab702be02aca3a0adb7a59b01b49593b4edfcdd648be08f92b7893c8786bca4d49f1482ace9b6f1b50ac3bdb2c3c5a10abeffb6cf9f8f0ab1dc9bdc95a903c194bbc1978b03bfd5929ab585028dbfbda78ded0195dc93eb87d95b0007029601bff6bcb8eb15b1dea1ca9f0cead29492f904a3c686dbd304a1dce98bbd029efdfa93895fd4d3b1835edbcefcd539b2e59db51ff1c6bb8137000602960199c5a8e304c78a88b702ddecb8a174cee88b73bba28d3cc29a97149688dd1e00050fce018d9eeb06dcd89f070005029601dda8fd7afaa949e2ff18cbd50c000a0fce01fa9102c1b301a8db0800090fce0117029601b501000506e101af0100050fce01bd02be02af84b4b9ce92c501b5e985efaef1c36581bc939a86973ccdd7a58fd0c11499f2b7859aeb0acfee96fb85ff0acbaaf880b1d10abdf88ed2cff703c5a4dcfeacd503c3e3d2d5bb9b028ffcb7e5b4b301978c9effb9c7590007028e01ed9aa0e2f515caf2929ac10cf9de8af6a704a8ca83d28d04a6ded3dae302a1cfbdaa9760c594b8dd5fcb81d7cb39f6a5eeeb209786e89f370006028e01a397d8fd04ccb7eaa902e187f2ff75d7fbd574c388933d89b0c914ade5c31e00050fce019bbcf506e4ccc1070005028e01dfada37c8af74ab9e118e8cb0c000a0fce01fa9102c4ad01a8db0800090fce0117028e01ae0100060db801050fce01bf02be01b6afd6d899ede565a8dae9f1f5f13ce59cf2ddf9f714a1defbc9fdfd0ad3feb8b89bc90acfb9b8bbb7e70ac281b4fa8e9103c6d4e892dec303c59392e992cd0290e68ba4ebf50197c6f8869fc152b3cfd290fd26fca697c6a315d3a3b7dff70cfee287ece104aaa0d7f9cb04a8b4cccac502a2bffeb1f160ead4e5fb5ff092cb9d3a8ce689fd20a3c6f7a911cdf59ecb08a6b393db04ce9cb5cf02e29186c97685d7c374f0aa953da18daf14b5d9e501b300050fce01a09ca306e79df703e084c301e084857cbb914ad6d718f29d18000a0fce01fa9102c5ab01a8db08000a0fce01e90100160dc0011f0fce0104f71aa302be09c6cf8ac58a9fa305a79ddb9893f4f702a38cddf888c4b301aed4b8aeb8a98561849fa882ec913a9c92e4e88dd713b486a1cdaf9d0a9aa6e282b7e90a95faab95e7c70a898b86d7ccb103b3b7cbabbda303b1fe8eb1f7ed0285a1ad9a8b95019192c3e3e9e16c0007029e01a9ab83dd8314de89d7b3d70cb8b9819f810492e8ab8aab0491869ddde502969bb6a8915cdebce2db5be991e4bd37d2a4bb9d1ef4e9cbc9370005029e0107f9bc88bb04b5a1afaf02d39482e97186d6a36ff7d1b53ad5bf8f13c795851396d1d10bddf38306c2b1d703dceaaf01d6c7a57799b147c2b717ebbd17b0a90c90ed0485cf03fbe302b6c901a4ab49f92caf17db3204f7570017029e01cd01000506d701c1020005811aad02be05b1ffc6dcf3958102a7db9ea7e89ba501b1b6defea4f6e362c98a8da2deb73b929fd4e1d2a113dbb59ca0c68b0aaf80d1a8b49f0aaacbb1deafb10a9dc1ffd8b09703baaaf0b891b503b8eebb9fbabb0289b3a9eebdd30193b8fae885e7670006029e0125f585fdbfd5158891c5dca10cd1d7a9eac7049b9d8df8ed0499b7b5f883029acfe582b75e9accabbd5da3b3aaeb38c3949a8b1fb3c48ebf380006029e0189cc83dd04be9c828902d8c4819f72ec80b571dad9b33bccc0a913eeeae313bdc4f70bf5d9d506cfcea12a0005029e01d9fac3798b9748d3c1189beb17dfdf0ca9bb048de903fbe302bbbf01a5fd4b8f2d8917db310581270017029e01c001000506cf01bf020005831aaf02be05b4938fb7b9b58302a8d1ab97e1dfef01b1fdcd8ea186a962f0b987f5f5a53ba9ef84e0ace313e3a581cae4a10ab392cdfce6dd0aaedbccd3a4930aa1ccfea5aac503bbdbc4d4a29f03ba9ec49be1b1028a9da998faf90193f3ec9c8bb5670007029b01849895ecff1590c6a8cae30cd6ddb1f9d5049cf4bba8c7049b8e87ca89029bc0d4e1a55ec09ca0b75dc8d3d2c138d9dde0a11fc089b5bd370006029b018ce8e99704c081ac9b02d9cdcddd7399ef9f72888e993be4a6fb13f6e2a913c5a8e50bfabaff06d2a0e32a0005029b01dad1c979bbc548f0c318a5c117e99d0caeb1048fbb03fbe302bcbd01a5fd4bad2d9b17db310583270017029b01be01000508d50105871ab302be05b8baa0ecc5f58702aabdc4f7d4e98301b38ba9ae99a5b563bf96fd9ca3813bd98de4dde1e713f384cc9fa0cd0abbb6c7a5cbd90ab6fc82bd8dd70aa9e2fbbf9fa103bebced8cc3f303bcfed694af9d028bf1a7edf5c50194e9cf8496d1640007029601a2bcc6c7d315a1afeea7e70ce0e9c297f104a0a39687fb049ebbaaee95029da2b49f815f8bbc8aab5e9394a1ed3986f0eccd1fd99483b937000602960193a2b48b04c3cc80bf02dbe0e6d973f5ccf372e2f7e53c93f49f1486d1b513d4f0c10c83fdd306d7c5e72a0005029601dbffd57a9ca149aac718b8ed17fc990cb89d0492df03fbe302beb901a5fd4be92dbf17db310587270017029601b90101000005b30200058d1ab902be02ad9febc7c1b6e101b4dff3de8dd48764b5a3ed95e7cb3c9ffbf4d9f1ad148ad3fc9dfb8f0ac7ecbda2e3930ac3acd39bebfd0ab683f7a68eab03c2cee9e0f6b103c18ef189a3ff028eafa5edadb701969aa3a0a7bb650007029601cff38fcfd115bace96f3ad0ceffbdac59b04a5a99e978904a3bf9fe4a7029ff583bbcb5ffcabe9995f82f598ef39cacdbf8f1ffee3f8b33700060296019cf8e4b904c8fbfef502defdcc9374ff99b173eb96973cdba895149eb88713ec9c8b0c92a1d106dfbdad2a0005029601de84e77badab4a81cd18d5ef1898d30cc6ff0497d503fbe302c1b301a9a14cc32df517db30058d270017029601b2010005029601ad020005931abf02be02b0829297ae84bf01b6b4be8e8282d965abb0dd8fac953ce6ea84d680f314a2a3ac9cd5d10ad4a2b39ffacd0acfdda3facaa30ac2a4f38cfdb503c6e0e6b5a8ef03c59f8bfe98e10290eda3ece5a90197caf7bcb8a55f0006028e0126fda9d8d7cf15d3ecbfbef30cff8df2f2c504aaafa6a69704a8c394dab902a2c7d2d89560ed9bc8875ff2d68ff13a8eaa91d120a4b3edad380006028e01a6cf94e704ceabfdab02e29ab1cd7688e5ef74f3b4c93da2dc8b14b69ed91483c7d50ca0c5cf06e7b4f32a0006028e0189f97cbeb54ad8d318f2f118b58d0cd5e1049ccb03fbe302c4ad01a9a14d9d2eab17db300593260017028e01ac0102000005ab020005951ac102be01b6fbac9dfe929f65d2dfd7e2c3833cfeb9b4d4dbb514aa9391c6f3e70ad8b4aff4ad8b0ad3edbeefbf850ac6aff1d9f7e303c891bad1b9d903c6cf94fabfd70291d7a397a2cf019885e8f0bdf352d5e7fbbce7278cbbf184f915dca1a2adb50d8493fb81d304ac86d3d5f104aa99e6acbf02a3b8c2b7836192ebbd816097f6b7c73aa4f3d7e720b0f994ab11d59cb4f108a9ebfaa104d091a7bd02e3a3fe8b76b6d4d975a0e9af3dbac2dd14be969f148babc30ca5a6f906ea87b503e1cbd901e0e0ff7ceee34af5d518fcc718becb0cdad7049e9d03fbe302c5ab01a9a14dbb2ebd17db2f059504eb04df04d904d702bb693f2d23150f09070503011105aa01020291001f0101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block12 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨599,1,true⟩,⟨601,1,false⟩],603,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block9 (.cons rankNine315Late3Block8 (.cons rankNine315Late3Block11 (.nil))))
      21 4536 0x5e9020004e91a8f02be099ff3d59d81f3f30591dcda81f2eb870299f0efdc9ef78301a990c38492c7b55dfafac9b4fd8138b096ac8697e712e5b28ed7b2cd09f0f894fc95d909ecddadb2a3d709e0a29dc6b9a103a5d2dca9b1f303a49f8f90e19d01fcfeb7b2b7c5018cc69ee390d13c9e8d9899b5249287f4f5d3148a84b2dde70c8682d1d1f1048280f0c5fb0480a5f7d095028db3e4f98159e6cca8ab58f4fcf3ed35f0e0fecd1df7c48db901ae000602a801d9a0928b04a3aea6bf02c8b5b0d96dbcbaf36cb1f9e538e7da9f12f7f3b512e096cf0baeabd306a7fbe72a000502a801cfe1d573b6a145a0c7178aed16edf70beeb303fa9103f6ed02afd701d8f5659d48a72bb117bd3304e929001702a801e801000506e901e7020004eb1a9102be09a3def0d6fecbe90593edcce99bd4e5029ae5ea88c2db9901a9d6d99edb9d8f5ea1f8d8969eb338c7c8b4f3df8512ed9891d19fd709f585808af1bb09f0e8b8f9ccd509e4a893a2ff9303a781d5aea5e903a5cdbdd399c701fde7b39be3bf018d80c78fb7a33cb78c98f38f24a187a8c5891492aeddd1850c8b82b897830483d692dd810481fabefbaf028ea3c8d2b35a8bedc6915999eeffb736878ec3d71e83f9ecdb118c94d5f507dcb8f7b104a591b48d02c9bdd2bb6de9f0e96cdef69f38ffa3ad12ffe18f12e7fabd0bb3878906aacb8501dd0005128501d0b7ef73e69345bda51794b716f7b50f0007128501f6ed0200111285011702a301e601020300061285019d02be09bae295b2eadbad05a0d2fdd590cf9902a0a3c89299b49d01acfbdebe8f9fab608bedb0dde6df39d3f4ea858ab9139bfca3acae930a8dd282e398870a89aafea5c2c909fccbd5cea2bf03af9babcbddad03ade3d4e1ebc30282dd9a93eb9b018fdeb9999f8f690006029e0124fb83dea1cd14c4acdf84b90ca9819fb5ef048dd5dfe7a5048bf5eafecb0293c29eeadf5bebb4f8f55af79bc4f3378d9fe2931ecebca8a7380006029e01efcdd79504afe485e102cfef9d876ffab4ad6eece0fb3a8cda8113aef3ab1396d1d10bcfabcd06baa6b903d89ae101d4bd8b7685bf46e9d917cdf317b0a93e000711fd01f6ed02000b11fd01db3204f7040017029e01d501000506d701c9020005810500060fdf01a7bbd9dcdfef02a4ecabefcca98b01afdacdc2facbed61cee3fac48dd93ac8ef96a8eecf13c2fab28dcfc50aa2929aace2f10a9de2b88a8fbf0a90e9a29cfff903b68688e4a0fb03b4cbbdae85950286ea85a2c6fd01928282f6e0a95c0007029e01c680e0aedb14ee80b5c4cf0cc280a08fc90496808adac304949ccfd6cd0297f191a9d95da5db8df35cafd5fee537fd83bbc51f8cc984d1370005029e0107ffc9d1d304b8d3c9e702d598c5f171ddc1fb70cdcf9d3b82c7c713d697ed13bdc4f70be6f4db06c7b2cf2b0005029e01d7ec8d77f4f947f9af17fde517dfdf0f000711fa01f6ed02bbbf01a7cf08000511fa01db310581040017029e01c80102000005c7020005831aa902be05adb8aec185c9cd02a5e1a69bf08da101b0a0e3ddc3a1c761f5e289a5af8b3ae0a19f96b5ed13cae0b587bccf0aa69f85bbbed30aa1edc3d1b8bd0a94ef97f9c5eb03b7b581e994f103b5f9ebf0bdbf0287d3818bf2f70192bcaba386fb6d0007029b01d58093fe9114f6aae0b7ed0cc78086d4db0497d5acf1c90495f19781e70298e0f5838b5dcafcabd95cd4c88aaf3893b180cf1f98fee3f3370006029b0182e2b6f904bab6d7b502d6a0e7d3728af7f170facbd73b9a90d513de85c713c5a8e50bebd09106ca81ed2a0005029b01d8c2a778a4eb48968d1887af17e99d0f000711f701f6ed02000b11f701db310583040017029b01c601000604b901871aad02be05b1da948fd79d8902a7cb9af4b7d5cd01b1ad9092d4ccfb62c3dea6e7f1ef3b8f85b0f1c4a913daacbafb96e30aaeb8dbd8f6970aaa83dae08ab90a9cfb83b2d1cf03ba92f3f2fcdd03b8d6c8f5ae930289a4f8decaeb0193b0fbfbd49f630006029e0125f2fefb9cfd1586ffb69ea90cd0ffd3deff049afff19fd504999aa5d89b029ac0bcb5ef5e95bee7a55d9eaca1c338c08c8ae31fb1eaa2b7380006029e01899481c504bdfcf2d102d8b1ab9772e5e3dd71d4c4cb3bc9a2f113ede0fb13d4f0c10bf586fd06cfa0a92a0005029e01d9eedb7984cf48cfc9189ac317fc990f000711fa01f6ed02beb901a7cf08000511fa01db310587040017029e01c10100050fdc01bb0200058d0500060dbe018cecc5d1daa302aaaa89f9a3828f01b2ffd2e2aece8963b8d8d38bd6853bd59bcbba9a8313f1dec3e8de810abadf9d8589bd0ab6a4fdb685b30aa98ce4c8a3a503be9fdf81d8bf03bce1d4bcd791028bdfec9aced90194dff580c8955c00070293019ffd968b9f159ffeb6f8830cdfff87aeb5049fffd7e4e7049e97fbd9e9029d8fe7c2855f85a2c0d75e8d82c4a1398394da811fd78bc09d37000602930192deb1b704c3a69bbb02dbca90bd73ee85bf72dbb9f93c8ffe9b1485aa8913ec9c8b0c83999f06d78e832a0005029301dbf1a97a94a549a5e318b7a11898d30f000711ef01f6ed02c1b301a7cf08000511ef01db31058d040017029301ba010203000611ef01b902be02ad88f8fe8eaed101b4d295b288cf9764add2ffafba9b3c9bb1e682efdd148990ccd6a59f0ac785deb19ce30ac2c6a08c80ad0ab59ec5ddf4fb03c2acca90b4a103c0ece084808f028e9adfd6d2c701968eee85bc8b590007029301ccfbb0f9c115b8fdb7d1dd0ceefebafdeb04a4ffbea9f904a395d1dbb7029fdf92ce9b5ff5869a895efbd8e6ff39c69da99f1ffcacde833700060293019ca8e1a904c8cfc4a502dee2f5e374f6a7a173e2afa73cd6d9c5149cf3971483c7d50c91abc106defbdd2a0005029301ddf3f77ba3fb49fbfd18d3ff18b58d0f000711e701f6ed02c4ad01a7cf08000611e701300593030017029301b301000811e701bb02be02adfdf3aab292e701b598abccd1a4f164d4d18e90dbcd3cb2e3eef0b6fb1490f6cfd092a90acb92c9bff8c50ac6d1abd3a9ab0ab9a4bbbabaed03c3dbc395a89703c29b8ec6b8b9028f83dbbffec10196c996b1e2dd51ef9effb9a926dbfae4c8f715c1a7e2c4fb0cf3fea1c2fd04a6d4e0c0ff04a4ea9986d102a0cef6a7cd609aa7b7ef5fa0caf2c939dccaeea92088e2bda511bfa6f1ff089fc1c6cf04cab2d1f302dfeb97c575a3dd97748fabe13ceea2d314a4e0f1148babc30c9686f706e1cafb03dcf69701deca917bd3ed4a98db18ddc918becb01db000711df01f6ed02c5ab01a7cf08000611df0130059504e504df07001302c701b101002711df0104eb1a9b02be09b7a7c0fdc4ca8f059edd87d3fbb7b3029fba95c8c797df01acbcc091f7c1b95fe8dcc2ed87f539beeadba7eb931394f8f3e2ceb10a89f9888ce0ad0a85d3cd89f8c309ecbe90bcf3ef03adfdd884a08f03acc6c4adfdc10281feceb5e089018fa9f2d6e0853db6c3b7bbb924edc287d6ef14bcebe7e9930ca4c0d7f2a5048c95c7fbb7048ab6a581990292ddc1b3f55bc9eb91a759e4afcee336f98d8ab11ec3a3db8d11b7b5e1f907ecdda68704ae97b1cb02cef4b7ad6fd1bd8f6db9dfeb39aef0d1138fd09b12ffe18f0bbcc9dd06aff08903cdb6ab01d1e5fb74c6ef45f7a917a7e31794b70bf3a903fbe303fa9102b0d501d9cf65c748c52bc317bd3304eb02880017029b01d7010005029b0104f71aa702be05abddb5a68483df02a583bbb4efb8bb01afe8bd9fdcbbbd61d6bebca592e93acdbf8ac9bebf13c4bfd8edea950aa2f9fb9dab810a9ec9ece1cdaf0a84f5f6a9e98b03b6a8d3df8eab03b4edf9cb99e50286fee5b988cd01928dc6caafb9640006029b0125c8fc9ab88b14efd39cf4bf0cc2fede92d90496aa9fb0f30494c6d2b29d0298879deee95dad89faa35bc39584cf3881b996951f8f83a8e111e498fdc908809aba8304b980bcd702d5b3be8171e6bfab6fc9abf73abd9db513bf89e713aef3ab0bd985f106bfd8cd680005029b01d5eec776e88b47a4ed17e1cf17cdf30c90ed0485cf03fa9102b6c901a4ab49f92caf17bd3104f7270017029b01c7010006029b01811ab102be05b6c8b0d58b98d902a9d5f0a4bbd3dd01b2cd9095f0cbeb639cd08c93f19f3bc4b087a5c3f913ec9082b796d30ab7e5b0c0bec70ab3acb1ead4890a99a4b5efa08d03bda1e5c094ed03bbe490ce9c83028b94a3a6bfdb0194b5f795b1cf630007029b019597aa898d1599fedebdf90cdcb2b8d8af049ee692f2e5049cfef89b8b029cbfaaf59f5eeab8fcb55cfce9c6e938f388cad31fce92fee71286dd8dab0890b88ad504c282dba102dae883c773cdabed71abd6813bb3edb313e6cf9113d697ed0bf0e2d706ccefdb03dba59501d9a0b178d98d48b5bb1891e917fde50ca9bb048de903fa9102bbbf01a4ab4b8f2d8917bd31058101930017029b01bb01000606cc01831ab302be05b8dde2f88cd08b02aacce1a197d99701b394baadc1b5c163c4a0b5dd9ddd3bdc93b9eb91eb13f486bdf985f90abbfaeeadf5d50ab7c08cb9a29b0a9daddc96dea703bed3cfb9fcc703bd95aee8b689028bfefcbcb1910194f19abdfeed630007029e01a4b6ad99a715a2bad1ffeb0ce1bce4b38d04a0bef6e6af049ed6ffe3a1029db0faa9dd5f90a8e39f5da1fababb3989e5a1f91fdae2f6b5128df7fa810893d7cdff04c3e9c7e302dbf2c4d573fbc1c771d8f8833bcbca9913eec3b313de85c70bf5c28506cfc191670005029e01d9f7937989a748d2b1189bbb1887af0caeb1048fbb03fa9102bcbd01a7cf4bad2d9b17bd310583270017029e01b90101000005b5020005871ab702be05bd88c7be8fbeef02acbac39acfe48b01b4a38edce388ed6493c188eff6d93c8bda9ef6adcf1483f3b4fce4c50ac4a5ea88e3f10abfe7c1d6bebf0aa5c0a8e5dadb03c1b7a3adcbfb03bff7eb9cea95028dd4aee893fd0195e7e18f99a96d0007029301c2f4b3b9db15b3b2b983cf0cebd1bbe8c904a3f0becdc304a2878ef3cd029f949992d95fdc88b0f35dec9ca1df39b79ed0c51ff482e5d1129cadd3ad089a96d4d304c7b7a0e702de87c6f174d7ecfb72b3bc873bfb83e513feabf713ede0fb0bff80e106d4e3fd670005029301dba4d779e9db498c9d18aedf189ac30cb89d0492df03fa9102beb901a8db4be92dbf17f9310587270017029301b40102000000058d1abd02be02af9f9690e3f4b901b5f98da3d5c5ef658ab285cbfc933cd384b6c797a5149bd6e7c2b2b70ad0e6a3d1899b0acca2d1c2a8f50ab1dc9bdc95a903c5cce19b838903c48bc5ebb8a7029094baa9e89f019799cb898183620006028b0126f0d1bceaa915cce693c9a50cfaf0bef8e304a8faeaa8a104a78fa5cc8f02a1e987b09360cdd7e5b15edbcefcd539fbb4d6b72099f2ccbb12b1fe99af08a3f59ed104ccebe6ad02e1a78a9b75e2ae8973bba28d3cc29a97149688dd1485aa890c8d9eeb06dcd89f680005028b01dda8fd7afaa949e2ff18cbd518b7a10cc6ff0497d503fa9102c1b301a8db4cc32df517f930058d270017028b01ad010006028b01931ac302be01b7cf8beac882f16681a382a881cd3d9aaece9880fb14b3ba9a8880a90adda6dd99aec50ad8dde1ae93ab0abdf88ed2cff703c9e29f88ba9703c89fa0ba86b90292d4c5ebbcc10198cbb582e8dd530007028b019eaec69af715e699ee8efb0d8a8fc288fd04ae859682ff04ac97bca4d102a4bdf5cdcd61bfa799ef5fcb81d7cb3abfcadca924ffa284ff12c7cedfb108add3e8cf04d2a0abf302e4c6cdc576ecef9774c388933d89b0c914ade5c3149cf3970c9bbcf506e4ccc1670005028b01dfada37c8af74ab9e118e8cb18d3ff0cd5e1049ccb03fa9102c4ad01a8db4d9d2eab17f92f0593270017028b01a7010005028b0105951ac502be01b896b68298ecc766a8f3abf1ae8b3db29280ddceed14bbb0d5c9efcf0ae1bc9b86e5d30adcf1bbfce1bd0ac281b4fa8e9103cb948982a1f103c9d0bed4a0bf0293bf9f81adf7019986d8abb5fb539bf0f3d0cf27adcdc9ab9115eed5e1d0ed0d8f99ede3db04afddf9f6c904adefc3ece702a5afc5828b61e59780d95ff092cb9d3ad6a7b3cf259e958dcb12cee9cc8708b0f3abf904d48798b502e5d18ed3779b84f174f0aa953da18daf14b5d9e514a4e0f10ca09ca306e79df703e4e3f101e084857cbb914ad6d718f29d18ddc90cdad7049e9d03fa9102c5ab01a8db4dbb2ebd17f92f059504e904e504d904d702bb693f2d23150f09070503011105a50101028800270101000100
      (by decide) ⟨301, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block13 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨599,1,false⟩],601,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block12 (.cons rankNine315Late3Block4 (.cons rankNine315Late3Block6 (.cons rankNine315Late3Block5 (.nil)))))
      21 2381 0x4eb1aa102be09c3aea5a6ea8df905a5b694dcd7b2b502a2a9bfdeca83a901ae98f385c681ff60e3959fc3abe33a88a6acc280d513adb7b9c0d5c70a96e9b99597eb0a85d3cd89f8c309f988eee3b69903b2a3938787f903acc6c4adfdc10284c8a5849eaf0190e186ad82d33e8582dcb7ff259cceb7bb9914d780f492d50cb49a92beb30491b3b0ea91048ab6a581990292ddc1b3f55bc9eb91a75ad78db08536f98d8ab11ec3a3db8d11b7ed85d107ecdda68704ae97b1cb02cef4b7ad6fd1bd8f6ec5cebd39aef0d1138fd09b12ffe18f0bbcc9dd06aff08903d283fd01d1e5fb74c6ef45f7a917a7e31794b70bf3a903fbe303fa9102b0d501d9cf65c748c52bc317db3304eb02890017029b01cf010005029b0104f71aad02be05b2c791999ab7a902a7f9f58ae6e0ed01b1c99386bdd3db62d3a783ccf5cf3b98b18294c6c913ddbb80dc97c30ab08aa6d0c3f70a9ec9ece1cdaf0a91dff1c5db9d03bad8e29aebfd03b4edf9cb99e50289ceee908dcb0193c8a0dea3ff640006029b0125f8fdb9949d158aa99fe0c90cd2ff9386df049bd586acf50494c6d2b29d0298879deee95dad89faa35cb88fbfb93881b996951f8f83a8e111dccfb5e708809aba8304b980bcd702d5b3be8171e6bfab70d7f5d13abd9db513bf89e713aef3ab0bd985f106bfd8cd03d9dadb01d5eec776e88b47a4ed17e1cf17cdf30c90ed0485cf03fa9102b6c901a3e549f92caf17db3104f701940017029b01bf010006029b01811ab702be05bdbff8f6a7d0df02acd2a1c4fed9bb01b4b1addccc82bd649bb5ecaa9de93c90b9f499abbf1485bdfc88b9950ac590acc1fe810ab3acb1ead4890aa6a8b3ecfa8b03c1dae495ffab03bbe490ce9c83028de9d5d9ffcd0195f3cc87aab9630007029b01c5f9fac98b15b58aeee1bf0cecd3a8edd904a49be2f9f3049cfef89b8b029cbfaaf59f5eeab8fcb55df3d1a1cf38f388cad31fce92fee7370006029b0190b88ad504c282dba102dae883c773cdabed72bcc0f73bb3edb313e6cf9113d697ed0bf0e2d706ccefdb03e084c301d9a0b178d98d48b5bb1891e917fde53e00060af80103fa9102bbbf01a7cf4b8f2d8917f9310581120017029b01b301000508ca0105831ab902be05bfd88dd5ddbc9d02adcaaab783beb101b4f9b387b5a5b764c3b8e7d6bfbb3ca8bbd7e78cbd148dbec7f7d9bf0ac9ab948bf0830ab7c08cb9a29b0aaab6f4a880a103c38eb1aed08103bd95aee8b689028ed5b79bfce70196afbb8fc5ab640007029601d5acbaeda115bdd1cbaebd0cf1e493cf8b04a5f6dbefd9049ed6ffe3a1029db0faa9dd5f90a8e39f5e9991ceed3989e5a1f91fdae2f6b537000602960193d7cdff04c3e9c7e302dbf2c4d573fbc1c772ea9ce53bcbca9913eec3b313de85c70bf5c28506cfc1912a0005029601d9f7937989a748d2b1189bbb1887af0f00060ae30103fa9102bcbd01a7cf4bad2d9b17f9310583120017029601b10101000005ad020005871abd02be02afbabc9b8d889d01b689bddd87ebab6593bedeaf82df3cd8bf9f82ceb9149dbfdfd69a930ad1e0e39fd4870abfe7c1d6bebf0ab2d3f59e8ccd03c5f5cbdff1ad03bff7eb9cea950290acfa9ff79b0197a7999ffb8f65000602960126f491bbb5cd15cedf84c8b90cfc85e991ef04a9accddba504a2878ef3cd029f949992d95fdc88b0f35ee492a9a939b79ed0c51ff482e5d13800060296019a96d4d304c7b7a0e702de87c6f174d7ecfb73c5d4c13bfb83e513feabf713ede0fb0bff80e106d4e3fd2a0005029601dba4d779e9db498c9d18aedf189ac30cb89d0492df03fa9102beb901a8db4be92dbf17f9300587270017029601ac01000506c701a70200058d1ac302be02b2a2d6f19bb6ff01b7e1cdddc3d499668bc7d0b3e7d53da0c4c9ebf1b314b5c1c3a3fb910adeb199fdaa8d0acca2d1c2a8f50abeffb6cf9f8f03ca90b3a9e3af03c48bc5ebb8a70292f09ee5eee90198dae6b8cbe55f0007028301a2a8fca28f15e8b39aafb30d8bb8a9b68504aebdb8bcd704a78fa5cc8f02a1e987b09360cdd7e5b15fd4d3b18339fbb4d6b72099f2ccbb370006028301a3f59ed104ccebe6ad02e1a78a9b75e2ae8974cee88b3cc29a97149688dd1485aa890c8d9eeb06dcd89f2a0005028301dda8fd7afaa949e2ff18cbd518b7a10cc6ff0497d503fa9102c1b301a8db4cc32df517f930058d270017028301a601000506b70105931ac902be6783d0c2b8cccb3de8c9f4d594ad14cdc3a6f1dc8f0aeb81d0db80930ad8dde1ae93ab0acbaaf880b1d103ceab9af3d5b103c89fa0ba86b90295b3c3abe6b7019a8eb3d19cbb54869cd093b927d0c0bd8ed1168287b096ad0d9aeae9da9b04b3cea39e8904ac97bca4d102a4bdf5cdcd61bfa799ef60c594b8dd3abfcadca920bfe2b3a511faf5d4ef08add3e8cf04d2a0abf302e4c6cdc576ecef9775d7fbd53d89b0c914ade5c3149cf3970c9bbcf506e4ccc103e4e3f101dfada37c8af74ab9e118e8cb18d3ff0cd5e1049ccb03fa9102c4ad01a8db4d9d2eab17f92e059304e904e504df01ec001102ae019f010103000601011c04ae010591020005811ad502be01bdad9ba797d0cb69998f95e2baff3f8f898d87f09915858384ada5b30b8899a8a9e2a70adef0f9f6ac990adab8abe3e28303d888b88df68d03caa5d3a7b9b3029b9ed4eee0bb019dadbdafa7af59d08398838928bb9eb4b2ad16bdadabaa990dbeb4e6e68f04bfbca2a28504aed7aca1bb02a5e6918a8f61f7b0ae8561cef08ce73ae19d828320d2bae4d712cbf7c4a108b2bb80a504d4f68eb102e693d5b777b19cbd76ffeccf3ce0b1ed14a090cf13eeeae30c93a3c906e085c503ec91a301de97af7bb7d34a87e518d7f7189beb0ca9bb048de90485cf02bbbf01a3e54b8f2d8918972f058101f200170286019001020000058f020005831ad702be69c390e8a7bafd3fa8a3d897d6cb158db6c887f2990b8ccef4c4a0f50ae396868b8acb0adedbd4ed888903d9c4fc96e0a703cbdcd7aeae99029c8fe48dd3b1019deca9b2a08d59f3e8ebaf9b28cbb2efd58716c6aabe84cb0dc3e6a59cad04c1a28cb48f04b0b6bc96b102a6dbbc88ad629ebed88f61f5eea0b53af8d8e88920dfbfc88512d3ae82e308b5e88eef04d6e4c19302e7a2daa577e0f3b777afafed3cf8d3c714a89bed13f6e2a90c9890db06e2decf03edd5e901def08d7be8f94aa5af18e1e518a5c10caeb1048fbb0485cf02bcbd01a8db4bad2d9b18972e058304f704eb04e904d702bb693f2d23150f090705030111058e01020289001b0101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block14 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨613,1,false⟩],615,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 3233 0x5b9020004f71ab302be05b993d781a2cffb02aae3eeb7b3b4c701b3a2a8d4b8b99163cbfa92bbe6ed3be0e2f1bdbddb13f5cbd0bf94c90acaaafdb6f5e30a9e9383ae83d70a95d3eb88b1db03c3b8ff92a7a103b4dbd6ba819d028eeeffbe97c70196bdd5868d8b680006029e0126d8fff6ccc115bfd5a5b8dd0cf2fffceeeb04a6aad4a4f90494b0aef095029ae68d9fa75ea284b58d5dd3e7e0f938c7cfb9bb1fb681bcaf11f8edd59f088a9dd1ad04bec9ad9902d8df9b8f72f589857295db913ad5bf8f13c7958513bf89e70bddf38306c2b1d703d6bdf701d6c7a57799b147c2b717ebbd17e1cf0c90ed0485cf03fbe302b6c901a29349f92caf17953104f701940017029e01b8010005029e01ad010005099801bd02be05c499eff5dd989d02afc1f98df18ab101b68dfbeeddb9b76595fdd9fb83bb3cd9fecfc9e8bd149dffc598cdbf0adfe6a4c4fcf50ab2f4d99c8ca10aaaa4a3c494bd03cacce1c1d4a703bbd1c8b4848b029394bac0ffb10198eef5eb9c8d610007029601a7bf9bc98715eba38fa8cb0d8d958998ad04af8783888f049ce8a7c0d3029fa3e285d15fe1a0d79b5f91e5ac8f39baad9add1ff5e09d89129da0f399089acfccfb04c7d6f1ef02de9ac4a974de96e373fda7b73bccc0a913eeeae313e6cf910bf5d9d506cfcea103e4e3f101d9fac3798b9748d3c1189beb78000909900103fbe303000c099001310581030017029601ac010005099001ab010005099001bf02be02b0bb94ebfdb59301b6d6d9a79886a565beb1ced4bcb13cf29de2b2d7b714a689f690f2bd0ae48bdfc7e4df0ab7889dcbdae30aaeb4aee9dbb703cc83f597f6f503bd82df999ea1029482acdb94930199abfcb2d2a7590007029301b798d6959515f3ffbe8be10d92b2f2878704b0e6a682ad049ec0a683f902a096bfe6f36087bff7d15fb7e4eead39d1a6ae972082bffd9b12a8af83bb089df398f104c9bfffcd02dfa6b2fb758ce6a974abd0a53be4a6fb13f6e2a913eec3b30bfabaff06d2a0e303e6ad8301dad1c979bbc548f0c318a5c178000909900103fbe303000c11d501300583030017029301aa010008099001c302be02b2adcca8968ad701b7e894988da081668f99b887ae9d3da2dc8884b5ab14b69ed881bcb90aecd6d5cdb4b30abfafa6aaf7e70ab6d4c5b4e9ab03cef29cc4bc9103bfe58ce3d2cd0295de918fbdd7019aa689c1bedb590006028b0127d6cbcbadb11685b89bd28d0d9ceec3e4bb04b4a4ebf6e904a1f0a38ac502a1fbfba9b760d3feb8bd6083e3f2e939ff98d58b209bffbdbf12b38cb8af08a4bab0dd04cd929b8902e1be909f75ea85b57588a2813c93f49f1486d1b55c000509880183fdd306d7c5e7070005028b01dbffd57a9ca149aac718b8ed0c000909880103fbe303000c11cd01300587030017028b01a50100060fc2018d1ac902be01b9c2acc1bd86cb6788b59693d8ff3debb9c0bf829914cebdeaeaabb30af9c786d5ebf10acbe9f3b9e3ad0ac384e7a5be9903d397d7c7a3fb03c3f8d193a18f0298a7e7ddfbfd019bdd9d97e1a954ed81ef84ab2885d7fb91db169fcda7fbcf0dacc7feb0c904b9c2d4e5c304a6f89ed4b702a4d494cd9d61c6dc99df60f5e2b9c33ac4848fb920c29eddf512c8f7fdc508aea594bf04d2cdc4a302e4e1dc9576f5f48776939ccb3cdba895149eb887149688dd0c92a1d106dfbdad03e9c39f01de84e77badab4a81cd18d5ef18cbd50cc6ff0497d503fbe302c1b301a9a14cc32df517f92f058d04eb01ef001502dc019f0101000005990209080404080404010102041300050301020101013d0301b50404020139064101911008080c0201012605021b000a01010f08d0019f01000508d001c902be02b5b38c9aad969501b9d1eddccea6f367918488e4b2873df0cf9eefb7d114d09ab4fabd9b0afabc9cc7fbe90accdba081fbc536000808d001d3bedeeda9a303c49eb5aba9970298bf9fa7ff95019bea9fcf8de157ef83cba3c1288984bcc98316a1bbafefd70dadd6e9c38104b9f2a396ab04a7a6a699ff02a4ecd0a6b561cef08ce74a000608d001c8f6baf120c4fad9cd12acbddcad08aefed1c704d2ff9f8b02e4ffc5ed76ffeccf21000d08d001e6cf9103001a08d00191e902001808d001170296019e010203000706ba018301000606ba01aed4ddc3f0bf01ba9bffd1dbf6d967ba9c9f96d0953e89aac5f3fcf314d8b8ecd1a9d10afeecab83d9bb0ad0f98bacc0cf31000808c501d4f9b9819de903c5d383e495c50299afa29aabbf019ca8bdd5dfa31b00070498019984f1bd8916aaadb0e9850db381d0bf8304bbd5f0958104a982bcd7fd02a5e1cae19f61f5eea0b528000608c501e0a8c6d320d1fa8ae7090006028b01b2aaaed504d4ecefa102e68e8fc777afafed12000d08c501eec3b303001a08c5019bbb02000908c5010c0498013001000508c501e901001606ba010608c501cf02be01bbb0a3bbf796a5688ccccbfb8cb13ebae193fd87b714e8f5dbff82bd0b87ccc7fb94df0ad9b4e281cae32e000808c501d7eeeda986f503c8bca0d5eea1029b8fa7ff8493019da4f9e382a758d8a6fbdac728b985dba59516bc91b2dbe10dbdd79eb78704bf9d8a92ad04acbae9d3f902a7cbbfd6f362c3eac7d14a000608c5018f8cde9720ebf8ed9b12d5e8b28708b981e8f104d8c88fcd02e8aba2fb788eb6a921000c08c50113feabf704001a08c501aedf02000d08c501a8db4be92dbf188d08000508c50115028d019701001208c501d502be698c8ab7cde0d33f879fee9586e51582b5a4dcacf70b959294cafadd0ae6c1e6e7eae926000808c501dcb0dc98fe9f03cceba2a2cea3029dea848efef9019ee5c9b2ffb558928fb0e0c328eac9ddc8ff16d7d3d0b6e30dce98c9edd504c4ddc3a4c704b1e4a4f3ab02aab5bec79963bcbfc2b34a000608c501d7bfdb8525ccd1a5f912fbd898f108c3add69304dea7cca702ebe4c7b179a1c2bb21000d08c501eec3b303001408c501d2b1199483189bbb08000d08c501a8db02000508c5018d01000608c501e901001302a2019101010004000e06b7019d020005811acb02be02b6b3bbfaf3edaf01ba9ef0e3abf4e967bbe9a8fbf9e53e8aa5cbe3fca314d8e1eecbfee10aff828fe5b9eb0ad18e958fefbf0ac3f5b5e693d103d580daccbdf903c5da8785a5950299b3cffad8af019caaf3c494d35893be8d89f32899d4c8b19916aad9d2f0d50db39c9890b304bbdeddb09104a98b84f6cd02a5e6918a8f61f7b0ae8560fdefcaab3ae19d828320d2bae4d712b48c90f708b2bb80a504d4f68eb102e693d5b777b19cbd769d8cf33ce0b1ed14a090cf13eeeae30c93a3c906e085c503e79aa501de97af7bb7d34a87e518d7f7189beb0ca9bb048de90485cf02bbbf01a7cf4b8f2d8917f930058101f90017028b019c010203000604a001cd02be01bae9a1b9f5c4bb67e592caebfbaf3ea38b93a796e914e183dbe2b2a30b83b486d3ffc10ad5ade1a2d8bd0ac88fdfc090f303d6bc829bffeb03c78fa0b69dbf029aa481aab38d019ce9abb3fff9510007049801a9dbcf99cb16b3cfabffff0db8c99ab39904bdc388e6b304aae7f6e1e702a6dbbc88ad629ebed88f61a4cdb1813af8d8e88920dfbfc885370006028b01b5e88eef04d6e4c19302e7a2daa577e0f3b776cca8d93cf8d3c714a89bed1e00050498019890db06e2decf070005049801def08d7be8f94aa5af18e1e50c000a04980185cf02000a04980117f92f0583050017028b0199010005028b0105871ad102be01bbfe82e788e3df68b7e58ecbfec33ed4d6a2adcbf514f1c7b68f99a70b8c97f4b18aed0addecf9c8aab90ad0c4b2f48bb703d9b2d1bb83cf03c9f9d3988e93029c84e489e8c9019de69b93d6c558fd8d94cba528c9e9dceaaf16c5bade9ed30dc3a39ef8e504c18bdfd2f704aea1dab89b02a8c69284e962ecdbaca361f288fead3ba7d0b49520f9c98ee112ddc7f9e508bcc2ac8304dac1a6d702e9c0e48178c0a1ab77aae0a53da996fb14b8b2a91486d1b50ca1eaff06e890e303efe3ef01e0a1c97ccbc54ae0c318f5c118b8ed0cb89d0492df0485cf02beb901a9a14be92dbf17f92f058704f701f00015028d019501000f028d0105831ad702be69b7d7ecd896893fa1b4dae88d9f158b91c8f884b50b99e390a5ee870aeaffb697d6eb0addc6c88892e503ddf6b08ccfad03ceaabcdd9cf9029ee0d087c99b019fa7bad9c58f58b6d8ba9fd928fbc2a5d3cd16e188b1aeb90dd3ebb79bef04c6cebd89a504b3cdb0b79102abb1a78dfb63e5e2afa962e9f9e8c73bf0a1b5ff25dc9e8e9b1383c7bc8308c6f2bec904e0a394c502ecfbbfc379d3eac178bcf2af3df4a3b114d1b6bb13f6e2a90cb0edbd06f0bce903e8dcef01e2b49b7de48f48f0c319948318a5c10caeb1048fbb048de902bcbd01a7cf4bad2d9b18972e0583058104eb04e504d102bb693f2d23150f090705030111058f0101028000110101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block15 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨607,1,true⟩,⟨617,1,false⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 3312 0x5c1020004f71aad02be05b2aa9fd4aecdc102a7edc4b6b8c5e501b1c1dca0d590a362cf96e7bdc1f73b95f48af1dae113dcd1aea5f3cb0abd8a98e7b9f90a9e9383ae83d70a88f586cff6e103bf83b2f7e8d303b4dbd6ba819d028c9bd1e1bee501958190fda2f1680007029e01a8c2c4e4b315a4ddeda9c70ce2ebc1cc9104a0f995eedb0494b0aef095029ae68d9fa75ea284b58d5cdebce2db38c7cfb9bb1fb681bcaf11e2b084ed088a9dd1ad04bec9ad9902d8df9b8f72f589857186d6a33ad5bf8f13c7958513bf89e70bddf38306c2b1d703d6bdf701d6c7a57799b147c2b717ebbd17e1cf0c90ed0485cf03fbe302b6c901a29349f92caf17db3104f701930017029e01c001000508e201b5020005811ab702be05bda2cce4f5908702acc5d7e28dd08301b4a9e7ee8896b564979da0d9f0813c8df7fa82dce71484d2d3abc9cd0ad2aacdf8db8f0ab2f4d99c8ca10a9dabd380a0e703c68e99fdc98503bbd1c8b4848b0290bbdcb1df830197afb3a9edd7670006029b0126f69fbdfba515cff585fdb10cfcdfe9feb704a9cacdffbd049ce8a7c0d3029fa3e285d15fe1a0d79b5e9accabbd39baad9add1ff5e09d89380006029b019acfccfb04c7d6f1ef02de9ac4a974de96e372ec80b53bccc0a913eeeae313e6cf910bf5d9d506cfcea12a0005029b01d9fac3798b9748d3c1189beb0c00090af30103fbe303000c0af301310581030017029b01b401020300060af301b902be05bfbad5e89cea9502adbddbd19ed28901b4f1ea9792b19f64bf9ec5dfc6833ca5f8dd8690b5148cd2f4acdae70ad6cad8c8fbad0ab7889dcbdae30aa1b6c8d6dcb503c7c3c898a98f03bd82df999ea10291a8c4f4ff890197ebedb2e38561000702930185e5a2ffef15d8c6be8e930d81f78bd5a504aba7d99cb7049ec0a683f902a096bfe6f36087bff7d15ec09ca0b739d1a6ae972082bffd9b1291b5f081089df398f104c9bfffcd02dfa6b2fb758ce6a97399ef9f3be4a6fb13f6e2a913eec3b30bfabaff06d2a0e303e1cbd901dad1c979bbc548f0c318a5c17800090aeb0103fbe303000c0aeb01310583030017029301b10100080aeb01bd02be02afade3afc0d69501b681eee9a6e6f3658fa18feaf2873cd5faa38cf7d1149cd3b6aefd9b0adf8aede9bbe90abfafa6aaf7e70aa9ccb483d3d103caaea4cde9a303bfe58ce3d2cd02938295fbbf950198e4e1c4cde1590007029601a4f0ed898315e9e9aeafd70d8ca5cf838104aee1efd6ab04a1f0a38ac502a1fbfba9b760d3feb8bd5f8bbc8aab39ff98d58b209bffbdbf129c85ec9d08a4bab0dd04cd929b8902e1be909f75ea85b573f5ccf33c93f49f1486d1b55b00050ae30183fdd306d7c5e7070005029601dbffd57a9ca149aac718b8ed0c00090ae30103fbe303000c0ae301300587030017029601ad0100050ae301a70200058d05000604af0195eefcf3dca701b7d9f5e4c5b7b16687a4fefbf48d3d9dfccc9792bb14b4d499b2b0e90aebeb8dda9cc30acbe9f3b9e3ad0ab5ed958786bb03ceceaf9e89c103c3f8d193a18f0295c8cfc59fa7019a9a8fdfadeb54000602860127d3c29c96e11683ddd6e1fd0d9bebb487cb04b3f991ad9904a6f89ed4b702a4d494cd9d61c6dc99df5ffcabe9993ac4848fb920c29eddf512b1d682ff08aea594bf04d2cdc4a302e4e1dc9576f5f48774ff99b13cdba895149eb8875c00050ad30192a1d106dfbdad070005028601de84e77badab4a81cd18d5ef0c00090ad30103fbe302c1b301a9a14cc32df517db30058d120017028601a60100050cef01a1020005931ac902be66ffa8ee8cf6933de5fef5a1ada514ccd4fcb5e4b70af8cbadcafd9d0ad8a4c0c8cef30ac28df68ab9a503d2eeb9eea9df03c88c95c2efd102988f898effb9019bcfbdfa8df55482dacbf4d1288293cba4bf169dd1ff94a30dabb1998c9504b990b3848704ac809a9ea902a7acadf18362b9b9fb8160ed9bc8873b88efc9e725acfd84a112c7a699e108b88ff8a104d888edbd02e885a88b7881e2d97688e5ef3da2dc8b14b69ed914ade5c30ca0c5cf06e7b4f303e9c39f01e089f97cbeb54ad8d318f2f118e8cb0cd5e1049ccb03fbe302c4ad01a9a14d9d2eab17db2e059304eb01eb001502a901a001000b08cd011108c401811ac302be02b2afbba3bef2ef01b7e9a3c8bfaba9668fe98beaa6a53da38bedbfe3e314b6aecf95a1a10aecdf90e695ab0accdba081fbc50ab6dcd6bcb7e303cef585ccdcb903c49eb5aba9970295dfe9e19def019aa781eef4935780f8d8f9b327d6eac4dfd91685c9b4b5950d9cf8ec9ff304b4a8a48ad104a7a6a699ff02a4ecd0a6b561cef08ce76084aee6d13ac8f6baf120c4fad9cd01990006029301aefed1c704d2ff9f8b02e4ffc5ed76ffeccf7588fda93ce0b1ed14a090cf13e6cf910c93a3c906e085c52a000602930197af7bb7d34a87e518d7f71891e90ca9bb048de90485cf02bbbf01a5fd4b8f2d8917db300581260017029301a5010006029301831ac502be02b3a9e8feee82cd01b8b2d8cc8ee7fb66b8cdd4fa80ef3dbbc899afcda914bec2dde599e30af189e1c392810ad0f98bacc0cf0abaf1ddddc9a903d0adf5ebdbab03c5d383e495c50296cee0a783cd019ae4d1f99eb95b000606ad0127e6d6f3a58b168eb0a3cdbf0da29cfbe1d904b689d3f5f304a982bcd7fd02a5e1cae19f61f5eea0b560aadc89f33ae0a8c6d320d1fa8ae712beb6a6a508b2aaaed504d4ecefa102e68e8fc777afafed75b7ddfb3cf8d3c714a89bed5c000506ad019890db06e2decf03eaf6dd01def08d7be8f94aa5af18e1e518000a06ad0185cf02bcbd01a5fd4bad2d9b17db300583110017028b01a3010100000005871ac902be01b9c5c2d3ade19f678a96e799b6833decc0f18fa0b514ceeafb858ae70af9df82fd8bad0ad9b4e281cae30ac39bec9fecb503d39fd6a9d98f03c8bca0d5eea10298accdb2cf89019bdff28df3855a000706a80186afd0afef169ffe81fe930dace59ae5a504b9ccb3ccb704acbae9d3f902a7cbbfd6f362c3eac7d160f7b6d0b73b8f8cde97320006028601c2bbc0bb08b981e8f104d8c88fcd02e8aba2fb788eb6a976959f9f3da996fb14b8b2a923000506a801a1eaff030005028601ebe28301e0a1c97ccbc54ae0c318f5c110000a06a80185cf02000a06a80117db2f05870500170286019f01010300070294018d1acf02be6884c4c2c8c5e13eb5f5f4dedd8714e7a7a6f4f4ad0b86def59481af0ae68ea4819a810acfdb8283a18703d7caa786d5e503ccda8c80b3ab029af9b18480a3019d98e2acf1f758d1b7d4b69728b5f4dc808516bab2cfc7910dbcd1c9aad704bef0c38e9d04b1cfad8df302aaaaaf87b163b8e582bb61eabeba9d3bd5a381bd01840006029c01d8b9a4c908c385809b04de91808f02ebd78089799d808377a1c1953df1fc8914d0d483149688dd0cb0b2b52b0005029c01f381fb01e2abe37ddfb74bb9a119938b18cbd50cc6ff0497d50485cf02c1b301a8db4cc32df5188d2e058d04f72d0016029c010a04a20109049a0199020005831acf02be01bba8dfa2f6c09d6888b4f6fadcc93eb89fe0fceadf14e88acafef8f50b8793d3d3cfc70ae6c1e6e7eae90ad08dd9f8cedf03d7dbf19befed03cceba2a2cea3029b83f790dcdb019d9ed0b3facf57a3d8c2ee9928b7b5cbc48d16bb9de2ecf90dbd91eec1af04bf85fa95e504b1e4a4f3ab02aab5bec79963bcbfc2b361ee91a1e53bd7bfdb8501900006028601ebb6dcc908c3add69304dea7cca702ebe4c7b179a1c2bb77a5fa9d3df4a3b114d1b6bb13eec3b30cb0edbd2b0009028601e2b49b7de48f48d2b1199483189bbb0caeb1048fbb048de902bcbd01a8db4bad2d9b188d2f058327001702860198010200000595070005028c01d302be68dba3c5aaeed53ee9fbdce6c2b314f8d3f4a296910b8ffabfa2e2fb0aef8ed3df8ff50ad8c8db8cd6b303dad3bfe0f6a903cfda9bf585a7029ce5a6a0c6ff019e9beacafce3490007028c01d7cecde5c916cd8f9cffc50dc7efc4ccc304c2cfec99c104b5a3cf918f02aca38dfce5648bd9fef762bc87b5c13c8782e5e1259dc3e1db12fab6eed508ca92d7d704e28ab0db02ee869d9d7a8289df7884f9993ea5c99d14e1eddf5b0005028c01badbb907dcd1a303f2dacb01e3e8bf7ec8a3498c9d19a88718000a028c018de9020010028c0181010015028c019401000a028c010593020005871ad502be69858cbec7f9ff3f8387bf91c999158182bfdb98b30b94b39890daf10af3ba9dd89ddf0adceba4bc859903dc918885c8fb03d193b4c889f5029dd784e9defd019edb82d798a957e99896d7e528e7eeb3d6db16d692d5cccf0dcda4e6c7c904c4b6f7c2c304b785b09dad02ad9b8484af64b3d6d6e562e3b196c33c9f80e7a327d7c8d3a3148aaaf7e108cdc9a18505e5a6fe9102ef98b5d77ab2e79d78b4f1cb3ebeb9d714ea939d13feabf70cbfd8ab07ecf68503f7b08d01e4c3bd7efae9498c9d19b29518aedf0cb89d0492df048fbb02beb901a8db4be92dbf188d2e0587058304e904df04d102bb693f2d23150f09070503011105920102028400110101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNine315Late3Block16 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨607,1,true⟩,⟨613,1,true⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 3632 0x4f71aa902be05adedb2dfd298dd02a5f883bba39cf101b0aeb5a3c8aaf761fdabe98bdefb3ae4e78bedb8fd13cca2aecf92ff0ab4b1ab8e99b50a95d3eb88b1db0a88f586cff6e103bc90b984dde703b1f1a3d890c9028abd88cfd1f1019485bdd6f4cd650007029b0188dcd4c2c7159388e7ec8b0cd89ef1c0ed049db4fb95cf0490f6cb99e10298fbb7a2eb5dd3e7e0f95cdebce2db3898d7edaf1f9bf7f5d311e2b084ed0883c3b49904baecc7d502d6c191b37295db917186d6a33ad5bf8f13c7958513aef3ab0bddf38306c2b1d703dcf69701d6c7a57799b147c2b717ebbd17cdf30c90ed0485cf03fbe302b6c901a29349f92caf17db3104f701930017029b01c501000608ea01811ab302be05b8dcd5ead8c8cb02aacca4e4cac3d701b3949689938f8163c48ca1c3c19d3bdc87addbdaab13f482b9f3f3b90ac9c08ee4d1b30aaaa4a3c494bd0a9dabd380a0e703c395afcc9b9103b8e1b6c1b1bf028ed9cfe0f6d70196b1e599b3db630007029e01d5f98decb115bdfc95f58d0cf1fdd9f9bb04a5ff9dfde90499a7c3d5e7029db5b084ad5f91e5ac8f5e9accabbd398ad6b4891fdba1e4851286b5d5bb0893e7e2ef04c3f2c59302dbf7f6a573fda7b772ec80b53bccc0a913eeeae313d697ed0bf5d9d506cfcea103e1cbd901d9fac3798b9748d3c1189beb7800090d930103fbe303000b0d9301db310581040017029e01b901000513c701b70100050d9301b502be05baf2f6b9d9ebe102abc3c586b8e58501b3dbdcd0d5a38363ebecace8a1d73bf3f49af1e18113fbfc88fba0ab0acddcd5f5f6990aaeb4aee9dbb70aa1b6c8d6dcb503c4c9c7a7a7b303ba91baa39ebd028fc5ddfdfe850196eded8d8d91610006029e0126e5b1ffdb9315c6c6b8dda70cf790d59eb104a7daf1dfbb049afe8efbb5029ea7aecb875fb7e4eead5ec09ca0b739a1bcc29b1fe7f6fa8f128dd0b2b1089788d2cd04c5da91b902dd82f0ef74abd0a57399ef9f3be4a6fb13f6e2a913de85c70bfabaff06d2a0e3680005029e01dad1c979bbc548f0c318a5c10c00090d8b0103fbe303000b0d8b01db310583040017029e01b60100050af501b301000513e801b902be05bf9fb7d7dcb28d02adb285ca95a7e101b4eae9dfd9cb8764bbacc3b1e2cb3ca3cdf59deead148befa789fa8f0ad695e498bfe50ab6d4c5b4e9ab0aa9ccb483d3d103c7b1f6ddbff703bcf1c1e6f8b902919dfab88ce10197e5fcf4bffd61000702930184a3e3b8d715d7dafeaddb0d81b6cbe89d04ab9299a2df049eaba5c6d102a08babd8bb6083e3f2e95f8bbc8aab39cf88debf2081a1a6a3129c85ec9d089dcab28904c9a9aa8502df98e6837588a28173f5ccf33c93f49f1486d1b55b00050d800183fdd306d7c5e7070005029301dbffd57a9ca149aac718b8ed0c00090d800103fbe303000c0d8001310587030017029301b201020300060d8001bf02be02b097e6afe08beb01b6c1bdb6a0878d65b2cce5a083f93ceb94bce082af14a3dc94a080e50ae2ebb9ccae970ac384e7a5be990ab5ed958786bb03cbcebdeee4dd03c181cd8cbfb30293e2a58fa2eb01999a94cfcc9f590007028b01b2ceb984fd15f1b9e6e6a90d90efbdd6ff04b0a594c7d504a3af87b7bb02a2e1a7acc960f5e2b9c35ffcabe9993a93bb88f520a7a0e8c112b1d682ff08a7ad81a304cee08ef702e2b9d5e176939ccb74ff99b13cdba895149eb8875b00050cf80192a1d106dfbdad070005028b01de84e77badab4a81cd18d5ef0c00090cf80103fbe302c1b301a9a10900060cf80130058d030017028b01ab010006028b01931ac502be01b898918ce6c39366a9ed878ea5a73db2db84a296b114bbc981b687bb0aefc18f809cc90acfb5899693870ac28df68ab9a503cfeb858089c303c591d8b286ad0296a6cfe6b8f5019aceacaad8c1530007028301e0f98ed1a3168b98cf9ef70da0a8afc5e104b5b88feccb04a8b2e9a8a502a5b7a380d761e7e1809d60ed9bc8873ad7edb3ab32000608e201c7a699e108b18fd0bd04d496f3e902e5dac5bf779e97957688e5ef3da2dc8b14b69ed9149cf3970ca0c5cf06e7b4f32f000602830189f97cbeb54ad8d318f2f118d3ff0cd5e1049ccb03fbe302c4ad01a9a14d9d2eab17f92f0593260017028301a501000608e201951ac702be66d1cd92b385e13dcac7f1b89d8714c3c2d0bdb4ad0af3ddd691c1af0ad3c594bbda810ac698ebe0f4f303d19f9cdb95e503c6c1dc93f3ab029792de83c0a3019b8ab49eb1f753bcfe8d97ad27f0b280c0851693e2f287910da5bbaaead704b793e3ce9d04aa89b4cdf302a6a9a1c7b1628de0c2bb6192ebbd813aeed3c1bd25acfd84a112cec0f6d708b4b0c09b04d5fec08f02e6e5c08977ccc08376b6d4d93dbac2dd14be969f14a4e0f10ca5a6f906ea87b503e6ad8301e0e0ff7ceee34af5d518fcc718ddc90cdad7049e9d03fbe302c5ab01a9a14dbb2ebd17f92e059504eb01e7001806df010501011608ff01ab020005811abf02be05c69dc4d7868fd702b0b19db7cbe29301b6d0debafaa1a565bb89e7eecbb13cf09fbea8e0b714a5b594e2f5bd0ae3dedcb4c5df0ac3f5b5e693d10ab6dcd6bcb7e303cbf4f491c1f503c1a791f7b19b0293f9ac8ac1930199a6fc85eba756b8df82a3c727b5f481c09515f3a480eae10d91fc80c08704b0d48095ad04a3dce8e0e302a2f9cedf8160fdefcaab6084aee6d13a98a9accd20a9fac3b901a50006029601a885f48b04cf91c0bf02e2d7a6d9769d8cf37588fda93ce0b1ed14a090cf13d697ed0c93a3c906e085c52a000602960197af7bb7d34a87e518d7f717fde50ca9bb048de90485cf02bbbf01a7cf4b8f2d8917f9310581260017029601aa0102000005a9020005831ac102be02b1aae5cec3e8b901b799d6c8dbf1ef65e3ccc4ebf8933d88c7c2f3fba514adc2c0fbfeb70ae885e0f29b9d0ac88fdfc090f30abaf1ddddc9a903cdaccafbb3df03c2dacac085d10294e7c6ca85b90199e498febbf565000606dd0127c5d39ceebf15fc83c8f6a30d979bdefa9504b2b3f4fe8704a5b7c8c4a902a3ede8938361a4cdb18160aadc89f33aafc883e720b6ef90ab12af8acbb108abaeeea104d0fdcbbd02e3e4fa8b76cca8d975b7ddfb3cf8d3c714a89bed5c000506dd019890db06e2decf03eaf6dd01def08d7be8f94aa5af18e1e518000a06dd0185cf02000f06dd0117029301a801000508eb0105871ac502be02b39df5fcb3f58501b8abc6e49f938366b4d1fee6d1d73db997cc8ab18114bddd99ae90ab0af0d3e9edc6990ad0c4b2f48bb70ac39bec9fecb503d09bf8cf97b303c5c1bbd1aebd0296c3fbc98e85019aded2efdd915c000606d80127e591d3cb93168dc2d98da70da1db9beeb104b5f3decfbb04a8ed888bb502a5d69afb8761f288fead60f7b6d0b73ade85b29b330006028b01b38cb8af08b280e2cd04d4d5e1b902e680a0ef77aae0a576959f9f3da996fb14b8b2a923000506d801a1eaff03000504ca01efe3ef01e0a1c97ccbc54ae0c318f5c110000a06d80185cf02000c06d801300587030017028b01a30101000000058d1acb02be01ba86af8dc484e167ae9a95ded7fd3e828fd9ec81cb14d6859df9ab990afdc8f7a6c6d30add93b082839d0acfdb8283a18703d4c2fd8cecf103c9dbe5ababdf02998ecb87daf7019c96a9d9cefb5887f0fcaa9b2894afa5d69116a7e1b1afed0db1bab79cdb04bb93bd89c904adfda7b68702a8b2e7978d62e6a2b2af61eabeba9d3ba3e1b7e90193000602bf01c8f7fdc508bbfbd18f04da9a82b302e9a99b8578b8b3d777a1c1953df1fc8914d0d4831485aa890cb0b2b52b000504cd01f0a9e101e2abe37ddfb74bb9a119938b18b7a10cc6ff0497d50485cf02c1b301a7cf4cc32df517f92f058d04f72d001802bf010504d3010701030201320f01b10807310e4101a10917100514000e06c7010904a601831acb02be02b696968acd80cf01ba8da6ece1b3c967b287ae99d5c53e84b7cef5e6c314d6e7efd1f7c10afdfdaa84ba8b0addc6c88892e50ad08dd9f8cedf03d4d4b8d6e8d903c9ecedadb0f702999988b48bcf019c9c92f2a2f356dba281a4d52895eef593f916a8cbebe0b50db1faa786d304bba8e2acf104ae928debdf02a8bdedb9d562e9f9e8c761ee91a1e53ba5fca59101940006028e01dbe5d5c508bca485a704dab0bbeb02e9b6d78d78bcf2af77a5fa9d3df4a3b114d1b6bb13de85c70cb0edbd07dcd1a32f0005028e01e2b49b7de48f48968d1994831887af0caeb1048fbb048de902bcbd01a7cf4bad2d9b17f9300583270017028e019d010100000599070005029401cf02be01bba1befdaeb9d56884b19afdaea13eb5eaa9e4e8c714e7a3b8cca2ed0b86dceec9e0ef0ae68ca3be92c10ad8c8db8cd6b303d7c9cfc3a0a503ccd9b6bfb0eb029af8fcc1f9e3019d98c596b5b7510007029401b5ed9bdac516baaeba87d10dbccf899e9704beefd8b4dd04b1cec4efb302aaa9f7d7f163b8d2c7fb62bc87b5c13bd597f7fd24fed19ccf12ead9aea108c383b5db04de908fcf02ebd6bcc9799ce9c37884f9993ea5c99d14e1eddf5b0005029401badbb9030005029401f2dacb01e3e8bf7ec8a348cfc919a88710000a0294018de9020010029401810100150294019801000a0294010597020005871ad102be01bbeca3e8e4daff68adf7ba9bc0e33ecee1a2f6f3d514efcb8bd2a6c70b8b91efc2cccd0aeab4a0b3adc30adceba4bc859903d985fac0eeef03ce91b5bbe4c1029be9fcda8fa9019dd7a8eafaa557a0a7ffa6f128c5ffc3ddcf16c3aab3ecf30dc1ffebf4c504c0d5a3fc9704b3aeead09902aba18a9dd363e0ae89f162e3b196c33bed8285f727b6d1c1f713f9d681fd08c6b7939105e0bfeaed02ece7dbdb79cd9ec978b4f1cb3ebeb9d714ea939d13ede0fb0cbfd8ab07e6b49103f7b08d01e4c3bd7efae948cfc919b295189ac30cb89d0492df048fbb02beb901a7cf4be92dbf17f92f0587058304e504df04d102bb693f2d23150f09070503011105960102028c00110101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block17 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨607,1,true⟩],615,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block15 (.nil))
      14 1451 0x5811ac502be02b3aeca99b8bb9d01b8b5c68fa1f0ab66ba98dde893df3dbcc2858ba5b914beebacaeb7930af19faafefd910ad18e958fefbf0ab6dcd6bcb7e303d0b58eaaa9db03c5da8785a5950296d388cccc9d019ae784e3b8c957a585c4a4a927e7a5e6afbb168edc8e9aaf0da2b7a28fe904b692b685a304a98b84f6cd02a5e6918a8f61f7b0ae856084aee6d13ae19d828320d2bae4d7019b0006029301b2bb80a504d4f68eb102e693d5b777b19cbd7588fda93ce0b1ed14a090cf13eeeae30c93a3c906e085c52a000602930197af7bb7d34a87e518d7f7189beb0ca9bb048de90485cf02bbbf01a5fd4b8f2d8917db300581260017029301a301000509900105831ac702be02b4a9aad7838fd701b8ff99cde8a38166e38e9d81859d3dd588c4cdb6ab14c782ec99e7b90af5cbe1ebcdb30ad5ade1a2d8bd0abaf1ddddc9a903d1eecba3ef9103c78fa0b69dbf0297c2ad95c2d7019ba4eeb6cfdb5c000604fa0127f798dec0b11697c6d0f98d0da7ddca95bb04b7f4c3b1e904aae7f6e1e702a6dbbc88ad629ebed88f60aadc89f33af8d8e88920dfbfc88512c68c93df08b5e88eef04d6e4c19302e7a2daa577e0f3b775b7ddfb3cf8d3c714a89bed5c000504fa019890db06e2decf03eaf6dd01def08d7be8f94aa5af18e1e518000a04fa0185cf02000c04fa01300583030017028e01a101010000059d020005871acb02be01ba92c0caf588ad67b4f99bb2e8993e8695c3d1d88f14d7b1ebf0c8850afea4cfc4edf70addecf9c8aab90ac39bec9fecb503d4e1c596f9fd03c9f9d3988e930299a0f6a7afcb019ca0c1dcfdff5d000704ef0196fecee29d16a99bd6b6c90db2aa9aa0df04bbb8de8af504aea1dab89b02a8c69284e962ecdbaca360f7b6d0b73ba7d0b49532000602ec01ca9384c108bcc2ac8304dac1a6d702e9c0e48178c0a1ab76959f9f3da996fb14b8b2a923000504ef01a1eaff03000502ec01ebe28301e0a1c97ccbc54ae0c318f5c110000a04ef0185cf02beb901a5fd4be92dbf17db2f058704f713001502ec019c01020300055e012d0802000605ae0106020101020266080404040202010136040401031c050595021f01060301030201020323000504fd010337080129080a0201010111040c080f000605890124050593020506001104ca0197020005831ad102be01bbf6bbbe8186c768b3cbdbaba08b3ed293ea80aced14f0dbf8d5b9cf0b8bdee8bb9aa50aeaffb697d6eb0ad08dd9f8cedf03d99fcdbeb3b703ceaabcdd9cf9029bf9aebf85a1019ddfef94e6bd57c7f3e3d2fb28c898f6dc9716c4c6deb39b0dc2ddd29edd04c0f4c68a9f04b3cdb0b79102abb1a78dfb63e5e2afa961ee91a1e53bf0a1b5ff0190000502830112f39fa08b08c6f2bec904e0a394c502ecfbbfc379d3eac177a5fa9d3df4a3b114d1b6bb13f6e2a90cb0edbd2c0009028301e2b49b7de48f48f0c319948318a5c10caeb1048fbb048de902bcbd01a5fd4bad2d9b17db2f058327001702830196010200000005871ad502be6986dcdac1ceef3f8484b6a7afa91581ac928d8fe30b94c9a7cfa4810af3cfebefcecf0ad8c8db8cd6b303dc98b7efe1ab03d19acecfefc5029ddbbb8fedcd019eddbda5a0b9588dd0a2b09f28e8bfa6eb8b16d6bfcebbbf0dcdbfe2a3d904c4bff68bf304b78e94a1fd02ad9fd98f9f64b59ddab562bc87b5c13c9ff89cd325acfd84a11382a5ceef08cddaa8d504e487c1a102ef9e8dc77ab4d9ed7884f9993ea5c99d14e1eddf1486d1b50cbadbb907dcd1a303f2dacb01e3e8bf7ec8a349aac719a88718b8ed0cb89d0492df048de902beb901a9a14be92dbf18972e0587058104eb04df04d102bb693f2d23150f090705030111059101010286000933018f020200053c0109010201013a0701b1152b6f01810f0801020203011805058d1900123f0105890202010301020501020b00060d010701030201213504090102040808050126040404040407012605058702031e00110101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block18 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨601,1,true⟩,⟨617,1,false⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 3641 0x5c9020004f71aa702be05abc0e8a7bacb8702a4f79ab5bdd78301afe18fecf1e7b561d2b3bcbf9d813acb85a4a5f7e713c3d78c8cd2cd0aafe9b497fe8f0a9e9383ae83d709fc96a297bbe703bacde6ddaa8503b4dbd6ba819d0289c8a484e6830193c4ccf4b8d7680006029e0125f88592fca51589e6b59ab10cd2d786a9b7049bc7d7b8bd0494b0aef095029ae68d9fa75ea284b58d5be991e4bd38c7cfb9bb1fb681bcaf380006029e018a9dd1ad04bec9ad9902d8df9b8f72f589856ff7d1b53ad5bf8f13c7958513bf89e70bddf38306c2b1d72a0005029e01d6c7a57799b147c2b717ebbd17e1cf0c90ed0485cf03fbe302b6c901a4ab49f92caf17bd3104f7270017029e01c801000513dc01bd020005811ab102be05b6aba9d48d87f102a9c9b6b6aa95d501b2c5d3edb2f3b36398bce7b8dcc73bc1f1a4bbd19113eba5e1bec5db0ac4eef7acb9a90ab2f4d99c8ca10a90b382bcad9103c1cfd2b9bde303bbd1c8b4848b028de2fea2bed50195eff0e8bfa1670007029b01c4ffe0adc315b4c6fcd2970cecaacae4c104a48e98f6eb049ce8a7c0d3029fa3e285d15fe1a0d79b5da3b3aaeb39baad9add1ff5e09d89370006029b019acfccfb04c7d6f1ef02de9ac4a974de96e371dad9b33bccc0a913eeeae313e6cf910bf5d9d506cfcea12a0005029b01d9fac3798b9748d3c1189beb0c00090d950103fbe303000f0d950117029b01bc01020300060d9501b302be05b8c0d0a9eaadd302aac0a2b6bfeeff01b38cfb878cdc9963c08bbceacfd53bd9d3d7d9c9b313f39bf2c8c3910ac989d1ca91fb0ab7889dcbdae30a94b8e2c3ddb303c3839b98dba903bd82df999ea1028ecedd8ee9ff0196abdeb2f3e3610007029b01d4b1efeac915bd8dbe90c50cf1bba5a3c304a5e98cb6c1049ec0a683f902a096bfe6f36087bff7d15dc8d3d2c139d1a6ae972082bffd9b11fabcdcc7089df398f104c9bfffcd02dfa6b2fb758ce6a972888e993be4a6fb13f6e2a913eec3b30bfabaff06d2a0e303dceaaf01dad1c979bbc548f0c318a5c17800090d8d0103fbe303000c0d8d01310583030017029b01b901000813f201b702be05bceb9dd5a4f99702acadfab6eba1d301b49bc9bac0ade5648fa8e7ceb5f13c8998be95b9f714838894dcbdfd0ad1bf8685c39f0abfafa6aaf7e70a9cc4a2d2bdf703c5eaacd796b503bfe58ce3d2cd0290a69ae7c0d30197a3b9c7dce761000602960126f3968ee4d515ce9ac18da10cfbdcdaa1c704a99ef3b5ed04a1f0a38ac502a1fbfba9b760d3feb8bd5e9394a1ed39ff98d58b209bffbdbf1284ffa08b08a4bab0dd04cd929b8902e1be909f75ea85b572e2f7e53c93f49f1486d1b55c00050d880183fdd3030009029601dbffd57a9ca149aac718b8ed0c00090d880103fbe303000c0d8801310587030017029601b50100050af201af0100050d8801bd02be02af92beb7acadd101b5f1bf87cde897658694e7e48f9b3cd0bfd7efa2dd149aeac7fab69f0ade8f94decd950acbe9f3b9e3ad0aa8d5c2e8cedd03ca8586f4ef8703c3f8d193a18f0292e9b7acc2d10198d782a6faad590007028b01a1acbd9be715e7ee85c8ab0d8b8ee9decd04aeafcdf4ef04a6f89ed4b702a4d494cd9d61c6dc99df5f82f598ef3ac4848fb920c29eddf5129ab488b908aea594bf04d2cdc4a302e4e1dc9576f5f48773eb96973cdba895149eb8875b00050d800192a1d1030009028b01de84e77badab4a81cd18d5ef0c00090d800103fbe302c1b301a9a10900060d800130058d030017028b01ae010200000005931ac302be01b7c7b4d4dba2c965fd80e7f9e8c53d97e6f1c98bc314b2ccfb98aec10aeadfa3b7d78b0ad8a4c0c8cef30ab4e6e2fedfc303ce9fe192c7d903c88c95c2efd10295acd3f1c4cf019a8acb8697f35a0007028b01cfc2ebd2f91681c1ca83b50d9ac0f99bd304b3c0a8b3f104ac809a9ea902a7acadf18362b9b9fb815ff2d68ff13b88efc9e7320006028b01afe8f0e708b88ff8a104d888edbd02e885a88b7881e2d974f3b4c93da2dc8b14b69ed914ade5c30ca0c5cf2b000a028b0189f97cbeb54ad8d318f2f118e8cb0cd5e1049ccb03fbe302c4ad01a9a14d9d2eab17bd2f0593260017028b01a701000604be01951ac502be01b88edbeeb58baf66a4cfbdabdbd33dafc9a4e783e514bac38ca2abf70aeef9fdd5afdd0adcb884f89db50ab8ecc3868fe503cfd3a9f1e59f03c9bdaca889e7029698b2ddeff9019ac6b8d0ccb55398b3a8e4f727def4fb8fff168a888bc1e30d9fd1d3dad504b59b9bf3c704add898e1cf02a89f8bd2a562dfd99bb76097f6b7c73b9fe8dda124fddbfaa712b6fabea108bbb3c49704d9f1fb9b02e99196dd78b0b29f75a0e9af3dbac2dd14be969f14b5d9e50ca5a6f901bd000502b301e9c39f01e0e0ff7ceee34af5d518fcc718f29d0cdad7049e9d03fbe302c5ab01a9a14dbb2ebd17bd2f059504eb2d001502b301a50100080fe70116098001811abd02be05c3e6a2e891b9d502afabeaacd0cfc901b680d9b4b0afdf658ece8ef09ac33cd5c8bc908ff5149cc2e9b085a70adf828584aeed0accdba081fbc50aa9c3f792dbf503caabacac8fcf03c49eb5aba997029380b49abcc90198e3e48edac55692ede6cfa527a4d0ccf6af15e9d7b8fad30d8c9aeefce504aedea4fef704a7a6a699ff02a4ecd0a6b561cef08ce75f8aee82f73ac8f6baf1019c0006029301cc958e9508aefed1c704d2ff9f8b02e4ffc5ed76ffeccf73f4eddf3ce0b1ed14a090cf13e6cf910c93a3c92b0005029301ede3cd01de97af7bb7d34a87e518d7f71891e90ca9bb048de90485cf02bbbf01a4ab4b8f2d8917bd3105812b0017029301ad010103000606e501bf02be02b0a4fda09894db01b6c9b1c6c1d99d65b6ff8addb1c93cede5eceb9ddf14a4cccef989f50ae3a79882cac70ad0f98bacc0cf0aadd3dbfb81df03cbe2b2d698ed03c5d383e495c50293ee9eb3dbdb0199a0e69cddcf59000606e50127b4a8f58d8d15f2b396b1f90d91b8a784af04b0bdb7d6e504a982bcd7fd02a5e1cae19f61f5eea0b55fb0eae2e53ae0a8c6d333000b06e501b2aaaed504d4ecefa102e68e8fc777afafed74a3939d3cf8d3c714a89bed1e000506e5019890db03000906e501def08d7be8f94aa5af18e1e50c000a06e50185cf02000f06e50117029601ab01000508f001a7020005871ac302be02b297a387a79eff01b7dae1eae4ac996687e182b7dfd53d9ea0cea1b9b314b4e09a8b93910aebf1bdff81fb0ad9b4e281cae30ab5f3a5cbcdb303ced0bfaaaba903c8bca0d5eea10295c9f2e699ff019a9aeab8e3e35f000606da0127d3d9c5bac91683ead1a0c50d9bf39793c304b3fbdd86c104acbae9d3f902a7cbbfd6f362c3eac7d15ffce4a2c13b8f8cde9733000604cf01e2b8ed9308b981e8f104d8c88fcd02e8aba2fb788eb6a974ffde993da996fb14b8b2a923000506da01a1eaff03000906da01e0a1c97ccbc54ae0c318f5c10c000a06da0185cf02000a06da0117bd300587050017028e01a6010005028e01a10200058d1ac902be01b9b4eaa198a8d36780f3f5ffa4e73de6f8e0b2e2f114ccfdcae6a0fb0af8e0f6f9d5890ae68ea4819a810ac2a2d484bef103d2f5d2a8c78303ccda8c80b3ab029893b1b1f7b5019bd1f0e2ed8157e1a4fcdae12882e2bdfee3169dfde9c6b70dabcbbfaaa104b999958e8b04b1cfad8df302aaaaaf87b163b8e582bb60eedac28b3bd5a381bd25d9bea7a312f8dccc9108c385809b04de91808f02ebd78089799d8083768aced33df1fc8914d0d483149688dd0cb0b2b507ecf68503f782e901e2abe37ddfb74bb9a119938b18cbd50cc6ff0497d50485cf02c1b301a8db4cc32df517bd2f058d04f701f3001502c101a0010200000599021008040404301201b20404020203211001c708411205021f000801010e04c401831ac902be02b58e9ea2f789bd01b9bbdefbadec8b6784dfb6a7d8bf3de99fd3e4ced914cddff1a1c4f30af99592dca4b10ae6c1e6e7eae90ac2d4ebe98ad903d387869ee1bb03cceba2a2cea302989dea92babd019bd7d7b4f5e956b5a1d4fbef2884a1b9bf9b169ee7f5a38f0dac8b93958904b9aeb1878304b1e4a4f3ab02aab5bec79963bcbfc2b360f2a8db833bd7bfdb8524eeb69dbd12d3cbd8bf08c3add69304dea7cca702ebe4c7b179a1c2bb768f828b3df4a3b114d1b6bb13eec3b30cb0edbd01c50005028b01efa8e701e2b49b7de48f48d2b1199483189bbb0caeb1048fbb048de902bcbd01a4ab4bad2d9b17bd3005832b0017028b019f010103000602b101cd02be01bacfb69382aaef67d6e598e4ed933e9abcdbd68ea514de949ec7afb70b81f0eccef69d0aef8ed3df8ff50acb8592db9aa503d5faf9c4fcdf03cfda9bf585a70299fcfc8fe4b9019cd3d396fef551000702b101a491ddd7bf16b0c2dedba30db6db9f9d9504bcf3dfdf8704b5a3cf918f02aca38dfce5648bd9fef761bfbca3873c8782e5e127ecad9ead1482abcccb08ca92d7d741000602b101ee869d9d7a8289df76ed88ef3ea5c99d14e1eddf14000502b101badbb903000902b101e3e8bf7ec8a3498c9d19a8870c000a02b1018de902001002b1018101001502b1019b01010000059502010101f10c01011a240101791e2a211f011005059302031f000d02950105871acf02be01bb99fa9b88aacd6880999da189b93eb3a8deadb8ef14e6b89fb9e8a50b86a3f5f8c0d70af3ba9dd89ddf0acfa2a8c4dcef03d7b6d1fdc09d03d193b4c889f5029aedcae4f3ab019d929ba9eadf56fa89b1d58328b49cfc90bd16b9bae1b3e90dbc89d485bf04bed8c6d79504b785b09dad02ad9b8484af64b3d6d6e561e6b4a3953c9f80e7a327fca29987148aaaf7e108cdc9a18505ddfd87b702ef98b5d77ab2e79d779cc4cd3ebeb9d714ea939d13feabf70cbfd8ab07d2eeb503f2b39b01e4c3bd7efae9498c9d19b29518aedf0cb89d0492df048fbb02beb901a8db4be92dbf188d2f0587058304e904d904d102bb693f2d23150f09070503011105990101028800110101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block19 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨601,1,true⟩,⟨613,1,true⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 2524 0x5b3020005811ab902be05bf9af6b397ada102adb08e95f7dcc501b4e9d5a6e1b7c364bada87a7f4973ca39cb7cb92c1148bdee7eeb0eb0ad68d82dc8bd90ac3f5b5e693d10aa9c3f792dbf503c7af80f483f303c1a791f7b19b02919c9a92b5c50197e580a6d6d155cbafbcf0b1278483de87d315d7c997e7e70d81abf4d7f104ab8ed1c7fb04a3dce8e0e302a2f9cedf8160fdefcaab5f8aee82f73a98a9accd01a10006029e01bcddffe108a885f48b04cf91c0bf02e2d7a6d9769d8cf373f4eddf3ce0b1ed14a090cf13d697ed0c93a3c92b0005029e01ede3cd01de97af7bb7d34a87e518d7f717fde50ca9bb048de90485cf02bbbf01a7cf4b8f2d8917f93105812b0017029e01b201000506bf01b101000508d801bb02be05c1b3e2ccf3bde302aea8bcc5c3e3cf01b5b1f1908f88c964e2e9c1ebf6c53cbba5dadaadc31493e1f3c8e4c10adaaece81a98b0ac88fdfc090f30aadd3dbfb81df03c8e4efab8dd903c2dacac085d1029289a999eecf0198a1cfe3d9f361000708d00193cf83d8f915e09dd7b1b50d86c5819dd304acecab89f104a5b7c8c4a902a3ede8938361a4cdb1815fb0eae2e53aafc883e7320006029301c48eb5a308abaeeea104d0fdcbbd02e3e4fa8b76cca8d974a3939d3cf8d3c714a89bed23000508d0019890db03000908d001def08d7be8f94aa5af18e1e50c000a08d00185cf02000c08d001310583030017029301b00100060ae601871abf02be02b09999a4dbf1e301b6c2a8e2eaaad565b388b6f3fba13cebb8a0f8e3c714a3e88afdcbed0ae2f1e4cbe3ef0ad0c4b2f48bb70ab5f3a5cbcdb303cbd0cc99a1a503c5c1bbd1aebd0293e3c7a8e0e301999aeedde0b75b000608d30127b2e5cefbc515f1c6d6c4d10d90f79aa99704b0a7de8ddd04a8ed888bb502a5d69afb8761f288fead5ffce4a2c13ade85b29b24cfeae3e912d2efa0a708b280e2cd04d4d5e1b902e680a0ef77aae0a574ffde993da996fb14b8b2a95c000508d301a1eaff07d2eeb507000508d301e0a1c97ccbc54ae0c318f5c10c000a08d30185cf02000f08d30117028e01ab010103000704a7018d1ac502be01b89afc9ef39de766abb6e6c082ab3db3d48aa6b4cd14bbf1ae8ce6ef0aefd6c6bbbc850add93b082839d0ac2a2d484bef103cff297bebed703c9dbe5ababdf0296aaf4bf8c81019ad0dd94ea9d53000608c80127e1c7bfefb7168bc495a1bb0da0c2bffabd04b5c0ead3bf04adfda7b68702a8b2e7978d62e6a2b2af60eedac28b3ba3e1b7e92781dda4b113e1a0bda308bbfbd18f42000704af01a99b8578b8b3d7768aced33df1fc8914d0d48313000508c801b0b2b503000608c80182e901e2abe37ddfb74bb9a119938b0f000a08c80185cf02000c08c8012f058d04f705001804af010708d201931acb02be67a3e5968c89b53dfbeff3d485d314d3fad19c81f10afcbba8ab949b0ae9e2ad8ffb830aced282bdb0af03d493e2e3dc8903cdf68f85a9810298f2a1d5b79f019c86cbcbf48357ff81a49da32890a9b0e3a916a5c1d3fea50db08de5cbe304bad9f799a104b38dc6e0d902ab8fb3b39363dabbe6b161e0d0e1d53be9bdbdb727afcebaef13f8bf94bd08c5f6bfd10193000708da01d2959b79c687897795bf8d3ebae19714e8f5dd149cf3970cbef9eb08a6b1b70494fdf901e4b5fd0198a29f4c91ff19b0d518d3ff0cd5e1049ccb0485cf02c4ad01a7cf4d9d2eab17f92e059304f74e001808d9010801010d06b901a5020005831ac502be02b38dddacef9fe901b8a1eb9af5f9bf66af9f8efab5a33db5f988fcd39514bcd382fef1870af08ab6f3e08d0addc6c88892e50ac2d4ebe98ad903d083bcfbf5af03c9ecedadb0f70296b5a4caace9019ad6befed1e555edc6e4e79327e3859cf48f168cadc8f9b30da181defc8504b5d5f4fed704ae928debdf02a8bdedb9d562e9f9e8c760f2a8db833ba5fca59101980006029601e1fee1db08bca485a7090006029601e9b6d78d78bcf2af768f828b3df4a3b114d1b6bb13de85c70cb0edbd07d2eeb503efa8e701e2b49b7de48f48968d1994831887af0caeb1048fbb048de902bcbd01a7cf4bad2d9b17f93005834c0017029601a40102000005a107000504a301c902be02b582a2b4c1e0f501b9b4c7eca7ba936780e0e6eba0a73de6eda48d93b114ccf9e1af86bb0af8def2fbd1c90ae68ca3be92c10acb8592db9aa503d2f4fbd3f0c303ccd9b6bfb0eb029892fdb2a9f5019bd1d3f1a5c1590007049b0182db8798a3169df9d9a9f70dabc982b2e104b998abbbcb04b1cec4efb302aaa9f7d7f163b8d2c7fb61bfbca3873bd597f7fd27cba4ed9913f1dda7ff08c383b5db410006028301ebd6bcc9799ce9c376ed88ef3ea5c99d14e1eddf140005049b01badbb9030009049b01e3e8bf7ec8a348cfc919a8870c000a049b018de902000c049b01300587030017028301a0010008049b01cf02be67fb83aad4c0ed3eb09bcce5f3db14e5b3eef7a6c90b85ddcd87bbe30af2f4eccf928b0ad7cdcd86b1d703d79f99d7e9a103d0fca49ab0d9029adfc2cea5c7019d8ab39da38b490007049b01b29be6cec116b8abf1f2dd0dbbb3f7c4eb04bebbfd96f904b6e997b4f102ad8c87859b64aed7d78962b399cf8d3c9c81b49f320006049b0189ab91b508cd92bea9090006029801ef8694e37aacdca177fa93853eefc1ff14fac0d5140005049b01c9c0b3030005029801f7d1c901e5f6f57fdec149a5e319c68d10000a049c018de9020010049c01810100150298019901000e049c01059f020005871acb02be01b9fece87e6f0b967a9f2bd9cdaf53dffc4d7f7d09314d596f2d2c5b10afd8ea9859adb0aeab4a0b3adc30acfa2a8c4dcef03d4afb8acb3c903ce91b5bbe4c1029982eecdebdf019c8fe88ee6c356b1f5b4d4d72892d8f8eae916a6eaa6d7e50db0f2fdcea304bafbd4c4e104b3aeead09902aba18a9dd363e0ae89f161e6b4a3953bed8285f727db8ccdcb13f9d681fd08c6b7939101a00006028301ece7dbdb79cd9ec9779cc4cd3ebeb9d714ea939d13ede0fb0cbfd8ab07e6b49103f2b39b01e4c3bd7efae948cfc919b295189ac30cb89d0492df048fbb02beb901a7cf4be92dbf17f92f05874c00170284019e0102000000058d1ad102be68a4c5ebbf80c73ec990a6f2cd9114eddae2a699db0b8a929b96d5a90af7a1f8dec8a10adbefe5a0af8503d8dbb3dcf1e303d2b5fdca988b029bd0b8d1aad5019dc9919efba15798bbacb8fd28c2acd4e1c316c1a784b6970dc0e49ca0c104c0a1b48aeb04b8cbc7b4d302ae84a781d164d6e2ab9b62dabfeba73cb487e6dd27e5b7fadd1491ada29f08d0caa0fb05d99bfebb02f098e0a97addcae378aa878f3f88cffd1582efff1485aa890ccec39907f3f09903f99adb01e6d2df018091c349a5e319d0a718b7a10cc6ff0497d5048fbb02c1b301a7cf4cc32df517f92e058d058304e504d904d102bb693f2d23150f09070503011105970101028700130101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block20 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨601,1,true⟩,⟨613,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block19 (.nil))
      17 3907 0x5e1020004eb1a9502be09ab9bc9a78289d90598818ca3f2f795029cc9ceb3fab38901aadfaf85c9b89f5eedefbbfe918338f58fd798bdb512fcaff2b2e9e70a89f9888ce0ad09f8e39c81c18509dfee81e3e9f903adfdd884a08f03a8a189ab95d70281feceb5e089018fa9f2d6e0853db6c3b7bbb924edc287d6ef14bcebe7e9930ca4c0d7f2a5048c95c7fbb7048598bc92bf0292ddc1b3f55bc9eb91a759e4afcee336f98d8ab11ec3a3db8d11a188e3df07ecdda68704ae97b1cb02cef4b7ad6fd1bd8f6db9dfeb39aef0d1138fd09b12ffe18f0bbcc9dd06aff08903d1f69901d1e5fb74c6ef45f7a917a7e31794b70bf3a903fbe303fa9102b0d501a29348c52bc317bd3204eb028a001702a601e001000516a101d1020004f71aa102be09c2b1b3fdb0ecdd05a4f0e3fec5e78902a28be1dae787cd01ae8787b6bdeafb60d9a0c8f7d7ef3a82ad9294cea913abb9dbb1c4e30aa2f9fb9dab810a91b9c1aeb4b909f886bdaf95fd03b6a8d3df8eab03b0bdeb8fbc930286fee5b988cd01928dc6caafb96f0006029b0125c8fc9ab88b14efd39cf4bf0cc2fede92d90496aa9fb0f3048f9bebb69b0298879deee95dad89faa35bc39584cf3881b996951f8f83a8e111e498fdc908809aba8304b980bcd702d5b3be8171e6bfab6fc9abf73abd9db513bf89e75c00050fc201d985f106bfd8cd070005029b01d5eec776e88b47a4ed17e1cf0c000a0fc201fa9102000f0fc20117029b01d001020300060fc201ab02be05afcded8a8aeeff02a6d89cbb96f8db01b0e89189f4959d629db493dcfdc93af885d8d1b1df13d2d79dc5e5f50ab7e5b0c0bec70aa681b5e994cf0a8c9aef83a5ab03bda1e5c094ed03b7ab91f8b1c5028b94a3a6bfdb0194b5f795b1cf610007029b019597aa898d1599fedebdf90cdcb2b8d8af049ee692f2e50497c9a893fd029cbfaaf59f5eeab8fcb55cfce9c6e938f388cad31fce92fee73700060fc20190b88ad504c282dba102dae883c773cdabed71abd6813bb3edb313e6cf911e00050fc201f0e2d706ccefdb03dba59501d9a0b178d98d48b5bb1891e918000a0fc201fa9102000f0fc20117029b01c301000606cc01830100060da701e0bbd998d6fd02a7cdf581d3dc9101b1aedfe7b29dd762c4d1d5f19edb3b8fcacd90df9d13dac3c4b09fdf0abbfaeeadf5d50aaa8fe6dba7ed0a909ef8fac28103bed3cfb9fcc703b8daccf3e2cf028bfefcbcb1910194f19abdfeed5c0007029e01a4b6ad99a715a2bad1ffeb0ce1bce4b38d04a0bef6e6af04999f9ad9f7029db0faa9dd5f90a8e39f5da1fababb3989e5a1f91fdae2f6b53700060fc50193d7cdff04c3e9c7e302dbf2c4d573fbc1c771d8f8833bcbca9913eec3b31e00050fc501f5c28506cfc191070005029e01d9f7937989a748d2b1189bbb0c000a0fc501fa910200100fc501e901001b0da701bd0100050fc501b102be05b685d8f7b4a6f902a9b9a68ecda2fd01b2bbfda2aeaecb63938cda99e0ff3bbed4b68fba9913ea9c928593b30ac4a5ea88e3f10ab2acc8bfcea90a98a78ce8fbad03c1b7a3adcbfb03bbb9c2eac4e3028dd4aee893fd0195e7e18f99a9610007029301c2f4b3b9db15b3b2b983cf0cebd1bbe8c904a3f0becdc3049ccaffe5eb029f949992d95fdc88b0f35dec9ca1df39b79ed0c51ff482e5d13700060fc5019a96d4d304c7b7a0e702de87c6f174d7ecfb72b3bc873bfb83e513feabf713ede0fb0bff80e106d4e3fd2a0005029301dba4d779e9db498c9d18aedf0c000a0fc501fa9102000f0fc50117029301bc0100080fc501b702be02ac9aafe283cd9f01b48fe9bae8c7f96488e5a0d6c4b53c85a393cdc2d31481e186c4c0f10ad0e6a3d1899b0abed7db9688830aa4b3aaced1af03c5cce19b838903bfc7f3dcd881029094baa9e89f019799cb89818359000602930126f0d1bceaa915cce693c9a50cfaf0bef8e304a8faeaa8a104a1ccd7b7d902a1e987b09360cdd7e5b15edbcefcd539fbb4d6b733000b0fc501a3f59ed104ccebe6ad02e1a78a9b75e2ae8973bba28d3cc29a97149688dd1e00050fc5018d9eeb06dcd89f070005029301dda8fd7afaa949e2ff18cbd50c000a0fc501fa9102c1b301a8db0800090fc50117029301b5010006029301931abd02be02aefbb9b5b9f7c101b5e3d5d3a2e1a764febde793a7eb3ccbf1f18bcb8d1499a5fb83eeaf0adda6dd99aec50acb82edecc1dd0ab0bfc8b4a7b103c9e29f88ba9703c3d6a4ceeb9f0292d4c5ebbcc10198cbb582e8dd5b0007028b019eaec69af715e699ee8efb0d8a8fc288fd04ae859682ff04a6ceaf89c702a4bdf5cdcd61bfa799ef5fcb81d7cb3abfcadca9320005028b01060fc801add3e8cf04d2a0abf302e4c6cdc576ecef9774c388933d89b0c914ade5c31e00050fc8019bbcf5030009028b01dfada37c8af74ab9e118e8cb0c000a0fc801fa9102c4ad01a8db0800090fc80117028b01af01000604c801951abf02be01b6aaa4b0e0e9e165a5dba9a7c8fd3ce3b6e5caf8cb14a192a1eea8990ae1bc9b86e5d30acf919eded4fb0ab4c3d2abc48703cb948982a1f103c585dfca9ca90293bf9f81adf7019986d8abb5fb52b197dddf9927adcdc9ab9115eed5e1d0ed0d8f99ede3db04afddf9f6c904a8a4a1cfc102a5afc5828b61e59780d95ff092cb9d3ad6a7b3cf24eeb69dbd019100060fcb01b0f3abf904d48798b502e5d18ed3779b84f174f0aa953da18daf14b5d9e51e00050fcb01a09ca30300050ba701e4e3f101e084857cbb914ad6d718f29d10000a0fcb01fa9102c5ab01a8db08000a0fcb01e901001502bd01ad010103001d0fcb0104f71aa302be09c6aaf6def0a48705a789d098a1f7cb02a384908ab38ed701aecfa39febbc816181b083bbda9d3a9ab6b5a3e9ab13b3bce78bf8b90aa79bc6c2c8b30a95d3eb88b1db09fc96a297bbe703b7dec296989103b1f1a3d890c90287ebf4c0c1d70192ca9687b2db6c0006029b0125d8c7c089b114f8a7dcbe8d0cc897ead8bb049887f8f2e90490f6cb99e10298fbb7a2eb5dd3e7e0f95be991e4bd3898d7edaf1f9bf7f5d311ebc9b38b0883c3b49904baecc7d502d6c191b37295db916ff7d1b53ad5bf8f13c7958513aef3ab0bddf38306c2b1d7680005029b01d6c7a57799b147c2b717ebbd17cdf30c90ed0485cf03fbe302b6c901a4ab49f92caf17bd3204f7270017029b01cd010100000005811aad02be05b1eb92fdd5e5cd02a7d2beff8099a101b1b1bfb2ccf5c762c694ffd5b38b3b90bfe699d1ed13daeaccddf0cf0abc8fcec4b7a50aaaa4a3c494bd0a90b382bcad9103bedac4ec92b703b8e1b6c1b1bf028c838fdabea10194f3c1cedbbd6a0007029e01a5829f9b9715a2e4e6d69b0ce1d68ab3dd04a0c7ae919f0499a7c3d5e7029db5b084ad5f91e5ac8f5da3b3aaeb398ad6b4891fdba1e48511efcab7dd0893e7e2ef04c3f2c59302dbf7f6a573fda7b771dad9b33bccc0a913eeeae313d697ed0bf5d9d506cfcea103dceaaf01d9fac3798b9748d3c1189beb17fde50ca9bb048de903fbe302bbbf01a4ab4b8f2d8917bd31058101930017029e01c101000506cf01bf020005831aaf02be05b3fed3c593aee702a8c8c8aff681e301b1f8abb6ad9ad562edc2e5a7aba13ba88ebce4b3c713e2da94a1bbed0ac0a6e9deb3ef0aaeb4aee9dbb70a94b8e2c3ddb303c08cf8ca91a503ba91baa39ebd028cee9592f0e30195aefdc3b0b7670007029e01b4a7cbebc515aba49bf4d10ce6e2c3f99704a2a0ebfddd049afe8efbb5029ea7aecb875fb7e4eead5dc8d3d2c139a1bcc29b1fe7f6fa8f11f6dc8597089788d2cd04c5da91b902dd82f0ef74abd0a572888e993be4a6fb13f6e2a913de85c70bfabaff06d2a0e3670005029e01dad1c979bbc548f0c318a5c11887af0caeb1048fbb03fbe302bcbd01a7cf4bad2d9b17bd310583270017029e01be01000506c701bb020005871ab302be05b8a5d4d48ec19b02aab4db91e1d2e701b38683bdede4f163bc9eb0cb9bcd3bd7abe9f9f6fb13f2b9a3a8d2a90ac8d5a092ad830ab6d4c5b4e9ab0a9cc4a2d2bdf703c2f1e0868f8103bcf1c1e6f8b9028ec4a083d5e70196a5f5acdaab67000602930126d2f2a58ca115bca386b1bd0cf0fbb7848b04a5d3e7d6d9049eaba5c6d102a08babd8bb6083e3f2e95e9394a1ed39cf88debf2081a1a6a31284ffa08b089dcab28904c9a9aa8502df98e6837588a28172e2f7e53c93f49f1486d1b513ede0fb0c83fdd306d7c5e7680005029301dbffd57a9ca149aac718b8ed189ac30cb89d0492df03fbe302beb901a7cf4be92dbf17bd310587270017029301ba01000506b701058d1ab902be02ad96f7a4c38cad01b4dac7c98ed49b64b2a7e1c1848f3c9e97edda9c89148a87f9f3b4830ad59af1e0a2e10ac384e7a5be990aa8d5c2e8cedd03c788fba08bcb03c181cd8cbfb3029185b0acedad0197d8a98ad9995c000702960180e2aafdab15d5e1a68cdf0d80a0e3d4b904aae0a19c9304a3af87b7bb02a2e1a7acc960f5e2b9c35f82f598ef3a93bb88f524cfeae3e9129ab488b908a7ad81a304cee08ef702e2b9d5e176939ccb73eb96973cdba895149eb8871485aa890c92a1d1630009029601de84e77badab4a81cd18d5ef18b7a10cc6ff0497d503fbe302c1b301a9a14cc32df517f930058d270017029601b30101000005ad020005931abf02be02aff993b7a4c5f301b6af8bd4afc3c565a8b192b6ecd13ce583f1bac19714a1d6d0be95dd0ae1e0c3ae98bf0acfb5899693870ab4e6e2fedfc303cba096ba889503c591d8b286ad0293c6c0d684f301998adce8d887650007028e01aed2b0eeb515ef9fc5e8810d8fc690a4e704afecdae1cd04a8b2e9a8a502a5b7a380d761e7e1809d5ff2d68ff13ad7edb3ab320006028e01afe8f0e708b18fd0bd04d496f3e902e5dac5bf779e979574f3b4c93da2dc8b14b69ed9149cf3970ca0c5cf2b000a028e0189f97cbeb54ad8d318f2f118d3ff0cd5e1049ccb03fbe302c4ad01a9a14d9d2eab17f9300593260017028e01ac0102000005ab020005951ac102be01b6f5f7d88fe8d365cfdef888e4e73cfcd2c885a2f114a9c69881e0fb0ae5f7dec895890ad3c594bbda810ab8ecc3868fe503ccd2ca98878303c6c1dc93f3ab0294b1c68eb7b50199c698ddad8152d3af85d5fb27bdf7ddbee315f7defb86b70d94d2c9eaa104b1c698ce8b04aa89b4cdf302a6a9a1c7b1628de0c2bb6097f6b7c73aeed3c1bd24fddbfaa712b6fabea108b4b0c09b04d5fec08f02e6e5c08977ccc08375a0e9af3dbac2dd14be969f14a4e0f10ca5a6f907d2eeb503e6ad8301e0e0ff7ceee34af5d518fcc718ddc90cdad7049e9d03fbe302c5ab01a9a14dbb2ebd17f92f059504eb04e504d904d102bb693f2d23150f09070503011105aa01020291001f0101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block21 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨601,1,true⟩,⟨607,1,true⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 3134 0x5bb020005811ab302be05b8a9f3e3e09ad302aab6c3f3f2afff01b3878f92ab839963bcebfbfbbad53bd7dab0e3d6b313f2c8e5cbf2910ac8ddbf9fd6fb0ab6dcd6bcb7e30aa9c3f792dbf503c2f4bfdff2a903bcf49ce9bda1028ec5f386aaff0196a6eacad0e354e091fea28326d390b7e1c915bcb3e68bc50cf185bda0c304a5d794b5c1049eaecccaf902a08d8cb3f36084aee6d15f8aee82f739cfb5d79701a10006029b01a5cbaa93089dd0e7f104c9acf2cd02df9af7fb7588fda973f4eddf3ce0b1ed14a090cf13bdc4f70c93a3c906e085c503e79aa501de97af7bb7d3479f9d18d7f717dfdf0ca9bb048de90485cf02bbbf01a5fd4b8f2d8917db3105815b0017029b01ba01020300060aee01b502be05bac0808fcc91f902abaddbbdc599fd01b3ced0bec38fcb63e4c994c1ddff3befc5bfc1859913fac1eac0acb30accf9deffb6f10abaf1ddddc9a90aadd3dbfb81df03c4a8caaabcfb03bea5f4c9ede3028fb1f9b38afd0196e2ee8e94a96100060ae60126e2c899cadb15c4fdb8f0cf0cf69888c3c904a7b2d896c304a0879aa6eb02a180949dd960aadc89f35fb0eae2e539e6b79fc5330006029b01acf2c0b908a0f5cdd304cb96d5e702e0a799f175b7ddfb74a3939d3cf8d3c714a89bed2300050ae6019890db030005029b01eaf6dd01def08d7be8f947bbd718e1e510000a0ae60185cf02000c0ae601310583030017029b01b70100080ae601b902be05beec98e7a480c502ad9c8ad0eaedf901b4ddd396f3a8af64b483c5cea4d33c9f9bdcfbe2e5148ab3f4a9a0f70ad5b29ebef6dd0ac39bec9fecb50ab5f3a5cbcdb303c790dfbfd29f03c189a48acee702918a868ccaf90197daf5959bb56100070ade0181b7dd9cff15d690debae30d80bd9f89d504aae9dfd8c704a3b8b5decf02a2e6a3f1a560f7b6d0b75ffce4a2c13a94bab0a124a1f9cdab12bbc0ed8508a7bf999704ceea9c9b02e2bfdddd76959f9f74ffde993da996fb14b8b2a95b00050ade01a1eaff07d2eeb503ebe28301e0a1c97ccbc547f4cb18f5c118000a0ade0185cf02000c0ade01310587030017029601b30100050ce901ad0200058d05000606b50181d1ade3abf301b6b4979bbbcdc565ab9b8fa18ed13ce6dd8993ef9714a29f8386cfdd0ae286fdde96bf0acfdb8283a1870ac2a2d484bef103cbacff9fb29503c59eababe0ad0293ce9992eaf301998effdfe6875400070ad301afdf82d8b515efedd6ea810d8ff580f2e704affcaafbcd04a8c29ef2a502a5bfbbaed761eabeba9d60eedac28b3ad9bf89ab2781dda4b113c8bfd8b908b1adcabd41000706b501e4c3bf77a1c195768aced33df1fc8914d0d4831300050ad301b0b2b503000506b501f0a9e101e2abe37ddfb748c9f919938b10000a0ad30185cf02000c0ad30130058d030017028b01ac01000511e10105931ac502be01b88adba083f2db66a2b2d8f3f8cf3dae9eb5abfbc914ba8a91e3fec30aeedbdcfdb6a10adc9a97e6d5d90aced282bdb0af03cfc99eff928b03c9b3b2ccf1f3029692ac998aed019ac38aaab0d95790e2aef8b927de86a893eb1689cacf999f0d9face2dbf904b58ef69ed304adcc8885fb02a898d2ec8962ddc6a48361e0d0e1d53b9ec3e2b527afcebaef13dfc1a0e708bb9bfbe3019c00070b860189a9a178ade38b7795bf8d3ebae19714e8f5dd1483c7d50cbef9eb1b00060b8601f1bf01e4b5fd7ef3a9499fa719b0d518b58d0cd5e1049ccb0485cf02c4ad01a5fd4d9d2eab17db2f059304f72c00160b86010604aa01951ac702be66ca8ff1ba9bf93dc689c489aaaf14c28396d8b8e50af2f7fcdd96970ae0af9f87e79f0ad2e1e7a5d69903d0fda9c9dcdd03cae58aada2b50296feb2c5eaeb019aff8dedf49f57b2ceed9ebf27edbe89fcfd169294a1fea90da4bfadfeff04b6eab9ffd504afa4d5e1ed02a98bdad5ef6383f3c7a56286cdc1c33bb5c5aae327bef497d913e7978ea108bec0e1c50193000602a701ea95cb9778dcc3dd77c3e4cb3ed382f114f180fb148babc30cc3e6fd1c000506c501f6b48901e58edb7fa4cf49bbe119bac318becb0cdad7049e9d0485cf02c5ab01a5fd4dbb2ebd17db2e059504f72d001502a701a3010103000601011206dc01831abf02be02b08cfbfbe3c1ab01b6bafdcaa28dcd65aefed3f6c0b93ce8ff98e0d9ef14a2ffddcaf3a50ae2baad96f9d70ad08dd9f8cedf0ac2d4ebe98ad903cbbe8f87d39d03c5af9dfdc4f50293d8bc9e98ab019994daad9bdf5581febcc88927b19af283bd15f0d686bae90d90b3d0d6bf04b0919af29504a8d6eba0ad02a5cab3e5af61ee91a1e560f2a8db833adbd794a301940006029301c99d86e108b1d5cc85090006029301e5f1eed777a5fa9d768f828b3df4a3b114d1b6bb13c5a8e50cb0edbd1c0005029301efa8e701e2b49b7de48f47bbd719948317e99d0caeb1048fbb048de902bcbd01a5fd4bad2d9b17db3005832b0017029301ab010103000604c901c302be02b1ff8ed3dec78f01b7cca2b29f918965ffda9bf4ed853d99b690dfdb8314b39285cac9810aeb83fcbedacb0ad8c8db8cd6b30acb8592db9aa503ceabfeea9e9903c8989eaef2910295b3ffa6928f019a8ed4f8dfb359000704c901d0c985b9b916828c919ff50d9aedd7939304b3cf9d86b104ac8ef5bce902a7b496a0c362bc87b5c161bfbca3873b8ab7d3a72799d8a3bb13d8e7f18d08b8acc2e1410006028b01e88eebcb7884f99976ed88ef3ea5c99d14e1eddf14000504c901badbb907dcd1a303f2dacb01e3e8bf7ec8a347f4cb19a88718000a04c9018de902000f04c90117028b01a70101000000058d1ac902be01b9a699ce9ad6a366f8e3c7f2aff73de288c4de9ce114cbadc1ca89cb0af7f2b3baabf90ae5a19ceae1f10ad7cdcd86b1d703d2d0e6be8ed303ccb5def8f5fb0297fda3f288e5019bc5ccea84f15a000604cc0127ffcea2cab3169c9da1b7c70daac4e0ee9104b8eca0a4db04b1a384e7c302aa92e9f9a163b0f8d38b62b399cf8d3bd0c8b1ed33000604cc01f09890cf08c2aef4eb09000602be01ebbaa6f97993b7d377fa93853eefc1ff14fac0d514000504cc01c9c0b303000904cc01e5f6f57fdec148c9f919c68d0c000a04cd018de902001004cd018101001502be01a101010300050587010201313314018302020101a10190700f01070503011216000504de010f04db01871ac502be02b2f9a987c2bfad01b895cbeaf4d99b66a8b8ad96958f3db1eecea6f38914bba4efb7d1830aefadf5d8a1e10adceba4bc85990acfa2a8c4dcef03cfe4d1f2e0cb03c9ceb6e9acb30296a2e4aba0ad019acc9ba6a09955c5d7b9949527e0b2f3f2ab168af1cecddf0da090fbfbb904b5b0a9a99304aded829cbb02a8aa93c3c962e3b196c361e6b4a3953ba283f3f50194000604cf01e0d6d1a708bbdbfea3090006028e01e99ed4e178b4f1cb779cc4cd3ebeb9d714ea939d13d4f0c10cbfd8ab1c0005028e01f4a1e101e4c3bd7efae947f4cb19b29517fc990cb89d0492df048fbb02beb901a5fd4be92dbf17db3005872b0017028f01a501010000059f07000502c901cb02be01b9f09a8bc7a4e967a1f286b5e9e53dfade83ed8ca314d3ca81a4aee10afca1be99c9eb0ae9c8eeffbbd30adbefe5a0af8503d48b94ddedf903cdedcfd593f10298ed8cb8a8af019c83dc9fa4d351000702c1018fcaf5e19916a58d96e0d50dafeea7a0b304bacfb7e09104b3839998c902ab89f3a1e363d8d18ba162dabfeba73be8b0d3c727b3cacfc713f8909bed08c5e2b0c141000602c101eccbbaeb79c3e8f978aa878f3f88cffd1582efff14000502c101cec39903000502c101f782e901e6d2df018091c348c9f919d0a711000a02c1018fbb02000c02c1012f058d058305001502c1019e010200000599021d0900060701060301030005050103010101020101020307393b020201110f011a02010102260519000f029301059b0200058d1acf02be67f48f83bcddc13eac89828aeba714e48380d8f98d0b84ffd3d885cf0af29893a8ef970ae4b495d4a9e103d6fff19dacc503d0ddb18dcfdd029accddc4e7c3019cfffb89e49756ab9cf486a728afc49c8ee516b6ed81b2f10dbac1b484f704be95e6d6fd04b6c3c1fad502acf885f2e764a881fbcd63a98ca3db3c988196fb27c8d48e9d13eecfa0df08ccc9a7ed05d28ab18102eeede2cf7aa4cbc57989efa33fbaebf91593ced313ec9c8b0cd8c8e507e9fcbb03fc85cf01e88ab30180f7c748c9f919e4db1898d30cc6ff0497d50492df02c1b301a5fd4cc32df517db2e058d058704df04d904d102bb693f2d23150f090705030111059a0102028500130101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block22 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨601,1,true⟩,⟨607,1,true⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block21 (.nil))
      19 3984 0x4eb1a8f02be099fc2928ba3f0fb0591c198a2db85ef0299e58ab3b9a78b01a989b9b8bbfded5df783bbe8b7d938ade8bdbed4cf12e4cdbf94f1c509fda8f9b3d6b709eca8cef2d5bf09dfee81e3e9f903a9e2fde6c7bd03a48dc4fbc79501ffbbb1f0de8b018df6a9f7c2bf3ce9c8ea8a9b24bfabd99fdd14a398a3ae890c958ec8b59f048784edbcb5048090c0c8cd029085a8908f5ad78db08559e4afcee336b4a1d0831e9d84bad711a188e3df07e2f2c2a504a8dc88b102cbd0ebb76ec5cebd6db9dfeb39aef0d1138fd09b12e7fabd0bbcc9dd06aff08903cdaebb01d1e5fb74c6ef45f7a917a7e316f7b50bf3a903fbe303fa9102b0d501a29348c52bc317bd3204eb0287001702a601e901000506dc01d90100051084019b02be09b6baf980c585c7059ea0dfd5d1838b029fa0a98090b89701acacff8089eec15fe08dd5b092dd39b9d58083a4eb13939caad6b6f90a968ac2a2d7f30a84dfffaee59b09f886bdaf95fd03b283c0e0f2d103ac9fffe4f7890284b5a6edab970190d6c0a0a69b690007029b0199f3a1f3f114d5c084cecd0cb3a6b5fbfb04918ce7a9a9048a87a7fca10295a8aebeab5cb88fbfb95bc39584cf37bba2f2ef1ee885959311cdf59ecb07f697a2d904b3b7cc9502d287e0f370d7f5d16fc9abf73abd9db513bf89e75b0005108401d985f106bfd8cd03dba59501d5eec776e88b47a4ed17e1cf18000a108401fa9102000f10840117029b01d8010008108401a502be05a8f0b0c088d68d02a3e782c083dbe101af8acea6b5b78761a2abc0819ecb3aae9a8ce792ad13ba88d9cd868f0aaadbe9d4c3e50a998e92b69cfd0a8c9aef83a5ab03b8f3f8c6ebf703b384dbbcdeff0288c5c8aac0e10192fbfdc2a3fd610007029b01e5aef3e4d714ffb6c0a9db0cccbaa6cc9d0499be8ceedf0492aaa8e7a70299daf3e4ed5df3d1a1cf5cfce9c6e938abe3fac91fa6c5e0c537000610840186a0c8af04bcaec4d302d7b5c2e572bcc0f771abd6813bb3edb313e6cf911e0005108401f0e2d706ccefdb070006029b01a0b178d98d48b5bb1891e90b000a108401fa9102000f10840117029b01cb010100000005830800060de90180a788c780a702a4dbc7cce7c9a301afd0c4c7d7df9561c997eef7ede13ac5c1c2c7f58713c1eb9697fcad0aaeec8b91d9af0a9d97afeaf4f70a909ef8fac28103baa483db9de503b4b2bacea6fd0289af9be9f8a30193b6d6c989f75c0006029e0125f4baeac8851587e7e5ef910cd1bea3c2d7049b94e1969d0493fe8faff5029acbb4ecc75e9991ceed5da1fababb38c2a495db1fb385efcf38000610870189bc838d04be938ff902d8bed6af72ea9ce571d8f8833bcbca9913eec3b31e0005108701f5c28506cfc191070005029e01d9f7937989a748d2b1189bbb0c000a108701fa91020010108701e901001b0de901c5010005108701ab02be05afa09499c3d4db02a6c4d1e6afa4a701b0dcb18a9cafb16296f0cce58c8d3af490ae89babb13d1b08fade8e90ab78cce8c84c30aa5a9ead4a4eb0a98a78ce8fbad03bd849a8481c103b78df8f1b6f9028b82c2e8e7a70194ac88d6d5eb610007029b0192d2d88ee11598cab0f9fd0cdbc69dafcb049ec289e5990497a5dcc191029cacb6fbfb5ee492a9a95dec9ca1df38efa4cbff1fcc868de33700061087018ff2f8c904c1dca6c502dad0fdc373c5d4c172b3bc873bfb83e513feabf713d4f0c10bff80e106d4e3fd2a0005029b01dba4d779e9db498c9d18aedf0c000a108701fa9102beb901a8db08000910870117029b01c4010008108701b102be05b5cff7f2fed3a902a9a2a18cdaeced01b2ae93ee83a7db638bb5d9c8f9cf3bba86cfabe2c913e8d7c58ecbc30ac3bdb2c3c5a10ab1c5c2f2acd90aa4b3aaced1af03c194bbc1978b03bb9796a68ef3028dbfbda78ded0195dc93eb87d9610007029601bff6bcb8eb15b1dea1ca9f0cead29492f904a3c686dbd3049ca1909afb029efdfa93895fd4d3b1835edbcefcd539b2e59db532000b10870199c5a8e304c78a88b702ddecb8a174cee88b73bba28d3cc29a97149688dd1e00051087018d9eeb06dcd89f070005029601dda8fd7afaa949e2ff18cbd50c000a108701fa9102c1b301a8db08000910870117029601bd01000509b001b7010005108701b702be02abfff0b386b5b301b3fff6d1eaa08563fffae6ace7913bfffcf0ce8ad713fffefaefae9d0acfee96fb85ff0abde19b90b4c70ab0bfc8b4a7b103c5a4dcfeacd503bfa0b3dae6ed028ffcb7e5b4b301978c9effb9c7590007029601ed9aa0e2f515caf2929ac10cf9de8af6a704a8ca83d28d04a19cc3f4e502a1cfbdaa9760c594b8dd5fcb81d7cb39f6a5eeeb32000b108701a397d8fd04ccb7eaa902e187f2ff75d7fbd574c388933d89b0c914ade5c31e00051087019bbcf506e4ccc1070005029601dfada37c8af74ab9e118e8cb0c000a108701fa9102c4ad01a8db08000910870117029601b601020300070df101950100060df101f4b5bfeaa2f501b4c5ecf38cc89364a6e795a3b6a73c97a4a6aeedb11487e1b7baa4bb0ad3feb8b89bc90ac1eab8c58cc10ab4c3d2abc48703c6d4e892dec303c0ce92ecaeeb0290e68ba4ebf50197c6f8869fc151c9fc92d9bb26fca697c6a315d3a3b7dff70cfee287ece104aaa0d7f9cb04a2f0aabdb302a2bffeb1f160ead4e5fb5ff092cb9d3a8ce689fd24eeb69dbd01920006108701a6b393db04ce9cb5cf02e29186c97685d7c374f0aa953da18daf14b5d9e51e0005108701a09ca306e79df703e084c301e084857cbb914ad6d718f29d18000a108701fa9102c5ab01a8db08000a108701e901001b0df101a70202040c04040404030102010101014101be01014001a43d1c0301180505a502032200200fe20105d7020004f71a9d02be09baafc2b5eddca505a0b6ec81bcfab102a097c0c9e3a29501acf4c0aca1faf36087eaedf6b68739d1c08ee0d3d1139b95afcaf19b0a9aa6e282b7e90a88f586cff6e109fc96a297bbe703b3b7cbabbda303add1d7c5a7cb0285a1ad9a8b95019192c3e3e9e1700007029b01a9ab83dd8314de89d7b3d70cb8b9819f810492e8ab8aab048bdff5d89302969bb6a8915cdebce2db5be991e4bd37d2a4bb9d1ef4e9cbc911d59cb4f107f9bc88bb04b5a1afaf02d39482e97186d6a36ff7d1b53ad5bf8f13c795851396d1d10bddf38306c2b1d703dceaaf01d6c7a57799b147c2b717ebbd17b0a90c90ed0485cf03fbe302b6c901a4ab49f92caf17db3204f701930017029b01d601000606d701811aa702be05ab8af0fc82f29702a4e08bec819ed301afd3a0dab3f8e561cad9a480b4f13ac6b5c8e6d2f713c291edccf0fd0aaf80d1a8b49f0a9dabd380a0e70a90b382bcad9103baaaf0b891b503b4b99bd5b5cd0289b3a9eebdd30193b8fae885e7630006029e0125f585fdbfd5158891c5dca10cd1d7a9eac7049b9d8df8ed049486adf5c5029acfe582b75e9accabbd5da3b3aaeb38c3949a8b1fb3c48ebf11efcab7dd0889cc83dd04be9c828902d8c4819f72ec80b571dad9b33bccc0a913eeeae313bdc4f70bf5d9d506cfcea1680005029e01d9fac3798b9748d3c1189beb17dfdf0ca9bb048de903fbe302bbbf01a5fd4b8f2d8917db310581270017029e01c901000506d701c7020005831aa902be05ad9bd8ae90f0c502a5d581a6879df901b099b3fd9df8af61f1d5e282b4d33adde6d4b4d2e513c9f7c6e6f0f70ab392cdfce6dd0aa1b6c8d6dcb50a94b8e2c3ddb303bbdbc4d4a29f03b5e7c2f29ee7028a9da998faf90193f3ec9c8bb5670007029e01849895ecff1590c6a8cae30cd6ddb1f9d5049cf4bba8c70495daecaecf029bc0d4e1a55ec09ca0b75dc8d3d2c138d9dde0a11fc089b5bd11f6dc8597088ce8e99704c081ac9b02d9cdcddd7399ef9f72888e993be4a6fb13f6e2a913c5a8e50bfabaff06d2a0e3670005029e01dad1c979bbc548f0c318a5c117e99d0caeb1048fbb03fbe302bcbd01a5fd4bad2d9b17db310583270017029e01c601000506cf01c3020005871aad02be05b1bda792aceda102a7beec9a939cc501b1a5dac2f1f7c362bfcede86b4973b8cc8ebd0d2c113d9c2f99af0eb0abbb6c7a5cbd90aa9ccb483d3d10a9cc4a2d2bdf703bebced8cc3f303b8c491abf19b028bf1a7edf5c50194e9cf8496d1670007029b01a2bcc6c7d315a1afeea7e70ce0e9c297f104a0a39687fb049983e9a0e3029da2b49f815f8bbc8aab5e9394a1ed3986f0eccd1fd99483b91284ffa08b0893a2b48b04c3cc80bf02dbe0e6d973f5ccf372e2f7e53c93f49f1486d1b513d4f0c10c83fdd306d7c5e7670005029b01dbffd57a9ca149aac718b8ed17fc990cb89d0492df03fbe302beb901a5fd4be92dbf17db310587270017029b01c201000506c701058d1ab302be05b7efdda8d6e8ab02aa9dccc8a59ab701b2f894abaff6a163b4c4988cb3bd3bd2dc8ebad28b13f0f484e8f0d90ac7ecbda2e3930ab5ed958786bb0aa8d5c2e8cedd03c2cee9e0f6b103bccf8782ace9028eafa5edadb701969aa3a0a7bb640007029601cff38fcfd115bace96f3ad0ceffbdac59b04a5a99e9789049e81a4cc81029ff583bbcb5ffcabe9995f82f598ef39cacdbf8f3200060296019ab488b9089cf8e4b904c8fbfef502defdcc9374ff99b173eb96973cdba895149eb88713ec9c8b0c92a1d106dfbdad2f0005029601de84e77badab4a81cd18d5ef1898d30cc6ff0497d503fbe302c1b301a9a14cc32df517db31058d270017029601bb0101000005b5020005931ab902be02acfcacf6b798a901b4cace93edf4ff64a9b9d292b2e33c98efb1a4d1d51488a590b6f0c70ad4a2b39ffacd0ac28df68ab9a50ab4e6e2fedfc303c6e0e6b5a8ef03c0d9fcd8e8b70290eda3ece5a90197caf7bcb8a565000602960126fda9d8d7cf15d3ecbfbef30cff8df2f2c504aaafa6a69704a2fedff79f02a2c7d2d89560ed9bc8875ff2d68ff13a8eaa91d124a1f9cdab12afe8f0e708a6cf94e704ceabfdab02e29ab1cd7688e5ef74f3b4c93da2dc8b14b69ed91483c7d50ca0c5cf64000a02960189f97cbeb54ad8d318f2f118b58d0cd5e1049ccb03fbe302c4ad01a9a14d9d2eab17db300593260017029601b40102000005b3020005951abb02be02adf1a2b0bd97cf01b590e1b6d7f4c964d0b69094b2c53cb0a0bcf2d1c314908ae9d0f0c10ad8b4aff4ad8b0ac698ebe0f4f30ab8ecc3868fe503c891bad1b9d903c288a3f5d1d10291d7a397a2cf019885e8f0bdf351ebe8d0ffc1278cbbf184f915dca1a2adb50d8493fb81d304ac86d3d5f104a4d39eb0a902a3b8c2b7836192ebbd816097f6b7c73aa4f3d7e724fddbfaa712b6fabea108a9ebfaa104d091a7bd02e3a3fe8b76b6d4d975a0e9af3dbac2dd14be969f148babc30ca5a6f907d2eeb503e1cbd901e0e0ff7ceee34af5d518fcc718becb0cdad7049e9d03fbe302c5ab01a9a14dbb2ebd17db30059504eb04df04d904d102bb693f2d23150f09070503011105b201020299001f0101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block23 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨601,1,true⟩],609,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block20 (.cons rankNine315Late3Block18 (.nil)))
      18 2029 0x5ab020005811abf02be05c68bf982cebfef02b0a9d8b7fd898b01b6cc9bbb97ebed65b8c892d4add93ceedebeb2cecf14a4f4ea90efc50ae3bcc698c0b70ad18e958fefbf0aa9c3f792dbf503cbe9c28895bd03c5da8785a5950293f2c19ec08b0199a39682dcbf56b6ccfbbedf27b4f784addd15f2dec9c4890d91d2ac8f9f04b0c68edab504a98b84f6cd02a5e6918a8f61f7b0ae855f8aee82f73ae19d828301a10006029601d3f0d5af08b2bb80a504d4f68eb102e693d5b777b19cbd73f4eddf3ce0b1ed14a090cf13eeeae30c93a3c92b0005029601ede3cd01de97af7bb7d34a87e518d7f7189beb0ca9bb048de90485cf02bbbf01a4ab4b8f2d8917bd3105812b0017029601aa010005029601a9020005831ac102be02b1a39dcdc2ada101b79591e1db81c765e189ef968f8b3d8785f5f3d5ed14ad81fcd19ccf0ae7e3bd839ba50ad5ade1a2d8bd0aadd3dbfb81df03cda194abdeb703c78fa0b69dbf0294e0d980d2a10199e0b1b99fbd5f000606e60127c4d5ede79715fbbdf5f29b0d96f1f9f7dd04b2a5fdfd9f04aae7f6e1e702a6dbbc88ad629ebed88f5fb0eae2e53af8d8e88933000b06e601b5e88eef04d6e4c19302e7a2daa577e0f3b774a3939d3cf8d3c714a89bed1e000506e6019890db03000906e601def08d7be8f94aa5af18e1e50c000a06e60185cf02000f06e60117029601a80102000005a5020005871ac502be02b396a7f8ccf5cd01b8a6feaee1acfb66b28da899d1ef3db7d4e4f5e4a914bd9ca1d1f6e30af0b1aad8d1810addecf9c8aab90ab5f3a5cbcdb303d090b8f2f0ab03c9f9d3988e930296bd88c4f6cd019adae8a6a5b965000606db0127e493c0da8b168cfccecebf0da1b195c8d904b5e5dcc2f304aea1dab89b02a8c69284e962ecdbaca35ffce4a2c13ba7d0b495330005028b0112ea9dd3c908bcc2ac8304dac1a6d702e9c0e48178c0a1ab74ffde993da996fb14b8b2a924000506db01a1eaff03000906db01e0a1c97ccbc54ae0c318f5c10c000a06db0185cf02000c06db01300587030017028b01a40102000000058d1acb02be01ba81e1a2aaee8967abd2bddef6853e80cb8bb8fa8314d5c3d992fe810afda68f98e1cb0aeacbde80e5b30ac2a2d484bef103d4b7afddcb9903ce999faaf791029987cfebad8f019c92bac9eeb35885d9e4ebd32893affd86b916a79ad3d8f50db18fff829304bb85aaabb104b3b8aff9e902aba692ffc363e286aac160eedac28b3bee83e6a725d9bea7a31380cad1e308c6c9d7e104e08cbefd02ecedf2cb79cfa699768aced33df1fc8914d0d483149eb8870cb0b2b501c4000502c501f782e901e2abe37ddfb74bb9a119938b18d5ef0cc6ff0497d50485cf02c1b301a9a14cc32df517bd2f058d04f72d001a02c5010597021108040a0204080c01010115260535040601211b020101011805020000000022001406bd01cb02be02b68ebeddfafea701ba88d8ebc9e5b167afbfc9feaa8d3e82f2f998ccbb14d6a6a8b2eee90afddac0d0c6c30aeaffb697d6eb36000806ad01d4c8eaf097c103ceaabcdd9cf90299928cf6c1a7019c98a3d087eb56d98f8d869d2894efc7e4e116a8858bb7fd0db1cfeda1cb04bb9acf8b9904b3cdb0b79102abb1a78dfb63e5e2afa94a000506ad013bf0a1b5ff24fddbfaa712dbaaaa8d08c6f2bec904e0a394c502ecfbbfc379d3eac122000c06ad0113f6e2a904001306ad0148f0c319948318a5c109001506ad01300583030017028b019d0101030006029101cf02be01bb9ceda6afe39d6881e7b1e1d3c93eb4a4b7bacbdf14e6e1bd93c3f50b86b9e9b8c8c70af3cfebefcecf0acb8592db9aa503d7bdf8bdc2ed03d19acecfefc5029af1fbbec1db019d94d2e9ebcf510007029101b4ed88f78d16b9e7a1b3f90dbca4add2af04bee1b9f0e504b78e94a1fd02ad9fd98f9f64b59ddab561bfbca3873c9ff89cd327fcf1b6f7148ad2def108cddaa8d5410006029101ef9e8dc77ab4d9ed76ed88ef3ea5c99d14e1eddf140005029101badbb9030009029101e3e8bf7ec8a349aac719a8870c000a0291018de90200100291018101001502910199010103000a029901871ad102be01bbe7d0a4d987d768abaccda3a0db3ecd9ae1c8ad9d14ef88f5edb9df0b8aeedcb293d50af7fd9caad5ed0acfa2a8c4dcef03d8fa9ee686c703d2d4b48e9ccf029be2f8f0b791019dd3b4f7aced579e93b0959928c4fefde3a716c2e2fee1eb0dc1d4ffa18d04c0c6ffe0af04b8f0d383f702ae9880f7dd64ddaafd9f61e6b4a3953cb88097f9288cecfee51492d5b2d308d192a7ff05e0adcbf502f0b0e2d57ae5cbc7779cc4cd3ebeb9d714ea939d1486d1b50cbfd8ab01bd0005029101f2b39b01e4c3bd7efae949aac719b29518b8ed0cb89d0492df048fbb02beb901a4ab4be92dbf17bd2f0587058304eb2f00130291019701001302910105831ad702be69b080c08693e13f9ce6d9d0bf871589ccf39aeaad0b98fad48a93af0b85f192b6def70ac2d4ebe98ad903ddd3c6d8dbe503d7a5dbbcf4fd029ecbddceeaa3019f9becf2f3f759e3c2f5f89728f8c49dc68516dfb490b5910dd2ec89ecd704c6a483a49d04bec3f5cdf502b1989ab6c765ddb3bced60f2a8db833d84ebd7db26b5a0d49f13b0bbabe708dc8fb18d04ec88c5f902f48590af7c81dae5768f828b3df4a3b114d1b6bb14a89bed0cb0edbd07d2eeb503efa8e701e2b49b7de48f4bbc8919948318e1e50caeb1048fbb048de902bcbd01a4ab4bad2d9b17bd2e0583058104f704d904d102bb693f2d23150f090705030111058f0101028000150101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNine315Late3Block24 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩],603,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block14 (.cons rankNine315Late3Block17 (.cons rankNine315Late3Block16 (.nil))))
      21 2926 0x4eb1a9b02be09b792f3c8d0d7df059ed1ceb6c9a2c3029fb5a1ce9fb3af01acb9c7aef99ee95fe78b9a8abbe539bded8fd38aa31394cf859bd8e10a96e9b99597eb09f8e39c81c18509eca8cef2d5bf03b2a3938787f903a8a189ab95d70284c8a5849eaf0190e186ad82d33e8582dcb7ff259cceb7bb9914d780f492d50cb49a92beb30491b3b0ea91048598bc92bf0292ddc1b3f55bc9eb91a75ad78db08536f98d8ab11ec3a3db8d11b78fd7a907ecdda68704ae97b1cb02cef4b7ad6fd1bd8f6ec5cebd39aef0d1138fd09b12ffe18f0bbcc9dd06aff08903d1f69901d1e5fb74c6ef45f7a917a7e31794b70bf3a903fbe303fa9102b0d501a29348c52bc317db3204eb02870017029b01d7010005029b0104f71aa702be05abd1dfd4e4dfaf02a4febba4ab96cb01afe5bd95e6daad61d4e98c8eb2993accbf87a29e8f13c49582b68a850ab08aa6d0c3f70a91b9c1aeb4b90a84dfffaee59b03bad8e29aebfd03b0bdeb8fbc930289ceee908dcb0193c8a0dea3ff640006029b0125f8fdb9949d158aa99fe0c90cd2ff9386df049bd586acf5048f9bebb69b0298879deee95dad89faa35cb88fbfb93881b996951f8f83a8e111e2b084ed08809aba8304b980bcd702d5b3be8171e6bfab70d7f5d13abd9db513bf89e713aef3ab0bd985f106bfd8cd03d4fbad01d5eec776e88b47a4ed17e1cf17cdf30c90ed0485cf03fa9102b6c901a29349f92caf17db3104f701940017029b01c701010300060d9f01b102be05b6bcc3adfbd28902a9d0e681b4fecd01b2ca8a80eccbfb639af7ab91d4ef3bc3ae80a499a913ebe4d5b6dde30ac590acc1fe810aa681b5e994cf0a998e92b69cfd03c1dae495ffab03b7ab91f8b1c5028de9d5d9ffcd0195f3cc87aab9610007029b01c5f9fac98b15b58aeee1bf0cecd3a8edd904a49be2f9f30497c9a893fd029cbfaaf59f5eeab8fcb55df3d1a1cf38f388cad31fce92fee71286b5d5bb0890b88ad504c282dba102dae883c773cdabed72bcc0f73bb3edb313e6cf9113d697ed0bf0e2d706ccefdb03e084c301d9a0b178d98d48b5bb1891e917fde57b00060d8f0103fa9102bbbf01a7cf4b8f2d8917db310581120017029b01bb0100080d8f01b302be05b8d1f0f3809c9b02aac7d4fab6f9e701b391b2fcd495f163c2c6fe92a8cd3bdb90fef1b1fb13f3daffd0bba90ac9ab948bf0830aaa8fe6dba7ed0a9d97afeaf4f703c38eb1aed08103b8daccf3e2cf028ed5b79bfce70196afbb8fc5ab610007029e01d5acbaeda115bdd1cbaebd0cf1e493cf8b04a5f6dbefd904999f9ad9f7029db0faa9dd5f90a8e39f5e9991ceed3989e5a1f91fdae2f6b5128dd0b2b10893d7cdff04c3e9c7e302dbf2c4d573fbc1c772ea9ce53bcbca9913eec3b313de85c70bf5c28506cfc191670005029e01d9f7937989a748d2b1189bbb1887af0f00060cff0103fa9102bcbd01a7cf4bad2d9b17db310583120017029e01b90101000005b5020005871ab702be05bcfccbfd89b0bf02acb5b2ecbaf09b01b4a084f4a3a9dd6491e6a493d0893c8ad6fc8be39f1483c7d483f6b50ad1e0e39fd4870ab2acc8bfcea90aa5a9ead4a4eb03c5f5cbdff1ad03bbb9c2eac4e30290acfa9ff79b0197a7999ffb8f6d000602930126f491bbb5cd15cedf84c8b90cfc85e991ef04a9accddba5049ccaffe5eb029f949992d95fdc88b0f35ee492a9a939b79ed0c51ff482e5d1129c85ec9d089a96d4d304c7b7a0e702de87c6f174d7ecfb73c5d4c13bfb83e513feabf713ede0fb0bff80e106d4e3fd680005029301dba4d779e9db498c9d18aedf189ac30f00060ce40103fa9102beb901a8db4be92dbf17f9310587120017029301b40102000000058d1abd02be02af99ffd7c0e1e901b5f5ffe7da87bf6588d59d95cba33cd1fff7f3ad95149baad2d18f870adeb199fdaa8d0abed7db9688830ab1c5c2f2acd903ca90b3a9e3af03bfc7f3dcd8810292f09ee5eee90198dae6b8cbe5620007028b01a2a8fca28f15e8b39aafb30d8bb8a9b68504aebdb8bcd704a1ccd7b7d902a1e987b09360cdd7e5b15fd4d3b18339fbb4d6b72099f2ccbb12b1d682ff08a3f59ed104ccebe6ad02e1a78a9b75e2ae8974cee88b3cc29a97149688dd1485aa890c8d9eeb06dcd89f670005028b01dda8fd7afaa949e2ff18cbd518b7a10cc6ff0497d503fa9102c1b301a8db4cc32df517f930058d270017028b01ad010006028b01931ac302be01b7cbfadb90e5a165ffc49697c6bd3d99a8f3daf78b14b38dd19ea7d90aeb81d0db80930acb82edecc1dd0abde19b90b4c703ceab9af3d5b103c3d6a4ceeb9f0295b3c3abe6b7019a8eb3d19cbb530007028b01d0c0bd8ed1168287b096ad0d9aeae9da9b04b3cea39e8904a6ceaf89c702a4bdf5cdcd61bfa799ef60c594b8dd3abfcadca924fed19ccf12c7a699e108add3e8cf04d2a0abf302e4c6cdc576ecef9775d7fbd53d89b0c914ade5c3149cf3970c9bbcf506e4ccc1670005028b01dfada37c8af74ab9e118e8cb18d3ff0cd5e1049ccb03fa9102c4ad01a8db4d9d2eab17f92f0593270017028b01a701000604b801951ac502be01b893a3d6f8af9766a793e9989a9b3db18bf2a88fdd14bb83fbb8859f0aef9cb8a4f2950acf919eded4fb0ac1eab8c58cc103cfdee88ca68703c585dfca9ca902969fa4ede3d1019acaa2d9b7ad539abb8e969f27dff2fdb2e7168ace8ce3ab0d9ffbd4bbcd04b5a99c93ef04a8a4a1cfc102a5afc5828b61e59780d960ead4e5fb3ad6a7b3cf259dc3e1db12cec0f6d708b0f3abf904d48798b502e5d18ed3779b84f17685d7c33da18daf14b5d9e514a4e0f10ca09ca306e79df703e4e3f101e084857cbb914ad6d718f29d18ddc90cdad7049e9d03fa9102c5ab01a8db4dbb2ebd17f92f059504e904e504df01f3001102ad01a5010103001901010d06a201811acf02be01bbbab7f0dda2bd68929f85debde93ebe92d09f8bbf14ea869adfd9950b8899a8a9e2a70ad18e958fefbf0accdba081fbc503d888b88df68d03c5da8785a595029b9ed4eee0bb019dadbdafa7af58dd8ebdcdcf28bb9eb4b2ad16bdadabaa990dbeb4e6e68f04bfbca2a28504a98b84f6cd02a5e6918a8f61f7b0ae8561cef08ce73ae19d828320d2bae4d712b48c90f708b2bb80a504d4f68eb102e693d5b777b19cbd76ffeccf3ce0b1ed14a090cf13eeeae30c93a3c906e085c501c10006028b0197af7bb7d34a87e518d7f7189beb0ca9bb048de90485cf02bbbf01a2934b8f2d89188d2f0581260017028b0197010006028b01831ad102be01bc85a6d7a985b768bbeae9b39fbb3ed78cf2b8acbd14f2aefbbdb9bf0b8ccef4c4a0f50ad5ade1a2d8bd0ad0f98bacc0cf03d9c4fc96e0a703c78fa0b69dbf029c8fe48dd3b1019deca9b2a08d5980c69ed2ed28cbb2efd58716c6aabe84cb0dc3e6a59cad04c1a28cb48f04aae7f6e1e702a6dbbc88ad629ebed88f61f5eea0b53af8d8e88920dfbfc88512bbb98ce508b5e88eef04d6e4c19302e7a2daa577e0f3b777afafed3cf8d3c714a89bed13f6e2a90c9890db06e2decf03e9c39f01def08d7be8f94aa5af18e1e518a5c10caeb1048fbb0485cf02bcbd01a8db4bad2d9b188d2f058301ed00170283019501000502830105871ad502be698f82b0dce2df3f8981b6eaeeb9158380bcf8fa930b95ba8cf99e910addecf9c8aab90ad9b4e281cae303dcbe84a8b4db03c9f9d3988e93029df282cbb99d019eea81b891c959c7b5e0dda928ebdbe69abb16d8a4e3b9af0dcec9a288e904c4ede0d8a304aea1dab89b02a8c69284e962ecdbaca362c3eac7d13ba7d0b49520f9c98ee112ed9abde908bcc2ac8304dac1a6d702e9c0e48178c0a1ab788eb6a93da996fb14b8b2a91486d1b50ca1eaff06e890e303ebe28301e0a1c97ccbc54ae0c318f5c118b8ed0cb89d0492df0485cf02beb901a9a14be92dbf18972e058704f704eb04e904d102bb693f2d23150f090705030111059101010280000c3401058b02030204070107010201010101261a01b60404010101390661710f011c0201011e05058702032800190101000100
      (by decide) ⟨301, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block25 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨599,1,true⟩,⟨617,1,true⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 2105 0x5811abb02be05c1b8e3ef9f9e9b02aeaacfafd6c3e701b5b3968380dbf164e3c58ff296cd3cbbdcd6aaf3fb1493f49ce3d1a90adab8abe3e2830accdba081fbc50aa5918284e7fb03c8e88ecbf68103c49eb5aba99702928ba2adc6e70198a2da99a7ab55ee94eb96cb2793f2cfd3a115e0b1babcbd0d86d0eff18b04acf0a5a5d904a7a6a699ff02a4ecd0a6b561cef08ce75ee2ade1d93ac8f6baf1019e0006029b01c49fa1db08aefed1c704d2ff9f8b02e4ffc5ed76ffeccf73c3bdf13ce0b1ed14a090cf13e6cf910c93a3c92b0005029b01ec91a301de97af7bb7d34a87e518d7f71891e90ca9bb048de90485cf02bbbf01a3e54b8f2d8917b33105812b0017029b01af010006029b01831abd02be05c3d2c29df5ccd102afa3aed5fbc5b501b5fbcf99fda9d3658be4f1fec1e73cd3efddff8df1149bfac9ffd9fb0adedbd4ed88890ad0f98bacc0cf0aa99f8684e9f103ca9ec6f9d88303c5d383e495c50292f8dde2ceb50198dfc2a8c88163000706ec01a3c4a0afe315e989bcd3b70d8bec8ae5a104aeced8f78b04a982bcd7fd02a5e1cae19f61f5eea0b55f889aab8b3ae0a8c6d3320006029301cbd2d79108b2aaaed504d4ecefa102e68e8fc777afafed73f1cfd33cf8d3c714a89bed23000506ec019890db03000906ec01def08d7be8f94aa5af18e1e50c000a06ec0185cf02000c06ec01310583030017029301ad010103000606ec01c102be02b194eda2c5c8d101b78cc1c7f6c59765dca4b697989b3d8495eda7c1dd14ac87a4b7eb9f0ae7a2a6ffd4950ad9b4e281cae30ab1bb8e84eddd03cd8bb7d59c8703c8bca0d5eea10294d3d4ccddd10199d992c789ad59000606e40127c2e7c1e8e715fab9c181ab0d96a2c0cdcd04b28bc099ef04acbae9d3f902a7cbbfd6f362c3eac7d15fd3f3bdef3b8f8cde9724dedcb1b312dab9c1fd08b981e8f104d8c88fcd02e8aba2fb788eb6a974cdf3973da996fb14b8b2a95c000506e401a1eaff03000906e401e0a1c97ccbc54ae0c318f5c10c000a06e40185cf02000a06e40117b3300587050017028e01a9010103000702c3018d1ac702be01b8e5ed8cecaebd66d583dcbc99e93dcccf84a48fbf14c49aac8c85950af48ca29bc6a70ae68ea4819a810abde59a84f3bf03d1aee0dec28d03ccda8c80b3ab02979c86ebf4bb019b8fcaf4ebaf53000606d90127f1dcb3fead1694c1c7c6990da5f491aa8f04b7a6db8e8504b1cfad8df302aaaaaf87b163b8e582bb60c5b99a853bd5a381bd278c89e7a513f1e180bf08c385809b42000702cb01d78089799d808375d8a8bd3df1fc8914d0d48313000506d901b0b2b503000502cb01f5acc701e2abe37ddfb74bb9a119938b10000a06d90185cf02000a06d90117b32f058d04f707001a02cb01059d020c04070107010302013208060101b9020521100f7f1528151010101a050221000701010e06af01a3020005831ac702be02b48ac8e2a485b301b8ecdeee95d08566d8edcbb6d7913dcef4fa879ad714c4fca8d7de9d0af4c0a7df95ff0ae6c1e6e7eae90abe979cb99ed703d1c08d9fdcd503cceba2a2cea30297a6bb9384b3019b95af8ac9c75690ba85d5e127f39ade92f51695aba68ac10da6b3ca86a704b7bbee828d04b1e4a4f3ab02aab5bec79963bcbfc2b360c985ee8d3bd7bfdb8527eb9ef1c913f2bff3d708c3add69301a70006028b01ebe4c7b179a1c2bb75dcda853df4a3b114d1b6bb13eec3b30cb0edbd1c0005028b01edd5e901e2b49b7de48f48d2b1199483189bbb0caeb1048fbb048de902bcbd01a3e54bad2d9b17b33005832b0017028b01a20102030006049801cb02be01b9fff791f1f6e167aad0b4cdc1fd3dfffd85fba7cb14d5a9d7a98d990afd98a6b2fcd30aef8ed3df8ff50ac6c3facadbcb03d4b2e290fef103cfda9bf585a7029984ee8a98f7019c90f685d4fb51000704980192fdb8a89116a6fec9f9ed0db0ff92e2db04baffdbcbc904b5a3cf918f02aca38dfce5648bd9fef76195f8c7c93c8782e5e13200050283011482abcccb08ca92d7d70a0006028301ee869d9d7a8289df76bab8e13ea5c99d14e1eddf140005049801badbb9030009049801e3e8bf7ec8a3498c9d19a8870c000a0498018de902000f049801170283019d010005028301058d1ad102be68a5a4d2afe29f3ec9c997e9baf914ededdda393d30b8a9ca4b0d6d10afc81f79287c70ad38787e4f6f903d8dee1baf29b03d480d2b0d7ed029bd2babcf7dd019dcaa0bea68957bbf48a91cf28c2d1bfc7fb16c1bbbfe0ef0dc0f0bfeda904c0a5bff9e304bac2cebde502af87c58d976582c1d9dd6289a4cde33ccea7b5eb27dbb0dac313ced48fc708d4aa99fd01940006029501f1b8ddff7b92f4d577c786eb3eefc1ff14fac0d5149688dd0cc9c0b307ecf68503faf69d01e5f6f57fdec149e2ff19c68d18cbd50cc6ff0497d5048de902c1b301a8db4cc32df5188d2e058d05814e001502950197010103000d02b70105871acd02be01baca9bbaa49aa367d3f2e7bee3f73e98debe8c88e114ddca94d9adcb0b81c9bff0b7f90af3ba9dd89ddf0acadfa9f2a4e103d5edead092d303d193b4c889f50299f58ce3a4e5019ccfa3c5b0f156d584bad48d28a381e9ceb316aff2e5abc70db6aba39a9104bce3e188db04b785b09dad02ad9b8484af64b3d6d6e561bcdffcdb3c9f80e7a3288afb9fd5148aaaf7e108cdc9a18505dbc4b59902ef98b5d77ab2e79d76e9e0a33ebeb9d714ea939d13feabf70cbfd8ab07cfcdbb03f0def501e4c3bd7efae9498c9d19b29518aedf0cb89d0492df048fbb02beb901a8db4be92dbf188d2f0587058304e904d704d102bb693f2d23150f090705030111059b010100000595021c08040406013f0101bb020101013d0261552c1c01010216050593020302aa00130101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block26 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨599,1,true⟩],619,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 2141 0x5811abd02be05c3ddbcfdf5d1e102afa887ece9a38501b5feb7f4bf9583658dada4a38bd73cd4e7fc958781149ca2d48782ab0adef0f9f6ac990ad18e958fefbf0aa5918284e7fb03caa5d3a7b9b303c5da8785a5950292fcfee4bc850198e1f18d93915691e4e39cf127a4928ead9315e9b4dda7a70d8c8684e4b104aed7aca1bb04a98b84f6cd02a5e6918a8f61f7b0ae855ee2ade1d93ae19d8283019e0006029301cbf7c4a108b2bb80a504d4f68eb102e693d5b777b19cbd73c3bdf13ce0b1ed14a090cf13eeeae30c93a3c92b0005029301ec91a301de97af7bb7d34a87e518d7f7189beb0ca9bb048de90485cf02bbbf01a3e54b8f2d8917b33105812b0017029301ad010103000606ff01bf02be02b0a1999fd7b78f01b6c78f9381a18965b5dddff2bd853ced8586ab8b8314a4acace3d9810ae396868b8acb0ad5ade1a2d8bd0aa99f8684e9f103cbdcd7aeae9903c78fa0b69dbf0293eae7cf828f01999ef2ba8fb359000606ff0127b3ea9dc9b915f290aceff50d91a3b4c39304b0b6bc96b104aae7f6e1e702a6dbbc88ad629ebed88f5f889aab8b3af8d8e88924edfbcca912d3ae82e308b5e88eef04d6e4c19302e7a2daa577e0f3b773f1cfd33cf8d3c714a89bed5c000506ff019890db03000906ff01def08d7be8f94aa5af18e1e50c000a06ff0185cf02000f06ff0117029601ab010005098a01a7020005871ac302be02b293bc85b3dfa301b7d8bdd085b9956686bed7919fe13d9dbf9ad7938714b4bfde9d86ad0aebe09eb4c7af0addecf9c8aab90ab1bb8e84eddd03cecadfbc97e503c9f9d3988e930295c6b9a48ea3019a98f59487f75f000606f40127d39abc82851683c7cc81910d9bde9480d704b3f4dc809d04aea1dab89b02a8c69284e962ecdbaca35fd3f3bdef3ba7d0b49525c9b6eded12e29affe708bcc2ac8304dac1a6d702e9c0e48178c0a1ab74cdf3973da996fb14b8b2a95c000506f401a1eaff03000906f401e0a1c97ccbc54ae0c318f5c10c000a06f40185cf02000c06f401300587030017028e01a6010005028e01a10200058d1ac902be01b9b2c3abcbdda766ffd089ffb3eb3de696b9999f8d14ccdce8b38aaf0af8cfc2f2e2c50aeacbde80e5b30abde59a84f3bf03d2efebd0f69703ce999faaf79102988ff3e3e0c1019bcff99afcdd57e099b0fbbd2882a2e9d6f7169ddabadafb0dabb6a39cfd04b9928bdeff04b3b8aff9e902aba692ffc363e286aac160c5b99a853bee83e6a7279ca686df13fa81a28d08c6c9d7e1019f000702db01edf2cb79cfa69975d8a8bd3df1fc8914d0d483149eb8870cb0b2b51b000502db01f5acc701e2abe37ddfb74bb9a119938b18d5ef0cc6ff0497d50485cf02c1b301a9a14cc32df517b32f058d04f72d001502db01a001000509b7019b0206020202010102050a000503010505010101020301030101012e3c0804040e0006099b01090810100a0202022e05020b000501011106e001831ac902be02b58ab2ccce88a901b9b9b7fae284ff6783bbc49a82e33de8bda8f681d514cdbf8dd280c70af983de82aacd0aeaffb697d6eb38000806dc01d3819fabb8ef03ceaabcdd9cf902989aacb3d5a9019bd5dfe3e8a556b4989aecd32883e1e2e7cf169ec4c58ef30dabf5f6a2c504b9a7a7b69704b3cdb0b79102abb1a78dfb63e5e2afa94a000506dc013bf0a1b5ff27fbe2cf8b13fae0bcd508c6f2bec9140006028b01ecfbbfc379d3eac108000c06dc0113f6e2a904001306dc0148f0c319948318a5c109001506dc01300583030017028b019f010103000602b501cd02be01bacd8da7c2ffd367d5c0a496ffe73e99d9e2c0fff114ddf3a0eafffb0b81dfaa86aa890af3cfebefcecf0ac6c3facadbcb03d5f58e828e8303d19acecfefc50299f9bbce88b5019cd1da80da8151000702b501a3d1d4a5e316b09f92b1b70db6c5f1b7a104bcecd0bd8b04b78e94a1fd02ad9fd98f9f64b59ddab56195f8c7c93c9ff89cd327ebededd9148ad2def108cddaa8d541000602b501ef9e8dc77ab4d9ed76bab8e13ea5c99d14e1eddf14000502b501badbb903000902b501e3e8bf7ec8a349aac719a8870c000a02b5018de902001002b5018101001502b5019b010100000595020c04040101020404037f49310701dc150f6110070914050593020323000e029801871acf02be01bb97d0b982c0f967fef3e6e4f9b53eb2c5bdd695d314e69794c7b1f10b8692acb0a49b0af7fd9caad5ed0acadfa9f2a4e103d7b0e4908c8903d2d4b48e9ccf029aea88f0879f019d90a1b0848356f8ff8a8c9728b3dcd993a916b99786eea50dbbf49ddbe304bed1b4c9a104b8f0d383f702ae9880f7dd64ddaafd9f61bcdffcdb3cb88097f9289bcc91ef1492d5b2d308d192a7ff05ddf3f7fb02f0b0e2d57ae5cbc776e9e0a33ebeb9d714ea939d1486d1b50cbfd8ab01bd0005029c01f0def501e4c3bd7efae949aac719b29518b8ed0cb89d0492df048fbb02beb901a3e54be92dbf17b32f0587058304eb2f0013029c0199010103001002c2010593020005831ad502be01bd85cec6acc2db69838f98ee88cf3f81efc28eebc91580cfebafcec30b9498a3d5a6a10b85f192b6def70abe979cb99ed703dc888bf1e28b03d7a5dbbcf4fd029dd1d3f7baed019ed883fba0d959bda483e8b928e78bfee3eb16d5dbffa99f0dcd83ffcbf904c4abffeed304bec3f5cdf502b1989ab6c765ddb3bced60c985ee8d3d84ebd7db26a4f28fb113a89ae2e908dc8fb18d04ec88c5f902f48590af7c81dae575dcda853df4a3b114d1b6bb14a89bed0cb0edbd07cfcdbb03edd5e901e2b49b7de48f4bbc8919948318e1e50caeb1048fbb048de902bcbd01a3e54bad2d9b17b32f0583058104f704d704d102bb693f2d23150f090705030111059201020000058f021310010702010101010139010601b90402013a04037c44390403011a05058d020302b200110101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block27 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨599,1,true⟩,⟨613,1,true⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 2645 0x5b5020005811ab702be05bcefb1d1f2b78f02acafdeb5b185ab01b49cd2a083e9cd648ff4e790acb93c89c68ad6cdef148397ae9cefa50ad1c78fbecdd70ac3f5b5e693d10aa5918284e7fb03c5ed8594ef9d03c1a791f7b19b0290a7e9bfdcab0197a4acb1cfdf55a6f4fb89ff26f3b3d29fbd15ceaaf4e6e90cfbe6c68abf04a9a297ae9504a3dce8e0e302a2f9cedf8160fdefcaab5ee2ade1d93a98a9accd01a10006029e01b4eedccf08a885f48b04cf91c0bf02e2d7a6d9769d8cf373c3bdf13ce0b1ed14a090cf13d697ed0c93a3c92b0005029e01ec91a301de97af7bb7d34a87e518d7f717fde50ca9bb048de90485cf02bbbf01a7cf4b8f2d8917f93105812b0017029e01b4010005029e01b3020005831ab902be05bf87a69b9e8fad02ada7d9c2c3e28101b4e4cfa7f5bae764b7f39696cbab3ca1c58da793cd148b9784b7dbef0ad5e6f2b183850ac88fdfc090f30aa99f8684e9f103c7a2a690abd703c2dacac085d1029194ca89e7810197e0e285b99d67000708d20182f8a5fcb715d6fbdc9abb0d80fdb7a9bd04aaff92b8bf04a5b7c8c4a902a3ede8938361a4cdb1815f889aab8b3aafc883e7320006029601bc9bffed08abaeeea104d0fdcbbd02e3e4fa8b76cca8d973f1cfd33cf8d3c714a89bed23000508d2019890db03000908d201def08d7be8f94aa5af18e1e50c000a08d20185cf02000c08d201310583030017029601b20100050ae801af01000508d201bd02be02af97cfdce99bad01b5f4c9b7d8dd9b6587eff4a3898f3cd1c392c89f89149b96b0edb5830adea6b895ede10ad0c4b2f48bb70ab1bb8e84eddd03ca8ce887a4cb03c5c1bbd1aebd0292ee8b9dfcad0198d9cdad8c9959000708d201a281cdb6ab15e89dab81df0d8bab99e7b904aeb988cd9304a8ed888bb502a5d69afb8761f288fead5fd3f3bdef3ade85b29b24c09dfbc712caf6c6a908b280e2cd04d4d5e1b902e680a0ef77aae0a574cdf3973da996fb14b8b2a95b000508d201a1eaff07cfcdbb07000508d201e0a1c97ccbc54ae0c318f5c10c000a08d20185cf02000f08d20117029301ae0100050faa01058d02000504a901b1ffc184a1b1af01b7ccc0cfadd0e965ffeb81b5e5e53d99c09ab9f0a314b395b3bdfae10aeb85e0ed8deb0add93b082839d0abde59a84f3bf03ceaccaf9d9f903c9dbe5ababdf0295b4acfc9caf019a8eeea8c8d355000608cd0127d0cfc8cd9916828fe19cd50d9aefedc4b304b3cff9ec9104adfda7b68702a8b2e7978d62e6a2b2af60c5b99a853ba3e1b7e926f18e95ff13e1a0bda308bbfbd18f42000704a901a99b8578b8b3d775d8a8bd3df1fc8914d0d48313000508cd01b0b2b503000506bf01f5acc701e2abe37ddfb74bb9a119938b10000a08cd0185cf02000c08cd0130058d04f705001604a9010502840105931ac902be66f7e68ec8c2bb3de1bda2abc1bd14cb94b68ec0bf0af7e589c4adf50ae9e2ad8ffb830aca8fa684f9a103d2ccadec8fa703cdf68f85a9810297facedabcb1019bc48fa4858d57d9c3dd97ed27ff9dc3e487169c8297b7cb0daab4c1a1ad04b8e6eb8b8f04b38dc6e0d902ab8fb3b39363dabbe6b161b6fef69b3be9bdbdb7279eebe6e113f8bf94bd08c5f6bfd101940007098d01d2959b79c6878976e2dde33ebae19714e8f5dd149cf3970cbef9eb088e8fdd0485e3eb01e4b5fd0197e1b14c91ff19b0d518d3ff0cd5e1049ccb0485cf02c4ad01a7cf4d9d2eab17f92e059304f74e001502a501a1010103000501011106e301831ac302be02b28af58dcfffc701b7d3acd4fce6916683d1d9efffed3d9be49ca9ccdb14b3f6dee399c90aebb9bb98ece30addc6c88892e50abe979cb99ed703cebde988a4a103c9ecedadb0f70295bed8d1e2c7019a94cdd88c8b55c8fddba7fd27d28cd4e9c11682f8e881dd0d9baef1cdeb04b3e4fb99f904ae928debdf02a8bdedb9d562e9f9e8c760c985ee8d3ba5fca5910194000608ed01e1fee1db08bca485a7090006029601e9b6d78d78bcf2af75dcda853df4a3b114d1b6bb13de85c70cb0edbd07cfcdbb03edd5e901e2b49b7de48f48968d1994831887af0caeb1048fbb048de902bcbd01a7cf4bad2d9b17f93005834c0017029601a70101000005a307000504d101c702be02b3fed280afd2fb01b8e5cae6cfe4fd66d4f0d5bac6a93dccc3cceff6ff14c496c4a5a7d50af48a9f8ca1e70ae68ca3be92c10ac6c3facadbcb03d1ae8aaee0cd03ccd9b6bfb0eb02979bd382b9fb019b8fae8fcaef59000604d10127f1d580aced1694bdb98ad90da5f1d5b9cf04b7a5f1e8c504b1cec4efb302aaa9f7d7f163b8d2c7fb6195f8c7c93bd597f7fd33000604d101f1dda7ff08c383b5db090006028e01ebd6bcc9799ce9c376bab8e13ea5c99d14e1eddf14000504d101badbb903000904d101e3e8bf7ec8a348cfc919a8870c000a04d1018de902000f04d10117028e01a2010005028e019d01000504d101cd02be01bac0f8818ca39f67cedf8eeab0833e95d2d5d9b6b514dcc69cc8bce70b8183b4f9b1ad0af2f4eccf928b0ad38787e4f6f903d5d6bca8bb8f03d0fca49ab0d90299e78acbbd89019cc7bee2e98551000704c901a181c1d1ef16aee4b2d8930db5d5eb9ba504bcc7a3deb704b6e997b4f102ad8c87859b64aed7d7896289a4cde33c9c81b49f27bab6b49713ced48fc708cd92bea941000602c301ef8694e37aacdca177c786eb3eefc1ff14fac0d514000504c901c9c0b303000504c901f7d1c901e5f6f57fdec149a5e319c68d10000a04ca018de902000c04ca012f058d058105001502c3019c01000502c3019701000504df010202044301b10e400160603001040201010404160515000704ab010b04a501a1020005871ac902be02b4f9d2bad7aaf101b9afb1bce7ccf766fdf0e8f2b8fb3de590bef7eefd14ccb094fda4ff0af8b7e6f0dfb50aeab4a0b3adc30acadfa9f2a4e103d2e7f7d09fe703ce91b5bbe4c102988b94c9dff1019bcda7f08acd568d8f9be3f92881cc8ac4c7169daaa2a68b0dab99ae96ed04b988ba87cf04b3aeead09902aba18a9dd363e0ae89f161bcdffcdb3bed8285f727e9d9bba113f9d681fd08c6b7939101a70006028601ece7dbdb79cd9ec976e9e0a33ebeb9d714ea939d13ede0fb0cbfd8ab07e6b49103f0def501e4c3bd7efae948cfc919b295189ac30cb89d0492df048fbb02beb901a7cf4be92dbf17f93005874c0017028701a001020000059b0200058d1acf02be67f88ff7f4f2893eaebce1c6919f14e4e9cb97b0b50b85b692c8d2870af7a1f8dec8a10ad7a7b7abaaeb03d79286989bad03d2b5fdca988b029ad7d0c1dd9b019d868288898f56f3a9bcbdf328b18bc09fcd16b7dbdccab90dbb83eadfef04beabf8f5a504b8cbc7b4d302ae84a781d164d6e2ab9b62b0ba8ba93cb487e6dd27ca97b6c513d6bee8d508d0caa0fb05d6e5afd502f098e0a97addcae377f6e6c13f88cffd1582efff1485aa890ccec39907f0c19703f99adb01e6d2df018091c349a5e319d0a718b7a10cc6ff0497d5048fbb02c1b301a7cf4cc32df517f92e058d058304e504d704d102bb693f2d23150f090705030111059a0102028a000a31010595020102050102040405010204020f00050401040101021f5508040320011f011e05059302031300130101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block28 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨599,1,true⟩,⟨613,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block27 (.nil))
      17 3916 0x4eb1a9302be09a79ebb9be7efd70595e6a0f380e8db029bd0b2d5ee88a701aa96d1cd8eebb15ec5bbc7a4d88d38dcf0c4afcebb12f4a5c1bac4e90a85d3cd89f8c309f8e39c81c18509dbdabdb49bb703acc6c4adfdc103a8a189ab95d7028190dc9bcba7018eecec8fa9eb3d9caeab91f724dde8cd8ae114b48fb985fd0c9fa2ef83cb048ab6a58199048598bc92bf0292ddc1b3f55bc9eb91a759be90aead36f98d8ab11ec3a3db8d1199dbe7f107ecdda68704ae97b1cb02cef4b7ad6fd1bd8f6d8b90a539aef0d1138fd09b12ffe18f0bbcc9dd06aff08903d1f69901d1e5fb74c6ef45f7a917a7e31794b70bf3a903fbe303fa9102b0d501a29348c52bc317b33204eb0287001702a301e30100050dab0104f71a9f02be09beaab6c9d1be9305a2d0bae1e694a702a1909997d0ada301adbcf5c1b09b9560b088b2c5b9e139e9d1eb90898713a39ba3dad8ad0a9ec9ece1cdaf0a91b9c1aeb4b909f3e8d284d0f303b4edf9cb99e503b0bdeb8fbc9302868ee2c6dca30191cfa8c3ddf76c0006029e0125b8fbe5c48514e6e19bfb910cbdd3f796d70494c6d2b29d048f9bebb69b0298879deee95dad89faa35b9c96f1813881b996951f8f83a8e111dccfb5e708809aba8304b980bcd702d5b3be8171e6bfab6f99e8d93abd9db513bf89e75c00050fdb01d985f106bfd8cd070005029e01d5eec776e88b47a4ed17e1cf0c000a0fdb01fa9102000f0fdb0117029e01d301000506d701c7020005811aa902be05ada8fafe8ff8d102a5dad9a3e2a1b501b09ce8e2a1add361f3c8b6cbb5e73adef8a0e0b9f113caa88af5bdfb0ab3acb1ead4890aa681b5e994cf0a87f4b8c7d2e503bbe490ce9c8303b7ab91f8b1c5028aa2bd95aab50193f6daefb481670007029e0184f6b9f3e31590fad987b70cd6fce8d1a1049cfef89b8b0497c9a893fd029cbfaaf59f5eeab8fcb55cd59ca8c738f388cad31fce92fee73700060fd80190b88ad504c282dba102dae883c773cdabed70fbb2af3bb3edb313e6cf911e00050fd801f0e2d706ccefdb03d9dadb01d9a0b178d98d48b5bb1891e918000a0fd801fa9102000f0fd80117029e01c60102000005c5020005830b00060dba01bad4d0cbbff302a6cfffd9b2d29f01b0e399b5d1caf9629ad59de69bb53af6b391f0c3d313d29185faebf10ab7c08cb9a29b0aaa8fe6dba7ed0a8bf6e6d586af03bd95aee8b68903b8daccf3e2cf028b8ce8f1ed9f0194b1e4f892835c0007029b01948efdfda91599b2fef0a50cdc84ffa9e3049ed6ffe3a104999f9ad9f7029db0faa9dd5f90a8e39f5cfa9db3d53989e5a1f91fdae2f6b53700060fd50193d7cdff04c3e9c7e302dbf2c4d573fbc1c771a8c18d3bcbca9913eec3b31e00050fd501f5c28506cfc191070005029b01d9f7937989a748d2b1189bbb0c000a0fd501fa9102000f0fd50117029b01c401000604b901871aaf02be05b3de87f5c2ceb702a8baccc4d3b3f301b1effadcb285c562e8eeec9be6d13ba5a8f490d79713e1e2fc85c7dd0abfe7c1d6bebf0ab2acc8bfcea90a93fbc2efedc303bff7eb9cea9503bbb9c2eac4e3028ce1c0aaf2f30195a7f989ce87630007029e01b2c08690b515aaa3cac2810ce695acdae704a2878ef3cd049ccaffe5eb029f949992d95fdc88b0f35dc49fc9f139b79ed0c51ff482e5d13700060fd8019a96d4d304c7b7a0e702de87c6f174d7ecfb7282dec93bfb83e513feabf713ede0fb0bff80e106d4e3fd2a0005029e01dba4d779e9db498c9d18aedf0c000a0fd801fa9102000f0fd80117029e01bf0100050dba01b90200058d1ab502be05ba9394ecf5a49d02ab9abfe5c4c6b101b3c38cd6c2ddb763de95a1ec97bb3bebd9c7c0f4bd13f99ded95d1bf0acca2d1c2a8f50abed7db9688830aa082cd9888a103c48bc5ebb8a703bfc7f3dcd881028fa0c3c0bbb10196d997a3e88d67000602930126e089d2ad8715c3ccbbfccb0cf5adf0e4ad04a78fa5cc8f04a1ccd7b7d902a1e987b09360cdd7e5b15eb3a2eb9b39fbb4d6b733000b0fcd01a3f59ed104ccebe6ad02e1a78a9b75e2ae89738a8ae33cc29a97149688dd1e00050fcd018d9eeb030009029301dda8fd7afaa949e2ff18cbd50c000a0fcd01fa9102c1b301a8db0800050fcd01b331058d040017029301b801020300060fcd01bb02be02adfab386b5d8ef01b5969ed0d3b5a964d3bbd7bcc8a53cb28a9af191e31490d8dea5dba10ad8dde1ae93ab0acb82edecc1dd0aac89d7c0a2ff03c89fa0ba86b903c3d6a4ceeb9f0291dfc6d683ef01988ab5be82935900070293018dd39ec9d915dcf5adb7950d84c6b4edf304ac97bca4d104a6ceaf89c702a4bdf5cdcd61bfa799ef5fa2a68cc53abfcadca9320005029301060fcd01add3e8cf04d2a0abf302e4c6cdc576ecef977491b6fd3d89b0c914ade5c31e00050fcd019bbcf5030009029301dfada37c8af74ab9e118e8cb0c000a0fcd01fa9102c4ad01a8db0800090fcd0117029301b10100070fcd01060dba01efd9bc8689d901b5dccfa483d2cf64fac8bed7adf33cc9c58c819bc51498c1d9ab89970adcf1bbfce1bd0acf919eded4fb0ab08c85cdd6c903c9d0bed4a0bf03c585dfca9ca90292c9f2b2c6d90198c5bfc6e095528e8bf8a297279cebe2d39f15e5add3a0830d89cecbc6b504adefc3ece704a8a4a1cfc102a5afc5828b61e59780d95fc7a797d33ad6a7b3cf24dedcb1b3019200060fc501b0f3abf904d48798b502e5d18ed3779b84f174bec5db3da18daf14b5d9e51e00050fc501a09ca3030005099401e4e3f101e084857cbb914ad6d718f29d10000a0fc501fa9102c5ab01a8db0800060fc50130059504e90500160dba011e0fc50105d1020004f71aa102be09c2a2a280ecf6c905a4e8afab91ecc502a28894a4e389f901ae84f2c9a1ecaf60d886e1cbd8d33a81d0ede0cee513ab9af9f5c4f70aa2e9cfd482dd0a95d3eb88b1db09f7f6d684d2e903b6a39ac6d69f03b1f1a3d890c90286fbc390e6f901928bde97c7b5700006029b0125c8c0b9a0ff14efb283aee30cc2eae8b5d50496a3cdbcc70490f6cb99e10298fbb7a2eb5dd3e7e0f95bc283bab33898d7edaf1f9bf7f5d311e3fcd9850883c3b49904baecc7d502d6c191b37295db916fc7fabb3ad5bf8f13c7958513aef3ab0bddf38306c2b1d7680005029b01d6c7a57799b147c2b717ebbd17cdf30c90ed0485cf03fbe302b6c901a3e549f92caf17b33204f7270017029b01d001000606d401811aab02be05afc5a7aed4efa302a6d4c7dd928b8f01b0e5f7eb8aed89629c97f4b0d9853af7a7f983cf8313d2b7fdd6c5810ab7d4e3e4aecb0aaaa4a3c494bd0a8c8ae7d0b19f03bd9ca1a1ba9903b8e1b6c1b1bf028b90faadd68f0194b48b8b93b3630007029b0194dacfd5b91599dd81cbf50cdc9e9ac793049edfb3c2b10499a7c3d5e7029db5b084ad5f91e5ac8f5cfbd5d5a5398ad6b4891fdba1e48511e7fc83930893e7e2ef04c3f2c59302dbf7f6a573fda7b771aaa1dd3bccc0a913eeeae313d697ed0bf5d9d506cfcea103db9fa101d9fac3798b9748d3c1189beb17fde50ca9bb048de903fbe302bbbf01a3e54b8f2d8917b331058101930017029b01c301000606cc01831aad02be05b1d7f2c8fbefe902a7ca9ee8b58bad01b1acc5d89fed9b62c3b4f891d98f3b8eecc88acf8913daa49883c5830abbea9b819de10aaeb4aee9dbb70a908eeb92dddd03bece8980b4cb03ba91baa39ebd028bfbd299ecad0194efadd5bc99630007029e01a3f9bac6ab15a298e7d1df0ce1a8be97b904a0b894dd93049afe8efbb5029ea7aecb875fb7e4eead5da0e68def39a1bcc29b1fe7f6fa8f11ef8acbb9089788d2cd04c5da91b902dd82f0ef74abd0a571d7c3973be4a6fb13f6e2a913de85c70bfabaff06d2a0e3670005029e01dad1c979bbc548f0c318a5c11887af0caeb1048fbb03fbe302bcbd01a7cf4bad2d9b17b3310583270017029e01c10101000005bd020005871ab102be05b5fd88fdc9f0f502a9b5ccfefb8be901b2b9e1b2c9edbf6391eeffd3d9a33bbdf5e698cf9513e9fcccddc5870ac49589bafc8d0ab6d4c5b4e9ab0a9896f297b6d903c1b1d8bea9af03bcf1c1e6f8b9028dd181f298e90195e5f2ea8de56d0007029301c2b790a88f15b390b3ddb30cebbd85b88504a3e9d792d7049eaba5c6d102a08babd8bb6083e3f2e95deb86ff8339cf88debf2081a1a6a311fda7dc85089dcab28904c9a9aa8502df98e6837588a28172b2868b3c93f49f1486d1b513ede0fb0c83fdd3630009029301dbffd57a9ca149aac718b8ed189ac30cb89d0492df03fbe302beb901a7cf4be92dbf17b3310587270017029301bc0102000000058d1ab702be02ac96d2a0e48cc301b48dcafa88edf56487c68af6d9c13c84c3d3adcfa71481c19be4c58d0ad0d5af91c9cf0ac384e7a5be990aa4a2fcdebc9303c5c78fdb98c503c181cd8cbfb302909189b6dbc3019797dac9889762000602930126f093d0fae515ccc3e5eef10cfadbf0a8f704a8f3fae2fd04a3af87b7bb02a2e1a7acc960f5e2b9c35edab8a8e13a93bb88f524c09dfbc71292d3b4f708a7ad81a304cee08ef702e2b9d5e176939ccb73b9eab93cdba895149eb8871485aa890c92a1d1640009029301de84e77badab4a81cd18d5ef18b7a10cc6ff0497d503fbe302c1b301a9a14cc32df517f930058d270017029301b5010006029301931abd02be02aef7d7c2cd8d9d01b5e1b4c1c7eeab64fd9d9699d9df3ccb91c0c2cfb9149985eaebc5930add95d4e897910acfb5899693870ab0af87a5c1cd03c9dcc6f887db03c591d8b286ad0292d190fb9e9d0198c9c2a882c95b0007028b019df091cdbb15e5f79880af0d89fadb99e904adfe9eb3a304a8b2e9a8a502a5b7a380d761e7e1809d5fc9e9d2bf3ad7edb3ab320006028b01a7ff8de908b18fd0bd04d496f3e902e5dac5bf779e979574c1cee73da2dc8b14b69ed9149cf3970ca0c5cf2b000a028b0189f97cbeb54ad8d318f2f118d3ff0cd5e1049ccb03fbe302c4ad01a9a14d9d2eab17f9300593260017028b01af010005028b0105951abf02be01b6a882aedceebd65a4ba99fad9e93ce2d68fc9cfbf14a0f28598c5950ae1ab8c8586a70ad3c594bbda810ab4b38ae7ee8b03cb8eaed7828d03c6c1dc93f3ab0293bbe8e7b4bb019984e4f2abaf52b094d8c09527ad8efcbead15eeb2fe86990d8f84feea8f04afd6ffce8504aa89b4cdf302a6a9a1c7b1628de0c2bb5feefa8b893aeed3c1bd24edfbcca912af8dd68f08b4b0c09b04d5fec08f02e6e5c08977ccc08374eef0a13dbac2dd14be969f14a4e0f10ca5a6f907cfcdbb03e6ad8301e0e0ff7ceee34af5d518fcc718ddc90cdad7049e9d03fbe302c5ab01a9a14dbb2ebd17f92f059504eb04e504d704d102bb693f2d23150f09070503011105ad01010288001f0101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block29 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨599,1,true⟩,⟨607,1,true⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 3381 0x5bd020005811ab102be05b681a6a5ef9cbd02a9b7b4fdf8e7d101b2baeccbc8be976392bca9fdcd9b3bbea4999894dd13ea8c88b2dc9f0ac49da586ef950ab6dcd6bcb7e30aa5918284e7fb03c1b4b782a58703bcf49ce9bda1028dd2d49afcd10195e6e7d68cad54bc8592f78d26c2d59691e715b3a18ca6ab0cebc787b0cd04a3ed82baef049eaecccaf902a08d8cb3f36084aee6d15ee2ade1d939cfb5d79701a10006029e019de5f4fd089dd0e7f104c9acf2cd02df9af7fb7588fda973c3bdf13ce0b1ed14a090cf13bdc4f70c93a3c92b0005029e01e79aa501de97af7bb7d3479f9d18d7f717dfdf0ca9bb048de90485cf02bbbf01a5fd4b8f2d8917db3105812b0017029e01bc01000508da01bb0100050afc01b302be05b896bc979af3b702aaae99e5b08cf301b3828fbce9d4c563ba88ccbad9d13bd68594a39c9713f281dc8bdedd0ac8b7ded6fbbf0abaf1ddddc9a90aa99f8684e9f103c2e7f4f2a99503bea5f4c9ede3028ebeacc4cbf30196a2d1d0e3876100060afc0126d286aeafb515bbe78bc5810cf0d7ba8fe704a5c7e8dacd04a0879aa6eb02a180949dd960aadc89f35f889aab8b39e6b79fc5330006029b01a589fcf708a0f5cdd304cb96d5e702e0a799f175b7ddfb73f1cfd33cf8d3c714a89bed2300050afc019890db030005029b01eaf6dd01def08d7be8f947bbd718e1e510000a0afc0185cf02000f0afc0117029b01ba010203000611af01b702be05bcc0e7f9f2a1ab02ac9be3b49ed7b701b490d59fac81a16489a191b4f2bd3c85c78ab9ab8b1481ed83bde3d90ad0ecd1f794930ac39bec9fecb50ab1bb8e84eddd03c5cef0d2b1b103c189a48acee7029095dd97eab701979aa5c690bb6100060af70126f0e8deead115ccf38a82ad0cfaf89fce9b04a8fdb59a8904a3b8b5decf02a2e6a3f1a560f7b6d0b75fd3f3bdef3a94bab0a12492c0aae512b3d28ceb08a7bf999704ceea9c9b02e2bfdddd76959f9f74cdf3973da996fb14b8b2a95c00050af701a1eaff07cfcdbb03ebe28301e0a1c97ccbc547f4cb18f5c118000a0af70185cf02000c0af701310587030017029301b501000811a701bd02be02af8091eac4c79d01b5e6bdf38fc4ab658085f8ec97df3ccce9fbdac1b91499cdfec8eb930addbbfee7b9910acfdb8283a1870abde59a84f3bf03c9e9aaa2bddb03c59eababe0ad0292d8e694d89d0198cde3b694c95900070aef019efca7c3bb15e6c587deaf0d8aa9b7ebe904ae8de7f9a304a8c29ef2a502a5bfbbaed761eabeba9d60c5b99a853ad9bf89ab26f18e95ff13c8bfd8b908b1adcabd41000706ce01e4c3bf77a1c19575d8a8bd3df1fc8914d0d4831300050aef01b0b2b503000506ce01f0a9e101e2abe37ddfb748c9f919938b10000a0aef0185cf02000c0aef0130058d030017028e01af01000511a001a9020005931ac302be01b7bca6c6f387b565f6eae0a3bd813d948cecfbd7e714b1aef9d3f2cd0aea8babd7de8f0adc9a97e6d5d90aca8fa684f9a103ce83e3f2ca8503c9b3b2ccf1f302959bef91c683019a81a1a698d75700060ae40127cd8ff09ca516809785bab10d99dad089b704b39e9ad8bd04adcc8885fb02a898d2ec8962ddc6a48361b6fef69b3b9ec3e2b5279eebe6e113dfc1a0e708bb9bfbe34200070d860189a9a178ade38b76e2dde33ebae19714e8f5dd1300050ae401bef9eb0300060d8601f1bf01e4b5fd7ef3a9499fa719b0d50f000a0ae50185cf02000c0ae5012f0593030017028e01a801000504c001a7020005951ac502be01b883c9b8949de3669eb782e0c9b73dabede886dfa114b9a4cdacf58b0aeea5e5a7eab90ae0af9f87e79f0ace9daa84fb9703cfb7a1e2ce9303cae58aada2b5029687c7bb95a5019abd8ba0efb1578db1ebb19127dcc188b9f31688dd84d9870d9eeb82e8d104b4f980f89b04afa4d5e1ed02a98bdad5ef6383f3c7a561dcebbfcd3bb5c5aae327ae8b81d713e7978ea108bec0e1c5019f000602b201ea95cb9778dcc3dd7790efc53ed382f114f180fb148babc30cc3e6fd1c000504c801f6b48901e58edb7fa4cf49bbe119bac318becb0cdad7049e9d0485cf02c5ab01a5fd4dbb2ebd17db2f059504f72d001502b201a6010200060da5011208d201af020005831abd02be05c39ad78ce9eac102af8bb7ced1f6e501b5eda1af97c7a36583e7efc5fcf73ccf8b8fdd97e1149aaeaff4b2cb0addef98afaef90ad08dd9f8cedf0abe979cb99ed703c9fab2e58fd303c5af9dfdc4f50292e384efefe50198d3bbccaff154dde39be3a727a0b7c6ebb315e7ad8af4c70d8ae7ecf99104aea2cefddb04a8d6eba0ad02a5cab3e5af61ee91a1e560c985ee8d3adbd794a32798cc9dff13c99d86e108b1d5cc8501af0006029601e5f1eed777a5fa9d75dcda853df4a3b114d1b6bb13c5a8e50cb0edbd07dcd1a303edd5e901e2b49b7de48f47bbd719948317e99d0caeb1048fbb048de902bcbd01a5fd4bad2d9b17db3105834c0017029601ae0102000005ab020005871ac102be02b0fce3949aa6c101b6fe88a5dccaa765d4a186de8ceb3cffadb79eee8d14aab9e7dfcfaf0ae6b5949299c50ad8c8db8cd6b30ac6c3facadbcb03cce786dbb39703c8989eaef2910294bdeab6ebc10199cd829ebbdd65000706b001bfd8acb3f715f8dbdfe3fb0d959db9bbfd04b1df9393ff04ac8ef5bce902a7b496a0c362bc87b5c16195f8c7c93b8ab7d3a732000606b001d8e7f18d08b8acc2e1090006028b01e88eebcb7884f99976bab8e13ea5c99d14e1eddf14000506b001badbb9030005028b01f2dacb01e3e8bf7ec8a347f4cb19a88710000a06b0018de902000f06b00117028b01aa010203000606b001c702be01b8d7a2d7c48eed66ccf6e9c2a4d93dc7e0f2c1afcf14c2cafbc0bac50af39e8de6b9b70ae5a19ceae1f10ad38787e4f6f903d18a84cce8bd03ccb5def8f5fb02978682e1a58b019b83ac99cdbf51000706b001eec9c4e0dd1692e1df8b890da4edeca09f04b6f9f9b5b504b1a384e7c302aa92e9f9a163b0f8d38b6289a4cde33bd0c8b1ed32000606b001f09890cf08c2aef4eb090006028301ebbaa6f97993b7d377c786eb3eefc1ff14fac0d514000506b001c9c0b303000906b001e5f6f57fdec148c9f919c68d0c000a06b1018de902000f06b10117028401a301000604a501931acd02be67c5cccca6bcc73e9094ade3f19114dadc8fa1a5db0b808787bad9a90af1f9dec8edaf0adfca94ff92a703d5ad82be9de303d0d39fc2f9e50299ce9b8bded5019cb9d694dfa156ebd3e2c4f7289dbadd8dc316ace7deb2970db4be9f84c104bc94dfd6eb04b6b794929d02acf1bdd1ff64a5e9f0d562fcd0d3fd3c96d990b327e1f6b79913e5dcf79908ccb1a6f50193000706e601e5e2a77aa1f68d78d3d4f53fb9bae1159393cb1483c7d50cd8a5ad1b000502a201f9fa9901e885ab0180f4df499fa719e49318b58d0cd5e1049ccb048de902c4ad01a5fd4d9d2eab17db2e059305812e001a06e6011004cc01871ac302be02b1f6c9c0ffe9c301b7c792c0ccd8f565fcedeafff8c13d97dbc099c8a714b2c995b3988d0aeadda1b19acf0adceba4bc85990acadfa9f2a4e103ce9f8b90b3c503c9ceb6e9acb30295aca0a3b8c3019a8aaeb0919755a19fadbbdb27cfbbbbf5e51681bdbdddf10d9abebed1f704b3bfbfc5fd04aded829cbb02a8aa93c3c962e3b196c361bcdffcdb3ba283f3f527b7e6e4d313e0d6d1a708bbdbfea301a30006028b01e99ed4e178b4f1cb76e9e0a33ebeb9d714ea939d13d4f0c10cbfd8ab1c0005028b01f4a1e101e4c3bd7efae947f4cb19b29517fc990cb89d0492df048fbb02beb901a5fd4be92dbf17db3005872b0017028c01a7010103000602b901c902be01b9a183d281eac766f5f3e6b9f48b3de0abf0d5f8ed14cae3faf1fdcf0af7cbaab386a50ae9c8eeffbbd30ad7a7b7abaaeb03d2c3e3bbd7b703cdedcfd593f10297f5bbd781a1019bc1a193f2bd51000602b90127febfb18097169bcdf0c79b0daa9590aadd04b8dcb08e9f04b3839998c902ab89f3a1e363d8d18ba162b0ba8ba93be8b0d3c727b3cacfc713d6bee8d508c5e2b0c142000602b901eccbbaeb79c3e8f977f6e6c13f88cffd1582efff14000502b901cec39903000502b901f5acc701e6d2df018091c348c9f919d0a711000a02b9018fbb02001002b9018301001502b901a101000502b9019b02100808020201014101a70a08040101221c634020211a020301181c001102be01058d1acd02be01bab4c5c6fda1fb67c7ede0a992ef3e91c1ecff8ba914db95f9d583e30b80a5e3cca0810af29893a8ef970adfe896b892cf03d5b7a199b5ab03d0ddb18dcfdd0299d4adc2b9cd019cbd8b88bcb95686b9c880a9289eab89bf8b16ada693bfbf0db4e3d8bfd904bca19dbff304b6c3c1fad502acf885f2e764a881fbcd62fee586b53c988196fb27e6ceced113e6949af108ccc9a7ed05cfd6e7af02eeede2cf7aa4cbc578d6a5ed3fbaebf91593ced313ec9c8b0cd8c8e507e6d1d503fc85cf01e88ab30180f7c748c9f919e4db1898d30cc6ff0497d50492df02c1b301a5fd4cc32df517db2f058d058704df04d704d102bb693f2d23150f090705030111059d01010000059702040901020404040404030201360701020101842d0c0201400180403d03011c050202af00170101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block30 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨599,1,true⟩,⟨607,1,true⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block29 (.nil))
      19 4015 0x5ed020004eb1a8d02be099bca81ebdcb595058fa98f9fb3abe10298ed86c4a8a58501a8c1b78fb1e3835dcf8296e2e1d73895e7dabba18112dccd9e93e0ab09f988eee3b69909eca8cef2d5bf09dbdabdb49bb703a8adcfcbe7b303a48dc4fbc79501fecec9adbe85018db9efeecd913ccfd4c1d7f524afe5f49b93149ac6eb9da70c8ff7a6deb10485a7e29fbb048090c0c8cd029085a8908f5ad78db08559be90aead36b4a1d0831e9d84bad71199dbe7f107e2f2c2a504a8dc88b102cbd0ebb76ec5cebd6d8b90a539aef0d1138fd09b12e7fabd0bbcc9dd06aff08903d283fd01d1e5fb74c6ef45f7a917a7e316f7b50bf3a903fbe303fa9102b0d501a29348c52bc317b33204eb028a001702a301ec01020300061088019902be09b2b985e798dd89059c839fd5e38985029ea5fba4e1a8b901abe3c9fcbab1ef5fb7a98ca0b89339a198d493bba5138b889c86beb70a91dff1c5db9d0a84dfffaee59b09f3e8d284d0f303b0cad0c1f3df03ac9fffe4f7890283c6b0a7c5b9019098f095fbf5690007029e018a86f3aebf14ccd995b6a30cae82a6ba95048fabb7be87048a87a7fca10295a8aebeab5cb88fbfb95b9c96f18137bba2f2ef1ee885959311c6b595c507f697a2d904b3b7cc9502d287e0f370d7f5d16f99e8d93abd9db513bf89e75b0005108801d985f106bfd8cd03d9dadb01d5eec776e88b47a4ed17e1cf18000a108801fa9102000f10880117029e01db01000506d701cf010005108801a302be05a6ceadade096e302a2eadccabbc0cf01aec084acd6f3c960f8f498e995c53a95ac8ef2a6c313b1e484fbb7c10aa6a8b3ecfa8b0a998e92b69cfd0a87f4b8c7d2e503b7b891a4a8d903b384dbbcdeff0287d4f0e2cbcf0192bdb0b6e2f3610007029e01d5a2b2d3f914f6bde3a0b50cc78bbbc6d30497d993ecf10492aaa8e7a70299daf3e4ed5df3d1a1cf5cd59ca8c738abe3fac91fa6c5e0c537000610880186a0c8af04bcaec4d302d7b5c2e572bcc0f770fbb2af3bb3edb313e6cf911e0005108801f0e2d706ccefdb070006029e01a0b178d98d48b5bb1891e90b000a108801fa9102000f10880117029e01ce01020300070dea01830100060dea01ddb08c92e6a902a3def0859aabed01af85dce9c380db619fd081de8ecf3aacc9cdebd5c913b9c399f99cc30aaab6f4a880a10a9d97afeaf4f70a8bf6e6d586af03b8e7d1b8808b03b4b2bacea6fd0288be97a1cced0192f7f0bdaad95c0006029b0125e4a7f2c1eb14feebbfcf9f0ccc8da695f90499af8cdcd30493fe8faff5029acbb4ecc75e9991ceed5cfa9db3d538c2a495db1fb385efcf38000610850189bc838d04be938ff902d8bed6af72ea9ce571a8c18d3bcbca9913eec3b31e0005108501f5c28506cfc191070005029b01d9f7937989a748d2b1189bbb0c000a108501fa91020010108501e901001c0dea01871aa902be05acfbb5c8f885b502a5c796fad882a901b0918de39b9aff61ed87d3c880e33adb84cbdeb3d513c981c3f4e6c70ab2d3f59e8ccd0aa5a9ead4a4eb0a93fbc2efedc303bbc6d1dfaeef03b78df8f1b6f9028a90e49fcfa90193ecf0cabaa5630007029e0182b2f29dcf158fc6f8acf30cd690fbb4c5049cdafebc970497a5dcc191029cacb6fbfb5ee492a9a95dc49fc9f138efa4cbff1fcc868de33700061088018ff2f8c904c1dca6c502dad0fdc373c5d4c17282dec93bfb83e513feabf713d4f0c10bff80e106d4e3fd2a0005029e01dba4d779e9db498c9d18aedf0c000a108801fa9102beb901a8db08000910880117029e01c701000506c401c10200058d1aaf02be05b3a8bde48ff48702a8a3d1aaf4c48301b1e29799dfc2b562e19b8ea6ec813ba0dd88cac0e713e09f82ee95cd0abeffb6cf9f8f0ab1c5c2f2acd90aa082cd9888a103bfd5929ab58503bb9796a68ef3028cccd7dcd38301959cb0de91d7670007029301afc3b1e7a515a8d08db9b10ce596bba2b704a1dce98bbd049ca1909afb029efdfa93895fd4d3b1835eb3a2eb9b39b2e59db532000b10850199c5a8e304c78a88b702ddecb8a174cee88b738a8ae33cc29a97149688dd1e00051085018d9eeb06dcd89f070005029301dda8fd7afaa949e2ff18cbd50c000a108501fa9102c1b301a8db08000910850117029301c00102030006108501b502be02ab808bdb9185dd01b3b3a0d0a3e9eb63d5aec985d79f3be6b5c5b6cdf913f7bcc1e7c4d30acbaaf880b1d10abde19b90b4c70aac89d7c0a2ff03c3e3d2d5bb9b03bfa0b3dae6ed028f88cb99d6dd0196cbf0f1e989590007029301dcd3f1b0fb15c1d9a2c5ef0cf49bfb90a904a6ded3dae304a19cc3f4e502a1cfbdaa9760c594b8dd5fa2a68cc539f6a5eeeb32000502930106108501a397d8fd04ccb7eaa902e187f2ff75d7fbd57491b6fd3d89b0c914ade5c31e00051085019bbcf5030009029301dfada37c8af74ab9e118e8cb0c000a108501fa9102c4ad01a8db08000910850117029301b90100060df201950100060df201f49f95eff0fb01b3f8f98d8ff6fd63fc8ab1fad0a93bfdd384affcff13ff9bd6e5a9d50acfb9b8bbb7e70ac1eab8c58cc10ab08c85cdd6c903c59392e992cd03c0ce92ecaeeb028ff1f1d8d7fb019786b0f8b0ef51a79ca8e4d526ebd9b19eed15ca86fef4d90cf99de5dfcf04a8b4cccac504a2f0aabdb302a2bffeb1f160ead4e5fb5fc7a797d33a8ce689fd24dedcb1b312af8dd68f08a6b393db04ce9cb5cf02e29186c97685d7c374bec5db3da18daf14b5d9e501b60005108801a09ca30300050bdf01e084c301e084857cbb914ad6d718f29d10000a108801fa9102c5ab01a8db08000a108801e901001b0df201ab0208040c040809010202013d0301842d0404040101221e017e4220110701020203012024002610830104f71a9b02be09b6abfa8080f9cb059e98b5c78edfff029f9ce08c98cddb01acaaeceddbc89d5fdef5aeddc4c939b8f9cf9ec2df1392fdefdfc0f50a95faab95e7c70a88f586cff6e109f7f6d684d2e903b1fe8eb1f7ed03add1d7c5a7cb0284b288d194db0190d4da90d2cf6c0007029e0199b88bcc8d14d59f94d4f90cb392d999af0491869ddde5048bdff5d89302969bb6a8915cdebce2db5bc283bab337d2a4bb9d1ef4e9cbc911cdd99dbf07f9bc88bb04b5a1afaf02d39482e97186d6a36fc7fabb3ad5bf8f13c795851396d1d10bddf38306c2b1d703db9fa101d6c7a57799b147c2b717ebbd17b0a90c90ed0485cf03fbe302b6c901a3e549f92caf17db3204f701930017029e01d901000504b901cd020005811aa502be05a8e7f5bef4ceb902a3e3b2ad9fd8bd01af88b7e7f9b58b61a190e4b59dbf3aadbda2d391d913b9e9e0f185f30aaacbb1deafb10a9dabd380a0e70a8c8ae7d0b19f03b8eebb9fbabb03b4b99bd5b5cd0288c2a3c689bd0192fa93dfe8e9670007029b01e4f2e5b89b14ff958dd88f0ccca6a1e8890499b7b5f883049486adf5c5029acfe582b75e9accabbd5cfbd5d5a538c3949a8b1fb3c48ebf11e7fc83930889cc83dd04be9c828902d8c4819f72ec80b571aaa1dd3bccc0a913eeeae313bdc4f70bf5d9d506cfcea1670005029b01d9fac3798b9748d3c1189beb17dfdf0ca9bb048de903fbe302bbbf01a5fd4b8f2d8917db310581270017029b01cc01000604b901831aa702be05aaf7e8d6efb1ab02a4d7f680d4a7b701afcead99ffb1a161c7fcd5c6e2bd3ac4e4b3aabb8b13c1cc918e93d90aaedbccd3a4930aa1b6c8d6dcb50a908eeb92dddd03ba9ec49be1b103b5e7c2f29ee70289abf5ddbab70193b4ec89a0bb630006029e0125f3fec49ad11587c6a5f2ad0cd1aa96de9b049b8e87ca890495daecaecf029bc0d4e1a55ec09ca0b75da0e68def38d9dde0a11fc089b5bd11ef8acbb9088ce8e99704c081ac9b02d9cdcddd7399ef9f71d7c3973be4a6fb13f6e2a913c5a8e50bfabaff06d2a0e3680005029e01dad1c979bbc548f0c318a5c117e99d0caeb1048fbb03fbe302bcbd01a5fd4bad2d9b17db310583270017029e01c901000506cc01c5020005871aab02be05af97cf86e4f78f02a6c0fda7bdc5ab01b0da97fe8ba9cd6295d4b7e9ecb93af3b2d4d98def13d190f1c8afa50ab6fc82bd8dd70aa9ccb483d3d10a9896f297b6d903bcfed694af9d03b8c491abf19b028aff9a8c9cab0194aa9cdc8fdf670007029b01929681dfbd1598a8d6a6e90cdbb280cabf049ebbaaee95049983e9a0e3029da2b49f815f8bbc8aab5deb86ff833986f0eccd320005029b0111fda7dc850893a2b48b04c3cc80bf02dbe0e6d973f5ccf372b2868b3c93f49f1486d1b513d4f0c10c83fdd306d7c5e7300005029b01dbffd57a9ca149aac718b8ed17fc990cb89d0492df03fbe302beb901a5fd4be92dbf17db310587270017029b01c40102000000058d1ab102be05b5c7a8ced59fe502a99ec8a1dbb29901b2abf8949d9e8f638a988b9ebbb33bb9a886df8a8513e8b8829fd8d70ac3acd39bebfd0ab5ed958786bb0aa4a2fcdebc9303c18ef189a3ff03bccf8782ace9028dbc90d2af990195daa5d8b6d56a0007029301bfb99e86df15b1bc9ef5c30ceabddfacf504a3bf9fe4a7049e81a4cc81029ff583bbcb5ffcabe9995edab8a8e139cacdbf8f32000602930192d3b4f7089cf8e4b904c8fbfef502defdcc9374ff99b173b9eab93cdba895149eb88713ec9c8b0c92a1d12b0009029301de84e77badab4a81cd18d5ef1898d30cc6ff0497d503fbe302c1b301a9a14cc32df517db31058d270017029301bd010100000005931ab702be02abfc939bf99f8701b3fdd8aaaf92d163fedbded38aad3bff9db8e5869b13ffdf92f782890acfdda3facaa30ac28df68ab9a50ab0af87a5c1cd03c59f8bfe98e103c0d9fcd8e8b7028ff98798c28701978aaed4ddcb620007029601ecdcbaae8115cacfe7c49d0cf9c9be8fab04a8c394dab904a2fedff79f02a2c7d2d89560ed9bc8875fc9e9d2bf3a8eaa91d12492c0aae512a7ff8de908a6cf94e704ceabfdab02e29ab1cd7688e5ef74c1cee73da2dc8b14b69ed91483c7d50ca0c5cf63000a02960189f97cbeb54ad8d318f2f118b58d0cd5e1049ccb03fbe302c4ad01a9a14d9d2eab17db300593260017029601b70101000005b5020005951ab902be02acf0d6efadee8101b4c3cddcb58ee764a5c7cfe4cfab3c96c4c9bcafcd1487c1c3948fef0ad3edbeefbf850ac698ebe0f4f30ab4b38ae7ee8b03c6cf94fabfd703c288a3f5d1d10290e2d9aff3810197c586fe959d51c8fab1d0ef26fbe89990b715d380ffdebb0cfecdb385bd04aa99e6acbf04a4d39eb0a902a3b8c2b7836192ebbd815feefa8b893aa4f3d7e725ddacf68713b6fbf2cd08a9ebfaa105cfd6e7af02e3a3fe8b76b6d4d974eef0a13dbac2dd14be969f148babc30ca5a6f907cfcdbb03e1cbd901e0e0ff7ceee34af5d518fcc718becb0cdad7049e9d03fbe302c5ab01a9a14dbb2ebd17db30059504eb04df04d704d102bb693f2d23150f09070503011105b40102000005a90208040a020408050103010203310e01b00e033c0183411908100807011a0505a5020302c000230101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block31 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨599,1,true⟩,⟨607,1,false⟩],609,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block30 (.nil))
      21 2702 0x4e91a8702be099092bfedfea19b0588fc87849bbd8f029690cc948be3ab01a6f0add8edbbcd5cdaeedc83f6b937d08f9dcf93ef12c5afdf9ab1a509ecddadb2a3d709e08cf6d4cdd109cfd3b38c80d903a49f8f90e19d03a084a7c6ef9b01fc92d5f0baab018c8aafdaf5df3c84b982b2bb2482d5b4d1bd1481bdd690e90c80f1e6f0bf0480a5f7d09503fb958ceee3028db3e4f98159e6cca8ab58cf8d8d8335f0e0fecd1df7c48db91192cd9fcb07d9a0928b04a3aea6bf02c8b5b0d96dbcbaf36c83e48b38e7da9f12f7f3b512e096cf0baeabd306a7fbe701db000502a601cfe1d573b6a145a0c7178aed16edf70beeb303fa9103f6ed02afd701a29348a72bb117b33204e927001702a601f501000504c901f3020004eb1a8902be0993f796af88eae1058b89a8efbde5fd029783ff9dbf879101a7b5ccaba5ead75d81aab4bfd7db37e799b98cce9d12cd88bdd9c4df09f0e8b8f9ccd509e492e3c5dea309d3d2b6afc2bb03a5cdbdd399c703a1b0f6c1f4e101fcfba4fedc91018cc4bf9bdded3c9dadb0bac12491ceb6d6a71489e4bae8eb0c85efbcf28d0481fabefbaf03fce7c3d6b9028ea3c8d2b35a8bedc69158f3efbd9936878ec3d71e83f9ecdb1199dbe7f107dcb8f7b104a591b48d02c9bdd2bb6de9f0e96cb0cdb138ffa3ad12ffe18f12e7fabd0bb3878906aacb8503cdaebb01d0b7ef73e69345bda51794b716f7b50bf3a903fbe303f6ed02b0d501a29348c52bc317b33204eb0289001702a301f201000504c10104f71a9502be09aad39db5c8a4850597d8f3f38bdb91029cb8b1d5f2ddf501aad58499f885935ee890c7a69fa738f1d6ddfdacb112fb9cf4d4b9bb0a89aafea5c2c909fcb5f0ecc28f09ebccca84cd8703ade3d4e1ebc303a9bcd0a496850281eeffd4a6f5018fa19ca0cec16c0006029e0124eba4c2f3a314bbcd96f8f70ca3e1c0fbe1048bf5eafecb0486d68cc4bd0293c29eeadf5bebb4f8f55ad0bdde9d378d9fe2931ecebca8a711c4b399d507efcdd79504afe485e102cfef9d876ffab4ad6ebdc5953a8cda8113aef3ab1396d1d10bcfabcd06baa6b903d6d1cf01d4bd8b7685bf46e9d917cdf317b0a90c90ed0485cf03f6ed02b6c901a3e549f92caf17b33204f701940017029e01e101000504b901d5020005811a9f02be05a29b9d8bb7a7b702a0f9b184f390f301adaf9db691f0c560a8bb81d185d139e589e7b0d09713a1d8cd909add0a9de2b88a8fbf0a90d391a295a909ffc7dab695f103b4cbbdae859503b09bdb8bb1e30285fa8b9bcff30191c3e9e4d787670007029b01b681cd8bb514e58f8eb1810cbcd5ef83e704949ccfd6cd048ef29ecaeb0297f191a9d95da5db8df35c88a9cf8b37fd83bbc51f8cc984d111e7fc839307ffc9d1d304b8d3c9e702d598c5f171ddc1fb709dd3d33b82c7c713d697ed13bdc4f70be6f4db06c7b2cf670005029b01d7ec8d77f4f947f9af17fde517dfdf0ca9bb048de903f6ed02bbbf01a7cf4b8f2d8917db310581270017029b01d401000604b901831aa102be05a4a8bef6d9d0a502a1ece48ea6b4d901adf4bc88ca9fcf60cef6da8ce6f339fc9482ee8ac513a9b1abcfae970aa1edc3d1b8bd0a94d8fe93a5fb0a83c6ddd9d7d303b5f9ebf0bdbf03b1c8aa86b7a90286e2daa9f1d90191fdf9a5bf95630007029e01c4facf909f14edb5f389830cc1d3c585b50495f19781e70490c4d5b2c10298e0f5838b5dcafcabd95cad8bffa13893b180cf1f98fee3f311ef8acbb90882e2b6f904bab6d7b502d6a0e7d3728af7f170cabcf93b9a90d513de85c713c5a8e50bebd09106ca81ed670005029e01d8c2a778a4eb48968d1887af17e99d0caeb1048fbb03f6ed02bcbd01a7cf4bad2d9b17db310583270017029e01d101000504b901cd020005871aa502be05a8c382cd9ea28102a3d3caa18cfca501aefef9adbafde3619bee8b84a9b73aaaa8b9e8ffa113b8e2e8cdd58b0aaa83dae08ab90a9ce4d7f5c79f0a8bc4e4a0db9703b8d6c8f5ae9303b4a1c7fcc2b50288b3f8c6b5a50192f298a78fb1670006029b0125e2ecd399f314fe83bcb9870ccbcef188d104999aa5d89b0493e9c381ed029ac0bcb5ef5e95bee7a55cf6d0dfcd38c08c8ae31fb1eaa2b711fda7dc8508899481c504bdfcf2d102d8b1ab9772e5e3dd71a48fc53bc9a2f113ede0fb13d4f0c10bf586fd06cfa0a9680005029b01d9eedb7984cf48cfc9189ac317fc990cb89d0492df03f6ed02beb901a7cf4be92dbf17db310587270017029b01cc01000606cf018d1aab02be05aeeae88f859ccb02a6ade3bda6e7d701b0ced5a4e48b81628fa194b7cd9d3aefc78ca1aeab13cfed848b8fb90ab6a4fdb685b30aa8f69ec8f9950a97c1ee8ba0bd03bce1d4bcd79103b8a7b4edd387028aede5f19ad70194a0c6e9c7db630007029e018fd7d9a8b11596f7eac18d0cdac7f38dbb049e97fbd9e90498e0e7b8ef029d8fe7c2855f85a2c0d75de4f7f08f398394da812492c0aae51292d3b4f70892deb1b704c3a69bbb02dbca90bd73ee85bf72aacbb73c8ffe9b1485aa8913ec9c8b0c83999f06d78e83670005029e01dbf1a97a94a549a5e318b7a11898d30cc6ff0497d503f6ed02c1b301a7cf4cc32df517db31058d270017029e01c50101000005bf020005931ab102be05b592cdd0ec979502a987fcd9c0d38901b29eb19c8d989f6382d49deaf1833bb4e5ded9ddb513e6f79fc8c9e70ac2c6a08c80ad0ab587e59cab8b0aa3bef7f5e5e303c0ece084808f03bcada1dee3d9028da7d39c80890195cef5ac80856d0007029601bcc2dfb6ef15afec98c9930ce9c0f592a504a395d1dbb7049dd88beff1029fdf92ce9b5ff5869a895ed39f80d139c69da99f320006029601a7ff8de9089ca8e1a904c8cfc4a502dee2f5e374f6a7a173b187a93cd6d9c5149cf3971483c7d50c91abc106defbdd2f0005029601ddf3f77ba3fb49fbfd18d3ff18b58d0cd5e1049ccb03f6ed02c4ad01a7cf4d9d2eab17db310593270017029601be0102000005bd020005951ab302be02a9fbafe2f3f6ef01b2e3cfeec5c7a963a98ff6a6d2a53bcbeffa9797e313eecffe87dda10ac6d1abd3a9ab0ab98dd28dbbdd0aa7bdfb99a7c503c29b8ec6b8b903bdd9f0d9e99f028e90a2aaa1ef01968984ece89365000602830126cbbbe1bbd915b892fda1950ceebecb93f304a4ea9986d1049faac2d7c702a0cef6a7cd609aa7b7ef5ef881b0e739dccaeea924c09dfbc712af8dd68f089fc1c6cf04cab2d1f302dfeb97c575a3dd9773ddf0cf3ceea2d314a4e0f1148babc30c9686f706e1cafb03dcf69701deca917bd3ed4a98db18ddc918becb0cdad7049e9d03f6ed02c5ab01a7cf4dbb2ebd17db30059501940017028401bc010200000005a11abf02be658ff6898d99f13cd6ad9f87f5f7149ce4b582d1fd0adf93f0ff9f9f0ad1b0dfb49fc90abfb88eeeb29103cab1a5d58ab503c5e5cabc8ac3029383fcffecd30198e5e1f1d8e750e3e0978ca127a591edd8d515e9fbd9b1a10d8cb0cf9dc704aee5c589ed04a9998bc5cb02a5edccbff961f9eeead360d4cfd1eb3ae2dc8ce525aec58c8913cbc9aef708b2d6a6b305d6e5afd502e69ce29177b4a0db75eae8b33dfbd9a714d3f38d14ba82d70cb2abbb07fdfd9f0490e3e901e2cfad0197e1b14bc58f19978518f7bf0cf89b04a88903f6ed02cb9f01a7cf4eef2fa917f92e05a104e504df04d704d102bb693f2d23150f09070503011105af0101028700270101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNine315Late3Block32 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨599,1,true⟩,⟨601,1,true⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 2563 0x5b7020005831ab702be05bc9bf2a4c3d68702ac8bfa8fd3ee8301b4879689b2a8b56483fe859bfa813c82b28390e2e71480e68185cbcd0ad0a4f5c5f18f0ac2d4ebe98ad90abe979cb99ed703c5b6fcc1fb8503c0f1cecdd8f3029087b18dfd83019792a9c0d3d753f2c8dc9ed126eee2b8eda515cbe1ade7b10cfaa0e8a4b704a8e0a2e1bd04a39bc8d4fb02a2d6fa918960f2a8db8360c985ee8d3a91b283b526e78185b913b0bbabe708a78792e301b00006029b01e2ad86a1768f828b75dcda853df4a3b114d1b6bb13accc830cb0edbd1c0005029b01efa8e701e2b49b7de48f46e1a119948317cb8b0caeb1048fbb048de902bcbd01a4ab4bad2d9b17bd3105832b0017029b01b6010203000608d401bb02be05c0c9ba888bc7bb02adfaf4a884fa8701b596c5e4e9afd164d3d1b881d3ad3cb297a1cde59b1490dd8b99f7890ad8e0899891a30acb8592db9aa50ac6c3facadbcb03c8a0838885e103c3d7869eb3b70291e081eb9d8701988ad6adaccb61000708cc018ddbd8bb8115dcfa86bd9d0d84c99dbeab04ac98b4bfb904a6cfa68a9f02a4beb4e99561bfbca3876195f8c7c93abfd7aed132000608cc01bff2ba9b08add5cfe7090006029301e4c79acd76ed88ef76bab8e13ea5c99d14e1eddf14000508cc01badbb903000908cc01e3e8bf7ec8a34799cd19a8870c000a08cc018de902000c08cc01310587030017029301b10101000000058d1ac102be02b0e1abcccecc8d01b6edcdadfbfabb65cb8ec49a99af3cf9ef8fa9a8e914a8cfdab8b8a30ae5b8e6d3c1c10ad7cdcd86b1d70ad38787e4f6f903ccbdccf195eb03c7ef99d7bb9d0294a4faf78d8d0199bf99d0b1f962000708cf01bc91c7efcb15f6df8bbdff0d9485eda59904b1accf8cb304abdcf29a9502a799cceda762b399cf8d6289a4cde33b858fafbb2781dda4b113d7858fe908b7cbabad410006028e01e7eeb98f77fa938577c786eb3eefc1ff14fac0d514000508cf01c9c0b303000908cf01e5f6f57fdec147ee8f19c68d0c000a08d0018de902000f08d00117028f01ab01010300070aeb01930100060aeb01c4d4f78ec5a566c2cbd0b2dfb13dc1c6fd84ecb714c0c2a9d6f9bd0af291c48ef1df0ae49687b1c9890adfca94ff92a703d0db96daa5f503cc87ad90c3830296e9f482fd93019af3dcf3b7a74c000708d001eac7b7a4951690c490bee10da3c2bd8c8704b6c0e9d9ad04b0eabeaa8b02a9f4e4f1b963a6f6fb9362fcd0d3fd3bcac7b0a532000608d001e5dcf79908c1c186f30900070aeb0195d7d179879d9b78d3d4f53fb9bae1159393cb13000508d001d8a5ad03000a08d00185ab0180f4df48c2d119e4930c000a08d0018de902001008d001810100160aeb010906c101951ac902be66eab5a9e5cc873dd9b9cca3add114c8bdeee18f9b0af6af8df881e90ae8ae9aead0ef0ae3e0c487f0e103d28fd9fdaba303cdba88f8f0a50297d69cb1cd95019baff3a9e3e1569f9799acb727fa84878b83169990bce9d70da8d6d7d98104b89cf2c8ab04b2c4ad84dd02aae8c29dbf63cdc0df9563a38a80db3be1da85f327bef497d913edb599df08c4e8a5b50193000706c901a2e1e779b6a0cd7982c4a33fd28dd7159baf9d13f1f6950cdd9c1a000602a401fd97d101e8dfbd0181a6e948dee719ee95189fcd0cdad7049e9d048de902c5ab01a4ab4dbb2ebd17bd2e059505812e001d06c9010f06c401871abd02be02aef3c0c7a8a89501b5def3c4b1e4f364fbeaed8db8873ccaa6c1bba1d11498e295e98b9b0add82dbf1d5e90acfa2a8c4dcef0acadfa9f2a4e103c9d69ed0c7a303c58bb896f4a50292cdabfd91950198c7b4f097e154b5afbf93bd279daaeda78315e5d0d995d70d89e3cf8d8104adf6c584ab04a8ab99e8dd02a5b39ce9bf61e6b4a39561bcdffcdb3ad785e1f32785f48e8513c7d7a0d108b180e9b501a30006029601e5d5cde7779cc4cd76e9e0a33ebeb9d714ea939d13bc80870cbfd8ab1c0005029601f2b39b01e4c3bd7efae94799cd19b29517ddef0cb89d0492df048fbb02beb901a4ab4be92dbf17bd3005872b0017029701af0101000005a907000504b201c302be02b1db86fefce2a701b7b6d0ffb1a1b165f3d7d4fef68d3d929affe5e0bb14b0deaacccae90ae9e0c29dbac30adbefe5a0af850ad7a7b7abaaeb03cdf5c0df93c103c9a5a1e08fd7029593a6eca5a70199fcc09fdbeb59000704aa01cbf3a1e0e115ffc084c3fd0d99a6b5f5cb04b38ce7a79904adbaeafcbf02a88fbfc1f562dabfeba762b0ba8ba93b9cd9c0b132000604aa01def395bb08bafac087090006028f01e8fe95ad78aa878f77f6e6c13f88cffd1582efff14000504aa01cec39903000904aa01e6d2df018091c347ee8f19d0a70d000a04aa018fbb02000c04aa0130058d030017028f01a801000504aa01a301000504aa01c902be01b98eaebab0ddef66ebc4bcf0b4933dda8fbe909fa514c8dabfb08ab70af6bea8c99f9d0ae8bda1fc819b0ae3efc4e4b0f503d294e2eddfdf03cdbf8ba9ab890297d9a1dbb9b9019bb1cbcf9ff551000604a20127fabbd69abf1699afaff2a30da8e99cde9504b8a389ca8704b2cabc90a102aaebe29aab63cecbb3b963a49499f73be2ad9eef33000604a201edd0ebcb08c4f496d9090006029b01eca6dcf379b7c9d17983ecdf3fd2e6a3159bcce114000504a201ddae8703000904a201e8e2810181a89d48c2d119eeb90d000a04a2018fbb02000c04a2012f05930583050015029b01a201000604a2010b049e01a50200058d1ac702be01b8c8d8a29bef9d66c4e9f6c8afc93dc2f2e0decfdf14c0fbcaf4eff50af2aff9b1acc70ae4b495d4a9e10adfe896b892cf03d0e5a8bb8eed03cc91b1f1b8cb0296effed6d5db019af78dbeafcf5599c9d3c2df27ebb6d5c38d169181f6cff90da3e7c796af04b6cd97dce504b0f6dcc19302a9fba4eb9163a98ca3db62fee586b53bcbede29d27b4a0daf713e6949af108c1d8e9bb019f0006028701eb9dcde97989efa378d6a5ed3fbaebf91593ced313d38e8d0cd8c8e51c0005028701f782e901e88ab30180f7c747ee8f19e4db17fa850cc6ff0497d50492df02c1b301a4ab4cc32df517bd2f058d2c0017028701a401020000059f020005931acd02be67bdb695ebddd73e8ba0c0a7858114d98aeae2acab0aff97f1bdfa990af18bd790f1bf0aecbaa4aeee9103d587fb94d3b303d0aec7dafb950299b7fd8cb285019cada986f19155fde3e7f281289aa494879316ab85eed9a70db3b6dc82b104bbe7c9abbb04b68ab7dccd02acd9dcec8f649df4a48563f39ba5eb3c91f8fc8327afcebaef13e3e9d5b908cbdab6a505c8c89f8902eec8e7b77a98a2bd79e49cb34085bda715acbf8d13ea9c930ce7bfbb07dce29303fbd2b701ea9bad01828f9948c2d11a838518969b0cd5e1049ccb0492df02c4ad01a4ab4d9d2eab17bd2e0593058704d904d704d102bb693f2d23150f090705030111059e010289000b2b01059702120a020408070102020201390701bd03251404027d44210f0504081a05022100130101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block33 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨599,1,true⟩,⟨601,1,true⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block32 (.nil))
      17 3704 0x4f71a9502be09aab5d1ff94fccd0597c8bbe38bd3b9029cb1abf3ce91bd01aad0e79295a48b5ee5e3fbefb0bf38f0a2b0dcb6d912fae0e5c9bcf30a898b86d7ccb109fc96a297bbe709f7f6d684d2e903add9829d99bb03a9b28bb2becd0281e8ce91c2bd018f9dd689dde96d0006029e0124eaafddf79b14bb8ca5fb8f0ca3bac9fd89048be8edff830486c9a096c50293bbb5adb75be991e4bd5bc283bab3378bf1898b1ecddba1bf11c4b399d507efb4dcdd04afd6978902cfe6f49f6ff7d1b56fc7fabb3ad5bf8f13c7958512feaff70bddf38306c2b1d7680005029e01d6c7a57799b147c2b717ebbd1792df0c90ed0485cf03fbe302b6c901a4ab49f92caf17bd3204f7270017029e01e10100050b8d01d50100050fc3019f02be05a28ac3cf94adcf02a0f29cfdada5eb01adaaf7e4e7fd8d60a689d4b9e1f939e3d2cca2d4af13a19bc48bc6e50a9dc1ffd8b0970a90b382bcad910a8c8ae7d0b19f03b4c0d59dbadd03b09180e9b9db0285f3ccdebceb0191c09cb4be9f610007029e01b58afb9afd14e4cd99e4a90cbcaea988ff04948fb8add5048ee59895a30297ea9a80c15da3b3aaeb5cfbd5d5a537fbd2808d1f8be6b8f911e7fc839307ffb0a4cb04b8c5beff02d5908c9971dad9b371aaa1dd3bccc0a913eeeae313a4f2810bf5d9d506cfcea1670005029e01d9fac3798b9748d3c1189beb0c00090fc30103fbe303000f0fc30117029e01d40100050fc301d30100050fc301a102be05a497dee4e2f2ed02a1e5cd98f3c3c101adf094dbdef5a760ccc4b2fbebeb39fadc9ecaa78d13a8f48a98e2af0aa1ccfea5aac50a94b8e2c3ddb30a908eeb92dddd03b5eeffb78e9703b1bdcbc19f910286dc99a188c10191faaabd84dd610007029b01c483cdeef714ecf3e492fb0cc1abefa4fd0495e3fab6ff0490b7c9e1e90298d9faf7c35dc8d3d2c15da0e68def3891fefea71f989bf0eb11ef8acbb90882c8ffe104baa8c6fd02d698aacb72888e9971d7c3973be4a6fb13f6e2a913accc830bfabaff06d2a0e3670005029b01dad1c979bbc548f0c318a5c10c00090fc30103fbe303000f0fc30117029b01d20100080fc301a502be05a8b2958ffffda902a3ccadcffffeed01aefacec9cce5db6199b9efffffcf3aa8efc399ccc913b8a596b399c30aa9e2fbbf9fa10a9cc4a2d2bdf70a9896f297b6d903b8cbd3eab58b03b496e0f0e9fd0288adb2a69fed0192eec6ce91d9610006029b0125e1f4f396eb14fdc0f8f09f0ccba6fbdcf904998cfec9d30493dcacfaf5029ab9bce5c75e9394a1ed5deb86ff8338bed8fadb330005029b0111fda7dc850888fab68d04bdeed6f902d8a8e7af72e2f7e572b2868b3c93f49f1486d1b52400050fc30183fdd306d7c5e7070005029b01dbffd57a9ca149aac718b8ed0c00090fc30103fbe303000f0fc30117029b01cd010006029b018d01000508ef01aed9e6d0ebcd8302a6a6bea2d2d7ef01b0caa5aeb1cea9628cea8bc69da53aee8cba90c4e313cfaee8daeca10ab683f7a68eab0aa8d5c2e8cedd0aa4a2fcdebc9303bcd6d2b7afb903b89cc0f89a9f028ae797ee82ef01949cf0e7e5935d0007029b018edeeb92d91596b4d7fc950cda9fceb0f3049e8ac4e5d10498d3c1e0c7029d88dfcacd5f82f598ef5edab8a8e13981dff5a9320006029b0192d3b4f70892c4c7cf04c397eef302dbc1c2c573eb969773b9eab93cdba895149eb8872300050fc60192a1d106dfbdad070005029b01de84e77badab4a81cd18d5ef0c00090fc60103fbe302c1b301a9a10900090fc60117029b01c501000506b50105930200060b8d0181b891d79cdd02a980cef5a5b0f101b299fc9396b6f763809aa78cbafb3bb3a9b187bcfd13e6b8bb82beff0ac2a4f38cfdb50ab4e6e2fedfc30ab0af87a5c1cd03c0e1d184a9e703bca2a0ffcac1028da0fdb5e5f10195cb9b81b8cd5c0007029601bbc8e38ec715afa8b7888b0ce998a184ed04a3888b81cf049dcad6c699029fd882afd35ff2d68ff15fc9e9d2bf39c4e6eff732000606d401a7ff8de9089c8ed99104c8c186ed02deda9ddb74f3b4c974c1cee73da2dc8b14b69ed92300050fc101a0c5cf06e7b4f307000602960189f97cbeb54ad8d318f2f10b00090fc10103fbe302c4ad01a9a10900060fc101310593030017029601bf0100050b8d01bd0100050fc101b302be02a9f3ff90ebcec701b2df998a8daf9163a6d585cec4ed3bcab383af8fdb13ee91818fdac90ac6aff1d9f7e30ab8ecc3868fe50ab4b38ae7ee8b03c28ffb9dfda103bdceebd7aff7028e89c9f8b1c7019685a989ff8b59000602830126cac1b5e2c115b7cf81b6dd0cee95e7a0eb04a4dccd8af9049f9d8892df02a0c7e3a6d56097f6b7c75feefa8b8939db93ee913300060283019eb1a4db089fa7b4a7090006028301dfe2bc8d75a0e9af74eef0a13dbac2dd14be969f1400050fc101a5a6f903000504be01dceaaf01e0e0ff7ceee34af5d518fcc71000090fc10103fbe302c5ab01a9a10900090fc10117028401bc01000606dc01a11abf02be658db5bcdb80993cd4ecf19d808f149ca4a5df80850adef1e9a7d5f70ad18f83b2b1b10acccb9ff5f8ff03caa5f8b7f1fd03c5daabe690bb0292fd9587f7cb0198e1fdbda5ff50e1e08ae1c927a495a5da9d15e9b6bfcec90d8c878cc8df04aed7d9c2f504a98bb1de8302a5e6a8f0e161f7b8a5cb61cddcdec53ae1a1e3ad25adced1f113cb8ba18f08b2bbd7ab019300070dbe0193f2b977b1a69376feb8fd3ec9aac914ede3c314a092a10cc1eef507fde3f70495faa701e4eba30198a29f4ca3e119b6cb18d7f90cf89b04a88903fbe302cb9f01a9a14eef2fa917bd2e05a104eb4e001502ba01af0101000005001c0dbb0105c5020005811aab02be05af939af9ec81eb02a6bf8bc6c0c9f701b0d986f78d92e1629583eceaedfd3af382a7d9dbcb13d180e2c8c9990ab6f3bacf90d30aa9c3f792dbf50aa5918284e7fb03bcfbe8efdaf103b8c1a7dbc9a7028afdbef69cf70194a9a2fac8fb53d195aae49b2691f6da8491159897a3e5ed0cdba7c8d6db049eb7edc7c9049980b0b58f029da0ca88e55f8aee82f75ee2ade1d93986c281e101a10006029e0186dd8dab08939bdbd704c3c8a4db02dbdec99d73f4eddf73c3bdf13ce0b1ed14a090cf13a4f2810c93a3c907cfcdbb03e79aa501de97af7bb7d346c58b18d7f717c1d90ca9bb048de90485cf02bbbf01a4ab4b8f2d8917bd3105815b0017029e01c401000506d701c3020005831aad02be05b1a5d29397d7c102a7b4da889cb7e501b19fcfd1ddeea362bc9e82dee7f73b8ac59b9fa4e113d8ecb3dfe1cb0abb88cafcf3f90aadd3dbfb81df0aa99f8684e9f103beadc3d4a6d303b9f19ed3d5f5028be88effb0e50194e4c19c8cf153f2c8dc9ed126a194b6e2b315a0d2baefc70ce0b1bcf69104a090befcdb049ad6ec89ad029e92c0a8af5fb0eae2e55f889aab8b399da6bba323e4e2da83128df7fa810896bcad8504c5afe09102dce9b9d774a3939d73f1cfd33cf8d3c714a89bed13accc830c9890db01d10005029b01e8dcef01def08d7be8f946e1a118e1e517cb8b0caeb1048fbb0485cf02bcbd01a4ab4bad2d9b17bd3105832b0017029b01c201000508e50105871ab102be05b5cac0c5ef82ed02a99ff78bd493c101b2ace186ffa5a7638ad2aec6dbeb3bb9cb82aab78d13e8c3d68e92af0ac3b2ebd8bac50ab5f3a5cbcdb30ab1bb8e84eddd03c190f99dbe9703bcd18cc3ef91028dbdaf91d8c10195dafddf94dd54b5afbf93bd26bfcff09ef715b1c8e982fb0ceac5a5b4fd04a3c1e1e6ff049e83e3b1e9029ff6ace7c35ffce4a2c15fd3f3bdef39caefaea726c3b0c59d1398faba8d089cfdcfe101ac0006029e01deff9acb74ffde9974cdf3973da996fb14b8b2a913bc80870ca1eaff07d2eeb503ebe28301e0a1c97ccbc54799cd18f5c117ddef0cb89d0492df0485cf02beb901a4ab4be92dbf17bd3105874c0017029e01bd0101000005b70200058d1ab702be05bc81e691f283ef02ac80e2d0e7dd8b01b480bb96f1b7ed6480a0f0a2c9d93c8093dcfb92cf148086c9d3dbc50acff29ce1e4b70ac2a2d484bef10abde59a84f3bf03c5a689cba1bd03c0e0f1ac94fb028ffd9fad948b01978cd8c3e0bf5599c9d3c2df26eda986b9dd15cafaaea0890cf9e382939f04a8cbd686b504a38796aec302a2cc8fc6a160eedac28b60c5b99a853a8f9cdaed01a60006029601afdef3cf08a6dfc3eb090006029601e29febf9768aced375d8a8bd3df1fc8914d0d48313d38e8d0cb0b2b51c0005029601f0a9e101e2abe37ddfb747ee8f19938b17fa850cc6ff0497d50485cf02c1b301a4ab4cc32df517bd31058d2b0017029601b6010005029601b1020005931abd02be02aee1ce95fba6d501b5d495a6e3cab364f5efb1feb7c73cc6dcb7cbee911497c9bd99a4db0adcb1cdeb8ea90aced282bdb0af0aca8fa684f9a103c9bb99f984e303c4f0d694bae50292bd8fc8cfd50198beb3a8aca155fde3e7f281279b829cd4c315e4abf3bd970d8980def1c104add5caa5eb04a88ac9ab9d02a5a1f2a4ff61e0d0e1d561b6fef69b3ad3ca87b301980006029601c6c3ad9108b0c1b7f5090006029601e5c0bda77795bf8d76e2dde33ebae19714e8f5dd13ea9c930cbef9eb1c0005029601f4f1bf01e4b5fd7ef3a948c2d119b0d518969b0cd5e1049ccb0485cf02c4ad01a4ab4d9d2eab17bd3005932b0017029601b00102000005af020005951abf02be02afd79cd7d794c301b69ade81b4a5f5659d89c7f2b1c13cde9fab91b7a7149fb58eb0bd8d0ae0c6de98f1cf0ad2e1e7a5d6990ace9daa84fb9703caecf4ddd0c503c6a0cd8cc7b30293a7dfd1e3c30198f9d1c9f097569f9799acb727aa9ff9b2e515ece78ac6f10d8e8ad390f704afae9bdafd04a9e184ffbb02a693e8c4c96286cdc1c361dcebbfcd3aeaaec0f5268aa7ebd513ce8fc0a708b3e289a305c8c89f8902e6cbade177c3e4cb7790efc53ed382f114f180fb13f1f6950cc3e6fd07dce29303f6b48901e58edb7fa4cf48dee719bac3189fcd0cdad7049e9d0485cf02c5ab01a4ab4dbb2ebd17bd30059504f704d904d704d102bb693f2d23150f09070503011105ae01020299001b0101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block34 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨599,1,true⟩,⟨601,1,true⟩,⟨613,1,false⟩],615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 2975 0x4e91a8102be0984ccc29789b9fd0582c6fa8ce8e7a90293b0d8f39ad0ed01a59d9bdedce3db5be5c8a6b3c5cf3789deca9ef6c912adf4ee8aa7c309e0a29dc6b9a109d3e1e3fe93f709cfd3b38c80d903a08bb4c2938b039bf5f6d4dbfd01f9d3d2daf1ed018ad991c0dbd93bb8beae82dd23d58be8b4eb13e894e4d69f0bf1d9a2e6f903fb9de0f7d303f693b59cf5028adef6dbc758f4fcf3ed58cf8d8d8335accaf8db1dd1d4a6cf10d9d8dd9b07cfc1c88d049df9e0f902c595edaf6cb1f9e56c83e48b38e7da9f12f7f3b512c8b9e90baeabd306a7fbe701db000502a301cfe1d573b6a145a0c7178aed16d1810beeb303fa9103f6ed02afd701a29348a72bb117bd3204e927001702a301ff0100050bad0104eb1a8302be0988acb3bacfe7e70584d1c7a0c8e4ab0294a2f9fbd686b701a5e1e2e3e6eaa15c8bd3a99cd7bd37a0cbcbf7ce8b12b5c3eed2c4d909e4a893a2ff9309d7e2c1d589b509d3d2b6afc2bb03a1b886b6aab1039da0eb9cade701fabb9dba99b7018b92d7bce3bb3bd1939a868723e3f1f683d113f0b188d7ad0bf6d0d2819b03fcf09bab8903f7e3e1e5cf028bcdccfea55999eeffb758f3efbd9935c2dc99a11dddfaaabd1184b08eff07d2d6a897049fdacf9b02c69ce2dd6cdef69f6cb0cdb138ffa3ad12ffe18f12d093eb0bb3878906aacb8503cdb6ab01d0b7ef73e69345bda51794b716dab30bf3a903fbe303f6ed02b0d501a29348c52bc317bd3204eb0286001702a601fb01000504c901eb020004f71a8f02be099eebdb8ff5fae3059191969788d2b70299d0c0aebac7f301a8fd8d82a391c55df095ba93c2d138a9d9d68bdb9712e39df283f3dd09fccbd5cea2bf09efe6f3decaa909ebccca84cd8703a9c3f1efb69503a5a2a6ca98e301ffa8ddf686f3018debfba592876f000602a30124bcd6c7dcb514a1dae0de810c949ced9ee70486def9dfcd0481c5ed99eb0290e5d2ced95af79bc4f35ad0bdde9d36c7c3dcc51ea7dec1d138000602a301e5d2e8d304aa9fe4e702ccc6a2f16eece0fb6ebdc5953a8cda8113aef3ab12feaff70bcfabcd06baa6b92a000502a301d4bd8b7685bf46e9d917cdf31792df0c90ed0485cf03f6ed02b6c901a4ab49f92caf17bd3204f727001702a301ea01000604c901811a9902be09b1cb91c1d5dff5059bc697f9e8c3c1029e8be5d8e3d3e501abd3f09bd5b2a35faeccc8a19bf7399bfadec790e11389a8f4ed85cb0a90e9a29cfff90a83eac89195df09ffc7dab695f103b0a38bb4aad303abf8edb0b1f50283aed3d2cce501908bd991b8f16b000702a60186d58be6b314cae894e3c70cacf1d9a291048efb9de0db0489d7cc85ad02958f81fcaf5cafd5fee55c88a9cf8b37b699ffa31ee59cd4f737000602a601f5bac98504b3848c9102d1e8edd770cdcf9d709dd3d33b82c7c713d697ed13a4f2810be6f4db06c7b2cf2a000502a601d7ec8d77f4f947f9af17fde517c1d90ca9bb048de903f6ed02bbbf01a4ab4b8f2d8917bd32058127001702a601dd01000506dc01db020005831a9b02be09b5ab82e59c8ddf059dd0e58dc8c0c3029efe86e19f89af01ac98b7a0dfb8e95fd4d7cb8aade539b2e7e09fe8a31390f7f5b5a2e10a94ef97f9c5eb0a87eba5e88b9d0a83c6ddd9d7d303b1cfdda8c1f903ada3e1f883df0284969eb1f4af0190c59f8dc0d36f0007029b0195bb99b59914d384b8e4d50cb1e988bcb30490cdd89491048ba7f8ce870295fdd89f8d5cd4c88aaf5cad8bffa137ccab9fe91ef1c2d8e5370006029b01f8cfa98f04b4e4fab302d2efe38570facbd770cabcf93b9a90d513de85c713accc830bebd09106ca81ed2a0005029b01d8c2a778a4eb48968d1887af17cb8b0caeb1048fbb03f6ed02bcbd01a7cf4bad2d9b17bd320583270017029b01da01000608f201871a9f02be05a1e5ffb588bac702a0e2c8f295f4c301ada1c5aaf3c5f560a0edd0dcd1c139e0c1e3d197a713a095f6c5dd8d0a9cfb83b2d1cf0a8fece195f6990a8bc4e4a0db9703b4a98190f0c503aff9cb87a7b30285e5b3f0c3c30191b8ab85d097630007029b01b387b4d2e514e3bd80e6f10cbbd7e6f0f70493f2ccfafd048ec8d1dfbb0297db84e4c95d9eaca1c35cf6d0dfcd37f8cde0f51f8a8ee0c1370005029b0107fef8e9a304b8a6d6f702d4fdcde171d4c4cb71a48fc53bc9a2f113ede0fb13bc80870bf586fd06cfa0a92b0005029b01d9eedb7984cf48cfc9189ac317ddef0cb89d0492df03f6ed02beb901a7cf4be92dbf17bd310587270017029b01d501000608e3018d1aa502be05a885e6f0a8b1cd02a3b9ac8bc895a101aeef9aba91d9c761938ed998878b3aa588e8db9ded13b782f89eb4cf0aa98ce4c8a3a50a9beefa9ad6d30a97c1ee8ba0bd03b8aef6edb6b703b3faa8de9cf102889c948ebaa10192e4fcf9e7bd630006029e0125dfb9ddbf9714fc91ecea9b0ccabdf4bfdd0498e9fc959f0493b9d7b9c9029aa787cce35e8d82c4a15de4f7f08f38bb81c2c71faf80ec8b380006029e0188b789c104bdc9a1dd02d892adeb72dbb9f972aacbb73c8ffe9b1485aa8913d38e8d0c83999f06d78e832a0005029e01dbf1a97a94a549a5e318b7a117fa850cc6ff0497d503f6ed02c1b301a7cf4cc32df517bd31058d270017029e01cd0101000005c7020005931aab02be05aea5ceabc8a8d302a6908fa4fab5ff01b0bcefc9afed996285afe1d3bcd53ae9cfede5a4b313cdeff9f78c910ab59ec5ddf4fb0aa7f1939fb78d0aa3bef7f5e5e303bcb4ecc9fca903b7fb86b592af028ad2f4acb0ff019491ceedfee36d0007029e018bec86abc91594e6d8edc50cd9a4828ec3049de1abafc10498aadd93d7029cf38ab4fd5efbd8e6ff5ed39f80d138fdb5a4991fd3f2f7d5370006029e0191f5a9df04c2ebecc302dba78df573e2afa773b187a93cd6d9c5149cf39713ea9c930c91abc106defbdd2a0005029e01ddf3f77ba3fb49fbfd18d3ff18969b0cd5e1049ccb03f6ed02c4ad01a7cf4d9d2eab17bd310593270017029e01c60102000005c5020005951aad02be05b0b09bbfa8a5d502a782b0adb5ebc901b181b6ceb9f3df62abbae4bccec33b80bcefbdfbf513d5befabfa9a70ab9a4bbbabaed0aabf1f0f6accb0aa7bdfb99a7c503bde1bebe93cf03b9a5fafce499028bbabf8bd8c90194cb94ea86c56d0007028b019ad293faaf159d82fceed30cde9bb1a8e5049fb3e5e2f70499fb89dcb1029de1e0d7db5fa0caf2c95ef881b0e73993c6c4df1fe098fbc311a1e59bf708958a89e904c4ccdae502dcae83a3748fabe173ddf0cf3ceea2d314a4e0f113f1f6950c9686f706e1cafb03d89ae101deca917bd3ed4a98db18ddc9189fcd0cdad7049e9d03f6ed02c5ab01a7cf4dbb2ebd17bd31059501930017028c01c4010200000005a11ab902be01b49ce0ecf69b83648ffcf5b3b9d73c89caf9d28981148398fdf0d8ab0ad1c7fde5de990ac3f6a2ffedbf0abfb88eeeb29103c5eda9f79fb303c1a7b6aacf950290a7ffc7c6850197a4b8d2b5915a000602840126f3b6e5d39315ceacd4f5a70cfbe7ccc6b104a9a2c497bb04a3dd9590cd02a2f9e6a88f60fdf7b88560d4cfd1eb3a98ae8883330006028401b2e4d88108a886caa5090006028401e2d7c3b7769d96bd75eae8b33dfbd9a714d3f38d14a092a10cb2abbb1c000502840190e3e901e2cfad0197e1b14bc58f19978518d7f90cf89b04a88903f6ed02cb9f01a7cf4eef2fa917f92f05a12c0017028401b701000502840105a51abd02be64dc92fb85ddb33cb7a4fd83b8851492b6ff8192d70ad9d3e99ee9fd0acbf7deadd8bb0ac7b695b5b5d503c8c6cddfcdff03c3fd9fb9f2e90291f795869599019897c4cac4d54ffdc5f6b2a727918380f0df15dee59cf7c30d85d6aafaf504acc7b8fea704a6fdeea28102a4d792edcb61c7dbcf99619e94b2973ac4d0c98f24ffa284ff13c1c5c38508aeb08ab905c8c89f8902e4e5ae9376f78fb176c4baff3eaaebc314e3cec114afc6a50cbbe2a707f3f0990493f68d01e3fbe10198a29f4bfecb19aa9918eadd0d828704abad03f6ed02cd9b01a7cf4fab2fcd17f92e05a504e504d904d704d102bb693f2d23150f09070503011105b30101028100270101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block35 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨599,1,true⟩,⟨601,1,true⟩,⟨607,1,false⟩],609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 3322 0x4e519f702be0ee8b5e8fe9ae2dd08f1ed8be5a9d4eb04f891f8aa88f69f028ef5b3c8f1c4fb01a2c6b8c5aac2fd5aa79198a5eca93697bdc1e3c0ff1287e9eba195d509cc84d0f7dbe709bfde8fcbc8c109bbd8a2dab7ef0399ac9afd9ecd03959fafeec2eb01f5cddcfeabfb0188b9b3d4b4ef3abd9691f28b238b8da4aaed13bf87b0d0d90bd984b6e3cf03f381bcf6c503ee81d6b1b30286b5c7adf157bcc2b9fb5797a19c9534bdf4d5fd1d949693a901b3000602a801bfd9e7db049595b9cf02bff3a2c96ad18bc36aa3d5cd37f1ecd912d0cef312b985e50b96e2c5069aefd12a000502a801ccb2d371c6e74490f116dafb16be9d0be4c703f6ed03f1f702addb01d7c164c947eb2b8d17b33404e529001702a6018f010100000689020004e919fb02be08f9a3bbf2c1f9a704fca1f6cdebdfeb0290d7d7b3d2dff701a3ce9aebe4ece15af2c7e6c69ffd36c4dea3f6f9cb1296f4e1a7d39909d486aacffed309c7d5c698bdf509c3cca8e3e5fb039c828e9ad4f10397f1ecddbfa701f79aeef6b2f70189abafb3c6fb3aee8283e7c723a8b4b5be9113cfababf7ed0be2e6e794db03f6a2a2b1c903f19ea5bb8f028890decae55885ca98f757e089ebd934e9dfdbe11dacc3b2fd10d9d8dd9b07c5fbb1d70498d2e2db02c1febb9d6baa93df6afcb7f138a0c3ed12e096cf12c8b9e90ba08dc906a087c501e3000502a301cdddaf72a5d344c9e516edf716d1810beeb303fa9103f1f702afd701a29348a72bb117bd3204e927001702a301880100050dcd0104eb19fd02be08fcfed3f98e8bc504fea9f5dfdd94d10291c8e9a983adb501a4928bff8281d35b98a38dd6b9e736dbaed580d5f1129eba9caaf1fb09d88797bc908909cbd1a1bef8cf09c7c6abe8bd81039dad87e9b08303999b8b94fdc501f881b7f2b6b50189e4ada390813b86b7fce2a523b787fe87e313d7bda9cbb70be7d7ffada103f7f2d58f8b03f2ecccfffd0288feaa999f58aa8e88b55884be93bb34ffd59ed31db8da82e710ef84b68d07c98c96d5049ab1b7a102c38487c76bd6d7ed6ba8e98338b7efb712e7fabd12d093eb0ba4e38b06a2d3bf03c8e6dd01ceb2dd72d58944e69f16f7b516dab30bf3a903fbe303f1f702b0d501a29348c52bc317bd3204eb0286001602a301068502000502a30104f71a8902be0993a1e4a0d6f8f9058ad9f0cb85d1b50296efd4e9a6fea901a7a9b2f2b0feff5cfac6f8b7d4e337e390fbbaffd512cbdafebeaac709f08ca4c4f8cd09e3b7c5a5d8eb09dfa2be84c7a503a5aee1c1d2ef03a192c1e1f2f901fce8eddacba9018cbaa0c0c6a56c000702a3018efdb1c1cf1488a99bc0f30c84ff90c0c50481d585c09703fcc2ba9d91028e8fefeffb5a85a5a5a959def88287368396afff1e81e1e1e337000602a301dbf0f4c904a4e9b2c502c9a5d1c36de1f0c16db38fef39c3f4f31396d1d112feaff70bc0e49706b29b9b2a000502a301d2b2f174f1cd4690fb17b0a91792df0c90ed0485cf03f1f702b6c901a4ab49f92caf17bd3204f727001702a301f301000602a301811a9302be09a5e9dcc1d3d48f059581eca4bcd9b3029ba5aeb49a81df01a9fce8d2c2e7b95eb78fbc88d5f538d4a2f0ebcd9312f1b6a5cec4b10a8490c4e1cfdb09f7a28de5fead09f384cd9bfac303ac85c1cb9ac903a7e0d9f7aa8f0280e9dac6dcdf018ed795eeb3c36b000702a301d89f9cb1e914b1838fe2e50c9db589bba30489e78393e10484c9fff5b70292b3e9f89d5bbbf8d2df5b94fdc8f136f0e1feb91ebed2f0f537000602a301ebc4edbf04adc2d9a302cec1cf956fc0c5876f9185c93ab8cee513bdc4f713a4f2810bd88fe106bf96fd2a000502a301d5ddd776dedb479f9d17dfdf17c1d90ca9bb048de903f1f702bbbf01a5fd4b8f2d8917bd32058127001702a301e501000602a301831a9502be09a9c4f4c89fe6ad059789ebb6ae8e99029c96c0a9cacf9d01aac0d9e5dffcab5edceae398efdf38eaf3a1f5a9b912f8fbe0d1e3930a8891b1cde19109fb9de98cb98709f6fed0a0d1c903adb0bb99f5db03a989f8aee8ad0281d0a3c2e09d018f9093ddfcc96b000602a30124e6f2e4fbbb14b9958db6af0ca2a6a1d3e9048bb7b5f1a3048698a7baa50293a1b5c6d75be0bcc29d5bb9b1f0d33786d7c1ab1ecae9c0df38000602a301eed5d2bd04afa1ade902cfc79bbf6fed89956fbdb6db3acffaaf13c5a8e513accc830bdce5a306c1e2f72a000502a301d6b385778e9147bbd717e99d17cb8b0caeb1048fbb03f1f702bcbd01a5fd4bad2d9b17bd32058327001702a301e3010100000005871a9902be09b0fba4d5b88ae9059b99e9da90f7e5029df8e494abea9901abc8bc8c9aa68f5fa8a1b1b9a3b33998948488e285138886d6d8a0d70a90938ba683fd0a83959fd9aebb09fef2d6a9ffd503b086aeb7abff03abdcb59de4e902839db5bae7990190828fbd8ed5720007029e018499f68edf14c9b988ddc30cac88d284f5048ed89baca70489b4f6c4810294fccce3cb5ca9c4a1995c829ac09737b2c2c78f1ee396e0b3370006029e01f4f79cb904b2ded6f502d1d2b49370c691b1709698ff3afed1c313d4f0c113bc80870be690a706c6faeb2a0005029e01d7dde177ecfd47f4cb17fc9917ddef0cb89d0492df03f1f702beb901a5fd4be92dbf17db320587270017029e01dd01000504b901d70200058d1a9f02be05a1b1e78fe5969702a0cc99f4bdd2d301ad948fc5f1e4e56099b3a6e9f0f139dc8597a5f6f7139ed787e1fcfd0a9c95d1eab89f0a8f88b1ccdec90a8ae0dfb884e703b4879ba3bdb503afd890c49fc30285d190aef1d30191ad898be9e7670007029b01b094cfebd514e1ef81d8a10cbadc9acec70493c9b3c4ed048e9fed92cb0297c5afcef95d978fefd35cefb7b7bd37f4a38fe51f87dacff1370005029b0107fea9cbb304b7fad4c702d4e3999171cbdddb719bacb53bc4d4a113ec9c8b13d38e8d0bf490ed06ceded92b0005029b01d9ddeb78fb9f48c9f91898d317fa850cc6ff0497d503f1f702c1b301a5fd4cc32df517db31058d270017029b01d601000604b901931aa502be05a7c9e4c5b9b4c902a39fcfd4cfbb8d01aedfe2ffc9a3bb618ac59c9abeaf3a9ff6aac38be913b5a7b8ebd9a30aa89898aeecc10a9afbc3c08ed70a96cee8c689f903b888888fceeb03b3d3ebeada9d028884eba2fc8d0192d882dac4f9630007029e01dc8fa9c8cb14faa4fad2ff0cc9afe398990498bacbddb304938ae3e195029a8e92baa75e84dbbe8d5ddcd4aee338b683d8bb1fac9ebfaf370006029e0187dbfaad04bd96d29902d7f3fe8f72d1aa8572a0bfeb3c8ad6ff1483c7d513ea9c930c8291b306d6c2c72a0005029e01dbddf57a89c1499fa718b58d18969b0cd5e1049ccb03f1f702c4ad01a5fd4d9d2eab17db310593270017029e01cf01000504b101cd020005951aa702be05a9d1e3d7aae9af02a490e1ca8088cb01afa3d492e6b8ad61b0a0c3aad8993ab6c6dbcce88f13bcecf3eef8850aac99859afdf70a9ef79ee6c9b10a9ac8ebcae0ff03b9b381dea9fd03b4fd8aa298bb0288ebb49effcb01939180ca8dff67000602930125eae2f2929d1582b6f8a6c90ccea0fbb0df049a8afebaf50494d98ba683029afbde88e15ea99fadcb5e8188d6c538cbf99bad1fb8b58f99118c94d5f5088aecdfab04bef5a6df02d8f9cab972fdee9372ccf0fd3ca282c9148babc313f1f6950c86e6f506d98ec1680005029301dcb3a37ab8f749bbe118becb189fcd0cdad7049e9d03f1f702c5ab01a5fd4dbb2ebd17db310595270017029301cc010200000005a11ab302be02a9b7cd8aa3d9bf01b2bafb8695b5d96392c4ae8bf3953bbea9828791f313ea8dd682b0d10ac49e92a3e6bb0ab6ddc2cda9cd0ab2a4fde6eba303c1b4dbb6cce903bcf4c0ef8def028dd2ea8794bf0195e6f3e7c4a3620007028e01c2d8a5cc8915b3a2ea9c850cebc88cc48304a3edaeec81049eaef8c39702a08da3dfbd6084b6cabf5fdbc2c59139cfbaacd9320006028e019abe8ef3089dd1bd9f090006028e01df9b94b5758986e774d797e93dae888514ba82d714a092a10ca2e88106e8d69d200005028e01e0b3b77cd5bb4ae6bd18f7bf18d7f90cf89b04a88903f1f702cb9f01a5fd4eef2fa917db3005a1270017028e01bf0101000005bb020005a51ab702be01b3c2ddaccfdfbd63ddfafcaca6e93bebc9e49acabf13f998cc88ee950acc9febfc89a70abed4f99a9f810aba9983f099af03c48aced4838d03bfc6fdde8aab028f9ffbff9bbb0196d8efc6d6af4f99abe2838526dfffb6dfad15c3c6e5c3990cf5aabcf58f04a78e94a78504a1cbc7ccf302a1e8bafcb160cdbea9bb60a4ab94d539fba5b2bd24d0f5b88d13a98cbbbf08a3f3879b05c8c89f8902e1a6ad8975e28f8375affa8d3ddcdf9914c9cab314afc6a50cac938506edee9103d3cb9301e1de937db4a74b9fb1198abb18eadd0d828704abad03f1f702cd9b01a5fd4fab2fcd17db2f05a504df04d904d704d102bb693f2d23150f09070503011105ba0102000005b502050906020404060204040402020402010479072413010102020201011c0505b3020302b8002f0101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block36 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩,⟨599,1,true⟩,⟨601,1,false⟩],603,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block35 (.cons rankNine315Late3Block34 (.cons rankNine315Late3Block33 (.nil))))
      25 2490 0x4eb1a8702be098ff5c8bbd0fad30588ebfdcbe5eee7029689dab2e2c1e301a6ec9cd1d4dad55cd8c8e6a0eba137cedef0c6f3c712c4f4faecfbed09ecbe90bcf3ef09dfee81e3e9f909dbdabdb49bb703a494dae9d1a5039ffa80cbf8d301fc8cb6bfb0e3018c86f3cdf0b73c82fad89df32481e39babc51480fe9db4d10c80cbdeb9970480999fbddd03fb88c4fedb028dad8eeca959e4afcee359be90aead35efb695d51df6e59aa11192cd9fcb07d987dec304a3a0df9702c8ad9fc16db9dfeb6d8b90a539aef0d1138fd09b12d093eb0bbcc9dd06aff08903cdb6ab01d1e5fb74c6ef45f7a917a7e316dab30bf3a903fbe303fa9102b0d501a29348c52bc317bd3204eb0287001702a601f501000504c901e5020004f71a9302be09a6c7d584dffbff0595b684c9dffde3029bbbddb1f2a3cf01aa8a9eb7c4c8c95ebec9e5fbb6c538d8dfbd96edc312f2f594b2a4c10a84f5f6a9e98b09f886bdaf95fd09f3e8d284d0f303aca7a7b8cdd903a88294bab1ff0280fdfe88aecf018ee2b7e899f36f000602a30124db928198f914b2d18ef1b50c9eb0d5ddd3048a909cc9f10484f2e4c2a70292c9bf8ded5bc39584cf5b9c96f18136f58ccfc91ec18781c538000602a301ec948baf04adeedbd302cedc83e56fc9abf76f99e8d93abd9db513bf89e712feaff70bd985f106bfd8cd2a000502a301d5eec776e88b47a4ed17e1cf1792df0c90ed0485cf03fa9102b6c901a4ab49f92caf17bd3204f727001702a301e401000604c101811a9d02be09b9b6dfc1d792b9059ff3dfddb0b4f5029ffadff194dfe901ace39ff78cb9bf5ffe9ffb86f5a339cbdffd84939513999fff81b1870a99a4b5efa08d0a8c9aef83a5ab0a87f4b8c7d2e503b38c91fab5af03aedea5818cb9028587a4afece901918485fe91e56b0007029e01a5ceabb48f14dc80edb9b30cb79a8ebc850492b3afbed7048d8ba9bad10296f6bcd4bb5cfce9c6e95cd59ca8c737e4bfaabf1efef8c2a3370006029e01fc89868904b6daae8502d483828371abd68170fbb2af3bb3edb313e6cf9113a4f2810bf0e2d706ccefdb2a0006029e01a0b178d98d48b5bb1891e917c1d90ca9bb048de903fa9102bbbf01a4ab4b8f2d8917bd320581260017029e01d701000504b901d5020005831a9f02be05a2808bc7da8cdf02a0ede0b18285bb01ada8a09db4b6bd60a4cae5d681e939e2e089e6e7bf13a0f5adf7cd950a9daddc96dea70a909ef8fac2810a8bf6e6d586af03b4b9f487ca8d03b08aa8a8ebab0285efc5d1acbb0191bdfc82c3af670007029b01b4c0e786ad14e4a480ae990cbc95cd828f04948799d685048edd8485f30297e5efafb15da1fababb5cfa9db3d537fae389bd1f8ba8e8e9370005029b0107ffa0b89b04b8bcd88f02d58ae88971d8f88371a8c18d3bcbca9913eec3b313accc830bf5c28506cfc1912b0005029b01d9f7937989a748d2b1189bbb17cb8b0caeb1048fbb03fa9102bcbd01a4ab4bad2d9b17bd310583270017029b01d401000604b901871aa302be05a698e39cadbcb302a2d3e1b0dcd0df01aeb2a0ea84b0b960f1a0baf49af53a90e0a3ac909313b0a08be485b10aa5c0a8e5dadb0a98a78ce8fbad0a93fbc2efedc303b795b8a1f3c903b2e2aef8a98f0287c08894abdf0192b1e88ba6c3630007029e01d2a5deaae914f4eaa697e50cc68cca8ea30497aeee84e1049280b99cb70299c4d4e59d5dec9ca1df5dc49fc9f138a7aac7b91fa489b5f5370006029e0185cf9cbf04bc81aca302d79ab49572b3bc877282dec93bfb83e513feabf713bc80870bff80e106d4e3fd2a0005029e01dba4d779e9db498c9d18aedf17ddef0cb89d0492df03fa9102beb901a4ab4be92dbf17bd310587270017029e01cf01000506d401c90200058d1aa902be05acbde6dbaac3f102a5ace2f0a4c1d501b081a1dcfca7b361e4a0fae1c0c73ad5e0c9d48d9113c7a098c6d9db0ab1dc9bdc95a90aa4b3aaced1af0aa082cd9888a103bb9edec9b1e303b6e6b8efc5e50289f8ebf8ead50193dfca98bba1670006029b0125fefd91a1c3158dd3def6970cd4ff85e0c1049caaaccaeb0496f5c8fe9d029c92ecf5ff5edbcefcd55eb3a2eb9b38ea95e4b31fc99aa9c7380006029b018f95b2f504c1a8aac102dab1e6a773bba28d738a8ae33cc29a97149688dd13d38e8d0c8d9eeb06dcd89f2a0005029b01dda8fd7afaa949e2ff18cbd517fa850cc6ff0497d503fa9102c1b301a8db4cc32df517bd31058d270017029b01c8010200000005931aaf02be05b2e2ea9aa7cbaf02a885e4afecb2cb01b1d0a2cff49ead62d7a1bacee6993b9ae0effc8a8f13dea0a5a9ae850abdf88ed2cff70ab0bfc8b4a7b10aac89d7c0a2ff03bfa884f0effd03baeac2e6e2bb028cb1cfdda9cb01958daca5cfff6a0007029b01abd4c4989d15a6bd97d4c90ce3f1c1b2df04a1a5eb90f5049bead8e083029ee18586e15fcb81d7cb5fa2a68cc539ad8181ad1feeab9d99370006029b0198dbc9ab04c6cfa8df02ddc998b974c388937491b6fd3d89b0c914ade5c313ea9c930c9bbcf506e4ccc12a0005029b01dfada37c8af74ab9e118e8cb18969b0cd5e1049ccb03fa9102c4ad01a8db4d9d2eab17bd310593270017029b01c1010100000005951ab102be05b4ef9684d1a39902a8f8e4efd9d89d01b295a2f69c9bab62fdcca59df2df3bb1e0fcdedeb913e5f5d49fca930ac281b4fa8e910ab4c3d2abc4870ab08c85cdd6c903c0d5e6fe84db03bc96c68ec1ad028d99f0fee99d0195c7a2aa81c96a0006028e0126bac6ffeabb15aee0aac9af0ce8ecfff8e904a2f9d5a8a3049dbcb3aba5029fd0b7e1d75ff092cb9d5fc7a797d339c3a4e0ab1ffadbc3df11b09af5a3089bf2fbbd04c8b1d2e902ded0febf74f0aa9574bec5db3da18daf14b5d9e513f1f6950ca09ca306e79df703dba59501e084857cbb914ad6d718f29d189fcd0cdad7049e9d03fa9102c5ab01a8db4dbb2ebd17bd31059501940017028f01bf0101000005b3020005a11abd02be01b5b3a4dc8c899f64e3cda4f8be833cbbe1c9aed8b51493f5ede4f2e70adab99ae783ad0accdc8df6f08b0ac89a9a9e8c8503c8e8b3cd818f03c49ed9fcfad902928bb8c7e7890198a2e6c4ab8550c0acd9a7932793f5e5d7ef15e0b39c86930d86d1f79da504acf0d2b4b704a7a6d2eef102a4ece8839b61cef8818961a5addaa73ac8fb9a9f259e958dcb13c2feb3b508aeffa8a905c8c89f8902e4ffe2e376fff6a176cd9e8f3eafba9314e593b114a092a10cbcd8b707fabdad04949dbd01e48cd10198a29f4c849b19ac8918d7f90cf89b04a88903fa9102cb9f01a8db4eef2fa917bd2f05a104e904d904d704d102bb693f2d23150f09070503011105b20102000005af0208040408040404020204040101013d0301a9080b01020139047f083c2117010404200505ab020302be002f0101000100
      (by decide) ⟨301, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block37 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,true⟩],601,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block24 (.cons rankNine315Late3Block23 (.cons rankNine315Late3Block22 (.nil))))
      24 2697 0x5f3020004e91a8902be099485ded0d3a6d5058b91b4c9a087a1029787bb8d8ddec501a7b7d6d4d585c35d82beaf84ca9737e7f29c9cacc112cda689b48eeb09f0f894fc95d909e08cf6d4cdd109d3e1e3fe93f703a5d2dca9b1f303a084a7c6ef9b01fcfeb7b2b7c5018cc69ee390d13c9e8d9899b5249287f4f5d3148a84b2dde70c8682d1d1f1048280f0c5fb03fb958ceee3028db3e4f98159e6cca8ab58f4fcf3ed35f0e0fecd1df7c48db901ae000602a301d9a0928b04a3aea6bf02c8b5b0d96dbcbaf36cb1f9e538e7da9f12f7f3b512e096cf0baeabd306a7fbe72a000502a301cfe1d573b6a145a0c7178aed16edf70beeb303fa9103f6ed02afd701a29348a72bb117bd3204e927001702a301f201000504c90104eb1a8b02be0997ec84a3d7f6ef058d9fc9bebf89930297fb9fbfada8bf01a7fd92f2e7fed95da98abfe4b89537ff86a6a2d4f312d5828ce0f1d109f585808af1bb09e492e3c5dea309d7e2c1d589b503a781d5aea5e903a1b0f6c1f4e101fde7b39be3bf018d80c78fb7a33cb78c98f38f24a187a8c5891492aeddd1850c8b82b897830483d692dd8103fce7c3d6b9028ea3c8d2b35a8bedc6915999eeffb736878ec3d71e83f9ecdb118bd3fbb107dcb8f7b104a591b48d02c9bdd2bb6de9f0e96cdef69f38ffa3ad12ffe18f12e7fabd0bb3878906aacb8503cdaebb01d0b7ef73e69345bda51794b716f7b50bf3a903fbe303f6ed02b0d501a29348c52bc317bd3204eb0286001702a601ef01000504c101df020004f71a9702be09aed1e695f3d88b0599f4c6fdf994bf029db1f9eceae49b01ab9dfca7d9d5dd5f90d3a4a3cc893989fee2c8c79f1383aaa0edc2b50a8dd282e3988709fcb5f0ecc28f09efe6f3decaa903af9babcbddad03a9bcd0a496850282dd9a93eb9b018fdeb9999f8f6f0006029b0124fb83dea1cd14c4acdf84b90ca9819fb5ef048dd5dfe7a50486d68cc4bd0293c29eeadf5bebb4f8f55af79bc4f3378d9fe2931ecebca8a7380006029b01efcdd79504afe485e102cfef9d876ffab4ad6eece0fb3a8cda8113aef3ab1396d1d10bcfabcd06baa6b903d89ae101d4bd8b7685bf46e9d917cdf317b0a90c90ed0485cf03f6ed02b6c901a4ab49f92caf17bd3204f7560017029b01de01000608f501811aa102be05a4bbafc8949df902a1f4efe888d5fd01adf9a9beb8b3cb60d1cff882f1ff39fde394e8919913a9f6b1cdb0b30aa2929aace2f10a90d391a295a90a83eac89195df03b68688e4a0fb03b09bdb8bb1e30286ea85a2c6fd01928282f6e0a9630007029e01c680e0aedb14ee80b5c4cf0cc280a08fc90496808adac3048ef29ecaeb0297f191a9d95da5db8df35cafd5fee537fd83bbc51f8cc984d1370005029e0107ffc9d1d304b8d3c9e702d598c5f171ddc1fb70cdcf9d3b82c7c713d697ed13bdc4f70be6f4db06c7b2cf2b0005029e01d7ec8d77f4f947f9af17fde517dfdf0ca9bb048de903f6ed02bbbf01a7cf4b8f2d8917db310581270017029e01d10100050b8001cf020005831aa302be05a6c9c4bdb39feb02a2e8d49aa89ff701aebee5dccbace160f89c88e2dffd3a94f79eeeb9cb13b1d2b4fa93990aa69f85bbbed30a94d8fe93a5fb0a87eba5e88b9d03b7b581e994f103b1c8aa86b7a90287d3818bf2f70192bcaba386fb670007029e01d58093fe9114f6aae0b7ed0cc78086d4db0497d5acf1c90490c4d5b2c10298e0f5838b5dcafcabd95cd4c88aaf3893b180cf1f98fee3f3370006029e0182e2b6f904bab6d7b502d6a0e7d3728af7f170facbd73b9a90d513de85c713c5a8e50bebd09106ca81ed2a0005029e01d8c2a778a4eb48968d1887af17e99d0caeb1048fbb03f6ed02bcbd01a7cf4bad2d9b17db310583270017029e01ce010005029e01cb020005871aa702be05aae5eea7f1a3cf02a4d09cfee7b3eb01afc9de98f19f8d61c5b4aaa2bbf93ac39fb2fb8aaf13c18abbd3d8e50aaeb8dbd8f6970a9ce4d7f5c79f0a8fece195f69903ba92f3f2fcdd03b4a1c7fcc2b50289a4f8decaeb0193b0fbfbd49f670006029e0125f2fefb9cfd1586ffb69ea90cd0ffd3deff049afff19fd50493e9c381ed029ac0bcb5ef5e95bee7a55d9eaca1c338c08c8ae31fb1eaa2b7380006029e01899481c504bdfcf2d102d8b1ab9772e5e3dd71d4c4cb3bc9a2f113ede0fb13d4f0c10bf586fd06cfa0a92a0005029e01d9eedb7984cf48cfc9189ac317fc990cb89d0492df03f6ed02beb901a7cf4be92dbf17db310587270017029e01ca0102000005c30200058d1aad02be05b190ad87cea9a502a7abca95c691d901b19a92f3aa8acf62b998dcc285f33b88dbd18e83c513d89ec5da81970abadf9d8589bd0aa8f69ec8f9950a9beefa9ad6d303be9fdf81d8bf03b8a7b4edd387028bdfec9aced90194dff580c8956d00070293019ffd968b9f159ffeb6f8830cdfff87aeb5049fffd7e4e70498e0e7b8ef029d8fe7c2855f85a2c0d75e8d82c4a1398394da811fd78bc09d37000602930192deb1b704c3a69bbb02dbca90bd73ee85bf72dbb9f93c8ffe9b1485aa8913ec9c8b0c83999f06d78e832a0005029301dbf1a97a94a549a5e318b7a11898d30cc6ff0497d503f6ed02c1b301a7cf4cc32df517db31058d270017029301c201000506ac0105931ab302be02aa86f7aca4efc701b2eac7cde2f69163acfd8ee1cfed3bce97efa0fcdb13efb2cfe0a9c90ac785deb19ce30ab587e59cab8b0aa7f1939fb78d03c2acca90b4a103bcada1dee3d9028e9adfd6d2c701968eee85bc8b5c0007029301ccfbb0f9c115b8fdb7d1dd0ceefebafdeb04a4ffbea9f9049dd88beff1029fdf92ce9b5ff5869a895efbd8e6ff39c69da99f1ffcacde833700060293019ca8e1a904c8cfc4a502dee2f5e374f6a7a173e2afa73cd6d9c5149cf3971483c7d50c91abc106defbdd2a0005029301ddf3f77ba3fb49fbfd18d3ff18b58d0cd5e1049ccb03f6ed02c4ad01a7cf4d9d2eab17db300593270017029301bb010100000005951ab502be02aafadbdec4b9c101b3b083ebf5efa763d3c99fc1bdeb3be5abf9a7a58d13f78ed38d8caf0acb92c9bff8c50ab98dd28dbbdd0aabf1f0f6accb03c3dbc395a89703bdd9f0d9e99f028f83dbbffec10196c996b1e2dd62000602860126dbfae4c8f715c1a7e2c4fb0cf3fea1c2fd04a6d4e0c0ff049faac2d7c702a0cef6a7cd609aa7b7ef5fa0caf2c939dccaeea92088e2bda511bfa6f1ff089fc1c6cf04cab2d1f302dfeb97c575a3dd97748fabe13ceea2d314a4e0f1148babc30c9686f706e1cafb680005028601deca917bd3ed4a98db18ddc918becb0cdad7049e9d03f6ed02c5ab01a7cf4dbb2ebd17db300595270017028601b90101000005ad020005a11ac102be65bb928480d1df3cf0a4b5cd97b914a5b6e799dd930ae3dfcc989f910ad1b0dfb49fc90ac3f6a2ffedbf03cbf599b2dfdb03c5e5cabc8ac30293f9c2b8869d0199a788bbcac95186a3968daf27b5f79aa5bb15f3a5e3f8af0d91fd88e1e904b0d4adcba304a9998bc5cb02a5edccbff961f9eeead360fdf7b8853ae2dc8ce525bec186c713cbc9aef708b2d6a6b305d28ab18102e69ce29177b4a0db769d96bd3dfbd9a714d3f38d14ba82d70cb2abbb07d2eeb503dcf69701e2cfad7df3994bc58f19978518f7bf0cf89b04a88903f6ed02cb9f01a7cf4eef2fa917f92e05a104e504df04d904d102bb693f2d23150f09070503011105ac01020289002d0101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block38 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨593,1,false⟩],595,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block37 (.cons rankNine315Late3Block36 (.cons rankNine315Late3Block31 (.cons rankNine315Late3Block28 (.cons rankNine315Late3Block26 (.cons rankNine315Late3Block25 (.nil)))))))
      24 1862 0x4f71aa502be09ca9be7ac8a9f9d05a99dd5ede99fc902a3fab78abfb28d01af96a186a684bb61a8e7d8eabbaf3ab28b828cd6e913bbaeabaef2a30aabb3e7fdbfc10a9e9383ae83d709f7f6d684d2e903b991a2d4bfeb03b4dbd6ba819d0288d794e5f38d019385e0f1bff96d0006029e0125e7f0d7d9cb1580e9a2bfff0ccda5c7f3990499e1eda6b30494b0aef095029ae68d9fa75ea284b58d5bc283bab338c7cfb9bb1fb681bcaf380006029e018a9dd1ad04bec9ad9902d8df9b8f72f589856fc7fabb3ad5bf8f13c7958513bf89e70bddf38306c2b1d72a0005029e01d6c7a57799b147c2b717ebbd17e1cf0c90ed0485cf03fbe302b6c901a3e549f92caf17b33204f7270017029e01cb01000506d701bf020005811aaf02be05b483c8cebfdabf02a8cad5fd89829b01b1f9cd97ebe7dd62ee9cd4add6893ba8c4b2cecd9f13e2ec90efc4b50ac0b0afe8ae870ab2f4d99c8ca10a8c8ae7d0b19f03c0908ff88fad03bbd1c8b4848b028cf089c8899b0195b085a8858f670007029e01b4cac193cd15abb7ceeeb90ce6ee95dbef04a2a4dcc9a5049ce8a7c0d3029fa3e285d15fe1a0d79b5cfbd5d5a539baad9add1ff5e09d89370006029e019acfccfb04c7d6f1ef02de9ac4a974de96e371aaa1dd3bccc0a913eeeae313e6cf910bf5d9d506cfcea12a0005029e01d9fac3798b9748d3c1189beb1891e90ca9bb048de903fbe302bbbf01a3e54b8f2d8917b3310581270017029e01be01000506cf01bd020005831ab102be05b697f9958499bd02a9c18fadcaf8d101b2c0d681e095976395dab9eea89b3bc09cd5f5b1dd13eadef1fcbb9f0ac4c9a4cac4950ab7889dcbdae30a908eeb92dddd03c1c38c98ec8703bd82df999ea1028ddbbac28dd10195ebd9b2f9ad670007029b01c3f689b8e715b3fabe91ab0cebfcd8bdcd04a3fef2e9ef049ec0a683f902a096bfe6f36087bff7d15da0e68def39d1a6ae972082bffd9b11f2e9d689089df398f104c9bfffcd02dfa6b2fb758ce6a971d7c3973be4a6fb13f6e2a913eec3b30bfabaff06d2a0e303db9fa101dad1c979bbc548f0c318a5c1189bbb0caeb1048fbb03fbe302bcbd01a3e54bad2d9b17b331058301930017029b01bc01000508cd0105871ab502be05bac0daa28d97b902abae828ecee5bd01b3cee7d5c8f08b63e4d684efccbf3befcd9cc2fad913fac4b496a8f30accfb8e8ef0b10abfafa6aaf7e70a9896f297b6d903c4a984daa5bb03bfe58ce3d2cd028fb29cb696bd0196e381c8e1e964000602960126e2cd9a839b15c5809cd78f0cf699de818904a7b39fab8304a1f0a38ac502a1fbfba9b760d3feb8bd5deb86ff8339ff98d58b209bffbdbf11fda7dc8508a4bab0dd04cd929b8902e1be909f75ea85b572b2868b3c93f49f1486d1b513feabf70c83fdd3640009029601dbffd57a9ca149aac718b8ed18aedf0cb89d0492df03fbe302beb901a3e54be92dbf17b3310587270017029601b70101000005b10200058d1abb02be02ae91aea094c8df01b5a48293a5f8b964db8fb5b1c2f53cb6d686b7a89314929cd7bd8db10ad9c5ecb5b2db0acbe9f3b9e3ad0aa4a2fcdebc9303c8c1f9bcbbc903c3f8d193a18f0291f4afa4a3df019895fde9bec3650007028e0190cff2f2e915dec8eabfe50d85c5a6a6a304acc1e28ce104a6f89ed4b702a4d494cd9d61c6dc99df5edab8a8e13ac4848fb924dedcb1b31292d3b4f708aea594bf04d2cdc4a302e4e1dc9576f5f48773b9eab93cdba895149eb887149688dd0c92a1d1630009028e01de84e77badab4a81cd18d5ef18cbd50cc6ff0497d503fbe302c1b301a9a14cc32df517b330058d270017028e01b0010005028e01ab020005931ac102be01b6f99cd18380e765d1c8e5f3b9ab3cfddef0abd5cd14a9f4fae3f1ef0ae690cadbf5850ad8a4c0c8cef30ab0af87a5c1cd03ccdaee9ed1d703c88c95c2efd10294b6c292b1810199c8fa8a9b9d570007028e01bed2cbe2b715f891b8a8bb0d94f0eecbbd04b1d0a4eebf04ac809a9ea902a7acadf18362b9b9fb815fc9e9d2bf3b88efc9e7320006028e01a7ff8de908b88ff8a104d888edbd02e885a88b7881e2d974c1cee73da2dc8b14b69ed914ade5c30ca0c5cf2b000a028e0189f97cbeb54ad8d318f2f118e8cb0cd5e1049ccb03fbe302c4ad01a9a14d9d2eab17b32f0593260017028e01aa0102000005a9020005951ac302be01b7c0a5baf7aea165f986cbb48bbd3d95b793d2ba8b14b1e7dbf0e8d90aeaa9bfbe8b930adcb884f89db50ab4b38ae7ee8b03ce8deabfaeb103c9bdaca889e70295a1f38cb5b7019a84ce958fbb52f4fbc7dfd927cdfe9487d11680d4a7cbad0d99ffb1ad9b04b3aabb8f8904add898e1cf02a89f8bd2a562dfd99bb75feefa8b893b9fe8dda124edfbcca912af8dd68f08bbb3c49704d9f1fb9b02e99196dd78b0b29f74eef0a13dbac2dd14be969f14b5d9e50ca5a6f907cfcdbb03e9c39f01e0e0ff7ceee34af5d518fcc718f29d0cdad7049e9d03fbe302c5ab01a9a14dbb2ebd17b32f059504eb04e904d704d102bb693f2d23150f09070503011105a801020291002d0101000100
      (by decide) ⟨297, rfl⟩ (by decide +kernel)

  private theorem rankNine315Late3Block39 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],589,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankNine315Late3Block38 (.cons rankNine315Late3Block13 (.cons rankNine315Late3Block3 (.cons rankNine315Late3Block2 (.cons rankNine315Late3Block1 (.cons rankNine315Late3Block0 (.nil)))))))
      25 1869 0x5cd020004eb1aa302be09c7b7b5f0f2cad705a7d7d6e9b1b7db02a3a5c9e482f3a701aee3aca2b4f8b1618cc3a1abd18d3aa18ee0e6fdbb13b5daa0a2a9e90a96e9b99597eb0a89f9888ce0ad09fda8f9b3d6b703b2a3938787f903adfdd884a08f0284c8a5849eaf0190e186ad82d33e8582dcb7ff259cceb7bb9914d780f492d50cb49a92beb30491b3b0ea91048c95c7fbb70292ddc1b3f55bc9eb91a75ad78db08536f98d8ab11ec3a3db8d11bfa6f1ff07ecdda68704ae97b1cb02cef4b7ad6fd1bd8f6ec5cebd39aef0d1138fd09b12ffe18f0bbcc9dd06aff08903d3cb9301d1e5fb74c6ef45f7a917a7e31794b70bf3a903fbe303fa9102b0d501d9cf65c748c52bc317db3304eb028c0017029e01cc010005029e01bd020004f71aaf02be05b4eea1dad6ffa702a8f8b382a5a4a301b2958581affc9562fdbbd68cb6e13bb1d780bad48713e5f2aae8f1ad0ab08aa6d0c3f70aa2f9fb9dab810a968ac2a2d7f303bad8e29aebfd03b6a8d3df8eab0289ceee908dcb0193c8a0dea3ff670006029e0125f8fdb9949d158aa99fe0c90cd2ff9386df049bd586acf50496aa9fb0f30298879deee95dad89faa35cb88fbfb93881b996951f8f83a8e111e498fdc908809aba8304b980bcd702d5b3be8171e6bfab70d7f5d13abd9db513bf89e713aef3ab0bd985f106bfd8cd03dba59501d5eec776e88b47a4ed17e1cf17cdf30c90ed0485cf03fa9102b6c901a4ab49f92caf17db3104f701940017029e01bc010005029e01b1020005811ab902be05bfebe08eb6a5d102add2e08697a2b501b4feb9d0c194d364c6a08287e0e73caa939aeb86f1148e86b3ceacfb0ac590acc1fe810ab7e5b0c0bec70aaadbe9d4c3e503c1dae495ffab03bda1e5c094ed028de9d5d9ffcd0195f3cc87aab9670007029e01c5f9fac98b15b58aeee1bf0cecd3a8edd904a49be2f9f3049ee692f2e5029cbfaaf59f5eeab8fcb55df3d1a1cf38f388cad31fce92fee7370006029e0190b88ad504c282dba102dae883c773cdabed72bcc0f73bb3edb313e6cf9113d697ed0bf0e2d706ccefdb03e084c301d9a0b178d98d48b5bb1891e917fde50ca9bb048de903fa9102bbbf01a7cf4b8f2d8917f9310581560017029e01b0010005029e01af020005831abb02be05c284eccbfcc6f302aecb9ca0c7d59f01b5c6dde0aafff964eeb48aed9cb53cc29fa08eaad314968ab5afb8f10ac9ab948bf0830abbfaeeadf5d50aaeec8b91d9af03c38eb1aed08103bed3cfb9fcc7028ed5b79bfce70196afbb8fc5ab670007029601d5acbaeda115bdd1cbaebd0cf1e493cf8b04a5f6dbefd904a0bef6e6af029db0faa9dd5f90a8e39f5e9991ceed3989e5a1f91fdae2f6b537000602960193d7cdff04c3e9c7e302dbf2c4d573fbc1c772ea9ce53bcbca9913eec3b313de85c70bf5c28506cfc1912a0005029601d9f7937989a748d2b1189bbb1887af0caeb1048fbb03fa9102bcbd01a7cf4bad2d9b17f9310583270017029601ae0102000005ab020005871abf02be02b0bc94d5a8baf301b6d7a5fffed6c565bedc9cb893d13cf2b7aad4f29714a692b8f1d0dd0ad1e0e39fd4870ac4a5ea88e3f10ab78cce8c84c303c5f5cbdff1ad03c1b7a3adcbfb0290acfa9ff79b0197a7999ffb8f650006028b0126f491bbb5cd15cedf84c8b90cfc85e991ef04a9accddba504a3f0becdc3029f949992d95fdc88b0f35ee492a9a939b79ed0c51ff482e5d1380006028b019a96d4d304c7b7a0e702de87c6f174d7ecfb73c5d4c13bfb83e513feabf713ede0fb0bff80e106d4e3fd2a0005028b01dba4d779e9db498c9d18aedf189ac30cb89d0492df03fa9102beb901a8db4be92dbf17f9300587270017028b01aa0102000000058d1ac502be01b8b092afbc98b766b798b6e8c6bb3dbadbbabeddbd14be9ebe94f4bf0adeb199fdaa8d0ad0e6a3d1899b0ac3bdb2c3c5a103ca90b3a9e3af03c5cce19b83890292f09ee5eee90198dae6b8cbe55a0007028301a2a8fca28f15e8b39aafb30d8bb8a9b68504aebdb8bcd704a8faeaa8a102a1e987b09360cdd7e5b15fd4d3b18339fbb4d6b72099f2ccbb370006028301a3f59ed104ccebe6ad02e1a78a9b75e2ae8974cee88b3cc29a97149688dd1485aa890c8d9eeb06dcd89f2a0005028301dda8fd7afaa949e2ff18cbd518b7a10cc6ff0497d503fa9102c1b301a8db4cc32df517f92f058d270017028301a301000502830105931acb02be67afd4d198f9a53e82ffcaa8c8e314d6aac3b898a10aeb81d0db80930adda6dd99aec50acfee96fb85ff03ceab9af3d5b103c9e29f88ba970295b3c3abe6b7019a8eb3d19cbb54aa92bbbd9727d0c0bd8ed1168287b096ad0d9aeae9da9b04b3cea39e8904ae859682ff02a4bdf5cdcd61bfa799ef60c594b8dd3abfcadca920bfe2b3a511faf5d4ef08add3e8cf04d2a0abf302e4c6cdc576ecef9775d7fbd53d89b0c914ade5c3149cf3970c9bbcf506e4ccc103e4e3f101dfada37c8af74ab9e118e8cb18d3ff0cd5e1049ccb03fa9102c4ad01a8db4d9d2eab188d2e059304e904e504df04d902bb693f2d23150f090705030111059d01010280002f0101000100
      (by decide) ⟨294, rfl⟩ (by decide +kernel)
end

theorem rankNine315Late3_closed : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],589,6⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankNine315Late3Block39

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  change rawFangClosedBelow [(3, 2, true), (5, 1, true), (7, 1, true)] 589 6 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankNine315Late3_closed
