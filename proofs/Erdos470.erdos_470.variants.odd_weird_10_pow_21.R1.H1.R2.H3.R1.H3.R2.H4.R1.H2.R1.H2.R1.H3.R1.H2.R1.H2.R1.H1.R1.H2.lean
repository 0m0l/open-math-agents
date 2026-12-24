import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
  private theorem rankEightThird13component_54Block0 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨89,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 325 0x1e85d1a1c930fd87fe83020784d01ad40303008914000b7901c701b0008206decfed0101e3f30dc50f0008018e0104ab01ae00820303050000002dafcabd2eccd1bf0fc49b9503079cb31ba31e000501e70194b6f3910106aec919cd0a00071c01050195011ac3ab8ad908ebe3d8f30205f1fb198d030300891400070a010d7a01029401a500820ea0fea50101c0be0d84100006150170de92df01edb8e3b5021cc99d38e90f0008650111a7c4d3b513a5d09de713faa9b6cd03068ce01aa0150006220118bdc3810104fdbf17dc0303008902ebefe0d1ed01049eefb701f7d6030300892000065c01030302000604010600030301ae019500820ce5d9ff01018ec00c891400062e0103030000000057dd8aab1d9f83b90201848d0bf203030089018deeaaf101939c929b0213cdfa33ea03030089000000000203008134001b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block1 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],169,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 127 0x30302000846010191a8e0d10145ec0aa10a00097801faaa9cdf53b8def50243dc0a9a0d000a3501055c010500810300122d0106010007170112baf5b10141b90a84030300890d00061201000002000e3301030305000485f885fd03a0f1fdff023dab09db03030089000000000103008100000107008125000d0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block2 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 673 0xab9bfc89507bbc8c6a706bca0f0ad03689d0bd40303008912febfd706aa959d01839484df0301dc8510f80303008937e888b507f0fbfd9102cf90f1a90a88a4e68506fde2c39104acecfd9d09958bac8506c495e69109ffcdfdf907aed8b885028cedac9d09c681a0f906bbbefe8503eac9b89108d2e7e6f90681f2a18504d9b7be8b0288c1f89706f0e0a6ff049feae18b0195a8be9708cebcb2f303acd1a78b5bdbe197049793f8ff01c69eb38b06aebce1f303ddc79bff5384f98b088c98ede702eaade1ff19b89c8b0392cceee741d7a8f305a9f5d7db02d98091e709d8c7a9c30787d1e3cf01e5e6d7e7099efaccc302d0a9a9db0a89bd9eb704e7d292cf0296dcccdb0996a3e4b706c5ae9ec301a3c392db08dcd787b707b49ca4bd04e3a6dec909cbc58db106facfc7bd03f08da4c9019f97ded50687b68dbd03b6c0c7c906f1f8dfb104a18399bd0989a1c8a506b8ac82b103ade9dfbd5cf499c905c592c8b102f49d82bd01cbe29fc30984f6949f03e38b88b7019295c2c30891dcda9f05c0e794ab1efc88c307d88ffd9f06afd59aa503dedfd4b108c6fe839905f688bda504cdcddaab01fcd894b7549db1bd4f0594911dac030200890000030303c0000601880101ad01aa00820107008100000c000576018788ebe9ef0bd4f7d488b5099af7c9b5af0321c206dd0303008903030600789e85ab01dcacea89025bcf0ba80303008913ad97bc9922cf95b9f30201c1b610b903030089019afbdffb33d3f5a906eda2a3c30304c4a41cbe58000c780168eccde50157c90b900900081b010303060004aab6b5a102ffddab8b024cfc0ae21300081c010b9b83f3cf0d94a6c2e504b1b7c0f7034acf0adb140008110137a8fdf30148af0acd0900081b0104f6acbee901d28eeaa34684f8e10343c90ac6030300891700210101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block3 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨149,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 555 0x4bbfe85b2cf0396a19ab6bd0223a806f40303008903030600018cb6e0930160c50bcf0303008913ecacedc10101cbe710f0030300890a8689faf309b7ddf3a7089b85e48f07ccd9dcc304c4fdb6c703f6d1aefb02d9f99fe3028bcd989703ccede8bf02fec1e0f301e1e9d1db0193bdca8f0895eadee307c7bed79706aae6c7ff05dcbac0b305b5a4bccd04e6f8b58103caa0a5e902fbf49e9d09fea1b2f109aff5aba508939d9c8d07c4f194c1098691e4e908b7e5dd9d079b8dce8506cce1c6b903c585a0bd02f6d998f101da8189d9018bd5828d069de2fad105cfb6f38504b2dee3ed03e4b2dca15cd6b6a50eaaaed908fbdbda9108adafd2c509eed0a2ed09a0a49ba10883cc8c8907b5a084bd04adc3dec103df97d6f502c2bfc7dd01f493c09101ccfdbcab7ed1b4df09ec82e097099dd6d8cb0695fab2cf05c7ceab8304aaf69beb03dcca949f059deae4c704cfbedcfb03b2e6cde302e4bac69709e6e7daeb0998bbd39f07fbe3c48707adb7bcbb0786a1b8d506b7f5b189059b9da1f104ccf19aa501c594f4a976e8ecdd09e49a98950995ee90c908eed88ce308a0ac85970783d3f5ff06b5a7eeb3068e91eacd05bfe5e3810598cfdf9b4f04e3b71d9e0302008903c7000a0c01063501062b0106000385e78901518c0b870b0008160106859fe702ffd2d4ad024ed00b800e00081d0103030000000002c198acd102afe3fbdb0247990aea150008170101daf3d58d03ea8195ef023fc40ac2030300891300210101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block4 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block2 (.cons rankEightThird13component_54Block1 (.nil)))
      21 202 0x303030305000debaefff0f90fd4e3c5adb3059ca1978f910320a406cd030300890303060034a1f5e50387d48fb70258a00b8d030300895594e5dee739cffa86cd0201baa7109247000c780160f3ec9b0154ac0af50900081a010303060054c4a29f01ead3c3b5024a910ac91200081c01049ccd99e10b97fa948b0dc18992990347f00ac203030089180005470184a29bad0145da0ab40900081b015ff5e5d70aaab8b59d03b8e891df03418a0aad0303008917000f01010f16010103008103030507000e0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block5 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 630 0x1c49ee3b6cb0287e1ddaca10226b4079a03030089030306001af3f6f70168ff0c8f0303008926c5e9ed23d5bcaf0201ddd511cd0303008906b1f5c5f708ecd893dd06a7cb9a8f030598ff1ebf4d000603e401030302000503ca0105049c0103031598b5f30101d3ef11a70303008905f5a483890399f9dfb507edaed2dd059284af8901d3bab7b5098299ceb103cbc58789709ae3b50399f0dadd3ec6b7890591fbaab102b6d186dd098290c9d906a6e6a6857091dedd089ef0f5d901ec9786c7099af69dc303e4a1d69b0188f7b2c707d4b6f5c304f98cd1ef09ccc1c59706f197a1c3099aed98eb06bfc2f5970188eeadef08b7cdc4eb04f983cd97029dd9a9c306f18e9ceb0495e3f99703e486c8930188dca4bf05dc9197e70380e6f49309cca6b78f06f0fc93bb01baa7cc9308e986e38f0188d39fe708b7b2b6e30380ddefbb25b3cbe706f0f38ee30495c8eb8f08e8fddeb7068dd3bae309e58386a10789d8e2cd01d3849ba50981e3b2a105c399bacd02e7ef96f907bba48aa104dff9e6cd0789cfddf504aea5baa10981daadc906a6b089f502e7e692a10cbbeecd04dff0e1f50284c6bea105dbf689df0380cbe68b07d480d9b304f8d6b5df01ba8cbe8b08e8ebd58703b2978ddf56ecea8b04ae9cb5c901d2f291f506a6a7859d03cafce1c907a2acad8704c78289b3089eb1d4f14f04fbcd1dfd03020089039f00070101056f01030306000fb1cb9501589a0bc40303008901040081150005330187bb88eb57e982f90255c20bbc0d000a34010000000001b1daa7bd03a59983bf024db70ba6130008170102adbaaba903e494f2a302458d0afc03030089000000160005040103030600010300810800250101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block6 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block5 (.nil))
      15 1035 0x601980139f096cf010190c20d8703030089019cada8d70165d90afa0303008906cee1a2850ca4dc9ed70e96dac89d0302b18b12fc3100061b0106ab90f4ff05bcb3bac508c5c28ff7030793a320ee030317000c049b01029401c300820303028da1e0a8ad0103b1c616ce030300891800061c0127fde6fbe71eb7e5dfed0240adc162ca1000080483010604c301060002c4ebd8a7038a9da9ed027f870cdc0303008930f9a4d2bf26d3f597d50259b40ad50303008911b9e7fdbd0ff38992bf0fb0e9c49503028c9d12bd3d000603b8010788bde0d707e1a4d69b0992f2c1a309ebd9b6e7039dd2c7eb03f6b9bdaf05a887a8b70680ee9dfb05d285d0e306aaecc6a707dcbab1af08b5a1a6f301e79ab7f702c081adbb03f1cf98c304cab68e8704f6e9c8e905cfd0bead07819ea9b507da859ef9018bfeaffd01e4e5a5c10396b390c903ef9a868d03c0b1b8f5049998aeb905cae699c106a3cd8f8509dfcfdad92ead95cd01dffb80d502b8e1f69953c1998d01aca88ed102ddf5f9d903b6dcef9d06f2dfbaf107cbc6b0b508fd949bbd09d5fb918109a792c3e909fff9b9ad01a7bde9e50280a4dfa905bca7aafd06958ea0c107c6dc8bc9089fc3818d08cbf6bbef09a4ddb1b34ca1e1eb01a588d7af04e18ba38305b9f298c706ebc083cf07c4a6f9930795beabfb07eea5a1bf099ff38cc709f8da828b03aad3938f0483ba88d305b587f3db068deee99f06baa2a48107938999c508c4d784cd099dbdfa9102cfb78b9503a89e80d904d9ebebe105b2d2e1a505df869c8706b7ed91cb07e9bafcd308c2a1f29708eed5acf909c7bca2bd09f3efdd9f4f06a4d82081030200890392000b038401e001bd0082058ae2899d06b5c1e3a70202fd95168415000a038401029ffbfed95ffed4f30277b90cbd030300891aa8cbd5811ffaf891ab0254870abc0303008909b1c6a08317a5b9dc8107e1e8c9ab0301fc9512913a000602c0010303030301a6deecedfbf50490f8d4b880e941a8e8ddd4d103abc2d0a7d9c503c8bebdf4a18901e0d6c8878afd02e388b9e3f9e57ba0c3f6e3d907acc98098d302f1c6b0ca9dc703f3f8a2a78caf028c90acb9f6a302a98c9a86bde741a4a499a7db01c3d695f696c304adeffdc09bb7029ac9dedbed8f32e1e8eed78301b593dacbc5eb049fadc295cadf04bca9afe292a302d4c1b9f4fc9703d6f3abd1eaff01ef8bb5e4d4f37b97baee89ed03e5b1a2b88ee115e1b6dde2c902fffb9ea7e7bd039cf78bf4af8101b58f968798f502b7c187e487dd4fd991f6f1d104ade6f4b7c1cb02c5fefecaabbf03c8b0f0a79aa701e0c8faba849b6cd4ffc3b99503d6eee78dbe8902e2faec96f3832705f4c01fb503020089000002980006060100000000030301cf01b80082039fb1f4cb03b8e196fd0202e6ac15cf030300892000150101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block7 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 169 0x6cace5e8e1011efc06e603030089030306000194c5efbf015c9f0be50303008908d3ccfe850101c2de11912b000c2d01769bb98127b3e8ab0259b70bdd0303008904c9b399fb1be1bfbca90201bce7118521000820010633010000000001b4a18bf73c8b83fd0250fd0bc612000817010287f0e09b03c6fab9890248a20b9c0f000b1f01051b0102bcfdb6ad02b0debdef023fdd0ae203030089000000000303061a00200101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block8 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨131,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block7 (.nil))
      17 1903 0x3030303060002b1c6f0f501eecdff87020184f00d8103030089118eb4f7bd05da91d2bf025dc00af4030300891396aaf2b71ac785f7bd1d81f9cebf030298c212f342000603b5014fa5db850798cdc691178aa78906e0b2929509b0dcf9e105effbaa9d08f8c1c5e505b7dff6a106dfb8c1f9039ed6f2b506a79d8dfd02e6bbbeb905b6e6a68501f684d6c104fecaf28901bde9a2c504e2bd988b01a1dbc8c704aaa1e48f69c094cb03b9eafc970a8392e7a30381cfc89b09caf7b3a768c6c4af07b1eeafbb30ab90b306f9d2fbbf09c9fde38b06899c93c70991e2af8f05d180dfcb02fee2d7c709c88ac2d302c6c7a3cb098fef8ed701d690bbd3089fb8a6df019df587d707e79cf2e3098ef5bebb05ce93eef708d6da8abf0595f8bafb07e6a3a2c704a5c1d38307ae87eecb03eda69f870791fa94cd03d198c58906d9dee0d10398fd918d05e9a7f8d902a8c6a99505b18cc4dd01f0aaf599039883c0f109e1ababfd02dfe88cf509a98ff88101efb1a4fd08b8d9908901b795f1810880bddc8d019b88978307e4b0828f62ece38707ac94ce9309fcbfb5df06bbdde69b09c4a481e30683c2b29f09a896a7e505e7b4d8a108effaf3e905af99a4a508d3ed99eb05938bcaa708b7dfbfed4f06c9c620de038b000f03f601f301c300820585fad3e301d7a8f1a102038ed016c315000a03f60101e494edcb01da80ddd9027cf50ce2030300892ffaa598833cac93cc810257f30ada0303008904deb68a890bd4cdec831886bca081030287db12c63b000603b101019bc2df9b0687f5898f05d6d0a2a738f991cb04c2e1edef09af9497e308fdefb0fb03e098a09f018796d0c705f3c8fabb05c2a493d324cd82f704aeb5df9b099ae8898f08e9c3a2a703cbec91cb068285a6c564ae95e93389af81059fbbd8f509a9a4b599048bcda4bd03daa8bdd508c6dae7c905edd997f1508287951edda0ad058b8fcaa10994f8a6c503f7a195e903c5fcaf8108b2aed8f505c580fac927a9e9ed0a808ebdd504e2b7acf908eca0899d03cec8f8c1039da491d90889d6bbcd05b0d4ebf512fddb9909ebe2af8104ce8b9ea508d7f3fac903ba9ce9ed0388f8838507f5aaacf921ba87a3058decb19704dcc7caaf09c8f9f4a303c8d995f708b58bbfeb0883e6d98302e68fc8a70d8df8cf04f9c0a2c304c89bbbdb09b4cde5cf03b4ad87a308a0dfb19707efbacaaf02d1e3b9d30587fccecd09f4aef8c109c38a91d904a5b380fd08af9bdda10391c4ccc502e09fe5dd07ccd28fd10a82eba4cb04e59493ef04b3efad8709a0a1d6fb01ccb1b1a506b8e3db9908eefcf0934f06979320900387000f03f201de01be008205e382b69101f6abbcdb0202f6e1168e15000a03f1010491db8a98c902eea5fc879302289607af030300890303060028a1c1e5016de70cb2030300892ab3aec73be2ecad0201e7e812800303008902b6cb97f503ddc381c106abb2d4d907d2aabea5048af893d105b1effd9d07ffdfd0b509a6d7ba8107b3d28b8908dac9f4d5019eb08d9d02c5a7f6e90987ff86e524edb5e102f2dd88f90499d4f2c504ed90e7ab069488d0f708e1f8a48f0a88f08ddb06c1bde38707e8b5ccd32c9be59b01d393cee709ea97dabf01878689bb03d4f5dcd304fbedc69f01b4bb9bcb02dbb3859705a9a2d8af06d09ac1fb09da9c8697778ab59303c4fa88ab04ebf1f1f701a4bfc7a302cbb7b0ef0599a7848706c09eedd304cd99bedb05f491a8a708c280fbbf09e8f8e58b06a1c6bab707c8bea4830ca4bccb01b39ca6970286d89afd03add084c905fbbfd7e107a2b7c1ad03db8596d90581fd80a507cfecd3bd08f6e4bd890783df8e9108aad6f7dd6ebd90a50295b4f9f108d88c89ed09ff83f3b902c2ea8c8103e9e1f5cd04bd9deab305e495d3ff08b285a79709d8fd90e30691cae68f07b8c2cfdb0a86b2a2f301a3a0d1ef01f6dcc6d5039dd4b0a105ebc483b90792bbed8507e5f7e1eb098cefcbb709e0abc09d4f05b7b91f9703c4000603c1010303020006210101be01b800821ec6c5db04e6e3a2910202c9b615bb0303170008039e010303030301d801c40082030305000797fec6cb08c0c4d2ef0187c7b0e702b08dbd8b08faebfabf19a8cc9302eab4e4db0492faf0ff02b6bda7d703df83b3fb06b08fccc307d8d5d8e70499aadbcb05c1f0e7ef0892fd80b709bbc38cdb058ae1b5c506b3a7c1e90984b3dab122f0ac8506edcee9b9089694f5dd5d97d3d50285dddff929a096d101d1e6a2f504a2f2bbbd05cbb8c7e1028c8dcac503b4d3d6e90685dfefb107aea5fbd570a793b90298ed9fdd04e9f9b8a50692bfc4c902d394c7ad03fbdad3d106cce6ec9907f5acf8bd0698efaf9507c1b5bbb908b899b101b0fea5d507fbdce38909a4a2efad01eba5cda50393ebd9c908ed93bd830bd08ed702dcdca79f0485a2b3c345f7b6a701eebdc2cb04bfc9db9305e88fe7b7048bd29e8f05b498aab30885a4c2fb09adeacf9f05eebfd283079785dea709e891f6ef0186cec8c306dff6abfd0888bcb8a14fbf969901f885a2bd08c2e3dff109eba9ec9502b2acca8d03daf2d6b109b49ab9eb52d78bbf03a3e3a48704cca9b0ab1bc7d99501c48de5b9079db5c8f34f0598db1ed4030200890398001d0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block9 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block6 (.cons rankEightThird13component_54Block4 (.cons rankEightThird13component_54Block3 (.nil))))
      16 1009 0x3030303050003030303060002a9b6e4c36392a1c10274e90c990303008941ca88989b2e9294aec902529a0a9d0303008903bafeccd115a8ccc09b1197fffe890301f6d011dc46000603b10109aba4a0b301edf9c6870787b786cf09d495e6f302bfdcd387058cbbb3ab1befb9a302e8ce99c708fce0adcf01bfb5d3a306d8f393eb09a5d1f48f029198e0a304ddf7c0c709f7b5818f02ba8aa6e308e5beb49d01a893d9f106c1d19ab9098eaffadd01f9f6e6f104c6d5c79509e09387dd02a2e8adb108b6fac1b979cfe78d06938da7d508dfec87f901cbb2f48d049891d4b109b1cf94f901f4a4bacd07d9f2dbf11cc881c505b685c28d0882e4a2b16eab8ec503bb89eee908d4c7afb101979cd58507abaee98d09f88dc9b10587c1cfa907d4a0afcd3fe79be1038cc5fc8508a683bccd68d8e2a107948cefdb09e0ebcfff04f09fd5f707bcfeb69b28c5a2af02f5a482d3088ee1c39b51b6e8ef06e5c8fcf709b2a7dd9b04c1dbe393078ebac3b70a848aea9b02c6e08fef07e09dd0b722f2f68b06cea783c5099b85e3e904aab9e9e106f798ca8509ece8f0e902afbe96bd07c8fbd7850bd0fcd906b7858a930983e3eab7049397f0af06dff6d0d30381a1a3bd05ce8083e101efaad6cb4f05e3f11ed80387000c03fc01030301c601b3008205c9ffede501edfff9f70202debc159018000a03f60102d9db95bd03b5edabff026dea0bfc0303008915f6a597a520c1cccdb7024da40a850303008914b3e2aeef06e6cbbaa502a29993b70301e7ee11b23b000603b101019a86b3ed0fbfd6e90884bbd7b106f9f4faad01c593a9993acccc9508afc8ccdd07a581efd9029bad93f10190e6b6ed0985e2b7b507fb9bdab102c6ba899d01bbf3ac9909b0eface108a6a8cfdd02dc80c3f301d1b9e6ef09c6b5e7b708bbef8ab303878db99f01fcc6dc9b09f1c2dce308e6fbffdf03dda7a3f702d2e0c6f33dd38ceb09bd95eab70488b499a302fdedbc9f68e0829709e8a2dfe305dff4e3ff04d5ae86fb02c0a0ccf301b5d9efef068b81d9ab0580bafca702ebadc29f01e0e6e59b06e19bc48305d6d4e6ff03c1c7acf702b780cff3078ca8b9af0681e1dcab03ecd4a2a302e28dc59f07a1eef4850697a8978104829adcf902f7d3fff507ccfbe9b106c2b58cad04ada7d2a503a2e0f5a108a395d4890798cef7850583c1bcfd03f8fadff908cea2c9b507c3dbecb105aeceb2a904a487d5a508e3e9848b07d9a2a78705c494ecff04b9ce8ffb098ef5f9b70884af9cb305efa1e2ab04e4db85a709a4bcb48d0899f5d7890684e89d8104faa1bffd09ba82eee308afbc91df02e59485f54f05b7ca1e8f03020089000003030000000005fb9fc304af8bdd069bdbd70302c9be14dd0303008903af00170101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block10 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 631 0x2ea8ee0b1bd78daa090bf021ff906f310000528010306004cddedc301badda4c1025f930bfd030300892cbea1f128818dfb0201c8ef11b303030089038e91fcd304b0aa90f706f4dab9bf0896f2cde304b7e1f8c705d9fa8ceb089eaab5b309c0c2c9d7078b81f0af08ad9a84d367c0f2cb0289d986ef08b4d1eca309d6ea80c7029190eebf03b3a982e30989b9ea9d21c8c3f102e5f8ecb904889180dd2980abc101cb98bfe5048fc8e8ad05b1e0fcd102fca0a3a9049eb8b7cd06e2e8e095088580f4b904a5f09f9d05c888b3c1088cb8dc8909aed0f0ad6bf6d091028e8ee4b504d2bf8cfd05f4d7a1a10295c6cc8503b7dee0a905fc8f88f1079ea79d9504e8e6c3ed068afed89108cfaf80d909f1c794fd0692b6bfe107b4ced48509f8fefccd01918dd6a106e79ebddb0889b6d1ff43ddbff701e5f5d49b0890eeb9cf09b386cdf301edadbbeb038fc5d08f5a84f6e701fc9d8b8b04c0cdb3d305e2e5c7f70283d4f2db03a5ed86ff05ea9dafc7078cb5c3eb02d8bcf0d503fad584f906bf85adc107e19dc1e504828cecc905a4a580ed07e8d5a9b5098aedbdd904d6f4eac305f98cfee708bdbda7af09dfd5bbd305abdce8bd06cdf4fce10299fca9cb4f04dacf1e92030203b40006390105018301cdcfb3bd0199efe6bf33a5a295035ca00bf50303008929faf7c18f0dfea7eb85019da8aae3d70301c2e011a8030300893000087d01019fa5aed90159bc0be50a00081c010b8fbeeb9b0bc9d8b9890bdd8bd3830353c40bde1400081c0104f39e90ef09fcda90a50bd598e5b7034ac50bb214000b2301051f0105c6efa5b901ecfab7934efe92b10341de0af80303008900000000030306000300008123001f0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block11 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block10 (.nil))
      16 1528 0x3030303060007adf2d0e102b9fbc5cb0784aba799030189870d9b0303008945b4f08dc91791d084c345f085a1c10360b90b8a0303008916d1b894db11d0a3efc905f08bfac30302a1ac13994c000606d0010580be92c16abddbbd02c8c6a88508bccfabd107e2e08ddd03ccdfd6d905aae8a3a10194e7ec9d039d9ac9c50991a3cd9165a2df8906d9abe2d505ffbcc4e101e9bc8ddd03c7c4daa509bbcdddf107b0cdc2af039acd8bab04f8d5d7f362d5a0ef08e682fb05fcef86c707daf7d38f03c4f79c8b05cda9f9b301b7a9c2af0395b28ef70989bb92c308afcbf4cf0499cbbdcb05f7d48a9301e1d3d38f0286e2e7bb07faebeb8709d8f4b7cf05c2f480cb04e984e2d75384abd302b18cf89b08a595fbe723bf9ebf0697c8a28b07f5d0eed303dfd0b7cf0385e199db08f9ea9da74de9af9f06c1f2b2eb04b6f297a920f1e0a501fefaaced07f383b0b907999492c5038393dbc104e19ca8894b9bf18502d3cecead08c7d7d1f91bd6e3f1068fdfe7bd05b5f0c9c9019ff092c502fdf8df8d08f281e2d906e781c79702d181909304af89dcdb1989a5d709c9a3c2b305b3a38baf0791abd7f702fbaba0f370ab85b106e4b488fd08c2bcd5c504acbc9ec102a1bc82ff0895c586cb068ac4eb894f06e486219f0385000e06d201028201c704000606d2010507b601c890b2a501aab4a1f104c5e8d18901a88cc0d504c1998ed101a3bcfe9d04bef1adb501a1959d8104b3aac7a90195ceb6f504b182e68d0193a6d5d904acb3a3d5018ed793a104aa8bc2b9018cafb28504a8f7d1eb018b9bc1b704a6cff0cf0188f3e09b04a280ae970184a49de3049fd8ccfb0181fcbcc7049491e6ef76b5d6bb0491ea85d3748df59f048d9ac39b6fbeb2e7048af2e1ff6d96d1cb03eac690f74cea80c303e89eafdb4ac29fa703e3ceeda345f2dcef03e1a78c8743cafbd303d5e0a5fb388495c703d3b8c4df35dcb4ab03cee982a7318cf1f303ccc1a18b2ee590d703cbadb0bd2dd1a08903c985cfa12ba9beed03c4b68ce926d9fcb503c28eabcd24b29b9903b6c7c5c118ebb58d03b49fe4a516c3d3f103afd0a1ed11f491b903ada8c0d10fccb09d03ac94d0830eb8bfcf03a9eceee70c90deb303a59dacaf07c19bfb03a2f5cb930599badf03a1e1dac50485ca91039fb9f9a901dde8f5039ea688db49f8a7039d92988d4f2af907be0302008903030000019e8e97e9f701b5e085cdfd3ccad799ff035ad60af00303008902c0d881e56af2d5f723d0f1fd0302908312eb03a8000604810107cd88a4af0785f7beb305f7d5f2bb05b0c58cbf02ccf18ed30285e0a8d777bedcdf30adf6e302d6cc9deb028fbbb7ef018199ebf73a8985fb07e0bec2df0799addce3068b8c90eb05c3fbaaef05a0b2f7f104d9a291f503cb80c5fd0383efe081209be29509e394b6e908d4f2eaf1088de284f529f6f1ad09ecefc68108decdfa890897bd948d05b3e996a104ecd8b0a503deb6e4ad0397a5feb147889ef50a8a80f3c908fbdfa7d108b4cec1d505d0fac3e90589e9dded03fbc891f503b4b7abf905dad5d3810593c4ed850485a3a18d03be92bb915abebda513add7a9098f95c68108c884e08508a4bcad8707ddabc78b06cf89fb930687f9959703a4a597ab02dd94b1af01cef2e5b70187e1ffbb03ae80a6c302e6efc0c701d8cdf4cf0191bd8ed308b7f2cbb707f0e1e5bb06e2c099c3069bafb3c705f7e780c905b0d69acd04a2b4ced503dba3e8d977cfeaed30bf84f109aca6f3c908e5968dcd08c1cddacf07fabcf4d306ec9ba8db06a58ac2df0681c28fe105bab1a9e50596e8f6e74f06b08920d003020389000a7401030301eb01c3008203030a000601c40107ca8fc7e8a506eba6fae9b702a3e2a8f8bd0329b807bd170005700103060001d099d09145b39adb0271a20cca0303008941a696ab15e287b90201ef8f12a42300055601ea95dbc103a3b1f3eb018be5fbf90305cdad1fd614000c560104bbf5c3069ffef906ec828b0302d3e615e61200063801000073d1d68f016ca10caf0303008903abebb50101e4c611fd03030089098dc5facf09e0c8a5a503a0988cb70305add31f91030300890000030300000000020300814200170101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block12 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block11 (.nil))
      13 1594 0x1fdc087ff54c082d50201a0aa0ebb0f00062f0106cb91c997029985eddd020189c30c90030300890ef29af9c504fbb3d39715e8de97dd03039ccb158129000708b901a785a8bf04ec81ae83088082f3db04c4fef99f07b1fe8a9303f6fa8fd7078afbd5af03cff7daf305c7efcdbb028cebd2ff05a0ed98d701e5e99e9b04d2e8af8f0197e4b4d304abe5faab70e1ffef099da9bda105e2a5c2e508f6a788bd05bba38e8108a8a29ef504ed9ea4b908819fea9104c69befd506be93e29d03838fe7e1069791adb902dc8db2fd05c98cc3f1028e88c9b505a28a8f8d01e78694d17fe8ac9507ceedeca958e5f7b107a7ebb7c50ae18de906d9e6cdfd09ede893d506b2e4999908aadc8be104efd891a50883d9d6fd04c8d5dcc107b5d4edb503fad0f2f9078ed2b8d103d3cebe9501f68cc0f708c592818b01cf8a8c93089e8fcca7018185a2cb07d08ae2df5a82ede707a988adfb09a180a0c305e5fca68708f9fdebdf05bef9f1a308abf9829704f0f587db0884f6cdb304c9f2d2f702ecb0d5d909bbb695ed02c5aea0f50994b3e18901f7a9b7ad08c6aef7c101d0a782c9089facc2dd06c1eac5bf0386e6cb83069ae890db02dfe4969f0182a2998107d1a7d99505f3e5dbf74f09d5e324b2038b000c049c011696fbcbaf01d8ede9e3e5021eed05df10000b049b01ef01ae00824292e5e7c71686a1f7ed07ace0d2cf035783fd6d981a000a049c0101e292b9c702b384cded0236ad08950303008913000603c40107f9f8d7dd02d3a89d9f020181ce0bee0303008902e1a58997158ad9a9dd118e84a19f030384ec14c629000603d00170bef695079182dba109c880eae905debb95a506e2f1def102f9ac89ad05b0aa98f501c6e4c3b108bdcdf5d904d488a095078b86afdd03a1c0da9904a5f7a3e53cb1cea102f3afdde90993f3c2f5029a8bfaeb08bacfdff767c4b4ef07888899fb088cbee3c704a2f98e8306d9f79dcb02f0b1c88709e79afaaf05fdd5a4eb08b4d3b4b304cb8ddeef05cfc4a8bb01e5fed2f7049cfce2bf33b78cfb04eda684970183e0aed303badebe9b09dba2a3a755cfb2a306f69397af09ad91a6f705c3cbd1b302b0abc98b08d0efae977de4838f079ea7e89b08a2deb1e704b998dca306f096ebeb0386d196a70696f388ed02adadb3a904e4abc2f17ae5edad01ff9cb6f9089fe09c854cd4f0fd06ed98d68903d9f8cde109fabcb2ed02a7b187e508c7f4ecf109ccabb6bd05e2e5e0f90899e3f0c104b09e9afd07c0c08dc303d6fab7ff068df8c7c702a4b2f28303a8e9bbcf09c9ada0db01f6a1f5d30896e5dadf019cfe92d507bdc1f7e109f4c087a9068afab1e5099b9ca4ab05b1d6cee708c1f8c1ad4f098ec423cb0389000c049d0134a2fecde511b6aa99f7021d8a05cf0f000b049f01d901a9008201858c8fb1ed5bfc9dc0cf7def8ff5c5035282ea6ae31b000a049e0103030303060002a9e1f102df86eb02019bf20dc7030300893696c1b3f11287c0bbfb026dda0bb00303008907ceb3a7d302c4e6b7f1158199e3fb0302c98e13da40000603d40108f6b5b989048fe5ca8504cccfa6cd09f088f29906838cbca5019cbccda101d9a6a9e906fcdff5b51cbac2dd05bff48ea905fcddeaf101968dfbed07b39b80c902cccb91c50389b4ee8d08aceeb9d905f9c6c2970192f6d39301cfe0afdb06f399fba703869dc5b308a9d790ff08e6c0edc703fff0fec307a9d586bb02c38597b702ffeef3ff08a3a8bfcb04b6ac89d709d9e5d5a30cc5f79b05afffc2e70a89f28f8305a3a29fff05e08bfcc779bc8dc30796c9929f02aff9a39b02ece2ffe308909ccbaf01aff798d706d3b0e4a307909ac0eb02a9cad1e708c6d7d6c303e087e7bf049cf1c48709c0ab8fd3078d83989102a6b3a98d02e39d85d50886d6d1a10499da9bad09bd93e6f909f9fdc3c10593add4bd08bd91dcb503d6c1edb10493abc9f909b6e595c505c9e8dfd16398f0cd01a082cd9506c3bc98e1049094a19f09b3cdeceb09f0b7c9b30589e7daaf019ceba4bb06c0a4f08706fd8ecccf0296beddcb09eda0a0d90586d0b1d505c3ba8e9d5cea9f9908b3cbe2a703ccfbf3a30199d3fbe14f07dbac229003020089000003030000000002b4b2a4d49901dde7f3e9b30218ce0503a80005250103030000030301ad01a100824bb4ad8ac11991b9d8eb08b0bdf2f90345b69166b1030300892500130101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block13 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 611 0x9e9d8cb990a84e4efb306dd85a5d10361aa0cd50303008947c8fe8366c5cd8101bfc78aab0301cdbc12b303030089069691ad9909f08198e50799d7b5ad69bde6a909a0e3c5d502f0c9f6d11aa0939903f48ffee505abfebbfd0985eea7c906afc4c4910a89b4afdd08b6d0d4b90286b785b509ba96dccd0389fd8dc909fbf9e0d703cbe091d375b6ae9b04cfa699e702fcc2bec306d6b2aa8f048088c6d707d9f8b2a30991e6efbb02e1cda0b70ba3bcff03e593a8cb0292afcda705ec9fb8f30395f5d5bb06efe5c18707bdc18d83018da7bdff08c18795970290edc6933e89eaef0497f9d6bb01c1cff383059bbfdecf06d3ae9be72394cce307d6f4a3fb01a6dad4f709de80b4a303ade6e59f57bd81e704b1acedb30199a085f104f38ff1bd029ce68e8505f6d5f9d104a3f29ead07fde289f905a7b8a6c10981a8928d2f8d94d50488fd80a101b2d39ce9058cc388b503b9dfad910793cf98dd04bda5b5a5089795a0f104ff88b9af08d8f8a4fb0682cec1c309dcbead8f0889dad1eb01d9c182e7098da0d9ff02dd878afb09cf83de89039eea8f8548c0abcd04a2b09799018aa3afd704e4939ba301cc86b3e14f04e8b51ff00302008903bb000801b2017896b8b503f2e6f28704f181dacd0356ed0ca603030089010400811b0007240105200106fac392e30a8c9de18103aedfa0ab034ccb0be714000c36010285d6f8c10284ab9feb0246f90bc70f00081b0102b2be869f6694d7b504addbd3f70343c70bc11300061a010000030306005cc6dcff01d8f98685023cbb0b921400071501efc9ecd903ccda91f30239e20b82030300890000010300811800270101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block14 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block13 (.nil))
      13 1116 0x1995fbb5017e910dad0303008914ada49701028aa513b317000503cb018bc5b18505fbe7968101d2a1a5a904c2c38aa508e9e2c8c101cffaf2ed07b0bebce516d6e791128a82990382abe79508e2efb18d01c987dbb905f0a799d508e0c8fed104b7838df907a7a4f2f503dab1888b06cad2ed8702a18cfcaf0591aee1ab09b8ce9fc7029ee6c9f307ffaa93eb65c2be9760f5d99f03d197be9b09b1db88930297f3b2bf06bf92f0db09afb4d5d70585eee4ff07f690c9fb04f888b69707e8aa9b9303bee4aabb06af868fb74c9c938303bcbdf7ff099d81c1f7028399eca301fecd87ab04eeeeeca745a8fbcf03b5cae0cb07dcea9ee74382c99306a3c6938b0993e7f88705c6f48d9d08b795f299048dd081c106fdf1e6bd019b87ea89048ba9cf8509ebed98fd02d285c3a902cdb8deb105bddac3ad019494d2d50484b6b7d108abd5f5ed0191eea09906f2b1ea9109e2d3cf8d0695dfe4a3098681c99f04dcbbd8c707ccddbdc301e9f3c18f04da95a68b30cfb5b303a0f19aaf09de86ea9502c49f94c108a4e2deb9018afb88e507c890d8cb2ea982f706ebbed2dd4f069ef021ce0387000f04e901fb01d2008204c4c8d1f703efe8e0e10202fab5179015000a01810101cae2d8a5d701fd9da3b28502259d07ba11000529010306000294ef879102f1a29fdb026eee0cf60303008909c7bceb35c5eef90201ea8512e424000504c501bfd7c0f107f1a3bcdb05feb9d2b90305be9120c4030316000d03e801d601cb008202a4b8d3a705be89a6d50202cccb16b215000a03e701029fd3e4ff5ff1a1d503c3e0f1d7036bbe0cee030300896f938ad571b092a7728f94ed0301e2f512d80303008905b6b0ec8f078cf785d32ff9fe8b0286c097cf2d95dcd30283dbf69705b0e8a99f0787aec2e324e8f8ab01fbaf91ef05a8bbc4f706ff81debb05a5d7a3bf06fc9dbd831fa0b5bb01f5e6ceff02e189dbe104b7cff5a507e4dca8ad09bba2c1f107e1f886f509b8bea0b902dbc198f104b287b2b507d9cba2cd09b091bc9102d394b4c904a9dace8d02d0b0939104a6f6acd507d482dfdd09aac8f9a107c0c4f5d509978b8f9902ba8e87d10490d4a19502b7a9e699048defffdd07bafcb2e50991c2cca902aefd81f10485c39bb507b2cfcebd098995e88107afebad850986b1c6c902a9b4bf8103fffad8c504eb9de5a706c1e3feeb09eef0b1f301bbad90e709ec8c90bb01b8c8efaf04e5d5a2b706bc9bbbfb09e3dfac9301b09c8b8704dda8be8f06b3eed7d304dac49cd706b18ab69b09de96e9a301aad3c8970295f6d4f903ecbceebd0799c9a1c508f08fbb890796e5808d08edab99d10290ae928903e6f4abcd04d297b8af06a8ddd1f309d5ea84fb01a2a6e3ef028dc9f0d103e4908a9504cfb396f74f05a8df20af030200890000030300000000030301cf01ca008201b5ab97e53cb987f70202c2ba16a303dd000a3a0168c3d1d301689f0cdd030300891784c5f10101dc8912bf030300890397edabc304b5fcf7b104ead7bbab0305949c2084030300893400170101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block15 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block14 (.nil))
      15 1625 0x3030303060006d3c5b305a9d89901e39db303019fd80ea1030300891bcfefc4b3099acfec916df4d791db0370b00bfb03030089119bebb3990fe98aa4b319b7fb88910302d19114dc49000603c70101eda9d5ab0193deb28f09ead1a6a7099186838b05d18dd2ff04f7c2afe303c4abe9ab02eae0c68f038ecc93d702b580f0bb0181eaaa83289f86e706f2b091ab0698e4ee8f04e5cea7d7048c8384bb08e4a29095088ad6ecf906d7c0a6c105fdf583a502bdfcd39901e4b1affd319ae9c509e1d980f90a85c4cec109abf9aba507f8e2e4ed079f97c1d103df9f91c50385d3eea901d2bda7f178f284d502be8090c901e4b4edad319ea6f509e1dcbea906a1e48e9d05c898eb81049582a4c903bbb781ad03dfa2cef50385d7abd901d2c0e5a178f5c28507c386ccc906e9bba9ad05b6a4e2f504dcd9bfd909b4f8cbb308dbada89707a896e1df06cecbbec3038ed38eb702b587eb9b0181f1a4e328a681c74c91cf8f09fccfe6c308c9b9a08b07efedfcef04aff5cce303d6aaa9c702a393e38f01c9c8bff306a1e7cbcd05c89ca8b1049585e1f903bbbabedd0a85cbc9a109ac80a68507f8e9dfcd079f9ebcb101edb48dbb0193e8ea9f09eadbdeb7099190bb9b03dfa68ca50385dae98907ddf9f4e34f07f3b323f1038a000c08e70104a6e9f192ab03fae7a399a903ec91899bd303199b05160005310104e1f7c1fd06a7f3cbc70203df8a18d910000803fb015ea396dac348ab81ece14182faf2eb03478ece6b14000b049d013e9dc5a7078a9dff8b03d0fc999301f4aba69701cde8948b0899e8cdef04e0c6e7f70383f5f4fb03ecfdb1d30290acbed706ffdc85bf05a38b92c304fcc880b7039ff78dbb088fa6d4a306b2d5e1a705c4ada7e903e7dcb4ed2ebacef506fabb88d906d3f7f6cd04f7a783d101be859dd9088a85d7bd4abbe7b50796bca19903dd9abba10280c9c8a501da86b69908a686effd04ece58a85039094978907a7fbc08d05cbaacd91029288e79935b7f49d0ef4e29106daf59bf503a1d3b5fd01c582c38102ae89ffd951b98cdd05c0e8d3c503e497e0c903bdd4cebd01e183dbc106d0b3a2a904f3e2afad0485b9f5ef02a8e982f3079898c9db05bbc7d6df059584c4d303b8b3d1d708a7e398bf06cb92a5c307b499e29b05d7c8ef9f029ea789a741d696ab1b93849f06e793be8303adf1d88b01d1a0e58f62f8abd107aef8e5b503f5d6ffbd0299868cc101f2c2fab515f287b90585a1cea103a8d0dba502baa8a1e75dd7aeeb05cd86f5d303f0b682d703828dc99901a5bcd69d37949cdf4f3285088a0302008903030000038c00051d013a96f3e0af13b2a6cae50369d30b0e000501d50118c880e6a7089880a28d0ce7e6c9af0302bcf914aa15000701bc0187b3f7f50485e9e6970888d49ebd0307b6eb239c030316000d04b501d101df008240bef88b15bfd2d90203c2b2189e03031500060493016eb0edb8bd76ceeeafff79ae99ad950342edc669d515000a0498010191e395ecc730cbdcceed10999eefcf0330a30889030300890303060001b7e5f4cb3da1fc99020183fc0dca0303008925cef1ddc320938a9181025cef0bb20303008915df9fd5c911aa9bdac305e3b3f3c1030296cd13de58000603b60102ddcda2db02f4d9d0df03a2f2ace703b9fedaeb04adbcc0ff04c4c8ef8304f2e1cb8b0589edf98f07cd9afdc707e4a7abcb0892c087d308a9ccb5d7099d8a9beb09b496c9ef09e2afa5f709f9bbd3fb04fffd8dd5059789bbd905c5a297e105dcaec5e506cfecabf906e6f8d9fd079591b68507ac9de48909efcae8c10a86d796c52ae6b7fd41f2e68101b5b0cc9501ccbcfa9901fad5d6a10291e284a509c4dce3c909dbe991cd0a8a81edd51784e189018ac2c79d01a1cef5a101cfe7d1a901e6f3ffad04aaa183e504c1adb1e904efc68df10586d2bbf505fa90a28906919cd08d06bfb5ac9506d6c1da9901dd8393f301f48fc1f702a2a89dff02b9b4cc8303acf2b29703c3fee09b03f297bca30489a3eaa706ccd0eedf06e3dd9ce30791f5f8eb07a982a6ef089cc08d8308b3ccbb8708e1e5978f08f8f1c59303ffb2feed0496bfacf104c4d888f904dbe4b6fd05cfa29d9105e6aecb950694c7a79d06abd3d5a101b2958efb01c9a1bcff01f7ba9987028ec6c78b079f91bbb507b69de9b902bcdfa3934f06c3e822980302008900000303000000000303028d01d700822d84e6910f81ccdb02038bf417c30303008903b400170101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block16 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨109,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block15 (.nil))
      13 900 0x282caaae501b5b3e9d7020193ec0fce1000062f0111cfba9ded23d0a2d2cf020186d70d8c0303008914b3d8a1c710f183f3ed0fdae7e4cf0303948516d72900081d0106a0b9abd508e6eee0a709d3d5f1ed0309eabb27a415000a01c801075d018bceb387b501e2c5f7eda70223fa069a03030089078191bec304d9abdaa50205ab911b852400062e010f928fc6d125e3aba39b02778a0ba50303008936f2fe9a9d12a6aa88df2f81b2fc950365b3cd75ee280006190105058c01bdb99a973f9388dd020197b60f0d000701e40119b49ab1cf27c9d0fbc5020185da0ce70303008919d8c5d7ed1cdd8eeecf13d4968dc50303918e16972900081d0102affda0f70493acf3ed04df928fbf0309f3fa26b515000631010804a3014ef8a8c8b778b4ab84ad0221f106880303008902c1d48ab50399c1f3cb020583e81ab823000804a50123bcbfa1bf5dd2defdd57184e9c787035fc8ca73a015000a04a50103030303060002e5aac302f2f4b10201b5d20ed1030300892d89f8d2ab0f83a89bb9027fe90ca30303008913fc8194c11ae8f882eb08f8a880f90302ffbb15a240000603be0104b1e1dde30181d8faf704abd0efef7bc88d83049faf94876fa6b19b04999ea6936995c3a703faca80cf4ac19de303f4b992db44b0afef03e897b6f3388ed48703e286c8ff31fde69308e482efad05b3fa8cc108ddf281b905ade99ecd08d1d0a5d105a1c7c2e508cbbfb7dd059bb6d4f108aceb929904fce2afad08a6daa4a504f6d1c1b9089ab8c8bd04eaafe5d10894a7dac904e49ef7dd07bebbd7f1048eb2f58507b8aae9fd0488a2879107ac898e9503fc80aba907a5f8a0a103f5efbdb50787a3fadd03d79b97f10781938ce903d18aa9fd06f4f1b18103c4e8ce9506eee0c38d03bed7e0a101e6d3aeeb08c0d486cf01e0c2c0f708bac398db01d4a0e58f08aea1bcf301ce8ff79b08a890ceff01afbbd1d70889bca9bb01a9aae3e30883abbbc7019d8987fb07f789dfdf0196f89a8707f0f8f1eb0698f4c0b502e8ebddc90692e3d2c102e2daefd50686c1f6d902d6b993ed0680b188e502d0a8a5f978a3f4c307d2a4cca7729386cf07cc93deb305f48facfd02c486ca916c8298db4f08feb224eb03020389000631010000000001a1dad3a0d3019c978dba81021cd705e8030300890682bfe2f104af90bbdf0204a0f619ad2900061d01030310fbc5e6fb2ec8bc9bc961ac88d1830350f1c96ec2030300891b00130101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block17 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],111,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block12 (.cons rankEightThird13component_54Block9 (.cons rankEightThird13component_54Block8 (.nil))))
      17 1131 0x303030305003ceaa1b3349589c722ead9ef1a95c28351c7c39d48f2abb137c7fbd92ef2e3ed03c8ecd172acef856182bfad58ada7c118a68ebb0fd0f6cf75dfe1976d8ac9ab2d83b0a524ae98b95be099d31336e50856000503bc010603be0109ccf3e0e1017dd40bd70303008904e0bcfca30bd5a5bce103f1e1e9cb0302f8fc149d23000603b7010680eee4c905a6ab90c503f1a3e8bd0396e094b909dc97aaf50981d3d6f107ccccaee906f288dae50788defcfd06ae9ba8f904f99480f1049ed0aced59fe88d90a89c3efa508d4bcc79d07f9f8f39907ccd7899706f293b59305bd8c8d8b04e2c8b987019df694f343b2c0ef0998b4d3b708bdf0ffb308d4c7a1cb07fa83cdc706c4fca5bf05eab8d1bb02a5e6ada701cba2d9a3169bb19b09c5e197e75a9e97e30a89e3feaf08d4dcd6a707fa9982a304b5c6de8f03db838a8b02a5fbe28301cbb88dff01e28eb0970187cadc9309dccceedb0982899ad705bdb6f6c304e2f3a2bf03adebfab702d3a8a6b302a686bcb101cbc2e8ad16bbc0a509c681a6f10681af82dd05a6ebaed903f1e486d10397a0b2cd03adf6d4e502d3b380e1019eabd8d943e884d507899f9b9106aedbc78d04f9d49f85049f90cb8103f1eee0ff0397ab8cfb01e2a3e4f30187e090ef07cd97a7ab06f2d3d3a705bdccab9f04e388d79b04b5e6ed9903dba3999502a69bf18d01cbd89d89019eb6b38743f2df8316d0f5814f08eaf523850389000c048f013ed5a180a9011c9805c40303008919abc1af08b995e5020497d9188f1c0006180158db90f17ce48bdb5999c6f9034fc2a0699112000804960103030303060060fcbddd010197910dad03030089129d8edc85016aad0b990303008905ffaac08f01ffe3c08514ea98e6d70302bf8813b337000603b90102ac80f99d02ebfae69903ebeec09104abe8ad8d06ebc9cdf907abc3baf508abb794ed08ebb181e905e0d1bce106a0cba9dd07a0bf83d507e0b8f0d11690d6ed568ac3e901d5fe9de10295f88add07baf9dec307faf3cbbf08fae7a5b709bae192b301f0b8f8cf02b0b2e5cb03b0a6bfc303f0a0acbf65c0e7b701a5bad4b302a5aeaeab02e5a89ba705a589bc9305e583a98f06e4f7838707a4f0f08307cee1eebf088edbdbbb098ecfb5b309cec9a2af0284a188cb02c49af5c703c48ecfbf048488bcbb79a8f7b301b9a2e4af02b996bea702f990aba305b8f1cc8f05f8ebb98b06f8df938307b8d8ffff02d3d199950393cb86910493bee08904d3b8cd85079399edf107d393daed08d387b4e5099381a1e10688a1dcd906c89bc9d507c88fa3cd08888990c93de0f6e57ddae3e101fdcebdd902bdc8aad507e2c9febb08a2c3ebb709a2b7c5af09e2b1b2ab02988998c702d88385c303d7f6dfbb0497f0ccb709bcf2a09d09fcec8d9972d6acc101b2d099bd06d7d1eda30797cbda9f02b2c3f3b54f07bd9921cd0302038c00062901000000000e94bdd6cd0117ee05a7030300890b9092d302b280cbd50203c5b417902100061e01030301a6019e00820687c383950282c181870243a6e764e7030300891c001b0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block18 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨103,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 272 0x5ebcc39901abfea59b0201cd9a0d9c030300893491cbe357d0a0d50201c2a70d8c21000513018dd6c7b32f9ced910201a6e20cee0e0005018c01aaeead8938fa8f8302018fed0c91030300892faab5ea89010185ad0bf9030300894191b2afab017dd70bd72b0006100121acc8f9df016ab00b990a00076001f09b84bfc7508981bfed025dc20af4030300890283ed9e8ac956cf8a83c30257f60ada230006100127a9b8b38f014da40ab20a0006260103032497f491e50140f609f20c00052a01b7f8a3a3cb3da88be199023ef909eb03030089030301f997a7eccd5387e2ceef0238ff09d82500051401dea3abfcd94a8be3fef30232ee09b403030089010300811700430101050401030305000400
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block19 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 158 0x303060300066d0184ac9acb038ab9adb90252d40ca203030089010700811600082b0137ccf1a9014cc90c8009000816017eede5a701cc92c9fd0248f40bfa0e0006150106230132dec0e70141a00bca0900073d0195d2eec1013eab0bb909000618010303060002b2d9bcc9669de9c3023ae00ba312000615010490b0bdeb04a48093990238d40b930303008913000806010103008104002f0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block20 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block19 (.nil))
      14 1170 0x3bb6d4b4bf01289607df0a000505bd010306004083b6f90177d20db70303008927bdfde326abd7a10201fcca13c10303008904a7dcd6e903c18ead9501f3f1d9ed018da3b0990796a59ac506afd6f0f104e2ba9dc903fbebf3f502e9ace7ad0282debdd935c1eab109d8fcfbad05d7f5ab8904f1a781b503a48aae8d02bdbc84b9078f99ccf706a8cba3a304dbaecffb03f4e0a6a709fde290d3099793e6ff07c9f793d706e3a8ea8305d0e9ddbb04ea9bb3e7039cfee0bf02b6b0b6eb08bfb2a19707d8e3f7c3068bc7a49b05a4f8fac702d489fec301edbbd4ef209f81c709c3da92c305c2d2c29f04dc8498cb038ee7c5a302a8999bcf0195da8f872f8be5b308ebf8ccdb0885aaa3870484a2d2e3039dd4a98f01d0b7d5e769e9ac9305bbc6f4d104d4f8cafd0387dbf7d502a18dce8108aa8fb8ad07c3c18ed905f6a4bbb1058fd691dd03fd9785950396c8dbc101c9ac889962dddec506ebdfc8f10685919f9d04b7f4cbf503d1a6a2a108a383eadf07bcb5c18b05ef98ede30588cac48f0187c2f3eb20f4ca9708dde1b1bf07f79387eb02bee795d901d898ec850afc98dd09aeb7a9d903f68bb7c7038fbd8df307e19ad6b14f05f5df21e6030203ae000d6b01fd01db00827f85ea9302d8d2be950202e6f717a114000a6c0104eab1d70183aee18d0274800dae0e0005028b01ce8da19d019183c4bf30abec950301f4f113b40303008908f9f491c702fdfc85ed7fa9accf0305ded521d02b000f5301f301d90082029dbef6c5038dbaecfb0202dc8017921500062f0106310112d8a5d90101edc0139b030300890783feb8bb098885e4c90382d7a1c30305c8c221a423000c6701030301e0b9fcf105a7b4b4c30202d1c116f40303140008048f01309cd581029bce93ab0269840d940303008970a68dbb01c2e79fe9018fcfd8a30301dddf138f030300890381a4c7c104aeba80db04e896beb90305999f218e03030089000003030000000001040081000001c5e9c79d02ddc3e59f025ddd0ce3030300890199c0bccf01d9fe80c501efbd97970301c5f012c80303008902bc80d3cd33f6afe906adeba2f104a5e0ff8d0487b786e901fface38507f9a1d68d05f197b2a9079ea3eda1059699c9bd01868581f509888498e108e9daa0bd06e1cffcd902d1bbb59149b191ad04cab0dce302c2a6b8ff08bc9bac8706b49188a30695e78fff048ddcec9b0a87d1dfa307ffc7bbbf09acd3f6b707a4c9d2d30394b58b8b018caae7a76e80ef8308f08085ef04dfebbea702d7e19ac308e790ef8f06df86cbab02cef283e346e7dfff28bde7db08aabcfec7049aa8b6ff02929e939b03bfaace9301b7a0aaaf07b1959db705a98af9d3058ae181af0382d6ddcb08fccbd0d306f4c1acef6bb7bdd508edb6d4c104dda28cf902d597e99502b6edf0f12ee3cd8d06a8d8c09504a0ce9cb105cddad7a903c5d0b3c509bfc5a6cd07b7bb82e90799918ac5059186e6e10180f29f990982f1b68502f9e7c6eb71dda38706ebd2968f04e3c7f2ab04c59dfa8702bd93d6a308b788c9ab06aefea5c725f4b6ad08a7f3cd990497df85d1028fd4e1ed0690d4ada30488ca89bf0889c9d4f54f04d1d2209403020089048900190101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block21 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block20 (.nil))
      14 1314 0x199aa9ea301b282f38f01e3b49ce701fc8cf1d32ebfaccf479881bb78c9ab930191a1ffff019dceaab501b6a6ffa101e7d8a8f90280b0fde532e3b8e14bbc8dcd7cedb7a50195c68c9101a696c2d901beef97c501f0a0c19d0288f996893babd1855484a5f10185b5cfc9019e8ea4b501aabaceeb01c393a3d701f4c4cdaf028d9da29b3fcfdd9758a8b2830189d9dbdb01a2b2b0c701aededafd01c7b7afe901f8e8d9c10291c1aead029dedd8e302b6c6adcf02c2f2d8852732b108b20302008901c2000603c40117d89bcad507f2dec3c70272820c990303008910d08fddff05c5aff4d501ecbad1c70302d686159028000603b40108e1afd7fd05fbd99df930aca9f107d4dfaabd03e2b8c2f97ce288f505bbbecfbd02d5e895b903eed3d3c10188fd99bd05c7d9e08502e283a68108f9e5f98d06948fbf8948e2cb8107ed95cbcd01b5a5d1a308d9d8d1ef038eabdde728d5a3e306c0b7f6ef03dae1bceb0899be83b305b3e7c9af06ccd387b703e6fccdb308a5d993fb05c082d9f701cddbf2b308f28ef2ff03a6e1fef7418bc4f306f1a4b98f048bcdff8b08caaac5d305e4d48bcf01f2ada48b0996e0a4d703cbb3b0cf65dcf6cb01fec8b4d309a2fbb59f03d7cec19771f887930789dada9f04a484a09b08e2e0e6e305fd8aacdf09cfa3ed8506e9cdb381019ea0bef908c2d3bfc504d0acd88101ead69dfd06a9b2e4c503c3dcaac104dcc7e8c901f6f1aec506b5cdf58d03cff7bb8909e7da8e95078283d49101b6d6e08908db89e0d502a399e6ab09c7cce6f703fc9ff2ef0196c9b8eb07aeac8bf704c8d5d1f30987b298bb06a1dbdeb709f3f59edd078e9ee4d901c2f1f0d108e7a4f19d02afb4f6f309d3e7f7bf039bf7fd954f08829324cb038a00080587010701d301be01f3008206eddbef9b02a4c9a5890203e6891997150008018d0101cb01b700820685fbf2c51ba7969fd7024893af6de216000a01930101969387fabf01c4d3fef5cd02348d08b2030300890303060022ddf2e301018eb60e8e0303008907c48b9cfb01649c0beb0303008904a6c4def10bc1fdb2fb03eba9e6a90302acd614c04a00061b0102f0cf9ee304a8f2f3910894accdbb0307868223c2030317000603d60106220102ce01e9008204d4aa8fc503f5899ffb0203aba218b816000a03d001030303030697cf97af0c92abc5e504868ec1f703029fb1149403031b0005038f0191a9deed20b0c18904c8c7c09101d7cea2ad07b78382d904c689e4f508eea0e3fd05fda7c69905f8ac8fe10387b2f1fd07afc9f18504bed0d3a113fbf8fd07ad8c95e901cb99daa108e4a9f78d02a6e8caf309bff8e7df03de86ac976d8d8eb306ccc1eedf03dbc8d0fb0883dfd0830592e6b29f058deafbe7029cf1de8306c588dd8b03d48fbfa709b3c49fd306c2cb81ef60d8c6a707f9e8e39351e6a2ff07eaf6bfeb02898484a309a294a18f04f7bfc6eb0286c6a98706aedda88f03bde48aab03b8e8d3f347efb68f04f086b59701ff8d97b307dec1f7df04edc8d9fb0995dfd98306a4e6bb9f09f1aec9d50780b5abf1019ec2f0a908b7d38d95048cfeb2f1019c85958d05c49c949502d3a2f6b102cea7bff909e7b7dce50485c5a19d0194cc83b906f480e3e5048387c68108ab9ec58905baa5a7a50986edb5db0695f497f73481dcaf07cd91f99b03a2bd9ef731c4819304d9db809b01e8e1e2b705b5a9f0ed02c4b0d38906ecc7d29103fbceb4ad07c896c2e304d79da4ff08a3e5b3b54f06de9322f503020089000003030000000005c1ba8f06ccc0bd04ca96db030398b118830303008903aa00130101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block22 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block21 (.nil))
      14 871 0x4c8ac1af01018de80fed0a00062a010a98dbcba7010182f90d0a000503c40117c4b2aab51c8188b4e713b5becfcd030388ec178515000803e90108a58dd08f08c8fbb7b30990d785fb09b4c4ed9f5de0b7830181ce9ea701c9a9ecef01ed97d49305e398fa8b068786e1af06cee2aff706f2d0979b08a5f59bcf08c9e382f30991bed1bb09b5acb8df09c7a3acb109eb9193d528e3a7cd4cd18ef101fff693a502a3e3fac902ebbfc991038fadb0b50785aed6ad07a99cbdd107f0f88c990894e5f3bd09c88af7f109ebf8df9529caf38d4db8dab10281c5aaa502a5b391c902ed8ee0910390fcc7b504c4a1cbe904e88fb38d05afeb81d505d3d8e8f909c9da8ef109edc7f6952b9a8a8d4f87f1b10282acf5e502a69add8902edf6abd10391e492f503a3db86c703c7c8edeb048fa4bcb304b392a3d705e6b7a88b068aa58faf06d280ddf706f5eec59b61e6b0c30185d497e701cdafe6af01f19dcdd303a4c2d28703c8b0b9ab04908c87f304b3f9ef9704c5f0e2e904e9deca8d05b1ba98d505d5a7fff90788cd84ad07acbaebd107f496ba99089884a1bd08a9fb958f08cde8fcb30995c4cafb09b9b2b29f09cba9a5f109ef978d950a818e80e74f09e2ed27f403020089038d00065a010652010ad2c0e3bf0124c806a60303008906daf8d39906faf3fbfb0205b6e81bbb1e00062a0126d4809ecb1dff98ebb9020182da0bf410000602c4018af4970199aea6dd026791bf77dd0e001001ac012c9ab98b010194df0f9a0a00062d0124e5a4e333cddde1020184d60ce0030300890497a4aba901b2b6e3e30ac5f8dfa103038e83168c2700086501018ea2f6fb03ddb9bb9904cd96a7a30309d9c226a215000c01b00151ce94c9eb011ef906850a000501b601a2bed99103b9e5b8bf0204cc8b1aab0f0008018601028d01c1008204a9b1d1d30e8b8782d10257a5d472e716000a01b6010303030306000298ef9b06f9a79905b6a3bb0301acac0ee8030300890cff828dab14ebefd6f90279a30cb60303008908b39481c10cf0ed93eb18bac6d7f90302ebeb15c34400061a013d88fbb306f0b3faf105d3bf91eb0308c3c125a4140008300100000000029c8f83f5c35edaabfcc1021b9b05f10303008903ccdaa59d0199c8e1df0204858419d42800061e01030301dc01bb00820aef9889db10a2a995a9024cdfce6fec030300891c00150101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block23 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨101,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block22 (.nil))
      15 721 0x30303030600030306000184d8eab92c9dce930201848510bc1900062e010b9acfeee103de9acfcb027ff90d0e000504d6011d99a9d0a309dde39ae10da9dcf1cb0302ffec17f715000904bd01b1cc80d94c8e95c5058b9bf9ed02a5de8ed908bebbec9505d8fe81810e82aad907b2cdfa9508ce9288bd05e8d49da91dd8c78107c2a496bd03d0f8b9a96bbace9505aac8b2bd02c58ac7a90697b0af8703b1f2c3f307f180a89b058bc2bd87019a96dff308bee2afaf02f3e6d9870ea8edf301a9ecfc9b08ceb8cbd70383bcf5af1dff8a9b06b6dce7d703d19efcc30890ace0eb05aaeef5d701d8efd19308fdbba0cf03b2bfcaa74d81df9306e5dfbccf0480a1d1bb08bfafb5e305d9f1cacf06f5b5d8f7048ff7ede308cf85d28b05e9c7e6f701f89c89e3099ce7d99f03d1ec82f76cae97e304bed3ffc101d99694ad0698a3f8d503b2e68dc109cbc3eafd06e685ffe9019b8aa9c108bfd5f8fd09db9a87a506f5dc9c9101aae0c5e908cfac95a504de80b89101f8c2ccfd06b7d0b1a503d292c69107a4b8adef04befac2db08fe88a7830698cabbef02a79ededb09cbeaae970480eed7ef019bb0ecdb04edd6d4b9028898e9a506c7a6cdcd03e1e8e2b907b48eca9704ced0df8308a0f6c6e14f09ccde29b90302038a000e01ac0101b796fae289018dfed2ae830224a806c503030089150006018f0109c380fd0396aaff30d4fc85030195ce0caf0303008914f3d6d09106fbf29adb027686d57cad26000a01b5014babb7ad01018691109b0a00062a010afedfe3b5010182f20dcd030300890992aaf79f0d90ca90b504b098dae7030388d717c82400081d0102fabcedfd07da9acbdf05f6e1ace50309d0c428e81500082e010303020006540104da83829d0123d60609000540010596f49d83048ba1f9e50205a5ef1c8b1000082c012a9de099a10e89f5b38b02018ad80c9703030089159196dfc50785dcf597026db7d97ab8030300892800110101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block24 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block18 (.cons rankEightThird13component_54Block17 (.cons rankEightThird13component_54Block16 (.nil))))
      17 219 0x303020006040105000303030306000303060004cde3a2d103d9c8fe9b03b2eaf289030190a60fed21000634017b9bf88ab954acf0ce931c8efaefb1030187cc0d1400055d010897ebbbab16f29bbab907d0debe93030396e517841500091d01d6909cf1019cdadefb03e2a1b3990309e2a827f31400085f0103030200065901048aba87e9a101ae93ada38b04c5db9b9bd903258b06a6030300890303000000005284daef8d4af9e1aaaf48cbb8e8e5030180ba0bbb0303008926a281dcc935d5a5c2e363db8188e1036db1d077da030300895300150101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block25 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨97,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 319 0x19e8881a701b1aeff85020283b30eb91000054b01b2ccc2a13bc4968b0201f4ed0ea7030300890cef82e10180fbffc30201e7b00e84030300891de4feff09f6ffd50201db8c0df40303008965c799b3019ec487890201bc850dd44600055a018881bbf12dab93fb0201a29a0cf103030089109c9cc905b489c3020196ae0cd7030300894391eaabb301018dda0cb32f000610012fbf9b97af0177f80bf20a00062b0101aafc8adab738fed8f3bd0269b90bcb1000057d0194c9f0c2990181b382cea30263910baf10000610013685f99bf70157920b850a0008120110b2d8d0d501499a0ac00a00082d0167ebeffdbd01e5b6c5e7ff0240a20aa503030089029bc5cde1b901c5e1f48cc30239ad09ff03030089030303030293ebe1c7d701cbfbb4a2850232c909cc03030089010300814600530101050401030305000400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block26 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨89,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 520 0x7bb6859b0152de0cde0303008901f4d89fa90101aed612c00303008906eba8b2eb08ccd4afbf0285a2ee9703e6ceeaeb02c3a19fbf04a4cd9c9307e7a595bb09c8d1928f03fd9cb3b705dec8b08b09a1a0a9b378c2ebb709df9edadb01b6c19cdf04f999968706dac592db07cb9b918509acc78dd902e595ccb104c6c1c98503a393fdd90584bffaad08c797f3d51ebab5d904dd8f91d106bebb8ea50a819387cd01d8b5c9d13587fea50296b3faf905d98bf4a107bab7f0f5098b80cdb962a38fbd04a4fb88e50686a785b904e2f9ba8d06c4a5b6e10a86fdb08901de9ff28d069cf4ce8507fea0cad901b6ef89b103989b868501f4edbad903d699b7ad0798f1b0d508fa9dada909eaf3abd301c295edd70584ede6ff06e699e3d305c2ec98a707a49894fb5ce6d3d302be92d0a706fce7ac9f08de93a8f30296e1e7cb03f88de49f02d4e098f304b68c95c707f8e48eef09da908bc340dccf9d02a288cbf105e4e0c59907c68cc1ed06a2def6c108848af39501bcd9b1ed039e85aec1048edbaceb05f087a9bf09b2dfa2e7018a81e4eb01fad7e39503dc83dfe904ccd9de934f048c8320870302008903ab00060101050c0107040106350125eaa3950142d60c810900060f010bc9e9bf0140a60bf0090008130100000392bba1013cae0be00b00051b01090401030306007afadca30132b80b960303008900000103008117002d0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block27 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨89,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block26 (.nil))
      17 1086 0x49c7b4ad0177990e820303008925a1889f5b8dd0b51eaf9ae70301fbd214af0303008959acd8ad03cbe7b0ff04c7a5cec50305f2f823a3030339000603de010603fb0102b201f9008205a9b3fa9306bfdd88f90202e5cd18a316000a07e401518e9199016aaf0dce09000503f2019daabba301dba1aae1019cbfaf8b0301e0c813e30303008906b6bae5c904b6a188a535edcddd08bfddab8908c8e693a506c8ccb68102c898fbb947ff9e9502e3b3b48d6399d6e906ecefd6f104ecd5f9cd04f5dee1e902f5c584c508ff9b84cd06ff81a7a905fef4b8d703fedadbb30a88b0dbbb088896fe9708919fe6b3069186898f0290d2cec710b8f1a302abed879b2bd3a9f706b5a9a9ff04b58fccdb04be98b4f702bdfed7d308c7d4d7db06c7bafab7058fe7def3038fce81cf0999a481d707998aa4b307a2938ccf05a1f9afab01a1c5f4e309abb5d28f01bce0adb709c6d08ae305c69cd09b03c682f2f703cf8bdb9301cef1fdef07d8c7fdf705d8aea0d304d8a1b28102d887d4dd08e1ddd4e506e1c3f7c106eaccdfdd04eab382b969ffc7f108f3efa59d01859a80c5098f89ddf1058ed6a3a9038ebcc6850397c5aea10197abd0fd07a181d18505a0e7f3e104a0db858f02a0c1a7eb08aa97a7f306a9fdcacf06b386b2eb04b2ecd5c732b99aff08bca8f8ab07bc9c89d905bc82acb501bbcef1ed09c5becf9908c5b1e0c706c59883a305c58b94d14f05a1d822a103a2000603f2010303000000000be2fbd89b07eef8cab902cfd2ee930302bf8e171a000503f3010a03d5010de3d7e1d5eb01189606c9030300890303060012beb2af015de60d881c00051801eb8bd1c501a8eda3b738a4b6bd0301c68412fe0303008901c2bafe8f07ee9dc5f331cfe09b06ddb2a7ff089a82df8304bbdbec97078997c18f03aaf0cea301b4ffabcb07e0e1f3af24948dd706cff6d5bb088cc78cbf04aea099d306fbdbeecb039db4fbdf06b3a69fd102d4fface505a2bb81dd01c4948ef10380e4c5f509acc78dd901eff9a881089bdbefe506a5eacd8d02c7c3daa10594ffaf9901b6d8bcad02f3a8f3b1099f8bbb9501e2bdd5bd088ea09da1068af3a88502acccb59904fa888a91019be197a502d8b1cea9098494968d01c7c6b0b507f3a8f89905fdb7d5c1029f90e2d504ecccb7cd018ea5c4e102caf5fbe508f6d8c3c901ba8addf107e5eda5d571d58ef7079db7d6db09eaf3abd3068cccb8e707c99cefeb03eaf5fcff06b8b1d1f702da8adf8b6499bcb3078ffc849709ddb7d98f05ff90e6a307bbe19da703ddbaaabb06aaf5ffb302cccf8cc705e2c0b0b9028499bdcd04d1d592c573ae9fd902affed6dd08dbe19ec1019f93b8e907caf680cd56dde9ef0782c0b1d309cffc86cb05f1d593df0987c6b7d105a99fc4e508bf90e8d74f04d28c20f1030203a4000a380103030303060003034bd5acf738d99cfd0201b7b912ca030300895ffea2f51fffb6a70ad5928d0304a6ab20980303008930001f0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block28 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨89,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block27 (.nil))
      13 719 0x3030303050003030fc1e9e08319aaf09c8112c3b6c7ab0302c69115bc1d000603ac0106ebe69cf905bfc390b502e6fcf7ad01bad9eae904e7b3e6e503bb90daa162cac19909c0b0efa55ecefabd09bcb5a8c906e3ef8fc105b7cc82fd08e4a5fef907b882f2b504dfbcd9ad03b399cce902dd8886c701b0e4fa8308e2a89bcb07b6858f8758d5d0b309b6bbfebf06ddf5e5b705b1d2d8f306d9fa9edb05add7929702d590f98f01a8edeccb04d5c7e8c703a9a4dc8350dec2fb09aec4f18704c9d594b3039db287ef44ebeee709a2d29cf302c5a2de9f0198ffd1db08cac2f3a3079e9fe6df08c6c7acc7079aa4a08304c1de86fb0395bafab706c294f6b30595f1e9ef02bdabd0e7019188c4a33af6fe810998ddac8d06c09793850593f486c108c0ce82bd0794aaf5f904bbe4dcf1038fc1d0ad04b7e99695038bc689d132fff0c90990e69ed502b3b6e081018793d3bd08b8d6f585078cb3e8c106b6a2a29f0589ff95db02b1b8fcd3018595f08f04b1efec8b0385ccdfc72d86c6bf098aecf4cb08b4dbaea90788b8a1e504aff288dd0383cefc9902adbdb5f701819aa9b32b88e3914f07d2b325990302038a000c700106ea88dbe302a3adc9a10203cfb919cc100008520101da01c6008207aca2f9f10144e5cb6fcb11000c01bf010303060003033692bca71286948d02029ed114e50303008905c3ddfad501ebf4d3c707aad7edcd0306dbf524812d000e62010583bcc5e306b38acce9020397aa18e410000a680133a3d1ab010183d20e9d030300890192b5ba9930e793b310a2b191030295f414d70303008904a2d4c7fb0892a2bf8902dbb695830306c1dd23e93a000e530102e801fe008205d1b1a5b5049ee0fccb02038af618d31600062f0106310112cadf8501028dc314bc03030089038e8595af04b2da9ad50897cf85a70306a8cb23ba2300061e01030300000000030304a69c83f903e5d9f1b70202ff8218b3030300891c00150101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block29 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨89,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block28 (.nil))
      15 1213 0x303030306000ceeaf87017f810fe40f0006290108e4c3bfcf0175ba0d9e0303008911d88c91ad0ffd95998f05a9dcb3850302e0ae1622000905890101aae2d2e738f69bcd06ef8385cf0308e7fb27db030316000c04a9011af29fe9c7011ef006a20303008902ddccb98d03a2ea83930204cadf1baa1e00062b015d9e87adb70194cdb3fafd01a787edbfbf037da10cd003030089019096bddf01578c92779325000a04960158a9e789010180bd0fbe0a000629010da0dfdab10178db0cff0303008918d2c5b2931cb0b9b7b11dcfe08ebb0302ea9216c023000803d901068bddd3990a8783d69507f3c6a1bd01e4e2e9e901b98e83b505b4b486b103a0f6d1d9079c9cd4d5029df89ebd06999ea1b90485e0ece1088186efdd07d5b289a901c6ced1d509bd9ad7cd03aeb79ff905ac8aa1b709a7b0a4b30793f2efdb01858fb88759bad1d304d4e0d4cf02c1a39ff706bcc9a2f301bea4ecdb05b9caefd703a68dbaff07a1b3bdfb06f5ded7c766fb9ff308ddc7a5eb02cee3ee9703ece3bdf307e889c0ef05d4cc8c9709cff28f9309a49da8df0395b9f18b0181fcbcb304fda2bfaf0a8987c3e703faa48c9301e6e6d7bb05e28cdab705b6b7f48309b1ddf6ff079ea0c2a7018fbd8ad3038d908c910788b68f8d04f4f8dab508f09eddb108c4c9f6fd02b5e6bfa922a98ad1049dcf8dcd09a9b49285039ad0dab1018793a5d90582b9a8d504d6e4c2a108d28ac59d06becd90c52fe9d8f102adbcdaaf06a8e2ddab0495a5a8d30890cbabcf07e4f6c59b01d6938dc709ccdf93bf03bdfbdbeb05bbcedda909b6f4e0a507a3b7abcd0194d3f3f90392a6f5b7078dccf8b3098b9ff9f14f098cc126fd038d0006049b010804990130b0f496b9011d8406930303008977df90f702d69af5e10204a7ce1ae91d0008048c01029801d1008206c7e7e2e10151f0cb74f7030300891500060488017190a1d5cb013b9008f80a00061601060002d888cf0284dddd0201a1d00f840303008903031dd897ed9d1e87d4f5df1e97becdf50302d59b15ec2b000603ae0105948bbdd75e89a8db01fc8eb9b307d095df8705d69debbb01a09bd6bf02bea0e7970892a88ceb06dac2c78302a4c0b28703c2c5c2df0996cce8b3079cd4f4e702e6d2dfeb0484d7f0c309d8df969707bdde8bd90387dbf6dd04a5e187b509f9e8ad8907fff0b9bd03c9eea4c104e7f3b59931f1a09d098495958504ce93808905ec9890e101b695fbe509c6a7c2e90590a5aded06aeaabec501f8a8a9c90286f9ed8d07db8192e108f986a3b904c3848ebd02c98c9af1089d93c0c509bb98d19d058596bca103cdb0f6b909a1b89c8d35b3f2950689bb97e9048fc3a49d09e3cac9f177c69ff906cbcdc5cd04b0ccbb8f0a84d3e0e30198cfb6eb06ecd6dcbf04f2dee8f33cdcd3f701dae1e4cf07aee98aa305f783c4bb01c181afbf02df86c09708b38de5eb06b995f29f028393dda303a198edfb08f5a093cf06da9f899102a49cf49503c2a284ed0996a9aac1079cb1b6f502e6afa1f90484b4b2d109d8bbd8a507bdbacde70387b8b8eb04a5bdc9c309f9c4ef9707dec3e4d903a8c1cfdd018dc0c59f4f07ffd225ea0302038e00061c010000000003033794a18512b1b5d70203e4f11a85030300890000030301e701c90082030301e201c800820303062d00180101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block30 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨89,1,false⟩],131,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block29 (.nil))
      15 1112 0x6018d0117fc8bb8b31c93d0e49109b19af6db0302d1be198d150009018d01d6c4b6d907ce9d8ed302c4df84f10308bd8d2bbd03031600100483014fe1fcaf02c8f199c90204f9a21df60f00082a015497d1894bd5b3b378b7c1f10301b2ce0de90303008909b8be9de1017c98af0182b822000907fc010703fb0119acc8889112c3fec0db10a190d3c90302d9ee1814000903d20102cebbb6a303dccfe5a705f8f8c3af07878cf2b302c3e9a2f703d1fdd1fb05eea6b08306fcbadf8702aec4fc9f03bcd9aba305d98289ab06e796b8af02a3f2e8f303b28797f705ceaff5ff06dcc4a583029ec9df9d03acde8ea105c986eca906d79b9bad0293f7cbf103a28bfaf505beb4d8fd06ccc9888101fed3a599038ce7d49d05a990b2a506b7a4e1a901f48191ed038295c0f1059ebe9ef906acd2cdfd01bee6b19102ccfae09504e9a3be9d05f7b7eda101b4949de502c2a8cce904ded1aaf105ece5d9f5019eeff78d02ad84a69104c9ad849905d7c1b39d01949de3e102a2b292e504bedaf0ed05ccef9ff1018ef4da8b029d89898f04b9b1e79705c7c6969b0184a2c6df0292b6f5e304aedfd3eb05bcf482ef6efea08701fd92cf8b0499bbad9305a7cfdc9764ac8cdb01f2c0bbdf048ee999e7059cfdc8eb5f83838501ed97b2890489c090910597d4bf9554b0efd901e2c59edd03feedfce5058d82abe94f87e68301dd9c958703f9c4f38f0587d9a29349dedcad01d7f38bb107a482809b4f08c8cb2ac2038b001203fb01048eb3fd9501afbbff870204f9c41da110000946018c9a90eb018df98bd9018ec3b4d3037585bc7fc6030316000803bc0103030603000503b601030309c0b8c2f517aab592a71bf8b4828d0302e7fc17c417000803b5010197d6ffef05a8d5b9e303c0c8f2fb07d1c7acef0892acd9930299a1d8b7319591cf04c293cbc301f3c596bb0684c3d0af049cb789c708adb5c3bb08ee9aefdf02f58fef83018d83a89b059e81e28f02a1bca1e106b2badbd504caae94ed08dbaccee1099c91fb8503a386faa901bafab3c105cbf8edb502fdaab8ad078ea8f2a105a69cabb909b79ae5ad09f88091d103fef590f50296e8ca8d06a7e7848104b586e5c508c6859fb906ddf8d8d164edd7f501a5d3849905b6d1be8d03cec4f7a507dfc3b1990590f4fc9109a1f3b68507b9e6ef9d01c0dbeec10281c19ae50692bfd4d904aab38df108bbb1c7e505beec87b709cfeac1ab07e7ddfac301eed2f9e702afb8a68b06c0b6dfff04d8aa999708e9a8d38b069ada9e8321cf9da708c3cc918f02cac190b3038ba6bcd7079ca4f6cb05b498afe309c596e9d706c8d1a9a94fc6a8cd08f1c39cb502f8b89bd903b99dc7fd07ca9c81f105e28fbb8909f38df4fd06f6c8b4cf7dbdb3f3099fbaa7db03a6afa6ff29e9e6d104bae8a0c501bea2e0974f08d9ed28e203020089038f00060801064301030301f0c6c6a905ace3a2ab020581ef1c87120008270117afd9aeaf07e59de4e502018ebc0cfb0303008904edcad2970163889b7aa7030300892300110101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block31 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨89,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block30 (.nil))
      17 706 0x4e87e9e701a6c287b50201fba90e0e000504e101070a0107049901050495019bc0b70101b2d512f80303008947da8a9d6ebabf9f24e8eab503029fd31bc20303008904edcafed703ecc4fceb01eab8f99369b2f7a705ee9ea8db04ed98a6ef02eb8ca39701ea86a1ab07efc4fce306eebefaf704ecb2f79f03ebacf5b308f098a6e707ef92a4fb05ed86a1a304ec809fb709b0c1fbe908afbbf9fd06adaff6a505aca9f4b9278beb9d09b08fa48107ae83a0a906acfd9ebd02a8b2bfa501a7acbdb909afa9f4b108aea3f2c503a985e9a902a7ffe7bd25f3e3e509aef79cc908aca6bbbd07aba0b9d105a994b5f904a88eb48d09acf9e5c108abf3e3d506a9e7dffd05a8e1de9101a496fef92390fd8d08ab8eb48507aa88b29902a4eaa8fd01a3e4a79109abe1de8908aadbdc9d02e593fdff01e48dfc9309ec8bb38b08eb85b19f03e5e7a88302e4e1a69762d5a2bf09ebd8dba305e78dfc8b04e687fa9f02e3fbf6c701e2f5f4db06e7e1a68f05e6dba4a303e4cfa0cb02e3c99edf07a88afb9106a784f9a504a4f8f5cd03a3f2f3e108a8dea59507a7d8a3a905a5cc9fd104a4c69de508e987fa9707e881f8ab05e5f5f4d304e4eff2e709a9b1cf9908a8abcdad02e2e3ef8f4f06defa2fd5030203b1000801b801084f011bc80484008257c5ddc51d979f970204a4e920e71400082d010184cfcea7018bb5caed2ebcc3cf0301c2e10f130005760102f9ffdf8f010187b5c1018eff0d000848010661010303060003030600328be7c50163a211c61100062901049dd2c5cd016bf40edc030300890980e7fee70d8adebdcd0eb8dba7ef0302c3de19bf2300081d0107b8d385850999ccd3b706b6c7afad030894ac2c9415000847010303020006410137e0bac6d50120ca06fc0a00051c01030000000044ebfae516f9a8f766ee93dd0301c0d60e8503030089039eb1c39d010185fc870184bc030300892c00170101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block32 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block25 (.cons rankEightThird13component_54Block24 (.cons rankEightThird13component_54Block23 (.cons rankEightThird13component_54Block31 (.nil)))))
      20 350 0x61b6838f019d93d4fd0202ac9a0fb20f001001960101fcd7acbf07b0a3b5f50996e7b9870305bb8031c215000c01e1010601d90103b3d7cbb505ede8f9af0203e4a0228a03030089140005370182b3a0af5b89a3951eade1870301b7ba0f11000501a40102c38cafe7017fc7cd0194c60c000e01f80107019001bff2ba8701869b9ae10201ddbb0dcd0f00050190010306000300060601030306000303060001c2d09bf301d482ccf102688211e31700062e0122abfde2bb22b89cbde90271b80ef5030300890ffdeecbb119bef1eabb12ca8cb6e90302d4a919ea2800081d01098194dca309dcb7f0c1039ee7faeb0308cbec2cdf150008340103030200065e0101a7cbf4a2a37db4f2aef10221b907880303008903d89cc98905f9fff8cb0204fbc51ee524000830015dd292df1f9bb0f53a81a8d70301b3e70dad030300890cc2f1af8b10e8f1ccb902018df0c301869d030300892c001b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block33 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block0 (.nil))
      18 232 0xa0284012bfac9e4c122918f85cb02068a9b198307f312000c01dc01019a9981dd2ca79cfbdf020598b117c8030300891400070a01076c0106680101d6019400822ee3fa992aacb8f30201a9ce0c9e14000616010295b894fb02a4ac8ee9021996da35ab1000062e0116b88eed07bdafcf129dc1c50304dea017910303008905f3bebc810aa9fcc5ab0203deafc001e8bf030300890000002f000b5e0101b3df869b3bf5828978d8b683037dc90bab1200062c0114450137e7ffb5d13ec194b7db0204e7d016f207cc0303008916000a0a0106040105000303030306000303060b001a0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block34 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 425 0x303369abe8b5182b0d90198f3f2f3030280df0eaf03030089058c9df3d101d9b4d19b02268e9c3ed329000835012ba8d98d1e96cfaf19e5f6e50309959f1edc0303008906e8d4918315f8efbb811afea39eab0305d48ea502918c2d000858013f9dace1bf40fdce9bd50206d1b41ad2030300891400070a010d710101b5f3c8d37bcadef12998f4fb0301d8ec0deb030300894ed1eee0a9019790bf92e3022098963ca7280008350128c998851da1b9d7299da19d0307def61dc90303008912e2c8868b06a0edacd915e0f7eef30304e3cba70286f12d000e01cc010601c80126b3e88b018ad9dad901ac9180f30317eaa937ef1400064f010b83e2df2393aef52b98c8a70305ddcf1bb30303008909d4fdc5af0d87a8f1e50e988cd5f70303c8ac15ce030300891db4fcd0c9d113d1fdf5c39b10b0feacc1890303c4e48c01f3c549000d36018da1d79d6e84e3df01a2ca83f5030194e90ccf0303008901a5c798a1a701b48cf7d38d02168bd537812900061f01061d0101a2b5dd8d3691f4af50ffc2e50314e8f635e50303008900000000030303030600030306000106008129001d0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block35 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 232 0x2f7d7fd9503a58be9870246f40cc2030300890cb99e852990f1f70203c1891fc12100064401000006cff69ff705d9cad9fd08f18a91ff0344800cbc0303008901040081001f000904010303060001c9edccf543a4c4a716b6ec8d0338ea0bee160006150102a8bcd69103b0bacadb0235de0be40f0006170101b2a1ccd88708c89ca299ad0232c60bc4110008130102e3bcbce3b7012ec70ba20b0008130101dd988eeaad012cbf0b950303008900000303000004edda9c8ec301cf9e89afc10229980afa03030089078ff3d68cb902affbf284930227f10aef03030089030341003b0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block36 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block35 (.nil))
      20 1424 0x3030303060025deabc30cca8ec10261f20d1200050a81013098cdf1108899fb0201ced513dc0303008909a9df9da305d18d869708a9f292cf04d19ffbc306aa97fda702d1c5e69b05aaaaf2d301d1d8dbc72b89bdaf06dcc0e0f309b5a5edab05dcd3d69f07b5cbd88303dcf9c0f706b5decdaf02dd8cb6a370e3aadd07a29acea109faffdad906a2adc3cd07fba5c5b104a2d3aea506fbb8badd03a2e6a3d101fc9785b908adcea8fd7ca9fae507ade19ea90986d9a08d05ae8789810886ec95b904ae99fead0492febaf13aaca3e5039391b09d09c4c8d3e10193b79af507c4eebeb913ca90a106c581b3e5059eb295cd01c5dffec1049ec58af945f2f3ed029eeaf5d108d0a29995019efdeafd07d0b58ec105e48c82fb028bb9ebef04e49ef8a7018bcce19b02e4c4e2ff0995fc86c301e4d7d8ab08968efbef06efbfddd70396edc6cb05efd2d383029780bbf703eff8bddb17a6a6cf02f08bb38709a1c2d6cb07b599cb8503dcc7b3f906b5acc0b102dcdaa9a504b5d2ab895d8093fd03b5e5a0b509e79cc3f907faf3b8b304a2a1a1a706fb86addf03a2b496d301b68b8b8d07e7c2aed105fb99a38b4f04ec802295039b000c03de0102e6dbbcc903f4b5acc30202a5d717c110000803e30108ebc498dd08f2ef8e9f05f8bbf2b5035d9b0dc214000506c901a798edaf01f693dba501b1a1cf970301c4e41313000503ce01058397c6ed09c7d3cbb908c6c29a810380f4e3fd05c38e85d90a87ca8aa50986b8d8ed03c0eba2e906c2fb83b17dadcdad0a86a5d6c504c0d8a0c10782f1c29d01bda48c993c92dae10580cedfad07a2ece1d301dd9fabcf5c8dfa9705a0c9fee307e2e3a0bf029d95eabb019c84b98305e0c0bdcf08e2d09e97039d82e893029bf1b6db06e0adbba709a2c6dd8303dcf9a6ff02dbe7f5c707a0a3fa9301d88ddccf069cc9e19b059bb8afe309dff4b4af0298849bbb06dcc0a08705dbaeeecf15e1b8cb0397f1999307dcad9ddf06db9beca70195ceb6a303d7e7d7ff089ca3dccb079b92ab9301d5c4f58f03f7e2f7b508bc9efc8107bb8dcac901f5c094c504b7d9b6a108fc95baed07fb8489b502b5b6d3b105b7c6b3f909fc82b8c508faf1878d03b5a3d18905f7bcf2e531efbce109bae7c5f903f59a8ff50697b8929b51eadc9709dae2e5af049595afab06d7aed1870191e19b8310cfe9cb04d58bee9706f7a9f0bd01b1dcbab930cb898104f5878dcd0797a58ff301d1d7d9ef03f3f5dc954f04ceae22830389000602d90103030000000009f2d088cf0ca6a1fbb5048ce0d3e7030297d217b51b000802e30167e5d08acd8f019c8ea1d995853484e0c8b1d70306ce03d2030300890303060001ac83c78d01c0d7cbaf0253b60d2e000502e40145f6fbbf3992cbb50201b08e13820303008906bba6b8f49903cfbfef809d04dad588ca8501eeeebed6890199b2a7f5dd0590ae8bb3c1069bc3a4fda903afdcdb89ad01f9e9b68faf05f0e599cd93199885e59b049093e9a2ff03bad7d2c2d34ef188ced701da86a298bf05d18285d6a306bcb48ba99b03d0cdc1b59f04dbe2daff8701effc918b8b019abffaaadf0591bbdde8c3069cd0f7b2ab03b0eaadbeaf01faf788c4b105f1f2ec82951aa5d89a9d0491a1bbd88103bbe5a4f7d54ffedb83d901db93f4cdc105d28fd88ba5049c9cb391a701b0b5e99dab02bbcb82e79306b2c6e6a4f704fcd3c1aaf90290ecf7b6fd5af9d2bcff270490ac20f9030201ff000801970101b6d2b4cb02d1ee8499024fd90cf80303008953ba80db1be8d5c90203f8e320c90303008925000801800105acdaa0a301e49e8ae14c8a83cb034b8e0cdf0303008901a2f3f2b301a1a8bc9101a0e4d4db0303dbdd208b030300893000054801aaa88f9907f98dacb309be84b6910348b80cce0303008902a5de948961f4dc8301fbb1c8c10303cae61fde030300892f000701011114010303060300100101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block37 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block36 (.nil))
      15 864 0x5e8cb7a9016faf0efa090006290119c4eef30102afd215dd0303008902deb8f9d907d0eecfd305f3d2d8e103078ef825d1030325000d048901b68bdebb019283f4e901ef8cdde30303afbf1913000906810133d1f895a1119ba8878b23bef1f5d9034086bd70f315000a06850106f596e38b02a787cbd905d7ecdbf3030186a50ef015000503ef0189cc88892deed8835dfceb8103029bc015cf030300890589a3a5bb07afebc9ff01f2f2d8b70499bafcfb05d09af8ff07f6e39dc302b9eaabfb04e0b2d0bf06de8aa0870984d2c4cb03c7d9d38305eea1f7c707a581f3cb09cbca988f048ed1a6c706b599cb8b02c3b9808504ea81a4c909b791edd101d3d0d7c5038ab0d3c905b0f8f88d09fe89c195029ac8ab8904989ffad106bee89f950181efadcd03a8b7d29104df97ce950785dff2d901c8e7819103efafa5d507c1edefe909e8b694ad04abbda2e506d285c7a90888e5c3ad25a4ada104f2b4f6a90798fd9aed0996d4eab501b393d4a90680a49db108a6ecc1f509ddccbdf901fa8ba7ed06c79bf0f508ede495b904fc83cab307a2cbeef701e5d2fdaf048c9ba1f305c2fb9df707e9c3c2bb02accad0f304d392f5b706d0eac4ff08f7b2e9c303bab9f7fb05e1829cbf0797e298c309beaabd870481b1cbbf06a7f9f08302b699a4fd04dce1c9c109a9f292c901c6b0fcbd02fd90f8c105a3d99d8509f0e9e68d028da8d08108a5d1bfcb4290a9bf058fa0f2c707b5e9978b03c488cc8505ead0f0c901f8f0a5c34f06d2c025b8030203a7000a2301030303b4c7cea1048eaedd8b02edf0ab99030392ef19e217000a54010501f601e3d5ef9f02cbf1fab503bca1d6e70377eb0eb913000501a601b7cabee501e481abf701f2e8fafd0301fcfe14ff1400055301fecee48f04d89db4f508a4908e870305f6fb24ae14000c01a40108e2eba38d0ae7c2bb8f0bbeb4ede50302e7c1198315000801a4012797c2f5a3a52d86a2dfd0b7021cbc078d110008200106c78ceda7bd65cecbc0d8bf0185a6b5dcbe95031b9e06fd030300890303060038f4af8902fcf786837efd82810369d60def0303008901f0e5e09350a1f5b101cfde8cfb0301df8c14930303008906f1dcf7a902a5f4a7e361fc8da103059da622f362000621010303000000000795a2d1a30af8d7f6b10c99e9d88b0302bd841882030300891f00170101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block38 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block37 (.nil))
      12 778 0x58aefebf016bc10fd8090008019d013cd3d3855395b7d71bdcbd9d0302bb9616e51200081d0104e8a8878f04fbbb95f501d3e987a70307f4dc27bd0303008919000649010501d101929aed06e7b6870783e9e503048a8e1b951100050e01dea1e989017dc90da90303008913b7bbbc8706bd93e9ad0294b1a38f034dc09c76b82200061f01075501030600028cd9aab302a380ce91026ddf0f9712000834014a92d3c13898a9eb329a9bf90302c2f616881200061a0102b3b5d3c366bcc6c106fe9abecb0307c8e2269c030316000c03ff0103a2fa869902ca89b8f302acb99f910303caf11aa61500061a016997bfeb0182a2f0d9018ad1abd303448ef472d41400080482010696ccbd09d8c1af0aeebdd5030194a60f8d0303008903034ce6d5bf3989d59551fce3870302b98b15f92a000703b301b3c197ad0281faf68909a8f7ee9107f7b1cced7fd2a6b909d895bfe506f588fd9d05c3c2dbf906a1fdffa104f0b7ddfd028dab9bb55be4fa9103ee8f8ead02bcc8ed8909e3c5e59108b1ffc3ed02d497d5f301a2d1b4cf08c9ceacd70798888bb320a8e4ff08f8ebfeab0695dfbbe304e4999abf05c2d4bde704918e9cc301ae81d9fb0a86c4f3a7038ee5ccf301dd9fabcf09849ca3d707d2d682b30195c4d2ff09ee87ecab078afba9e305d9b588bf08ebdf9cdb07ba98fbb704d78cb8ef03a5c697cb048481baf302d2bb99cf09f9b891d708c7f1f0b301d092c9ff1ecca8db07c5c9a0e3069482ffbf369b91c5098edeaaf106abd1e8a904fa8bc785088cb5dba106daefb9fd03f7e2f7b502c69cd69103a4d7f9b901f391d895099a8ed09d07e8c8aef970e988c509c9aca1f106e69fdfa905b4d9be8509e0fb8adb08afb4e9b705cca8a6ef049ae285cb07ad8c99e705fbc5f8c30398b9b5fb01e6f394d7069394e1ad04e1cec08901fec1fdc14cfbdc9d04f99da8f303c7d787cf07f3f8d4a54f07aba126820302038b00062301000000000303019d8cbda703b19b828d048d9feeaf0303bcf41a951b00061d01030336c7dd8ca54dd8e895b737d3b1fabd034285ae7287030300891b00110101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block39 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block38 (.nil))
      17 752 0x30302000504d801acce9b94bd39c4deb1bf024fff0a8b0f000804c00102adb1df0481b4e507e584d70301b58e10b8030300890193ffd8f531aac8a70191beeb8d0302b1c817f12a000704a50194ee918f048790e0f305ebd680bb06ddf8d09f018f9ca4c30281bef4a703e68493ef04d8a6e3d3078e8285fb0880a4d5df09e4e9f5a74d838abb0588b099af05fad2e99307df9888db08d1bad8bf098acc80b109fceed09501d7aab58d02c9cd84f10784fa93e507f79ce3c909dbe2839143fb98a502f9d6bacd03ebf98ab105d0bea9f906c2e0f9dd7484ce8101e6a79de503caecbdad04bd8f8d9161f4e9d501d497b9b903b8dcd98104aaffa8e508e6acb7d909d8cf87bd01b38aecb502a5adbc9904db88dec105cdabaea507b1f0cded08a4939dd102d5b6f1f503c7d9c1d905ac9ee1a1069ec1b18506d7d2d8f707c9f5a8db09aebac8a316d3ddb704d280ecab05c4a3bc8f07a8e8dbd7089b8babbb46dd939301b8ffe2f7039dc582bf048fe7d2a308cb94e19709bdb7b0fb0197f395f3028a95e5d702c3a78dc903b5c9ddad059a8efcf5068cb1ccd93dd5a0fd01aff7f0e10394bd90a90486dfe08d04bff187ff05b293d7e30796d8f7ab0888fbc78f08c28cef8109b4afbee509edc0e6d74f07d6bb29af0302038b000a01cc010601c40102db9d94ed02b295938f02a4bd92c50304c3e31c14000901f9016789dfc0f922adf595d30bb9fcb1f1030195ba0dfb030300892f8a87e7d72db991eb9d4ad3f9dfdf035c9fa07c8e2e000a01c3010497968aa5f501b2b283b7a705edb09ce08d0342ce09be030300890303060001efdd8ce101ab97e8cb0268e60ffa2e00061a01030340b2bfdb54b586c91c91d7c30302b4c717971400081d0107a0c1e38105e3c3df9b08d2c7c6e90307d2a92894030300891900060601000000000303018183dfe303a7edb8a102cbdac9cb0304a2a11bd11b00062f0117e6bade973389df809d020183b00dc6030300893ba8fbe49931c3b8bfb34c8286d19103518afa78bc030300892d00170101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block40 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block39 (.nil))
      15 812 0x2386bc9eaf013b9a12ab0a00062d0119a99c9508b8b487020292c31ad203030089088f8c9abf02daaede9504a1bdb2f70306b7cb2e9303032900110495018ffe89cd01afffadef3ad58fa5030482bb1fe113000835011690deb936fde2c371c4fca10301d0b70fc9030300891da3e2a4f727c1dad4fd0d95f3c6ff030180d2a2018ab92d000c049501018a9b93dbe501468e11f70b000603ca0123f4e9e73095af8d0202a8c61a860303008903eb8ea8b509d792f1d1019b898ee907878dd88506858896a101e783a4ed03b582fcd509a187c5f12ef2b7a9069af780c507e8f6d8ad03caf1e6f902c8eca59508b4f0eeb10a82f0c69905e4ebd4e503d5e99c8b09c1ede5a70185e482bf06f1e8cbdb05efe389f701d1de98c3039fddf0ab098be2b9c719cdaaff0685d1f49b07d3d1cc8303b5ccdacf02b3c798eb089fcbe28709edcbb9ef05cfc6c8bb03ab9f83b70997a3ccd35b99e9eb06c79eb38705c598f1a301a793ffef02f593d7d708e198a0f309f98cccfb05db87dbc707a987b3af038b82c1fb0288fd809707f581c9b309c381a19b05a4fcafe70395f9f78d0981fec0a945f4ddc106b1f9a6dd05aff3e4f90191eef3c502dfeecbad08cbf394c909e3e7c0d105c5e2cf9d0793e2a78502f5ddb5d101f3d7f3ed07dfdcbd8909addc94f1058fd7a3bd0380d4eae308ecd9b3ff30cfd197069cd49ab3059aced8cf7cc9e79b02cac9bf8308b6ce889f06a7cbcfc50289c6de9103d7c6b5f909c3caff9507b4c8c6bb0396c3d5870187c19cad4f06f9d32d900302039f001001ab010489c59def02eca2c0e503f6a2adf703049ff81f8715000834014799c69347abafe176feebab0301c7a70f9d0303008948fa8192fd36898fceff2fe3bf8dd5037b818f0187b02c000621010854010303060001c083d09901ddb18bb302569a119813000614012cdfa1e30ef58ba10202a6e618fd0e00061b0108d8daaef909cef9e1b3039aa8cb910307baf12ba2030300891900060801065301030302f0acfacb03f7d0c19902e6a6a1f30304bac01de417000832010dccf6f1ff04c4a7d0d50201b4e90ecd0303008951baa3f49138f3f0c4db30dcb4dfc9036fcda70181e8030300892e00130101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block41 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block40 (.nil))
      16 785 0x62ceb99120efbddb02029b910fb1030300891200070a010b04e60100000893ece19b02dbf9cb891bfa9b9d830301aaaf1d9a030300892a8afef8e102ccbbe2ec9d07919daad3955ef9fe95f103b699e1a6bd05d8cac599f901c8d7fcd09103eb88e0c3cd79e395d195039c93f9c4d107e0f5c1abc901aed294eea50485f1f7fef106a8a2dbf2ad0298b093a8c504bae0f79c8101a1cfa0fdaf03c48084f0eb0888e1ccd7e301d6bea09abf04adde83ab8b06d08ee79ec702c09c9ed4df04e2cd82c89b01f1a7b7d5e30493d89bc99f03e5d2ffb702a696b6f2f304fdb69a83bf079fe6fdf6fb038ff4b5ad9305b2a599a0cf0390d7e586cb05b388c8fa8701a39680b09f03c5c6e4a3db069ce6c7b4a708bf97aba7e304afa4e2ddfb06d1d5c6d1b703e0affbdeff0682e0dfd2bb01f2ee9788d304959efafc8f06ecbede8cdb3a9bb1cfb704fefcf9b6af07a1addda9eb04889c878b9906aacceafed5029adaa2b4ed04bd8b86a8a90794aae9b8f56287bcfbd105a6e984e2c907c999e8d68504d7f49de3cd06faa581d78902eab2b98da1058ce39d80dd07e4838091a901b1dfd3d48505f6c19bbafd0898f1ffaeb904ffe0a98fe707a2918d83a303929ec4b9bb05b4cfa8acf7088bef8bbdc301d9cbdf809f069eada6e79708c0de8adad305a7ccb4bc8107c9fd98afbd03ba8acfe5d505dcbbb3d99102c3a9ddbabf04e5dac1adfb01ccc8eb8fa94f03ff8f32cb030203f7001101b501daa5f6e302b1edb3e165f9e6cb03038efa22e813000835017ceeede70188ead5ad5d9bdfbf0301c3b511890303008921c6c7bed928f7fcb2f34993c7f7d10378ce880197e32d00065a01085e01030306000303060002c39b90f302b596c5d102b0bfd79b0301a58612cf030300892cb999814196b8ab488aedb9030289c31b870303008909b3f0aab309edabdff103a4b99ffb03069cca2eef03030089500006080106540103030280ddcf990293fffbf35bfffed1030486a320a116000834013bf883c57398b1f726b2e5fd0301cc850fe8030300893cb69e979b31f2c3fb894c91dfe583037df7b6018cce030300893000170101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block42 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block41 (.nil))
      14 196 0x30302000a5c0102b8e5d9cf01048eac60fc0b0008280103036acc1bed00820303328f8090ed4c9b9ec1cf19b3dfc0c50359808c01a7fb20000c018a0101b7928bcd3d8683ef0202d29b10ab030300890303060003030600000012abbbf3b9068ebed1930202a9f034c72d00061e0103030200064d012dc29cc39b0f9689c1890202b5ca249610000633010189cae8df2deea2f56ebfe7870301b4d111de0303008907f6e79d8102d2a2b4ab3cb1d4cdb9036fbe8b019dd6030300893100150101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block43 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 448 0xa6d0102c2ea80f0f713efabe1affd023d8a07ab030300896cafe8ef248ff8a50180bfe4b70322eae83ede28000633011a91c8d52897fbc70db2d3ed030988c120810303008915c5ebb2bd10a3ecc1bf05b6ceeb95030595edc70291bd2d001202b8011495d8b7dcd506dcc892c9c7022d9c06e611000501d10192d48cfd30f1aeff4ac383950319e5843a8f1200062301030301a7019300821afadae0cf18dccff5c527dbd3a7970306db961dd31d0006390107fb94b5f914ecedc8d31992e0cef10303eded16bd0303008914f4959c8d87199598c084ad11bea69bac8f0303e9ffcd01fdad33000a760102f18296c2b90129f506d9030300892ceaf5c10183b3b8eb01a0a0f9f90317f48a399d23000649011e84ddbb0a81c9e91389caa303069cba1d990303008910c487d8f10ecdf5f8fb04efa7a8a90303bbea15e5030300890191ede1c7d306d1a19fa7f10203c69dc401f9ba030300894700066c0106ac85989dd30127c006c60303008941e9aceb018ab2f5f92e90fcd30316c3fb37fb220012330106a987b4a0ff0121b806a30303008945f3a8f751c3d6bd1b96c7bf031388fb35d4030300890000000003030303060003030632001e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block44 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨73,2,false⟩,⟨89,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 135 0x30302000529010306eb040105000a3a017f02487d01bd1f081830241e070c0e000b019c01039b0252290b0a19233c1c4430301818010e0503990203170024560101ff020100007a0182470124030120161501b0322b0d0e0000190009380101f1021d13696718022f1818310a0502001100190601030303030700010700810a00330101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block45 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 233 0x3a1aac7f7018b8e97fd023a930ca103030089010400810000058ab8bf8105bc8e82cb09affb86d90336da0c802d000815010600029cc9aaa1f10132b10bdc0d000813010382ba8299db0130930bcf030300890000030300006beae4ebc523f8f6f997022cc90bb2030300890bc39ec4cdbf0ca48e92f8f5022b950ba739000760019eeda4bd950128fa0b940a000638013481bd96d711ab94b29d0226aa0afa0303008902e8b689a4cb01259a0af3030300891b96eac9e309a9b5a1a3c10223cd0ae5320006170107c0b5e0cfdf0c8394c997d50221d00ad203030089030303031900470101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block46 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block45 (.nil))
      23 933 0x2ce85e7d39a9901dfdfe5e9f09302abb0fdea9ef103079403e51a00066b01060002e792c5ab02f28cb6d9025aa30dcf0303008916eba4a907ceb6e30201becb13e42300056501cece8dcb44efaf9916fabab30304bbe322a312000603930106290173c7b8bd26c2bdbf0256a00dbb030300894dc0efed19eafacf0204a2a221f01f00063c010602e601030306000885f5f1e502d7a7a5f772b7e1fd0351a50da11700053701c6a4afd502988fe6c701c8b1e2ed030482ea21b0030316000901f601e9fdcc9f08ccd9ebd50998a3a0e7034eb20d8f0303008901f1bbccaf02ab9ec3a501d18fc0d70303f0c1218103032e000801bf0102cced9bb301f7e4ebe1024cdd0d83030300896d99cab760e7fdd34884e48b3bd397a76cd4cf9360a382af47bfe8e73b8e9c836cb291c16080c4dd479dab953aebdeb16bed969d5fbbc9b946d8aff13aa6e38d6ae39fd55eb1d2f145ceb9a9399cecc56a9ea4b15decd7cd4589be8538d7f1a169fbe6df5dca99fb44e780b338b5b3cf69b6ebbb5d859ed744a2858f37f0b8ab6994ade95ce2e18543ffc7bd37cdfad968f1f0975cc0a3b31eeae1912703e5fd20e30302008903030000000006f89d9af108e2f5d7bb09b19396a90349cb0cfd01d3000540019cbdfee15ee9ffcb018fac93d90303d28a20d4030315000503bc010a040103060003ad91f2b308a19de1f109f2ccb1db033dc00cab0303008902e1c1b4a302b8a8b5d701e5f6b8bf01bcddb9f302e1afac9702b896adcb01e5e4b0b301bccbb1e702e18b9bff02b7f29db301e5c0a09b01bca7a1cf02e0f993f302b7e095a701e5ae988f01bc9599c302e0f08fed02b7d791a101e5a5948901bc8c95bd02e0de87e102b7c5899501e5938bfd01bbfa8db102e0b9f7c902b7a0f8fd01e4eefbe501bbd5fd9902e0a7efbd02b78ef0f101e4dcf3d901bbc3f58d02dfcdc78102b6b4c8b501e482cb9d01bae9ccd102dfbbbef502b6a2c0a901e3f0c39101bad7c4c502df97aedd02b5feb09101e3ccb2f901bab3b4ad02df85a6d102b5eca88501e3baaaed01baa1aca102defca2cb02b5e3a3ff01e3b1a6e701ba98a89b02deea9abf02b5d19bf301e39f9edb01ba86a08f02dec68aa702b5ad8bdb01e2fb8ec301b9e28ff702deb4829b02b59b83cf01e2e986b701b9d087eb02deaafe9502b591ffc901e2e082b101b9c783e502de98f68902b4fff7bd01e2cdfaa501b9b4fbd902de8ff28302b4f6f3b701e2c4f69f01b9abf7d302de86edfd02b4edefb166f9fabb4f0385c01f870302008903af002b0101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block47 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block46 (.nil))
      20 1158 0x4fc91beff04a2edf7e504858ce0870372ae0eb60303008901f1ff84950285d2bcc7579bbeed0301f1b714fb03030089099ff7e4ff09e6d8f3b506d0a0e4d70305d4a724a7030347000a03de010bcfd0e3b50893abe48f0ba2dafcd50302d78b18fe15000a07b7010303060001f1aa8dc501c4f396970269f80e8f030300894fa8c0e71ab895cd0201dfd314c20303008904dad29cb501fa9a81f106c3b387b903e2faecf50aeba2f107b4bcc2fd01f3cc8df5099d9dae8175a6eab9089ef88ac502de87d5bd0a87d8f5c906afc9abc503cf9191810898aa96c905b7f1fc85098cdacc8b06aca2b1c76bb1fcbf0895839ccb04bcf3d2c701dcbbb88306a5d4bdcb03c59ca38705a7af9a8f02c6f6ffcb079090859304afd7eacf57c8a0cb088199c0d702c0a98bcf09e9faabdb07e6e1f0e70586a9d6a309cfc2dbeb06ef8ac1a70396faf7a336c2dcdf04ffdbe2a7029fa3c7e30481b6beeb01a0fea4a705ea97a9ef0389df8fab09bbd8fff706dba0e5b3019ab0b0ab08c481d0b7028ee0e5ed09b8b285f903f7c1d0f1019789b6ad07c983a6f904e8cb8cb509b1e491fd06d1abf7b908b3beeec105d386d3fd12969ef507bbe7bf8103e3d7f4fd01839fdab905ccb8e08102ec80c5bd06c0e995c303e0b0faff08a9ca80c705c991e68301f1829bff099ad3bc8b03d9e3878379aaecbf04ce93bcc501eddba28106b6f4a7c903d6bc8d8507aba4dd8b04caecc2c7089fd592cd4f059efb23c503b3000803d901051801b897f08f01bdb2d0850202bde918bb0f000803de0104ea86dbbb04aea6a89906fad4f6930364f00e880303008962e29ed901dfac96b34ab9b2910301d4fb14b703030089078c8ee2cb07cae4929f08c88ef1c70986e4a19b01b685d4ef01f4db84c302f285e3eb03b0db93bf13fcf48752d2a3db01cffd8383028ed2b2d704c7fda0fb0586d2d0cf0683fdaff706c2d2dfcb06e1fdb7b507a0d2e789089dfdc6b108dcd2f685018bf4a9d901cac9d9ad02c7f4b8d50386c9e8a909f3f583c128c0f8c501a5ebd7ed01e4c187c1049debf5e504dcc1a5b905d9ec84e10698c1b4b5068ddae18906ccb090dd07c9daf0850888b09fd937d1d3ad76a7838101f3d1e2a902b2a791fd099fd2ad9509dea7dce951c981c101909eb19503c9c99fb904889ecf8d0585c9aeb505c49ede8905e3c9b5f306a29ee5c7079fc9c4ef07de9ef4c30dc0a8974c95d7eb01c9c0b793028895e6e708f5c181ff09b496b1d327b7d6ab668d85ff039fb7f4a303de8da3f704dbb8839f059a8db2f305b9b88add05f88dbab106f5b899d907b48dc9ad09edb8b7d12284acd5019faf8bfd01de84bbd101fdaf93bb02bc84c38f03b9afa2b703f884d28b0497afa9f504d684d9c904f5afb1b34f04fef123b2030203b700065201000000000781a4a8b906eb8fdf8b0ba3e1edc90302aed018ae1900061c01062f0104c990c489038fdfd4eb02028eeb17cb100006150137ecb7b703b5c5e8fd020282e117a80f00061f01030306000abc8a80ef08c690cbe50cfbcadaf70301f3ef16fc1900061b0109dbe8e9fd039ecdcdff0bb5d1eaa50301eb9816dc030300890000010400811f00230101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block48 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block47 (.nil))
      11 1193 0x2893aecf0159a20fc709000807d4010b95ebc1d5010298d316cd0b000803dd010785b1d5df018beab0e309aceedc8b03b3a7b78f03f1dfae930882a1c3e706999cb4bf1fd58fc307d4c499cb01dafcf4cf09fc819ff70482b9fafb04c0f1f1ff08d1b487d306e8aef8ab6ee7d3af07fc8dbbc10282c696c519c1879d04aa839cf104e8bb93f508f8fda9c9078ff89aa10196b0f5a508cb9fffad02d1d8dab168d3cb8904f995e0dd05b7cdd7e109c88fedb507df8ade8d01e5c3b99109e9c5878503effde2890286f8d2e10697bae8b506d5f2dfb95cabbabd08fdafe5e50383e8c0e92ece90a104bf90a5f502d68b96cd06e6cdaca107a585a3a501abbdfea909ccc2a9d103d2fb84d55697b29704e6d9c7eb02fdd4b8c3078e96ce9707cccec59b01d387a09f09f48bcbc703fac4a6cb01a5a9f68305b5ec8bd703cce6fcaf07dda99283089be1898702a299e48b3994d4e304c9d6eab701ccf397f905ddb5adcd03f4b09ea50884f2b3f908c3aaaafd02c9e3868160ddf6d904f1a08cad01f4bcb9ef0684fecfc3049bf9c09b08acbbd5ef05afd883b109c09a998506c3b6c6c74f06efdb27930388000c0486010504a90188c8ecf55898a4a701cdc4e6a50303d2fb1af8130007048d01f5e7e8bf0179c40ddf030300894cb6cf98b719bcefddbd3fc4cc8bff0345a8aa75b922000a04870102fe8180fd05c5cfadff048fd7a6950358af0f130007058201019ecdb08f34ef908511cfdad70302a2a516be0303008906efaec0ad438edec907fee290a101d2c2aebd13bff5b903f1a9cea501a2f3c5ad0580dd9e9906eff5d4f143d5f38d07ffa9a4e501d389c381148789fd03f1f0e2e901a3bad9f10581a4b2dd06f0999f9343f9bdaf07ffccef8701d3ad8da314aad49f03f294ad8b01a3dea4930581c7fcff06f0e0b3d744c0d1f308809483cb01d3f4a1e714f1e8e303f2dbc1cf01a4a5b8d705828f91c306f1eedcdf45cefafb0881a2acd301d582caef168091eb03f3e9ead701a5b3e1df05839dbacb06f2b5f1a346968fbf0881e9c19701d5c9dfb316c7a6af03f4b0ff9b01a5faf6a30583e4cf8f06f2d9bbc546b9d9e108828d8bb901d5eda9d516eaf0d103f4d4c9bd01a69ec0c505848899b106f3a0d0894780eea50882d49ffd01d6b4be9917b2859503f59bde8101a6e5d5890584cfadf506f3c49aab47a4b8c70882f7ea9f01d6d888bb17d5cfb703f5bfa8a301a7899fab0584f2f89706f3e7e4cd47c882e908839bb4c101d6fbd2dd03c5f0bf9307a3da97ff0992cf84b54f06e6f026f9030200890000039b000b019901fc02ea008201d3bacbc701f6d09e8503b2bee9870303b3fd1ae71a0008700102a401f5008238949df2f549e1dbbde7348e87a0ad0340dbd274ed1b000a01990109a0acf90bb6b4b303e7bc91030181d70f830303008901b8faefd33dd3cff101bbaf86fb030291e415eb0303008904cbf6eab908a0839ff302e0818ad10306b5ac25e9430008290100000000030305aa02d8008202e2d9fbbb03d6c28899019cebadb3030385871a842100062301030301fc01ec00822491d4efc10c85f1cfeb1fc4e3fbd90339e09171bd03030089210006240106b9ddb4ecd302939f91cef1021ee707b2030300890303060003030303061e00120101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block49 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block48 (.nil))
      12 925 0x159498890151ae10a809000629010cf6f7f301029edc1709000506830106a8acb19908e9bfe29309d4c69d910306dc96298815000a069a010804f30101f6f2a0eb52a68af902fbdbb883030487911ca21400082c0115bf96b3d9010193880eb5030300892cf3e78d814681c99beb17ab98b3f90353efca7b9a24000a04fc011291cdf4930182f782e9e90237cb098d1000062b010600028d86d5d5029481f4c70257860fe6110006049c011eea8a9723bab0dd0202a98f160d0005049e0103030bcc03d40082019f89eecc9502b9c8c1eac104eec5e8a7991f9affd3a539eae3f8e101d4a9b7978d0489a6ddd3e505a3e5b0f29104d9968ac49909eba1f0a502bee8c8acfd03d9a79bcba903f3f6fff0e5058eb5d38f9101d9c9bdd9c902f48890f7f54cb2dccdfb01e6f1afeca7049beed6a8ff05b6ada9c7ab05d0fd8dece70181d2a598f303b6cfcbd5cb04d18e9ef3f70486bef8c5ff05a0fdcbe4ab01ec91b6aee30386d089cd8f03a19fedf2cb04bbdec190f70186f2abdbaf02a1b0fef9db0590edf4c3e741c38beff302f6c0b2accb0490ff85caf704abcee9f0b305c68dbd8edf0291a1a7d99703abdffaf7c302e190d4c9cb03fbcfa7e7f746e392b2af01e1a1e5d0db01fbf1c9f6970396b09d94c305cbadc3d19b7c82dafda704be96e2c5cd05d8d5b5e3f902a3e9a0aeb103bea7f3ccdd03d8f7d7f29904f3b6ab90c501beca95dafd02d988e8f9a9028eb9c2cbb103a8f895e9dd05ddf5bca6b5018ecad3d2c101a99ab7f7fd02c3d98b96a904f8d6b1d38129abc8ff8d03ebbfd0c7b30585fea3e5df01d1928eb09702ebd0e1cec30386a0c5f3ff04a0df9992ab6bf383dce30286b1d6fb8f05c8c5dec3b5799af5efc103ae989cac9904c8d6efcac502a181bba0cb03bbc08ebef70193eada94fd4f06fbae27e103020089000003e4000c019f0102ffc5dbf702affece9565aa9a870303f0cd1bae1400062f012697a9d08524c3efb2d7020181a00dfa0303008945a8cefead4e9396c1cf518c83d8850349dbc477a329000a01ac01088ca0a30aaab2d103b8e69b0301a0bf0fdb12000577018ae2c901a381e98336aba3810302aba816ea0303008908c2ce93ab0699c7efa90288c2cfe3030781f927c6030300892f0006060100000000030306cc02f5008203cddad5f903fa97d18301a8dd9b810303e1bd1b9c210006350166df929fbb01b2c6dad1a901cbe99db7a3037da80df1030300891fb0d3ddf325fdda80b10cd4c8d5bb0347bc9376d4030300893300110101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block50 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block49 (.nil))
      16 1262 0x30302000505fb01c48cf4998741aefc88ad023dcc11b60f000603d7011c91d19d09b0c5df7fb9ecb503028ba219a8120005059001f4c3edb7038da8c4eb05c8fbaea301e1e085d702f1eaaffb0994d8c1ff01c6a1f0e707e99082eb04f6c0efd3018fa5c78703caf8b0bf09ede6c2c373e7b2970796d5c49b09d2a8add305eb8d858708fcc48e890595a8e5bd07d0fbcef503e9e0a6a904f9ead0cd0192cfa88103cea291b909f190a3bd06fec190a50397a5e7d905d2f8d19101ebdda8c502fbe7d2e9099ed5e4ed01d09f93d507f38da5d90382bb94dd09a5a9a6e101d6f2d5c907f9e0e7cd0989eb91f105a2cfe9a507dea2d2dd03f787aa910184b896f907a7a6a8fd09e2f992b505fbdde9e9078be8948d03a4ccebc105e09fd4f901f984acad058abbb5af01a3a08ce303def2f69b0a81e1889f0187e1f7f307aad089f709e6a2f3af05ff87cae3038cb8b7cb09afa6c9cf01e0eff8b70883de8abb0993e8b4df05accd8c9307e89ff5cb048184ccff0792bbd68103aba0adb505e6f396ed01ffd7eea1038fe298c509b2d0aac901e499d9b1088787ebb5018eb5b9e707b1a3cbeb09ecf6b5a30685db8cd709979295d905aff6ed8d08c1adf68f4f06a1e82bed03020391001101b101d003c3008260afdbed01d0a1f8e745b5fdcd0303fd961e9718000839010190d1cfa7b701a5decbf8fd72819cde9f0301ba970fb2030300890a96d4c2cf1ef584f7a50aa781d2b7036a97c90183c731000a01b2010599c9890897e0e302dda0a10301a4f5118d03030089018af9b6c301afaebac17afd92ab030299a018ec2a0005019f01acd388e907eaf7aa8305fcaaf6f10306cbe12b84030316001004bc0106e303ba00820288d2b3cb03b8bfc5c902c2fcc6db0303f7d01dcf1b0008380152bfeea8c91bbffa8dc3018393fcbfc10301af840f1500051a0106a0ecdfd13990cb8cdb1385c3d9c90363e9da01818e16000a04af0106f8c7a5c0eb02a897e1eaf905e0f2fca48303488b09ef030300890303060001e5e685b701f5bb889d024d9710cc2e000603c60122e9faad0bcdfe8f0202a1df188f030300891b988a8708acff88eb04bcba919302c497d5a702f4f4e4db7cd2a8ef079696ebe7059df4affb08a8ae9a8306b08bde9702bfc6e6bf47a4aad37881ba870989e8b8eb0599a3c19303a18185a707a9f4c4d905b1d288ed01c18d919509d2f48ff90a83d19fad088baee3c1049ae9ebe902a2c7affd05ad819a8503b4dede9909cea3a19107d680e5a50886ddf4d9068ebbb8ed029df6c19525d485a901b39ac4dd09c581c3c105d4bccbe903dc9a8ffd048cf79fb10294d4e3c508ae99a6bd06b5f6ead109c0b0d4d907c88e98ed03d7c9a19501dfa6e5a9029083f4dd17e1b8f106b1a5fbe904b983bffd08c1f6ffaf06c9d4c3c302d98fcbeb60ed8fff0191ca9fb309a3b19e9705b2eca6bf03bac9ead306c583d4db04cce198ef5c9ca19708ee839ffb099ee0afaf07a6bdf3c303b5f8fbeb01bdd6bfff05c6c9ffb103cea7c3c509e7ec86bd07efc9cad108a0a6da8506a8849e9902b7bfa6c13f9cead504c890aa8702cfedee9b08e9b2b19306f18ff5a76ff9fa890981e0f8ed0380cafdcf4f06e59d29e303020089039d00060801065201030303bceac4e503f4c7cba701a6ed998d0303f5c01ce0170008310128beeca2e72388df91ad020199ee0ed5030300894283e89aff31c48bbfb510c1aebfe70357e0827daa030300892d00170101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block51 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block50 (.nil))
      14 785 0x539018204e286f1e301cbacfba10201c9f61bdb11000505b301bceea5f906c2a7f5c308f293cea10304dde33013001405b301a4fe96930291e6e1c95ba2a0c30303a6972112000905e801018ad599b92e9cb3936ecf97910301cb9810ed030300891f8dbaf99141b4e5959b15e6f787890373f1900190832d000e048f011ea312d200820de6cdbda119c3b0808b0201e0b51b8d0303008947ffece30687bdf18706fcb0beff02b1e588d309db88a8e70590bcf2bb0685afc0b301bae48a8707ed86abcf03a2baf5a30497adc39b09d6ebc7bf06f685ad8302abb9f6d703a0acc4cf08dfeac8f306bac4eddd01eff9b7b102e4ec85a908a4aa89cd05c3c3ef9178f8b8e501edeb86dd07ada98b8103d5c1f1f90994fff69d0a89f2c49505bfa78de902dec0f3ad089dfef7d10992f1c5c904c8a68f9d0895c5b58103caf9fed504bfeccccd09ffaad0f1079ec4b6b502d3f9808903c8ebce810988a9d2a505b0c2b99d65f782f101dae9d0e9079aa7d58d04b9c1bad109f8ffbef563e8d29d06a3a6d6c103fe80fbab09bdbeffcf28a892f705e7e6979b0386fffcdf08c6be818309bbb0cefb04f0e598cf0198fdffc706d8bc83eb07cdaed1e30382e39bb721fd80fb05e1bb859f06d6add397028be29ceb09f0c5fca505a5fac5f9069aed93f101d0a1ddc508f9c4fdd904aef9c7ad05a3ec95a559a0def908be84beb303f3b9888704e8abd5ff1de09fd30882c3ff8d03b7f8c8e10192d2edcb4f05a1a02ef8030203a5001001a701409485f102f5d5b6ab03dceb9be90303c88620a714000a0181012bc38dada30ec184b9e10201c98410bd1000081e0115f49f9bbb22e9c8bfc942d3bf82830376e2d6018cea1600061c01084d010303060007dbf8f99f0133b111f10e00062d0114909ec52e86dbd7020280c619fe0303008909d7c0debf039d95ca9504b7dfd6f7030681d42d81030300892b000608010655010303029ab5abad03beb5edbf02c4f9a9ad0303e9be1efd17000834011eedcd8f39f287b572c188c70301d3e20fe70303008942d8ba8f8731e0a6e68d2c8dcb838f0378e3b8018785030300893000130101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block52 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block51 (.nil))
      19 339 0x40fce29b53ffe0850202ee8110ff0303008912000a65010d0283019ae412a2008203030199d504dd008235b6a4a1b711e7b6e0bd3cfdb98cff035be9c301a4832500066a01074701c9fe958343aa87810202b2b41080030300891200070a010d0184017da7e9e70180a9df8d0181aab0ef0304818e34d00303008918000801880101d69a84829501dee2ec96d74aa0f9b29d03028681249c17000635014988e689e718adccd8cd59f8b8e5af0301b6f212bd0303008941b4c1fbbf15e6eba99507a2a3e3870368a7ca019df22f00062e010830010303060003030607000621018277bbc48527e996d771ff929d0304a2aa30e1130006250103030200065501030301d6eb8baf03a7f2b89503edca9cb703039d8221c7170008340117eab6f537c6aad712c28e9d0301c4b6118f0303008917d186baed3ef5feab8f30bfbdc4e5037083840192a30303008930001f0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block53 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block43 (.cons rankEightThird13component_54Block44 (.nil)))
      15 298 0x30302000701a7010540010601000504010642015c8ddcf9019394b0d301a5c1a1f10301f7f50ff603030089089ba5fbfb02deb7a9a90224e6bb45b728000a4501030311ee01c4008208000c0601030303030705000b01df010e8fafefa10de783ab8b0dd9c9e9d903078af2c702aed3030300891b000a01b9011be9a380f909a38bd5d30208ca831db710000c0194014281ee8f4bc1c5850244ab07d00303008978f8e3fd62c5bfbf0195a6fc95030286c70ef90303008901929eaba6c730dfb98ced0226fcca4196030300893d000656011fbdb2dd29fbf49f0dfed1b5030ade8421a00303008909bc91948515ad9792d719a899929d03068fd0ac029c8c030300890000000011f3f3f0e91bf5f0f8c30207979c1bdc03030089030306000303065000100101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block54 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block33 (.cons rankEightThird13component_54Block32 (.cons rankEightThird13component_54Block42 (.cons rankEightThird13component_54Block34 (.nil)))))
      15 193 0x303030306000600060801008003030605000704010700030301badacaaf3e9e98e514dfb2f7030289ca0fa71700054a01b6d0c9f8fd3cf098d2ff0227b68742df10000a4701219fa3891ae8e88328b58681030acde620dd03030089049cf1b99f01b4a5e8b50aa78bd2e70309b59e1eeb0303008901c7858286c70106c6829402a2f60303008941000c2701079bbb9ecf15f1b4eea50207f6d11ca50303008903030600030306000000001f000b140103030303050003030509000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block55 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 324 0xa02900120e19af8dff549e4a2f4b5a73883adf7c78d032fe606ff170006790110c3b9f7a10101b2d00dc20b00063e010303000000000ae69aaf13ab8fe51697b6f703078ca11ebe03030089029397c2f70103fbe216e5030300895d84e3ac890103f7e6ad0280f303030089003d000601960192e2dbd6d90beda0d8fdf3022ca806f11000052b01c7deb4b8e501188205880a000a2b012591d99b1c8efa89198e85830306c9fb1e821200054a01e7a99aff0103c8aa168c030300890e00083f01089bb2b0c4f30e84a9e4c4910229e106de11000c49012088b3890ad891832384e981030699c01dad1200055a0107008103001229010cd58bb78bdf049caebd83f50223ac06ba030300891500050a01052e0103030303060003030600079387908bc702b182b083ed4eb28ee683cf031f8906a5030300890103008129001f0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block56 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 562 0x6d3eed10150cd0da60303008901ef8391a102aab6afcb63bce5990303febf21bd21000c1a011aacf59d2de28eff0203f3d6219e0303008912000503fb010c04010503d70171f885cd013f9d0cc10303008902c6a497bd6ce1b2bf029baaadd5030390bc1fbf030323000803aa017a8c8bd97c8dcfb30202fad91fa5030310000603920125f6818f01389f0c95030300897fe9bbaf02c2fae29302c1af8e9b7cd293bf02bccc92b377ef97d776a3c3df02b9b4eac302aea39efb69c6a49f67fad0a702ab8bf78b6397d4bf02a6a8fba302a4dda7ab6080accf01c1c980810384daa6e503838ed2ed01beb1d89102feabd78501b9cedca901b88388b102fb94af9502f082e3cd01aba5e8f101a9da94f902ecebbbdd01a4f7999102e888bff502e6bcebfd01a1dff1a102c58889a50180ab8ec97edfbad102c1f0e1b579fcbee902bd8de5cd02bbc291d576e596f96bd3cbb102aee4f29502ad999e9d68bca3c102a8b6a2b563d9a7d9628dd3e102a59efac50386e7cdf701c28ad39b01c0beffa30383d0a68701bbdc83bb02feedaa9f02fda1d6a701b8c4dbcb01adb3908302f0c4b6e702eef8e2ef01aa9be89302ea95e78701a5b8ecab01a3ed98b302e6febf9740d8f1890283ea97ed02829ec3f53dc1c99901fdbbc88d38decdb13792f9b901faa4a09d02dbecf3cf01978ff8f30195c4a4fb02d8d5cbdf32affdd101f5c1a4b502d789f7e74f02e49c1ecf0302008900000000030306039500050e0103030200060401050003030400350101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block57 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block56 (.nil))
      17 670 0x7d5b49faed70107ae030a0005048f010504a5010325e3cd872eb6e6cd0201c3fa14880303008905d198c5c5059eb6808701dfbcd5ad0304cbf022e003032a000c03ab01558a9dc11cae89eb0201bb9c13ea0e000503c201998a89b301a3b8f48707c2a083ff05ccceeed3068ac2bec70494f1a99b29cefec308be87a3e701e3a9ee9f09f7e293c3068cbfe8eb0496eed3bf04d4e2a3b302df918e8708fdf89dff0788a788d3068dbebdfd0497eda8d12ccafdf908c183a39d08fef6f3910789a5dde5039e83b38d01a8b29de104d7dea2e902e28d8dbd0980f49db5078ba3888907c996d7fd05d3c5c2d101e8a397f909fcdbbd9d01ec9decc10a80d691e50695b3e78d049fe2d1e104ddd6a1d502e8858ca90986ec9ca107919b86f536bdd1ad08caf5f6d104dfd3cbf902ea82b6cd03a7f686c101b2a4f19507d18c818d05dbbaebe104e0d2a18b02eb818bdf0989e89bd707949786ab07d28ad69f05dcb9c0f301f197969b0a85cfbbbf03aaf285f701b5a0f0cb07d48880c305deb6eb97069caabb8b04a6d9a5df3bb6fb8708cfefa0ab07d586d5d505dfb5c0a901f49395d10a88cbbaf53cb5d09908d0edf5bd04e5cbcae502effab5b901f591eae30a89ca9087069ea7e5af04a8d6d08303adee85ad01b89cf0813db4a5ab4f04b1d422ad0302038c000677010641010303060024c8e8cb0153ca0db90303008951e499db0186a39ec90197e2f5c3030491aa21ec0303008903032b0012010106300103b5a2e1cf02debb89ad020296bc17f51000071601e2a087d902f29bc39302028a8617d20f000a50010ae1e9eba10dda93908b04c8dbdad90301fade17a51500061b010dbe9bc5b309d58fe9f9039caff8d30301f1e81785150006160102cdd38ee702cefba2950201ecd716f003030089000003030619001e0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block58 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block57 (.nil))
      17 1182 0x8bab0d706fecdcd02aa99ef030185ab0f9e030300890190adacbd01d6f7d0bf01eebb8795030299bf16920303008905dbd7878708cff8d48d069e80da9f0306ccbe26ad03030089480006060106350105d102f10082118dcb95010390821ab310000804cf01029801f8008205d4f3e0ef013bb0ae73890303008915000c03fd010a9e89dec295011ea707ae0b000603da0106003692c7810175ca0ed0030300890be089db01b8f2e98901f2ceb3c30301f89e15a00303008902cece9b8108ee9289dd019986f1f507b8cae0d108b881daad04cdbc8eb90782bab1a10397f4e5ad0a80df9eb5069699d2c108cb97f5a904e0d2a9b505e089a39101f5c3d79d04aac1fa853ffcae9103cfdea5bf09efa2949b029a96fcb308b9daeb8f09b991e4eb018f0005049f010883cabbdf049984efeb77e5eea30797a9dcff09cca7ffe705e1e2b3f306e199adcf02f6d3e1db05abd284c301c18cb8cf05d1febabb01e7b8eec7049cb791af31f1c5bb01b1a8bf9707d0ecadf30a85ead0db069ba584e702fa86839f0999c9f1fb01c4beda9307e482c8ef08e3b9c2cb04f8f3f6d707adf299bf03c3accdcb06d38ec4f902e8c8f985018a000504a30101b381cff902b2b8c9d508d1fcb8b17cf1a0c9079cb58fa503fb968ddd10d0c1e902c5cee4d108e592d3ad09e4c9cd8905fa84819508af82a3fd04c4bcd88907d49ecfb703e9d983c3069ed7a6ab02b491dab703b3c8d49309d38cc2ef01fe81ab87089dc599e301a39dd6c107c2e1c59d09f7dfe885068d9a9c91099cfc93bf05b2b6c7cb08c298bef94f05e8da24e80190000c04af0106f1eab09b06c9b4a8b10298bc8dbb0302e0e019ab03030089030301f201ed008200002300053b01030303060003030cb2c4a9438ab2e30201e5fa14e70303008906f3bba8cb02a6beb89907be9b8f930305b1ee2485030330000a03cd0103878b94810182aeb1ab0202c6e318e60303008914000503b501a4d0b50167db0ea1030300890982cdf701c1b6fbbd40bcfebf0301dafb14dc030300890880c5f7f501a2a792d107f9fcbda9019bddd88507ece9c891018ecae2ed07e6a08dc5018881a8a107c5b0e8c9679283a507bee7adfd60c8c8d907b1d4b8e553b5d3c107ab8afe994cec98f502a2e1c3cb05cecc98f7029c9888ff05c882deab028f8593e705baefe9930288bbd99b05b4a6aec701e7ccb49f0593b789cb01e182f9d3058cedceff01d3f084bb04ffdad9e701cda6c9ef04f9919f9b71a295c7049d8ceaf36ad8dafb0496c3b0a75dc5e5e30489b0bb8f56fcab970482e780c3368d869b03e1f7dbc72fc3cbcf03dbaea0fb22b0d6b703ce9babe31be79beb03c7d1f197059dc79bed08c9b1f1990596fde1a108c2e8b6cd0589eaec8908b5d5c1b50583a1b1bd08af8c86e904e2b28cc1088e9ce1ed04dbe8d1f50887d3a7a104ced5dcdd07fac0b28904c88ca29107f3f6f7bd09c9eca29302ebcdbcef09c3a2e7c702e58482a309b68ff2af02d7f18d8b09afc6b7e302d1a7d2bf04a79cfd9507d387d2c104a0d3c2c907ccbe97f509a2b3c2cb02c494dda7049a8a87fd4f0590f123f10302008900000303000000000a87d2f4df0cada2f4e50d8f92f4e70302b79318d90303008903cd001b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block59 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block58 (.nil))
      10 722 0x249c9da5014dca0ff709000633017aa1bba701c1b486cd01d98fcaaf030291b5179314000501bc01e3e1b1b508d2d1b7c7069ef3d0dd0306b4a0288d14000c0180010704ec01c1039200822cb9fdef0103ef851bcd0f00062b013dab91e6fb01a4e08593e936f5acb1a3030184bd0ea303030089019f8af8bd0149bdec78a8250006330108370105000bfacbfb010299a816f50303008902ab8ab5e107bfdf8eab05edf898a90306cbf927d9030327000c03ee01050101030600000012a2d095ff010180bd0e91030300890594b6d2d90147a2a0778b1f000a03f50127abe2f3014fb50fd809000603c901148dc38101a489dcab36d8c9b9030296be16e60303008903c1f0fed304afccb8b7068b83abff06f8dee5e301939ecc870280fa85eb03dcb0f9b304ca8cb39706c083a1bf07addedba3098995ceeb09f6f188cf0491b0eef304ff8ca8d706dac39c9f07c89ed68302fa87d5cd03e7e38fb105c39a82f906b0f5bcdd4bb5a38101b990dce50394c7d0ad0482a38a9105f899f8b906e5f5b29d08c1aca5e509af87dfc903c9c7c5ed04b7a2ffd10692d9f3990780b5acfd01eab583c102d890bda504b3c7b0ed05a1a2ead109c5ec8bc529be8ad90284f4fea102f2d0b88504e8c7a6ad05d6a2e09107b1d9d3d9089fb58dbd02b9f4f3e103a7d0adc5058387a18d05f0e2daf101a2cbdabb0290a7949f03ebde87e704d9b9c1cb08fe82e2bf09ebde9ca301bd8bd59b02aae78eff04a0ddfda7058eb9b78b06e9f0aad307d7cbe4b701f28bcadb02dfe784bf04bb9df88705a8f9b1eb5ae2b1b501c8bdeb9903a3f4dee10491d098c508b699b9b909a3f4f39d75a2ac9501e2fde5f9079ef0a093088ccbd9f709e882cdbf4bd4ccd30687c786ed06f5a2c0d102a78bc09b4f06c3bb27bf0302008903a70006060100000000030306a80386008234efe0990103c0a11b971600061901030302ca0281008208deebde9b0142c4fe76be0303008917000d0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block60 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block59 (.nil))
      16 1089 0x9c4a1e6cd014a8f0a81030300890e000a04ec012db9d9c325fc8ca1020285a618ba0303008906cdcdcff909eed1af9506a6cfb2fd09c7d3929905d8d2f98508f9d6d8a105b1d4dc8908d2d8bba503eeddcb9d078fe1aab903c7dfaea106e8e38dbd02f9e2f4a9069ae6d3c502d2e4d7ad05f3e8b6c907c4aaa6975ba4cae3079dac899b34a6ade706cfafcfa309f0b3aebf06a8b1b2a709c9b591c304e5baa1bb0886be80d704bebc84bf07dfbfe3db03f0bfcac70791c3a9e303c9c1adcb06eac58ce709b1e3d2d302c8ddf79f098ae5b5d702a1dfdaa308bce8fbdf01d3e3a0ab0895eadee301ace583af06d2f3cdf709f3f7ad9306abf5b0fb09ccf9909705ddf8f78308fefcd69f05b6fada8708d7feb9a31eb6eea103bfbacdbd0a81c28bf50398bcb0c109b3c5d1fd02cabff6c9098cc7b58102a3c1d9cd07c9d0a49560cac8e107a2d2879939ccabe506d4d5cda109f5d9acbd06add7b0a509cedb8fc1019593c4bf04b697a3db6e95a7c3048f9986df2098edcb03c19ccce70a83a48b9f039a9eafeb04eae09fb9088be3fed504c3e282bd07e4e5e1d909b5a7d1a702cca1f5f3049ce3e5c14f068ff42aae039c001304eb01d803b9008237eeeeab0103e7f11d930f000827011ed68fe5a71fe5eafced0201a2d30f0f00050f0104a3a8a991015a9cb57f8a0b0009710107770110a4c99d0102938918850a00054801bff6cf8701ead29aad03fc9ec6ff0306b99d29d2030316001003ef011ac683f50103f2ac1cd40a000822010ab98eafb901019bbb0ee90303008905a3e3a28f01569dfe7cf71a000903fa01050601060003030303050022f1e4f93dfed1d3020294a317a30303008903a5b987eb07b3e2b39f05c6abcfb709d4d4faeb0a8890decf048cb0cfb3029ef9ebcb06ada396ff03b9ad96f707c7d6c2ab05da9fdec309e8c989f711fbb38b04a0a4debf02b2edfad706c197a68b08c8abfbe502cccbecc95f9588e104edbeb49505a0fa97f909afa3c3ad07c1ecdfc501c68cd0a908dca08af102e0bffbd5738997ed0581b2c3a105b4eea78509c397d2b907d5e0eed101da80dfb5098488a9890388a899ed019af1b68505a99ae1b905dcd6c59d09eafff0d107fdc98ce90281e8fdcd0997fcb895039c9ca8f901aee5c59105bd8ef0c505f0cad4a909fef3ffdd0891bd9bf50295dd8cd9049cf1e2b308ab9b8de706bde4a9ff42849ae375bffec70583e9a9fb0396b2c69307a4dbf1c704b0e5f1bf08bf8f9cf306d1d8b98b55f8a9ef0189b48dd30597ddb98703aaa6d59f07b8d080d309bfe4d6ad03c484c79101d6cde3a905e4f78edd0698b2f2c11cd2e3a508b9a5ba8d02bdc5aaf104c4da80cb08d383abff06e5ccc89769ecb8fb02f1818ed506ffaaba890986bf8fe34f06bceb28a80302008903a700060801064301030306c90396008229aa94910103f49d1bdf12000827010195b9e7a52fffabd2b7020188d10ead0303008902c89f94c3014be5a978f9030300892300170101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block61 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block60 (.nil))
      15 758 0x801870132cefdeb24c5d2d90201e4c21aad030300890280f2fed10483d4938b04d9f4c4c90305adc72dd2270013018e018903dc008213cfe4d30103c8841fb50f00082a010da687cf63d2b3a550e8fee70301cfb210a0030300890592bd8ac9017384df0188f72200064201084601030306030005380151bb96930197bdb1f170d3fb9b0301f38f19d60303008909bdb5bb8906c2bfd1f308f29bc2b10305d9af2cbb03032e0011049201a303cf008223dce7bb0103ddd11ecd0f00082d0161a1c2daf720b5ebc8fd45c8fcce9f0301c4e90fea0303008903c2a2b8e1016d96b80185b325000a04900108ac9887099dfb8d0389feaf030199ac11ab030300890191cbb2cd01b1c9e3ef7bdbcae5030280ab199903030089049daa8ac7039e8c84eb019fcff9b320b1f3d705aea591db04af878bff02b0cb80c701b1acfaeb07d09ba08306d0fd9aa704d2c18eef03d3a3899308e196a79707e1f8a1bb05e3bc968304e49e90a704a4cf8db903a5b187dd01a6f4fca527d6f6c905b5ca94cd04b6ac8ef102b7f083b901b8d1fddd07d7c0a2f506d8a29d9904d9e691e103dac88c8508e8bbaa8907e99da4ad05eae198f504ebc3939904b399939d03b3fb8dc101b5bf828936a0fcad05c4949ab104c4f694d502c6ba899d01c79c83c107e68aa8d906e6eca2fd04e8b097c503e99291e908f785afed07f7e7aa9105f9ab9ed904fa8d98fd04babe968f03bba090b301bce484fb3dc5ff9f05cbb99da304cc9b97c702cddf8c8f01cec186b307edafabcb06ee91a5ef04efd59ab703f0b794db08feaab2df07ff8cad830680d0a1cb0581b29bef04c1e3998103c2c593a501c48987ed44eb829105d2dea09504d3c09ab902d5848f8101d5e689a501969786b716f980db08a2c6aff307a3a8aa9706e3d9a7a905e4bba1cd05a4ec9edf4f0681812bd1030203bb00064d01081801030306bd03c700820303189b03ea008203031200062f010aa5d4bda940b6c687a315bcecd7e10301b9840fc40303008907f0bbe8df0166d1d20182f5030300892900150101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block62 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block61 (.nil))
      16 642 0x60195010601910147e1b9ab17f5e8b96cd8d8930303beaa31b80303008916000a610102bfb9f0d105cbeb889b049fa4f4890302eaae228315000628015389b2c54ba5fec7198cd4ed0301c9a911cd120005580192b7ce83016fd5f70194a90b000658010a560106ac05e2008203030509000e03dc018c03fb008205000a0485011da6849909e281b362bbdbf10301c9a711aa0303008908b8b0a9ff016fd4e401928522000603ba0108039c01030305c5fda5fd06f896e9f909dcc9f1f10184d9fb9d07ffd9cf8909b1f39385028c9ce0ad03beb6a4a902e988e6d1049ba2aacd06ffd5b2c508b1eef6c105a2e58fdd06d4fed3d909b9b1dbd161c1e4fd06bfd3a4a307f1ece89f4c96b5c701feaff9c308f9afcdaf21bfd6db0385f2ded304b88ca2cf03e2dee4f70594f8a8f307f9abb0eb09abc4f4e7069cbb8e8307ced4d1ff28fe9fa701db97e3a308b2ffa0ef09e598e4eb02bfc2b29303f1dbf68f62d28fab0294ebd3a704f99edb9f06abb89f9b05d68ae1c30788a4a5bf09ecd7adb70194e7b6e3088fe78acf09c280cecb029caa9bf303cec3dfef09acd59f9554e5a8c103b998b0b904ebb1f4b501dca88dd1038ec1d1cd05f2f4d9c507a58e9dc106cfe0dfe90881faa3e55ca3f18d028ebdb5890989bd88f531cd92a10396809a9904c899de951ca1e2eb01cebba6e704b2eeaedf05e587f2db02d5fe8bf7048897cff306eccad7eb089ee49be703f2eca0bd05a585e4b90889b8ecb109bbd2b0ad058fdab58306c1f3f8ff0295fbfdd54f04c59f2fcd03020089038e00060801063c01030305bd03f000820ed5e89701039f8820e103030089000000000184a1a3f35bd8cf811ec89aab0301cdb210f90303008903030303063600180101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block63 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block55 (.nil))
      15 339 0xa01f9010195fcc1f2c301419c08ad0b00050f01ec9b9f82dd01348407bb0a000c2d012aff99b90eaab39314c1edb1030d918224b5120005029801faddd7e7010abd8520c30a000720010902980125d4cae99733c285eb9d0208e8fa1dec10000c7c010f9eebccf8ef15e3d28b9ba5023e8007eb0303008909c9e48fabd5012bca06c920000834010601890105b201b3008208d981fafd0ba19384ff020bacc4229816000601880154fe85cf0107fd8b1cd50a00071c01050198013fee96b5a715a4dce78d0207b18e1c8d1000063b0106000200060601030306000303060048a9edd6a197338fb9aee89d4788928987df0340c807c6030300890acff3fb0101f1a40ecc030300890303000000000303018fb1f3f50df2f4d3a712948af38d0309cae820f44e0006230101d7c5f3df01069f8f1ac70303008901c9a0dbb7f30105a8bffb0295a60303008921001b0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block64 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block63 (.cons rankEightThird13component_54Block62 (.nil)))
      19 204 0xb01910105018f0159d809ec0082068dbac6c50137e18f01b19612000c470130aef4c14ebb90e70202f8a8110d000f49010000030358a320f700820303018fdb05af008204d68ebdb90153c9a001a6a81f000c7a0101c3e6dcbd01cde1d8a70202bb84109d0303008903030600180006060103030600030306000000030338e335ad00820303140006400111bbf3b48b0101cde824dd0b00062b0174ac8dbc8778cda3dbed2899e19ecf0301afda13800303008901d0a7d0d10161bafb01a08c030300892900210101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block65 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block64 (.nil))
      10 248 0xe97c9b9d3f329898c91f5d10dd8aedba79b0336df099c19000701a30188dda8a5011eaefe4dde0a000c01a30114b3029200820acafabdc90cd09c9ac30da7a7b9c1030be6f5289b1b0008240101dbd599c7010c80ea270a0005018a01459baad1bf0106ecbccc02d2ec0d0007240110019a018206f0b091f3010da6ba01bc870d000c7901248d90c4aa8533a9bb86b0d7118de982909d033ca408ef03030089030303a3e5e4e30121b8824add28000a450103030ee18edadf18cbd8a8f508999db8a7030be28c26d4170008240102918a8bd7010ac9ca24d2030300890f8cf8fad90106c3b58902c5dc0303008920000f0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block66 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 405 0x3033cb3c7cd149197ef71dcf3a50301bda60df50303008903030000000018da9fc727daeded0d9ea4cf0307fbf820a70303008911ade4be950e92dec68704dbca97ad030495f0a50288ba4b000a530159b895c30188e9f2c10198cfe6eb031a868f3bde140006180103030da8ece49304b8a4a1b10207b1bf1fe71200061d010ec3edf9f915c89ee0d317f4af82f10303eef49e0284b117000a670101999f9fdb019e8ca0c934d9b5c30301a5b00db30303008906b8ededc10292f9f9eb0218c69c3ab528000835012b9dfab10eb4d3bb14c5a2e90306fb8a1f8d0303008904c7a482d3129edbb8f10eb8b0eefb0303d2b6a601fecf030300893100103b01248784d4a70c82ac9c8d02018bfd0cec030300896ed6e9b7e5018f898cd1f70214e3c7388125000c4001060401060003030188e1eae98f6fd1b4ed8501a9a7b48dd7037b880cc20303008947c7f8ce9d4cf8dcf9df0212a29c36c82e000a34010303769c92ffb127b486aabb51d8c3c4e90373d80ca4030300895ab6a49da31e928c89e10211969a35c6030300892e00210101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block67 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,2,false⟩,⟨67,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 287 0x2c2d6f5b4cf08bcb39cadc50230c80bf20303008907f0c6c8fffd02d097c2ffff022f830be62600061101018eaebeb0bf012cd00bd20b0006170104bbbabfbec505cedcc1fff70229e10bb811000616013ec9f4af8904b582f8e4a30226e50ba21000073f01ef8bc9caed09dac5dc958f0224d20b8d100006280103030cecf38885c708eca3f1c8ed0222970af003030089028badd8bef30121b60aea220006170102b2dc99c5d905c68e99e793021fc70ad4110006170107cff9e6e7ef07ad93b0e7a5021edf0acb110006490127f184ffdf011cc00ab4030300890bb8b2b4cc9703e890e6eedd021be70aa903030089018b9eadc1c3011b910aa4030300890c97f8de95bb0eb79af0dee9021abe0a990303008903034900570101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block68 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block67 (.nil))
      25 964 0x7ca08c9306a19c82b1028b89abbb0350970dc60303008971a9e2e102859fc8cb01c6e8d6d90301a9a213d7030300890ab1faff91b31382e4f0b6c70df68bd4f7af18c8c8938314fead80c3a707a0e9f3defb029490d89fe30ae4fac9c4f713e8e4859dcf068ba0f8b9a37ec7dcfa8b09cfb1ce9f9f0886e988c68310d7d2f9eb970bcaf9deabff149be3cfd1930dad82899efd15fdebfac49110f192df84f90393cfd2a0cd01cb878cc7b10a9bf0fdecc5058f97e2adad0de081d3d2c135be91a1d90986a882c6ed03f9cee787d50ccab8d8ace90b81f092d3cd13d2da83f8e10ec680e8b9c968bddbd59d13a3909dba9105c5cd90d5e538f3f596cd0989dde6bbe107c195a0e2c51091ff9287d90b85a5f6c8c113d68fe7edd506abcca5bced0efcb696e28109efdcfba2e912c0c6ecc7fd10f7fea6eee1039abb9a8ab514bc8efcd4dd06decbeff0b1169e97a7c7db08c0d49ae3af03b3faffa4970c84e4f0c9ab0abc9caaf08f138d869c95a30e80ad80d68b22e9f3f1df09a6d3afcab711f7bda0efcb0ceae485b0b315bbcdf6d5c713f385b0fcab0695c2a497ff0188e988d8e709d9d2f9fdfb02eaf1b3cbe50bbbdba4f0f906af8289b1e10effebfad6f50db7a3b4fdd916888da6a2ed10fbb48ae3d5039df0fdffa912ddbcb5d6d304fff9a8f2a716a1cd8bbccf08c489fed8a301d5a8b8a68d0aa692a9cba103b7b0e3998b4f03fbe8228c030200890000048f000546010d0601030303030600209e87890adfad8303a7cebbe10343810cf0180005038f018283f5992babfcb30285c39bd10303a8b120b5030315000801be0137d3ccb501a0ac95c7023fae0ce6030300893afee9c164cd85e53adb8d8d64a9a9b13a93d4a563e1f0c939eff7f163be949578a5a2a724e58dab7881c5f324c1b0f777ba8d8b23f9f88f7796b0d723d69bdb75e3e2d322a3cdd775c0869f21fff1a374f8cdb721b8b8bb74d4f1832194dc8735fbea995fca86bd35d88de55fa6aa893590d4fd5edef1a134ecf8c95ebb94ed73a2a2ff1fe28e8372fec6cb1fbeb1cf34a5bfe15df3dc8572daea97270391a7209b0302008903030000000008ded7a8a309ed8ebfe10a9ccbc7cb033bcd0c01d10005190102f38c8df301fea8e59102da81e2db0302f9be1fc315000d2c018dd098932f9addb10236f30c9e0303008914dadea3629783e10202dbd91ee51f0006290100000303060001b9dda7e9a10134bb0c900303008968a0f4f35196dff10207e4e834ef2300071201031ff488b50107bee534b70303008900000391ead9dd0185f8f39f02ce9bdab503079ae633ed03030089010400812e002f0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block69 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 184 0x52f01c69b88fb0197b3d8a90202a78c18cf0f000701a401c093e6e54086ccf7020299f718ab0e000b6801dab7d6cd0bad82b3ef0df39ba8a5030289da17fd1400061b010dccb1a7bf0eefc8b2e50a909ee3df030280a017db15000616010481eed89b038b84bad10201fae817c6100006180179acb7e928b9bda30dbde9e10301f0c517bb1200052701090401030306000bbbfdeeeb09d4dea3d10987d3dff30301c98316a8030300890000010400812300270101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block70 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block69 (.cons rankEightThird13component_54Block68 (.nil)))
      18 1531 0x19affc1b105bb8d8bfb06f0bca4e9036df40ed7030300892ff6decb6f97faf90184a384b30301e88415aa030300891ad9a38105dab1b2ed06cfd897f50285a6ed9109afccc78d04e59b9ca905dac281b1019090d6cd07c5a09a8502faeeefa103f095d4a909afede49506d08a83c10285d8d8dd02faffbde508bad7cdd10695bef89f01cb8dcdbb02c0b4b2c308808cc2af05a0a8e1db55f7b6f701cb9e9bff078af6abeb03b5fcb4d308f5d4c4bf09eafba9c705a0c9fee302c0e69e8f0880beadfb08f5e5938304abb3e89f088180e88b03b6cfbda704abf6a2af09ebceb29b078bead1c702c1b9a6e303b6e08beb08f6b89bd705a1bea4bf578cf9db01ccb3dee3078c8beecf04aca88dfb09ec809de7579dc89f0696f5d88b03f1dd82d909b1b592c51cd2bcfd05dcaacce902fcc6ec9508bc9efc8109b1c5e18904e794b6a501929abf8d06d1f2cef907c799b48102fce8899d1d84a8c905dcdcb8b506d2839dbd0287d1f2d909ecc2d7f705a291ad930697b8929b01cd86e7b708f7acc1b304acfb96cf05a2a1fbd757f0d0f308bce1b69103f2b08bad04e7d6f0b51da5c5d1088296aaef03b7e5808b0192ccaad94f05b88c24f903b8000c04c50104b4faf7ab0abcb0a0a90cbeecd8d30302c9dd19b615000804e101056801e6b1b0e3fd8b029baf8faed0d902ad83d9c7c1f30307e603fa19000604bb01060002d398b08101e48da6cb0262ae0e10000507e60132d1e09b32dbc2a90201cfd414d30303008909b78dfcb10392afa9bb04b492f6d90304eefd23e30303008900002d000703f701bcd8c6f73ef2ecfd025dfd0e86030300892d99eded54a7f6cf0201c6b214b5030300890899d3fbf7058ec9b1ab0982bdd6e305f7b38c974a87d1eb07c986c1ef01b2f1acd708b1f09cdb05bf81f2f302b3f7a8a706a7ebcddf039ce1839307f9bf83b704eeb4b8eb08e2a8dea305d79e93d70996ddcbd9068bd3818d09ffc7a6c506f4bcdbf901c791a1cd08c69091d102affafcb909aef9ecbd06bc8bc2d503b180f88907a4f59dc10499ead2f508f6c8d39905ebbe88cd09dfb2ae8506d4a7e3b90186e7b0cd0885e6a0d101efd18bb908eecffbbd03c1a4c1913699f6c504aa8e9bfd019f83d1b108b69ee29905ab9497cd099f88bd850693fdf2b966d2b88d07e5d1a89101cfbc92f908cebb82fd0283f180af0982eff0b302ecdadb9b09ebd9cb9f04beae90f301b3a3c6a705a797ebdf029c8da19309b3a8b1fb06a89de7af1288d297079187c29b01e3dc87ef08e2daf7f302ccc5e2db09cbc4d2df0380fad09109fff9c09503e9e4aafd5ed9e0b105bbb7e0d502b0ad968906a4a1bbc1039996f0f506d8d6a8f703cdcbdeab07c1c083e304b6b5b99707f5f4f19904eaeaa6cd08aaa9decf4f04d39823ae03020089000003b500063b010303030306000198e5d5af039ee3efe506e1facbf70358c80dec1a00053501effff5ff4ffffcd51ad5a9c70304b0f722eb12000a03c20101d5dcb99d03bb8ee6ff0487caa0f50355b50dd80303008901f1a3c1fd0189f9f9890283b6e681019c8d9d8d02a7ddae8901c0b3e59502b9f0d28d01d2c789994cc187c102ada7bdad5ed4abc502bfbae1b10182faf3cd1bd1aad901958e97d12de4cedd019e97e9d336eea0df01b0ab8dd74981c4e301d4d1d5df6da88ceb01e6e4f9e37fbbb0ef02c1c5adf701da9be5830bc8d39b01ecaf89872fef9ba30290d5d18f4282bfa702a2e8f59302c090b7df01d8e6eeeb0a93dd8301eafa92ef2ebaa58b028fa0daf740cdc98f02a1b3fefb019badfda33484b4af01adc1a1a74697d8b301d1e7e9af6abea0bb01e3fb8db37cd1c4bf01ed84dfb50185db96c101ff9883b90197eebac502a3becbc101bc9582cd02b5d1efc501cea8a6d148a2a4f902a988dae55ab5c8fd02bb9bfee97edc918517b2c8910190efb58929c5ec950199f9878b32cfbe9701ac8cab8f44e2e29b01d0b2f3976989aaa301e2c6979b7b9ccea701ebcfe99d0184a6a0a901fde38da10196b9c4ad0286ecdfa3019fc396af028ff6b1a54f049cfc22bb0302039000082a0102ce81d5c96fab9cc30253cd0dcc030300891dca9fb92eebf2b3020491c0229b0303008903032600210101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block71 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block70 (.nil))
      16 847 0x3f5d2bb09d2ebc9039bcec303018da60fd812000601b10179a4feceb9018186c2b6930183d1d983b10301e38416e51700081d0104da88eacb04f6dbb78901d29ebd830305e5ef27be15000a01e40108029c01779590e102ebb8abab029b80e1a90303a7f31b96140006360101c3e8a3c6c101908f949cab01cdddece8b903789a0ebc0303008933eaaafc832ac8d0cdc140e2ca8ceb033ef68e76ba30000a01c6012bbdbf90f7b944efd990b6930221c907db11000921018a96a79fa2b101d78b92fababb47d986a8e8e903208e07ca1800066f0106000189cd988d02e1c4accf05dd96d885037ccd0f870303008955b19abf76f9e6b501dcd0dda70301f49815f0030300890996b794dd09e3c3adff06cf99cdc50305dcc925f34600063e010803f9010cd4ed839f08bfdfeedd078e8692c70302f5e81a8a15000603f20141fdaa89c515ff8e839707aaafabdd0337bec571da15000a03f20103030303060039bb8bcf7e95c4c50273b60ede030300894b92c5b557ffdde70201f3d715b5030300890891dabfdf049e96d6f306c198bfeb02cdd4d6ff03a094c08309b6da91e701cfd2c08f07e69891f303c791fb9b09ddd7ccff01f6cffba7088d95cd8b08dfd5b68f04ec91cda3078f93b69b039bcfcdaf06a6f2b6a102b3aecdb504d6b0b6ad62eccdc101b5acb6c507cbf288a909eef3f1a105fbb088b501dca9f1dd07f2efc3c10be7f1e906a2adc3cd06f4edacd10381a9c3e505a4abacdd01b0e7c3f102d1a2a3a508e7e7f5890180e0a3b10797a5f59507e9e5de9903f6a1f5ad0699a3dea502a5dff5b90890e399b1049d9fb0c506c0a199bd02ccddb0d1039f9d99d509b5e2ebb901cedb99e107e5a0ebc566ba99e706fcffebcb09a081d4c305acbdebd705fefdd4db028bb9ebef04aebbd4e73af7ebfb06a5fb8ff302b2b7a78704d5b98fff61f5a79301b4b5909707cafae1fb09edfccaf305fab8e2870985dbcaf9059297e28d07b599cb8503c1d5e299049495cb9d20d1e2b102c3d3cba908da999d8d01dbb2cbaf07f1f89d930af0cbbb06a1b69d9f09acd9869105b9959da508c4b886974f05db86258c0302008900000303000000001edfe3ed0a9ff6cf0202daa419c40303008903033ecad9c3d72e93b5badd28d6a9b7df0333b3ba6fa60303008903ec001b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block72 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block71 (.nil))
      11 809 0x29482a108acfdfb0ab5a7990301909110b312000502c501c5f4e8db01dacfeb8948eff9830301ecf117eb0303008904cfb0a5f108a196b3db09bcb8b8a90305c6d529a42c0013018d01d0f396c302bce9dab169cdf3bb0303bbc51cb5130008360147fbcaf9f3609283a1b16899c0d99b030194e20f900303008908a7eda1f91c87e6da9322d2b9ecf1034defb27bed2e00063101082f011599acdf0101e88a170900056c0109ecb6a0fd03a4928aff018c8683d50305b89e28ee030317001004990103b8d5f2c703d6cdf6cd03e0cba2cf0303be831c8f1500082c0113a4829ad7010190a40e0a000504860139e9cc8fa545edc8cdb730c9dabdfd034bc2ef7acb15000a04a50109d0bcf70b8a82bd0bc7eeff030191f2109303030089079b9ead019fe3d08f0183f993850301f0dc17bc0303008901bbf5cf8704e4a1b19b01aaefbaf304d39b9d870188e392cb04b18ef4df77dcfeb704a088e0cb22be99d303cae9fbe711b885bf03b9e3e7d309f9b597e70397d7bfab09e8af83d30386d1ab9709dfebf9c902fe8ea18d09cee5e5b502ed888cf909acd9bd8d02cafbe4d1099bd3a8f902b9f5d0bd08c6b4c49501e4d6ebd908b5aeb08101d3d0d7c50893a287d901b1c4af9d08829bf3c501a0be9b890693c5d9ad09bbf1bbc10682bfc59909aaeba7ad05e0b39cf10988deff8505cfad88dd08f7d8eaf104fa8ea3f908a2ba868d04e9888fe50891b3f1f904c6fbe7bd07efa7c9d104b5f5d3a907dea1b5bd04adb2c99f07d5deabb3049cacb58b07c4d8979f03faa08ce307a2cbeef703e999f8cf0791c5dae30393fb93eb06bca6f5ff0382f4ffd706aba0e1eb02e0e8d7af068994b9c302cfe2c39b05f88ea5af02c79fb99105efcb9ba502b699a4fd05dec5879102948cfcd505bcb8dee9028386e8c105abb2cad501fac3deb705a2efc0cb01e9bdcaa30591e9acb701e0fac0990589a6a2ad01d8b7b68f4f05d29628d40302008903c000060801065901030301d698ecb5038b8ef4c70183daa6ed0303c1bb1bfd170008380172ffddc0d501bb8cebabc70188e089eeed030186da0ef30303008932e1c9e6ff10f5edf7d51ef791cc870346c1bb79fc0303008934000d0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block73 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block72 (.nil))
      16 452 0x193c8fedbe902d6b3cdb89305bcc7e09b91034ec50aa617000802c0017da888a501c4f8c6f702018ade11a9030300891ce08ea709cada8d0201d9c119960303008909e0eda08509fcaadcb70a85bf9b9d03058cc52bcd3a0012018f0102c7e495af6da1b1e524b5e5f70303accc1e8113000837011df1e784ff358dc38d950201b6d30ffd10000601c1010aa602bb008206c5dc8397fd0dd28bb08eff025fcdf00182e81900083301082f010d83ec990101e1fc18e00a000501ae01f6b6959b01d292878903f48995f30305a5f62aef14001301ae018e96d6d10184dcf29b01ce8cf8f90303b1c91d13000901870104c6dc90e10101aeca0fdb0303008905ffa3d5a31ba4f8eba122b1bff2cb035bb0fc0180cd25000a01b20101a99db3a6b1029df6caf29b023cc8091000053f01030306002ad3b081ff0134e910be0e00062d014194a1c515dc8b970201eca517fa030300890484c2a6cf04da99a0b504f6e0f3d70305c4ef292600055801060801065201030303e2bdadad02c2d7e1ff028db5f3c50303b4f81cc8170008310130e9e8a6ad10a3a2e28f020199b80f9a0303008916a6ccbdc720dcdbe3ad2499b69acf0350a8c07cc0030300892d00170101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block74 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block73 (.nil))
      16 849 0xc740135bab3ad3994e2cf0203f0d52efe0303008912000a04dc0101d5da948f02b5a1d5f50202f4f020ab10000630011bb4baf0e70991bea5cd0201c6e0119c030300890da7f3c7d51ddd93bc872399c8e2ed036884ae018cfb2a000e04e701030306030006048501822b9db9fff70eb4bdfffd04e6e9ffff0301bad21ab60303008907fcfbc7d29501c9aca19581019ac5aac9b9079faddabb850e90c6e6e10692f8f6d8ad05e492808ce50be8faaffeb109a1a9f1edb902eddacbb0a502bef3d4e4dd08c3dc84d6a901b2bef1828507b7a7a0f3d10788c0aaa88954f183eaf503d7a59be3db09dc8dcbd5a709ada6d589df02f9d7aecccb08a0f1f1a78701eda2cae9f301bebbd49eab07c3a4848ff704fbd3c5feff0b80bbf5f0cb0ad1d4ffa583049e85d8e7ef09c5a09bc2ab0391d0f5859702e2e9feb9cf08e7d2aeab9b07c4b09ab5c70190e0f3f8b361f9fdaceb06e6e2ad9eb70c8dfceff8f305daadc9bbdf05abc6d2f0970bb0af82e1e308e8dec4d0eb02b58f9e93d70286a8a7c88f088b90d7b9db79f3c3e5b706fedbf3d78306cff4fd8bbb1ca5d6cea7039ed9eec78d09a3c29eb8d908f4dba7ed9102c18c81affd07e8a6c48ab901b4d79dcda50185f0a781dd078ad8d6f3a904c38898e2b10ac7f0c8d3fd0a9989d288b503e5baabcba1098cd4eea5dd02d985c7e8c902aa9ed19d8108af87818ecd0bb1bb9987b304fdebf2ca9f04cf84fbfed70ad3edabf0a303c2d0989bff09c7b8c88dcb0998d1d1c28302e582ab84ef05e7b6c2fdd50bec9ef2efa10bbdb7fca3d90589e8d5e6c5088c9ceddfab01d8cdc7a29704db81df9afd4f04aff62de3030203f7000e019d0102a0faf08f06d0bed195029aea9b870302ffe81fc0150006360124d7ffd8af0181e0dc89a52ba09ed8b70301d09f10e3030300892bc7f6fe8d27e7e9f8ef3fecfd9ba5036d80de0189a9300006420108460119c511eb008208f3bbd3c9259fb4ccc350fca8a5c10301c7e519f70303008904ed89bebb01cf8394e907a187ae830304d7af2cf60303008938000608010659010303028eb88581039deed28b03cdd696b903038ecb1ef517000838017e8da0d0d101a48389ab9b73d5d7d6c90301cfe510bb030300893ef3e4b2f32ea18eb5910fb5da91db036ce1fd0186e2030300893400170101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block75 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block74 (.nil))
      18 751 0xa510135adcaa0bf28e3b5fd953bc9ccb987030298e85f93030317000602ff0142e125e60082030346b3b9c9fd4a8697e0ff4ba1e1e8d50350ccf101a4e71e000c0184010303030306000303060000007dd3d58f018ecda7852fc4b7d70303fbdf32f20303008923000902b00181f3aab7bd02ef82b3f2bf03be87b78695030282de238317000635015d8ea6f7ed7e9fe8b2cf2a8acdbbc50301bf9212d30303008946ca9ad38717c3b3c6ad07ebe6c28f036486f80198d72f000e02a4010ff597c8bf0ee1eceb9b0cbb97b0d30ba7ecd3af05c79780fb04b3eca3d7028d96e98f79ec8beb3096dd991ae8a8d5f518c1d39bad17aea8be8911cdd2ebd510baa88eb10e93d2d3e90d80a7f6c518bd8eb2cd17a9e3d5a915838e9ae113efe3bdbd0e8f8deb890cfbe38de50ad58dd39d09c1e2f5f908f88dc7a707e4e2ea8305be8dafbb04aae2d2971a95c9d5e319829ef8bf16dbc9bdf715c89ee0d314fec9b28113eb9ed4dd11c4c99a9510b19ebcf10fe7c98e9f0ed49eb0fb0e8ac982a9270292bf328e01c7000f02a40180bde8bec12ae9f894eb020299b822be100006300126f6d08cf12dda968ffb0201c1cf12ae030300891cbb8df69309beafa7b11cb9fcdbfb0365acd40196aa2a000e02a10109ccc5fc950de2c7c589168ecad6f11aa4cc9fe512a6d4d5a916bcd69e9d01fcd9f9850692dbc1f9089ddca6b30cb3ddefa714dfe1818f18f5e2ca8310f7eaffc7158decc8bb4df0a3a304e3f1ec9705c088faef09d68ac3e312828dd5cb16988f9ebf0e9a97d48312b0999cf71adc9caedf02869ec0d304919fa58d08a7a0ee8110d3a3ffe914e9a5c8dd0cebadfea11181afc79519adb2d8fd57b4eaf102e2b5cfab06f8b7989f0fa4baaa8713babbf2fb15c5bcd7b519dbbea0a91be6bf84e32702e8a93180030200890000030301cf000648010188cfbdcb0288c3afa90202c4a021dc1000062e011390fbfb06b0a9a90201c3d511fa030300890ebd9395f11e8ef3abbb0a84fbe3e90366b5fd019380030300892c001d0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block76 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block66 (.nil))
      16 381 0xc028d010ab8b9eb03bdbdf96c96aad30301eaab10d0030300897cb9beecf15ec99f83fb0222e4c248bc26000d02e001b18dfae1010d97a126cc0a00081f0113b58586e30eeabedea115d58f828b030793cb9c02bbf417000b02aa01a2f896cb14c99ec0f90209acad1edc0f000c7f0117c3ffc707ebffed0245d008a7030300890183f2f9952bfbd38779d5dcad0324b8fa44840303008928000701e201bf8bf7c5019583fd97020cdf92249d0f00061d0114eacadf8f0fa780d18515e9a4fdd70306d5e6e902a8c617000856013de3a4a29b14cbe1b6890207e9c51cf7030300891400070a0107018f0106018b011a99a19f08dde0b502f4cae70301e3c00f83030300891fbd9ccdcd74d5f383ef0221e2c941be26000a530124cab3fd2bd5c9ff0ec798d5030ae1d622ef03030089129b8fadb30689858f910ab1948bdb0306cee91bab030300890887ffd9dcb709efd3d9d1bd11d4c3c080bf0305d19099029dba030300894d00060f0103030303060003030609001a0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block77 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨67,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block76 (.cons rankEightThird13component_54Block75 (.nil)))
      16 212 0x30303035d878aefe740baf7eacd15bea7f8ef031ed4c44cf61b000521010750011694cbdaf7119cc2f8fd05deebd2ff030ce7d428fb1500081f010cacb9d4a514eb8da9b706f984b8bd0306f5a59102cfa7030300891b000d0195018201000a420124e3ceffe10ca19aaacb36d5b88199031fd3bb01b6b216000c42010efbdea104feca8b02038ee411de0e0010420103033ddaa6d68514c8e29cd706edcbb49d034295f701ab9b030300891c000821016aebabb923ceb9930202cdec10da03030089030306000303061900180101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block78 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block65 (.cons rankEightThird13component_54Block54 (.cons rankEightThird13component_54Block53 (.cons rankEightThird13component_54Block52 (.nil)))))
      15 211 0x601b00122b315d9008251f1dd9bbd52abc5f5ff36fc8088b50319f5ef01b9bb1c000c018401028ceb9acae50ec586fa90f7023cd308d0030300895c84dacd019391afef3185e5a50322cbf349d92800085001129194ff25c2bfd50cc0eac7030cc19b25cc0303008909d6a6979915b5f3beb30791fbea91030bc7cd24920303008902c7c6a688b76d97b7adbd0bd48dafa4bf03079198e302c19d4800093401070e0103030600030306070005210103030f95db85cb3c8cefeed91484a5a4f30341f8ec01aede030300891c001b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block79 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 312 0xc74016ac7ef9b01858bea892caece830316e9933ad9030300891700054f01b196fb950190b2a98702078def20e10f0006330113fbd99cbd06d3f389bf11bbb3e7950302f4bf14fb0303008907c2c8ff838108bb91cadeab0203b1cdf801fff02d000c01b1010a78010180959da3018ca5cee12ee1efcb0314889a3998030300891800060189010192f3e2fdcf01adfddc88c539ff9ed897037f890cf01600057d0185effdbcdd2ccfff949f0212eeb6389010000b7d01a9f8e4f5e563a8a1d1f701cdcad28edd030282e812da030300891a00060401060003032cccde98a124fcbfd98b026fd90cbf030300896f83c0eef3258195cfd10210caad36bd27000a2b01030316afa8beff016ae20ca403030089018282d6dded5bdfb0928f020fecc635c7030300892500060a010203008104001b0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block80 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block79 (.nil))
      16 406 0x15b6e2e7c51d8c95f5b70208cc861ea9030300891400070a010b018b011d9bd8ef09dec8a559e6d3f703478e08e4030300892aee90e13f89a88b76cca7d90301e4a70fdf030300894afbe980b349b2b69dd10221f1ef44d13b00062101063c0116cc8ee7fd07c484f7ff1dc7c9d6d5030cfe8226a71500061d0111fcb2bec9159e9ea3c316a9c29ac103069887a602ab9517000a5901060401060003035ab9afc94ef7dd834b8cc1c1031eeeb53fca160006330126d9b2c70cf390ed23e393cf0309ceba23be0303008914a4d4f4eb1680ff8af916cab7e7d30304cab1f20295942d000a51015b84f0fd7ff5bfff2ad1ead5031cce883ecd120006180103030388c19a930bebdd9bb10208f4d222f81200061d0107e5f7dd8711ec8ad8ad1598e6ac8f03049fcb9b0290f217000a31015296a8e57cfba7f7018b9cfcfd0301b5d20e850303008908e29ed0bf63dddbab95021afba63d9c270008370103030aaebaadb1098e89a6bb0208b2ff22951200061d0108e594aead0ac6e2ec8f12e1d98885030480a6d3028aed030300891b001b0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block81 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨89,1,true⟩],169,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 129 0x303008004001b0a010b2f010e216a2c0715019c1818180c06030201011000001400051a0101070081000002fb08000a1c010618010800000002e70201000002c50c00091401053101051201a302010004000706010303030307000291021311011e380a3650080701010c05028f02030000030300800303072400320101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block82 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block81 (.nil))
      22 195 0x3034ee6ec951aa2a48708e0e1ad0301c9b011b6030300890f90abbdcf0585b994c5021df29c4bfa030300892c000601820128af8de12cf792cb0efd8699030ddbe92ab2030300890ac58a98e50b91b4e4f712fac9dafd0309b3b6238c03030089030300803300220a01060601085c011a76453313180c01261f410218120601100000000015000d210105af020005080105ae0402000500090401030308030009210104d1020005080104d00402000003030080030307000303071100220101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block83 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 258 0x30301c7b1a99b85029b9bd7b1b7020293be18d71400082101000000000de2aacd870f93b8f8cd0586bdd2ef0302889a18cb19000527010804010550010880a083950eac9dfeb704e489ffbd0301dce617b1150006160104dea6dac103c6b4ca830201d0e5179e1000061b01028dc8d1a70d86aec4ad04ace4ec8f0301c4b316de15000a1a0102f294878705a3ce9d8d0201b4f3169a10000619010303060001fb9387cd53dbd7ef0201acef1682130006110113f98ddcfb0101a6a315ea0b000639015ae1c0bc9303c6c58488b104bfe69accbb0301a08415cc0303008902efe0b0dac907d8fee4bca302c8aaa1bee103019afc15b5030300893700370101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block84 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,2,true⟩,⟨61,1,true⟩],509,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 308 0x1dddaa7bc9b011bc40acb0b0006410105ebfc88cbfd01f9a9adc3ff0219e70ab80303008901eecb99b9eb05dfb586d4890218d60aa20303008904afac8ffdb50be8dee185a70217fb0a9b3b000711018cc0e2cae50116e50a880a000819010690f6f5f8df0cfcc5b59ad50215c709f81100097401e5b6f993990114a409e10a0008610105b0aeb190e301e5ba90b0a10213a709d20303008902a1ebffa4d701138f09ce0303008908dfc9b994bd08e3bbd2badf0212d909cc0303008911d8f69186f90befe2cf909302128609c14a00052201cceac5cd8f0111db09b7030300890303030303f8f19cafbb0110fc09ac0303008905d0e0bc9fc50110e109a6030300890a99a0a8c48303b38ae2ec810210b509a5030300896c87eef8ef06d3d291c695021083099a030300895900590101000100
      (by decide) ⟨254, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block85 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,2,false⟩,⟨61,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block84 (.nil))
      46 280 0x9a6f3c0e6b1038cfbeaf7bb0235ac0cbb0303008905b8aadebef301e88e9fbfd10233d40caf26000610015ae0ccd2c10131810c9a0a00063b010a9ee0faa49b0796c683eb99022def0bfe030300890282fbbcd3bf012cc30bf6030300890882d4c3b8a70ab6c2b684ed022ace0be73500075401c7eec1a8c305c1a5afcb9102289f0bd2100006260103037b968494f908d1fba8bad30225c60bb3030300897687e4d4cd0124db0bac200006170108fe9be6c59702ffb3f7c1dd0222d40b96110006170104e2c28fa19101cbc0dab5db0221e30b8c110006110101e2c99bcda1011fa70af40b0006260102fa86aca4dd011de70ae3030300890dff90fcd6a50e8f958aa8f7021d8c0ad80303008903032600590101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block86 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block85 (.nil))
      35 1048 0x3030303060053dbd7ef01abe9bcd50239cf0cdb030300895994e58f7ac993c50202ecfa1fff26000a210115d6a9e90137b60ccd030300890ec2c1990102df841fdc17000604a001000000006cd6abd2cb01b0be81de9901c78b9eb7b30370cf128e0303008910e5ef91bfd113b2a6f682ed18cb96bf89a51b97cea3ccc10b98ea81d6cd0de5a1e699e912fe91afa0a115cac993e3bd1cfbdafacac502cb97c6c7e107e4878fce990ab0bef491b517aed5eae1c119fb8dcfa4dd029781ffe59504e3b9e4a8b10689d5d6c9ff08d68dbb8d9b0deefd8493d310bbb4e8d6ef3cd0c6e0fb038988aba49708a1f7f4aacf0aeeafd8edeb129fc1bfd4f314ebf9a4988f1a84e8ed9ec71cd1a0d1e1e30cd2bcafebef0f9ef494af8b14b7e3ddb5c317849bc1f8df0dce9df9a4db109ad5dde7f715b3c5a6eeaf17fffd8bb1cb088198e9bbd70acdd0cdfef30fe6c09785ab12b2f7fbc8c719e489e2afcf1cb0c1c6f2eb04ccb5f7b3a30798eddbf6bf149784d2c6cb16e3bcb789e71bfcac80909f01cbe8cc8dbb02f284beaf8905bebca2f2a50ad7abebf8dd0da3e3d0bbf91aa1fac78c851ceeb2abcfa1058aa6dc8fd907d6dec0d2f50f87f0a7b9fd11d4a88bfd9916ed97d583d119b9cfb9c6ed09baeb97d0f90c87a2fc949511a092c59acd13eccaa9dde91592e69bffb717df9e80c2d31cf88dc9c98b02c7ca95c6a70fc5e18c96b3129298f0d9cf17ab88b9e08719f7c09ea3a31b9ddc90c4f16d98dcc28d068688a5c8c508d2c08a8be109f8dbfcadaf0cc593e0f0cb0debafd392994f02d1ed1fb003fc000a02a20102eafafbb978fea99302cecf94f10307d5bd35f414000602cf012fa2a897fb0fe0e2dda90267bc11dd030300890481b1c2ecbd01a9d8f3dcd10684b1908cf903acd8c0fd8d26effdf107b2d7dbbe850283a6bd9ead09b5d7a8dec10384e6a3eecb2d8dd4dedf0587e5f18f8702b08da1ff9b098de58bcfff06b68cbcc0930186db9ea0bb08b98c89e0cf018bcfe5f2e708be80d1b2fb038ecfb393a336f6e483b70794cecdd49b04bcf5fec4af0997ce9af4d706bff5cbe4eb0f84c6f4f507c1b5b2b5890292849495b109c4b4ffd5c5069883aed6a903c0aadfc6bd089b82fbf6e505c3aaace6f9099cc2e2c78306c4ea93b7970195b8f597bf08c7e9e0d7d30296f8dbe7dd09c9a9c7a7f10398b8c2b7fb2702b6b61edb03020089000003030000030302cfef9fc103a990deab03c6f19df90306e7c634a003030089549f869d1c8aacdf0206cdfd33fe0303008902bc86e29569acf68702e5ddf6ed0306a9d133bd02c900061b0102e0be83c903c1c6f7830195ecfd810305fcd432de0303008903030303019eaa9abb01e1f1d5e901f8b494a30305c9b831d8030300890fb680fd3faf9ebf0201e8c21cc70303008900003396ebad0105a497319103030089010400815c00430101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block87 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block86 (.nil))
      24 821 0x3bf9bfaf306bb99a6b104e6e5e0eb035de80eac14000501aa018689949301c4dddbd101aef9f3bb0304d297248e14000a2b010189f08ee70293a0abad025bea0e9f0303008946d7d7a73cc5daad0204c5cb23ed21000a36010493c9e58d01b198ccaf0395b8f0c50358880e99030300897392d09d0285ed97df01c782c6b50304ade223dd2c000947010c060107038c0108c780a7f708eaf8af9d05f7f9cbaf0349cc0dc00303008902a0d1bde7609b94cd208986ef0303d29021fc2b000a02d10161ebcabb02a396f6890245cc0db50303008935e694f0e911f7b1d0a3020192f613be03030089048cd1df98ff01f5f4e4d4bb05f4e6da91d303de89dfcd8f0198e4e5bcdb07aeb3d5beb70380f9e0b5af6a9ce5f0eb03f5849df1d901dea7a3ad9505dd9998eaad03c6bc9ea5e9018197a495b50796e694979102e9ac9f8e8952cfa4c9c503c5e99ba38d01af8ca0dec905adfe969be10397a19bd79d51fca1c6e906e7cb91c8c502ba919cbfbd23b4a1faf903ae9bd9fbe70197bedfb7a30596b0d4f4bb02ffd3daaff73aaee09fc306cffdd0a19f02a2c3db98970be6e0d3d30396ce98d4c17ff19e8ffd04fee393cd9502e8869988d105f2edd189bf03dc90d6c4fb06e6f88ec5e92703b8e321e1028f000c02d80107d8cdc9dd05dd9087ff01f4b082d50341bb0d900303008901fdb5ed8d01d78c84ef47d9aca503039ecf21850303008930000602a20103030303060012b5b18d02a18cbeef023ca60ce90303008939b4d2ae9f1391c68fb5027fa612d0030300890889e8849df905cecc9cdcfd5894cddb8507ae89afaac904978ef2f69d01dbf38bb5a105f6cc85c3e903bbb09e82ed029de2aaa2af08f3d78bf1f303fd9fbceffb01c283d5aeff07bc99e28b930580fdfaca970ac6abc89f06e0bb8d97e308e7f888cc9b06acdca18b9f01b6a4d289a7088c99b3d8eb04f59ef7a4bf02ba838fe3c306d4dc89f28b0499c0a2b18f02fbf2aed0d140d6c78fd504dbafc19e9d02a093d9dda1089aa9e6b9b505df8dfef8b968d6aff6c107becb91c68506a0fd9de5c703e5e1b6a4cb0880bab0b39305c59ec8f29704a7d0d591d901ecb4edd0dd4ee6f9f09f2702fdf320a20302008900000303029e002b0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block88 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block83 (.cons rankEightThird13component_54Block87 (.nil)))
      15 390 0x4683e3b6c5d517abf6bcecc707e3fce9ceed0308c8049217000601cb01060001d591dfdf0298e9dad5026c850ef303030089258893ef0cadb1a502049fd725bf23000c2d0101e4aee68902a2e3ed8302679c0edd0303008966fc9cb922a9b4930204b5b925882100083f010a01bf0107d4fabed10592ddbb9b01dbc9e9890361a30e130005190102bc9e998102bfb8b4ab01d5bfa7b90304abf324c115000650010303020010010106700102e302aa0082030306004c87989519ad88870202c48f19e71800063301030301cfffd9a7871084b3f591ed02308ea770be14000a01aa0123f6f1bb03aef3fca90202b5d419c10f00063e0142bd8293812d9bf1edcb2690ecb6b9032dfbca6f991500083e010303030306000687ea9eb30282ce8a910ae589efdb0302a3eb19901b0006380115f1a2e0a91eada7b2832196d3cda1032ba8ff6dc515000838010aeeeff0c103cfcffaeb019ac5a8f9030299ba18ed03030089030325d2b3a1eb3ad59e84b941d696fad30329e3d46cac0303008934001b0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block89 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block88 (.nil))
      18 501 0x30313e710b7008272aeb29501ccf7fd870197dc9fed0303f3a629b01c000e01c60107d6d1c8cf02c7c5edc504e5e6d1c70302d2991cbd150006350101cdfca7d6c144d48d9ceb65dde28eb9030191820ff20303008914f2cde5dd358ad1c5df11d8f0c1f503458ea97c922f000b01c201aed1d38b9f02ae9aa18b8d0224ef088b1000081f0107fde1fc969706c1e0d993c50295f5c8b1970323a307f8030300891b0005019001c3998c8302d9caeab105a49df09b0371bd0fe403030089028bffdaa359aac8e101d2e0fe8b030494f1272a000901f2010701b901a4e7cac104dab3b1930a8fddc18103039acb1bab0303008949b291e2976e80d786fd7a9aee939f037ff10fa0030300890795db9a9b02b1f3de8917edc2b1a3033cf9937795030300894900073401030303060001c29cdab140def3bb0271cb0fb9030300891ef2e2e1499fe7cb0204a49826f025000e6e0103c799c9d30197ddedf10202fcac1ae1100006730141ab94e5892ceba2dea33d8898c3a10338bacf74d215000a730101b1ddf5cf02e2b393d5769186c70370d20fb1030300894ea9a5ff01d8c3ee950286ccdbc70304a5f026dc2b00063e0103030200063a0106b2eaf38d06d0fccda7029afeef8d0302ea951ad303030089030309fc95fab71ab0f8badd1fed99a5bf0335e18f74940303008934001d0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block90 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block89 (.nil))
      13 408 0x1edeabd88b701b7f4bacfe50242c209fb030300890303061800076b010fa9eeb137bbffbb0203ae8c2bbf0e000e71013babef8302c4bac1810202c4f61df70f000630010786c5d4ad31faafcc8f0201b98e10da0303008911a4f5e99905e1d1f8b318fdb78fb103589bd9018229001101d9010191b0e28f30baf68501a8e79a970303b68b2ba214000e720103bbd5b9cd08afb896df02e592dcf50302c78f1de315000635014ee5a3a9b362b5a0dbf120e78af3fb0301b3bc10cf0303008908c0f297e702eafbb2cd1880c4f88f0355c3e50181e72f00105d0111f59da30103c2ce2ae90a000e66016be399c10102c9fe1dbc0a00062b010fd8f292b70101ae8710b9030300891d86d7bc9b37e6d4e2c912ccf1cbc30352f9da0180bd25000f7c01826594fbf970b4a1d301c2ebfbf10303ce862ace14000623010303020006550107abfddbdb0695b192a9028790b0e30302cccc1da9150006360127ccfaa1d501a1fbf4f6c701cae0f392ed0301a2c110af030300891383b6f58134baf4caeb3fcdb3e7b9034db99b7fea030300893400130101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block91 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],157,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block90 (.nil))
      17 538 0x1b4c0e2bb7aaab68966f8a7a30303cbc82ffc15000d7a01dfcf88c1c1019fefd895eb35a59db1f90301eddb218216000635015083df91cf1ad6cab0c57eb5caa6d70301bac412b60303008932c6f1dbb33efc8897d12c869ec4bb0358f2df018ff52f000e0281010182dfdda501acd0c7b739c5c2bd0303fdb42f8a14000d018e01f788eeff04ae8797c504c0b1a587030281fc20b3140006350130a8fcdb914d8cfe919b19d9d4db890301bbdd128a0303008937bdeed38d29c6ebadcf24f4bfcbe50359bbb0018d9f2f000c01890108e1dcb5ab0bc5e2acf10894c2c7970356a20ae614000618010600000016f4de8b1ebab8b90204c1b32dd903030089030300001a000601d301019bad9ae7f176d3f396cb0202a0ba1fba0303008915000538019999c29f18fc98f1950201baf711c6030300892ea3cde4a33dc5d1c5a12bc9b6feab03598b8801898d29000e01cb010abdd5fbe7017aee19f8030300890faca6c79576cf83eac17bcb819cd919a4a1abc54cf5cffd9b01b498ada0c701b994aad2df56edcae1cb01c888a2e9a765e1c2f8936addc0aaab08b6e0b9973c888f8aed01a3aaecae9901a8a6e9e0b1468089ef9d79d1b8c0f317aad8cfdf4afc87a1b51302f0ca2cf603027a0006450103030200063f014fccbaef0102ab9e1ef60a00062b0115faf2b7e10101c1c111a00303008931e09094dd10cadadc9f1ccb8fb0d5035c9c850186e4030300892900190101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block92 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block91 (.nil))
      18 506 0x6240102afaab7e32ef49b8be126d8fa95eb032e8ea301acdc16000e01ca01060401060003035ea45cb000820a0005220182030330f0b3cb9910a5bbeeb305b793fa910348c4e401a08219000c42010597e5838f0a8ec6f8850202d7fe5afb100006260103034ae122f10082030341ef8ed3ad4489bcbfcf16d8beeac5034affc6019dc70303008924000a0381010ae198b3c503cb889197020598fd58f90303008914000632017cd11484008203033dcb04fb00821b90fb88ef0985d3d8a50381f19db7035181cc019a8824001402a80112f6f5d8f70af5e7cfb317bec4d7eb0fbdb6cea70482e9ba9318ccd4cc8f08cab8b98749aaafc31993dcc6a11192cebcdd0190b2a9d515da9dbbd10a9fd0a7bd029ec29df90ee79fa6b106e6919ced0982b185b50181a2fbf10dca8084a905c8f1fae516d99e82910ed88ff8cd1ba0ed8185139fdef7c10f9f97f2df079e89e99b13e6e6f1d30be5d8e88f2b8bd3fb14f4f6e5f704f2dad2ef19bcc5e4eb15bbfee0890dbaf0d6c51a83cddefd1282bfd5b90e81f8d0d70680eac7930280a3c2b12702ffd7319f03020089030301cd00064b01018ec4f0d2992fc1d09bb30201c8cb21f211000630010dc9e78de7178fc6c7ad0201b6ba12f5030300892cf4d0c4ab2683e1a8d923de91ca930356f9ef0193dd030300892e00080d01030303030605001c0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block93 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block80 (.cons rankEightThird13component_54Block82 (.cons rankEightThird13component_54Block92 (.nil))))
      15 208 0x50901820303060400075a0134c7a0cafb3fd1c2bce9159b9694a3031ac5c801b3b716000c01cf01018dc3fbdb01bbd68db10202eed711c110000b42010a1a010d0101064601081e0100002785d59ed50d81f1dfc7020aa2842099030300891600060401060003037ab6caeb018ab0ddf9018fd9b9d30320b0de47a61800081a01030301d5d5d7c508f5aef997020e81d52711000935010ec4bcd99d04ec949ddf01cedc89f50308bba61ef60303008904a9a5cbc3f103bbcdd38ffb0206d6e5d502b6e5030300893100190101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block94 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block93 (.nil))
      14 381 0x667012280bcf9fd3f95dbd1ff48f290c4d5030bde9a57c515000c6201129ecde2d316e6bed8f10ffafccefb0309a4ef30ed1500081f010ef3bfe1c7149ba2d9ed15fdeeaccf0304dc97ce02fdcb030300891b000e01cd011ca40799008274b7fd910110e3df558510000c01d201439cf9ff010ad6bc2fbb0a00081f0111a4a7c9c31580effcc10ed081b0eb03058b9ae502f2d7030300891b000c76010189a796ff018fabccd560c8bc870313959653ef140008500115b3f9f126ce8bfb1ccde0a9030bbc992ee70303008953edb68507ebd5eed70a9ea3ac9d0309caed2ae4030300890ac7a9b1ceed0caacef3d7cf08c2a5c2e6c50305bbd89c02edc848000a2901082301030349e1f4a399378a96feb330ecf7f291031894da50cf17000a5c0103031be88cd4f709a2d9c6fd16e1c6ccff030cb5df2cff1700083b010bd4ddf2b50bc1a682e70bbae8ddcd0309fab727c40303008903e6e5faacdb06848bc2d9c90bc581ca88c3030692c8aa02dfb4030300893700170101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block95 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 452 0x4eca8dfb08712cfc9d984ad02339807e203030089238ed0dd2b96fe9f0217cc963bd82300062e0112c1a1c515f4929726e3bedd0307cccc21ef0303008906a8e7bce704c8acf5cd0203c0a7ae02849728000a4c010801fd012c9193c6aeaf44b9dfe49de516e8cacc89f7032d8007c90303008937939da6f7399e8cb0fd02018be00dab030300892ee7b1c1d50114dfa23a933a00085201030301b001a90082219bd0dcfd31f69dc2ff10d289ebd50306d78b20ff1d00062d010390a6b8db0185b7bdc90202c1ab149d03030089028dd7e98fcf59f2cddac502038a928b01fdbb27000a440117bef6eba59123dca28bf0db43d880a9c3c9032aa707b70303008939c7d587c93bc1e0fac3020183b00d2a00057f0119eaa094eb0113c0a239880b000a5b010184d2939ca301d8d8cda7c1489dc4b7eb03028bcb13821700096d0103060010b6a8b4b9ff05bce2e6e8d5022598079b030300890efbbaf8c70173be0cda030300891ac0b49bc5011192a637b231000a4c010480dab0bce10123c6078b0b00061e01030306030005320169a0adb8eb66cbb49cd90201ceaa11c503030089030306000380e1ab85ed16e2c7ec8ccf021f9f06ee030300892d00230101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block96 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,2,false⟩,⟨59,1,true⟩,⟨131,1,false⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 130 0x30301c201a2008208000b06010522010700030304c90600060d01c804020000048307000508010482040200000600060101051801db0100060e0102c90201000002ad02010a00061b01028f0201900a05071401921b6818090a05028d020300000303030301ff02011f004901010008f2e5da8b011dca993fd40303008900001200
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block97 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block95 (.cons rankEightThird13component_54Block96 (.nil)))
      15 462 0xb0192019efc9489bf34fedc839511d4f481870345fc098a0303008924a7eb871bebd5ad0201d9a510810303008916dcf1cd850120a0bf45e435000a480129aa88ad1dc1df8f29a88385030df0ce27cd0303008905bd8cebfb06df9991a90207c1d31d912600057c01d583f7f7df03d5bfcdcff50206b2f48302b09913001402d60101adc89fad39edb58f7880c78503459c08b5030300892182b0df2abdc8f5021ff4a940d324000644011ed1d9d729d8819d0df2d5df030aa3a524d80303008902e7fafdf305edbdecd10204e38519800303008904808893e98d03e5b7e7f8af0204dea29d0299e83e000a5c01159cb6f10789bcfb02409608a40d00071e010302b601be008209d293eae30e84a3b6a10209c3a42490170006270103a080e49b018ad5cc890204a592180f00054d0131c4ab9bd10104b281ea0295bd0d000a7e010dd1a18b9cfb04c5e0aeb4a9023cbd088d030300891cc5e6e319a0a9a10201bbe70ea30303008919a1bacdd9011bf0a53e9f0303008936000644010db2a0f6a104bbb5d28b0208fd8e23a9100006280106b7848c830292ac84810203eeef1797030300890180baba979b010491d5c3028fab030300892600060f010303030306000303060900180101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block98 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨101,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 138 0x13482d19331f243248190a0b000901ac01039702352009080d2d1e030d10042803020e0502001500090c010875011b0a010b25012a2b05011d2a4a01a6121f0a00000e00081601a502010300082a0106260108000000029902010000028502040f474b16550d030e020d040c05020000030303030700030300800303070001ed020130002d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block99 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block97 (.cons rankEightThird13component_54Block98 (.nil)))
      24 235 0x5d9aa9b9315b0d9ed91020acec920de10000c028e010bde9ba6d19703f4deb7c5dd0241f4091000055b011dafbddf29a1f7f50201ccd610d0030300892cf7b29b8d011eb0f448bf03030089210006019a01030310f201f3008203da97f1f5019e87fba7020da9fc2992030300890000000005e084a9ab06eaebd0b90207e4c71fb830000601960100000acd04000508010acc04020000030300800a00280a01060401070003030800000003c102200844011010031b1e540f020c0503bb02031d001701010b260118b1c094831e8ab584a10208f1ab1eea03030089030306000303061b000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block100 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 201 0x303060300096c010c9182ceab0fdcbeece9059eeaa4a30301e4a417e3150006160104a5f0c39705aff4ee8d0201d7ef17d01000061b01119fbaf9b10bf689bd8b0a92f8fea90301cb87178f15000a180173f9e2c126d3a0eb0201bb8416ca0e0005630107040106000303000002b9879c8fa502fa8aeaeeb70201a5bb15fa0303008901b3ad90b29f02d1fdb3f3f50201a09c15e32e000611017ae1c8c7f50101988315bf03030089030302cd8aa0c2d7028386bbfbbd02018ea3158e030300892700410101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block101 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨59,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 798 0x3bb9d81972f91c48fdd0270df12a20303008909e3b7999bf575f88adbc10cd4b1bf80b903e6f2b0c08512b6a68ac9c109c8e6fc898d15a7a0b0ae850cb9e1a1edd106a2cc9bfef91aeec4dee4a50993c6c1e3bd2687b3a3890ef5bb8dacc50687fbfeec9111e6b5b3918908f8f6a4d0d504c296ddb0bb198e8fa095e707b3918394ff1bff89c5faab0d9585cede8704a7c6c09dd31085fff4c2cb0798c0e682970181abe093bf15cda4a2f8eb03f2a685f88318be9ec8ddaf09d49ad1c18b66dbc380d70cc594f7a5cf03d7d5e8e59b17b98db6ffa70ecbcea8bef31aaa87dce3eb11bcc8cea3b702d2c4d78793179ebd99ecbf05c3befcebd71a8fb7bfd18313f8a2b9e2ab0b8ae3aba1f716e99cdfc6ef0dfbddd186bb1ccb91ab8ff713ddd29ccfc30282d3ffcedb16ceccc2b4871297ecfb93ed09aaadecd3b91588e7a0f8b10c9ba892b7fd1aeadbecc1b911fd9cde8185229ec1809d14ee9783e5c90ed781fdf6f105e9c2efb6bd11c7fca3dbb508dabd959b8117a9f0efa4bd0ebcb1e0e4891a9aeb95898111adac86c8cd0cf6ccbfa8b304898db0e7ff0fe7c6e58cf706fa87d6ccc315c9bbb0d5ff0cdbfca295cb18bab5d6bac30fccf6c7fa8f0b969780d9f502a8d7f299c10e8791a6beb90599d297fe8562f2d0ddeb15aeeb93c39710f88bcca2fd4f02d29f1fd203020089000003f40006180113ceeef76ba184fd0202c0f91f9d0e0008310103033ccfb3a701b0e5d0ad01d7c2afaf0307858c3590030300896ae2f6d9018d8485b30202a3c61e2800070196010000028dad81d3039cb3a5b103cc8adbfb0306c58a34ac1700065c013bc8e0b513edcae702d2d6e48d030287c31de413000632010303030303b4c8d1bd0191c2f0bf01ddcf9d950305e1d032c3030300893cadcc8b0188c9d5d90201f0b31d850303008900000c99adedfbc1010bec06c03d00061d01050002fd92f7c303e7b7e68102d6d6818b0305a8f431c2170006190166e1f9f522a0d3a702f8c3ad8d030597b931991300051501035ab688c5019c8590970204e6fa30af0303008903bf9386ad02d585f18f02b1d6ea850304d7f62ffc03030089010400813100490101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block102 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,2,true⟩,⟨59,1,true⟩],521,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 157 0x30302ac8b91adab011ad70acf0d00055f01b9b5c2a4cd0119c10ab80a00050f018585b7c9930118e30ab10a000c1701029be5db93f90116a50a8e0b000519010a3801bce5fc9dc50113fb09e70a0006200101eac6d7a1cb0113aa09e10b000527018da0f08aaf0112d509d5030300890e0009010103099cb6a0f50110fc09b90303008904edb7a78af90110c909ae0303008903032000590101000100
      (by decide) ⟨260, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block103 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,2,false⟩,⟨59,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block102 (.nil))
      48 169 0x286daed92b70137930cd60303008901c4caccfb950135b40cc91a00061501054801deaced91fd012fb60c980a0006110101e4f8b1e181012c870c810b0007110184b1b7e7c50129ce0beb0a00093701d8a98d92ef0126e90bcb0a0008240101d5e282fcf10123eb0bae0b00071101e9b0cf85d70122f50ba40a0008240103b4d6bcdcbf011fc90b800b0006110102cab7a286c3011e8a0aef030300890303030313005d0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block104 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block103 (.cons rankEightThird13component_54Block101 (.nil)))
      25 620 0x4ecd899b01f9d68089025b860eb70303008932efc0ab0180d8d3f9019ad185930304c0d624aa26000f03fc010d04a10102a190a0c160b08aeb024c8c0ddd0e000503ba01b3eccae14287f2dd01d18dadf55fa8d5f1028bcef49d0199ea9c9902a8efd7b101b78affad48c4dbf502c9aeef9165e5bf8902e6cfd2a501a0a785b12ec2adad01bdc7e8c54be390c101cc989a8f5ab3c28b01e9b8fda377d4a59f02a3fac3cb01b295ebc702c19ba6df01cfb6cedb60f0aba302e1dabebf7e918eb70cacb6b301b8d2d4df46edfcdb01d5f3b7f3648edfef01fcefb8eb018b8ae0e7029a909bff01a8abc3fb02d4d1e2a701e2ed8aa302f1f2c5bb02808dedb70191c7c9ff1fe2f1fb01aee8ad933d83d58f01e9a9f3bb77c59bb70286cad6cf0194e5fecb02959b889901a3b6b09502b2bbebad01c0d793a902ecfdb1d501fb98d9d117cfa9c90298b9bce501a9f399ad388ec1a901c793fcc155afa4bd0281d5c2e9018ff0eae5029ef6a5fd01ad91cdf902adc6d7c701bbe1ffc302cae7badb01d982e2d712da95e30293c4a8ff2ffaf8f702b0e58c933ecbaac102bfb5bddd5bec8dd502dcd6a0f16abcbf9f02eba6d2bb798cf0e94f03e1f622c6030202f90008250157afe88d0147fa0dd2030300890b9b939d2db8c1bf0203c7dc22aa1b000a310101e8f79bab02d2f19fb90243d70dac0303008901a983bdbb38abe9e9029882e4a30303acd621cc2700102b011fe6ffdb013eac0d840303008912f08aeb61c8e7f902038aec20e7030300891f000520010c0601000303030306930498008203030500030300000000039c92fa950189b0fe8702cfaeb3ad030897f637a1030300892e002f0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block105 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block100 (.nil))
      16 329 0x30303ba02c500820303060078a2b99301f4e5d1990202cf8d1a9e1b00073401cb02ce00820bdbcfabd10babfea0db0231df8772b00303008919000501b201d9d1c1dd01c8c5eb9f0202c09419f80f00073f01a902c9008211f2e898e714ebeaaccd022fc38371881500083f01030303030600049ae1f88506bb839e970293d6b4dd0302adde19c61b00063901038502c300821495c6999f06dcc288b5022ce4fa6f15000973010d89c6a7bf09c3c8dffd08ac9ef2e70302a2ff19a31500073a01f202bf008203031cccb3daeecd09c4919ea4ef022b98f86e9519000a6d01048ed485fb01afc6d7a902029ce9198c1000073701e802bd008212a19a9ab9068b88de93022aa3db6db1150008370122d7ab910bc7e3db0acbedaae903029194198003030089030302d602bb008206f7bca8c309dff7f5810228c6896cff0303008933001d0101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block106 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block105 (.cons rankEightThird13component_54Block104 (.nil)))
      18 1178 0x30313910fd100820dbcd4a6b313af8eb191020199b916dd18000505b50182d987d38901b7ba9fa0e520fccebc9d12dce3d6f5990fe4c9ccf9e50f99aae4c7c10e82ed93e2f90db7ceabb0d5059a9ef5f0dd04cf808dbeb903b8c2bcd9f102eda3d4a7cd12fc8fbb97b912b0f0d2e595119ab38280cd10cf9499cea906e681ecffc7069ae384cda30584a5b3e8db04b986cbb6b701c0ecc1bb8375cdd988df12e695f98fb7129af790dd9309fdc7db9d9b09b2a8f2eaf7089beba286af07d0ccb9d48b04d8b2afd8d7048d93c7a6b302f6d5f6c1eb02abb78e8fc710acd3b7d8c30fe1b4cfa69f0ecaf6fec1d70dffd8968fb30b87be8c93ff0abc9fa3e1db09a5e1d2fd9308dac2eacaef3d93b58af712f8fabdc3f311e2bcecdfab11979e84ad870e9f83fab1d30dd3e591ffaf0cbda7c19ae70bf288d8e8c30288f6ac99e101bdd7c3e7bd2799f382f512e380fbbbf10feae6f1c0bd0f9fc8898e990e898ab8a9d10dbdebcff7ad05a0bc9ab7b504d59db2859103bedfe1a0c902f3c0f8eea51382acdfde9112b78df7abed11a0d0a6c7a510d5b1be958106ec9f91c69f06a180a993fb058ac2d8afb304bfa3effd8f01c789e681db7beafdcfb712ecb39dd68f12a194b5a3eb08b88288d58907ece3a0a2e506d6a5cfbe9d068b86e78bf90fa8faaba8b70edddbc2f69304f4c996a7b14f03ccad27af03da00060585010a018a010581c8acb30695f18b890287a5d9830302f6b81b8c0303008901beed8bb0b301f3d095a5d1519adcb79b0378ca0fb00303008906e0ada4e109d89dc98b0237cab0768e030300894700063d0142b0c4f09893169096faddb10208ee049b11000604be010600030319c30f9200820e9df7e926ca9fc30203dea6269018000e290160d6f09f0166940efc0303008917dc8def2ac3d8a50203dfdc25d81b00063a010803f50103030303060018b5b9977393d3dd0264ca0ee0130005330185d4aae701c29df9cd01abe193ef0303ebbf2590030316000a03960178ace4950195bef6a70260ff0ecb0303008902b3aea5f5029cc98fc101eefee2d901d899cca5669fdca14fbac5ed21f099850b8b82d11492c7d902c5bdb0850297f3839d02818dece9018f93fce578aee6b14ae4b9c933ffa39528ccd7fb11e7c1c702acad93bf0295c7fd8b01a3ce8d87018ce8f6d35f9ec9eb48b9b3b751c0f8bf3adbe28b0d91b5a302bebc9dcf01ccc2adcb01b5dd9797018892eaaf71add3fb01a3a9b9c7018cc4a3935ef9f6ab4894dff7029eaaeed30287c5d89f01d9fbabb701c396958301cc9dda8b01b5b8c3d70187ee96ef718980bb02c79f8f9702b0b9f8e30282efcbfb01ec8ab5c701e0d7eaad01c9f2d3f9019ca8a7910185c390dd13c9a0d902c4f489850297a9dc9d0280c4c5e90289cc8af101f2e6f4bd01c59cc7d501aeb7b1a13cbdc19d25d8aae902c09dfce102a9b8e6ad029e869b930287a184df01d9d6d7f701c2f1c1c350f7d1bf3a92bb8b0cc88ea302bdf2f6cf02b2c0abb5029bdb958101ee90e89901d7abd1e501cbf986cb01b593f09701a9e1a4fd4f03eed024dc0302008900000390000625012ffb8481015ef80ebe030300892cefecd158f69edb0204d9a624bb0303008903032100210101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block107 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block106 (.nil))
      18 458 0x60cbd3af20999be559b5d6f70304adc12ba914000c760164b5e89d07d9cb8a9f06a4caf79503029beb1de81400077601b888ea838501d28fefc1d70190b6b5f69d0301addb10f6030300890ef3febca70cb48dfbcd025089a10181fd2c000978010701a501769ecdf37ae9909101cfe0f1db0304d5f92a1200050184010801a90106ddffb0a9029faabae35fe3bea10302a4bf1cfa140006350101d5ed8ef2f147a4afd0fb01b5baa0cfa903019b8210b71700062e010882e7a0b3cb1ba892aefd990247ba997e9d12000c028d014ab2c5d59101268f089c0a0008190101e9deb3afa9038c8aecbfc30224bc088911000501ca01030602000624018201fe89e3f501af97a9c70194f1968d0303b3f628b116000e77010889acdbbf02d8b9c99572e8c3870303a8c01be60303008901be88b8e9e701eab88ac58d4e92d8ecaf030188da0fe3030300890bd7f183bd12e2eda5bf023f81cc799543000a6a010303030306000303129d0fd9008236ace387128ef6ad0203c7df27c41c000644010303020006400102a8ac97e562e487f70203899e1b9a03030089509fdfcecd56a0e980ef027ed10fb80303008903e992fbbf01a386a995023aafcb76cd030300893a001d0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block108 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block107 (.nil))
      13 635 0x10e4a2930103dfcc2dd70303008910000901c40189fc93f90101f2f01f09000701c90112d196d1910101b6dd11eb0303008905fce7c4ab09b786a8f902549da201898620000601a30107018701aabcce890144e30a9009000603fa01060000000a988cf5d70a9186a3fb0a82f980c309fbf2aee70484fcb5f903fdf5e49d03efe8c0e503e8e1ef8903c5c0d6bd03beba84e103b0ace1a903a9a68fcd099995b6df09928ee583098481c1cb08fcfaefef038684f78102fefea5a508eeedccb71302b5ba2c9c69000e029f0101a286dab502e6d8e4e702028e901eb81000062b0144ddb6bfdd2edb9ead9f0201b4ff11a2030300890bc7b982ef0ba5a1bde50253b6c50184d625000e02aa011a83b7fdb520bbce8fa909c8afbe911080c5d0850cb5e9b4c912edffc6bd1fdeabeaa502b2f7879905cf8290930c8798a28718f7c4c5ef1fafdad7e31be4febca7229d94ce9b0ba9f5fd8311e28c8ef749e1aacf0781f7bcc313f2a3e0ab1aaab9f29f16dfddd6e31d97f3e8d706a4d597bf0cdceba9b30ff8f6b2ad16b18cc4a123a1b8e88905f68484fd02aba7e9c108e3bdfbb515d3ea9f9d1c8c80b1911fa88bba8b01fcd6d6ff0eed82fae715a5998cdb18c1a495d51ef9baa7c92295c5b0c32702c2972bff03020089000001ce00086a0109e983e7eb0abec7d0e9078da5dcdb030290a51ea31500063101018caff3d7e376f8e696816fe6b7808b0301b38e11970303008907cfdce3d111b5bbf09b0252c7f10183fe2b000e54011685d2950104b3962bc50303008903031000063a0114f2e7d70102998e1dfc0a000626010f96c0caa70101ba871181030300890df6aef79d0c8a9e8f9f0255e1d00182d1030300892400150101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block109 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block108 (.nil))
      19 663 0x8540104cc9c80ef010599ad56dd030300890f000639017bd8138f008228a49e9df7208383ccdd0201a78a13c716000603cc0107d680ddd7cd014d81d501969b0d000e7501030302000603ad0101a7f7b8b701b4a6e7fd3c8cf7ff0307b0f154be1400084b010192a4b5c48730e1bcc1ad0201a4c021c9110006320101a0d3abafff01ab89ead19573e4fca6a70301acdb138617000502d901b3abde851081abc3d7024fce850192ab10000e03f3011293dda88709f4cca38317d5ddd2fb0fb6cccdf704baaaeee31abacda3df09fcab99d701dd9a94d31bed858c9113cdf4878d038fd1fd85198ff4b2810e93d2d2ed05f4c1cde913d5d2fde10bb6c1f8dd1180a19aa508e19095a116c2a1c5990ea390c09503a6eee18119a79195fd08e8ef8bf549de86f11ad9c8feaf12bab7f9ab01fc95efa317fcb8a49f0d8096c58b04e185c08712c296efff0aa385eafb0693bda8b91c93dfddb50bd5bdd3ad03b6accea91dc697c5e715a786c0e31197bdfea12702f0892fef0302008901cc000801db015beaddfcb90198ccf38f930201bf9120f9110006310120d6b3f5c10184f0e58ceb2ca5ccaef90301b2a412d90303008911d3a58efb14e1a9a9a9025296e7018fcf2b000c01cf0109dbf89d8107c6c9ecc702c298ceed0359990a13000501840103030600000039a1b6ad08d9c38ef903e7defe9101aeecf5dd12b3f1c308b2d5ca8f03c0f1b9a70187ffb0f30a9decc8ef07e4fac0bb02f396afd33aa4a79f09f6ff848507be8cfbd102cca8eae913b6e2b509d091bf9b07979fb6e705fae6b2cd1301c29e2ebc03020089000003036f0006400139c283d6b70101e2f41ffd0b00062b010bf8b8f7af2f8fdeb3a50201b88f1293030300890686e9b2b50282a390e70254eef5018bb40303008929001f0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block110 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block109 (.nil))
      20 188 0x11feed979d0109adf301b6b90e000d6e01820100063b011bcf1190008206000a33012fea15dc008208ff93a5b502ffdbe1e7021ec98001afd017000e5c01030306000303060700084e018c07e300820a96ef85ef0aeab3bee5023ca6fc01a2da16000829010a25017c8106f9008210c1b9899b14b0dad2890240d2fb01a09a17000c3601030373965ab80082030326bc23f7008203030188ef068700820c9a9a8e890bc0ecc1c30245c2e9019cd4030300892e00250101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block111 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block110 (.cons rankEightThird13component_54Block99 (.nil)))
      16 368 0x602b40115ec09cf008206000832012ee9bf8f1fac9c851a97e5d7030acddd318803030089068184e1e306f5ebe3a10208e8a02cdd26000702a5010d72011e9508930082030314cff1c5990ffcc3f2b3020ff4eb55a318000a480114a8dfe1269fd8cb2c9cd699030b8cd530b212000501fb01d8b78b8306bdd1f1810208fc9a2bc00303008902ecc89390db02afbe89fdc902058eeba202f3db2700062a010c78012a8105a600820303059fcfb48f0bcaeeec850215cddc51fc030300891c0008540114d8f5818710ddfbb0ad0fb4fdc08f030c8bb92ec21500082f0101c5b1b9d302fcc5c9f10209abe32899030300894697e7ce9d01dc8eba84df0205e2828d02e5a8030300892b000a6c01030303030600030306002ff8d6f18b013a830a8703030089079aeebef2b10a8cc7ee88bb0226bc089729000c32011df6dbd129b9d79b2da5ab89030de8ed2be90303008904a498caa303f1bda4e1020994ce23d7030300890303062d001a0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_54Block112 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block94 (.cons rankEightThird13component_54Block78 (.cons rankEightThird13component_54Block77 (.nil))))
      13 247 0x30328c5eadc9a991e9ba790a6b31ae2bba1d591032d9109d00303008903bfd0c5ef011984be51922a000d018101bbe99fff010bba9e2b9a0a00082e0108fedf93db0baddce2c903e4c9cbc3030b9cc129fc0303008956c1a6bfbd01069ce8c502e1d826000a3c010836010783fd8799f90e8ddbf1ced3022efd09ae030300893ec8bbb48133e582bfab30999a98b9031ae5d550832a000a5c01030301b9a1dbf112d6f1fffb18b68ce1a9030bc8c92ace1700083b0101c1a8eafb119cdd86a905def4ace3030b97eb28e9030300890284deeff89305c1cbcb95b10bc0c6ba8cbb0306b0cca602dce8030300893700150101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_54Block113 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_54Block112 (.cons rankEightThird13component_54Block111 (.nil)))
      13 222 0x2bbd0c6c68d91699aececd9db03a5a7f2d188a90302d701906b030300890303030305000303052700054601269fccdd2c9cd29f1ebda2b503068a9334f803030089058decbf9b0494d9a1890205f0d234880303008917f39693ef02b8f0bf81a50202e6d7960396d13d000a2a010824010c8a0bca0082030313ccbb96cb0ef2a68e990207e996598118000a5101030317dee4e3a310a389a7e105b6ade2cb0308a7ed32c117000830010685aedd9b06f7a4b78902088ea52fb3030300890192cef3f99102ffa5b0dddb02049fbdce038480030300892c00150101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
end

theorem rankEightThird13component_54_closed : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThird13component_54Block113

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  change rawFangClosedBelow [(3, 3, false), (7, 1, true), (13, 4, true), (19, 1, false)] 53 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankEightThird13component_54_closed
