import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block0 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨97,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 237 0x15eef99b11ac82b505e480e70301c9ba0cdd12000501990109460104f0e2ab08ccb6b10201babc0cbe0e00072801070401070004050305070008000501aa0199f7bf04a6ce9902019dd50be605030089040502140006040105070003aacff508b0cd870224cc0683050300890184fab102dc8fbb0267920a8e050300896393c6efc70199f2a8bbed0257a309a70503008902f4e4b19b7ca1bb890208eecc21c6050300894c000a47013296c5a7cb30b0fac599021fc905d705030089098deaa9df0384ce8df5079183afa70358fc09c5050300892b000612010104008103050700010500810c00190101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block1 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],99,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 161 0x6019801070017c4a08311f38fad1a89e3e7030eeaad289a050300890102008103050700178baddb11e093f5020c86e4278f050400890104008136000c0101076c010d500102c78afcf304bcc4f0fd0201a5f80bf104f4050300891600052a01050c01020004050605000636010506010d1401020081040502000305060a000514010305060001040081020200810000000f000504010405040300100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block2 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨83,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 263 0x1d699a907c3c8db0201d9f60dbf0e00072801060401052801091e01e583a509b2f8bf0201b8a10ce00d000863010601bd0107000405030503feb7d90178c50af705040089000002f2bacc9d0299a984df0265ff0a87240005018f01a1acc3f90388bddbd3020aadfc24a20503008913000a019b010188e0ae8907cffd9a830224f20692050300890405020007c0c3a502c096b708ea87bd0367fd0aa80503008901c5fbb19bb341febb89910257fd09be0503008905bcc2a09703e6efcfdd0208f7e3229b050300895400083d010feaf6fd27848a871df1c9f103699c0ace05030089030507000305040501051f000814010405010504000608010202008104001b0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block3 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨83,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block2 (.nil))
      13 444 0x30518e3040100000405020004050305008004050200010500811c0006540101af0201b1547c431479106916050a0501ad0203000004050019000702d60112ffc98515fbfc8f16fae2bd0302b59b0fcf0503008927f6ea84c18d0da7ce81c0af0228fd05d727000702a1010801010504010405070034c09702e8a3bd023ed307841000053c01fe91cfe754db9acd020dca03a30503008902c8b1bb02e1a6e90201b0c90be61f0007028d0182dbed0594c7cf05efebc5030195b40aed0503008901fb8dd58904ceb7d183020f96aa2724000b01930103e2dd9102cca68b03c5c5b9034a8607d205030089030501a57d00821db7c18b3cd8cbf90206aec319ad2a00085f0118fcabc5a9a51ac7cdf594b708ed99fcb1bd031bd404d50503008910beb6ff1dfdb7d50211f7bd2ac72900062e010fbaea9779b9f4dd28bdfc9f0302b09c0fbf050300890fbcf8d4f50594a89ca70201c5a2a8018d93050300892c000857014cb0b7ed4ff3a2ef021a92b633b1050300890405060004050619000536010b82a4990ddd90df04c9daf50301ebb80de1050300895b84808f1eac808502149deb2dd30503008900290005040103050703000c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block4 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block1 (.cons fangRankNineRaisedNeitherAt11At13component_65Block0 (.nil)))
      20 306 0x7e8f95c8dbd52a8587989ec70e81d7ddb4ed030a8902e801e81900057e018fa9c3fd9b04aeeecddb8904b9b0a6a5830314ad04800503008953fad6df1bfe9cf576e499af030288ca0eb92c000614014f97aec51ab2ba970216deb72ff60e00067101000007b2bbabb4e102bbbeb991cb0ad3e1cbe8e1031b9104d60503008903050700019392f2bbf1c53186a693fb9702198f04ca050300890405070016f3a3ab17a2c4f117b2a5b303138ce42d4c00093601030507000a9be6a71385b0c50e9597b30301b4cf0db1160006690112f0c0e515f6f9af16f98c9d03019be70cd00503008916000a5301164d0106010007490106000405040500050801040100070401030507000bdbccf68f0c8eb49595023384078e050300890000010200811d001301010904010405040300080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block5 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 83 0x405030503050407000b24010a1e0100000003000504010620010305020004000834010405020004000516010612010504000305060002000081030504000f0008080104050400010400810800150101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block6 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 131 0x2498c7e50c8897f718a09efd03298807a80503008903050000000039c4f1990174880cc305042600061701000046e983c917cdd6c3026ca40ca70f00081901040503055cd7e6933fdad4f1025afb0bdb050300890405020036d3938f428a90852dfaca97031db306dc05030089000003050200008136001d0101050401040504000400
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block7 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 174 0xbedc9908315e9b29481020f9104b105031100061d010305000004000601880150a3ed68cdff022ad807bb050400890305000000002892ccd90db0eef30278d60ce22200081701000023f4f3fb28ca88c10270cb0cc60f00081901040503052ca380b14df291bb025eca0bf80503008904050200018de4ef01e7b8d50285a9f7035bd90bf005030089030501da8ab301a7d0f10253840bd905040089010400814500230101050401040504000400
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block8 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 123 0x28a7b1b3268cbec9020195850dc20e000820010a5d010fc2dedb05969fc902018a880da10e00081c01063d011ecd9fd724e7d3f1020181e60d81050300890405021500053501000004050305030504055b819ce71eab89cd025cf70bfa050300890305010400812100141601020100120101050401040504000400
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block9 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨139,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 166 0x3fc8f95aa2c76395e10331aa07f60e000621010c019601199ba88ed108b3e2da9b020fba04be050300890305000003051900087101408edded48a0aaef0201838c0da70e00081701000007e8cfc71cfa9bf9027aa70d8a0f000819010405030531bf9f954ad2f3870266df0cb90503008904050200178b8ff9328dc0d310d9eaf103219a07930503008900000305010034000506010200810000010400810900270101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block10 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block8 (.cons fangRankNineRaisedNeitherAt11At13component_65Block7 (.cons fangRankNineRaisedNeitherAt11At13component_65Block6 (.cons fangRankNineRaisedNeitherAt11At13component_65Block5 (.nil)))))
      23 94 0x2db78ff52cf8fed7026fe50ca50d00081701000035b59ac711e788ed0268a60c890f00081901040503050e85d1ed48e6aacf0257cf0bbf0503008904050200010000810000030501040081250019010105040104050403000e0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block11 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨137,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 171 0x3051183fa8f1caee7cd0201a28c0e8c1000083701040501cc98c0d901dcf582f30215a4058e050300890000000003051b000620010fe186fb34b5f8dd020196940dea0e000820010a560137b6bcf312bce9d102018d960dc90503008904050200160006360104050000040503050305040529c395a347e0fbed0265890cbc0503008903051dd2e7d745cbbacd025bc20ca405030089010400810035001316010405020300120101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block12 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block10 (.cons fangRankNineRaisedNeitherAt11At13component_65Block9 (.cons fangRankNineRaisedNeitherAt11At13component_65Block11 (.nil))))
      14 235 0x3899dab927d0e4b7023dec08be0d00077a0105320104050181f6d2dd2ba7c69f0218ae05a910000501b001a79aff04819d9502e593e703028c8111d40503008915000b1a01050601060003050405040500000a00064a01140196010305068c8ee318dfc2bd0201a8ab0e8b0503008904050200040501c7c18cf142c0aefb02168d058d050300890100008100000000030536000648010199f7a501b89cd70235a0088a050400890305000031b2838bbdbf23ffa1e2f9b50207b803820503008903d094fc8304ebf5c48103b79eb9ab0314fd05890503008942000f01010504010405040300060101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block13 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 181 0x50eb85019e87d70232e1089105040089030500000104160008019f0131c29f813f83a2ab02018fbe0df60e00071c010571010000279bbba30d8993e1020185ee0dd710000819010405030547d1a79932bb82b30270ba0d82050300890405020012e2d6cd19d2bcef08c694a50324ab07bd2a00061901030525ed9f8b34cbdfd925c29ff30320f407ae05030089000001001b00050601010081000001040081040502000102008100000200008117002d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block14 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block13 (.nil))
      12 362 0x23eee7ed0bfaa2cf03fe8bc503169e058b11000c01d20127bf92f4a7d71dce9fd0d99d0209a903a511000502bb019cede3bb34a4cbe903999699a3031aa405c4120005019e01d5dca902d6d3c303e6b0810302a18e12ac0503008915000c67012cdbbb9923d68bb3023db508c1050300890405021400054a01040570e7bea501b1c1bfb702189805ab0503008934fbbdf9dd5aabe2939f0258db0a9d05030089148f99a4f71fc4a3a6bd0ac1b6b7bf03028a9111dc3c00126d012af0c5a90ea5c1e304e1eba10313b604f01100066d01064c011987baeebdcb08ad93cfbf99020892031000052d017b97df2987f501d4e2ada70316fb05a70503008927f3b3d7870da6bbf2ad01e1b3bba68f0354980a9429000a530103050200064b01019bc0b101b293bb01b9d9e90335ff08a505030089030500003295b39bcba135ec99bd958b0207c6038c0503008901a5e99bdd37a3899f03ccc4d8b50315a2059a050300894500150101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block15 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block12 (.cons fangRankNineRaisedNeitherAt11At13component_65Block14 (.nil)))
      14 266 0x3aadacccd9b04b2b9f08f8904dfd9d1a583030ab103aa029f0503008906c1eb89e30295f983a15cd3818b0316f504fa05030089030507000c9dd1e52aa58bf70248c808f0050300890405024c00054a01040519c9808101899ed5ab021cca050f0005018a013f8a94aad91583b1b8f30268e80ad5050300892482889deb0c80d889f91cea8dc8930302bab812bd280008760106040103050200146a010cf8fbdf950e82b9a2c70214f804e20503008914e88af8f706f883d2fd118a99ccbf0313a004de050300890dbeedc3c904bfcf96c30211dc04c90503008913d6f2aceb26d085dcf91cf49cb0d30310e904c50503008956000b0101050401040504000305060700060101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block16 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨113,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 195 0x21aeb8d91fabfc8f02398608d00d0006018501020100051b0104056598dfed21ddcacf0216bc05b5050300891300060801060f01030504050600040506090009018d010305030504052ca1ae973eccb899027ac40ddd13000648014095a2a72e86b9c5026efa0dc305030089338985d72b958e890263820d9105030089278587970d81d7dd025c840ce30503008904052ef498d548ade5bb0257a80ccd050300890305020000814c001801010e1e0104050203000908010104008104000d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block17 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨113,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block16 (.nil))
      12 284 0x1af4f0ed08fca5cf024afe09ab0d000e019a013db3a1950188e28787021dc505ee050300892781b3d5cd0d80bbf1ef026ca70b9d050300895b8097a71eaadd8d0cbf86ac8f0302c4f713b938000c350108310104050305000003050405040519f48bccd921bb9edeb30b93dfca910302ab8e12e42100126701248beced0c83f9cf0241c108fb0d000e67014a9ba8b157efc9bb0219e705d00503008901978ac5dc8973fafea083025ecf0ae20503008912d4a0e5bb1f85fb91a92396c3f5a303029bef12d405030089000040000c4a010ea7bdf318a0a493023cd708e5050300890405021400052d01040548c8d5d359e8acf10217f405c20503008903c9f8db048ce789020286fc12a6050400890000000003052b00110101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block18 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩,⟨113,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block17 (.nil))
      16 224 0x1c09fd8b501b892bca7020ccc03cb02ab0503008915000c01d60102e7d4dd20c0ba9f025dac09e30d00051b0105020200054f01040562d6db9920f29eb30224e20691050300890489a88eb104a1f6efbb04aa918fe9030186ea0bdf0503008908b3bdef930f9bb7b29111be8ac8bb030394c014ac4100144c010ba5b5a2cd07e2eddacf0219e105a00503008903050700040503051b0006390104051781baf0c5148ae187f706d8f5d7fd0302e1b213cb05030089000000001f0006040103050200090101050e01030504050600040506000000000d00050401040504000400
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block19 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block18 (.cons fangRankNineRaisedNeitherAt11At13component_65Block15 (.nil)))
      20 158 0x495ef15da07b0050300890c000c2b013ed6f4e72eead2ee02289106a703a3050300890405021600057e010405020004000564010572010601000654018bc8d704b3f3910201fc9110b605030089031200051a0107000480c9bd0101e39c0fda0504008904050713000512010305010800810600080b0104050703000f2c0101020081030506000405060b000a010105040103050403000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block20 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨101,2,true⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 290 0x60c010305020006028a01030507000de0bb8417d898a6022ee006e71100052e01050700000053bac8b33bffafd113ffe59b0328a906b61600060197011fc8d8e50ac2f2f702239d06970503008904cfc3ee8701c596cfad09a7f0fbcf0320b206920503008906a9ac9bb9028de48993021de805f738000547018fdac3fb2ff3c1a9139dab8fe3031ca605f2050300891ce289c4b113c2a7a1db1aaed5a189031a9b05e30503008911c38f83cf1aba90ddc51db791a6970318d205d505030089018cabf5ab2ee3fcb902179c05cd05030089030501015c002462010189b8f7f502af9cb9a702228f05f40f00061d0103050703000519011697bbe28107b2becbab021bb405d305030089000004050700010200810000010400812300210101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block21 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨97,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 156 0x2f988a904d6878f0202a9bf11fc0503008912000a42011e8ef7fb0a84fda9026ae10b920503008905e696f8b8f507d39285e0a70218d105ad05030089040500002a000e39010405070300055c01030501859ac69f0189b8c7b5025da20ad90503008906f9f09f010297e812c305042100101f0135ede19d11f9f5df0256b30abe0503008911000c080103050200080b010405070300180101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block22 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨97,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 216 0x3050193d2dd12ea8bc1023ab609840f00083b01040502000405030509e3c2c717cea3ad0201939e0ef316000a01950103050482ca9510d2a08714ece7ad032b8b08b6130008190117d2ea81188d98ab18a0d2b90326b90897110008190123c1d28d0beb9baf158aebe50323de07fb1100082d0141f892a746a8c0850268b40dd50d0008310102a2e48e92dd60f6da869f020ba604c405030089030500000000030536b7f6b72bcb82cd025e9d0da82900081d01030504050ce88f9fd30dfc99d8b1021ae207b504e6050300890405021c00320101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block23 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨97,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block22 (.nil))
      15 289 0x19a5b0db21c3b7c924a2e4c303169305b01100060187010668012baa8b99afb10eb8d988babb0209a503bd1100056a01a0ccddbd018aeef4bf2ea4fc95031a9705ec0503008976fe83e5b501de9998d7e74a88b2f2cd0360800b98050300891ceff1e2ff22b9ebbb9517f2f1a0e70302a08013b144000c69010861011c9ec7cd2d83e49f023ecf099905030089030500000405020004052ce3ffd10ef6d59b0218d505e32800054e01abb38b95a977bb9485e3025ab90b870503008904fee7c9db1abee8888908eaa2d88303028fad139328000e35010633015ac7b7935ca89db102178105d60503008901c0eeaaa29b40a4e3b6890254b10aee05030089000027000616010000000004050707000d0c0103050700010400810800190101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block24 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨97,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block23 (.nil))
      12 355 0x69eec51096c3910250b409de05030089040502130005490104051dcee9bb09efcde9021fd6068e050300892bc3cc92834694c3b1810274930bda050300890fcbd4e8a905999ca2e30e92d6ee810302dcb914a33b0014019001219494b722a7fdbd22d9a0bf03178a05ca11000e01900105ccefb8aec501eefabdba97020ad503cf1100051801b3d4cac101919c98eb02f685daf9031e88068913000559019d95b1ad9902b2f3b0c8b303b8d4a5e091036e9d0bd0050300891e97aa88ab0a87e3adb903ada18f930302cad814912f000c01900108018c01088c8ae50ee4e0b704f6f5bd0317c805bd1100051f01050100086b0116dbed8299c715e4a79cd0a90209f003c60503008903a8febd8302b6f4a8810290f0f6ab031bec05fa0503008901e582d0f98b03ac86fd97d902bec5b094f303668e0bb30503008910d8ef8ac111fd9d90cb12b481e7f90302b2ac13e0050300896100060801030502000f0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block25 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨97,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block24 (.nil))
      13 372 0x7e5a5d88f07a1ebe8850215a5068b0f0008028d0108680106c994e5dd0da2d0919f020f9903f80503008913b4e2a906bca0e3018ba2a0a1032aeb06cf250005028e01ede6810289ac8b0292c3b903019d890cd60503008909e4f0fdc31c8bc0c4812298b0b0eb0303d79c15fa2a001401840115c7bede9d11c2fba7ff05ebd3e2d5031e8105d514000601810107001399cbbd23d4848b025f800a94050300890405021600054901040508e0b8df65bbd4f50225b606b00503008951afb18701a0ef85ad0201899d0c9a0503008919d3f0efb521b0c0bfa717c58dcced03039bd715923b0014018b0119defcf308caa9d118a4a99b0316db05e905030089030517000866010ad892f6f4c11cdfd18beb9b020c9a03e2050300890299d4dfe501f3ed89f751a4adfd0322b406aa0503008901f08bc19d029bc6eedf5ec2a4f5037e960c8f050300890dbfdb8fb704bff3dabd01bffbf3bf0302fac314fe05030089000000006000060401030502000f0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block26 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨97,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block25 (.cons fangRankNineRaisedNeitherAt11At13component_65Block21 (.nil)))
      16 234 0x1592aa8907868e83023e94079a0d000b2701072301081d0117839ff91ae4fe8d0234c706e70d00071d010901c70114d09daf06f089e50265fd0b970d0006018701020100075401040573a9a4c726b8b6ed0231d407820f00056a019683af04a695a504abc5f70301b68c0db8050300890b808dda8d108aa7ab8f1e97fda8c50304a2a417a42a000660010c3b0106310104050700040507070005250103050405000002d88fa4f1f9068fddebd0d3021ed505cd05030089041c00050c0106040103050000000031a0ad9adb39e1fe80c90219b2059b05030089001a000504010305070300160101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block27 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩,⟨97,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block26 (.nil))
      20 256 0x30507f1efe4d1ab8f02d0cff6f0b9850202c701b705030089190006060103050703000901e6010c8eb495950acd9e89c7021181048d050300890414000501cf0109efc1f0fb2fc38490a90febd6dae3030ed603f00503008906bcb7f2c506ffb4d79704e08da09d030dcd03e802ba2e0006018f01040501080081060006018901040505e593b509ea8cb7020181d50ca4050300890102008118001b010109590139fdbaf90e9f8bc115ef97dc3afec7ee07a587f433d9bffa06439307ac050300893aa69e9b01d8c1aa810238e906e10503008927fad4b31bb2deb50205e2d718b0050300890000004800050401030507000000000700050401040504000400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block28 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨89,2,true⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 328 0x119ec1eb37e490f912cc85d30333f707a51100060194010cc8a3c61695e0dc022daf07820503008938dea1ad2ea3a4b12ae4fadd0329dc06fc0503008914d9b2e01ab8f8a60226b306dd0503008906d681caf309d3ade4d1039be4cc9b0324b906d74b00053001b69ba299119feac5f305dff8ecd10321e106c7050300890ad28db8a713c9c29b8d0ec4f4f7ef031fde06b70503008905d79fe2a301f2b5a0e1021df406ad050300890305069082de890285abca83021bf3069f05030089040501015b000c01a2011e01980159d1fefd1df0d4ff022bf806da0503008919b8bccd08bdbeef0204bba418971f00061d0103050703000519014c99d1d8e95090a38ca30223a606b40f000619010405070043acd1f8f551ef85b0a7021eeb069313000615012facccab9f2ed58783b5021cc806840503008913000806010102008104001d0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block29 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩,⟨89,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block28 (.nil))
      17 182 0x4fba192dcc70e81d7ddb4ed0203ad01d001a11300066d0102d502a7008205b29ee806f18d9f03adf9b007f0ac9903edc8ed0482e3ac06539f08ab23000828015bf0bfe701b7eeaba5024ad007d6050300890ca993cb19ffdf810207ca921bd505030089240006460101c88dac87eeff42d9e482cfd502098502d90503008916000a0c01030100050601040503050700149bbeb60e9597b3023c9a07dd050300890405071a0016010109080104050600040504000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block30 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨83,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 138 0x60a0108720106002ee2b3b1219bd6870237ce09a00f0006420102000305000003050aa7bb970c978bdd0232ad098e1500063a01000019e8cf812f90d09b020186e70fa9050300891792e9bd1c88daff027da60ef405030089040515d5fce3079cd4a10276f00eda0503008938000a060103050305040506001501011518010405020300140101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block31 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨83,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block30 (.nil))
      17 164 0x305040504052288e1d4ab17e2c3a99907f696b8b30302a7ef14ab1b000668010666010578019f96f7dca5ef3587d2c9b7a5020e9b04bd050300890405071800054c01030501d001c800820405060b00073601040502c8e38d3c9db8af0215f405e70503008905b89ae8cf069c8fc0c506bdb6b3970301f0fc13a1050300892c000606010000000003050700040501010c000812010806010104008104001b0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block32 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨83,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block31 (.nil))
      14 321 0x21f4f2a7198edb9d0259970aba0d000e6e017ecfa3bb01879fbbe902239106c80e0005018501f39dd28302d8db988172f3ddab030180e90cc80503008916a1bafdc913eae18ca306cea0aee1030382bc15e22c00146d011092c095228bf1ef0252cf0aa00d000e6d0157d7e6f14dcaeafb0220c606b80d00055201fbea91c9059fa9cdc303c5bbd3810377ab0ca90503008902f4ab9cdb0db186c1a904bb8295e30302e68215ad2c00146d0125d3a4eb0cc6b6f9024dd60a88050300890405021400054e0104053697fecf1287ffc5021ecc06a805030089058ab5bef701d8e794fd04a58c9cff0370980c8c0503008901f1d3eae519bab6e8b721a882bcfd0302d0ca14fa4000133501050601060003050405040509efb8e5990fda8b84931e87f3f0f10302bd9014d90503008900000000250006040103050200110101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block33 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨83,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block32 (.nil))
      14 248 0x21fc81d922f9d29f02238906900503008903050714000701c0010601be0104051bdfa4b2dd53e0a69e9f66b5fc97b50301a0b00d991700061b010387f38df70db7c991dd1da788cadf0303e19016ed1500146e0105cdd0d301ef9af1025da80af305030089040502140009530105bfb18757c3a8ad02289b06eb05030089029ff8deef5ffdcaa501ebc29cb7030193ba0d8d050300890983f3cd0cb7f9b3cf10c7cb9ea50303bab016d83d0014470104050200063b01040501d5f18ab1018ffdd0fb020187de0cd30503008915e7dde0b3208cba8fd10ad9be859b0303979c15f50503008900000000330006040103050200110101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block34 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨83,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block33 (.nil))
      22 257 0x6ea9ad29f0597c7dbb5022ffd0bb30f0008019e01020003050400060281013f85a0b31581e091022fef07940503008903af95890483f0c30201afc30dda0504008916d3fffe9120b0c5c49b0ae5c1ec8903048ecb17de050300893c00060101060401030502000601930155c8a2a573d0a5b70232c30798050300891289b791198a8db3020590ef19f61f00073601050702000519010286888d810295f2fd9b0228cb06ef0f000a43014af692abdd18fcdbb99f0223ba06cc0f0006150103a8c9a9d71bfe99e69d0220ec06bb0f0006150118c79485e9248b8781a3021ef006ac05030089000004050700010200811d0021010105040104050600000000000800
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block35 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨83,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block34 (.nil))
      18 160 0xddd90df04c9daf50247c407f90d0006018b0101fce5fbf68db754a1fed284bd020ab302f205030089160005018d01081201053201060002000718010714010a0e0104050203000504010301000555010a47010491f8d504a4e78704ab8bed0301ac920ec30503008910f2c0ab9f1ebadafdf50a93c8ffa7030484b81995050300890000000033000c0601000000000305040507000405060d00120101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block36 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨83,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block35 (.nil))
      16 251 0x601cc0101cf02010005000701f80101c902051a134b2a180e220d2330461a181801100501c70256685502451b2e018804050a0501c5020500006e829d0b9dd7d3024fbb098237000679011da3facadbcf09e1a8ee9ec5020dd403a40503008915000b01a0010504010405070300064f0182010006500104053389cced118399cf022bcb089805030089048da3a504a39ff704aac9bd03019fe90fd70503008922a2ceeecf24a08abf8518bfd0f7b70303dfbb1b953e00063801000002000a0601030502000631017bafa501d7aaeb0255e7089d0503008912d3e0cb0fdfb3850208dbbc1dd50503008900230005040104050603000c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block37 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block36 (.nil))
      19 115 0x30504050405070019afa6df2f94c7fd021d8f04e50503008901a8e1f0c7d09f08d6bec7e3f9b50203ee01df2c00063b010601000657010d0601030507000305070004050a00061f0112a8ddfce70cd681ac8d021193049802cb05030089040502000405061c001c0101090401040504000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block38 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block4 (.cons fangRankNineRaisedNeitherAt11At13component_65Block3 (.nil)))
      20 133 0x7a90d0eadcb728daf0a3c9bd020ca003861100053401053c010582becd01d694ef04c0f4cd0357af08a605030089000017afa3878186dd1fa99888e5f29f020bca03822a0006310106000000000500060c0107040103050700040500000fc7cde7b50db2b4baf70233b907a003de0503008904050220001c01010904010405040000000600
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block39 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 353 0x4d7aacbc101c7e3c3eb0201c1cb0d8910000502aa0105020004050206000504010305070002ccb28b06e6a6d9022cf806d611000601ae0104050405020000000287acb4e90393b9e8a3026b940aa717000501a801f686a9d502cfb0fdc7020af18e25960503008913000a02800103b2c7a50b9082b70dd9ebbd0326e106a61100055e0183b1d10980bb9b06ffe989036d9f0ac9050300890ba69e96a70c89b1b28d048390bbaf035cb809dc2800055d01e9cdeefb03f5f3bfa90209b1d823880f000c5d010db7b28504bd90d7239fbda5036ec60af00503008903050700040502fce8f702b6e8fd025fb80a970503008901b9a1e48ad102accad6ee9b0250e109ae0503008905c9b0a19d01ede5b5df020899ee21e105030089550008430135a4a5e3f14aa5abeffb021f910682050300890482fd9bed0489b79ecf01ade7dfc50357e00a8d050300892b00061001040500000000020200810a00190101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block40 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block39 (.nil))
      10 424 0x30506eb9c9b1bdc8f99099edab30341ea079a1300062c0105c7f3bf8b01eda6bfd904b8e3fff3030ea203ad0503008905d4d58f01f1c7850201b9c20c8c2600062b0106faebf90ad0a0d30becdcf103019cfc0b110005130102aea7a6a564e2b7b7020ff8d628900f000a01ae0101adb2cf01e597f5024de607ea05040f000502a0019d92bfff01f0b685d502f2f1e2c70306d7e219fe140008470109eacdd6a6cd0ea6929794ef021ec304f41100054801aacaaaaba30efce3d8a3e10218ee04b60503008932bcd485c32bcda8ecc1448bfcceeb0312ebda2bcf290008350139e59ecf13a1dfc506b5f5970302cfe710a31200053401a994bce125e4adc9cb30f88ba3990301cfa0e70190d7050300891a00083b012788e5ed2bd0b0cf0237d906d00d000670010000040504050d869ab1b30c808cbb91020dbedd24f416000638010000040504000a6301158fc7d1118c9cc719e7bdc50301f7ae0e8d0503008933acbfe361c790810215a0fc2ee50503008900002a0008280101e185c504898cd30201e4fa0dea05030089040502150007040107000405030507000305070b000e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block41 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 234 0x405040502000800054e01800402000901d801054201a3020200052901a204020300053b01e902953064028d182b352808191748170101100000000017000a280193010006280100800305030500000000028d0201000f000504010405020300092b010289040100000305301e039a405601bc013e01bd260a1600052b010700010700810600060101056401e904010000019221274401c0250b01b1016e30010c000000041900052e0101d96e160292020c480b280801c0310c000000018202ae5219210186012f18190a2100070a0103050903001201010001e1020000030501e0040200000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block42 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block41 (.nil))
      11 327 0x30501a90201ba01dc1810019001de0230012f044416030e0501a702030000040500000000019d0201000000002d000a02a201059ddfc90981d2a30247a407e50d000602870102000305029aeab504c5fae70201acb60d8a1200082e0108a4a9a30b88dfe107ebf3cb0301a9fe0c840503008903e1c182c7059b9e8aed0211a1ec2bb026000a01a7010519018fbaaf029187e501e6f6f7035af508bc1000061d01030503abe99a8503b1adbed70190b9ea9d0307e88e1c8b1700083501040510f4c09bb1eb23b4b0a5a5f90be6e5b78cd30321fa059605030089119d9ba8b105df898dbb021682c02f942d0008360171e3cef56089d8a70194a9c48d030388b911cc050300890bcf979c9b289bd99489568beb9c830301f29bc6019cb40503008932000821013fe6f59330bec4c102208cf338f805030089040507000405071900080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block43 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block40 (.nil))
      16 235 0x50190018061720196553b01b901ae4749602c050c11000501d101020100064501e1021a7f0186018101c4064a01a8553703020c0501df02030000030509002864019615027b4f01cc01fc019047020c0000000108008136000a0101053c01c302019b0d01ba210701c22f301d140a0501c10202ab2601a801845250412e4a1107010c0501bf0205000003050000040500000102008100000000018b02174101f6795f085850101818010c05018902035100062a0116f6dae907d29ea31297c3990302c4ef1081050300892594a1d9011bf5c8358c05040089240007010105040104050700000000000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block44 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 146 0x3010005018301067f01030504050000048bd6b304e3bcd10202d7c914c314000a3d0108390104050303000951014dceffcd42ec9fef0263de0bb40503008909f996e70a929ccd0202ab9c13e1050300890000000003052900063a0107c1a09b07fdb1ad0201c5c210ab05030089041300050e01040100070401030507000405070700090801010400810400230101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block45 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 248 0x30510c1f5a305c0d1e1023ca109c40f00081c010405020005f9ace59f0681ffeee0b502129705bc0503008918000601e101067c0112dda0fb1f9d80a90ab4aae30334f309ab1100081901199cf7cf15d39ac5079bde97032f9a0988110008190115e2a68307a0e28102b5cbab032bf008e91100082f0125d1e99d3480d39f020180990f920e0008300120f4bcd919aafaf32596cbd10329d008da11000630010000030508d6dc992cb6e3b30273d90ee111000834010305040506aae99d07bde9df0220ee089b050300890305030504050bccd19d9d07e9ce93df021cc407f5059105030089040502330011130103050200290101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block46 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 281 0x405019197d2dd30b2c69f021ca106a4050300891796e184d53cb6a399c70267ce0c840503008911f0d4eaff12afe9dbb51ef9e8e3a70302b6ec14ec3c00067e010601800106760171e9b6cae7f325f8bceea2d10cd2e9cfb69b030ef804cc05030089041c00050601030507000305029401e3008206b4becf0102859013eb050400890405021d0007330120b193bcdf8d0ae5dbe9caaf02089503c51100053701b994d306879df106a1a0fb0301fd9613de11000c37010305070010c3fccfc2cb05c1a9c596990207b203be0503008905f2b2950493a48705e0ddad0301e5a013b80503008900000305000000001ad9f6b6ef9f08f3a7bcfab50206cc03b20503008901014e00061c01140601010400810400210101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block47 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block46 (.cons fangRankNineRaisedNeitherAt11At13component_65Block45 (.nil)))
      14 394 0xeeda7eb17f897f907fdb2d30334ad0adc050300891500086d0102dfefeabb16a9fc9e96e9020d8c04810503008901a88e828f3884d685029cc0dcd70324f406dd2700055401affdfcb7018fffa9bd03e9f7dcbf030187ac0cf10503008920e8c3a7e50af896b7f703d2dce7fd0303968516a82d0014019f014da7c993049e9fbab10215c8059e0e000601a001070015ccedbf0799cf950cd2ad870336a50aa805030089170006680108aeea85c1cf0eea9fe5ef85020bb403ed0503008902becd92d301f9cde0f101e2cdfafb03209206bc29000554019bdedfdb01899fcac9048ac9d9c30375f00cb30503008904e7f6d7d10e829fd4fb118b82d4890302e1d015bd2c001669012885a9db0dacb8c9024cf10a980d000e69017effb6ff018ca2a7d5021ea506b20503008942c7dca71697f48d026f870ca0050300891d9cff87f51693f7e58713e6a0848d0302cd97159c0503008900000000400006040103010005210103051c9bf3e118bb9b9b0247dd0a8205030089030500000405020004051d00170101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block48 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block47 (.nil))
      14 332 0x378de4a355f090f16090f58b0324ec06a30503008903050700158ed3f50784f1a7025aca0ba026001001f2011cf1c1d131ed939b022dfa07880503008961afbae920babea302019d980dc31f00061b0112e2f8e1bb1f8aede5a916e39cd9c30303f9be17b61500140187011792daf707dbc8fd0ba8baff032fb60b9611000662010305020005600199cab1c70afae7efad020eff0496050300890298fea3ab01d88ac6b94883c293032aa0078105030089568f89f301e89db1d14db4bb9b03019af60db6050300890e9bd5eb991dc8b7bdf309edbd94d10303d0e317a1550014690123b49bc90be6dec3025bbb0ae5050300890405021400074e0104056ff9c2b525a8c0e70226f206e30503008938ab8ced12e3d9cf02018ece0cfc0503008921e0f2a4c7248a96a6ad18b8aa99ef0303abeb16bb0503008900000000420006040103050200110101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block49 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block44 (.nil))
      13 275 0x40503050405000001a7d886d9d702c8fbf4f39d0225d4069a19001401fc0117eaddbb23f6c9e90244b708af0d000501db01a4a98502f5f6a30201cda70ebf0d00061a010405040509d7d1b0b706dcf5e5bd0205c3951af3140006170101edcdc291a54f99ebb0b70210c9c02ecc110008170177adcaef0187ae94a50231dcc050da0f000631010a01890109bf828f9546d5f09587021f9705e30503008912f085a935c5fabb020395ab14ea050300890000032800052501070046c8f5b0ad3cb6d2c88f021c8c05c30503008901040081001a0005040104050700030501a2b0a70101838b0cad0504008905b0fdbbc09b01e5d4bec089021ea005f705030089042a00050c01060401030502000f0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block50 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block49 (.cons fangRankNineRaisedNeitherAt11At13component_65Block48 (.nil)))
      18 297 0x2686b5fc0cd7bcd4024ca807fe0d00082b01072701072301081d010cc592ab13e49fc90240c307c60d00071d010504010305070015fcd39d11989d8f024ea80cb2050300890405021800075001040524dedbe90c9fc9a3022ce107e30f00057d0199b3dec101a1cf9deb02019ed10ef20f00061b0121a799a5c317c280c4a107ebaaec8b0303ecb319e6150008019a010c060106018e01040507000405070000000690c383e30285c181a10228b20bd8050300891d000871010caeb0fcb3169af9f4910210b404af0503008901b29dc7a7029ba1ed8d02bea3a4af032e9f07ab0503008903e49cd08f0495c8b08501b1edbad70301a0f60e864000061b0110dddf9bed11feed96af12b4c794c50303fcd818aa05030089190006010106040103050200150101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block51 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block50 (.nil))
      14 336 0x86a0109cae98da48d11cafec3e3ef020e8d0580050300894db5acf901c598e9d341ddcdf10327df08b20503008902d1b5e99170bccddb02c2b6a7c9030191dc10890503008903bda6def30dc9afd7b104c38ff2bb0303b5951bec58000663010a2c010a01b00104050305040500051a0108bf81a7010496eb19ce05040089000010000606010a018001129283f710e18efd0226de05c30503008901d7e0d1e547f5c5f702749b09c91f00083d0102d3c5db03efbde10202dcd210cb0e00062701040508d19da30109b0f21ee40504008901998affc7bb3383d597e9021c92d635a821000816015fd69eb14fd6f2bb0254b8845cac0e0006270106040103050200084d012fa1aacb37fccbc93af0abf30342ef0892110006250101f7dd9501d3a3e50245e207bf0503008913909edd06b08a9f02078afe1b810503008900000026000504010305070300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block52 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 179 0xa019701038d0200073c01082c01f7040100040005040104050803000f710109d10401040008630105170199040103000c018101028f0200000305028e0402000004050000040504050bfec7b1ab36f0a3b0b90269ab11b0050300891a86c7b1a108d7c2bb8b1bdcb183990302bc811e8c3d00063401000002000a060103050200062d01709ec90169ad098f0504008917fedd9911c3879f020ad9d120ef05030089001f0005040104050703000c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block53 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 192 0x4fd98ef85d59b01d4b2faacc78903a7f4b1c9bd83030cf0038f0503008904050700608eab68a0d1025be508c10504008901f4ccd4b702aed9c2fd024dd607ea0503008944000678015fa2ba92f7eae31fe0e8dbd2cea10acaf89ec69a8b0309b502e01a00063d010700040300070401030507000de0d787b10ba4bd8fbb023ed507f105030089000004cf81c3df2ed6b4ebf5269096b9a703368707b8050300890305668ebdd92284e9f3022f9c079405030089010200814800250101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block54 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 285 0x448ed6978916da9cdd830204a501e60f00080182010af483db729bffa95daed493031ecc04f40503008902aed9c2fd049f9de3ff0219f204c2050300897aa4b901709809b405040089030536000801d50101fa88d086aea10acaf89ec69a8b02039101cb0503008917000571010c06010503050700039fb099bb018abadde90214f104c6140006620107000000209b998b2eeca9d933dcd9f303128204a502d10503008958b9c4fde301adf5c6ffa1020f9f03f9050300890d959ff6ad43ca8fd28f024288089c050300890000000003050700040507000bcdf7cb0be2ade902019f9b0dce0503008904050686b5cf06a6ff9502018b8c0d8705030089030506a5f6eb06dce9f10279910cc90503008901020081018b00350101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block55 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block43 (.cons fangRankNineRaisedNeitherAt11At13component_65Block42 (.cons fangRankNineRaisedNeitherAt11At13component_65Block52 (.cons fangRankNineRaisedNeitherAt11At13component_65Block51 (.nil)))))
      19 208 0x80c0112fb040104000801b4010af30200050e010701b40104e5040104000a01ac0101e502018d1a3001811c042e0a44040a0501e302080232192e01904915523a1e190c0501df0205000007d29ea31297c39915d9a4eb0349b3099f05030089000001e3a7814be2ab025bd008c0050300890cb1b5f30109a7981ed4050400895e00080101051e010a1a01054301030500800405020004050a00052f01090101060e0102a504010000040700050601030502000a1c015d0201000004050700000a0005040104050803000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block56 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block55 (.cons fangRankNineRaisedNeitherAt11At13component_65Block53 (.cons fangRankNineRaisedNeitherAt11At13component_65Block54 (.nil))))
      16 190 0x4e6fd98a38b01ccff888bd90204d101e501a31300063e010405080300054801063401029f020100000dcd91a92490c8a30223e105a7050300890a86f592b2c9910a89c987fd8ddb0204de01f72a0016710103050080040502000405080b00050601066101020001eb02010000040500000405070f00064d01050187cbfbbb02a9fae7e901e1d9d7a3036ba3099905030089000000001ba3f5b6b2bbb312d9b394e2a991020e9b03ac050300890405073700120101090401040504000400
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block57 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 342 0x16f195931a8eecb111f9c1bb0329f906c611000660010184c7e58702a083ccad02769c0aff0f00062e0102bfdcd5c10991f0f1eb0bada2a5f90364840a8f140005019801b4adc5cd01e6e4c1ef020a94ba24bd0f000c690116959fd718a1fbe118fbc58f0377d10ba811000515010507000988ac950382e4870224d306a70503008903ab9df103fe95fb0267a40acb050300890295d39a875cc6b3ad0257b209de3300055f01dc94a2db04c48f95c90208f09323900f000c5f014bfeabf98733bcdccacd0221d906a10503008905ab828b0ac2f8d907f0cef3035efb0ac1050300890786a9f6f49d07cd90df96df02c4b09fdcf50350ad09d53f00053001b2db95f904b6a6e6d3020894d322ef050300891300084f0104050282f483d556a6d6c70257b50a9310000e1d01209abf9f9b43c18b8e89021db8068105030089011400091201010100070801020200810400190101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block58 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block57 (.nil))
      14 211 0x18c9e7d91ca6d6cb1dc5d0f1031780ce3011000501a701092401eacce50101f7e30eb205040b0005310107040107000405030507070007270101907e008205b39dffcf05ed9bc3d90201d1bf0dcc050300890405020004050220000504010305070006bb8f9d04f2fd8f0230d006f905030089030502dc968902e7f383020189870bd42500062b010bc59caf088087e506e980f70373fc0add05030089029f8cb9e304dab79da1020be3ce26d6050300892900061b0164b8edcb21bdcf990239bc07c605030089010800811500170101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block59 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block58 (.nil))
      10 314 0xd99dd8d0bbd93bf0af3d0a5033fd607bf1100062c0103d3a6a1bd04e0dca8bf03adb19c95030ea703be1400052c01f7d299039bdcb30201ba830ccb0d00082e0106c0fc9f0abcfbb50be6a5e70301a9f00bc90503008903e3abaf9301a18ebab10211a0b329df050300892a000801a201030532ac92bb73eee4c901ece5898303549808931400091e01052c9c8a8901959afdb301b89acec103079e8d1b84150008620104a98596bd9d0aee8bccc1df0223e005a7050300893ea6b5c555bcdf973cec9bdd0314b1f72db0270006330161abbfbf20b9959544fbc587030389a311ce050300891dcfa3ccf74d8df3c6fd19d9fbecff0301e0a5a10196c1050300893100083901030538f3abcb2fa3b5d9023ca306f20f000a1a0104050bcfd6d50d8f8fc7020eccd326b3050300890000040518000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block60 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 208 0x4050405020003050a00057201090189010515019d0100064101030502000531018101000601830180010006450101b42402bc018c01823d6c183c3e2e30540b01011015000b0101051901f504010004000504010405020300063601ed0100063601ec01000636010080030505ad02c15d1201b20101c1041301d91300063201040502000d2e01b50100062e01b404020005260103057b029701ba02ed34412e3425250a000012000e1d01b10100061d01b00402000004050908000c01010002a5020000030502a4040200000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block61 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block60 (.nil))
      11 342 0x30501cb02352c0602983102802356028a1c19190c0501c7022c612301ef181f7d02dc06301c020c010e0504000004050000000001bb0201380005010105040103050903000902a7010a02970101e1a59f4b8cb502429a088d05030089030503c8b28304ffe8810201acfc0dcd2000082e0106b3dee50ab8c6f707d195fd03019df10cc2050300890590b8eaa103d897938b021084c42d9026000a01a501051801d0ebf902f38eb37bda910362b208e70f00061c0103050289c4c69301defde6e14aa9f7cb0308baa81d9c160008350104052399cceec0dd19c0b2edcc9f16a2d4eda5b50324df05b10503008901e39680a707d5d1908d0217ea9431872d0008360123ff80c50180a5fc972ae1fedd0303cbce138505030089539c8a93ad5efceb898f41a3acef850302868fe401a2da050300893200081d0138f9b4d70122decf3b9d05040089040507000405071500080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block62 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block59 (.nil))
      15 201 0x3050080040d03ef2803f76641013a18320d0c15000501ac010200000002a5020000030502a4040200000405010700811700060101054d01f3021a0f019f0181621809162a2f60540b020e0501f1026f01990184211a09742b303b190d0c0501ef02050000030501af0203eb18182e770802800360310a0501ad0203000004050000000001a302015000062e010aada28b03b9e0d910e4d9ab0302dfc910d30503008911e487d12599ca8b0202a9bd0fa905030089280009010105040104050700000000000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block63 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 164 0x30501a4c4870172e80c8b0b00056401c2f7b5dffb01c0fd91f5a9021abf05e710000e2f010a76010305040500000486b2ec9ec501ace6a48a970218f405d905030089040500001f00064b0108470105f7d3bb0101d5e010ff050400890e00060601040100050a01030507030005290104050700030531a0ada16a8ae38b024da30af305030089010500811b000606010000000003050700010400810c00250101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block64 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block63 (.nil))
      15 166 0x5989f7b71dd8d2bd0221df0681050300892282d0e70babc5cd0203b6d315d51f0005018e010704010701001360010399cd87b3ad0188c4ad918f0220de0696050300890405000019000c590124f9d9d928d09ab3023bbf08a90503008901f1e3910101b2bd0eb4050400891f000601010628010405070004050700030503050405000006c4869505cbccc70202f3e815ad050300890000240006040103050200130101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block65 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 324 0x4a5b19cf492e505b7aee497d1f703e7f48ed5d6bd030c9104ac1a0005680105070010b8bffff9fd05bdbffffdff02088003d00503008902afffddc903a8efccc303d194f1c10316c6068c2c00054f0195d4dba301dcc6f3e149c2a6cb0301f88c149c13000e500120b9a4cdae990ae8b6ef8fb302079203c30503008903c394dce502c1eebcf70296e1dcfd03149005f5050300890593d599d706c4a3919d0296e185df0301ddb213d142000e018801058e9dfaa7f501da89fe8da70206d103b70503008907a6dad0d5a107eaa9d6c78b0212da05e105030089010500812e000a500108a0c2ab09d486810201c8b212f705030089040502150007340121f9d8e8efc72ac7c08ccce50206a603b1050300890d90f7e388d30fbaea91d2f10211df05d7050300892a000606010000000003050707000908010104008104001b0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block66 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 269 0x12f399db1cdbddc91ffec9c30330bb09ee1100061d01060183011bdcdecd099ef4ef1a98b0a503309009db0503008915000601f3010ed2f1d91190def311fad8d103338b09b7110008190121a6e1850b8cf5d71dcad79d032fbe099611000817010cb595bba908d9dafee3022e9f098c0f00081d010405020019fd88ff08d4add51096ac87032d86098715000630010000030512e3d8ff06a19dd5027d9a0fad1100085a01030504050a99c4db08af95890223c808c61100052c01050305040510bec6af15c7b0a50797e5b7031ef1089d0503008905ac8093079b92f1021e9d08960503008903cad9f1fb04edd0b4c9021cfe089205a3050300890405024300191b0103050200230101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block67 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block65 (.cons fangRankNineRaisedNeitherAt11At13component_65Block66 (.nil)))
      14 297 0x3050aea98fb03ce88a9024dd00ab50f000c1f010405030503051af3bba527da87b702419b09f5130006019601000004050205000d01ff0104050b888d9b32ccf689021eca06c50503008908ef82e301abcbbda10270900cc2050300890fe3d788c91e8b8d9d830a83d9df810302d0b2153900057f01050101095c0102eaee92caca9578fa8698ee8703cfb8c786f2ad03109504e305030089040507003585d5e2e98511d79ccbcdd7020efd04dd0503008903050700030502aa01ef008203eaa3d901029acb14d2050400890405020003055600064c010b8bb58df4cf1e8693db92ed0208eb03d80503008901e8d0dfff4dc5cad519ecc3c70318f406980503008906a395edf5028bdccfa7058da5b88d030291fe14c4050300890000000003054a00150101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block68 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block67 (.nil))
      13 347 0x17a381971a81f0dd1af6eb9f032ad30af711000c018b010eb8c5a7a5bb1aa3a3a5e7c1020d90048b050300893095fc8b018fedbbd902afc68df303258006ee0503008905a3ddde9301e19f9fb10496bba7bb030187d80d920503008907f38492991bbaf1caf30993d0c3d10303978816e25a0010018a01050180018effe913fecfa306d4efe1032cc70add050300891400086d010ca0fd84c9a1048aff81c38b020cac04810503008902b6baf1b567bea5e701a792e2cd0322e506de0503008903c7b0cced04f4cfafcf03bffa85c5037fc80cf30503008922e5f18fc70bccd0afed1cd8e0aa8f0302fed816ac590014660110e5afe51385d7ef02539a0acd0d00052c0105020200054701040553c099a91beadde30220e306d30503008976efa3c1798495eb0278980cdf05030089048aaae8830de386afe104cbd7bacb0302e8c8168905030089000000004100060401030502000f0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block69 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block68 (.nil))
      11 342 0xaf18199c7f10bd1d6e0b5fb0221fd0bcf11000c01f1010ed3cfc1e90e84c2cabb020fb204ac0503008901b1c6db9d029dd4d7df02c1d9abf5032bb207a50503008954eabf9503b3a9c78704a893f4ad03019f8e0dfc050300890aa29fbf18eda6a4d5218ea7d1870303ddac18995700066b0110690114b7dce906e7f4a30253cc0b9d0d0005019e0105020200086901055fe2dc8348aeef81022a8b07850503008969e38ccb23a1849902019aaa0dbf0503008919e8e1978121b7bba1eb0b92beb5f90303cf8017af39001401870106f587ecdd0ad6b2f09f02288d0b93050300891300086c0104a7daafdd0bafcec1cf020e9604950503008902d2a48d9901ebdaa8b301c9c1dc910327f906ff0503008904a59bf0b101b789a5bb03f6fb85e9030192bc0db30503008907fbd1cd9302d3f0c4b171a5c1bb0303b7b5179b05030089000000006000060401030502000b0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block70 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block69 (.nil))
      13 256 0x5c6e8dbeda50996b2bbe4b70218860c94050300891500086c0119e1cd8d83d508cb99d9d6c7020fa504c50503008968f4bcc101f284beeb029fdf94f9032b8d07d00503008904a2fbb39904aabda6b301b8e9e29103019e850ece4100054e01a88ea1eb018dafb5f90ce487f4b30303da9119a81400100186010801840155bdc9a83ea1fbcc0bcde6ee0fc8bef3238bd5eb4a9283db0627f006c405030089030507000305042800075301040502000000040565b7ab874782a3ad022c8307ac150005130187cda2ef7089b0e50201a1b80e890503008901b8b1e1ed3dbba0cf14beb5c50303e4a818af050300892900060101060401030502000d0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block71 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block70 (.cons fangRankNineRaisedNeitherAt11At13component_65Block64 (.nil)))
      15 277 0x1b7e2e707d8fb8e0245ea07ed0503008904050214000504010305070300064f018203050000040502080005600147e489af36d4f6e50227dc088b0503008922abbe970bb994dd020191d10fbf1f00057001b2bcb5c519fad9d6d721bdb8e1dd0303b4f41aeb1400066d01080e01083001062801040507000405070700054f0103050403000501950107afdbdf010491e817a405040c00087d0106790105b4c08d0edfadaf024a8708da05030089030501d7e894b702a4faa9ad0201de970f8a23000834010405040502d4cfa6b107ade6b7bb0205fda51bfe140006180101d583ae939301ece9a5c6b10211f7ef30bc120008160171baa2b955cdc9930235e7cf53fa050300890000000003051800110101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block72 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 299 0xbecc0b10fa2fabb10b58de90378c0188c1100065101030508a20598008244e8839f669a99b52288dde70321a908dd05030089468bd980c717aec8aaed01acc1f481cf037a9610dc050300891793a18cd520c5d0c98717a1bdd08d0302eec41c4a000766010e2c01081e010305040300051a0107d2ec810103dbe21ad205040089000010000c0601062c0114e4e5c110eb9a9b02298d05e0050300890388fda7d3069a9fe5f1027ba909fb20000c77012ba89cf90eb889d30202f9a611a00e000833010405040504ab9e8faf06b39bc7e5020a93cc2082140006170109d6d1968d01a98586c7af021ebae437bb1100082a0112b2b2ef0690e6a50201a09c0b9f0503008933f795bea72cf880e88d025bb0ae608805030089000000002a0006040103050200070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block73 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block72 (.cons fangRankNineRaisedNeitherAt11At13component_65Block71 (.nil)))
      13 240 0x4000611010cf502000508010cf404020000060008550102ab020000030502aa040200001ce6fda365c1ff0e80ddd20b85f0f51390f58d23a6fdbd0646f009ce290007570182a9cd568def02639408ec0503008916baf8e70103add912b40504008903051f000b0101050401040507001695acb1079385b707c193bd0fdec38627dab5d51feb949206438a08bc21000625010296d5b702dea5f9024bc007e50503008928af8fb329ce89d90207d5c41c8d0503008900000026000921011690c5c035dd8d9e0252cb08a705030089040502000405021800050401060601030507000305070700120101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block74 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block73 (.nil))
      15 160 0x62a01059f0200053101059e04020005000b350104e304010005000504010405080000000007000a4c018b0200000305038a04020a000a680106330102f50401bf020100030501ba04030000000037adc4af01cedb85f50201d5e81fa805030089040502280009060103050200062e0101ef8d9301fdf4e502728209be0503008915da9d85010bca9a22990504008900200005040104050703000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block75 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],355,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 189 0x808010305008004050200040503050900552d01ec01f001842e6008081a000546010f019701d3010005480103d204020000040501d21e01be30028e01240201d60180342319000847011f4b607f058d01cb160230010a0d00134d0102fb020300054a01fa040200006a01920601bc01b9019c0201b401907e0d040118000718013602dc34029b485010018e019707210102010e13000710010e2701030502f7040100000405090002904901934501c00b02e313081900140101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block76 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 198 0x104008102a1020700050e01a004020000040507000675010281020006750163029d021825422a18018f6030305c030101100000005002cf1f12018e5f01924b45010a00000010170198091401f3502029380a34000534010000000300051601090026019c0c29064204af5f5a3402010c001200091e0106008103000a0101051301df0401000004050700050f01cd020000030501cc04020000000d00052c01000002000e1401050601090a0104050305090003050900010700810405091100120101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block77 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block76 (.cons fangRankNineRaisedNeitherAt11At13component_65Block75 (.nil)))
      14 414 0x305008004050200040504050405030512000c03a40104a7020005110104a604020400067c0102e3020300057901e20401b3020100030501b104040000000010abca830b9cdb810fa5f8ab0340be08a705030089030501be81bde0853fab94cad7020f98049a050300890405023f00052f010593ad910a838bdb0bd380c9030199e20cea05030089028aaafadd02d692c39f020fcf862ea026000e019d0102d888f572d8a702a987ed0367af098410000801af0108ab84d701899ffbcd01b49ca39f0308f18e1dfa140008630106f2e18984f30692b2a8e1d1022bf305f10503008928eed9cb2dfcef992fd6f6b3031984cc32a4270006340101a5f285f137a681fb12b7aba90303e2f113c2050300893df3a2bdb914d18bbf9328bfb7d6b1030293b2ce01a6e32e0008740106300159aaf7014a8107d205040a00081a01040510b09ebb0ed9fce90211f6b52ac61000061c0104050000000003050cdfb4c508cfb8970201abac0bd016000628010ad2bb8307cbe8c102019eaa0b960503008905c3b7c7ad01ebe7ed8f0261dca463ac0503008926000f0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block78 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 207 0x4054e8706000531014e8604278705000531012783040400000305030900053c0103050080040502000405020b0007310112b5020005170112b404099d0500053301099a0404000008bd080005450108bc0200064501030500800400080101065601030507870403c9020100030503c30403000003051400051301ff0401000004050000000002cb0d00053b0102ca04020000040509000106008100000000018502028f4966110f080814752820010c0502250005010105040104050800000075020000030574040200001100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block79 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 229 0x2000d6201e302020005018801e204010204080808080810100f010201010408100f20100102020408101e010719011f4122050100030501f1040400000000018ebc8bbb01b0f3f3e97bd6c9a3030191b1208c050300894a000a2d01081f010fa5f2cf17cb8bc50275a911850503008903050405000017000827010c6f0103050f83969d1597dadf0271ec0b84050311000a4e0101fab5ecbf01c1fde08d0202e596138f10000a1e010405040504cb8ca28301c3d9b681021ddf8a3dba0503160008140175d49b8301599d9e6ab905040089000010000a0601030502000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block80 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block78 (.cons fangRankNineRaisedNeitherAt11At13component_65Block77 (.cons fangRankNineRaisedNeitherAt11At13component_65Block79 (.nil))))
      16 161 0x80801082c0124df02000b360107180115f9040b8102010003050afc04030e000a0a010a180107c7040300130189010c04010305008004000a570104b1020005080104b0040300051701051301a3040200054601000000000285020000030502840402000079028e2507019b1b3e4107241a0b0c000000030509000405030509000305040509000034000b17016b020100040005040104050803000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block81 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 248 0x6b7b7c2e3f8ad0292bd96a1a88f03a28fa2e0a285030df7039f1a000b7301bf01cd008209b8a9c7078ca69502aee2870363ab08ed160006130103a6bbe1029da0fb02548708920503008911000601a90156e8ffbdc092a54af1b3fbdaf7b746f49ae5e3eebd030a9802ee1a0006540107000887fdeea7ddad22c4dddebef78f0209b702e705030089041a0008040105070003c4bf92f70196eab0fd0243e8089905030089000024edb4bec93684c9afc33be1d0aac1033abf07de05030089030513f1be908f06d0bfb08502338d07b905030089398d808f8529eef1f6f70dfaa5fcfd032efe07b205030089010200816100270101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block82 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 286 0x5fbe5e0f2cdb701fecccafbc4bd0203b201d30503008917000501c0010b06010305030507000caadadb8d048e9e9eaf0216cd04de15000601df010700000003f7d38fc322db959ac10bc98788eb0313bf04bb0503008903050290aae09506daff8ac702118404a60503008962a4f6d720e1d29d0af5f0df030fd404a20503008902cf9f91fd02d9c6d8bf7397c895030eb5048f02da050300895f000c0182017ae6c2e3a528f7c0f6b70210bf048d050300891f90adc3cb27ccfee9990247bf08c60503008900000000032b0005040107000405020000810000040505d5a5a901f1e1e3020196c30dcb0503008901ef81ef09c4daed02018bb80da90503008905a5bd9d01e1e9df0201838c0d8a05030089040504054600350101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block83 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 196 0x405020700053d0108d10403000509010000790201050008260177020103000621010401000543016f0202fb2302971633223d5f08050200000405081400052f01008003050080060006200102fd022d5747019e02b83f4039470717030c05020000030503051a000601010d040103050900010400810800104e01030506f5028d00820ad8bab907c1d6bb0ab3cdb90379fc09e7190006210101a3e29501679a09830504008916e8bbb317b3cab1020abddc20c4050300891f000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block84 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block81 (.cons fangRankNineRaisedNeitherAt11At13component_65Block82 (.nil)))
      13 245 0x40504050805000501ac010634010395020100002b8fedb71cfeb1d10226d905c31300055701fb9bd8f4cdc703e1e283e9bbed020590028112001401ce01059ab783edf48f01de92abf9fc850204d201f013000801a701049193f767d5b88955d9d68903218e058e11000512019cf7a9e334a7e3a1021c8204d9050300890191d0d1638c9f0279b509e40503008903052300126d010305008004050200040508000c00051001051401020002b702010000040500000c0006360104050af1eef507ca92cf06bcf3ed03748c09c905030089000008c6e8abbbbcd514cfb0be8499c7020fb103bd050300890405073300120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block85 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block80 (.cons fangRankNineRaisedNeitherAt11At13component_65Block74 (.cons fangRankNineRaisedNeitherAt11At13component_65Block62 (.cons fangRankNineRaisedNeitherAt11At13component_65Block61 (.nil)))))
      21 90 0x100070a010405020300051a01008002000c1e01030503a3040100000409000502010305040504000e3401670201a0303b1558256a02476276010c05020000040507000000650201001e0005040104050803000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block86 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block56 (.cons fangRankNineRaisedNeitherAt11At13component_65Block38 (.cons fangRankNineRaisedNeitherAt11At13component_65Block37 (.cons fangRankNineRaisedNeitherAt11At13component_65Block29 (.cons fangRankNineRaisedNeitherAt11At13component_65Block27 (.cons fangRankNineRaisedNeitherAt11At13component_65Block19 (.cons fangRankNineRaisedNeitherAt11At13component_65Block20 (.nil))))))))
      28 84 0x4050403000d55010305030504051394dbbbeb06b1c993f90226e306a605030089030502f89ffdf70121f0068803b3050400892b0011010107080104000405020500050801040504000305060700180101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block87 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 332 0x6deb587e691079088dfa7d307a0cfa792e9033aa806d21700087a014fe0c4fb1acaeca903f1efe0cb031ffd0582120005028d01c6bff49f0188839d8d01b987cbdf03039fdf128e1400060180011d9f8ad70123dd9a3c89050400890000000003bcaff59cb104a5e3869e8704c8f48bf3f9032ad205ed050300892d00051e01d7e8ed99b172cdcf88bb0227bc05df0f000501990105070004050305070002cae587c3c903a5f386e88b0221af05b6050300890305070009fbc6fb0da6cd9109b69f8f03029be810e33400061c01018adfd0968501cdf6c7dcd744d297f49d0312ea04b105030089000004839af906aab987078cede10301e2f90fca050300890bb1d9ff08e4ce890cf4a4eb0301d5f10f9e0503008902cdf68505ee828b01fa80d90301c4d40f900503008904d097988305b8b1a4d10201b5840ece050300890102008176002b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block88 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 202 0x2298d5bd4ba2aebf02458608b40503008913aed7b114b6ceb3020781d61ea71f0006590102c3dd81a1ccef04c3e7de9daaa50206ad02cd050300890305071a0005260148f2f2e101a48292fb0237bb0884050300890fbfcdfb0105d18b1cfc05041e00083f0101c6bdccf54294c4a70230ba07da0e0006130164c0d9af21c09de5022cf207c70d0006140101d7dc81f947f480d3022a9a07b505030089000004050700040503050305040529b0e7fe830de5cdaa81021e9b06e8050300890102008137002f0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block89 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩],101,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block88 (.nil))
      41 431 0x43e5e0ebdf02d7f5b99ae505f5a3c4f6d7030e9b03b016000818011f8a9dafb701e98cb8fd9d020d9403a81000081f0103050305070008b4aadcd3af10b7f883e4c5020b8f03160007320107000aa7b0a503b7e5b7025ecd09d80f00061d0104050700000009f6bfab13a3aef926ae98d30351cd09911700060195010da3b9ab0ff3c1d70247a508e6050300892ba4aad11ff2a1912dc7dbc70341c608de22000501820184b6c201ac9296023cac08b70503008930b393c3109186c105b0aceb0339a208b0050300891bd280fb25adbbfb36a2fc95188fc5b4128bd4870683f1ad063586089c050300890f828ca92df68ea723e289ef0331f008880503008914e3dc8b14f2fad1022eff07fc680007460182b5d2fd0190e2abc5022beb07ea050300890405030527d2c6faab458d87b3b90224ea07b925000569018a8196e3952e80b2a18701b8defbbfad0323da07b405030089030501b7c5c984c301ebea809dc14ece8089eb0320aa07a6310005190188b1a3a4f75890b6b6fd79f898c7ff031ced078b0503008902a1e2d3c58b60cbc6c1d901e3e6c9a5f3031ae906f2050300890101008136004f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block90 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block87 (.nil))
      16 137 0x819016b020100040005040104050803000543010608010200030500800407000525010e710102df020000030502de04020000040e00050201030502000b010105040104050700000043fab8a901a2afaa930225af05b7050300892d90cff50f85c5a74aefe2e50303e5ef13ca0503008900002ddbf8cd0129e0cb40f8050400893e000d0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block91 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 226 0x543010502c3019c090e02be062b652d0c0199070c12000d019601730201170223187819774849472424010e050200140005040104050800040006110104ff0200062701fe0100061f010080030500800600060101051501bd010005080103bc040300051b01060e01030502810401000004050000000001e9020000030501e80402001a00080c0105060104050305090003050405090b000501010c48016702015d01e70838020f2f28090a0565020300000bb4daa908e5ce970cf4cfc50303febc14880503008923db809b33e9aba9022bef9a42c8050300893c000b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block92 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block91 (.nil))
      14 170 0x1189020005018b011188040204000801ae010a5401064a01059b0401000017e1deb31bf0dfe109a5cacb0347f40bcb17000613011fcfdcad5ab0cacf02599b0ad405030089000003b6fccd0f8edae70201b9f10ce7050300892500060601030502000f01010b2f01040502000edb02000003050eda040200000405040501c503af01b6583a0c01807c13260a00000027000816017f020100000405080000007d02010e00070101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block93 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 287 0x40504050600053701910201000400075001018f02271b1c5949234a460c1816030c05018b0203150006390104050405030506000a3b0101810220307e018a06241b0b44034724264648420403120502001a00050401040508000000060008040103050080040005010107540106b10401000003057f02d03941102d181804bd63301500053601051301dd0100061301dc0402000004050000000002b1020000030502b0040200004417111f0188311f0b02dd1f29010c270005080103050903000d5e0173022938350c7c1a0d2348782f020c057102030000079cc7930cb1cd990490c4b30304a8b714f00503008927c0e0b1358ba0db0203d3b8139a0503008901d697a0cd04f6a1e8af022fbcdd459f0503008951000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block94 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block93 (.nil))
      14 197 0x80a0104050200087c010887040100000107008101b902562a4e417501ab01835548010a0501b50201a76e6a1721434401cf091b25090c0501b30205000003050900120101c86c02039c01846402010a00470016018501019b0218032f0b3b192f260e1414050c05019702031500085a0108500110c5020000030510c40402000003a0c9838d018aedd6af02d5d89085033ad50c8621000613011493e3b706dbf6bd0252b20b8b0503008900000794839b0105a398178a0504008903052300150101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block95 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block94 (.cons fangRankNineRaisedNeitherAt11At13component_65Block92 (.cons fangRankNineRaisedNeitherAt11At13component_65Block90 (.cons fangRankNineRaisedNeitherAt11At13component_65Block89 (.nil)))))
      20 303 0x12e99fbbb40ca7a3abe205e5a79c9003a0fe87e901b9a9e784018affada32eaab9e1071af00489050300891ee9ceccbb37acdbbe9928fea9e78b0317d203f5050300890195fbda9512b5e5bde70691f794cd0314fe03e80258000561010501010501f20103050000040502000405080b00070101051301ff040100000500063b0103dd020000030503dc0402000004c8a0ad01c2e08f024dc30ba61a0006660104eadba7bfcf01ce9eb7eac50215bb048e1100072a010d720102ddf798d5e702eebde0c0fd7a94caeaff0313b803eb05030089040507001a83a7ac1fd580b30fc2b49223b6918d11b2fcbf128394ce0659930aba3b000614010191dda29730c9e0dd025da009cf0503008900000ef29c830103fc91148305040089030524001d010109080104050600040504000800
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block96 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 306 0x40504ebd2850b8de0d70d99909d0366d30b9c050300890ca6fac6d30984a9c4f107f8e3eefb0356ee0aa90503008905a2c09fb703de99cfbd0208e997259b3f000e4b0105b1cdcf06ddbac50c8eaa97035f8c0b80050300890ed3b4deb904f191ca9301d0b0c3b10350bb0a8f050300890280c99be502d2f1f8f70208968724bf3d000648010801980101e1f0f105daeefb0c92e2a90359b30ae6110005150182b892d9870280acd0e8ad024bd209f70503008901879b85db02aab7f1c90207d7b523e824000e30010394cbd50186eec702549d0ad505030089040502acb0ada764908f8d02079ec923b105030089260008400103050405040503a1b086d50585ede1c70206e0ba22e2050300891a00050101050401040507000305010500810000040500000104008114001f0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block97 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block96 (.nil))
      13 482 0x5b7d89101e7f2db0233f307a40d0006580102a09b8d04c7e0af020192a30c9e0e00062d014798c78b04abb197d905cce487f3037be20ba00503008905a4a4808f03dee5c585020cc98528ca27000a01a60148c28fb75e909abd023dab07f60d00073901ae019500825cd68edd439e80ff0205a2e11aa313000875010bf4d6d597eb1088b3e587f905adbbf782d303209d05df1700067401019f018f008208c3e0af949b0bb890bb94890201acef0da6050300890405020004050200000046ef9099018bf681b301a2f8a7910302e2c41386050300890c9cbed5c3169fbdccc10201a3b5c70192a850000c01ff0115b5cd8118828aef18f0f4e9030194820ccb1200052a0105070003050700040503849189017fe50be30504008903d5ea8e8d02dbd68daf026c910aeb050300890384acaea902fee8a9e3020afddf2789390006600107680105008103000654010281c3ed0691b1cf0229d806fb0503008908e5f29307a6f7b10275c00bd9050400890ca38a8eff08d1989bd502f0b2dec70363b60ae13600054401ddf9b9f304efb0f2d1020a8cc426e40f000a43010105008100000000040501e8cdcd016c950ba505040089048b92cde102fe87c6cb025bc30ab20503008902c1ae9aed6b8fb3cf0209a5e825bb050300893d00170101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block98 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block97 (.nil))
      16 303 0xcf8dfa518b6a98f129992b10302cb9b10a90503008957d6f08d011cbbaa369220000501dd0109460106e4b1ad02a1bb8f0202b2c810810e000728010504010601f201091e01f9f38909b9f38b0202839b0f900d000501b201050202000504010301000501ca01030503f997a3059089e102019d990cfc1000082e010bc4a8c507ffe1970afcc7dd03018fbe0bf70503008901aeee858104b582b6ab020ec9ac2b8226001078010200040510acf6f329e5ceb102068e9f1bed12000856010683b888dee50998b0a4dcf70225ae068b0503008912d4feed01119cc02ee205040089000010ad92d779e0829d019cf0fcdf03039b8114980503008904e7f4da8d01cda6f3af0201bdb9c7019b8e050300895200081b010305040507000600060a01010400810405060700140101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block99 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 124 0xa018101020100050e0108cf040300053401000000000305040505ae01b46a01bc019b03875c6c26010a18000d01010844017b0201000400050401040506000000770201000002efd0dd10cbfed71595b8d50303b2ff12c3050300891fcbf7ff29e6efc50225b0f93db9050300893300070101050401040507000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block100 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 268 0xa1201008004050700000008000a7901229904119b0201000305118c04030000040504050000000001890201001d000508010b01e2010745010181040100000305029bbecb01018afa0f910504008921a29f977fb1dbdd0275ca0df62300056001f7ecc5ab01d2ceecb9020bf8c732990f0006280108260103050200084001040563e1eff121a0cffb0209f08520c005031200085401030505be01d200820405020003e694e70a81a9cd0202d0b610ba1a00064901020100052d0176f9889d27d382df0181c1fcf50305bfce17c80503008912a3a2a1e50102c4a99d01b4fe05040089280008240128eb98951bb7df97025da008c90503008904050600040507000405061c00080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block101 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,2,true⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 305 0x1c91f5896a9288f30250a909d5050300890595b8b50102dc8a14900504008903050000000003050405070079968dbd28b284bf02469609a3050300890bee97e108e5aad7020790a421b94a0006490101a2decbaf369fc3e5024181098c0503008909e0a293010299da12f805040089000000001193cab905dbee93023d8e08f6050300890dc8f9b90e99c3ab02069ac1209905030089000004050700040503050305040554a39b8b10fdb6b8d9022be0089a63000650011eeab3bcdd2ceaeafc9f0227cf088a05030089028081c5a925a68de5e30223ad07ec050300892ae58adc950ea1d8f4870220ee07d10503008904052ad5f7cbef228c8ab8a5021f9607c40503008903050405010254001240011a30010d8fc0a70e86b0a50205bab31fa005030089010400811600190101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block102 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 167 0x30503e502ca060008200108018501030100050601040507000305038902bb00820405060f00052b0103050303000502010405099cd8c4eb0389c896f901839887d30301a5cb138817000c3e012ae2a0e3bc872be58bca89ed02089e04a205030089040506000405040501d9de87850782a6e1d702abb7cb9d03019bb812ee050300890000000003053c00060e01030503050400060a0104050600010400810800350101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block103 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block102 (.nil))
      16 297 0x4054b9abfb543bda5e7021ee806f10f000501f701c08cd0ed01ead9c5cf4e9decc50370ff0d9805030089168ff2f1e707affbd0cd1ba4c48aaf0302d2ff16eb2b000640010c01920101aae5ddfc84977e93c8b1d7dd020f8204ea12000801de01040504c7a3c105f287eb049395f90302b2fb16bf14000554010c6a01f591ff06a2f6d5020291f615ec050400890012000b4c0150adf4ab1ae4d1b902179206b40d0005018701a59997d9018cb387f305ba89d2d10301fecf159f14000a4b01084701049902d700820405060900093701040504eeccd101cfc49b0215fa06a90503008905f2f48cbb01fbd1aee953f0baa30301f1c814fc0503008900002d00060401030500000296c89cd0e8cf029eaeefe797c50208f8048a050300890305071e001a0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block104 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 161 0x3050bd70afb06000610010650010dd90ae60082060008250110e60abe0082060007170180aff701808ffd0237e70a9a05030089100006018301061d0105dbe1f5098ba9a70237df0a8905030089030500140007080106000305030504070005020103050ae2a6bbc5088ce3ac9702269b0994110006150102c2bba88b05b9a5a0d90223ef09870503008904050416001f24010405020003050600230101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block105 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block103 (.cons fangRankNineRaisedNeitherAt11At13component_65Block104 (.nil)))
      16 224 0x4050200076201cd83cd8b0195e0a3d90273ae0e960e00056201a1c29da1199fdbcecb14ea96d1f90302da8c18c714000e62010a5c0104050200051a01057401030504050605000c010105600101f6e2fac101faf28feb0275d90df605030089019bf59a83199deccdc1219ebf89ab0302e18c18902800065f01085d0108570161e498a3a7018ed3c9af8d02148005a805030089040507000405030507000305040508a4e39301bcebd6b10274c60da0050300891cfe8c82d91689d1b8d313e2e8cad10302ddd216fa0503008900000000510006040103050200150101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block106 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block105 (.nil))
      14 257 0x1c87d48d139bf2df0279ab15be0d000c01ca012fd8abd30ff2e3f1021e9807e4050300895da1d9dadb1f8b9df3c9026edb0ef42000055f019af8e8f117bdf5dadb20d3ece3890302cc9119e91400145f010a5101086b011be893b92be7eb93021efb07d1050300895ab1a1d4d165f487e09b0271c60ecf050300892190a5ffb323efa7c4d10bfab7ec9b0302d4d219a93900186d0106b1fee117b5b1db020189f214d705030089040502000000040515f3f2874f80d3ad021fb207bf050300894ec3bdef1a96bfa508dceab703738c0eac050300891d95a3fe8d22c6a6eeef0bc28cfaa50302d9a618ed05030089000000005d000a0601030502000d0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block107 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block106 (.nil))
      17 201 0x40500000405040534e39cf901cbd5e9d303b8868df103028be31c941c0018018d0118828aef18f0f4e90231ab07a2050300890305071400087801cc03c2008204050608000b5801074a019bc6c7d103abf7a39b02618f16b2050300890405021500053f012ce2a3ff4c90fed5021bba088e05030089018afac8f501f9ebf1a753a3fb8d0302ae851af5050300892900143901040500000305040504051c9496ed8b15e6aab1b9208bfeaad30302c8f419ff050300890000000027000a060103050200130101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block108 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block107 (.cons fangRankNineRaisedNeitherAt11At13component_65Block101 (.nil)))
      19 213 0x54e0c59702de81acdd022fca09b605030089000008d8a3a897e702f2e18db2cd0214ca0488050300892900065c01121c010a0a010305070300070e0106019e010201000504010301000a018401820405060003050700060801066f01030504050705000772015d88d6b54ba0e6e70263ff0a8e0503008905f0edcf06e69cd10203b1a915871f00061c010000000030ccd8bcf99701b3cdd9faa4dd02099903910503008903050700029ee884d4d69f03c4f5f7fbe9b50208a503800503008904050738000a01010504010405060300140101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block109 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block99 (.cons fangRankNineRaisedNeitherAt11At13component_65Block98 (.cons fangRankNineRaisedNeitherAt11At13component_65Block100 (.nil))))
      14 310 0x305008004050709000702b30101950201000500050401040508030005570102c0adef04d4bbe5023bdf08ab050300890305038ffcd304ed80f10201969d0e802100082d0105dda1950a9bdd8703b3f4ad03018ebc0cf00503008901d3c4f89146c1d2db020ebc972eb725000c019301040565fbe967f8e3026895090c00071c01030507ac01b6008220c4d4a353c494a10208f9ed1e881600085e013fdcb7b5159ee7e7078aa2cd0336dd06c91100051201aabb850a988bd70202a5c80f9c050300890405020000004ccce9c7018deac9ed69b6d6cf0304da8715e50503008905a9c4d7dd0aee95f59f020295c1d001a7b5050300894400083901030509cdb5b1118393cb0203fdb714860503008902cc9ad0ed02b0a189af0233ded648a40503008900290005040104050603000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block110 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 364 0x3050305030504050a000802bd0105c50200064d01090001080400071501ab020200053401aa04020000010600810000000001910205032a1701b91e112e01a524080808010e050223000902a601075b01018b0401000004050796b69d07b1dcdf02bb9ef5030187da0fc11a000501e401ccc9f8a903bb92a2e30272e90ea20504008903fdf2dcbf03a7aab995020bd4e133b922000c01a101040504050405020700070195010ab601e800820cacb6cd28bae3cf0209e9c321a814000a7301299bd5db53d8dcc961ed89c3033ea207a405030089030502d401c300820fabffd2b88b16a78b9d82d90202ce8010ee05030089040502000405023a0005330157b6f0e90191b8cca301a4e3eae10305e39e18930503008908f9fccab302fdfeee910202d4df9501b9c1050300892e000839010305139299ff2283b6f50204f1c1169b0503008902a2a8d7a303e3e8cfa1023fc3d2508d050300890029000504010405060300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block111 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block110 (.nil))
      15 184 0xc350107dbe8b2c502c9a2e6970244cc0ce905030089000003e1e8dd068bf0ab0201b6920fb5050300890305290005520105180109760109018601074801c7020c02880b5e018d09500201820d0a0501c50266028a4b01019c327f270805042100053c01074801060100054801030501b70405000534010000040504050000000001ab022f2001bc7f2401f42c27212e170102010e050200210005040104050600000001a30201000b0005040104050803000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block112 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 351 0x305040008480114ab0200052b0114aa0402000002b23b0c4a018f496f4401d801a410250c00001900061b010601dd01cf020200051a01ce0402000004050900010700810d00050101081401ab040103000902960107560101a304010000040510fa90db628bd5c9026ccb1091050300890698fcc8cd0288a9c2ef025bf10eec2800057401e6a3e1e903ca9090a30209aabe35c30f000c01950104050405040502070007018b0113830287008269fba4eb6c8184b90209baef22d414000a67012280bda5ed078ab088b8cf10ac9ac095c50339eb07c90503008912aad4bd17cce1bf0202b69c11c5050300890405022f00053201019aade0af6dcd88e55ed7c0f70305cb85198f050300890b97abbdd515f38cc4c70202c9cbcb01c0fe290005310109390103050c98f2d91fdaff930205a4f6178e050300894bcbc8a5039c9ef4f70244dfff53aa050300890028000504010405060300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block113 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block112 (.nil))
      15 176 0xc350107d19aacf30faab0ebd10234f00dab05030089000003effc970afbeef50201a78c10840503008927000606010301000518010950010501010b3401fb0100061b01fa04020300082d01080100082901e3020000030501e204020a0008060104050000000001cf0201000b0005040104050600000001c502572e510f181008021744036030240a010101120501c1024028019e200b540d7c01070a0504002f0005040104050803000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block114 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block111 (.cons fangRankNineRaisedNeitherAt11At13component_65Block109 (.cons fangRankNineRaisedNeitherAt11At13component_65Block108 (.nil))))
      17 171 0xc0180010ba4d28a8929b4f8fcc7021ebd04f9050300891300064f0106010009410102010005510132b70401000002d8faadef72fe8fa50229fb0ad914000650012ea8dc9dff2588d2e483021b8404cf0503008913000b590105040104050703000849018201000606010305020006380123d7e2e70bf2cbcd025fe80bc905030089000009bfc4810880b9b70205dfed188c0503008903050000002a000504010405060300160101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block115 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 240 0x3050200082e01052801067a01048404020400052b01061b01c30100052f0103c20200052f010b7701051901d1040200077301082c0102b50200063601b401000636010594dfdcefff08cfdba8f7d5021fa805e51100070196010901a801063b0102850200000305028404020b00061601020001dd02010007000504010405080300077b010000000001bd0201000900050401064f0101b50256181804213b233d341418010c0501b3027f02556301a734290108050400000dc0c2f909bef1870893d5e10305abc1179c05030089148394cd1ad19cbf027fb70a83050300890405064c00180101050401040507000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block116 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 257 0x405040508000007000a280101850201000004050ba1eecf03e0cfc50599ddbf03018fd20ad20503008900002000050199010d01d60155d0a39a86af1cc5b6b3ace502119e03ce1100053001054d0107fd81870ac7b0fd027af409ec05040089000007a0c88ba3d7ed02b5c2d98bf2cf0216f504a0260006420106010005760113d2e084add7788ad18f939d020ccd039705030089150005100105040200050601030507000305070004fda28d178cd8bf0253f4098f150006340104050600000028b582e331caa2a110c3b68b0348b008cd05030089030504f2f3f4ed0daddee8af023f9d08a40498050300890405023500070b010105008104001d0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block117 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨59,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block116 (.nil))
      19 134 0x40504050400073601054e0107000df3a5c304d18cc10228fc05d705030089058dd6f3c3c8cf05f19ffaa681c50207d102ba26000c5a01040100110601030503050700040504050a0006360109ebc194df03a3eb86f502189004fc02f31100061b0102000887e58abcef05b5c6bce9a50204bf029201d4050300890405061c00220101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block118 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 156 0x300060e01ad020100000500082b010295020104000722018202bdd590e18cf703fe91c99ad2fd02088902ea14000a6b01061001072201ed0201000400050a0102000405080000000405000001b1020100001200063d0101a90201000004050388f1950182fb8704a596d5030181f10bad05030089000000002bb7da9095e50ebd9e85b1f7021eb904f3050300890405063a00160101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block119 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block118 (.cons fangRankNineRaisedNeitherAt11At13component_65Block117 (.nil)))
      22 222 0x52cdac90bfe2fd1bc4b9b095a0ff0201825d511300062b0102000305040005040105210104050700040507000e87b3b9950ffa96e6f30223ff04c317000622010700030506fe06a500820a000601840101dbabe5feb7cb0208b102dc0c00077d010901990106310101bf020104000601890102000405080500057f0100000197022b18242601b702a301e40803020a050200001700094001030504f30382008202fe9efb08f2baf90aeec4a3030193fe0af4050300890000000007bba3b3e4a302beb6bbf6e1021c9104db050300890405063a0022010100040504000500
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block120 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block95 (.cons fangRankNineRaisedNeitherAt11At13component_65Block86 (.cons fangRankNineRaisedNeitherAt11At13component_65Block85 (.cons fangRankNineRaisedNeitherAt11At13component_65Block84 (.cons fangRankNineRaisedNeitherAt11At13component_65Block83 (.nil))))))
      25 208 0x4dd0908aa8953fb89ff193870203b601b07f12000624010301000724010305060016cfaff992953e90c2cec587020294018e7016000601870104050603000701a30106001b9ef59b9fbd098aa7898abf0205d301f401a70503008904050000030532ff04012300077501080000000400064f0107630197020100000ffcf8a305a9d2e101e39bcb0328d405d51600052601abe8a3f503dccea0a70222b3059a050300890eeaa881e929bcee9da3022ef406a10503008925000606010305020019010109040104050403000c0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block121 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 442 0x29eb0f4c8d904a1a1dfb59b04f7c7add9b1034cc307ec17000837012ac3da85f101aa89eff4830246ea07d8100006018701070004050400051901d4bbde83d1019e8996b9d7023bf1070f000501b8010502fb01bbead0b30292fb80a1022796069e050300895ee6f0b746dbf9a517c9a8b70303fdaa16bd24000656010305040507000000069d87d704efaa890203b7ac159a05040089030501bc019e00820305070025c1c086cb0cc0c08299021dc305d43500056801051ad0c9b9cf1cb7d7dcc513a0fcee970302ffeb14b516000801be0101d8c7a39dc9028be2d9bcc301bb86afadc1031b9205cf050300895291b7a569ceba87239a93ad0302e0f614a22d00065d010486def306f899a9058ddacf0302c4f013c91200051601d591b904acd7ff0784ecad0302b4a913b90503008904b7bdd70788b8f507f8e1ff03029dd01389050300897ec7ead7812a97f8f2ab01f396d093b90314d30598400006150149e4f6f6a53fdba68fb70213bb05900f000617016bd5dad5a34ebff8e0e10212940584039f0503008915000801011a3a010f94e2ff109dbf850202f3e113c00503008900130005080103050700010400810800190101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block122 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 195 0x1f0f3cfdf8c9f50a6c59fd9b50205c702de12000547010501b301030100055801448ec5cb16da979902369c09910d0006150116bf988efd15bbf8a0ff02318c08ff0f00062a012abfe18cb50e95a0aee70228dd08bf0f000664010edcdbf8cf25858fd7c50226d108b10503008903050405030504051b001501011b5b0103b1ccc7f2c6d70190c497fbc29d02058002d205030089041800060401051e010405070009f6ecf8fd099ebec6c70201eafc13820503008900000305071d001a0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block123 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 407 0x18d5bfd3089cbff114cfdefb034cb70c9f050300890000030504a7daab01b7f3b9027ff90be40503008911ccddbd05eef4bf15c1e6890375d20bd93b0005019401ebfbd8058ddacf026ca50ba6050300891be8f0d71ec1858514e4dc8b0366e30b9d050300890bafdc9d07a6abeb0284d8991ad490c10bdbcac40ef8c5fd065f9a0b810503008915c4abeb0796e3f919a6f6af0359c00ae75700056401dcaf93098897f90254aa0a0b000501e3014ebff8e0e102b5c2d7d1ab02068602f402a00503008928d0c8d17efde4ef024ed70abe05030089040503052585f5d30cacd1f102428c09fd0503008957f1edfb01db81ec9b0286dcc0fb03408a09f74f00061a0101b3a9ede303c2f995b1049dbea2cb033a8309e314000645011cf1dca7b3779491fd915ebdeaa1db033090099e050300892bc585fcef33d6a98aa5022eef09940503008920deae9fa90af4e4dfe3748cd7f0a1032dd4098e3f0006150109d5f0f7e32aabcee5a1022aa608f60f00061c015084cefecf5bdafede855fcd8ed397030ccb058303d60503008903051c00510101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block124 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block123 (.cons fangRankNineRaisedNeitherAt11At13component_65Block122 (.nil)))
      26 349 0x18cb8b9a7f701e2de87cc8d03b3b5ebc1cf0319c104c317000817011de28ccdaf09f68499e50217ce04b80f00081e01030502000518019e8996b9d734d8b2939d0213fb04990f0009600186b697dd01d6d883df0241920cfd05030089120008018e01000016f7ead54f969fc7027bf50ba10f000501b101a6e8a70acbd5d5020498fd17b80d000a5d016098eebe80f702a8a6f18db4fd020bb303bf120006410107000181e6d29aa0ff2ba29bb3b5d5020aa203ab140005440105070059aed8c11de4f2eb0263c50ae1050300890bdcc9ef07e8f2890203afad16b422000a540103050405070054e5d59d1ca1f1df0256fb0aa9050300890481bfc10102f8eb15bf05042300082901168ccf9707aeefdd0250c70a900503008908caf5a906e380c70202dd8c158a1f0005170105000000000cf7c2d95ffabfe3024bde09f80503008903c2a0cf058ae4a90202c89814d8050300892800310101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block125 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block121 (.cons fangRankNineRaisedNeitherAt11At13component_65Block124 (.nil)))
      15 411 0x5f8fdfcab9709cbe8c5c6dd021cb205c113000c02ac0110e9e7958108a399e68915e787b4cf098db4c0d60abeb6ad8117def0b2d8198ff29f830c92ebe29b19b3a5e7f20cb69fab8a19fa8cf9d00b22f005923c000801e4012fa0baacbb8d0fe093b9beaf1e92d0a0aba50329f70e81170006130118fdedbb08a9f9e9024f810cf10d0006019d0104e5c4a705c19af10201c3c50fbe050300891200060601030502000f0101071601020001df0201000700050401040508030005740104050000000001b902710e0a400d0e0182241c0a018e48486c2002010212050200210005040106460101b5020005080101b404020000030512ba05d100824babf4cd67accebf70d7c1e50305b5b71a9d200008018f010d9be29504b3f6870273c709c60d000725010d7701079eea9d02b4f8df03cccfe10368d208f3050300890405070005c4e4e8fb03fe8ac38105cdd5abdb0339b206dd050300893cebb8af3bb2e6cd3af5a0d70305ea8b18a143000623010bc9969b0104f7a716a80504008952bd82ed01b7fafaef02408f8350bc050300892100130101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block126 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 244 0x71c01820bdb9a8507e8b7bb0205c3b31ef505030089031400073801082a01054501e90100061301e8040200040007300103c9020005190103c80402000500073a01074401dd0100064401dc040200040005040104050803000519010305040501e202a512290501c101c601d105020a1400050b010405010704000f2501d90100062501d80402000004050900030509000106008111000c610102810200050801028004020000030508e407df00820bdbddaf5291f1b569cecdb70305978e1bfc2000082a0111d3b2c91c9ea2a30206c6ee19dd050300890180f1838501c7b6faf70255999d5ce1050300892600110101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block127 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block125 (.nil))
      18 196 0x624010a9da4b30b9de9d90205f6fb1ddc05030089031300070e01082401092601c50100072601081601b70401030006080104050000000500071401028104010005000504010405080300050d010305040504000b1701ff0100061701fe04020000010700810900065a0101cb020005080101ca0402000003050fb807990082469fb0a93ec48ecb638a81e90305c2a61af1200008290105a3aaff0cf7d7850206879318dd0503008902afa5a5e3658cb7a1024edcfd5995050300892500170101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block128 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨53,2,true⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block127 (.cons fangRankNineRaisedNeitherAt11At13component_65Block126 (.nil)))
      18 240 0x3edae495968714f3cc8787ad0214a807e0130016590112a104010005000701b7010b8102000501bf010b80040200000000588bc38d6bccbdff4afde8bd0303a6ea1f8e05030089000000001091eca51bdde0970201e4d80db730000772010f0193010604010700030504000856010ae3b0f2c70ad0de8aa70abe8ba28708f0fca7a707a3edacc707919ac4a706fec7dc870c8adaecee6ff0f1c005fc8482a70bc08fcbee25a5d0c005e9b19a8705d6deb1e70e01dabf0b940503008904050700040507550009230100000db702000003050db6040200000405040513000e1401030504f504010600170101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block129 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],55,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block120 (.cons fangRankNineRaisedNeitherAt11At13component_65Block119 (.cons fangRankNineRaisedNeitherAt11At13component_65Block115 (.cons fangRankNineRaisedNeitherAt11At13component_65Block114 (.cons fangRankNineRaisedNeitherAt11At13component_65Block113 (.nil))))))
      27 147 0x40503050305070003090005080103050405070004050709000726010522010502b702367f01eb230160604818010c10000f65010305038b040100000405413b01830182011501e701470184060402010e1d000746010901000801010619019b01000619019a0402000400050401040506030005100102870200000305028604020b0011010105040104050400000000000800
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block130 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],197,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 307 0x40502000602b70101b0e8e1b90282e7cb930248e00af90f000501e401ade2efff6ba5a1fad5023dc80a89050300897ecc80f302a7c89ad10206a0a824a921000c430163948f9501f4f585870240f60ad10e00051501fce08ea0c301c2a8edf5c10236f709e40503008901b4d198e704b6f8e7cd0205ca9723a324000c400158bc9e91018db5b4db023cac0aac0503008966f2aa85e7028af2dbaccd02338809c205030089378393bb12abdbe9020597ec22a73400092001074f01038bccb7970183eee7dd020586b9228110000c4f0101d4f2cda301b9f1f9e10239a00a9a050300890a9f8fab0bdcacb90204f5e621ed0504008925000824010305040504050480bec5eb03a89986f90204c7b52192050300891a000618010301000504010700040506000305010400810c00270101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block131 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block130 (.nil))
      15 300 0x30503050405020001d0d9829f45c8abb50259bc0aff16000501ad01ebd3e59301cec6ccb102098b9227d30f000e740141daf8a915f3d2e30203e7e219d60e0008190108818989c4cb02d5d8adec99021d9f06a40503008915000a01cc0103dff3eb019ffbf90262d30bdf050300895edbaebd1fc98fbf0253bc0ae60503008916ccc1990284f385b30208bd9526fa31000c3a010405070300050189010700030503d3a9f1039bcdfb0252ef0b961100054601054899f6db0492e6b1c902078fcd258910000a450104051289918f0c8ac5850483c1d70350ac0b8f0503008958aac8f8f901e6f287bdd30243fe0a9d0503008904eee98ea505caabb9b70206f3eb24f0050300893f000801010e24010305040504000612010105008104050700010800810c000d0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block132 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block131 (.nil))
      10 407 0x5b3baf704a2a3fd022aad07ac0503008905a6a1c906d9d6c30277b00caa0504008905d0c99ecd01f098b4ef0af0cad8a50365810bab0503008901d0efe8e945cff8a3020aa19128f249000a018e0123a8cb810be2eeab02328707fd0d000701dc01e801bf008251c8858b1b9881d90204a6d51abd1300085d0115aeaedced91078fba9ef9db15b3fbed90c903218206be050300891085e8b5010c8ff12cba25000601ab01018083f0bb019efcf6e96f9290a30302eb9a15c0050300890ea6d3b5d50c84ce9cc7020185aee10193b82a000c01cb010405030504df80f9e501caaafdf7026caa0c8c1300082f0109c39dacf30396b4b9d10187bc939b035efb0b900503008902ab8ea7d763da8d9d0209d2c0289127000a7d01568490bf40c3dc95022f8807eb05030089030501d501bb00823bf38ee7010485d919fe050425000650011afda2a286af12efb5df84e51a85e6c786f7031f8506ae050300890fa1c79183058b97db81020184d00d9305030089040502000000019689b4856c96a4d75e9aca9d0302d5ba158d050300894c000f0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block133 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block132 (.nil))
      10 386 0x40504ad85d304c9b5f1027ae20c0e00055e0102aae6de9502b3a3cc870267f10bd20f00056a01b6c1c89101e7c0c2db020ac6bf29fc0f000c6c010405040544fbca8334888d810204f2ac1b9705030089160005520192dbcbd1f907dec0d4c8d30225c706d310000601ed010601eb0101adc59bb373ffc79126d597db03039d8f168905030089058f8ec9dd01daafc39f020197d8e20197ac29000c01ea0105efb5bd01fabcbf022c8507be050300890dfa9b8909b381830cd09b81037c8f0cc90503008906d0dcd9af029af49de50accfdb9f70369830bc83a000625011ab902de00820405060900090199015efcaaeb628ec8f90236850892050300890305028501c400822feae7992d82c1b30204d2b71b80270008650114a4dce7f29b06e1c9cda68902a0c399e2830323d206ce0503008918b2a1e7ff18dfafa2d5020198a50dd50503008904050200000040faa6a94fe6cae31acceea10303888915f6050300891184d4e7870cf9a482ad02018ffbb00196ab0503008961000d0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block134 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block133 (.nil))
      11 413 0x1bfbbca92b89cbeb1f9e8abd0301b9e80e8d0503008916000604010700030503050405020059e2bcb1039c86a5bb0262e40c9218000501cd01f4f582fd02cf80c5ff020a849d2be30f000c01860167ecc70143a308c605040089040546c6ab8717c28ead0205e4821cac1c00085e0106cdb1f3a0c50299e5fbe097022caf06f80503008913bdf7e114be92cb0201bdcb0eac23000a01e20110ebb5f73fe1cffd0189c6ebff0303e88c17820503008908f4abdad902fc8ec8f30201b39ccc019dea29000d470105098ba6ef0383e2a50279b60d8d0504008906ffe8ebcb0bb5ccd1990cf298c8b30366df0c860503008901848382cf02a9aff0c5020ab7d72bba3a000c019a0104f3b8d703c5febd038c95df033ded08be05030089030502d701cf008229a5f69d0de1fcdf0205a8b51c922b0008630111fab8d9b2e70eb5ba9383cd0d9ebad0f3ef0328e606f21700051201c7bcdb0fc1a9c90201aea90e9f0503008904050200000019b0f4ed42ce8fcf50ad98c50303c0e416ed0503008902c0dbd283088da6a6810201a4e584019cd9050300894300110101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block135 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block134 (.nil))
      16 328 0x40502a3f1b108e0d0bb06f59ae90372800dda0503008937b7b8c712bd92ed08adbbdbcf0360bb0cce0503008948d6e39b0295cbe6890209e6842dbb05033e000a01900102a4cee302c1b2a102cafe8b034d8008f011000601a60105f701df008233b0cac1119098eb0206cf841db8050316000659010c8eb59373fbbcb126d3e9bb0332e5079a0503008909e4809703a1aadd0201d9810ef32300067a01020000007ed78ed164b0989b0195e184890304aed717f4050300890f86c1d1f50101cd929a01a3f7050400892c000a720113c88ca718929dad0203d8dd15ff0e0006460116878ad4d1ed07ad83c6f0cf022bbe06e905030089030507000fb1acf1c2a519bba895c59702279806c3050300890405070019a597db1a86cbe90202fbdf15830503008900000405070003050000000001040081540011010105040104050600000000000800
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block136 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block135 (.nil))
      15 275 0x3050996058800820187cff0c101b9fd91d33dff85f10302d19a12a51c000801850168a3d0937399c0910223ddc53cd50e00056f01093c0107dde4a3010380eb11f705040c000501a2010504010601d6010a1801069401e90082040506000405020d000704010700030502d6a2bf03a1f2950269980ec4110006610104fffe86b503d2d8f1e70209859130991000107d01020004051cb4efaf26c5eee50207d5fb1f9b12000a5b011cebe8bd09cecdbf023af007d20503008908e1ecf902f5f9d30201fbc90fe6050300890405020000005cfcd79f1efef2b57ed0cce7030587d619ac050300890dd9869eb104c8acdfbb0201ede8f701ade50503008955000811010305040507000405060900120101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block137 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block136 (.nil))
      14 383 0x40502000665010501aa018b0200000305028a04020a000c02fa0101ef023e01813f0a0f1c1c3108272c050c0501e90203000012c9e2e915ea84db0f8c88e50304a28714e0050300893fcebd8b34bd86c9022ef6d144ec3c000b4b010504010405070003055a9ebcaf018081fee5024d800fd7050300893af9efebd913d3a5a3f30241940eb60503008902ca9eb68502ebb981d70206cf8434833b000c01940102da939f029ee2e50258d10a9405040089030513d802b2008225cca29f0cc48bb50207cf8421d827000a6101458df88d41f189af40e7b9e5033fca089f0503008909ac90890a8e908302028fd71186050300890405022a000531016ca7d78f248d9d854697c7d70305f2c11bae0503008913a9eb98c106b8ceb2eb020295868f01bbc9050300892c000a58010305040505d182d0f901f0abc5d30205f5e219951400082b0101d7b2b1db47e690c90202d0d310a60503008942cfb8e0a553f0eba5b70251c4975adf050300890000002a0005040104050603000c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block138 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,2,true⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 190 0x1b4efc7ae93bf01f1cccbd7b2950206ae02fd05030089040507005890b7eeaeff01dfb8b1cfbad50205f002f0050300893100052601050305070003050405070003b4d4d6dd0191c6f29f0202aae515b81b000a600104cbf0c1bb0b95b9fda902028ec7158f100006160107ecfef7ff02ceffd2d50201f1b814c11000071601dea0a7830cafccaf810201e0b513f90f00061a010405070006f4c694a102a6ecdc8b0201d4f413d705030089000003050700010400812200250101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block139 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,2,true⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block138 (.nil))
      36 266 0x3050405070025c3e7e54fbca4d7026eca0bd20503008906f08884f905fa8abaf302019fdd0dff2700082d0106290153828ed761a3b1950266b80bb505030089058df8e507efb5af0203bbf517e31f000a290158d5cbb165e6efcb0260a70b9a050300890791999f08c5eaed0203a1ab17aa05030089230006018d010285f1a0efb5c757a5e0a591ed020788038b1200065401070004050305000565010c829f970480dfdd0244f90aa60d00064c012280aed537b1ced7023eb70a92050300893bc0b4b142c3fae30237db09ed050300891793d3eeed20b1d0afcf0233e509ca05030089040503fc8c8bf71ad3d8a9fd02319109ba050300894a00060401040503050400450101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block140 : (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 152 0x61b0131bee6eb10bfccf9025eb511ca0d000e4f017fb1ebb774a1f6bd02599511a90d000a3401030502000630010405509aa2c9014ce610d005040d0008170149fad59d69e6b1df024aea10c20d000a36010405060066b6cc9577bea4870243d5108e1100081b010405060001eaad808101fd80b5ab0240bb0ff505030089030500000305010400810000000004050228003e0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block141 : (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block140 (.nil))
      33 215 0x3050305040507d9bccb09b78f9906c9d7f303019c96148c18000639010637011bbd9f9b88c333cedcce8cc10209eb058505030089150006018d0108c09df90a8bded306ff89f10301918613c5050300890017000737012996d1d7ea953c97edf8fc870208c304e91100061801060001cb8edaaf04c0c1e7a5020183aa138412000855010a3201040504e5bd01ccbf02769912c70d000a170103b69de9039bf3e3026fbb12a10503008903050000030504050600030504abb0cbdf05fbdbc6b50265d111ec0503008904050200030536003d0101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block142 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block141 (.nil))
      25 211 0x2dfdf3f70fa9fbfd020182cc17bf0503008900000305160008018e017cf199c4b7db01c4b7fcba9ac9020b9c04c905030089030507000cc0d8afb9f90495c88fe8d3020ce905e72b00072b010755010401000b2d010bc7cd98c7b703ed99ddc2bd020d8b05cd1100096901090601030507030005240107000405079bfc8d05b8f7ef02019a8f15ae12000a2001061a01040503ff838307c5838102019be41591050400891400083b010798f5b2e4ab29d392c3f4b9020bbd059f0503008904050618000f0101101201030502000f0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block143 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block142 (.nil))
      20 194 0xe2b016acbd2db937bc9f1f6b102198d05fa0f00062b01070004050305070003050a000c01ba0102aeb297d364e687f10201a6d519cb0f00143b014afc93c9c30183caa3e0c10212ed05b505030089030507005abec9f501afc4dea70201ae8d199a270006600102000305000500095c0125a5dce131c0f9cb0274ae18bc0d00101e0138f69aed61a9b3cf020180ef17e7050300891200050601071f010efbd5f8badd23b6eda9b09f020cb205fb0503008904050600000003051d00210101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block144 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block143 (.nil))
      25 121 0x40504000c1e0149f8968f4de7f2850201b4f2328e0e00101e0119cdb6ed2495afcf0201fbc831920503008912000c230139e8ba930281d7deb10202b8bc309d0503008904050216000a120105080104050600000500092601060601060801071201820305030500000405020003050d002b0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block145 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block139 (.cons fangRankNineRaisedNeitherAt11At13component_65Block144 (.nil)))
      16 205 0x608010812010405070004050607001133012c89d1cbe1f3279efeb2fcd10212f308921100063b0103050703000f0c0106019501100193014d80e98d35eebaaf024c960cd905030089000007d9c9d305d39f8d0205aaeb1ab7050300892500065c0101e2e9ebd7df0883f09dbeb5020ebf03f8050300890305070001b1fce59ba6a73ba9ccb3e28d020d8803e205030089040507000ceaf8f104a3d2fb027eca0c9105030089069786870101b6eb0ecb0504008903050000030558000f01010504010405060300080101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block146 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block145 (.nil))
      15 154 0x8e0f8a482bf05f5d097a4d50219f3069b13000621010701000b510176eee2b0c727cfcbbaed021ab205e60f000b53010504010405070300051e01000007fde99508ea85bf020692821e9f0503008903051600050101050401051f01061d01c99193b5af0198b0b191e50218b1058d050300890405061700050c01151c010718010d12018204050204000504010305070300160101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block147 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 314 0x30500000305040503057902cc133b18026a5448176101be02010e00001f0013310105a502000631016f019b370e6d2c3f3231751e2b0c0e0005080104050903000701010c01ca010393040104000c01ec0102d7020000030502d60401ad020100030501ab04040000030542ca39d1008205fff7d324fd87f10248dc0ba00503008903050ff003dd008253d9e7915686b5db02069ff525aa46000a64010cce98cbc4830debc7abac8109b7a28299ab0332d80992050300890ec581ed0101d8cb12f2050400890405022c00053201019da3d4a16ec9da8b5f8186d9030591a61ea80503008913cbc3a08f06c3ebe0850201f1acff01cfec2900053201093a0103050cdba4d70d8698ed0207d9d91bf10503008901a5a2dceb02ade580b902648e8664c6050300890029000504010405060300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block148 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block146 (.cons fangRankNineRaisedNeitherAt11At13component_65Block137 (.nil)))
      17 222 0x305000004050600063a0103930200051f01039204020005000504010405080000000600062b01000002d5020500051801d40402000005001001a7010305029b040100000405000003050405020004050405040507190007620112a7ec87bf03b5e9e3fd9502389f08f50503008908f2fbd302fbd3f10201f0a912b722000651010201000532014a84b2b5018cfd8ce7699297cd0305af841dca0503008910a482f1bb05b6d6a5e90201fca2bc01cae3050300892d000a27011695d2fd07b1f0ff020192f90ae20503008904050600040507000405061d00120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block149 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 334 0x200082b012bad02000543012bac0415d9020100030515d6040400000405120006100112e9040104000544010701f701098d040100050005040104050803000501e501000011b3040005190111b20200061901040502000801c60105af020005170105ae040204000c01e501048f0200000305048e04154d490211681711200b02030c05010003050287040400000000040503050cfa04f800823aa8fcc74dcbbced0205aefe26ea3c000a67010ae0e8d183850885b781e7d70791d192899d032d8509c10503008911f0c4a105faec8b0201c0b813d40503008904050230000531010cbe85b73ea7eabd4ef5e1bf0304bafc1fc505030089129ba2c3990dabbdf6b30201d1d3d501d89c050300892c000a3b01030516b9ad9110a5c6ab0208aadb1d810503008901859de7bd02a38e83ff026caba168cd0503008900290005040104050603000e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block150 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block148 (.cons fangRankNineRaisedNeitherAt11At13component_65Block147 (.cons fangRankNineRaisedNeitherAt11At13component_65Block149 (.nil))))
      16 156 0x19fe1d6c2b535a0c7c0e70266ff22ef14001531010d01960102dba5e1d373e1f5f10201f2bf21c205030089000003160005480106520104050603000b65010ccd02000517010ccc0200074601072f0106bd0200052f0106bc0403a30201000305039e0404000004051200082a01030505b5040100000405060000000493020000030504920402001a000504010405080300100101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block151 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block150 (.nil))
      21 237 0x40504000c0193015fb6278500820405000003050197d0109800820fc1ccb9d30cb8a19df10250ba9301f0c10503008928000a01c70117aeccdd10ccd0ef020283f60f920e00074301052201093b01050c01030507000305000508010305020008019a01030500003cea97b5f987338996c997ad02168207a21500096501072b011bd904010005000504010405080300074f0108f1020000030508f0040200000d00083801030505f30401000009d095d10d9892830eb090e90306da831a82050300890689cda529f8efd70201c8e80ccb05030089040506330010010105040104050703000e0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block152 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 301 0x4fa8b582eabb01a7d7aee598e90215d20486120005340105520102a7d3e904dc89cb09bcb3e90376fa0b84050300890000000028fdb394c2a52c90a0adf4f702248e05ab2a000c01f2010182bbe1929e832bbecb868a81020fe903c8050300891600060c01040507000305000506010405030507000cb49c9919c9d6c30269aa0a9c1300060180010601ab011789cbff2be6bad532dadfc7035aed09d205030089030522fbfc910bd3fedb024fb009a4050300893d98e7f33bf295e13bbacfdb0348fe099b050300890ff49a8513b496af02439708f3050300891df8ecc709fdceed03a9efcf033fe108eb050300890c9af2f4c108e1a396ab023b8808d604c27400062d01020100132d0108b3bd94dce507e398d0aaf70215a104d502e4050300890405061a001c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block153 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block152 (.nil))
      19 159 0x701af0109019d010700000001feace3c8a9d703aa81eedee79d020894038a1700075c01067601110601030503050700040508000a01850108e1a396ab02f5e187b9021ea405c803911100061b0102000485d5b9a1f704ea9fb9d7fd02078b02d801f7050300890405061c001c0101070801080002000a210102ad0201000013d7f18b16ae86f9026d870bf605030089000004050405061e00120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block154 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨47,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block153 (.nil))
      18 295 0x1c0cee1af0da987ce32b180ea19ad90a4299fde25b198fa4ab9929601c5fea69e01d2abced275c38fdd0181f0b891018e9de0c5019acb88f901bfd382950e2d9705894300066d01070004050700000003090007019a010e01a50103050080040006490104cd02044101813f1010019034461620010c0504cb020300002ba091a93895bdd327ccc5e9035b9c0cdc2a0007019801c280be9d01e7d5f49f022ffd06930e001a01980101ddee8ffeb4d902e0c19dba86f30206d803b513000a6b0106170106290107e5020000030507e404020000000004050200040508160007460103b702010000060006360102ef0201000033a994ef118ddca532eba8b70364970c9c05030089000001ffbacc8b01afb6acd9022cab05f50503008904050633001c0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block155 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block151 (.cons fangRankNineRaisedNeitherAt11At13component_65Block154 (.nil)))
      13 193 0x3096d6a5d0e101fda099e3fdcb0201d6705712000601a70102006db6da9931dfe2866f9be0be3cbe87e409e0af8a479cadc20bc5b5af5fa58ef473e3e3dc4eb0c6d662ef9bbe77adf0a612d9cec35095ccfb0e64aa06e60503008943000a26012ac81b8a008203051ec40cfb0082040510000c480103050703000742010405070004050707000a01010932010305000000000a98e8bd0ec9c0ef0201f4a410ee050300890405061b00060101050401030507000000000700050401040504000400
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block156 : (⟨[⟨3,4,false⟩,⟨11,2,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,2,true⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 199 0x606010501c001820405030514e00dea00824c8ad5b602dcf09cff020190d20dc90503008905d3fabed50790f5f3b3020187fd0da82e00065a0104050405030503050405229eac81870bb4e480ad0261ad0c1800075101708397d2c325abdd9bc10258930c870503008962a3dfdbbb20e19ff3e9024ed50bda050300893eeff9aef314fad38fd102498f0bb10503008904050180db9690d75eb4f28dfb0245af0b9e050300890305040503b1d4bdad08a5eec4af023d980afa068b050300896800470101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block157 : (⟨[⟨3,3,false⟩,⟨11,2,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨43,2,true⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block156 (.nil))
      42 439 0x3050305070009ec94c20bbcb49c0210debf22fa140006160101caa2d8970195a9e3990202c5dd22bc10000a0388013bb1e9d513e5f8c70203bbb521910e000802f00167f29fb974c4a5cf020bdfa020aa0e00053701b0f9d8f73afdf2fd020a86a51f9c0503008953eab8f36decae8d0208edbb1df30503008946e3f48769bfc1e90208abb81da732000513018acb82c12e9980eb0207efca1d820e0005140189ffdeed01d1e780c70207b88f1cbc0f00051401c289cfd301e4bfd0e9020785c81c9b0f00052601ed9bddb34f899f91020685e41bda0e0005390189b4ad01aeea9d8702059bbb1a910e00056f01f481a8ed51ab8dcf0204eade19dd0503008950f0a2ab01bee1ecb10204c79019950503008921e0bb910ba093db0204989518fd0503008931d0addb01b4acc5c10203edc71890050300892c8bafdd60ccd5db0203d4b417fc050300892bfc839b0ed481890203b1f617c06a00051401e6e3b8f1019eea83b7020397f8178805030089018092a8fd01cec2c3f7020380ae16e50503008910ecbba3e32ec8cbffa1021bca069a03de050300890fc4fb9bff0e91d0859d0202e6cb16b208e4050300895200510101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block158 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 362 0x994f7a3f70386fd8bfd04bac7deb70356ac0b861400091701c091bfc70195b0bfed0250840af60e0006330107000305040527bedda74085d5ad0203b69d19da140008560107e9b1cedf8308bf8f86f581021e8f06de05030089040504050200000001a4c880c301ab93d1c1026a918f018f8f0504300005200106019901a901ed00822ecc89e90fc483a30203a8f019c9050300891700056001d7b6e8b5fd12b3a8b899ff17fccea890d5031d9a06da05030089129b8d8512a881d70209adb22af62800062d0107c9b1df3cd6a3f5149ce1a70302c1a0169e050300891086ffbbb712899886bd0266f3ae018eb0050300892b000769019fccf8fbef01a9e4a5d0850240ec0a85050300890305071700054001028301e8008227e8fdaf4093e085020380dd19971400081e0123c8cce8db09a4f5f0ddc90ca5afd284c3031ab806cd050300891a000610010405030501e301e10082000000000e000e06010105008104001d0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block159 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 168 0x3050305040503050ac9a0ad0c9aae8f0203eef420fb16000e1c01129df8a30ef99ee10203d0c920ce0504008912000a3c010305030501a5979de102c9d0eccb0223a509ac050300890e98ffc7ab198e8bd6b91cdfe586930303849f1f812c000622010000040300052001030510ffced91ab3bcf31dc4e1d10302d9ac1e930503008900000305040506002000060c010405060004050105008100000104008110003f0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block160 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block159 (.nil))
      20 234 0x4050bb9dde30ab883a10a8ce58b034ab60bb1130006340113b803c70082128487c17aa7d3eb0206b2d925e214000c01880102a1e4968760cc87ad0245970b890e0006540112c703ae00820ae6e6cd3de08aef0205f8fe24de1400092001075a010189b58c9101a28daadb0205e58624b410000c580101e5aaeca54cb8f9b70241d10af705030089030510cb03a4008266d98d97229dd9dd0205d1fc24a028000a24010405030300092a012cb1b09d48f8f8df02059ce623be0e000a2a010305030507000405040507000305040504050db9969378e483b10204b9f7229c050300892400250101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block161 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block158 (.cons fangRankNineRaisedNeitherAt11At13component_65Block160 (.nil)))
      17 286 0x301000501ea0101a192fbbf6feee7950206e2b629da0f000d3c010606010501c7010305058884a703d7ec8d0250e20bfb050300890405019edfe3ad34f5a18f0206f8be27d824000e39011195d8d911ebc6f305f997d10351af0bf41100073f01f803fa00824dc7f3d35480b9f10206ff862712000501a6010a540103050700040509b0829f0fcefbb511d9a3e7034ef50bdc05030089030512e703e70082018fcce8d56a828bc70206e48826f10503008936001001010c6b0106020104050703000556015497d788d105c6e19bc09b0223ed078a100005280197c4d3010bbe932dab05040089000001a1dcb2fb7087a4a90199d3b2e303038ab717be0503008910aef6c5b31296bfdf91027eabd60196b1050300893c000b0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block162 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block161 (.nil))
      12 354 0x3050184a88fad01b6a1ed8f0248d40d99110006380110a705d3008275c8f0ef019bbecca502069f9d2be415000c019d010386abe701828ecd02bfd8bf0339b108c611000601990106fe0293008235f088ed2bb388df0204f7a01cad1400086601139bc8aae5a106b3edb8f78b10d586939fd9032bb107b7050300890fbfecebfb0cdcb3d1a90201a1dd0eac0503008904050200000029c49beb018292aff965c3f8d30303dda518d30503008906becdd3a30294ef9be1020198f0f5019dee5e000c35011786a1c31989dc990270ee0c9105030089030507000305040504053babffb513e3ffe70206d9c22ab929000c7301040504050dd0e7af37b6ae850204af931bbe12000855010b8ba2a3fb02cda38dd1a90226b7079a0503008911c4be91010ca7e52e93050400890000288bcbc90181d4eac32b9ca3c10303a6e317f3050300890cebdb9ab111808bfbbb020187b5db019987050300895100130101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block163 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block162 (.nil))
      9 323 0x305040504057bf0f08763b8e3ad0205ff962cf814000e710104050200040540fbaeb515d3e4e70205ce811d8d1400084f016ae08c878923cad9ad830231ad07d00f000654010405070004000601ce011280d7e306809da13c939d8b03049ef119a712000501b201b3e2d4db0e988eb9c90201adf29f01a28511000c3601030501a7e48fcf37f6dac50246880dba0503008903050fc2069c00821aad85e542f7bff7020682de2cd205032c000a019401029395df02e5c6b5023df908db0504008903050cac029d008216d490ef20ff8bb50205a9b51cf40503290006610101deddd1bbcb0ec7b182c99912eaa292f8b3032eeb07ca050300890ca7e0c6e912d28582a30201aeca0ed1050300890405020000002ed38bb90183ecd593668cdab10304839c19910503008906e691bf8b0101a5848801a0fb050400895d000d0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block164 : (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block163 (.nil))
      11 361 0x21a5ae9b0b8cba8903d9be830301d5800f8c05030089160006040107000305040504050197a4d3bb01a6dd97e902059f8a2eef18000c01880101aed49301db8ed10247f809930d00063d0143a7efb116b7fabb020697b01eac0e000a5b0132d3bf9510f19587023aa707fa05030089118babb705d98ebd0201d9ab0fae1f000a01c401459f8ee7178aafcd7bff8bef030581b41ab20503008908c6bd9aff0fc981fbd50201cdb9e101a8fe28000c2d01030503052e8708be008203050cfc07a10082018eeae7992fcea2b30205ba8a2ec3050323000a01930104bff8d105a9d4db03d887e90346f4098a050300890305128702b700822dbd99eb4285949902068bff1e9005032d00085c0141fbc5d70190b4a79d3091b7df0335ce07f30503008905bdcfad0e88ed8f0201c7ea0fa0050300890405020000005c8be8bd0192ffc9bf6b9381950304cde01a99050300890d81d29b970101bcf3e901a7e2050400895600110101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block165 : (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 264 0x4becefa97958503f4dabeefa9d70204e6029b01d90503008908a9ffcd0104ed9c199b0504008901dff3e5ab01a8e6b4d9023f8bec5af437000646010bb2c1c3c99d03e695ebeddf02399207e911000801a9011092d592a7e505b0f1dbb7f70233bf07bd1100096801abf3cb10f396f90203f382188d0d00061d01030504050700030502f3e5d5ff7bf79cd50203b3fa178f170006160100000aa896dd10f1f7ff020393ee16d605030089000004050305070003a2c893a885a506ecd7d0a9a4b7021bec069105030089040507000ae19e8d0aa8829f0202cddf15cd0503008912d0b38313d4d6e10202beff159e0503008903050700010400816300290101050401040506000400
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block166 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block165 (.cons fangRankNineRaisedNeitherAt11At13component_65Block164 (.nil)))
      16 339 0x4050200091a01e0c28d0102f581129205040b0005029f0105040103010005470100006de5bb6786f90244850a890d00060280014aeda1e94beac1c30205ecbd21b50e000554010601ee01a7819aa28d37d5de8baf0236f208e10503008913000644010801cc0142fbf18f50bcb9851ae9bdd70305b0bd1d87050300890997d293e709b5fceacd0201dcc3de01ba8928000b3401070c01070004050600000003050405030509a407cc0082228a8eed7fd4abcf0204b0d630d722000c01990102aed6e504a4ccf701b6eefd0346f809c005030089030511aa02db008216ddddd73abad5bd02068caf1fc32b000a620108e9ddc33af3f4c113d1a6eb0339f308a10503008905daf39108838fdb0201d7e80ffa050300890405022a0005320101a3fdbae170e7d1cb25cd9b990305be811bb4050300890aa3a2e38903b6b6a1830201e0eecb01afc2050300892d00190101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block167 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block166 (.nil))
      14 393 0x40502000659010db502000513010db404020005000702b20106dd020000030506dc040a0005019c0176c5e0f70282b6958d02b186a6bf0301f0b2169c140008480126d5d8c52c94e5870201a7f80bc10e000667010601000801010802ad010501d50103050d9d04d800824195dcb948cdaab3020588822489050300891a00076d01e7fcd9efdd05e3b5e1e99f0af7ffd380b5032ff209ba0503008906d1c3a2cf06f384b3c50201b2c312a00503008904050231000531012186e4ff0b82a1d53de99ec70304d4e41fae0503008912e1ef88d706a0cfd89d0201bf948a01c8ea050300892c000a01a501030503f001a800820de480c90ba8f8b302089ef71cec0503008901e8a5f9eb0289e1ceb90203bab212d70503008903a5a5eef518d1dc82a7026b929768833e0006380100000200064601060100054e0104d2e6c30bcda6ed17fd96a70303dccf13ca0503008951a3f5e543a88fa70228faeb40f9050300890029000704010700030505ba02fe008204050600040502110005040104050703000e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block168 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 209 0x58db0bf010388d218ca05040c000732018391c1879cdf03e7dfcf9bc4f50205e603801200061701070008969aebf90a8ab1e1930276c10dfd11000a500100000bbcf6cfdf07dcdbf2850202bda217c11200091801f5c6b3b309f0c087910202a6f416ef0f00071c0105200108bb87c5c90ba3f5dbb3020297e416c80503008903050017000508010401000504010700030504050005020103050bed9094b10988948cb30201bfe514c212000616010bc3b6e58703ebe7ccad0201b48414a6050300890405010400811a00410101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block169 : (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,2,true⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block168 (.nil))
      31 206 0x601eb0101d59eb49cf8b701c88acc9aa2bd0209a403c513000552010601ca01055d0110bfa6df268fa9a1025ace0be70d000601ad015092e6955dfcfee70252860bd00d00051101c1818916c0ab8302499b0ba5050300894386c6fd16acecff0244870afe1d00065e0126d7fbc10140c80aeb050400890d0006040104050305040017010119570147a9cdecfeaf17e399f9d4e50208ae03b5050300890405070001ebc3acdad2ef4ec18ef3c6a50207dc03a6050300890305070004050305070003050405073e00180101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block170 : (⟨[⟨3,6,false⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,true⟩,⟨41,1,true⟩],741,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 257 0x30501f588aae5fb01c9a18bcfa90220d00df1050300893ea7e1b3e1018da5d78dcb0220990dea2700081b01030501eb80ecc9f702c8f6a3d1fd021dc90dc813000746010501f7d0bec0ff01d3d3cf83d5021bed0dae1200062d0101e6a5c5e9d34ce1eccdf1021ba00da21000074501a6fde1eff901bbd186d5d3021ad50d9c100007600180a9f7d88101808dfd9dab0219af0d84100006170102c9eecdc88f02ffb8a2e4850219820cfe110006170101b8fec6b78901c9a29d90830218800ced050300890305030504050387e393c39f03a3abced2b50216b90cd105030089040503ddd284dad503fae5cf8cc70215dc0cc70ab6050300894900590101000100
      (by decide) ⟨370, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block171 : (⟨[⟨3,5,false⟩,⟨11,2,true⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,true⟩],587,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block170 (.nil))
      47 253 0x4050305040505feb99b9d010198c31af205040089049dbbbaa101b4bebe8b020195c51ae1250005150192d7ef9301c4d1ccf8b10201938f1ad01000085f0119ffecffb901d1d2d6ad93020189c81a9f110006460101b4daa4ebd5028983f8e2c7020185e01a801200064701040503052fd2c0adc30ff0eae4c1027d8a19d21300055e019bdbd2f39f028a9eefd0b5027a9019b5050300890405030502a68cb2b98501d087fbffd70272ef198a290006170101a4c8ce97f301a7dfdbe1d1026d9318e1050300890305030501cafdcec1d902ad89e7ebf302229e0e870503008901c99cbaaae701b8de9e9dcd0221e30e800503008943005b0101000100
      (by decide) ⟨293, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block172 : (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block171 (.nil))
      36 165 0x30501b4c39d9b01ca97af89024ed911d805030089150006018c0103010005350106000ba0dce34eb6e8a1024dc8119f0f000a610101bcd5c9973ef1eddd0249f211850e00081c010405030504050181b3b69f7ba8edb50241c610d214000816016584969901c7c7a5b3023ed610ae0e00081701018dc5c6a701d6f2e68d023cf010a305030089030500000305040504050305030521001417010405020300300101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block173 : (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block172 (.nil))
      37 121 0x501930182010006730102cdfdbad104c3b797db0201d2ef22b5050300890405021700074b011bf513c504001216012099138c0082060006250106080108230131c0c4f110c096fb024cad12c60d000a260106020103050405060004055abdafad01aaaaaf8f024df311e70503008903051c00470101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block174 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block173 (.nil))
      37 181 0x8019c0104050305070500075001030533ab298f0082030544db28d200820305030507000305040507006b86ada7c323d7b9e2c10267f527ce2b00061901040500002b9be7ebed3bc88194cf027491279813001022010305030552bdb0f77bcbf4fd0201a3c525a21200061e010a20010deb979d37b5addf0201b9ab249e050300891200096001820405060004a5ccbaab04f4b48e910201c88523a5050300890405021c003301010a0c0103050200090101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block175 : (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block174 (.nil))
      27 83 0x62a010305020006100104050200076f0182040506040005140106cf06af00820405070004050305070f00143401d105e503000534011f080106060100000000030507f304f200820305070f00320101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block176 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block169 (.cons fangRankNineRaisedNeitherAt11At13component_65Block175 (.nil)))
      20 277 0x40500004084fec38b2dc1f1e7d90202abc15cf71400061701000001d7e7f4a147f7fc8b0204abe65b910503008900000405021a000b01010b21018206d5d7fab104c9f287bb027dfe11bf100012650110c9ebb8bacf05c3a3e893c502138604c1110006420107000ed98deeded704f384cfca9d02119504a81300050181010507001afecba1388a8d9b0201a4910df5050300894e9c8dbd02e3d3b1af02018ba610dc24000e3a010632010405070047bbf3854af8b7f7020191a80dac05030089059181cfa907a6d4bba3020193e3108526001032014ab2fbe318e6a9a1020186cf0d8b0503008904af8fbae304aea9e0b90201969b0fde0503008926000606010305020019010105040104050600000000000800
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block177 : (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block176 (.nil))
      18 150 0x3050b89078f00820a000e01b10123999b85f0b730c8bcb294bd02118a06d211000c540106018601070100061d01d79fc88d01c7dfedaf027ef022d6050300890000030500000019000535010601000b5d016dbcb79ecf9f53eebb90edb50213ab05ed050300891500083e011118010714010a0e0104050203000504010305070000000305040507000405060f001e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block178 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 189 0x81601000002000b01bd01097b0101cec9e98744edf8ad02b9d9de8f0302c488271300057f01065d0112c80abc0082068cb6d6e109d7c0c7cb0260eb149d1500061e010201000533013cbad0b11493c5bb40eeffe903038dba22e00503008904051a978381d90485c4ca95f3027fa7ee01dec52a00072a01094401030509ba01d100820305029dcff3c702b6b8d7ed0204899b1ffc05031c000612017996ace9017c96d873a20504008900000011000504010405060300080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block179 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block178 (.cons fangRankNineRaisedNeitherAt11At13component_65Block177 (.cons fangRankNineRaisedNeitherAt11At13component_65Block167 (.nil))))
      18 136 0x30005018301061401108d0408870201000305088604030000000003051400060e01070100073a01040504050405020700052c0128ddb98547dcfbd717f4a99d0303d69421f40503008906cfb296ef010196ccd401d98e0504008927000a270105a1e8cd08bdc5df0201c18c0cac0503008904050600040507000405061d00140101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block180 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,2,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block179 (.nil))
      18 277 0x6f4dedf0101df8d11ae050400891200060187010701000a018301050c0103050700030500050801030502000845010305030556b035ab008205b7d3dfbaa705d0f2dca68d0262881bed1b00063c010b9ce1c517d9e0e70201d1ee0eb7050300891200092e0105040104050700000048adc6998f188f97b38502018ee3459d050300891a0009018f010948017aef1c82008240c4c49d569c8edf3d8c80f503049dea45e61800062001030501a4990fee008205ed9ecabf08a7ebd2950253ce9a01e7c0050300891e000a4a01030508cf01ea0082030501b9a28ea13de0da8b0203abdd21a01900081801028dc8e78d029697f2ef02719ca277f40503008900000017000504010405060300160101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block181 : (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 335 0x7ab8ebb4b528e8a3e6e70218e704aa0f00062d0107000ab9d1d71f90c5b52682ebff03508d0be8130006580153dbf8b501f989a4a7022fba068f0e000c02a60137d7e9dca7c56284ce93839702129203e91100064601070100052501070003030005060104050305070015a49f971cc4aced025e8a0af905030089000004051b000601de0147af86e917e582a307f780e10368930aa911000663011fc5948f0ac1dc85025aff09f80503008934e7dab5398cbbf7138493fd0353d509ef050300890e8de1d304d9f5f1024d8209c4050300890fc093a10595b18b2cccfff903498b09bb0503008909cc80db2fe2c3b10ff696bb0343db09a405030089030509e196d103a0b29b023bfd09800503008905fceef79f068c9cf3fd0237fa08ec04dd01850006380102000003001d36014e8c89cbb504808bbfc7e7021bf805ac03860503008904050619001c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block182 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨41,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block181 (.nil))
      21 183 0x4b8e2bad101bdcbbe9b0201839919881000061601019ca8b2e1b9348dbbcb930234ac0d8b0503008900002ca199bb69839be9023aa206e323000777010b01910102010007320107010005018b01059a03c30082040506090006730111060103050305070006000c6d0124eaf7aa0122db05fa03a305040089040502004ad1c99de702ed8fadaacd0209a8038b028e050300892900113c01152e0108160103051bd5040100000405000004050405061100140101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block183 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,4,false⟩,⟨31,1,false⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block182 (.nil))
      19 255 0x51b0182030523cedec944f8b2d90212a902fa01cb0503008916000d0296011159015ff2a5812aa0c5eb6de1dda004aaa0da1485dadf57c6f29421f592fe61b598a04fc4cdee15f1dcc5048192936ba3beac59b2f3fa23e194e40e738107a3050300894100071a010701b5010a018f010305020006040107000305040008530101838c85b4019ddfee9901b8b3d6fe2cf2b1db79dedfb50194b2c89a01af86b0ff2fc5bba838b6de9f0191a3bbc5019a94debc01a38681b301abf7a4aa01c6cb8d8f0e33e605b7050300894b000604010700040500000305208f0bbb0082778497ed01ced7928f0238ad078605030089040506230020010100040504000500
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankNineRaisedNeitherAt11At13component_65Block184 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block155 (.cons fangRankNineRaisedNeitherAt11At13component_65Block129 (.cons fangRankNineRaisedNeitherAt11At13component_65Block128 (.cons fangRankNineRaisedNeitherAt11At13component_65Block157 (.nil)))))
      23 581 0x2cb9489e1019aa29fd503e9e2baf45194bbf101b8f8c2990886d88d02d7c6f3ac03b58e98e824c6f1f201828e97ae01f1f8f5e302e1e3d49803d1ceb2cd02a0dcc8c10e1ac203a801cb050300894e000848010bf2acb60ceed7a3020fb602c301aa050300890305040002a0bee8c104d085d7aa0224eb03f301e3050300890405022f000608010503bf010201000d03bf01030515bbacb50cf7ecb104b4acad1fe0e2cc3b8d98eb32c9d8e72a8698e35eb1e7dd3395809867c0cf923ca3e7cd118780885efd8f8e56b9cf8a0e4da60688050300891adbf3f84e86c6ae089ea29958a7d2bf2f9e8c9a62c8ded01ce0babb778cd3bd37b8f59d18d297d45291afff12bdd1df4bfcea8a0694c5f50e448905fc050300891ddffe9355c3b99a1493fdd61bfbb6ac23e2ef825bc6aa891a96eec532c995a31ce481b73596a8951fb194a909cc80bd6cf9e39c2bcaa7d80e3abe05d90503008963dec88129bba8e768ab80984585f9f121e0f3ca60d0cafb26adabe12e8289b26badce867382abd7379af9e074c6beb438df8cbd77cee3ee0e35d605c4050300891cfbb6a44ceb9deb03c88ee72dcaa7c857ccc0a90ea9b1a53e9998ec13eeacb14c99f6b721ef89fc5a9ad48219b3a7bd51def1c308bbe2bf0e309f05ba0503008917c9eaf3ab14bd9ffea113b98781f3032ab7059f050300890ccbfbd4cf0ea5c8b7e509e7fd8b87030cc602fa01e40503008907bf95ab8d08e7affaa302f7e5a8e10325d4058f02c9050300890393000d01010b1e0104050403000908010405040003050607000a0101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem fangRankNineRaisedNeitherAt11At13component_65Block185 : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangRankNineRaisedNeitherAt11At13component_65Block184 (.cons fangRankNineRaisedNeitherAt11At13component_65Block183 (.cons fangRankNineRaisedNeitherAt11At13component_65Block180 (.nil))))
      16 72 0x6160126e815e50082040507000a000c2201000000001d8ebccd2087a5cf0201acd613aa05030089040506190006010105040103050703000a010105040104050400000000000800
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
end

theorem fangRankNineRaisedNeitherAt11At13component_65_closed : (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨17,1,false⟩,⟨31,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangRankNineRaisedNeitherAt11At13component_65Block185

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  change rawFangClosedBelow [(3, 3, false), (11, 1, false), (13, 1, false), (17, 1, false), (31, 1, false)] 39 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangRankNineRaisedNeitherAt11At13component_65_closed
