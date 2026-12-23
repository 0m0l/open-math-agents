import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
  private theorem rankEightThird11component_90Block0 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],543,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 46 0x2004010303060002ed9ef7ed0112be8f6ab903030089130025010111040103030500010000810800150101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block1 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨523,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 141 0x2a3fca8ad01088d9a42c90b00062601098087f5c70118a7d073a80b000a260101badccb930107efb5429a0b00062c0108c4ea92b90117ce9f72d7030300890f00066001030303030600109df384f4f9010fa808a00303008915001b040105260101d58ca3950113aad96cee0b0006110104cae0e0ef011382cc6caa0303008900000303061400340101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block2 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],511,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block1 (.cons rankEightThird11component_90Block0 (.nil)))
      27 292 0x3def3efab0112e708f506ef0c000713010003d2abee970102c4d025ca03030089030305c704f00082000003030a86b5d0a907f2a3f6cd03ca80c39501b5eee9b901bcdcb58d0a9490e7d105ebedb49903d7dbdabd0883b5f3df05efa49a8301c780e6cb0a9eb5998f0aa5a2e4e30891918b8703e8edd7cf01d4dbfdf303fdb6bacb01e9a4e0ef08acc7b9d70698b5dffb069fa3abcf048b91d1f30aceb4aadb08baa2d0ff01fab6de810ad1eb90c506a9c7dd8d0495b683b1049ca3cf85028891f5a908cbb4ce9106b7a2f4b50ae2fd8dd708ceebb3fb04a6c880c30292b6a6e706be90c08904a9fee6ad08d5d8ffcf2716e9d870e00302008901e90005010121040103030600028dec88d30112d8ae6b84030300890000010700811900310101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block3 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨499,1,false⟩],543,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 119 0x197fea3ab01089fef43e40b00062c0108f587d9c10118dfcd75b30b000978010719010dfcf0a89e8101108608b9030300890f000c0601130401052a0104d6b1a6bf0106e0c940ac0b0009130181cfc7cd0106d2c840830a0008170103030600018ef5c2a90113a6f16eae030300891300330101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block4 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨487,1,false⟩],547,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 137 0x18bafaa870108b9f144ce0b00062c0101fcafe7950119add376eb0b0009018b0107190108a9d8fccbd50110b908c6030300890f000c0601130401052a0103ec81acab0106f5f041910b00081301048899eed10106e7c240e80b0008170103030600048da39a9f0106cbf640c00f00081301029efabfd901138cf06ed3030300890f00350101000100
      (by decide) ⟨273, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block5 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],489,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block2 (.cons rankEightThird11component_90Block3 (.nil)))
      23 224 0x3f9e18fb30117f009d707930c000801a9011b99ceb5990116bd09ba0a000813010af1eed5d2a10115b909ac0b000813010e998dcbd3990114b209900b0006120106002daae1c30108f0fd45a90c0006260107ecfbe9c9011ad2f878880b000a260104d2848b950108bf8c44940b0006390104fdf5d5ff0119bda47686030300890f00196301f9dd8acb0115c409ae07840b00063301050003030baec6b286990113da0990030300890ee382e7c4cf0112ec08fc0303008911f7c0938f910112a608f60303008931000501010301000901011114010303050300100101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block6 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],469,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block5 (.cons rankEightThird11component_90Block4 (.nil)))
      21 186 0x18fdfacb011aaa0a8607a20b00061301050003dff0a0c0850118d409e70d000838013d95ecf7010aa1a347eb0a0006260103fafde3e5011ee3e97cb60b000a5f0106cef589b58d01178409c90b000813010fa089b9cff50115fd09ba0b0008130105ace189968d0114f2099e0b00071301000398c3e7ff01098cff46950c000626010689c3fffd011ba6fe79c50b000a260102c49dd1b90108d9f044ff03030089030307fdec81ab011a8dd277c0030300892000290101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block7 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨463,1,false⟩],563,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 148 0x12d484add5dd0111a608e2030300890f000c0601062c010303060008fde1eec7cd010fa208b40f000813010bb1d194b2c5010ee808a9030300890f000d5b01d7dcb7a30107a3e642e60a0008130104dbdfdeb9010794d942bc0b000c29015bcc8fb70106f7d542930a000813010581e9ddab0106d99a41c203030089000000120009040103030600020000810800350101000100
      (by decide) ⟨281, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block8 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨463,1,false⟩],469,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block7 (.nil))
      23 274 0xf95b0f1faa5011bf60aa70b00083b017285fdfb010ba9fd4aca0a000629010283c5d1f10121fdf70181960c000c450102f295f8da8d0119f80a870b0008450101c092c0c50103ccb92ac40b000632010ae205e100820000030305cdbfdaed0120b0857fce0303008919000601af01000007c198b685d501189d09e80d0008130106a2a0e5b0fd01178f09d90b0008130103bacccdf5d50115fd09bd0b00075f010002fce49b970109c9b147fb0c00072601d1f0e5c5011cdc947cd30a000b4c01b394d1e1010993cf46e10a000626010198b2efa3011bbaee7ac70b000a260104b88acbdf0108f1fb46af030300890303069bd8ab9d011ad5f279f1030300892000060b01030303030605002c0101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block9 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨461,1,false⟩],463,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 110 0x3b294adefdd011fb80ada0b0008230123ffdc8bd5011cb70ab80a0006110101a5e481fec1011b8a0aa80b000a33010abf898cf7f90118830a89030300890fc0d1fba1ef0116fc09f4030300890bd2fef8f9b10116a809ed030300892d000d010103010045010100030305000500
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block10 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨457,1,false⟩],569,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 124 0x80601062c010303060002b188e1f2eb010fbc08bb0f000813010fcacbaadb93010f8108b0030300890f000d5b0194f7e7e50107b084439e0a00091301cf99b29f0107a0dd42f40a000d2901d5e8cdb1010783a942ca0a0008120125cfc99d0106e4ba41f90303008900000011000d04010303060300360101000100
      (by decide) ⟨284, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block11 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨457,1,false⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block10 (.nil))
      23 507 0x1b48ac9cd010bbd814b880b0006290104e6a293c70122b7850182820c000c3c010fd9e4dcd08b011aa30a8f0b00083c0103d7c8f8d9010af7bd4a940b0007039601bcd39ceb0120e6b90180b9030300890f000603970100000ee3db86e7c30118c609f00d000813010bc8a79483bb0117b509e10b0008130108b4bd9bd3a30116a209c40b000802f301689dedd10109d9bc48b70a000626010182aae3b3011d8cb57dbb0b000a02b50101b6d1dbb70109a380479c0b0006028f0103030bc4a1f682e316d7cf9a88cf0699c0faa9e711acee9eafd322a8e7eae2af06d7aca6fddb1cfe86ef89b301accbaba4df06f6a1fda7d51289cfa1adc101cbc181ced90cdeeea5d4c51ddae7f287a10289acaea2cd18b086f6aea523c3b49ab49124bf8af3dbf908edcfaff7a51f94a9f882fd03c2eeb49ea914bee880d1851fd295a4d6f10f948784f8891aa7b4a8fdf51ff18afb80eb049fcfb79c971ac6a9ffa7ef25d9d7a3addb0ff0e887f5f71b8495abfbe30ac6878c9cfb15d9b4b0a2e71ba38b82a5dd26b6b8a6abc915f8aa86cce1218bd7aad2cd26d5adfcd5c30b83f2b8f0ef10cdc98af3e5271be9817bae0302008901f600084601029ce69bc9010980f346ea0b00062c0107b5efa4bb011b82db7ad7030300890f00061e0103030303060009eac6a78bfb0111c308e90303008903030618002c0101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block12 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],459,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block9 (.cons rankEightThird11component_90Block6 (.cons rankEightThird11component_90Block8 (.nil))))
      37 124 0xdc4a7d9d49d011def0ac90b0006190106010007019c010cd6e1d8c395011bda0aa70b000610016a9da18781011ab20a970a000a33010eb9f0b688f90117b409f90303008906fdeebcc8ef0116b109e303030089029cabc18db10115df09dd030300892d000b01010301003101010b0e0103030503000a0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block13 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨449,1,false⟩],451,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 127 0x4949dcec5d30122820b880b0006110104bfbde4dfe50121920aff0b000824010195e5b7be9d011dfc0adc0b000611010ba3cfe29fa9011cc60acb0b000a33010a9dbde6ece10119aa0aac030300890c8c8fcee8c701189b0a960303008905d0d3a9a3d90117c20a8e030300892d000f010103010051010100030305000500
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block14 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨421,1,false⟩],609,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 352 0x2c8b8c5cb0107f093450a000502a50103030303688ad5de870eb1e6fbfec30186fdf0e3fb0ed0da9784b701c4e4a6efe30f8ec0cd909f01e3d7c1f5d70fadb3e8969301f3918fb8d10fbcedb5d98d029284aabec50fdbe0d0df8102cfeae0caad1099c786eae902eeddfbd0a110b8baa1f0dd04899e82ede511d2faa98ea104a8919df3d911f1edc4949504e5f7d3ffc112afd3fa9ffd0584eaef85b512cec795a5f10594a4bcc8af12de80e2e8eb05b397d7cea312fcf3fdeedf05f0fe8dda8b13badab3fac7068ff1a8dfff13d9cdcf80bb069faaf6a2f913e9879cc3b506be9e91a8ed1487fab7c9a906cdd7deebe71497b4858ca306dd91acaee12717d0b978df030201f500061b01092a0184daa4c50107d09c45af0a0008130102b28aa8a10107aedc44da0b00072701100401052a0102d3fefabb0106d99243900b00091301c3c982f70106c4f142c3030300890000000003030615002a0101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block15 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨421,1,false⟩],521,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block14 (.nil))
      28 215 0x2b89ac8d3ff01189609f80b0009018c01f8a8bce5010ac3d14bbc0a00062701018b85feef011fcaf30182dc0c000a27010188948783010a88c04a9a0b00072701829dbf89011e99c10180c30b000b2601a3c3edbd0109e3be49e50a00062b0102b8d69f97011daabc7fe80b0009018101071801688391e0f701138309990a000a38011032010581e583ede70110e508e90b0008130111fcaef087cf0110a508dd030300890f000a06010303030306006fa6d289010880e1468603030089030305ade4979b011882a379ab030300892500350101000100
      (by decide) ⟨260, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block16 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨421,1,false⟩],451,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block15 (.nil))
      21 515 0x385e69eb50104dba62ece0b00063e0118c6a3e69f010e91f250de0b000a1601039eb88f9d012ab5d7018beb0c000c510104f1a2f6bad70122f00b9d0b0008500101f1a5f8d30104cbea2ea70b00063d0111b2a4c5f9010de3be509b0b000a160106d9898dab0129aabb018af70c000c4d01208292b5f70120ec0b8b0a000813010a9fb3948b8f011edb0ae70b00083b016cd89c91010cbad04e9a0a00062901078e9cc6930125aff20187bb0303008910000802a50107c8eee999a7011cc30ac50b000802a50103d0d5f78d010bef934da10b000602920103031cf3a0bff2f113f3cab0a2d501f49e91829d19f0d2e1eb810deeaef492f504eed8e4c2d913ebb7a5dba10aebe1968b8516e9fbbebfb70deaa5aeef9b1ce783f087e313e7ade0b7c707e589f2dfbb1fe1bec3c89f0de292a4a7e704e2bc94d7cb0ad7b1bbd8c301d7dbac88a710d4b9eda0ef07d4e3ddd0d31ccecad0b1c713cef4c0e1ab01cfc8a1c0f319cbfcf2a9d704ce8cbaa5891ccac18b8ded0acb94ebedb501cbbedc9d9916c5a5cefe8d0dc5cfbfadf11cc2ae80c6b913c2d7f0f69d1fc0f299aacf16c19c89dab304c1efeab9fb1cbea4bba2df07c0b4839e911fbce8d486f50abef89c82a72723cdbb0185e90302008901f700062f010303000006f6f481819f011ad20aa50f0008130105ed84f88ab70119b60a96030300890303061200280101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block17 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨419,2,true⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 141 0x30303e49aa2bdbd0126870be40d0008240107f4e8cfb6b50122b50bbe0b000611010194b5c7f7e10120e40bac0b000a33010af5bd8eb399011d8a0b8b030300890a8fe9e8a08f011be70af3030300890c85cca9c1d1011b810aeb030300892d001101010301d19feab28d01168e0aa50303008902eebbe3eef70115e10a9e03030089030321005b0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block18 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],421,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block13 (.cons rankEightThird11component_90Block12 (.cons rankEightThird11component_90Block11 (.cons rankEightThird11component_90Block16 (.nil)))))
      21 134 0x1206010303020005018c01a597edaf8f01259f0bc40a0019018c0113060103030303050007899ff390db0120900ae31100083c0101f6d3e895010cd8c94cfe0b0006290105b3d8bbdf012689db0185ac03030089000000000303000003a6debbcf9b011ea10ad223000813010983b7d997d3011ca50ab0030300890303061200260101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block19 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨409,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 133 0xeb2ebeda9d3010efe08c1030300890303060001b5cfd9e10107ecef46b0030300890681faaae30117c6cd79f32d00081301028c85838d0107cab045da0b000726010c0401092d017eccaf9f0106f2a5448e0a00081301019eacfaab0106ddb843bf0b00071b01050401030306000296e3f4c90106aaa342ce030300891300310101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block20 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨409,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block19 (.nil))
      28 394 0x3fdf6f087010aaea74ba40b0006260104ecafbaf5011f8af60182b20c000a02e60166969bf9010a889a4aef0a000601eb01028281f4cd07f7f7ece103b0c4e3c9018ceb9efd068dcac1c103e9f0fcf507bc8db0bd0598b3ebf10893aee7fb05efd5a3af01a8a29a97079e9892ab0485a7f88f01e1ceb3c305b3eae78b039091a2bf0482e9d59701df9090cb05b1acc493038dd2ffc7088eb2a28b05ead8ddbf01a3a5d4a707999bccbb01fac78be507f0bd83f903a989fae10185b0b69506868fd8d903e2b6948d07b4d2c7d50590f98389088bf3ff9305e89abac701a0e7b1af0796dda9c301f888e8ed07edfee18102cfaaa0ab271e98d00181d7030201cc000701820107190104b89fa9eccb0113ca09aa0b000a37011031010cf89192bb0111a408f90a0008130108c9d894b8c30110e208ed030300890f000b060103030306000399fcd0d501089ee94789100006250103fdd7f9bf0118dcbc7b8d0b000a25017d97edaf01088ddd46dc030300890303088d9bb1ed0118a9977ac0030300891f00350101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block21 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨409,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block20 (.nil))
      24 529 0x2e981c2d6eb0123f30bb20b0008510101c29fefd70104dd892efe0b00063e0111a3b7e785010e979d51b00b000a160103f6dbdbaf012ac5d8018cfa0c000c600103ee84f5898b0121e80b9f0b00081301079af89880e3011fce0afb0b00084d0102c1a0f8bf0104a3912de8030300890eed84d5bd010ce9b54fac1a000614010303078f93cbf70126bca001890d000502bc010802a5010e8799c0f0db011dae0ad90b000902ca01a3eec689010c9bdd4eb10a000602920103030cc1a59c839d0c9dd781b5b10bd6bacc99d90bb2ecb1cbed0a80e5acc6d109dd9791f8e50995fadcdd8d08f2acc28fa118e2cad1bbeb18befcb6edff17f7e081d2a717d491e784bb16a28ae1ff9f15febcc7b1b315b7a09295db1593d1f7c7ef11a18b83868710fdbce8b89b10b6a0b39cc31092d298ced70ee0cb93c9bb0ebcfcf8fbcf0df5e0c3dff70dd292a9928b1dc2b0b8bed51d9ee29df0e91cd7c5e8d5911cb3f7ce87a51b81f0c982891adea2aeb49d1a9785f998c519f3b7decad909dfcbb4d0a309bbfd9a82b708f4e0e4e6df08d192ca98f318c1b0d9c5bd189de2bef7d10889f694fd9b2724d3970187e3030201f5000863010303000008ddeaf5cf93011bb60ab80f0008130109f4b693c5ab011a950aa90b0008120130d8c598f30118f00a8a0a0006130106000389f9c681010aeb964cc8030300890303058be0ec830120c1c20184cf0303008923002d0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block22 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨409,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block21 (.nil))
      19 163 0x6aa80b0fb8b012fe50cc4030300890f00055a01a4e6d6e50104fe8e31a20a00065a0118c6e99aef010efaab55ab0b000c180107aba7c2cd0132d9990193e80c000655010769010f0601051901030303060002a79ce794e30126ab0bd91000061301060003948884d10104ecff2fa5030300890303049a86a9b3010ec6ff51f41e000a160104d2a681d9012bd4fe018df00303008900000000030316001d0101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block23 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨397,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 156 0x14da88b18bc7010fb808d2030300890f00054c0188aae59d01088b9f47b803030089030302c7e1e4f70118a1dd7bde030300891f00067f0102f4f789990107e7db46e00303008907ece7c2cb0117b7917ac61a000727010c04010a2d01c6e485e301078cfb45900a000812016ab0a8ff0106f7bd44c10a000b1b0105170103d2d0f6e50106c2e243ce03030089000000000303061600320101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block24 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨397,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block23 (.nil))
      28 435 0x3a6a7feab010ad6b34cb50b0007039001d5a9dce1012083990184ad0b000a038f01728c90d5010aaf934bff0a000602940103031b86eaaaa1d905f29bd285dd1fdda8fccfe50ac8daa4b3e9078090f3eafd13f5d7c990810bd6cfc6998918cc969bbe8d0e81eeefb08f1af7b5c4d59312d8adc1de9b1fcdf497839f1c85aae6bab306f0dc8e9eb720dbe9b8e8bf0bc79ae0ccc316828da78dfb6dbecef1ff1ad8cbf9bc8705c3fda1a08b01fbb3f0d79f0ef0fac5fca306d1f2c385ab13c7b998aaaf08fd91ec9cb115f2d8c1c1b50dd3d0becabd1ac99793efc11780cde3a6d501ebff8b8ad91bd78cb5d4e106c2bdddb8e51e82abdeebe708eddd86cfeb4ed583d8f30dc49bd8fdf702f9f4aceff90fefbb8294fd05a593d686ff271f8db90183d0030201f3000901aa01071901098ee897aa9f01149609bc0b000a3801103201119198a4cacf0111e7098a0b0008130108888fdda6d70111a308fe030300890f000a06010303030306003fa69ec10108beda4892100006260105d8dafe830119bc907cf90b000a2601039b8e9af30108ad8c47e4030300890303068f89fcf9011987a47cab030300892000350101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block25 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨397,1,false⟩],463,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block24 (.nil))
      22 765 0x389828ebb0104efae2fd80b000602a7010ed888d7b1010ece8c52cc0b000602dc01060393011780cddea5e51182bfe195990586a3e6f4811bf5d7c7b7b51aecd3b3b8b914eec5b6a7ed08f2a9bc86d502f49bbef6891ce2d69e81e316e4c8a0f1970ae8aca6cfff04ea9ea9bfb303e19a95c0b71ad0cdf683eb0ed4b1fbe2d308d6a3fed2870bb9a5bfe5df05bb97c2d59316acbda687fb10aeafa8f7af0fa5ab94f8b309a79d97e7e71a98c2fb9acf149ab4fe8a83119badffc1dd0b9da082b1911c8ec5e5e3f91690b7e8d3ad1587b3d4d4b10f89a5d7c3e5038d89dda2cd19fcbdbde68116fdb6bf9ddb10ffa8c28d8f05838cc7ebf71bf2c0a8afab18f3b9a9e78512f5abacd6b90ff6a4ae8e93272beaa5018f8801f1000e039301058ab9a8c6df0122eb0bb50b0008130105c896f3a8970120c80b900b00094a018eb5e6830104b3d62ebf0a000703a501031d8306e3008207000616010586dfb1fb0127d18c018bbf0c000c03970109b7ddab91ef011ea00aee0b000802b60102d9a5cbb7010498ff2df70303008904efd392a5010ccaff4fc81a000602de010303030309ef84bcb5e914e6c688e5ad0bc9bf8fafb516c180dbdef90efeb4b5a2cd19f5f681d29110d8ef889c991bd0b0d4cbdd11c68cb1d8ff1cbdcdfe88c313a0c784d2cb1e9888d1828f16d5bcaac5e302c0f3e4e0a718aff6fdbfaf049baeb7d9f301e8928a8aab0cdfd3d6b9ef03c2ccdd83f70eba8ea9b3bb06f7c282f78f11ef83cfa6d308d1fcd5f0db13c9bea2a09f09bf99ffadc114b6dbcbdd850b99d4d2a78d1691969ed6d10ecec9f89aa519c68bc4c9e910a984cb93f11ba0c697c3b51196a1f4d0d71c8de3c1809b12f0dcc7caa31de89e93f9e713ddf9f187891ed5bbbdb6cd14cb979ac3ef2725e0fd0189e703020089000001fb000861010aa4a1f9cae7011ca10acc0b00091301f7fdc4dcff011afa0abc0a000813010d88929ecee70119d10a9d0b0006120106004acaeabd010b958d4ddb03030089030303acebb2b70121bfa70186ce030300890000000003032800250101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block26 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨397,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block25 (.nil))
      20 649 0x7afb686e6bf01319e0cdc030300890f000502b00188aa81910104f4fe32810a000602c20102b684a8f3010edefa56cf0b000802d501070284019ec6cee9cf16a0e4b1e1ab01e6f08c95e311e98def8dbf1396dafccbcb08f9e0e9e5e70edf84b9f7df04c28aa791fb19d2e593bcc90fb5eb80d6e5159b8ed0e8dd0afe94be82f90cabe1cbc185028ee7b8dba107f48b88ed9917f6a8ebe4f50bfcf2b1a7bd01dff89ec1d907c59beed3d117c7b9d1cbad18f586df89b90ed88ccca3d514bdb09cb5cd0aa0b689cfe90591f9809cf7159496e394d35aa2bdc98b10dcc0a0c0e7128a8dadfef307ed939b998f0dd2b6ebab8703b5bcd8c5a318c697c4eff10ea99db28a8d148ec1829c8509f1c6efb6a104e389e683af14e5a7c8fb8b0fd6eabfc8992733a3c201968401ef000602d3010902d101120601053f01060002bcbaf8ddb70127bf0bf00d000802b90101f3b3facd0104ffe230800b000602a6010a96cbdfa7010effa7539203030d000a01fc01030302cca7b8f89310af88afc8ff0fb6e9f2cc975beabefec30cce8ebbd5df1ab0efb2a6cb19b8d0f5a9e30addd1c1dc8f03b091e7f5a51192f2dec691109ad4a1c9a901bfd4edfbd50db1f8ead2f11b94d9e1a3dd1a9cbba4a6f50bc1bbf0d9a104f7e6c5efc912dac7bcc0b511e2a8ffc3cd0387a9cbf5f90ef9cdc8cd951ece94ffc11be49082a1990d8990ced3c505dbd0f4ecdb13beb1ebbdc712c693aec0df03eb93faf38b0fddb7f7caa70182b8c3fcd30a9a86ffeb0decfafdd0d706bfbba3e9ed14a29c9abad913a9fdddbdf104cefea9f09d19df9efaa7f30b849fc6da9f03d6dfecf3b5272cfdf60190800302008901f400061c01030300000bddc1bff49f0124fe0bc8030300890303061600200101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block27 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨383,2,true⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 146 0x30306a9dd9c8aa901279e0cb50d000a330106a2aadae0a10122e70c900303008906f9b487abc70121a40bf6030300890891d5a1a3990120a90bee030300892d000c01010644010cc88c9986b5011abc0ba10303008905fd98e8d6cf011a850b9a1a000620010ba9abd7fdc101199b0b930303008901dea485a1ed0118ac0b85030300891e00050101030100590101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block28 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],385,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block22 (.cons rankEightThird11component_90Block18 (.cons rankEightThird11component_90Block17 (.cons rankEightThird11component_90Block26 (.nil)))))
      24 134 0x56301055d0106000284d5dbbf0101c59b1da50d00075d01bbf408cf008206000617010fabe9a6f7010ee2a957f10b000c18010285f0e0850132d9fe01989c030300891000080c010c46010303050002afb2b5e9b7012dad0cad030300891300090101030a85dacc9bfb0127870bee0303008900000013001518010303050300140101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block29 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨379,1,false⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 87 0xb0401092e010295e1d0e50107b89046e00b0008130104c580bda90107a1d0468f0b0010320101d1afcc930106eab545990b000d1701f981c6b50106bef044a80303008900000011000504010303060300340101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block30 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨379,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block29 (.nil))
      28 213 0x6190109efb4a8d5a901159109d80b000a380110320105fa9a9ff8990112d409a50b00091301cbdfececf101128c0999030300890e000a0601030303030600018c91e2d70108f2a849ea1100072601cb9887c5011ad6fa7ff10a000a260102f2f1cc950108dfef49bc0b00072601acdbe5ff011a9fce7fa00a000a380104a6abc0f38101109608ec0b0006120106004db4cc9b0108bcb4498e03030089030301c4d0e0d10119b59d7ed11d000a240101f5b2bcbf0108979848b5030300890adcdaabbd0118c5c97db6030300891e00350101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block31 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨379,1,false⟩],469,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block30 (.nil))
      23 715 0x680b6cc87d101228e0bb20b00084c0128ab93c50104ceb92fcb030300891aa792e2cf010debac521800094d0107a18d95ed0129c284018ee30c000c4d0106a8a3bad999011fd80b8e0b00084d0101b2eec1f10104b2c02f810303008902dd9b95d3010d97c051b71a00061401030306d68fd2b90127c6c1018d850e000c610107e889d0b081011dcc0aec0b000813010b8fccb3dd89011c9e0adc0b000813010dedbaf5c981011aed0abc0b0007120100789fa6fb010bd8fc4fc50b0006290106e6ddb1b101238af60189e2030300891000080292010180cee69d010b97a54e9a0b00070291010312a880f9acc10a9aebc5b1e51a97e4e9ebad128acfb5f0d109e088beba8501d2f38abfa911cfecaef8f109c2d6fafe9505bc8ca180e71dc69af9b58b0dabf091bfd3059edaddc4f71d8bb7f2bdab14fea2bec2cf04e3f7d6cd971cee86af81bb0bfbc6fcd8b303eeb1c8ddd713ebaaed979f0bde95b99cc303b3cec1e5f71bbddd9a9a9b0ba3b2b2a4e303969cfeaa871fa6f6b0dbd91799e0fce0fd06ffb694ebc51f89c4ed9fe916defdf5e99d0ed1e8c1eec11ecee1e6a88916c1ccb2adad12bb81d8afff0aadeca4b5a31aaae5c8eeeb129dd094f48f0e9785baf6e10689f086fc850283a5acfed72721c5f00187ba01f2000a01e801030300007191f3a3010aee974de303030089030303c7a3c5bf079bfcb89b06f8c5ad930380b5afaf068ea08bfb0296908e9701f2d9838f05c7b1f5eb07b1deaf9903b9ceb1b5039697a6ad06eaf0998902abf285950680caf7f105dd93ece901e583ef8507b9eb928d03c1db94a9039ea489a106f2fcfbfd02b3fee8890688d7dae505e5a0cfdd01ed90d1f903d7bd8ba707ac95fe830788def2fb0390cef597069eb9d1e302a6a9d3ff0282f2c8f705d7cbbbd307c1f7f58103c9e7f79d03a6b0ec9506fb89def10198cda7df04eda69abb06d7d2d3e92720cac50186db0302008901e2002b0101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block32 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨379,1,false⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block31 (.nil))
      21 467 0x195d5d4c70104ebf133970b00065a01158ecd87d5010ec3d458d40b000c180106fc9aefbf013393920199c703030e000b03a7011206010501920106000589a695b6d10129b00c930d00085301038de7abab0104f59a31900b00064001079cd0b781010edfd0558b0b000c53010782c7d5c3012f8fb20193b10303008910000802bc0101b890eca9a90126de0beb0b000802bc0101cba193cd0104f29330e70b000602a901059adedae7010ed6bb54c503030d000a01ff0103030eae95da82931b92efb0e8bf1995e6c6cd970ab48485cbc3139ecc87fb9f04bce9c6f9cb02bfe0dcdea30fa4bab3c4cf07f3c99383e514d8a2e9ea9112db99ffcee903f9b7becd950ce3ffc0fcf119c8d997e39d17cbd0adc7f508e9edecc6a116c4ec9cef8907e389dbedb505e680f1d28d12cadac8b8b91bb5a2cae8950cd3c089e6c10ad6b79fcb9917bb90f6b1c5108a9fd5f0db01a8bd94ef871af1f0c2bbdf0c908e81ba8b14fad683e9e70698f3c2e893049bead8cceb1180c4afb39709cfd38ef2ad16b4ace5d8d914b7a3fbbdb105d5c1babbdd19eb8cb1e2f30b89a9f0e19f03d8b8d0a0b5272df4df0192b60302008901f700061c01030300000997f0d6c9a90124be0bd7030300890303061600220101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block33 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],381,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block28 (.cons rankEightThird11component_90Block27 (.nil)))
      35 123 0x30303ffeaadb1f7013def0df60d0006110108b3c6f789a30139bc0ddb0b0006110106a4daaf88af0136a30dc2030300890f000901010302cae6a981d3012edf0cfc0c0006110107fdf1acbee5012dc60cf2030300890303030306e69f84889d0129980cc803030089220039010105080103030500000000000800
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block34 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨367,1,false⟩],645,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 123 0x3030603000a6e01aac787e90107d7a147f30303008909df8da69b011785e57cc419000812012b96dcfd0107c08347a00a0010320101aedecaef0107878046a90b000d17019cd2ebf90106da8645b60a00061d01000100070401060003030492c290ff01069ccf4480030300890000010400811900370101000100
      (by decide) ⟨322, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block35 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨367,1,false⟩],571,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block34 (.nil))
      24 449 0xc32010bacdcc9b9ed0113a209b90b0008130109edbab3f8e50112d809ad030300890f0006060106039e010303060002d08cc183010997c54b840f0006260104e5c39f89011bc6cf0181fa0c000a02c80159c7bfd9010984be4ad40a000702a201031782fffaa6ad07849ee09e810aadecfdb9a91dd69cb4dcfd14aad7d58ba104abf6bb82f507d5c4d89e9d1afdf48fc1f101aafb99e7db14d3aad18baf17fcf8eea6d707fe97d49eab21f9e3c5f8cf11fb82abf0a315a4d0c98bcb05a5efaf839f1cc992fbc2b70ccab1e1ba8b0ff3fffed5b3239cafb5f98719f0ead6a7ab09f289bc9eff0d9bd7d9baa720c48790ddfb06f18e9b83e51a99bdd2a7b91dc38befc2e10dc4aad5bab50498e5f5e8d917c195ad8cad1aeae3caa7d50aec82b09fa914c09a8bf19304c1b8f1e8e707eb878f848f1b93b6c6a7e301c0bdd0cdcd14e8ed87f1a11ebd84e3c38b271b8dbb0181a90302008901f600086d0106d8dad4acb50110da08fe0b00061201060057c98a970108dfef4aa60c000626010384c792c5011a9fcd0180d80c000a250161c0818b0108b9b749cb03030089030305d68789a10119aca57fbb030300891f0005010105040103030603002c0101000100
      (by decide) ⟨285, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block36 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨367,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block35 (.nil))
      23 722 0x3794fffaad0120dc0ba50a000902d901abb7f8e50104c4f22fe3030300890ea1fabaaf010dced752e0030300891d0006059a0112eecae99efb05a0e5c7eac706e5a4b5a9df15f7c8c49dab0bb2e0fde7a71ac5858cdaf31c89c3fa9a8b0ebbded8e5d71684f0e09fbd08b78bbeeb8909fbcaacaaa1198deebb9ded0ec986f4e7e97ba1d3b3b502bfe0c0f2cd11d284cfe6991cb1bccea0c10ee3d7acec8d10a8969aaba502dab0f8f6f114f5d2e2e8ed07a7edc1b4b908ecacaef3d117fed0bde79d02e7d994f98311f9fda3eccf13bebc91abe705f0d6eff7b3188bf8d9e9af0abe93b8b4fb0c82d2a5f4931b94f6b4e7df05fdff8bf9c51590a39aed9116d4e288aca90986fce6f7f510d08eeeb1db0382a9ccfda70acbbbd4b78d2728ec85018faa01f0000e0398012597def9f5011ec80b830a00081301028c9ec29f9d011d950af20b00081201469afcc5f5011bdd0ad20a000802fa0101b3bb9df7010c89f650ea0b000702e7018ea8c7e501249de2018c800b000d2901f7efb581010bc68c4fbd0a00062901058dc5e3830122d2a40189d403030089100008028f0102c1fa88bf010b9bd14f850b0006029501030302f1ece783cb02b692cfddd701bedea191ef01838489ebfb1e99efa4b6b71dde958d90c31ce6e0dec4db1cab86c79ee71c8d99bbcbed1bd1bfa4a5f91ada8af5da911a9eb0deb49d17f3ede9f6d917b893d2d0e516c0dfa484fd1685858cdf890fc196c6ccb10f85bcafa6bd0e8e8880dad50dd2ade9b4e10ba7eaf4f79d0aec90ddd1a909f4dcaf85c109b98297dfcd099b958c8cd308dfbaf4e6df07e886c69af707acacaef5830581e9bab7bf04c68fa391cb03cedaf4c5e3039380dd9fef02f593d1ccf502b9b9baa78101c2858bdb990186aaf4b5a568bde8e2ab2ce3d1bcb70ef6c5e9bd2721d2f30188f30302008901f400062801030300030007190104e9edb6effd0115e909ec0303008903030600030303030618002a0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block37 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨367,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block36 (.nil))
      24 478 0x11060105019101060007f687e9aa85012add0cac0d000852017e8a9ee70104f2e631f60a0006400109c59bd0b5010ed8b456bc0b000c530102e5a0999f0130d4cd0195e30c000c039b0108b7c5bec1fd0128810c830b000902ce01deeeaff10104f28731cc0a000602a8011593c18fd3010ed69755f403030d000a01fe01030312c492bad8ef04a1ccf2fd8b02b3cfcce5c30ee897eea9df17c0e5c3beeb099e9ffbe38707b0a2d5cbbf13e4eaf78fdb19ff8f87f1e90bdcc9c0968509eecc99febd16a394bbc2d904a4d4a7b7e510d99cc8fc810eeb9fa2e4b948d9db88d50e9dfab983dd1ad2c2dac7f918e4c5b4b0b10ac1ffecd4cd139acdc1e9d904f887fa8df5038a8ad3f6ad0fbed2f5bac915d8f7869cd707b6b1bec0f305c8b498a9ab11fcfcb9edc71ad5ca8f82d30cb384c7a6ef0ac587a18fa716f9cfc2d3c302bce5ea95d10ef1ae8bd9ed0d83b0e5c2a519b7f98786c104fb8faec8cf11afd7d08ceb17c9fbe0eef9272fb4f30194e603020089000001f800086001058196cdf8bd0125d70bf00b0008130105ba8ab0fcc501239d0bc90303008903030600029a8efcc90104e1e030ae030300891397d9f5db010ea5a153e22d00061401030301e6e48591012aefe501918b030300890000000003031800290101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block38 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨367,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block37 (.nil))
      23 243 0x6460102abe281c7010dd2805efa0b00061401030306e4a29cd50130c88401a4bb0e000e570106b2bbe097850144fe0ebd0b0007019b01084401b3d1969b0104d78f35c80303008914efe4eed1010e85ae5ce319000a440104fcd7bdf30131c89e01a0d90c000e440103030303060001ed8dcab70104dfa634e3030300891285a3bfa5010e9df35bb420000a500107a0fbc1ef01329dcc019ea90c000e500107f6bea9f1dd0135a10d9e0303008903030600189dd6b30104e79234820303008915f8d1d799010eb5b65a8c03030089300006180105a8f9a3cb0132809f019c8603030089100006080103030200230101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block39 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨353,2,true⟩],521,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 156 0x3030796cca58fa10128fd0d940303008905d3e49887e70127970cf80303008908e1f8a0b3d90126860cef2b000c4f010a47010aa2dfbbc4f5011f940c9b0303008955e291c5cf011ed30c93190006200108e18d8ce881011dd70c8c0303008902f299b987ad011cd50bfd030300891e000901010304abe3c783df011a880bda030300891292b9ef8b0119b90bcc0303008903032000590101000100
      (by decide) ⟨260, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block40 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨353,2,true⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block39 (.nil))
      48 157 0x687e29ebdc50154d90fda0b00071101bde2d9a3d1014fef0fba0a00093501daaae0a8970148ea0f8d0a000611010188a9f7fde30143d40ef00b0007110189decfd3cf013ff20ed5030300890e000901010307d1f6d180930137840e8a0c0006110105faebf8bda50135cf0dfe0b0008240102b882a9cadd0130be0dd10b0006110102ce9689b3a9012e980dbc030300890303030313005d0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block41 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨337,1,false⟩],685,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 177 0x1bbd38ad10107d7b249b1030300890b8dfdcef3011786967f19000501840108210101c1e9bded0102b7bd29ea0b00064801078506a0008206000501010504010303060002b2d38aff0106efb047a00f000711018e9fd3c10106e3c546fb0a000937018e8ce7e5015d8c17bb03030089030306e106a7008200000303069b0687008200000000038484c0f70106baf0468e2e000617010501010304bba9e4b10105f7b744e10303008910003b0101000100
      (by decide) ⟨342, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block42 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨337,1,false⟩],609,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block41 (.nil))
      25 432 0x2c2b9d6a70109ebb84df50b000602900103030feffca2a1d30fc6acccfcbf0ef38da2b2970ec9bdcd8d830cf9afa2d39f0ccfdfcdae8b0bfcc0a2e3e30bd2f0cdbecf1bd9b782d1a51bafe7adac911adcc882e1e91ab2f8adbcd518e2ea8382f118b99aaddddd17e5fb8393b517bcabadeea112f5d083e68912cc80aec0f511f8e183f6cd11cf91aed1b90fff838497d50fd5b3aef2c10f829484a8990ed8c4af83851edf8ae495db1eb5bb8ef0c71de29be4a69f1db8cc8f818b1be8bde4c7a71bbeee8fa2931aebcee4d7eb1ac1ff8fb2d70a91e984faed09e899afd5d90994fa858bb108ebaaafe69d18f1f0e4f8f318c8a18fd3df08988b859bf5271dc2a80186fa0302008901f7000801be010fa4ecd28ccb01129809b00b00086d0102eef984a90109c3c74dc40b00075a01d9809dfb011ccad60186a60b000a270101abbb89b5010999d94ce50b000633010296bbd8df011bcd8d0185810c00064c01064a010619010303060012cfe7e7d6ab010fd708f80303008913000c2f0101e9a1abd70108aee54b840303008902a3fe9da501198cb10181fb03030089000000220009040103030603002e0101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block43 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨337,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block42 (.nil))
      26 210 0x2a190e0d5010498c72ff1030300891a93fbe8bf010cc9d652f81a0008390104e6a594dd0125dd83018fd30c000c390120d8baab010489922f09000501a90115fbbcda81010c9bb752bd030300890f00051a01a6bc9ac30124d2a7018eee0b0008018601030300030007190109a0fbdea8e30117e20aa30b000a380110320104d6e589c3d30114fd09ed0b000813010ee7dfd0829b0114ad09e1030300890f000a060103030303060002a1e7dfbd010a80984ea60303008903030591a1ddb7011e80c80187cf030300892700310101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block44 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨337,1,false⟩],463,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block43 (.nil))
      22 505 0x1e890f1cf0104d8cc33e10303008917f7b6f0ed010e89e559d31a000616010502a401f8e1c8870131c1de019ba40b00064d010901af01f4d8d688e30129840cb20a000813010ae1b9fcd2fb0126af0c8a0b00084d0147beaef70104dad532bc030300890b94aad6e5010e8fff57b519000a160101de9bcfaf012ed8a80197b40c000c4e017ba6a4c2d30123d10be40a00084f0101e588cadb0104cc9531ed0303008908cbb7b091010de4c156ad1a000a160104a2ac80f3012cbdb90195c903030e000a02b1010886b9afce8b0121a50bc00b000813010999999f85a3011fe10baf0b0008130107c9fbcd94eb011e990b8d03030089030306000388ddabc30104b19730d9030300890ed89bf0c9010d93c554ad030300890000030305c4e69b9d05c186f6f105b9c8ae9905b5e989ed05a38cd491059fadafe50597eee78d05948fc2e105929ff0cb058ec0cc9f05878283c70583a2df9b04f0c6a9bf04ece7859304e5a8bcbb04e1c9988f04ad939ba704a9b3f6fb04a1f5aea3049e9689f7048bb9d49b0487daafef04809be79703fcbcc2eb03faccf0d503f6edcca903efaf83d103ebcfdfa503d8f3a9c903d594859d03cdd5bcc503c9f6989903c886c68303c4a7a1d703bce8d8ff03b989b4d303b799e2bd03b3babe9103b1caebfb2727bacf01928d03020089000000000303028900250101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block45 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨337,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block44 (.nil))
      24 224 0x3030200054001d4d398db010da99b5fb10a00061401030301f1a9a0b1012ffcc801a59b0e000e580101b2afb694e3013a800de70b0008700101e49c8aaf0101b3ab1fab0b00065d01049a830af20500080d010c99c30a96008200000900051c01fbe6efb50130bdbc01a2ec0b000d690113060103030200051301e4ce8ef89b012ec40cf10a0008510102a7a786d90104cff3348c030300891785eed38b010defd95a9e030300891e0006180105dee39cc10130fac4019ca6030300891000061c010303000007d6f19cf483012bc80cc6030300890303061600280101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block46 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],339,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block38 (.cons rankEightThird11component_90Block33 (.cons rankEightThird11component_90Block32 (.cons rankEightThird11component_90Block40 (.nil)))))
      30 177 0x30302000c1201066301090601051901050004c0c99a85910142e70e9f0d0007019f01084401bbd9db8f0104ddec34da0303008902f8d4d7ad010e99c55ba6030300891d0006180105d887c88701328e9b019e900c000f4801030303060001c18088bb0104e59233f7100006420112e3cc86b1010eafb659f90b000c18010497b8e5930132d5fe019be5030300891000061c01030300000396e79cf3c90133c90d83030300890303061600320101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block47 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨331,1,false⟩],683,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 171 0x52701a1acbfc30107e99b4a860303008909fcbed0c90117bbd30180a01a00072601062a018d8fe4850107b7af498d0303008908deacb4ef0116a68e7ecf1900061b010001000504010303060002aaf9faad0106ffa847f20f00071101cbc8e5930106f3a247cd0a0008240101f296fab70106d58a47830b0006110102dc91b6d50106c9ef46df0b000617010501010304d8b6fce30106859945b1030300890000030314003f0101000100
      (by decide) ⟨341, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block48 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨331,1,false⟩],607,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block47 (.nil))
      24 225 0x1e798c0c7010a97b24f800b0007018801adacbf95011ec6970188eb0b000a270102a796fee5010a82a24ecf0b0006270105e48ff2ef011e86e70188960c000a3a01108d859497910112c209bb0b00096d01bfe196cb0109d9d54e9e0a0006270103e1d6c9e1011d8cff0187c10c000a270101cf9cebaf0109af864dbe0b0006330101ddfdb98d011c8d9301869b0c000652010650010a190113e180c2eff1010ffb0983030300890f0006060107040105270103d1bfe0b90108a8b84b840303008902b6b09dab0118f9a80181fa030300890000000003030626002e0101000100
      (by decide) ⟨303, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block49 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨331,1,false⟩],523,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block48 (.nil))
      23 465 0x1f797dab90104bbad31920303008914e097bbab010db287558e030300891e000602f4010a97f6e6aea70fe1c2a0daa31af4d995b29b05a6edd6d09705ffb0819e830bc8fbbbc9ff16dc92b0a1f7018ea6f1bff303f38cced5f109bcd88981ed14cfeefdd9e51a99bab885e11af1fce2d3cd05a491a3f1c910b7a898c9c11680f3d2f5bd12c0ef98b385188abad2df8108869acea8f90dcfe688d4f50ea8a8b3a2e113f1f3edcedd03edd3e998d509b79fa3c4d10c9c8580dacf11e5d0bb86cb01e1b0b6d0c307aafbf0fcbf0883be9bcaab0dcd89d5f6a718e0a0cace9f0392b58bec9b05f79ae982990bc0e6a3ae9516d3fd98868d018691d9a48903eaf7b6ba8709b4c2f0e6830c99a8cdfc81272896960193b603020089000001f70008370102c7a0dfcf0104a2a430a80b0006770103032b9807e3008200000a00055401cf92c0c70126b4c70190f90b000c3a0101da97b6f1010492cb3086030300891fa793c2d3010cb7e3539d1a00061401030302cde195f90125a7aa0190930303008900000000030300190007190101fd81b9edf90118990aaf0b000a380110320102b9b6c888a90115ae09f90b000813010f80888896810114dc09ec030300890f000a0601030303030605002c0101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block50 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨331,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block49 (.nil))
      21 274 0x3d7c2919bf9012cad0cd50b000851010183c8d69d0104cce6349d0303008906b989aad7010de6b35abb1a000a64010686a784c50130e7ae019cd70c00064e0108620105c8c7869ff90129e40cc00b000813010ab691f69ea10127880c980b00084f0102edf889950104d3fb320a000573010b97c997bf010dfbf1589a0b000a160101e9c1e6fd012fc4d20198e30c000c4e010288fadbdce90124a40bf20b00084e017cef95810104d6ea32a7030300891cd8babf83010e84bf579119000a160103c4ddd1c9012da4d30196f603030089000000000303000006dc9396c7d10121f20bce23000812014aedebc5990120ab0bbc0a000813010cc6f2cef591011edf0b9a030300890303061200260101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block51 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨331,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block50 (.nil))
      24 419 0x602d90178efecc1010d88ba609f030300890e000602c30102d487b7eab50cc980a0bea90b90b7e09d911585b0c8f18506e6de9fb9c910dbd7888dbd0fa38ec7eca503f5cd9ef79908f089d3a19312e582bbf58711acb9fbd3ef05fef8d2dee30d82e0baf0a701d59f91fb9b1cd6d1da830a91cfbaadf705d3f8c5cf09facce199c308c284a0f8ab12b6fd89cc9f0498aae094e30e8da3c8e8d70cd4db88c7bf01a799dfd2b306a1d693fcad1096cefcd0a10ede86bcaf8903b0c593b9fd0ab4acfbcbc114a9a5e49fb512f0dda3fe9d07c39bfb89910cbdd8afb38b01909786bdff14fa88d7e5e709ccc7aef0db0ec783e39ad50399c2baa5c90893feeecfc3272fac9501a6da03020089000001f5000a400105f5c0dfedd9013b870df70b00095801c3f9e2a5010da5cb5eef0a00061401030302909283ef012ffab301a4a80e000d690113060103030303060002af979980e1012fb00d800303008903030600018acb91db0104cec734c8030300890eb4d38891010debd55b8603030089370006180105eba391f30130eee3019dda03030089100006080103030200250101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block52 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨331,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block51 (.nil))
      25 400 0x30302000a1901059482d8a3e10161c910c50b000f7c01e4a1cdb7010bd8c965cd0a0008340106baa89ba5012c97b001affe0c000f34010747016ca6e6bb010c96d063fe0a00084801059bebb3f1012dc1ab01ad970303008910000c02b00101c79f87f1e1014cbf0f9f0303008903030612000617010001a2aaeffd010cdad361d80303008900000303030306c7bfee90a10193a285e8c50afdc9a7d48d05c9abbfacb113e9dc9adbe50eb5beb2b48903cd82e1e4d112ebc7ebf7f51091b8f7e4870add9b8fbcab14c7c2b1a7f30f93a4c9809708e0f2b1f4cb03acd4c9ccef0d96fbebb8b707e2de8390db0ed2c898d0d3099eaab0a8f71388d1d294bf0dd4b3e9ece307a281d2e19701ede3eab9bb0bd88b8ca58306a3eda3fda703c9deafe9b912e8a3b9fcdd07ffe7e9ada502cbca8185c910ebfadcb4fd0bb7dcf48da14fa1a3bde90fede6add18d0d93d7b9bd9f07dfb9d195c311c9e0f3818b0c95c38ad9af09bbb496c5c1048796ae9de501ad87ba89f7272edac401a99a03020089028a00080a0103030200270101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block53 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],333,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block46 (.cons rankEightThird11component_90Block45 (.nil)))
      27 403 0x30302000a190102f5c0d7cd9b015fea10b20b00077d01083501a6d9eb8d010bf1d064d90a0008350102f9b2df87012d99e501aeb50c000f350107480101f8f1d0f9010cbd81638b0b0008470104f6a4e6cb012dfaa501abd00303008910000c02ae0102d7f4ebe2fb014b900f8e030300890303061200051601060076fefcef010d84e560e80303008900000303030313aaba98c4fb0584969ad78712bcd6eadc9f0496b2eceeab10e1908f8ae702baec919cf30ff3ace1a28b01cd88e3b49704fb98f7b5bd0bd7b99fb889048db5c9cce10ae9d5f1cfad02b1eeedfba9098e8f95fdf501c48bc092cd08a0abe8959912a1df80f7c103fbbb8389cd11b3fbd38ee5038dd7d5a0f10fd8b4f7bdad01b290f9cfb90eead1c9d4d144adcbe6dd03f2bddfe8830acede87eacf0384dab1ffa709e0fada81f301a993d6adef0885b3feb0bb3bb0a8c5930797d0d0c7df0ac5e0e4c98511a2818ccbd109d7fdb6e0a910b49ddee2f513e2adf2e49b05bc89f4f6a708ea9a88f7cd272fb69201a7d903020089028900080a01030302002b0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block54 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨313,1,false⟩],711,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 168 0x30306000303060070dc94a70107b2e649f70303008908fa978cb5011698b4018087220007018701e6d7cc990107a68749d10303008903bc99ba8b0115f2977fc41900092401a6edc0850107869149850a0006110102eff48f9f0106faa448e00b000c170102f3f785890106b1d547ad0b0006190107010103049585fcad0105f1c445e30c00061301030304b9c1a7c70105e1b045c2030300890000010400811700430101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block55 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨313,1,false⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block54 (.nil))
      27 232 0x46cd98ed0109f4804fd70a0006330104e394f0e7011ddc81018a820c00066701060187010a190108aabfb9cc930110f109a4030300890f00066c010303060005ece7dbeecb01108a098e030300891300055701d1fbd995010380a62cf90a00052c01030bb407990082000002e5d8bddd011b82d90186ed15000822014bf3f2cb0108e5d34d940303008903bbff86c1011ab0fa0185d21a000b2b0105270102d3b4a3a90108a2e54c920303008908c1c5a3fb0118e8b10183f21b000826010303060046e087ef0107ee8a4b960303008906cdecaced0117ca9f01829a030300892200330101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block56 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨313,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block55 (.nil))
      27 191 0x6190107f8eeccdfcb0119cb0ad50b000a38011032010dea92b69dfb0116cb0a9d0b0008130108b4aacba3c30115f40a90030300890f000a06010303030306005a9eeeb5010ae2ac519f1000072901dda9e7ff0120a785018cdc0b000829010303000001f8cfadcf010acc8150ec0f000627010588e3e1ed011fe483018c840c000a3a010ef0c3c9f6b30113cb09dd0b00061301060002fbb286c1010aa18950ba03030089030301f980bfe3011ee39b018bad030300892300330101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block57 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨313,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block56 (.nil))
      20 973 0x7c5b7f6f4db0126af0c9d0b000850012097f5a30104bbf933de0303008913fe9ebce9010db3ed59cd19000a770104b1e6c6fb012fa9df019b9a03030e000c02dd0108e9a1b395d30123eb0bf80b00092601c3a5a8d5ab0122990be60a000813010bf4d0fdb9b30120c10b0a000522010303060001d9c3f0cb0104bebd32c40303008909cafdabe1010dbbb757c31e000c02a401129fa18c94d509af9da3b6c911a9fa97e3b108b9f6af85a50fbfacaf80e906cfa8c6a2dd0eca85bacfc505da81d1f1b90e8fb280b6f3059fae97d8e70d9a8b8c85cf04aa87a3a7c30bafbda3a38702bfb9bac4fb0aba96aef1e301ca92c693d705efd3e8fbaf16dab4c686a304faacf4ca8b15e58dd1d4ff038fdf8be7c313fabfe8f2b7029ab897b69f138598f4c19301dfe4dd9dcd12cac5baa8c16abde8eca911d59ec5f79d18dad4c5f2e10fead0dd94d517e5add1c1bd0ef5a9e8e3b117aada97a8eb0ebad6aecadf16b5b3a2f7c70dc5afba99bb15fadfe8def50d8adc8080e915c08caec6a3272abdf20197cd01f0000f02a401a3b6d38d0104c1d931d7030300891b8fd2fae7010dc58c568719000602a4010602a2010febc0e18dd318d1edabefff0fd2dcc7ae9718b9899290c30fa19493ef9f1887c0ded1cb0f88affa8fe317eedcc4f28f01d688f09ce50abcb5baff9101bda4d6bda90aa3d1a19fd5018bdca2feb109f288ede0dd72f8899ef509d9a4d481a11ac2ed82c88908ddafd3a3f51aaa88e8e8cd08c4cbb9c4b919f8c0b5a9d50893838685c119dfdc9bca9907fa9eeca6850cadb591d79b1593e1dcb9c70c94d0f7f7df14fafdc2da8b0be388c4b8e714c9b58f9b930bcaa4aad9ab14b0d0f5bbd718e3e79aeced06fea9ebc8d918cb83818db106e5c5d1e99d0b98dbf79ab313ff88c1fcdf18b29ee7adf52728cfa601958701f0000e02a201029cf2a9f30104b18d31b4030300890dbaad83d9010d93a855cb030300890000030303030c92d7a1efad03efa8b4c2810e9a8be5a2a905f6dcf7f4fd12a8f4ec88a10a85c5fedaf514b0a9afbb9d0c8cfac28df115b483d194db0d90d4e3e7af17bbb894c7d70f9889a79aab58e08ff2cf13a6f2ae80a302e094d3a5cb15aea6f1b39f0d859ba4a4b704e1ecb6f78b0f8ccfe7d7b306e9a0faaa87139bb8eebdab0af88a818fff15a2edb1f0a70cffbec4c2fb16a6c7d3c9e50e8398e69cb918adfc96fce1108acda9cfb501cba492a7d91499b6b0b5ad03d2d8d5dad516a0eaf3e8a904d6b2f7b49317a4c595c1e706dde7bae78f19abf9d8f4e307e1c1dcc0cd1aafd3facea108e59bfe9a8b2727b9f901949e03020089029800060801030302001f0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block58 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨313,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block57 (.nil))
      26 478 0x1206010303020005039d01a8b2beb1a301328c0daf0a00095001dca3c5b10104abec3687030300891398ccbdd3010d83c55dd119000b039c01f9dda5f9012f9cbc01a2970b000e039c015ed4a6b5cb012ef40d830a000802ba0101dd8dbaf70104b0a6350a000502db0108f9ecf8e5010d90f35d830b000a02cc0103030e92ee93bea90ddcd68ff8ed0cf0a688edf50cba8e85a8b90aab95f3cd8d09f4fdf087d10988cde8fcd908d2b5e5b79d13e8a8afc2bf13b290abfd8312c5e0a4f28b128fc8a1accf1080d08fd1a30fcab88c8be70ede888580ef0ea7f081bbb308b19fcfeeeb07fb87cca9af078ed7c59eb706d8bfc1d8fb04c9c7affdcf0493afacb89303a6ffa5ad9b02f0e7a1e7df0e86d9ebf3810dd0c1e8adc50ce491e1a2cd0cadf9dddd910a9f81cc81e509e8e9c8bca908fcb9c1b1b108c6a1bdebf513dc9487f79713a5fc84b1db12b9cbfda6e31283b3f9e1a706b7a9ac90c9068191a8cb8d119783f2d6af272fbb9a01a19003020089000001f9000a630107f89df7818b012c970ced0b0008130106bc8eced4a30129a70cc4030300890303060061b8b1df0104b8f934af030300891896fca19d010daaec5ada03030089300006180102a8d88af7012fb086019d8d03030089100006080103030200290101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block59 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨313,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block58 (.nil))
      22 204 0x75201c0a1e4db0103d2bb3bae0a0006390104febd0ef70082070006180105d0cbd7d3012ad7f101b28b0c0010470110c0a0a2e30150f20fd60a00077a0107350101bfe995d7010bdff564bb0b00093401ccda80c5012caab001ae800b000c3401062e01030306007bf688e3010c8e8262fd0e000840010488aa9be9012d80f701abb70c000e400102cbbccaedeb013eb90eaa03030089030306000288dce9cf010cb09461c71e00061401030301f7ddb8cd012d9fee01a8fc03030089120006080103030200230101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block60 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨313,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block59 (.nil))
      22 158 0x6600101a9dbf4a1010bdbfb6e820b00062d0105e48ba2a3012393f101bec80c00102d0101e9b8c8bb010c8c986d850b0006390102cdaac0910124a4c901bcee0c000c5e010640010a190105b2bdd8a8a301679711810b00061801060003030303060068d6c9d70103bc883ca903030089030308e48110a300821f0006180105db81b0ef01298c9e01b4fd03030089100006080103030200210101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block61 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨311,2,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 387 0x301000a4701ec9ba9aea50128920dee0303008904b6df8fe4ff0127bf0de6190006200107dab2b9bcf101269f0ddd0b00052801da97fdd0dd0124f70dcc0a0009280105230106b7998bc2ef0121ca0da40303008905f19a868d9b0120e40d951a0008230103efe0c6fed9011eeb0cff0b0006100121e3aac2df011da60cea03030089030303030ab6f3beb7df09c8d9dbfddb07eca69789d306fe8cb4cfcf02d78bc8adbb01e8f1e5f3b70cbea0ffaf0eb2fdf4fc9b0dfbf183df990d8dd7a1a5950bb1a3dcb18d0ac389f9f789069c898dd4f505adefab9af103d1bbe6a6e902e3a283ece505f192d7f79d0582f8f5bd9903a6c5b0c99102b8abce8f8d0da68498a3e90cb7eab5e9e50adbb6f0f5dd09ed9d8ebbd909b6909d9ed708c7f6bae4d306ebc2f5f0cb05fda993b6c701d6a8a794b3688ec4daaf0ea0b4b69d970db29ad3e3930cfb8de2c6910c8cf4808c8d0ab0c0bb988509c2a6d8de81098b99e7c0ff089d808586fb07e5f393e9f927099807a406dc030200890285005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block62 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨311,2,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block61 (.nil))
      47 155 0x5c6c2bca59301579410f20b00071101f3b5a599bf0152a910d30a00061901087f0105d5ca90cfc30146f30ffd0b00071101a2baaba8d501458a0ff00a00092401f2a8b4b78d013ebc0fbd0a0006110106d39989c8d9013bc10fa50b000a33010780b9faf9910134e50ef80b00051e01b5d5ad95f70132bd0ed70303008906b9c3eda9c90131830ecd030300891d000701010301005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block63 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨293,2,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 387 0xb4701fac7e1c0bd012d9d0edb0303008905eacbaee8a7012cbf0ed21900075a01ce9eb881a9012b8b0ec90303008958cb8e80b50129cd0eb7030300891c00060101052201aac0edafb70125ea0e8d0303008901b4fbe185e30124f70dfd190008240101ace8cfc3d10122df0de50b00061101048a8ef6ab870121810dcf0303008903030303098ba7ffcaf707e9c3f7f1c305a5fbe8bedb048497e0e5a70b9695f6beb309f4b1eee4ff07b0e9dfb297068f85d7d8e30c9bccf1f8910af9e8ea9edd08b6a0daebf50794bcd392c16bc8acd3bd0d84d6e192990ac18ed1dfb1099faaca85fd0581a49abab503dfc092e181019bf883ae990db586b7ecf5078c9291adf105eaae89d4bd03a6e5faa1d5028581f2c8a10891c98ce7cf06efe5858e9b04ac9cf5dbb3038ab8ee81ff0a9cb783db8b08fad2fc81d706b78aecceef0595a6e4f5bb0ba1edff94e90a8089f7bbb507bcc1e888cd069adde0af990ca7a4facec70b85c0f2f59303d795d0fcb1270aad07dd06ff030200890287005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block64 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨293,2,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block63 (.nil))
      47 153 0x2c3dfb1e0db01629911f60b0006100149e487e3e7015cdf11d60a00061901087b0102f99abed0ab014ff010fb0b00060f0109bbebed014dea10ec09000823014f9d9d94e50146b010b70a0006110104ccc1b98a91014386109d0b000a320115ffaeae89013bbd0fed0303008905d6ae9bd0bf0138ef0fcb0303008902e6a5d8b68101379e0fc0030300892c000701010301005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block65 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],295,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block60 (.cons rankEightThird11component_90Block53 (.cons rankEightThird11component_90Block52 (.cons rankEightThird11component_90Block62 (.nil)))))
      35 177 0x30303d6b6a8eff3010196c513a70e0006200171bc9cbb91010185f412e30b00050f01c7f7a680ab017fde12cd030300890e000701010302d8b0bca6f5016d8f11ea0c0006110102e4e4dbd9c10166f311c60b000612010303429efcbb87015dea11920c00065401340101083d0105000303030305006688f8830103ab943d9b0303008903030a81be11c300821f0006180102feecdbdb012899e801b7d303030089100006080103030200190101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block66 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨283,1,false⟩],775,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 338 0x188a0c493010788ab4b8503030089069d8b9aaf07fae4b1cb0bb696e0830d93eff79f068784edeb07e4de85870ba090b3bf0cfde9cadb0decd696a90fcaafadc503a4b8debd058291f5d90dd6cfe9e50fb4a98181038eb2b1f904ec8bc9950daac390dd0f889ca7f902e2a5d8f104bffef08d0d94bce4990ef295fbb502cc9facad04a9f8c3c90598e58f9706f6bea6b30ab1f0d4eb0c8fc9ec870582dee2d306e0b7f9ef0a9beaa8a70bf9c3bfc30ce8b08b910ec689a2ad02a092d3a503fdebeac104ecd8b68f06cab1cdab07b99e98f9271599830181fc030201db0006190107290198d7f0df0106c1b549b00a0008120174f8d59d0106afc6498e0a000c2a010495a0b98b0105fd9647e90b0008130104b3908ded0105de94478a0b00061701050101030184e396db0105aec045f30303008900000303019fc7e1fd010fc99c78a30303008903032500490101000100
      (by decide) ⟨387, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block67 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨283,1,false⟩],675,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block66 (.nil))
      32 428 0x9f3dd95c5990110a709aa030300890f000852010184a4f0f301099384508a0303008908f6b8bcd9011bb98d018ada1b000c270102f2cc84d50108d8dd4f870303008905eda0abbf011a8a990188f71b0006480100010006040103060003b084acfd010897954de00e00051d0103030308af06ea00820000000002f78f92c3010889894db80303008903c38fd48901189b9d01869003032a000602820101b0c0c2a70107e5e24ce80b00052101bdc5f0f50117b1a701858603030089000001de98b0a50107d8d44cc10303008904e69abd890eede086ad04d3e6b6b50edbabffd904aefea98d0eb6c3f2b1049ccaa2b90ea48febdd0bddd1b7df06d0d4cfe30bcb9db18b06bea0c98f0ba6b5a3e30699b8bbe70b94819d8f068784b5930ab7fcfbeb05ab8093ef0aa5c8f5970598cc8d9b0a80e0e7ef04f3e3fff309eeace19b04e1aff99f029af1c5a10ca2b78ec50288bdbecd0c908387f101e3d5b1a50beb9afac901d1a1aad10bd8e6f3f50992a8bff70485abd7fb08fff4b9a303f2f7d1a701acb99da90bb3fee6cd08edc0b2cf271789fc0184c203020089000001f0000501010301003d0101000100
      (by decide) ⟨337, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block68 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨283,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block67 (.nil))
      22 930 0x2bce796c1e10115d50a9e0b000904d0019c9de6a90103e48b300900050590010cc2d2f0fb010baca254ce030300890f000604910105a0e28ab6b702b1c1848ef31894d4dac5eb15a5b3d49ea706f98eb4d8d30489edaeb18f19ed8184e88716fddffec0c315c68fbbace112d6eeb5859d0cf8aca8b6950a898ba28ed1179ebbe5cefd14af9adfa7b90ed0d8d2d8b10be1b7ccb0ed1acf94ba93b517dff3b3ebf11281b1a79ce90f9290a0f5a565eb81afd119b89fde8e8d13d9ddd1bf8510eabccb97c10fb2ec8883df0cc3cb81dc9b06e588f58d9303f5e7eee5cf118b98b2a5fb0e9bf7abfeb708bdb59fafaf05ce949987eb0496c3d5f48901a7a2cfccc5178ab6a683bd149b959fdbf912e3c4dcc8970ff4a3d6a0d30ebcd3938cf1272284e60192c601f0000e028f0102c4a9f69f010afab653e60b0006029b0103031ba2bea594ab01dab2b9e5b706d5efd0bfcf0993ce9becdb15c8a794ce97188685dffba37bd8bff9bb03b9b78ba6c704d8a6b0fd8d079684fcaa990c91c29384b10ecfa0deb1bd1b83f9d792f901bbedebe48506b7ab82be9d08f589cdeba90fcfcbb686d1128daa81b3dd1788e7988df519c6c5e3bb8109f5b4a5c0bd0cb392f0edc911aed087c7e113ecaed2f4ed158b9df8cbb317c8fcc3f8bf3ecfa3f6d702fcadefa3e30fb186e8859f11eee5b3b2ab16eaa2ca8cc319a88195b9cf1ac6f0bb90957ee4cfe1a105faa1e6bbb908b880b1e8c509d6efd7bf8b0c94cea2ec970db3bdc8c2dd2720efa201919301f0000a02f80103030000030306000a190101cbd7cfc9810112d609e10b00071901055901060006fbdfd891890111e409ca0d0006130106000280a896850109fb8e51f00d0006270101e8e6838f011df1ac018de803030e000802950102b097cac301039eff2eec03030089030314b508b30082000003030303149a90cdd0dd1bd1aeaf9df10ccbb796ef991482d4f8bcad1ba2b784f59104e5a28af9a513d3ddce93cd1b8afbafe0e17297c4feab08a9b5a6cbbf1797f0e9e5e75adbefe9fb07fabdfca2df0fb1dbddeff32be4c5c19b07e382a78eaf168b8aeaebc71dc2a8ccb8db0ebcb1b48a8315f3cf95d7971d93b1a28ffb06d69ca8948f15c4d7ebaeb71cfbf5ccfbcb02e391e299950a9aafc3e6a91988eb8780d102cbd68d84e509ebb899bdc911a2d5fb8add029cdee2dc8509d3fcc4a9990dafcbb58fe314e6e996dcf705e0f1feae9f0d988fdffbb310f3ded0e1fd18aafcb2af911c86cba395db271d96f8018cc603020089028f00290101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block69 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨283,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block68 (.nil))
      26 427 0x6190107f9bdffc989011ca70b9b0b000a38010c3201051301b0fedee7b90118fe0ae10a0008130102c3dc90bbd101189e0ad3030300890f0009060105700106000ba2950135ff100900052201030300000400055801edd409e400820000000020cc87dab7010bf4bb55b81500083a010297edf0a50123ddb20193ff03030089100008029f0102a5dac7e70103f3f5318b03030089219c8bb1b5010bdbe055830303008900000303030308bddab4f2b913dd90f8dcbd0efcb2c795c51a9be98affc95a97b2c0dd0bf9cdf6aae10798efc4e3e912b8a688cded0ab89bcdf5af15d7d291dfb310f6f3e098bb76deeae7bf02d4d8cbc3d30df48f8fadd70993b0dde6df14b2e7a1d0e30ead9dfffb9b19ccd4c3e59f14ebf6929ea704ebe19cedab06c9dafdc9bf11e991c1b3c30d88b38feccb18a7e9d3d6cf10a7df98fe9127caa3cd9516e6b7aba19d06e6a2b5f0a108c49c96ccb513e3d2dab6b90f82f4a8efc11aa2aaecd9c512a2a0b2818702a28bbcd08b18e0f8c4a49308e0e3cef39760d9949ad90c808fd884dd0480859dac9f272393a20193a20302008902950006080103030200290101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block70 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨283,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block69 (.nil))
      20 499 0x697879eb1b9012ab70cee0b000902b301f2ffd6910103f8c63609000702b30105dd980bd205000502cc010502aa0115afc1dbfccf01b9d8e689eb05fe95b6f8a308a0b3dfafbf13cbcba9c3cb15ede9d1fae7049a9f84bf9f06bcbdacf6bb07cdccc1928909efeae9c9a50eb4a7bab7dd10d6c5e2eef905e9d68ed985088bf4b790a10cd0b187fed90ef2cfb0b5f502a1e9a9e6fd04c487d29e990988c4a38cd10baae2cbc3ed3df2f7adf902e0919fe59507a4cdf0d3cd09c6ec998ae90ad7fbada6b70cfa99d5ddd311bed6a6cc8b13e0f4cf83a708f484faedb30b96a3a3a4cf0fdadff4938711fcfe9ccaa3138e8db0e5f115b0abd99d8d03dce18be1c505feffb498e107908ec8b4af09b2acf0ebcb0ac3bc858799272bf29b01a39c03020089000001f6000a640105a4a6a6bea10127d20cc7030300890f00051901e1ffdaa0a90125e90cb40a00061901060003030303060001fae7b0c9010483dd35920303008903030884f30af300822000061801048fe2d191012c878d019fb70c000e3e0101fbf885bf010487a834a00303008902a5dca1bd010c95f95ac01a000a3d0101e1a6d6b7012c8f9c019ce10c00062701083b01749ee68101048cc433fb0303008905f7ba9283010ca5cc5a8119000a1601039bc9a589012bd1a3019bf30303008900000000030316001f0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block71 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨283,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block70 (.nil))
      25 445 0x110601057401060001f0eba986b10137b40e880d00084a017289b78b0103d7e238ed0a0006380103b3ca0dbf0082000009000502fb01cdc4a2e3012a8ce801aac7030300890f000b02a801b4a9dfcdc90133f10dd90a000902bb018dd9aec7010b9ca261ea0a000802bb01030314b1e7b198f303c08c87ba9f0af3e7faccf70ecdd5f496a30cc3b2b0dcff109da0aaa6ab0385b2fa918306dfa0f3daaf12f1fcc293850280a198b4b109b3fd8bc7890d8deb8590b50b83c7c1d7910eddb5bba0bd01c5c88b8b95059fb684d4c10ff2a6e487a913cc94ddd0d506b4a7adbbad0a8e95a784d90883f1e3cbb50bdddfdd94e11391bbd0a7b9029fe0a6c8e50eb2bbf581bb128ca9eecae704f4bcbeb5bf08ceaab7feeb06c486f4c5c70a9df4ee8ef311d1d0e1a1cb5ff5b7c2f70cf2d185fbcd10ccbeffc4f903b4d1cfafd1078ebfc8f8fd13a19b97b1d302afbfedd2ff0ec29bbc8bd5272ad59f01a9b903020089000001f8000a530104c4b2ead8890130ef0dc20b0008130107c8e5e7b6f1012dd80d97030300890303060002a9eed8af010bc8805fb21e00061401030302e2e5808d012ba1d901a59c03030089120006080103030200290101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block72 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨283,1,false⟩],373,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block71 (.nil))
      23 447 0x74f01bec696f90102decb3eb70a00063601089be216870500061101050101030d95ea0fb5008208000e03ac015e85c599f10159bb10be0a0007790108330189c5fdcd010cd29169d30a0006330104e4eeb9a70125f6b401b6ff0c000c3301062d010540019f9cdad1010d88fc688b0a00062d0103abe4a4b301279af401b4a50303008910000c02b40107818bf699e90145890f890b00061301060001bc9dbaa70103b3ce3b9e0303008903030a9aec108b00821a000601ff010303098082e995f90ef4a8ecf1fd07fff3f5ef850df499f9cb8905ffd68fa19d0bf3fc92fda104ffc79bfaa90af3ed9fd6ad04bfbfe2a6ef0ab3e5e682f303bfb0eefffb09b3d6f2dbff01bf9388b29307b3b98c8e973f84958b9f06b3aa98e7a30e9bbad383db01b2dfd8a4df0d9babdfdce732d0e4fdeb0b9b8df98eff118fb3fceb830a9aff85e88b108fa589c48f09daf7cc94d10fcf9dcff0d508dae8d8eddd0ecf8edcc9e106dacaf29ff50ccef0f5fbf905dabbfef9810bcee282d585059ab4c5a5c70b8edac981cb049aa5d1fed30a8ecbd5dad703da9e98ab9909cec49c879d039a96ded7df2728908801b1da0302008901f500080a0103030200230101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block73 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨283,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block72 (.nil))
      25 202 0x3e2eea184a10101a8d114a70c0007019f010675018203030295f465e10800080d010d9599228905000b280108600195b88f9b0108bac973da0a0006210119afdc18dd008207000a3201618be5b30101d58b429a0a00063f0104ffa22989008207000817011b858016e500820700085f010641010b1901c0aba789f101728f11f10a00061901060003030303060001a7c8df8d0102c0cc3fb803030089030307c1e6198d0082200006180105c0c88bf50121a9db01beaa03030089100006080103030200290101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block74 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨281,2,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 389 0x301000a4701dd91ec80850131960fac0303008905ddcbbbdeff0130b00fa21900072001a196e4dad1012eec0f0900055b0104fc949e80bd012d9e0f86030300890f000901010301f5a3adb9cf0129900eda0303008902eea9d88bdb0128940ec91b000824010683dc9ffff90125e20eb10b0006110101cbfafdfb9f0123f20e99030300890303030305caf08099bf09cfd88ab8fb05a8b68fe1a309ad9e9a80df04e3c2aef0eb08e8aab990a704c188beb8cf08c5f0c8d88b0ac8a4cde7e9029c9ac8f0d50aa5eaddafcd01f9e0d8b8b909e0f6fcbf9501b4ecf7c88109bebd8c86f90192b3878fe508929bd9eded0c9783e48da907efe1e9b5d10bf4c9f3d58d07aaee88c5990bafd692e4d50788b4988cfd0b8d9ca2acb95ede98a5c704e3c6a2c5833ca4a7edab04c18cb28ce70ca8a2d693c303fc98d19caf0c85e8e5dba703d9dee0e49305dc92e5f3f109e0faf093ad05b9d8f5bbd509bec0ffdb910bc0f584eaef0394eafff3db05979f8583b9270ba108880798030200890286005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block75 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨281,2,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block74 (.nil))
      47 153 0xac786eeb3016ae212d80a00072a01c1d5f8ed9f0164eb12b60a00061901087e01058cfcac8ca30156ec11d70b00061101029288fff4b50154cf11c90b0009240184c38fefed014cc211900a000711019acfdcceb90148f210f60a000a320104d6f0a5fbb10140d510c40303008905adbfe99d97013dea10a0030300896790b3e5e9013c861095030300892c000701010301005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block76 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block65 (.cons rankEightThird11component_90Block64 (.cons rankEightThird11component_90Block73 (.nil))))
      38 150 0x291c294f4d90101c1d915c60c00062201060002000a7a01053a01ede9b0e0db0101a9ce14bf0b0006220101b8aec787c9010196ef13f70303008902f186a39e9301018ff413e0030300892000070101030184b9dada8d017af812f60c000611010496af90f6b90173f712d00b0006120103037d99a486cf0169db129903030089030312003b0101070a010303050300060101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block77 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨277,1,false⟩],825,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 330 0x30350f7a1930106c19b49f30303008908b589fd8f0c90a2a1ab02f9e781c306d4ffa5df08d08cf2cb0caba596e70394e9f6ff06f0829b9b08ddceada90cb8e6d1c503a2abb1dd06fdc3d5f908f8d1a2e50cd3e9c78103bdaea7990798c6cbb509aed78ddd0d89efb1f903f3b4929107ceccb6ad09c9da83990da4f2a7b5048eb787cd07e9cfabe909d79bbdf70db2b3e293049bf8c2ab07f790e6c709f29eb3b30dcdb6d7cf04b6fbb7e7089293dc8309ffdfee910ddaf892ad04c4bcf2c5089fd596e10a8da1a8ef0de8b9cd8b0fd685df992713c3d2018080030201dc000a6a0101e6c3c5c501068de048cc0b0008400102fea2f8f9011be30de90303008903030000030308e107da00820000030307ee07ab0082000026000829013b8ba4f50105bdaf46d30a000913019ed68f910105a6e646980303008900001000070101030100410101000100
      (by decide) ⟨412, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block78 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨277,1,false⟩],711,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block77 (.nil))
      34 213 0x303060003030600549cb7b30108aded4ecb0303008908c3d0f899011989c70188902200062101028cacd38d01089fba4ea20303008907fdd9f0e70118deae0187c91b00084d0101ae87e3a30102d3e52cea0b00067a010cd60888008200000af0968fbb0117f2920186be140006200166bdcd8b0107edfe4dab03030089099488c1810117c9fb0185f91a000d2701aef590bd01079bf74bec0303008904dabbacb70115d3e50183af030300890000200008010103eef386b10106d3bb4a95030300890303030306e506cf00821900410101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block79 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨277,1,false⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block78 (.nil))
      26 415 0x30302000a19010ecaf6e8f78f01138a09ee0b000a0185010303060008fa9accf5e701129509d70f00086c01019f9cf6f90103b29f2fe40b000633011cef08f2008200000303028a98eec1011ec49a018fac030318000802a101000001d8efe2a70109f7f952820d000702a101e4ca9395011de7eb018e88030300890f000602990158f5b6cbf70110d409b60a000601fb010601000501e40164a3e5dd0109acb350f9030300890addff81c103decbe5e503cbacb7ed0ab7c0a5d10391ceae8509fde29be909eac2edf102eb8fd2950d96fd8de70697c9f28b0684aac4930cf0beb1f705caccbaab0cb6e0a88f0ca3c0fa9705a48ddebb049db29cf30b89c68ad70af6a6dcdf03f6f3c1830abcc8d2f703bd95b79b03a9f689a30a9689f78706d6b0a9990dc2c496fd0dafa4e98506aff1cda90cf5c6df9d05f693c3c105e2f495c90ccf8883ad098faeb5bf028ffb99e301fcdbebeb08e8efd9cf05a9968be10c95a9f9c508d5d0abd7271c859a018c9903020089000000000303060002a88cb19b0108f0ea4ff403030089030303030a8d079c008201fd00310101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block80 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨277,1,false⟩],571,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block79 (.nil))
      23 471 0xc32010a85da90c9970119c30aef030300890f00051f01a987adcedf0118e10ae1030300890e000a060103030303060001c0c193f3010483e531ee030300891aa8dadbd9010c8bb156ae20000616010502fe0199bbf78b0124c0ba0195cb0b000c3a0102dae395a90103fedf31cf0303008908a1cabafb010bfc9e55f81a00084c0104b994d8910123f4dc0194ed0c000c02c401058ef3f599ef0116910aac030300890303060020859fc70103eec931b003030089079393b8d5010bcbdc55c32c000801f80102c590a4f902bea7999d02b0d581e502a9ebf6890287debbbd0280f5afe101f3a398a901ecba8ccd04ccf1fdaf04c688f1d304b8b6da9b04b1cdcebf048fc093f30488d7889703fb84f0df03f49be5830394dcc0fb038df3b59f0380a19de702f9b8928b02d7aad7bf02d0c1cbe302c2efb4ab02bc86a8cf059cbe99b10595d58dd5058882f69d058199eac104df8caff504d8a3a49904cad18ce104c3e8818501dcc784c701d5ddf8eb01c88be1b301c1a2d5d704a1dac6b9049af1badd01b3d0be9f2722e395019490030201cc000a3a010385dca0fb0103ddcc30f30303008918d6d5a2f1010b98e654da1a00061401030303a8acb4f30121cab30192db030300890000000003031800270101000100
      (by decide) ⟨285, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block81 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨277,1,false⟩],493,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block80 (.nil))
      21 250 0x55e0d79d010bb1975f0900055201057d01a0e5def7012abbb901a4fd0b000e7d0102bc8697aeef0128c00cd80b00081201389bead0a70126d10cc50a00091301d9b0fea6af0124de0ca0030300890e000501a501e9818c8d01019abd1f810a000601a50103cfb80cb80500080d010bdbb70bc10082000009000576019fadf6df012ae4c101a1930b000f2d01ca9ea0b3010be6f05bbd0a00092d019984e2b9012ae2d7019eb90b000e2d0101cda0b6cd010be7ad5afd0b00061401030304b8f0b1e7012b84bc019dca03030089120006280103030003000719010197acc484c7011cf50bab030300890303060003030303061800260101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block82 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨277,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block81 (.nil))
      26 443 0x110601056801060003c0cef8abbf0138ce0e9b0d00083f0153c5958f010ad58363c40a00093f01f2da9acd0128f0f401acb3030300890f000a02a801019bb5abaee70135800dec0b000802a80177c2d1c9010ae48262f10a000a02bc010af7f8f0d9dd0adc9bde9af10aa4e1b99d990a8984a6dead08feb2caa49108e2d5b7e5a508ab9b92e7cd088fbe80a8e1128bc8bd8bab11efebaaccbf11b8b185cee7119cd3f38ffb10928296d5df0ff6a58496f30fbeeadf999b0fa38dccdaaf0c9ef5c9eac70c8398b7abdb0bcbde92ae830bb080ffef970aa5afa3b4fb0a89d290f68f09d297ebf8b709b6bad9b9cb13b2c5969c951396e883dda912dfaddedfd112c3d0cca0e511b8feefe6c9119da1dda7dd10e5e7b8aa8510ca8aa5eb9906b2a2d6c9e30696c5c48af705df8b9f8d9f05c3ae8cceb30fbfb8c9b0fd0fa3dbb6f291058bf3e7d0db2729b09d01aba3030201f3000f580185ddcbc8e70131f60dd50a0008130104d082def3bf012ed60da90b000845010297c192e1010ba5f560b50b000617010303030314b096a4a8a3012aa9a101a71000051b01081e010303000006f1f1c29697012bad0d800303008903030616002c0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block83 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨277,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block82 (.nil))
      23 191 0x645017f95b2e5010b96b26da60a00074501a1a89a8f0121c39701bda70b0010450102f590edaabf015bb310d50b0007780107320172a58ae3010c85ba6ae50a000633010381ec88e9012490b001b8fb0c000c3301062d01030306000280ebb5df010cbdb8699b0f00062d0102c0cab0bd0125b8aa01b69e0c0010400101a28badfc870146c80f9e0b00061301060001a5bde7bb010ce8d967d903030089030305bca0d0d10126ba8c01b3cf03030089230006080103030200250101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block84 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨277,1,false⟩],293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block83 (.nil))
      27 187 0x8bbd3fcf70101c5f215e40b000b01a701acc0a9d2cf0101aca414c30b000a019101018ef878a10082030310cabf28f00e0014560156ee43c20082030303b5cc3e0c0009280116e4b71c9005000e280173fb42f4008203030489a233b00d00080d010ad9c619d300820700060601064c010b1901a3eecbd7df0174cb128a0a00061901060003030303060001e8d7b2e9010ab98a6f8903030089030305a98f99fb011fab9e01c0b0030300892900060801030302002d0101000100
      (by decide) ⟨146, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block85 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],273,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block76 (.cons rankEightThird11component_90Block75 (.cons rankEightThird11component_90Block84 (.nil))))
      42 174 0x1a6d7a796cf0101e9b416db0c00062c010600030302929201db8800820c000e01910102f98decf3c10101dcd416bc0c000a37015b84f2d8f30101b8b415af0b0006220102e7dfbfc1b10101a48314e403030089019eadcba0ab01019cbb14cc1c0007180105260102b0ee90b6d5010185d413de0c00071101bcf4bbc5a1017e8613b50a00061301030303c8bf839ce70172f712fc03030089030313003f0101090c010303050300080101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block86 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨269,2,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 384 0xa470132b0e289ad0135d4100900056a0104b8c9e1f9f70134e50ff90b0006200105cbe9deacd901338f0fef0b00052801e0ffb8f5a50131ae0fdc030300890e0006010105460186a2e5aec7012cf00fae03030089029f83b58fb3012be90f9c190008240102b0ace2d9c101299b0f830b000611010691aec8bbb70127950eea03030089030303030199b8a7ca9702f083a4a893069d999de48b07f3e49ac28704f88882a6e306ced2ff84df09fbe8f8c0d725e0edadc3019186abdcc102e7d1a8babd0694e7a1f6b507ebb29ed4b104efd686b98d06c6a183978909f3b6fcd3811daef1bfed0180a2b4819502d6edb0df91068483aa9b8907dacea6f98504def28edde106b5bd8bbbdd09e2d384f7d50ccaf9e4c177f0b893bf02cebbb4f1bb05fbd1aeadb307d29cab8baf04d6c092f08b06ad8b8fce8709daa18989ff0498fdf6eb6fbebca5e902c689b983e505f39fb2bfdd07c9eaaf9dd908b58fedccd70a8bdaeaaad30af780a8d9d1270ca408b607b3030200890282005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block87 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨269,2,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block86 (.nil))
      47 154 0x394c5c9d2eb0174c013c30b0006100166db91f4d7016e84139f0a00061901087e010483fcbfa0bb015ee212bc0b0006100148ecbf9cdd015cab12ad0a0008240101c4aee9e1d50153bf11f20b000711019b80b1d0c1014fc511d70a000b33018cb5ffcbb90146c811a20303008902a0ba99a28f0143bc10fd0303008904fdc3e3daf10141c310f1030300892c000701010301005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block88 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],263,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block85 (.cons rankEightThird11component_90Block87 (.nil)))
      46 174 0x30302000601f1010288dbc4a4c7010280c117dd0c00072801daaf80d9c90101f0e417bd030300890f00073a0189aceeefeb0101c99d16a90b0006220101d2efd6e2f90101b2fe15da030300890185f1fb82830101aade15c11c00082a0105260195faa3a4fd010191ed14ce0b0006120102d5cd9efce9010189c614a40c000613010303029ce3c182bf017db513e903030089030313004901010912010303050003030303050900080101000100
      (by decide) ⟨131, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block89 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨257,2,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 387 0xa4801059ecccd9cb5013ae410e3030300890597d8addcef0139ea10d91a0006200105ac8ad9c2c101388010ce0303008902fa81e9dced01368a10ba030300891e00060101054501a9b8898adf013195108a03030089048fb68cb8ab0130810ff7190008230104cad2feefa9012d940fdc0b0006100117e1fde8cf012af40fc303030089030303030284a8b3b4df07b9caf4b3cb07f5fad089d302fd87eae0ef09ab89e38beb04b296fde38704eec6d9b98f0aa3e99ab7fb07e7afe7e3c902eebd82bae503aaecde90ed08e08f9f8fd904dffbf193850a959eb291f123b8e7c0a905d8dba8bf9508ffa9aa99cd0486b6c4f0e904c2e6a0c6f109f888e1c5dd05f7f5b3c9897f82cea0a501bbb2a9f6ad06f0d4eaf59904b49bb8a0e709e9bdf99fd30aa5edd4f5db05acfaefccf701ace7c1d0a306e28a82cf8f079eb9dea59702a5c6f8fcb30a97a2eccfd1059eb087a6ed05dadfe2fcf561ecfdd49108d3c8f1a7af03dad68bfecb019e9cd9aa99270dba08e807d1030200890284005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block90 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨257,2,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block89 (.nil))
      47 154 0x3e6ccc8a3c3017fd214b80b00071101f4e48ab0cf0178c614920a00071901087d01a1bf9ca0930167e913ab0a00071101e99795a8e5016595139b0a000823017cd583c89d015bbd12dd0a00061101018fe5c2f4a901579312c00b000a330101be94f5a1a1014da712890303008904ffd48d95c70149f511e20303008902dff382a6d90147e511d6030300892d000701010301005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block91 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],257,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block88 (.cons rankEightThird11component_90Block90 (.nil)))
      48 158 0x76101aacedefdbf0102998318eb0b00076101d1f590bef1010287e618c90b000a370138dbe4e5a30101dcba17ae0b0006220102ec9eadc5a10101c48c16dc030300890198a4ccb7fb0101bb8716c21c00082a01052601eed699a78501019fe515ca0b0006120101a9b4a7d491010196d8159e0c00061401030302b5e2e6ee97010189b314df030300890303140055010105080103030500000000000800
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block92 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨251,2,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 389 0x6010105018c01d7bc839cfd013dd011970303008904968496a587013cd0118c1900061f0167dbadffa9013adb11810a00050f01d7aba2d0f50138d910ec030300890e00060101052201e7f4a580b70133c610bb0303008901d88784f9c30132aa10a8190008230105abfafa91012fab108d0a00061101029bcff3d1e7012cfe0ff2030300890303030302c9c7e1bad708deb9d5aee301a687d5ec9b07baf9c9e0a708d092b2a4d304f3f9b2c3af07acd2a6d69703d0b9a6f4f301e2ace784a107f79edaf8ad3eecdbb5e506d3decfa9f107e8f7b7ee9d048cdeb88cf906c5b7ac9fe102e99eacbebd13f6f297b506a8e8e68bc108e1c1da9ea90585a8dabd85069ac1c381b102bea8c3a08d04f781b7b2f5019ae8b7d1d1099de6ebb6af05c1cdebd58b07faa6dfe7f3049e8de086cf05b3a6c8cafb01d78dc8e9d7048fe6bcfcbf33cdbd9b9b08b6cbf0fff904dab2f19ed507938be5b1bd03b6f2e5d09901c8e6a5dfc707ddd899d3d305efcbd9e381270e8e098307e0030200890285005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block93 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨251,2,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block92 (.nil))
      47 158 0x1b8aaab9abb010185e814f60c00074c0185bb86aee7017eb114d00a00061801087c0131e3c7d4cb016cec13e60a0006100154c1b49cad016a8713d5030300890e00052601b8bde5f3a5015ff313970a0006110102c4cdf08391015bae12f90b000a320101ffd3ad948901518612c1030300893fcf9ba6df014dbf12990303008902ee92d387c1014ba2128c030300892c000701010301005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block94 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨251,2,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block93 (.nil))
      48 144 0x3010009580128eb19b60082030302b2f799bdd9010294c8199414000a370101eaf18bb8fb0101e78f17f60c00073901fbe6da99c90101cdca17a1030300892ab2dcf3d30101c48d1787030300891e000801010385fa9594cd0101a7c2168c0c0006120102a6e4b99ab901019dfd15de0c0006130103032aa690bacf01019086159f03030089030313005d0101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block95 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨239,2,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 389 0x301000a4601cfa5c0e5950143fc12850303008941a7e2beaf0142ef11fa180006200101909497a1e10140e011ee0b00050f0186849f9ccd013ec411d9030300890e000901010302a8c8d1addf0138ed11a5030300897cff81dbab0137c111911a000823016bddcbd98901349b10f40a0006110105a4f7d7b78f0131ce10d8030300890303030305d9a085c4bf08e7d9fbe7ab0689aeddd7931cc9c9a48f06e9cc8dfcbb7ce6f9c9b70799dae68f8f01acf5d1dc8b07b1e29298b901c4fcfde5b507e1f0eaab8d01f58bd5f88908c28e9ad0b502d5a9869db108f29cf2e3890385b7deb08501e7c7a0eabd04f681978da90297d5f8fd9105a68fef9ffd02f7f3a9a2b90686ad9fc5a503a88281b58d06b6bbf7d7f903c089adbeb706cec3a3e1a303f09885d18b06fed1fbf3f704d0b5b5f6b307deefac999f0580c48e8987088efe84abf30598cbba92b108a785b0b59d05c8da92a58508d79488c7f105e0e1beaeaf08ef9bb4d19b05f8e8eab7d9270fc809bd08810302008903030288005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block96 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨239,2,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block95 (.nil))
      47 156 0x72b2a3f5c3010193cb15fd0b00074e01ebffb6a4cf01018bb215d50b00061801087e010eecbfa49301788714e50a0006110102eca4e9dfc50174fd14d40b00092401e6e0eec9fd0169e314920a0006110101ade3b2e3890164e213f30b000a3301018bff8bc4c10159b213b80b00051e01e2a991a4c70155bc138e0303008901d4f0adb2b90153811380030300891d000701010301005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block97 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨239,2,true⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block96 (.nil))
      48 141 0x3030200084f011ae61ad90400060a01218e1ab50082060007390197f3fcd5a30101fef519900b00073901cfbfb8bec10101e2df18b70303008915d3e3ebfb0101d8a5189b030300891e000701010301efc88197e50101b8e2179a0d0006120102f3fdb09bf10101ae9f16ea0c00061401030302c6b8e2b4f701019ef016a703030089030314005d0101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block98 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨229,1,true⟩],1071,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 171 0x51301a7dae3c1010dd9f67acd0a000b7b01aec79c89010d8cc079a3030300890497a2d9b7010cfad878fa0303008901b4b780bd010cd2ab78d12800074801b796dbc5010ca0a677af0a0006370101f6b895ed0103faf144b10b00064c0106240104e9e790d5010ba3c774fb0303008902dbc5b3e9010b90ca74b0030300891e000701010301fdc082b1010ad193739f0303008903a7eb91e5010ab9ae72d8030300891f00590101000100
      (by decide) ⟨535, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block99 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨229,1,false⟩],943,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block98 (.nil))
      37 408 0x30302000a02b30133c9b4c90105c5bf4aab030300890ca0ada8dd0ed29c89f113b5f9cc9901fc9fa9ad0df5c98f9110a7b7f0a5019fccaecd03d1bb8fe104eab2c0ab079ca1a1bf0bfffee3e70eb1edc4fb06bfcea6df08f1bd87f30dd59aca9b108789abaf09ea85f3c70c9bf4d4db10ffd2978313b1c0f8970bbfa1d9fb0df190bb8f12d4edfdb7019b93dacb02b48b8b9504e5f9eca909c9d7aed10bfbc68fe50489a6f1c906bb95d2dd0b9ef395850dd0e1f6990ee9d9a6e3119bc887f70293dcc69f04c5cba7b305dec2d7fd0890b1b99109a9a8e9db2710d0bd0180e1030201da000521019dd0f98b0105b8eb4a8e0303008906aa92dea10110aac10180af1a00062a0102f0f9f8ed0101e4ce2ac40b000654010ec80aa00082000004c0b6a9d5011089be7fcd13000629010901010332d091f90105839548cc0303008914c0aa9feb010f89c17ddf1a00064301030302fb9993cd0145ec18870303008903030f870ad81600060a010ccb09ff0400060a0108b808ae008200000303030302dc8ad3f9010e91e67bfc030300891b00470101000100
      (by decide) ⟨471, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block100 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨229,1,false⟩],797,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block99 (.nil))
      39 407 0x30303030006480188dcb9a1010885f851c90a00052201f0f0c6e3011891e8018da50b000822017a8fefa30107efee51a303030089039d83dbe90117cfca018ce31a000c490145cba2f50107b1ce4fec030300890688e6b9df011694eb018aa61a00092301cfc398d301078ba34f820303008901b5af9af90115a1eb0188ef03031c000a02880101efbfb1a50106d0b04dda0303008907ade5c4af0113f1920186cb03031d000701e101dbadd2810106b58a4d99030300890b89ea94f50480b2a7e908a0e29ad10197aaadc502ced2a6890df8ba85fd1298e9f8e50b8fb28bd910e4a5fbd309daee8ec70dfb9e81af06f1e694a308a98e8ce7019fd69fdb05c08692c310e9edf2b709e5fdfc8f02dcc68f8306fcf681eb12a6dde1df01aae68da30cd4cded9710f4fddfff09ebc5f2f30fc0b9e2ed08b781f5e10cd7b1e8c905cdf9fbbd0785a1f48112af89d3f5049c99f9dd0fc681d9d102e7d5fccb0e91bddcbf12b1edcfa70ba8b5e29b10fda9d29509f3f1e5890fc8e5d58327139f9f0185da03020089000001de000501010301004b0101000100
      (by decide) ⟨398, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block101 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨229,1,false⟩],691,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block100 (.nil))
      30 283 0x19cfca78d0108bad659830b00094001bd8789a70120b7fe019a99030300890f000a029e0106f4f3d1abb701128d0a81030300890f00053701b2c7aeab0108c28b57f10a000901ab01d9cfa48101209daf01989d030300890f000701e00106060105018b01060002c896ec83010a8e8d56b703030089029ec5c4c9011eaaa70195db1d0006200171ed88bd0109fcd7568a0303008904e7b4aeb7011df68701958d1a0008440101d397fdd90109d18655b2030300890ad4c2ff8b011cf3930193f41b0006210102bfb0de9b0109c0ec55870303008909a4f8fb91011cc2c50193a91b000627010501010301cade80ed0108ddcc53b50303008908c1f6a087011a98e40190be03030089200010010116180103030200150101000100
      (by decide) ⟨345, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block102 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨229,1,false⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block101 (.nil))
      20 209 0x738394990165e11f86090006510102b1a412ee0500080d0105f6fc10e60500097001d8b8eba301208dbf01a1ae0b000e019a01030302000b1901cf8d8cddbf01178a0aec0a000e018e010695d3d3e4b70115fd0ad30b000875010185ccd0a90102deac34c60b0006620105c2b00fcc05000611010501010308d7c50bfa008200000a000a2d0102c2a097b70108aa8f5a9a0b00061401030303f98a86850120c0ee019c9f03030089120006220103030000099dc6d4caa70114930aaf030300890303060003030303061c00260101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block103 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨229,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block102 (.nil))
      27 394 0x71901b8baa2a6d70122fd0cbc0a000a380110320105e58398d7a7011ef00bfa0b000902ca01fd999fa1cf011df90b0900051f010a06010303030306000182b898c30102cdef36eb11000602980107e9ce128100820000000004b9a6e9dd05e4fd9ef108bcaa899909e880bead04adef949105d9c5c9a508b0f2b3cd09dcc8e8e10ab2b483ab0bde8ab8bf02a0f5eee703cccca3fb0aa6fcaddf0bd2d2e2f30295be999b03c194ceaf0a908d82c70bbbe3b7db01feceee8303aaa5a3970a84d5acfb0bb0abe28f01f39798b7039eedcdcb03f4d8e89505a0af9da907f7dc87d109a3b2bce503e9a192c90594f7c7dd07eca4b2850997fae79909ede681e30b99bcb6f701dca7ed9f0387fea2b303dde9bcfd0589bff29105dfab8cdb271fddd101a4c2030201d7000a260173c0f18b010abcd05ec2030300890299e78681011fb5f001a3db1a000c3a0105db87b08f9f011ae20bb003030089030306000281cde985010ac5e45e870303008908a7a19f8f011fd1ad01a2f50303008900000000030338002f0101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block104 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨229,1,false⟩],479,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block103 (.nil))
      28 278 0x458effa4cf0138bb0ed40a000838015cd583d10108cda86a850a00062601030319e7fa14af008200000b000a3b0102f4c6cbd8c70134b80ea60b00083b017cb284cd0108f78668e10a00056101cfbcc7a7011ae59201b5b90b0008610107019601ebfbeeb79f0130fe0dfa0a000813010589aca0e9d7012ede0de50b0008120124c686969f012cb80dbc030300890303060001a8e3e8a50109bf9666aa0303008906e0dbfaef011cbdc401b19e2d000e690101ffe9c6830109e8e464ce0303008904aa99d089011dbaad01aea21b000c4001030319c0139f008203030a00060d0101f9fa1ad80082070006210106eeae16df00820000000009e6d1e7b7011de2a701ada7030300890000000003032100250101000100
      (by decide) ⟨239, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block105 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨229,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block104 (.nil))
      26 174 0x85a017a9573da008203030f8ddd29c20d000d390193a48e90970155ad10e00a000d01a40182030301eab56ef30800080d0111b384238500820700096c010f06010a1901049cebddd4cf0144bd0fd1030300890f00050601030303060003a988a0b29701408f0f9d1000083a0179d0edb90107e28e6ce10303008907989fbaab0117a6ab01bcb0030300890000000003030000000038a7e2e9d7013cb20f84030300890303063900300101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block106 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨229,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block105 (.nil))
      30 102 0x516010708010c3c010a1a0102b7a4c4c8af01018d8413f10c0012490104acf601a0df06000b1b010b2d0107f69c55a205000c2d010b81edf18f016ec812aa030300890303060003030303061700050d010cc1e833d100820000000003030d00350101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block107 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨229,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block106 (.nil))
      25 83 0xa200114f2f98d010adef132f0030300890e00080a01061401063401049cb503ac85008203030a00101201122001060e010303030321bb16c800820303060d000524011401010e1001030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block108 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨227,2,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 370 0xa48010287add4b38d014bad12ff0b00054801bdbed5b1b7014a9012f30a0006200104c4aac8e4f90147e412e70b00050f01ebb4c1f1850145a812d00a000628010939019681f9d6e7013f83129a0303008902b2e2befed3013dc412851900091301a5abbfd5e10139f011e6030300890e0008010103f9939d8ab70695c6a7d4e302c397f5b78b04dfcb8081b707e2b5edc2e301f3d4b0dadf06acbac5efb73dd98987b305d1bcf285e107edeffcd08d049bc1cab2b506b7f4d4fce101afcafb8bdd03cbfe85d6890884e49aeae1029682de82dd76fbd4ca850393aedf94b107cc94f4a98901ddb3b7c18504e09ea582b106fcd1afccdd03aaa2fdaf8505c6d687f9b102cfa5a9c5af04ebd8b48fdb0199aa81f28303b5dd8cbcaf06b8c7f9fddb49e6bd95d70582ccd2aaaf079effdcf4db04a7cefec0d906c482898b8502f1d3d6edad058e86e1b7d90296d68383d704b3898dce8301bbd8af9a812711a009fd08a503020089030301f4005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block109 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨227,2,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block108 (.nil))
      47 164 0x7980fef28b0101a3cd17920b00075101d1b4ba90f701019ac216e70b00061a01080181010290b7dce2db0101858a15f20c0006120102cf9ffb8ebd010181d515e0030300891000052601c7f4f0ceb50175a0159a0a000611010199ec8399e1016fda14f90b000a330101bcc996c3d901638b14bb0b00050f01e4c1e1eaaf015edf148f0303008901c392e19c91015c831481030300891d000701010301005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block110 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨227,2,true⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block109 (.nil))
      47 146 0x6dadcf87010bb4a934b70a0008430106000200060801077301820100082f012bb51ab9008203033ae7cbd6d90101fbad19dc0303008901c3a49dcdc30101efe119bf0303008927000701010301a4bca5f4dd0101cce818b70d0006110112e4c6a5890101c19318850b00061301030304a4f1d6df0101b08f17be03030089030313004801010a0c0103030200090101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block111 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],1323,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 148 0x280efe6ad0109efe073f5030300890f00072a01b9acd48701099dad71d00a00091301e793ac8d0108e3fe6ff80a00061701064901048ca4cc850108bf886f810b00073401e5e0b4e50102e6f03ffa0a0006100103eafea7e901769424ec0303008900000000039ea880fd010897d56e8c0303008921000501010302e793fcd3010882d76db703030089030312004f0101000100
      (by decide) ⟨661, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block112 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],1171,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block111 (.nil))
      44 159 0x493fb9b91010cf2b07bb30b000b2401e7fda0b3010c9eda79ec0303008902fac8a7ff010c8a8d799f030300891d00084501029afea2b7010bc5a278870b00050f01c6a3b9a3010babba77bd030300890e00051f01a9eee49501019ac527ad0a000625010db60bbd0082000000000a00060101051301cdfbabb5010abc9a74fd030300890303030301f180a6d90103b2804389030300892100550101000100
      (by decide) ⟨585, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block113 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,false⟩],1021,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block112 (.nil))
      38 222 0x7018601a1b68caf0105ba844bd1030300890b9afb878d0110ae8e018380030300891e000501b001c7b6dad30105aaa14b99030300891497f2c8f9010ffee50182a01a000b2501ebcaa0e501058edd4ac8030300891190f3ebcf010fac98018193030300891e0006170101c0cbd6cd0104fac249df0b00086601060101039792feb50104dec148f90b00071901e40a870300051901e2a8d98b0104d88848e00a00071901cf0a830082000001d6a08e990104c9bb48c71200061b010ba109ff00820000030302cfc3bac3010da68b7cad0303008903031b00490101000100
      (by decide) ⟨510, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block114 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,false⟩],883,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block113 (.nil))
      38 198 0x303030302c1f7c8e3010798e050f90f000601930103031fb80bcd008200000000030302cbc1aee70106fb9050b50303008901e7dbdab50114f1b0018ba52900063301110101030182f5d6df010682824db803030089059da0b09d011286870186911c00072101bc8691ad0105f4a44d9b030300891085e6b4a70111dcec0185de1a0006340102d2c4cb890152da19ca0303008903037ae10eef0082000003032fa20dc70082000008e882fcd30111b9810184f7030300890000030303033800490101000100
      (by decide) ⟨441, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block115 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,false⟩],759,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block114 (.nil))
      33 204 0x6290101c5cf9adb0108eda656f3030300890fcbc8d491011ac7f40196c2030300891f0006260107540192a187c70108dde654fd030300890e00054101bcdd0cd50400061e01030302958eeec701029e9530f10d00073401dabf10d60400073401a0fe9ebf0119d1c20192d40b000634010501010302addaa3b10102a193308303030089030306e3bb0ffa0082000000000dccb5e4b9011886eb019089290008220159c3fea50107d8d652a9030300890b98c7a6af01178a84018ecb030300890000030322003f0101000100
      (by decide) ⟨379, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block116 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,false⟩],683,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block115 (.nil))
      29 483 0x679010191a583bb0108c3985cdf0303008901cddb89b10119c9c901a0d11b000c390101fcb199c5810113d30ab70b000839015ddba5cd0108d5d65bc7030300890dafa6cfe7011a8184019ecb030300891e000803a00106dfa0f4d4a901129c0a960b00073c010559010600028a83bcb50108dda05a860303008907ca808a9f011a97e0019bfc1d00083001018bf1cad901028cdd33e30b00056d010306a69713e2060006310107fa88abe1011aa0db019baa030300891000061001030318ea118e008203030a00060d0101efd415ff008207000602930106b2fa139e0082000000000adbb8b1ed011a96e2019a8b030319000601e00157ace59d0108ed8658ce0303008903d18fadc1059093dda5088e9cbced09cda0ecd101f3f4aaa503b2f8da8906b181b9d107f085e9b508cfc881a70a8eccb18b0d8cd590d30ecbd9c0b706f2acfe8b08b1b1adef0bafba8db70ceebebd9b03b7f6f7d304f6fba7b707f58486ff09b488b6e301dadbf4b70399e0a49b0697e983e307d6edb3c708b6afcbb909f5b3fb9d0cf3bcdae50eb2c18ac906d994c89d089898f8810b96a1d7c90cd5a687ad0db4e89f9f0ef3eccf8302ddb2fdab049cb7ad8f04fbf9c58106bafdf4e5079ac08cd7271ac7940199bd0302008901dc0016180103030200190101000100
      (by decide) ⟨341, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block117 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block116 (.nil))
      21 211 0x1eb8cd4e2b9011d870bed0b0008740174d8cd830107ffb061fe0a00066201030317fe9112df008200000b0008260159bbed8701088cdc6186030300890cbf96fe950118a69401a88d1a000b5f011306010303030306000989e5a3caa10117ed0b8c1100086d0101838be5ff0101f09e36df0b00065a0105d0db18e2008200000000089cd7c9b701199e8901a49f17000c27010191becca10108c0835dfd0303008901d984a4c30119c08a01a2e20303008900000000030300003e9980c4f10115ef0ae6030300890303063800280101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block118 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block117 (.nil))
      30 201 0x1c6a28ef50106cbcc68e80b00063f0113e2e61a80008207000a01cd010287b2a0e101149aeb01b4c60303008910000701b50107180150e2fda9e10125fb0cfe0a000a380110320107ead99ff0910121c10cba0b0008130104ce8cd2bfe90120c00caa030300890f00090601054801060001d1d499df0107ebc062fa0303008906d1da999d0117c2c101abb20303008921000830017af7dc8f0101d48538ec03030089030304fc911ebd00821700061101030317e4b5138e0082090006080103030200310101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block119 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,false⟩],451,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block118 (.nil))
      27 225 0x3030a9ab13bda09000c280102a587c2c9a10145cb0fee0b00072801050d010b95a335f105000c420106cfaeccf1a10141c50fd40b0008130106bfa3e2b8c9013da30fa20b0009650103018eaf6ebb008203030ebbd927b70f000c36010189f7b1add10138f50ef20b0008360111a6e2fb0101d68d6d9103030089000003030feffb238917000c59010494cf82deb90135950ec50b0008130103a4a2d7bcc10132dd0eaf0b000812010ed584e1b901309d0e840a0006120106006e9ea3e301068dd56acd03030089030312a9801d8a00820000000003031f002f0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block120 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block119 (.nil))
      32 92 0xd0e01102101fece91b2890177ff138c0a00073301090e0106120103030200094f018203030000000002c6bad5b7c1015cd211ba0303008916001c060103030303060064ac81e589014aa810a50303008903030617003c0101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block121 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨211,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block120 (.nil))
      29 99 0x4ce0e993010dcce537e70a000829010b3f010b210101868e91ab010bd4973580030300890303060013000c3a01060100070e010536010e16010508010b40010906010303060003031cf314db00820303060f000f010114160103030200130101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block122 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,true⟩],1555,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 307 0x702a5018cd5c6fd0107c8976db60a000e028c010501cf01d494cef5029ec6f2e903b3abbad103fddddec579f0c08901c4a2e3fd02d987abe503a3b9cfd903c8d2e1d304938585c705a7e9cdaf05f29bf1a302eeaed2e703b8e0f6db04cdc5bec30597f7e2b701b9e6b58f028498d9830398fda0eb03e3afc4df5fc2a6a301a9f4ca9702bed991ff03898bb5f303aea4c7ed03f8d6ebe1058dbbb3c905d7edd7bd02d480b981039eb2dcf504b397a4dd04fdc9c8d105a2e2dacb05ed94febf018a90f4a701d4c3989b01f9dcaa9502c48ece8902e9a7e083270795cb6bff030201c80006330101b8d282b70106ee9c6ae80303008904d0c7f1810106e8fa6ad01a0006110101e2dbddb30106d8bb6ab7030300890f000901010302e5e0cf8d0106aabc68e00303008903031200590101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block123 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,true⟩],1401,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block122 (.nil))
      43 172 0x30302b7b991910109a7e273a20d000d6901edb881e101018088268d0a00063d0110aa0db0008200000000030301d5bfbfdb0108f5c872890303008901f6dba1d70102f7ee41dc03030089000004d1d9cfc10108d6ec71af030300893b0007170195b297cf0108c0cc70d7030300890e000701010301dafe89cd010880b66f90030300890499e2c4c90107f4c26ed80303008902e38fa2bb0107ee806ebd0303008903033000530101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block124 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,true⟩],1229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block123 (.nil))
      39 172 0x303030302ed93ef83010c9eac7bd00f00050f018ddb93a70101aaff29810a000627011dcd0ee20400060a010ddd0bbb0400096901cbf6ee81010bc2e279ca0a0008190107520191f19ed9010b8d8278ba0a00061301030301b5cee3e7010ae4c477d10d00063f0110c50da000820303000003031d880fc91000060a01158b0e910400060a010bc80b8a00820000080006010103839b95930109e4cb758003030089030311004b0101000100
      (by decide) ⟨614, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block125 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,false⟩],1071,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block124 (.nil))
      40 214 0x51701eed8fdd10105a0e34bf70a00067e010000020006018b010184a0fed90105838a4b8e030300890996bff5ab010f899f01828c1b0006210102efef85e70104fc9f4af403030089128ff28eb5010ef4de0181e01b000620013cf5dc8d0104ece24adb0303008901fe9c99c7010ec6a70181b40303008900000303048d9bccff010e8cdd0180862e00061101028aa6d8e5010dd5f37f88030300890f000501010302debbafaf010cfd977dbb0c00050f019ea3acf90104a2b9488a0303008903030f8b0bd500820000030303031c004d0101000100
      (by decide) ⟨535, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block126 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,false⟩],949,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block125 (.nil))
      40 232 0xa6b0173df86cb0106b0b94fdf0a0005018f01a78d8fe1011391ad018a0a0007018f0102cfede7b10106a1f14fc00b00054b01bce5a3d30112e5d40189da0b0006200133a7f7a50106959c4f840303008902ecbd9ecf0112bfd50188f11a00062b0109010103028390c4db0105e4904df00303008904c8f9d4910111acb20186f21c00092301aaaefecf0105d3b34db703030089129dd9e9ed0110fa9b01868f1a00063e010303030301abb99fc10144f219cc03030089030301ced713821900060d01030305b69b10f60082000000000deec4d6fb0110a2d10184fe030300891d00450101000100
      (by decide) ⟨474, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block127 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,false⟩],823,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block126 (.nil))
      35 401 0x1c5c4cfd301079be857c00303008906e4ccb9f90115d3b80197c81b000b028c019a8ec5f901079fcf57980303008907a5ab888d0cf095d7c107b8ff8e890d83e9ddbd07e0a79a810dab91e9b507f3fb9ffd0dbee5efb107fde5a2fb0dc8cff2af0891b9a8f70ddca3f8ab08b8e1b4ef0e83cc84a308ccb5baeb0e97a08a9f09aed9d8d70ef9c4a88b09c2added30f8d98ae8709e9d5eacb0fb4c0b9ff09fda9f0c70fc894bffb0a8793f3c50fd1fec2f90a9ae7f9c10fe5d2c8f50ac29085b9108cfad4ed0ad5e48bb510a0cedae90adfce8eb310aab8dde70af3a294af10be8ce3e30afd8c97ad10c7f6e6e10b86f69aab2715deed019782030201da000c4e0102c2e7be8f0107a2db55d3030300890ce394eded0115e8910194ad1b000a250101ecdba1890107adbb54e20b00054e01bdfce1bb011688b30192e90b000f4e018483d59f0107ab9553ad0303008905a2f7e4dd011681bf0190b01a000a250102b1c5ebf30107a8e552e70303008909d7eec9d90115fab1018fb703030089000000002300070101030100430101000100
      (by decide) ⟨411, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block128 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,false⟩],711,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block127 (.nil))
      31 218 0x7688fc869d0113a80abc030300890e0008060106010005019a010190a027de00820700064401049ef61fc90082000000000df7f3ac8b0114bead01a0cd1700094701919fc4e70106f2b85cac0303008901fb9e82b50114d7a9019ff91a000a470148e8f3fb0106feaf5bcd030300890bf1ee83f10114fb8d019ed51a000823010286f0ade1010781df5b9f0b0005280180b5eec30115859e019e840b000e28013fd4e5f7010790de59be030300890acbcdd6a50115b29a019aff030300890000000022000701010301002401010c0e01030302000b0101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block129 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,false⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block128 (.nil))
      28 242 0x189b0ef930105e1d763f80b00075a01a5871afa0400085a010654010a190106f1c1ae8a8d011ac70bd10b000a7301056d01ef949c9ff50119a50bb60a00085a0101d7a7e3c1010696f561d20b0006470111d2bd17fe0082070008270101bd95b4b50106a9ab60e20b00054001afcdf1bf0112fc8101a7cd0b000c400109e18bf4ddc50117980b8f0b0008400103030303060002a8e3efd70106c2ba5fc0030300890488e5d1850113c7af01a5b421000c390106a2bb91d8d50114eb0adf03030089030306006ea1bad10106d9b25ea30303008906cea7b1b301148c9801a3a6030300890000000003033700310101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block130 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,false⟩],547,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block129 (.nil))
      29 187 0x501eb018203030bd18f2eb508000b7f0107190107fbeee8a3b50128a00db00b001038010b2c0180ccd6a5a50123c40cea0a0008130108bee4a1cfdd0122bb0cd9030300890f000a060103030200055701cb88a5cb0105a9ee65f20a000622010f9bff1e9c05000c22010182e9c0b10105bd8b65b20b00073501b7a31da704000c350109b6cef1b5ad011ee70c9a0b0006130106000194f1fabf0105caee64f303030089030310e0cb1cbb00820000000003032000330101000100
      (by decide) ⟨273, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block131 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block130 (.nil))
      27 178 0x5d591be98b50149e4100a00085b010901be0105360186fcc9dcf50145bf10900a000813010497e3dbf1bd0140fc0fdc0b000c290104ab94018b05000d760102b99aa9fce5013cac0fab0b000c4e01068cea618105000c4e0101b8e1bd8eed0138b00efc0b00081301019bde88e3d50135e40ee50b00081301058a9fc284ed0133910eba030300890303061200050d01098eb63de505001119018203030b869f31b100820000000003031000310101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block132 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,false⟩],361,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block131 (.nil))
      33 70 0x70e0111260116f313d3008206001234010e14011cba11fb008206000b3301140601030303060003ffd2b2a2fd014ee610e20303008903030600000003031c003f0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block133 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨199,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block132 (.nil))
      28 90 0x12280167f6abdf010eb5e139bb030300890e000f35010b23015dcbb0c7970104ee8336ca0303008900001100070a01091a01060100050801083a010634010f1001820303060003030303060a00191b01030302001b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block134 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨197,2,true⟩],641,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 137 0xa6f017891cd970153d714fc0303008902fce3dfbee30151da14e418000823016e9cb686d1014ced14c20a0006110101c4da9e808701498314a003030089030311000512018c0bbf0300051201a40bb903000612010cb90bad008203030cc50ba700820e0009010103048ee7b8af910112f40af9098e03030089120026280103030200350101000100
      (by decide) ⟨320, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block135 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨197,2,true⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block134 (.nil))
      48 156 0x3030303019da6d0d6a501019bd718b81000061101478db08bd1010194a818920b000a320149e6e2c689010183c917ca0303008902dfac9282df017de61797030300894ed597b3c1017a971787030300892c001101010302dbde90d1fd01648615f10303008901d0daf090870162b615e403030089030301a4b5efc9e9015fa715d60303008938a289e0f5015c8515bc030300893e005d0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block136 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨197,2,true⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block135 (.nil))
      47 140 0x3ee0d099010eb6a13c950a00097c018201000a4a011cb31c920400060a0123ff1bd8008206000630012dba1b87008203030288a6fde69b0101d99d1ad51400061201019c89a8b2870101cd951aa403030089100009010103018fe88189cb0101b0da199d03030089030302a2b3b4f5ad0101ac96198803030089230050010106080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block137 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block133 (.cons rankEightThird11component_90Block107 (.cons rankEightThird11component_90Block91 (.cons rankEightThird11component_90Block94 (.cons rankEightThird11component_90Block97 (.cons rankEightThird11component_90Block110 (.cons rankEightThird11component_90Block121 (.nil))))))))
      18 76 0x626010722010b2c012eafced5010ca8b635c80a00062c0103030600040018280170fab5810109e6b031cc030300890e000822010a0a010804010303050300050701030302001d0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block138 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,true⟩],1723,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 185 0x28a83aac3015ced230900073b010ea80df5008200000000030302d5f7d19d0106b4b369e80303008902a38f95830106aee469d1030300890495dca4e10106a99c69ba3500082601049ebac485010285863caf030300890000030305c1928cad010686b968b10303008922000601010386c0ecdf0105e1eb67970b0008340105cf9382cb0105caaa66970b0006110105cdef8fe90105c5e166820b0006100154fea1af0105bf8065ed03030089030303031200530101000100
      (by decide) ⟨861, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block139 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,true⟩],1545,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block138 (.nil))
      47 113 0x2a1ab8d9d01088da37097030300890f00091d01ef9bfbeb0107e6a46f8e0a000e5001051301d8d0dad50107b28f6dd40a000833010293bf9cc1010789c36cbb030300890199bbce870107848c6ca21a0006110101f3d3ece50106f38b6c89030300890f000901010301005b0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block140 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,true⟩],1369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block139 (.nil))
      45 162 0x30301859386c5010a8bc476e70d00091301b8f1eaf70109cce875850a00051701086d01d18d89f501038c9343810a000638010cb80bee0400074d01c49f8dbd0109998673ea030300896afbd3a301098ad373cb0303008901bdad83c70108f9b0738f030300892b00072101f0eea5a30102f69242870a000621010bdb0bd80082000008000701010301ffadad9b0108a0a270eb0303008903031200570101000100
      (by decide) ⟨684, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block141 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,true⟩],1203,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block140 (.nil))
      40 341 0x28c98caed010d9aa77ee203030d000b01ff019fb9c88701049aac48bd0a0006190113c80d820082000001889ed4d9010cb2e97cf7030315000701cf0198ebbf9104c4dedaf502d6f5d2bd0482e8eea101d389f99502fefd94f90191948cc102bd87a8a5039380f69704bef491fb02d18b89c303fcfea5a701cd9fb09b02f992cbff018ba9c3c702b79cdfab0387abe4a304b39f808702c5b5f7cf03f1a993b301c1ca9ea702edbdba8b7fd4b1d302abc7cdb70381c19ba904adb4b78d02bfcbaed503ebbecab901bbdfd5ad02e7d2f19179e9e8d902a5dd84bd02fbd6d2af04a7c9ee9302b9e0e5db03e5d481bf04bbcdcfb101a1f1ab9501f7eaf987270bf0ce7bba0302008901ca00050101051e0101c8b6ada50103e8b346cf0b00062b0110b50ccb008200000303030303aae5bf91010b8fb979bd0303008977ddc1d7010ae5ce799a03030089030303032d004d0101000100
      (by decide) ⟨601, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block142 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,false⟩],1093,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block141 (.nil))
      33 255 0x303128a0eea008203030a000701ec01adee16e00400080d0104d3f513e805000801d2010801ad0101d4cfbeef010597894ca20303008905a59299ad010fc59c01848d1b000620015fc9e9d1010590834c880303008907edb992b3010fb08a0183e01a0007210188949bdb010580884bee0303008908ebbdb3b1010f809a0183b31a0008220141a0d2930104eca34b89030300890cc9b2d2d9010ec4ea018219000a2301e880cec10104d9b74abf0303008910e6a4cec3010e8ca601818303030089000020000501010302eed6f3ab013b9218c203030089030301b1b814a91600061701030301a8c811f9008200000303169e0da500821300390101000100
      (by decide) ⟨546, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block143 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,false⟩],955,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block142 (.nil))
      37 227 0x87a010198919b8d0106bfe9500a0005018c0109ea80e5a70113bfbb018ca00c00063001000002b993a8dd0101c2cd2ece03030089030304c7e716a70082000000000dc188a6850113b0b9018bea2a0006210101fbbcdc830106ade050a0030300890bcfe380c9011389a2018aff1b00062b0109010103028ff3f1fd0105fb914f8a03030089118dc98df70111f1b50188fc1c0008230102bc8ed6a90105e9f24ed00303008908d4c0d5bb0111bdd70188981b000a24017fa0e1bf0105cbe54dfb0303008910ec92a9bd0110e3b0018785030300890000030303032400470101000100
      (by decide) ⟨477, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block144 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,false⟩],831,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block143 (.nil))
      33 360 0x74e019f8eace90106afde56fc0303008905c0fa88fb01138f9b0196d21a000a250102e8dfd5ff0106b6c7568a030300890be3f7a8dd0113a3d601958b03031d000c029c0101f6dfbfd90106baf454d203030089030303030df3dd119f008200001c000801f60130971c8200820303019ae51eb600820f000601df0104aca319b20082000000000d9ebfe4e9079186e0ad0da9b4a4b5079bfb9ff90dbf9da3cd07b1e49f910dca91e39907bcd8dedd0dcfcc82ff07c292fec30ddac0c2cb07cd87be8f0df0a9c1e307e2f0bda70dfb9e81af07ede4fcf30eb1e4bfab08a4abbaef0ebcd8fef708af9ffabb0ed2c1fe8f08c588f9d30eddb6bddb08cffdb99f0ee2f0ddc108d5b7d9850eede59d8d08e0ac98d10f83ce9ca508f69597e90f8ec2dbf1098189d7b50f93fcfbd70986c3f79b0f9ef1bba30991b8b6e70fa4abdb890996f2d6cd0fa9e5faef2713c1f00191d2030200890000000001dd000901010301003f0101000100
      (by decide) ⟨415, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block145 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,false⟩],733,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block144 (.nil))
      31 242 0x30359e936ad008203030380a12e8400821100066c01119080189f00820700053c01fb8ff0f301119db901a2b50b000b01d1018203030600029de4f8dd0105ebe95d8210000774010311c3bd1789008208000601ab010195d293e70105f18a5cd30303008904f2bbd4b50111d3a001a0bc1b00082901072b01f4c3d1c1010688c45aee030300890f9fddaac3011299ce019db11a00083801070101030180cdc0970101a48b33a603030089030303eca31ffe00820000000006e9dee2cf0112c69f0199f32900082501030302c8ff988f0106a3a658c4030300890dd194abed0112e9f30199ac0303008921003b0101000100
      (by decide) ⟨366, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block146 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,false⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block145 (.nil))
      29 206 0x801e701052c0185edeb97bb011bb10be80a000e6601068cbef7aa93011a890bcd0b000901860190bd98d5010ecfca01abdd030300890f00082201019ed9acf30105868662a10b00073b0192921df00400053b01070181010992d7ccc8830117f40ba50b000e620101addca2e10105a38c60fc0b000620010fe9a51be9008200000900062901079e91a98a930115be0af40b0008290102848bc2e501109ee601a5e803030089001100051d010590de989e8b0113f50ad1030300890f000606010303060003030600370101000100
      (by decide) ⟨316, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block147 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block146 (.nil))
      30 163 0x6190102d7fbc184f30129c00dca0b000a380110320106c59d9fc4e30124d10d830b000813010490dba1ffeb0123c40cf2030300890f000a0601030303030605000a1901cdd42b9b0400115f018203030bfc8229af08000c460108f2e3e9c49b011fe20cb2030300890303060001e18fab010cb19701b1bb03030089000003032600061601019cc865bc008203030d83ec24eb00820000000003031600350101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block148 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block147 (.nil))
      29 155 0x30319f010ca0600112001e010af0300060c0103031b950ffa008208000859010661011afd0fc800820303060900065801820100064f0102c283eeb6fb013a900f9a0b00081301059ad9efc1930137ba0f830b0008130106d38198b09b0134dd0ed6030300890303061200050e0103d0d901a0b4060010150105e5f1618d05000a1501060d0106baa056a000820000000003030d00330101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block149 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block148 (.nil))
      31 56 0x3030200106601052801110e010e140116db129f04000d2c0115060103030600030319d411830082030306000000030314003b0101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block150 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨193,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block149 (.nil))
      28 84 0x70801132b012291c6f8f90104a2e93aac0b000a2b010b51010b230123d98dd2e10104c4dd37b503030089000011000e0a01060601091001061501820303060003030303060a001d1a01030302001d0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block151 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨173,2,true⟩],711,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 287 0xa20010e28011422010c14010a0c0103030200080801030302000501f3018272e5e1e99703c48484dff3048cb7af989b0283ccb6d9e7018bc8938c8303dce6b682df04a599e0bb87029caee7fcd303c4fdf9b88101bc9380f9cd0284c6abb1f504d5e4cea8d103dde0aadaed01d4f5b29cb9029da8dcd4e114bde496ad048fa58da0c50286ba94e29102ceedbf9ab94682c6dc8504a887bec3b1029f9cc684fd02e7cff0bda55ee4f7fef10287b489ba9f04d8d2acb0fb46fcbbb49303989adeaaef02a096badd8b17abc29ed75fdeecd6ff03b0fd8fcddb04d9cca1898902d0e1a8cad5039994d382fd0190a9dac4c902b8f8ebfff7308df3c1c301d8dd84fcf12714d70bf909f80302008901ee004201010c0e01030302000b0101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block152 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨173,2,true⟩],557,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block151 (.nil))
      47 129 0xa0101096e0190a4f98eed010181dd18f6030300896dd9e99f97017fd018e61900062001019dfa95f1d9017bcb18d70b00052801f3c3db9fe50177ac18b90a0006280108260102a79580a6e7016cc117f10303008901b7d9b9b9f30169f917d6030300891e00070101030185a0ffbed7015ed817880303008910005b0101000100
      (by decide) ⟨278, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block153 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨173,2,true⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block152 (.nil))
      47 147 0x35e0b5970116aceb479d030300892d859db30115e1f146cc030300893b8f96b501159a9246a5030300893ed2a3b10114a8ca45d70303008935fed9f70113d2a044e60303008903030303060003034e000a12010c0a01000000000400060a011c961bbd008206000701010323b01aec0082030327f11ab200820303299c1a9f008217002c0101181a0103030200170101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block154 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨167,2,true⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 134 0x303030327a719c700820303298e19a81000065d0106450163fe81a1cf0174b918df0303008949fa9dd89b0171d918c2180008230101dabfc8d0f9016af918990b0006100136c3e7c6bf0165cf17f2030300890303030312000808010739018201000501010302be99d3a8d90114f30c990a960303008912001a1c0103030200410101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block155 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨167,2,true⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block154 (.nil))
      46 80 0x303030306000600081801060040f593f10114899546fd0303008910000808010c18010a06010728018201001301010325b519e80082030326ae19d700820f003e01010e1001030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block156 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],169,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block137 (.cons rankEightThird11component_90Block136 (.cons rankEightThird11component_90Block150 (.cons rankEightThird11component_90Block153 (.nil)))))
      25 177 0x5150182019885f4e30101d8fe499c0c000e01af01170a010701a50108019f012ab1a6890116dbee439e03030089030306000303061500056a012ce3ecef0114e3e5429b0303008930d48aa89301049de140a7190006480151e081f701119e9f3ec603030089469fd8930110e4b73dff0303008929a7adf50110ad8e3ddc030300892ebdb9f1010fd5c43d980303008933b6feb7010f92fa3cb50303008946001701010504010303050300140101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block157 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],2661,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 110 0x3030303198916e70082030318f716e31000090c01d916dc008203030700050a01a816d10300060a01189616ce00820600070e01e316c4008203030700060c01178e16b0008203030800051201dd16a40082030316d216a000820303030316b9169d008203031900590101000100
      (by decide) ⟨1330, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block158 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],2425,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block157 (.nil))
      48 93 0x30320ce188806000a32011fa217f1008203031f8817ec0c000612011dd417d6008203031d9617c90c00060a011cd617bc04000a1a011bea17af0400080c011af01797008206000901010319ca16f50082030303030b005d0101000100
      (by decide) ⟨1212, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block159 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],2253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block158 (.nil))
      47 91 0x30303032bd5199f08000a0e0129c319870082030308000a3e0125ee18da0082030325c418d5008203031000051201fe18bf0300051201d818ba030006120123a518b500820303238218b000820e000901010301005b0101000100
      (by decide) ⟨1126, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block160 : (⟨[⟨3,7,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],3763,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 79 0x303030322e41ff808000a2601050a01d51fd90300070a01a01fcb0300060a01218a1fc804000a160120ad1fb40082030320941fab00820e000b0101031fd81f9e0082030303030b00590101000100
      (by decide) ⟨1881, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block161 : (⟨[⟨3,7,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],3559,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block160 (.nil))
      48 98 0x30328af20ff00820303288120f60e00061001070c01e720da030008160126a120ce0400060a0125e420c600820303080008160124d420a70082030324c420a300820e000701010323e320910082030323d1208d00820303030313005d0101000100
      (by decide) ⟨1779, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block162 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],3349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block161 (.nil))
      46 106 0x30303e8b3f3b10156f62fec0c000b140185a2f7ef01559f2fd10900081a01083e0107aac6b5e70152832f9103030089030303032bb821c11600081e012a9221a10082030329ec219d0c00060a0129c32194008206000701010328e62187008203030900590101000100
      (by decide) ⟨1674, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block163 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],3163,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block162 (.nil))
      47 162 0x303030301e4c5aaf10161d9310d00066601aaebf4f501619231970303008907caf195ab0160eb319117000a140105f3c1d5c1015f8530f30a00061401051201b8f5f9ad015cf930d10900084c010780eec3a7015ba130bf0a00073a019087c1fd015a9b30a303030089018edea8b30159f1309e1700050e01e4e8a7e10159c8309803030089048abfc8f70159a53092030300891b000901010301005b0101000100
      (by decide) ⟨1581, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block164 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],2917,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block163 (.nil))
      48 135 0x182bdbefd0173ac33ad0a00093a0107650104b3949683016ec432f10a00072001aaae85d9016cfe32d1090006100102bdb0b6d3016bf432bd0a000a300107edafb1a90169c2329d03030089078cf591ed0168f332910303008905b19cd9a30168a5328b260005140106130192a081bd0165c731df030300890d000501010301005d0101000100
      (by decide) ⟨1458, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block165 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],2719,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block164 (.nil))
      48 151 0x303030301b1c982f3010183c8358a0f000a01860104a3b7e0df0101809534dd0b00083f0106d286fb87017e9434c00303008902c89cecf5017dda34b91800060f017ac3c0ab017cd134b2090006100101aae388c1017ac4348e0a0008200107a5e6fafb0178f433f903030089049dcee9e90178be33f2180009120195e08aa70175e033cf030300890d000501010301005d0101000100
      (by decide) ⟨1359, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block166 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],2541,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block165 (.nil))
      47 148 0x303020005130185d1e3e5010195ab36ed0a0008130102d5ec97b1010191c936bc0b0006170106150101c9ceca9701018c8335f40b0005240105360104b6dba5bf010189de35d50303008906ccb183ed0101898f35ce1a000813010792c3d3d1010187ff35be0b00061301030303c796fb8b0101869935a80303008903033ad699f9010185c035a00303008921005b0101000100
      (by decide) ⟨1270, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block167 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],2349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block166 (.nil))
      46 175 0x54601c1a9aedb0101aedf38fb0303008905a89d84c90101ae8138f2190006240105018f018203030189e72ed300820000000001bcf0f68d0101aca238e019000818010614012d97bedd0101a5c73898030300890e000501010305b5ecd7fb0101a1b637ec0c00050f01b6ef91e90101a0e337e30a00072001d7a7b1a701019c8937b80303008902cca3bcb901019aac379f03030089030302a590eeb3010198c33786030300892e00590101000100
      (by decide) ⟨1174, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block168 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],2203,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block167 (.nil))
      38 108 0x3ebabb6830101cac73b8c0b00072c010a3e01bf9798d30101c0fe3abb0a0006110104affe9c850101befa3a9d0b000b1501cdb2baed0101bafd39f6030300890e000901010302d98ed5bd0101b39f39aa030300890780b5c7f30101b2bd39a0030300891f00490101000100
      (by decide) ⟨1101, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block169 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],2053,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block168 (.cons rankEightThird11component_90Block159 (.nil)))
      47 140 0x386fbed970105b9cb6a840b000a150101e4bc8ef10105a7d169a2030300890f000c630105a2d2fce1010588e46889030300890489f8c4ab010585e067f61a00071101f99cf0ed010580ad67e40a0006200105c0a5f3a30104f3b867ac0303008905cbe3dcd10104e7bd66f6030300890303339a19e6008226000d0101032ceb19b2008207005b0101000100
      (by decide) ⟨1026, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block170 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],1869,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block169 (.nil))
      44 350 0x30372c9e9830106c8b26f810c00071101fea3c4c50106c0b26eea0a000729010726016282b4ff0106909d6da30a0006110101e1dcbdad0105ffc56ce20b00051501060290019efce7db0105e6ab6bcf030300890e00070280018203037cf93db700820000000003030181f91bf700820000030304a5ffbe9f0496d6f1fb03f885d9b303e8dd8d8f039c928fdb038ce9c3b702ee98aaef02deefdecb05d9d2b5b905caa9e99505abd8d0cd059cb084a904cfe586f504c0bcbad104a1eba2890492c2d5e502bc8aa9ed02ace1ddc9028e90c58101fee7f8dd01b29cfba901a2f4af850184a396bd74faca9903efdda18703e0b4d4e303c1e3bc9b03b2baeff702e5eff2c302d6c7a69f02b7f68dd702a8cdc1b305a3b098a1059487cbfd04f5b6b3b504e68de79101dc82c3ff01ccd9f7db04c7bccec92705d8b26b910302008904aea6c5d30105d2d26afc0303008901f500050101030100550101000100
      (by decide) ⟨934, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block171 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],1665,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block170 (.nil))
      45 362 0x303028bc9bf97010895cf75cc03030f000802b0010602aa0163c742e80082030306b5d120cd008200000000030304a3a687bf0107cbb273920303008901ae8691e10107c4df72f90303008904a691edab0107be9472df3e000901f701d7f8aae501079fa371e30a000701e401a5d4e6a903a4cdd2ed03a2bfabf503a1b898b9039c94b78d039b8da3d10398fefcd90397f7e99d0397b49fbf0396ad8c8303949ee58b039397d1cf038df3f0a3038cecdce7038adeb5ef0389d7a2b302faf391eb02f9ebfeaf02f7ddd7b702f6d6c3fb02f1b2e2cf02f0abcf9302ee9da89b02ed9694df02ecd2cb8102ebcbb7c502e9bd90cd02e8b5fd9102e3929be502e28b88a902dffce1b102def5cdf502deb2849702ddaaf0db02db9cc9e302da95b6a702d9d1ecc902d8cad98d02d8878faf270794fe71cb030200890301cd0005140102eef6b3d50106e9d170a3030300890303030303cbe2f0f90106cde66f98030300892200570101000100
      (by decide) ⟨832, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block172 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,true⟩],1493,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block171 (.nil))
      46 132 0x8390105018701820303068e9f26b800820000000001b1a88eb50109d4927aa71900055601a1c4e7ff0109cc977a890a00081701053001beb5f7d901099e8278f3030300890e000d0101030480ab85a70108e0a077aa03030089030303030195a3b9cb0108b09876830303008904d283d88d0108a9e075e8030300893200590101000100
      (by decide) ⟨746, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block173 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,false⟩],1305,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block172 (.nil))
      45 360 0x303030301db9c89bb010d95b70184970303008901e0debffd010ce3f30183f120000a02b10102f3efcaa102f683c2c502faabb38d02fcbfabb10387a384e50389b6fd89038ddeedd1038ff2e5f50390fce287039390daab0397b8caf30399ccc39703a4b09ccb03a6c494ef03aaec85b703acfffddb03cb9791d303cdab89f703d1d2fabf03d3e6f2e303decacc9703e0dec4bb03e586b58303e79aada703e8a4a9b903eab8a1dd03eee092a503f0f48ac903fbd7e3fd03fdebdca1048293cce90484a7c58d0485b1c19f0487c5b9c3048bedaa8b048e81a2af048f8b9ec104919f96e50492a992f7270bf99e0181a4030201cc00065d01056e0182030305e4dd2be300820000000003031000074401c3c68cd5010aff977ea60a00062f0101da8e8a9f010af1d87e850b00050f01aad9dac1010ae0d17de30a00050f01ddb7a4cd010acc977da1030300890e0006010103ecb4cc83010ab1827cc0030300890f00570101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block174 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,false⟩],1155,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block173 (.nil))
      41 117 0x30302dde2f5a101048785018cb20e000c2a0101f5bccce30104adfa018ad10c0006120102bd9191ef0104bcda0189f90c000629010a4301030304d6e13e9600820000000003acfdd3d30104e4ac0187f819000b16018f87f18d010580b60186ab03030089000011000b01010301004f0101000100
      (by decide) ⟨577, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block175 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,false⟩],1015,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block174 (.nil))
      38 145 0x3030303040009280194ed0195850500097501b79399890102b0a20194990b000a2901055b01d7997dd20082000008000716018ac3a0d7010387ae0191a90b000617010501010302e2fd8f0103b38e018fe00c0006120102ab87d5b10103bc97018fae030300891000060d0103c79959e4008200000000030302a0efcdf30103ed88018dbe030300891d00490101000100
      (by decide) ⟨507, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_90Block176 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,false⟩],663,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block175 (.nil))
      40 63 0x142a01151201096801061c01080601060002000a0101061c01050a01a8b30198930082030301c9ac01979e00821100082c0124260103030200230101000100
      (by decide) ⟨331, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block177 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,false⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block176 (.nil))
      31 48 0x155201093601131a01123601062e0105280114100103030303060500060f0182030306000000030309003b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block178 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩,⟨163,1,false⟩],227,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block177 (.nil))
      28 90 0xbaf94e7f30101a0b43fbf0b000a2b010b45010b230170ad93e5ab0101f8813ca7030300890010000504010a42010a2e010928010d08010b44010c16018201000a06010303030306050011010112140103030200110101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_90Block179 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_90Block156 (.cons rankEightThird11component_90Block155 (.cons rankEightThird11component_90Block178 (.nil))))
      16 71 0x61a0103030603000b3d014fb24bec00820303030306003dfca3eb0117add44991030300892697f9f79d0102c4ef48e80303008929001101010504010303050300080101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

theorem rankEightThird11component_90_closed : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨17,2,true⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThird11component_90Block179

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  change rawFangClosedBelow [(3, 4, false), (7, 1, true), (11, 1, true), (17, 2, true)] 159 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankEightThird11component_90_closed
