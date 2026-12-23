import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
  private theorem rankEightThird13component_25Block0 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 997 0x28ec9cbb0dcedee9018ddae9af0302d7b90fba130007059d010708010506f8010504010303070006bea08d011df504ed0303008905b0cca739b0c5bf20afbee713eefbbb15ece7a309aca3f730ebd9e324ab96b736e59d9b2aa4d9ef11a3d39704e38feb06e0fbd33ae0f4eb21dfee93159faae70eff899102bec5e529fdfbd11dbdb8a51fbba48d12fae0e13aba96cd2df9d3a140b3da8533f396d91af290810eb1ccd510afb8bd03eef5912baeaafd1eede7d1229c82e515dbbfb93d9af5a530dab1f932d89de12697dab50d96d3dd5690b11390979506cfd3e92e8f89d521cec6a923ccb291178beee53ecba4d1328ae1a52beabfcf1fa9fca306a8f5cb3aa8eee33ca6dacb2fe6979f16e590c70aa4cd9b1cded3ff109e90d337ddc6bf2b9d83932d9aeefb20daabcf07d9a4f73bd99e8f35b8fcb928f8b98d0ff7b2b503b6ef8905b4daf139b4d48920b3cdb113f38a850dd2e8af0192a58328d1daef1c9197c315f0f5ed09b0b2c1039090eb4f59e008b5030202d3000504af01ef95a9fe8719caa6f08313f99dabfafb12a3d2a8ecf709f7db99a6e308a2909698df04f6fa8ffcd703a1af8ceed30dfbfe90fb910ca6b38ded8d08fb9d87d18507a5d284c3811684c480a3ed14aef8fd95e91183e2f6f9e10fae97f3ebdd0f8ae6d3cea50db59bd0c0a10a8a85caa49908b4bac7969508c3b7d08115bde1bfe8fd1292cbb9ccf510bd80b6bef1048ce6afa4af02b79bac96ab1696eeb1a1a314c1a3ae939f0c95ac9ecd8b0abfe19bbf870794cb95a2ff05bf809294fb1099cf96a1b90ec4849393b50b98ee8cf7ad09c3a389e9a9149df28df5e712c8a78ae7e306988d83cda1271d9f04e6030201ee000541010702d00103031ce2fb9f01c881dff542d5f5a70306a7e5199f0303008919000c02da0164d29bd721c6899d0201ddcb0d9c0e000c02ad01049096a136f0fd8b0219ed040c000501e2010fdbeddfe701b9bcadf30796f9de9b0a85d8b6af079ea1e58b0a8d80bd9f0feabdedc701c88cbbd30bc883ece10eb6e2c4f503838feb9505f1eec3a9038ab7f28505f996ca990bd6d3fac10ec5b2d2d503a0b086d5068f8edee90beccc8f910edbaae7a50bf3f496810ee2d2ee9503af8094b5069ddeecc9109dd69dd701fba4ebe307d8e29c8b0ac7c0f49f07e08aa2fb0acee8fb8f10aca6abb70289f4f9c30c89ecaad10ef8cb82e503c4f8a98506b3d7819910b3ceb2a702919d80b30c9194b1c1274dc707f3030200890000030306adb9bd21cbf6bf0205edd918c701de0006160101b790abe702948783850211c98b2ac503030089000000000303000000002ae7abfb0ea2b9a90201b9c00cb9030300890303060003030600010300810303063f00180101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block1 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨73,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 1386 0x2a49ebebd01eacadecb01d7aee9a50302f3d6108915000b05bd010504e2016f020100000303060800050401030307001d89b2ab0120b005860303008915dd84c93ac7e5d9039caef1288790811edbc0850385e4d10c9aeaad3185cbbd30d8b6fd1582dbc91e97e1a502c285f139d6f2b91e81978527969ce10bc0c1ad3e96909722c0b4e32bd5babf0fffdf8b06d48f8f2bbef09f34d3f5fb18fe9ac718d186873dbbe7970690b0af2afb91bf21cfc1c305f9e68f0f8eebeb33f9ccfb0e87aeab32f28fbb3c87959720b1b9e31785e9e73bf0caf704c5948f29aff59f2982e0df0dad85ab16c28b873bacec9732819c9b16abc0e71fc0c6c303eaeb8f36c0b9f91aeadec523ffe4a108aa88ed3fbef5b523e99a812cfe9fdd11a8c4a910fbafe935e690f93efb96d523a5bba119f9eba53ee4ccb507b995cd2ca3f6dd1eb9898302e3adcf0bf8b3ab30e394bb27b7c4bf0be1e98b14f6eee739e1cff72bf6e29d10a186e919b68cc53ea0edd530b5fffb14e0a4c706f5b6ed4f619008e002d2000604c80108c5d4e2e9910ba9b88291f510f0fec0e3bd13d4e1e08ca10c9ab795b7a50efe9ab4e08914c5e0f3b1d101fca9abb9c503ae9afb8df70691fe9ab6db0bd9c4d988a30ebda7f8b1870782fdaddc8b09e6e0cd84ef0faea78bd6b712928aaaff9b0eacc292f8b31190a5b2a19701aad189d1ef048eb4a8fad31281a4c5c6c714e587e4efab04ffb3bca08307e396dbc8e7099588ab9d990bf8ebcac5fd11c0b28997c514a495a8c0a90ce9eaddebad0fcdcdfd9491159594bbe5d902cbdcf3edcd03fdcec3c1ff06e1b1e2eae30ca8f8a1bcab0f8cdbc0e58f10becd90b9c113a2b0afe2a514d4a1ffb6d7271fd304ff030201f1000539010702d101030301d4f1c9f103a79fa2ab03edaebfe90306ea971aa11700065f0130febffd3ff7d8af02029cec0efe0e0007200107010105029001f0909d7dfcaed70201efe60de00d000c0296016af3bd799fb70253f6089b0b000601ff011a86e9db179ef5b90206aba819c60303008900000194a6bebd019b84cfb101a8c0f19901af9f828d01d0f5d6d101d7d3e7c501e59089ad01ebee9aa101ef9da2db01f5fbb3cf0283b7d5b7028a95e6ab02abecbaef02b2cacbe302c086edcb02c6e4febf03a58aeb9703abe8fc8b03b9a59df303c083aee703e1da83ab03e8b8949f03f5f4b68703fcd2c6fb048081cfb50486dfe0a904949c8291049afa938504bcd0e7c904c3aef8bd04d0eb9aa504d7c9ab9904daf8b3d304e1d6c4c704ef92e6af04f5f0f7a304f99fffdd04fffe90d10583ad998b271381f92ca001dd000803aa0103030000000008e5f3c14997839f0201c8df0cfa03030089030306001c000606010504010306000386fab0ed79dbda893fcfc5b10292e287bd02f1dca09964bdc9b52ab1b4dd01fdc3f6e902c79ffef13a81a88d03e0a6aca501d387d5c102b281ee9d24e397b903cb889bd101bde9c4ed02a7b2e5f31a948f8f03c0b993a701b39abcc3029294d59f04f5febb03ab9b82d3019dfcabef01e7d8b3f703baeaf6830380dee1ab73c08ac701d2baa3a303a5cce5af02ebc0d0d75ea1f9f368a3cfff02bbb6928b0281a9fdb303d4bcbfbf5385bfab02a69881b701ec8becdf03bf9eaeeb28c99e8301fbdbe08f01c1cfcbb70394e28dc313ab8daf01e6bdcfbb01acb1bae302ffc3fcef08dc858501dbeec79101a1e2b2b902f4f4f4c503d3ef8da101c6d0b6bd018cc4a1e502dfd6e3f103a9b2ebf9019c949595628880bd02b59ac2c9039494dba50186f684c14ce9efe9029ffcb1f50389c5d2fb7ca6fc97429ae7bf0295ada9cb02f4a7c2a76788ebc32cfcd6eb02808f98f702e9d8b9fd5cb9e39922adcec101f5c090cd02df89b1d351eadaef01bbb3fbf54f46f107f40302008902ff001b0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block2 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 446 0x3030000028702010800053f01f30206190d1660403d2f281b301202050e050213000602d00101c7022e202b47110c0e018e30050c051a010e050215000502b901030802000902f8010181020100050005040103030700029f85b2dd01d491cd9f02afd092b50324bc05ae0303008936cfebaf27dae2d122deb587036db609a52d0006230101fbb7c5ddc1010ebe03b0030300891ad6b4a92680e0c30208a1e51cf11d000601e70163e4b2d7048ce7f2db54e5b89303fde8f89736e7c38b03dfeb838f27e8c8c703d0ec88cb02e2ebb9f90186ea9cd502d3ecbfb577eba29102b5eecaad59edad8902a6efcfe94aeeb2c501dbf4eb950584f8ab9901ccf5f0d104f5f9b0d501aef7fbc904d7fbbbcd019ff9818504c8fcc18903dafbf2b701fefad59303cbfcf7f301effbdacf03adff82eb01d1fde5c7039f8088a701c2feeb8354fe9cb103fe81dcb545ffa1ed03ef82e1f1038182939f01a580f5fb3780a7a92718e5b03285030201c100064c0103030000030303f4d9edef02d785a9bd72acb8bf0307d8eb1bf01a00062a01329cc3bb10deebe90203879e11c8030300891eeff3cef31886daf5c10201df90b201968f0303008928000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block3 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block2 (.nil))
      17 270 0x303000003e702170124183e022704171b1701be01010e05020000000003a7022303170b4545100c01d90a02010c0503a50206251701251609061404123f01b32a0601100503a30205004a00062e01b10201000400051e010801000501a401077c01a701000701a20107019e01030304030005480102db02010000000002bb021c0b0202143f20180c24781806400102100502b9020c07040c0d54024e020c0c01a7011824060601120504003700075c0102af0200060a01000001ed02010600060a010106008100000303080900050101052601ad01000526019a230a0e01fb14415f15572e1b0c0000000107008100000105008100000000019302010024000504010303070300110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block4 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨71,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 660 0x1dba9e9ab498df8b918afa8930302fe9210a613000b03af010602d7010704010700030309cfab9f17efb4b734afc6e7028f93bb08ef84ef178f8e8733cfa0b701aeed8b07aeb88f15cec1a7328ed3d740aedcef06ce91df14ee9af731aeada73fceb6bf26be9ce934dea68110ddfbed1efe858525ddf6b933fdffd10ffdd5bd1e9dded5249da9d932bdb2f10ebd88dd1cdd91f523bd83a931dd8cc10ddce2ad1bfcebc51fdbc3b92dfbccd109fba2bd189babd51efb9d892d9ba6a1099afc8d17bb85a51dbad0a92bdad9c107daafad15fab8c51cdaa9f92afab39106fa88fd159a92953ccab5830aaa81d726ea9487358a9d9f3bea8ed309c9dba72689edd734a9f6ef3aa9c1f308898ec724c9a0f732e9aa8f39c99bc307a8e89723e8fac7328983df18f8ea892798f3a10398c98d11b8d2a51898c3d926b8ccf102b8a2dd10d8abf53888cee305e89bb722a8ade730c8b6ff17b89da925d8a6c10cc88ceb4f63ef08f0030202c7000571010301000a01e601030331dbdaa7010782e71ad00c000653012a83fbdd0e81a99f0202ef8f1182030310000501b8010b0280016096e1d72087cb9d0201f6c60df90e000e01bc01058ee0df2cdac8cd0ef3c2ef0356a508aa11000601c40103b980ab97d902c3d4ceaeb558fd94dbed068592e2bdd905cabcf4898704d591979fe302eab9ddcd9b01f58e80e3f703cbf4dba0d302d6c8feb7af6bf1c4e4e706988792c6d305ddb1a4928104e885c7a8dd02fdae8dd695028882b0ecf101cdacc2b89f5880e5cefb1daaf79aa913239f05a9030200890303050000000303000001040081000000000c81c6b30480c2910201ceb30d910303008903030600019f00060601030306000303060006a480c306b5fad10291fe9b0348f10882030300891d001d0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block5 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 783 0x60681010533019704010300064d0100800200095f01d90201000400087b01053101064501048f0200050801048e040300074e0102e3021c1d08110c1c0e01b004050a0502e1020300001600050101030700000001e302010900052401800303070005000805a60101b5022a4c01080870130d080601020c050212000604e20101a30201000003030509000504010303070010a2bab50128ca05d40303008929e2d9d704ae9cb73ac69aff1591dddf1bcce18b36d8e0af2cb0a2b306fbe5933fe1acb71aacef971084b19b2b90b0bf31cbb3eb0c96f6cb01eeb8cf1cfab7f32ac0b7c5058bfaa53ba3f8ed15efbbcd1caabef937b6be9d2d8e80a107d9c38140bf8aa51b8acd8510e28f892bee8ead32a991d90cf4d4b902cc96bd1dd895e12bfbf3a106c7b6813cdfb4c917aaf7a91de5fad538f1f9f92ec9bbfd0994fedd01ba89bd1cc688e1129dcae52da9ca8933e4cdb50eb090950487d2991f93d1bd2cd9d18f07a593ef3dbd92b71888d5971ec3d8c339cfd7e72fa799eb09f2dccb0297e7ab1da3e6cf12fba8d32e87a7f734c2aba30f8dee8304e5b0871ff1afab2db7aefd0882f1dd3e9af0a518e6b3851fa1b6b13aadb5d53084f7d90ad0bab91896ba8b33a2b9af28f9fbb303c5be93118bbde52c97bd8939ddbcdb4f79e009e603020089000007eced9fdfb10792ada2eea505ddada98c8d0582edac9b8101beadbbe5c563edbef4b90cffa8f4d3f10ca4e8f7e2e5058faba1c9b704b4eba4d8ab02ffebaaf69302a5abae85870cb1a6ed919b0bd6e6f0a08f0aa1e6f6bdf709c7a6f9cceb0da4e2d4df930ccaa2d7ee870b95a2de8bef0abae2e19ae306f6a2f0e5a7069be2f3f49b04e6e2fa9283048ca2fda0f70ac7a0d6c99909ece0d9d88d08b7e0dff5f507dda0e384e90498e0f2cfad03bea0f5dea10289a0fbfc8901aee0ff8afd07e9ded8b39f078f9edbc29305da9ee1dffb04ffdee4eeef0bbadcbe97910ae09cc1a68503cadeeb8cd72731dd06a1030204c800082e01030300000303030301a601800082030303030400000019e7d8dd389ae0cf0203bfca12e5030300890303052b00140101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block6 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨71,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block4 (.nil))
      16 466 0x3030303040002d90201000b00051c0100800200095401b10100061801070100076a0103030200063a0102d70201040006480102850201000001050800050601060081000001040081000a00061601b902010300052201800303070005000802ef0101990203085e120d1a491f01110a050210000602ad01018b020100000303050900050401030307001ccea3d30125c005b80303008939fdaf9928e9f99f38cea68d0370c109b622000602890105e5de8ea1c705b5a981a4c304d4bee7aabb04a489daadb702b28099bca30281cb8cbf9f01a0e0f2c59770abe5c89358919f89d127dc928ccd0ea4e681ffc50df4b0f582c10c82a7b491ad0bd1f2a794a90af1888d9aa10ac0d3809d9d059aebcac6e504eab6bdc9e10489cca3cfd903d99796d2d501e78dd5e1c101b6d8c8e4bd55eeaeeab525b9a1edb10d9edbaeef0ebaddd89eeb0dd9f3bea4e30da9beb1a7df0bb7b4f0b6cb0b86ffe3b9c70aa695c9bfbf09f5e0bcc2bb09ddc5f683f909ad90e986f508cca6cf8ced089bf1c28fe90883d6fbd1a707d3a1eed4a307bb87a895e1272dfa0682030201eb00082e010303000003032faac2c10107f4ca1ca203030089000011c2f0e305ebd0a102039dcb1288030300890303052b001a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block7 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩],73,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block0 (.cons rankEightThird13component_25Block3 (.cons rankEightThird13component_25Block1 (.nil))))
      17 170 0x901b101a5dca5ad01c0b4d69b02d2bdb0a1030297db0ec7030300892dff8fc10faaafeb058e8ff90301f6bd0df92a00053001aabd93b901c1ffd09f02d38183cd0301e88f0dd50303008913abe7cf06b9a2c50294bef4af0301db8d0dc4030300890103008133000d0101050401030305004cdcf98919c9d3830201c4d80cba0303008916000604010600030303030507000d12010601000b1201010300810303050700140101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block8 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 1151 0x9e791cf03a2b0c5020285a30ead0e000c03c4010c968e855f82c497021ebd04f90303008920adc38f40bfe2c740a3e4f31ff5c7e73fcfebf71fa1ceeb1f85d1973f97f0cf3dd481831da5e3f71d89e6a33d9c85db1cb5eda73cc88cdf3cac8f8b1bfdf1ff0be6e3b92bf982f12bdd859d0baee8912b898ca10adaef950abef1c12ad190f9298da1ad08df84a108c386cd28d5a68507ef8dd12881ad8927e5afb507b792a92399e0d102ebc3c502cfc5f122e1e5a901fbccf5228decad21f1eed901c3d1cd40c09ec5209281b91ff683e54088a39d1fa28ae93fb4aaa13f98accd1eea8fc10ed380fb2ee5a0b32ec9a2df0e9b85d32df5a9e30dc78cd70dab8f832dbdaebb2bf9beef0bcba1e30bafa48f2bc1c3c70adbab932aedcacb2ad1ccf70aa3afeb3accdde91a9ec0dd1a82c3893a94e2c119aeca8d39c0e9c539a4ebf118f6cee508dfc09f28f1dfd728d5e28308a7c4f738d0f2f518a2d5e9088bc7a34f5bb908ca02d20008048e010ff4fed112d79cfb0206f3fc1ad50e0006150102f1fbc8837ba998810214dbf52e98030311000a05e301030313d4b9f702caa2e3dd03b1e7c6ff0306b78119de16000603db010505c50187b3a7e32d918da10201dadd0dc20303008912000a0a010604010600030313ccabf4e718e7bc9ac3239ddce5fb28b8ed8bd70b898ac5eb10a49aebc71adabbb6ff1ff5cbdcdb31b9fbeaab36d58c908709d3f8d9870eef88fee328f6dabbaf2e91eae18b0190d7aa8b06abe7cfe724d589e3f129f09a89cd34a6bad585028a96f8a91c91e8b4f521acf8dad12be399a68930fea9cbe50b8ba5d6fd10a6b5fcd91adcd6c8911ff7e6eded02c884a88107e394cddd1299b5999517b4c5bef10faf91bfcd14caa1e5a91f80c2b0e1249bd2d6bd06ebf090d10c8780b6ad16bda181e51bd8b1a7c12d9ce1b59132b7f1daed05b6dea3ed0ad1eec9c924d9c0869529f4d0abf134aaf0f7a9028ecd9acd20b7efaed725d2ffd4b33089a09feb35a4b0c5c717f4cdffdb1d8fdea5b727c5fef0ef2ce18f96cb06ee8ba1e30c899bc7bf16bfbc92f71bdaccb8d335e29df59f03c5fa98c30dfc9ae3fb1397ab89d731c0cd9de136dbddc3bd09daca8cbd0ef5dab29928fdabeee52e98bc94c10197a8ddc106b2b9839d24dbdb97a729f6ebbd8334ad8c88bb0290e8abdf20ba8abfe925d59ae5c50cc788f7974f4d9e08a0039400060280010303030309b8da91c30392f3b0c10201f8ef0ee914000617016adadae38905d190d799830205eacd19d6030313000701cf01edb2bee703e092c29b03c5d2c98303b8b2ccb702f692ddbb02e8f2e0ef02ceb2e7d702c192eb8b04fd859bb904efe59eed04d5a5a5d504c885a9890485e5ba8d03f8c5bdc103de85c4a903d0e5c7dd0297a5f7b5028a85fae901efc681d101e2a6858501a08696890192e699bd78a6a0a56b86a3d903a6f8d4870399d8d7bb02ff98dea302f1f8e1d702afd8f2db02a2b8f68f0287f8fcf701fad980ab04b6cbb0d904a9abb48d048eebbaf50481cbbea901b8b991af01ab9994e303e78bc5912711bfe92cbb03020089000000000303000000000103008101d800190101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block9 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 275 0x501ca018102332a3f380705019c301019050101010e0502ff020c140402018d22020c5c0b2c200d16020d090101011405040000000002d90201360006018d01028502010400050187010400810000000001990212171f5955720802072a06010c0502001a000504010303070001fcff819702aaae81dd02b9bdd79f0327de05cc030300891193e7fd05dbf7ff17b491c103779c09d92d00071601032185e4db18b294a9020980c21e940f0006160103f1bec7a901a5ea97e3021b81c7349d1000084c0103030000030301c59ebddd41dfbf9f02d9d190950308b1841d8c1a00062a013fd0c8f3159aedd10203d0b913920303008921a79694990b8d87b1b30201f38e85019cd90303008928000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block10 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block9 (.nil))
      17 190 0x3030080040006550106e304030007700103e302361116161e0b085539053c0a02010e0503df1500066a01090c01050081000400087801cf01000b7801054601040003030400050a010304d7040400056e0103fb020300052b01fa040200040007510103dd0200062d01000002cd0214265155240d2001080502cb02030000030303030800010600811f00071401d9020100040005040103030800000500061201b10201000400050401030307030005090101ad020104000b0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block11 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 576 0x50c01f904010000000007000503a90193040103000603e20102e5021e6509532d105d46020c060402010e1200062201030308000105008100000a000503a001b5022429125b3717305f24010a05020010000504010303070008b08e9165e3efbb21f6cfe9032b8105e9030300891cee9b8b2d879fe30cf8eccf1d91f1a72dcecc9b3de7d0f31dd99ddf2df2a2b70ecef1f71ee7f6cf3f99ffff0ef2c8931fafa3872fc8a7df0fb9f4cb1fd2f9a307bf9dad17d8a285388aabb507e2f3c9189fcebd28b8d39508aaa08118c3a4d939e0b0dd09b8f8f129eb82a13a8486f90a80a5a91a99aa813acbb3b10aa3fbc51da1deb52dbae38d0dacaff91dc5b4d12e828fc53e9b949d1e8ce1892ea5e5e10f82b5a11f9bb9f93fcdc3a90fa68bbd1fe2e6b12ffbeb890fedb7f52086bccd07f2e0d7188be5af38bdeedf0896b6f318d391e728ec96bf08dde3ab18f6e8833a93f48709ecbc9b2a9ec5cb3ab7caa30ab3e8d31accedab3afef6db0ad7beef33849fbd02dce7d1238ef18133a7f5d903a4948913bd98e133efa29103c7eaa52bf4caf33c8dcfcb1bff9cb72c98a18f1484c599249dc9f10c89edfb4f0181830a8b03020089000003030487c6aca78501118a03d5030300890fe8d89bad14ded4e08f0209df9f1faf03820008180101b8f7bbaf0294d4889d021d9ddf36ab1000084b010303000003035ddbf3fb1f9ed1a902ce90ebc30309899d1ea21900062a011be398c509a188970203f6cf13f50303008902a1f7c7df1a85ea91b50202878bd801a3810303008928000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block12 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block11 (.nil))
      14 188 0x30336ef0407000501cc0107c10200065801c0040200000500050101030100116a0189021b1d496b164e2d3318190a050287020312000a0180010523018000000300052f019f0401000400076a0107a5020300055b01a404020000030300000900050801f704010300053301052d0108010009010108430102970228080906061a60091810200e01020e05029502030000030303030800002000061201d90201000400050401030307030005090101d302010400070101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block13 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 134 0xa3b010db50401000006000801010a2b01051d01cb02057401392a0701516f2010010c0503c902031400080601030302000b6101c102010000045501c505310a2b287a5b47020c13000a4401bf021e052e5e103c74161a161a010c0502bd02030015000504010303080004060c4246180c0d019b380e030c12001601010002ad020100000700
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block14 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block10 (.cons rankEightThird13component_25Block8 (.nil)))
      15 395 0x1b7a4bcaf02cfb7fcfd6fe7feff030394fb10e30303008918000604010601000502b0010502a9010601000504010303070026e5d1c10123a305a30303008933bbc7d33c9495c91486dcc30369ea0991220006029a010f9d86bee1a3108aec97848f11e6b7c7c9e712d49d9fecd303a9cd96808f0497b2eea2fb05f2fe9ee8d306e0e3f78bbf0797d6e39cf50885bcbbbfe109e187ec85b90aceedc4a8a50ef3e9fdd6c10fe1cfd5f9ad11bd9b86bf8512ab80dee1f10adcc3efaef90bcaa9c7d1e50da5f4f897bd0e93dad0baa912b8d789e8c513a6bce28bb101b2bbcfb6a902a0a1a7d99502d79493eacb03c4f9ec8db705a0c59cd38f068eaaf4f5fb0ab3a7aea4970ba18d86c7830cfcd8b78cdb0deabe8fafc70ea1b0fbc0fd0f8f96d3e3e910eae284a9c111d8c7dcccad128fbac8dde312fda0a180cf13b4938d92852722bd059b030201f1000839010303000003030389a893eb02a4fbaee903a5afe0830307b8bc1bb503030089000017c49bd707ec899d0202b6ad0fd3030300890303063600180101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block15 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 831 0x3030200053001e90100063001066501060100064101a50201000400087701050a01054f010505e3010ba5040300074d0104ef020005080104ee0402000006000701010307020005280102b90201a70a3b2004330630280701010c0502b702031600051601800303070005000805ce0101e50201040006058e0101c9020100000303060900050401030307000cbaa39f012c9c05f40d0006059d010197b4f4ed02c3b5d3c9059bb7918106c7b7efdd0da3bbc9a90ecfbca88511a7bde5bd12d3bec4990399a8de9104c5a9bced079daafaa508c9abd9810fa5afb2cd10d1b091a913a9b1cee114d5b2adbd049aa2d2e305c6a3b1bf089ea4eef709caa5cdd310a6a9a79f11d2aa85fb14aaabc3b315d6aca28f069c96bc8707c8979ae30aa098d89b0bcc99b6f712a89d90c313d49def9f16ac9facd717d8a08bb30a9ffe8ecf0bcbfeedab0ea480aae30fd08189bf16ac84e38b17d885c1e71ab086ff9f1bdc87ddfb0ca1f1f7f30dcdf2d6cf10a5f4948711d1f4f2e318adf8ccaf19d9f9ab8b1cb1fae8c31dddfbc79f0da2ebecc50eceeccba111a6ee88d912d2eee7b519aef2c1811adaf39fdd1db2f4dd951edef5bbf10fa4dfd5e910d0e0b4c513a8e1f1fd14d4e2d0d91bb0e6aaa51cdce789811fb4e8c6b920e0e9a59510a5d9cabb11d1daa99714a9dbe6cf15d5dcc5ab1cb1e09ef71ddde0fdd320b5e2bb8b21e1e399e711a6d3bf8d12d2d49de915aad5dba116d6d6b9fd069bc6dfa307c7c7bdff19aed7f7b54f0184d40a9d03020089000000000f82a6b3db07c5b6e4ff109591a48f08d8a1d5b312bae784f70afdf7b69b13cdd1f5ab0c90e2a6cf149787adc50cda97dee915a9f29df90ded82cf9d068ea2991092d8b0850198f992cd11a5c3a0b906f78fc4d11783d9d2bd0889fab5854d8ae6a90aafd095ed02f2e0c7910bc2bb86a10485cbb7c50c8bf0bebb04cf80efdf0d9edbaeef05e1ebe0930fc4b18fd70887c1c0fb10d79c808b099aacb1af11a0d1b8a509e3e1e9c912b3bca8d90af6ccd9fd12fcf1e0f30bc082929713c6a7998d27369706c4030204e10008380103030000030301effdb0c54fff909702deb180bd0309a9f81ed803030089000021b9d48f0b939c850203e7d513ce030300890303063500100101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block16 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block15 (.nil))
      15 181 0x303000026df080005080126de04020000060007010103040200053a0104ab020005080104aa04020000030303030a00052501eb0224171057040e0a306e22260a18190e0502e70203160005290109390102d302251405100c4617730501180404010e0502d10203001800081c01060e010504010303080300070801063701060001070400062b0106210103030803000901010b2001010700810000010300810000000d0005040103030703000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block17 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block16 (.nil))
      12 145 0x20007010103040200092d010a87040300056e01030300800000000004c3020b00051601c2040203000b570107120104870401000000070007430106370101070081000500071c016f02010000000002862f192b2707146b222624250c00001700051701010600810000650201000a00050401030306000000000063020d26511e0d01810b06080502000000001a00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block18 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block7 (.cons rankEightThird13component_25Block6 (.cons rankEightThird13component_25Block5 (.nil))))
      17 170 0x610011a8304010400066701060e010fe10200050e01087a01c5040100000500050101030400000002cd024552022c0a3a23276c0404010c0502cb180006280100800200050a01070081000400062201fd0269085002941f03020312030a0501fb02031300062901030305030005390101f102010f470808060327240c10200c020102100501ef0203001a00050601050100050a01080100070a01030304000303080700180101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block19 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 1268 0x66d2b2cb4bd7b0a90221bd05980303008913d9d5d106c8c79b17d8abf50364b808fe030324000605e80122eff49f2482a2d50207caf51bf90e000601ea013d9483b103ccbc80bd04e6879dad02f0aabd9103ade496d501b887b6b902d1d2d3a95bf5f38d04e68ca0a702f0afc08b0489fadcfb02949dfcdf02d1d7d6a35bfaf68701f5c692f70584ee908303adf39fc301b896bfa702d1e1dc975c84fbfb0199bed5bf04a8e6d2cb3dad929303ccd58f9f02d1e6df915c89fef501f5d59be50584fd98f13db2958d03ccda929904e6a5af8902f0c8ceed01f5da9edf0585829beb0199c8dbb304a8f0d8bf03ae82a8b101b8a5c8953db798872716e0e130b401c1000c05ea0103030385b3f7e10181e6d2cb01beec91e1030787fa1afc1700062a0106a0d0e119f1d1e30203ade012cc0303008916c0ecbdf5138487b2f70201cce6ea01919e0303008928000607ae016ba1b88d23e0bdaf0201f09e0e950303008912000a0a01060401060003030f94eba7f103cfc591cd23fcace7bd18b786d1991693fbe49d0aced5cdf92afbbda3e91fb6978dc524929cdcf518ccf6c6d101c2aa9a892db4b8869d2b91ad99a11fcc8782fd08c1bad6b534b3c8c2c92ed0f5b7b7238bcfa1930c8182f4cb3bdcdea735d085f3e32a8adfddbf138093b0f707baed9ad30c96f2ea8351ccd3df20feb4a9cf15b98e93ab139683a6af07d0dd908b27fdc4e5fb1cb89ecfd73691d5d48b2accafbde713c1e3919f07fcbcfafb05d9b28dff31cbbffa931ac0f3cdcb0efbcdb7a713d7d386d70892acf0b328bf94c6a31cf9eeafff1ad6e3c3830f91bdacdf2fbea582cf23f8feecab1e96abe19912d185caf532fdeda0e527b8c78ac12595bc9dc519d09687a102c5c9dad92eb7d7c6ed3393dd969d27ceb6fff910c3ead3b104fec4bd8d02dbb9d0912ecdc7bca517c2fb8fdd0bfdd4f9b9069b81eea7328d8fdabb1b82c3adf30fbd9d97cf0d9a92aad301d4ec94af2281d3ea9f16bcadd3fb10d9dac8e90594b4b2c525c19c88b519fbf5f2911499a2e6ff08d3fcd0db02f1a9c5c94f54ea08d30392000803b7010c969e8710a0c7fd0206b4851af30e000603b701049df6b49902fbaaaaf5369298ad0498caecb102f0d39ba501ce879281048df3dce102eba7d3bd04dcc3fdbf03b9f7f49b74dfe1d304d798b5d703afa0e4cb028cd4dba704ccc1a68703a9f59ce354dab2e304b79386e701f1faf49f4faeeafb04acbbf7970389efedf344d7dbab04a790afaf0193a7fc8904f5e0d08d02b0c8bdc5018dfcb4a104eb89c0bd03c8bdb7990183a5a4d104e5ddf8d501d1f5c5af2fa9bc8b02ef9686eb01ccc9fdc703bde6a7c9029b9a9ea5048cb6c8a727139c902ecd030201c500080283010601fd0102fad0f4f911ecc7a1ed09aa9083a50588f4b48102f5fca3e511e7f2d0d909a5bbb29105849fe2ed0cbd9af9a7089bffaa8312ecda87d30ecbbeb8af0cb8c6a8930897aad8ef12e885b6bf0ec6e9e79b0caf9d85eb088e81b6c712dedc94970ebdc0c4f30caac8b4d70889ace5b312da87c3830eb8ebf3df02ded58e8111d0cbbaf5098e949cad04ecf8cd8902da80bced11cbf6e9e10989bfcb9904e8a3fbf50ca19f92af088083c38b12d0dea0db0eafc2d1b702d5abebd911c7a298cd05ed8bb2ef2748e708bf03020089000003031789d9fb13f1dbf90205bfe81ab601de000615011681f8f103b5aebbeb0210bfb92de20303008900000000030300000000010300812100170101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block20 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 265 0x3030080000005ab080005080105aa040204000701a201a5020b2b181d07161d019b0e540a030c0503a302140005018a0103030803000a0e0105008103000a01d00101c302010005000504010303070078e1aee928a0baa301d0c7f2e1032bd305ef030300891997f3fb08b2d1a92de6c3bb030182fa0a952c00071601031a87d3d5218a97e70209f1f01fcd0f0006160103d8b3b0df02f4bdafad021dd5d236de100008600103030000030302c9dcadfb6df48fa924d1afe303099aca1ebf1900063f014084fdbb15aca9e90204b0a715830303008918c5dab29913db81af830203b0d212bc0303008924d3eef7a707a6c9fd9f8d02028b82ea01a49c030300893d000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block21 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block20 (.nil))
      14 152 0x1000743010cc50200064301064f01095901a901000c0181010523018000000ee305000508010ee204020400066401060e010bf904010400083e01030304fd040500054601030100052a010800000001060081080008220102bb020f1e0401850c381417493c03020c0502b90203000003031a00090101061201ef0201000400050401030307030005090101e702010400070101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block22 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 214 0x11e9020000030311e8040200000d0006570105e30401000006000501010301000a01be0101f502010005000504010303070001a6a2fcbf01ebf7adb54ed2b9e7032ccb068d030300890abbf8a118fee6f733aacad5030185e20ac92d000a2e011cd9fcd315e1e7c1020ad9f620f00e0006160104f28cce9101d0d9c4db02208de438f91000084b0103030000030341daf2cd15f3d0ef019af0bbed0309fbb91fdc1900062a0105dc8c8531c1c7870204deae15ef0303008912aca9de911d96a9dbfb0202a0fc8701aaeb0303008928000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block23 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block22 (.nil))
      15 169 0x845010080000300084501ab0215280c151b135c08063001a8060c010e0503a515000c018301064b010eb502000508010eb40402000006000701010304020007330103d302476514212e30116414050a0503cf020e23013447020d01575801102c030101100503cd0205000003032c000b0101062801bd021f1101a60a020c1e1a4b0d184204010101100502b90203001a00050401030307030005090102b102010400070101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block24 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 177 0x61c0105420180000000000500083c010ac904010400062a017a6d401101923c073a190502010c0e000c3601e90100061f01e80402000517010303000000000600050d01cb0401000004c30700061701c204020004000b650104930200000303049204020b000515010700810300081f016f02010300072f01cb180e0d52631323620b010b000b18012b214e0188140c2602c1031e06010c0f000910010105008103030807000a01010063020100000600
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block25 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block19 (.cons rankEightThird13component_25Block21 (.nil)))
      15 662 0x107008100000303080b0009039e015702010004000837010703890119f4fb890191e7c88f30cd98850303bce511cb0303008917000804dd01019d020104000504cf01050401030307001becaacf0126df05c30303008915d0f399329ba48b10deb6d903749e09c9220007029801d9fa99c0ad0ef3dfaacfb10fb5abadd8e906dd929fd39d10fa8fb6f59108a1f6a8efc508e3c2abf8fd0ba99df3b10dd19af6859b04f981e7ffcf05bacdeb89870ed4b2fc988b06ffb1f4a5af10999785b4b310dae388bdeb0882c9fab89f0bcdde8ffaa702f5c581f4db03b79184fe930cd0f6968d9704fbf58e9abb0e95da9fa9bf0ed7a6a2b2f705ff8d94adab01d380cdaac50aece5deb9c90baeb1e1c38102d698d3bdb50cf395eadfa9049afcdcd9dd04dcc8dfe3950df6adf0f29909caa1a9efb372889be9e701b3d49ef39f0acdb9b082a306a1ace8ffbd0fbb91fa8ec10b8f85b38bdb2725f005bb030201ee000539010502a801000003030185bed2fd01c089bcc701d3cd8ab5030896931cdd19000602850105f99ac131cba19b0202d4f010b30303008912000e01f9013fa4c9e0bd51bbd988811b9eddd8f12db5ed80b52dde9fc7f13ff5aeefb509d8b3c0a51befc2e7e924fb8abbcb379299e38f759eb3ff138caddbc313b4e0a2ff25cbefcac349fa8e99cb01c683c2f74af3a5efff02bf9b99ab26edb9e8b33984c98ff739acfbd7b34bc48afef715a78fcfe727be9ef7ab30c9e6cb8d42e0f5f2d10cc3fac3c11edb89eb851f83bcb2c1319acbda8555c8eaa98d0d94dfd2b916a0a7a69b28b7b6cddf4ce5d59ce704b1cac6930dbd9299f51fd4a1c1b928dfe9959b271ff10582030200890303000034cea2d9f511c4e0f3a702029efc0f860303008900000001e6000504010303060300120101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block26 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 426 0x6300100800200084a01052001fd040100040008640105060106180130a704010000060007010103070000000006000502bf0104b7040104000502b701800303070005000802e20102d702010000029b0202ea17461401c2019801950224240c0e08030e050200000303062300050401030307001d9eaea1012d800698030300893fbab4a71593bc8d3286e787030187810adc23000601f70100000b8aecd5f507f2f5fe9901c388cee115f4cbd3cd05fcfa9d8102e583c5a513fecff2b510e6d99ad90f9addeeeb0c82e7978f05d2f9e7d702bb838ffb0a8cebb5f706f4f4de9b4587aee314f6cab3cf17bac0a0d714a2c9c8fb0df2dc99c30adae5c1e712accde7e30f94d7908708e4e9e0cf05ccf388f30480f7dd85698185a91282cdb2b90eead6dadd16bcbf80d913a4c8a8fd0cf4daf9c509dce4a1e90890e8f5fb04f8f29e9f1692becbaf12fac7f3d311aeccc7e50e96d5f0890ccadac49b273bc106ed030201ca00063d0106390103030000030302cfd8f9db0283bcf49101ea88f2a3030a9fb0209503030089000024dee6f10c9fccfb020497d114c7030300890303063600100101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block27 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block26 (.nil))
      15 78 0x100074a0101050081000500093a016164019a3e011a260649490a0c00093701100101070401070003030605000504010616010303010700810600060d01010300810303080700140101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block28 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block27 (.nil))
      14 179 0x63b01008002000801960110a30200057d0110a204020400061d011e310101832f570901e22623251701010e0012000a1401065b01010600810000030308090008010108790173023c0660141b06610206010a050200000000130005010103040200092b0115e504030005390103030000000005fb020900051601fa04020300092401072c01030305970401000075020100000104008169020100150005040103030603000508016702010300070101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block29 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 583 0x3030400065b010400000004000803fd0108ad04010400064301051901ff0100063601fe040203000942010603ba01e10240331804164a2410030e0a0503df020300003689160005080136880402000006000501010301000803f50102d90201000500050401030307004af1f6ed18fba7cf5ba0f6e50328f706af0303008920b69eb7398bec9329f6cb87028bdc9f3cf7a4a7158cb5bf05f794b31ecce28f35b8f3c30dce84db3ef9a093178eb1ab11b9bcef2a8f8acb1af9e9bf33cfb79b3ffa9e89188fafa108fa8e9521cfdbf11bfae7b534d0b59125bb94853e90e1e114bcb6d12d9284ad1dfce3a136d2b0fd30fdbcc10992cdd93abde99112d2faa93ec1e0e916d6f28107c1d0f520979ed11ac2aa953397f7f12482d6e53cd8a4c11383f9b12bd9c78d1cc4a6813599f3dd2fc4ffa107da90b93985abf1119abd891dc5a3f7369af1d32785d0c73fdb9ea33a86a9e7129bbaff038699f31bdbe7cf32c7f9830add8a9b3c88a5d3149db6eb0ec8c2af279e908b1888eeff30debcdb3d89a3c9159eb4e1068993d51edee1b11989ecf531dfbad122ca99c53b9fe7a1078a91cb1fdfdfa710cabe9b29a08bf735caf2e50de083fd1a8aeaeb4f7ae50b840302008902de0006380103030f8380b9f90bbeaeb393020ae78722a812000b1a01a69d83cb018cdf8199022182dd3bb80f000a4f010303000003030189d6a4b702d585f8cd0285a19eb7030aedd5218e1b00062a0119b5a0bf3889f8c5020594d416ea030300891bdde8bde320a6e9a6c10202baecb501b2a90303008928000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block30 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block29 (.nil))
      14 126 0x60e0103030000000500094e0106ef0403000d20017902010300074c010401000635016b020103000645010854014124184e3001c31a018a01190a0d00050a01040000000400061501010700810400082f016d0201000000000303080001050081001000050401060f016102010000010300810303070c000e0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block31 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 105 0x106f0127235d314c652c400501910a0000000e011d125202950c3758019148520e190e20000b3f01160e02964532018301c7050b01901b0702010e001400060c010836010106008104000b220193020103000e01011014010107008104000f0101007f020100000600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block32 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 78 0xa3c01040002000b2001040100051201050a010620010106008104000501010616019d02010300050101050801030308030006120189020100040005040103030700000000000185020100000e00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block33 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block32 (.cons rankEightThird13component_25Block31 (.cons rankEightThird13component_25Block30 (.nil))))
      15 76 0x61201030312ef04010000030303030c000a3e010bc302000003030bc2040a000529010508010701000708010500810000000001810232020194283932154b24020a05021800240101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block34 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block33 (.cons rankEightThird13component_25Block28 (.cons rankEightThird13component_25Block25 (.cons rankEightThird13component_25Block24 (.cons rankEightThird13component_25Block23 (.nil))))))
      22 54 0x303080000000007000504010527010401001027015f0201000400050401030307000103008103030800010500811000210101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block35 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 811 0x1a0f3ddd301c290d8d90201f8b10eb41000052701030600030006060103030600030306000682adff0280e4d504ffc6d70357da08e60303008903858de8bec305d8a9b3d1d1020eaf03c70303008904b8cceb01029ace0fe50303008901f294ac9be10106cfeb1bad4c000802960104f1f29cdf03d4dc87db019aafddd305829ea5f703f5b49a8b02d89e85871df1daff0485e0a3a303b79598e10299ff83dd04e4d7b6fd03c7c1a1f902bad7968d019dc1818903e899b4a902cb839fa541db90e504a9c9d98901ef9daf81528799fd04caa1ebb903ad8bd6b572dfacad04dacdf4d1048c82ea8f02eeecd58b34c0ab83049caef3a7038fc4e7bb01f2aed2b704bd8785d7039ff0f0d302d1a5e69101b48fd18d03fee884ad02e1d1efa9029386e4e775f0cfe327a5c5a12713efc32fb1030201c4000c4c015ee4db01defb99024ba308d20303008920abf7ff87010caa03bf030300890afce1bd0105d7d61aef280006160104a3c4e2f7038dc395b5021187832ec50303008914000606010000000003032993d2ecdd07e7cf80c905d083eca124e4bcc48d3fc9def3a91e9ddb87951c868ff2ed3b9ac8cad92bf5babcc10ac9b6d0ad08b1ebbc8527c6a493f101eb89ff8d20ffc2d6f91ee7f7c2d13dfcb09abd0d869082b32c9ac8da9f2a82fdc5f708d6f9d9e323bc9c88ff0290989ceb40b989ccc31f8d85e0af0fe7f7d2972efcb0aa832ce4e595db0bb8e1a9c7269e83d8e304f1ffeccf02dab4d8a721eeedb09315abc6f1df34bfffc9cb32a8b4b5a310fcb0c98f2be1d2f8ab0ab5cf8c97089e83f7ef27b2bccfdb188daec1c337a1e799af358a9c858713de9898f32ec3bac88f0d97b6dbfb0affebc7d32a94a49fbf39dec0cbb518b2bcdfa1169af1caf935afaaa2e50fd4908e812ee8c8e5ed2cd0fdd1c50ba4f9e5b13cc0a89b991b94a4af8518fcd99add389191f2c912b5f7dde531cab0b5d12fb2e5a1a90e86e1b5951dd0fde18b3ce5b6b8f73acdeba4cf19a1e7b8bb348789e7d712db85fbc310c3bae79b2fd7f3bf873fa28feafd1df68bfee91bdec0eac13af2f9c2ad09fcd9aaa3299192828f38dbaeae854f40f7089303020089039a00080c01010400810400170101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block36 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 595 0x2000801800148eb04010400063a0107d3020300054901d2040200075f0106410102fd02011e0907042739114c2808010c0502fb020315000508018001000603e2010b01010612019301000b42010530010289020903184c011a0f7920010a050210000610010401000503a40104a104030005140103030080030305070005038d0101db02010005000504010303070029e5bcbf0df79495022d9005fb0303008924fccbf521e9d8930ba39db1030187b20aab270006250107a7dcaafdb9099ed0b6a593021697049703030089088a82e3010a9ce520911f000602cc0142f9b1d703b5e0ef830496ab8cb302848decb701b385879b04a5ecc4c701b284cf02f499c1fb04adcda0d1029bb080d502fbfa9e8569dcfe8918d498ed038bbbd69903ec85f3c901d9e8d3cd01f8ebc3f504ebd381a14798c1a903b9fffed502e8f799b956d9f9bd01b7a496ed04aa8bd4995ebad5c703d1a292f304b1ecb0a3029fcf90a701cec6ab8b04c1ade8b71cf3a8bf038fdae5eb04c98ec4c102b6f1a4c50397bbc1f501859ea1f902bed280cf2cb4e0d301e5e8bfa92742c6079f030200890fa9a499e95ed999aae533efc6b89d1ebadcfef913e0a8a2a763909db3a338a6cac0db22f1e187b71cceb0b3a30799c6f9ff4194d2d1d72bdfe998b32185b4bbe10bd0cb82bd45cbd6da953096eda0f125bcb8c49f1087cf8afb05ad9aaea9131ed6b037d4030202aa0008430103030000030337c0edd512c0a4c70209c2c41f81140006250134d9c58b11c8c1d90204d6f815de0303008902c4abda9101029489b801a6fd0303008923000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block37 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block35 (.nil))
      15 594 0x1ec84d3c702e182da8503888286ef0303cbef11f015000801d9010606010303060300070401070003030cc3a6a319d6cbcd08c7c3ef03789709de15000601980105b9eae984975aa3d2d3bb02e0c9ebc5c303e3dcf7fec701b3f9ace69902b78cb99f9d04bdb2d291a505c0c5decaa904edcaf9fddd0e83e3cd810294a9fcbf890397bd88f88d67d9bddfdf01eaecca98e303f192e38aeb04f4a5efc3ef02c4c2a4abc103c7d5b0e4c50197f1e5cc9713279405c7030276000532010902df015e99dff34f80e3810208b9cf1d9b0e00065f0113bb90ef06beb0a50202e0b810d60e000721010b02ed015485a3bb0198d8dfe10202a8d90fa603030089030306000303060014becbdd0122ce05a30303008925ee98d7228fc7890bafed830367ec09923900061f0103bf8ae8f1bb01118103d9030300890b8e8aa90107ebea1cb519000601e1011eb796cf47c88bb30199e9f4fb01c2fae9df0390cfb1d303b9e0a6b7048c828fff04b59384e302879990c102b0aa85a50382cbeeed03abdce3d104f9b1abc51dbdc3816fdfacc90198f0a1ad53d8a6fd7ce99be101cf8b85a901f89bfa8d03c5f0c28103ef81b6e504c1a3a0ad04eab4959102bcbaa0ef02e5cb95d303b7ecff9b03e0fdf3ff29cddecb52ded3af01a580bcf701ce91b1db04a59c9ae104cead8fc51bca9be544db90c9039be5f9cf03c4f6eeb30196fcfa912717c3bf319d030201c1000641010303000003036b8689af23d7ade50207a6cd1bb6140006250128c1dbd93d8e8ca30203cbb0139c0303008906b3a6fdd30101d3dfbc0193d7030300892300170101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block38 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 604 0xa7d01080101052101ab0402000b7701065901063b0104f3020005080104f2040200000600064401052601fd021f17211a4a201301a1180b190606010e0502fb02031700093201062001ed020103000803be0109d70403000514010303008003030507000503f60102990201000500050401030307000e9feca921eec8c3022bd3069a0303008934ba85eb0adbbaef389f9dff0ec0d3833fe9cea7168b83ab038ea9f719f09bbf1688a2db2cea94a319edbaef30cfacb721b7eb973899dcdf259d83ab3bfef4f3278fcfb53df1c0fd2af4e7c901969ccd32bf97f108e0ccf536a4b0850cc5e58908ddeca51fbfdded0cc384b923a4f681148db4e12aefa6a917f2ccf52ed4bebd0cbae2c9239cd491109ffadd2781eca517eaab852ecc9ccd1bcfc39932b1b4e12ec9bbfd04eaf18132aed49108d0899539f984b9109ab9bd3dde9ccd13ffd1d13fd0e8d715f29ddb02f5c4a719d7b5ef0abff4cf21a1e6970ea58ce32586feab219f85c73880f78f25849ddb3be68fa32ccece8302f0838730b3e69706d59b9b32a6b2a108c7e7a5368bcab50cacffb93dd5fadd13f7afe17ad6ad17dcc7f502eda2b719cf93ff06d2bacb1db4ac9308c586d51fa6f89d0ab7d2df4f0182fa0ae0030202d800063c01059495ad889f04eee1e7f3e502188004ad0303008909c6bec5010b88ae21b71f000615014ee8a9f703c8a5f6ed0221998c39f30f0008510103030000030330aaa783108e8d81020aa6d720a0140006350145dfd8a546edb5e70205889516ce0303008905e982f8cf01048bee14aa0303008903caaf97f6e70102aae1f101adda030300893300130101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block39 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block38 (.nil))
      14 65 0x6170171020103000533010700810004000535010801010b0401070100050401081c01030307030005140101030200060801010500810303080700180101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block40 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block39 (.nil))
      14 133 0x61301000028cb040005080128ca0200071d0180030303030500082b0107b1020005080107b0040300052701070a01e10100060a01030306cd040106000c300105eb020000030305ea040200000106008177020100000303030308000303080001070081240008010106170169020819462d78170908050102010c05021100050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block41 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 111 0x7502010000030300800303060c000501010704010701000910010518010529010601000504010303080001030081030308000000023f0e02f63901c83901843c0c0f160c00000003030724000b08010107008104000b01010b17015f02010000010500810303070c000a0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block42 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block41 (.nil))
      14 403 0x625010080020008230105c1020005080105c00402000500095c01064c010518010502bf0106b5040104000502b701800303070005000802db0103a7020407261f564b10100c050a0503a502260b31131305082b183d0f0908010e0503a30205000003030303062d000704010700030316fc89dd07d4839f02c6d6b50377e70af315000601f20100001386d5b19b14f9e3878f0196c4d6af0389d2aca30cc996d9e70ebca4afdb12a2bfdbc31495cdb1b709aab7ae8d0b9dc584810f83e0afe910f6ee85dd02ecf8d6d904e086accd08c6a1d8b50ab9afaea90dbbb584b90faec2daad1394de86951587ebdc8906fdf6ad8508f18482f90cd79faee10ecaad84d503df9781ab05d2a4d79f09b8c083870babcdd8fb14eb9286bf16de9fdcb302fb81abd304ee8f81c711ccb2dae513bfc0b0d917a5dbdcc101cfafd5ed0eadd3af8b10a0e184ff05b5cb81d5273dc406fb030201cc00063601063201030300000303768ad2ad56fbdebf020acbea20da0303008900002192c5973ad3da8d0204a9e514f3030300890303062f00140101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block43 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block42 (.nil))
      13 154 0x20006340101060200081d01060f010d740101070200055f01060100065f017d010010018101091e01008002000616010a9b0403000a5e01072c01030308910401000001df27040c085144341d22580701010e001900080601010500810000000008000919014401ca3d1b4a3e0c591a054b0101010e001100081c016f020100040005040103030603000508016d02010300070101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block44 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 509 0x80493010d9d02000508010d9c02000b34010745010500148f0400050801148e040200000600063401051901c50100061901c404020300094201051d01058b0200000303058a04020b000602d3010303008003030507000602c501ab02080a255209390678301e060a02010e0503a502030017000504010303070011dae4bb3bb4c1e9022aa806bd030300890299a5a52bde8a8f39caabdd037efa0b9c030300892a000501fa01f3fdd08dfd0498dbe393df0214e604c5030300890ae1888f0109cba222f21e0008028c0102e1f9ddf904b9ffabf502e585eac504bd8bb8c102eb9e83dd04c3a3d1d902eeaa90a904c6afdea502eff096cf04c7f5e4cb02f2fca39b04cb81f19702f994bcb304d19a8aaf02fca0c8ff04d4a696fb038bdd87fb04e3e2d5f7038ee994c704e6eee2c3039581addf04ed86fbdb03988dbaab04f09388a70399d3c0d104f1d98ecd039cdfcd9d04f4e59b9903a2f7e6b504fafdb4b103a683f38104fe89c0fd03a7c9f9a704ffcfc7a303aad685f30582dbd3ef03ac9c8c990584a1da9503ade292bf2720a9fc3cb8030201cb000862010303000037cb8495b68b12c3d6dcbcd90696c7c9bef30318ad04b1030300890303019d8dd6b919d9c6ebd3020b9ce321d531000827011f9db9ff3a8281850205c29b17cd0303008908e8beeff50102c5c2c401b5a9030300892300110101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block45 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block44 (.nil))
      14 77 0x70101091c01075f017102010300091701092801053e010a2c0100006702062c1d34019a0402010805021000080e01080001030400071601070401070003030000010500810a00130101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block46 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block45 (.nil))
      13 59 0xa01010e12013ba1040100000007000b0c01040100091c010303080001050600090b01010600810000000008000609017702010300050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block47 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block46 (.nil))
      11 58 0x62701000100113c010500810300073201a102010004000d0c010000030303030800030308000107008110000f01010001870201000000000900
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block48 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block43 (.cons rankEightThird13component_25Block40 (.cons rankEightThird13component_25Block37 (.cons rankEightThird13component_25Block36 (.nil)))))
      18 93 0x30366b5040700054c01030300800303060008370102e30202a243026c0c013201a618010a0502e1020315000a2501000002000a2701010400810400081c015b020100040005040103030700010600810303080b00180101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block49 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 227 0x19f02010005000606010501ac010800000004000722018701000e51010303080003030000010600810c00062101018b026f291e2003107d2b052808010c05020000010500810303071b0006019b017d0100060f0100800303050000006d0201000c0008040100030307e898af02cdb2e56f90f703509f07fa13000627012791b0f90d85e5d3024dce07e9030300890cdff1d9d513bfb3acc70224fea63d8f2100083c0103030af5bbfed307b9d7adf1021297832aec120006220102fbc5bbb50111cadd2a0a00051101769683b6a10108b0ced202c992030300891100110101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block50 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 95 0x303000001b50263063c170110100189018f4008010c050200001c000836010105008104000b3a01ab020103000611013c05019b0745527e01c00a000a1201030303030800030308000a00121901010600810303080700110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block51 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 101 0x303040010010108060101dd020104000f5d01d1020103000e2f01074501b1020103000515011e186d07063c02c7242102020c0d000601010504010c08010106008103030807001001010001a902021e57081f49100d1308060101010e050200001700
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block52 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block51 (.cons rankEightThird13component_25Block50 (.cons rankEightThird13component_25Block49 (.nil))))
      20 339 0x400052501057a0155830200000303558204020b00066c0104010005660108d30401000500050401030307002eacafa50fb9bab70225cc06e5030300890e85eab704d7a3bd1787f5ab0370e60be12600082a0101f0ebb2ab8303a1d7c8e69102159604e1030300890303049b8ae2910109e1cc24c90303008926000879013fc40290008255f7c2f7f32cfe8480a73fefe4dbaf16f6a5e3e302b9c6a7fd3ea4e5fad15196c6d5d9289d87de8d25878a9cd160f2a9efa50effac808d4aeacbd2e136adec96fb0db4ad9faf20a68dfab75c91adcd8b47d4ce91a51edb8f99d90a9eafddf3131da4e43fab03026d000a6001030300000000429bc1e09be5168995f5b3f74792f4d999cd031adf04cc030300891ddf8db709f584bd020caa8c23a42f000625012bd5afc10ec78feb020687d618de0303008907edaececb0102e5c4f001be83030300892300190101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block53 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 142 0x2ad0201000003030303010700811000061d01029702300f5c08391e593905030a0502950203000003030000001a00164801e1021a0f1f07171211385f1731010c0501df0203000001f80b19121266220c44242b0833030202102800060c0109080103030803000e2601df020100000000520c255912121e04012803010c14001001010001d3020100000700
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block54 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block48 (.cons rankEightThird13component_25Block47 (.cons rankEightThird13component_25Block53 (.cons rankEightThird13component_25Block52 (.nil)))))
      17 126 0x3030303040001ed0a000b5a01e30100061a0100800303080500070101076001bb01000c6001061c010e6001084201052201b30201000001b10201000a0007300101ab02000632010303080300061001070081000001050081000a000612019302010004000504010303070300050901018f020104000b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block55 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨101,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 349 0x7586b9e7a901d28da3f68d01e1ceb5cdf30280d0d8fdbf029091ead5a5053e97079a22000501fe0103060002030303060003030193ec8102ad8a9b0274fa0a940303008907c6ecca9702ab8480c308f9b6e8d902c2a498dd0990d780f303f4eeb79f01a6fa92b50706b2db1af10302008949000701e301bcf6f1f90187b7a8cd01be8792e36cd7c3f701a3a7ae8d0501c5cf0d9a1d000642010203018d7d00820303050a00075c01030305f3878cfb08e487e0f705ceb4c4b505858fb3a901efbc96e704e0bceae301cae9cea10705bed61ab32b0008250102035ceaf9dd0cc78ac9019e8395af43dce4cb16c9cc990501a9ce0cfc1d000c5201459cb396e31fc5daaacd38c285a2a112ebacb68b0456cb09b40302008903ca88a7b505e3f69bf906f0ed969b04a28fe6e705af86e18907c8f4d5cd08d5ebcfef0704de9018f40302008900004c00060a01010100810000000003030a001b0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block56 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨89,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 530 0x3bda4d4f705b2c4c1d101f5f7e5c103adc3dad1079883b48501e696eb9b05fec9c1f34cdcf98904b79cd2bd06acbcbf970a54a5083500052b010201000549010600030326c983b3cbbb28f39ef890d52dc7d6819b892ff1f1c5e0a3040cae039321000a790161e2e503ff80ff0256c208ac03030e000a01b0010503ad0103030306000fd9e18702acddcbe901ddcfe0cd01b688eaff04208405a803020089159ddfd2b1c30199a3fcbd90af018bf9f1d3d1dd3bfdb0dad9f12ed3a5f19b9f13ff909e9dfb06d585b4dfa9070ab80351000b4d0140bf8889bce722d69da691c90294c9f4bb90c56581f4e1b29d29b09f9adbe10bc7b4b7b0c3018697e0bf82c768aef5dbd7a92cdda09580ed0ef4b5b1d5cf0a4989088443000c560133d4c1d9e4a734aec78190e935e2d1cfe9ed36bcd6f796af0408fa02fd1d000a2d011986dddcdcfd0adea895ba912b89ba8ea88703ca8db1e8db23f59faad6d1053edb07f123000c018d0148c9978dd5f966ee82d3f28d7680b8b780971898b2af9cd327aae892aadd45cfd3d8c6f154e289bbd4fb0707dd02e72f000a5201028ae0d293899d3ae88295bfe302d8d9a9d8b4ef01afcaebd6c1cf6ecaefbab2db01fdc3c39beda13ac3cec7c0c501c9bca2a8fb8b0188bca68cec970297b4f9eea6dd0a368c07b8030200890303054f00071201019f0193008206000a0a010303050300050d0103030600020100810800210101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block57 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block56 (.cons rankEightThird13component_25Block55 (.nil)))
      19 206 0x2e4b5beb705a4aab9e502fd87fafd06b899a5890490f6e6a106d0ebe1cf078290dadb029af9a0c5079ae397a102b3cbdd8b0a48eb07d303cb3900054201030500078bb697a102aebcdd8b0239cf078003b90303008903030500020303030500030302bd91c3e557cab1ddeb4188c0f5b735e7c8c19d045d8109cd0302008902cbbc92c3039dc187df0894d788ed6ebedbc105e5d4dccf06b7d9d1eb0292c8c5f907058b8d19b5030200896d00081c01010100810400061201101a01030300000000010300810a001b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block58 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 131 0x30305030005370103030600030300000cd4f2fd15e499811aabec830374b20db1190006370102030000010106000e5f01030305000df3f7893aa68dcd23959cc350bf98ef39aea7e5056d8a0cfa03020089000003030426000b280115a7f2a71290c4c710c4edd70302ba8c168c030200891600080801010300810400130101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block59 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 296 0x197a1dabd01ae8795a132b5f3bf0d8187af01b9b9f2d350c386f93de8d0f101948586c30801b9ad0fc62a0005560180a5eca7bd50e68dd1a566ffd7ce8348aedc88e70193b2ebc7bf5ec8a685c501a9ccb5c49d74e1f082a3084fb80a972f00064a0105240105200108cdddd50aacd8910b9c95af03019bde0eeb03020089010300810000030306001a80fa9d2b8ee3f121c4b19f0eafcbfb04e599a9050188f00eae3a000732018ce196b501ddeb99fb2ef5dce77397dcff0195a8dd8b01a6b19d9101c8c29d9d01d9cadda3080184da0ea52b00071801cdf1cd16d5c5f507c797a7030180da0e921100072f01e2b8eea561868ad94bbdcfb701ca918aef20acd8f301b4c8cfcd0ae49dd1019f8094ab0878950e890302008900000101008132001d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block60 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 460 0x526013fd9f09f040005270104e3e3efa5069abcc4a7051da4068d030200890dbce1e4e705e397cfe30da0fae19501f6b2c5a109b495d6d30544aa09aa0302008902030000000050ff8bd19922db84fe9d018ad2f585e36de0cbafe30bc981d4df2e9bd1d7a173c0f1dca5019693c1dee70857ed0ac96a0008600101a2e6d5ab2bc0a2a736a29cb907a9ba814be690dd128bb49356c88aef1cedaea50801c0dc0fed0302008970b385f8c761eba2eae35fb4d2a8bd5c96bca5b55ac7b1a3f159dfebe38f5890e0e1cb57a99ba0e90852cc0ab05800064a0105240105200113fdffeb05ae9ba709a1c99d0301a1f60f9003020089010300810000030306002dc8efdf3cc4dcbb3f8483f54482d2e946c1faa305018ea80ed33a00077901b69995a9018c9e96fd01cde0a7b34bc9f7c377a0d7e7018d8c87f901b8e2e89d01cece98af080189fd0ec92b0006180104dfe6ad098ad2b10ba088b3030185e80eb61200062f016dcc92b72efc87f301ba84ddfd019399f7d50fd482d13e81c9ff019adcd8db01c98aa089087cf80eac2900072f018ee08aab01e6fcd9c77ee991c901e1d586d1019c9dabfd79c1bed33489e3ff11adf6d5086fbf0df7030200890000010100813200250101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block61 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨149,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 408 0x284fcb0ab1fe0aee701c5bbd2dd03208406a2030200890380d6c2af02bd84d1a306afea91d1034ae009c92b000a710119e9e8db9930f6adb3c508cdf89eb321fcdc96ff2ed48e93a505608e0aed030200890fd686ca18aef5f810c3f2d30305a0e41cdc03033600065b014582b4cd02eacc88b103fdb0f2a3031dd606920302008904f3a1efb908a3deb7a305d2ab95f70345a009b203020089023000057a0115d3a2caaf119387a3d519caa4cca72ab8df9dcb32effcc69d0559840ad21e000844012e9dc5a502c3ee8123c9b9b32995e9a30ddccde10501c3a70ffb03020089169dcbd2cd19eee4e4b907b4c3f0ef1bd7b1adaf099d90b9e50553da0a3b00057101071001050c0103030303000000000303060012afe4a50ecf9bd90cdef7b30301909c0edf1e000620010ffdcddb39fafa853583fde52b9685a5269f898505018bea0ed51a000623010303000016aed8f533dec6c92085db9f42b6bdb32eddd289057ecf0eb91d00061f0127afbbc905d9f59141a0bddb1bfbd1a709a99b8d0570fe0e83030200890000010100812300270101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block62 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨137,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 370 0x768ebdb57f9ba6e5038febc78f0320a306b4120005180181dceec304a384d08501b6ac9ad7034ba809e5030200890218000528011599b59ed72da4e5bfc117fafaddbb1ffee093890ad4f5b1830560ea0b1d0005029401030302000602980102eab5ce9b01eae9c2af03c1a4afb5031eac06a5030200890fd79ad510c999ff14c6ca9b05c388d509c0b8f10501d4b510d2320006240102b491c2a908c6849ba123eff6bbab25f5f283d30cd1fbabf1055b840af2030200892200071001050c010303030300000000030306000589c6c108b0cfe50a8494b703019ced0fb01e000524010300810000069ce0e328a4c9b71882b2f339a8bde12986a79d0501988a0fa60302008901070081000003030000428deeb12683c2bd1684cfbb39f5efcf29f6fccd050189da0f884700061f013dade8851082b9f544b4e4bf1da8f49b09e2fc89057af10ed01900061901030318cac3e911f3d6e50ec8a0a3036f9d0e8d030200890000010100811d002d0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block63 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],137,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block61 (.cons rankEightThird13component_25Block60 (.cons rankEightThird13component_25Block59 (.cons rankEightThird13component_25Block58 (.cons rankEightThird13component_25Block62 (.nil))))))
      24 390 0x30302000501d301e5f5f108f380f302fbd5d10324db06ca10000601a401067a0109af898df706a79689ed0ce5dc95b3036e920bb3030200891ae799cc0ddb9ef30adcbdb81fc6948e0ff0a5b61a97f5b20ac286da1fabddb0080682ff1e943e0006018e01000016c9ffcf03c3e4be8b0196cc94d90322eb06c4030200890686e5c2d302cc86f7ff6ed7d2d50351a609fe030200890231000528010acd9bf4b504c5d58da9248591f99701c1f1d9e32181aec5d10568c30ba903020089030324000e01cd010303030305000303060900051c0115c2aa8f02a7c4bb10f3a199030196800ec8120006240103030600438bb6e327e893cf309689a140f1f4c5499fea97050183eb0e8c1e00074301ceb79dc558bc9ef944e7df9778eab89b1dbedfd36595f8b909ea9ff151c1b8d7087fe90e83250006170110c0e2f91a8af6d111c8cb8f037bfb0df01100072e01b8bcd2ab01b6e18ac7018e92cfa957ffab813cf5d8ed2fb0efe314a79dcf06e2b4c50873df0de80302008900000101008131002b0101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block64 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨131,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 322 0x61d01af82f5ad018fd6a78f031fde06b70302008903aeaafb9503d9b3bbb903eef7dbcb034a8609ea03020089022b00053a0112cab0b49b24dbf3bc870698e5bc892de4d4fffd0fa1c6ffff055f9a0b921e00086c01071001050c010303030300000000030306001088e3830ce997ef0b99b2a50301a4850fdd0302008910d3dab1ef0fc6eb868b0597ceacd90346a60aa53600064a0100003eadccb135db80813ee1f4e311f3d5ab1afaca8d05019f850fd2030200890103008100000303000026fcebab10da89b738a2c1d905c8d8bd2d9190df050190810fb4440006200105cfe39f0c9edfe301eff6b531fa98b127cbaf83050180c20efb1a0008380110f3a1b703dc849b09bb99810374a90eb61100061f010798e9d14389a4bd1ba498d716ade1bf399cb68d0571aa0eae03020089000003030101008125002f0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block65 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨127,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 446 0x3030603000526010203030304000ca38487bf0fbb86fb9b118788b5890352c10ae61a000848010303060004fb83f735f6afb315e68bfd11fce5912ea3e1db0501a99a0ffc0302008903dcf98fb31a8a9befdf27a9e6c59108d8decff515f8a9a5a70548c20aba400008640101a8e1868962bf9dcd01b2b0808328d1dccb019afa87ef78c2bf8133d3ada5119be4b70801a4870ff1030200890dd392c2cd37a9d890a177ff96ceef2186d1a2d74c94faf78b61dc8fe1a5018ceab9b5d901a2b1ce9ff30846a70ab35c00064b01000013bbeab50ba7e4a911cfa0e303019f8d0fdd0302008901030081000048b3f6ef1f83fc8b578aeea501a1e9b19d0aabfed91d83cfb742b2f0f3558ac1d1080194c60f4400085301bbae9bf30189befa9f01c3f48ad1018cabc9e970c7a9b501c6e0da9b01aafcb9e738fee8cd080184c80f992b00085001179f81e31ebbbbcf1fd5c5a12289d8c523a3e2970577fe0ed31900075001b8c29e951183d4890185f2f78748c689af0196baf68301bdb5acad3293d281598e88ab0874f30ecb2800062101030347d59ec749f0c8c34a9fe4ed4afe9dc14badb9eb056ca50ea30302008900000101008125002f0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block66 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨127,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block65 (.nil))
      14 733 0x27dba0f704ce86b31bdbd3fd1ebf94910a9586db052ee5079019000504e301c8f6feeb04dcafbff701c9babffd036d970af113000a01990113a0d294e508a0a39b9906b5c686f702e08bdeb375aeca9105018cb00cac0302008905fbc68b94df01d7e4d4eebb02cbfce1b7e90321f10688030200890ebe97ab678fa9ab0193b7f2ab0307d6d320d550000a7f010303030306000bf4f7b3208ae3df23b98b912a95d9f52dc481a70527cd06ea0302008901f88fcdf76aaba1b323b98b91035cb40ab835000a01920101b1b0a59920bcc0b99d3b908cb319d9dd8cdf26a983ccf50576e80beb1d000601a2013fb3a98b0194a7eb8869fc80d10306bfda1fa913000a01a1012c8cc0a950b4b9ed3ec59ee30186b38dab1ae6e8cf74c3f2a108f7cdc562d4d7970825cb06e5030200890cb1feb7b514c3c6b8a90490d4e7e70df8ebeee312ecf7b2a10557d90aaf48000a0199016ab7d488fb2dcedaf1c77df6f580a961aba7d8810f9a9ea5ed29fcfcaae35fc2b8b4cf7aa596b9c50870e10be103020089030378fbbfd564a68fc359fbb7ba030695a91f8e030247000802bf010b92cbcabb01b991c58707cceac2e908a0a8c0ad02e08dc08f0522e806d40302008915ddd6f2df02fea0e5bb1680fcd6f50fe195a7e90cd1a1d0a305519f0a9540000a01a8015087b2d7b136bacde09578dac184bb7382aacdc370969fb287289e95d6e925b28abbad6abe88fb8f0868ba0b2c000550011de1c79320a6bc9812d89391159d88960ae294881cebe7a512b0f39714f5e89c0805db9b1ec1030228000601940106f0b3fe8504d6c58db90aadebecd709cff1c793039ad0c2b10520de06c40302008904e0fac8e10284fdd68510f4bfc1cb56ff9cd70fc6c1889d054cb009fd030200890203000000001180d39c8f318eb98aab05d5c6b4852daadfbcfd4195ac81b901f1ece6d715dcb9ab9368eac58ab108629a0ba80302008910c5ca8d089185c310e989940305afb71df903030089019000170101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block67 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨113,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 382 0x30307ee889f0101be9610f703030089000009c9cd939d0bafcdf6f103e599fcfb0351c00b8a2600095e0191f58ce101f9f8929903bdeec1bb031aab06ae030200890cd9e1d609a9fbef049df5f2159ea7ff1092a2820501b8b010ec31000624012a9199fad919b3b583cf1f97958bfd2aded59cd930c2b5a587054f820b83030200892200066c0103030000000017f3b5b9029dfff507fbe79313b7b5cf19959ced0501a6fa10cb0302008903fae8a8ad2f8ff2e9b112fe9abdf70fdad0f8bb28c8dfdeb90547c60aee4200063e01000002aa9682e304a8a3b1b702fe97f3e50315a4068b16000c01930103030600029becb103ff9be10fc4b283030186ed0fc41600072001eee39d1da4f5a32ca2dcbb09e1d1e118dfb8f9050183b10fbb190006190103030c94c2990bcf9cbd0bacc9cf0379da0f911300061f012ea1b58b30f393ad26849da310a6b18f05b7bb850573f10f890302008900000203139df9c50f90e3a50d8a98950367db0ecc03020089010300813a002d0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block68 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨113,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block67 (.nil))
      17 479 0x603d20109bf808b0889a6fb07aebab3032cc1079f11000602a201066d0107e3cbb8b7059cfaefd50ac9cfbdbb030185c40cc6030200890bf880e420c7e1c81acbe1960307a6e0219a03032d0006018a011da3d5b718dcb5a309e19cbd16b8e59907bdccb3052a9f0799190005028001c3b9f28347f1cfdf04b3d6d2c50362c80aff12000a018b0113a9f8c1e519c5ebf5a113ef9b85ef08c1f9a78b02eba8b7d9057edd0cbb0302008911e7faa012f1b3a11bbcfba91cc6b4aa1cf49cd51fe2dfad2090c7d8219a80d90806f78f20fe4800087a0129ca96b9059593811ccfe7991f9ff0b70ab5a5bd05279107870302008904aad8cbbf06c6e8c6fd04b08edcf1035ba70ae431000576010601cd01df88bcbb25bef5dc9b0f9a8bd1bf0cbfd1f489208a82a1af0575b30c9d1d0006760101a589c6db2ec2adaa4884ec870306b5e720ac13000a760102f5efb0935ec6fcd701b8e1b6e50324e506f60302008905deb8f9e301bdfda0a302e2beb99d0355ec0aca0302008902300005570114fcd897b121e9a3d3a523fbb09da3289fc9b19f2ab1d5fb9d056eaf0c8003020089030345c2b0ff0196f7b7cc6aebefbd030684cc1fdf0302008900003d0006160103030603000510010203030304000303000000000303060f001e0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block69 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block63 (.cons rankEightThird13component_25Block64 (.cons rankEightThird13component_25Block66 (.nil))))
      16 511 0x15b5fbe526edd89922eba7f71ae6c7b316e497910531d307a5190005029c01f3ef97c168c1f7e522eba7f70373ec0b9111000a029e01020307cfff8c01ff888d05c296c703d1eef20794fdac050194f90cd01c000601c20117d8c7a919b2deaa1ec1a3ad030892d421b3030314000a03a80107a5a9f307b2859707b8b2e9032dae078211000c54017eb284d506bcb8a0dd029492e09f0301888b0c94030200891ab5d1bd10aeb6ab148eb6a40307b8d2209403032c00065701030303030600058590b70294bdf35c94d10326b206dd1600062001066d0105c8fcf3d906e2d0aca507afba88cb0373970bd4140006770124ef81ac70db8dd00196d193e20306a6a71eeb13000b7601daccb39d01a495979102ffd18d9b0324b806d70302008901f6f78499078da7f1fd02af8da5ff0355830a9b2b000a760116eda48cb7178faaeed326daf6cf9d17a0ae9fe126ebfa80ab056da80bca03020089030339dbfffb18dea4c7089fb6ed0305fd9c1ed136000a01880101d9bda4df0382a1869b03d6d2f6f90321e006c70302008905d9d7acaf05daa9948701f3b8b1ad034ee10a81030200890203000000002ae1949e95278d8c95bd2ec9a8d09f0d84aedcbf14c0cb97a10565a20bad030200891486b2e51e82c1ff0882c7c211fed6dc15a886ba0dfdb2fb11a6e2d91ba2f1f30805c4f11e85030200890182001d0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block70 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨109,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 577 0x47e3b2cb0391dbbad702b3828b9d031c9506c20302008903effa8d0888d98105d6fbcb0301c593119e29000703a601daffcba108cda3b58511ccfdc9cb23ccb1f2d72ccc8c879d0554bf0ba41d000878010ae2c4b4e10890cab28d0be4fffcb306e7cdb0e30abc82fb89051ba706bd030200891af1d0f30fb499a01b8bc4ab17a1dcba07e0c9be0501bf9211933c0006340122e2b9cb8f018ebaaffee73d98f1cc8765d4b9cc8d2fbe8fffcd14b2fb99ad7384ece5f357f9d7ffd30851f50b9d2e000821010203030304000da9c7a0e171e3e4a90bc5ffd88f034fb90b8e190008640119d9c0bd67e0a4f174e1b5cf01868dcbf7018ee3d78b01938edcd5019be4e7e901a08fedb30801ad8a10f2030200895aeabe829952e1b982ed1ea3bfabb33ec9e490cb4edcf6c3970a8beab9911a9efcebdd6f839ba8af084a960b875c0006570100003cb5cdc963cfb9d90186e9dcab09dea6e7219abdf32cf8c9b944b4e0c55092ec8b08019aba10b329000501c8010300810000030306002abee4a92cd280810e94f6e30ef0d5ab2e89bd9105018be70fe82300062e0143c68ab737ce9de116c283bd28ccf0e3018efafff707c0d6bf6deee5d301a185ed9d0801889a0fdf28000851010791d7bd15cdd6f11882ac8f1cebd6cb1fa0abe9057e960fb419000630010197ea879d08fb9d9d01b5c39ae312eea3df0185f3cce301bfb6a1a56e8be5e301a7cebaa50878920fac030200890000030312daadcd1bfaa7dd1dbfd1b520caa4e5228fcebd056bc20eee030200890101008153002d0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block71 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨109,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block70 (.nil))
      17 660 0x303030306001fd5aba91efaeecb25cdabe70aa8fa9910fbb7b5052e9207b01f000501d901fad5baf503b5b2e3e50392e1b89d036bd60ba213000a01890111f4d4d607d6c8ee23dcd69002c7c2fa1ecdd09c05018ab70c19000503a00117a297b51985b6b41eaf93b10307c98621e7030314000601a00139f3b88b0798f7df65c3d48967fbc2b92bc1c8cd4afabcdb0ec0c2ef2df9b6fd082be507aa0302008909b488d4df01b59f9a930391adc6f506c9caa0b908a5d8cd9b0566970b9947000a01a2010aff8ffcf115af8dd4cd51b2cfe5ab2ceaf8a28b54eda4ad9f68eebab2e91ca4b6e4b530a5cce9ff080183b00cd82e000601a1010dadbdd901978bd2cb32aec699030797d621cb13000a01a00140f8b4f31beabb9f40b1909f718fac9f09a3beb515bb85b52dea93b53a81dab50828c807980302008905c38de9ad0ac3868b970897da88d903c18283dd0195d6819f055ed40afd47000a0199013bcf85acdd5ee7a6a9c964d68193db1bd8d09cb770b3b6e7ff21c7ab86c976a291d29127b685f0db0879da0cb92d000601980177e4dfe033ab96e0118eb2a00306d3fc20f812000a01990108cda2b5a705968afeeb06aad884b508d3f28fc909e8bf959305269107861e00055801e4dbd4df04b8f9def707ecb4a5810ed3a9b1951286e3f79f0558ff0ae303020089020300000000078cb09b9d0385a6f9b102aee5b3df2bb2fdbdeb0181e2a8bb2adcbbf8992ba0e2e92a85fab2c70872b50c9b5300063b011e87d69e6de5d6ca0195d4d6e00306a0f920a903020089170006520101e98695d6acd93e94c0e6d6e76cdd9488ff8b0304c202bc030200890303061f0005290102030303040005c0a7dfcd02adecbba164cee98b0360910bd403020089010300810000000003030628001e0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block72 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨109,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block71 (.nil))
      13 590 0x1eb885f51aa1a3f30a92d7a708e0b6d117bce2c705358d08bc19000516019eefaedf7af8efbb28fdcfe9037bf50cf811000e02d601678981a8892c9692eccd0edcdbceef03189405c50302008907b49bc8bf138ecfb3db02bc89989518fbe9a9a908a9a38de30501a98c0ed637000a01d60117bcef81199bd4de1eb885f5030bef9f26e912000802910151e3ad8b149add973df0e2d952e996b129adf2dd14d0a0f35383f89f3ea6a6b50836ee07fe2500052301c9a6b7ef05c0fd8f8b05ffcbc8a506fce8bad907bbb6f3f3050180820c9a1e000c01a501030303c1dcf307f0eb8a078fccd705cd8ff104ebf1be0501a4cc0deb1c000842010af4f3b09ed30d80d9b6bfff08bfbde3e7f10e86ccb9d0d509c5b0e6f8c7052d9806e6030200896080aeed01a2a4a4b26ed093df030a9ebf24cf3a000a02a00120e5fed722bad3830af7aa9d23a4fd990be1d4b305359807ef03020089038deecc8f03cd9fda870199dff3ad037c8e0c823100086c01066a0107d785a808c1afbe0201adc60dd00e00081a011afdd7bd10eabbab14a6b8a40309beeb248703031400067a011cacffa901be96c122aaf59f19b0d2a714f3c0eb0536c207d803020089018ec8be039ee4db018aa1c9037f9b0be00302008902033400054201030183e9aeb2a9068b96adf177d381d6c70317ae05840302008915e4ebb7e70da9a3c1d319edf2d5ad1784dad8d107d6f3c89b0501a3c70da93900083501028cfcb9ca9901d386adc9af0485a6f0dab90327bd06c60302008912b7c4c038adc8ba4ba8cab70308f8f523a1030200893100150101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block73 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨101,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 387 0x2030303040003030000000056dfc2fb2596d3c70cb29bed031ad706d01d0005028b01ada9b706e4b8bd0201bae511c60303008900001aaaac80a12d93f9abfd18cad88c831eedf1eff70aa4d0cffd0550860bbe3100094401e5d2a52081abc924dba58f2e8f989b32e991e10501a6d811850302008930ed9ccfdd06c9d8f4f931e5d6d9b723d9eae5eb1cd3f4ec850547b80b933b000658010000030306000dd39597010196f010b7030312000824012c95fcf52bd3d9cf0edcd4a70ec6c8c52ba7c28b050192ff10ad1a000501a8010300810000030312f4c7b510da8cf905c8d9d303018895108119000620011eaaeec32781e1a132c9e49d0d80cb8b18c8ce87050181d40ff9030200890000020304caecb90ea59a851392b0eb0374850fb803020089149fa2c502aface90fc0c8f3036eee0fa103020089020335f5e7e52accf0f93fba97d724f8b5c339e5dca10568bd0f84030200892f93cb971e95d78526faeea738c59ceb41aab48d0564e10eef0302008901010081018c00350101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block74 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨101,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block73 (.nil))
      17 389 0xaf783e120fee4b71e87ffcf189ab5ff15a3d197052be407bb0302008904b78ca79f04b5dde1b501bcc9f5e70366940bb331000a7d010788cfd5a72391e1dcff1baaa1abf10bdba0c9d503f3e098c7050183ac0cf71f00077c0189d5f1ab6bbac9b15cacf5b4030797b9229b12000a7d0111daf7e307cbc5cf21a9dbd902c3ecc51ca282cf05299407aa1900051801bbc69d9703d6978dff019cdd84d50360850b980302008902030000000025afc089e50abb8685ed26b0ced0ef10b9b3fe8b05bde6d4d9057bbe0cd803020089030301a1de9ed1018dfff2ac2faad0e40306e0b221ca55000901a201060601070c0102030303040003030303060b000501850103030600030303c6eee30101d4e211f410000648010ea1fca0c90ccefd93cd049aa9dbef035b970bdc140008520101c4849af10199c3a4b102f7c88093031dbc06de0302008918a699d9088cddf30201cea411e803030089000014f8b2e3b11cd881b6c725d2c6d09709c880bced12c2c5d6bd0558b40bd5030200894e001f0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block75 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨101,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block74 (.nil))
      12 420 0xac99aa709a1abcf038b8ec50336bd089611000601e3010a7a01030315fe86b0fd09b682de9110d0949caf039280f4db0aac92b2f90501a9f70e9421000a0191011d8f9f851df5d28c20a8eba1030a9f8825ba030314000757018cf2c906a381bb028bd5e90336f107ff1000051601848ab705bcf8c603fcdead030180890c9a11000601e001064401020307ebdce405f4cdd202cec9cc04f9868901d382830501a4d50dec030200892000062001019093b7965680f6ab018ddde1ab0309d3cd24d014000a60010303030306000b93cdb10bf98cad0cabebeb0331e607d51700062601067701288cd18d1df7f2b70daef0af18edc38c08a4c184050195b30da31a00060183017882e5b94bd59cba018aa4c3b0030895e7238f13000a01830113a0f9bb08a0b4871feaf1b902e091ad1aaacedf052fa107ce03020089048feb85cf13a0f9bb03e9a992d9036ea30bd00302008902030000000014e2c29556b78d9906f696877f8595d377a1b2db2fc49ec127e0bbc967d9eceb08018de40d980302008903030191b1cf933ea7c6bf14e2c2950307e0c222f2030200897d00150101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block76 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block72 (.cons rankEightThird13component_25Block69 (.cons rankEightThird13component_25Block68 (.nil))))
      16 384 0x2785e1a801139a048502b2030300890303050003030303050011aaa09f07b6d6fb05e3b5b502bcf2a969d0e30538dd07ec0302008904c78ef311aaa09f01c2afd105e3b5b507f3f8a7050184af0bfe4f000e01a601029ea29ca1fb02bcc193f6c702cbd0cfe0ed0318d5059103020089018b8cb2ad10b3edbcc12eaee68f18889e81cb0882dfab990501acd60dcc39000a0197010feb8bcc20efbee021bc92c410caf4a921c8f5ea21e2bcb610eaecc821ef9fdc0809f08d23fb030200892a0005690195b5df02cc9b8f04fcffc10337e607dd100005690195ad870480848501aad6d70301829a0be70302008902031700063601020305adadfe07de92b00201a7b30db1030300890000030301a496dafb5ecbbcc40190cbf8de030993eb23b52c000a5a010a99daeb069bb0e50ad5bea30334cb07c7110006260102030000000004e886bd13d4b9c00fa59ec006c6e8c00297cdc005019de20d8b03020089030301a9aef2e730ade4e648d3a99b0308d0b222d0030200893d001d0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block77 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨89,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 385 0x30310b7a3c50af6cefa0ec5a0c415e2c3d819b195a20501ea8c12fd1c000663013d8284d10488f4a3f105eeedb3c10364aa0c12000501d901099faa901ea8c48219d8eefa0305bea620f00303140006018f010203020305050007018d0106410108cecfc51bdc8bd102efc597099ed99b0cb6a39d0501d3fd12d81a0006410106b3fff88560b2fa8104f39a8483035aec0c9e13000501b1010400810300063e010b94a8ad0da2e9d517c3dbd30eaa8aa918cafca70501bd9512931a00061a010ab28a9ce906c8aef2990c85d681ab0351890bf114000b4d0105019901050003030400063d0113b2de9d0cf5c1841bfabd8d19e688da08ccd89e0501a6e811b61a0006190103bdc9b8bd01befaf3d13fd3d19b0347be0bb413000652010000030306000303050005b5e5f909fcd49703a9c6dd0301939210fe0302008901b88987e1018ccdb59b01cdaecca94bd9bcc476efcbf8018cbad3d201b7d0e38601cd9beae00803b9b61db5030200890000020303030400010300815c00230101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block78 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨89,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block77 (.nil))
      19 391 0x30302000a570117b8b6ed10b5ffac16d8af9e239d8f8229bfbef40501a9c50e920302008910a6b399139ea2f21c85f1fd0309a2e825b5300009029d0180e4ff02f1f98308b893910332b6088e10000563010902a001538383b523cab8a91bd6abe76bcac9b70bee92e363d6bcf503fa86a15be2b0b30801a0f30e86030200890f97e0d712a7b3bb1bd6abe70308e6ab25953c000801ba01099ad2d108f8c2eb02fdc0f90331d707fa11000c570122cf8aa522fdf3a60bc583b779a7f6be69d7abf461ef86cf529ebc854ab696e0080195870de303020089030302db01de008232000801850106c48ecb0bb8b9c307ecab8d032edb07e7030200891500085c017fa2c49b4bbaba9d5b9c8587709e93bf7adf9adb7fffdea9018ac0e5c5018fe1a99308018c910dc20302008919c1d08e20c8c8c613e7e0bf0307d4f823e3030300894200092201091c01020100060a010512010303050300052901030303030600020303030500030318e5a9b70f80eaa613c8fea20305d4ae2186030300892400230101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block79 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨89,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block78 (.nil))
      14 206 0x75501062d01aea484a907cb938c9902c3dbd9b30301858810c4140008660110f102c104000c660102030203000b019001000003030400164a011cd3dd950ca3f1892fd1b2c712cde2ef048bfb8335fba4ad27b9bcc159a8e5eb080198bb0fa82600083e01119f028a00820600050e011136010e88f8b716eea9f911e4849707cfb8d302c592f1050198ba0f8a1a00123601020100092a0125bddee10a99aee00cbf9fcb118b81a113b0f28c05019bc60edf030200891e00060a01050100050a0103030303060500140101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block80 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],91,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block76 (.cons rankEightThird13component_25Block75 (.nil)))
      17 432 0x4c9cefaf403de89b6da03a8a6d4cd0318a304b5030200893196939401ddb9ef8e49e8cfda0316f504b002be2c0008019e01030305030007060103030303060064b1a5812b82eba50eabceb70330db08fb030200890dc1f0fd019bc89ead01e2cbb5850371d60dd82e000c01fa0115e09cc3bf01efb6b4c707a089c1951281afdab117b282e6ff05019cc50fc21f0006330101eda3e9e18901f3a2f9c48901f6a2c1b5c90338e907d0030200894bb0c48268fecbc122ffc3eb030cefed29882d000c60010999e9e503f8e49901a8a1b30333b008e60302008903031700087d0108c5c6d31785cce319baf8bb1ea5cfeb20dafbc305019bdf0f9f1a00061b0103035ddcbff401a1a799b56ea6bae0030ce7ca28aa15000c019a0104f5af831dd083ef01d1e58109f081a50dff8fb705369008a61900051701eccfb2874590898301e2afa081037ea50cd70302008902031800065c01020305d2f3e404fca0d204ede88f04d0f78904c2bec60501a8ca0eb01c000836014ff6b8e38b01c780b5ea970282c5b4addd0330e20788030200890180e5d8964fb6bbab018bc4f8ab030b86a626850302008932001d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block81 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨79,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 436 0x30319cdccc14de2a5f567ecd2cf0284aadeeb029eb58bc502d2c9e4f902ecd491d3076eda0ad20302008908e3bebbc701d5f1f6b302dd9f9aa90989aef1ed74b588e303838fd0cf048abcf4c5070686f61c945300097a0194eda102cbbf8f0201bb860deb03030089020312c8eb8bdd07fad2bbf10698a3d99f02d3c693fb7197b1a9052ab0bb4ac103020089350008029b0137d7f4cd0166cf0abd0303008901d79bd99304c0e2a0ef01a7b1fe9d47dec8b106cad5b2df17f4edbb069aebd7e90705ceae1bdd030236000901ae01a9fcb4ab02dee1d39501c8ac90e902d6c694c901c090d29d74f5f1877297b1c326fcd0ad02d18995c10285eeb4ab0a01adb20dcf3400072b0107008103000601980103031ddfcdd98707000532012698e792ad0cddcd868f0460db0a9f0f00062e0101d6b3ffb10597c0fba502a9f3f2df03d0f3d9bb63a6d0f504a4b3cce901b6e6c4a30705a5811b8e03022a0006160104efa8af01cfe2e50201a3b50da90303008912000635010303060003034f8895eb833dbf9f9aad1aadb1f98108e4bba8ab0451ee09e903020089010400812700060f010303000000000203060900180101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block82 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨79,1,false⟩],89,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block81 (.nil))
      15 920 0x30303030605000504010203070001bcffe29544a7f0bb3efff68701b2afedad0427aa069f030200894c86a08be7c904f7bf84ba9d54e69bf9a6c766a693d4a4c342dee390cded6f868fc1e3c14bbedefe8ceb070ce803c84e0007029701061d0182e3eb03c5bbfd0270e709b70303008910000c06a901059baedfb905cee1bb9b06b5c6f2df05c4e5f9bb06abcbb0ff06defe8ce101eca1fde9029fd4d9cb0386ba918f03b9ececf10a5efb08d403020089023c000501fa01060029de80c903e1b8f69d02abffbec70df4d5c304fb8982ed02909693c15adcdbeb072add05ee270005049c01e0d8c302afa89f02d6d08d01c8e5f901f08de702beddc302e685b10701b1850bf7210005600197d8abc50180dbdbc904c3b0fa8b079ae2979701c190a8d908c6bae5dd02ece8f79f0709d7a51fca28000802940104aa969f03a7f7b90202ab910fc10303008909c893bb3493dbb728c89cb911b19ebd05e5dfbf0555f208a8030200892f000804ab0106d18bc7e901aec2f5b707a4e9aeeb05a4f5dfc302fdc0a9eb05f8d3c6c507a08f94c901fdc6c29707f3ecfbcb02d1a4a9990a4fc0089337000645010601000703e2010ab4bae6e11190fb88950aacf097af0a9ddaf8cb03b9d087e507f7a5c8dd0a9690a99901939ad7f703b285b8b30ed3e5ea910a248b05d237000501bb010317ab9cdb518ab3d701e3fdf3d501a593cfc94bffa6c70185debdc32cca94c1070195c30bbe2600062e01038fb6b1fd088fd8bbe101b3c2b3d3079881c3ff3bebbbf105bc8dc5d507fc9ecac7070896db1eb22800063e010502c401a9c4d7a56ceac3db02f4baabc701eeeec4e735fca59301b9e499894fcfc1cd01d3b7b5c31ac595ef019ead89e50a01fcd30ef733000646011894fde9f125f1cf9f952896b292db2cdff7f9e72f84daedad055cdf09860302008903d184fecf01c7a6daeb18c98fb1c542b7c8f917c4a09fd305399f8150b60302008944000601c90134e1b99d05c5b4f081090005019f0102bcccc2df0584f69e910394c5c5f505dcefa1a7071efd05c50302008901bee6e70292b99302bca2a901bdc08501e7a99b02bafbc702e4e4dd070180ab0ba40302008971db85c9028fdcea9d02dedddcc706b8e38ac30787e3fced08a5e5e1c108f4e6d3eb070782ae1ded6b00063f010000020301d085ed910287dfc7af02f792fbeb02f1aa90cb209bbdc757f597e503a68fb5991da787f7018cdabcb301c4b496d10a01d8ec0ed5030200890000020303030644001a0101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block83 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨79,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 641 0x3a6f8f59102bc93dbf50286e18fa70318ef06eb14000503c701b898bf07d6dceb06a5ff810301ae8b128d110006230129a8bdb326b2a4f7df1dee9cdd910ce68ca7f504a2848da7054ace0bed1d0008770101d398c3cf03f2c7c9ab04a2ba8aa505829f8c9905b291cd930517d7061d000501ec011ec4b48203b2c8980a96e6d617dfa3d21ec3c2900501a5e212831a00063301408aefeebd55a9ccb6a142aec9d4ef298ac5fdd71cb8c4928b168fc39ca509bdc1b0d90394c0baf30847850be60302008931000603bb0119c8e2a920dae4dd19b8b1f30af3cc9f03d199b5050194ad11ba1a000577019acb9f15f98dfb1188eeb507a8afa902b88fe305018dde11a103020089030320aea5d70180c3c39375e6cd9d31ff8fd560ace1b127a299df55cfebbb1cc5a3e9080185ca1180030200895ae7fd956d9dd9f954fad49701a1fbf6df24b4c8d30189d8f0fd0c91c2f171b5eb9b080180e910e803020089339fbba125e7fce53688a6ab1f8c9dc72facc78d057e8c10d9030200893be088db0191a9bdc713f5adc9018485f4c168a7c98d06d1e4c30192c0d6ef30eaf2a50878f710d101bb00067d01030302034e99bf9101a5f09ce51a88bfdb56ddb5e37587f0e701849d8ea901a2c7c9ad01b1dce6ef0865870fe9030200890ac7dfed28a2ee8103c2cacf3790b58b12b091d9055fc80fdc4a000501ab0195d7ab8b01948fabf7739a93f90680eeb131afe3fd01a982e79310bacbff01888dcf950859f20fb103020089020307e1eef2df0b9dd185bb08de94aef503df9b81e9019fdeaba3050bea05d604b8030200895200280101103401030346aea0c54a82c8fd3185ada44becdd9932efc1c00503bd881e9e030200890101008124000f0101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block84 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨79,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block83 (.nil))
      15 727 0x7ac8cca9f08a1908bfb08b4d0d6f508dbd1ece908ef92b7e30525d6071d0005039801068fbcaf1294cfcf1495bdbf1897999f1a98878f050287dd14921a00064c012ffcbfa0ad058ccdbd913488ca9cbf4ecee689f725e3a4a68b11adc3b49554dfa185b940a9c093c30871830d982d00063d011fa0fa8f019ee1da9934f5f3b30306979922f2030215000801b70102030303040003e1bceee908d086e8ed0b87abe5ef036dcf0d871a000601830101fc01de0082060008049b010790bbc8a90780f3b6ed08c383a0e302aafbe7cf03ed8bd1c505228e071d000503b6010dcde79f0debd5c30df0d2c90dfaccd50dffc9db0501eee713eb1a000601870162ebfb92fb5a96ffc68720f9a986a969b481f2811e87d597ad3096abb2a354b3d7e88f66c2ae83850866ac0c2c000502c701030339a5a2a00105ccb722ae030300891000060393014ac2e3c508d0aa99f906daf6949702f08e88d37ada82f1051eb807a41c00055101e8e9d709a7d9bd03f8a39d16f4ec8311c5b5e30501d58d13a21900067f0102dcd6dbef12888bc3eb4fe0cff8e52bdedecdbd54ef8c9bb969b7a382b71ca584899330ed9af091085baa0cce030200890ba2ef8e14d9cd860f8895bf0304ffa921af0303008947000801ff0102c289a995038aa9df8903aeb9fa83031bc707820302008908c8b0ff09e181f30aadaaad0301c0f212c92a00064e0111daf5919f01c49f8cdb1484d3ced50ed2b6f7e92192ebb9e30552d50c940302008919b1ed851c9c8a9c10f8a2a513e2bfbc09b483b41ca1978111f2daf914dcf8900804c2d82096480006440100000aa691deb308fad1ddbf03b7b0ca9102fe9b9f950888a787c7051aec06fe030200890794d2cf15bee1b70d90ffdc1cd3e8eb14a687900501bbf712bf0302008900004aafc796c9329a8ba8dd43c7eafad30594eed6fb66a3aa9ebf16c2cea8f177d189f0b527f0adfae70850c50c8d0302008901040081000000000303060180001a0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block85 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨79,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block84 (.nil))
      18 561 0x6b9e1b0f905e2abbffd04bea1ead301f68ebfff5284ead5052ac508cd0302008948f4a8c507ed95b3f90988c5cb970bbfa5f9d30cdad690f10563a10d933e000c01c6013cf3bab767d0d38341c3aad10edc9fb97cff9fa970a5bcc356f1f6f74a9894910801b5a30e25000502b7010abbc1ecadd104be89f7cab507d7c7978cdb01bfadfd98e704d8eb9cdb8d052be007a903020089578febab0d8e98ba3cf3bab70309f4f527b9390005038a010b029c0117cbe29541b5a98928908ae726d5a1ef56aa8cc30db083cd3d84eea154efa3cb082dc408a40302008905fce782f10ae2cac9d506e3f48b9b0d95bcad870996e5eecd056a9f0cd447000601a3010602b101548adbed018ccccacf4ce9b7cd59b0faf15fd4dcc319cde7ef1ff1c9c16c9c9fe708019def0ead030200891cdeffc20cd2cf922098e0e00308d18e25fc03033f000601ea0101bea5e9b2b6ab01a3ecc7ffd6e736ceedaac7cd03069e02f3030200891d00056301978d96bdf9a37bcfbfa9c4ef6df0d3dfaad50305ce02e617000637010600098ebbe505cbdef909dde393032c9b07f403020089021800071e0110c8e6fd0c99e5cd0a82a4f5030184d20dd9030200891600050a01056d0103030303060001ea8ca8e101d09ee68501c3a884d70326ee07d30302008907f9c8810102908214a00303008900001ba9a0a2a31b81ba9e8f158190ece10980be8a85038094d8d70574ca0da103020089030343fedc8e65e99efd21f8b4ff0306b0872389030200896800210101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block86 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨79,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block85 (.nil))
      16 519 0x6d9b2d9168bf1bd09dad18307aed0bf11b3f0b50501dda51aaa1a000703f201e8c5d58d079ac2b6e10cd682ebbf02b3c0e7cb07ef819ca90567d0119e1d00087b0124c903e7008275b3c389010af1e52dcd030312000c0184010ae009b000820ca485e707e9e5a31086f9cd0ec8eee104edcfcb05028dbc18eb20000856013682fcd8e33ffacaaacf41cec1f8a143e98c8ab944f6b193c545bd83d88b46caa8e1974790fba5dd087cee10a12d00095d0185038a0082469a819636a8a8ab018395c7ab030bad962b8203021a000a02ca0102030d84099e008202030303040d000601f501cfd285bf0bc8b4bbdb0bdcc4efb50c84e5d6e90c98f68ac3057fd2101c000701f601030329ba02f8008203030b9502b8008203030613000901f901051d0101b6e6c4a30197b69f810329d40984030200890391848aab01f5c78ee703a9dbb5ad0361990de727000c7d0112bdbec0f512f5c691990694bfc0a706a797b0b3139af5f1b10501839f0fd31f00067d01209bd69e0fc597b421acfdd4030bc1d729b512000a7d0103030303060001dcc6c5a3028791c48f029cb783c5032b8e08d50302008901aaaec3974981d3d318ab9bf10364cc0d9e03020089020336000641010ad9eb8ae910c5a0cafd03c8ceaea305c1e098ff14b7c4a0b5050188d80f8103020089000010d2d5fb13c395991c94d2f3030ab98627db030300893b00190101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block87 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block57 (.cons rankEightThird13component_25Block80 (.cons rankEightThird13component_25Block79 (.nil))))
      25 806 0x19c6b3d825c895be1ee5ecc52ae7ceab2ee899cd449680ad4896cbcf4eecf3dd52edbeff5498adb55eefa0e5609a8f9b649adabd0d27fa05c002e13b000602e901050100071e01020303030505000510010000030304000905f901070601030303030605001505ba014592e98f0eef80adb90bafca91a50fc7a9d4ed0c87f3b8d90aa898aacf0ff3bea8c70e93e39abd06bbd1c1c90ad4acfea904dbf6b3bf08f4d1f09f02fc9ba5b50d77f009c40302008905d1829be309d4fbc69101d3a5c8b901ec98a4c909f48af9a50df884a3d305fccafcff0a80c4a7ad0fb0bbb59501feeea9d503aaec8d8f0682e7d48307aee5b7bd0d69d10990018f000501940197a0cecf0bfea6af810dc2e99db109ddb7bdfd0ba1faacad03ffb7baab08cd8085bb01aabd93b902adbf87d902ef8081e90b94c4e88b0bd685e29b03f281f6890d63bd08f90302008901b3cdd4b904c9cc81eb0af5c8dccf0db8d4bbd303db88c48306f186f1b509ebb4afad0d81b2dcdf06c3808cff03a3e6e58f09d8febab106b9e592c10ceefce7e30d5df308ee018f000602f80109dcfdbee58f069ecfcfdbc90d8a90a8b1950cc5a492bb9505c8c8b4a889028a9ac59ec308e4c098b6cf05a692a9ad8952ffeacb810c91d38282d50afceeb2aa9308d3a592f98f07bec0c3a0cd0d548208ce520005019a01b99f8bb69301a2d28e85a503d8a3dbdf8103fa82a7bf8101cce8acdda5369bafacb702f4a4cffe9301ddd7d2cda50493a9a0a78102fcdca2f6930a488e08ba0302008908aa9fe282c5048efb97c2bb0be1fad4f6a708d3d3f6c5871d8ae1c4f30c8baee9b8e902f19bfcecad0edfc084e0a303e2ccb0ceeb06a8f6efe08f0fd0f0b8c2e1028dd2a5a0850bb5cbee82d70d3e9a07fd0302008902c0c1c78db905b3bfe0bd9712f29ac8f302a8adcdf5d302cb8584ab9f05be839ddafd62e4c4d1f103d5e2de81cf03f8ba94b79b01a893b1bd890a39d507ed0302008904d19ecf9f836cc98795e504ea8e92a0d90281e6999fe91bf396dc85029ad5dca1bf02ccb4e2a4eb04cb97a7eaa502e5a4a5a6c104e486eaebfb0a36ac07d70302008903030103008102a5002501010504010303050300060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block88 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨73,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 489 0x3036ad0e7a3199dd38d7a8cdea128d9ca8b046f870af30302008904dce493f507e486b7b904d9c482db04d383e0a701c8c1abc904cfe3cf8d01c5a19aaf070689b31cec0302008948000701b40192ced8fd07a1d3e32ea8979f02e6dcb2ff038de2f6bb02b5f1a177c9bbd5018b8cddb301b293a0ef01c5d6c2cd0a01bbd30e963300065c010203019b019100820303060b000701be017eccfba10180d0e2cf0184d8b1ab0186dc98d90468d50ad40302008906decd94a702a9d4b7930f9888c905a8fc8b8d038ebfdcc307f5ee8caf05dbb1dde50705dcd41c9a4400086e0105acb0a505c2c5bf0201b0ec0ded030300890104008100000000020303030600030316e092c5e511d98099eb07cadbc1f702c3c995fd0458cb0a9c0302008918dfa8a307ab8c86bf06a68eef8d089fe2e1089fc9d8af0695cfa9cb0590d292990704ec8f1b8666000c610138d1b0d3ff1d88bfcb65d680caf101bfdfa0b8d521f28098fb01ece3f0afc74ef6d08fed0754890a930302008956f9c6f906b19cce8d04d09acb9703a6b5c6d301c5b3c3dd079fd6caf105bed4c7fb0704ccc21aef55000c36010aeaede2bd6389c0f1c108b6d5b09303cea4cbbf01b6bfe39bf1019a8c999501b48bcae9c7074df109fa03020089000030000606010000000003030607001c0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block89 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨73,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block88 (.nil))
      16 889 0x6c5c0b2a322f1928502abebbcd104a5a5a6a906ae9fd0f50bd0b0d706a6bfb0bb03f0909d028ceabae90391a7d08f0a66e2098034000532010501fb01060003f1ef93bf5e938bcb04fad9e8a101a5fab19505c2c18deb02aee585f764f781fd072a93068c280005049d01d0a59501bcc69102afc3a301edffbf02e0fcd101cd9dcd02c09adf0701aed10cb503020089059bc7c4f308c59ef4cf7de3bfbd01dec2c1d103b3ae99bf06dd85c99b08b1f1a1890709c6bc20ec4d000b039b01c4a1f50385fbab0202c3dd1091030300891283e8bd0fde9f9918d9ade72acfcb8333cad9d1055cf908d3030200892e000803ed0151d6e7b702a1f4a5e505c2afa2c106ecf3bafd01efd2c8cd03bff086fb0583c58e8306d3e2ccb101d6c1da8103a6df98af0a568408bd3600064201060002000603a5010e83f4859711c39eb302c9a5e9991197f5a9fd6de1f8b310ceded9db05dda78dff24cba891089589d8e502dcadf2f70a278705ef030200890303029b01b200824eb9d48d0a9be6e155a3d8d362f7e1df01adffd3d169e1e6a501b4e9d8970701a1e90bf96400062e0108e7c0adfb0691cdbcf704e6d484b50681a2bea904d6a985e70280b694e355bcdca10708ecdf1fcf28000801840102030296abd1e302c0eba8dd0395ead6d1028084f88102d584a5f502ffc3fcef01dfd1dfd3028a91b6cd02df90e4c10389d0bbbb0a0291b50fc43a000642011bbb8ef92be7999d2ec3f0a333fd9eaf36d9f5b5056ccf09e519000502a801acc2e09906938aa99d0fcb8cccc30286ae8ddf0bbeb0b185053df99d53d51e00056f0106018901fcb0bdcb05e4b0d1a71ad08da505d2d0c8b908f084b701f0f0989302e4f0a2810721c305e2250005018901cac0d101ec88d302018af10bde0303008904bfe3bfcf08cebeaedb01b9c4d9a104c9ae99c506d0dbd18b01c38fb39703cabceadd0707cc991f873a000801b9010499ccf503a2b4ab0201ead50fa1030300890203030306170005019e0103030781f7972ff8cdc30a0005200102aba7dd01d3d3a6f301fcc9fd9f5498d4b50777e60b1600054c010281a0ccd906e8cfccf30206c6ce1da503031200065b01058dc0e703c985d10201cab60eb2030300891086d8ecc32ef6bdcdaf05acf2f9c122aa9fc1e530e8f5e5f70550b50989030200890ece9e85ab0af29b83870fd6ab83c9199ecb84cd1e82db858f052deea74dc10302008957001d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block90 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨73,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 625 0x30301ddf889b502a8a8bdb562e2e9e70316f706ee030200890bf8a9b108c7e9ab06efc9a80301a0c6129403020089000021e5878907cf96e51ba3a9cb12c6d9bf269aeca5050199b111fa4b000603c0010595f3e117b6e3f564db91ab05e3f8b36ae68c875388a5e923ccd9ad0beef38f080190c711d7030200890fe5ebdb5dbec08f6ab7f8ed7bd9ef950184aaeaa90188d3a7f30191a4a3870195cce0d108018bb511bf030200892f98e4b505c8a58531f8afbb24889aab1d908fe3050188ba11af0302008936f3d7f517c3eee979d4878f2de3fec707ebfaa3018ff496ed69fc92c9578090b7080182ef11a7019d00067d010303020316b7c89f019cc4e3ff79e094f10184c0e9e73496f6d561dc9ad911b2a7c73ef7cbcb086daf102a000501ce010d9aba8137a1858917d8af9912b5d7832cdbd4dd0567b510ad190005550193bef49d598cfec56dc9d9e30188effe8b0196c3909f019dacd9a901aaffebbd01b1e9b4c70861a410800302008902030d89e5a0c90395b3acad0fddd1fd8306defec7ef029fd4eda5050ce605f404c75000220284011e01ea01030319d5d8a336eef3932292bfee45bbc0cb30df8da60503e1d21fba0302008917bbf8fb4db1b1df07e9a8a919e5e5f522e484db0503cc941f8c03020089030301ac82e6d36cb4999739abccf101e8858e9101c5ffb0cd01b4fcc1eb0192f6e4a70181f3f5c50803b1d61ed1030200892488c0ab01b1b9ea933b93a3b10303a29f1ea603030089489193a53481d4e0020399b01e8a0303008901af97f1cd01b7dcc3df018ef2d19101acfae3cb3d9eebf5018490f0fd14b4f9a75ba6feaf080388cd1dfd030200890103008101cc001d0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block91 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨73,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block90 (.nil))
      16 828 0x3aeee82df06a8c3e8fb0a00062701e5aedc8908a4a7d7e30524f507e6030200890f9fc6bba3049c84eba7058ac293e106e7bce4d507d5fa8d8f0556920bf530000a0199011aa6fbcaf50ba2fe8de94dc9af8bd71caeb9f8df03e0ffafa35ed4eaf6cd4687b0ad9139e0d388b3086ee10dc12d0006029d016f89a1cf17aff8ee40a9aff3030687a823df12000a029e0101edbbcea303b0b6b5ff06d2d79f910491f3e9ed07b494d2ff0520f907c91e000503950183c1a9cb098ba687c30ce5dea8c10383e282c106de9aa3bf054cef0bc903020089020300000000398cf9a2dd56fe9ea2a11384a8b69f01aec7a7bf65f6f0e2832ae7ebbdb121fcfaf68154a18fd3a30862eb0d53000502bc0121b4d29413f0a9830daed48821dffca611f7a8e61b88d2a20b9ffee21fd1a7800805b3ef22db030200892a000601f3010303060001dd9ae0ab5ee6f2b71fccfbbd031de907a60302008907e7dbe504ef9dff08dcdeb10301d0e013a92c00063d01129391bce118cb88b0e12099879b93089982e5cb0fe781cffd0559bb0cd31e000701910196b5aff210818e8076b393f20304f2a121bc0302140008038f01059bb19ea96ad498890580fd9af703c688ee9707dcb1f185051d8607a20302008916e1ecb30593a88c07cba4910cbb9c9b0ef398a00501cbb0139e3b000670016ce9f0bab52ed1f9aba94bebac89d923d2b7f0b50fc5fde3e340ebeacee52cdfb0c2935e859dad950857940ccc030200890303010400813700060291010303060034d7d0a7029090c8a302fded84a1031af5078f030200890489f9c10893eb850a98e3e70301bcb312ea2d00064e0128bca0bae52384e3c5a92981c8f4d70bd6f6c1e311d3dbf1910550df0caa0302008911a5acee12b39e9d1ba2a9951cb09ac41cdfc0a91fd9eed1208994b6219785e50804b59920cf03024a0006018c0102f8dfcd9501a1bba18904b5f7d0c335e98b8303caa5babd0519d0078b0302008915f2a1861ce1f3c207a68b822099dce00addf4a00501b3b212e003020089000065dbe0af9307f4e7f1e321f3f5bab11af7e5f38355f290cbcd34f6f3bbd16ff19e949b4ef681849f084cf00ca3030200891ce1f3c20cd585922099dce003049a9620be030300890188001d0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block92 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨73,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block91 (.nil))
      18 507 0x1f3d0beb303e88ca3e7519aea9101a2d9b6cd058b89bcdf0527bb08cf0302008913e88eb915f6f0e70202949e16e72f000803a6016d85b88519e8fb835592abd542d38ff139b3c1ff7dfcc0c374dcf2d126f4a69b0801aaec0ef7030200890faee9b612eecb8e0cf7879f10b6e8f711cc89bf1af68dff1c8baec71fcb909f0809abf827c050000801ba0101adf4d5f5f1934ac4a4e9b0bf18ec8ca390950306df038218000821015bfdb980f4a90194a8b88cc9e501b0bdf7d2b4c303068902f5190006600106010006080109028501030302000802a30103030303060001ef9ebbf701fca1b0b3548b90910328e407fb030200891d000501d801053b011cb59ae52ce99c992fc79cb735839cf337e19d91057e940de519000601cf0152efc08e019cd3f4f76ce083f60306f39024be030200891700064c010782fab19101e9fd87e9058cd4d9f703af80a1bf06d1d7f3cd0528e207f50302008907c7f7babd0ebc8ac4c30d808ab3c30a888a91c308cc8a80c3055f910c8c03020089020346000675017ec9dfbf67dcc2a1019dd1b0a338adaaa65ca5f3d26ea298a801929ae1d401a49786aa087aa80ddc030200891acdaca710c297ae1496a9f20306d89d24a603030089000000000203030304000b98fcdad101c6f8d2a1088b8bb68f0376d00dca03020089030302d501fb00820303066f00200101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block93 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨73,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block92 (.nil))
      14 402 0x103e010bfdc899118af48d0201b9ef10d30303008918fa9b9a208d879013cff9c3030a958c2c87030326000c0382010c5d010ff1c5ca06e7c2b220d5cff002a2c0e61c90cea40501bdd210a41a000602af0124df03b10082019dcffee8138cc28e77b6facc030aafc22b8b19000c02af0103030303060002030b99098100820203030304130005390104de89fa08b3ec8d1faabd9c20c788cd0aed82ef0501bfbe0fce0302008914e6d29716febcdb1dc5fca7030abcb529a830000c6d010c8408f9008207fbd18f10edeebd020283b817d81400084d0138afed98b52ec98bb4f912e5a4b2e72285c8bddf29d5dac39b06a1e1bbcd0df1f3c18938f5fece930877eb0fc12d00060186011982b6c91ac0a5da1ef9f38d030add9b298503031400086e0102030df608e300820fe9c8c11484f7f102028cf8179e03031800064e01498ef2a547d0d7f376b2abc927db92f646f1cada56bce6cc75d39eb001859ebaa20801b5dd0f9b03020089030327c002e9008214f0e4d401828ba99563f2c0800309f88f289f030200894a00190101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block94 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨73,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block93 (.nil))
      20 435 0x4000a10010303078005d400820303060b00074d0107aafcc5e10aeef9aea102b8feeccb0cd0f7e2c1049afda0eb0522a005991e00084d0102032dca1cfb008202031ef612fa0082030372fdd5980107f8e532971c000c0191010b97a8a9be38baa9ac08e6f2f2ab0aa6b3d6e603b7bbf2a2051cd604f21d00065801060003030303060001ddd6ddeb01b4e4e88b029286defd03cccacce104a9ecc3d30571c21bf12600065a014fadb9fc228198ec1ab9e8d451eac9f60bab88a44aa399de03e3d88c42dbe9c60801a68212a02600064e01619ac38e01098a9030a603030c000a580174c4d3d331f8ecff10d2f9d503018ccd1bb21200063a010be8ffc718b9aea70f9fc5d21ee1c5d715c7dd820501ac9911f71a000678010196ca9fcf01899bf2e22dded0f60309b5b52fb814000c7e01309eed8128d1e1a5108aa4ab06d0a3b324eb9bb733f8d7b90ca3debd1bb19abf0801cbf619eb2600064c015582aae555b3bdd91cabb8f742c197df1cbbe9f309b992fd55d49fd142d1c8db0801bdde10f5030200890303239b03ef008259f4e8ec0187b98390019e9b90a2030ab0952ce0030200894a00250101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block95 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block87 (.cons rankEightThird13component_25Block82 (.cons rankEightThird13component_25Block86 (.nil))))
      20 390 0x30308b005ea06000618010606010511018203030aac05b8008209000a038801029fd4d9cb0386ba918f0abed7bac90ae0f9a2b503cafde0e7051fd304ff1e0008750121cbbae5019ddbf8f977babbb303018fd61bec130006018e0113c2bc9e19dac7a210cfd9a11ce6cce413dbdee30501b283129d1a00063a0179a3b0ab0109de9a309e03030c000a01a4010a9ba2b1a31091c8ead703b3e0e5e10aef8098a50ecccff1c7051ac004da1e000a01e3010303060015cc979d12c3d9c132bcfaff31e5df8731ba918b10e9d3d510be85d930e2f5930801c7c61ae72a00064601488af4f702ebc8a938e0f7de3f9895b842b3e4a512f5d2ca1691a1b748eb81ff0801baed11c6260006018301019cbdc0a25ba59ee7018fbf99bf030a9bfd2eb70302008918001101010d5f010eb8fc9ec90fddd4f5a3029dbdd0a306deffe98f09a8b196c30acd89ed9d029fd5a38503c4adf9df059ff9c2d7068ddfa79306c4d299b107b2b7fded07e9aaf08b0d0193980a8e030200890303060003030652000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block96 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨71,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 389 0x3033f8dd2c4b8b935e0fabaa6cd318aceb59dd71584c696e89310ae9a91df9d0781c287cdb102ab9682c4bb070c9203c331000b4101aec5cddd01e5ce83a304a1aefaaf01c8f6838f0484d6fa9b02bbdfafe104a1b2898502d8babecb05949bb5d703cba3eb9d0a558109a936000c4d010c809fb18d8d16ebcdbdb8e304808abb84af0eebb8c7b085040ba003bc1d000a24015fdfd3cf05e5d0fb01c4afc9a55494b1d91c86e5f3054ee609971a000c01b1011bf8ec81b7ff1183c6858ac125c6f7e8d8f51ad1d1ecabb7040ace03b21d000a2d0138eab5b4ea8d2facfc86f79148ccd397cf9f2ace9faffdd343edf6c0d5e1054aa208fd23000a2e0102030303060003030387f18efbeb02b0e699eec50182d0afd3f92bc5bac6d30408fd03a024000a2d011afe84efdf813187a1bb9f9d43a8b2b6f4bb10ad8b93dfdf22ce9c8fb4fd053eee08ce030200890303052a00081201bc01ab03000c1201030301ac01a70082030305000c00060a0101040200060c01030306000201008108001f0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block97 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨71,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 401 0x3030bccefaf1bffe1ea0eceb3fc148a84e506d8d6f70501d18d13c11c000644010baef4faa906da94e3b50ae4fdfcb70359ce0ce20302008921d4f3c821d78af121e8c5b921eadce216c49ee021f1a2dd16cae4db16ccfc840804f3a821e503020089420007018601076c010303030305050007720105e4f9ef1adadc880d9e998a149ae4bd06dea1bf0501b8b813821a000601ac010dc082839503eddadeb105e4ccc6b3034f860cb9030200891adadc8821c892c1149ae4bd0304a9aa20f8030300892e00061e010a06010500020303030407000b01bd010303060033a1a0a40b80a3d32ad6ad991da0d8fe3cf6e2c40503ef9b1ff203020089378dd2c544c0a8892cc6d3cb4b99d2eb339ffead0503d98f1fc43c00076a01fbf4f5bb0cc585afc7099eb9dbad033fd90bde03020089000001f28d82be018b9ac0f701f690d5c4018cc6b1f901d3eabfd701f7bcc6c646ce959d6aa09c8c0803ae831edc030200891bc6a8ad23e3e6db0997b88f27f2c5f20da697a60503a4f41ec00302008903030303010100816f002d0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block98 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨71,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block97 (.nil))
      19 397 0x203020300051e01038cc4ef0e8a91e10ad2b3d1030193cb0eb90302008916000602ff010b02e7010702ef0137e2a7ab38c5d8b725d0ec9938f7b0fd2682c4df050181db0dfe030200890cf691b310b686dd1af5e6db03078c80258030000a018d01149bbdda0cc6918306debf9e16a7d9db10c087f60502839e15a01a0008018d0105d59fbcad05c2d09bb105b9a8caf30375b50df4140006710119b8d6850fc6a4e713e4e2bc0306f0ac24e712000835010203020305000eaf9cc40be2b3d60abbff9f0379fc0de2030200891eb7e4e113daf18915b9e7b00306d5e724b72d000a0194010cb0a7ab15a9acc70dbc92cd19e5ef9511f8d59b050289dc14f603021c0006700108e3b7bae30a91c8dfcf0ae8d1b2850371f00dd903020089030302f0028c00820303050024000648010aecb0ed03cee5cf0201ed8f14a90e0006300102d9a98dd709cda9afc30792b2bcf10365cf0da70302008910ebe5bf13d88ce71c9d82df0305c7ae239a030300890000003100050c01060002030005080105010103050200220101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block99 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨71,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block98 (.nil))
      16 282 0x303000019cb99e610eabbe323f3c1a420fdf7a30affa7e10501b6de10c103022000092c010b028c010828010f9f8d8413facbfb0201b9c00fea03030089031300060e0111019a015ec29ab73bf1f0d74cddcad108de94a16eb4fec519c9ee9b7fa0d8bf2ab5c8950801bdcf0fdd2600065401128502d5040007540107520104b5c0b5109e9fed0201fb8e17c803030089000000000fcaf2856bb5a4ba349aa8e048ceb3fa52e8b9c711b3b8a01bcdbded679cc4e10801baec0fb63c00074601fd02c703000c460102030200083a015fcfa9fb28fdb6c71fefe3a944c3b7ff0dd4bced3bb5e4e104c6e9cf32a891c30801afd40f9103020089030311a802bb0082030305000000003900070601030303030605001c0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block100 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨71,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block99 (.nil))
      21 239 0x62001081601111a01060e0182030303000b580109060103030603000501900102032ca20fb8008203030e8b04da008210000c2e01000012ebdba720a6e1a011cb8ef21689bbc507ade9970501a0f212971c00063e010a4401020303030400000006f9fbcb54cbba9728b3bcd95fdecff142a3fc9d33c6d2b3168bfedf07aed4f50801b2b8119303020089030310d203b100820303053d00075301030300001da0b6931292f5c116ebee8b209ddf9f24f6d7e90501b7b610f10302008919da92f81aa09fd11ed185991f9791f21faec0e520e9b7fd2180e6f021c6f3c9080a83fc2cd6030200894c00270101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block101 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨71,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block100 (.cons rankEightThird13component_25Block96 (.nil)))
      19 556 0xba8dda8a502c7f1bef3018fe2bec305d8b38df704a0a48dc70bc980f6c907a0d3f5b90ec9b0debb02f2f6a7a30d91a1de8b0a9bd390a504b0b5f4d901bae7a6f30d01a3e30ad5470008029f0106029b0103030200081a0104c8bd8d03b284b302019aa40b92030310000a6c0103eca9bd9d06e1ccef8f05a5879daf67e6c4f306d2ada8d702a0c4a5850591ffe5a96096e1d706caddc5bb0298f4c1e90a69d509900302008902030600023e000501b40116bd949cb1cb03c8d3f0aaa51caee0c28af909baa09683d3040fe003fa1d000c02ea017aebf69fe34ddbfbd38d01d3b5eae98d01a1a3eeacb14783f9938519f3fec6af01cb87e7d983019df7ed8cad43d7f7f38116c7fda6ab0a0187f90aba3c000801a00107019c0186899dc907b78ad2bb01ddd5de8705c4d5d5af0888fcd087059ca295ed04cbbb96e901dee0dccf04a387d7a701b6ad9d8d0a58ba08cc3600065b010600030306000203030306007ddf8ed90b9fa4f729f584f301bb8aced104289405fa030200893fbef3b8cbe3368af5a6dcff31b0f69de5cd1594fbe899a110bafcdfa1ef0786fecdb38b02acffc4bbd90710b303e755000a360102dc95df02b0aafd01d8d5b901e8f9a50191a3e165b8ff04ac88bf04809ddd03a8c89902fcddb70a72e90a882c000a290103030fbd9db9fc970c84fabba7d90594b4bdfedd01dc91bfaa9f040e8a03de1f000a23017c9994b516e5b1b129b386e74eceb1d3619c87890562c609f1030200890303052000200101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block102 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 497 0x3030303000503ec010188a58cdf59ce8bc1018fe4fad5618df9b70460c20ad517000502ae01cdc8cae901c39bddbd02cc98eda7098287cca36eddcf8d0380d7eee10489d4fecb0705a3d31c9d27000825016ae0a9b755e684db0181839a8501d7bdc4d90282dada830501a38b0def0302008921000601a80102c7adfbbd01d4b589a1019af8d0930282d080ff01c993c7f1569ad5d51cde9cc7075bcd0acc0302008907e196deeb06a2a9d0a774dfc2c505d4bfa3f926f596970884af94d302d6e586f10705819c1c855100084b010203019bb2a7b98302e7c7d497fd02bb968a8cf1039ce5dcfd9102f0b492f28577ed9c87ff03b7b4e1afdb01beedeac5d50192bca0bac902ded1cd99c30a019ae30de343000c640115afe0aeb71bb0d28ea3019a9ccba8f901ac9fa0c8bd33b4998dd339b58aedbf01b8a18488950754ee0ab20302008908abfeda8107e599bfb507c1e6f28f05edb7a2ab05ca84d58505839fbab904dfeced930704d2821bc058000c660101b5bb8df48915a39aecdd01c6a296d68701e7f0a89a830197e4aed6ad01f8d7b0fc8101a8cbb7b8ab074fe30a990302008905eaa2f8bf03cceda78b02be92beb1058298d79503f3bdeebb01d6889d8747adb4ad0704aeb91aff030200895e0006180103030600020306000303000000000104008112001b0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block103 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block102 (.nil))
      15 902 0x6039b01089092f1a50ae0c4aee90c88dd8dcb02dadbd0b70482f4af9903b8dbd106d3a5ecdd01abd1bab307fbbecbbf02d3ea99950a25ee069036000503a001beceff01beadbb01be9cd901bdb88d01bda7ab01bd85e701bcf58507019cf00cbc21000504cb01d19497f104cfdaf8e502cefea99f0983a0e5fb0782c496b503818af7a90180aea7e30708ca91218128000659010504c90182b5c303c5acc50202a9f4109b030300890fa9fcb91eccb1952abe94e30a99bb87168b9ed5050180f80ad5030200891ba5e7bb8b1cdbed9997098ccd93d91db6f0889d09e7d082df0543bfa757aa4e000b03a401b8b7fdb101e9feb9850480809d9f058f90dcfb13000501840105d6d8fce901f29dd4a30724c306820302008902b5aefb01e582e1020197a90ca00303008904f3abb9ed06f48fb59107f4c1b2e304dac697cf05daf895a107dbdc90c508dc8e8e970708a3a120b54e000a03f10125b9d6854dadb3cb019d94eed72193bad770faf5e30198eed3a90b86be9d32fa9be30182e1d6ef01aad5b4b50a01ffd70ff6320006019c010201000903f6010e92fdfbff06ece9accb0d9df58cf10bb3e3aed511e4ef8efb069dfdaa830abedabfc70ccf898aa910efe69fed138094eacf0a1fc005d603020089018ef888c502f5c7dfc96f96a38b2fd2d89701a2fac3d90ff0f2dd018398de9f070182c30bc70302008938a997e307f1dad2ff02b28ca3cd06a5d2bba166848bef089fb5c78b02dfe797d9070791db1eca018c00085b0104a7aef903a6ffd70201dcc60f8303030089318f8ad2db2d8a80b2a735dfeeebc90f83aae68d17d9999faf055fbb09f1030200890cefe3bdb116c4d99a9504a5a194bb1baf9488c7098fdc82ed0531fc8050f45300064e010670017defa58936cfb7e729fab78364c5a3c10479800bb00302008908b9debcdf01de8594ab07ccbfcd9105f281edf502c49599db0584e2fea701d6f6aa8d0706cf821e8e42000870010589c98105b6f8b30201ccba0ee50303008933edf3d1012ea9924fd403031e00064c0103037fe7ca93459f9abd57ecc7c11da497eb0472840b90030200890496d5f6f502c4a8b4b906a9a599db01b29cd2a7059799b7c903c4ebf58d07a9e8daaf07069ea21db844000641010000020302c0a687cd3a9ebba302a8ccafaf02a9a2f09f019ab29dfb0291c9988101e295e7c502d9ace1cb01cabc8fa702c1d389ad0a01c0d70ebb030200890000030303030646001a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block104 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 536 0x30301f695cddb02e08288c70394f8a5fd0318fe079516000903a20100000003919d85ed2deaa48102b5c8bdeb0317ef078a1600053b01a9b3cf06cedb970ab6e0d50301a78f1210000703c801030306a08280b502d6eec9a905d1bde8a772a4ede303ecf48ce10516c006fd030200890bfa828b20adaabf03fe80d917bf87fd219fcbcf05019dc012bb3d00064201088fc6b78f01f6a6e1c306abae90cd04a2f8f48908d880a3930515d906f3030200890f84ddbe22a3b18d0581c9ea18b4fafe228ed3c8050197f312a13c000602c3010bd482bd2db4e8c903f1abbf0f91cdc314e1dec5050194d612900302008948fa88e71fa283e377a5c2dd018dd881c50ab681a157a0a0e762b9c09b20e8c08908018ecb1288450008019d0102036bfc94ad44e391fd23fedc8f61a4bfbf7ff7b19740c089d15f92fba91fdbd3e308779411260005018a0113effaf5108ec98506cffea728e8f7af1faaacd10570d7118803020089058ffd9731e3e3e370de95ad018d94f6fd488dd78925ca878f01878888d364c4b8d90869ff10da440006260104c5dc8d9b0497fa8ea70bfbcb82890becaaad8d03f9b8e4af050df9069504d8030200890203030304a4d893c9038be8ccb906f1dad78b035da6109603020089030311b5bbaff307bbbe829f1889b5c89102bebfabb5138cb6f1a70556af0fee0302008901ffd7e0a7b101bd92d9b285019bf095f7af0353d10fde030200897f004b0101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block105 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block104 (.nil))
      31 731 0x6f4d4fed705c4e4afe308a886f0ad04ecec88a907d08ec8f3051fd307cb1e0005018d01c2bcaf19e982ea17d5879313ad8fe51199948e0501ddcb148a1900064c016aaecda3a95ca9ebcfd947e7d3dab7088ccf9a8b1ee3a3eff360d2e590e50aa18bfad14c90cd9bc3085efb0d922d00076e018dbfe3923cd2989a149bb2de030598e222e41200066e0106028f010303060002fac6ca952fc9ff89029bb2cc83031da907b70302008906e0d4e50101cda213d4030300890000058e8bbbbf0d83d896db01da83e99510febec4a905d4ea96e30557fc0cef4900060280010185b9bcb769d2fbed5bdfdbc80304e7e7228613000646010501a101a6defed30898a3cdd707b69af3a105f289beb5059080e3ff051bf607b30302008921000861010abddebf21c8b7b10b9892bb0501c3ba13c91200065d010dd9e6f4c9689dfbce9551898ae7bb58b893a9bf22dfa99a8741a3a2c2e50bcab8b3ad2a8eb1dc8b0853e20ce82d000501cc01fcc8dc1ac0afd91edee7c11fa2cebe1fb99bbd20ee83b52184d0b421c8b7b10804caaf21f4030200890000000003030600259194d13be3e8b93fc6f6b5478d92ad4af0a0a905048ce320eb030200890deca7e93e859bc11ee69ad72eeec19f0fcfc0b50503f5ae20ba69000601a201688ab5f101b7abf0b501c4c6e4eb01859eabfb01defccdd70192b9a0b101ec97c28d019fd494e70803d8c11ffd0302008943d5d8af1d8093cb69a2dd9229c4bfec09d5b19975e789b355f7fae001c289d2fa0803c7d91fd00302008919ffc8b524d191900203be841fb30303008901a4b1f3f901d7a7d7a501dfe5fd970196ceaf8d01f0e2c8fb019f8cd4ff01f9a0eeed01a7cafaf10803abe21fa50302008901a0000501010301d2b4aace01faaae4a201a3c7fe85018da5baf4028ea6818c36c2d4d701b7c39aef01f883bdfb0802e5be1de0030200891a8081f42696c5c2289aa68f2ca1e7a92ea5c7f60502d2851dc8030200890101008154003b0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block106 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block105 (.nil))
      16 609 0x7048b01030be308a600820695dba307e2c88f08c8fec50301ebaf15fe1900083b010df496af26cdaccb17d6e6c532f9f7d92483b1d3050189ba0eb21a0006750101a8e1c19117efb9fb7982cd9b0307c29b268b13000c74010c9508a100820fded8dc0ec1eece17aff1ce0df3b9c716e1bcc70501eeaf15f020000848017fc9ada14fb4e0882ac38f8b338880d6018df585e60e96afd96983b4e90196b9f7b1080185a20ea903020089030322a9c5923f95a4944dcb93d50307a4f425f240000602eb01063601030304000fe887ce03fcafc507efa8c4030181a00e15000502c9010e83c6d911abf3921ba4f8bd030788e325c01200081e0102030d8f0891008213e782c919a58beb0201ecda15c5160008470164dcea8b01aad7b7f30198cbb5d109b9cb8174b3b18d01a9f0a49362a7aeeb0197e4a1f10878d60e8d030200891f8d86b80eceaa9f20fdb8b20306ccdf25a83f000801970107e5a2a3f9088b8bb5bd05aef497c3089dfffe9f05c1e8e0a50522ad07f4030200890be7d29fdd02e798f5c90ebaf6a5af0699a0b4cb0288b5bc990550950c8a03020089020346000601bd012ed1bd99cb4db7b0e4b752c8aedbc937f389bbc95ceaaac9ed3d8487b2db61fba8c0ff429585a9ed086bd80dd90302008913aef3821bb8fafc11e1c1bb0305f1ea249e430008700103030303060002d4f791a9259885cd028ac7868f0320bf07cf0302008909f8b38d05e48cc70983d8c90301e3b914960302008900000dad82e5eb49b8a3af04b9d6a1f90c9a929f8d108ab09dd70561bd0d9a030200890d8981bd10c5e4901afc8c890305aaab22f8030300896c001d0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block107 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block106 (.nil))
      18 516 0x604a0010b808ec50bf0df910c83c1f30ca987b70cbbea990501bcbd18f31a0006620107e9b4aa16bdbbd311be83dd07bf93f102bfdbfb0501acd010a61a00066e01618ae2840109b8b32b9003030c0006780105029001d2d3bb11d5dff74986838946d1acb11fa793cd31e1f4d30ab7dbef1cf2bcf50801bfb818dd25000646012bbae9fb39b1f88f0ebea3a92fdde0c940adbf9904ea8be315b9eab361ccfcb90801adef1098260006720101a8c5a0a160baecc201919bde880309c18d2aeb14001270013083fd85d325b28fd8d75af2d4b08d0343a60e800302008902031a00064801088ca0bd7cada79f02d9b5bf1cc4a8e329b9e2b52ff4bf9e3ce9f8f043a4d5d90801a8fd0ff0260006730116e091fc3a9ab2e64bf7c39b03099eec2a810302008916000d01e901820cc195e50bf6eebd0beabda10bd1dae90bc5a9cd0501d18417e71b00084f0142afb1bf018580efa946f5d49355dd8cc75d90e8e117d1f1b11f85cdcb6bf8a1950801add50fca270006460121d303b6008254abd7e0018587b2d4019db5a08e0309bfd8299d030200891e00086e010196caab87a9ab019de6b289fd8701a1b4b5cba6f50307ad03931a0008210165ccf386d2b7018fce85a1e8a301a4ceceafb3990306cf03851900062201060002030303040000000edee08510c2aeb111b495c703019cb30eef0302008903030303062500200101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block108 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block107 (.nil))
      19 373 0x300062201b6059a03000614010962010306ee058d00820303060003030303061000070101052f019a90ebfe29ea86b946bcdf8c0306e8b632b512001102cf0182020316c812da0082030301928383d80107a3b831c2030318000a7101038bb9b7830498b199ef0183e8bd8104deed8ba501caa4aeb70571b21a1d000701fe0116dbc9ef5bac92cb53deeaa56fd7f2dd44c499d9688acab73cf6f1b360bda29108019b9f11d326000701b80199d3c2aa01a2e1ce8601a7a8d3f40308bede2edb14000c57015fb595ff28f29bdb0dd0dec9030182ce1ac6120006390126cfb1e91694e1af19fbc1fd21c9839925afe3e70501a1eb11b11a00065f016196c48a41effbef018782e3970308ecf32dff13000c600106f1eefd09c5e9f911d782c70aefe7b71381808505019af819fb1a00063a011dc8c0f206e78fd509edc0a60ffaa1c81380d2990501a5ed10ff0302008903030185e2e0e151c7bf82018c9ff9c8030989812cfc030200893800230101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block109 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨67,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block103 (.cons rankEightThird13component_25Block108 (.nil)))
      16 622 0x3030200070b018201000e04f8010fcbefaa8509d686c2830df3fdc4b30fd0a4b2cb03e4d2e2c70df8b2ccf90ac8cf81d504d2e699d3028e9daab708f0dd9c830ca1fd94e902faf4b48106ac94ace70d01adc70afe47000c01a1015ee3b4c901b9988fe701a5ae8d83378faf810425c106e40302008921a083c8df8d02f1ddbc96d124e1c9ddf5a32be4d688a1cf4dd4c2aa80a12fa69c9db7e5519688bf96b7070c9c03ef4a000c03820150c4e9d0ed01dab4f8cefb018fa3f2ec9301f3fe8c93db01a8ed86b0f302b2dd95af8151aa8486c901db9a9384d70190898da1ef0299f99c9ffd0a76f10a9f3f000802b7010902b301f6fdb7c50293a2dcbb01f2f9dbeb0797be8caf06f7958bdf0393bab0d502b2bfaee505f5f1899f05d5c888cf01f1edadc50a6ffc09b3030200893a0005040103060002bdc5cced11e9f4d104a697e4e302cda0b8af16000501a50104b5f2d0a503a084e4970727cf06af0f000601bd0101bff1ce9f16a1a8cb25e2f2b10182ecad950192adf6fb01b1b18ac701c0f2d4ad07019cf80cfa030200892b00053201b0c5d5d90489dbdeed04f6a6e3b765c1f1f301d28cf6bd03aba2ffd10497ee849b0708fcf622a5030200892b000601aa01020366a5d79174df84ff0191d1e0db02f8e7bebb18bbd3e726f581d57dcd94e9018c86c2d701a8f99eb301b7b2cca10a02c1c010ec03020089000000001ec2f2bf3590a4830a96a69524b2eca931c18fb30565a30983030200895a00084701058f95d6b507efeecfdf0593c4d3a7088a88bd8b05addec0d3088eb7b9fd089795b3e102da92bdff089bc4b0d302dec1baf10a5dde08ed03020089030306000303064200140101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block110 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block95 (.cons rankEightThird13component_25Block94 (.cons rankEightThird13component_25Block89 (.cons rankEightThird13component_25Block101 (.nil)))))
      17 602 0x601d7010cb403ae00820600081a0103a1d5b504e9d1ef02018db50ca603031000117f018203033ce5b7b4878918c09ace9fdd06adcc9bac872ce8feccb8831ad6b099c4ad4086d7e4fe812df489b28aab070ee404bc3200073a01064201e284ed04c7b59f04c4c5f704adcbb704aadc8f01c2bcb501b9eebd049f9eef049cafc701b48fed0a018cfb0be92d000602ef010501000d03de0101c495f5930192bb809f41b1fcb102d3fb96f50282f293870501b89b38de1e000636010303030301f701d1008201b6efacf74af3f0c314f692a90185deffad4fe1a19301be93b5ef018895d7d5070191eb0e853000082f012ed5e5f105b7bdcfe503adddfe9f0fc7a1fb07a28eddb5038ecfbaa90184efe8e30708bbbe259227000a0185010203038ac5c4b901f8aeeeef02f2f1ead36ab8d48b01e4fbcfef52e4faa523bdc6d902b09798870be9ecf30298c3bea10a02b795129f36000845010cabe3cb35ac908729bee1e911e485ad05f6d78f050185ac0bc00302008914cefbe2eb1baddbadb71cbdc0cf991edd8b92dd1fecf0b4bf054c86a762a30302008941000a01c5010ea7e9d7d704bcc9dff16fd2c2d9049ba9fe814eb2e0e906ecdbbbb70c8fbeb6a302a49ebebd059ee79be90ee0eff3d90bbd8ff6b704f5cffbf301d1effed10d019fa50ac345000856010303060001c7f6a6d3019bbfc8dd42d28cf1169baefb0429a106bf0302008923b5ce98b9ef06b988b0a99b62dcebc0c5a10be79a8893a5688afd98afab4b8eb7b09ed73cd094bc96ad070db903da030250000a190104c1d2cd03afe0f3027a8909e80303008903030614001a0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block111 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 503 0x30302b2f0add9019de7d48d53a3a7a766a5b9f31be18d8d02d8f4d2f1028eb0a68b075d9a0af2030200890193c3b5ff058aa092cb0785cec0f13196bcd502acc4eafb06a3a1c7c7089ecff5ed07058cb81ce953000901dd01a2eadea70191cdbcc905e4fbe7f501bcf9a9e50690a7d59104ff8ab3b3058dc3d7e703fca6b68901d9ebf2cd48ced0ef0a019dbe0e9436000602bc01000002000602d20165d9d09702addb87c30391dbe39921f39add0185f3f6b302cdf5addf03b1f689b50757d00ad80302008908fcced3c101eba5d1f502f0e4d7cf0991def9eb7af6f2c50385f4fdf9048bb483d30704e5b01ca45200083e01328be19906d6ec8c9704f1b7c3b304f5889bf3038fd3d38f029cf9aedd048496a3e10391bbffaf01ac87b6cb39ad92990a0194870df3030200893a000501aa01a7adfe9fbebf01e9a0af8dbeb16d8590e9be95379aebf7b3c501f4a4e7b885d901b69798a685cb7aead79ed7a73cdd888cd79901f9e783cda9ad01bbd9b4bba99f0a189c05dc030200890303060002a2eba29e9d977edff1f295890186dad1a294bd01c6b0cca28fdd01ceababd28f912a9ffba68783429099b6859f01ee96a9928ce101f69188c28c955285d89684870a15e805c30302008902030600019d0005010103060200051b01020306000303010400810a000a060103030200230101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block112 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block111 (.nil))
      14 845 0x10fdd0b78104fdb0e2b511a2fdf08f11edd8e2ab0bedc8f88509f9fdbcfd1293869bb903f9edd2d70c92f6b193109fbae0b10a22cd05f937000505fe01c5e58301eabfb902018faf0c8e03030089048e9f9f9d08fbdcba81029693fab307c2a4bddf5cdbfe9105ca9998f50880f7e6a70707ebcb2086030200893d000501f401e7faaf058188ed0201f29f0fdf0303008912eca0b4db288ec5a4a72bd4a0e1c932dfd7dc8d36a5b399af0573950a2e00050288010db48dcfbf15a1e19edb04bc84c5951998cb86a908b2eeace30536f18f54e51f00067701057501aed8d6f504c8faf9b904968c8adb01e4f2f2a701b28483c94ca6a68d19b7b7af07208a05ee030200894691fff753b3f7b96df7e6bd7b99ddff040184f30bf63f0005038f01faba98a106b8adf0d506d7a7dcef089182e68b08affcd2a508edf0aad9098cea96f30707a2aa1fc72800086e010582f09705b4dae50201e0c80fc0030300890203028b01b500821a000a019201319385fd269d84d310b181ff05bb80d5047da00bd403020089068ce0cc8b06c7f9a1c706e5c5cca508978fccd908b4dbf7b708eff4ccf3098dc0f7d10706ece51eed420008019701020301ca96a4a34ea6f6ed01b29581e90299ec8df9228db38d0281eaebbf01d1e8a6cb55f8f99501b9e784913df7d6db0a01d3d10f9436000659010a7c0106720103035e88bdb128b096bf50c4baab1aec93b9046a810b970302008944a7e7970397f4cdc304c1db80d903a09aa6dd04ca80d9f3079dcdc09f08c7b3f3b50705e68d1dcb430009018901e891e6c10283d68a854db0cceb0291b89be75b92decd0501b3900ec403020089030303030625000501e201030302b48bb78302c8f2ab9f02d3a5e5ad0391dac281039c8dfc8f03b0f4f0ab03bba8aab90764ce0b8d030200890585eae19508b2de8cd96cf0d5bb01d7a3cb8703addda0e906dad0ccad08b18aa28f0705c0a51db2560008018301019786e6dd0694e8e0c302e7feb7cf02d288a9af05f9b58edb04a2fffaa170d88de505eeba87cb02c1cfded76b9aca9d0a01aa800eb80302008909a1a48da30dbdb0becf19a3d989a130f0aa9ec53cd6d2e9970550e909fa0302008902bbaff5f704f7ddd6a309efe5a5ad13dff4c3c118d7fc92cb0526c2874de1030200897f00190101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block113 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block112 (.nil))
      15 764 0x299e2fbeb05fa9dc79d069486a8bd3bbffcf955a8de9904b5e3a9cb05839dcdab01bccbe39901d6b4c4b905b6ef8feb0a7afe09ec35000530010306000204000501f10101eba2a902b8a9bd02deed8701cca99b01f2ece502bff3f902e6b7c3070190f10dca220005049f01cebff7a707acd5d593058dccfdc96fbffd8d07ecdeb2c303aecd83af018fc4abe50707f69923f8270006028c0105028a01d0aceb03d892ad03e7ddb104e4b5d104f480d504fbe69705aac7a305b2ace505c1f7e905c9ddab0a02e19011d4030200892bd1a1892add9ca5219debab0e9f89b704dfd8bd0565b209bb030200894e000a049e0107e3ffd28b7ab0a08503e2c99a9101cafd9dcd04b39697d905e7a2d4df068291d3f707b69e90fd0280db9bfd03b4e7d9830a66fa09a33600064801060003030605000703d00105bbdfbbdb0dfcd087d702c0d2bec50ca6eeb3a96af0ea9706c0e6c7bf09abe1b6930ae19eedbd0dcc99dc910f81d793bb0a23b906b6030200890303019adea7a976a1b6dd6482feb701adc5ce83019ba795dd76eaa59164cbeceb070190f50d89610008310103b7f2858f01f3c9eb9b05dfc9a4e10192d0d78504fed090cb03baa7f6d707a6a7b09d0708848722cb29000c01f5017bae8bff02b88ab4a102d5f69efd01e9888ef50286f3f9d16883bc8b01c1c6fc9f22d6bed940c2a9b501fd9ed1d70a02a39110ff34000845010cc399990db0a1e529c6c98329eaf6c70df8fced05019bc70bdc03020089138dfadd850c88ebb9a90fb5fe9d871690a3e4c319bdb6c8a1054a91895bc33d000a700104dcdb86bf03b5f0d2bb06eed2d101c9c9829503d1e0cdfb02aaf699f704b38de5dd07259806a70302008902aed2d501e2e3ff02019a890ceb0303008902d4e18593098cc9d9ef038c96f79d03fb82dbb10796f785df04b2b8cdbb07ceacf7e90708b6c321fc030200896a00064401020320eeb1e3019093c7a513918cc13de3e7d9029cae92dd3086c2b714cbf7f30183f18db506eed2d17693e8930a0298ea10d803020089000002030303063e00180101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block114 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 551 0x10c4e0808f1782f4cba511f485acab07d6a6eeb702c7b7cfbd0552ab0d80030200890baba68813d0a894128d96961ab298a21d93eea611abcd97148da39b1cb2a5a70804c0b222b40302008900001ca5d78909b79d830204a6d722825c00060186012ed483c701c1b5a3bb60bdd5a501d28394850191b3b5a1718bc5ef30bbe78b1093f7d9080486fe21c1030200897380d08f54deabac26aaf08501e0ce8ad801c1d6b8be01b29acfb10193a2fd970183e7948a0803f4c2219258000501f401868eb71ffdfde60203e9f420f40303008955e0dbbb1ccaf3e909c3d1a30303d5ec20e5030300892700050101030287a2a58548e584c257e0e1d701c991cdde75d89c8101d88daaf30184d3f99601e7898888080388d31f97030200895986b0e74199a2e13d9cb5e035a2dbde31a5eedd0502f3a51efe4a000501c701dabda0c901dcd1e1a301abcde88d01cd81f98f49c5f5e1019bfdfff918c1fccb6afa86e30802dda11ea92a000621010203030302dea7eaf3b701df828aa39f039ebaddc9ad032bf50b8c03020089030304d8a8f7fa8105c7efc5a7e501c88dd2d3ab05ffd2ebfed701fff0f9aa9d0528d40af1030200890cb0aec2c293078e81eebfeb04908fc0ebb10ae5aca3baf107e7b9f5e6b70527af0ae5030200890a99a68ce9ad0884ea84d9f10bfab3ad8bbf06facc80d2930af095a983e10526ab0adb0302008901efa595d19103a2e598f3f503fcc59ac5a70325ad0ad303020089020301b300550101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block115 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,true⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 280 0x2030303039b9ecdf5078cd88a9b0584d9f8cb0366bc10fa1800066801089dc9e1bd11e6f5959113b391dddf16cbcaeefb1897e7b7c9055eee10d00302008915e996989b028cbe97d31899e1e98d11d099e8f50eabb5e8e9055bee10bf0302008907e8b48fc9128bdbe69d13e6f7dfab179dafd1c718f8cbcad50559bb10ae6200087501019a9bbaac8f02838c98d6ef01b0b7bba3890351c90ffe170006560101ab8a97c69701e8b0aeb2c3028783b9e8d9034be30fdf1700061b010180f6c7bbbb0ea9d99b8364a39585b50347c80fc31500063a01030301b0ecca8cf576bbd6c5b901eed19cc1b30342e30f99030200890303020357afbfe8af25b8f6e3cb0cbdd2a199033dd20ef30302008902033a004b0101000100
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block116 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block115 (.nil))
      42 510 0x303020309e207a700821aa0baed2184d7e108e093cf24b6e69b0c92a2890501acff13ac240009280190079c008207c9b09419c1b9901cc08ffa22bdbdce25bc94b80501a6eb13911f00092001a60796008204e285d605e7a48c06a9f3a70301a3a6138017000828010ab10793008226e3ccc110cfa0e527bba5d705c58af71cb18fe905019cce12f70302008900000203030302032094f7ff22a6bdbd3acbea8f5afdd0a76b96c3b373a2fcf90183bbf085018bc8a9cb080182f112805400054601c9d6d50efaa7ed1182b5b11592d0b9179addfd057be111f1030200895d9e94cd53abf0991f8a86ef3ecfebcf4eb2ddff0aae82a51a90f4d56df8c2df0874b511c041000601b1010203030303f09f9183c50cfaa4d4ddf904a8e1c6f4d3030ed106b403020089030304b8a4f182ab258ff2f084b70f96d6b097b90caffbd081bd1fc2bdafd8bf050dc606a403020089279aaaf397f122d9d1ffa6950d88e3d187fb0bc8c5ffe2871fd996dcdaad050d8f069d030200893ffbafc8df18bafdfcedbb1cba93df88f524b8bfa3bfe928b7d585dba3050ce306970302008905c2adebd3db02aedce4ffa764f4a1d58d030cb9069303020089020329e8fe969db9059cec9dccbd1ce0c09ad4d31fafa5db84bf0abab79eac95050bd306850302008920b395f309ceb9bb91020ba7068104eb0303008901ec00510101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block117 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block114 (.cons rankEightThird13component_25Block116 (.nil)))
      19 455 0x1201dd010502b501fe9f99990bc39e96d517c8dca48b0ee5ddd5b31aeb9be2e9056b880deb03020089159a94f018a88da20fa1ff8312aff7b513b4ca9b1bd9e0cb1cdeb3b11fecabe30805edba24cf030249000c01c90116bea0f612ecbfb407bfb5d21183ced305d6c4f10501b8dc15861a00084d0140c0a2feb562d69de5af15c08bd4e71285e689a94284f79e9b28a89bee8358a7ad82f53ecad1d2dd0868a70de32d000601bd0171db97c56198a2f358f6e8ca0305da9424ba12000c01bd010303060300074c0102030303040500053d0107bd9e89a10892dbfed502bf8a838b19e38fe6e7148fbdeb9d0560d00dbe030200891edaeeee19cbdcb10a9ea4fa0305a4b123d7030336000b01b1018217c2ecc707ebceed0201b7f414c203031100064d01048c81adeb2ecca4e9f5478f8e95bd2287e29ed90fc48ca3a73acacbcaa12886f5ceef538db4f5e9085c800db703020089030356f8979f6df8dcf224d2f4a60305848523c4030200894900094e010308f307c0008207c980ab06d88ecd069fd5de0301bbec13ef1900082201020309a807b5008204acda9103d090a109b79d830301b7c713d2030200891e000c1701030302b3029800820303060b001a0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block118 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],167,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block117 (.nil))
      18 559 0x3cdd888cd7990184a989f7cabb5ddb86a9f6f703088903a618000820011c8bb18d82ff67a39da585c3018cef93b186e50307a2039818000622010601000902850107d9fea905ed80cb0ded86a5030193ad0f11000502bf01050c01076201030302000601ff01019bdf87bd0380c6dcd103f2fac79b0301a2a217861500083a0105f4c6912baba0d52887809b21bebfa71e9a9eed050193f50f8b1a0006790120b9a6ae3eaea9a04da8ead903088bb327f512000c0385013294899d2295f8bb2ea5e8a13ebafda946c5c7ed4acaed8f52d5b7d356dadcf50801a4c116f626000648010191e69fd1579cc7f86aa992e210abe68c0190c2a8b623b8b0f601a3cef3a036c4fbe0080192b00f812900063d0141c0b4b47cfdfef8019adce49a030880d527db13000a028b0102030303040000000e938af408efa1c5108691f103018dfb0eed1a000601ce01058502e50082030306090005750150cdbb9549dfe0c157ecf4970f97938718cacaeb1da4a6dd26d7dec12bb1bab30801aab116ca26000601ad016ed0fcf50195b6c599019bf2919f2dbfe4af01a8e9a9ab33fbb0b501afa4f5b13ab6fcbb080184c60ee40302008915afcf9b0c9489e412b78aee03079feb278d030342000b67018213f7a09906d2b5b30201b1af15f603031100064b0101a9a2abd701b4d6ca8b01b6c9f9e97a84c3eb01bab0d9a57bf7f3c901bca489837deba3a70876a40ead03020089030351cefcef019c8f8efc6cc98ccd0306bbfd25fd030200894700210101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block119 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block118 (.nil))
      17 413 0x60601051f0182030301a58fa6c916a7d39378c080a30306aaac309916000c01ca01020320f61b9a0082020317ff11e7008203033bc289ca0106db902f911c000c0289010627012cb5e7ff54b08ae368ad9c950350971a8c1100063b0102032be50d9d00820800050101030602000902be01048ed2ae957eb1f6d90397a3fdf70291eec0e304aae0c8810557be19f51d00062901049ad797b5c904deb2cef1cd038ecfbad1b30580a0aacfcf03b0bd96afb5052e9f10fc2300061b01030301a08caee07588e3da5fc6fe970307bf902cf2030217000b6701ec9f83a30488d58ba301a48aabe101adc783e1049bcebba305698d19b51d000767018aaec8cb63cbfcf15d90f0a254c28a8e509ad7844e86fdbf49dfcab547cbf0f008018d9d10d2260006690161a6f3c80107dcd02c830a000c690103f5b9fca903ad9bf5fd059b9ac0b303898cf2e704f78bbd9d0576b018f9030200890000018ebf83fb66f2a9b301918bb3a567e18ec1538bfc8f0191fa98b37da5868129e1d7ab08018eee10aa0302008903037aedb9f40107e8862b9b030300896100210101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block120 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block113 (.cons rankEightThird13component_25Block119 (.nil)))
      19 248 0x61f0124828a910194dcf2cd31c9d0ef0301c7e136f2030200891700085b010601d4010601e001528a9ffe4da0f5c55ce8d6ec308de1de19e0a7973fd5c38529a888be4f9da4ac0803b9e734eb030228000a170101bac2d7dd010499ee33f30b00111e0182030361cb97f3010684da30fa0303008911001101010f0185010b88b0dcdf08a0a08e9902cffef18d05eaceffc91aade2bd0dbbe5e6ab0cd4cae1bb09ecba92f55eb6b9b1049c98f5e90dffeebd9f01b488a7a30b97ddeed90d01bed00bc103020089490006040106000303030309fe039a00820c000818017ecbd90299b3f7026bda0ade0303008903030613000e0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block121 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block120 (.nil))
      15 660 0x1c7dd81c106dda2e7d504ba8382ef42c9d5eb07fbafa0e504f784efdd03b4efd79902d3e58af70191cff2b330c5a6910a02d19b2c8f380006390104bbbcd7059cf4a50201e4db15d60303008902031ad0c7d5bb1af78cb3c708f097f1e91b8aaee2cd0983baa0ef0533e8e974de33001202cd01030306ca058a00820800084d0114bee792ffcf10c2efeac8e108cb8199db8535c98ae1e4cd2dd19c90f6f129d5a4e8c08311edd8f5f6ef0df1e1cdc08105f9f2fcd2a501fdfbd49bb70a67fc0dba41000602a4010601000b01ea0139cb80c4fd318780bae12ce580b5d313998096ff0ef78091f106b38087d502918082c70752a60ffd0302008905e1d5a4cb07d28d908708caa985e504ffa9bb9905f7c5b0f707e7fd9cb308e09992910704c0902aa20302008959000801f40132efa19b1bf4f2c502c9ccfb8102b5f3f6890287ff98dd01f184ea8767a6d28350aca3ad22b7c6810bbd97ab0a01d6e814e2320008450125f3b7f520a1c5f91fa99dcf1db8ccfb1cc0a4d10501859d0ea81a00055d01cdf193e90d97d585fd13a7a5d88304b2c781ff0ac297d485053fbf966feb1e001001f701030313f1bfd4ab50bbb0d0e735cab6d88506d0bff1b95e8baae6d728a9b6f5930db8bcfcb1076bb90fad030200890303018b9abdcead04b39fd4b5d103e9b4e3d6a32eb3bf9a8f04a0a3c6e0e1038ccde5a28502c2e2f4c2d70705f09128d15f000c01880102030286cdc3f502c9b2aabb73af91df018d95c9870292df969302d5c3fcd92f8798ad71ebfef301f7b5cbff02ba9ab2c50a01f1e313fb370008450135bce3e30ef4a6873799e1f117d497d507f1b2c70501919d0de1030200890482e6f89f158fbeafab01abccfdb5108bea8de917bbf8d68305459b816bc1030200894100170101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block122 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 357 0x30303889cb4e103cbc9efb501fba5b18f03c5ade18b01f589a2e502b8b6ddb968929f93075acc0aef03020089079fafa703bba99a930595ae8fc90695a4c38d07efa9b8c302878c96af03e1918be50704fa951ce155000801e70104e4e8aacf2aa4b4e105e491e7e506a69da3e504c8d087b90e8c91cb028cdf8bf704e9d5e5b9038c88c98d05e8ffa2cf0a0199890e90360006620101ad01aa00820303050900056201618dace9b2c73886eca4eaa3428789baabcd5687c3e5aea16087e0faefcb05198505e803020089030306001dfbcfb9f6bf4ae6e789e79b52a3ab81e4d5619cb2f1dfc968d8f6e9dd830516c705ce030200895200061201051001073d01020306000303030306b5f28deb0590b58ba7098bea90c5059bb388f90996e88e9707f1ab8bd302d0b983f10703d4a51ac931000c250126a3daecc313eae3d0ad48b1f0bcc135f8f9a0ab0440ee09fe0302008900001f000a060103030200210101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block123 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block122 (.nil))
      14 693 0x25f5a9b37485f8bd0cd1e3915ae2b29b04219505fa0302008908d9e9c123cfad8f59bab4ab74aff7f9040189b40c902f000601d60110a6028200825d8796f9c75cef93b4a95cbf8ca9ed5ca788e4cf0407c1ef201f00060288010701b40111accde117ba869550c4c5eb52c983a71bc3818d0501e8960fe11a000654010c01f60119c1889b22f5f9c535dfdc993f94cdc3040181c00bed03020089028b8ab0ed05c4b0bd9102d2effce303e2bb94cf70fad4a104aaa0e0c501b8e0a09707078ac11fb0420009028801e8f4a104ec80f704f29aa305a3e58305a9feaf05ad8b8505bfd78905c2e3df05c8fd8b05cc89e10a01dae80fb503022f00086e010502f9010303030600030336df9cc75be18399129fdeed37a1c5bf046dcd0baf030200890492dfb9c106a1eb8ef507a9b0f9cf04baaceceb05c1f2d7c507d0feacf908d8c497d30705ffa11e8a03024b000701c80199f6c304e787c90201b9990ee30303008903030303050017000701ac01afaa8fb502c4eba5f902cfcbf19b03908fb4e7039af0808903b0b196cd03bb91e1ef0768830ba50302008901bbcd8ef302a2fa97cf07a4e4a2bd3ec4afd105c0aebabf06a7dbc39b028d9ec1890705d8951df153000801ad0104cdbe96ab04c8bad2f504beb3cc8903edfb95a903e3f48ebd03def0cb8703c0dbb6c303bbd7f38d03b1d0eca103accda8eb0a01afe10ed70302008932c0d2850127e9974f8803034800065f0103030285fbd4df03bfd181fb02b3adc8f1038e91b1950281edf88b03bbc3a5a702af9fec9d0760ae0b89030200890994e5ab9901d496aaad079095f6f70386f78eb308c2f6dafd0182a7da9106bea7a6db0705a2c71da7030200890000000002e8ad8df3788f84d10201a2e90eb30303008916faecc1a913dcfb95dd35e589f8c334db8ee9ff11c984f8d50550840a8c03020089030305019700180101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block124 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block123 (.nil))
      16 690 0x30351efbf87138ba4a95e96a88d1fb28daf04018d910de703020089048df1a4b107ccc79ba50fcb89df01afa5e1bb038ed0dcf506cda6d3e908acd1cfa30707dbfb24c544000b03910103508dce9b010294f111f903030d000601d1011299ddc927eb96ad18e0d4eb32d3f2df23c9b19d05019fd60ccb1a000801f7010701ab01b8b29b89038ab5dbdf02aebcdd8b04ecd0d6f70490d7d8a303e2db98f901cef09cfd01a0f3ddd344fadeff16fe9fd50a6ab909b7030200893800080a0102030200060401060003035aa1e68f01b98b85ab469aa4e11e8ba28501efe5a1eb0a83e0d701dbdde0bd07018ae60da52900062f0103c6e6dc89079080cadd08f4cdc2870197ccf48302fc99ebad06c5b3da8108aa80d1ab0707f0df239629000a01aa01030319ff96bf1b94a5ab53b5b3b553e78dd91bf7d9f30502ad8111a41c00080184011fe482d92dd493fd0acc80f334cc9ccf11c489c50501a6a40c8e1a000c01980101c0a3caa918fb8d87018aec9a8301c3e4e0c10423ad06b50302008901ac88e301b7a0d9020192bc0d8703030089349dd2a505e7f7c4a908c1e4bdab06a4a3f9b708fe90f2b90595c3d7bd07efb0d0bf070881a422c6030200895a000601f50102c4ccd702dbb4a10202a2ad10fc0303008932c0a4f51dd3cbb123c2eccf2fa1af8b3590d0a905018edb0bf32c000c01bc0126decce703a8d7efd304e9d4c1890288db89cd03c9d7db83589eadef02999affa50723e30686260006018a01029a01cc00821ba4b59d159ca9b3098c91df038485f504018dde0ca81c0008310104dc8cccab08e6ceb4e701cfc89c8504d2e6c8b906d887bcd701c6a2989303cbc38cb107088dcd20cb0302008900000000058aba9903c883b70201faba1081030300893fbcf8ab209ff68ab712ed9fa5b9309092d3bd22ddbbeebf057b8d0b9c030200890303056700180101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block125 : (⟨[⟨3,4,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 409 0x4d0d78ab905ddbb9ec506a3eda8cb0348ad0c13000502bd010698c892d707fef2dcd802d4fbc9c80303fac121bb1500063f0153af9bf3ab02bed3d78dc701ee9ff3a6fd0345b20ccd030200891f83ffb28302c691f9b30aabffe68119f7dbbf9d21ddc9abeb0503e5e221ac390006029d010501010301bc97ddb1019c93e4a601eef3d6b8030395fa1fda0303008923f8acc01cf5d9ff0bfdb9c048dbe8fb37e3c8bc0502fff01fc00302008901f5fcf3c70193e0b4f551fefbed01bfefeaa101f6e8a1bb7e8eb19901b586e8b33cacf8910802e98c1eea63000858010554010301dffed3cfe716d6a7b8a301b2d284dfa1032a840b880302008935e2d1fea502c18e9e84f903c6e48488a30328da0afd030200890489aab6d88b4880b9f3f702f9a9c2f09d0327d20af24b00061f01020302e1f0f99a8d04a49480d5e902efdfe8a5eb0324920ad203020089030372ec88bdf902f7fcffc1dd03fac5bb83cf0321c90abd0302008902031bb6b6a3dd01b3f5838a81028094a9bd93031fdb0aaa0302008955000e0101242801010400810400230101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block126 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 270 0x303030304000602900106140104f8d8f10101a6a513fc03030c000852010628012498a78b1ab3c2a725bdaba915c18ff520caf8f70501a1b013d603021c000c3c011ea4b1da1dd6e7c3248990bc09f2a2c110a4cbba0501a5b713ba03021c00061401030303eeadad0101a38913a903030089100009019501820ab48b9f0fead3971e80e5a112c5f79320dc899d0501a1f613a00302008900000203030302030ffdaeb127f898f114e2b3f71ce0d7b709caf2bd050187a812a70302008909d196fd08ccb9a9088a8abf037ffa12980302008907958b9112dbcfe30278ae11e603030089020301f0bebca3048ccda7cf02f3cafa85030feb06c904f2030200890203030304018c00380101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block127 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block126 (.cons rankEightThird13component_25Block125 (.nil)))
      19 422 0xde4e5ad0fcdaca91b9bf99710c1cfe71c909cd505019d9815b31a00063c0116f5f4b6b1059ee8fda11d83a5e1830cb8a2bbef0492e0e9a5056bec0e811e0006019401229abad63f8ee8e84dc8fff10305f2f425880302008916000c018a01030302000a420101c8c7cca705ba83b5c301e8d6bcc10363f30ddb0302008914a0affe1c97c38e1287ab8f0305bba724a403032c000b02980182020303030406000534010bb8b2cfb11d81bbbbe10f8899fbe714f5f29ff706fcd0dffd055f900dd41e00063201030305bc02f100820303050000000e00067001030306000b9f8a82c909fadcf6c903a8f4a7c30355910d9c180006340143b7ced64dadcce852a8cbf10304d3f722ff120008360102b7bfe8af02e5f6c49b098ed184a90351aa0d1300054e01030364dbf1d8018c89e2ac019fe0dad60304b9ac22cb160008620103030186d3e1e91783989501cedf9e9301d0f4ff9358cdb1bf0195ec88e91dc4bb955ae392bf080498ca22890302008901e4a0d4cb3eaff6d601f1c1f0f301e89cd4e867c0e79f01a39c8ffe22c0a2b55e9bcb94080485be21da030200895e00230101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block128 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block127 (.nil))
      17 473 0x601c90107cea6dd010181f717b70a00065201219cb3d70689edb33194a4dd1588d8f10782f2fb0501878c0fab1a000660016f94abcd608c999b58c890820307b1d728cb12000c6101198cfcef1bb9b7fd020180cb17a80e000602d7016dd3aa850191f8fbc524c6b8d73fedcdc401a48be4a57fd0a3ab36d9a1b7129de0bd080185d90fa1280006018b010ffde5ba01989be3d032decbf00307a7f128b013000c018b0102030303040002f9868a01018ab70f8d0303008914000501e001076a0107dbf3b318b19d8f0cb4a5c111fbb3b505febbe705018ac516fa1a0006450172b181936483bf9761d19eed22f7fff95cecde9920c5dfcf5ababdef1e93bfa5080189850f832600066c013be8ccda0192e39ef369babcca0307bfa527e213000c01bc0112ecb7e70cc5ebfb06a492cd1984ac9912e2d2eb050193d116a51a0006450138aaf0b30184a3b0d712e3d09177e0fba101aa9fd0e906a19adb38dff0a351ff9b87087aa50ecc270006510123c29b883fd6dba24de0fbaf0306d88626cf12000a510103030303060006d787f101019ec915bf0303008900002bcb9b9f2fe0bf910ec3deb50ff5bfdb32c481dd056ed80e8903020089030321e1b3e13ef6aeff4dc0ecce030686ee259d030200894b001f0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block129 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block128 (.nil))
      21 232 0x721018203031f979aaf019eddc3b934f4c1930305e4ca2ff616000b01c2010901c80122e31ac30082020318ba11ae008211d89ea714b2bc931cc195d70306b0db2dfa2000084e010567018f1aac008202031b9e119f0082030303030d8305a70082030305001b000a6a010000020323c6108500821bcbc6951cd2c8841fe7cdd10306ebd02ce203031e0008400101d48d87b715e2b29301a8c8a391034ec319af130006230102032aca0cf80082030345f48bc701978cdeb46af2fcb503078fee2bf803020089210007010106060106120107060102030303040003030303060b00260101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block130 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block124 (.cons rankEightThird13component_25Block129 (.nil)))
      18 328 0x303409c37a2008203030303060037cf8afd0101ffb035dd030300891c00060a0104010009240121d1bcd9578cdad41d849e9c0304ef8d31e3030214000e1c0103031aed86d30105a0e831810303008910000f01010f01fc010cc3f1f0a90a95a6b5b705b88fbfd30febb288cf0b8e9b92eb08dfcfd7f90ad1d3c98108a3888e8f058fce94f703c5f198ab02e182da850197a5ddb932b79f930d01c58b0bda030200894a0006040106000303030309ad03ce00820c000849013ddcb681a91684c29cbb02a5c5feb1e309b8e5c3870298faa1d8af01f1a2adf3c10392f796ad02baaca790c301eafcbfc6e701c3a4cbe1f90a66b10af50302008903420007450104819b95b505f4afbf9302b3cbdd8b03c9dfa2db08fbc0d301fc8feab10687fdafa15485a3bb04baadf6f706adc2a0d50a7f940a82030200890203060002030640000e0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block131 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block130 (.nil))
      15 445 0x20330e915ea0082020334b009ef12001047016d9dd7870492ecfbe90ade8bc5ad0e83daea8f0401cea42cee19000601b80105a3febd05bfdfc70201caca16850303008902035cad059400821a001001e801050901820100082f012285e0cab8f71dcb98d7d2e30baccaee92fd09eeb2f2c6a11acee8e0b9ab055fc00dd723000601a3010601000b01a50106eddcceab098ff4c6c50dd4a4b6f90ff6bcaf930443d9109f0302008901f2c4e3ad05db97e8d107cfc1aba350eca18f02c595e3e106ade8e98508a292abd70703d9f32afd45000c01a60157fbbebb45de9ba71da994e93ccfc9dd149ac39f0501b9f6158f1a000801800101c1b08ccd1395cd9ae10ba7b185ff1bffdbe1eb1491bfcd89057de80ee71e000c01a20108520118a7f4b7cd1f9a8ed983088da6e7ef0effc189a5045ea70fce030200890499ef9b9b05d0bce19706abe3c49501b3a58989028ecbec8703c599b28304a0c095810705949529a8030200894a00064b01030345f6f5bd2dfebbe16287fddf5a8abfeb1e83bff90501e8ad14a60302008900000000269690cb08acf08f328cf0e915bcb0ad0794908f05018f9e0e9d030200890303054500180101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block132 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block131 (.cons rankEightThird13component_25Block121 (.cons rankEightThird13component_25Block110 (.cons rankEightThird13component_25Block109 (.nil)))))
      18 479 0x5c19c12aa05af0800062e010500030305050005300103030aa504c600820800081a0104fd93e301d4b1a1020181c00ceb0e0005028e01030602000b01ee012ea29ccfa356d6928aff30effda2cd368bbec9a110a5a9e0ef38d99f9ccb12f38ab4990776c20f9f0302008907cb8b93b504e0d2ecf907f9caa09b08d6c8b9e702d398e089098587c6cd0381d7ecef0706bdd128aa55000c01d30101c1e0d2ed0299d1c0934c94d4af02d2c6d5ff018589ea9b01dcfad7c102ef81a0f549d3c7eb01f9b5a2b702d1a68fdd0a02879513e8360008450113e8a6bd10c0959906cdb7bf2af09d8320fdbfa905018ac90d84030200891390f1a4d70899c2eb931a9df1b6dd02ddebceb114e29a99fb0548c4c86adb3d001001d101030302e4ba9502f2cef702018a910ed30303008903fcf0bcd3058c889eaf0185c0c8dd04b387edf12cc0989f01bbd7f9fb06d1b7b1a90707c6fa26e23c000a01850102037dfaa8eb39c8848502ae8280e902dfb9879901d6d4bdcd0192a298e7759382b330e0ddcd02a59adab101e0e8b5cb0a02a7eb1386360008450101feb0d308ee99c72684fbc128aa9ebd0db8dfbf050192df0cc403020089048dcda2811784b297c5159ce5b5eb11cdcbf2b70fe5ff90dd054ce7ef66ca0302008941001f0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block133 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 538 0x297c09701d0ffa502479b08e50303008902d3ba95d4c7010ed203fe03030089200006250100004ffbe0e303c8d78991021091982fad11000a5401064e010303060001dee98b01c89691023ca308b711000501fa01eacc87f6d3010cb203e90303008907cabded0104c6d31a9b180006160104f3d3becf03a89db3fd020dd3fb2db40303008914000a01d10119ccf195018eff8a895add83f140cc80e54dba8da933a98a9d018ecaa08574b99cf91fcf8db305be8aa760dfa08f46ce9d8353bca9c739aba6bb0589a0a37abbb9972bd3c5ef11c2c2e36ce3d8cb52d2d5bf5fc0e28345afdef7118dd8df0186bff1d331d5e28d17c4df8172e5f4e958d4f1dd65c2fea14bb1fb95178ff4fd018cc28df137d7feab1dc6fb9f78e891875ed78dfb09ecfeb57f9f97a92ab587e327399a08b0030200890288da89aef9589e838fd3020be103e60303008901bd00060601010702000601bf010303000000003bbc85ff0190d1c4db10cbdc9365e19aef5083bbbb1080c797259391cf7aa8d0ab0fdafcd964f0bbb57a8385ed3a8091c924a2b29579b7f0f1018ecabba94ec7c7854db19d8d0daea8e922c0f3a177d6b1fd61f8d2c921f5dea53788a8dd018c9de7b921d093e776e5d2c3018bf89cfb4bf5a8d73697c9a3018bad87ff0ba79fb760bcde93018b87bdc14b84c99d609793d520949fb14adefedf0adc8abb35a6e9e92734fe089b0302008901b100060a01010400810400170101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block134 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block133 (.nil))
      12 640 0x1dee89f01a9fa9d025ebf09d7030300890ae3e8aeef0113b7041a0005019b01030303030600000004dcfeca9303a0d6b7e90215b4b2349218000e04bd015b9ab29744bea49d0206d2bb1d860e0006250117badab51fcfd4ff02048ce016e80303008906b0f6879b0101c0d7c6019cb71f000a01f40106b2dfd10290f59b039da3890351c109910303008901bbc7cff1a107b6c0b1ab8b0210e104920303008904efe685010286d3103300050f01108fd0db8f010693f91cb20b000a03af01028c01b000824ff7c7c18d3aacf1b5d90f97c59ef14a9dbae8bd3fb88fe2e329edb9d7af4fa8d995c739de838a931eb9a0a68f08eeca9adb2ea9e9d8f318df93cdbf0df9e8c7e548ffde91b11deab1fac9089fdbef954e8afcbebb38c0a6b3872ddafbadad1312bbec31976b00060286010a02b80117c9d2d907edf0f30205ddcd1bb30e0006140141a5b1e32dc8c7b90203c4d315c30e000601f301060286010ca995958109fce38d9505a3fefdbd02f7ccf5d10dafe7b5e50b83b5adf906aad19ea103fe9f96b50df390c6970bc6debeab06edfaaed304c1c8a6e70ef9e2e6fb0ccdb0df8f07f4cccfb705c89ac7cb118787a8c30edad5a0d70a81f190ff07d5bf8993128dd9c9a70fe1a7c1bb0b88c3b1e308dc91a9f712d182d9d910a4d0d1ed0bcbecc295099fbabaa913d7d4fabd11aba2f2d10cd2bee2f90aa68cdb8d149afe8aef11eecc83830d95e7f3ab0ae9b5ebbf14dea79ba112b1f593b50690d1dbe7274bc708ff030201ca00051f018fda869ef5010fc5048a0303008907f3c8fb0105dab71bfa18000615010193d28281319babab02118fa730b60f00081c0103030000030347d9978d6488d9af0205a8871afd030300891800110101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block135 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block134 (.nil))
      15 1033 0x69bfe8b7019feca1b50202f4ba110e000d04870110bfec8101239e05f4030300892ce09aa72ed3e1ff32baf1af34aeb9873df09fbf3fe3e797038aba8304fe81db1fcfedab21c3b58325aac4b3279e8c8b30dff2c332d3ba9b36bac9cb38ae91a31987d6ed1afb9ec51ee2adf520d5f5cd2a97dc852c8ba3dd2ff2b38d31e5fae50bf7a9f10deaf1c911d280f913c5c8d11d87af891efaf6e122e2869124d5cde932978cbd348ad49537f1e3c539e5ab9d02e6d59104da9ce908c1ac990ab4f3f12586dfc126faa7992ae1b6c92cd4fea13696e4d9388aacb13bf1bbe13de583b91ebec98320b290db2499a08b268ce7e32fcece9b31c295f335a9a5a3379cecfb11ae9c8713a1e3df1788f38f18fcbae722bea19f24b1e8f72898f8a72a8cbfff0ae685c90cd9cda110c0dcd112b4a4a91bf68ae11de9d2b921d0e1e923c4a9c1049def8b0691b6e309f8c6930bec8deb2d868ff92ef9d7d10fd39d9b4f69dc0a9e030202d000063d0112d3e3c1930119e704d20303008902dffbd098d9010c8103951900086e01051801d8c08aa704cbc396fd021dc4b137930f000c04a40111dffbc0d2f505f5a995c6a70218fb04bd030300892b9c839b0eb481890209959c1edc23000603dd0114cbbdc136bc829b0205d3f318910303008907fb99b0e30102d0ee10bb1d00071e010704a0010186dd8f9301b9b3e9990202b7e6109210000503f301030600030006060103030600030306004cc6c5d93c91eaf30224d905d80303008916c3ef8f2cb4fbcf17d6d88b2dc7e4cb19fcaa832fedb6c31b8f92ff31809fbf20ed9feb36deacab228088e737f195a724a5dadf3a96e79f25b8c3db3ba9d09b2681f8993bf384d92794e1953d85edd529bab38d3fabbfcd2acd9c8940bea8c930aba8f505dbf8f131be91f106eee1ed33e3e3e90994b3e534f6cce50aa79ce104bdcde91aaedaa905d0b6e51bc1c3a507f688dd1de7959d0988f1d91ef9fe990ee6fec524d88b850ff9e7c125eaf481129fb9b92890c5f913b2a2b529a3aef513fbd6f329ece3b3158ebfef2affccaf17b491e72da59ea718c6fae32eb887a31ea587cf3496948f1fb7f0cb35a8fd8b21ddc2c337cecf8322f0abbf38e1b7ff23b9dffd39aaecbd24ccc8f93abdd5b926f29af13ce3a7b1288583ed3df690ad28ceb8ab3ebfc4eb29e1a1a73fd2ade72aaad5e5409be2a52af48aa34f6e8c09ed03020089000007a0e8d098fb08b0dbd89fc90216d204bc0303008906d0e4870102e2e211d90303008936a6d2ea950108a8a71ed3038e00091801eb8ab99702fadab2950218f8f7358b0f000851010303000003035382f9a341e191a10207def41dc9140006350133eaebe940f191d30204e3b4179d0303008901bce0a3b3010287d10fa0030300890388e7f4fcb70101e0c0b6019fa3030300893300170101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block136 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 231 0x200055d01072e01030303030400000001060a00063b010737019702023421512f772f101d050a0502000000000303080000002540602f20125d01cf2a1e2a010c2700060a0105008103000601a001018302000c270100000181025f062b513406020108050200000187020100000000750201001e000704010700030310d6fff505c7d5a740e6e38d0361d108e315000614011cc6abfb22d991a90223ecf83c960e00061801030309d78dcdc10d8883c9eb02168fbc2fa212000622012795a1e1010d94c624ba03030089019ff49c9aef01088fd7a502c4860303008920000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block137 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block135 (.nil))
      16 650 0x2b1879ecf65d7dfc502b49eb3af0304c1a4148414000e04c7010704c5010704c10134faedc73a82aacf03d0e89b08d8a5a321fdd6cb278593d331948de3369bcaeb3cc3e597018ae5db0b99dfeb10a19cf329c6ce9b2ece8ba338dd85b33de4c2bb208882dd258fbfe52f9eb9f534a5f6fd0d8aebe11292a8e91ca1a2f921a8e08127d0faad2cd8b7b536e7b1c53beeeecd14d3e3b119dba0b923ea9ac928f1d7d136e2e9cd3beaa6d505b8e4a10ac0a1a923e5d2d128ed8fd932fc89e93883c6f13eabe19d02f2e1e10d81dbf1128998f92baecaa130b687a93ac581b93fccbec121effee326f7bbeb3186b5fb368df3830ef2e7e713faa4ef1e899eff2390dc8729b8f6b32ec0b3bb38cfadcb3dd6ead316bbdfb71bc39cbf25d296cf2ad9d3d70cfd93f91284d1811c93cb91219b88993ac0b9c13fc7f6c90996b4950e9df19d3181ee833689ab8b4098a59b04dfa5df27c3a2c52ccadfcd0eee9fef4f6f9c0af40302008902c500057e01bdadc2aba36e97d58b971ee7b085ff029eccf8a0f3778281d0ed02f6e7c9ebe102a7b7a4e6c904a79ced81bd39a6b5d78102b98bfdf1f501e9dbd8ecdd03e9c1a187d102c1f6aab7cb04c1dbf2d2bf03f2abcdcda701a395e0ad9b04cac69f989501fbb0b1f88953e5bba88313278c069d030273000a430103030000000007c8a78db0a9011cf104e303030089249adbff589ec5d5020acde320dd0303008900002388be8323bef6990203bab512d73700096b010f7b0110e5daf3d905ccc8fbf357ccc6b691030dc3ee22d90303008919000a04010601000504010303070001e7c5d30296cfb102a6a7fb0356d508a203030089109b88ae8bc511dbcbf3a197022de20681030300892e000e12010104008103030607000e0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block138 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 268 0x1d5020320029e19019b031e643c0d0a05021200087b010801000a3601ab020103000c7201030304000303000001b50201000d00083b01b102010300080101070a010500810000050005018201970206019d102b027b1107182907010c050212000a23010000019302010000019b0201000003030080030305150005010107040107000303339da0831189e0813ff5e8eb0369d4099015000627012597f0e525c9d2f702448307a90303008903e699fdcd0fe9b099ef0226e68e3ecc210008480101d1cdebe4df0129fc05e0030300890286eaa797059df2badd0217f89931951f000621013ad09af1010fb4eb27ba030300896e93f1bab90108e591a902d18d030300891f00110101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block139 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 73 0x3030000000002870c000828010400000300123801ed02010300061a0101cb020100000303030308000303080f0008180106008103030806001001010001b9020100000700
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block140 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block137 (.cons rankEightThird13component_25Block136 (.nil)))
      18 628 0x303178704000508011786040204000504fa010704f6010bcef4bbd120eacaa3ad22f9d088a50fed8085c17ebbcccd169a91b4a918a99799a1059cc796bd1485efd985799fd6a10388a5bb9918a3fba2f509b5b6ea811ed18cd1dd20e092b6d50dd3c2b3f1048d9ab2bf19a8f09a9b1bb7f5ff9308aba5fcaf21e587adfb0ed8b7ab9710e7bd908f268392f7eb0cc495cff321dfebb7cf23eef19cc710e2a199e301f3dce0ef178fb2c8cb199eb8adc30691e8aadf1db28c8adb0aa5bc87f70cb4c1ecef21d097d4cb12e1d39bd727fda983b301e488fdeb16ffdee5c725e987a88f12dcb7a5ab14ebbd8aa301deed87bf1b98ceb98b088bfeb6a70a9b849b9f1fb6da82fb15f0b281c902e3e1fee504f2e7e3dd1a8ebdcbb90b9ff992c520bbcefaa122cad4df990fbe84dcb51ea7ad9efd0b9add9c990da9e3819122c5b8e8ed13d6f4aff94aa4ad9502d9aa928d17f4fff9e90eaed7f8b723caade09325d9b3c58b12cce3c2a703de9f89b318f9f4f18f1b88fad68707fcaad3a326dea8bcb113d1d8b9cd15e0de9ec502d48e9be121b68c84ef0ea9bc828b04e39480d94f639c0bca0302038f0006280110fffe8df104b0d3fdc7fb0217d905a003030089030338ecf3bf0108d9d7248003030089240007019001bbd5ada50295c8d8ef021a8d853eae0f00096001076e0127c3c4a5b6e741d1f1909acd15f0d0b088ef031edc05880303008958c2abe943cbcce3020ba3ef22de290008270139faf3f342f6bf810207afe91ba50303008908b9ddfea50102dac7e101bb8b0303008923000501010d2d01050003030400071201af02010300050a01070100080a010105008104000a010105040103030703000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block141 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 316 0x601bd01000002dae6fce5e302efbff7c8d71fdad1c5bf34b3cca8b301fbabd7bead029084d2a1a102b9b6c7e78902ce8fc2c9fd3cb58cefc1518e87d2b57abffd989d3f000601f40102d69183918b02eae9fdf3ff1b84d7f0e711000501e30101f6d5dde9d5028baed8ccc9598fc899c3132bca07e703021800053801073a010634011a89fda154eea68b020ac9c724d203030089000000002cd2d8b326d7d4a90205849417b503030089280008019f01064201050100083001b70201000400083601092801071401bf010006140100800303070006000740019d0201000003030303060a000504010303070001eaf5ed01b383af01a0b2c5036cd109a1030300891efcb48523c0bed70247f507c4030300892a00061f01018f98f7fb912fddd2d3db0210a5c628c803030089030306000303061c00120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block142 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block141 (.nil))
      14 189 0x87801066e01040100083b01fb02010300097f01e10244392022145a2b57080404010c0502dd02031400067c010303080300062d010700810300087001028902301f0180114d0183240d08050287020313000f6301fb01000663010303030304000291020901fb2e0e0c1101a81f302a320201020e05028f02030020000732010283022d645930263a051b101b0d090c05020000030300801800050101061201d10201000400050401030306030005090101c702010400070101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block143 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 244 0x50199010501ad0101e90201000500082001e10100082a0101070081000001b708000c2a01000001b30400060a01040001bf0400076d0180030305000000019d0900065d01070100054501648fc901eae88301b2fee103738f09c30303008918c0f58d21acd4af0250e107fd2100057701af02260194301d019a090325040301010c0502001400050a0104000303070003030303070001070081019b0201000003031800060a010193020100000000080010490103030892bbefc50b89d18197021a8acd33a9120006230101dbd9cff90112a6802afe030300890190c0f1fcab0109c9f2b202dfef0303008921000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block144 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 163 0x303000000000383024a2801bd1008694c4112183a0507010101100502ff0203220006270126463009393104086001984f020c0e00103401c901000634010303080300066c019b3a2302234b018d0b19240a0f23060601101200114801028b02010400062e01010700810400053601fd020122011a0d1501ab22080501fb0203000011125a20146e2a0501010a00000003030824001001010001ef020100000700
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block145 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 169 0x400063101048303bd020198144a1e0d5d46011a0c100011010106100104ff04010400062501051001030800000005000a630103f30200060801f2040200000303030300800b00054c01f10267181f1528080d551135301008010e0502ef020316000525010002d502018f441a03025918081513160101010e050200000107008102d1020100000303008026000901010002bd025718211231040b050b260a050200001300
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block146 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block145 (.cons rankEightThird13component_25Block144 (.cons rankEightThird13component_25Block143 (.nil))))
      18 285 0x10005060104000303040006350104e7020005080104e6040204000601f901070194018302215c0c012f3d0858150e2b060c050211000901f101065501e9026d1d0729203d0a0e02010a0502e70203000003ab9a8503e4ecb702ccebad035ff60cc92500051501d7d9b2aed5019d9de68fc70212d505d90303008903034ddf9bbb0106edb2278c03030089240007740183e4f69956cca7b30215ddf043db0e00082001056101000000030361c6c78d6cd7e9af020ab1d525dc130008370116c1c1b707c0c0bd0206f5841dd10303008906e8d8e4d30104ecec18e80303008902efc58efdb90102c4fcdd01cb930303008933000a2d01029f02000616010080030308050009160101d702010005000504010303070300100101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block147 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 256 0x8640106420102cf02280a2e5501b01a021410310a0502cb020300000303180008040103030803000501010b01ab01f901000c3201000001f10212112014011f6010101010010c05021400065e01040100075801000001cb02010007000704010700030314cc9af737d3abbd748fd3bf037eb909fe150006270107defb8d0f95eaaf0261b6080c0005770108daabd999098082f0b3022eb78744bd100007630105060105000303030301b7022845226420282901f730190a0502000003031b000a4001019e98d6bb0884b9cee9021cd2fe35e5100006220102d1e9bdf9011689b12f9b0303008945c2d1ead5010ac2bccc02f0e20303008920000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block148 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 152 0x200070101030800035d56371d1a090280340a02010c11000716010801000f01010510010304f504010000030303030000000003b502056664040767150d450314050c0503b1023a03681439340f321e0127010c0503af0205000003030000039502011d1c212730612f30240b020c050391020300000383024c3d671e29191118180c0b020c050264000b01010002ed020100000700
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block149 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block148 (.cons rankEightThird13component_25Block147 (.nil)))
      15 184 0x2bb8abdb35c190c90248b50d9603030089030303035896d5c5010589a0281e000b190101be9682df3fb280f50210b48446fc0f000620010606010543010329cbd4b333f9afd1020984c627c40f0008270127f8ef913cf5e88b0206bcc71f87030300890488cfb0c70102b09ea601d4f403030089230008410103e90200060801e8040200000500050101030080030006240102b9020b0b2201b801842e060d06070a0502b7020300160005040103030703000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block150 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block149 (.nil))
      13 156 0x50101072c012ae302000508012ae2040204000b4901f10100064901f0040200040005040103030703000a5601051e01061c0105180180000003000a38010def0401000003030800062401069502000508010694040300053c0101e4562d6c111c242519030a0c00050a01000000000400070a01b30100060a010303058f0401000000000a0008130104c9020000030304c804020b00070101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block151 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 240 0x3030303040500093a010801f40102f9021d2f0c502e78252924070a05021000092c010545010624010399020100000600060401008002000601ba0102a102000c310100000297025e010f08080f2140020e20010c050295020300001900050101030500000001e30201000a000704010700030323f7fda12bba8d8b020182dd0a9412000622010ac5c6bd1cd8efbf02689209880303008902bff39e8f013080c145d01c00062301000013d589a706c7838d0240a1078f0303008932dcf7bd011dcfa536d803030089000003036f68008214dce1f0d3e90117cc9730e803030089030306000303064000100101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block152 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block151 (.nil))
      15 204 0x65f01061b01030304030005450107bf020005080107be0200071b01800303000003030500000004bd0d00061101bc04020300065901048d0200050801048c0402000500050401030306000400073a01c9020100000303030309da068800820303089e05b50082170008610101dabdfda903f6ed92d3020ec0dd4894100006200106060100000000030313e1d48552e0edd70208bb882899030300890000000019c89cdf08c2def50206acff1fca0303008901c7beeea3010587d11c97030300890303064000100101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block153 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block146 (.cons rankEightThird13component_25Block142 (.cons rankEightThird13component_25Block140 (.cons rankEightThird13component_25Block139 (.cons rankEightThird13component_25Block138 (.cons rankEightThird13component_25Block150 (.nil)))))))
      21 238 0x5530183b502000509010183b4040205000601a501008002000801930120e50401040005018b018000001bcd05000517011bcc040204000c01cf010fc702000003030fc604020b000801b80101acc18f01f3eadd028bcdf70358850c86110006270102dac5d3cbd773c1f1999d0215ac05bb03030089030304d4e2a2e90107eb9c25ba21000a19012c85a4c301e5d8d5f9021999f740f00f000c2401061e0103030cc690f3ef1a99d0f4a5020aa4bc24921200062201052001030cc001dc008215a2b9828d22cea6b78f0207b2b71cb1170008150103a3b1ce930102efe1cf01c2d00303008911001b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block154 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 401 0x3030303000501a501030303ca02b1008228f7eed30aedccdd2d8fb2f10f8590fb0403a0ef1ba71e0009028f01868f86d52dba80e9039e8cdca702ab9b858301f1e299b10564cf0db51c00085401419cfcc52caed69f25b4c9bd030396911b9803030089019bbbcce508cef5a39b03a2ece4f768a0c8f705c5d6809b02efd1e18906feb491ad04a8aff29b0985e5a9bf06afe18aad0a62840dad4c000624010601e60103036d8182f754e4acf924ab80fd0c8eaaff0402f89c1ace1800063a0101040081000012bd9fe947a3f9f53dfd94d70694b5a344a1f4cd37ee98a531d4aa912ec7b38728adc4f325a0cde90a02e69e1ac0030200893800063a010e93c1e10d96c9930202c0cd19d50e00063e010303018dab829f17afd4912f8eabb501bce8b0e70402b2a719af1a000652010000030306003ecaa59f14ee8cb53cbaf9e70302a0d618ff03030089000048d0a4cd43f8eb8141cd8e9b33c6e1b7319b84d12e8bb3c92cc3cb852bdfd6e32a97ee9f29b3f9fd0a0296b318dc03020089000002030600010300815a002d0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block155 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block154 (.nil))
      17 602 0x4da68fd5fccb39f4dcebd1d719e2859cd499309c83b6bc9d1089abe7bedf051ca806a523000604c401060100050a011002e50102030600030318c1dc90ee8915fab8c4e68710ebf1acd6830ea4cde0ce81040cc004ab0302008926a2cfa718c2c9c92c9dd38d1ebdcdaf0404cbed1de23d000801a00101cea3dee101bef6988544e19fcb01b79fb4d73d8abc9d05018df20ed01d000601dd010a01db0127abfe94978735faebf6f28315ebab88d79941d7f4b0e88d21c8b3c2cda33097a1a5a89f1087e0b78db5070c9004a8030200892ef4c5b89f44a4f8ccd127bec98bb53ceefc9fe70451b60b984c000501810186cfafd90185c2b0fab763b090eff352a780ead10404b9fa1dcf030200891e000602d60104bef8b3b105f68687ef24cdfed3069781e28345c9d8e701fcd7ada50287d5f68103bee3cabf06acfef3bb07e48cc7f90a0189c90ec60302008930beea889d20f5edddc148e7f9fbff43cfd0c38b16c59aebd90554f10bb70302008903030500600008018c0102e7028a008206000b080107740106c602d1008228a59a9f24cacfd11d95bab519baefe70404848b1d9503021e00074c018afee49759c9e48904d884f6cd01c6c9bfed05c584d2b10393cfd2a306addbf78f03fca6f78107fae289c505c9ad89b70a7cc90eaa0302008936a4e7c1011c9cd24d954300081c010303030304c102c1008228e5ca8b0103ccc61ca9030300890000000006f793a99b05dbedaed503a5a1b9c902b9d3b8c90387c3bd088caa9ce768c6bdc308f1e996ed06bb9da1e1059ff7a79b0a6f950df503020089020301eb01e5008203030560001e0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block156 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block155 (.nil))
      13 634 0x20303030605000542010cf903d600821581c98d01058c9721da030312000903e001031599fca34994c8cf24fbffa136a4ee85128ca4d70501d29b10c7030200891f00060a010a01a4011de182f4e4e10785b7c9f79539bc9edadfef338e89c0b6cb27e0a3eaffe51184d8c0929905d6f2eadbb3070ebc04f10302008910c290cf21ea96a1159f8cc526c792970405a89221bd4900052601074f012cd7cef946b4b4fd2ce5f09353a2e7ff39d4a3950501d4c210b91a00087e0125aa83939b19c1908aa70cb8d6b18934f1ca8d8d27e990b3ef050188910cf61f000e01b90131c0c6c6e6f30b9fd385d2ff189dcba7d7dd25f4b8eed6e132f2b190dbbf0cd1bdcfc7cb19cfb5f1cca9070ee004e50302008911d8a4ad1380c9a315d1938f16f9b8850405b5cd20eb49000501b9010664018ca7ffbd3985fa830288aaddf70196ff9fc702e6a483bb1381fe810580f0a9dd02adcea4a303fcf3889701a9d182dd0a01ccb21091030200890fb8bb988106cf878aa51c9bc6cedb029aad83b717e6ecc7ed057e8f0cd657000c01bb01030334b7dabda7bd02d8e380fdc10b93e4f4f6933df5f0acc9ff03dbf6fca7b114d1fae498d51d8cfcd891a7070ee704d9030200891b96c6931fd0bb9d28c4a5b12cfe9abb0405b886209d030200894f000601960102bfaaafab02ee8b999503cbccece902a09fbad902fde18ead03acc1f89705c586f39305f3e7dcfd06d1a9b0d107808a9abb0a01c0940fea0302008906d3f2f3ef21d1d185eb029bfbd1a50b9b9b81f933d08fe7930576c80cb75a00062f01050100052f0116fe94d0bff320f9d998e89f07d4dc9aead125f7bbbcfcb50cd2bebefee7051fb806c2030200890303062a00140101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block157 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],111,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block156 (.nil))
      14 294 0x303030308c205d1008203030303060f00072d0150b9cde740f4f8db1ae8c4cd01a3d5bff97dc98beb0501b48e13821b000667011001c4010afb0586008210ec9bef0104daf824c1030312000901d001beddfcdf01fddce6a17bdab9a50486e7e9c50384e5bcc902c3e4a68b058badab9704caac94d903c8a9e7dd0387a8d19f0a01c39911f8360006018f011a84b6f9d32397dcc2ff2e86fdcdf10bdd9eebd516ccbff6c7050198960e8b0302008923000e3c010bbb04d800822999b5db0104e6f923f90303120008480104bee781059e82b30201f4fb11d40e00104801030303030c9304a2008228f9bd911acd9eff2d8ff7db1ee3d9c90404f6972393030200892400061d0102d9abf704d1c4850201fcec11a20303008903030303051700160101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block158 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],361,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 493 0x1bf9d391c520f084cee129e9a4adc70afad6efcb13f3f6ceb10502f1af20e70302008906afa7b1cf02ddb5b9eb12d2878b8c74bcbdf910e98e8f9a0502e5d620400005600112b3949ecf16a2d68587069186dfc5189ab6f8a30888e7d2e10502dcab20a40302008905859eacd50294c3eec95c96cfc30302d3b1208e370006610127dacfcc90208ae78eae1ee895d9b31ca2f2efbd1b80a1bac20502bdcf1fc50302008910b7dc9d8a11989adc9e11c8b9fbe80302b4a61fb1030200891bf7d4b09d32e391faca09a7f1badf2384978bcf2ff2a9f4870502a7861f895b000625012096d7d9802ddee8c1ec308095fdfe34c2f0f6a236e49eb2b4050296d41ed01f00086501378a858be51ff7bcb995399ce6f78f31c1a4869f10c0b6d7b5050283ff1dff030200890e88d6c4990eb7b7e8cb04e7e7f8990301fe9a1dee3800062501189e908d950ab1bde189088a85af8703bb94cb830193dc99810501f0801db31f000a7e0111fcb1c3a507d9f0d3d902c8d09bf30301d8e11cdb03020089139bc8afb9089e8cddbd31c1acee9b02dfaef4bf2c82cf859d0501d3ba1cbd03020089079ff1b8db038dd598a70184c7888d0301ceb01cae0302008904a4a1c1e527d8c5dfc117c1abbd9939b2d7eeaf299bbdcc870501c9b91c91030200897800050101030402005a0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block159 : (⟨[⟨3,4,true⟩,⟨7,3,false⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],353,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 123 0x303020304000c060100000000040005280107080103030000000006000622010c870bc800820600061c010d960baa0082030700050c010e890b8d00820203020302030c00050a01970ae00082030302030fb90ad0008215b5b5d8fd02889ae2de910381cdb9a0db031c9b0acb07ce030200892b005b0101000100
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird13component_25Block160 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block158 (.cons rankEightThird13component_25Block159 (.nil)))
      37 395 0x29ca7daff0280ded0db01f2fa8bc90312a3079e05a3030200890203030304000000220008460124cd97e346c2afb40c99dda1318c87c943c59cdd0502cbe4279a1a000620013f98b99d26a6e7b52f9fcb93419192cf4a89f6ad0502d5be26e0030200891e0006028301060001d7c3a5d57f86d8e101e9d9dfb701858e96d701cc9af0bb01efe19dad4488fae967cfa7db0802d8f126962d0006330101e9dea0ed01f1fc8dc501a0d09ffc01d9cce2ca01f68b83f10188a0f58101a4df96a836f587b80802e6d025e103020089000003032dc8bf9701ece89ccf01b89896a101c6c2e3db4ef889c50191f2ddad1aa883975da2d6ff0804e1e625ae0302008963000501010301f894b4c352dc91c178fff5d60303fdcd23c30303008920f3cedc4a85e59a0203e1f223a60303008901e2e7dc99619a959d029195aec70deffe8d20b3b1df01bdeb97b701d0aecb8945ba99830803c5a522c5540006290102030200082501030303030a97c0d48308eab691f50893f0f0ee03038eff21b90302008903031f00470101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block161 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block157 (.nil))
      18 469 0x3e194e2d90294b6e3ef0f84c3b8cf05c2ac9de302a8f0a08f5c92a1a50799a6fadd05ccc8fbf308e9b998f702b38cfe9f079cdb9a8d66aeffb505cffd9ba30d01f7b40d8e0302008949000a01df0131962bcd00820307000501cd01056101bda4f4a10eb1f6ab57d8b08305a28bfdc305ebb2b79b02bcbfb9a50498b2e6ad69bfe8b701b2e6a28f05aaffd9dd0a019fcf0b9c0302008902030600023d00057e0146c0b2a563b6b3eb38f8daa755eedbed0402c5ca28f816000801b50103f7fb8f039799890201ceaa148e03030089030314000a028401069fb9a699019eea999f07d983ddc301daccf68f0894e6bab3039497adb90687ac9c8d0186dd8f9307c0f6d3b702c0a7c6bd0a0185d00ac8030200893c00080a010203020006040106000303030307cc05de0082088edc92fb1ced8ae7b51de0bc8aa909f5bed8e3043fa00ef203020089109dd8fedd3de6f9a7f305b4c8aa9f32fde8d3b50403bae427b4030200894700086a010194d3dead03b69a82ab0390cbdfff63d9cd9f3e8baaf302dfd1cef101eee6e7ed0490ad8beb03eadee9bf01a3caa3950a01aae313ae03020089000029d7a2f08126c1cb89f50df2b6a5ab0ceb9983a724b390c5ed05018caa0f9a0302008903030562001c0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block162 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨13,4,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block161 (.cons rankEightThird13component_25Block160 (.nil)))
      30 243 0x13d1afafbf0104b6867fb403030f000a01f7010203020322f111ed00820303050d00090101060601054f018201000804010303000001a48687bd24cacfd15af0e89b03018efe2cc61700061901019aea96c91ecdfbcd5dce9faf0301caf42ba203020089170007360105300104000200052601cfcdb2df01c6d883bb09e1bbc1c5429dabe908dd80e9f305028cf829c41d00082a01030303030600000010d3c1ad1bc581f1359483bf20fde2933acce3e10502a69f28d322000a33017ff9fd8736eb918301bad49e8b4ab3f1af12a3db8101ce9cfeb701968ce8897a84dcf20802aba628be030200892d00390101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block163 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block132 (.cons rankEightThird13component_25Block54 (.cons rankEightThird13component_25Block34 (.cons rankEightThird13component_25Block18 (.cons rankEightThird13component_25Block17 (.cons rankEightThird13component_25Block14 (.cons rankEightThird13component_25Block12 (.cons rankEightThird13component_25Block13 (.nil)))))))))
      23 88 0x56f69aa8ebff1cfcde8dced50201e0755d0303008903030303050003030500000001060081002600050401030308000000010300810303080001070081120010240157020103000901010504010303070300200101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankEightThird13component_25Block164 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird13component_25Block163 (.cons rankEightThird13component_25Block162 (.cons rankEightThird13component_25Block153 (.cons rankEightThird13component_25Block152 (.nil)))))
      20 163 0x30301cf0182008203030a000a018601064e01064a0106000200052301030da10401000600050401030307030005620109fb020005100109fa020006640103d491030005280103d4900401ea9f020100030301ea8804041100051b0180030300000303050000000ae90d000508010ae80200061101000008ed040005080108ec0402000500050401030306030007120106db020000030306da04020b00170101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
end

theorem rankEightThird13component_25_closed : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨13,4,true⟩,⟨29,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThird13component_25Block164

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  change rawFangClosedBelow [(3, 3, false), (7, 1, false), (13, 4, true), (29, 1, false)] 45 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankEightThird13component_25_closed
