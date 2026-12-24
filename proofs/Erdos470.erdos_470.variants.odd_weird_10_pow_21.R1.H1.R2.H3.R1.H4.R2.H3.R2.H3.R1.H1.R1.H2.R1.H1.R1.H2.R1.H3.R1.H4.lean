import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
  private theorem fangNineOnceNoAnchor1component_07Block0 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 233 0x105008100000403750401000006bb0aa00701c03828027618010a1b000701ce012c05f802b205df01d0019020087b4d0190207017470101011200000001059901a00290069910180108000000018103eb5b02bd01fc03a603f1593001f10a0000000286039c0af002fa7b0203d16f300612010c00000006803e7101a204e001aa6001c001b05078090c6900051a010000000004000d1a01080081030006280101080200081001010700810000010600810a000d0101071c01670401000003ac03f003f902d10902896c4701010a0000000019000504010c0801010500810403090700100101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block1 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 153 0x730201e50101aa01960a9c01d801a302c90c010a05710203000004031c000567010301000a6f015f02010300054c019102f405a402ec018b01d8029c02a4300c0c120005160107c903c72703c8734103b001900e01b812010c00000003ed01aa078e240d029704e002c424010a27000c01010a0801050100052201051a010b01010b12010106008104030907000a0101050401040308000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block2 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block1 (.cons fangNineOnceNoAnchor1component_07Block0 (.nil)))
      19 62 0x9080104008104030906001108010105008104001301010704010800040301e083af0196f7d301e9c3e54debf7042be505f0030300891c00170101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block3 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 381 0x6202e604d102a53129677818451b181810000601ec01e9038e48018102944a02d01801d8010f0005029d01c601cf018b04a4018c03875003b0486c24010c0000004a019706a805903c01c303ac01dd0800000006a8028609a83d273101a4040800000007ae347e0104c001bb05029365090a0000004a000d019b01ac01994f4b02c60502a1039801a8010a1000055501038c01c005ff250aa6314272483c0d0c000000272b2b03de01e0184901bf615f2001a040410e2600055c010001000d3c01058b0294099a01901810086a563060181860302f01150005790101c901ff050bb30d03a3018803b82448244848010e0000000108008100001e000519010700810004000d4f016b04010000000001cc01e8088d47383404f607080000005a01c008039d05886d47486c02a10a000000029e04e105925101902412124c018c01902424481671090112000000004600102001b70687028a03c502a15901ae690f610a100006010105040104030900010300810403090b000c0101000100
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block4 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block3 (.nil))
      11 88 0x403040304000a1c010185040104000908010544010a1401730402000507015f02010300060101170e01051e010b20010800810004000b220101050081000000070005040104030900010700810403090b000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block5 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨83,2,true⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 209 0x40301810201ff2402dd02a92c088b0399018f0c0d0a1600067d0102a303aa2a7a01cb03e601fc181830085206010e1400053a010840010586490bbb01db6c4901da029d202701010c00000001a602c1420e5102dd03b001f0181830610c000000002b00064b010800810000010607000c45016902151f2634078901913001f0184860010c0502001500050401040309030005150107a92851018105c60c02be0d0581010a10000509010105008104000c2201630201e101d501f404881201d801c901e8080561020316000d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block6 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block4 (.cons fangNineOnceNoAnchor1component_07Block5 (.nil)))
      16 115 0x804011231015b020100000101008100000b00111c010538010900010504000b5a01070401080004034393f90187a2b501a9a9d301cbb0f1042fb2068e0303008900001e0006020104030803000723010403000047b8d48d010adeaa20f7030400891200060a01010800810400130101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block7 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 191 0x3b4019101940194720282028b01c01801110005019801d603bb06a201b901f70c1b02ee2701b424010c00000001e003aa01f51b0595482000060f01304301e70bb61f0391230208000000380302d702b701a96001c001081c000e2c01fa3f01fc05d9038b3c0c01080c00073801051d01080081000400114a016b040100000000019c01c23c04cc05811a039d434b4b0a0000190005180100000003000504010508010101000608010107008104030907000e01010004035f040100000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block8 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 290 0x1b71304a301f405cb1818305801070f00053b0109038104b404c001f76f0f01c7040e0005450106c802da038901c703e51f02810108000000059601c907c664018f4901b42401902325010c000000010800812c000865017a05b306b301f31416021701010a0000000184039c7606c0711802ac01d8241f050190018f022600056001d6069104ba04c001d824180c02a00195432401a1136c1806040102141c0007160101070081000000070005040104030903000d73017f02000004037e0402000048048e01e80198091f07510860401030410e00000001ed2b04c703a901b83c625f080000007302fc1003dc03068011019778610a0000002c6101dc6c01f004f003b061084f000917014803a00d0686088e066c6c03220a0e00100101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block9 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 203 0x750100055301740402030008190105c301af7e04b3029a01f2343e01dd060a11001201bc01050601060801087a010c01b101670200000403660402000032137205db5a0193181701010a00000003b947029a06b902c2018e0195029506030a00000004d401e4030d04c501e41512049c01f252010c43000820018508ba03db1201991b680801d42424019048242401101600090d010108008104000b1e019f03e62e7301de01ee01f2366c01d602010c12000a010105040104030900010700810403090b000e0101000100
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block10 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block7 (.nil))
      13 157 0x4b02a304e74401d749250c080000003601a702bd3e01f3038401a203831b02df363601d7020e28001301830103018703802503bb1a4660240c18790c0000000180019d018702da3002873c040801904824246c2401100000005b0c06b801b101e701f22425080000002b01904807bf2f02cb0401810800000001af02f60a6f0802aa01a87740010a5c001e01010504010403090300060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block11 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block6 (.cons fangNineOnceNoAnchor1component_07Block10 (.cons fangNineOnceNoAnchor1component_07Block9 (.cons fangNineOnceNoAnchor1component_07Block8 (.nil)))))
      17 170 0x40301aa7501f90ac305b705bf115040090a00000007f001ee04fc01de05e91401bf02e90e0b0a2700050601050c0109018601050801a3040103000549010701000708010801000508010c2801910202d704b101af3602bb1e01e10380200808010c0516000513010900010700810600063601018b0200050e01018a0200060d016f02000004036e0402000000005702019b1d1b01f3514001d00808010a055302032100090101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block12 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 175 0x2aa0291050203e91404fc7d1803b10f00055701a001e7722d01fa02e30401901830483030010e00000002b61f07ad01da03ae01ff01d56c4825000660010701000a7c01710200000403700402000000003101e46a03dc0405f80194181801c10a00000002a4080aec5701b401f501972424010a30000701010b21018e059204b43001eb3901800804010a0000000106008100170005040104030903000506010a08010108008104000f0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block13 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block12 (.nil))
      14 191 0x1010081018d0200000403018c0402000001ef1c0595038a0901a006871001843d0a0000001321059210c102a3490c08043100052e0101c1018802bd06e403d9028c0c01e40190306078160101011000000009c301fb5406c72403da5c0208010a2b00072e01000000000400080c010762010a5201070100085201080b01790401000400071b016304010000000600052601160c01000000030005040104030900010606000608010108008104000e01010609015d02010300050101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block14 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 190 0x403040309000403090001050c00060c010b01b20107040108010005250103a9a68ef703d0f0aafb03e4d5b8fd03f8bac6ff0430dc069919000a220104030ba884cd06a4bbb903e2d6ef01a0f2a50401c9ee0ccf1800083b0104032a84e1cb1cf893ff2fc2d3990febc6b304538f088c1700061c0175e284bb41b6bbaf27a0d6e90d8af2a3040b858621b2030300891a0006280114b4e08707f4cecb118bd4ad1aa2da8f0401a08c0b9e03030089000000000108008122000f0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block15 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨83,2,true⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 163 0x40301890400064f0106180103c16801e801b10a86243e2501870f031000095901057a01cd01f2058c34029e01f01848302f010f00053c010106008104000c35016d020100000403090800074a01061a0108c605c201cc02f55602d905db3f01fa180c010c0000000018000d3501670201bd38029501b20c02f43060481719190c05650203000000000108008100000105008104030928000c01010057020100000600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block16 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 198 0x5d01cc03a42101fd028d01ed3010080190483018781602011200000003a10588040601e401c26c481801e46c480189073a26080201021437000778010e53016f0401000005000828010a26011305b6098121018a04d46035130c0c010c11000526010000010704000c4101010702000729010b370104036304010000300502ef01d002f80191060000000108008119000613010101008100050005040104030903000a01010055022002019e6a162010082a1e20101020100804020102140553020300001f00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block17 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 288 0x1070081040006029c010802a4017904010000150504ff02e2532701c401c701b8091400051501b001dc02f8019302e702e8305f018d051000054d01d306be01d90c39019f033e4f306001840c010e00000002aa03f50d01c105ab01ad01f001a37001bc0c010c2b000501c6010a57011a0304f26a03cf05cd03f829130d0e00057201e401a9022504a405cd01d802e001e0300c0d1200054701a4019f3301a24c069401a16702b802a10a000000563b04dc028044018a01f22d13010a23000b5f0102e701e6505906ca02b102a002c4019001d701010c00000001fd019b05ac02f6069a049c120e28250a00000001a501e9028b1302a00404a41801af720a0000004000070a01080100080a010107008104000d01010004036b040100000800
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block18 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 296 0x40307f0035e01860ab603d9014404010a1100060a010300810300077501af010006029401ae040203000501d001056401060195010d019d01990401000007bf06897e01954401dc1101c702e802a10a00000007970cb66c029602fc03d501ba01b12d603c2c00053b01039601f505b407b603986801f007090110000670010000000004000a3d016401ec02d401c70d821802e8457b01a801840d0c00000006dd029501d508dc6d028818632d01910a28000601010835010701000c6f010557019104010000029106a6042302a42a07a101d81e070a001600052701074001018b02018905da03a001ad028301f018182b3d28010c0501890203001c000504010403090300091a01018502000004030184040200000106008111000d010100040373040100000800
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block19 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block18 (.cons fangNineOnceNoAnchor1component_07Block17 (.nil)))
      15 213 0x7601b84801b801f602c70204040d00053d0168018901d001a46010080188601050300806010210000000181b03d201c8018e3b271878181826000554017c03cc0197366701ad0c180190010a00000001fa04f21501b3181830150813180c0c010e240006010113590103ee01873104c2018d03bd018301f9032103010c00000001c65106a903da01d836241202c401d83601a201c6030f011000000002f205bf04f6685d01c7029a681b028e5a130c46000701010c1001010700810000000700050401040309030012010100040359040100000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block20 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block14 (.cons fangNineOnceNoAnchor1component_07Block13 (.cons fangNineOnceNoAnchor1component_07Block15 (.nil))))
      15 105 0x403020005610108008103000630015f0201000000003902fa05812502bd03a801c904930616000512011008bf090492766d01ee02ac01010a0f0014010107040108000403000006000d10010501000e10010106008100000007000504010403090300140101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block21 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 158 0x75001fc01d43801f102cf01a202fa25080e001301940101b10299038e5a01c90f01d70190460310000512019d2804fa05e01701822c0a02010a0e00056601000002000c0801010800810005000b4601670200000403660402000005f10902e101a805d048241212019048242408641e0302010114250005160102a001c203fd01c6177907834801870a0a11000a01010504010403090300060101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block22 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 173 0x5c0283045b01826f01e601e648010a00000006d504bf014c01a301d402a60b6c02a10a23000b019d0106ef019c029d04ac048b4302816b31070a00000003f203c70c02a11b1b59019802af550190130c000000010500812e0016570157020000040356040200000602910384472554061400052a0102b201c108018c261015099024130a00000002d902e001d301c3186c01b702e5590112010c250008010105040104030903000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block23 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],131,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 268 0x40301ec06e1315706a1019604e96c6c180a12000501d10105bb1801c301b30ed3039a01d82601d61a0c12000501de0106d7028d6203cc04ca3018610800000001081200070e010901dc01094a01a3020200055f01a204020000049504ec0191039d1101a810090800000008b304bc3e019a4e01b001d818010c0a0000006c1b01d303e901a107f101fb2202010a3900091701010600810400050601067c010d58010199040100004e01e001ce0a2701a11f5f01120005230102b913404001bb029c050b503806030c0000004d5401e56a4b162f01f030010a00000001d803c903871c0501b23930017718010c34000a0101070a010606010403090004030900010700810c00110101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block24 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 305 0x9e202f00197181104d3028d5a01010a0011000502b401051a010602a4010a028901018b040104000806010108008104000a6901790200000403780402000003ba3104c001bb018a028c03e2400d1a00054301039908aa74493c0288018f2401b4402c180c1200057501018403851c048904bc241802ac01d82424019021700e000000069d01e503fe421a028b6f6a01c0010a29000b7b0105cb06c0043301a1039256019010362410000548015302e406d901d40a01a603fc02e036010a0000006003ef7605d501be622a01e601d030306001c00128000a320102d52405a401a93e01ca02ca028e362103130c000000058e4c05fc2402ac31701f300d236001b40d0e29000801010b2f0104036f04010500090101050e0100010005040104030900010700810403090b000a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block25 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block22 (.cons fangNineOnceNoAnchor1component_07Block21 (.nil)))
      15 234 0x2a002f201924703d002ba0d02a001900111000501bd01e54003c803ad7601d86d02a90e0d0a00000002cd04521502b501c005960595082000070199010747019b03bf019b02a206d103ad019305d10800000002c503ad2502df06a95b01e001b42401cc0c010c00000060029705d103af745e341a481801bf020c3b000524010614010106008100000403090001070c000a44010851017d040100004901f501dd02f8019c201001080000001a01be038a2c03ed04ef01ee02a62401d90a002800080601010800810400060101060f016f02000004036e040209000501010004035b0401000000000a00
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block26 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block20 (.cons fangNineOnceNoAnchor1component_07Block19 (.cons fangNineOnceNoAnchor1component_07Block16 (.cons fangNineOnceNoAnchor1component_07Block25 (.cons fangNineOnceNoAnchor1component_07Block24 (.cons fangNineOnceNoAnchor1component_07Block23 (.nil)))))))
      16 212 0x40301040400051301d50100061d01d4040203000806010b5301b7010006019501b60402000001c203b703bf01d702880c370601ef7e5a3001a8018e010210000000059901f503a975048e03f702ac01d83018019053310d0e3800094401062e01054201b10201da03c301c8029702dc039d02c345080501ad02031700054a01085d01070100105d01050f01ab04010000000001830900050e0101820200060d0163020000040362040209000901010504010403090003d0019a05ed07c65d03e706001100080601010800810400190101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block27 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 306 0x40304030195d59b013ad106e603040089110008500106eddf811ce886ad17dbe5cb12cfc4e90401f2f50dec1600085001019bb6dae556accef133e7c8f711a2c2fd041ce904e2030300891ddc968f010da4b924d024000838010652010cc49ec30fc4c3d70496dfc112c4e8eb0401c0d40caa0303180008140116da96ed010ac4d020cf03040c00066f0104035b8cb5068e918108e7d3a70bc195cd045ed908d216000551010706010403040308007502010000730201977e018101ff0280140c3b25010a0571020300000000240008630105a089979702f5afe29b01e08387dd4ad6ad9f042bd39742b21900083e0110d5bed305c4dae710dcecf10b94bafb040596f116ef0303008907e894b4a1068b8499bd059cbc8c8b04adf3fed90402b1c6a301afd5030300893a00070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block28 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨97,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 141 0x4030403000002f42202ad05b101df526201d824019048010c19000b018201039602d006d001e7029401c0038001a719010a13000b6201010602000e5c017d02010000040300007302028906f3346002b936018e3b083018010c05710203002100080801051a01040309000000039d127201d2038c03b302b60288081500090d01010800810400130101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block29 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block27 (.nil))
      13 216 0x40314a88d01189204ae03040089258effd501039ab911ff18000a01a00102dbc8eb0101c9df0cce0a00062101084901082f010dd4a2d2f9015cff9060f40b00086b0105120186c1f10101a0800b9e030400890d000671010e3301060601040304030800010800816f02039a05b7019a01cc01a601b723301a000538010801010614010fd897cb0107e4e81c8503040c0006400104030000690244028b01cf166b02b103b701c018010a050200000403081d00051f0109e2caf506e9bdc10bd190a703f0b08d0403e9fa13d4030300891a000d0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block30 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 223 0x3e84701ea01c7476f21310800000002e34d04bd2c1a01907206602401b4010c00000001f201c04001d901950197412401b4010a00000002b20b58019707c0105030240c01c0603030018e2c0601124f000d01ab011904d97f01fd506401cc0a00050f013003d423039804892a0d01080c0007200101aa05a8019501c02603d501e54b018c050a0000000108008119000c63016b02000004036a04020000000002cf4804c4516b4e380902dd251a00112001a06b01d7038901eb02fd4813038b130a10000501010a0e010107008100050005040104030903000c0101000100
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block31 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 262 0x1d02e2586405d305a402c401a8019c0f0005160106fa7901af049e04bf029603d90287018b11000701d70108320105fb06e101cd4b018e01da0502f501ea02e701010c1500052001050e010701ab010601ad010e01bb01019304010000048d02e7600c2501bf5f1b1630184801840803021000000042701f2c2503ef049c1c082900052f0104b306ac0e4b0199540297151f01a1487801a8190e1500055d01000006cf029602be01fb181d01a25b06010a12000901010534018f06c601dc02b64602a01d01eb18180284050c00000007fd02fc1d04b903d903bc04d202e812010a00000001082d0006080101070081040006160104030903001001010004037d040100000800
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block32 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 355 0x4030403040306000666010103008104000d6201ad04010300055a01a803e2028c05c51a02fe78301e0a080f000601b501cb01952b02bc058801d501b72448721e10000549015463089f01c0217f46344601e10d0006029201050101120294010501f60101a3040100002002b507dc01b701d718024630181815000556013e64018d01af09c103f204fc1602010f000501c7018d07ff0701e203cf0c10029b01850e00055b015701ac08a9029803f403ef5101080000000012000a4601aa4503a504910182664210086060010c00000002ea05d13705b702b601ea0190246c600c2202010e00000004c403df04ba02a61901e2019d240c010a3c00080101056001050a0106010008580101910224028c03f709018b02ae024c04010a05018b020299116d03f66a4010086840103030080601010112050400006d2d03fb02e6038e2330480c0d0a00000040000606010403090004030900010700810c000d0101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block33 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block32 (.nil))
      14 264 0x4030403018d09ae029504872a03c502fd0d08130005170105ee01e301b203a809a501b202dd0b01100009019a010f01d501e704010000040304c501f3150ab7030501c04b4520706117000547019b05f403e01c04e44f03971848780c0d0c00000001c004da03cd03d37d0188211704c0010a250005018e01063e0103d47301ed059d4e04880c02d03001bc04010c00000004fe03b3019103e373089701d40d0800000006b51407ba57060a993f03f002980137000537010833010700810300072901c5020200053401c40402000004030a8b01a001a405c201e90186018001f008090a1a00070b01010300810400060101090c01b7040103000501010004030189040100000900
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block34 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block30 (.nil))
      11 82 0x40302000741010b170101850200000403018404020b00082c010a1401730402000507015f02010000000007000e240101070081000006000c100101060081000000070005040104030903000c0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block35 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨83,2,true⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 102 0x6301c002cf0287028c7501b101ff01bb1e0a1200100801053201090100073101039a018702e0033f01e509c003b0360f0005140106a76301bf04c4018602d1029d3b55010a00000004031600080c010106008104000801010c0f0161020103000b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block36 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨83,2,true⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 203 0x6020104030200073e01a70204bb018e02b901c73c02ec03d20f100005600101e103851803a7092501b3039f01d5150a1100076701066901060101055b019f0202d201d6735d03891e01f001ba06010a05019d0203000004031b00073f018f020386028203c001a903b701ac1f0708050200000000497c019507fc241802ac4f01892401b44809251407100000000108008100000000010600810000018302014200061f0105018e7503a802d50190241201ea019024313b6c121101011219001001010071020100000600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block37 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block29 (.cons fangNineOnceNoAnchor1component_07Block28 (.cons fangNineOnceNoAnchor1component_07Block34 (.cons fangNineOnceNoAnchor1component_07Block33 (.cons fangNineOnceNoAnchor1component_07Block31 (.nil))))))
      17 226 0x7501000501840174040203000d010105040104030900029f01d002e903fd01d824121202a001d824241b75741a010212000000049e0b8b0601041c028a029808010a0000006a04bd04970c3401f001c0182e7a540d0c4400050101080801053d010801000563010d7c01670200000403660402000a00073801039706f903931101be01ff6c0602ab130a1100073101019667029901ee01aa01c14f02f8480c01cc604801d20502101900053701000001080081000700051901081c016902010000010507000608010106008104030907000c01010504010403080300080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block38 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 342 0xa01a301996702d502db1007010d00053e011601e6693704d003b12401a80b020a0000006103e8049f0c019c01ab2f500180070a22000a7401ac7e05c0150d018302920e01900d000574014502f34c0202d4039e1203a401d50f24240190010e000000028501d801a31935019a02dd6010090a00000006b201db2101fd60028751018701963c063c00060182018f0184039c02af51018201fe01dc0401a10a12000d350105d101c701f308963901a21f3914010a10000a74010601000608010107008104030907001101990104037d0401000001aa150284775b01a25011080000003b164c2e2802d901bf01901818602400053d0101b001a901900287604809382b0d0a0000004802a1747d01c36801d30c0c010a20000b3f01018b01875a2b74700709300e020d00052501029502856105d8380135018e02010a000000029072673004b92c6402c3253612010c2200120101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block39 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block38 (.nil))
      11 236 0x4030403010700810800056701ad0100066701ac0402000002cc5f03b702c502bc5c03c06c01c3160a00000002da05f94b4b01db01884d01c01805890a0000003002c7029e01fc421d01a8100801c060481801be0102104400050801050101056d01010600810400097301a30100067301a20402000007a103af02b8028d3b6906100005690105100104008100000108008109000742018f02019901890282018903bb187501a00b010a05018b022d01c00383707d02a1060504002400070a01060601040309000403090000000a0006110101890200000403018804020b000501010004036d040100000800
      (by decide) ⟨43, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block40 : (⟨[⟨3,1,true⟩,⟨7,4,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],171,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 199 0x79c2e02b02a018d04da01b004a018190a00000004a301a901e24c03b20b9c01d93610032400052c01fa08d802e301bc714f0803b02c050a00001100083201d6018e4e5b03df0a840c01c018010a00000001b7241b048d0caf01c61202e82424202848240a190101122a00071e01028005d802f54906df0198340d080e00063d0103008103000d4101bf040100000602ca2902ee01ce161201bb08120005290109005e350cfa069118018a0946080e00070b010107008104000d010100040301b5040100000900
      (by decide) ⟨85, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block41 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],171,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block40 (.nil))
      10 173 0x60201040301070400087801097201e504010300050f01030081030005019201d5020200055b01d40402000002cf5d029c01a2068d1401bc02a4540d15000516018c01ec01833a019102b20603b001d805890a000000028001a302029302d503d44b21482424010c27000d1e0101080081040008100101b3040104000901010504010403090002e51d04f33f01f3482402dc1878302a05020e1700070e01010700810403090700100101000100
      (by decide) ⟨85, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block42 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 185 0x4030403040008060110018701056501b90401000000006f029802df03f701fc04d218029d03010a180009240106280104ec02c403ad0e02950901d8300401a4481434010e00000001071a00053101080081000004030908000501010b270199010006270198040200051f0104030900010300810000010700810e000a3c01018b0200000403018a0402000004eb01d703f93e02864303f30288170124010c00000004882a029a01c202a402d604873a083200120101000100
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block43 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block39 (.nil))
      12 143 0x4037304010000000002f9018b6101c429019d0d0104130a0000000482125802b40c01c25e480c6c481206010e2f001163010108008104000a2f0167020000040366040200005c0182620389393d041400050f0106b705a2583401d2192301080000000010000a1b019902fd01f57e01bf4e37018a4e5a12010c110008010105040104030903000c0101000100
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block44 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block37 (.cons fangNineOnceNoAnchor1component_07Block36 (.cons fangNineOnceNoAnchor1component_07Block35 (.nil))))
      16 160 0x4030080040006770101ba65018f01a006e001a7451201ea6c482401a82a050210001900070a010100810300064501018102656501fd03d201ca6f03960e0c010a057f02030000010600817702010000100f790284038e0c01d24f08000000044604ac01820bbc75019e3703010a3f00050101082a010a010106180169022101ce019e01cf01c802804419080502120005010105040104030800000000000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block45 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],123,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 340 0x3da487801902d03ba01b701850c0e00054d0104c302c901d105a20201d303f4341e0710000501ae01b4020492740102fa665808019018600f000601f001048305fd03b6303d36028d010c00056d01c5038701da028d04c958481c04010a0f000d029201028102fa03d702a36601d8241d4a0548010c000000010517000508010501e401075401970201c5075301a701d002a3028d5e02010a0501950203000001910e1749029c01bf1802082500091b0104f603c005ec01df01a20185019617121000052d01010802000e019601019102000004030190040200002701b80295170b047c301018000512013d481d01f202b3019001840a020d000945016003bc0701db330a6d01bb6060301818100005150102a3503203ae4d1301901818121e012f010e1200071701203402bf6405c23b02be01a201d8010a10000b190104030403090004030900010700810e000d0101000100
      (by decide) ⟨61, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block46 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 209 0x4ef090d019b03e704029d276c010e00052701ec01c001b501f802fb01f51804080e0005019f01028301f20c5203a703805801931d190a10000508010814010b4001092e0101830401000000007302000004037204021100051701861d02931e0401ff0f126c2301010c00001100190c0100000003000504010403090003c10a018d0d20018701fc0108000000049a603e018c1801ae01ba3c0c010a230009310102bb5a05a0362401bb2f4b21362401994f0101011000000007883c01da01ac752136244f2f36370c28001c0101000100
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block47 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 237 0x4030403040309000403090b00050190010b019801e5010006019801e40402000002fa5503b101f501ba19048f01a86826021600055b013e049024019d04fc0402bf049c482401d84824010e00000001bd03f55706b902fb01ca710102a0010a29000a5801f203c103bf03c301e8483f01d50c0e00055c015605e14e02ad01b3480b018501d60101010c1200050101080601010702000f5901bf0100065901be040203000a42010403090002f601d701d22705e14f049002ce0213000918012b03ad018d04b701a204a802b83018010a110008100108008103000b01010001b5020000040301b4040200000e00
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block48 : (⟨[⟨3,1,true⟩,⟨7,4,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩],207,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 220 0x18207b2038f03db01fd4a03923418140411000514014b0499058507e1019208285c020101010c1100076f0103a10bc503a902d43f4b320202010a0010000508010300810000000001ef020a00055601ee040200000496079d02c901fe427802d6181813000954016402cd18630382069004c2028801aa5e30010c1300051501068e08038202910294028c144817020a1000124f01e9040100000204b50993460c7e019c0b01010a1300071c0105cd35029d150942180c554760604812050210000000001700050401040309030012010100040301df040100000900
      (by decide) ⟨103, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block49 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],207,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block48 (.nil))
      13 220 0x40304030403010508000801a601050c01ab0100060c010563019d0100086d01028002f74203e90d5f02d65b01d1070f00062b0107ca02cf3c3501b0018f2868652a01010c1100062701db4404880482780c039e5a018f020a0f000801010f018d01028f0200000403028e04020b00073101e5040100000403090004b47b06f0018f5803b41902a912130a190006470108008103000c4a01040301db040100004c02fa038b4701a501800180441c1d03010c000000261b01c702b1039201f01818302d032f01010e3000070e010107008104030907000e0101000100
      (by decide) ⟨103, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block50 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],137,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block49 (.nil))
      14 125 0x40302000508019104010000050006020104030080040306000d2e01f50100072e0103028b0e07d501ab06851801c402bc019001810a1400123d01df04010000040304dc0f02f805af0801c80180300a06404b31020201101d0007180109010014010100040302c904010000000001cf020000040301ce040200001800
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block51 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block46 (.cons fangNineOnceNoAnchor1component_07Block45 (.nil)))
      14 265 0x40306992b01a201a206bd018201c001f06b6b020115000573018e019c02d702a403dc0694481204030a100005120100000003000501ca010b01d801d104010000040302db02b0431802bd08019001b304fa0c021800050192013279088e01c103b34c6c0c08010a0e000923014501b601c902e506be18029a36482401d2070c00000001081800062701092301c30100062301c20402000005000550010400810300064201000100083601a9020200055301a80402000006cb046f01ab4501e1019001910800000004b217028b01934f020f21019c0606010c2700071601010602000608010107008104030907000d0101080c01019f040104000501010004037b0401000000000a00
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block52 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block51 (.cons fangNineOnceNoAnchor1component_07Block50 (.cons fangNineOnceNoAnchor1component_07Block47 (.nil))))
      14 139 0x403010700810600095201a90100055201db01d101ec6f1504a45202ae60540c010c000000058003a501b418042e01872b0190246c4831160101102a00084a010500810300052c010801000c2c01053701a10401000400070a010606010403090004030900010700810c001101010001890300050e0101880402000000005f02000004035e040200001300
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block53 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],129,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 249 0x403040303af02ee4401d307cf01c302f01801982701010c180005140105100104008103000d01ec01e304010300053e01e2059f01cf039403890301c0300d000642016f04c701a304c44903df01481801c10f00062f0108019d0107019301d30100064301d20402000003810a8502c24b02f018456f0a030a1400050e010000010400810600097e01bd04010000040304030900010800810f00055001b5020200056301b40402030009010105040104030900038704d005fb01af01860382480c17020a00000002a106ac01e16e3960480c0c01c0604801cc0a0102102e0009100101070081040309070010010100040301a9040100000900
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block54 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 163 0x5201fe7301f402bf6402c301cd01c0180c010c130009540104030903000654010d3a01018904010000010800810a000c2401770401030006140107c260333101e53701840b31010a0e000701010c12010000010700810000000900050401040309001f03d3084b153018100830181107010e1400051001574301c4018c395b3d24080b00051901038d01a62a02a42f0d0c018c04010a00000004031400190101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block55 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 199 0x4030107008100000800055a01b504010300054b019d7301ee1306cd03ae018901c8610e0007630106250102fe01891201a227089601fc0c300a02010c00130008060101080081000004030909000b01850101ad020000040301ac040200000604e56101940197310600000029018a07841001c472501801c0010a2900093a011f01f306d00301c002c92f090800000002a51601f14906cb3302fe1b0009140102f56606029802f901bb0c010c000a17011203e70602ba05db03a604ae13080e00140101000100
      (by decide) ⟨71, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block56 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨59,1,false⟩,⟨71,1,false⟩],225,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 184 0x1fb020006019201fa040200000a06f00107ab415c038c0f000511016d01d007c7019e02ef05c14801080e00072701068a01a801a82502c84301c61201d701914947018f020e17000645010800810300060101053e01ef040100000802ee02ab01f00101ed03d905a90814000643019201b202aa02a101c8019401845a06010a11000b3a0101eb020000040301ea040200000701c205ec02b70c018e0e6c01a8010a1d0009120104030900040304030909000e0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block57 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],225,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block56 (.nil))
      12 195 0x40304030403010508000801990102d30200060801d2040200060701c1020200051401c004020000040307000d2301ad04010300056d0102f4059c07a129601603080b000f018601028504010000482a05ed4801fd02930b1a6b30240b150006570108ec03864303c2390187040d0800000f00061301b20fc83a02955a02344818010a0d000509010107008104000d3401ff040100000403090029747e05cf048301b401890760605e0101010e1c000f0101060c01040301f304010600050101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block58 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block55 (.nil))
      11 173 0x60201040309000108008108000f2601f90401000004032903ff5d03b007900248246c01d915000c470105018901cd0401000002e24f01c703af307303831a301200053d01019004ad02fc04ac4801d006030800000001b94901c75802e002a878603b260a20000b3a0102962903d6028f03a971280602010a00000004ec01a5029a6a2e01d8791730600190010c240008140107008103000f01010001c3020000040301c20402000000001000
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block59 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block54 (.cons fangNineOnceNoAnchor1component_07Block53 (.nil)))
      13 234 0x5402a603996101b803ff404801bc2401900112000501a501a96a1b04a306d4018c104701246c4701100005480101080200050c010501b7010107008104000d01c301a104010000674d068b019b01856c1d040311000501800102fb7707ab5e02980602260a30605a06010e1200057101076901a70aa9600d018e4701915a10030a0e00116d01019902030005680198040200003520029b6e3a182901d7201010410c00000001a001c72f1901a3645010019f220a00000001b85f01dd2501ad0c0288062a010a3800080101070a0106060104030900040309070010010100040301810401000000000b00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block60 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block59 (.cons fangNineOnceNoAnchor1component_07Block58 (.cons fangNineOnceNoAnchor1component_07Block57 (.nil))))
      18 168 0x80201040300800403000000000a00092901b30100072901039f01fd0b019e090ba805f608090a0010000568010400810300086f01039504010000040304b401a001861f04b201b007010801c00180301040018001102100062701c104b4655801aa019b04ba063c050a0f0011010106200102f90200050f0102f80200060f0101e1020300050c01e004020300050101000403018f04010000000063020000040362040200001600
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block61 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block60 (.cons fangNineOnceNoAnchor1component_07Block52 (.cons fangNineOnceNoAnchor1component_07Block44 (.cons fangNineOnceNoAnchor1component_07Block43 (.cons fangNineOnceNoAnchor1component_07Block42 (.cons fangNineOnceNoAnchor1component_07Block41 (.nil)))))))
      23 156 0x40302000704018004030000000600087e01060401080004030400052101d70401000005000602010403010404000a3001028f02000613018e040200062c010400810283050005080102820403000519010900010700810600080101050f01f70100060f01f60100060f0101ab020000040301aa04020b00061f01040377040100000000570229522a6f0401a0400108055302031900110101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block62 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,true⟩,⟨53,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 234 0x4030200060184010579017b01000e01fd010104008101830600081e0108d418434155098402cb1305010a0e00072d017f02010004000a460175020c01f07a01be61028501aa01bf214020110c0571020318000e01a8010bb9b5ad0104df9615f1030400897d0f000c0d0179020100040005040104030800730262018c1801b802c020080a5e3020402807010110057102265a711c02973201ef0801b06808010c050400000e583c05be0e0301d52b1d018a06010c0000002102a701dc635207cb02a0364d019106070c0000000394018f01c72307da2e08090866000d100171020103000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block63 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨53,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 218 0x403040373022a02d05f06ac019e444c02c40190010a0571020300003d72029205cd01f404c818019c4824019018020b0e000000038d2f02810584236c01c02c04010a4300090c0171020103000c3101770100080901750201000005000857016f0206e9028a0a6650015b050805020f00080101053201a892c70103e1c613bf0304008903ad8cdacb02e782acff02c3fd969902a0f7ffb30401c7b298018df403032b00062f0104030403080001080081000069020100100005040104030803000513017d8c9a8b016d8cfc68fc030400890e00050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block64 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨53,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 157 0x40308a9c2b10101c6a40cc10304008910000e3301770201000075020108000c2f01059589ecf501528d915b870b00087201040302000630010403080001080081080006010106580101a88ea09d012cf6a443ae0b0006430171020103000a1f016f020304dc018675020382181801ba070a056d02030016000504010403080300051601629ed4dfe10112ccfcfe03eab1030400891100050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block65 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 399 0x4030403040302a0a6ba9d4ab8c1c902e1a3afdf01f6acb3b50441a30796030320000c38011a89a7af1babfeb31bfda9f51cced5b704028eb50ecd16000a38011790a0c1010ee4f926d20a000802d401065f01078e8bed06c2e5b911e6bd8f05f7bf850401d6bc0d8116000a200110afc39b0fe5ff8f0fc19d890f9cbb83040bdda722b51600051f0105019f010ce2ccb50bb0e0a104a0eee709fef48d0475ad09cf15000501ce0107060104030403080002df01f65502850ab60c3701891300055c01302e020300055c0103920a6a01fb5302a50801803d23101040410e00000001fc7004dc03bc04f90c01b4240c010a26000953010107008100000195020100000191020100000491018503e804b504a10c0c01c001901818604805130110000000040309000000018b02716f04be03bc5501e016018604010a05018902034a0008010108480102f09baff932a0fbb504c9d3edd303aad6d3b10430cbd8468703031b000623010ba6bedb0106b5bc19ba0304008906c1bfb3d70102d491ed01b9ac030400891f00070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block66 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block65 (.cons fangNineOnceNoAnchor1component_07Block64 (.nil)))
      14 148 0x4031684d3011af004cd030400890e000b5401050601086901070a019304010300061c01018f040104000626010000000004000c500104031df0f2c70101fa810e850c00054f010706010403040308000107008101810201e001ea32059e02c301a0300108057f0203000001080081000000007f020100002e000a190102cbcf9c8f0167c2d366a0030400890f00090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block67 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨97,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 17 0x130e010504010403090300240101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block68 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨97,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 159 0x403040304030600053401ab0201000000000503ff5d4009fc01a2012c01880d0a1600070f0104030903000b3701093101a1010006310100000104008100007505d82618029a03c6182a482202010c180005090108140105100191020100000403010600810000000001850203b10195141d04d75502b7541801840c010c0501830203290007010100730202fe32106902028302885f49010a050200001500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block69 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block68 (.cons fangNineOnceNoAnchor1component_07Block67 (.nil)))
      14 165 0x4030200050801091901028a01aa741c08fc1902cb15018e3a0a1000050801080194010901000512010917018302010000010100817902010c000a5b0101d52a2c01900490180c0c4c14301848180c06040101011400000002c86b01eb253501b56b482412120190301824246c1e04010101163600071b011a6b0801866b028702cd02b3019002a00190010c14000d01010609016b02010300050101050401040308000400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block70 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨89,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 276 0x40306098608ce02ca01cb06491e060f000601db01040100050601050100151e01bb04010000040307001201e5010501f001af040100000302ff01c80c02a902d2019001c06001910a00000005ad01ed4b018f05cd03a702dc01d812072b00080186010108020008250152048d05f803c103fa010b01b44818447d0c1200056301050c010600810300090184019b022703ce3e049030187820075910010c0501970201da73774703a94f4002a908050195020500002402e101ca6704b17101ae018f02010a00000001a701ad01d54402be02fc01c00282720d0a0000000403520006210104c26a4501ba02f305a601ac0108000000010800810000010700811b000f010100019302000004030192040200000e00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block71 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 237 0x28d730aed2b02c87301db01db30070a0000003c79029c3d099403b302ac01910821000b720101070081000000007b02000004037a040200003d02c766020501dd01c604021f0005460103a4030387543c01a84c45080000006a260385510c686101910800000002ba7002ab0c01c430430d1c250a2b000b36010e0f02b91a04d3485e3101010a0d0005300106190106b606a707050603ac043d2f240190246c010e13000c01010b31016b0401030010430101d401c001a502f95a0902c6073601fc12010c000015000f1d017377039c04be018f02b3018752080e0006010105040104030903000c0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block72 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨89,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 339 0x58028901ce4c019d1006e42547483c0d0c0000000808fd7a350c02fd0600000002dc01e601b43101cb019024180c019e3a315f246c6c180a0102140000000403400008420108a201d5485c52725901c3040c000501fe012903bd5318100b322368019018784814020101011200000005fd05dd4901e40202dc018201900a0328000c01a2012906d7120403e62440048301ad03840c1000056401058e02b62504d602c4018103ca02fb03040a000014000801ae010701a601010702000701a0010a0186019502000004030194040200007902b7036002fa02e10a190800000001cc3f6e02dd0901d6111f501f02010c000000019b02eb1c6132019c018f02a2080000007c02be5701b11a1828205d040a4c000b450102e52501e3019001ab45181830251b0818010e000000059e029c01d55c02bf61181701010a25000915010107008104030900010800810c000b0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block73 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩,⟨89,1,false⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 199 0x10300810400055801d50401000003ae02c80f02ed01db01b702806c04140005250101b302d60183079c019002ef410108000000018d01944e019104af01a0106808010a2200090c0104030903000701010f41017703c204dc02cf04a85c1351240d0a00000003a7018101ba01e0059d01fc2101b701b424242500053d01054101070081000001c7020000040301c60402000004ff03a8097b5c10262a3f020a1f000525014f6d01a16507ba0302c706181801c0010c11000b08010108008104000f0101000100
      (by decide) ⟨92, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block74 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨89,1,false⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 173 0x403039b0400050801039a0402000006000602010403018c06d50808b501ff01892801d108001200061f01010402000c790102b7020300050c01b60402000004030700056e01a70401000001af028301d804ae04f70801f1019001840d1700052801d86204a5080298482801a806030a0e000726010d9402dc175a19018f7801840b020a00000003800102b506b940087003d1081f00070b010107008104000f01010004030297040100000900
      (by decide) ⟨92, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block75 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block72 (.cons fangNineOnceNoAnchor1component_07Block74 (.cons fangNineOnceNoAnchor1component_07Block73 (.nil))))
      15 284 0x403040309b4390594032f03f80c01d8019001906c2301010e00000004dc04bc05b7282c3a019260481701010c0000003701cb01dd02eb07d503a1019f40018040000b6d015904ea562404cd780303933c0d0a0000000105008115000601a1010e500102810200065e01054401f7040100000202dd02c702d006eb019002a02201b0070a1700062501e01901e304e1340184019f01c80190010a11000b01010b0e01eb04010300060101050801b904010300050f010700810300053101cb0100063101ca0402000005ae01b002c5484b03c5184a5e750f0d0c000000010700811d00051b01082501af0100062501ae0100072501050401040309030005010108130101a5020000040301a404020b000701010004037f040100000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block76 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block69 (.cons fangNineOnceNoAnchor1component_07Block66 (.cons fangNineOnceNoAnchor1component_07Block63 (.cons fangNineOnceNoAnchor1component_07Block62 (.nil)))))
      19 144 0x4030200050601090182010000018b02470397171c04ac2101f902a00190010a05018918000628010900010700810000000001870201b511019b01c002c405c002a101c018010a050183020324000636010601010a240114cfe3ed15c1a1d915fa80cf16b2dfc50408d5d41dcb030300891a0007010107060104030200080d016b020100000403080800120101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block77 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨83,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 230 0x4030403000001b5021d02ac01e206e1018401de06301805018b010c0501b302030000040309005a06c205c3028d120502d1470101d823020c390006100106008103000d019f01a9021a2101a001f601b001f9019048304266010c0501a7020300000105008101a1024b03f104bf3502fb028d01019c06010a0502000004996f01038604940580363072240c070c47000c4c0199023104018601f56a028302bf4272010a050197022b02ba261602f40809039f01906c01b1040c05042900090101070601040304030905000c01010001830201ed1b01c901da01b501a24b0108050200001600
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block78 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨83,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 267 0x40304030403010300810a00053f01f50100060801f404020000040301039d05f6028601d8028801a8605f0217000501b60105040104030903001401e701e10202a76a18038303d302ac019001080501df02031500056c010307f60a01dc5102b53f0c03f8301a018e018a06010e160005190102c104cf1b0a02f302f6048430180190018a070c140010018e01c30201a906f201d1085304b91801080501c10201c9018a01a9018c04f9029602e60d080501bf02050000040304c40d03d001a907bd5501bf02fa24133c0006260104030200094101ad020100001401912a01e301d91101db01f201bb010a160008230196785807a401dc0e04ca02a1080d00140101000191020100000700
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block79 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block78 (.cons fangNineOnceNoAnchor1component_07Block77 (.nil)))
      17 161 0x40300800000630201000004030000018b0208506801de5701d8038b2553196c010c050189020300000000770201000000001903e40202b201f3018601d802a00190010a00004600100c01050401040309030005120101c302b220492b01e901c001080d00051e01039058670903a76c36240c01de303c0e2801a236300401021419001c010100630202fe4d320e30580801080502001000050401040308000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block80 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],139,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 372 0x40304034c7708ee01fb01cc02cb0e020801c060481801bf0101101b000531010649010902ef01ff01000602c101fe0402000502b90104be01aa01ba06884a074848240d000701b4010900058504bb03e60c01a6336b481c7448180605010110000000010500810000028a01e9029008e001bc6e367e180d2f0008028b010f7d01e90401000004030700076f01d30401000001ff01aa0388018d02e701c01100050301480190010c0000001d04e0019e361701f30380700190018118000a2c01716401d32501d602e203c202d00190190a000000018b03fa01ad4001f00a1d294021000743010a0101056301c5040100000a02bc048e49039d029701b4121201d8422a482401d7021000000003aa2203d91406b538391a2b0007490104030000000002ef029804c82c019301b5029a2601d801b401ea130c000000010400812300072e01c50100062e01c4040200000a02823504ec0190012f038001c0010a15001001010001b9020000040301b8040200000e00
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block81 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block80 (.nil))
      13 152 0x51d01b904010000040307000521010a3501af0100063501ae0402030009010107018301057701056d01117701a50100067701a4040200056f010850011a03b45f3b01e51601cc241a02a10a0000002601e1307863018d08100c0606010c21000b2e0102a73601db29049f0199571818010a0f00081e01070081000400050401040309030010010100018b0200000403018a040200000e00
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block82 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩,⟨79,1,false⟩],155,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 113 0xa01010a68017407bd321a1001f4161a01c00c0005290102c505cd69381d01c0010c0190246c6c1e070e00000001a0019101e101e35b2201d8242424000b1a0102ec1202b607df5101b601d303a112010a11000b1e01040300030005040104030900010700810403090b00100101000100
      (by decide) ⟨77, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block83 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],155,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 148 0x4030403040317099503925a28056405f304011300064201000002000c6501029b020006650104030107008106000b4d01e70100054d019c049e01aa01e96504ad4801c00c0d0a001100061f01066502fa019901871c03ac7801d82e1a010c000000010800811900061a01010700810400080101051b01df0401000004030908000a01010001d7020000040301d6040200000e00
      (by decide) ⟨77, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block84 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩,⟨79,1,false⟩],251,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 213 0x40302a3775005e2039d01c61201a501c30190018f020c17000515013430019501e701f001bd01cc546c250f0006660101c906b11c048501ec02b06e13080e000801010e6a0193040100001401dd02e201ca02b902db01cc029c02a41600057c016302a202fb04e8492f0101a201de01c10a00000003ac1f04fa04af09160a603f0221000a570103b71804b70703d901ef0382300800001000062a01080101051c01028704010000191b018603800190180f01f9303030010c000000040309007d343d1106d44103ff1206010a2b000e0101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block85 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],251,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block84 (.nil))
      12 233 0x502010304ce02cc03ef03b9018901b501fb0910001057010393020006080192010006570103ce04a603dc06a102c25e4001a0601c04010c13000601b3010500810300093f01f904010300052301f701ca02882d09e2421e05080c000f01960102e1020300051401e004020300111401b1040100000403040309000b6a01a3040100000c0bf0454c1101865960601000051301028401c2018d1201ce4f01913e02010a100007320130039909b809018801990201a80c010a100005120138039e02fe029b166f1703b1080d000509010108008104000a0101060c010403029304010600050101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block86 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],155,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block85 (.nil))
      15 73 0x60201061b01094301a50100060801a40402030006120104030200072c01f704010000040307000804010403090300110101080c0103cb0401040005010100040301fb040100000900
      (by decide) ⟨77, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block87 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block81 (.nil))
      13 261 0x7007c35c0c026c6d6202cd313b010c0000006005867b0d01a46c481801e46c4801903a0e2302100000000bff6e4d2601cf01905b715436000632018301e206d10a4001a501ad02ab01820210000e019a010a02cc02a601b702a16b038c600c0e000513010908f10e01e101df78038e03ae24010a10000508010a018a01000002000c7a0101930401000015018c04a601d101cb090f0108000000470101f54d01d501d40710082200052901029d6101ff5c5d029e02a5610c000c5a017b028501f148652901927818010a0e000d41017f0100050b017e040200007502000004037404020e000901010504010403090003a202eb01861201c701880207081200120101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block88 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block79 (.cons fangNineOnceNoAnchor1component_07Block76 (.cons fangNineOnceNoAnchor1component_07Block75 (.cons fangNineOnceNoAnchor1component_07Block71 (.cons fangNineOnceNoAnchor1component_07Block70 (.nil))))))
      18 78 0x60a010606010403090004030900010600810000010700811200122f0101850401000001ad06d50d5501b401b53501d848010a16000514010000000004000e1301040373040105000d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block89 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩,⟨73,1,false⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 104 0x10740102a201b82701c302cc032e030c000612010aae02835104a55302990d01080d0017560101ab020000040301aa040200003b018e02b914032f30421e010a00000001a102a71f019a28381f5633790a000000002f00140e0105040104030903000e0101000100
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block90 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,true⟩,⟨53,1,false⟩,⟨73,1,false⟩],227,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 167 0x403010400810000028f0a000611018e040200000104008102830b000508010282020008190113330106650108c804cf46052c4901f34801906b01010c11000a6f01086301f7020000040301f604020000028f361e03b602bd1201c002b2061a0005130103860d029901f26001f0018e0101010a10000f37010403090004030403090002fe6804ce01c0190101bf018f01cc0507010c1d00070b01010800810400130101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block91 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 212 0x107008101b906000601e901b80402000001935706c41801a901a403486a6a041e05020e18000720016b01ce028302ad02db01cc029c01a06c02c50a1300050601061001090100107401ad040100003d0601c4049302ba214405080000006302c8360286480c0601c66018307848170101102800054601073e018201bd01ee02e306470f7c3b552e0218010e120005140107df01b4019204d31f12040806010a0f00150101052701910401000400070a010606010403090004030900080006110101850200000403018404020b00050101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block92 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩,⟨73,1,false⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 137 0x124205df01be03ec18744d0800000002a301d801d601d801f31f570298071e000a270103f55303c001df01a001d30e080000003b049e02f90b0702c5476c0190011e000942010701000a4201040301c3040100002f1401ed038e01a8019a0174400d16000818010299028201b701d30101f1018f1860610a1100070b010108008104000f0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block93 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 102 0x403040304000618010c6d01038f04010400061b01062d01052901af0100062901ae04020005210104030903000c3c01a10401000004030000000002a1020e00052901a0040200001802d44b03b24019376d01c3010a13001201010004030291040100000900
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block94 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩,⟨73,1,false⟩],337,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 154 0x4030200052f01bb010008540105f71c765803d302bf02df01180404010c000013000c42019f01000642019e0100074201c604a15402fe0701bb02a001080d000b0101051d019d04010300061d010900000004000846010381020005080103800200062d01040300000400070e01ff04010300051b01000100050d01e90401000002e9070005080102e804020000040300800a00070101000100
      (by decide) ⟨168, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block95 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block94 (.nil))
      14 143 0x81601081e0109e704010000040308000634011001810106e30402029e41440102e302f702d00190010a050100040303b104031c0008390103ab4008ac028b01c44010028602a2090a11000745010e300105af020005080105ae04020400052801030403067403d102d9059a02f52b6040410a12000b01010a0e0104a70401040007010100040302d1040100000900
      (by decide) ⟨91, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block96 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block91 (.cons fangNineOnceNoAnchor1component_07Block89 (.cons fangNineOnceNoAnchor1component_07Block90 (.nil))))
      15 219 0x4030200061901073c01d90100063c01d80100084b0104030903000553010202840284446503f71801080c000648010501000c01a201057e01b30100050f0102b204020400052701e30100062701e2040200051f0104030200077c01e50401000004030908000501010f0d0101d5020300055801d40402000003eb01a601b201b101ff3c0b6c242401840d0c00000001ea613c01fd02f801c820544c010a2a000528010000000002c658058402a2282f39019024250a00000001080081000000001e000b0e01c50401030007010100040301a10401000000000b00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block97 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block96 (.cons fangNineOnceNoAnchor1component_07Block95 (.cons fangNineOnceNoAnchor1component_07Block93 (.cons fangNineOnceNoAnchor1component_07Block92 (.nil)))))
      16 158 0x4033b089305a0058d35028f3d29060f00075c0102d60ac37302be06370604cc080d00105f01fd0100061901fc01000619010900010800810600052701f30100064601f2040200053e010403090003fa1402b301ad04e140773c0c010a1300061f01f405c001c6029c4f301801d9080d000701010a150101e9020300051001e80402000000000700080c0101b70401040005010100040373040100000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block98 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],171,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 162 0x4d6039b067c01920e01a3028d641a12010c00000006920f01d9353d05e14802a00190010a250009240102862c01a202bb02ef018e019215332412120190482401b20102121b000b0101053001c3040100001c039a08a56c121201904602241a41560201011000001b000d4b0101b7020000040301b60402000c00112201101801a6596502e70f6c3018482c03020e110008010105040104030903000c0101000100
      (by decide) ⟨85, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block99 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],249,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 175 0x40302ad0400065701ac01000657010972019f0401000001db04b204cc3f411d01c112107f01011500067e0106b5049d3203cb02a2040302080d00070b010108008104000c76010291020300052b01900402000004030195079c36071101d301dd019c12130a1700071e01010400810400081001028f040104000a340104030900039903f5310c3701ad20101801840b020c15000515015a07d46702e4038201c001b1030c010a1000160101000100
      (by decide) ⟨124, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block100 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block98 (.cons fangNineOnceNoAnchor1component_07Block99 (.nil)))
      16 237 0x40302000616010a028601038b02000658010556010501b20102c82401ae0c96019e100603080d0006018f0105008103000e760102db0200050f0102da04020400056e01f90100066e01f80100066e01056201fb0401000004030403090003dd01fc03a6038b01870285644a061a00075f017d540702bb02a80aa901db4701910e00054a0103d40449270c8f02ca0601a63e0606010c11000d0101123201052a0109005d02e605d004d2370b01ce02e612010a0000001500061901081c0101e7020300051a01e604020000010700810403090000000f000b0e01d50401030007010100040301ab040100000900
      (by decide) ⟨60, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block101 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],197,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 213 0x403040302d2018901a5018d038d7d02c5019602a0010a1700127501970401000002a203d105e01831254701226c01d801d8202847021000000006b002c30280080903ee01fd05082c00093f01090004985f0704fb5b04c701c41e060f0007130106e81f0d72463303c501840c010a0e0006700107008103001055010403028b0401000004a001ca01d703b047296801080000000108008100003d01b704ec01ef01a902b67c080b022d00061701039501be01810809f704cd018c01860e010a12001601010001ff020000040301fe040200000e00
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block102 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],197,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 139 0x101d01030100061f01030100051f01060201040302000b2601d70100062601d6040200051e010abf195401cd444c01b203080c000b2b0102c5020300052601c404020000019b1b03b602be51028802a01801c03e22010c18000e3e01c50401000004030700063001090001f5038205c72c019402a04811029b0d0a13001a010100040302b1040100000900
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block103 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],387,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 196 0x40304033d6f0299088601ad039d03210811000c2f010601b001ed010006019901ec04020000028102c5018e3e5505e6028e0601a8010a1600070c010d5a01ed0401000001b24c03bb04fe1a6810411b050a00000015069c01f7180c019c4e12182e1a302d040e2800071c0101a904b7029b048020174901080d000716010901000f0101073601c104010300061501051701c10100061701c0040200050f010403090300051a0103a3020300050a01a2040200000000040303a304010d00090101000100
      (by decide) ⟨193, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block104 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],197,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block102 (.cons fangNineOnceNoAnchor1component_07Block101 (.nil)))
      13 200 0x403090001e308ac1501fa06040101a902b04924010c000000001a000f01b50101dd020300052a01dc0402000001877404c02412120191470f057c245715018f02101a00050a0109010009720101d30401000002dc01961c5c08110101ce10113f2020010e0000006504b7019e028877040806062700051001058d01833c721818185d03010a0d0009400102a902806010080809096e6010500a1d170101011200000002a407063002f801f01206019c0d0a270007100104030403090004030909000e0101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block105 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block100 (.nil))
      12 304 0x4b502c33f05df0e01d902c502b876019012010c000000019401e304e805b702c802a06604240327000641010801a701000001c70400064701c604020000048f03846b019401f301d42f2301010a150005220106db04a02303b201d662760184030a0a1000050184010801b801095a01bb020200056d01ba040200004f01fe10028e01ea4e5401b004010a00000001b304b20c326a482a066030120725000801a501702524028d484815018d10030a00000006ab7e520e256001fb01c10800001e0008520107008104030906000501010f4a0199040100003e01af0926426801be01910811000533010900058301ed01c36c36240c0601823e186c36360186500102121a00070b010108008104000c23010403018b040100001b1402d5120c060b567724019f160c1700100101000100
      (by decide) ⟨60, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block106 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block97 (.cons fangNineOnceNoAnchor1component_07Block88 (.cons fangNineOnceNoAnchor1component_07Block87 (.cons fangNineOnceNoAnchor1component_07Block86 (.cons fangNineOnceNoAnchor1component_07Block83 (.cons fangNineOnceNoAnchor1component_07Block82 (.nil)))))))
      20 195 0x107008101c906000601bd01c80402000003825101f801a93202ad3301c818190a00000003f5082d01a004bc1801c03c0c010a2700072a0102b303a901bf019401c024028c5108000000028801c608827404c030315f2a66240d0c002400095b01ef04a6019d01900483241802ac01d8242438550301840b0101121a00071b01038403c106a10e6702a36c2401b46c180606010e1400150101051301bb04010300082001019b0200050e01019a0200060d016702000004036604020900070101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block107 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],181,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 232 0x40301080081000001f90a00065f01f8040203000701010701d20106060104030903000501c401381d01df204c4802057201832401910c1000062301bd2c01a802ab019a02962004160f0a000011001101ab0101e5020300056a01e404020000019c02c80f02b56b35122401b4120005690102d950018401aa5701a245032459133611020e1300072e012502c06f01bc018501fc1a0a4446060f0007160103a0442401cf5e1201d60224240190010c11000c010105190101c10401000002802e01bb04270185171878120005150104030900201902e16176018624019024010a1200100101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block108 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],331,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 252 0x40302ca4c5d04a402c234018f018d04100005630101b3029501e504b401ac01de02205b2520010c0014000501e40107470103806b029e02e8730530180c0c6030090f1861100015000501aa01010100084601094001af0401000006a601b002d755037103f44309010a1400052601090005d54761164101b0018b1d300190184830010e150005090101080081000000000800055001a3040100001802a46f0f02b340481820010a1200062501f85b1505d1744c02881818010a0d00130101072a01f7040100000107008103a30b00050f0103a20200060f0102f7020300050a01f6040200000000040302ed04010000040300801300050101000100
      (by decide) ⟨165, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block109 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],331,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block108 (.nil))
      13 198 0x40302000570018004030300076e01a90401000001e002fe02bd095302cf019401c43809150006150120018704a30181019202ee062408010f0006590102b302bf0a3701800101916f0c000658010108008104000e7901059302030005120192040200064a01030100086501058f0401000003e11402ba05d001c30c044f01c001c10a170005110125049305b82807800c4e07080c000736010b2a01f5020200052501f4040200003d06fe01ae01910f2f620108110010010100040304950401000000000b00
      (by decide) ⟨165, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block110 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],181,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block107 (.nil))
      11 123 0x403020008150103c30200061d01c20100061d0104030200071f01b50401000003930208000512019204020000040307000a540103850200060e01071201a904010300052a010a3401a3040100004b039f67054401a73c5202010a120005080105010105040104030903000c0101000403028d0401000000000b00
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block111 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],181,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 267 0x2000645010657011dd102000508011dd0040300050182010080020006140114df040104001001ef0111950408cf05000501ef0108ca040300000403080005140180010008310109af04010400055d0103010006210108b90401000077048d028801c5029e019d3e0c06010a1600070101051501a1040103000a49010781020005260107800403c10201de01e001d82f01ed2f5a221801910a0503bb02051b00050701c50100062401c4040200007f01cc03ab03bb553020210811000c44018b0100060d018a0402000004af0700050f0104ae0200061c0103f90200060d01f80402000003e3020800051601e2040203000f010100040303b90401df020100040301dc040300001300
      (by decide) ⟨90, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block112 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨53,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block106 (.cons fangNineOnceNoAnchor1component_07Block105 (.cons fangNineOnceNoAnchor1component_07Block104 (.cons fangNineOnceNoAnchor1component_07Block103 (.nil)))))
      19 160 0x4030200070401800100092c01061b010800040308000600050701e5010005080112e402000c51010c53010a8f02000530010a8e0408cf02075b1c254b2a0601910a05010004030587040400001b000e1d0107a1020005080107a0040200000600060201040300800000000008000a0e0105b9040100000600080c01038304010400061901040301c504010000000079020000040378040213000b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block113 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block61 (.cons fangNineOnceNoAnchor1component_07Block26 (.cons fangNineOnceNoAnchor1component_07Block11 (.cons fangNineOnceNoAnchor1component_07Block2 (.nil)))))
      21 67 0x40308a18feae90113b103a303040089040304030715000728010a1201010502000620010105008104000b010105040104030700010800810403080b00200101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block114 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],65,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 159 0x4030403090004030900732f2a012403e705fe03c30800000004ba284401b4715a02d14371018e022c000566014705e406032404d2039f4106010a0e0009320102fb08df1f1b26473c02bd24130a000000010500810000069e019c1c01be04ec0190486b254845040c29000f3401038901ec039e03b601e7693601f11d01a236010c00000002862001a06101e306f05c03e7082500160101000100
      (by decide) ⟨32, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block115 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block114 (.nil))
      13 246 0x3401cf028b160901d1018e4801c00f091000051401018103dc1001a5644f10481a01a618010c00000018018a2002a90e3102e701e40a030a0000001a1301ff028a397b540c0c02a001d83001a8018a030410003e000d5e0101ac02a503ba028e038a640801d8010a0000003301c8039401867604d301bb48600d0a0000005c02bc751002bc01b80c3001a84830190c0000000804b603c2652604b345141301b401fc250c4c000516010001000b1a0101070081000000070005040104030903000a010100490201bb01e601936111565d01080547025e02bc04100101de01c10908054302050000000041020000040340040200003100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block116 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 68 0x403010400810403040309000403090002b829154d07fa03cb02cc019c06010a2000070801050e010801000c0e010107008104000e010106080104030200050101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block117 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 248 0x50601054b01080100071301018b02000601b5018a0402000501ad01090100063a0187022c04a01372039a4c3004ed1b010a05018302010668058501c7018404f4520e0804010c05040000040304032d000d66018f0201030005260105220101050081018b0201b604d701fc4e7b02c601c7461a0d0a0501890203000004030800040301fe5a019c01c102fc37038e0605d0018f01010c0000002f039505d50801f401951b5c7e01830a4b000d53010183020000040301820402000001f703a1038e030301de6b01480190016506010e00000004aa3620019f01dc0380018d3201010a3400050a01080d0104037f040105000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block118 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block117 (.nil))
      11 168 0x1810201d01304d003b0061204886f08050212000609017f02010004000745014601a13b03f7200c040401dc3001a4050c0502000075023101e00302b7690d01cb01cd18010a057102032a000c65017b01000c0d017702010004000504010403080002d3432001db019002a02d4b18010a00000040019904fa01fd032b10030800000004032700061c017102657d2804402101b70404010a05020000010800811600130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block119 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨47,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 205 0x7e4004e207c501944701b72301010a0f000801b801950100080a0101910201000004030800040304030900010800810000018902019c5f01a804be0c08642b051818610c05018302030000018502019702d205038a01b93401c04818010a050183025e01cb058401c801d910231404010a050400003f02af05f318039201a2606c24061e690005250101af0901ea059602eb03b005404b010a0000002505f8067901d75c0477493030010c22000b0e017f020103000f01010001bdf6d3d301018ade8a76af0304008900001300
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block120 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 330 0x40302000501a90103010600810500052501a1040100000291038409a35502b6018f11090c13000501af01010600810400093a019d0100053a01b92001ff01f7019e5f2401e33d01910a00000003a902b418069b02e701dd01c401903001c10a260009010105018e0195040100000105008109000e01d20108fcf1af0104e4ac15fd0a000601d7010403000001a70600080a0101a10201000004030800049901a601c002fa0f038a2602a0692106010c00000001c704c402ba07927401901b0825010a0000002e018f02830295180902f5030840000766010b190197010006080196040200000403010800810b0006420101930202a401a03b03b75502b10605020000018d0201cd01e26e01b001c10f0181010805018b0202d101d902ba019c01e821482c04010a05018902053c000f01010002dfbecca10101e0ecab0196d903040089000000001600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block121 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,true⟩,⟨47,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 206 0x1bb02010400052101056c0101b50203f002f20401db026603ae3e06070a0501b302030000040308005c0b7702e501a1303019082800064301076701054601a7040100000180742801e901d806b6019002a03c0d0a00000002ed01806703cc3e02fa400180404040010c2b00075201073601063401a3020000040301a204020000048d484e08cf0392039002ac0108000000010800812100050e019d0201000004030908000509010187020104000a0c01040302000b010100028e8daacb01029bc0a101a99b0304008900001400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block122 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 214 0x28eace5019698f15a8ef71e84fd041acf04ca0303008917000c4f010104008101cf060006018b01ce040200000805b67203e303910107ef3148190a1400095601056901c704010000040307000d019101070601040304030800038701c201ec02df02ce5e0201e46c482401d701010e00000001a9029008c7184c01d001ad7808000000040332000510010800810300061701063f0101c10200061101c0040200000107008101bb020000040301ba040200001395bf9908b58ed50d8bd2b311e296910430d006c603030089040331000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block123 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block122 (.cons fangNineOnceNoAnchor1component_07Block121 (.nil)))
      13 130 0x50601093701000001b50400064f01b4040200000500050801af04010300052801a60186008205000d5e01070601040304030800010700810a00051501a904010000040309080005350101a5020000040301a40402000001d39aa7e7bb01d7e7e29eaf01da8ebfb9e901dcb59cd5a3041e8005920303008904033000110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block124 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block118 (.nil))
      10 122 0x77010008090175020100040007430104b97e018e09040190145801b40d00056401096c016e01a702e1090c019901a83605028207010c1200072f0171020103000a1c016f02415b22018501e601d64824180d0f00132201690202d7264e3b019f02b9121002010a05020013000504010403080300080101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block125 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 262 0x506010501c301080003951e018d028e1f01bf540187512401b44848010e17000801cd01950100050601910201000001070081018b0202f8291f01a903f70d061600057d011001bb0102a3dfcab5013990934bfa0b000601bd010199022b0c028e01826d01cc019018783d03140c010e05019702031b000a0e010195020100050005040104030800703d4d020f04a81801c1080000001200061f01018b020b1c02d2019e01b503aa0209080501890203000004030403091c0006220187020100004b039202e401bc02da02ce049822019201910a180009190101830245432f7c03b502fb080908050210000f01010048e2b184fb0114fcf7930488df03040089000000001600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block126 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 258 0x403040304030600050d01eb0401000001e3070005080101e20402000006000c01d10103dad6a10104839f14940a000801d4013be5819b0112d9030800050e010cd7d1930102bdf50feb0a000501b5010706010403040308000108008101b9020a038a03f102cf01b101e2260802010a0501b50204be62018a4d01c478028820705804050c0504000007d703cc6a5b5502bb03d20448430005140101bd03a704da018405018804e10210010a1100050601053c0103090200052d0101b302029101f16e03fe019d20019020106060010c0502000001a0e3db01229405be030400890403280006010106150104d496e5fd0174de9c6cca030400890f00050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block127 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 358 0x1aa838702ebadeb38d6ad0199abdf04248205aa030300890403139e8adf13eaa1c31490acf514b6b8a70401f1ed0de8300006300111c2ea91010d9cfb24c603040c0008590102d6bfad0799e69909bbb9cf0bdd8d850401959d0aec16000639010dfcc48b048588bf0fe9eed90aee90f3043db906fb0303008917b9fcd9bb23ada3b8af159b95a1e90789878ba3040894cb1cda33000701970106060105630108000403040005019701e70100060801e6040200061d01070081000000000700051101dd040100000107008101cf0b0005080101ce0402000004030900000001ad023902ff03ee01d901a859277c04010a0501a70203000001a702010000040304032f0008260119af9ea1931ce193efa708bab4e0b1209389bdbb0402be8b1285030300891e00100101063701018bda8ceb0136e5d94ab20304008900000387b7b4d5038c969da1038ec5d1c70390f585ed0402ffc7f001c4e9030300893100050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block128 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block126 (.cons fangNineOnceNoAnchor1component_07Block125 (.cons fangNineOnceNoAnchor1component_07Block127 (.nil))))
      16 290 0x40304035ba6970149cd07cf0c00065401066a0141a5ddbd0183c39ee901a4d1ffbf01c5e0e095042db505fe030300891c0006340118bcfef50dccc6c10894aaa702dc8e8d0402b0f80fc103030089000015e6cf9b0110d6cd298526000c01d101040307c499c90101fc920e8d0c000501b90107060104030403080500062301a50201c003b62b0395181001c8484818785804020102100501a31a0005240107008101a1027401de01eb02b71001c8019007011018605c0301011005019d020300000199024a029401c801ef701c04b80701010a0501970202f501853902f87103d201982508010a050195020500000185025e04ac5502856203d15f1908050183020364000a01010a19010298dfccf7015ccadd60d9030400890f00090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block129 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨97,2,true⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 230 0x403040300000393018403d401ea5b0287540d0814000720010403090300062601aa01b207e701d801900102874563010a10001601be01bd0201000004030403090005f30180028a019903e330019b0d0c1a0005680104e104bb6e02c302ee01c601cc60306f512f01010e15000a0e0108008103000b7201a90202fc381202f50604a86c4206010a0501a7020300001901f202a53f380c064601da01910a0000003903c00c350abb01c73f510190010a38001124012603ca1f4b04fe039e0c01de2406662424010e130014010100018d0201c001ff3902c10c0601961872070a050200001700
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block130 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨97,2,true⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 152 0x40304030403019301810208bf0a02aa0601081300050b0104030104008106000f3e01dd02010000040304032501de059a4f02ea059f0d038c400918000615010504d907c3390f01906c02c45301ce0f000539010c3501c1027601c10804f904e401d02c01080501bf02031400071a01a402c80d1505f96c25018609010a0e000b1801010800810005000504010403090300120101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block131 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨97,2,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block129 (.cons fangNineOnceNoAnchor1component_07Block130 (.nil)))
      16 251 0x403008000006902010000040304030403008004031500062501029f04010400072d01a0029a0491018e01f822018a03e0480c060712000601bd01040302001201b6010285020953018307f2023d01e4019c30010a050281020317000508019d02010300051d01a10101c703e501a007f401ab03870c010a1100050101070a01060100092b019702028c028863018a03f2060902c1481701d90d0c05019502031a00070a010400810300061e0101810202cb6d07237d04019803b108057f0203000077020118000617014601af43068b01a001c26c313b361b1c0c11001401010069020302bc0501ae2a0601a80a0e610a05020000040308001900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block132 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],159,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 212 0x101008101e7060006019401e604020300094101d50401000003df039101ac01fe0702cb02b501482418160005550103cf0785038201cd0101ea6603080e000744010108008104000d7f01d10401000001dc04b901dd057a0c247c3207120006500102d301825103fb019902f601cc603001c0240d0c14000521010e780101c3020300053801c2040203000a1c0102a50280019439105e01c048180d000b2e01073a010b1e0101ab040100000f019a1f3203fc04704f01010a130008010105040104030900010700810403090b00100101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block133 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block132 (.nil))
      14 200 0x403040304030600072b01cf0100062b010a450102ad020300051201ac0402000641010400810300061801028f020009180107008103000b019801f704010300062f010104008104000a730101f3020300057901f204020000028c02be02db01a5550e51580812000743017104f16c29226e1802c4600d0a00000002b635650805aa72038048784817020c20000928011a0b04ad07ee5102b8080102be1212010c1100071e010900040304030907000f0101090c01df04010300050101000403019f040100000900
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block134 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],181,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 254 0x83b01018a07f00191246003e04878273960010c00120005740105008103000c2101038502000508010384040200000600060201040302000d01d001b101000601d001b0040200001403aa080286490904b701d8300c02ac01d801d83f4b0401021200000003db029a3905c7193b02cc01e07f020a3200050e01000000000107008100000a0005018a019b04010000556501ce018904be028602ba78030e07010c00000001ac02af01b86464215f402020780701010e2c00060101091c0101f801ec02847801af01fb01de038e01fa011200061901040309007d0386462c038301bd01c025019a020a14001a010100028d0200000403028c040200000e00
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block135 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩,⟨89,1,false⟩],331,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 211 0x40301b104b101ac058b01e2019e20028108000014000a240193010006240192040200004606d003cb028205c61601ba07081300093c010389020005018a010388040200005103e201e11705d6063002a00190010a1600075c01029405c401a243028f01101010410a0f000f0101054b01f5040100002103d50a02f876293602f401cc04b40c15000549010108008100006c018d03ee6301cb01d401da1818010a160013300102e1020000040302e00402000003963c0604ef7c141c0202827818010c1d0005080104030903000a0101000100
      (by decide) ⟨165, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block136 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],331,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block135 (.nil))
      13 256 0x403020008180104030200081e01098104010400082801008002000a01010601db0106b10403990201000403039804030e0006540104036002a401f903ac01ae06a0029401ec201804050c1600051e01019f7102eb07ff01802018083c018401802020407c0202011219000f3101058f0200050801058e040300062b010305f302d22704ac1401962a01bf01b90911000e4401054f0193010005080104920403000538010c02e20c832d019501c64801cc0c010a1000061c01bc04a502984f040803b01818010a0e00070101072101c10100062101c0040200000500051701a10401000004030080090006110103830200000403038204020b00070101000100
      (by decide) ⟨165, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block137 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block134 (.cons fangNineOnceNoAnchor1component_07Block136 (.nil)))
      12 310 0x2cb0200060801ca0402000501800102e302c33a6b02c0017103fe1902be06010c120006620107008103000b02a701fd0401000001d41e028606b00a23014d03f302a10a0000004f04ef02dd019601c02018028801c04001806e0e0301011030000531010000000005eb7101aa04b36c3606aa0d081100076201072301ef0100062301ee040200000006000701970104030903000c6c01e50100066c01e40402000001ac02a302a202da427e019e01fb0800000002b302e6019d02da01d801b4241e442e48010c000000010800813100052f018c4501f20c434501d4187848041301010e000000593001a006e53101ea03d30d06010a23000b360101c5020300053d01c4040200005902a57902d01c02060e00052901090002b4018103d701e603c301500708100016010100040301b5040100000900
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block138 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block137 (.cons fangNineOnceNoAnchor1component_07Block133 (.nil)))
      15 209 0x10700810400051c01b901000701db010501b7010108008104000b5b01ab04010000038002bf1e02c9018a06301911000601830101aa02a2095e01cd3003a40804010a0f00051b011404aa01e502d003b5490c0603b06c01ac080190010e16000c01010e64018f0401000001c2524702e73d0305040190093f2424018c040110000000018901dc02fb121e7d1c696c490a0000005d02be029e02ca1e6b2501083a00080101070a01060601040309000403090008000a100104030183040106000901010073020000040372040200000c00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block139 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨83,2,true⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 230 0x40304030305f603c402f601d655038c01bf01010a00000004031a00072c01bb0100062c01ba040200000a0f01b6049f01d404a81801b4070401010c000000001b000a2c019b0100062c019a04020005240105b3515d03fa02a218019001d824246c2301010e14000927010285020005290102840402000001b4018c0601f101897106d001b40b020a17000c6e01ef020000040301ee04020a000b2101cd022701be636601a401dc320206cc130a0501c7020316000b38018c01f102d002f401270801a818610a0f0005110106b4018b377627018d3445080c001601010001bb020100000700
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block140 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨83,2,true⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 177 0x74f01800403040302ed0490019538030304a10c0c010a00000017000d1b01c30100063d01c204020300086a010a660103df0200066601081d01091b01e90100061b01e8040200051301040302000a310102a3020000040302a204020b000518019101dd7203e513540184018206d6190a1000090a01082201040301f1040100000403090005e906cd01cf4464062a2a02050a1a001601010001db024101b501c2624801df6c02bc14010a050200001700
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block141 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block140 (.cons fangNineOnceNoAnchor1component_07Block139 (.nil)))
      17 195 0x403008004000537010403000001cd0255019b03a401a3083f2406e1080501c70203001a000504010403090007ed039602a17502c1787f664d070a13000812010600810004000e6401a502039001c66301d901994601840507010a0501a30203000000005c1603ab03b8018d01af0a2903280005120101f202813e01ba0802f12776300d000f1a01334813079f123204dc36360b000f23010195020100000000035b0187190701ae02b43448010a1600180101007f0201000500050401040308000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block142 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 265 0x4034303ac048101e806f3028e01d86d320201130005019001010500810000010700810a000701b701fb01000601b701fa040200004b03ee01ac01cc0c0d01cb6c291f01906b01010e0000004c02a001f572019201a3029801e001b8090a2e001201ad0105019d010108008104000701010e019d01e10401000009f801d93c601a3301c91502c402a024010c00000004d20286019e7b45546c01a818010a2900071d012b5d02f9060392018b6c481201ea6c4801906605021016000b490101c3020300054401c20402000002e801f72a01840501019801d548010a000000062d02d601f4029a2940010824000506010614010403090004030907000a010100040301b3040100000900
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block143 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],205,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 147 0x62f01050101066f01f5020200053001f4040200006f02960201a603970602a025081200093501055001104e01e104010300053001d802d602d801a203df015f02080d0006010105040104030900515d037a01e602d51701c160010a1200050c010107008104030907000d2b01040301dd04010000048b5101a70e02e448241208019a482401a20f0202101e000e0101000100
      (by decide) ⟨102, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block144 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],205,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 221 0x61201071801fb01000801c4010a55010501b4018504010300052b01800403000003b7020800054e01b60100060187010afe581b01bc6425019c5f01b1030c010c110007160102c86d6b028301e204fe0805080d000712010a0101095101fb0100065101039002c902d304de413c7f756917100f000716013804802602f3059a7c047f71018808010c11000c5301fb0100062701fa040200000500061201051701ef04010000040304030900072c01d70100062c01d604020000018c01a504c7011e01a24001810813001001010002c5020000040302c4040200000e00
      (by decide) ⟨102, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block145 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block144 (.cons fangNineOnceNoAnchor1component_07Block143 (.nil)))
      15 140 0x105008102d5020700051401d404020006018a010500810300096d01af0401000004030700075f01a70401000001d201f402cf03b001d2375f1434010a0000002604d001fd01882a5e402060201f020c00002a0009150103871003c502f001a801d9060c000718010901000f0101060c010403028b040106000501010001cd020000040301cc040200000e00
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block146 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],243,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 152 0x64701029f0203000550019e0402000001ca029403ae01f0028f01a101b42103010a1700071b0101aa01ed01c903aa01de0701e202d748010a12000b65010c0101084d01028f0401000003dd3e02f11b44240c01c0019001820e5a05020e1a000513016306a8019b5a1c01d4240606010a00000000120009210101ff020000040301fe04020b000501010504010403090300080101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block147 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],243,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 137 0x40304030400061b01087f0106d5020005080106d40200061b010519018001000717019501000608019404020000040304030900096001d504010000040301f502be01851905aa02bb06130005470100000403090002aa6602be1f019402ca3001c808010a160005140102e3018c02f101d22501c002f809080f001a010100040303af040100000900
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block148 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],243,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 237 0x2000602010627010a5e0110a3020005210110a20408990201000403089104040e00071701800000000009b7070005080109b60403000601b8010301000b6201cb0401000004031e2701e201db03fc03b002f0326e15000d3b01079f02000608019e0100064b0107fe03bc7f01b2120c3020200c000713016a028807ea02e4731f067810010a0e000b0101051301b304010300083101069302000508010692040300050901000005b90400060d01b80402000005a9070005190105a8040204000d01010004e7020000040304e604145201b602d801b73c7311600808010c050100040302b3040400002600
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block149 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block145 (.cons fangNineOnceNoAnchor1component_07Block142 (.cons fangNineOnceNoAnchor1component_07Block148 (.cons fangNineOnceNoAnchor1component_07Block147 (.cons fangNineOnceNoAnchor1component_07Block146 (.nil))))))
      15 217 0x40304033f2c07a702af02a102bf01d102a0240804010c17000d4e01038b0200050801038a0200062f016c01ff01ca0801e302df654003e02001804040010e150005270106180102e7020300051a01e6010009018a010f019c0102cf04010400095d01f30100065d01f2040200005601a4029d0e720c0401f7296c24010c0000004802fa01ba01d30606018f01482401b3020c2a000a010105040105080106008104030900010800810b000c2c0101a1020300052c01a00402000400070a010606010403090004030907001001010004030187040100000900
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block150 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 229 0x4030403010500810800096801d104010300053b01a8018d02a9058b0e0c4e02e26c24029f020c1200053c010000059e01df05ce570f04a2180d080f000d530102b7020300052501b6040200001e03f6048b03b01f71390f24010a1300065b010b2d0102a5040104000647012d059103a9345e03cb049302b211020a1000147801f30401000000007603b104b509018c01a04878481403020c00001a000e3201e4019501fc3201b71f0601960c0d00081501d23303d70189284003c7018001010a00000000130005040104030900010700810403090b0014010100040301db040100000900
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block151 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],259,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 169 0x403040301a908a501d402a86002940c0601d82401b4010c1800090101095c01db040100003d01f31702a7350c794760010a000014000a1d01c70100061d01c6040203000d6901064301a5020200050e01a404020000010800810900050c01ad04010300083a01029d040100000d1802d67d1201c0301805070c60301818540a010101141d0005120102b101d02a01df7d01a32c05080d0008010105040104030903000e0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block152 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],259,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block151 (.nil))
      14 219 0x4032f03b32b7008c405ce1b152e030a00000013000701b1018b0202000501b4018a040200062b01e9039e750d018602ac08043102bf1001c11100070180010600810300095001b90100065001b8040200054801069a01f90181613a01f43001080d000921010403090007dc7d01b54b01be01c2041802e4010a000016000634010800810004000b460103a9020300052901a80402000003fb0c029501a62e040295615f01ba06010c17000509010107008104000613010403038b0401000004030403090d000a01010002f1020000040302f00402000000001000
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block153 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block150 (.nil))
      14 237 0x38903b17603c3720201d63d29070a00000005e502d62403860702f9404054019418010c24000d0101057301d1040100007c2d01911702029803fe24180d0a00000062141b3402c004b4038a019e2423000b019a010f45190287482418064a4c291f246c3c0604010101141600067f0104b42f03b402fd220e3001bf020a0e00056d010501010a4601c1020000040301c0040200002501a501c273201401d8140418000539016001d101c5130c064d191f1118482a070e00000001814c6102ad32050107081f0009170101ad01fc34018908041a7001010a00001000140e010504010403090300120101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block154 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],323,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 196 0x538018004030300083c0105950401040005019d01fd10023303bb370189201808028001c0200c01947e02011218000516010512010301000c0101052e01b70401000001ed02d06a5206e52d02a001c03047496060010e1900072501071d01b5010005080104b40200063b01090100090101070e01ff0100060e01063201039504010400051501800000000002f90700061101f8040200050901000002ef0400061901ee0100061901050d01d70401000002d7020000040302d604021000090101000100
      (by decide) ⟨161, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block155 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block154 (.nil))
      14 313 0x80101087001318d0418db050005150118c60200081d010191db0448f9060005780148ed04030000060006018e01063f01289d040104000845011fef02000549011fee046901ab1a01e402dc018c412002a0010a05010004030ff704041c00084f010851011383040104000668010c0193010cfd0200054b010cfc0406c7050005140106be0404040006200135a1041ad50500057f011ad00403000006000518018004030000050006270109950401000004030403040300000000078b0213000510018a040200052901008000000000040307850401000002c101e4100e02f60d02b709081b00081701b70100061701b604020300060101061b0106850200051b0106840403850201000403038204040e000501010002c3020000040302c20401a3026401c235018301ac382b60080404010c050400002200
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block156 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block149 (.cons fangNineOnceNoAnchor1component_07Block141 (.cons fangNineOnceNoAnchor1component_07Block138 (.cons fangNineOnceNoAnchor1component_07Block128 (.cons fangNineOnceNoAnchor1component_07Block124 (.cons fangNineOnceNoAnchor1component_07Block123 (.cons fangNineOnceNoAnchor1component_07Block120 (.cons fangNineOnceNoAnchor1component_07Block119 (.cons fangNineOnceNoAnchor1component_07Block131 (.nil))))))))))
      28 157 0x533018d0204a601e9580301b702af0605018b0203120005160107120104030900000001890201000b000504010403080001810273052403d9441e020108057f020300004a1408b402bc746c019001b5080000004302f7019a2d5f0191180c06663018185e0102103b000f3e017d020103000c2c0153b3adbfa560ccacb1b16798ebeab76de5aba3bd0432f8c5f906abc30303008920001d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block157 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 290 0x403040304030600084301038304010000039b03d3018f019803b3018601d9251c0717000841013002a91529079c03b04b4501fa02240110000601d201010502000601ed01074001e104010000018d04893101e67d02b301bf2d04010a1500052501093b01083701cb0100063701ca04020300065c010529019b040100001c079a106103a90d047848190a1200087f01076401028d0200000403028c040200001c02c31902bd0702f903093c010a00000001853201f172570d01bb30018c0201020c2f00054301000000001902a802c101a70c0c019047013001900c0b020e0000000580365472022a0650012f0f020c29000724014b03e003b362150492761308000000001000050401040309000108008108000d010100040301ef040100000900
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block158 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],287,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 142 0x116e08a00290018a0601fc307e070a0f00093b010393020005750103920402000006fa181302846f01e401de01081300076901018404d503c4632d5c01941848180f0a0c11000701010b1801f504010300070e01df04010004000a1201c90401000400092901050f01d504010000000002c1020000040302c0040212000501010504010403090300080101000100
      (by decide) ⟨143, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block159 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],287,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 169 0x80201040302000c64010eef0407b905000501a50107b704030400050701f9010005080108f804020400057001030080030006300106ad0200060801ac040200060701cb020200052301ca04020000060afc6f5e02019e02c00808010a13000f410106a702000710010000000300051301f70401000004030080000005a5020000040305a404021600071401f3040103000d010100040304d50402b3020100040302aa040300001300
      (by decide) ⟨143, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block160 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block157 (.nil))
      13 158 0x87601058201b304e3028e02b2019048028d03193e020c1400080e0108008103000a250101e50200064f01e4040200002602a903f62501d60d6c240a1b0a13000b0101052c01cf0401000000003c05c474018e4903965b0708000015000f3b0101b5020000040301b404020000394c0f19331b1201f030010a19000715015930028e25019f01fe236e0800000000100005040104030903000c0101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block161 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],367,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 250 0x5180180040303000802800106f304010400056d010301000601850105d30200061301d2040203000801f30105d50200054b0105d40402000001eb4d018902d21127028d3b203e227c04010e19000701b601090004ea57637102e860400830090a0f0006010110019001fb010005080104fa02000629015a05f2018f01bc03a96b765921010a0f00056f01072901df0100062901de04020300066c0102956002c73e04ae2c01a101080d000b3a0103b70200060d01b60402000003ad020800052c01ac0402000002e61b58019b03e001e41e02c45a1801a84818010e1a000b01010c0a0100000403038b04010000040300800e00070101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block162 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block160 (.cons fangNineOnceNoAnchor1component_07Block159 (.cons fangNineOnceNoAnchor1component_07Block158 (.nil))))
      16 144 0x40300000403058b0800063b010106008104000529019101000608019004020300051c010301a1146f0ad7606f11010800000e000d16010487040104000c3801070e01f904010000040300000900053101d304010000751402c101e062029a04215f02810a140007230109010005010108130103ad020000040303ac04020b00070101000403029f0401000000000b00
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block163 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block156 (.cons fangNineOnceNoAnchor1component_07Block155 (.cons fangNineOnceNoAnchor1component_07Block153 (.cons fangNineOnceNoAnchor1component_07Block152 (.nil)))))
      17 172 0x80201040302000c01960108cf0404ad020100040304a704030e0006590104030200064701069d040104000511010300800300073301ed0100060801ec040200060701ff0100060f01fe04020300051501eb020200051001ea0100082d01071001cd04010300051d0180010006230104970401000003fb020900051601fa040200000403000000000b000a1a0103e704010400080e01028304010400070101000403019d0401000000000b00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block164 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],317,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 173 0x40302825b05ec732903f001a201f808100005018a010a0e01058b02000501aa01083501fb04010300056c010c6801c1020200051a01c00402000001ff1502c201da0184060201081200074901083d0108630103f10200060d01f004020000039b0200000403039a0402000002e50192028c12431a01ad0101a5010a2200082001081e01ef04010000039925095b032e1103ba081000050801090100050b01040302db04010600070101000100
      (by decide) ⟨158, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block165 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],317,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 190 0x80a010c240123bb04029a571103a35d0183140202010a110005270111dd040304000a01960102c6af042102e8731e120201f02a0601c0035e0c050100040301a39704030000019b01f803d0018602927a1041082e000758011fd1020300050c01d004020300084e011fbf0200063a011ecd02000511011ecc04020400062b0119c1020000040319c0040ce50c00052e010ce004040000040300800a0006140114c1040104000d01010004030be30405f5020100040305f1040300001300
      (by decide) ⟨158, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block166 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block163 (.cons fangNineOnceNoAnchor1component_07Block162 (.cons fangNineOnceNoAnchor1component_07Block161 (.nil))))
      18 200 0x66401073801085301080004030805000928010283c30204000501ac0183c2040181eb06000601aa0181e1040404000851010e6d01239f0411db0500056d0111cf04030400062301062901000010c9040005080110c8020006340104030200063001051301e7040103000520018000000aef0500050d010aee0402000009ad080005080109ac040200000600061c010a180108c50404a3050005180104a204030000060008160102ef0401bf020100040301b704030e00060c01040301a7040106000b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block167 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 147 0xc18010080020006100153e7040104000c62013ae9041db70500050185011db4040300000403040300800c000844010ffd0401000001e11c018504018e036a2108000000069c06018c0501cd212d43200008120103ee029158307f114001080b000b0101060a0109a90200060a01040308b1040106000d010100068d0200000403068c04038d02010004030386040400001800
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block168 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],53,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block167 (.cons fangNineOnceNoAnchor1component_07Block166 (.cons fangNineOnceNoAnchor1component_07Block165 (.cons fangNineOnceNoAnchor1component_07Block164 (.nil)))))
      18 165 0x80c01040302000a790125cb0412eb050005790112e50403040005018401b204b1485002dc0282726018010a0e00094a0109af020005080109ae04030005150108190108c70401000007ed020900050c01ec04020300081f0107a304010000068f0800052f01068e0402000000000800081801040305e10402f50700051d0102f004030400081d0102bd020000040302bc0401a30201000403019e04041500070101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block169 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block113 (.cons fangNineOnceNoAnchor1component_07Block112 (.cons fangNineOnceNoAnchor1component_07Block111 (.cons fangNineOnceNoAnchor1component_07Block110 (.cons fangNineOnceNoAnchor1component_07Block109 (.nil))))))
      20 155 0x6210176ab0403bf01e9706e038a0501be02950388010a05010004033b9504031d000a2a010a8502000508010a8402000c4801098f0203000514018e0100063301040302000a4b0109830200060e0106270108b10401040006110106f1020300051601f0040203000840010a240106b70403a30201000403039b04030e00080e0102cb02000c0e0101b504010400080a01040302000b0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block170 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],65,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 261 0x2501f60194018a4503093d02d2184801910c00000001f8105f241b75300c45019f019030604830191000000001d73902a201c21001c63601ae0c3a000513014102ba01fe3503b6028826028c060e000545013201a5742c2b4803ad3010018001800f000556010574019f0e6003ba0d028f18050800000d000d5101052203ca018b6b05f701c578040d0005110106b512038575226c0101c77c010a00000001a808610101ca01fc1801903c3d17010c0000006c030189098701ab141302c508000034000b1a0101070081000000070005040104030903000a01010049020a02835a360181018f103007183d050c0547020d29029a60091302c83c10010a0543020500002900
      (by decide) ⟨32, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block171 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 226 0x1b61b2c08096b01ad018b040c0005110103ed110401cc04662803a40c0c000501b1015d1c01dc01c401917f1603080000005501f202800c341b1f07080000002c01e401c05502019306010829000d69017d01cb01b05c34032603be01950d0a000000018701b1029f117c01db24246b2548010c000000018d03984202e46a2c0401080000006e02ae38083e04d8361e210441000c1a014601cd15039c7602c23602eb45370a000011000b2d01018902a337058701a2631d4612010a00000042069f01df4729039a7e01d803af020a22000a010105040104030903000a0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block172 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],59,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 213 0x4f01846901992628010808000000416d70173a0b4a021600055e019b0185395b14015201080000001121600778018f3106421206010c1b00053f013b018811491a18190809000d6a01040301070081000008000606010403090004030900019101e75a01a801ab6e02d92508000000018c01d501d201b401904e324d7d27000512017b1a01a501aa721e02ff02830c0d000534014002e2152102e31a01a22001841807020c1100113401018d018502dc4903e239101202010a00000001c003bd02850301884c02f7029b6c370a23001a0101000100
      (by decide) ⟨29, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block173 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block170 (.nil))
      16 224 0xa01dc0106cd5605019f01d301bb01a2132237362412010e000000028207029704b8063f01bf018d276c2427000514016c1a01e902d704923663080101d50e00063201233d77019c028d0c4603a1540b01010c100005019101081a012e018e3334058504de03e26c03ac0103010c12000d3d010296028b05e83901ff05cc520613020a00000004fe02e2028601e16802d301854703ca1d0a2500070b010108008104000901010b3e0141021170028e100f113f02080502000004030403040309000403091b000918010403010600810403040308000403080f000a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block174 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 168 0x19d02000976019b05c001f403d108018a7b01ab48490a10000854019702415b048f4701a006ab2413080502001100064b018f01000615018e040200050d01040309000000018b0800060d018a04020004000e4d010e5f010191020104000b24018d0201db3c2f03bc24081006019648246c3c0d0e05018b0203001a000504010403080001850207000514018404020000010800810900080e0104030181040106000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block175 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,2,false⟩,⟨43,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 220 0x5e02d806c301ac65010603b66c02be06010c120006770105010007019a01c3024803bc04eb3101c7049c0a03080501c10201f05068075401fd05cf6c775d04010c050425000a12010105008101bd0201000900050401040308000688019c02c45b12075a670f010a0013000614010107008100000600051501ad04010000040309000900052b01a9020000040301a80402000006a1028002a601e331061f028717796c02c50c0020000a250101a302010000018d02039d2d0396057201df02cf190805018b02030000010800812100080a01040302000b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block176 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,true⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 244 0x1af020804da02db460c2c029e482401d601020c0501ad0203001a000601ac01a902701f02b101dd2905c601d8480a1b0a0501a70203160006018b016c0d02ab01a4049e01960c01cc03a40d0a00000001855d04c3635002a0625e480a0e010c240005018501073a019d01000611019c010005110108008101990500065d01980402000001de8bad0101faf60ef10304008913000e6901019f0201c80d4511181a1501fb0c06060190483001901206011205021c000b0e019b0201000400050401040308000191020700050a019004020300061801018d04010000040309000000018902011000060801040302000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block177 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block174 (.nil))
      12 153 0x1850202dd01863404fa0b3c1213080f000c1e0101810201ac3a5301b501e9367c028a06010a0502000016000838017b02000004037a04020000770201e60f62394b01ac306108057102031c000b01011110010604010080040308000403080073026a4e018d2001b217060571021a781b5f45201c01a5080504000001d103ff203f01a5691b0191083300090c0171020103000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block178 : (⟨[⟨3,1,true⟩,⟨7,4,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 196 0x1d502018103f306bf190198241201a248246c24071c0101100501d302031e00060a0101cd020100000403080004030000010800811200095701bb040100003201ba02d403db02f92502b9018306010a1600063101083301b50100053301ab06dd01e002220f01ed4824120c060190482424484203020101161b00070a01090100073f01040301ab0401000001070081019302010000018f020100000000069cb3c4c5078fddb2d107c9b2a9d7088387a0dd0412a0dc30f3030300893800150101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block179 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 307 0x121204c203f704065a06727e30010c00000003d504d15f02f909019d01c8550800002200065601080081000001bf020109000a1e0101b90202d66101d545028c5a0601c060010a0502001500050401040308000588019102ad06028e01b201b40291019f010a17000933010901a501ab020200053001aa0402030005019601c6357b5101e52f0666191718600c0d0e1000070e01076a010a5201a5040100003925246f038e01e101a201ae01d8190a00000002ee123101de018020100804044020100b25100e010101140000006302d966039d01831e01830d30610a42000d44010403019d0401000004030403090004030900010700810403091900051e0101890202fa10671801b804442010022e1008090e05018302031900130101002ecadbd1990137d78df806d0b70304008900001400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block180 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨43,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 298 0x2602eb05a53c0c01d8246c3903010a01010e000000140496411b02e501c00e12204040010c250009019e01068f01ac50018f01b9018b01b104080f000e01ed01c50401000001e903c7663902e5029801a811000501e80101a9038c02bf5c02be4620010c000801d8011004bc038504b85524060601bd03603001e40a01021016000b019b0101bf020300055601be040200002418161d02f505d00282019024010a00000001e401cb01cd02ad03d0780504082500052101000000000ac701866030230106060401bc6030507924020101121a00070a010901000a4401b304010300073a01990401000006e105c50b5502e201d801352d0a0a00000009b303817107040602a001c05a0303010c28000f200104030193040100000403040308000403081100160101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block181 : (⟨[⟨3,1,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨43,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 147 0x5060109018a01090100064b01dd0100060d01dc0100055e01d50100063e01d40100053e0101861705c44e04d2243102a53601fc1101010e00000033058d02db04bc02a04e5a48240d0a00000004032a0006420101c70200061301c601000624010900000001a70600061101a6040200000108008101a10b0005080101a00402000500070601040304030805001c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block182 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨43,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block180 (.nil))
      18 348 0x1f502321a078a01c101d7556b26080501f10203f868048f01a803db019a4f6c1821000b2d01eb0202ae04e82e06c301ba23190d080501e90202c304c12602de018a01cc01cc0f090d0a050400270006029b01d50100061101d40402030006440101cd0200064601cc040200004d03b701b801aa2e01e406982d0f0d140005018801c0018d5c6430181008223e30180b551006010212001500063601053801070081000001c10700063201c0040200052a0103c102d802d01b05c00401e03c441e02010c1200063e01054e01073801a3020000040301a204020000016e0998018d039e1202e83c0c190005110118028903c86a33497c01ec20010a00000004031300073b019d0100065a01054e01080081030006150113af9fafab011b88e53bc6030400890f000f010107330101e10203bc6403ed02db0101a75425080501df020315000a0e0101d902010005000504010403080300060101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block183 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block182 (.cons fangNineOnceNoAnchor1component_07Block181 (.nil)))
      14 142 0x6060104030403080012028c02b905a0029c01a303881504010a000000019803a901de018e05b06002f40d080000002c00061f0106580101ef0200060801ee04020300050a010500810300070a01e5040100000500050e01d504010000010500810000040301b104010000040344dd83a92e80b08545eb96a317a3dce10450c9098a030300892e00190101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block184 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,true⟩,⟨43,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 335 0x801b30102a504010400065b0101b77801cb02b003b601aa039601029f4801a4280b020e1700070187013905900603a5068605a2335208070a0f000639010400810300062c0102950213059e1e03a30183018f03f301c618010a05028f020300000403081e0005040104030903000a5e01f70100065e01f604020000039e03d41d5a02cc02d61c5a30190a0000001904c601e101df01a41e34018a01c0300190010c2b00050601060189012801e902b002ae028a03a503c1300c050a00000014000c670101ed0200060801ec04020000040301070081000001df0201000001b90201e33a3a02f7049601b630503f020a0502000024e399011b9105a2030400891793cdc0871dd5aab4eb11e6b3868d05f7bbd7af0401bdf80df80303008953000c0e01040302000b01010003faa792c7048f818c8b0499ae88ed04a3db85cf0402b5eff401b0f40303008900002300
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block185 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,true⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block184 (.nil))
      12 185 0x5060108590105e1079a02c902e002bd0901ab0b020f00065e0100000104008106000768019b040103000515010400810000028f0208000553018e040200066401fc019c008205000d018101070601040304030800059026019903da1d2b6c03b001d8010a0017000b1e01051801084801040302810401000004030900010800810000000001f7020000040301f6040200001bd6faf3f338d69fb9874795f1dbd155d5c3fe9b0423ec05d003030089040340000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block186 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block183 (.cons fangNineOnceNoAnchor1component_07Block179 (.cons fangNineOnceNoAnchor1component_07Block178 (.cons fangNineOnceNoAnchor1component_07Block185 (.nil)))))
      17 229 0x1de95e95f9ea1019ed0ef01de83bd041fe705810303008918000a0601080100073901052901d7040100003602c1019903a703804e581b11000675010000010400810000000002c50c0005080102c4040300056d01040302000c7d0110ac8ddb010ad7dc20ec030400890e0006630101c70205e74302ef051c2411010c019648246c3610010101120501c502031e000a0e0101bf02010005000504010403080300063201af010005320108008101ab0500062e01aa040200007b534e0ae2191803a901980811000b0101050d01a104010000018d0200000403018c040210001b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block187 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 196 0x1e90209813101dd0783018e1b6501080501e502031500050e01060a01df0202000501a101080001cb0400062601ca040200001b4a4f02db41295703a901d8250a1300063b01080081000001c50700060d01c40402000001b90700062801b80402000013093f4905c201b41201d1190190246c018f020e1900073601019d0203000535019c040200002a028701c3039a1f0c02a16b6c6c24010c00000001c206a8028601ba1d03ab060126000c1801040301970401000004030403080d001a0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block188 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 225 0x1d9023301d84a03c70c1401b819771818605f020e050217000a0e0101cf0201000500050401040308007b2d02fc019d0204900f0978230d2a06010e16000671010800810300056901bd0100056901b702095f43019201ab01f0500c34010a0501b5023a744f0380028020130746010a0501b30205000003a51f78028d02dc018d1b01cc0c3600071f010900000001ad020100006f03e2018702c401be01aa785f01010a00000004031f000730019502010000018f0268331002e54a01ae434508010a05021700170101000185efae92bf0116f6d8c804a0b70304008900001500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block189 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 208 0x40317e7f4810102ad9e0fb50304008910000e01a80101f30200061701f204020007700101070081000001e90800060d01e80402000001d9070005540101d8040200005c01dc02fe029704df264803ec5402a10a0000001b5104d103f301fb05048001bf41010a2a0005060100000200051f0105460101b30203b001f57702c702b30301da2f01010a0502000004030900000001ad020502ba049a029f038b25720610090a0501a70203003500070601040304030805001c01010008b0e2bfcb0165998f658c03040089000000001400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block190 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 234 0x403040304030600050a01af040103000601bd01039104010000040308000e01c80109d1fda50104b396158a0a000801c9011197e6df0116ab0499030400890c9dc6a70102fbe811a717000501aa0109060104030800040309070005380102a1020300055d01a00402000002e2340604058b50069a018f01010a00000002f301ba01cf1903c7019b018505853b3010012a0008180108982f7d381b02ad01a65a0280542b020c1100090d010107008104000a2101040302930401000002eda09f0125aa05de030400890403170006010106150106ddeebdb9017fcc9971c2030400890f00050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block191 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 337 0x4032df097012b8405e903040c000502d5010307d3bffb010288ac0eb80b00061001168ebfdd010ebab9269b03040c0008580109ec97b50197bae103a487e705b0d4ed0401b2a40b15000701df01078a96c30289939707f8f3c10de8d3eb0449b407ce0303008978acfef304feaed6871b8d9187d10984b0ad9b0409dffc1fb032000701a7010b0601080100052c01048403901202e11804805709105020210c11000d01010517019d04010300061701061b0103010006290103820403000521010403010700810600060101051101d704010000010700810283020000040302820402000001ad82c90131d50790030400890b829f9ef725beb9effb1ec7bfb6fd17d0c4fdff0402dbd612ee030300894100100101063701048e9ba4e701a6ce8bab04a8cca7cd02f4e5daef043bf2914de303030089000004b7c8c0890103a39ef801cde3030400893100050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block192 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block190 (.cons fangNineOnceNoAnchor1component_07Block189 (.cons fangNineOnceNoAnchor1component_07Block188 (.cons fangNineOnceNoAnchor1component_07Block187 (.cons fangNineOnceNoAnchor1component_07Block191 (.nil))))))
      20 396 0x40304037b88ab014bf807fb0304008910000a018601019180a6c5098f9e9130aae29757c6a69d0436a106c5030300891a00086401000012e3d9f10598e9ed15fcf69b0f97be990402cda7109b1800063a0117b7c2e702e3edab07e7ebcd0cebe9ef0401899f0ab40303008932b1b589d713e7a0b4db29ad88f59d3ef2f1b5df04129d952af40303008938000801010701fb010701f5011c02d60194038f01a907e95901d86c250a00000001081600077001d301000501ce0101d20402000001cb0201ac01f7660402ee04d201823f080501c70201cd3d49028e028603c801e301912900057601c502050000254705d8019502b34a01fc1202b201d80a1a01b4018f01011000000001ee03d47f02b9018101b503b64908000000010600813700051d01c602f8053801e501bb019901c801fc2424010c130009540101bf02010400071d01a1022b03a95b01fd04c9028a081c0c010a05019d0203000001080081019b0201b402e202f3180c06061901881f01901818605e010101120502000004030403084000240101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block193 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨97,2,true⟩],131,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 118 0x403000001d50203db03af01c5600c02c42325405048180b020e0501d30203000001bb02010000010800812b00052c01ab024e05af12590401ab661c2c010a0502110009010111390101990202ce273e02e301a4720a4749010a05021300050101070a010606010403090004030907000c0101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block194 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨97,2,true⟩],131,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 216 0x734018004030000058507000508010584040200000600051f010801ae018d01000608018c0100061f01061d010a60010381020005080103800200061901040304030400074701b3010005080102b204020000040314019a038607e702aa5002b301a05b130a1900061401bd06d9019a028f03d503894a25080e0006550106008103000a400102810201e5028c3e02f402c27305d01c08250a050200000000264c01c2058b02da029f0c3912010a280006010105040104030903001001010001e302019e01b11863734109305f020a0501df020300001800
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block195 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block194 (.cons fangNineOnceNoAnchor1component_07Block193 (.nil)))
      15 180 0x403008004000501ba0107240104030200091001cd0401030007010105620102a9040300050e01040100062701f9010006018801000001e90201f401e10389068f15240101fb2401910a0501e502031b00054501d7024c01cf029901a251048002a02424010a0502000002ab12029b038701bc6f01b301903f0a0a0000000403092d00110101071c01c1020503cc260606600729184830010c0501bf020315000501010001830201000600050401040308000400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block196 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 195 0x1060081000002a90800066b01a80100086b013401d9136502c96703ef2d48101401d701010e0000000a02d401b3018c15058904e001a0205c04010c29000a019401c30503ee06fb03a969019f02bf080000001100093c010d3a0102810200050801028004020400061d01039e06ec018e01e904b301b00183250810000506010610010901000b0101053701dd040100000e0901e802c901a801e5019001910800000001dc6c416104847709010822000c01010001c7020000040301c6040200000e00
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block197 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],229,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 251 0x5cc05cf3a280b03824b0390180d0005140101c205ae0597059502c2346f018f240d1000065901052f0105008103000501c001af010005080103ae040300056d0104030106008106000b01c501f504010000040301b802ef01ac029a0e02a06301be08000000480202ad03e203ea03942c1e022600090187014b01e004dc5b03eb018c7c0401c01c04018020010e1500116b0102df020300056801de04020000048b3201fd03d34e5e05b701081200055001090003d70382019a0202e302e81003940c110005280131150f06f13c0d01b75b451808010c0f0007160103029402c33201ee4e02b87248010a0f0012010100040302b7040100000900
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block198 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],229,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 199 0x6120106180107bd04010400062d01040302000c510105c90200075101800403000004d90700060801d80100061901040300800400075f01ef0100063601ee01000636011d04d66504a63b400402f0100c000b3701051301d90401000004030700052901c90100062901c8040200052101674501aa09c26302e81701b50c010a0f000c44019d01000644019c0402000005af1073391701ca23018108110005160101de4f018a6002b9670401f0503010010c110014010100038902000004030388040200000e00
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block199 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block198 (.cons fangNineOnceNoAnchor1component_07Block197 (.nil)))
      13 138 0x85d0102a1020300054201a004020000028203dd02fa2967034a01884b4848010c160005140136068a01c3467601d60201d206010a0f0006340108008103000e6101028504010005000f3f010e330101fb020300053801fa040200003301d802860c6c30181e2a0629020c000000170006060104030900040309070010010100040301e5040100000900
      (by decide) ⟨73, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block200 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,1,false⟩,⟨89,1,false⟩],279,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 171 0x403040301b601f93243055a039c06bc01c6364207150006180103e402f505ed02ea2101934601fc241d07110008019001103001db0401000002dd01c8028341039201d801971d6c4848010c00001a00062801080101082001c5040100000bf701ab676c01ab01b52b01081200050801090100051d01040302a50401000003bf02019203bf02d57b18360190010a1800051501029e17180b02a03002d00b3d1701010c10000e0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block201 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],279,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block200 (.nil))
      11 173 0x403040344028702a45d04ac1201c503e030306001c10c17000601010666018901000508010488040300053a01029b05cd54233f015501c503e6010a0f0007450103e101e52c01fc071801a50280400e00105301bb0100062a01ba0100052a01bd01c501a401c5029608c101dc44240d100006270104030200052901af0100062901ae0402000001af1701db5403ed5301e01808010a14000c0101000399020000040303980402000000001000
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block202 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],279,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 260 0x240500065e0124d60403d802ff02ab3148712b60182a1e4818010e050100040312ab04041e00081f010403008004000878010ddb02000508010dda0402040006018f0100800200087b010e9b0200067b0100000cd70400055a010cd60402000004200180039c01427e4010080860401030380603121b00061301b906b5019f3e7204352710010a0d000516010502058703a703960c01b0102020200110001042010ba902000560010ba8040204000c2d010ac50401000004030403038703e201c33a01db0b02831a107020210c1c000b0101070a01cf0100060a0104030883040106000d010100078f0200000403078e0403c9020100040303c7040400001800
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block203 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],147,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block199 (.cons fangNineOnceNoAnchor1component_07Block196 (.nil)))
      11 160 0x4887326038a01f902a46b01ae2a010a00000003eb02946c662a240801c4600c24317a152c030101122900093f012d04a601f702ca362e740269020d00064e010107008104000b2801c1040100007c6703ab02c10a2602dc24018f320a1400050e010c4001040301af04010000182e311b5102a0018b0530610a1500050f0139520481213e47180209000610017702b5472b01ad0c0c01080b00140101000100
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block204 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block203 (.cons fangNineOnceNoAnchor1component_07Block202 (.cons fangNineOnceNoAnchor1component_07Block201 (.nil))))
      13 149 0x403040304000637010835010c930406930201000403068904030e00071901800100061501069902000508010698040300061d01054601051301f10401000004030080000004d90d00060d01d80402000004c90700061701c80402030006010106140104af020005140104ae040299020307000501010002970300050f010296040200000000019302000004030192040200001500
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block205 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨83,2,true⟩],169,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 154 0x602010c01ab01050801ef0100067001040302a7035205f605ae01ae01ec10240d0a1200124501b90401000003b801d906851d02e70283120c35614824246c1213101b000518012402d304993901bf6301d6039e0c039224010c13000501010c3b01038b020007250100000002db020600051201da0402000004030908000a1601c70401000004030080090009010100040302a5040100000900
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block206 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨83,2,true⟩],169,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block205 (.nil))
      12 129 0x40301050081000002d3020b00053e01d2040200002703d8053203bb05bd019003b04e01cc06010c18000516015d01e01301fc07ef02ad02a501c45c010a0000000015000b43010297040300072701050d01f30401000001ed020000040301ec0402000001080081000001d302011c001510010504010403090300100101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block207 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block206 (.nil))
      16 176 0x4030080040009540133ab020005080133aa0200065a01040300800400087801099f0401000004030b02cf01b303bc03aa01ca04fc028a30010a001b000561019a04d704f701e402bb03d3540a02010a0011000e3701059902000508010598040300050901000003d70400060d01d604020000039702000004030396040210000d010100040302f904010000000001a902713f21183b2a06300190223e010c0501a70203002200050401040308000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block208 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 158 0x40304030400071201fb01000612010610010515019d0401000004030700063f01039102000508010390040300050901000002c10400066d01c0040200000801b301fc6b01d83c020b080000001f1701bb028402c9107f02082000073201105d02c402c824737801a701010a0e000511016502f0049d2a361c01960d080c00050c0101070081040309070012010100029302000004030292040200000e00
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block209 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,2,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],339,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 256 0x4030200051b018004030300065001068f0200050801068e040204000501c9010300000300054f01cb01000501c1019b03a672039c0404560b5f2001a0010c10000701a301090001ce2e02e30685028501a8039028140c08010c15001501b90105b3020000040305b20402000004e803cf06062c0f0d4901dd01c60c1c000771011d018e01a8089d0101b30601bd09603001c0121f0e15000515011703e404ae03ab21090602d001ed040f0006170102951301b30199028f018c01d6029630310a1200164201df040100000193019f05985030192a7d40760a010c15000515012401853040029502ef3c01c42001a10a100014010100040304a9040100000900
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block210 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],339,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block209 (.nil))
      12 157 0x4031e03bb02b402a25c790288230d0f00071401028a02900505cc019b483b3d600d00070189010106008100000007000c4a01e304010000010700810900051101b904010004000615019d01000615019c0402000400093101039b0203000516019a0402000004030700071a0107160103810401000004030800080c010000000300050401040309000f04d9671f584503240c010a1000140101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block211 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],183,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block208 (.nil))
      12 129 0x7b02c701c45201bb3001f703bb12010a0011000671010901000f4e01028902000508010288040300054801040309000403090002b10193029d76713601850d01010a1700051c011604c34c02951001b601ad02b3471306010c1200051f01060101081d0101e9020300050a01e8040200000000040301cb04010d00070101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block212 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],455,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 246 0x612010f870407c7050005420107c30403040006018e010601bf01099102000508010990040300060701e1020200051201e0040200000006000b01c10107bb0403df020100040303dd04030e0005018b0186028501a202c001de20101001817f01c020206c14601c0202011400000041029806b501f8029502c94217010c0c010c3000071e0101060081040008470105a50401040005110103090200083301d90100060d01d804020000049f0200000403049e040200007703990b7401b901d75001081e00050a010b2401f3040100006e02d33303aa1201ca01a709246c6c1212010e1800090f01040303eb04010600090101000100
      (by decide) ⟨227, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block213 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block211 (.cons fangNineOnceNoAnchor1component_07Block210 (.cons fangNineOnceNoAnchor1component_07Block212 (.nil))))
      17 242 0x4000801c50128930200050801289204020000060006580106140119b302001201be01149d040a9105000501be010a8e040304000a01a60103c704100180039901ae06035d1010010a050100040301e31800086401055a0180040303000629010cd502000508010cd40200083f0102fd02f02f01ee059c01d00402b001a8090a12000945010b8102000508010b800402040008230109f5020005080109f4040300054301090e01f5040100000403070006140107a9040104000601010a270106e90403b7020100040303b404030000000002d3020000040302d204021d0007010100040301b70461020200000b00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block214 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],227,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 188 0x40302000614010385040104000555010c2601eb04010300071c01c304010004001301b701057f01b104010000000005a9028d02923248028c153f1e04a818010c19000f780101fb336a617c062a01d801b4081c010c1000052c0103b62b038b01c819021901af2b6c36028b02020e00000003b001850801c601aa090103e060010a27000601010d3f01028102000004030280040200000302bc123c191901ee010818000801010504010606010403090004030907000c0101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block215 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,2,false⟩,⟨73,1,false⟩],519,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 179 0x403098d040100000403049504db7110372602eb0701f02c041b00096001093201f10100063201f00402000001ef3e02f102f002803f0120100c040180402020700e03121d000d490107bf0200056a0107be0402000004cb04de2702a618019c02ea7c302a06010c180007270102ca01c8375a0e3203c86030181201c6603001f00110000018000d1f01040306b7040100001204a10e11211f423f0812000c01010005cb020000040305ca040200000e00
      (by decide) ⟨259, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block216 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],519,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block215 (.nil))
      12 259 0xa42011f870200052d011f860401bf02a301e7049201b96b3834180d12000670010fc3040404000501df0103040300001581070005080115800200081701062b0112bd020005080112bc04030005270100800200060a010d91040100000600051501c701000c01ab010a830200057b010a82047a177d022d04a30192147a010a050100040305810404000003fd05de01b003d401273801082800050101090c01ed0100066101053a01d10401000003b60d01fb7c40041b6540010a1200061b01dd57029c02d03801bd2b01be560d0a0010000a3001059302000511010592040200000600050f01fd020200050a01fc040200000000040304bd04010d00090101000100
      (by decide) ⟨259, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block217 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],227,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block214 (.cons fangNineOnceNoAnchor1component_07Block216 (.nil)))
      12 263 0x81f0101c291030005380101c2900461910600051e016188040404001002810141dd0420f3050005190120ee04030400054501870100062501860402870201000403028304040d0008130108a3020005080108a2040204000601ad01000006890400050801068804020400062201071201cd01000612010a01960105a704010400052401800000048d020600056d018c0100054f0106008103f10500061301f00100061301052b01df0100062b01de04020005230109002d01c401fc1b03a17e04b8020c010a11000b3301039b0200000403039a0402000001f474037804040f01b12c0450122e010e1e0007160104030903000b0101060c01040302fd04010600050101000100
      (by decide) ⟨113, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block218 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block217 (.nil))
      16 231 0x2001201c30102fcaf0401bea707000501c10101be9704030000070006170111b3020005080111b2020006590100800403008006000639010c990200053e010c9804020000029c02aa1c4f028902f803d801ec04090a1700064701ee02bc02e602a26c7b01c71818010a0f000b280109ef0200060801ee040200052c010900048c01db0190720a34445d080e000d0101050d01ff0401000007f90700052f0107f8040204000f010100040306d70403af020100040303ab04030000000001e3020000040301e2040d377701a01008040440051b101013072710050100040371040400003b00
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block219 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],247,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 130 0x52801cb04010000063b3d019c02b5029a3801f030010a1400050e01000001080081060008120103a504010400052d010a3301f104010300085001012a06a61e410102c001a0084c0c010c0000000014000f4701051d01d90401000400112701029d0200050801029c04020000040308000b0c0105040104030903000c0101000100
      (by decide) ⟨123, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block220 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,2,false⟩,⟨71,1,false⟩],647,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 134 0x40300800403040308000814010ce3040104000544018001000a4c010be50200054c01e801ce01a902fb048e02ce01f52e020f00091901040302fc03be01db5b6102fe03da3c30010a1200071401143a0109bd0401000001b20b44365b01ef02c02020010a14000511012401eb5a02f2556b02bc05080c0012010100040307d5040100000900
      (by decide) ⟨323, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block221 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],247,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block220 (.nil))
      15 252 0x10008620180010008310101b8a9045c9906000530015c9404030400060a0126a90401040006120115db04010005000d700113c70409eb05000501d50109e30403000001cc03bf6104f502a001a8272c25010a1600070a010a3f0108a30200063f0107ed020005410107ec040200004d028905c53b1309640c043020010c15000516010001000504010403090300090101051101ed0100084e0106c9020005540106c80402000001990a5203e002804020100852363709200180180801120000001101b8187f01aa05be2502850190250a3000090101051701e3040103000b0101000587020000040305860402cb020100040302c3040400001800
      (by decide) ⟨123, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block222 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],247,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block221 (.cons fangNineOnceNoAnchor1component_07Block219 (.nil)))
      15 227 0xded02000508010dec0200061501063f0107db020300051201da01000661010a01ad01079304018b696002cf44043a019e0927184848010e050100040303c904031e00053501800100065101059304010000058102aa02932d7f059051211200075201060081000004e50700061301e4040200050b01051e01c90100050d0104c80402000003fd0800065d01fc0100065d01055101e90401000002952a019201ed42018a01c82f08130005130101e601c44d1f01a530501c24010a0e00091101040309000108008108000c010106110103bf020000040303be04020b00050101000100
      (by decide) ⟨123, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block223 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block218 (.cons fangNineOnceNoAnchor1component_07Block213 (.cons fangNineOnceNoAnchor1component_07Block207 (.cons fangNineOnceNoAnchor1component_07Block204 (.cons fangNineOnceNoAnchor1component_07Block195 (.cons fangNineOnceNoAnchor1component_07Block192 (.cons fangNineOnceNoAnchor1component_07Block186 (.cons fangNineOnceNoAnchor1component_07Block177 (.cons fangNineOnceNoAnchor1component_07Block176 (.cons fangNineOnceNoAnchor1component_07Block175 (.nil)))))))))))
      24 127 0x5060105760108007104ef03bd02ec02be03d8018001e43d5306010c0000002102ae02ff049729029c018801f103eb010a2b00052e01052801f301a801da0a74018902c40601a26c01d801a30c000000010400811b0008120100000200050e01bf04010000010700810000040301b904010000040304031700290101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_07Block224 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block223 (.cons fangNineOnceNoAnchor1component_07Block222 (.nil)))
      18 184 0x403040300800600071201040308000403080008000a5a0171d70438f3050005250138eb040304000625010403008004000638011e830200051d011e82040f8b05000561010f8104040400052b0180000013bb0500052b0113ba04020400070e01ab040103000601010513018b0401000005000646010d9702000519010d960402000006000c350109f5020000040309f40405810c0005150104fa04040400061401040301f7047f02010004037b04030e000b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block225 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],53,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block173 (.cons fangNineOnceNoAnchor1component_07Block172 (.cons fangNineOnceNoAnchor1component_07Block171 (.nil))))
      17 140 0x2c31e018a5f048429460308000000094c2404a105b0028a02b10d061c000514010fca03d201be0f04bf01ef02b85e03010a1100052b010c4c01567b08a7059b039d01d8019b074b2124130c00001400071001180e01010700810005000504010403090300090101060f015502000004035404020900050101000403490405000507013b0201000000000700
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block226 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 174 0x4d0f0198140d01cf301851400a0000001502ca0402da12380c01080000000286018e019c4a018e0206290012010105040104030900562701da0602f12401900c02bf01ad6c02f802010e0000000d01f401cd01bc02c21005e16576010a0000001a01bd2402970184019c019d05c4080000000403430006280102a803de0702a801d77b150e01040a000000019c42032f01ce02b20201c008f40d0a2200180101004f02000004034e040200000c00
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block227 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 290 0x7f01962f01dd02e34b2a03830ba01002010c00000003b801c9048e02ff06c801546b010124000c02830103b2039d02f26c2403f801a33e636c01d83536376c340102121900092601010702000820017f0201000040038905ab0c1101b107bb02a40813001101c1017701000501c70176040200000e530e03c403c8300b019e08000000773a01fb4703ea2a0601d81f00063e017e04a803d902cc04ca3d1c5f01010e000e4f014202621073028b018d190800000003cf05018201d701ad039301de42161d000523012c06d1176203cb084802e503010a00000001ee36720195019c04b4780c0a030a2000070101071d01a2039502ea01d801df2801852402c2030a00000004031600060a010108008104000f01010069020000040368040200000c00
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block228 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block227 (.nil))
      15 187 0x1845403a62e02ba226b34530d0a0e00060c01111f012a02920180393c73099d370800000e0011019f0102b8018506ca01a33602fb060c000718016405ac01bc08977701ee1536330102010c11001001010b5a01610401000003ef543e018b18018f7b3a01a81200050f0128770f52794302d518180a000510013030018e4e694504f01503010a0d000b2c011706019a03e703ac04ea049e018b69040a110008010105040104030903000a01010059020000040358040200000c00
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block229 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block225 (.cons fangNineOnceNoAnchor1component_07Block224 (.nil)))
      17 127 0xa1d0106330101b9b90300053e0101b9b8040205000c5e015fcd042fe90500055e012fe60403000004030080040300800e00083e0112cf040100000bab0800061101aa04020300061b010b9102000004030b9004020b00061601089f04010000000008000c1c01040306ad04039902010004030396040310000b0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block230 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block169 (.cons fangNineOnceNoAnchor1component_07Block168 (.cons fangNineOnceNoAnchor1component_07Block116 (.cons fangNineOnceNoAnchor1component_07Block115 (.nil)))))
      17 139 0xf5601d3044d152e760201a602010c0000002b1a02de01944830157e13030a0000006a018a018a01af4a01f102df1002010a000000029c3d5101e502860d600108410007280103e401d75a1e0202a3147804050a0000001c6e6c061e01d87860103f417701010e210011300102944801c7540185340501b802a71e0a10000d0f0104030200110101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_07Block231 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_07Block230 (.cons fangNineOnceNoAnchor1component_07Block229 (.cons fangNineOnceNoAnchor1component_07Block228 (.cons fangNineOnceNoAnchor1component_07Block226 (.nil)))))
      16 119 0x140a152a02e828070208000000520297756801b512121800050e01018447201303f0710101080b000c2a01891a023475019f100602010a00000003f8018001b301d03a1b0e752d0a0a1e000b190101d0019a01853a3202b27e01d9080e001101010811014502000004034404020900070101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
end

theorem fangNineOnceNoAnchor1component_07_closed : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangNineOnceNoAnchor1component_07Block231

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  change rawFangClosedBelow [(3, 1, true), (7, 1, false), (13, 2, true), (17, 1, false), (23, 1, false), (29, 1, false)] 43 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangNineOnceNoAnchor1component_07_closed
