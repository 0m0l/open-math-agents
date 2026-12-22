import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
  private theorem rankEightThirdlatecomponent_107Block0 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 427 0x30350b1f545c9a901bb8ae303508007f8030300891500050382018f7600820400092301030081018b0203fa0c02f20caf02bc3402fa0610010a050218000502eb0180030307000181020202040444300f010e01010f1113101c303010080601010118050223000801010a029e010600000076e1859b5ee5f6e752e8afcd0331b08146cf030300891a000601fc01329083930101f0800de10a000602830125b5b9cb17acef9729f5b8dd0307e5f21c870303008927a3d2fb93169bb38dbf26f1b794d715e997a783268cffc7df1584dfda8b25dae3e1a314d2c3f3cf0c8eb3fce52decd7f1d10bdc9896a92dbabc8b950af7e0c9b12cd684be9d0ac5c4e2f52ca3e8d7e108cab9e2c92aa8ddd7b508989dfc8d29f6c1f0f907b3e6af9529928aa4810781cac8d928dfeebdc5209bdec6db0f93bed9871fe9c2e09f0ee1a2f2cb1f858b93a70dfceba5d31ed2efaceb0dcacfbf970586bfc8ad26e4e3bd9904d4a3e1f126b2c7d6dd1deeb7dff30ce697f29f04a287fbb527019490847aa80302008901e400062101030303030000030301c9d6f2a10117b1d830cd03030089000003031b00050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block1 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 740 0x4ccefe502ead8c504fbdb8f0301b0e40bf612000505c801b0d8ceab010492ae14d4030300890e000905bf010705bb013ec9b4e337ad8acf0197cecbc503478e07da1200081c017a7100827fd9f5039b88e904a8e0a30362c809891400061301030301fb82bbcb010ed0d927c80d00081b0157fcb98d0193b9f2e164af83cb032bf28d44c30303008917000604d1014ae9d0e90101d5ac0dad030300890000119fc7a311f5baf713a1a29f13f795f317a4d89717facbeb19a6b39319fca6e723aef9ff2484edd325b0d4fb2686c8cf29b48af32a89fec72bb5e5ef2c8bd9c312e9e4cd13bfd8a114ebbfc915c1b39d18eef5c119c4e9951af0d0bd1bc6c49124f997a925cf8afd26faf2a527d0e5f92afea89d2bd49bf12d8083992dd5f6ed15fe9fa116d492f517fffa9d18d5edf11c83b0951cd9a3e91e858b911edafee5288dd1fd28e3c5d12a8facf92ae5a0cd2e92e2f12ee8d6c53094bded30eab1c117c8bccb189eb09f19ca97c71aa08b9b1dcdcdbf1ea3c1931fcfa8bb20a59c8f29d7efa72aade2fb2bd9caa32cafbdf72fdd809b30b2f3ef31dedb9732b4ceeb1992d9f519e8cdc91b94b4f11beaa8c51f97eae91feddebd2199c5e521efb9b908cdc4c309a3b8970acf9fbf0ba59393259cfbdd25f2efb10cd0fabb4f06f7881b9d0302008918d4bef69519adf994891ae0edcff11bbaa7ede51ef9cb83a91fd385a19d2185f9dd8521dfb3faf9228c9189f322e5cba7e72498bfe3cf24f1fa81c328b19d9787298ad7b4fb2abdcbf0e32b97868ed70294f1ceef02eeabece304a1a0a8cb04fadac6bf08b9fddc830993b7f9f70ac6acb5df0b9fe6d3d30bccc3e2cd0ca5fe80c10dd8f2bca90eb2acda9d11f1cfefe112cb8a8dd513fdfec9bd14d7b8e7b1158495f6ab15ddd0949f1790c4d08717e9feedfb1896dbfcf518f0969ae9199cf3a9e3270183d6a976d90302008904a400060a01010702000a19013da7e6930131ce06c00303008901040081110007010105040103030603000a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block2 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 357 0x10d5b2a8bcbc9b13a5b4ffbfffe706b791d595aacd03059c01fe03030089030301032200055a01ad020103000536010208197d100125410601015e0312280b1830181405160000001219022d125901511a135b127c232204102a0005080107010008018f010712010701b701a302010000010600810000018f02112b24181627040c073f740b09050e050200007302041a061007181b150d3b2b040d0a02011005023600057c01040c080705018d080a1219531d2b1e040201120000000306063401130f022523010110017d0321064201140000002e000c019601670201030005010105040103030800018a3b0130161e07019f15241a0a3e0b0e0000000b090c160115030b0d0191018e020c27000d0a010107008104000845010489bc9104b6cbe504cd93cf0301e8970dc403030089018fc8c7a30105b8c617b821000618014db3f6c32ec9e3df4e8985d50322bbbd3aff0303008916000b0101050401030306000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block3 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block2 (.cons rankEightThirdlatecomponent_107Block1 (.cons rankEightThirdlatecomponent_107Block0 (.nil))))
      23 181 0x381ef8890ba8b10cfba86a59d970cd8e583b48bdd0307c202a4030300890303200006040106000200050101030702000761010384b082af010bf08022d00b0008770169027d06a7029901a1029a07ad03e0420602e848010c050200190007360102c23b02eb06d403c70b078503b046030a00000001e80702ef03fb350bac0c010821000a010105040103030703000520010f9d8db38117d6aa91a50ff2b8d0b70307aa909f02b3e8030300891b001b0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block4 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 910 0x65ea99d5011be104e8030300893095d09301bfeda3bf3ff9e1950353a408ac1f000974018476008201b3d0c302c498ef6c88a5036ad509b81400085701029abac6bd010feacf29940b0008290116f6f6c91e90da8d68e5d5af0302bfff10ad0303008944efe5fdf7012fbfef47a5210008068f01051701877700820fc5faa10101f9ed0eb90303008912000504f5018576008203cff3c2e519e88e9bf11fdafedec90fb5d4c8950af68bb791218ea6909d43d1e3b516dbecbcc119c2bb9fe9099d9189b50f9081cc8d25a89ca59920e8d3949510c3a8fde116b699c0b90690efaa8524bbdf8eab1496b4f7f71a89a5bacf09e3fba49b05a4b293971bbccceca321afbdaefb118a9398c713f0e1fbef03cbb7e5bb09bea8a8931fd6c3819f1b96f9f09b0af1cfd9e710e4c09cbf3f96868b1998acc6b708f382b0830ee5f2f2db24fe8dcbe720bec4bae310999aa4af168c8ae78705e6e0d0d308cdafb3fb1ee5ca8d8724d8bacfdf14b390b9ab0ff3c7a8a7268be281b305c18dd4cb1bd9a8add713c6d3a2bd03a1a98c89099499cee11facb4a7ed1aeceb96e90ac7c180b510bab1c38d1587acd902fbd690811993f0e98d1f86e1abe50ee1b795b10aa1ee84ad20ba88ddb926acf9a0911687cf89dd0df4f9fec3248d94d7cf03c2c0aae719dadb83f3159b91f2ef04f5e7dcbb0ae8d89f932180f2f89f18ee9ded8508c8f3d6d10ebbe499a924d3fef2b51cc1a9e79b0c9bffd0e70489aac5cd4f07bffd1caa0392000601d00110bcdf888b10c8f6e6c710e1a6a3bf10edbe81fb11aab4daa711b6ccb8e311cefbf5db11db93d49711e19fc3b511edb7a1f11285e6dee91291febda512cef595d112db8cf48d12f3bcb18512ffd48fc114aaa0ba8914b6b898c514cee7d5bd14daffb3f91597f68ca515a48deae115bcbda7d915c8d5869515cee0f5b315daf8d3ef15f3a890e715ffbfefa316bcb6c7cf16c8cea68b16e0fde38316ed95c1bf16f3a1b0dd16ffb98f991797e8cc9117a480aacd17aa8c99eb17b6a3f8a717bcafe7c527018ebfce7bbd030201cc000a01890103030000030301bf8e81910116bff831881100066c01030302000a7a0126d2cec50135d806e10303008904b0fcc589038ee3c0d5058d8daa9b03eaf4a5e70687f986b306c5aef4bf06e489ebc50282d3829102a1adf99760b9fddd05e0cbde970b01a18a0bdb030200890000018eeddb9d0103e39e14a4030300895e00050101050401030306000104008108000f0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block5 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 629 0x3030200061a01730201f52d08b80397019a0184020108050212000d520107790102d2d88f9f010df49125bd0b000801aa01750100083b0104ad1003e702cb5903bc05d501850602a01e2a48010e000018000e46010c4e0173020103000a3901060936220147020f020109060201241259230121030116000000001b0005040103030800000071020100000303000000100005040103030703000501010603d301138d82c0d714f095879315e1deaab10307f79ded02c09b17000803b20103037ecdc3bd0129dcb340f50c0006039e0167e0fefb06adfcabcf02d3fb81b766faacab06acaf86af04bfaeb1a365ad878b06abc8b3df02cf9391d76292bccb04bbad949302ceacbf8760c597ab06a6e0c3ff02ccdf99e75fdec4db079cba9bf505afb9c6e901d5b89cd1079bd3c9a505adeca1c903c0ebccbd079a86a48505ad85cef901d0d0acf10796ebd9c503bceaafad01cfe9daa107959eb4a505a89ddf9901ce9cb5810794b7e1d5059fb4d2a903b2b3fd9d078bced4e5059ecdffd903b0e6d7fd01c3e682f1059d80dab903b08085ad0786e6e5850599e68ff901bfe4e5e107868092b5059898ead903ab9895cd0784b2ed950597b2988904a0f1edc302b3f198b7068d8befff04a08b9af302b2a3f39745a39e8b049ebdf5d302b1bda0c70688a4809f049ba3ab9341a280fb0687bdadcf0499d685f302acd5b0e70685f088af0498efb3a303a2af88dd01b5aeb3d1058ec98b9903a1c8b68d01b3e18eb106f9fcbb85039ffb90ed01b2fabbe13cba919b0682d5bdef02a8d493d73bd3becb06f8af95e5058baec0d90494ee96934f1fb38838a8030200896080d6b9850117e5d9c704aad003030089039c00050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block6 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block5 (.nil))
      17 395 0x30301b9cac501dc81f901ed9dd3035dd808cc13000802f101019e7d00820500080e0101a10200071201800303070400050a01019502010000030308000a01010a02a00106000000799a9dad018594bc81018b91cbab0335b7bb49bb030300891c000601fc014ec293cf010299890ef20a000602820125ec98f509ba878112f88af30308b7f51d980303008921fbbce1dd10928bfdb91bbe95f39909d4e58ef50ec3c896912bd982f0950886a1a7cd259bdc81d104e7cdf0ab21fd88caaf2da992c08f1bbfe1dbeb20aec4e3870ec593fee319f19df4c30887ed909f28bdc78a9716d496a5f32280a09bd31096efb7af1585d2becb039ca1daa70ec8abd0872bdde6aa8b0ba9d898e528bf92f2e904ecb1aaa12281ec84a526f0cf8bc115879ea79d20b3a89cfd0ec9f7b8d91d94d4e5db0baba481b716d7adf79704edfd92f313b8dabff501cfa9dbd1109a8788d32701a0a6b27f9e0302008901e40006200103030303000003035fb0d2f70119a7df32c703030089000003031a00120c01010700810400070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block7 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨89,2,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 354 0x3c303f703971901e104b7301801fa2701830803b201011700053801080c0c3c2904266d0618425f302c02031011000c029401d102010000030306122622010b5f2445036d2713554816000501bc015f01842a110b02242f300f61210c000000380917140535202401029e650106010e21000501ae01070100060a010600810300073d01c5020802102a0f200b5519353a440c010e0501c1020501073d77080a060c1941650c010e0504002700050401030308030005380109018501a702020824263911184f1901620c1e030e110006018101073c4e14070212060c024601234327031011000b3b0109040c0c1e061014230717151544019401100000002102d94d068207cc03ca1a03da0602e848010c280005120103030800000006000a0c0103030107008106000801010616010181020d290c1f11021d1975020a05021000061c0175020100007302174926145803225016030a057102031600050101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block8 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 139 0x18502040c093f1a1b01232103040f381e4a2610050216000a23010181021d1d1a180218012f153a0c030c057f020300007d020100001b00081f0179020103000a01011231016f0f03191c2a2a4a012424010c0d000935017f01000507017e040200000500060401008003030700030307007702260c0b0d14084d0208010a057102031b000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block9 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 255 0x71001060081019b05000a0c01018f02000651011201e301028ad298d70dcac9bf9313aac592b1030fe3dd27f515000601e80105cd018e0801fe1a019706da2309c10745040c13000a26019d0100074101063d01065817041002181745020c0c010e00000003031300054c01970203c101ca754b6a5601903002c03010010c0501950203000001911c000c4f01060e1c16320b0c300711082e0c040201100000002d4303ef04ff08fb1404010800000001020e10141d0b0408450a090c30000b1e01018b0201000001870201000b0005040103030703000e01010005cfdfe7b9d904b2a1a9d8dd0adbe781c89f0309dec6d702e2e903030089000000002300
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block10 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block8 (.nil))
      10 101 0x626010d1d66365926253336361d12073501011000000003030800000001831c00061b01030307007b05000e4201018702000c2501018102040136200127113f18090e1504010e057f020300007d0201001c000504010303070079020107000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block11 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block10 (.cons rankEightThirdlatecomponent_107Block9 (.nil)))
      15 207 0x30301a3020106000635010303080300053101019b02010000030303030700018f02010000018b0206a1433502bb0b9102a504873423260a050200000303072c0007010108018d010d92fdf0910ff6a3c6f505a7b6c2a7031189de29c315000a6c0105c4f7ad02afea8165a3ab035380088b1000053401c2abe2b303aedcd2df03e4f58af503339d9a47f7140006390106edf689c50586f1bbb90493af94b3032fab9845920303008902bfeba7bd8b01ddd2e3ae9703d4c7a1ecdd031d9bd48504e6c9030300893700070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block12 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],155,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 209 0x6301f404b16601ea0902b31a02881602100005018a010201f607b201eb0d2902b81602010a0000001c04ca01db04b201a0023d02080000000104060c180117170111120d0c0606180d060f310b0216000000090f2024180c0e062818081026070301104d000f3a01380d6b01110e040427360b2723101201101100051a0102d702cb03e206ec6202b901ed2d0601970189010c15000e0101070401080003030104060c3026332e080204420f5d091a01011217000b2201080f0101060081030308070010010100030301a3040100000900
      (by decide) ⟨77, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block13 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],211,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 180 0x64c01095001b10401000005000d5201a50401000002a90700061901a80402000001070081090008019001029d0203000518019c04020000030307000716010a018801930401000005000501010307020008740191040100000138270316121c1001023d3010201f02100000000104063c0221790706181717180810460201122c00050a0107010009380108000303030308000506010d5801aa0f0101830729302f020e19001c01010003030285040100000900
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block14 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block12 (.cons rankEightThirdlatecomponent_107Block13 (.nil)))
      13 284 0x30304021360602a120603713448171104020201121500082a01030081030007018801dd010006029d01dc040200001a271f01902331745e1a041000063001066801056001db020b0e2d7703226b11021d240804010e050200004102041d273e6b3a12010a200005120100000107008106000d4201d30401030006380107000200083e01194503130a294625180903010c0d000801950106008103030806000f0101050182019b04010000030303030800030308002e184d1521067202660102020c000000020104060c7a3b263a144a1212010e000000421a1b0c013927552226223c000b29010606323b11260f0e0602446b13130e0000006b0b2208140f1d1a018d0102010c200012010100018902000003030188040200000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block15 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block14 (.nil))
      12 258 0x314705241448093e24018c4c460101240110000000082246162f1301bd4f5b0602210006730106105701a6171901884e4817010c0e00082e0105400102a31744020601c701d510160c0b020c00000069018a0922240931324848241e06010e2300057e01070000001001a2044601691101b206040211000d540178301601c418360f30180a0007280103c87812411626334618010a00000e0009770166344401c70439576573240b00063d010b01825301a92b01943e221e0204010c10000c01010b3101018504010000322c1b0114190b0d525524010c000000206105313b041f130401ca403303010e2600080101050401030308000107008108000d0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block16 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨89,2,true⟩],111,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 340 0x60648061866181d401a0d21020d0b0f000902b801051501a50100062f0100800200051f019501000608019404020300081a0100800200080101053c01e70401000003030700065a010b5536290d520e4b060e0183180c060205101200067a0107008103000c6901028f0200000303028e0402000001cb02577e01e34a1502d904f5029a721806040203ae0102100501c7020300000303030308000c1224230544120603080102018d2103080a0c0601140000000406240629130e030c19010a242d1507105d000e7c01c502020c010e091718220f0c3b3117010e0501c1020293018302890604b902882401050402029f01010e0504000001040081000001b9023b07110113321a150201011106010e05024800051b019a011b232e1a130158026307013536011011000a140105008103030806000c010100019f020b41180408190d171718240505030e05019d020300001a00
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block17 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block15 (.cons rankEightThirdlatecomponent_107Block11 (.nil)))
      12 365 0x3033ebfb09d0126ac05c00b0005028c01898cd7cb3ae0eed713cafa9d03738409c3030300891500065f0115c1e7ad099c9a810389b3ab036aa609941100062701038fa9fb01eac3c702f5fded030193aa0ae4120005019f0192a1b1c50115efa32e0900076c0138cac4c9e33ea8ebcfcf14e2f99ac50341cde951b315000c51010697eae111a3ed8516e9ee970302d98e10110007018a010de6cd9f2ec1a4eb0fc0b6f90302bef30fee0303008905f6e6a2a913baa2dbed1a9c80f8cf0301c4e9bc018cff2d000a01ab01050101030100062001030300003fb7caf9011f89f5388303030089030314000a018501030304d4f7d304b6e2bf01bcf6950301a3bc0bad0303008901fe96b8ad0118a28531c0230008540104b4baa5019284d10290b183030197870af51200052801b685f28b0116b6922fcb0a00062b0160dac7eb01dd9ad6f749de9cfd035d9de061840303008902dbb5dd93d5010debb5a403a6fd0303008929000f0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block18 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block6 (.cons rankEightThirdlatecomponent_107Block4 (.cons rankEightThirdlatecomponent_107Block7 (.nil))))
      16 1123 0xa94f68e9ce3dd0a83c18bdab6b109fae6cab99fdb03089102b01a0006280108088e010ac99189e6f6cd08a3b3e0b08ac1149ee0cea2c7ab0305d2028803030089030301e2e6ef8d02a7c7c9c102c9f7f6db0353e0089034000603a70113f994fdc51acee2fc8927f9fef99106c8bae08127f4c0d8d506c2fcbfc513ee98bccd1ac3e6bb9127e485f7a106b2c1de9113dddddb991ab3abd9dd13d89fbadd1aadedb9a127d989b6a906a7c59d9909d2ac9cbb10a7fa9aff1dd396988724a8e496cb1dcdd7f7cb24a3a5f68f09c7afdbc3109cfdda871dbd9d96972492eb94db09b6f4fa8f108cc2f8d309b1b6d9d3108784d8971db2a0d59f2487eed3e31d8becf1fb23e1baf0bf0985c4d5f30fdb92d4b7098086b5b70fd5d4b3fb1d80f0b18323d6beafc708efcbd4830fc599d2c71cf0b5cfcf23c683ce931ceaf7af9323c0c5add708e4cf938b0fba9d91cf12e58490f119bad28fb526e5ee8cbd05b4a9f3ad26e0afec8105aeebd2f112da87cff919afd5cebd26cff58acd059eb0f1bd12c9cceec5199f9aed8912c48ece891999dccccd26c4f8c9d50593b4b0c508be9bafe70f93e9aeab1cbf85abb32394d3a9f71cb9c78af7238f9589bb08b39eeeef0f88ecedb312b3d3ecd51989a1eb9926b4bde8a10582f9cf9108ade0ceb30f83aeccf712ae95cc994f01fba20e8a039100060480016ccb89850105f1e618b10a000604810157bc84e7188ae3b327a6be81030cb7ad23b70303008912bdeafcab05c1fcb3abcf03dedbecd7f702ed8bc9ae8b04d68984b5ff03e4b8e18c930281989ab8bb018fc7f78ecf019b81dff78729b1bccd9b04e79fe1d2d303f5cfbea8e705deccf9b0db04ecfcd686ef0389dc8fb39702988bec89ab01dfa3dab4b56dd3b78ac905abc1dc908104b9f1b8e69501e08894f905b19ed0c49d03cdfe89f0c502dcade6c6d902e7e7cfaf9101f697ac85a512f6e5b1cd05c2b5ade0f1018aa3fd8fd518d3d9e5e904d6c1feeba103e4f1dbc1b504f8efb9a4c904879f95fadd02a3fecfa78501b2aeabfd99039babe7858d02a9dbc3dba146bafd87c905f5f9c5b6ed0681b3ae9fa5058fe38af5b903acc2c4a1e102baf2a0f7f504a3efdbffe903b29fb8d5fd01cefef282a55daeced8b924c6bd83c305d48585b2e703f0e4bedf8f02ff949bb5a304e891d6bd9703f6c1b393ab0293a0ecbfd301a1d0c995e701ad8ab1fe9f3bba8ed4b304f9a8b3d9eb0487d890afff05f0d5cbb7f304ff85a88e87039be4e1baaf02aa94be90c301f1acacbbcd7fdc8991e105bdcaae979904cbfa8aedad13e8da9c9105c3a7a2cbb503e086dbf7dd02eeb6b8cdf102b5cea6f8fb01c3fe83cf8f0681eca8d4c705909c85aadb04d7b3f3d5e503e5e3d0abf903acfbbed7834f25a6883db003020089000017deecca9f016ff29a6aa703fb00081c0102d8c2f99f42c8cfbf01d3b1daa10311d5b32a9e1400083e01093a01063601d994d905f2afb903fceecf0304bdfa15be030300896df19a9d51c8d29143b4ae8b031cb386368a030300892b000501010504010303060300120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block19 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block18 (.cons rankEightThirdlatecomponent_107Block17 (.cons rankEightThirdlatecomponent_107Block16 (.nil))))
      19 102 0x1b702010400072a0103030303070500075401008000006f0201000003030800010700811100061201081501019b02010000010500810303080d000929016f0202020118180c3c01170202060f171601010112050200180005040103030703000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block20 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩,⟨97,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 315 0x30303030204583d0b17012d02160212060108411b380b482c030101181d000602a20106029601081f01d50100061f01d4040200040005028b010080030303030707000701900102b5020005080102b40403000625015f472b1a1b325f2e3019190c0c00052f01066f01076501f1020000030301f00402000003182437341803091e0771012a110502101d000801a7018c0203b73e01fc03a901b902fa03e803b10a00000006f70a05370aed1209310800000004061e264c17240148230c0f090f151e04031236000a77010600810300053a01b3023404b001b4121a02ff02a002a0019030262119010e050200000245061d3003151c08035a4e2b030e000000010700813100093501ab0206101802301a0724520e070d04010e0501a7020316000a130103030800030303030809000a0101000193020100000700
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block21 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block20 (.nil))
      12 1115 0x3035a3d28182f530e01900248226c11120122010212160005010105080105008100000000019102010000653c04353501913f2f2b0c030201010e000000002100050401030308030009089001690203053020080f100b440106122e030e05020000030318aec2eb0193a7b0f701d0e3e7fd0379ce09e52a000603a50108f8f6bb970cc3c9e6e313d8f0bdfb17a3c3e9c70fd0b39da7139b86c8f367fbf9ef04b2cfa5bb03b6fbbbab0781cee6f70e96f5be8f11e1c8e9db0a8eb89dbb0dd98bc98714eeb2a09f18b985cbeb55fdfbb504a0d1a7810bb5f7fe990f80cba9e507adbaddc50af88e8991128db4e0a915d8888bf514dcb4a1e518a787cdb105f3fcfead09bed0a9f901ebbfddd905b69389a50ccbb9e0bd10968d8c8909d8bea28d0da391cdd914b8b8a4f118838bd0bd10affb849d13faceafe901c7c3e0e50592978cb10496c3a2a107e196cded0ef6bda58512c190d0d10aee8084b10eb8d3affd15cdfa87951998cdb2e101b5c5e2ab0580998df70c95bfe58f0fe09390db088d82c4bb0bd7d5f08712ecfcc79f16b7cff2eb15bbfc88db1986cfb4a706d3c4e5a30a9e9890ef02cb87c4cf0695daf09b0dab81c7b310f5d4f2ff12dafec8e516a5d1f4b103f2c7a5ad07bd9ad0f919b2bbaaf503b4ddb0a50aca8487bd0e94d7b3890ffa8188ef13c4d4b4bb0191c9e5b704dc9d918306c1c6e6e90a8c9a92b50bf1c3e89b4f02ecea10fb038f000603f90133ce8aa30108c6bf1db10a000603fc012be0afe12cb4f9b50ee6fde7031286ce2ad90303008910c7a2ff8d02d4a5bfb9c903dcba9eb29102a0f0e0f09d02f5d0e19fb901ba87a3ddc502c29c82d68d0186d2c594994194a9e7b10384f2c6a1ed0ddfcb9e8502d1bde7d8c103a69de887dd01ead4aac5e902f2e989beb101b79fcbfcbd59baed9bc3039d9989d5ff26868ed29702e9e4ab8cd303bec4abbbef0282faedf9fb038b8fccf2c301cfc68fb0cf018a87f483e703cde690bea356d395babb039ab1b1f4f703ef91b2a49302b3c7f4e29f03bbdcd3dae70280939698f301eba281d4af2fd8c492bb01b7eda38b8303fbcbbfc5bf5183e5f8ab0394e282b2e71dcf87aeff02e1ada3e9bb029bef88bcd360a5cafadf01e8baa9f3a72cf0ecb1b30181d0ece0cf03c5af899b8b4e9c8e97a30391faaad1df02b495cbf0e578cc8eaef10280e0eda7b94597afe5c50199f7b094e103ddd5cccf9d66c2d1cbb503aaa0ee85f102e4e2d2d98901a99995979502b1adf48fdd75e4b6cde901cac4b6fd850efaf9bb9101978fd8b3d903daedf4ee9502fd89968d9b01c1bfd8cba702c9d4b7c3ef018e8afa81fb01e2eafab19727a1bcefa301afb69be7eb03f394b8a2a70395afd9c1ad01d9e69bffb902e1fafaf88101a6b1bdb68d48ccded593038caafb8fcf02aec69caed54f3693ea49fa0302008900000a8bfafaf90101a2bbbe01808c03f60008380102bcc0b4b102d6d3e0e502e3ddb6ff0319d3bf32f30303008907ade885fb0b9ed7d1d729bde68cbd0303e7b2bb01ddef030300893400090101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block22 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 1547 0x30302000821017786f2d18d3382faa2e11180fe8bcb030587ef169415000d07ec01d39fa95ad2b9019dfab703638508eb030300890c83db8eb1139583bee507efa2f9b10f80cba9e5198ee3f5cd06d7daffe514faabe0cd02c3a2eae51492f7cd07a5bba88115c88c88e903918393810d9f9bdee914b0c48f9d098ae3c9e9109c8bfa9d13e4e092b701add79ccf0fd0a7fdb716e1d0adeb07a7b7d3b70eb8e083eb0392ffbeb70aa4a7eeeb07f597fbd30f86c0ac8703e0dfe6d30af28897871580a0e2ef02c997ed8710ebe8cdef17fd90fea309deb8f4a710efe1a4db05ca80dfa70cdba98fdb16e9c1dbc304b2b8e5db12d589c6c31e80d0db17b7a283df0580998df713a2e9eedf6be0f8f70af9f9c4df128ba1f59306e5c1afdf0df6e9e09311bfbdf8ad18d0e6a8e10dab85e3ad14bcae93e1058295b9ad0c93bde9e16ddda4ad07ff85d4e105cff5e1c90ce19e91fd01bbbdccc908cce5fcfd12dafec8e523f5d2fd0ec6c6b3e515d7eee49919a0c2fcb306e9ba86cb158c8ae7b302d581f1cb0ce39abdb313f4c2ede708cee2a8b30fe08ad8e713a8def18171d5fb990f94a6dc8116a5cf8cb525f1feb307b79aaee70affeec7814f02a9900fa7039d000603f50126e9aa8d0106fbb21ac20a000603f7012faeb69f25b4859b20b6ecd9030ed9eb26c4030300891883b8dfc36cbbd5aae70295ac8ec1af02e9e4ab8cd30290d5e088d702e58dfcd3fb0ed6dbee93638ef8b9b70282d2d4decf02d78af1a9f353d0c48b558bed8faf03fba4fc87e350b5bed6d701f9a5f7ed9f02cdde94b8c378a6b5dffd01ccded2aba102f5cf8bc1e903ca87a88d8d02f0f8dd899103c5b0f9d4b56ef9d8eecd01c3b1f5b9f102e2f5d1df8903b7adeeaaad60f6cdc4c501b5aeea8fe95ca09f8bed01b0d8bbd79102d9c8f4edd903ae8191b8fd02b8ecafe0f1038da4ccac9536edabc6ad018ba5c891d13296fd8dd50186cf99d8f902afbfd2efc10383f7efbae52493f1e3cd78cc8eaef102a1bcc7c5b902f5f4e490dd029ce6998ce102f19eb5d8851ae794f29d6f9fb1bdc103998face1ab03edc7c9accf019790a8c6e701ebc8c5928b0192b9fa8e8f01e6f296d9b3038fe2cfeffb03e49aecbb9f0184b6eee48701d8ef8bafab0381dfc4c5f303d697e1919702fd89968d9b03d1c1b2d8bf7b8a91f2d701cfc2aebdfb03f9b2a9e1e54ec2ecb0d901f7b3a5c7a102cbebc292c501f2dcf78ec902c79593d9ed03f085ccf0b545968fbfa902ef868ae39303c3bea7aeb76d8786c8cf01c1bfa393f303ebaf9eb7dd40bfe186d102eaafdcaabb4f2c8dc142df03df000603fa010fbf8efef7010184a8c373cd0c00081c0101b3abdc83198debdb01819084cd0314f2982df714000a03f4011af3ada7dd0bc3dcc7f103ebf497fb0303d9e113c315000e03ec01b2b70296eb8f5cf98503588508ca0303008916bfd9f8fb10c7c184db04d78f9c9b18a7a7ce971496dcaf930e9ec3baf302ae91d2b315feaa84af0fc4e19bc309ccc8a7a317a4c7e4ff11acaef0df0d9be3d1db07a3caddbb14fbca9b970f83b1a6f718ebbdbff512f3a4cbd50782f2e395018ad9eef516c2bff68d10caa781ed04d9f599ad18aa8dcba911f0c4e2bd0bf8abee9d07fa85dd13d892b7d90fc7c798d509cfaea4b517a7ade29111af94edf103fad3a7cd17caebd9c90bdab9f18905e2a0fce901d1d5dde515a1ee8fe109b1bca7a103b9a3b38116c88bf0b110cff2fc9104dfc193d118afd9c5cd149f8ea6c90ea6f5b2a902b6c3c9e91686dbfbe506a6b6eec72e9dfaa70e869db883088e84c3e303fdb9a4df17cdd1d6db0bdd9fee9b05e586f9fb18f3efb7ab12fbd6c38b078ba4dacb01938be6ab16caf1edc310d2d8f9a304e2a790e318b2bfc2df08d29ab5c102da81c1a110b280fefd0ab9e88add06a99cebd93183f7b90e8983b5950890eac0f511f8f6d9f30c80dde5d310abfd9313e0c4af8f04809fa1f117d0b7d3ed07f092c6cf4f0288900eed03020089000039dcbceb010698b219de03af0006180130d694d91db4ffed31dcd5ef030d88eb25b20303008916000839011184dde9fd01038ef012b7030300890303060003030600028b87f89972baa19d2693b5df034ee308ab03030089010600813100210101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block23 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 293 0x6170100000000048b0600050801048a04030006170103008003030303070800082101c3010005080103c204030005018501051001cd04010000000600093a0102bf0401000003030701e702ca02cf05ef4118180298040401c0144b1c000601b201323724180d2225010e1543061d070e0000000013000801820104063406020c0c0b431d0d0131150123481e04010216000000001a000731010d019501dd0100062d01dc040200000201060239030c3728245b12093e241400054901010700810400096801cf020000030301ce040200001b010d021d23180d1718542447011e050101121f00071c01019701971c243b033601352f09220d0401011200061b0103030800145823280b0e08232412130c4b01a434031016001201010001ad020100000700
      (by decide) ⟨58, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block24 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block23 (.nil))
      15 1239 0x3030080040006100103dd040300056501090c019d04010000050006018401028704010400073101d502082d0415241819023504246a02010e0501d302030000347c01223501af02d408460101010c002800095701cf02010300063901054901870201000400050401030307000a0d06652f019148160d281f01180a0201100000006c432b190d18486d02610a00000001072900060c01030308000106008108000808b30101ab020e1b05107f3220561818140101030e0501a702031700060894017502010000030301beaafec551c9a3f91b98b6d3030183cd0a981a000603a4010df0faa3a102808a9ee903e6dbbc9511be9cddf9099acf949916f290b5fd18d8e1d3a90ce7f1cef119b6aa9ca50dc5ba97ed0fac8bb59903bb9bb0e114dfff8d9d08ef8f88e50ad5e0a69118ada1c7f505d0d0f2cb13a89294af158ee3b1db099df3ada37aa5e3c30ed1e785a710b8b8a2d304c7c89e9b119680ebcf05a590e797078be284c314e3a3a6a70cbfd5dcc74ee5d88f02b5b6f5bb108cf8979f0ed8afb7bb02e7bfb38304ce90d0af12a5d1f2930a8284a8b317d9c5ca9719c096e7c30dcfa6e38b55ae8aa30eacefac871093c0c9b304a2d0c4fb15c7b4a1b709d6c49cff0bbd95baab1994d6dc8f06b88686e5148fc7a8c915f698c5f50a85a8c1bd01e1daf7dd0fb99c99c1119fedb6ed05aefdb2b511fdb5ffe9068cc5fbb107f39798dd15cad8bac10da78af0e101b69aeca9039cec89d510f4adabb917e08dfcab0bef9df7f30dd5ef959f01e4ff90e71389e2eda30798f2e8eb08ffc4869716d785a7fb03fab4d2d111d1f5f4b513b8c791e107c7d78da90eb3b7de9b02c2c7d9e309aea8aad54f038ae811d3038e000603f8017e9dbbd50109a0ba1ec90a000603fb0129cddce722f8a8831fcdcdd10313c4c22cb50303008903a194bb839b02bf9de0edff7bb0acc3c719b9d2aeab2f8fe9c0cf03ccc0e9a7e30288d3b4fdab01a6dcdae88f02c9d5fab49701e7dfa09efb23f1ebf4c303c1a2ebdbd703d6f982edfb02f582a8d8df01b194f4aea74f9e9a998b029df6da8cd501bbfffff7b903f7baa5c9b10395c3cbb49503ab99e2c6b902c9a388b19d0185b5d486e523bef9f1c901c6b899bdd164c1bfa8b5039ffbe4faad02be858ae59102d3dba1f7b501f1e4c7e2992df793b7e103cba8939ef517bb989fc903b4ec9886dd01f0fee3dca5018f8889c78901a4dea0d9ad42e7c6c49102fea1ec9689029cab9280ed03bfa4b1ccf502ddadd7b7d90199c0a38da137c9c8f8854d9fe08aa903ead0dff1bd02a6e3abc78501c4ecd1b1e90393c591a5b302b1ceb790976de182e5df0beaa8d0c321c0bfe2e703bef1bfc9fb01fb848b9fc301998db18aa702bc86d0d6af01da8ff6c19316a2c296db03b3d3c1fdef03c9a9d9909302e7b2fefaf701a3c5cad0bf41cef0bba30290a7b0aeed01aeb0d699d103e9eafbebc90387f4a1d6ad039dcab8e8d102bbd3ded3b577e6aaa8fd15efd093e101e4c89087ab0182d1b5f28f03be8bdbc48702dc9581aeeb2bc5e7a68503c8f6e78d990198a7cd84b34f3acdc84cf703020089000002f6bbc39f0101afe8da0185a003f50008510102a9eda89b7fd3b5e72ac6bccd031be1af34f9030300890fc48ec5a506d4869dd9029c8289f303079cec1b81030300893aaec8a6bd09c5e59498910e8bc0ba90fb03048fba8f01e6e7030300894d000f0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block25 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 220 0x2000501010300800300083a0109cd020005080109cc0200060184012601020815030c180202081701230123180d0202080c090323010d1402240f0e07252223000f01950104850401000000000800052b01eb010007018901091112043009041b115808060c0c011010000c6301d90100061301d804020300095001c30100061901c20402030005330180030303000737018d01000608018c0402000545010303040c4001862f02281701d325070a30070e13000710010c0101051b01b30401000003030808000a01010002a3020000030302a2040200000e00
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block26 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block24 (.cons rankEightThirdlatecomponent_107Block25 (.nil)))
      13 153 0x3030200053101a90100063101a804020005290107016c4c441c07476f010507013b14051011000508010c4101029902000554010298040200000d0c090c3f2338101d0901872c0c000000474a0901811b01631102010a23000814010600810300052a010b380101a102122f092005180928560702010c050212000610010800030308050007100103030303070003030709000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block27 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block26 (.cons rankEightThirdlatecomponent_107Block22 (.cons rankEightThirdlatecomponent_107Block21 (.nil))))
      25 198 0x2895ea90e72287dbe8f759faf6eb850333af05d002cf030300891a000601bc01030307030007019a010080000002c1020000030302c0040200002307e9069302f301ab0a851003081f0007018801094901dd02010300050e01cf02010000010700810900053301af0201da4d1247130d101a76083a070c0501ad020300000f45030b077c01127d01fc150f48410701102900092d0101ab02171501c04e01a258222301020a050212000612017702010004000504010303070300100101050401030305000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block28 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 456 0x4bfc4af0123c905cd0303008901c4e8d9e117febd850194ebdfd7036add09da200009190190deb5018786f90381e5f303729b0a85030300891400054001d3de85fb0110fa8e2be20a000829016ebee48f0daaa8ab53ea93b90302d6d311b20303008948d7a1aab10132eeaa4be721000802d20105028901b0018900822a80da8b0102c09710e70f00060284011287848518df9be1089fdecb030883f91e8f0303008918c3f0b98515f6f2bbf110dcf6c1c90e8ff8c4b5018f82d2d125f1bfcbb520d7c3d18d1e8ac5d3f9098ca99ab306bfab9d9f01a5afa2f72687ec9bdb1986f6a9f716b9f8ace3119ffcb2bb0ed2feb5a711ccd5d3870effd7d5f309e5dbdbcb0798dddeb721c7a2e2cb1efaa4e5b719e0a8eb8f1793aaedfb02958eb4b526f7cbad9921ddcfb2f11f90d1b5dd128fdbc3f90fc2ddc6e50aa8e1ccbd07dbe3cfa91a8d828bdb17c0848ec712a688949f0fd98a978b228aa8d3bd1fbdaad6a90abf8e9ce3270198cb800183a7030201e3000a4f0103030000030301a2a8b6c701188beb3496110006320103030200060a01010700810400070101072a0106d581e701e3d1a7038ddf99030194ab0c900303008916000501010504010303060300060101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block29 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 259 0x303030304000501de018d023326233e0f200f0817030a05018b020312000601d30110770105670197e7d5b107c4f3d99517a8f393870311daa22bc3030300891800055601030303070013231060020b13180f213b2f01121102100017000706010774010189020005780185020c060c180c47061e0111021001065e0711491201140502001a000f6a0103b64006c8019d029a2a03d402b27e490a000000020406500319080f08051a0a0c054c010101120000002a000718018b01000b2201051001061d010187020100000107008101830201000f0005040103030703000c01010007b48bb0ad08bee2ff8109848ee6ab0308b882a502d3f803030089000000002000
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block30 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 251 0x14fcd7dd0127e105e103030089030301e60192008268879cf70177a3091d000501ed010601b001019e018100820600092a01d7020aa702b80a03be02c0301001c92d018201e3257c020102100501d302031f00054401800303070001a90202043902112b251c080827093a052021100501a70203000001a10201000001990203a76501d703ca69038002e002fe05a27010010c050200000303000001970204bd01ed02fc03b72030100281680f02887804050e05025f00160101063f0103034dcd83890112f9a62d830c0008290171bad8a563d4a9d9219c8df30302fef811f20303008970bce3c99b0138ebf44dfe030300892500050101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block31 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block30 (.nil))
      18 498 0x1d198ebddd101ceade283b501c8d7cecefd01c5ecc4f4e101b7d594b1d501b4ea8ad7b901af93f7a38101aca8edc8e501aaf3a8dbd701a8889f81bb01a2b28bcd83019fc781f2e70191afd1afdb018ec4c7d5bf0188eeb4a187018683aac6eb5ea8a2d7e35bbd98fdc755e785c98f52fbfbeef344e4cbabe741f9c1d1cb3ca3ae9d9339b8a4c2f73882dfd5e93597d5fbcd2fc1c2c7952cd6b8ecf91ebf88a9ed1bd3fecfd115fdeb9b991392e1c0fd11dd9cd3ef0ef292f9d3099bffc59b06b0f5eaff04fbb0fdf10290a7a3d55ae2b6c72712ea03fb030200893ad48bf10102e5ea11a50303008901e90005028601cf018d008205000852010d730f553c19013a284157010b0d000553010303080006561d2d1360191a1301a7032405080e14000a5101c5020408300619171204041f100525761e03100501c1020318000501bf0180030307002a121e6659019e1b073004140c0c010e00000007060101b003303c541c2c140347010c0d102a00093d01019d020100000199020510582d0f793010080403020c0501970205081917062413132f036d1828110e0501950205000001910201340014010106170125bda6afa90101aac3dd01878a030300891100062c0102eb90d10138bf06ef0303008903030000030301ad86f6cd011af6bd35d603030089000003032600050101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block32 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block31 (.cons rankEightThirdlatecomponent_107Block29 (.nil)))
      10 757 0x188c095f3ff4de0d991cb02bdafbabcf30282cffddabf02c280a8decb0287a0ebfc970191e1f2b7af5782b5d4fb01ec99c4dbe901b1ba87f9b53bfb8eb4cd019bd1d29940cbfcd6a505ecbff3f101f5bba19f9901badbe4bce54ebec7bbad13df8ad8f90283adec84a101c8ceafa1ed0287fedaa5f901cd9f9dc3c557e0a3fedd1d80e79ca901b297f6a39777b8b9c0e301f9bffbfb02aca7de89d706caae9dd302b0f8ccabaf01bbb9d2e6c70180da9684930295f1a58b8101db91e8a8cd65d2eee3e52af3b281b101c08ac1889f0185ab84a5eb029ac293acd927428007b601e0000503a201d7ff899307f9ebccbf09cae1ee9503358ee64bb114000603a70101f6b7f1ff04828492c301ffcdeaab048b9a8aef0291f9db83049dc5fbc7029b8fd3af04a6dbf3f302c8fdad8b04d4c9cdcf02d293a5b704dddfc5fb02e4bf968f04f08bb6d302edd58ebb04f9a1aeff02f2a08ad104fdecab9502fbb682fd058782a3c1038de1f3d50599ae94990396f7ec8105a2c48cc503c4e5c5dd05d0b1e6a103cdfbbe8905d9c7decd03e0a7aee105ebf3cfa503e9bda78d05f589c7d104e9f0bbf55bedf39904f386b4a16583ebc50585b2a4f977afdc9d058ec89da50180c5d4c905bcb5f78101aeb3aea505c5cbefad01b7c9a6d105d7f7e08501c9f597a905e18dd8b101d38b8fd505e5d8d4c701d7d68beb05eeeeccf301e0ec849706819abdcb01f397f4ef068ab0b5f701fcaded9b1ecfa6b302aa9bc6f727e59edf02b3b1bfa33a918fb702c5ddaffb43a787e302cef3a8a747f283f902d3bea4bd5187fca502dcd49ce963b3ecfd02ef808dc16cc9e5a902f89685ed7194e1bf02fce182837aaad9eb0385f6faaf7ef5d681038ac1f6c50183c0d2974f1fbabc3a820302008904f592848d8703c5eeccbd8302ee9cf0d5810319a886f004cce60303008903a5000843010f18017901000c1a0177020103000a4501770201000005000a1b01010100082b0106040100800303070003030700730204400e010b050818111708090c057102031d000f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block33 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 219 0x63201655a280f331f220801a1030a0c000840018b025e192219120748061137330101010e050189020300000303030307000181020a0c02263d06112701881e2a180c010e050233000c01a101018d0201040601830d1710280c1d0197050c050214000a4b01000100063301082f01890212181718011d1202042e2c0c1c090e050200000a01c4115b02093b046a5a1b0c060a0e0000000303080000000183020100330005040103030700186909231813030c03230c018f01010e0000000453222324022436255106010c2400090c017f020103000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block34 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 280 0x1a90209ef24079437039e029101018a26010a0501a716000801d7010c042c06061a0a4112247e0a3705020110000000010700811800073c01a10100064801057c01a905a1049c0de1360389061f02010a0f000541010303060002163e0a0b361201982e2103010c120008010105018101000001950400050187018f020100040013018b0106610101a7020101040105240b3b0118013024010901181912050218000b35019f02040b09a501a018180182470805019d020300000199021918243705061c04500d0b020c05019702032a000a2001010600810303080700051801019302010000018d0201000b000504010303070300100101000ac6bbcffb0f93d5e4c711baa2eeed0309bef9e102dea60303008900001e00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block35 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block34 (.nil))
      13 579 0x303030304000503d4010308020005490101a502048b20038c01f101e36c02a00298040101c30e3a1618000e03e401990201b3018b03e3270404ee01c44818010a05019715000603e5010503e7010f03e5011d88b39711f8edd31fcbbdf10313f5b32cec12000803e001089cd88b08a3819f08afd3c708b5fcdb08d5cabf08dbf3d308e8c5fb08eeef8f09c7afa709cdd8bb09daaae309e0d3f70a80a1db0a86caef0a939d970a99c6ab0a9cdaf50aa384890aafd6b10ab5ffc50ad5cda90adbf6bd0ae8c8e50aeef1f90bc7b2910bcddba50bdaadcd0be0d6e10c80a4c50c86cdd90c93a0810c99c99501b6a99901bcd2ad01c9a4d501cfcde901ef9bcd01f5c4e1028297890288c09d02e180b502e7a9c902f3fbf102faa5850399f2e903a09bfd03aceea503b397b903b6ac8303bcd59703c9a7bf03cfd0d303ef9eb703f5c7cb048299f30488c38704e1839f04e7acb304f3fedb04faa7ef0599f5d305a09ee705acf18f05b39aa305b6aeed05bcd88105c9aaa905cfd3bd05efa1a105f5cab506829cdd0688c5f1068bdabb069283cf069ed5f706a4ff8b06a893d506aebce906b1d1b34f4eec07f103020089719c83e5013be09b4dd70303008902d3000a6001030c38040b2512081c11194101232423031c01061400000003030800000001970201a90c0c14190304100f0c4d0e310202011005020000030303030700018d020208102c18041f02102a182f061201011005018b02030000030300800303075f000901010617013cfab08bb1011cbceda304dede030300891100050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block36 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 485 0x57601a5e8a681010186960aa50a000a01d10101bd01890082060008290105ac3a02fd06806d05e0320108000e000703aa019b0100050801029a040204000b2001f70205c109e05601db03df03b60a07080501f102031500052a01800303070001bb0201090006500101a702330d041c4f070e1d1e30220e100a050210050216000802f60107809b82f10161ab0ad2030300890e001c010106220103030600000072f9aff953a4cdfd43ba9cff033ff8f750ae03031a000601fb01030320fabccb010392c411e90c0006028e011793bbf915a19eed14a890a7030a8cad1ff703030089048384849105fca5acad09eee7fce50be889a58115c6afee8d17bfd196a91bb293e6e11dabb58efd0ad0a8a88f0cc9c9d0ab10bc8ca0e312b5adc8ff1c93d4928b1e8cf5baa721ffb88adf23f8d9b2fb17eaf0f08b19e49298a71dd6d4e8df1fcff690fb01fee1e48f03f8838cab07eac5dce309e3e784ff1eb895948920b1b6bca524a3f98cdd269d9ab4f908cc86888d0ac5a7b0a90eb7ea80e110b18ba8fd2585b9b88726fedae0a303c1e2bae305bb83e2ff1a8fb1f2891c88d39aa509adc6b3b72701bfeae6018b980302008901e500062b0102f09df7013fc7078a030300890303000003034a83f69b011ea58937a703030089000003032500050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block37 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 189 0x303020005120108018c0189020103000643010700457b01915f190c2301eb4019160f0c0000002c51780107019001e8305616160d01010e2500090c017f01000d6701053d0106740103d2acd902e8c28d02b3cce70377f409dd03030089018917000c2b017e291712361404580a4648240c010e0000000303080000000183020100007f0201002200050401030307007b02010700090101061701c6bd969f0111e6a32ab3030300890303061100050901010700810400050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block38 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block28 (.cons rankEightThirdlatecomponent_107Block32 (.nil)))
      13 1385 0xaa6fbb7af86a91eb49ef69581cd16a28086d499cf0303eb01e00303008901b6bd810487bcd505affcbf034ca807eb0303008910e3f6d0851bc5a7ff9d31888addcd08a7b5c4e10acca5e8d515add797ed2af0b9f69d028fe4ddb131df8ae1f908feb5c98d1ec198a7bd29a2c9d6d52bc7b9fac902e6e4e1dd18a9c7c08d238af8efa50edacea2ef19bbffd2872efee2b0b7069e8d97cb08c2fdbbbf13a4aeead728e791c98706bcb09b2fd5e2b4e306f58d9bf71cb7effaa72799a1a9bf29be91cdb35dbcb4c716a09f92f72181d0c28f0ac7fdc8c315a9aef7db2aec91d68b028bbcbd9f04b0ace1930f91de90ab24d4c0eedb2fb5f29df32bc391dab702e2bcc1cb18a59f9ffb2386d0cf9325abc0f387308cf2a29f128dceb8cb1ceeffe7e308bed59bad13a086cac528e2e9a8f50294908902a784b3fd0d88b5e39522cb98c1c52dacc9f0dd29b9e9ada1599494b5169bf6f2e520fda8a1fd23a298c5f12e83c9f5891084a68bb51ae5d7bacd06b5acee971196de9daf26d9c0fbdf31baf2aaf71ddc86e70aff8db5ff20c1f094af2ba3a1c3c716f2f6f79121d4a8a6a903d584bcd50eb6b5ebed2dc891e7bb04e7bccecf23f998ca9d4f01e4fa0dc903bf00060496010ceaa5890105aeee17c103030c00050690018ad1e0c8cb0117e204af0303008931fdf5b493268faed3ff20988ba3f5030baa85229423000603ed0109dea6c0c701a2d6c9f98b03d4c790ea9304edbfb4a2d702e3efe29cdb03fce885d59f06aed8ccc6a707c7d0effeeb11e9d6b4b301aae1f9ecf703dcd2c0ddff04f5cae496c302ebfb9290c70484f3b5c98b06b6e3fcba9307cfdc9ff2d715efaeaea901aee7d1e6ed03e0d898d7f504f9d0bc90b902f080ea8abd0488f98dc38106bae9d4b48907d3e1f7eccd1dfadea29501b6f381dad903e8e3c8cbe10581dbec84a502f88c99fea9049184bdb6ed06c2f584a7f507dbeda7e0b92e91be89ed01c789e1c2b103f8faa8b3b90591f2cbebfd0388a2f9e68104a19b9d9ec506d38be48fcd07ec8487c891369cedfdd901cf9591b69d048185d8a7a50599fdfbdfe90390aea9d9ed04a9a6cd92b106db979483b907f48fb7bbfd3aa2c5f7cf01d39ae9b09304858bb0a19b059e83d3d9df0394b481d3e304adaca58ca706df9cebfdaf07f8958fb5f342adf5ebbb01dba699a3ff048d96e0958705a68f83cdcb039cbfb1c7cf04b5b7d5809306e7a89bf19b0880a0bfa9df46b3cde5b101dfabf19df504919cb88efd05aa94dbc7c103a0c589c1c504b9bdacfa8906ebadf3eb910884a697a3d54ab9a5dfa701e3b1c997eb0495a29088f305ae9ab3c1b705fad6c59dd90793cee8d69d07e08afab2bf4f21fe913b9503d60006028a011fa8adfdeb0165fab566bd0b00095401b3dbd18d04dbefe19105aff9e9930302b1efa101b1bf030300891a000502e3010702df0105f29ad306de98ff079498950301a9bf0bf3030300891600051501cbc987cd011994be33f10a000a02ac0103030700750201070008440101a0bcd8a702c9eaefa3039ec1fae10350e3b95cfb150006230101a98b86ef010ef3a327f60303008903a7dcd8b6d9010bfee1c903959e0303008921000a01e60163d6ad0140a007b20303008902e7c3b59d04b3eb90d507eee384a3019ab691a703ccf1dabb01bbf985c733bcdb8d0199d0c8e911949eaf02e5f8a4a177a88c8b0b01c0e20ce746000664010292e6a2890104c2a716980b000664010dea89b30109c4ee209f0303008977b4a5e6c72294f7e69753b3b4ddf901a3a1a2fdd923b29dfd910bb1d2ccdd01a4bec994d379eef294bb6deeccbca124cfc4948b439ef5bc890b1ccecc37ec0302008900002ea4fcfc8b0155ebe560dd5e000812016990fcfb010dc6f526b703030089000000110005040103030603000a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block39 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨89,2,true⟩,⟨97,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 246 0x61701051f01d30100060801d2040200061701030080030303030708000826019901000508010398040300060701b7020200051201b60402000003030000000a000701ad0102a90401000003030703ea2f02fd04932f028f0d04010a0000001c072402242f1612120105013b06150f24491200002f000c7f01d1020100007812113617271718082a15120f0413000a51011c05310f10160123125a190b66070e0f00084b010600810300074101c502040807112f0637252e05060d14050e0501c10203000057082d0210130928343c210201010e27000b080103030803000a01010001a7020237261a22051f1605160a050200001300
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block40 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block38 (.cons rankEightThirdlatecomponent_107Block37 (.cons rankEightThirdlatecomponent_107Block36 (.cons rankEightThirdlatecomponent_107Block35 (.cons rankEightThirdlatecomponent_107Block33 (.nil))))))
      16 149 0x18b02023a77126a02070e050a23260c050189020315000a360101850202082813040e06191c2d0a271418010110050200000181020b3c1328070e150b2068390c1e070e050200002e00081f017d0202000b53011230012b1a08030a1f030d0737460d0c0d000508010800000300051a01018304010000060006040100800303070003030700000003037b040111001b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block41 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 140 0x180b73433701ae0c01ad0f010a0d00073001018302000c36010a0a3e110b23077502250a0000002810390a2f0a4c11300336130c1b00091e017f020100007b020100000a00081f0177020103000a0101121b017d01000507017c040200000500060401008003030700030307007502040424050b010e010724041010100c05100571020321000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block42 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block41 (.nil))
      10 115 0x63f01223f01aa03170a2006212512366c14200310000000100e570103052a0324125d0f360432360f240202142a000a1b01830100061b01030307007b05000e3c01018502000c1f01018102700622183234070208057f020300007d02010016000504010303070079020107000f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block43 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 76 0x202d0101bd0200064701bc01000847010f43010504010303080300050101051d01ab04010300061d010c1901018d0200050801018c0402000003030080030307000303071100160101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block44 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 127 0x1d30200073201062e010607360b31460c1001803a0409020e0f0007400101c7020300053f01c60402000001bd07000c3f01040c4c2b094968570f070a0b00051b010800033117018831233943010d0a0e000b3401030301b30401000001ad0a000c1401019302010000018f0201000b000504010303070300160101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block45 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 236 0x60b140502391825012e180216190e0f00085001d3020100040005040103030700121807400c0c010b01261519170d040502011200000006062b221e0a0e14290b1818081128000534018f03099c038d1401a82001080c00080101064101ad020100000a011a240603020184011d01a40a0c010e00000001d202901204e304f002a002a003c51b610a2b00060101074201094e01a5022004d701c001c001a0101001b804046205192d030c020101011405020000019706063306290f0d06050d1812351801100000003500061001019d02010000010600810303080d00050901019b02010400130101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block46 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 270 0x661010603de02e45106a012380a8e4803b10a00000002080917050c3a0c0f2d01170b31070102010101142800070f010303080300050198010801bf0102850226029904a902f301a10399028e01d85f020a05028102031a000c3a01053e01e70201a5063b0529115b2309050a0501e502029d01c0343004ae06e02401d81c1430010c0501e3020500000303030307000303083400050e010000000001b1060005280107008101ab021818190e0905120f090d220e04071820100112050200000106008101a102010000019f0202cf02a002a001b937181802940801c4011f010f2c0201021205019d020348001d0101000fe4ca9ffb0eded1c8c704f4f0c2ed0312f1862bd50303008900001c00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block47 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 311 0x61726121b19023a0c230223244823021011000601f3010501ef01030302000a02a301028d0204ba01fb5704eb0280200285130801a31d610c0502871900063f0103030700010406023a0c08511d0d086028240f0f0502120000001a00062101075501eb02560e04aa04ef03e005890315080501e9120005580103000001df05000601b00107007c0f029e03fc0cdb37019a02dc5403b10a0000001007030e5f34012b0e0a0e0204050e002600065d01000100064d01b5022608d7029302c54802b801984345010a0501b30203000003d71d02de018a07a703b002d603e525010a00000005060f200d412a190c2e2019292318090301120042000a370101ad020100000107008101a5021b112f1b0d0209302d09190a02010101100501a3020300000106008101a1020100000303083200220101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block48 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 244 0x2e7d3e504eea1b905f1c8a30376ef09d7030300895dfcb1cb02ccecf4d703c4a5969d0349aeec568a03030089000005c5818cf105f5adc1d5068dc3dc870338d3944bd20303008948000c59010d24010b0b1c1407050c2d0301170b0d2e0101011415000518010c47222427010e25351311242202021f020212000000001700050401030308030007450101e5020300051601e4040203000d1601063001cb0401000003030080030307000303070045030b151e101a30102c1c2306040e2000103001a1040103000726019b040100000b343d48121a42340123060c040506041016000d130103030193040106001f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block49 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block43 (.cons rankEightThirdlatecomponent_107Block44 (.nil)))
      16 273 0x71e01cd0224063a0b2616100b01883f04010c0501c702031500095801b902020834093c400f0325282c1625180c01100501b5023c150e1c2a02180c02020181470a030e0504290008260175097a4c25763630062f01070c000000030308130007120101950200062801086801130101061601cf0100073e01073a010801000501950101c3024b120b0115280a25181205020c0501c102030818091a18026f4d0101010c0501bf0205000001b902012c000b390107008101b10202082001053a30163d200f020c0501ad0203000001a9020f023779154b3d08240c071001010e2c00072601052201019102010000018d02093f130412120246011d0648051d0102100502000003030721001a0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block50 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨61,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 320 0x83d01052b01cb040100003c1005410f2f10150509414c480404140005018a010a640106b5020005080106b402000b210105019b0108300104bd020005080104bc04020400052e01800303070006d701da06bc03af4301cd04b302800180010a1800050101091001c90401000003030700062f01030302b1040100000808052b1411160e36510e41100e020110000000094a225b120e050a422c571d0c2900050101052201950202d10bd502dd0103c4700802c040010a05028f020300000303030300000000028d020801370768122f3e011f120f0c050e050287020300000288b48501a6b6b902afa8930327eb06e7030300890198a0d0d08f01a0f9cdd7ab35d399f2b90377c10be50303008969001d0101007eb1f1b1011a95f933b40b00061b0122a6a4f0d72ecc9ff7930fc48ad2b1034ec1ed59860303008900001b00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block51 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block49 (.cons rankEightThirdlatecomponent_107Block48 (.cons rankEightThirdlatecomponent_107Block46 (.cons rankEightThirdlatecomponent_107Block45 (.cons rankEightThirdlatecomponent_107Block47 (.nil))))))
      18 339 0x303030300000600062b0102a304010400065201000005b9b9f5990ccff4929d049ad1b0df0318baa431d917000802b9010601fb01028f021c0f10072f190713451806130c05028d0206040e061221241a012f023c0a0c0c0110050427000a0181010b241f1601110c0c301807290c04050201110005320103030800260284058701d705890294060201c41b2d1701010e00000009160d0a21220103013501116c4c0e090901120000000033000c6c01fb0201000001eb0204060c1818030c200c0c01181701170607231801140501e90203002300050401030307000af41d026a01af02ef01e25e021100051401029549019506ff02a4038b01c05d03010a00000004fc018603d2049e01a820200108000024000a10010600810303080600090d0101dd0201000006000a280103acb4cbecf5088a95a9f7e90ab985d8fda3030bd3e3a3038494030300891e00090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block52 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block51 (.cons rankEightThirdlatecomponent_107Block50 (.nil)))
      13 229 0x30314f7e1d58d870102f101c10303008902899b850136f506ca1a0006180124dad0a37dbdd88f5d85d0850301a4e00bb3030300891600061d0176f0e0f943faf3fd668581ff037f9b0a8211000c51011ff2b3e91ca68cad1abff8cf0303eea013df120006330114cdf2ab1fc0f29724fab28d0302fdd111ad030300890f99c2d98514d7e384b917b6f39a930301ebc5c8019a9e030300893100062901050101030100051701b704010300050701e5010005080102e404020000030308000610010a2601061a010303030300005be79d95012598ba3da40303008903031600090101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block53 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],263,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 289 0x30303030000010700810a00056601c10100066601c001000501f701c5471f03aa2e03b0069824060618038c180602a6018e02170007180105061824133517010b180d0107132c414f0112130005160122011e063e2a0318374124071d2201021011000601010c01c401b7010006019101b60402000012360112260f35191b260948330606011000001800070195012d03a907db02ad07ad0e0403b50d0c02a66c22030e00000003071312124c01012d072b1818010e27000922010a030309060903241211241f05121201472434260c0401021819000b0101092501b50401000003030700073301ad0100063301ac040200052b01000000000400052301a70401030005010105040103030803000a010100029f0200000303029e040200000e00
      (by decide) ⟨131, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block54 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],213,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block53 (.nil))
      13 272 0x3030187131012020d020b5e48140e01020e000000240e1a4a303f1923541206010c22001001af019b01000501af01040c0106240b0113490e24134637320e0602011414000512010235070a7d492e2616100f070c0000000011000501b6010d6d01930401000001920a0224280e20090c2c57010c0000005b3223120d14012309040a000023000a32010924010a510f331512050d0a3e23012524110906020101141500051c0107010005040103030803000501010e4b01028704010400062f01083d051d01233c54240605480c0b02011000000001ca0c07023f160904022624130c030e240009140108000107008106000c1f01030301e10401000036661b2118270d3f48030a13000e0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block55 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 287 0x3030f01f71d45160727120831090e2f020e00000002dc013e0c1601cb095d01b81a0a030c25000506010701000701bd0117028e0d58241a01a618484848010e00195901db040100001945090f101808191b4448190c0000002f1f3030104f203118090a200005330103030700030307070005150101920282733907019c5a23300636250c1000120101053c0101cf04010000770e080324091602300117010c00000005112f512b0511741a2e08130c00000004190a0a2a0212282024071d23220202100000000303083d00073801100c10580a211705018f25011f04010e0000000c0186181f0c034b1e0d5108070c0000003b1b230e3a21340b203301250c3100091b01053b018a4e2c1c06115451270e01350101101200120101000100
      (by decide) ⟨67, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block56 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block55 (.cons rankEightThirdlatecomponent_107Block54 (.nil)))
      19 239 0x303020006018201060188010d9b0401000000000cc10a000508010cc002000c3a010a9f02000625019e0402000018276929060808236d100b2203210e1400091b010a01000601a3010ae004020400103f010985020005080109840200087101030308d1040009440180030303000a180107c9020008180107010005010108140106d70200061401061201071001a50401030005300103000003000511018704010300061101048302000508010482040300050f010701010003e1030005190103e00401f1020100030301f004040e00050f01d50100060f01d4040200000000018702000003030186040200001400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block57 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨89,2,true⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 195 0x836013cfd020006360105018c0180010008430107bf0200050d0107be0200055b01e10100063b01e00100063b01050801c9010008580112181c0d1a01100c0218153a1a0b010f00076801091301ab0100061301aa04020300091b0199020200051e0198040200056b01008002000d1401eb04010000030303030900060101054901a504010000040c261d3a01430429170f4141050201101600051601030308000b5d032b1c1a450b023753070c110014010100029102000003030290040200000e00
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block58 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block57 (.nil))
      13 106 0x30300800400067a01080a010601010521019b0402000564010303080004000e460102890200000303028804020b00090101050401030308002c630d297f260f320e01b6030201010e140008160105008103030806000e010100019d0201000600050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block59 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block58 (.cons rankEightThirdlatecomponent_107Block56 (.cons rankEightThirdlatecomponent_107Block52 (.cons rankEightThirdlatecomponent_107Block42 (.nil)))))
      26 249 0x303008004000b02940106310102a3e4eb01e4d9b704aff5bd0301ea8f0dcb0303008903c5b2a6950122e0a63b9f0303008925000c01df0105018201c3020f74236d407c2a1d1c0507010c0501c10202a53c492016220c356a1027041830240d100501bf02052a00091e01b1026c420e0c3201815010302c04010c0501ad0203150008018801019102010000018b02421c605d337d391e0d0d0a050189020300001b0016510101b78dedb7011aeae134870b00062c010190dccabf02b985cd9b01ddbee289036fc9b06a93030300897e8b9cd0810110c7f29003cedc030300892a000f01010710010303030307000303070900060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block60 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 233 0x72d01990248391915130f2f47120d0a050197020d401f0d0e0d01872c212420050c05019502052400082f01018d0214563e1b19230d15562301010c05018b020a1a69091b090f3079170b0312020201100504000003032b000701a8010c75019b01000c2801182712080d285a251e0402010c0d000853019501000553018f020103000a640123390f6a1830091f6202040b00052701394e1d0822020333094f1d1f0c010e0f000715010d56172801434b2401ab0801010c0e000b2f010189020100000185020c130a0188180c031e2745031335010e0502001c000504010303070300100101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block61 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨61,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 255 0x303000001fb06000759010655010677662a4f0d018217020a0b000a5a01eb022608110f221e09184f301e030c0501e9020b2c0d090f5f6907301e02010c0501e5020709703e1070130d10060a010c0506000001dd020139000a3f0158211419250d5a7c04200c010c0d00097f0101d10201000001c70260052e291c0218062b185f1830240607100501c502030020000504010303070001a502042f10030c343d01022d0a0203020e0501a319000530019f026c3f172c2f4605040805019d020300000303080000000197022b4c2f150b202d232a1401020c050195020300000107008133001901010069b3dbf6970111f690c603e1ae0303008900001400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block62 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block60 (.nil))
      15 168 0x199022b294d11121201b90605020c070c050197020316000b24019302010000018d0210613a12372308160204241323130e050200001b00096201a20a28056f1e340182013516210c00001000081e0189020100001f070a550d0b2b0b35365e44630936011016000714010183020100000600145801131d018f0100061d018e0100141d010185020005080101840402000006000604010080030307000303070900120101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block63 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 142 0x303008004000e770107019701063301eb0100063301ea01001433010403123c0c1a1105480c0c010c0d00096f0101d10200061d01d00100081d010c190101a5020005080101a40402000003030080030307000e00060601030307000303070005421c01260e16155201242301120908010112000000001f00050401030308000000019502010a001d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block64 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 217 0x28d0207064e2d57131001a20c010a050287020314000c019001080100050101054301f90401000001e90206441833260a0c0d43400123180b01011005021b000a3101242f3b2b1d441513200436130c0d0009018b0101dd020000030301dc0402000001d102010000130009370107008101ab020a0615141a2815033302181818170101100501a70203000001a702010023000504010606010303070003030700019b02042d181201170a02110824083a110c0110050197021108031d1819190904393a0108041004040112050195020538001d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block65 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block64 (.nil))
      17 130 0x87601083301028502000a3d010c127a214d01241e0e1e3501d80c0000006671241b54290d1314025a050c1e00080a01095401030301e5040100070008290107008101b1021a02107f0f0919265a27140e02010e0501ad0203001b00070601030303030700019f0226471b48083d0c3d2e031d050c05019d02031b001f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block66 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 299 0x30302000867010303029f0405000701ff01050283018d0202de01db07a50902ba0a028802b9080502870203001700050401030307001d10071a0a2f0130351e0a0101010e00000017120303291f184d3a0206010c00000007823204bc0501dc0801c0010833000801010c4a01d10201000006d2029a5f029a028d02b901b13f30010a000000040412131e1302021e080710011d0201100000000c14040301162b020c0c01121e174702103e00050101072301c70205e64b02e9081301c0019a2204010a0501c51400052b01070081030006320101bb0201000001b70202f5029d02b701d71e1401b8080180410a0501b50203000001ab0201000003030303072c0007250102d1b9a2ee811ce5b8efa1a509ccbdcfe0b70302ece2e901e991030300891e00150101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block67 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 309 0x393020006210192040200000500061b0101050081000002e9020900052401e8040203000701ef010501e9010000030304000b01010501bb0102af040100000a9203ba01bf06a203ca24028403a601a21301010c1b000701c001029b020e070d250214100f12365a483e0b0e0502990203d3099306e6018902c1214e028001b0010a050295020500002f000501820107008101db0500090a01cf0201030006560101c302200b2f01170c0c032d181801090e0c0503020102140501c102039d1002a001d94701dd2b0299130801c44815020101100501bf02050000280e7d240105251e3612111e05020e00000003030800000001060081000001bf0201000001af0201000003030303070001a502016e000c25011dede99c9924dca182bd0c9ee0abbf0304ffcc1ba40303008919001d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block68 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 371 0x2a10204b9038d029a150704cd02e2262803b003b003b10c05029b02030000030307000618240c46310c01232401071c24172b33000602a0010ba27901c102a14403f402a65c04010a10001001be01df01000501df018d03a50afa02e02c01fd1e03fc6d010a00000002ee04945301dc04fb03e930310800000024000b2901d302010000380d09010191111228431b170a0c010e15000701b3010303010700810600075a01c5020103041d0b2a2c010b2d01080f1917011701120502000002f003c704e60598018103f302ba7402a6018e01020c0000003803fb0bb5750401be045f080000001b212a1d05430d152765111003070e5000095c0101070081000001c10207a606b01818019138202f0401c4530c01010e0501bf020300000106008101b3020100000303030307000c182406060c7007016034230d06010606011200000003030800000001a7020153000c25013b86e689f535eec3d6c911fa96c7c30305fdb61dec030300891900130101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block69 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block66 (.cons rankEightThirdlatecomponent_107Block67 (.nil)))
      15 188 0x5838d8eab04e7ebc4b70e80ffb9bd03168eda2fa115000601be0103030200054f01f70100064f01f6040203000a7b011e2a1f16020a014a15061e04080d000714010501362331540b04021e080202010e0f000941010e300102d3020300052c01d20402000003033702930c069b03ae06a402c0160601c048190c1a00060101091801030302b5040100070005040103030703000801010009c6d2edeec308da88ebd7af02f3adcec7e5030cceb1c90393e603030089000000002300
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block70 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block69 (.cons rankEightThirdlatecomponent_107Block68 (.nil)))
      16 324 0x3030200060193010522019f0100061a0107010005160108010007010105019a01f30401000003030303070003ca164b02dc03a56703b006bc2403a4060602a05a36011000000009a85703de6201ca02f201c430260208010c0000000107008100000000048b03a4018301fd01a603bd02b5691206e10a00000002060808181629160a01030107018003021000000003037000061501180c05434707453b250701180a030e0010000c170102b7020000030302b604020b00060101061f010fa7e2deff108a9094db05ae85b1c9031abbc833d915000a6b0106b5e9857692e904c9c3b303018b9b0abd0303008906c7f3b9dd04f6cbe2b1048df7f6db034fb2d959c62a0006370105c7d3efe105858eefa501d784fab70342ac8f51ed0303008934baddef8901db8ed9de8d4984f39faf0325eb94db05bbb3030300893500050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block71 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 308 0x3030b918aedf9a101038801c903030089010003033aa504010000030303030d8f21000508010d8e04020000030300000a00080296012ba6e8e512c7bf990697eab30301aeea0bee12000a6a013ab29ccf0131d406a1030300893af5ab894ca4a8cd19b6e2ef030194fe0aeb1f0006260102b5a7c901e6e7ed01bfc7ff0301bee70ca203030089789db997011ca9a535be2000061b011fdee1b69121a2ecb0f52284f1eea70354fbef5cd115000c5101229e84af1c9a899b19988bd1030496f014c5120006330118f6afab1bd889df099dadf50303befa12e3030300890eeaefa3d3038aa8e2cf08d69ddeb50301fef3ce01a0ba030300893100063d010303029cb1bf0154ba08940b000a260101e4accb0146c907bb09000813010189e3ffe301289fdd3fe00303008903031100070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block72 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block71 (.cons rankEightThirdlatecomponent_107Block70 (.cons rankEightThirdlatecomponent_107Block65 (.cons rankEightThirdlatecomponent_107Block63 (.nil)))))
      20 194 0x28702050c0544242213110a08131d01a8010e05028116000d2f01f50100062f01f40100052f01e502030a0a0c3f0d140e01d7241c0206010e0501e3020317000b1b01d9010005430101d80402000001cd02010a00063501053b01a9020412421e122c2f1719010a0501a70203000001a5024b40291203161a16123501170c110113100502002b0007040107000303030307000199024c3435030a012f1a08050197020195080270110b020705181047030401011005019502052f00250101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block73 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],155,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 165 0x30302a70400061701a6040200050f01085601029b0200061f019a04020300070198019f04010000030307000635010295020300050183019404020000040d66017a3f06150b100f020c0000000f3f53141c1b0b0d152e322e02010e2400060a01094f0107010005490108010007080107010005040103030800470e3732461a0d35018529180705060601101600070b010107008104001701010003030287040100000900
      (by decide) ⟨77, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block74 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],407,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 158 0x303030304dc07981222010191453e0c02a11200055e010835010c5c01cb040100000303010700810b00051d01b70100060801b604020300051001030700030305000b2d01bb0401000001d402a909cf02ae01ac5f0c02b501f3310a17000a2f010b230103a704010000029f01fc1304de04bc3208020201e622190c1800091e010303080004050134370c0c020118161601074002101500120101000100
      (by decide) ⟨203, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block75 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],271,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block74 (.nil))
      14 211 0x701010301000b6701dd0100061501dc0100062401075201c70100060f01c60402030005430197020200053e01960402000003030c0c1014471c20131f6a0c051f1602011700063c013030271b1d1a2e3a321608070c0d001456018f04010000120c2412181b290f124e1b035a080902101600051801040c06063b0b2506080b091a120742474801121300051201247b1f0126134531171e04030c0d000e0101081c01830401000024250b0b0c0d010a03093d1730010e1400071a0103030800030308070010010100030302e9040100000900
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block76 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],271,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 161 0x626010ceca503000551010ceca40406b69707000501a20106b6920404000007000556010d6b0136d7041610203012090430390502010c05010003031bab0403000003031d0008150109ed020005080109ec04020400061001072f01f90401000005000501010307061c273f0308081b0185301808010e11000701010c140108bf040100000303080009010100030307b10403df020100030303d8040300001300
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block77 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],155,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block76 (.cons rankEightThirdlatecomponent_107Block75 (.nil)))
      13 116 0x3031047374119150b1029037e576a030e1100070e010f6c01b5040103000b1501a50100061501a404020300052901053701029f0203000542019e04020000020110072301160420090f5c04051319101600052601080030090c4e1812051318240c010c0f00140101000303028f040100000900
      (by decide) ⟨77, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block78 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block72 (.cons rankEightThirdlatecomponent_107Block62 (.cons rankEightThirdlatecomponent_107Block61 (.nil))))
      22 232 0x30306eaccb30141f8079b0b0006270101fe939d02acd5c102c3f6d30301fdae0e91030300890288ebb7830125cdf43dd021000601c8010a2d010000030301f50401000003030c00051d01d902110e4401b00d244748301719010c05020000030300800303070001ab0210100e596f01186102584d190c0501a70203000001a302010000019b020401841c10321f11065a450e0a30200c051005020000019902150c203c3d0182093f1830170d070401011005019702090401a34d1a0a1c019f230d240b01010e05047e001201010c1b01038ee6edff011fb6ca38ab030300890f000b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block79 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨89,2,true⟩],185,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 178 0x3d7a3030006019501d7a204062f4d18250473013a0b02010c050100030301ebd104041a0008130106df0200061d01de040200000500064301050d01a70401000006890700050f01068804020400051301f50100061301f40402030008490105bf020005080105be0200071b0180030300800500062c0104c3020005080104c2040300050901000003a5020500050a01a40402000000000303039704010d000901010002fb020000030302fa040200000e00
      (by decide) ⟨92, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block80 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block79 (.nil))
      14 158 0x3030080040007270100800200061f01038f04010400050701fd020200051001fc040203000a6101030302e9040100004e05660c0c0e0703301a0a48180d0e00000002018b3203214835380824000733010228092776080216774306010c0d00063101050081030308005c0a1701832a0f03074c1a6b39211001021019001601010001b9024c0725080a18500f11020a0502001200050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block81 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],243,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 197 0xd1205660f0c623901d51d050345030e1000051101100d065163570202c4050e0a0c000518010918096b24121f2a111236360b2b2c0406011213000f0101054b019104010000033d46300c54210324083f020c00000015000a730101ab292709061c0b01bc2a0136010c0f00085b010d3a0102850200053a01028404020000160204131935020c01ca42060113000612010577011f02140e111b3632490c00000000110009210101ff020000030301fe04020b000501010504010303080300080101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block82 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],243,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 251 0xc01a40107accb0204000501cc01acca0403d6b1060005180103d6a50404050008420101b99d045cd70600051f015cce040304000a680136ab020005530136aa041ba305000522011b950404000006000820010a43012ab10415990500054301159804030400064f01008002000825011dd102000a0184011af302000551011af2040204000e770111b50408dd050005770108da04030400062401030308c5040006180103030803000d4901078d0401040006210106d1020300052001d00402000033571010054e150b07360e030c120005080108180106bd04010000030300800a000b010100030305dd0402ef020100030302ee040300001300
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block83 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block82 (.cons rankEightThirdlatecomponent_107Block81 (.nil)))
      14 166 0x3030303079b0600051701079a04020000010700810a00073e01b30100063e01b20100063e010d3a2a203a18024002970906010c0e00060a01077401051701db01000646010801000730010681020005080106800402000003030800072101f10401000001870b0418107d3301351204050c0014000d1601e5040100000303008000000b000a180105a10402d1020100030302d004030e0007010100030301f3040100000900
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block84 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block80 (.cons rankEightThirdlatecomponent_107Block78 (.cons rankEightThirdlatecomponent_107Block77 (.cons rankEightThirdlatecomponent_107Block73 (.nil)))))
      21 181 0x303008004000f01d001062912440b262c221701010b000546010d261d3b052b470d0c0900050e010f0e3509102d102e18010a000a3f011f20450c29060c023a10370d48010e00000001fe01d76b020d021102100e06010c210007150101f4035c01a00e1f019e1f04140a0e000b2b01170542155c1e2712133c0189360f26010110120006010105040103030803000701010e1201019b040104000e0e010501010710010303030307000303070900060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block85 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block59 (.cons rankEightThirdlatecomponent_107Block40 (.cons rankEightThirdlatecomponent_107Block39 (.nil))))
      22 1193 0x29bca98f482c90889f3bbfdb0ad02d8d193ff908f0309de02cd030300890303200008098c01109ab0f891c5d955c6c7fdf39d0eefa3e895df9f0306e102a119000808a60178071409243e341201ea7e47020c0e000508010701000708ca01080003030000010700810a000a08b40101a3020104000608a60173020b02013006190c1e6c1e0b020c05020000030331aae1b9689ecacd0183d8bf9703649d08f227000603a70102ede3c0b1108bdcb38502c0bc80d90fdeb4f3ad01e5ed81a90f83e5f3fd01b8c5c1d10ed6beb4a527dd929aed0cf3f8f5ed27afeadb950cc6d1b69526d59bdbe50bec82b6e526a7f49c8d0bbedaf78d128dd7b0b71fabd0a38b11e0aff0df1efea8e3b31185e0f1af1ea3d9e48310d8b9b1d71df6b2a4ab0ef5f3f39f1c93ece5f30ec8ccb3c71be6c5a69b0dedfdb4971b8bf6a6eb0dc0d5f4bf1adecee79308c6acf8ef15e4a5ebc3089985b99715b6feabeb07beb6b9e714dcafacbb07918efa8f14af87ece305aec9bbd712ccc2aeab0581a1fbff129f9aeed304a6d2fccf11c4cbefa303f9abbcf71197a4afcb17e6a0e8f5258499dbc917b8f9a99d24d6f29bf116deaaa9ed23fca39cc116b182ea9523cefbdce914cebdabdd21ecb69eb114a195ec8521bf8eded913c6c6ecd520e4bfdfa913999facfd20b7989fd1278694d8fb0c9cfbb3fb26d8ed99a30befd3f4a325fe9e99f30b9584f4f325d0f6da9b0ae7ddb59b11b6d9eec51ed4d2e1991189b2aeed1ea7aba1c124f6a7daeb0a8d8eb5eb10dc8aef954f02acd90fb30391000604950131fcb4b10107868b1ad60a00072a01f4a8e7a0a3011f9c04fb0303008914faaded8b0fbcc589b723b9fdd4fd030ef0b426e123000603ed0103eef4aacbbf02d9e5ede1b32fc8f48d9b05bbc9a2fc9f05f38fdec2f304de81a1d8e702b3e4a884cf019ed5eb9ac303dab7dad8cb02c5a99deebf1b8ca49aa705a78cd389ab05ded38ecfff04c9c4d1e5f3029fa7d891db018a999ba7cf03d099b2df9102bb8af5f58510edfca0ed059ceeab8ff105d4b4e6d6c504bfa6a9ecb9029589b098a17ffaf3ae9503bbdce2ec9d02a6cea68291069dc09887890588b1db9cfd05bff896e3d104aae9d9f9c50280cce0a5ad6bbea3bba10392e3c386b501fdd5869ca905f4c6f8a1a104dfb8bbb7950596fef6fde90481f0ba93dd01d7d3c0bfc542c583d5b902fea6f393c101e998b6a9b505e08aa8aead04cafbebc4a10582c2a78af503edb3eaa0e901c396f0ccd12e88b3e2c502f488cb9a8701defa8eaffb05d5ec80b4f304c0ddc3cae704f8a3ff91bb03e395c2a7af01b8f8c8d39723ea8be98b02dfcbfba79301cabdbebd8705c1afb0c1ff04aca0f3d7f304e3e7af9ec703ced8f2b4bb01a4bbf8e0a30fadbbf69702d5add3add901c09f96c3cd05b79188c8c504a282cbdeb904d9c987a58d03c4bacabb81019a9dd0e6e9058f93fcdd02cb8fabb49f01b680eeca9305acf2e0cf8b0497e4a3e4ff3cd5cfc3b105c8d5feb2b501edc7aa90e74f2cd19d43920302008900001ea4cabee3010185f3d874a503e70008370102f78a86d34fd4e7c301d7e0b7cd031592a22e9a0303008937d6befea9579adfe2dd3ad0f39c8f030391db8a01c9b603030089330009010105040103030603000e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block86 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨71,2,true⟩,⟨97,1,false⟩],171,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 140 0x30304000e4d01109b02000a4d0103030303560cf5032502e302a0029e01e52f0c02010c16000d01010b1401af0100061401008002000a2f01049104010400071901800100071b01c90100060801c8040200053b0103030200080101052d01df04010000210201110a0f1a0c3f0a331d100101011016000e01010002c3020000030302c2040200000e00
      (by decide) ⟨85, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block87 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨71,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block86 (.nil))
      13 1165 0x3030200051401c304010000030303030700000c0007400102b50401000001db0a03100105496901b41c081300052401330f2103252014018f25250a0c000736011a352a303001b436191e3401010c00000000120005040103030800019f033324180b0259340202342919280101011218001101010507dd01ab02090417153b481d2b0b01020b0c0501a70203000003035e9787f95db382ad5d80ffc7030194d50b922a000807aa0102aec8d88502e88d889103db95e8a90494da98b506b4b088f106edf4b8fd07e0fd9995089ac1c9a10ebffeeac90ef9c39ad50feccbfaed10a690aaf912c5e69bb512ffaacbc113f2b3abd914abf7dbe514c8d9f3eb15829ea3f715f5a7848f16aeebb49b18cec1a4d7198885d4e332dd8edf6ca1beeb0791dee09307cba3909f08beabf0b708f7f0a0c30b97c690ff0bd18ac18b0cc493a1a30cfdd7d1af05ec99deff06a5de8f8b0798e6efa307d2ab9faf09f2818feb0aabc5bff70b9ecea08f0bd892d09b11fdcff1c312b794a1cf13aa9d81e713e3e1b1f31683b7a2af16bcfbd2bb17b084b2d317e9c8e2df1886aafae518bfefaaf119b2f88b89248b94f902c3e185b502fda5b5c103f0ae95d904a9f2c5e50acfafe78d0b88f497990bfbfcf7b10cb5c1a7bd0ed59797f90f8edbc8851081e4a89d10bba8d8a910d88af0af1191cfa0bb1284d880d312be9cb0df14ddf2a19b1597b6d1a7168abfb1bf16c483e1cb16e0e5f9d1179aaaa9dd188db389f518c6f7ba8118e3d9d287199d9e829319ba809a994f03cfa813a7030203900006049401698fd6a1010b89bb21b80a000604820128faca9b1a8ddff730cfcb9d0317b0b630cb03030089019396aaa1cf019bdbbdb3b301ace5e3d6fb01b5aaf6e8df01e084d6c1d301e8c9e9d3b701f9d48ff6ff028299a388e302f9e1af81db0382a6c293bf0393b0e8b787039bf5fbc8eb03c6cfdba1df03cf94eeb3c303e09f94d78b03e8e4a7e8ef03ed86f1b1e103f5cc84c3c507aed0eadd0ff3e3fcc13acdc3d5b54392d6e799549cfd8ae15ce2909cc501d4aa9c95bd01dcefafa7a101edf9d5cae901f6bee8dccd02a198c8b5c102a9dddbc7a502bae881eaed02c3ad94fcd101a298cbd9a501aadddeeb8901bbe8858ed101c4ad98a0b501ef86f7f9a901f7cc8b8b8d0288d6b1aed502919bc4c0b90388e3d0b9b10391a8e3cb9503a2b389eedd03aaf89d80c103d5d1fcd9b503de978feb9903efa1b68ee103f7e6c9a0c503fc8992e9b705a6cbfeeb16b0f2a2b31ef685b49749cfe58d8b5294f89eef639f9ec2b76be4b1d49b01e3acbdcd9301ebf1d0def701fcfbf782bf0285c18a94a302b09ae9ed9702b8dffcfefb02c9eaa3a2c302d2afb6b4a702d6d1fffd9902df97938efd02f0a1b9b2c502f8e6ccc4a903a3c0ac9d9d03ac85bfaf8103bd8fe5d2c903c5d4f8e4ad03c9f7c2ad9f03d2bcd5bf8303e3c6fbe2cb03ec8c8ef4af03f0aed8bda103f8f3ebcf8503fd96b597f74f4691a45495030200890000078bc3e3e30101d2b3ee0191e303fc0008370101ffbec1f339df858b018c80b7dd03219cb339f60303008903fb88caf92285c293bd318adef7df0304f79bca01fcbf030300893300090101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block88 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 200 0x2000616010c01b30109f5040100000303030301c2093016181a10771d4c60080c050e1a0007019201051c01cb1e08230a028008423202020f00116a010a8f02000513010a8e0402040008500108cb020300057001ca04020000030324010c2225018b040181652701363616000728012a01ab355c1532019f02240c06010c0f000514016c0839481310034671064e3204010e0f00060101123201b1040100006a53071003060b481b0602020c12000608010712010801000e0101000303029b040100000900
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block89 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨71,2,true⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block87 (.nil))
      17 114 0xa6701051c01800100060c01099b0401040008120106e30403000531010001000a3501e30401000003c9020800052801c8040200000006000b4d0101cf020104000935010927010825014c20074c193603476f01f736010c00000001070081150007010105040103030703000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block90 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨71,2,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block89 (.cons rankEightThirdlatecomponent_107Block88 (.nil)))
      14 313 0x15f5f2e4c72b8ad780eb35d5898efd0342c30694030300890303061b000702af0100000200050d01bd0401000003af0700061501ae04020000050009028c018f0200000303038e040200002a26590187016b2412137c037a3836363710000000050197019c080f3a020c1101e82748242301011035000801900107008103000501880106008103000a1d017b0201000031464d0101d21e0202df01990a0a13000601010b56015d0201000016190101825c0f252601ff1e01120005370101a21207152b12284448481d1912010e000000017047480c0c600a0e300e0a302c030210000000477837181d7050323a1503010c0000003700083f010104008103030807000730016d02473b2f0c0e14655a02020a056b02031100061801550211200413050c0b0d018f0804010c0502120007010100030306000500
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block91 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block85 (.cons rankEightThirdlatecomponent_107Block84 (.cons rankEightThirdlatecomponent_107Block83 (.cons rankEightThirdlatecomponent_107Block90 (.nil)))))
      20 218 0x168594edbf2497bbee832ba0cfaea50356a006f503030089180006060108040103030600122f170f171919566106020f00054f0106230f1a3601d14401030a000525013d16170113050902010c0345303018170101120000006601a701031c08040301010a22000b68015f02c003243f030801840188366c010c000000019201bb2e1416018a382b090a6269220006150101a1083301ce7218605301b635180303010e120009230101060200061601072b010706010107008104000c200167010005070166040200000303030308000303080e00160101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block92 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩,⟨109,1,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 160 0x3030189040008550109018001a6af8c8310b5cd96ef05bcc4b2a50310f7cf2bdf030300891800066101082e01060925590c03021215170b473722160c02021213000541010800000001830201000900050401030307030007490101e0e9ffc9010995a620970303008902d5c0c089950107e791bd02d0811d000a21010303059b81aec905b093f2cd05badd94cf0332e6ed4be2030300891b00070101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block93 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 97 0x8240108010005100101930200095801113c010a3801018d0205860204d501de02be0e16029a0602a10a05020017000504010e1e01080c0101910201000003030303070b000a01010003bad0aadce70108dcd0bc02d9d403030089000000001700
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block94 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block93 (.nil))
      14 1302 0x1c8f8f78901d1abdccd01d5c58faf032ac005fa1400063e0102880198008201d28d82c7017fc00aa90303008914000705c20194e3c5010183fc0ac0090006048a010303000006be8acf01038bf612980e000c04860108cab68483d504f9d4a4dda10c89beb9cc9908b8dcdaa5e504d6a1d1a1c10185bff1fb8d0895aa86ea8504c4c8a7c3d10b9fa6bf98f907cec4dff2c52d81a1a5dd0b8dcd95bb8907ab928cb6e503dab0ad90b10aea9ac1ffa90799b8e2d8f505b187f385db01e0a693dfa708f090a8ce9f059faec9a7eb01bcf3c0a3c70c9dbfb4b8f304fbfbf5ec8b01ab9a96c5d70885f8ae9aff04b596cef4cb0bc580e3e3c307f49f84bd8f0491e3fbb8eb41829c92b707d0ecb181af04808ad1dafb0dafd9a4c5c709def7c59f9302bdb486d2ab0d9dfffae7d709bbc4f1e3b305eae392bcff0cfacda7abf709a9ebc885c301d39c8c9f8b0cb3e880b4b70592a4c1e7cf01c1c2e2c19b0c90b5acf8d708bfd3cdd2a3019e908f85bb0bfedc839ae70a96ab93c7cd06c5c9b4a1990dd5b3c990910a84d1e9e9dd06a296e0e5b902d1b581bf8509e19f96adfd0690bdb787c90ceb9bcedcf1099ab9efb6bd01f8f6b0e9d50cd9c2a4ff8108f7879bfadd05a6a5bcd4a90cb68fd1c3a108e5adf29ced06fcfd82c9d303ac9ba3a39f0abc85b8929706eba3d8ebe30388e8cfe7bf0de9b4c3fceb06c7f185b08302f78fa689cf018edeb6b6b50befaaaacbe104cde6ebfef97d858cd8c50dc681f0c18b09f5a0919ad7088cefa1c7bd4f1490048d0302008927838bc90102fec011f003ea000601c8010ab280cd0109a3e21fc10a000616010601890122c3d4930108fbc01efc0a000e05b1010287fce7ccf10107eb02c703030089019f02064e3624170c0d1c0b10682a02010e05019d02032600064001010b8602c80695715403aa0602a0018a06010c1300053601080000000197020402121830270d431805080b040b0107010112050200000193020100000303072700070101090497019a7e008214c0ab8ca104aa8287c50beca6fd970312f6c22d8003031b000803f10105bc988eff01998aafbebb5b9983ada301eee79adcdf0286d2d9e9eb359396a99702dcafc5888f018af081c7bb01d4d78d9f990397c9dec502aab3f8bdbd58f4b4fce970dff489f50284ae8bb9b101c6bcdfa89902da8af6d7d5028dff9ccfbd3cbfd98ee902e3dc87ede101929cc4ad8d01aa8883ba9902bdd69ae9d501ffe4eed8bd2ea5ab97e9788cb6efc7028bdace9f8301cde9a28deb02e1b7b9bda714959ddaa301a7e3b589df69f288f8c701fdc0a0a88302c7a7abffe175e7e8bf8d37f6bcadf501cbc4d3ddb10295abdfb58f43ec9bf4bb018dd3a7cc992746c707d7030200890a89fa9de301acbeb1cf07b0fdbac50338e3c64df8030300890000019dfad0c30120c2fb3afe0303008969e3e1a89325ae95d2bf6cc3c29397288df6bdc3728383e99f2dcdb893cb74e2e4d4a330ad98fecf7692d589e531dd89b49178f2b5f4e934bcea9f957eb1f7caf139fcabf59d018191d8b5f53cdc8ce0a1018ef0bccd894abaf0f7b50191d09db88d4d9ad1e2b901978fdf8e9552da93b8c10199efbff99955b9f4a3c5019b9fb0aedb56e9e4d987019dff9199df59c9c5c48b01a3bed2efe75f89879a9301a69eb3daeb61e8e8859701a7cea490ad6398d8bad901aaae84fbb165f8b9a5dd01abddf5b0f367a8a9db9f01ad8de5e6b5271a95f1b504d6d9030200890003ec00052401030301807400820beecce1e90101aaaad2018780030300890303050003030500000000002400
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block95 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block92 (.nil))
      14 262 0xdb7d08ff7e4db0102fd01cb0303008902acbfe4a90104c1d11696030300891f000701aa010a01ca0191d6b7cb1decdcdf55fcfe8d03268305e51100063c0101d001920082789baef501728a0a84030300891300072b0187dc8f01768b0a9a08000632010303000026999ecd0102e2a111d70e00082e0106680101c3018f00821cd6979f0102d6a011b01000064e010bd9a6870108a6e51ed00a00061601061f015bbb85b5e301368506f4030300890303001100050401030305030007470106fecfef07a796fb07bbbac10303cc8e15ae12000624010001000504010303060001978af68101d8b4b0a501f9898db7031c9305af030300890000010700812200170101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block96 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      8 488 0x4aa6ced7c50102c201b40a000602c101000002000602bd0102fc019f008201e6d28ff101018fb70ad111001402e701368484f8ab01f0b9c983a33edeb689bd01a3fb9dcd019cfca1f2cd509398abe101a5d6d383df0186f9b5cde701dcbcf0a5e549befae1f701bddfd2efed0b16d2049d03020089309290df0103aea512b650000602830103928897039295a30392afbb0392bcc70392fe8303938b8f0393a5a70393b2b309c6d4d109c6e1dd09c6fbf509c7898109c7cabd09c7d7c909c7f1e109c7feed09c9b69509c9c3a109c9ddb909c9eac509caac8109cab98d09cad3a509cae0b10397cb9f0397d8ab0397f2c30397ffcf0398c18b0398ce970398e8af0398f5bb09cc97d909cca4e509ccbefd09cccc890399b6f70399c48309cce6a1270285dc0eaf030201a4000a01a0016482ecf5010a8aef1ff50a00082801072401f282c8dee10109ae02db0a00050f01b6d8d8ad01078cb21ae20a0007018201066401bc0183008203a1e1fda70115a5962eaf030300891400064901030306000400063b0108e6fdd507b78ee906df97b30354a408930303008901a2e9ef95013fefc350a8030300890000019ce6a8930126ecdf3ed131000620010601000524010303019679008208f9d7e6df0101bfcecb018b8e030300890303050003030500000000002400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block97 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],97,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block95 (.cons rankEightThirdlatecomponent_107Block94 (.cons rankEightThirdlatecomponent_107Block96 (.nil))))
      14 792 0x30301997900821ac9d194ed0101cbe90cd712000c4001060c01093e0106068201800303070001070081000003036a67008202a39be9d69d0104beebe101f0fa1f000705b3010505d60168660082030306000704e8010905bd010b80e7b58add9b0103fb01e40303008905b8efcd04f5cea501d1efb70301ecdb0de6030300897cf6ce8f0105c69217f33000060483014edcbde555b9c4e91cbdeca3030bdb9922dd0303008907cac4beafa12df9c3b1dd0281b5d3f7f502eb93dc9b8106fbea85cabd07e5c88dedc901b2db9b9391029cb9a3b69d05deb59480f506c8939ca48115a6a9c9c97f84b1ecd5058fdadb9c9105f9b8e3bf9d07ccf4f485b530a9f987f104e8adbee9df05d28bc78ceb07a5c7d7d38308fcdcd5bf0499d38684fb0583b18ea88706d6ed9eee9f07c0cba791ab02fc9e94bbb303e5fc9cdebf05b9b8ada4d706a396b5c7e302adc3dbd6cf0397a1e3f9db04eaddf4bff305d4bbfce2ff07aaa8c2ffab0dddc881e701e199d8c7ff02caf7e0eb8b06dbce8a9ac707c5ac92bdd30192bf9fe39b01fc9da886a705be9998d0ff06a7f7a0f48b07fbb3b1baa35ee8b6bcdf04efbedfec9b05d99ce88fa707acd8f8d5bf108dfdd7fb04c891c3b9e905b1efcbdcf50785abdca38d07ef89e4c69903f9b78ad58504e39592f89106b6d1a3bea907a0afabe1b502dc82998bbd03c5e0a1aec905999cb1f4e10682faba97ed028da7e0a6d902f785e8c9e504cac1f98ffd05b4a081b38901e5fac3f4a702cfd8cc97b304a394dcddcb058cf2e580d70197a08b8fc30280fe93b2cf03d4baa3f8e704be98ac9bf36ff2eedd9101d9d0f7809d03ad8d87c6b50496eb8fe9c148c5d2aadf01b2a3dacdeb05eaa7a0afd94f2391cd3c9403020089000023d9ceb08d0169b4e7689903fd00061f01000002ebf09dd702ecc287ab02eceafc950302bc9eb501b4bd190005270107040106000303018275008202a285c307a4dfef02b6f5a50301b5970ca703030089000003037e73008201e0bbe88fe1011af2c235d233000612010500000068fbb30167e409a803030089030303030700030307007b02011d000a0c01030302000f0101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block98 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨89,2,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 288 0x51001051201048d0200061201050197010501cf0102e3040300054e01054201ff010005080101fe0402000500092b0101ed02020804130d182d0e0d0827121e0f2101100501e902031900050197018001000649010303070300060e01dd0201030005018301063901c3026c0d051a1c03771944020a0501c1020a150d0e018f0c320214242401150d23010101120501bf0205002b000504010303050300065201b90208592f0f040227200d2101010c0501b502010b21062c070f7901010a050400000000033601a3660743226c3b0d061608010e3400050601070000000303000003030800010600811000082c0101b5021749019d140f30181701010a0501b3020300000189375b10070150040a0f636d0c24000e0101007b020100000600
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block99 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 132 0x18f020100000600071c0105120108000303080000000189020100000e000a630110370c1823080a1209083724242422010101120000000249096b37082d04203f03070c2300090c017f020103000a0101081a01008002000818010000030301850401000003030080030303030700030307007d02000003037c040221000d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block100 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨59,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 183 0x1e10201d91a0d0d18223f52301206010c0501df020316000b69018008356d1266234602240308010d00051401018533010762340a01823411011503010e110009780101d30201000500066401072801080001070081000001bf0201000001b50201870c4506191701a74812070a05022000053201052e010199026a440e393514111901010a0501970203481b01c4100308150f0908010c0504000001950201000003030700030303030733001a010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block101 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block100 (.nil))
      17 128 0x30303a9f4fb04d58fc705aadced0301faa10e860303008901d5aaf4c5012592fe3da00303008900002900094101db010010410101c302600b550c064a3b019917040c0d0c0501c10201dc1f611e018d070c1504010a0501bf02052700080c01019d0201000003030303070003030e0014010106080103030200050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block102 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 121 0xb73010f4d0102850200050801028404020005000b6e0105060a1a17060228180d012f090230120601120000000c342c0d030d060d18190a2100060101053c0108000303080500060101061601e501000816010a2a01030301b104010000030300800c000e0a010606010303070003030707001c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block103 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨79,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 169 0xa019f01090345115a010110010c051d451c47021000000014000b2701fd020418010e10100803052001010e25030402010101140501fb020300000303082100063c01ed0255028601f7058601e202c13004c108050213000e320108002d022f18030b0b060d7004090c0f000b4f0101bf0201000001b9020100000c00140a0106040107000303030307070005170104c1c1e2c8950102dcbf9b01e3ef030300891200190101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block104 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨79,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 176 0xa0199010800104a0a034a120e040c3f216606010e0000000015000526010c01a801030302b1040106000b350105310101060081040007019a01870201b7038a03fa02cd3c029c0401a51b5f01010c05028118000c2c01080003030400063d0101c50202f405f20305a602bc01c0260a30010a0501c10203001900190601030303030705000716010fc28bcadb0104b4d219d1030300890f001d01010002b2828a910113c2fe2cb30303008900001200
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block105 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨79,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 396 0x303000002a5060005080102a404020400076e01080c0c071d592a018a070b3004150e00100006029701612c2405130408276938040d0c0d000601a501060081030006019001028f02010204060a18022e17180104060e182f0a0a0e0a01041605028d0203000001ff02681801ea0c01bc10ab4801080501fb33000601c001070001c90201fb028a541002bf02a802a004a818010a0501c702020f4e280503010c09320b0d2f020e050400004a1d132d020c3a14331210190c020e00000004bd2a04e4049802ac02ad1801e83802a10a5100060101053301050100063501c1020412163032111d1c130a1e0304020e0501bf0203000007251d236408010c156e2401061e0e00000003032c00092f01b5020a010204100107100404040c0b0d170c05080101020410182e220d031c0501b3020300000303082900052e0101b10201000001a50201a804b902a3018a01f82804c0028d031001c04818010e05020000030303030729000720011de0fedb8302bba5a3ef18eab493a50305f4861dd5030300891900190101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block106 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block102 (.nil))
      18 209 0xaf4f0e506c0dce90ad9eec3037f880a81030300896af68b9b079bc790e702b3ed85cd034eb6a758ff03030089000002a7023200053c01a6040200000303070010145f2a333b224404250a000016000530013001080345030522140a0d43245a11021011000f2b01028f040104000a5d0108000c2c0b155901230901a22e0a0e000d5d01030301ed0401000700083e01b7020e090117033e031c0b0c150202010e0501b502020108042033200c40011f2c03020e0501b30205002a000d0601030303030700010700810a001f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block107 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 276 0x30316adb4a0ca8b1486d4978f9737c6bcb2b7dd03038b01c7030300897cc886c5f5013ada06e7030300890303050000005acf82f326eb819f0cf980b50301b08e0be40303008947000658010a859fcb010183c30a97030300890e00096c0105640100000c9d0400050f010c9c02000642010bcf02000508010bce02000642010644010f059d160ed01507800280700e030a0f000901840100000200050f01d90100060f01d804020000000006c1090005080106c0040204000c1a01010300810400064c0103910401040005440180030307000303030343e5ef01299806f60303008912c7d5b5cd017bc80bff030300892300180101061901030300000d8cdce9a5015196c35ac6030300891300050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block108 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block106 (.cons rankEightThirdlatecomponent_107Block104 (.cons rankEightThirdlatecomponent_107Block103 (.cons rankEightThirdlatecomponent_107Block105 (.cons rankEightThirdlatecomponent_107Block107 (.nil))))))
      14 315 0x30315e5f5d92df4f59d20afc69f030490aa14b514000621010bb8e69101038ac911d20303008905c886c5ef0101f3c3cb019cea1b000a01fb015e93ae8b010cb0ff23ae0a000b0288010601e501022e482813031550041e0624240221010112000014000a01a101dd0100080183010c06121a0a0c19018e241a2e10141e061000052601020204122b1a1a0b2447032502070e000000060705254f044b0a1a29211e24091b011000000026000760010600810300082e01084c0112a0aa97897ba4b7cd10a9e1a7ef031a928d33b1030300891800060601071e01bd04010004000504010303070300070a0108010009260102a3040104000618010198ede4d0bf010c86ac88038ad7030300890000001500052501030301e8018c00820dfcefebd10101eba2f6019a93030300890303050003030500000000002500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block109 : (⟨[⟨3,6,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],241,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 245 0x3034807a003b109c82402e3281b0a180601e00c3a4849101800090101052d01970401000001c70dc40a3101d27e01ee330812000801010b019a010387020300055201860402000501c9010800210421471a0a01170d0203201e286006050212150005140106420d3426210d19060f2654180d0e0f000d01010d6c01f701000d6c01085601d30100065601261f6f2506341c140a1a014602010e000000019742191d101a1b3e113124010c200007270105000000018420102e112351181e0501010c1200050901010600810400080101051b01d104010000030303030700030307000000000002b5020000030302b4040200002000
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block110 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],145,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block109 (.nil))
      14 178 0x303020008250118c7020005080118c60402040006680106140116f704010400061e01070100097e010cc50406a90500053a0106a204030000030303030080030300000000069d1400050801069c040204000c5b01058b020300054c018a0402cb020100030302c50404000003030080193f131a2d2e3d27212521040c000022000d040103030803000a0101051401030302810401000700050401030305000000000001f1020000030301f0040200001500
      (by decide) ⟨72, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block111 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block110 (.nil))
      15 138 0x6018101700b019d6d01165a4a3e230a0000000107008100000624660b21026864028e7e3b0706010e2500052d010701000f690101fb020300051601fa040203000a2401070100085001e904010000411f3209252b062f0f220a10000510010a1c01070100052a0108100101050081030307070005040103030803001001010003030191040100000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block112 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨89,2,true⟩],171,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 155 0xd018d01a2725938466b2512060d1200064501019016685c0f2b6e1b5f1f5a2423020e10000710010c0101053701d1040100000303030308000c3a6d44221c083f213c30310c18000825010f580102b5020000030302b404020b0007010109200100003c1136632c330f4e21051f036c010e000000030305170005040103030800019f1878140d05311f077c4b130c1200120101000100
      (by decide) ⟨85, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block113 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block112 (.nil))
      21 170 0x303020005019d0101000003000625010501000731010fdd0200084101000004e9020500051e01e8040200000500060101062c010d1001ab0401000005000a1601048d02000716018003030000000600052501030303c5040100000303000002e10e00061901e00402000400050401030305000000000002c10a0005240102c004020000000001ab020a4f180c19061d0d0b09081f0c0604010101120502002100050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block114 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block113 (.cons rankEightThirdlatecomponent_107Block111 (.cons rankEightThirdlatecomponent_107Block108 (.cons rankEightThirdlatecomponent_107Block101 (.cons rankEightThirdlatecomponent_107Block99 (.nil))))))
      20 192 0x303000001c7020108000b01d801081f018d0229460b3f1f18193b22080f3225010e05018b1400066901057301850202a3113405130c180c3001a404010c05018302030000010600810000001f00082401910201000400093e010a0568014703180b3a2f012e0e0d0e0f00073f01018b0201aa020e1f0b0d3956180e0a010c05018902031600054001800303050005000840010181021c306738041a110208057f020310001c0101060601000000000303030307000303070d00060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block115 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 236 0x854010601e30101a702147502480510710a2c1d0a0501a31100065e01030307000199021f3e6a2d1c34064f040101010c0501970201e50184150e180c0d0f080d3b052b022e0d1005042d000661010901ab010a3201a9024853410701240831170318010c0501a7020314000a7e010f2c14018e691c07020800000c00084b01a102072909250c1c2b0d23010c2404090e05019d02030000030300800303051f00094201474654312d280d1414020d020c0000000b1d25327e03240617080a00001d00060c010600810303080600051801019502010000018f0201000b000504010303070300100101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block116 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨59,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 196 0x52c01a30402000b6e011d181b53035f795a1e010a0008700103030803000901c201028d040100050006018e01073c0108010009018c0101eb020b3a025e0702424e40010a0501e902096d0f3a03580e09470402030c0501e50205000001df02012a00054801054401530a01b401990f31161318070a0d000560010800000001b5020b58091a2840421b1c050a0501b30203000001af020219491844600310321501b3140c050200002e000a0601030303030700010700810a001b010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block117 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨59,2,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 222 0x30302c6019a0082029390fb0146be07ba0303008915000b18010300020007220102a3040104000a2f0103811a1003019e054c3906250a0d0008310105290101fd020005080101fc040200000303008003030700018f21637718112901c2105c24250c1d0005610103030500000001bf0800053301b7022e0a18516a5c4318441802030c0501b50219473b020180402e31014710090c0501b3020500000106008101ad0201000001a9020d01941326151f01d0012f1818010c0501a702030000019d02014f002101010054f6bcf3012899e73fdc03030089000000001300
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block118 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block115 (.nil))
      13 108 0x1a70201000006000921019f02042a030704080e0c192f30190c05019d02030000030318000932019302010000018d020100000b00145301123501019b0203000518019a040203000818010a1a010303018f0401000008000604010080030307000303070900120101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block119 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨73,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 163 0x30302000501b801bb010005080102ba040204000e690108000b24160d0f03120d032c1818160217021013000d7c0101ed0201b601e002cb01b801f702e02021080501e902030000050509375120050e5347021f1e080101100000000303080001070081000001e3020100003d00180a010a060103030303070001b10201000001a9020110001022010293d7979da30102f991c801ed86030300891200130101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block120 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨73,2,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 204 0x6600105af12039c06ff019403aa01e83377160e010c000000181503020e0818540f220a240c23000512010e240d1a1950073f1520201a06010e0010000c10010106008104000a018901030302eb040106000a2801080100056e0101f7020408240629240c01041d0f042b0f08010c0d12050200190019060103030303070001b702050718372809280c1212130414010301100502000001af0202e50d01d006e101f603a5029c0402881206010c05023700101f0104a2c4d28b010595a41bdf030300890f00190101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block121 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block119 (.nil))
      14 122 0x3030200092201d70401000005000852010501010301000f2e01af0401030005010105340102e1028f01912e0102e21e01080d000f01010508019f040100000303070006040107010009040103030803000b160102d5020000030302d404020b000b0101000f908fe3e9010d858eaf039aca0303008900001400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block122 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨73,1,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 282 0x30301070081060007018001fd0202800c04c0028602e903e04831080501fb02030000098b49018203b002910e1d03fa03da03b10a000000470f2c1c1424023c0b2336121f020301103d00096f01113b12111f3c0c010205402410142422010212000000085b01b305a1029e03e47603b060310a2600060101053a0105010008018401ef020202040107031d0f200311140801082701171b2c010116050200000304063c2b0460042a1b4d3012010e000000030308000000010700813900054601dd0100052001d90100060e0101060081000001c508000612010303070001b90201000001b102010000030300800303070000001a0010290101befabda539dff6d199139ffcf0b30306b2991eee0303008919000f0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block123 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block122 (.nil))
      15 212 0x9bfd5c30131cd06a009000601e6010303049f04010600056501062a01eb0401000006221d291108091215181c2407020e1400090c01050100070101052d01d50401000003030d0414241f032501060e35400a6602180c01121a000c6b01a1010005080103a00200084c0103030303010400810800072d01f90100062d01f80402000004060c0c24551b0809020d02222402130e0b19361003161c0009190102d9020005080102d80402000003030709000e01010003adf0ae8f07e4b180ab09ffd1a9b9031ca58f35ba03030089000000001e00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block124 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,3,false⟩,⟨59,1,true⟩,⟨73,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 165 0x303008000002cbf08000508012cbe040204000928010c1001bb0100061001067701030305ab040500061601800303070400092e0102d70200063001000002bd020104040414020f0f7f0110260a3d022b05080818000635010901010301f502010000030301eb0202a03b03e7069402a15f05c03002b55302020402c03804020101011405022a001401011625012c91c088cb010185dc0cbc030300890f00150101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block125 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block123 (.cons rankEightThirdlatecomponent_107Block121 (.cons rankEightThirdlatecomponent_107Block120 (.cons rankEightThirdlatecomponent_107Block124 (.nil)))))
      16 372 0x30334bde787defd3d9ea8c68e9141cec9a5a5db03038c01cf0303008902b490a3013aee078a260006180107d5879568e6ec8952a7d5830301b0cc0ca112000c16010bcedffb010191b20b830a000c02a401070100051d010000000012a9ffe7930152f6815e980303008913000a0189012cfb97e720e6c8b31adca0d903049bd9159e12000823010ca590d10103ce8d138c0a0005019601cdfce0d9010287c5d101a30b000b01c00167aef7ed010db3a224e50a000d01cb0105060107000303030303eb07e00192395503c8601802940801ab1960010e1b000b010108780103c104010400076c01e9c9e9a10116eed430870a000a57010bb3e2c50c99eeb90cccf4b3030194e80aeb0303008906a6f6aacd03e19292c10697ee87ab0354efaf5cca2b0006220101cff4cda30144cbfe539d0303008958c9b6a4bb01278fab8e05c79303030089002100052501030302b2019800820ce8c188870101fece8f01a0ae030300890303050003030500000000002500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block126 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],319,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 246 0x2000601a301228d0200054e01228c04119b0201000303118604040e00053c010b42010fa304020428300f18080108090118251010040c08080114050100030307d104032100085301059b02000601b9019a040200000006000701b3010501a7018b04010300065d010107008100000600092a01e301000d2a010814018904010000050005350180000200061601030483040105000513010307000303070600051c0103c3020005080103c2020006230100800200050101030002000c1f01f70100061f01f60402000400050401030308030006010105190102df020005080102de040200050005040103030500000000000800
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block127 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block126 (.nil))
      14 172 0x2bf0200061901be04020000050005010103000200061701e10100061701e0010006170108500102d10200061901d0040200051101030307030007350102b30200057c0102b20402000001291561210b1b0827020a00000079150404054c17203c0306040c00002300071a010701000a010107040105010005040103030800210f1d0c770301b90716030a0000003b0d170a32380c7d081c001601010001ab020000030301aa040200000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block128 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 209 0x6530100000d9104000508010d9004030006018501030100051b01d90100061b01d80100061b01050f01c30401000000000a890900055d010a880200075d01087c01f301000a3a0100010009240106cd0200060e0106160104a704010005000504010303050300050101051301dd0401000003030080030303e10d00061301e004020000000600062101c3020000030303c204020000071e114909261f01904f01a508301a0006240103030803000a2201db020100003f1d063c12070240660512130c12000e01010001cf020100000700
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block129 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block127 (.cons rankEightThirdlatecomponent_107Block125 (.cons rankEightThirdlatecomponent_107Block118 (.cons rankEightThirdlatecomponent_107Block117 (.cons rankEightThirdlatecomponent_107Block116 (.cons rankEightThirdlatecomponent_107Block128 (.nil)))))))
      28 104 0x51401f901000614010712010501860101cf02010005000504010a4a0132360d343764018b50256c0c010c0e000b5701029b04010400091301f7010005080101f604020400080c0101bb02010005000b06010700030304000c220116180103030200150101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block130 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],281,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 201 0x31032c05343c330148233c310c000613013e136b011b1501ac31481212010c0e000e5501c30100065501c201000655012439240c5720085915270c010c0d00051401493b3c0c33160b01330908330c010e0f0005100106152f0c37660a481e070a0b00110101051301b10100061301b0040200050b010000000002a9020000030302a804020010000d38010728240d0b0c0c070d1c1818180c0a01010112000618013f0110242402105a0f0411141f20070f02021200000000170005040103030803000c0101000100
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block131 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block130 (.nil))
      13 200 0x2000501b101800303030305000816010ecd0401040005370105330109018501c70404e5040006019901e304030300092e018000000f8505000508010f8402000617010501000763010bf102000508010bf002000617010815010aad02000508010aac040300055d0103030200072601ff040100000a4a06062d020458401030100c050e140005090101070081040008140109df04010000030700051a01061601030308a704049d020100030304930403100005010100029902000003030298040200000e00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block132 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block131 (.nil))
      14 159 0xf51701a3f018302010800000017250a6d4d15083018010a00000014064747011801901a1608040d0c000000241915511201901905040a023800081e010918011942487e1e403101cf2101bf01010e000a3a010106008104001232016d02000003036c04020000018f2f33044d6d01856c01870140120c1b0008010105040103030803000801010055022d0212150a052c08071f01010c0553020300001600
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block133 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨71,2,true⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 241 0x767010601a801af040103000a6a0105e90200063101e801000842010751010701bd0104df04010400052a010003b70300061901b6040203000601a4010303050300060198018701000613018601000613010080000003a10600060801a0040200050d0106340102f5020000030302f404020000030a2d35130f257f6b0e0218000511012b1b02030184082c07070501010c0e000506010700000300070a01060601030308000303080040682d0135092d6f330c0b550f1314011000000001c52412030193061f1d361f14040c2b0005080103030503001401010001bd0235080e12034821490e2c04010c050200001500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block134 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨71,2,true⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block133 (.nil))
      14 1173 0x303020007018e01070c0119f3040104000816010cf104010000030300800303050d00071a01030305910401000004e1020000030304e0040213000b0e0107008103000a08d50101eb023d0a2c514c202505241602070c0501e9022f1f4b3c10037b3812010a0501e50245018012012503441223120a090c050600340007040107000303029801bb00822afd989b010191c50baa14000807b2010cb4bfffcf1980fdc5d318d1c7abbf0bd5d3cba717c3a4dd830ac7b0fceb0a97fae2d716e4b8a8db1498bcf1cf079cc991b706ed92f7a313b9d0bda705def0a8e712abadeeeb11fbf7d4d7058083f4bf0ba6a2d7c117f2e09dc517c3aa83b10ac7b6a39916b587b4f509b993d4dd0989ddbac915d69b80cd138a9fc9c1068eabe9a905def5cf9512abb3959904d0d380d9119d90c6dd10eddaacc903f1e6ccb10989e887a515d6a5cda915a6efb39508aafbd2fd1498cce4d9079cd984c106eda2eaad13b9e0b0b110ede4f9a503f1f1998d03c2bafef9108ef8c4fd02b498b0bd0f80d5f6c101e6000505900101d5abfc9507fbcadf9714c888a59b1498d28b87079cdeaaef138aafbccb068ebbdcb305df85c29f12abc388a30fdfc7d19702e3d3f0ff02b49dd6eb0f80db9cef01a5fb88af0df2b8ceb30dc382b49f478ed48706edadb78913b9eafd8d138ab4e2f9068ec182e111fc9294bd05809eb4a504d0e89a91119da5e09517c3c4c3970ac7d0e2ff0a989ac8eb16e4d88eef03c2c5cbd5108f8391d916b5a1f4db4f03c4d313d1030201a70006049a0110aaa2d7010bb9c222800a0006260137a69bf731aea7e310ba8da10334b806b70303008906b0cacc81011895ef31b420000603e20138eae6ed995bd4edee8501a1a8fbefdd01c49382f0c902f2a5a5f4e503958facf5d103dae3baf7a903fdcdc1f89503e5f2ca87cd09b4f78c894f89858de171f38c8ecd02a085af92e902c2efb693d50388c3c495ad03abadcb969901bd8ee1d8b701dff8e8d9a302a5ccf6dafb02c8b6fddbe703f6c9a0e0831a8bcde4bf5fdfdbe6970182c9e2e7836aeeeaf6bb018dd8f1f7a701d3acfff8ff01f69786f9eb03a4a9a9fe8703c793b0fef30dbfe5849b30a9ec858703c5d6d7aef303e8c0deafdf2eed92b58751d799b5f301ffe9bcba8f02a2d3c3bafb02e8a7d1bcd3038b91d8bdbf02f3b6e0ccf70396a0e7cde303dbf4f5cfbb03fedefcd0a701adc9c5d89301d0b3ccd8ff029687dadad702b8f1e1dbc34ad2f89de16dbcff9ecd01b3918da0a501d5fb94a19103848db7a5ad03a6f7bea69903eccbcca7f1108df9acad03f7dadbb8951b9d88bcd160f196bea90183db9dbf9502b1edc0c3b102d4d7c7c49d039aabd5c5f503bd95dcc6e101cef6f388ff01f1e0fa89eb02b7b5888bc302da9f8f8caf0989d8949b2bf3df958771c7ed96df0194b1f497cb03a5bae4d69903c8a4ebd7850ed19fdcad31bba6dd9902c2c4979be702e5ae9e9cd3778fb4def14f48c1cd55ca03020089000004edd2cad50101d9c4e701949d03dc000846010290efea8374f988ef26fdd8a5034ac207d50303008905e5a0c7c90122acc63af32100061d013197fda0df35b6bda5fb37c5dda8c903058cceb50280de030300891b000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block135 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 162 0x80a01050000030007450120b104010400051d0180030303030080070006440115bb020005080115ba040300054b0100000200054501f10401000005793c6c0c23250d0a0606010c0000000016000d0601030303030805000e0101073e0102cf020000030302ce0402000073024e2d251e1117020b0c18181818010e05020000450e481c082710042b2a242103010e00000003030837000601010059020100000600
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block136 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 176 0x20008200104d30200060d01d20402000004b3070005080104b204020000030300800000000d000a4f01fd04020005650102dd02ad08352f077c38090b01070c0f000965012d244515084e360701ae2348243636360110000000042b011624019b6e180c092b029d5e020e2600093e01063001010700810005000b3801018302010000000078113602212722020121241212010e000019000c100105040103030803000a01010061020100000600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block137 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block114 (.cons rankEightThirdlatecomponent_107Block97 (.cons rankEightThirdlatecomponent_107Block98 (.cons rankEightThirdlatecomponent_107Block132 (.cons rankEightThirdlatecomponent_107Block129 (.nil))))))
      19 765 0x3030000030306000837012d361516462401d80c2a1e16030c0e00051e01030308000400080c0101050081030308070008010105040103030703000f05d1017cfec8eee5bb010a8802d20b000519010301000805aa011fc882defe8b0106fe02a60303008903c5ffad0298ac9d03eddeb70302b6f10fd40303008901d98589b70107a4d51b903000062c0104bbe0dca99713a5d3a298f306b79be0ddd10321af0590030300890aade0ed81010fb0fb27b526000603ed01068fa082b8990286bc94b7b51683a48efd02aeaea1e7a965e7beeee502fe92bcc791018dd9cc9ed903a684c9f78502d5948f8e9d04edbf8ce6c902fd869cbe910595b19a96bd03cceab79df905e595b4f6a503f4dcc4cded068d87c2a6990488d5cba5e706a180c8fe9304b0c7d8d5db27e3ead4f70580abf3b5c377c885b4df05a89e80e5b7019fba92e4d34ec9d7fbeb02e6f4d5d49776bbe5abdf038ee6e3848b01c6a0808bc703decafde3f301ee928dbbbb0486bd8b93e7069ccfc8da930293ebdad9af23b2eab0f702bbdde889a373978590df038bc282e98b019b8992c0d303b3b49098ff02e2c3d5b09704faeed388c3038ab5e2e08b05a2e0e0b8b703da99fdbff305f2c4fb989f04828c8aefe7069ab788c89304968591c7e10da1a3c6fd04bdf79ef7d53593b0f6f1058ddbb9d7bd0184f7cbd6d905b5cdc787b101ace9d986cd5bf99e9de502f4a49bf6910183ebabcdd9039c96a9a68501d3cfc6adc103ebfac485ed01fbc1d3ddb50493ecd1b5e1028fbadab5af04a7e5d88ddb02b7ace7e5a304cfd7e5bdcf03879182c58b059fbc809db703af838ff4ff05c7ae8dcdab03c2fc96ccf905dba794a5a503eaeea3fced068399a1d59903fee7aad4e7069792a8ad930492e0b1ace14f2e92f344a203020089000009acd1d7d501018ab8d9769f03e700084b014cffacd7c9cf32c2efcce1d762cfd4d0d595032fb6068f030300892cbaffcfa90115ee802efe2600061d0113fdf5ce8f2ec9afe4bb0fc38ff6e903039faa8c01cce8030300891b000901010504010303060300120101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block138 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 214 0x2000501ba010601cc010701c8017101000501a6017004020000000006a8b6e68da3010ff803c50303008935c18c80f90102aeed0fba2100073e01065f01800100063e013d544610672e1b43052808010c000d3e016e69008217c993a4b9f5010190aaa678de030300890303051800071f01030307006f024e0315030e20010f7f5807020c056d020317000a41016f021e14791a30180f1b01961b2d1206010e050200150005040103030700283b1d18061204714b4818010c1100050f01080000006b02010700060801030302000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block139 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 118 0x227201028504010005000f0180013f1f170c1a03182017180c0d0c000000470352072a4c1f1701010a1b000601010c2a010a2801e504010004000536010b260105180108000303080500073801030301b1040100000303030300800e00120e01060a0100800303030307000303070b001c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block140 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 282 0x30300000400052f01b3040103000a7f014b02172f180108243c0f6306071a45050101121300072b01029b0200050801029a040300055d01008003030505000a48010600810303080600050101053f01f50401000001e70202553924240325093547060105200e0501e50201db1a50023f271f070f5e230123020e05042d0005170105130101bb0200061d01ba04020300065d010701000c5901b30100065901b20100055901a90210350217100b2d1107180118090f0e0501a702093619180a0d31162212010c08010e0501a30205000001ec05030a132d2c1e180401950801010e00000000400005040103030800000001a7020000030301a604020000019902180f01030d07100831114a0102020e05022700210101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block141 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block139 (.nil))
      20 194 0x54601b10401000005000a01d6011e12014c40301818510f30121e4810091011000715010303080009105c01a7057c1103080e000901ad01029902000508010298040300050f01094301f50100064301f40100054301e70216710e0612010c1835071d2442040102100501e5022e223d25110909420624242422030e0501e302052b000a2d0101bb020000030301ba0402000001b50221019b110115030828482103250c0501b3020300002500180a01060601030307000303070700220101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block142 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,3,false⟩,⟨59,1,true⟩,⟨61,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 222 0x4a1020005080104a004020400054101053d01505f2706060c060601a32f2806022a060110000014000904010303080300080101053f0102db0401000002c708001001a101100195017a5f191a13016001c019240801020c0c011000000003031700067d0101e5020f3f01872611033f1f01010a0501e302212537681801121a0330180402010101100501df0205000001d9023c042b1508021c112b0510401b1d0801100502000001d5021a193a07019517301d019631040701010e0501d302035c00060a0101cb0201000006000a0601030303030705002e0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block143 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨59,1,true⟩,⟨61,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 151 0x83f0109e3020005080109e202000a130105f1020005080105f002000a17010105008102ff060005080102fe04020005001806010551010701000501890101f30401000001e7020b1f1e5302450201bf090f302408020201100501e5020e743003261f312d1a4818012f1a0a0b0101120501e3025939223e79041d2f482c04010c05060000470007010103010037010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block144 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,3,false⟩,⟨59,2,false⟩,⟨61,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 223 0x812010501a501fb0401000003030080030307000d00053a0181040100000104008102e10b00062101e004020300070a01bb040100000500050d01b104010000028b0700050801028a040300050b010303070001f5020700053201f40402000001e702112f3129275d79472f1811090c0501e502204226341950490f530b014818010e0501e302050000030301d702182e01a60c2537104818302c400005320101d302030400062f01030301cb02460c5b082a2d035e5d02480711010e0501c70205732d18550a526f2f29030301010e050400000303052e00340101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block145 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block141 (.cons rankEightThirdlatecomponent_107Block140 (.nil)))
      21 252 0xa68012e6101100180222f38046d363402010e10000601aa010600810300080101053301b1040103000801cf010236564538241203613d01361540110710001200070601071f010287020005080102860403000517010080030307050005510101070081000001c50800061701c4040200000500050d01bb0401000001b1020000030301b004020000620a018f20029223010b12190a000000018f011769401303277b66040101010e000000030308380005450101ad020201840a19100f12192347242001020101100501a70203000001a1026f1f0f160201140c4923242a0a080301030104011405019d0203000003030303074000260101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block146 : (⟨[⟨3,9,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨61,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 237 0x701a501a9059002840808d92d2c01c6540d0a00000031230e0c0c1d2505332303070c1f000d01bf0102c90200066c0101070081000002b30201000002a902040824012e2409410a190e0f0e02020110050200002400054801970201f13d01e901f703a902a004c001cd054d01010c050295020300001d000f06010714010303080300065501ed0201000003030303070002bc01b253028d05820194018b049130010a0000001401180c041f1b092617121d01161604100000000298038404c0018501fb01b101cf01c10845000f240101e5021f0102fa04aa028301942c01803f020a05021500250101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block147 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨61,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block146 (.nil))
      14 162 0x3030200060c01108904010400086f010fdb0401000000000edb0a000508010eda040204000a60010501010308020005100105890200051101058804020400062f0104fb020300052e01fa040200000303060606320615012f032e02022b0a0c0e0607121a00070c010a4a01030304b9040100000800140a010604010700030303030707000517010291e9bbed970103c3aa800283a9030300891200130101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block148 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨61,2,false⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 202 0xa2801068f0200051101068e040204000601c10105fb020005080105fa040204000d540113480102e90204d60481038e019402b0047401f430010a0502e70203000002cd022402a406b26404d802a001e202ae2c050a0502cb020300350011060107000303030301fd020a10ab01a529082c3001c25d020a05020000030301f30218182f24010c120717090c0343050e0502000001e5023302080122010c06504c241801050e0501e302034a001a01011423010ba3d697a30107b3862199030300890f00130101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block149 : (⟨[⟨3,8,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨61,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 249 0x303008003050007018f01000003fd0400065a01fc04020000039f0201030409031c02410e0905602c0202011005039902031e00093701eb02081f08011e12170120282f0216140401120005190102cf020191020630021e10200105025c031812071005021700090c01ab01000649010303070002970260019202ad04ff01d705b3170208050295180008210102830207030e17080f240a1208072a17180721080112050281020300000303050001ff02010000030301f5020100000104008101e50202a602dd08d601ea6b042101f030010a050248002d010100049aafd3d101e6ddc8b54cf4c2e70307d39321e103030089000000001d00
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block150 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨61,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block149 (.nil))
      20 227 0x2a3baff96e901159504a9030300890ebf90cf21d386eb1882cef9033fbf07be030300892400083d010ababd0406d7ff020100030306d7f604031100072501070100052901061301069b0203000512019a040203000e6c01068502000840013108bf02c25e048002b01802b00401c4302e02010e15000501010b3e019b04010300070801082c018d04010300051a018004f00282029802c3059001c0342206090a1200070a01081901030305000000049902000003030498040211000e0101061f0110e7d99bd311eb8784ff12acddf9d5031fafb63abc030300891900050101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block151 : (⟨[⟨3,7,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨59,1,true⟩,⟨61,1,false⟩],145,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 217 0x30313c9e9d3010193c60d980c000601a201050701f701000508011cf6040204000501d4018000000fc505000508010fc40402040006490106450102896e04f203ac05ff3903ab140802c040010c130007010106190105b104010400050701ef020200050a01ee0402030006018001049104010000060005010103000003bb0201f3099e079e02e21e01f0223634028440410c0503b70203000010c78ef1d501228e07f0030300892e00310101000a98bf819f01019df40dd30c0008190103030000000001c3bad0c70147a1ca678503030089000000001900
      (by decide) ⟨72, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block152 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨59,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block150 (.cons rankEightThirdlatecomponent_107Block147 (.cons rankEightThirdlatecomponent_107Block148 (.nil))))
      26 595 0x3030000030302d9950401accb020100030301acca04030000000005a7a187a9011eabe239c1030300892a00064c0106040107000303030301ac3901d401bc04c477028501a420010a1700090101050f01ff0100060f01fe0100060f0120e9020300050c01e8040203000803d20120a70401000000001eef0a000511011eee02000811011b9d02000003031b9c04020b000819012fcfa3aec5010eddba9e03c1940d000c038b010ca8f2b30abf8df706ebc4ff0581e0c308d7a1c706edbd8b0399f49301b08fd701b3ffef0cb0d2e308dd89eb06f3a5af0ac8e6b308df81f7058bb8ff03a1d4c308dffdfd06f699c103a2d0c901b8ec8d058ead9103a4c8d50cb7b78d0acdd2d10ad1c2e908e7dead059495b503aab0f906fff1fd05968dc101c2c4c90cbf97bd01ce95910ccae88508f79f8d078dbad10ae2fbd508f9979905a5cea103bbe9e503bfd9fd01d5f5c10ae8e3f908feffbd0cd4c0c10aeadc850797938d05adaed10aebd88b0981f3cf05aeaad703c4c69b079a879f05b0a2e301dcd9eb0cd9acdf0cdd9cf70af3b8bb079fefc305b68b87098bcc8b07a1e7cf03ce9ed701e4ba9b07a2e3d505b8ff9901e5b6a10ce2899503d192e901e7aead0afa9ce50990b8a901e8aab30ce4fda70991b4af07a7cff30ce5f9ad0afc94f103d486fb4f01c9950cfb0302008903f2fda89904a9fc87bd01b8d482bf035fefb765a402db0008240101fab69bbb0160aa8363cd0303008945abdae3cf012df483e50689fb0303008920000701010003030b9a01be00820b98fca3ab0102b0d9a501afb603030089030305000303050000002400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block153 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block145 (.cons rankEightThirdlatecomponent_107Block143 (.cons rankEightThirdlatecomponent_107Block142 (.cons rankEightThirdlatecomponent_107Block144 (.nil)))))
      14 200 0x30305a801c3008204fbbbc30164f908f60303008915000501c001800303070001825d1e620516281904602b0102030e150005130118550310491c476b18028e08010c0e000517013a2875301008280c01bc113713050c0c011012000501010e6d0109ff0200085b0168f0a9bf01308e8c45da030300890e00084d010a87040100000600072101051701080100052c0107ad020005080107ac04020000030308000604010700030301070081080006120104f30401000000000800080a0103030200070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block154 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 252 0x4000501f60100000026cd050005230126cc0413a90500056d0113a604040005000504010303050300053401108f0200053401108e040405050e2d02100109410302020f0e050100030308870404000003031f000601a701081b01188302000508011882040200000600090190010776010ced0406b7020100030306b60403000f00050401030308002b3e131b07240b093a66019c0204011300103d0102f5020300053801f40402000028050f3c1d2a2611594701010c120005140116133e250103013038240a161c0d0e0f000601010c1e01d30401000003030080030303030700030307120008010100030302b504019d020200000c00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block155 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block154 (.cons rankEightThirdlatecomponent_107Block153 (.cons rankEightThirdlatecomponent_107Block152 (.cons rankEightThirdlatecomponent_107Block151 (.nil)))))
      18 1063 0x51801075d01084401010100081d0100801e333b1173060201c5153e0c010c1000090101050d018b04010000048707000515010486040204000b4c01c9010005080103c80402000500070401070003030c95e6eb73b3edc726bbf9ed0332ed07df0303008938ebdbc107acdce52a92a1f7030198c70db5030300892f000a078c0103035cf1a4f3c706a9f0f9f2d330b4f6c29b05fdb4cbc1a708a199f0b6eb05a4bbeedecf07f4ddc285bf04f7ffc0ada30696afda8ee30399d1d8b6c705e9f3abddb702ed95aa859b0590facefadf02949ccda2c304e4bea0c9b301e7e09ef19729b19e858905f6b0f3849508c6d2c6ab8505c9f4c4d2e907edd9e9c8ad04f0fbe7f09107c19dbb978104c4bfb9bee505e2efd3a0a502e691d1c88905b6b3a4eef902b9d5a396dd04ddbac88ca101e0dcc6b48504b0fe99daf501b4a09882d9088c8ee6ffb5058fb0e5a79907dfd2b8ce8904e2f4b6f5ed0786d9dbebb10489fbda939506da9dadba8503ddbfabe1e904fbefc5c3a901ff91c3eb8d04cfb39791fd01d2d595b9e103f6babaafa579dcb8d78903c9fe8bfdf94da08aa5dd07d8cee090f704dbf0deb8db07ac92b1dfcb04afb4b087af06d399d4fcf303d6bbd3a4d706a6dda6cbc703a9ffa4f3ab04c8afbed4eb01cbd1bcfccf049bf390a3bf019f958ecba303c2fab3c0e7469cb1e8cb0396be858fbb19e083b79f07a58ed9a2b904a8b0d7ca9d06f8d2aaf18d03fbf4a998f1069fd9ce8eb503a2fbccb69905f39d9fdd8902f6bf9e84ed01b8909d98df07858ff297eb018bd3eee7b306d8d3c3e6bf059aa4c2fab1029dc6c1a2955f97c0b6874f18b405aa0302008913c2cebbf92391cceff51b808ee1f5039fd29ff902cbd4b7f5129ad2ebf10a8994ddf119d89391ed0de7f4f0ef1db6f3a4eb15a5b596eb24f4b3cae724a0b5e2e30cbff9a0e704aebb92e713fdb9c6e302b2c1dadb1281c08ed709f08280d719bf80b4d318eb82cccf018ac68ad320a8c2f2cb08c886b0cf2487a385c90ca6e6c3cd0495a8b5cd13e4a6e9c91390a981c522dfa7b5c11acde9a7c102edace5c51eacc9babf06cc8cf8c325ea89e0bb0e89cd9ebf0299aefdc111e8adb1bd05f88f90bf2703cfe7179e0302008905aa000601d8010cc0eaa90103e0f016ed030300890693c8848101c996c6e504e7d19eed1d9fe1d1028fe3d4c503df8180c963ecefb102b38a9bb50df1bce701dd8ee8eb04fbc9c0f3319883d702a3dbf6cb03f2f9a2cf77e591b702c782bdbb35e280f30284ffacf705a3ba84ff5988c7e302cbccbad7049ae9e6db019fd5d5c302eef381c749daa2f90298f7cefd05b7b2a7856d80e9e902dfc4dcdd04aee288e101b3cdf7c90382eba3cd5dd2c4ff02aceff18305cbaac98b0180f98bef04f5af96c12afdd9a5049fb3e3f7270c87ee28f903020089030301d2000a1f011e82e589010ce0bb289f03030089030305000303051500140101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block156 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],109,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 220 0x111a39316b1d2f6c680c16030c0d00050197010b2c3f180c0d1a443801c5162c040201100000002201f0019e0e0297205715221003010c24000701c7010500000001070600051201050a010601b3010106008104000f42019f02093709186e010921061007020c05019d0203000003031800080184013b7e6d105f45018f44490101010c0e001353010199020000030301980402000038582423162f021400052a01315d11121441130104010a000000150f0901170c0c081b2302490c0000006f0a0a650a220c010827001a01010504010303080300080101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block157 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block155 (.cons rankEightThirdlatecomponent_107Block138 (.nil)))
      18 141 0x303000004000776010701000701930109450113413b011631116f58610a0b00051e010615017d322806180e6d2742071d4206010e0f000601010b3b0100000107008100000009000b35017f020100002b3353010b0d043712122424180d0e0000000303030308001d00060a010105008103030807000b17015f020100040005040103030703000a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block158 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,2,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],123,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 231 0x106008101c9060006018401c8040200002f483374365a48210303061b2418050104010101140000003f1b0f4f095f655b6026000925010245112e0602190d6a6c24460c0006018c01696f011401f40230210c010a0c000d5f010189054546450b6348029a0501010c0f000801010c018901bf010006018901be04020300082a013c07707f062154022214110b000510012c7b0f39180118172b0301020c0d000501010834013501e8043f1b38018b1a2e240e1402010e1100130101052b01bd0401000400070a010606010303080003030807000a01010001b5020000030301b4040200000e00
      (by decide) ⟨61, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block159 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block157 (.cons rankEightThirdlatecomponent_107Block156 (.nil)))
      17 186 0x64901053f0180010006670115a7020005080115a60200062601000010c3040005150110c20200085f01054a01b10100064a01b004020005420103030200065f010ff5040100000b3c083a1b05611f310906010c13000511015c193e09150e4e018f04010a000d000e2a010c8502000511010c8404020000010700810aad02000003030aac0402150008010108210108c704180d131315170115020503010c050100030304a304031900060b0103036d04010500050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block160 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 134 0x61b010303050001050081080007010105018601050601072301d50401000001963b09070127456c011235250c13000a0101051c0101c904010000000028512405090425352401472102020e0000000303081d00062d010700810300052501c3013920050d03333f7105470f0102011011001201010001830201000600050401030307000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block161 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block160 (.cons rankEightThirdlatecomponent_107Block159 (.cons rankEightThirdlatecomponent_107Block158 (.nil))))
      17 175 0x30300000303050003030105008110000968019502010000050006060103030700030307000000019e01230d023a0d3a1a2101020a010e000000681f052126040c019a0a2202010c0000001a3236203c461b2706010a3900091a0117024b2d272311364204190a0123010f000b2e01019012018e0b07562a22372a40020c000000051401c4012312022e452d019007050303011025000b01010c15017b02000003037a040209000b0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block162 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block161 (.cons rankEightThirdlatecomponent_107Block137 (.cons rankEightThirdlatecomponent_107Block136 (.cons rankEightThirdlatecomponent_107Block135 (.cons rankEightThirdlatecomponent_107Block134 (.nil))))))
      25 124 0x16e4e5ead91791a0c491468cd6ffa3035997078414000a2601087f013ed19081e13cc4888dad3bbdc493930344e306a1030300891800065f010c4101662a2122686b1601a701d82a0c370c0f000721010800734c3e086e02bf053d5f070a0e00100101050401030307030010010105040103030603000a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block163 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 402 0x693e89cf50105cbea18d80b000c02940119f1cdfb012f9006b90303008904acd2f1b101018db00b95180007710185a4b914b9e6ad01f8fdba8b01f8b1fbff74cfe29f01b5a9f2f752e5fed501d5b19c9d72eda7fb01d4e5de9101f5b8c5c30b03a89113360007760146c4d2f90109f8b321c10a00061201030346addca10106ffb21c8e0c000611010f8fb5afe30114fe9730d90b0006560115c3d5f7b70384ca98d720ef8bdd990eaffffeb9078b81ecc10ed2d0b0ad12b6b7d2a31dd0c59f8b21b4acc1810b91b9c0ab03db9395b90b3efac554ac3d0006018a010d98f284bb0101bcefcf01928b0d000801870112db9f8d0101c8f30da80a0006170106730110fef1e9850104a6ee17b00b000c73010faeb3e30168d50aac03030089358ccddf53c19bd72cd6e1c94b8bafc178daa4b51beb899d70a4b89f7fbedf9b01d3f88e9d019df3ad9301e392b5990b02ba8011f603020089000039e5c6bb0107ae801f86030300895600062401138192b0f90102fbfb1495030300890303060003030600010300810303061e00160101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block164 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block163 (.nil))
      14 551 0x1abc9c7c501098ad41dd70b000c02b70102f4fd87013b9f060800050f0102cdfcbafd0101b1df0beb0b000702b701ffdce3cd01fcaec495358ccddf31deaea72cd8ff9301abb094bb67eae2c16693d2e522cea0eb62e5b3ad20f7918f0b04959d14c10302360005028d01d5d6b70154980893080008018e01000003037de3928d0108e5da1de60e0006110150a1939e87011ab18f33cf0b0006550113c6f1a1bb06e4b6f4eb24c1cae69517df90b9c504cbb8f6cd1dc3d6f79915c692bba70f94f5a4ff0797b0e98d02b2baf8af6693d2e50b4f93af59b43c0007028c01f498d0ff0101edba8e019aee0c0008360111def6a50101fcca0e8f0a0008028c011781878d0107ac831b9e0a0005290192a7b1f49d0105c8aeaa028c9d0d000c028c0109b9a8c9c50106d29a1a940b000601d101060003030600068a85890134d506d10303008904b698e9db01019e800bbf0303200005018801eaa9d0b90103da8113f30a0006100140bec9f3010b8e8322bd0a0006130103030288f7beeb0107e8d71cf60d0006110178eef2d5c10117ba87328c0b000656011cdecf9b8d14a4e9faad07e3ecbed3289dae96a3078d82e8fb06e1cdfe8f1b85c784f102af80f8a916d2f9ff8b22e8c2cff926efdaeaf30b46ae9656e203020089000001b397e6c90101d38ac20196a4500008360118eefef70101e0c30dd9030300890303000003cae8888d010692f919d20303008946ae819edb0104f99fc70284a6030300893200130101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block165 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 233 0x672010104db01f7048a09cf1801f80e22010f000616013104de069d02e304c004a1110c01f2310a11000b0101090c01e9040103000823010dc702000856010ce702000508010ce60200065a010a18010afd0401000006000501010300800000050008660107d70401040006560104b50200061f01b4040200000500051501a3040100000006000826018701000626018601000626011222402e1a05386f01b7396c04080e00093501048b0200050801048a040300053501061f01030303e70401000002e9019752132325050c37702a0736010e19000e01010001d7020000030301d6040200000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block166 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩,⟨79,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block165 (.nil))
      15 352 0x3030200076801060101082701e3040100000500054c01db0401000026032e1236096b1e140298160101010e15000727010800141722047d091001ce63025a130c100011010106760102930401000500070401070003030cc983d30101adc70d8f0e0008520101eabbede301ae81b8b758b28acd1bf7d5a1449181ed3a80bdbd01b7e997f316db80cf0194c3db8501e082c4bf01f997bcfd0b0488d716dd03023a0006120147f8cbdb010ebe8427af0a00086a0103037bf190a90120b2cc39990c000656011cd5cbba8511d393cba502f2cdebab20e3bcf4fb24d9bccb832193a0bed70af6befca919eef6c19103d294fee30eecbed2b112caccc3cb0b6197e4638903020089000001e9cfd1f10102a3c7ac01abcd50000843010f889def014acb07d5090005200186e294c1012e84c344980a00062301048686c09d010b899821b80303008902a4c8caced30106ead68602a99c030300892100110101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block167 : (⟨[⟨3,4,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 138 0x60e01030302000d3e01d10100063e0124077d1e440e70085a602c020c0008640101bc5e0210080a273c0b5208060188060201100000000017000c4801e30401000003030000000007cd0d0005080107cc040204000a2d0102a1020300053401a0040200004f262e0c27170b47111f0c0a02010e14000b14010801001001010003030291040100000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block168 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩,⟨73,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 194 0x303008003030600081401790201000000005d0201000b0005040103030703000d2c01483410032a02652152190a0b000669018147073b20033501aa3d2405070c0000000012000504010303080009019c026801016b180c5271392445033c0b02120000000303000001836c2e5f180c070f74065418243f093c0604010214000000680f022f018e4a0d76180d0a0045000d100107008103000c2a0101e0a6dd010286870eb00303008901938abec5010195bac57aee030300891e000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block169 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block168 (.cons rankEightThirdlatecomponent_107Block167 (.nil)))
      17 215 0x30302000821010556010301000601d60102ff020005080102fe04020005000704010700030311acebbd0101ae8f0dd30e0008130101df869aef0104a2a317d20b0008120153e9debd010d9ab928fa0a00084401039ff7b7013dbc06fb0303008901aa93da8f012387b43bc0180006110110dfe6b4dd0169969d67880b00073301f49effa70102bbc2d801b2c10c0008420117aaffb30157ad08a60303008906a597d2970131e8ec46f7180006220102aabecf8d010cfbdd24980303008934c0ecd5d50107b2c88a02b599030300892000150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block170 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block164 (.cons rankEightThirdlatecomponent_107Block166 (.nil)))
      15 82 0x30300800303060008300140390183492e3a0401c2234601e70a0c10000515010801000b19016b02010000000600050401030307000107008108000701010f0c0103030303060003030609000a0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block171 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 195 0x3037c5b00820600076a010600810000000001b9022414393302ff3a190e02010a0501b5023c2f2224115b6d6b4503061a04010e0504000002823f545342077818482e02010c3b000501010a7c017d02010300080a010a69010aa70401000003030800010700810000019d022c3b3c3020133a3132232d250c05022200063b016f021747019110040e24240d0f08010c056d0203000006b9b0c3d90110d786259a0303008902f5a7c6d7c70132859440b9030300893500090101050401030306000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block172 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,true⟩,⟨53,2,true⟩,⟨61,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 169 0x303080018060502020b462324190318060805021015000a01a501a30100065601a20402000400100801051901053c0107008102cf0500062501ce01000c3801051301ab04010300081301029f0200050801029e02000613010303070001f9020700053f01f804020000030300800303070018066f2115390861011f1c0606010e00000001f8046d420513481125231208040501011031000b1101030301f1040106002d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block173 : (⟨[⟨3,5,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block172 (.nil))
      22 342 0x303029bdc99010180810ef70c000853014c9c8bd50f8ba8e102808aeacb01c2fa87d701ea91eff75ca4b5ff01989ed5d101fcc7a0e532dfc79b01bfb6bdf101978892af0b0395f019ee3900087e0151debdb9010bcd8b2ce6030300890e000601aa0101cf88ecd1010aa7d625ca0303008906d680b985b3011ef784418c030300891f000601d3011fe1e999e720f594a0d721f689f6d92389b4fdc924e6b5c7f1269ecbb0bd26fad6a4e327c4abe89b28a0b6dcc128d7d6ef8b28ea8c9ff90b5ce58e70df03020089000000000adffb82a70104f68e198003030089030300000be35a000508010be2040204000d26010f1a0106510105eb0401000003030080030307000e0006060103030700030307000183030a240b0605011c0621052424012a11040204020116000000241b3f1d06063c0c10382c1204020401103400090c01080100090f01030303cf04010600210101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block174 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩,⟨61,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 239 0x3030080030306000a3a010800000001fe0414630c019014581f05018e030c0000001700083d01053501b3020100000000790201000b0007040107000303030308000184240c5d01315e422a01b463041d0d0e00000003031e00050a010700810300063001019702000003030196040200004d122923274d01800403020a0000004e0b51090901ab4108232d09010c2a000d61016d02413112040404200c48190a056b0203000002efd9a50102f7a7119a0303008903ebae98b10101b2edf60186b32e00062201019ffabbdf0137daf24b810303008923e8a9eba3011ac6a8c604c9ed0303008920000f0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block175 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 143 0x30303030600060101053d01f504010004000d4b015414571401b75c1701d2471c081210030e11000801010c3901e7020000030301e60402000005172d0c6b324801a901a2040a000000001d0005040103030800010600810303080b000a010100018f02330f100404032d0117152f0103010e05018b022d192f2829080e11280503010c050189020500002b00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThirdlatecomponent_107Block176 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 183 0x501e501a90184018f1a521a05082469012744081c011013000601c501a101e00a0123405401d6472e5e050c0f00145201c7040100002701f5286701825e019b2a0c010a13000e3101bf0401000005000501010308005f3201bb66091a481602010a0f000e0101091e0102ad040100000000361f372743341d202f086b010c150006010105040103030800010600810303080033682b231b091d702736036205030e1b001401010001a9020000030301a8040200000e00
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block177 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,2,true⟩,⟨61,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block176 (.cons rankEightThirdlatecomponent_107Block175 (.cons rankEightThirdlatecomponent_107Block174 (.cons rankEightThirdlatecomponent_107Block173 (.nil)))))
      20 218 0x1bb02010400061901093b01d4018f07026301a202601c2301010e12000968010e2d0102ed020005080102ec040300066201002a01ca610b1936071a130101010c0f000f01ad0101bb020240060d01b41b450f32070a0501b502031400050a01050601053601070c0103030200081b0103030acd0401000008dd0a0005150108dc040204000a570107e7020000030307e6040200001180b9fb0163be09f7030300890bf9ed829b012fb4ff4dcc2500082401048df5b4f50112c8fb2ba70303008972e5e78bc10108ece2ec02d29f0303008920001d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block178 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩,⟨53,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block171 (.cons rankEightThirdlatecomponent_107Block170 (.cons rankEightThirdlatecomponent_107Block169 (.cons rankEightThirdlatecomponent_107Block177 (.nil)))))
      21 267 0x5e5ae84df129ff8c587068ad2ecad0302898b0b9e03f01700062301050016afc2f9f883d70103d001a80303008901ac89e68f0162ccf64dc60303008921000a2b0105690107000303070500051e01298ecba894fea70101ef01820303008903030303060003030619000701b501000006e70400060d01e60402000006d3070005150106d2040204000a01830105ef02030005018a01ee04020300063d01000003030800030308000a3501018f02270d285108430627462001020c05018b0246018d233d1e19120710190a05018902050000010600810303082e000928016902071f1e1a3448161818010a056702044a380b220b30200f020a056502051f00150101050401030305000400
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankEightThirdlatecomponent_107Block179 : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThirdlatecomponent_107Block178 (.cons rankEightThirdlatecomponent_107Block162 (.cons rankEightThirdlatecomponent_107Block91 (.cons rankEightThirdlatecomponent_107Block27 (.cons rankEightThirdlatecomponent_107Block19 (.cons rankEightThirdlatecomponent_107Block3 (.nil)))))))
      25 104 0x22a9b9839b36e8c0a08312a2eae08103488906b402ea030300891a00090a01074a010844010287e1b7049df5ff02fce4c10301bd8c0c9b030300896db0e9fd0104b7a51594030300892400080f010103008103030607000801010504010303050300200101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
end

theorem rankEightThirdlatecomponent_107_closed : (⟨[⟨3,3,false⟩,⟨7,1,true⟩,⟨17,2,true⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThirdlatecomponent_107Block179

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  change rawFangClosedBelow [(3, 3, false), (7, 1, true), (17, 2, true), (19, 1, false)] 53 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp rankEightThirdlatecomponent_107_closed
