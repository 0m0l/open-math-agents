import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
  private theorem fangEightIntervalAt1847component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩],1903,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 2641 0xfe502000f8b6fcd098601e3e5eecfaee08367c5c9c6fdfd8d3e9092c498b1bb20c5b4aff4b2a50ee5af8a91ffcb08f082d2f199ad02fad69bd0b38f01ece6a4d79bbb01e5acd184c3df01e4d0c7b4fad54ef7b6f2b3e94cb9c5d6ebf52fae87ab85bf15c3bdc28e910fe4d7e3d7950796bf9684db04a78ca6e99d02a0d5d7b18301839ba7dc8d4edd97eabb1a9f87f8e919b5b08cf50ff2bafd9905a693d4b305a483b3f10396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301e0e0f1018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901ec00060294018b01001c029401e40100050ac001e301000510e701cf098601e48488989581d567d3a6d0e6d29b3e98b0e3d797dd20c9dccccc92c30ee7aa8bc5c2cd08f199a0c3a7fb02fb88b5c18da901ed85d783fddd3c000710e6010806a70181f2abff9f4cc3d6fe8df32fb4ab80e5f915c6aae98bb70fe6e3d5ccd30797b8f8aebd04a7d5aecf8b02a0fbf9f8d50183acdaab9b4ee7cfe6dd1aa2c5a29f19b8dfb4f30ff4c8d8ef49000510e4010606a70197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b06a7012cf9f903001406a7012d2ba50f8d05001c028901e201000810df01df098668c18f9fabfb8b3edaa2dfcdc9ed20ec9eb28a94b30ef78296e1dadd08face8dd49ceb02fe9a84c6def901ef80e9ea8fed34000710df010706a3014fd5cdf8dacf4d94e1b89de32fe6c8aee9c915dd95a0f5e70ff7c2e4f8c3079f878afccd04ac9decfdfb02a3ae8eb5e50184b7efa48b4fbb8fc8ed1abeafedcf19d3d9f4e31085b6b69f4a000510dd010606a3019ad7d7d301bad6b3bd0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b526000b06a3012cf9f903001206a301060289019d01001c028901d10100050289010f9f020005029501ceeca994d0993ee2c0ff8cb08f20f0c6cee1f4d10ef8fd98959ddf08fbe4dba6abb902fecc9eb7b99301efa09c96f28f01e7dcd89ebfa3370007069f014fe089b2a6854d9ef2dfbfe12fecec84ca8315e082c7f38d0ff9ced6ee8107a080eda6af04ace6f4e3e902a3d4b0fdb70184c9a1f3994fc5c7c58f1ac1ed978519d7899ce11087c491f505ad96dba74f0006069f019b8dd0b101baeef5ff018984c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a726000b069f012cf9f9030012069f01060295019f0ef903001d029501100ab4018d6fe1098668d091d39e89b13ee3a498abd2b720f0fac9d9f4a90ef994e7a8ef8708fbf2f198c2d102fed0fb88969b01efa396a3c4b73600080ab801e4eeef90a5934fe187b6c1bd0c00060ab8012fedb7d3f48b15e0a4f7cc850ff9e7f1a6d907a08ca7eed704acede4dc8102a3d7fdf39f0184caf3b4b14fc6c59fb71ac2978abd3400100ab801a4dd83d70400280ab801e0fed70300230ab8011c028501cf010100000fbf070005049201f109863fa5e5c287ece72193e5f7f7f5f90f88ffe587fbb70985b389b7fda10381e6ade7ff8b01f1a0d7c6fee72d00070ab50108049201b5c7ecffcd0500070ab501a091c1b2fb15f7aaef9795108adb95e6a907a7e3cfdd8704b1bbe384d102a68d838ecf0185d7affb81509ae9c9e71adea398cd33000f0ab50105049201050ab501050285011e0ab501e2ed870300230ab5011c028501be0102030007028d019f010006028d018dd7a3b08d219893addbd6930f8afd94e3ecfd0986cb8cbbf4cb0382998493fc9901f1c0afdbb68d01e9f3e3a792c92f0008049201c08ff3e7af4dfbf6b7dbc330a6bcdf8ae915fa9bce90c7108ce9caaea307a8dec4daed04b285c2e9db02a6b3d3e2850185e8f7c3eb50a5ae8f8d1ae1e4daaf19f68092c3109aefe6ff05b3cff7d54e00060492019efce1b3040008028d01cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c049201b08b02001a0492018b01001d028d010b049a01bd02000f9d6ff309863fae97cd808d91219898c6e7d68f0f8affc38c9bc10986ccc1eddda7038299c0cf9f8d01f1c0d5c38b9133000808ab01e6e1aceaf98350c09cc183db0c000708ab01a6c4a7829d15fa9f868cd3108cec8d80df07a8dfd7aef104b2869ae8f702a6b481ede90185e98cbdc750a5bad8911ae1e8f2db33001008ab01aaaa828704000508ab01050285011e08ab01e2ed8703002308ab011c028501bc010200000fbb02000f9f6ff509863fb6c0efa5f79b219cc6c6bec4c50f8cfd94b3d9ab0987e4d985b5cd0382cc9dd791ef01f1e0b1f1a19b01ea92e4c4c6bf01e6ffd4c6a3c150cae5fb8b894e86a1c1c29530acf0b0a09f15fd9095f7b1108efae5b5b507a9dadcd2bb04b2d084b1bd02a6dad7d0e30185fad6b0ad50b080d09b1ae5aaf08919f9b88395109d82f0b905b4abd09305ab83d1ed039fb3e3a502958fd5a9018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e6979301e38aed0189c4dd2dec9f2db68d1bc0f912ccf30995d30495bd02c08b01a7d501e20006049e019f0f8d0ef3050018029c01ba0102000706d0010d06a001c902000f8d6fe7098668faa382f9e4f33efcc89bafbcc520fe99d1b19fdb0eff97a4ff8eb508ffc1969988d302ffeb87b382f101f083c4d4d2c501e7dfc6b8b7ab01e5cb84faa9d9508196f1c6974d9fece892b93080dac490c115e9869efbef10809e96daeb07a3828aa9a504aece8698e302a4cdba8cfd018580a685f34fe6ca83c51accee819719d7b1e7b91087ddc2ad05ad9f968f05a6edc8a5039b92da8901baf19da70189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01e1d9a50188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f65812c2ba50f8d01ea001c028201c80102030006028801f709863fbfa4a9d1afd521a19383c380cb0f8f88d38797c5098985989df4c3038381ddb4d1c101f281ec84a5d501e9d58ae1fa9b340008028801d5f9ac8cc74df1d8f5fe8930b3c8e7a191168095bac99f109198a2b5db07aadcbe98b504b39df28ed302a783bbe38d01868d9b95e350bb90a6d51ae985b7c719f2cce3891098dfc6bd05b2f597bf4e0007028801c6a7d903000702880197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c028801b08b02001a0288018b01001a028801b7010103000a028b019d6ff909863fc7d9e591d89321a5c7b4fd89cd0f9189988aa7a3098a9f8eb9b1950383b584e8bb8701f2a1f6f1929301e9f487f6c4fd01e7bea4a8d9a950e0d2a5dbb14dfc82d296ff30b9fe96d0b716838ae7b0991093aa87c5bd07abd8f7e5b304b3e8c7f08502a7aaca9c9b01869efee9f550c5e5d9931aecccc8b119f68499ff109af2abeb05b3d0e3f905acbce7b5039efda2af0295ffa2db018aa9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901e3c8b50189b2d72de69d2db68d1bbdab12ccf30994b90494f702bfe101a7bf65812b2ba50f9d0f8d0ef90eb70983038101e701a5694d372321150f0b07050301150fb5010101fe000c2a010fa3020300060301020101013b020211010a02037029043c20081805021500130101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1889,1,true⟩],1909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 2813 0xf8b6fbb098601e1d2d2d4c2f59166c8bcec9eb59f3dc58af4929ff9209e8be7c0b5a70ed3bfc6a8f5a908e5a690cbdfff02f78cdaeecad501eac898b1cdf901e5acd184c3df01e2bcaac69fb74e988890c4d34cb9c5d6ebf52ef4eba3c2e515a9bcb3878b0fd1ceb6c0f7078de9bbd7d904a1f2bdb4cf029df8f5c0910181fce3fa9f4dfe88e2f919ffadcbd319b5b08cf50ff2bafd9905a693d4b3059dd2d2ab0396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301ded1ab018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901e900060291018b01001c029101f901010300060abb01bd098601e1f0c7df829cb766d689ab98a4993dcd9f99f4fc8f20a2aee980a8d10ed5b898baa9df08e6bba8a2ffb902f7beb88bd59301eae7a4e7be8f01e5cb84faa9d94300070abb014ea2b6f7ea854cc3d6fe8df32efb87aea68315aca6a0d78d0fd3d7e4e281078ee28af2af04a2baecf7e9029e9ee9e9b701828e81c7994e88b4918f1a82e6db8519b8dfb4f30ff4c8d8ef05a6edc8a54f00060abb0197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b0abb012cf9f90300190abb011c029101f70100060291019d6fcd098601e3dff0b2fcd6e767c2eda2e79be93e8ec1c88addbf20c4c6f4ffc3a10ee4fda9c5cd8f08efe4e5dcfb8902facca1f4a98301ece08896bfbf01e7bea4a8d9a94500070ab6014ef5adb295954d94e1b89de32face884bff315c2f58dd79d0fe4a2d6ead10796a784c7df04a6fde991b902a0ce8cb3e7018397eeaee94edb8f82bf1a9eafd69519d3d9f4e31085b6b69f05acbce7b54f00060ab6019ad7d7d304000602890188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b51c000b0ab6012cf9f90300120ab6010608aa019d01001c028901e501010300060ed601cf098667d0b9e1e18ae33e96d5ededb9d520c8e9f6bfb6cb0ee6f5fbd781c508f0f9fdb49ac302fafdff91b3c101ecff94ccafd501e7dcd89ebfa33b00070ab9014effdc99bac74d9ef2dfbfe12fb3848fa39115c5defba79f0fe6ac858bdb07979fd3e2b504a7c698d4d302a0f480dd8d0183a98bfbe34ee5bab0d51aa1e8e5c719d7899ce11087c491f505ad96dba74f00060ab9019b8dd0b104000706a10184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b0ab9012cf9f90300190ab9010ef902002006a101cd02000fb56fe509863ef0b58dabafc720f7eb86feab990efca58396c29708fde381f3f4c102ffa180d1a6eb01efd59d9d81c701eaab93aea0e101e7b2ebc0f9894ff1df89d5ed4e8eb18fb5cb2ff7b985e6db53000601f7010ffd9381f7c907a1cebb87e704ade2a3b7f102a49580a3af0184e6d1caa14fd797acc71ac7dd8eed19fc91d4cb109edb82a705b4f3d68d05ac9afc95039fdf80bb41000601f7018acaaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e3bd95018b8b9f2eaeb52cf9f91be8d312ccf309a2f1049bbf02c3d901a9c73c00060ed901b501001c01f701cc01000506a801c702000fbb6feb09860f828ef9cadfb90981a2c8f9d2ef0380b698a8c6a501f0b2c2bed28901eb86af8fd2cf01e88cf4e4e1a75090ebbfc6834eace5859bc5308a8da690b52086cb9fa0fb1083af8cdae707a4b8a8d7e904afbbb281bf02a586dd9fa101859aaab18f4ff699b7891ad288bd831a869fccc510a58495a905b781b1e305aea5a6db03a180ead50295ffa2db018b80a3c73f97b38925f4b89f13ede0c10983abef05b59aa901e788e301e495db018bc1b12ec0bb2cf9f91bf3bd12ccf309a6bf049d9102c4d701aa896581292ba50fbb0ef901d7001a02a501c6010203000d01010b06b0018d6fcf098601e480cde2cb9f8567d1ddc48af6eb3e97b88fa0948d20c99db2d3f2930ee78daea690fd08f1888296f0cb02fb82d687d09901ed828b909a8d01e7dfc6b8b7ab01e2daadd297c14f80d985b3af4d9fece892b92fb3cf839ee915c68181bcc70fe6c5818aa30797ab80beed04a7cd80a5db02a0f7c9a6850183aadbbfeb4ee6b6f38d1aa292a6af19d7b1e7b91087ddc2ad05ad9f968f059eabb5ed039b92da8901a50006028c0189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01deeeed0188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f65812d2ba50f8d43001c028c01e3010100000fd307000504a001df098668bfc4bdc891db3ed9a98baba49d20ebded596d6830ef6e59b8aa78d08fabcdd8697bb02fe949f8287e901eefd9a8f8a9d01e9d58ae1fa9b3b000804a001d4b3afd8df4df1d8f5fe892fe5ebcfe8b915dceb8d80f70ff7a3eff893079ef984aafd04ac95b5e6cb02a3a9d991950184b5eeaadb4fb9f5b39d1abdfcbbdf19f2cce3891098dfc6bd05b2f597bf4e000704a001c6a7d9030007028c0197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c04a001b08b02001904a0011c028c01d201020300070294019f010006029401a1acdfe5893ee1c79aecd69f20f086e9bf82c10ef8e098d6e9ef08fbd3a8b48ca902fec6b891aee301ef9ccbfef89f01e9f3e3a792c9360008049d01deeed4fdb54dfbf6b7dbc32fec8f99b1d315dfd8aeb9bd0ff9afdde5f1079ff2e4e8bf04acdebcbed902a3cffb8ec70184c7a0d8894fc4ad9b9f1ac1b9deb519f68092c3109aefe6ff05b3cff7d54e0006049d019efce1b3040008029401cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c049d01b08b02001a049d018b01001e0294010a049c01d102000f9d6fe1098668cdb1dcfdc9bd3ee1d184cbac8b20f08bfca7bbd50ef8e2c491f89b08fbd4dc8ae1dd02fec6f483cb9f01ef9cf1b8f68b01e9f487f6c4fd01e4cac6b1d8914fdefb92fcd94dfc82d296ff2fec96d897cf15dfdbe2a2810ff9b29db2c5079ff3f68bab04acdf93d3cd02a3d0a8e2d30184c7b5b8bd4fc4b9d58b1ac1bdf1d919f68499ff109af2abeb05b3d0e3f905a3f1d1fd039efda2af01a10007028901a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901e0dafd0189b2d72de69d2db68d1bbdab12ccf30994b90494f702bfe101a7bf3b00060289019d01001c028901d00102030006028f01e3098668db90b58aa7ff3ee9f09feccb9920f4b4d9e9d2870efadde381bcc908fcebbbb48adf02fef993e6d8f501efbca7bdb99901ea92e4c4c6bf3b00070288014fe9b7e9e8b34e86a1c1c2952ff2bb8ca58515e2c9b490eb0ffbbeaee1d707a0ede6daf904ada8a483af02a3f6cfe9b10184d8ea8cff4fcef2ee991ac4fbcfb319f9b88395109d82f0b905b4abd0934f00060288019fb3e3a50400060288018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c028801b68d0200140288012c0100050288018d01001a028801cd01000b0288010f9f6ff309863facb8c7ebf2e92197a3dcbeceb70f8acab5d6d2990986acd3b3fe8f03828ef191aa8501f1ba83b1c0e901ec8aeeafe5ef01e4e8c9bdd09b50be8190c0a34ed8fa8ff7a530a59aa3c09515f9d1e1cbdb108cb3b6c08707a8c5f5eec904b1f6e0a8df02a6abf5c0810185e5b5b4af50a3a085e91ae18ad7a31a94f788a510ae9bbc8905ba89948305a4cab5bf03a2ebf2b50292c0ed93018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301e0f8bf0189c4dd2dec9f2de69d1bc0f912ccf30995d30495bd02c08b01a7d565812b2ba50f9f0f9d0ee10eb70983038101e701a5694d372321150f0b07050301150fbd010101ff00110101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩],1891,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1847component_01Block0 (.nil))
      16 3705 0x108702000ef96faf098602b1e7809b9481b101e0a0ef8bb0e7b565f7d5b3dc80bb3d94ccebeab3bd2084d981d08ee30ec7f9f58d92ad08deafc6a1be9b02f4e597b5ea8901e98fb1b7d9bd01e2bfe1fefca701e1e4c69dcab94ddabb92c8bf4bbff5ffd48d2ecff0a4ded91598d5f9b6d70fc5a5b6f4f307889cd3929d049ec4b1f1ab029c97d0feb5018196b0b9bb4dc0d0a2bd19eaf08bbf198cf8ad8d0fd996b191059ddce5db059bcf8a850391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01ddfb850186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901fb001b0294011086020005029401f302000f8b6fc1098601e2aefafcd197bf66f2b7f2eadc913ddea1c4f39dd720aba3ed9df1890ed9beebead6a708e8f2c0d9cdb102f8a695c8c4bb01eba893dccfd701e4d0c7b4fad54900080acc01b886c9c59d4c9aed91d3c72f8883f8f6ab15b29988b5e50fd881a8a7b90790ddd891f704a3d1e88ae1029eedf3bcbf0182b1faa7914e9dfccad71a89feee9d19ab95fec70fec8a9bd305a483b3f14e00060acc0195ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f126000c0acc01e7f30200190acc011c029401f2010005029401f102000f8d6fc3098601e2ccfca5d4e3f9678089f9ecadb73de6b995f49ba120afc8cec2fbff0edbb8a3d8cfd108ea8895b5969702f8d88791dcdd01ebc7aceef9a101e4eeef90a5934900080ac901c2b9cfd38b4ca4fab08cb12f8ea2c9b1ed15b5848a8b830fda8bc390cf0791d6d8d98104a49ab59be7029f93f7a6f90182c39efab74ea8ac96a11a8db9b28b19aec3f9b10fee978b8505a4dd83d74e00060ac9019684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed726000c0ac901e7f30200190ac9011c028c01f0010005028c01df0100050ac901d3098667ed9ab1f9b7e73ea7f69dfc87f120d1eed8ebd3af0eeb83e2c89aa108f3b5bb91dcc702fbe793db9eed01edc0f681c5f101e6e1aceaf9833b00080ac90195d280c1fb4cf5e4a3d3812fc097cd8dfd15cbdc97b4f30feadd99d9ff07999edd91d104a8df9ea49702a1c495fac90183cdc494e74efba8f2f11aa98dd0fb19c9b3d0810ffefe869505aaaa82874e00060ac90199b2e7d101ba8bbadf0188bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8726000c0ac901e7f30200190ac9011c028c01de0100050ac901dd0100050ac901d5098667faecb8fb898d3eb08deefd85bb20d693ba90dea50eecfd9ab693cb08f4cb8feda5ad02fc9985a4b78f01ede08f93efbb01e6ffd4c6a3c13b00080ac901a08586cfe94cfff1c28beb2fc6b69dc9bf15cec7998a910fece7b4c395079a97ddd8db04a9a7ebb59d02a1ea99e5830183dee8e88d4f85d8bebb1aacc894e919cce1caeb10818af5c705ab83d1ed4e00060ac90199e8cadb01baa3f3b50188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed26000c0ac901e7f30200190ac9011c01fb01dc0100080ac901eb09862185a7e8a8d6b70f82b580efca990981b9b3dcc68f0380bde6c9c28501f0b7a3ddb8e901e9cd89b2f6eb2d00080ac20192b6c9e8a34def8390fcf9308b8792d8952093d9d691f51083d7dbc88707a4cae3e6c904afc6bbf0df02a58cc3f88101859cfbfcaf4ff7e3fde91ad2cbffa319f1db91f9109898beed05b2ddbfcf4e00060ac2019eb88cc902958fd5a9018a92d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf26000c0ac201e7f30200140ac2012a0100050ac201f301001a02a501c50100060ac201140abe018b6fc7098601e38a8ffbe091dd679beffe88e5933df78ffeebd6a520b8a6ed8dddfb0edfb4c8eefc9508ecb9928fb0f302f9bddbafe5d101ec86f5f5aca501e5acd184c3df01e3f4bde5b1cb4ed7d1fcb9b74cb9c5d6ebf52f9afdfdefa115bae7e7e18f0fdea9ffa58b0793cda2cb8504a5aeaead83029fe1b6e0dd0182e6bbe6934ebdbdbda51a94bf94b719b5b08cf50ff2bafd9905a693d4b305a1f393af0396f2998501b8f9dceb0187d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301e086af018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f901e700060291018b01001c029101eb010103000608ad01c9098601e3a89dafe48acb67a9c7c4a1edc53dffaaf5e18ec320bccdabb2ef9d0ee1aee5978fd308edcfa38defe502f9efe184cff701eca69bcfe8c301e5cb84faa9d943000708ad014ee2899acdc14cc3d6fe8df32fa19f8ffba715bdd3fbcfa90fe0b585a98d0794c6d3efe304a5f798dcd502a087c9f3cb0182f7e7b4c54ec7f19fc31a97fb8ac119b8dfb4f30ff4c8d8ef05a6edc8a54f000608ad0197a891e301b9929fad0187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a526000b08ad012cf9f903001908ad011c028c01e901000508ad01d901000508ad01d90986689783f5eab0d53ec182ad8cd0b320df819ddbf9ad0ef180c7d8abc308f780ab81e6f502fd808eaba2a701eea0c9a3cab301e7bea4a8d9a93b000708a6014fb5c38bee914d94e1b89de32fd3a8a0dbd715d4b59ac0f90ff18db5c99d079c91de95d304aabdebd9e502a2b8e38abb018482c4a7d54f9b8fb1b31ab3dabb9119d3d9f4e31085b6b69f05acbce7b54f000608a6019ad7d7d301bad6b3bd0188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b526000b08a6012cf9f903001208a60106028c019d01001c028c01d801000508a601d701000508a601db098668a4dbbc83b9873ec99da48288d120e3a7dc818acf0ef2fae480bf8108f896bc80a5e702fdb294808ccd01eebfeefe86d101e7dcd89ebfa33b0007089f014fbffaaa829b4d9ef2dfbfe12fd9c9b2e7dd15d7a1aeaf930ff398bbcd9f079d8b8fbab104ab86d689b702a2def69da9018493eff6874fa5c393d11ab796b19b19d7899ce11087c491f505ad96dba74f0006089f019b8dd0b104000704950184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b089f012cf9f9030014089f012c2ba50f9f05001c01f401d6010005089f010fb56ff109860f88bb9bba95ab098589f6efd9cd0381d8d2a59def01f1988de19d9b01eaab93aea0e101e8eeffb7ccf550b2d9f5df894e8eb18fb5cb309eb5f9ec9f20a0d396c1bf108a91fdf9b507a7c2adcebb04b1a7e895bd02a682c8ece30185d2cfd4ad5097fccc9b1adda9c48919fc91d4cb109edb82a705b4f3d68d05b0c7a991039fdf80bb0295ffa2db018acaaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e4f691018b8b9f2eaeb52cf9f91be8d312ccf309a2f1049bbf02c3d901a9c76581292ba50fb50ef901d4001a02a101bf010103000901010b06a2018d6fdb098601e5ba80ce91fec168a680a3c2adef3eca8095a7e8a920e3dbc282c8f70ef392a9d2cfd908f8a4cc97fccf02fdb6eedda9c501eec2e7f2b6a901e7dfc6b8b7ab01e492d9a6a0cd4fc0f7fbbce34d9fece892b92fda94e3d7d515d7c3d09c9b0ff3b1cbf2c7079d96c5b48904ab8dc39f9f02a2e2c1d9c1018495c0e2ef4fa6c0bba91ab7c093e319d7b1e7b91087ddc2ad05ad9f968f05a2ccbf89039b92da8901a5000602850189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01e0a4890188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f65812d2ba50f8d43001c028501d5010100000fc5070005049201eb09863f8ca6dabea9f92186b8ecaceba70f82f6f788dfa90981e0fad285ff0380cafe9bacd501f0bfc389d7f901e9d58ae1fa9b3400080492019596adf2d34df1d8f5fe89308cda9bc4e515eec0a3e58b10849e8996f707a4eae1a1d904afd9d3facf02a596caba910185a1c4e09f4ffac2ecf91ad3c0f9d319f2cce3891098dfc6bd05b2f597bf4e0007049201c6a7d903000702850197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c049201b08b0200190492011c028501c40102030007028d019f010006028d01cbc3919293218ae4c1d28fcd0f84f3c0dfc1a30982f8c0b9a7950380fdc0938d8701f0df8ebccc9301e9f3e3a792c92f00080492019fda9499b14dfbf6b7dbc3309382f2c2b715f1afee9e991086abd0ebbd07a5e5a4dfb304b0a396868502a5bd8bc69b0185b3859ff550858393931ad78186b119f68092c3109aefe6ff05b3cff7d54e00060492019efce1b3040008028d01cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c049201b08b02001a0492018b01001b028d010c0492010fc302000f9d6fed09863f94d5b4eec28f218ae9d8d2a2d10f84f5ee8e8fdf0982f9f5a289b90380fdfcb6839301f0dfb495848f01e9f487f6c4fd01e684b5ad98dd509fe6dcac854dfc82d296ff30938ab7b48315f1b3a4e98d1086ae92bc8107a5e6b6f8af04b0a3ede1e902a5bdb9bfb70185b39a919950858fd78f1ad7859d8519f68499ff109af2abeb05b3d0e3f905a8979cd9039efda2af019b0007028501a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901e291d90189b2d72de69d2db68d1bbdab12ccf30994b90494f702bfe101a7bf3b00060285019d01001c028501c2010200000fc102000f9f6fef09863f9cfbaa92e8c5218f95f7ccf3db0f86f2d9a2fab5098491cf94fcd30381b0c586fef101f0ff83dffec501ea92e4c4c6bf01e6a2d0ee87df50aaabf5aa974e86a1c1c2953099b3f9ccc115f4a39fffef1088bbfdeeeb07a6e18ad5a504b0edb9cce302a5e3ffd8fd0185c4dcf9f3508fd1afc51adac5e59719f9b88395109d82f0b905b4abd09305a8f0c8b3039fb3e3a50294a087f7018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e6979301e2afb30189c4dd2dec9f2db68d1bc0f912ccf30995d30495bd02c08b01a7d565812b2ba50f9f0f8d0eed0eb70983038101e701a5694d372321150f0b07050301150fc00102028800190101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1879,1,true⟩],1909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 3260 0xf8b6fb1098601e0b9dfc9959da76682fcf2db8da93d9bb1ab9d87ff20889ff895a8e10ec9c8d9c3efcf08dfabcfa8dcc902f58ec58dc9c301e9a99fe3e9ff01e5acd184c3df01e1a2efeca5d14de38acbf8d54cb9c5d6ebf52ed586adc8b3159b82f1e6dd0fc7828f9891078980fba29f049f80c9faf9029cb794baa70181a4dae0a94dc99cecff19eddef9d519b5b08cf50ff2bafd9905a693d4b3059a8cf1bd0396f2998501a70007029101d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301ddbabd018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f93b00060291018b01001c029101850100060291018d6fb3098601e0d7c0b18680d16690c096a5d1df3da3c08db097b9208cc08780ede70ecbc08397d4e908e0c081f4ccbf02f5c080d1c49501e9c89790c5b901e5cb84faa9d94500070ace014dedb2b097934cc3d6fe8df32edb9e9cf4a5159deaea9dcb0fc98a89d1b70789f8f8df99049fc8c8b98f029cdcef8bd10181b5ecd6df4dd3c19ab919f195de9319b8dfb4f30ff4c8d8ef05a6edc8a54f00060ace0197a891e304000602910187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a51c000b0ace012cf9f90300190ace011b029101108301010400060ace01c3098601e2c5c6f08c9ba166fcdab2f9f58f3de4b69ec9938920aec0fddd96970edafad0b5feb908e9e396d3cbef02f8cbdcf199a501ebbfd1f6a18901e7bea4a8d9a94300070ac6014ebff0d28b834d94e1b89de32f8cdd97d3b515b4aaadd4bb0fd9c9dd9be70791b8e4c6e904a488bcaabf029f8ac496a10182befc8a8f4ea5e486891a8ccc828319d3d9f4e31085b6b69f05acbce7b54f00060ac6019ad7d7d304000602910188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b51c000b0ac6012cf9f90300120ac601060291019d01001c029101f10100070ac6010606ac01e3a7d7fcfecb678a9dd6c4b9c53decc580dca2c320b2e18cc8db9d0edcf1fa89e3d308eaf7c99fbbe502f8fd98b593f701ebdec9a2fcc301e7dcd89ebfa33e00070abe014eca98b6a9c14d9ef2dfbfe12f92f586ffa715b792a68ba90fdbd1d7d58d0792b0e283e304a4d0bae8d5029fb09ee7cb0182d08e80c54eb088b3c31a9082e6c119d7899ce11087c491f505ad96dba74f00060abe019b8dd0b104000706ac0184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b0abe012cf9f90300120abe010606ac019f01001c028201ef010006028201b56fdb09863ec5e7b8aeccc120e1c2afe7d2df0ef292c4a3bcf108f7d7f5e28af702fd9da7a0d8fd01eeb2ea8eeac101eaab93aea0e13600070aba014fbbce84f8eb4e8eb18fb5cb2fd6fbcfe28d120007028201f2a99acbaf079cd8c6a2a104aae8aa94c702a2cf83e69901848cd397974fa198a7c11ab5ddb7eb19fc91d4cb109edb82a705b4f3d68d3600060aba019fdf80bb0400060282018acaaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d1c000b0aba012cf9f90300120aba0106028201b501001c028201d701000606b301bb6fe109863ede93dee7faef20eea2dcaaa1f10ef7f8c19eecbf08fb958dc5dad902feb1d9ecc8f301ef8fd094fcef01eb86af8fd2cf01e6efd1e89ce14fdac5b1d4a54eace5859bc52fe9c39de5e31ff0efa6c5ed0ff8c189f7a1079fc0bed98f04acc0a5cf8902a3c093da970184c088fab94fc085afef1ac081e5a51a869fccc510a58495a905b781b1e305aad4a28d03a180ead50295ffa2db018b80a3c73f97b38925f4b89f13ede0c10983abef05b59aa901e788e301e2fb8d018bc1b12ec0bb2cf9f91bf3bd12f69309a6bf049d9102c4d701aa8965812b2ba50fbb0ef901e1001a02a801d1010103000701011008b101ef02000f8d6fc5098601e2e68e88fafa93678bc0c9f288fd3deda6dfc4b8cb20b394a5ecff950edd899cebdcdb08eb85c4c0d19d02f981ec95c5df01ebe1bde982cb01e7dfc6b8b7ab01e1c0decc8ff74ecb94cdd6994d9fece892b92f93bfc89a8f15b7b49597c10fdbeac2de850792bc8787eb04a4d79deb8d029fb3e4fb930182d1dcb7fd4eb184a1cb1a90ac8b9919d7b1e7b91087ddc2ad05ad9f968f059ae598eb039b92da8901a9000602890189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01ddd7eb0188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f65812d2ba50f8d43001c028901ee0102030006069c01d5098667f8dd8fd19f8d3eaeeb89b0dfbb20d5be9799c4a50eecd6b98bcdcb08f4b3ef86fbad02fc91a582a98f01eddba2d3c9bb01e9d58ae1fa9b3b0008069c019eb69bede94df1d8f5fe892fc5ba90dbbf15ce8ee4d8910fecbe85c995079a84f6f2db04a99cc7ab9d02a1e4a5af830183dc90fe8d4f848a98bb1aac83b2e919f2cce3891098dfc6bd05b2f597bf4e0007069c01c6a7d903000702890197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c069c01b08b020019069c011c028901dd010007069c0106049301b0d8ad91ef3eb783cecea4a920d9e3b5af8cf70eeed08ccfcbd908f5c9d4afe0cf02fcc39c8ff5c501edfabfa0f2a901e9f3e3a792c9360008069c01a8eab5d0e34dfbf6b7dbc32fcbd9b9e3d515d0fa8ed09b0feec8bdf6c7079afe84f08904a9e59cc39f02a28aadb5c10183edb7c6ef4f8ebaf7a91aafbea7e319f68092c3109aefe6ff05b3cff7d54e0006069c019efce1b3040008049301cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c069c01b08b02001a069c018b01001b04930105069c01c5010005069c01ed09862188fd819cabfd0f848aa3bbb6f30982b9aef0bac50380e8baa5be9701f0d1f9f3b3e301ecc5b1a09ec32d0008069c019ba8d191a14eecbb8adfc13090b1fdbdc72097a2a1e0e71085bba9e9ed07a5b29ed38304b084c5cbb502a5ad85fceb0185abdfe7a55080d38ae31ad5c6aea11a9bb59cc110b2a2ccd505bbb699c74e0006069c01a3d3dc910298ce8af1018bf19edb3fcadfb526939fd313fdf28d098ad6e305b9cdd501e8c4c726000c069c01b08b02001a069c018b01001a029501c4010005069c010d0699019d6fd709866886c0fdbec09b3eb78db1d8d9dd20d9e8c4d990c30eeed2b6bfe4cd08f5cb878cd5fb02fcc3d7d9c7a901edfae4c1bfdd01e9f487f6c4fd01e3afd4cae2a74fa8f6eb959f4dfc82d296ff2fcbe0f3bff915d0fdc091b70feecafbead3079aff95b0bd04a9e5f39d8b02a28adaead50183edcc999b4f8ec7a8dd1aafc2b89f19f68499ff109af2abeb05b3d0e3f905a0a7d3db039efda2af019d0007028901a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901dfc2db0189b2d72de69d2db68d1bbdab12ccf30994b90494f702bfe101a7bf3b00060289019d01001c028901db01010000000f9f6fd90986689496adf1d4c93ebfa781f7b2df20de8eabd6f6810ef0ccab909eaf08f6e180a3abe902fcf5d5b6b9a301ee9a85a0d4df01ea92e4c4c6bf4400070494014fb3acb5c6f54e86a1c1c2952fd28186c49315d3e99a9efd0ff0d5d7c1b1079bf8b3b4ff04aaaed2869902a2b0e7f7870183fef587c94f98f9b7df1ab2fde7f519f9b88395109d82f0b905b4abd0934f00060494019fb3e3a50400060494018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c049401b68d02001204940165810200050494011c01fe01d9010100000fc302000fb56fef0986218dae98bed2ab0f8689ae8599e50983d2b59cdca303819bbcb49ee101f0f1edb7bbf501ece4df9ed79501e69685c8ddef50a5f9e7e9a74ef6f58a9d873096e2d7f2b1209bc4afb9911087cbc7fbbb07a6adfde6d504b0cee58ab302a5d3f7ffad0185bdb6c5c3508ba0dcf51ad98af4a71a9ef2888710b4b8e39305bc92f6b105a8cbac8303a48badb70298f3a4d7018c83e4bd3fd396b32698a7851480c59b098bf0f505baaa9301e8e3b101e2a383018b8b9f2eaeb52db68d1be8d312f69309a2f1049bbf02c3d901a9c766e12a2ba50fb50f8d01e4001a029601c201000e0296010fc902000f9f6fe909866982c3da95ea993f81c29cc0a68f2180e5de95bed10f80ae9f95b3df09809bdfc085b90380899fead79301f096b59ee88f01ec8aeeafe5ef01e3cdc3aacccd5087bcb4f8854ed8fa8ff7a53084bdecc88315eae1f7958d1081bfa4988107a3cba7dcaf04aef9fe9de902a4e4bc83b701858ae18d994fecedbb8f1acef9e9851a94f788a510ae9bbc8905ba89948305a0fffb8903a2ebf2b5029186ec95018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301dfe0890189c4dd2dec9f2de69d1bc0f912ccf30995d30495bd02c08b01a7d566e12c2ba50f9f0f9d0ed70eb70983038101e701a5694d372321150f0b07050301150fc80102028a00110101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1879,1,true⟩,⟨1901,1,false⟩],1903,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 2328 0xef36f8d098602acafa7b5c0cf9f01dca2d8d1f3d3db648fe2bcc09ab53c89bb8ad9dcd31fbbe88bd9d58d0ea6e9bfc083e308cabfa68ce8d502ee958cd9cdc701e4fd868096d301e189f3dafdb301debcbeeeaa894ca9d7aadcf14b83a6c8ff912de5e7cceaf714e8badd8dd90fa1f7eef8fd06f893c9d9f30494f292cfc50297918fecdb7ef0c1b1b54c90a79dd319b08d89f118f8e4cc910fccc994e50599c386f70591e99995038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701dada950186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f00006029b01f301001c029b01af0101000010a902000ef96f93098602ada8a396f7a0fd01dcfbb3b2f9cbb164b88bdcfd8aff3ca1d3eafea0991fc8be99c89d870eaccae8db81c908cdf9d8b6cddf02efa8c89299f501e5d9a1c58e9901e1e4c69dcab901df968b8de8fb4cc8b5ecafb34ba1c289ee932df8a0a7b68514f0ebe3afeb0fa88ae2bcd706faf9a18ff90496c8e0d6af029881c4f6b17fa3cdefff4caefbc39919baa996b31982eab5930fd2ed9e8f059bcf8a850593f28f9f0390c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8501dbb29f0186edeb2cf9f92cd5ed1afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901ff001c029101a801000608c7018b6fa5098601df85c3d68bb2b365b187beb3dcdd3cea9e8bebeaeb1feec0c393f4f50ebdeee4abfafb08d8a8efb3fcfd02f2e2fabbfeff01e7edf493f4eb01e3f4bde5b1cb01e1a2efeca5d14da4d1b1a6f94bfc94ccbb992eafcab797af1589fef696a10fbac3bd87e50783aaa7b28b049bcccaeaed029ad2e493b30180bcf3abdd4d8af8b3eb19d8fdbbf919a0fbf0990fe5d9ba8d05a1f393af059a8cf1bd0394abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af01ddbabd018890a12db08b2cd5ed1b9ced0cb0830989cf04908102bce701a5f901e700060291018b01001c029101930100060291018d6fa7098601dfa38ccbe2daa565bebff3f2d7cb3cf2a6abf881ad1ff2dd9d8e8cf30ebfe4c7b4fa9d08d9bcaaecc9ab02f3948ea498b901e88cd2d5c7ad01e492d9a6a0cd01e1c0decc8ff74daef0f1ed8f4c869de28aef2eb5ddaadb89158ce4cdcca70fbcc9e3c9830784a1c4c48d049c948fc2bb029af8a0c1a50180cdf7c0cb4d9594c0ad19dcb1c08f19a4a8bdef0fe7e5bd9b05a2ccbf89059ae598eb0394e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48901ddd7eb0188a2a72db68d2cd5ed1ba0bb0cb1d5098ae90490c702bd9101a68f01e700060291018d01001b029101109102000606ae019d6fb7098601e18fd3f99d99b566aa839feaaebb3db2e8acd9b5bd2094c2ecdfcce30ecf92dffcf4ad08e2d886b1ac9b02f69dace5e48901ea82c6e2dbbd01e684b5ad98dd01e3afd4cae2a74e80ecf69ebf4cd6e78f889f2ee6f4c6f8d915a39288fcd70fccfc97d2f3078bdbadd49d04a0d0b4ffab029da483b0b50181d698e7bb4de6f5a4bd19f7d1e1bf19bf8dab9f0ff8c5d68b05a8979cd905a0a7d3db03988df7cf01a5000702940184d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d901dfc2db0189b2d72de69d2cd5ed1bbdab12ccf30994b90494f702bfe101a7bf3b00060294019d01001c029401ff010005069f01fd02000f9f6fb9098601e1ad9ceef4c1a766b7bbd5a9a9a93dbaf0cce5cbff2098dfc6d9e4e10ed188c385f3cf08e3ebc1e9f8c902f6cec0cdfdc301eaa1a5a4adff01e6a2d0ee87df01e3cdc3aacccd4e8b8cb6e4d54ce0f0a4d7f52eed87babcb315a5f7e0b2dd0fcf82be9491078cd2cae69f04a197f9d6f9029dc9bfdea70181e79cfca94df191b0ff19fb85e5d519c2b9f8f50ffad1d99905a8f0c8b305a0fffb890398c3c585029186ec95018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb301dfe0890189c4dd2dec9f2cd5ed1bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01f2001c028901fc01020000000fb56fcf098667cba8a1ddf0e33e93cbadebc3d520c79ba499eccb0ee69884e8ebc508f0c1cfd8c0c302faeb9ac895c101ecf3b4f6b9d501e8eeffb7ccf501e69685c8ddef4efbe6fce8c74dcfd592c4a72fb0d7b1a5915d0007028201e5c7e5e1db0796f28bacb504a7aaed9ad302a0e5d7d78d0183a2cae1e34ee1c6bad51aa0c293c719e7a4cfa71091d5fbb305b0c7a99105a8cbac83039d9198d740000602820189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f69101e2a383018b8b9f2eaeb52cd5ed1be8d312f69309a2f1049bbf02c3d901a9c765812c2ba50fb543001c028201e501010000000fbb6fd509863eabe48e90879b20d3f1b288b4c50eebf9ae83e9ab08f3fc8282a5cd02fbfed680e1ef01edcfd0bbb19b01e9c9d1fa99fb01e6efd1e89ce14f9ac5bebb894dedf0d3b3a92fc3908bf09f56000701fe01ebdad9a5b50799d7e2e2bb04a981bba1bd02a1d68ce0e30183d5d7a0ad4f809ae09b1aaadea08919f1aab8a91097fa84dd05b2d3ac9f05aad4a28d039eb280f940000701fe0190d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f01e2fb8d018bc1b12ec0bb2cd5ed1bf3bd12f69309a6bf049d9102c4d701aa8965812b2ba50fbb42001c01fe01df010100000fd702000fc36fdd098620e4e499f194bd0ef3d0baa7e6b308f8c9efe4d78502fdc3a5a1c7d701eecacac1fba301eac2bffdd68301e7e78ce7c5f94fc3c3c0d3e14e9695a9f2812fdbdbd9ff871fd7a2d4b3f10ff3f3f3aaad079db4d7aac304ab9fcdfff502a2ebfe98ab018499e7f3e54fa98b92a31ab8aeb0e119fedcef8110a0aa919505b5b8db8705adb5bfc503a088b6d10294a087f7018ad8929b3f8593f525e9bf9313e882cd0980dea305b3d29501e6c68701e3f0c5018c89c92ed8c32cd5ed1c81f512f69309aba7049fa902c5ff01aae165812a2ba50fc30eed0ed70eb70983038101e701a5694d372321150f0b07050301150fd6010200000fd1020d06020405011a271c1c010201010101012b120101011d0418050fcf021d0221201801030201012d12010504080e0212050fcd020502bb00250101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1879,1,true⟩,⟨1889,1,false⟩],1891,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 3053 0xeed6efb098602a9c4b4919cda8501da98c8aee1ecd96396e6db89c8d73bc0f0e9ec92811f95e5e28dfd9f0e95c5c3ef8ab108c0908f8fb9b702eadadaafe8bd01e2e8b3b1b08101def9fc9396a101dde2f2ceeb974bcdbbe5e5ab4aa8d486b28b2daebdbd89cd14cfa7caa7a30f8fbf94adef06efe2c3b7e1048feea8bb870294bff0cfd97dd79bf5d74bb4aaad811991b8e4ab18dad3918b0fb9dcf8e705939efdcd058fe0a38b038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01da828b018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f00006029b01ed01001c029b01c50101000010bf02000ef36f81098602aabcce93eb95db01daf0dbb99bb28763beefb1a3dcc93bd8f683fbeadf1fa2b1d1a8be810e9ba299a9d6af08c3c7dbffb3e902ebed9ed591a301e3c484b58cdf01dfd485b6febf01debcbeeeaa894bec81bcaef54ac6d792aa952dc0e7a49c9314d7d1edc6fd0f95cd8c89b106f2c5f9ecff0491c3c98e990295afcaef877e89ff8fc94bd2e5efdf199bcccff518e4d0eb950fbffbf8b90595a9a8930591e99995038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301dada950186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101f80006029801f301001c029801be01020000000ef96f87098602abb4e896b9d1b101dbc8eec3d4f7b563e6f887bdf0bb3bf0fb9e8bc3bd1faefdc0c2fee30ea0feeee4a2ad08c6ffa8efae9b02ecffe2faba8901e49fd5b8e9bd01e0ae8edae6dd01df968b8de8fb4c8ac792f8bf4ae4da9ea29f2dd3918baed914dffc90e6d70f9bdb83e4f306f5a9b0a29d049398e9e1ab02969fa58eb57ebce2a9bb4bf1a1b2bd19a5e0bbbf18eecec59f0fc69af88b0597b3d2d90593f28f9f038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901dbb29f0186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b301f500050298010ef902001c029801b70100060298018b6f99098602ae9db69ea584b301ddd1a7e381c7bf64df928a8cac913cb98aecbacdd71fd4e18e92c1890eb294ef9486a708d1a68fbf9db102f0b7afeab4bb01e6b2c8c3ffd701e2bcaac69fb701e1a2efeca5d14ce69896d59d4bbee3c28abd2e8a8ec0e6ab14f8fafac5e50fae84eaf7b906fdd3d3c1f7049898cbdae10298eeb3ecbf7fd58bf7914cccd3fad719c49bfe9d198cc7d3bd0fd8f7f781059dd2d2ab059a8cf1bd0391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01ddbabd018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901ee00060298018b01001c029801a10100060298018d6f9b098602aec5bef4bf98a501ddeed8e6bfb3f964ecbfd1bfddb73cc18ccabfeba11fd8fab39babff0eb4898bd29fd108d2b8d3e4c69702f0e89bf6ecdd01e6d18e9ac9a101e2daadd297c101e1c0decc8ff74cf0afb3c38b4bc8e4c687eb2e909cb8c1ed14fbdeb0fb830fb089bdc0cf06feca90a9810498dfd6cbe7029993d1f6f97fe682aab74cd6e7e6a119c7cda28b198ff1c6eb0fdb82a1c7059eabb5ed059ae598eb03929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01ddd7eb0188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01f5001c0291019f0100060291019d6fab098601dfd9e182ae97c965d7ac8cdae7e73d819abae9d7f11ffac4dbe283af0ec3aaefc3eaa108dbccf68f8cc702f3eefcdaaeed01e8c5bbcf95f101e4cac6b1d89101e3afd4cae2a74dc1e99ab1fb4c98ece5f2db2ec18bf69dfd1591f9e4a4f30fc0aed289ff0785fdf6e1d1049d98add497029bbdc2cac90180edb5c4e74da886c2f119e2d7c0fb19aac0e1db0febd4f5f705a3f1d1fd05a0a7d3db0395c497cb01b8aad0c5018796dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01dfc2db0189b2d72de69d2cb1e11bbdab12ccf30994b90494f702bfe101a7bf01e700060291019d01001c0291018d0100060291019f6fad098601dff79285ec848365e4d9d48e998d3d899c98eef5bb1ffede80eaeea50ec59f8c8283cb08dcdfbab4b5ad02f49fe8e6e78f01e8e481a5dfbb01e4e8c9bdd09b01e3cdc3aacccd4dcc80b79fe94ca2ede9f0892ec799edf9bf1594dd9ada910fc2b3a4d3950786f4b3c8db049ddfb8c59d029be2e0d5830180feabf88d4db29aaebb19e688e4e919adead5890feddfa0bd05a4cab5bf05a0fffb890395f9b9d901b8c2ebd70187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01dfe0890189c4dd2dec9f2cb1e11bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01ee001b028901108b01010000000fb56fc3098666f7cee5c3b7af3de1afa3a8bae920acf498cc86b70eda9dc5ae9a9908e9aba9cef68f02f8b98defd28501ebb3ffde88e901e7b2ebc0f98901e69685c8ddef4ebbfff4d8a34d90f995d3832f8ab392e8955e0007028c01d8e6b0f88707918bd0b6c904a3edb0a0df029efcabc8810182b8c2acaf4ea1f4cde91a8ba6efa319d2b7ca831084d0f4bf05ac9afc9505a8cbac83039ac3b0f3400006028c0188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e2a383018b8b9f2eaeb52cb1e11be8d312f69309a2f1049bbf02c3d901a9c73c0006028c01b501001c028c01f3010100000fed02000fbb6fc90986679fd7bbddcba13df9b4bdb893c720b9c087e6c7990edffa9ae8e69708ece2f6bef0c102f9cbd294faeb01ec8fd0e1e5c701e88cf4e4e1a701e6efd1e89ce14edac5cba1ed4daefca1cb8d2f9cdcf9fadb600007028501def4a8d3c90793ef86ebe704a5c2d0f3f1029fec85e7af0182eba5c6a14ec0b090c71a95badaed19dcb5a48d108aeff49105aea5a6db05aad4a28d039be3979d400007028501a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e2fb8d018bc1b12ec0bb2cb1e11bf3bd12f69309a6bf049d9102c4d701aa8965812c2ba50fbb42001c028501ec010005028501e502000fc36fd109863e99bbb5cd89ef20caa59c89f2f10ee7cb8ce1cbbf08f1ad87d493d902fb8f82c6dbf301ed89e7bc8bef01e9858194c1cf01e7e78ce7c5f94f83a2bed9a54dd780b1c0c52fb594d8e8e353000701fe01e786f2f8a10797c8fa888f04a7defcb88902a180fe91970183aeff93b94ee8ffbeef1aa2ffeaa519e9dcf1c51093999ea905b188b4e305adb5bfc5039db89fd540000601fe0189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e3f0c5018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae165812b2ba50fc343001c01fe01e401000501fe01df02000fc96fd7098620d6f18ba4b3d30eeda7e29c97bd08f4e4d4c48e8b02fca1c6ec84d901ede5b8bfe8cd01e9df8ab8a9ed01e8c0d98784eb4fa1e895a2ef4df583bdb8cf2fc7bebffba94c000701fe01ed94ead3e3079aacb0bdad04a9b49d8b9b02a1f0d8b0c50183e1e2adab4f87bb81cd1aad93d5ef19f3dacbcf1099b89dfb05b392dfa905afbeb5cf039ed885ff0292c0ed93018a9dacd53eeab79b25d9badd13dfcfc308fcf5cd05b1acfb01e5e4a901e4c8cf018cbfdb2eeac92cb1e11c8cdf13838509aef504a0fb02c6fd01aba30182000601fe01c901001c01fe01de01000501fe01db02000fcd6fdb098620dfa3d5b689bf0ef1909b98ca9108f789dd8edfd702fd839f84f59d01eea2c3ecfbe101ea9b90d09a8101e8fcb6c6d9b74fb696cefecb4e8985c5b3ab2fd3daafb2ad1fbdd682a1f50ff19e8fe68f079c99aa8bc104aac2b2eda702a2bb94c5b9018483cf93f74f9be2d8e11ab3f69dcb19faaeb2ab109dccf38705b4c4a6ad05b0ef84ab039fc2ca9b0297a1ceb3018ac0ee893efac9a725e392b113e4d8ef08ff9ce105b2de8701e69fad01e583ab018ce3e72ef6cd2cb1e11c93fb13838509b1a904a28702c7d101abcf65812a2ba50fcd0ee10ed70eb70983038101e701a5694d372321150f0b07050301150fda010200000fd90204060715252d08040621230204080b01030112050fd302030298002f0101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩],1881,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1847component_01Block2 (.cons fangEightIntervalAt1847component_01Block1 (.nil)))
      22 3613 0xef36f97098602adfbf69ed992d901ddb8df9f85d1fd64d3fcdfc8b0f33cb2b19fded0c51fd19ff2938bdb0eb0c8d6e5e2b508d0abcdd6d4d302f08ec4c7c6f101e69983dbe6c501e189f3dafdb301dfd485b6febf4cddd6c9a2974b83a6c8ff912e8580df94c114f6d1e5b7ef0facaaf586eb06fcf0ccbda50497dd94a4e30298cfa380fd7fc6f8d1f34cc49597c519c1b1dd9718f8e4cc910fccc994e50599c386f70595a9a893038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701dbef930186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f00006029b01f301001c029b01a301000511bf019d02000ef96f9d098602aef5c4b3ef9eeb01de91f6b78da7d764fcc1bbfab4f93ccadabdc9b9af1fddfed181f3b10eb6adf6a3e2ff08d3e8adaf889902f1a2e4baadb301e6f5de89bbaf01e1e4c69dcab95100070fa3014cfcca8393e54ba1c289ee932e97c681f2a314ff88c6d6ed0fb2c280d0e106ffd897c7cf0499b4f4c4c90299c0a4d4d77ffaa7f7f94ce2feaeaf19cbd4e4e51982eab5930fd2ed9e8f059bcf8a854e00060fa40190c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8526000c0fa401d5ed0200190fa4011c0291019c01000617f4018b6faf098601e09dbbffa4a8e565f68fd190c18b3d93d69789f3ed20849aedceaab30ec7ddd4dde4dd08de9eccb8a2eb02f4dfc492e0f901e98bed92b9ed01e3f4bde5b1cb4500080fa701d9a4b0e8cf4bfc94ccbb992ecf95ea8bc91598aceab3e70fc587a3aec307888ef8e6cd049ebc95a3fb029c93a9cfe5018194b5ea8b4dbfb9f2ed19eabdfbcf19a0fbf0990fe5d9ba8d05a1f393af4e00060fa70194abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af26000c0fa701d5ed0200190fa7011c029101870100060291018d6fb1098601e0bb9987a6f0836683d19acbed8d3d9be3f6adc1bb2088bab7f3a2a50ec9d4df9d8fcb08dfb2ecab89ad02f590f9b9838f01e9aae0ccabbb01e492d9a6a0cd4500070faa014de3caeee3e94c869de28aef2ed5acf5d5bf159b94b5be910fc78efcc795078986e794db049f848ad99d029cb8ffc1830181a5c5cc8d4dc9dcfabb19edf4a8e919a4a8bdef0fe7e5bd9b05a2ccbf894f00060faa0194e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48926000c0faa01d5ed02001a0faa01ed01001a0b8201850100060291019d6fc1098601e2a981c7bba9f366efdde6a6cd9d3ddcd1f0caaeab20aab78a9ae1b50ed98db397e6bb08e8d4ebc1bdbd02f89ca3eb94bf01eba1fc9bb8ab01e684b5ad98dd4500080fad01b5fedebdb94cd6e78f889f2f86e5d2a4ef15b1d18e90e10fd7ccc68ca50790c5da85cb04a3c3b683ad029ee6aecaf30182aec3dc9d4e9bf5b7ab1a89a792b919bf8dab9f0ff8c5d68b05a8979cd94e00060fad01988df7cf01b9c0c281018884d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d926000c0fad01d5ed0200190fad011c029101f30100060291019f6fc3098601e2c6decfbdf19166fd9fafe1f99f3de4dfcfedfbf920aed6d4bfd9a70edb84bdd791a908e9e98bb4a3ff02f8cdd991b6d501ebc0efd5a9f901e6a2d0ee87df4500080fb001c0a59cb8d34ce0f0a4d7f52f8cfcddeee515b4b8d99b8b0fd9d49fa4f70791bdc8b3d904a48babb8cf029f8c84bc910182bfd3be9f4ea698bef91a8cddbfd319c2b9f8f50ffad1d99905a8f0c8b34e00060fb00198c3c5850400070d9c0196c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb31b000c0fb001d5ed0200190fb0011c028201f101010300060fb001d909863ebdf6e7f5d1d320ddb285d6808d0ef0a2b18fe8e308f6c7eaa38bd502fceda3b6aec701ee94e5d28bd301e8eeffb7ccf53400080fb001b1ccc683f14dcfd592c4a72fd0fadd9bf7110007028201f0a8f4b3fd079be486aef304aaa2b782c502a2aab599db0183fc80f4b54f979a92d31ab2b3b0f119e7a4cfa71091d5fbb305b0c7a9913600060fb0019d9198d704000602820189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f6911c000c0fb001d5ed0200190fb0011c028201d90100070fb001050dae01d6a085e0babd20ea90e4c4e7e30ef687d0cde9ad08fa84c9fbbf9b02fe81c3a9958901eef1bfffe0bd01e9c9d1fa99fb3000080fa901d0bffff5bf4dedf0d3b3a92fe3bffff9d91feced9583970ff6bffffdf3079ecbd1b99d04abfa97a2ab02a39bb6edb50184afb09abb4fb683a9bd1abcd6b8bf19f1aab8a91097fa84dd05b2d3ac9f4e00060fa9019eb280f90294a087f7018a90d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f26000c0fa901d5ed0200140fa9012b0100050fa901ed01001f0dae010fcb0208020201010220221a070d0804030201200d0d07110d010218050fc902032100230f86010ef96fa3098602afeff4eab885b501deebd5d6cb9dc965a5a6f8e881e73ce397aef1cdf11feae7d5c1cdaf0ebc97ecd880a108d7a7f4b4e6c702f2b7fc91cced01e7d383ab8bf101e2bfe1fefca701e0ae8edae6dd4d9bd6b983fb4bbff5ffd48d2eaa9aa29bfd1587c68fc6f30fb8de8bb3ff0782c28597d1049b8e838e97029ab281d0c90180ae80dee74d8280b8f119d68092fb198cf8ad8d0fd996b191059ddce5db0597b3d2d90391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01dcc7d90186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901f7001c0294019501010000108102000f8b6fb5098601e0f887a9f3cefb669fa69ed7bb953dacb0c5ce89f3209193aac7afed0ecdcecdc3ad8308e1e2aec281b502f5f68fc0d5e701e9ea82e283f301e4d0c7b4fad501e2bcaac69fb74df8d6a0d6d14c9aed91d3c72ee280c6e79715a0f4ceddb90fcbaaecf7dd078afc9a9f9304a097a9aca5029d868fc7fb0181c8ccf2954ddee1aaf319f4f5e3d119ab95fec70fec8a9bd305a483b3f1059dd2d2ab0395ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101ded1ab018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f901f100060294018b01001b0294011080020005029401ff02000f8d6fb7098601e195f0b394c69d66aceda2f288d33db4c1c8919ee52095b4d0b9e5bb0ecfc6bbebdcd508e2f78aa784b302f6a7d8e2ac9101ea8982d9f4e501e4eeef90a59301e2daadd297c14e8380f3a6f74ca4fab08cb12ee89a91fde115a3ddab8acf0fcdb3b0d4cb078bf4b983c504a0dfbbe8c3029dabf4d59d0181d9e3c9d34de988c5e519f8adc1f719aec3f9b10fee978b8505a4dd83d7059eabb5ed039684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701deeeed0188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f01eb00060294018d01001c029401fe010005029401ed02000f9d6fc7098601e384b8fd9c80ad6799a5c4c6f4c33df5c9dcaac5f520b7beffcd92ab0edf85aeaed9e508ec9ce8cf9ca302f9b4a2efdee101ec818298fbf501e6e1aceaf98301e4cac6b1d8914ed5d688a9a74cf5e4a3d3812f99e6ebb2b115baa38df3ff0fddf7cebbbb0793b6afa6d504a5a0cfcab3029fda9dbfad0182e39985c34ebbc29cf51a93ebb4a719c9b3d0810ffefe869505aaaa828705a3f1d1fd0399b2e7d101a90007029401bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701e0dafd0189b2d72de69d2ce7f31bbdab12ccf30994b90494f702bfe101a7bf3b00060294019d01001c029401ec010200000feb02000f9f6fc9098601e3a2a286bcf7cf67a6ecc8e1c2813dfddadeeddae720bbe0a5bfc7f90ee0fd9cd789b708edb1c4b49fa102f9e5ec91b58b01eca08290ece701e6ffd4c6a3c101e4e8c9bdd09b4ee080daf9cd4cfff1c28beb2fa080b6c8fb15bd8beaa1950fe0809298a90794aece8b8704a5e8e286d102a08082cccf0182f4afdd814ec5e9b7e71a97a392cd19cce1caeb10818af5c705ab83d1ed05a4cab5bf0399e8cadb0292c0ed930188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01e0f8bf0189c4dd2dec9f2ce7f31bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01f8001c028201ea01020000000fb56fdf09863ed795fad0c0cd20eacec6aa95d30ef6a3da9395bd08fa95b68bc08b02fe879283ead901eef581b7c6cd01e9cd89b2f6eb01e7b2ebc0f9894fd1d5e7ecef4def8390fcf92fe499f1c1a956000701fb01f6ddfb95e3079ed9a0dbad04ac82ad9d9b02a39fdadec50184b1a99fab4fb798dfcd1abd889fef19f1db91f9109898beed05b2ddbfcf05ac9afc95039eb88cc940000701fb0192d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e3bd95018b8b9f2eaeb52ce7f31be8d312ccf309a2f1049bbf02c3d901a9c765812b2ba50fb542001c01fb01d301000501fb010fbb6fe5098620f7b2b881b6bd0efc8ba58ca4b308fdd3c9bac98502ff9bede8edd701efd2819f99a301eaa880c4f6a501e88cf4e4e1a74ff0d5dfdde14e8daaeca7b72ff6e6d385871ff9dc9a92890ffcf7c6acad07a1c1fd88c304addae4d1f502a4918a86ab0184e4eda5e54fd68eb0a31ac7afbae119fbe582b7109ebf8d8305b4eaaf8105aea5a6db039fd9b5e702958fd5a9018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e495db018bc1b12ec0bb2ce7f31bf3bd12ccf309a6bf049d9102c4d701aa8965812a2ba50fbb0ef30ee10eb70983038101e701a5694d372321150f0b07050301150fcd010101f800250101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1877,1,true⟩],1909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 3299 0xf8b6faf098601e09b95ada5d8c565f589dab485ab3d9385e9b8e9cd2083f0e1f38cd30ec7cac3e2eebd08de938f888f8b02f4dbdaadafd901e989baedefcd01e5acd184c3df01e18497a78da34dd8bea4cfef4cb9c5d6ebf52eced8c996a9159890fead870fc4f2eddce3078885d4e4ad049eb6ccbc9b029c90b49fc50181938c8eab4dbed488cd19ea9c82ef19b5b08cf50ff2bafd9905a693d4b30599b291a70396f2998501a70007029101d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301dd9ca7018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f93b00060291018b01001c0291018701010300060afa01b1098601e0b8f28ea0aea36682cb928edaed3d9b93be88e9db208890a6cde2850ec9c1cbddc3eb08dfa7adb88f8d02f58d8f92daaf01e9a8adff93db01e5cb84faa9d94300070afa014de2e4d586c94cc3d6fe8df32ed4efccd0df159af8c5def10fc6fac49af50788fdc1f4fb049efec192fd029cb689dfa30181a49bd9ed4dc8f782db19edd2abc919b8dfb4f30ff4c8d8ef05a6edc8a54f00060afa0197a891e304000602910187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a51c000b0afa012cf9f90300190afa011b02910110850200080afa01c1098601e2a6d895f5dc9366eed6cfe486fd3ddc80e388eacb20aa8ccca38d950ed8fa8bb2eedb08e8c9a0b88f9d02f898b5bdafdf01eb9fc789b4cb01e7bea4a8d9a94300070af2014eb597d8bc994d94e1b89de32f86a7e8a48f15b1b580edc10fd7b7f88c850790bcaaf9eb04a3bde6c98d029ee3b5dd930182ad98b5fd4e9b8ed3cb1a8984f19919d3d9f4e31085b6b69f05acbce7b54f00060af2019ad7d7d304000602910188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b51c000b0af2012cf9f90300120af201060291019d01001c029101f30100070af2010606d801c4b4f6f0b1f166fc9887bedcbf3de48eb7d8ead920aeac90fde2c70edaf193adc48908e9ddbee88f9f02f8c9eaa2dab501ebbeba9ad8d901e7dcd89ebfa33e00070aea014ebfbe88f2f34d9ef2dfbfe12f8cbeebdec515b49cc89fab0fd9bfceca970791b4988ab904a485db9fef029f898b9cf10182bea881bf4ea5b1cdd91a8cbb99f319d7899ce11087c491f505ad96dba74f00060aea019b8dd0b104000706d80184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b0aea012cf9f90300120aea010606d8019f0ef903001b06d801050aea01db0100050aea01d909863ebda4dac8ebf320dd8784e38ded0ef08eeaf2ef8308f6bc8cf88fb502fce9aefdafe701ee92acd8e5f301eaab93aea0e13400070ae3014fb0e49dccd14e8eb18fb5cb2fd0bc91e197120007028501f09485f5dd079bdac8c19304aa9cdedaa502a2a7b7d9fb0183fad3c0954f96b28cf31ab290d9d119fc91d4cb109edb82a705b4f3d68d3600060ae3019fdf80bb0400060285018acaaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d1c000b0ae3012cf9f90300120ae30106028501b501001c028501da010005028501d502000fbb6fdf09863ed5cdd8b8ec9d20e9e5d2f38e830ef5f482e2ef8d08f9f8e8888fbb02fdfdcdadafe901eeef868cd29d01eb86af8fd2cf01e6d097cfa8d34fcfd7aef0df4eace5859bc52fe3819c90b91fecc3a880b70ff6ab89b093079ec28ff2fd04abf4bcdecb02a398b899950184ae82a2db4fb59afb9d1abcb3d3df1a869fccc510a58495a905b781b1e305a9f7a19703a180ead50295ffa2db018b80a3c73f97b38925f4b89f13ede0c10983abef05b59aa901e788e301e2dc97018bc1b12ec0bb2cf9f91bf3bd12f3c909a6bf049d9102c4d701aa8966d32b2ba50fbb0ef901e5001a02ce01d401020300050f8401270301020101011f011907201504241e02020109080b010101021a050fc9020320000c01011008ad018d6fc3098601e2c79af784bfc966fdbae4d3bfe73de4f08998bff120aedfa3a59baf0edb88b2f9d2a108e9ebb895e4c702f8cebdb1f6ed01ebc1aeadfdf101e7dfc6b8b7ab01e1a281fe8eb54ec0ba8fa9fb4d9fece892b92f8d89a2e5fd15b4beb2dcf30fd9d8b6a1ff0791bfbbc9d104a48cbdac97029f8cd0f2c90182bff69ce74ea6adaaf11a8ce4b8fb19d7b1e7b91087ddc2ad05ad9f968f059a8aacd1039b92da8901a5000602890189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01ddb9d10188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f65812d2ba50f8d43001c028901f10101030006069c01d3098667eac8b9d388973ea6abbc989ec120d184be80c0df0eead3bf8beef108f398bfbaa8f702fbddbfe8e2fd01edbaf194bcc101e9d58ae1fa9b3b0008069c0193d0b1beeb4df1d8f5fe892fbefd848c8d15cb95f69ce30feaa9d6d9af079987a7b4a104a8d197d2c702a1bce7e8990183ca97f5974ef9a7f9c11aa8b7fdeb19f2cce3891098dfc6bd05b2f597bf4e0007069c01c6a7d903000702890197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c069c01b08b020019069c011c028901df010007069c01060493019a94a3819d3eaec2f2c89aab20d5a991abf5b50eecccf0ce92bb08f4ae90aef1bd02fc8fb08fd0bf01edda89c1a4ab01e9f3e3a792c9360008069c019e8395e1b94dfbf6b7dbc32fc59bc0a0ef15ce80eed4e10fecb3eae0a5079a80a4f1cb04a999e2f7ad02a1e2ead6f30183dbbc909d4f83d7a3ab1aabf2b6b919f68092c3109aefe6ff05b3cff7d54e0006069c019efce1b3040008049301cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c069c01b08b02001a069c018b01001b04930105069c01c7010005069c01eb09862184bca689b8e70f828491a799e909819c8ab18fbf0380b483bb859501f0b195ae9ab901ecc5b1a09ec32d0008069c0190b1e4de934eecbb8adfc13089ead685a52092f185cb851083a3c7acb707a4b389949904afb89f8c8f02a5858a98d1018599cab9df4ff5dfefb91ad1f5a5931a9bb59cc110b2a2ccd505bbb699c74e0006069c01a3d3dc910298ce8af1018bf19edb3fcadfb526939fd313fdf28d098ad6e305b9cdd501e8c4c726000c069c01b08b02001a069c018b01001a029501c6010005069c010d0699019d6fd5098667f8aab798a4e13eaeccd4a8968720d5ae9ffcd4d90eeccf9a95e0d708f4afc2f3ba8102fc8febd193ab01eddaaedce88701e9f487f6c4fd01e390d7b697c54f9e8fc9cdad4dfc82d296ff2fc5a2f8fb9b15ce849fdaf50fecb6a8a989079a81b59ea704a99ab9c5b102a1e39885ef0183dbd0dfe14f83e3d3871aabf6c6ad19f68499ff109af2abeb05b3d0e3f9059fcc87a1039efda2af019d0007028901a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901dfa4a10189b2d72de69d2db68d1bbdab12ccf30994b90494f702bfe101a7bf3b00060289019d01001c028901dd01010000000f9f6fd709866885fdf99ff78b3eb6e595c6aded20d9d3bc86b0b30eeec8ecdffedd08f5c5a7d398eb02fcc1e2c6b2f901edf9cb9af3ed01ea92e4c4c6bf440008049401a8c3dea6cf4e86a1c1c2952fcbc29efdc915d0efc8a1e70feec0dfd4c3079afac2e0cd04a9e38eb9fb02a2899ff9e50183ecf7a08b4f8e94aced1aafb1b9cf19f9b88395109d82f0b905b4abd0934e00060494019fb3e3a50400060494018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c049401b68d02001204940165810200050494011c01fe01db010100000fc502000fb56fed09862188ecf0f1a1910f8482f990c99f0982b4fbf0abf90380e6fed08ed301f0d184c5f5cf01ece4df9ed79501e5f6d7caa59d509b81c1fcc54ef6f58a9d8730909ac197c3209792c8efe31085b3c0b2c107a5aed7b9ef04b082b4bca902a5abf6f4f70185ab9ee3d95080ac88cf1ad5b9adc51a9ef2888710b4b8e39305bc92f6b105a7eecf9903a48badb70298f3a4d7018c83e4bd3fd396b32698a7851480c59b098bf0f505baaa9301e8e3b101e28499018b8b9f2eaeb52db68d1be8d312f3c909a2f1049bbf02c3d901a9c766d32a2ba50fb50f8d01e4001a029601c401000e0296010fcb02000f9f6fe7098668f49ca187a5fb3ef8f7adb7c9fd20fca691da88a30efea8cdeee0ed08fefee1f5d3db02ffd4f5fcc6c901eff5d8e7effd01ec8aeeafe5ef01e3aec28d98d74ffcc8a2cfff4ed8fa8ff7a52ffdf894e39915e7e5958a970fffa886f6b307a2ccb1d8dd04aeadeaceeb02a4bcca90f50184f8d09efb4fe1fcf8fd1acba9d2ff1a94f788a510ae9bbc8905ba89948305a0a4a2cb03a2ebf2b50290e1d2af018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301dfc1cb0189c4dd2dec9f2de69d1bc0f912ccf30995d30495bd02c08b01a7d566d32c2ba50f9f0f9d0ed50eb70983038101e701a5694d372321150f0b07050301150fca0102028a00110101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1847component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1877,1,true⟩,⟨1901,1,false⟩],1903,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 2488 0x10b302000ef36f8b098602ac86b1a0bbdbad01dc84d7a8f087a1648290b5bec98f3c81a3b9d8df891fb7c3aab4ca970ea4f087d28ab908c9a9d1b19fef02ede39b90b5a501e4ddeceded8901e189f3dafdb301de9e9792ffcb4c9fa4a4cf834b83a6c8ff912ddfc8fcafb514e5cfdbb8bb0f9fedd48fe706f79ac992e90494a9c5bebf0296eb8c82a17edf9cde8f4c85f7d28919acd2c68318f8e4cc910fccc994e50599c386f705918fc9af038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701dabcaf0186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f30006029b01f301001c029b01b20102000010ab02000ef96f91098602acff9cc4ac87e701dcdda5fef5d2c364aab496e482cd3c99b8f488e7fb1fc497dba38be50eaad0ccb2ee8b08cce3c7b88eed02eef6c2bdafcf01e5b9fbead1fb01e1e4c69dcab901def7d79883814cbdfece9ba94ba1c289ee932df1ff95a9ff14edffcfc1d10fa5ffdcb8d506f9ffefeb9b0495fff6a6dd0297dbb1e3c37f92a2a1cd4ca4c7e0fb19b6eda0a91982eab5930fd2ed9e8f059bcf8a850593989bad0390c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8501db94ad0186edeb2cf9f92cd5ed1afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901ff001c029101aa01020000000f8b6fa3098601dee7928186b4a965a39fbad4af873ce1f9a39982d11fea94edeed0cf0ebbf29ad5998108d791a9ccdbe702f2b0b8c49ecd01e7cea8e180d101e3f4bde5b1cb01e18497a78da34d9a8dcb809b4bfc94ccbb992ea9a1e099dd15878fabdd930fb8b5f5b39f0782afe3f4b1049b8388dfb7029aaca387a90180abb2ec874d80b88dd119d5bdaf9b19a0fbf0990fe5d9ba8d05a1f393af0599b291a70394abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af01dd9ca7018890a12db08b2cd5ed1b9ced0cb0830989cf04908102bce701a5f901ee00060291018b01001c029101950100060291018d6fa5098601df84d6f388a2df65b0d685e0ecf13cea80b6d3daf71feeb0fe93bbe90ebde7dca08fc708d8a4d0f9d69102f2e1c5d39cdb01e7ed838accf701e492d9a6a0cd01e1a281fe8eb54da4abd8eefd4c869de28aef2eafb3e8c2cb1589f4d2b5c50fbabbf896990783a6f0e797049bcac3d7c1029ad1daa7df0180bcb4d7f14d8ad2e7f719d8f0f7fd19a4a8bdef0fe7e5bd9b05a2ccbf89059a8aacd10394e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48901ddb9d10188a2a72db68d2cd5ed1ba0bb0cb1d5098ae90490c702bd9101a68f01e700060291018d01001c029101930100060291019d6fb5098601e0f0fe8397968f669c8adec4dbc13daab9d2a99da720909280ba95b90ecd93e8f7c3f708e1bf8be1a8e102f5eaaecb8dcb01e9e2d5d7afa701e684b5ad98dd01e390d7b697c54df69cc7e58d4cd6e78f889f2ee0c4ab89bb15a09f87f8d50fcaec8eade9078adfd7fdc704a0869b9891029cfd94ab8f0181c4c3b6c14ddca8baa719f48dbe8d19bf8dab9f0ff8c5d68b05a8979cd9059fcc87a103988df7cf01a5000702910184d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d901dfa4a10189b2d72de69d2cd5ed1bbdab12ccf30994b90494f702bfe101a7bf3b00060291019d01001b02910110810200060291019f6fb7098601e18ec2f59984c566a9c1a9d199ab3db2c0e5e3f5cd2094ae90df80d30ecf89aac2babd08e2d2b38ea38b02f69bbbda8bd901ea81b080fbcd01e6a2d0ee87df01e3aec28d98d74e80bad5d3ef4ce0f0a4d7f52ee6d6b3b2a915a384aed1870fccf29190e3078bd6e4f0ad04a0cdd6909b029da2cbcbc50181d5c5a2ab4de6c394cd19f7c186ef19c2b9f8f50ffad1d99905a8f0c8b305a0a4a2cb0398c3c5850290e1d2af018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb301dfc1cb0189c4dd2dec9f2cd5ed1bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01ee001c028901ff010006028901b56fcd098667bd99e3dac1b93e8b8fbbe9c0ef20c2e3c3f49bf10ee495fbfad2bf08efa6e3fce4d902fab7cbfef6f301ecd391cac2ef01e8eeffb7ccf501e5f6d7caa59d4ef185ee96a54dcfd592c4a72faa9d8ef3e3560007028201e3b4afd1a10795f4f2df8f04a6dfdeb98902a0beabb097018390d9c4b94ed6e8f5ef1a9cf8a7a519e7a4cfa71091d5fbb305b0c7a99105a7eecf99039d9198d740000602820189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f69101e28499018b8b9f2eaeb52cd5ed1be8d312f3c909a2f1049bbf02c3d901a9c765812c2ba50fb543001c028201e7010006028201bb6fd309863ea3a4f699c9e120cfb7f4e2ddbf0ee9f6c0dbb69108f2e0da83d3d702fbcaf3abf19d01edafa0c7a7e101e9c9d1fa99fb01e6d097cfa8d34f8fe097e2cb4dedf0d3b3a92fbcd3a7eead4f000701fb01e9c6b7fa8f0798da99b7c104a8b68fa1a702a1aed191b90183c3df87f74ef5b984e11aa79381cb19f1aab8a91097fa84dd05b2d3ac9f05a9f7a197039eb280f940000701fb0190d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f01e2dc97018bc1b12ec0bb2cd5ed1bf3bd12f3c909a6bf049d9102c4d701aa8965812b2ba50fbb42001c01fb01e101000601fb01c36fdb098620e0a8b5f68aa70ef1ccc78790a908f7adf7b7bcff02fd8fa7e7e9d501eeaa89edd8f901eac2bffdd68301e7c7c2abad9b4fb8d8cf9dd34e9695a9f2812fd59bc991e548000701f401f1dec385f7079cb6cd82d904aad3fb81cf02a2c4ae9391018487e6b79f4f9ea3edf91ab4e1a4d319fedcef8110a0aa919505b5b8db8705acd88ebf03a088b6d140000601f4018ad8929b3f8593f525e9bf9313e882cd0980dea305b3d29501e6c68701e3d1bf018c89c92ed8c32cd5ed1c81f512f3c909aba7049fa902c5ff01aae166d32a2ba50fc343001c01f401d901000501f4010fc96fe109860ef7ad8be7f3fb08fae7edbeabfd02fea2cf94e3ff01ef8698eabdeb01eb9d92c0a38901e8a182b0b0d14fd7b2f8e9f94eb4b0eae1832fe7d1e28caf1fd2fa94a4830ff7f0cbaee5079f9bf3db8b04acaaabe9ed02a3b4d3f4b30184baebfadd4fbcf3fceb1abefbfef91a88e2d88310a6ce9abf05b7c4de9505aee0e0bd03a1a99ef30294a087f7018b8ddfd13f9dc2df25f88eb913efd6e709849be905b5ddbf01e79f9501e4a9bd018cbfdb2eeac92cd5ed1c8cdf12f3c909aef504a0fb02c6fd01aba366d3292ba50fc90eed0ed50eb70983038101e701a5694d372321150f0b07050301150fd3010101f100250101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1877,1,true⟩,⟨1889,1,false⟩],1891,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 3258 0x10c902000eed6ef9098602a99befb4ead5ff01d9faeba6dfa5bb6389a591ce9cd53bb8e38ac8c4b31f91c697e985ad0e93ceb9afdfc308befbef9cd2f502eaa9a589c6a701e2c9bff7beb301def9fc9396a101ddc4d78dfc954bc395a7ea914aa8d486b28b2da8a6b1bfd714ccbfff9cf90f8db7bb959d06eeead589d3048fa6b385e502949a9adebb7dc68c93d54baa87a5b3198e82b79118dad3918b0fb9dcf8e705939efdcd058f86f7b1038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01d9e4b1018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f30006029b01ed01001c029b01c80102000010c102000ef36eff098602aa93f9879bada101dad2f2affabae563b1a8ad898f8b3bd0e581b8d5ed1f9e90abb688b30e99aaab81a6dd08c2b3809ab0eb02ebbbd5b3baf901e3a584bd9bed01dfd485b6febf01de9e9792ffcb4be1d6e9decf4ac6d792aa952dbacdd985c914d4e99199e70f93c4c8acc306f1cddb88cd0490fbb6d1fb029589e5e1e57df8e8b88b4bc8bed4ed199894f1cf18e4d0eb950fbffbf8b90595a9a89305918fc9af038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301dabcaf0186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101f80006029801f301001c029801c001000504b3010ef96f85098602ab8c82d9cc84c301dbaaf9b995d08f63d9abc8c481c13be8e6f8a8e7a71faadabf838bb90e9f869cd2edf708c5ea91988ee102ecce85ddafcb01e480c982f9a701e0ae8edae6dd01def7d79883814c8098abd38d4ae4da9ea29f2dccf580cbbb14dd92a396d50f99d1d5c3e906f4b0e187c70492d0ba9e910295f9b0e58f7eabc4dcc14be6f684a719a2a7ac8d18eecec59f0fc69af88b0597b3d2d90593989bad038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901db94ad0186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b301ef0005029b010ef902001c029b01b90101000010a502000f8b6f97098602adf49fd0de8aa901ddb38ed4e7908d64d1b59af4d8e33cb0ecdcf99bd51fd0b8f9ea94cb0eb099f1c7c3c508d08fc491a8c302f08596db8dc101e69396d491d501e2bcaac69fb701e18497a78da34cdbdcf1b0c74bbee3c28abd2e83eaf79d9114f68dd98d9f0fabf8fd89db06fcd9f384b50497cfc582d30298c891ef8d7fc3d9c9e34cc29c92d519c0dedbc7198cc7d3bd0fd8f7f781059dd2d2ab0599b291a70391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01dd9ca7018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901f800060298018b01001c029801a401000512cb010f8d6f99098602ae9ca2ec98fcdf01ddd0bbd7f0979b64dee0f9b2fef53cb8edaf9ecc931fd4d1d5d995cd0eb28dece2dba308d1a1f4bb9d9502f0b5fc93df8701e6b1d896869301e2daadd297c101e1a281fe8eb54ce5f2dcd7b14bc8e4c687eb2e89f884b4b714f8f0df8c990fadfdac91bd06fdd09fd9b3049896c69c850298edaaf09b7fd4cdd5f54cccaecd9319c48fc4b1198ff1c6eb0fdb82a1c7059eabb5ed059a8aacd103929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01ddb9d10188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01f6001c029101a10100060291019d6fa9098601dfbba3f0b8d08b65c9beeda5b0853cf8f2c1c9d0831ff697b4d19ddd0ec1adc6bc999308dab4f78ac2a502f3bca7d8ebb701e8a5e4a5aa8301e4cac6b1d89101e390d7b697c54db7a1b78e814c98ece5f2db2ebae0edeee7158f898f83e90fbea0a4cfcd0785838581a3049ccecfe795029b96f2f98b0180dbeeb7854d9dc2a18319df968b8119aac0e1db0febd4f5f705a3f1d1fd059fcc87a10395c497cb01b8aad0c5018796dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01dfa4a10189b2d72de69d2cb1e11bbdab12ccf30994b90494f702bfe101a7bf01e700060291019d01001c0291018f0100060291019f6fab098601dfd8d0f3c1d79965d6eacbe3d6973d80f393ef80c11ffab090c09edf0ec3a1c1d7b0f108dbc7a7b4b6f702f3ed8d91bcfd01e8c4a5e79ec101e4e8c9bdd09b01e3aec28d98d74dc1b7a2b4eb4ca2ede9f0892ec0edfb868d1591ec9582e30fc0a4d3d7af0785f9b1d6a1049d95d180c7029bbc8bfa990180ece2c3974da7d4dbc119e2c6f3eb19adead5890feddfa0bd05a4cab5bf05a0a4a2cb0395f9b9d90290e1d2af0187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01dfc1cb0189c4dd2dec9f2cb1e11bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01ee001b028901108d020006028901b56fc1098666e9cbdb90f9dd3dd8fa9d8a95eb20a8c08385a9f50ed89d8d82b5fb08e891bb81b9fd02f885e980bdff01eb93f6bc9feb01e7b2ebc0f98901e5f6d7caa59d4eb1a7bedff94d90f995d3832f83fe8c86af560007028901d6d4d9ace507908f9cfd8b04a3a2de97ed029ed59f86b30182a6dfc8dd4e979fdeeb1a87dff4f919d2b7ca831084d0f4bf05ac9afc9505a7eecf99039ac3b0f340000602890188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e28499018b8b9f2eaeb52cb1e11be8d312f3c909a2f1049bbf02c3d901a9c73c0006028901b501001c028901f501010000000fbb6fc709866791cef6cbec933df0fc93faa7a520b58a96d2acfb0eddf8fed3fd9508ebc8cbff97f302f99899aab2d101ebefbb81fda501e88cf4e4e1a701e6d097cfa8d34ecfe980d4b74daefca1cb8d2f96a5b3cca15d0007028501dce1e6c48b0792f2a2fc8504a4f7e1e483029fc4ea89dd0182d9bbed934eb5d78ea51a91f2afb719dcb5a48d108aeff49105aea5a6db05a9f7a197039be3979d400007028501a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e2dc97018bc1b12ec0bb2cb1e11bf3bd12f3c909a6bf049d9102c4d701aa8965812c2ba50fbb42001c028501ef010100000fe702000fc36fcf09863e90fedd8fe99d20c5ed868eb1830ee5c8ebc0dc8d08f0928da6eabb02fadbaf8cf8e901ece9c189cf9d01e9858194c1cf01e7c7c2abad9b4ef8c0adefdf4dd780b1c0c52faed9e8a9b9590007028501e4f3a2e3930796cbd5cffd04a793e6c9cb02a0d9ce8e9501839d8c9ddb4edea0f89d1a9fb5d2df19e9dcf1c51093999ea905b188b4e305acd88ebf039db89fd540000602850189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e3d1bf018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae13c0006028501c301001c028501e6010005028501e102000fc96fd509863ea980d3fffad720d2b799dbb4890eeba4dd92a3a708f3c99ea4c8b102fbeddfb6edbb01edc585cfacd701e9df8ab8a9ed01e8a182b0b0d14f9781efe49d4df583bdb8cf2fc1818fefab53000701fe01eb80affab90799aedbcef704a8e8ea95e102a1c99991bf0183cfe8c2914efcd8a7d71aa9c88d9d19f3dacbcf1099b89dfb05b392dfa905aee0e0bd039ed885ff0292c0ed93018a9dacd53eeab79b25d9badd13dfcfc308fcf5cd05b1acfb01e5e4a901e4a9bd018cbfdb2eeac92cb1e11c8cdf13838509aef504a0fb02c6fd01aba365812b2ba50fc90189001c01fe01e001000501fe01dd02000fcd6fd9098620dae8d1b9b68d0eef8cd3c8d2e308f5edfef8b1d502fccfaaa890c701ee8288d395d301ea9b90d09a8101e8dcd7deb2f54fabadc6b1f14e8985c5b3ab2fcd9baa9df74c000701f701ef898e89fd079b9bb4f8f304a9f6ecc8c502a293cb93db0183f1d0dab54f90fd9cd31ab0a9def119faaeb2ab109dccf38705b4c4a6ad05b0919791039fc2ca9b40000701f701c0ee893efac9a725e392b113e4d8ef08ff9ce105b2de8701e69fad01e4e491018ce3e72ef6cd2cb1e11c93fb13838509b1a904a28702c7d101abcf66d32a2ba50fcd42001c01f701dc010200000fdb02000fcf6fdb09860ef180cee3eac108f780afa2a6a702fd808fe0e28d01eea0ca958a9101eab993dc928b01e8fac2b5b4874fb5c3b1d8db4e9386c9b0d92fd3a8b7b59d1fb9b180c7cf0ff18dbd91df079c91e1cdf104aabdede1f702a2b8e494e9018482c4e6c74f9b8fd7911ab3dac7db19fdd8a5d9109fd79dcd05b59d89ef05b0e9b2bb039ff7eca90296fbc8a9018ad2cee33f82d2ad25e7fe9b13e79dc50980b0ab05b3b6cd01e6bcef01e581bb018cf5ed2efccf2cb1e11c97c913838509b2c304a2cd02c7fb01abe566d3292ba50fcf0ee10ed50eb70983038101e701a5694d372321150f0b07050301150fda010201fa002f0101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1877,1,true⟩,⟨1879,1,false⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 3789 0x10e502000ee16ee309860586a7f48ef385e302a5e3cc86e2ebad01d7b7fc84fbd7a161f6c482a0f98f3ae0dc81adaf891ee3b6a5a3fa970dfed2ee84dab908b2b1dbcfcfef02e690c99ac5a501dff9efa2bd8901dcafda8fedb301dc91d783f5a94ad3a58bbf8349bac8dacf912ce596a0bfb514adfebda8bb0ef787b5bfe706e4d4e9e2e9048999a5eebf02918187d2a17c8c8f8e8f4ababca28918e8e9b68318b6869c910fa2eba4e5058bceb6f7058af5d3b50386fbede101b1db9acf0182a9a4cb3b9eb3c523c5b8c312cf859d08bb99d30589f5e501d8d1f701d8b4b5018595a32cb1e12c93d71ad1870c8dc908f0ad0484c302b5f501a2ab65812f2ba50ee10282001c029801e40100050b81010eed6eef098602a7d2bcceafb6c901d8e792ecd5fdad62c6949a8fe7c33b90bfa9a38af51efcb9c6b0edab0e8a82f1b98ee508b99baabbefa302e8b3e3becfe101e1affca7c0f501dde2f2ceeb9701ddc4d78dfc954b8ffee2c0a749f6a69aa3dd2d89cc87f3b114bec5bde2ff0f8399ada6bb06ea9794cbd5048cc18cadb30292df86bcad7cf182f8c34af781e1f518fd80cba718c9f48cdd0fafa0e9a1058fe0a38b058f86f7b10389b9e1ed01b2ebdb83018393a0cf3bcec98123e2abe712de96f908c28ab7058e86a101da828b01d9e4b1018681c72cd5ed2c93d71ae6db0c97b508f7c90487e702b7f101a3af01ef0006029801ed01001c029801d50100050afa010ef36ef5098602a8c9f4f295dc9701d9bedea0c390b362edfca6879edd3ba8b0fd9df8eb1f88fb96f7a6f50e8fdaf393a8fb08bcd091f1fefd02e9c5b0d0d4ff01e28b82ea82eb01debcbeeeaa8901de9e9792ffcb4baeabce80f94a9494fa8e832d9be6fbcdaf14c6e8fe80a10f89a2a999e506ecf8aa808b048e94ffcced0293ce85f1b37da3bceddd4b95a4c1eb19878c95f918d3eb85830fb5bbcbbf0591e9999505918fc9af038ad8dbf301b3b3fb9d0183c89ed13be6d3df23f0e5b912e5dfe708c5c2e905908ebf01dada9501dabcaf0186b7d92ce7f32c93d71af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01cd0101000010c702000ef96efb098602a9c1ad95fc81e501da96a9d4b0a3b96395e4b1fed5f73bc0a2d198e6e11f95bce7bde0bf0e95b2f4edc39108c084f9a88ed702ead6fde2da9d01e2e689acc4e101df968b8de8fb01def7d79883814bccd8b9c1cb4ab283d9f8a92dae81efa7ad14cf8cbe9dc30f8faba58d8f06efd9bfb4c1048fe8f2eca70294bd85a6b97dd5f6e2f74bb3c7a1e1199197e0cb18dde1fda90fbbd6addd0593f28f9f0593989bad038bf7d5f901b3fc9bb70183fd9cd33bfedebd23ff9f8b12eda8d508c8fb9b059296dd01dbb29f01db94ad0186edeb2cf9f92c93d71afcaf0ca1a108fee5048b8b02b9ed01a4b301f80005029b010ef902001c029b01c6010005029b01b102000f8b6f8d098602aca7d681aef2cf01dc9d8beff7dccb648d9cd5e4fbc53c87f7cd89b0c31fbb81d9918d9d0ea6baf9fc91d308caa3afcabde502ee8be598e9f701e4f79cf48ac301e1a2efeca5d101e18497a78da34ca7defc83c14b8bcff9b79b2de4d2cab5a714e7f6fef5a90fa1c698e78d06f7fcffd1e30494e4cccad502978a83c5cb7eeda4c2c54c8eafc1c319afbac0c118fbc6e69b0fcea6d4b7059a8cf1bd0599b291a7038fd4c48b01b5d4fc8501859c96d93cc6fed724aacc811384839f08d3a4b10598afb701ddbabd01dd9ca7018890a12db08b2c93d71b9ced0cb0830989cf04908102bce701a5f901f20006029b018b01001c029b01b00102000010af02000f8d6f8f098602accfbe8da6a9e901dcbaa5819c8dcd649abfaf8ce3a33c8ff2e987d5951fbf97c9a8cb8b0ea8adcfefc58508cbb4fcdcc38302eebca9c9c18101e595c9dfcb9501e1c0decc8ff701e1a281fe8eb54cb1edf599874b95ca99affd2deadbc6a8d114ead894a9df0fa3c997b89b06f8f2dc8df50495ab9dd5930297af83accd7efe8d94a34c98bb8c9519b2e9848718feeeb8fd0fd0afcac1059ae598eb059a8aacd1039089c28d01b5ed86e30185adebaf3ccf82a124afb4c71386c69908d4b797059987c101ddd7eb01ddb9d10188a2a72db68d2c93d71ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01ff001c029101ae0100060cd0019d6f9f098601dea3ee8bbf95dd6584d4f9cba1933ccfccc8f9faa51fe0c6cae4b9fb0eb7c2ff8ae09508d4c1e5ececf302f1c0cccef9d101e788b0bbd0a501e3afd4cae2a701e390d7b697c54d82e5bec5b74be59c98f68d2e9ba3a5c3a11580e1bfcd8f0fb3e18cc18b0780a0bfef850499e0a6a9830299d781e4dd018084d2a2934ce997e1a519cddda0b71999abcf8d0fe0f6fb9105a0a7d3db059fcc87a10393b1b29d01b7addcd30186bb90df3d8f9ef124d5f8f7139adde908ddcdc7059ec89101dfc2db01dfa4a10189b2d72de69d2c93d71bbdab12ccf30994b90494f702bfe101a7bf01e700060291019d01001c0291019b0100060291019f6fa1098601dec1879ce3c6df6591f7d2f388f13cd7c7e4f89ef71fe4dcbafbf7e90eb9b5d4fe93c708d5d3b2fef29102f1f190ffd0db01e7a6dda790f701e3cdc3aacccd01e3aec28d98d74d8cf4b7dafd4bef96b8eeef2ea1aca1b6cb1583c2d581c50fb5e48b92990781969cab97049aa6f7b3c10299fc81cbdf018095baf3f14cf3a3abf719d18be3fd199cd3a1ef0fe2fff19b05a0fffb8905a0a4a2cb0393e6b09f01b7c5e7b10186cce5b53d97a2bb24dae1bd139da0e308dee0ad059fa09b01dfe08901dfc1cb0189c4dd2dec9f2c93d71bc0f912ccf30995d30495bd02c08b01a7d501e700060291019f01001c029101990100060ab001b56fb7098601e1829bdaf3e1f566a3f5a9a8fdfb3daf9398e5b1fd2092cd8cfea0a30ecea385f3c8ed08e29583c5abdb02f68781978ec901e9f4cac5d7fd01e69685c8ddef01e5f6d7caa59d4dfc98ecc7ff4cdcd7989fa52ee48ef4ab995e0007028c01cc84fc8eb3078ba595c0dd04a0aff3a6eb029d92ffb8f50181ceb9f6fb4de2a2e0fd19f68bcaff19c187b0a50ff9e2848905a8cbac8305a7eecf990398ad9ab5400007028c018f88e73defc9e9258fdfbf13b981a108ebaf8f05a6e98901e2a38301e28499018b8b9f2eaeb52c93d71be8d312f69309a2f1049bbf02c3d901a9c765812d2ba50fb542001b028c011081010100000ffb02000fbb6fbd098666cbddb5a0b5953dc784ece09ff3209f8eddc4d9ed0ed3fb87cde38308e5c9eafbbbb502f798cea993e701eacfd18899f301e6efd1e89ce101e6d097cfa8d34e9ac5d888d14cfac5f889cb2ef6a9e88597610007028c01d28df881dd078e86aaf59304a283e6c6a5029e81feedfb018280f3ec954e80c5c0f31a809795d119cafea8cb0ffffce6a705aad4a28d05a9f7a1970399cc94bb400006028c0188c486e93e87d4c7259e999113c0ca8f08eee7c105a8f1a701e2fb8d01e2dc97018bc1b12ec0bb2c93d71bf3bd12f69309a6bf049d9102c4d701aa893c0006028c01bb01001c028c01fa010005028c01f302000fc36fc509866780e89abfd48d3de6f1dcd9b2bb20afe69ea2d1a50edbc5df9bb0cb08ea909fc3d0ad02f8dadfebf08f01ebc984b69cbb01e7e78ce7c5f901e7c7c2abad9b4ec381bcdee94da2aef7ecd32f8ecdd7d2bf5a0007028501da99f2c6950791dd9ce5db04a49eaaf09d029f95fe8a830182c496b38d4ea8f3ebbb1a8dd1a3e919d89cf3d31088a0becf05adb5bfc505acd88ebf039ba08cc34000070285018ad9c13ea7e2ef25b1bba913cad5f708f3b2d905abd1cf01e3f0c501e3d1bf018c89c92ed8c32c93d71c81f512f69309aba7049fa902c5ff01aae165812c2ba50fc342001c028501f2010200000fed02000fc96fcb09863dfee3b0d4a0b120bca7eee98aef0ee19de0f5cae108edc586f9e08702f9ecacfdf5ad01eca48af8deb101e8c0d98784eb01e8a182b0b0d14ee1aea89fbb4dc09dd7d6f92fa0e8cbacbd590007028201e0a2eeb9bf0794beb29a9104a5f29e8fd702a084fdbf890182f6d0a8a74ec796cbb11a97dceebb19e293ebf9108ebba0ed05afbeb5cf05aee0e0bd039cbf86c9029186ec950189bfd7c33ebfedcd25bff4fb13d29ee508f6eb8b05add9ed01e4c8cf01e4a9bd018cbfdb2eeac92c93d71c8cdf12f69309aef504a0fb02c6fd01aba301820006028201c901001c028201ec01020000000fcd6fcf09863e8ed9e8d0e9d520c4d3cf9886cb0ee5838cdcb1c508efe8a19deac302facdb5dfa3c101ece0e4cfdfd501e8fcb6c6d9b701e8dcd7deb2f54ef5cc9acac74dd49297c8bd2facfac39391560007028201e4a8ebdbdb0796a9eb92b504a6ffc0a4d302a0cefd8d8d018398a1cbe34edbade0d51a9eb9f5c719e8e391bd1092cd8d8105b0ef84ab05b0919791039da982cd400007028201e380ef3ecff4e125c9c68713d7a4d908f990d705af8a8101e583ab01e4e491018ce3e72ef6cd2c93d71c93fb12f69309b1a904a28702c7d101abcf3b0006028201cd01001c028201e7010006028201cf6fd109863e96d584cf8ea720c8e9bfafc4b90ee6f5e2cfe4f708f0f9eeafefe102fafdfa8ffacb01ecff91bba0a701e99aa5a6c3dd01e8fac2b5b4874effdb93e08d4dde8cb7c19f2fb383bf86bb4f000701fb01e6abeaace907979fc7cec704a7c691af9102a0f3fcf48f0183a98a9dc14ee5b9aba71aa1e8b98d19ec8ae49f1094d6838b05b1c7abd905b0e9b2bb039dde80cf40000601fb0189f4d5c53ed7f8ab25ceaecd13d9e7d308faa3bd05afe28b01e5a0d901e581bb018cf5ed2efccf2c93d71c97c912f69309b2c304a2cd02c7fb01abe565812b2ba50fcf43001c01fb01e501000501fb010fd36fd5098620d1959fdec0950eeadb8eb6cbdb08f39d88d3fa9d02fbdf82f1a8df01edbbeb92a1cb01e9d682e698a901e9b697e3b6ab4f93f9868b994df280f7b2e32fbf95b6ed8f1fa489b08ff90feab1e7cf8507998b80c6eb04a8d3b3c48d02a1bdfcc2930183cadbc0fd4ef9d0c0cb1aa8c5c09919f2da89e31098e7ef9f05b2f7fab505b299e98f039ec7fcd30295bec4cf018a97fef13ee7ffbf25d7ffd913deedc708fcc98905b1929f01e5dbb501e5bc8f018d99f92f88d32c93d71c9ee512f69309b4f704a3d902c8cf01ac9165812a2ba50fd30ed70ed50eb70983038101e701a5694d372321150f0b07050301150fe1010101f800370101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩],1879,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1847component_01Block6 (.cons fangEightIntervalAt1847component_01Block5 (.cons fangEightIntervalAt1847component_01Block4 (.cons fangEightIntervalAt1847component_01Block3 (.nil)))))
      23 2026 0xef96f99098602aea280d79688e301ddd4d5eacbf5af64e0d5c7dcd8a13cba8091b7cec71fd59ec68aec990eb2b0e5d6b19708d1b6f09a9dc102f0bcfade89eb01e6b687cba0c701e2bfe1fefca701df968b8de8fb4ce7ad998aed4bbff5ffd48d2e8ae7f5b9db14f9a3ccd4b50faea2d1e8c906fde199c6e70498a0dc90f10298f2d4eaaf7fd783d3a14ccde8cbc719c4cdc3ed198cf8ad8d0fd996b191059ddce5db0593f28f9f0391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01dbb29f0186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901f7001c029401a101010000108d02000f8b6fab098601dfdfd1cfd0a7ed65da8298c7b5833d82e7dbc4b9b51ffbb09dd4ceeb0ec3dbdef7f5a508dbea9faeace302f3f8dfe4e4a101e8cbc9fbefb501e4d0c7b4fad501e1a2efeca5d14dc3edfecfe74c9aed91d3c72ec2a8b2aff11592c0f3febf0fc0e2e68ffb078695d1aa95049da6cab2f3029bc4fca6ed0180f0e786834daa8ad0b519e3ae9ae719ab95fec70fec8a9bd305a483b3f1059a8cf1bd0395ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101ddbabd018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f901f100060294018b01001c0294018c01020000108b02000f8d6fad098601dffda6beb4adbb65e7c0858c94d53d8af39cd48cb31fffced287bdad0ec5d2a5a6a7c308dcfe96b0caf502f4aa87baeea701e8eab4f386b301e4eeef90a59301e1c0decc8ff74dce91d182914ca4fab08cb12ec8bde3e7d71595a7dbf4f90fc2e9f6cd9d07878d9ed1d3049deeabfde5029beac7e6bb018181f28bd54db4aaedb319e6e3cf9119aec3f9b10fee978b8505a4dd83d7059ae598eb039684cf8101b8c7f5af0187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701ddd7eb0188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f01f100060294018d01001b029401108a020005029401f902000f9d6fbd098601e1eacdb4d4daab66d3aee9b291e53dcbcfa5d1a4a320a1c1f59eb1bd0ed586d899b9b308e69dcec2bc8502f7b4c4ebbed701eae18cacbea301e6e1aceaf98301e3afd4cae2a74ea0aee494e14cf5e4a3d3812ef9e8efa68715abde9ba8c90fd3a2fab7ad078eca898dc304a2acb8d4f5029e97a3e3ab01828acab8e54e86acd5a31a828ef1e119c9b3d0810ffefe869505aaaa828705a0a7d3db0399b2e7d101a90007029401bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701dfc2db0189b2d72de69d2ce7f31bbdab12ccf30994b90494f702bfe101a7bf3b00060294019d01001c029401f8010005029401f702000f9f6fbf098601e288a2a3b8dff966e0ecd5f6f1b73dd3dae6e0f7a120a5e0a9d19fff0ed6fd9ec7ebd108e7b1c5c4da9702f7e5ecc1c8dd01eafff7a3d5a101e6ffd4c6a3c101e3cdc3aacccd4eaad2b6c78b4cfff1c28beb2efffea0dded15aec5839f830fd5aa8af4cf078fc1d6b58104a2f49a9fe7029ebcefa2f901829bd5beb74e90ccf2a11a85c4a68b19cce1caeb10818af5c705ab83d1ed05a0fffb890399e8cadb029186ec950188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01dfe0890189c4dd2dec9f2ce7f31bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01f2001c028c01f6010005028c01df02000fb56fd5098667f594ffeb8dbd3eacd9b38d888b20d4aeea80dfd50eec95a4c6949b08f48ce2dda5dd02fc84a0f4b79f01edd38fc2d28b01e9cd89b2f6eb01e69685c8ddef4f9bdac0f0d94def8390fcf92fc3e9c0c3cf5a0007028501ebf8c096c50799e5a8e7ab04a989cbd7cd02a1daadded30183d7cefcbd4f81afb18b1aab8fe5d919f1db91f9109898beed05b2ddbfcf05a8cbac83039eb88cc940000702850192d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e2a383018b8b9f2eaeb52ce7f31be8d312f69309a2f1049bbf02c3d901a9c765812c2ba50fb542001c028501de010005028501d902000fbb6fdb09863ec4fbf6bc818520e18a8799ab9b0ef1f8f7d1aaf508f7c8c7e4809302fd9897f6d5b101eeafd0a8978501eaa880c4f6a501e6efd1e89ce14fbac5b887d74e8daaeca7b72fd6a9d4eb8153000701fe01f28df1ceab079ccc90dde504aae0f0b8a302a2cb909dbd01848af08db34fa09088851ab5b082d719fbe582b7109ebf8d8305b4eaaf8105aad4a28d039fd9b5e740000601fe018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e2fb8d018bc1b12ec0bb2ce7f31bf3bd12f69309a6bf049d9102c4d701aa8965812b2ba50fbb43001c01fe01d8010200000fd102000fc36fe3098620f283d8e4e5a30ef9d3918af3ed08fc98a3ecf8db02feddb6cefdc901efaafc84f2fd01eba19fb2a09d01e7e78ce7c5f94fe3d481d0ff4eb5dfe68adf2feeff9aca991fe488fdbcef0ffaaab3c3b307a0aac5fbdd04acfff6e3eb02a3e1be9bf50184cf9ca3fb4fc990fbfd1ac385d3ff1a899ceddf10a6f2cacb05b7d0ee9905adb5bfc503a1b0c28f02958fd5a9018b9096853f9ecfeb25f8e38d13f083930984affd05b5e9cb01e7a39901e3f0c5018c89c92ed8c32ce7f31c81f512f69309aba7049fa902c5ff01aae165812a2ba50fc30ef30ed70eb70983038101e701a5694d372321150f0b07050301150fd001020281002b0101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1873,1,true⟩],1909,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 3724 0x108d02000f8b6fab098601dfde80f5c6cf8165d9a3a9e5f5af3d82aee5f0ace91ffb92b5aed4b70ec3ce98a0ec9908dbe28ec6f48f02f3f684ecfc8501e8c9f181fae901e5acd184c3df01e0c6e69cdcc74dc3a5d5fea34cb9c5d6ebf52ec1fd80b2951592ad97b9db0fc0d4aae68707868f87e8c9049da2d1bedf029bc2f3ea810180efeeeaaf4da9c2bfe919e39695a319b5b08cf50ff2bafd9905a693d4b30597fcd0fb0396f2998501aa0007029401d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301dcdffb018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f93b00060294018b01001c0294018c01020000108b02000f8d6fad098601dffbd5c8d589c765e6e189e0ed893d8aba9fba8e9f1fffb0e5e7cac10ec5c4dce9a1ef08dcf684bf94a902f4a7ac9586e301e8e8dbdcb09f01e5cb84faa9d94f00070ce0014dcdc99ee5b54cc3d6fe8df32ec892ac89d3159593fce1bd0fc2dbb9adf1078786d4a0bf049deab2c6d9029be8bf86c7018180f9e0894db3e2d39f19e6cbc6b519b8dfb4f30ff4c8d8ef05a6edc8a54f00060ce00197a891e304000602940187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a51c000b0ce0012cf9f90300120ce00165810200050ce0011b029401108a020005029401f90100050ce001bd098601e1e8fae1c8ddf766d2cf89b8aad93dcb95ec8899cf20a1a3e9aefb910ed4f981accf9f08e695b48195f902f7b1e6d5dcd301eadfb1afdbcf01e7bea4a8d9a94300080cd8019fe5e59ec54d94e1b89de32ef9bd89c5c315abcaa79fcd0fd394adecc1078ec3b7dfef04a2a8bb86a9029e9598eaf7018289d18dd94e85e3eecf1a81f6cfc519d3d9f4e31085b6b69f05acbce7b54e00060cd8019ad7d7d304000602940188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b51c000b0cd8012cf9f90300120cd801060294019d01001c029401f8010005029401f702000f9f05000608b80186cfb4d798bd66e08ce9b3a2b33dd3a1a5d1fb8520a5c299e7f19b0ed6efc5f584f508e7a9a9f9b69302f7e38dfde7b101eafe9c8a918501e7dcd89ebfa33e00070cd0014eaa89ae85d74d9ef2dfbfe12effd2b59d8115aeb18cc7af0fd59bbcb4ab078fbb8497e504a2f09c8ea3029ebae487bd01829adc83b34e908482851a85ac80d719d7899ce11087c491f505ad96dba74f00060cd0019b8dd0b104000708b80184c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a71b000b0cd0012cf9f90300120cd0010608b8019f01001c028c01f6010005028c01df02000fb56fd5098667f4b488fbc7913eac9f9efdaad720d490aeda84890eec87b891d3a708f484bba498b102fc81beb6ddbb01edd1b1ecdcd701eaab93aea0e14100080cbf019b90cef49d4e8eb18fb5cb2fc3bd95dfab110007028501ebe9dccab90799deccfef704a985c7e5e102a1d89fc1bf0183d6d492914f80e5d7d71aaaf79d9d19fc91d4cb109edb82a705b4f3d68d3600060cbf019fdf80bb0400060285018acaaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d1c000b0cbf012cf9f90300120cbf010608b801b501001c028501de010005028501d902000fbb6fdb09863ec4c1cbdacef920e0ebc084e6a70ef1eb85eaf4a908f7c09d8cf8ff02fd95b4aefdd501eeadf1fbfcf901eb86af8fd2cf3a00070cae014fb9fba9a9d34eace5859bc52fd5fd98e5e512000701fe01f1ff88a1f7079cc5b2a6d904aadceafdcf02a2c9819791018489f4f39f4f9fc691f91ab597b0d31a869fccc510a58495a905b781b1e33600060cae01a180ead504000701fe0180a3c73f97b38925f4b89f13ede0c10983abef05b59aa901e788e31b000b0cae012cf9f90300140cae012b2ba50fbb05001c01fe01d801000506b301d102000fc36fe3098620f1e581e8becf0ef9c5988ccb8108fc8ff4edf9e702fedad1cfa8cd01efa99ce5d2d101ebfffee6eab701e788adb2fbdf4fe389ccc69b4ed5aaa2a3bd2feed2c7c3dd1fe3ebaaf5cb0ffa9bc2c19f07a0a3e486b104acfbef9db702a3dfae89a90184cea0ca874fc8c6dfd11ac2ecf59b1a93dcecbd10adbb848105b9e981ab05ab9dacb303a2d8cdcd0295ffa2db018bc899ef3fb88be12688878713f883d9098881d705b8818101e880ab01e393b3018c89c92ed8c32cf9f91c81f512eeb509aba7049fa902c5ff01aae101d5000608bc01c30ef903001a02a901d001020300090101130aa7018d6fbf098601e289b4d397cab566e1af9a96adbb3dd482dcc0cebd20a5f59e95d3e30ed786df95bdad08e7b79fc08b9b02f7e7dfead98901eb818fb7f4bd01e7dfc6b8b7ab01e0e4c8e28bb14eab8592d1bf4d9fece892b92f809cd7fdd915aed2ede7d70fd5b49da9f3078fc6a4cd9d04a2f6fcaeab029ebea8e1b501829ca9e6bb4e90ffbdbd1a85d594bf19d7b1e7b91087ddc2ad05ad9f968f0598d4d49d039b92da8901a50006028c0189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01dcfd9d0188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f66b72d2ba50f8d43001c028c01f5010100000fe5070005089701cf098667ce9f8dd6daab3e95aca1e79ccd20c8918bceb9d30ee6cdcb8cb1bd08f0e1e0a1848b02faf5f5b5d6d901ecfa8e96a2cd01e9d58ae1fa9b3b00070897014efe84dce0ef4df1d8f5fe892fb282eaeda915c5a499a6870fe680f8f9e307978c88b7ad04a7bab8a19b02a0edecdac50183a6a5e3ab4ee3e3bbcd1aa1a193ef19f2cce3891098dfc6bd05b2f597bf4f0007089701c6a7d9030007028c0197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c089701b08b0200190897011c028c01e40102030007068b019f010006068b01ed8c8edff93e9dc1babc86af20ccb4c9a5c6b10ee8c6b8cb9fff08f1f788ad939902fba7d88f86b301ed999e8288af01e9f3e3a792c936000808970188b4d682e54dfbf6b7dbc32fb89fcd9ba315c88eaedded0fe88ac4b3e1079884e4f4cf04a882efdfc902a193e599d70183b7c5a2f94eee8ffbaf1aa4dad3e519f68092c3109aefe6ff05b3cff7d54e00060897019efce1b3040008068b01cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c089701b08b02001a0897018b01001b068b0108089701e7098620fbbaefe3d2bb0efdf7ecfedfd508fee1c1b2b9b302ffcb95e6939101efefcca3e7e501ecc5b1a09ec32d00070897014ffac48bf7f74eecbb8adfc12ffcdc8794e112000601f4010ffef482b1cb07a2b4de96c504ae9fd28dc302a4b592d09d0184f59fded34fdff9b8e51acad392f71a9bb59cc110b2a2ccd505bbb699c7370006089701a3d3dc9104000601f4018bf19edb3fcadfb526939fd313fdf28d098ad6e305b9cdd501e8c4c71c000c089701b08b0200190897011c01f401cb01000501f4010fbb6fed09860f83e2b5bbab9b0982a1b9d6e6dd0380e0bdf2a29f01f0ccfbe7998b01eda1baefe7cd01e691a39dc0b75099d3f7ddd94f8b93cff7ef308fb2ae9ecf208a8ecd9fc1108590e4dfc507a59ef3ceab04aff8f8c8cd02a5a6fc8dd30185a8fe9dbd4ffefef88b1ad4ffd2d91aa5cfaaef10b8d3ae9b05bdc6ba8905a8bd9fab03a4f7899f0298ce8af1018ca7d8b53fe3bfbb26a28cbd1485d5e3098e9bad05bbdd9b01e99f8901e29eab018bc1b12ec0bb2db08b1bf3bd12eeb509a6bf049d9102c4d701aa8966b7292ba50fbb0f8b01d4001a029c01c501000706a3010e069e01e302000f9d6fd1098667dbfdaacbeded3e9dcb99c78edb20ccb9d6c3dd850ee8c8e1c1d8eb08f1f8bac1828d02fba893c0abaf01ed99c393b8db01e9f487f6c4fd01e2d2dd8d82814f88c186bdc94dfc82d296ff2fb8a783f1df15c891deedf10fe88d81a5f5079885f4f9fb04a883c695fd02a19492bca30183b7d9eced4eee9ca7db1aa4dee2c919f68499ff109af2abeb05b3d0e3f9059e94eead039efda2af01a10007028c01a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901dee7ad0189b2d72de69d2db68d1bbdab12ccf30994b90494f702bfe101a7bf3b0006028c019d01001c028c01e2010200000fe102000f9f6fd3098667e9cd8ffcbc8f3ea5e1bce4a48920d0dddce5a5970eeac1efffbfb908f38df6b2f2ef02fbd9fce6a6a501edb8d78fb28901ea92e4c4c6bf470008048e0192f2afe6834e86a1c1c2952fbec4cff0b515cafca4a7bb0fea96effae70798fee1b7e904a8cc87a1bf02a1ba8fffa10183c8fbd18f4ef8ca97891aa898dd8319f9b88395109d82f0b905b4abd0934e0006048e019fb3e3a5040006048e018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c048e01b68d020019048e011c01fb01e001020000000fb56fe9098620ffeaa1d6bedd0efff68fa7a89308fffa8997cba502fffe8387eeb701f08fb2e2e98301ece4df9ed79501e5b7fbcdb3f9508590f6a3814ef6f58a9d8730838a93e1e7208eaefbdd87108183b1a0cd07a3b08ae0a304aee9d3a09502a4dbf4e08b018586efa0854feac2e0831ace96a0811a9ef2888710b4b8e39305bc92f6b105a6b595c503a48badb70298f3a4d7018c83e4bd3fd396b32698a7851480c59b098bf0f505baaa9301e8e3b101e1c6c5018b8b9f2eaeb52db68d1be8d312eeb509a2f1049bbf02c3d901a9c766b72a2ba50fb50f8d01e1001a029301c901000f0293010f9f6fe3098668d7cdaeea9dbf3ee7e1cfa691d920f3a6f8e39bc70efa9daba1bb8908fcc4e6e0f09f02feeca2a0a5b501efb49ff9ffd901ec8aeeafe5ef01e2f0bfd2b0eb4fe6dffdfff34ed8fa8ff7a52ff0ece599c515e1ebd0f4ab0ffaf9ccb39707a0cec5d1b904ad95c3b0ef02a3ece6abf10184d4aec2bf4fcc9bf4d91ac489a6f31a94f788a510ae9bbc8905ba899483059eecf1cf03a2ebf2b50290979ee3018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301df84cf0189c4dd2dec9f2de69d1bc0f912ccf30995d30495bd02c08b01a7d566b72c2ba50f9f0f9d0ed10eb70983038101e701a5694d372321150f0b07050301150fcf0101028600110101000100
      (by decide) ⟨954, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1873,1,true⟩,⟨1901,1,false⟩],1903,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 2572 0xef36f87098602abb4c4f6b1f3c901dbc8d4d6e8eead63e6eca7bba6c33bf0f497d6e3f51faef9e7eab4ab0ea0fd97f697e508c6fea7fa8ea302ecffb7fe84e101e49fbac999f501e189f3dafdb301dde1c7dcaacf4c8abe98b3a74b83a6c8ff912dd38bdbb8b114dff9d88dff0f9bd99ebdbb06f5a8c884d5049398ab9cb302969f84adad7ebcd3b7c34bf198baf519a5ddbea718f8e4cc910fccc994e50599c386f7058fdca9e3038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701da80e30186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f00006029801f301001c029801b7010005118a010ef96f8d098602acad8f9f95d5bb01dca18b96ede0e7648f858ab1f1e93c8983869df7bf1fbbcaded8e9a10ea6dc93e2c78f08cab7a5bb918902ee92b793db8301e4fbb0b5d9bf01e1e4c69dcab901debaefacb78d4ca99091f3954ba1c289ee932de5bcf191f314e8a7a7e59d0fa1e9d0b0d106f88d8da1df0494eea1c7b902978f8bbde77eefcb84e94c8fe09cbf19aff5b4951982eab5930fd2ed9e8f059bcf8a850591e4b3c90390c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8501dad8c90186edeb2cf9f92cd5ed1afcaf0ca1a108fee5048b8b02b9ed01a4b301ef0005029c010ef902001c029c01af01010000109b02000f8b6f9f098602af96ee99c0fb9101deaaaed6fcb8956587cfb395d3db3cd1afd1f3b29d1fe1bdc3a488830eb7f987a7d58d08d4e29dfe99bb02f1cbb4d4dde901e78f91fb989d01e3f4bde5b1cb01e0c6e69cdcc74d8585feb2df4bfc94ccbb992e9cd0b29eb91581b096eaf70fb49ae68a930780badcf8fd0499f084c8cb0299dfa0ef95018088b1ecdb4cebb7c19d19cebd95df19a0fbf0990fe5d9ba8d05a1f393af0597fcd0fb0394abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af01dcdffb018890a12db08b2cd5ed1b9ced0cb0830989cf04908102bce701a5f965812e2ba50f8b0280001c0294019a0100050294019902000f8d6fa1098601dec7ebc1d3b3d3659582a9bd97bd3cd9b4cc8b8e8b1fe5d8c09e99d50eb9ee85f6ba9b08d5f59d93efdd02f1fcb4b1a59f01e7ade3f4d88b01e492d9a6a0cd01e0e4c8e28bb14d8fa1a6f2d94c869de28aef2ea2e0e491cf158494dc88810fb6a0a1b0c50781b1c9adab049ab7ac81cd029a84cdf4d3018099af86bd4cf5cfb78b19d1efe7d919a4a8bdef0fe7e5bd9b05a2ccbf890598d4d49d0394e18c9f01b7fdcbb10186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48901dcfd9d0188a2a72db68d2cd5ed1ba0bb0cb1d5098ae90490c702bd9101a68f01eb00060294018d01001c029401980100050294018702000f9d6fb1098601e0b3d2978b8fc3668099dbf9b5cd3d99dc9dc8ecfb2087b0a7efa6e50ec995faece38b08df8d96c1a1ed02f584b295e0cf01e9a2f3c0d6fb01e684b5ad98dd01e2d2dd8d82814de0fbeaf2a94cd6e78f889f2ed3e3f3aaff159ab985f0d10fc6cbfbe3d50788e8acd09b049ef1e7c9dd029cafb6a0c30181a198d4cd4dc78ee5fb19ed84f7a919bf8dab9f0ff8c5d68b05a8979cd9059e94eead03988df7cf01a9000702940184d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d901dee7ad0189b2d72de69d2cd5ed1bbdab12ccf30994b90494f702bfe101a7bf3b00060294019d01001c0294018601020000108502000f9f6fb3098601e0d18f81e28b81668dccd2a0f9af3da1e197e0c8e9208bcba4e9b8b70ecb8af9bbc89908e0a095d6f88f02f5b5b1f2a88501e9c1c5ba96e901e6a2d0ee87df01e2f0bfd2b0eb4deb9793b2a34ce0f0a4d7f52ed9f4a59e95159d9dcb8ddb0fc8d1b78a870789df9984c9049fb98f82df029cd4e3a6810181b295eeaf4dd1a6dbe919f0b7c9a319c2b9f8f50ffad1d99905a8f0c8b3059eecf1cf0398c3c5850290979ee3018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb301df84cf0189c4dd2dec9f2cd5ed1bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01f8001b028c011084020005028c01ed02000fb56fc9098667a0fce7d3e2e53dfa97d7e5bba320b9f483a8fabd0ee091ea9ea0b308ecf18cc5ad8502f9d0aeecb9d701ec92caf2d5a301e8eeffb7ccf501e5b7fbcdb3f94edbc3d0f1e14dcfd592c4a72f9da8ca91875a0007028c01df8dc3b0ad0793fac1c4c304a5c9c0f5f5029fefd2e2ab0182ecf789e54ec1adeca31a95e4cee119e7a4cfa71091d5fbb305b0c7a99105a6b595c5039d9198d7400006028c0189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f69101e1c6c5018b8b9f2eaeb52cd5ed1be8d312eeb509a2f1049bbf02c3d901a9c73c0006028c01b501001c028c01ec010200000fe702000fbb6fcf098667c995cacaae8b3e92a6c6acceed20c6c4fa97afb30ee5f0e68acfdd08f0aa8a86afeb02fae3ae828ff901eceec0df94ed01e9c9d1fa99fb01e691a39dc0b74efa95cab1cf4dedf0d3b3a92fafd9dfeac9600007028201e59df5a3c30796df86e1cd04a79fb7a0fb02a0dfd9f2e501839feed78b4edff5cded1a9ffcc4cf19f1aab8a91097fa84dd05b2d3ac9f05a8bd9fab039eb280f940000702820190d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f01e29eab018bc1b12ec0bb2cd5ed1bf3bd12eeb509a6bf049d9102c4d701aa8966b72c2ba50fbb42001c028201e601020000000fc36fd709863eb2baaf8bbea520d7b0edfff5fb0eedc4e0c5e49508f4f686dd88f302fca7acf4add101ede988c594a501eac2bffdd68301e788adb2fbdf4fa382ecb1b74e9695a9f2812fc89ba7b7a156000701fb01edb3e2bd8b079abab8b38504a9bcd5858302a1f58e88dd0183e3e3be934f88d5a5a51aadc78cb719fedcef8110a0aa919505b5b8db8705ab9dacb303a088b6d10294a087f7018ad8929b3f8593f525e9bf9313e882cd0980dea305b3d29501e6c68701e393b3018c89c92ed8c32cd5ed1c81f512eeb509aba7049fa902c5ff01aae166b72b2ba50fc30189001c01fb01dd01010000000fc96fdd098620e481e4eeaaf10ef3a3dcb293bf08f8af849e8bd902fdbaac8a83f301eec4feb1d3ef01eb9d92c0a38901e7e1d583889d4fc1d4e5f1a54eb4b0eae1832fdaccbd90e31fcaa99484a70ff3c494b0a1079d9efdd08f04ab92cbb08902a2e5959997018496db8bb94fa79d86ef1ab7df82a51a88e2d88310a6ce9abf05b7c4de9505ada5b69903a1a99ef3029891e991018b8ddfd13f9dc2df25f88eb913efd6e709849be905b5ddbf01e79f9501e3eb99018cbfdb2eeac92cd5ed1c8cdf12eeb509aef504a0fb02c6fd01aba366b72a2ba50fc90eed0ed10eb70983038101e701a5694d372321150f0b07050301150fd7010100000fd3021d060202020288000501010121201903041502020402012019070504080f011e05021700290101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1873,1,true⟩,⟨1889,1,false⟩],1891,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 3257 0xeed6ef5098602a8cae5fc86cdf301d9bfb196da96ff62eea1fed7c4d13ba8c7cc81a9971f8987839f95c90e8fe0a4b189e708bcd3afb785f102e9c6babd81fb01e28bd983db9701def9fc9396a101dd88a08c9e914baec8abf3dd4aa8d486b28b2d9bf89aabeb14c6f0e988a50f89a888e3f906ecfaf8adb7048e96c89ba10293ceeefbff7da3eccfd14b95c19697198795dcdd18dad3918b0fb9dcf8e705939efdcd058dd49ffd038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01d9a8fd018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f00006029801ed01001c029801cd01000511a3010ef36efb098602a9c2ceedfbdcad01da97a09db8cca163969aa4d3f48f3bc0c2fcb2ac891f95cddfd19d970e95baceb0c7b908c089c8d0aaef02ead8c2f08ea501e2e784cdba8901dfd485b6febf01dde1c7dcaacf4bcd81c4be834ac6d792aa952dae9ac2d8b514cf97d8bfbb0f8fb3c0f2e706efdd9dbfe9048feb91d9bf0294be9bc7a17dd6bb898f4bb3f09f891991a5b58318e4d0eb950fbffbf8b90595a9a893058fdca9e3038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301da80e30186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01c501000504b301bf02000ef96f81098602aabab7dff0eae701daef8fa49781c363be92cad0a3cd3bd8beace3aefb1fa294bc83a4e50e9b94f8b0858b08c3bfe1e9cfed02ebeacba39acf01e3c2b09798fb01e0ae8edae6dd01debaefacb78d4bebbadd88a94ae4da9ea29f2dc0bceb84ff14d7bec7f6d10f95bef981d506f2bfc2d29b0491bfdb97dd0295adc892c37e8989c2cd4bd29fa7fb199bb58da918eecec59f0fc69af88b0597b3d2d90591e4b3c9038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901dad8c90186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b301f200050298010ef902001c029801be0100060ae7018b6f93098602ada1f2b5d0969501dcf6dcb8b2a1a964b5fbbcc5b2873ca0b0bdf6b7d11fc7e8d199bbcf0eaca3f6aebe8108cde2adb5bee702efa0e4bcbfcd01e5d4b2f4b5d101e2bcaac69fb701e0c6e69cdcc74cc6e6a6e79b4bbee3c28abd2df7a3e48add14f0b3969c930fa7e1a1ae9f06fae6b289b10496bdb7d2b70297fbcdf4a97fa0f4ef874cadacc2d119b9e4969b198cc7d3bd0fd8f7f781059dd2d2ab0597fcd0fb0391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01dcdffb018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901ee0006029b018b01001c029b01a90101000010a702000f8d6f95098602adc9eadbccc5d301dd9481bad1dddf64c3a3c999c1f13ca8aef8dc8df71fcc809ad4e8e90eae97af83d2c708cef4b5e8cb9102efd1bccdc3db01e5f2ec8cfff701e2daadd297c101e0e4c8e28bb14cd0f9aefffd4bc8e4c687eb2dfdaf9c99cb14f395bbaec50fa9e589b39906fbdcbeba97049784a5bcc10298a0dce2df7fb1e4acf14cb7bc9af719bd9488fd198ff1c6eb0fdb82a1c7059eabb5ed0598d4d49d03929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01dcfd9d0188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01ff001c029401a60100050294019502000f9d6fa5098601defea9cccdc18f65ade4aebac0c13ce8a2cf89c0a71fedbce6afd2b90ebdb2f4acf6f708d884f981ade102f2d6fdd5e4cb01e7e6b5d1d2a701e4cac6b1d89101e2d2dd8d82814da291f0c68d4c98ece5f2db2eae8add90bb1589a7e4c1d50fba83c9dae907838da1c0c7049bbb948d91029ac9d3d68f0180b8e09bc14d88b9dda719d8939f8d19aac0e1db0febd4f5f705a3f1d1fd059e94eead0395c497cb01a9000702940196dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01dee7ad0189b2d72de69d2cb1e11bbdab12ccf30994b90494f702bfe101a7bf3b00060294019d01001c0294019401020000109302000f9f6fa7098601df9bceceecfdc565bb8cbb8ed0ab3cf0a189ef96cd1ff1d4afeaffd30ebfa6ad828bbd08d99781b4ba8b02f387d5e6e8d901e884eeea9ccd01e4e8c9bdd09b01e2f0bfd2b0eb4daca4f8deef4ca2ede9f0892eb496959fa9158c8a89d4870fbc87b1dfe3078483adf1ad049c8281f79b029aeee2c4c50180c9cfd9ab4d92c9b5cd19dbc391ef19adead5890feddfa0bd05a4cab5bf059eecf1cf0395f9b9d90290979ee30187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01df84cf0189c4dd2dec9f2cb1e11bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01f8001b028c011092010200000ffb02000fb56fbd098666cdc5c6abfeb93dc89090cdcbef209fd7d7f7f0f10ed49c9caaedbf08e5dddde6c1d902f79f9fa295f301ead3e3f8cdef01e7b2ebc0f98901e5b7fbcdb3f94e9bf6d2efa54d90f995d3832ef793fec2e3610007028901d2b1aa96a1078e96b68a8f04a28dba8689029e878683970182839a81b94e81f680ef1a80d280a519d2b7ca831084d0f4bf05ac9afc9505a6b595c5039ac3b0f340000602890188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e1c6c5018b8b9f2eaeb52cb1e11be8d312eeb509a2f1049bbf02c3d901a9c73c0006028901b501001c028901fa01020000000fbb6fc3098666f5bdeca8adf73de08bc0fecee120ac9eb4a9f8bf0ed9f6c6aaab9108e993f6ffe6d702f8b1a7d5a29d01ebaf8fc2ace101e88cf4e4e1a701e691a39dc0b74ebaafebb9cb4daefca1cb8d2f89b6a6efad5d0007028201d8bce2a58f0790f8db9cc104a3e283c4a7029ef6b2ceb90182b5e8baf74ea0a589e11a8ae1d8cb19dcb5a48d108aeff49105aea5a6db05a8bd9fab039be3979d400007028201a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e29eab018bc1b12ec0bb2cb1e11bf3bd12eeb509a6bf049d9102c4d701aa8966b72c2ba50fbb42001c028201f3010006028201c36fcb09863e8085ac95a7f920bcfcda97ada70ee1c4a8fefda908eddc98cc97ff02f9f48899b2d501eca8f4a4d5f901e9858194c1cf01e788adb2fbdf4ee2fc8c9cd34dd780b1c0c52fa1e487aae54f0007028201e0cc82b8f70794d18cdfd904a5fdbaeccf02a08aee88910182f9a6b29f4ec8e3eaf91a98a1a3d319e9dcf1c51093999ea905b188b4e305ab9dacb3039db89fd50292c0ed930189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e393b3018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae101820006028201c301001c028201eb010006028201c96fd109863e9880dcc6aaeb20c9c3b6c9b4f50ee79ed2febafb08f192b1e5bcfd02fb8690ccbeff01ed849feeb4eb01e9df8ab8a9ed01e7e1d583889d4f81b5a4e6f94df583bdb8cf2fb486afd7af4f000701fb01e6d7bac7e50797b3b1f28b04a7d284aaed02a0fa9ad3b30183abf4ebdd4ee792f3eb1aa2b0fbf919f3dacbcf1099b89dfb05b392dfa905ada5b699039ed885ff40000701fb019dacd53eeab79b25d9badd13dfcfc308fcf5cd05b1acfb01e5e4a901e3eb99018cbfdb2eeac92cb1e11c8cdf13838509aef504a0fb02c6fd01aba366b72b2ba50fc942001c01fb01e501000601fb01cd6fd5098620d1f2c9c08fa90eeb85c4a8e48708f3b6c2cbd5d102fbe7c0eec79b01edc1929fc9b701ea9b90d09a8101e89d9a8de5f14f95dbb598bd4e8985c5b3ab2fc09d9ff58b48000701fb01eadf8ad1d907999fcad3d704a8dfdfff8102a1c4b8b09f0183cdd3e7b14efbb2a4b71aa990e1bd19faaeb2ab109dccf38705b4c4a6ad05aed5bcdd039fc2ca9b40000701fb01c0ee893efac9a725e392b113e4d8ef08ff9ce105b2de8701e69fad01e4a5dd018ce3e72ef6cd2cb1e11c93fb13838509b1a904a28702c7d101abcf3b000601fb01cd01001c01fb01e101000501fb010fcf6fd7098620d68a92fbbcc30eecf8fcfdf8cd08f4c8cafee1fb02fc9898ffcba901eddfcbb893dd01eab993dc928b01e8bafcd394db4f9feebdb19f4e9386c9b0d92fc6a8d883f91fb0e6fd93830fece2f2d6d3079a95d784bd04a9a6cde98b02a1e9c79ed50183dec3a59b4f85c1fcdd1aacc0d49f19fdd8a5d9109fd79dcd05b59d89ef05afadbfff039ff7eca90296afbc95018ad2cee33f82d2ad25e7fe9b13e79dc50980b0ab05b3b6cd01e6bcef01e4c2ff018cf5ed2efccf2cb1e11c97c913838509b2c304a2cd02c7fb01abe566b72a2ba50fcf0ee10ed10eb70983038101e701a5694d372321150f0b07050301150fdf010101f8002f0101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1873,1,true⟩,⟨1879,1,false⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 3791 0xee16edf09860584f7cdf9fffb8702a593badaaec3c901d6fd99fdfffead61dbe8f3ba96c33ad0d8c5a2f3f51edb83db92a4ab0dfaeab588a7e508b08cd384fea302e5aef181d4e101dfbce3f5a9f501dcafda8fedb301dbd5d0ec85954abef6d1e3a749bac8dacf912cd8fab188b114a8b7d0bdff0ef2fe90adbb06e2e7f094d504888b908cb30290b6cbbdad7beaa2a7c34aa694caf518e286eea718b6869c910fa2eba4e5058bceb6f70589c48cb10386fbede101b1db9acf0182a9a4cb3b9eb3c523c5b8c312cf859d08bb99d30589f5e501d8d1f701d7f9b1018595a32cb1e12c93d71ad1870c8dc908f0ad0484c302b5f501a2ab65812f2ba50ee101ff001c029b01e90100050afe01db02000eed6eeb098602a781ea8db5d5b501d8ac8181a7adc962aba3af91f1e73b80aee98addf11ef48092bcbdaf0e8697aba790a108b6f4b3cad6c702e7d1bbee9ced01e0f2bfa49bf101dde2f2ceeb9701dd88a08c9e914afbbfe1b3fb49f6a69aa3dd2cfda6a0ebfd14b8fa8ef6f30eff8ce0a3ff06e8a8daa7d1048bb282fe970292948de0c97ccefacee74ae2c9c8f118f698c2fb18c9f48cdd0fafa0e9a1058fe0a38b058dd49ffd0389b9e1ed01b2ebdb83018393a0cf3bcec98123e2abe712de96f908c28ab7058e86a101da828b01d9a8fd018681c72cd5ed2c93d71ae6db0c97b508f7c90487e702b7f101a3af01f20006029b01ed01001c029b01da0100050af601d302000ef36ef1098602a7f981e6f99eab01d983b4c2fb859762d380ccfddfb93b9899fafed2ef1f80beae91c9f10e8bede6b6c4bf08baa8a3edc2d902e8e2e1a4c0f301e1cdacfbd4ef01debcbeeeaa8901dde1c7dcaacf4b99e4a99ca54a9494fa8e832d8fbc98dde314c19bae93ad0f8594889fa106eb898fb18f048d85bcb789029382eef2977d81a6e2b94b80e487ef1980a1ada518d3eb85830fb5bbcbbf0591e99995058fdca9e3038ad8dbf301b3b3fb9d0183c89ed13be6d3df23f0e5b912e5dfe708c5c2e905908ebf01dada9501da80e30186b7d92ce7f32c93d71af1c50c9cab08fb970489b902b8ef01a3f101f20006029801f301001c029801d20100050aee010ef96ef7098602a8f099c0bce7a101d9dae884cedce562faddeae9cd8b3bb0858cf2c7ed1f8cfcc9e6d6b30e91c4a1c5f8dd08bddc9490aeeb02e9f486dae4f901e2a89ad38ded01df968b8de8fb01debaefacb78d4bb888f184cf4ab283d9f8a92da1d290cfc914c9bccdafe70f8b9bb09ac306ede9c4bacd048ed8f5effb0293f1d083e57db3d2f68b4b9efec6ed198aaa97cf18dde1fda90fbbd6addd0593f28f9f0591e4b3c9038bf7d5f901b3fc9bb70183fd9cd33bfedebd23ff9f8b12eda8d508c8fb9b059296dd01dbb29f01dad8c90186edeb2cf9f92c93d71afcaf0ca1a108fee5048b8b02b9ed01a4b301ef00050298010ef902001c029801cb0100060298018b6f89098602abd5e0cd87c28301dbe182c9c9e3cf63f1f5c4ad96813bf7c6c2cea6e71fb2b79ce5fbf90ea2c7d2f495b708c7f7e4f8f3a102eda7f6fdd18b01e4b8e3d9b8e701e1a2efeca5d101e0c6e69cdcc74c92f6c8bdcd4b8bcff9b79b2dd893f8a4fb14e2a0ab85950f9db1a88ca906f68ae3d7870493d3a29ad10296bdf3b8cf7ecad7b1814bf9ce83e719a8c4d6cd18fbc6e69b0fcea6d4b7059a8cf1bd0597fcd0fb038fd4c48b01b5d4fc8501859c96d93cc6fed724aacc811384839f08d3a4b10598afb701ddbabd01dcdffb018890a12db08b2c93d71b9ced0cb0830989cf04908102bce701a5f901ee00060298018b01001c029801b501000608cf018d6f8b098602abfdbdeaf3afd501dbfe93dfbb80e963ff94cea6bac73bffbfc8caa3911fb6cbfbad808f0ea4b9e6ced1c108c9898aaf97a702edd8ae8fdd8d01e4d788a1a19101e1c0decc8ff701e0e4c8e28bb14c9d82e0b5db4b95ca99affd2dde9ba0a09d14e580e08ed30f9fb3e08adf06f780a084f1049499e082f70296e2e993e97edbbbb7c74c83d6ee9119abf2a4db18feeeb8fd0fd0afcac1059ae598eb0598d4d49d039089c28d01b5ed86e30185adebaf3ccf82a124afb4c71386c69908d4b797059987c101ddd7eb01dcfd9d0188a2a72db68d2c93d71ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01f5001c029301b30101000010a102000f9d6f9b098601dde79d8ec4eab964e98d9df0def73cbf87f8aa85e11fd7f1efe5a1bf0eb3cb84a2b29108d293b5e1b7d702f0dbe7a0bd9d01e6c9acdfe3e101e3afd4cae2a701e2d2dd8d82814cede49ff6cb4be59c98f68d2e8ed5dffaad14fb8488dac30fafc79ffe8f06feac82f3c10498cdcec5a702998a96edb97fe1dbebf74cd49dc0e119c6df95cb1999abcf8d0fe0f6fb9105a0a7d3db059e94eead0393b1b29d01b7addcd30186bb90df3d8f9ef124d5f8f7139adde908ddcdc7059ec89101dfc2db01dee7ad0189b2d72de69d2c93d71bbdab12ccf30994b90494f702bfe101a7bf01f000060293019d01001c029301a001020000109f02000f9f6f9d098601de84aea4b687d364f6aca7ea83bd3cc780fea6828b1fdc86ceaca5d50eb5bd97fcee9b08d3a4db97dbdd02f18c9eb2c99f01e6e7d1a7cc8b01e3cdc3aacccd01e2f0bfd2b0eb4cf7f0b7eed94bef96b8eeef2e94dd87f5cf14fde4bde4810fb1c9d7fcc506ffa1bfa1ab0499948cadcd0299af8cc8d37ff2bff2bd4cdea6ab8b19ca8ce3d9199cd3a1ef0fe2fff19b05a0fffb89059eecf1cf0393e6b09f01b7c5e7b10186cce5b53d97a2bb24dae1bd139da0e308dee0ad059fa09b01dfe08901df84cf0189c4dd2dec9f2c93d71bc0f912ccf30995d30495bd02c08b01a7d501f000060291019f01001c0291019e0100050eb0010fb56fb3098601e0c4eb9593c8f166888295a095bf3d9eb4bff9d9d92089eadeb9d3c70ecaa4f0e0838908dfe2f6ece89f02f5a0fcf9cdb501e9b4e3bdc7d901e69685c8ddef01e5b7fbcdb3f94de6f6bf97f34cdcd7989fa52ed7adbfc1c55f0007028901c7e4bfeb970789add799b9049f9bb4a8ef029cc59bb3f10181ab8cbabf4dcd87bcd919ef82bef319c187b0a50ff9e2848905a8cbac8305a6b595c50398ad9ab54000070289018f88e73defc9e9258fdfbf13b981a108ebaf8f05a6e98901e2a38301e1c6c5018b8b9f2eaeb52c93d71be8d312f69309a2f1049bbf02c3d901a9c765812d2ba50fb542001b0289011085020006028901bb6fb9098666afdfb38c83913db69fd1edced72096a8fa8ee0890ecffbabefb7a708e396e78fd4b102f6b2a2aff1bb01ea8fd19580d701e6efd1e89ce101e691a39dc0b74e859b87809d4cfac5f889cb2ee9c3b7b3ab560007028901cdebe7e6b9078c8e8ca2f704a0eeede1e1029db3fcc5bf0181ddb8ce914deba1fbd719f98ba99d19cafea8cb0ffffce6a705aad4a28d05a8bd9fab0399cc94bb40000602890188c486e93e87d4c7259e999113c0ca8f08eee7c105a8f1a701e2fb8d01e29eab018bc1b12ec0bb2c93d71bf3bd12f69309a6bf049d9102c4d701aa8965812c2ba50fbb43001c028901ff01010000000fc36fc1098666e4dbdaf195a93dd683e9ddbfff20a6fbf4aaf0e10ed7c3fad9a7cf08e7dbfce8e4c902f7f3fef8a1c301eb88e3b4a1ff01e7e78ce7c5f901e788adb2fbdf4eadcbe6e0d54da2aef7ecd32f81e0d7a0b35d0007028501d5f5c7e091078fe3fdda9f04a388e582f9029ec7d3b2a70182a0c8e8a94e93c5a4ff1a86c1e1d519d89cf3d31088a0becf05adb5bfc505ab9dacb3039ba08cc3029186ec9501898ad9c13ea7e2ef25b1bba913cad5f708f3b2d905abd1cf01e3f0c501e393b3018c89c92ed8c32c93d71c81f512f69309aba7049fa902c5ff01aae166b72c2ba50fc30189001c028501f7010100000ff102000fc96fc709863dedeefbd1b4fd20b3ba8ffffda30edd9ab5e8dbed08eb8fed8bd0db02f985a4aec5c901ebe3d18bdafd01e8c0d98784eb01e7e1d583889d4ecbf0aec8ff4dc09dd7d6f92f93f6cf9299590007028501dbfcefdbb30792c4b2e3dd04a4dc9ebbeb029fb6b4c3f50182d2f4fbfb4eb1dfe3fd1a90cacbff19e293ebf9108ebba0ed05afbeb5cf05ada5b699039cbf86c9400007028501bfd7c33ebfedcd25bff4fb13d29ee508f6eb8b05add9ed01e4c8cf01e3eb99018cbfdb2eeac92c93d71c8cdf12f69309aef504a0fb02c6fd01aba33b0006028501c901001c028501f0010005028501ed02000fcd6fcb09863dfde187c9add120bbe3cd8e85cf0ee0fedd9dd48108edb2b7f898e702f9e692d2ddcd01eca09a9babd101e8fcb6c6d9b701e89d9a8de5f14ee088deb99b4dd49297c8bd2fa0859f88dd530007028501e081dfd89f0794afabbfb104a5e99a8cb702a0809ffaa90182f4bd89874ec5f1b8d11a97a5e89b19e8e391bd1092cd8d8105b0ef84ab05aed5bcdd039da982cd400007028501e380ef3ecff4e125c9c68713d7a4d908f990d705af8a8101e583ab01e4a5dd018ce3e72ef6cd2c93d71c93fb12f69309b1a904a28702c7d101abcf3b0006028501cd01001c028501ec010005028501eb02000fcf6fcd09863e85da8dc5a9fb20bff8abd589e50ee2f0f0f8908b08eec3ddaebced02fa96c9e4e9cf01ecbebee393fb01e99aa5a6c3dd01e8bafcd394db4eea94f6b1a94dde8cb7c19f2fa68cc783ff53000701fe01e28497d6d50795a4e7ed9b04a6afd7f4dd02a0a595d5c3018385a18fcd4ecffaa2fb1a9ad3b6a919ec8ae49f1094d6838b05b1c7abd905afadbfff039dde80cf40000601fe0189f4d5c53ed7f8ab25ceaecd13d9e7d308faa3bd05afe28b01e5a0d901e4c2ff018cf5ed2efccf2c93d71c97c912f69309b2c304a2cd02c7fb01abe566b72b2ba50fcf43001c01fe01ea010200000fe702000fd36fd1098620c8a1e8e392910ee6d598ad889f08f0e6a89b84f902faf7b88981d301ecfb87f2e4cf01e9d682e698a901e8f6c1ddf2af4efeada6a1c54df280f7b2e32fb29b96fac31f9bc594dfa50fe68987d3c107978fe0c8ef04a7bcd3c5a902a0ef818bf70183a6e99cd94ee48bf7cf1aa1aed2c519f2da89e31098e7ef9f05b2f7fab505b0ddc6c3039ec7fcd30294f2ec83018a97fef13ee7ffbf25d7ffd913deedc708fcc98905b1929f01e5dbb501e4fdc3018d99f92f88d32c93d71c9ee512f69309b4f704a3d902c8cf01ac9166b72a2ba50fd30ed70ed10eb70983038101e701a5694d372321150f0b07050301150fe60102028100370101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1847component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1873,1,true⟩,⟨1877,1,false⟩],1879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 4066 0xed76ed309860580eb98f089edb302a3a58ba7a7b1dd01d5ceb2fad8cf91618caeb7e2bb9f3aa182a1bb89f91ec287a3e88ba70defbdbee9bfa908a9a4f2bfa5ff02e38ca6958cd501de8788c6b7f901dafcc1d0efcf01dac0e4919b834a82adc292d348feeb9afac52cb4cec1a4e51497f592858b0ee6efc0b6f706dda78681d90484e49d9acf028ed9899a917b85ca809f49e9dfccf918cdf599d318a298abc50f96b5e0a90587bccae305868bfc870384bdf9d501b0cada9b0181bfa8c73aee9e8923a8c59f12bff3c108b4a8ef0585e5a901d7a1e301d6e7870184bb852c93d72c8dd51abf810c85af08eaab0481e502b4a301a1bd01f8000602a301d701001c02a301f901000508ee01ed02000ee16edd098605849fdef3a1c5e502a4ebc2b4b2948b01d6dff4fbe0c1f761cec0e6e686d93ac8da8abd9dcf1ed6ec91d6f7910df8f6fcb3939f08aefacad1f1f902e4fe98f0d0d301df9eaadcdfcf01dc91d783f5a901dbd5d0ec85954ab4e3c9cac549b0c7d6d1e32cd2eef8f9c314a5d5ababcd0ef0faa8a8c106e1f1e3e3ef0487c4a2a2a9029091bccef77bd9b2e9d94a9c84f2cf18ded6fbc518b2dca8e30fa0e0fa9f058af5d3b50589c48cb10386c6cbd301b1c2ffbd018297c3f13b96aabf23c0ccd912ccc0c708ba868905899d9f01d8b4b501d7f9b1018595a32cb1e12c8dd51ad1870c8dc908f0ad0484c302b5f501a2ab65812f2ba50ee10281001c029b01ec0100050fa101dd02000eed6ee9098602a6d9d1aabf8a8f01d88ec496d0b28b629df0b8eaae853af8a9eef382831eefe595c2abdd0e84a2acd8ab9308b5e1b4b580a502e7a0bc91d5b701e0d3edaadc8301ddc4d78dfc9501dd88a08c9e914af1a4b8f48149ec9d84d4872cf795eef8e714b695c9d9e90efd87a4fdcd06e7b1edf3a3048aeadbc5950291eee0db8b7cbdfdb5854ad8b1d38318f2e5f18118c6c7bf870fad94e693058f86f7b1058dd49ffd03898494b701b2d3ac99018381b1bd3bc6b9b323ddbc8512dbd09b08c0f5f5058dad9301d9e4b101d9a8fd018681c72cd5ed2c8dd51ae6db0c97b508f7c90487e702b7f101a3af01f20006029801ed01001c029801dc01000506cb010ef36eef098602a7d0d8e5c5c59101d8e5ebe488aa9562c5c8a1ecc1db3b9091e18df49d1efca1d7b886830e89f884eaf78d08b994e9a6c7bb02e8b1cde297e901e1aeced1da9d01de9e9792ffcb01dde1c7dcaacf4b8fc4f0c8df4a8a87dbd5992d89a9a9f8b914beb5d8f0f70f838de3a89306ea91f2fafd048cbdf896cb0292ddb2e1957cf0a2dadb4af6c8839d18fcedabdf18d0bd8a990fb3aedc8d05918fc9af058fdca9e3038aa2f8e901b39bc2c70183b6a8a33bdec0ed23ebf3db12e3988508c4adeb058fb58d01dabcaf01da80e30186b7d92ce7f32c8dd51af1c50c9cab08fb970489b902b8ef01a3f101ef0006029801f301001c029801d501000506cb010ef96ef5098602a8c7e0a0cc809301d9bd93b1c0a29f62eda08aeed5b13ba7f9d3a8e6b71f88de99ade0a90e8fcddcfdc38708bcc89e988ed102e9c2dfb2da9b01e289aff8d8b701def7d798838101debaefacb78d4bade5a89dbd4aa7f2b2d6ab2d9bbce4f88b14c6d5e888850f8994a1d2d906ecf1f882d7048e9194e8810293cc84e79f7da2c880b14b94deb3b71986f4e6bd18dab2d5ab0fb9c8d2870593989bad0591e4b3c9038bc1dd9b01b3e3d8f50183eb9f893bf6c8a723faabb112eadfef08c7e5e10591bd8701db94ad01dad8c90186edeb2cf9f92c8dd51afcaf0ca1a108fee5048b8b02b9ed01a4b301ef0005029b010ef902001c029b01cd01000506c301b902000f8b6f87098602abacf6d1dfb19901dbc38a99e88abd63e4a7c5f590b33befb1a9f9bd851fae93df8eef9b0ea0cee5b5a6f508c6e2bcece49302ecf694a4a1b101e499d3edd38501e18497a78da301e0c6e69cdcc74c88c6cf9bd74b81b2b7d9e12dd1f795f78114dfb695cdaf0f9ba7dcd2ab06f5928799e504938aeadca3029697faf9bd7eb9b7f1b34befa1c48519a58b96d718f893b6e10fcc96b3f50599b291a70597fcd0fb038f9e8ab101b5bc9bff01858a83bb3cbeded524a5d2b31381b7ad08d28dc30597d4f501dd9ca701dcdffb018890a12db08b2c8dd51b9ced0cb0830989cf04908102bce701a5f901f200060298018b01001c029801b801000608cf018d6f89098602abd4cebae1c4ef01dbe097b3d087eb63f1c4e8f5eca53bf7a9a5ad8de31fb2a7f58bb7fd0ea2c0d890eaf308c7f3cebda6c502eda6c4e9e29701e4b7f4a5a7e301e1a281fe8eb501e0e4c8e28bb14c92d1b78da14b8babaa84e72dd7fdd4a1c714e2969ad5890f9da9f1b5ed06f687b3c7830493d19ef7b50296bcebd0eb7eca99d3a54bf9a8fee319a8b8aaa118fbbacfe70fce9f85f3059a8aacd10598d4d49d038fd3819701b5d4a3b901859bd5dd3cc6e19324aabaa51383f9fb08d3a0950598acf301ddb9d101dcfd9d0188a2a72db68d2c8dd51ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01f5001c029001b501000608c0019d6f99098601ddc981828ff2db64dbaf80fbcbb53cb6e980ca93d31fd3c9a4effe8d0eb1cfeded8ae308d0fcdbc1b9d502f0a9c995e8c701e6a9f7e2cdd301e390d7b697c501e2d2dd8d82814ce3a7f699f14bdaf2bcdd972e88b1c6f5f714f896c392d90fadbb97d1fd06fdb296b0f3049884c0d0c50298e3f18bdb7fd0a7e2b54cc9e4d4d319c3a1c6f11995f498970fdee495e3059fcc87a1059e94eead0392fab7c701b794df890186a8e7ed3d86f58324d0f9b513988eeb08dcb5a5059dece301dfa4a101dee7ad0189b2d72de69d2c8dd51bbdab12ccf30994b90494f702bfe101a7bf01e600060293019d01001c029301a30101000010a102000f9f6f9b098601dde68e9bf7f08964e8cca3fca7a73cbee0fbfde4b11fd7ddbaecc6ef0eb3c1e0c8cee108d28ded91fc8702f0d9f9dba9ad01e6c8989aa2b101e3aec28d98d701e2f0bfd2b0eb4cedb2de8bbb4be4ebaf889d2e8eb885a0bd14faf6c89ab30fafbdacb5bf06fea7c2de910498caf4ebd7029988e1e3897fe189c4a74cd3ec8fb119c6cedabb19999bb19d0fe0ece7e105a0a4a2cb059eecf1cf0393afaead01b7ace6c30186baba8f3d8ef7c124d5e1a7139ad1b908ddc7f7059ec4e101dfc1cb01df84cf0189c4dd2dec9f2c8dd51bc0f912ccf30995d30495bd02c08b01a7d501f000060294019f01001c029401a001020000108902000fb56fb1098601e0a69fb7efd38365fa8ea5849a8d3d9688c9b5dcbb2085bbacc6e7a50ec8a6ceb7bacb08decaaf87d6ad02f4ee8fd7f28f01e994fcfec6bb01e5f6d7caa59d01e5b7fbcdb3f94ddca9d4ece94cd29d98e1df2ed0ffb2f4bf680007028901c5d590fc950788b2aacfdb049ed1b3969d029c9eb9a483018199bcf98d4dc2be95bb19ebbfb1e919bdcac4df0ff7cbedcb05a7eecf9905a6b595c50397f5c98f40000602890187fcc3853de792eb258ad88d13b6ae9308ea94fd05a68ccb01e2849901e1c6c5018b8b9f2eaeb52c8dd51be8d312f3c909a2f1049bbf02c3d901a9c765812d2ba50fb543001c028901880100050ca3010fbb6fb7098666a1e68e86ade33dadf0bbd0ced52091f7eebcc1cb0ecdfca6ca86c508e1fde3f99dc302f5ffa1a8b4c101e9efdea5c4d501e6d097cfa8d301e691a39dc0b74dfaca8cc1c74cf087efe2f12ee392edf491570007028901cbdbcfa6db078b92afd7b504a0a4cfe7d3029d8d8baa8d0181cbe29ee34de0d4c5d519f5c6ecc719c7c08ff10ffde5e3c505a9f7a19705a8bd9fab039994adc1400007028901b1b9eb3dff9aa525998fe313bdf5fd08edccf305a894c501e2dc9701e29eab018bc1b12ec0bb2c8dd51bf3bd12f3c909a6bf049d9102c4d701aa8965812c2ba50fbb42001b0289011081020006028901c36fbf098666d6db9a899dab3dcdd0a99f91cd20a2c8c6aee4d30ed5c3f1b896bd08e6c2aabba78b02f7c0e3beb7d901eae8e08497cd01e7c7c2abad9b01e788adb2fbdf4ea2f5ac87ef4d97ebb98f892efbace79ea9560007028901d3e4a2b4e3078ee7e18cad04a2bea0d49b029ea0ce87c501828ee9a6ab4e88f2b0cd1a82fbbaef19d4dcf489108688abbd05acd88ebf05ab9dacb3039ae888d90290e1d2af0188f882f33e9fa49d25acafab13c880b508f297bb05aaf4bd01e3d1bf01e393b3018c89c92ed8c32c8dd51c81f512f3c909aba7049fa902c5ff01aae101820006028901c301001c028901f901010000000fc96fc5098666feb3838bb1813de5b89bba83e720af8588a4bef90edb99c9cae2b708e9f5dfaceea102f8d1f58efa8b01ebc3c1ab95e701e8a182b0b0d101e7e1d583889d4ec195e3dccd4db5d690909b2f8dc0a29dfb5d0007028501d9eae0dfa90791c7e6948704a491bda5d1029f8fa08dcf0182c18ecc814ea788e0e71a8d82f5cd19ded2bf9b108ca2a1b705aee0e0bd05ada5b699039c86ed8b400007028501acf9d93eb7abd725bae78113cfc89f08f5cfb105acfcb701e4a9bd01e3eb99018cbfdb2eeac92c8dd51c8cdf12f3c909aef504a0fb02c6fd01aba366b72c2ba50fc942001c028501f3010100000fef02000fcd6fc909863df5a892a1a5a320b7adb49dd0bd0edefdaf81eab308ec9882cdf38502f9b2d699fbd701ec80829abfa301e8dcd7deb2f501e89d9a8de5f14ed5abb3bfe14dc9c7f4e6a72f99cd9ef387590007028501ddef8aa6ad0793b2beeec304a59ea5dbf5029fd981bcab0182e2d28fe54ebb97d6a31a93dd9ce119e5a0f1a71090b3c5b305b091979105aed5bcdd039cf0dad7400007028501d09e9d3ec7b0d325c4b6e513d4cdbb08f7f4d505aeacb301e4e49101e4a5dd018ce3e72ef6cd2c8dd51c93fb12f3c909b1a904a28702c7d101abcf3b0006028501cd01001c028501ee010005028501ed02000fcf6fcb09863dfda08dd4f68120bbc1ca9a999f0ee0efa1ddaeb108eda9949eb5b702f9e386dfbcbd01ec9ea2d2948101e8fac2b5b48701e8bafcd394db4edfb69bb1ab4dd3c0e791ad2f9fd3dd9dcd53000701fe01dff19f89ef0794a7eb9be104a5e4d9f787029ffdf293d90182f3b3f1d74ec59f91811a978ab0ab19e8c88aad1092bc97b105b0e9b2bb05afadbfff039da5d1bd40000601fe0189e1f0bf3ecfb39125c99ed713d7908908f987a705af84b101e581bb01e4c2ff018cf5ed2efccf2c8dd51c97c912f3c909b2c304a2cd02c7fb01abe566b72b2ba50fcf43001c01fe01ec010200000fe902000fd36fcf098620c3e9f693aae30ee4d38794b6ad08efcbb7bfba9b02fac3e7eabe8901ecdae3c1bdbd01e9b697e3b6ab01e8f6c1ddf2af4ef3cbeb94bf4de7b2cbe7b92fabe0d9f2d91f97a4e6a1df0fe3f5c8d0f3079692c3f69d04a6f1c2adab02a0c7d3c2b5018394f7b5bb4ed9ae86bd1a9de4d7bf19ef96bcb91096cdbbad05b299e98f05b0ddc6c3039e8fbf890294cd8f99018a8595833edfb88d25d2eebb13dc95a508fbaccb05b0b4ad01e5bc8f01e4fdc3018d99f92f88d32c8dd51c9ee512f3c909b4f704a3d902c8cf01ac9166b72a2ba50fd30ed50ed10eb70983038101e701a5694d372321150f0b07050301150fe80102028100390101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1873,1,false⟩],1875,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1847component_01Block16 (.cons fangEightIntervalAt1847component_01Block15 (.cons fangEightIntervalAt1847component_01Block14 (.cons fangEightIntervalAt1847component_01Block13 (.cons fangEightIntervalAt1847component_01Block12 (.nil))))))
      27 2057 0x10a902000ef96f93098602ada6bafee88ae501dcfa89909990b964b7beaaa2d8f73ca1a5b2fb9be11fc8a5f083cbbf0eacbfe1bbe89108cdf387a3f1d702efa6ad8bfb9d01e5d7f0c4f9e101e2bfe1fefca701debaefacb78d4cc7faeca8cb4bbff5ffd48d2df7fcf498ad14f0dbd7dcc30fa7fefc888f06faf3f2c9c10496c5c4dfa70297ffed93b97fa2ebe5f74caec0d6e119ba95c7cb198cf8ad8d0fd996b191059ddce5db0591e4b3c90391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01dad8c90186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901fa001c029101a801020000000f8b6fa5098601df8497e6a1c3cb65b0b9aebde4c53ce9ef9bf1efc31feea7fca9ae9d0ebde3cfe4a0d308d8a296a2c6e502f2e0dce0ecf701e7ecc1bec9c301e4d0c7b4fad501e0c6e69cdcc74da495ea98c14c9aed91d3c72eafa6d9a8a71589eed792a90fbab7c8b88d0783a4f2b0e3049bc9ab83d5029ad18aaccb0180bc90abc54d8abd80c319d8e9d5c119ab95fec70fec8a9bd305a483b3f10597fcd0fb0395ceebf701ac00070291019aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101dcdffb018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f93b00060291018b01001c029101930100060291018d6fa7098601dfa1e0c5949ecd65bdf1d9cf82a33cf1f7b5e2ce951ff2c4d382f28b0ebfd9b1afee8508d9b5d0e9c28302f391f0a3968101e88b9fe8c49501e4eeef90a59301e0e4c8e28bb14daeb5a2ec874ca4fab08cb12eb5b9c88dd1158cd4acb4df0fbcbdedaf9b07849c8ee6f5049c90efa493029af6c6bdcd0180cd94b3a34d94d9859519dc9dd78719aec3f9b10fee978b8505a4dd83d70598d4d49d039684cf8101a5000602910187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701dcfd9d0188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f3c00060291018d01001b02910110910200060291019d6fb7098601e18ea6bca9f6dd66a9b4b2d8f0933db2b984e8c3a52094aa88cf90fb0ecf87be8cd99508e2d1a5a19bf302f69b8cb5ded101ea8192b899a501e6e1aceaf98301e2d2dd8d82814e80b0e888b74cf5e4a3d3812ee6d0beb8a115a381d6c88f0fccf094e88b078bd5f2988504a0cd91a883029da2a7c5dd0181d5b4f1934de6b9aaa519f7bde3b719c9b3d0810ffefe869505aaaa8287059e94eead0399b2e7d101a50007029101bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701dee7ad0189b2d72de69d2ce7f31bbdab12ccf30994b90494f702bfe101a7bf3b00060291019d01001c029101ff0100060291019f6fb9098601e1abef9b9cd1df66b6ecddea8df13dbac19ed9a1f72098c6dfa8d4e90ed0fd9fd8a6c708e3e4dfe8979102f6cc9ff887db01ea9ff0e293f701e6ffd4c6a3c101e2f0bfd2b0eb4e8ad0a0dbfd4cfff1c28beb2eece3ad9dcb15a5e7abeac50fcef6b9df99078ccd8ece9704a194d5c8c1029dc7e3d6df0181e6b8f8f14df0d5aef719faf1e4fd19cce1caeb10818af5c705ab83d1ed059eecf1cf0399e8cadb0290979ee30188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01df84cf0189c4dd2dec9f2ce7f31bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01ee001c028901fd010006028901b56fcf098667cad8b8a7d4fb3e939bbbb1b2fd20c7829981bfa30ee68cd197f9ed08f0bae3f4e2db02fae8f6d1cbc901ecf1feafd8fd01e9cd89b2f6eb01e5b7fbcdb3f94efbaa8ff2ff4def8390fcf92fb0b2eff899560007028201e5bbcffdb30796ecc7a1dd04a7a7c4adeb02a0e3f991f50183a1e5cdfb4ee189e1fd1aa0adf5ff19f1db91f9109898beed05b2ddbfcf05a6b595c5039eb88cc940000702820192d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e1c6c5018b8b9f2eaeb52ce7f31be8d312eeb509a2f1049bbf02c3d901a9c766b72c2ba50fb542001c028201e5010006028201bb6fd509863eabb48983cef320d3d89d8e8aed0eebedf5fae28308f3f593c9d4b502fbfcb198c6e701edce99adc8f301eaa880c4f6a501e691a39dc0b74f9a88b9edd14e8daaeca7b72fc2ebbca8974f000701fb01ebcebee2dd0799d29cc49304a8fe918fa502a1d4adc4fb0183d4f1e5954effddeff31aaac9fad119fbe582b7109ebf8d8305b4eaaf8105a8bd9fab039fd9b5e740000601fb018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e29eab018bc1b12ec0bb2ce7f31bf3bd12eeb509a6bf049d9102c4d701aa8966b72b2ba50fbb43001c01fb01df01010000000fc36fdd098620e4caf7f49aa50ef3c4fca997cb08f8c2fde5c1ad02fdc0ffa1eb8f01eec992d5b3bb01eba19fb2a09d01e788adb2fbdf4fc3869cbbe94eb5dfe68adf2fdbb6f7bdbf1fd78a9fbcf90ff3e7d2bf95079daf8e9cdb04ab9ca2919d02a2ea9e898301849982848d4fa8ce82bb1ab89a80e91a899ceddf10a6f2cacb05b7d0ee9905ab9dacb303a1b0c28f02958fd5a9018b9096853f9ecfeb25f8e38d13f083930984affd05b5e9cb01e7a39901e393b3018c89c92ed8c32ce7f31c81f512eeb509aba7049fa902c5ff01aae166b72a2ba50fc30ef30ed10eb70983038101e701a5694d372321150f0b07050301150fd7010100000fd10202010101013d4103394005013c451021080812050fcf02061e5b01030201013504040101050104080b010414050fcd020502b400330101000100
      (by decide) ⟨937, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1871,1,true⟩],1915,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 2306 0xff902000f8d6fbd098601e1eac1c1a18feb66d3a9b4f7e4a53dcbcc8694d5e320a1c09bcdeffd0ed585f5a3b2f308e69d93959ec502f7b4b1878a9701eae0fffcefe301e7dfc6b8b7ab01e0c5ec9489ef4ea0aad4a5a14d9fece892b92ef9e6b2c9c715abdd8bad890fd3a290eded078ec9d98f8304a2ac9befb5029e9794d8eb01828ac3cba54e86a8c6e31a828dc2a119d7b1e7b91087ddc2ad05ad9f968f0597f9e883039b92da8901aa000602940189869e833ea5df8d25b09fbb13ca84a508f38dcb05abbbad01e3e98f01dcdf830188a2a72db68d2db08b1ba0bb0cb1d5098ae90490c702bd9101a68f3c00060294018d01001c029401f8010005029401e701000508a601cd098601e3d9e3e0f5fadb67c08ab7d8c3b53e8cecd4cedbd320c3d7b2b5b68d0ee4cad18cd2e308efc6b0d4b1d502fac2909c90c701ecd9dcd795d301e9d58ae1fa9b430008089e01f39ef2b1f14df1d8f5fe892fabc5de9df715c2abaaead90fe3ecca89fd07968eb8f8f304a6ef88c8c502a0c6af93db018394acdab54ed9819cd31a9dd5def119f2cce3891098dfc6bd05b2f597bf4e0007089e01c6a7d9030007028c0197b7f33ee7df9d25d7ecab13dee3b508fcc4bb05b18fbd01e5dabf1b000c089e01b08b020014089e012d2ba50f9d05001c028c01e601020300070692019f010006069201d6c884cfa73e9580deb5fcb120c7faa5a2aeef0ee6c39cc9e6e108f0dbc4aca48702faf3ec8ee1ad01ecf8e8a2bab101e9f3e3a792c9360007089e014efdcdb693bb4dfbf6b7dbc32fb1e1d3d8bd15c5958ee2b30fe5f5f19dbf07978784f69104a7b7b693d702a0eca2bb890183a5c9eca74ee3aca7b11aa18ee2bb19f68092c3109aefe6ff05b3cff7d54f0006089e019efce1b3040008069201cb913eefff9f25dce5f913e1afa708fddba905b1e9ff01e5f8d51a000c089e01b08b02001a089e018b01001b06920108089e01e509863eeeddcaa5e4bb20f6fa94d0dfa50efbf1daeac2cb08fdc49cf38ead02ff96defbda8f01efcee7decebb01ecc5b1a09ec3340008089701efcd9fc4e94eecbb8adfc12ff694dfdcbf11000601f4010ffcdc9ff49507a1b5c8d7db04add3abce9d02a48d96ec830184e38ab18d4fd5869dbb1ac78289e91a9bb59cc110b2a2ccd505bbb699c7370006089701a3d3dc9104000601f4018bf19edb3fcadfb526939fd313fdf28d098ad6e305b9cdd501e8c4c71c000c089701b08b0200140897012b2ba50fb505001c01f401cd010008089701eb09860f81dbbda1fec5098183d7fae5c30380abf2d3ccc101f0ac8ac0bcd501eda1baefe7cd2600080897018ed8eae9c74f8b93cff7ef3088e8c08c912085ddb189df1082f895aedb07a49faccfb504afacb4afd302a4fef0e28d018596e1e6e34ff487bdd51ad1ad94c71aa5cfaaef10b8d3ae9b05bdc6ba894e0006089701a4f7899f0298ce8af1018ca7d8b53fe3bfbb26a28cbd1485d5e3098e9bad05bbdd9b01e99f8926000c089701b08b02001a0897018b01001a029c01c7010100040012089601e502000f9d6fcf098667cde6e4a5d2b33e958abc96cb8520c7ffb1e7a19b0ee6c5c597d4f508f0dcf6a7e69302faf4a7b7f7b101ecf98daee18501e9f487f6c4fd01e2b3dff8b79f4efdd9e4f5d74dfc82d296ff2fb1e989ad8115c598beb7af0fe5f8ade4ab07978894e7e504a7b88cbea302a0eccfd7bd0183a5deb3b34ee3b8d2851aa192f0d719f68499ff109af2abeb05b3d0e3f9059db9a1f3039efda2af01a10007028c01a9e0e53ef0898b25dcebed13e1b2b308fddcdd05b1eaeb01e5f8f901dec8f30189b2d72de69d2db68d1bbdab12ccf30994b90494f702bfe101a7bf3b0006028c019d01001c028c01e4010200000fe302000f9f6fd1098667dbb4dbaaded13e9d9fd0b39f9720cca2ed94dfc90ee8beb1cf9fe708f1f29de2dff102fba689f69ffb01ed989d89d19701ea92e4c4c6bf4700080686018889d8c5dd4e86a1c1c2952fb885e8a9eb15c882d2aaa50fe881f88df9079880f0e3b704a880c3d5a102a192c881ff0183b6fde9d14eede58c971aa4ccaedd19f9b88395109d82f0b905b4abd0934e00060686019fb3e3a50400060686018abbf6b73ef8aa9925e1e68f13e3fed108fef3df05b2c5b901e697931c000c068601b68d0200190686011c01fb01e201020000000fb56fe7098620fba8fa898dc30efdefdab2d7cd08fedccfeb9afb02ffc9c5a3dea901efeec9f1a2dd01ece4df9ed79501e598cdcefba74ffa98d0b69f4ef6f58a9d872ffcc1fd86f94f000601f4010ffeeba9d7d307a2b0e4b3bd04ae9da2d28b02a4b3f3d5d50184f4d7be9b4fdfce8bdd1acac4d99f1a9ef2888710b4b8e39305bc92f6b105a5d8b8db03a48badb741000701f40183e4bd3fd396b32698a7851480c59b098bf0f505baaa9301e8e3b101e1a7db018b8b9f2eaeb52db68d1be8d312ebeb09a2f1049bbf02c3d901a9c766a92a2ba50fb542001c01f401cb01000501f4010fbb6fed09860f83da9fd9b8a309829cc69c88950380deecded88701f0cbf981f39301edc0f588dbdb01e5f1e984cca95099a8aba6b14f95d1d89ec9308f9899fdb72089fd9593d910858888d4bd07a59af8a6b304aff6c8978502a5a5dcd59b0185a8b5e0f54ffed3ba931ad4f193b11aa98dc3c910baeab0fd05bea3baff05a7e09eb503a5aef0990298f3a4d7018cbaa5b33febf9dd26a795eb1488a9f5098fb5fb05bcb9fd01e9bdff01e1ffb5018bc1b12ec0bb2db68d1bf3bd12ebeb09a6bf049d9102c4d701aa8966a9292ba50fbb0f8d01d4001a029701c50100050297010e0294010f9f6fe1098668c9a5f5dbd9a13edf96e09db5c720eee7aca7e5990ef897d9fae89708fba7e996bec102feb7f8b294eb01ef93c3c387c701ec8aeeafe5ef01e2d1beb4fcf54fdbebebd7ed4ed8fa8ff7a52feaa78db4db15deeeeee9b50ff8e2af91c9079fcfcfcde704acc9afe1f102a3c4f4b9af0184c29dd4a14fc1abb2c71ac0b990ed1a94f788a510ae9bbc8905ba899483059e91999103a2ebf2b5028ff284fd018bced0e73fbb81e92689e7bf13f8f9a10988b78f05b8a18901e88b8301dee6910189c4dd2dec9f2de69d1bc0f912ccf30995d30495bd02c08b01a7d566a92c2ba50f9f0f9d0ecf0eb70983038101e701a5694d372321150f0b07050301150fd101010286000d0101000100
      (by decide) ⟨957, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1871,1,true⟩],1903,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1847component_01Block18 (.nil))
      20 3760 0xef96f91098602acfda3e1ae8bbb01dcdbefc7b2eee764a9e1a0ba83e93c998793bcb5bf1fc3fdd3abeba10eaac4e088a58f08ccdcb9d1e38902eef4939ba18301e5b8be9897bf01e2bfe1fefca701de9cbbb6d1934cbdbfb2dd954bbff5ffd48d2df1d99eb7f314edeeb0df9d0fa5f38a92d106f9fa909fdf0495fcbcf9b90297d9cacbe77f91b996e94ca488dabf19b6d89e95198cf8ad8d0fd996b191059ddce5db05918abfd70391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01dabad70186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901f7001c029401ab01000512f2019702000f8b6fa3098601dee5d9ede7a29565a2cbe0bac9db3ce1c786d6ac9d1fe9fac6c5ce830ebbe6a088af8d08d78a939ecfbb02f2ae86b4efe901e7cce9aa929d01e4d0c7b4fad549000810de0199cde3b0df4c9aed91d3c72ea8fbbbd0b91586fdf898f70fb8a993f0930782a9fdb2fd049affcb9ecb029aaab9d9950180aac8e2db4cfff8bb9d19d5a893df19ab95fec70fec8a9bd305a483b3f14e000610de0195ceebf70400070291019aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f11b000c10de01e7f302001910de011c02910196010006179a018d6fa5098601df839ec7b499d365b082a0bad1bd3ce9ce93bce48b1fee96d3ac83d50ebddbe088b09b08d89db9d1e9dd02f2df939ba39f01e7ebc3baae8b01e4eeef90a59345000810e101a3ebe8e4d94ca4fab08cb12eaf8dbeefcf1589e39cca810fbaaf94fac50783a189c3ab049bc785dbcd029acff0dad30180bbcac0bd4d8a938d8b19d8dbd9d919aec3f9b10fee978b8505a4dd83d74e000610e1019684cf810400070ecd01ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed71b000c10e101e7f302001910e1011c029101930100060291019d6fb5098601e0efc4949bd5c3669bb6a0bb8fcd3daa86f9f0a2fb208ff7b9dfb0e50ecd87e088b98b08e1b7ecebbbed02f5e7f9cebecf01e9e194bc8cfb01e6e1aceaf98345000710e4014df5dc9484a94cf5e4a3d3812ee09dd8e8ff15a08dbfd2d10fcadf9dcdd5078ad9eac69b04a082d9c3dd029cfba8e6c30181c3d8aecd4ddbe89bfb19f3f889a919c9b3d0810ffefe869505aaaa82874f000610e40199b2e7d1040007029101bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed871b000c10e401e7f302001a10e401f301001a0cbc01810100060291019f6fb7098601e18d88ede8cd8166a8ece0bb97af3db28e86d6dae9209493c6c5e6b70ecefda088ba9908e2cb939ed68f02f69986b4f28501e9ffeecca8e901e6ffd4c6a3c145000710e7014dfffa99b8a34cfff1c28beb2ee6afdc889515a2f2e483db0fcce59ed887078bd0f6d6c904a0ca9480df029da0dfe8810181d4da8caf4de682ede919f7abcfa319cce1caeb10818af5c705ab83d1ed4f000610e70199e8cadb0400070ed301cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed1b000c10e701e7f302001910e7011c028901ff010103000610e701cd098667bcc4a0bbece53e8adc93bdc1a320c2c8d3acb4bd0ee489e088c6b308ef9fb9d1f78502fab5939ba7d701ecd1cdfedba301e9cd89b2f6eb3b000710e7014ef0c4d4f3e14def8390fcf92fa9f5ffdf87120007028201e3a7aacaad0795eefc8ac304a6dc979ff502a0bcbcf8ab01838fed93e54ed6a7f2a31a9ce2d0e119f1db91f9109898beed05b2ddbfcf36000610e7019eb88cc904000702820192d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf1b000c10e701e7f302001910e7011c028201e7010006028201bb6fd309863ea2f1b9f0e8ed20cf9cf9dfd5b30ee9eaa088c9dd08f2d9acebc5eb02fbc8b9cec1f901edaddcafaeed01eaa880c4f6a536000810ea018f9ee58fcf4e8daaeca7b72fbcac89bcc911000701fb01e9b9ade9c30798d4a0bbcd04a8b2c6d6fb02a1ace1fce50183c2f2ad8b4ef4f7e7ed1aa6fda2cf19fbe582b7109ebf8d8305b4eaaf8136000610ea019fd9b5e704000601fb018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac811c000c10ea01e7f302001a10ea01f301001b0ee5010601fb01c36fdb098620e08dacf9abfb0ef1c0a088ce9508f7a6c6b8aef302fd8cece88fd101eea8c4f09ea501eba19fb2a09d2f000810ed01b896fadfb74eb5dfe68adf2fd4f496b9a111000701f401f1d1b2938b079cb0d0fd8504aad0b0cb8302a2c2be82dd018486f9a4934f9de2afa51ab4cbbab71a899ceddf10a6f2cacb05b7d0ee9936000610ed01a1b0c28f02958fd5a9018b9096853f9ecfeb25f8e38d13f083930984affd05b5e9cb01e7a39926000c10ed01e7f302001910ed011c01f401d901000501f4010fc96fe109860ef7a0e088d1bf08fae0b9d1fdd902fea0939ba9f301ef84d3a0f1ef01ebfc96c49fd701e7c1feacb4834fd6f18afba54ed487c1b59d2fe7aaa096e31fd2e08092a70ff7e3b5b2a1079f95f5ae8f04aca6e0828902a3b2e387970184b9febdb94fbcb2a4ef1abee68ca51a93a6de9d10ad9998e105b9ddddcb05acc7e18703a2d1ebad0298dccb91018bc5f98f3fb788c12687b8a713f7dab90987eef705b7f5e101e7fccb01e3cc87018cbfdb2eeac92ce7f31c8cdf12ebeb09aef504a0fb02c6fd01aba366a9292ba50fc90ef301d4001a06d901d30101000400220ef8010f8b6fa9098601dfbfb6d9d78a9f65cbb091beedb13cfa83a48c8eb71ff6e39f8cb8a90ec1d082bfeb8708dac9cea6a6d102f3c39a8ce29b01e8aa8c8c80b701e5acd184c3df01e0a88dd7c4994db8d9aed5bd4cb9c5d6ebf52ebbcf9c808b158fbba480850fbec589aad9078593e1aad7049cd8d48081029b9c93cf9f0180dea098b14d9ef9dbb719dfd39ebd19b5b08cf50ff2bafd9905a693d4b30597a1f0e50396f2998501a60007029401d0ddd73dd39ef924fedfaf13b08db108e7a8ff05a4b29901e1bbb301dcc1e5018890a12db08b2cf9f91b9ced0cb0830989cf04908102bce701a5f93b00060294018b01001c0294018f01010000108d02000f8d6fab098601dfdd87a5efb79965d8ec85c9f6973d828dd092e0c11ffb8185b4bedf0ec3c6a5af90f108dbddb082d6f702f3f4bad69cfd01e8c8f2cafec101e5cb84faa9d901e0c5ec9489ef4dc2fbc3d4eb4cc3d6fe8df32ec1e3dbe68d1592a1d8a2e30fc0cbf3f7af07868b9db6a1049da0aba0c7029bc1d9da990180efa8e3974da998bbc119e38893eb19b8dfb4f30ff4c8d8ef05a6edc8a50597f9e8830397a891e301af000602940187e2dba13ddbb58f2583d38913b2d69708e8beb905a58bef01e1d9a501dcdf830188a2a72db68d2cf9f91ba0bb0cb1d5098ae90490c702bd9101a68f65812d2ba50f8d43001b029401108c020005029401fb02000f9d6fbb098601e1ca8c87b29ee966c4cba6a2bcc73dc2e0b0c7f191209cefb7f4f28f0ed2f8bca9bfc108e4fbbde5d9a702f6febfa1f38d01eabfa6c2ef9101e7bea4a8d9a901e2b3dff8b79f4e958cebcfdb4d94e1b89de32ef387da969d15a8d4fab8d30fd182c8dcdf078dc6fe92f104a1dde5a4f7029dee8ab1e90181f7edb9c74dfb8ebc9119feafbedb19d3d9f4e31085b6b69f05acbce7b5059db9a1f3039ad7d7d301a9000602940188f2c7f13e9ce6bf25aaf0d913c79cc708f1ea8905aad99f01e3c8b501dec8f30189b2d72de69d2cf9f91bbdab12ccf30994b90494f702bfe101a7bf3c00060294019d01001c029401fa01000506a201f902000f9f6fbd098601e1e7dcd3cacbe366d2879aadc5ad3dcaeadccec39b20a18d9e9cf8c50ed4eedf98e5ab08e68f9fc289cd02f7afdfebadef01eade8d81ed9b01e7dcd89ebfa301e2d1beb4fcf54e9faf80cf894d9ef2dfbfe12ef99c99fc9f15abbbaedbb10fd389b3a9b5078ebeba9ebb04a2a5bcc5bd029e93d0bce3018288f684ad4e85ad9c9b1a81e4b48919d7899ce11087c491f505ad96dba7059e919991039b8dd0b1028ff284fd018984c5bb3ea4fcd525afe4b313c9e5ad08f2ffc305abb2f501e3e6a701dee6910189c4dd2dec9f2cf9f91bc0f912ccf30995d30495bd02c08b01a7d566a92d2ba50f9f01f2001c028901f8010005068c010fb56fd3098667e69a97a7a68f3ea3dcc197ca8920cfd583d5bf970eea83dee185b908f2e8d2ba9cef02fbcdc693b4a501edb0f4b6d88901eaab93aea0e101e598cdcefba74f90a6e7c8834e8eb18fb5cb2fbcfdd7deb5570007028501e9d4c7f4e70798e0cf9de904a8b9fcabbf02a1b0d3b5a10183c4d4bb8f4ef5ffbd891aa7aabf8319fc91d4cb109edb82a705b4f3d68d05a5d8b8db039fdf80bb4000060285018acaaae93efef0c725e5dd9113e6868f08ffebc105b38da701e6af8d01e1a7db018b8b9f2eaeb52cf9f91be8d312ebeb09a2f1049bbf02c3d901a9c766a92c2ba50fb543001c028501e1010100000fdb02000fbb6fd909863ebbfbc5abc0a720dcaeb6cdd2b90eefe6c7aef6f708f6a3f7cfade102fce1a7efe4cb01ee8da7f3d2a701eb86af8fd2cf01e5f1e984cca94faf8da6c68d4eace5859bc52fcfbb9790bb59000701fe01efe987dae9079bc783c0c704aa91828d9102a2a1a5d68f0183f7ee9bc14f94dbdda71ab1c99f8d1a869fccc510a58495a905b781b1e305a7e09eb503a180ead540000701fe0180a3c73f97b38925f4b89f13ede0c10983abef05b59aa901e788e301e1ffb5018bc1b12ec0bb2cf9f91bf3bd12ebeb09a6bf049d9102c4d701aa8966a92b2ba50fbb42001c01fe01da010200000fd302000fc36fe1098620eda5cfedec910ef7bfd2ec8e9f08faf2fec0eef902fea6aa95cfd301ef88c1efcacf01ebfffee6eab701e6e8e2f6e3814fd895fac3c54ed5aaa2a3bd2fe88d96a8c31fdfbfacb0950ff884b28dc1079fa4f3eeef04acafdf8fa902a3b7be81f70184bc90c6d94fbdd6ddcf1abf9cf4c51a93dcecbd10adbb848105b9e981ab05aabffbad03a2d8cdcd0295ffa2db018bc899ef3fb88be12688878713f883d9098881d705b8818101e880ab01e2f4ad018c89c92ed8c32cf9f91c81f512ebeb09aba7049fa902c5ff01aae166a92a2ba50fc30ef90ecf0eb70983038101e701a5694d372321150f0b07050301150fd20102028100210101000100
      (by decide) ⟨951, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1871,1,true⟩,⟨1889,1,false⟩],1891,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 3484 0xeed6ef3098602a8a2a19fd4c9ed01d9a1d48ed7cfe162e0e0b59c98cf3ba0b9ecdddbc91f84e7b8fa9dd70e8de999f1def908bbbf8fc49faf02e9958596dfe501e1ece5c9e9c901def9fc9396a101dcea84cbaf8f4ba4a1edf8c34aa8d486b28b2d95e18ee1f514c4899dfdfb0f87a0afcba706ec8389ffa9048dced2e5ff0293a9998ae17d92dcedcf4b8b9e8ec91983dfafc318dad3918b0fb9dcf8e705939efdcd058cfaf4a3038bc5e4fb01b3e5c5950183eccca93bf7978723fadad112eaf8cf08c7f1810591c3e701db96cd01d98ba3018681c72cd5ed2cb1e11ae6db0c97b508f7c90487e702b7f101a3af01f00006029b01ed01001c029b01cf01000508e301c902000ef36ef9098602a999f9e1abf3f301d9f9b79497d4ff6388d3a0b9a6d13bb8b1f9ef97971f91acb9dee7c90e93c2e08897e708bef4eceba7f102eaa6f9ceb7fb01e2c884d5c99701dfd485b6febf01ddc3a08180914bc2d6f1eddd4ac6d792aa952da880f7c1eb14ccaefc92a50f8daafd95f906eee4fedbb7048fa2ff9da1029498b6b9ff7dc5a4b1d14ba9c98497198dedd6dd18e4d0eb950fbffbf8b90595a9a893058f82d9fd038ce5cba501b4ae96cb0184a1eeb73c8fb29924899e8f12f2c6d108cbabdf0593cdb901dbef9301d9e2fd0186b7d92ce7f32cb1e11af1c50c9cab08fb970489b902b8ef01a3f101f20006029801f301001c029801c80100050f88010ef96eff098602aa91d2a3839df901dad19a99d7da9d63b0c68bd6b4d33bd0aa8780d2e51f9df1bac3b1bb0e999ca69ed0d508c2aaca92b0b302ebb8ee86909101e3a3a3e1a8e501e0ae8edae6dd01de9cbbb6d1934be18bf5e2f74ae4da9ea29f2dbaa0e0a1e114d4d4daa6cf0f93b5cae0cb06f1c6f3b7c50490f7abd4c3029587d3e99d7df7ebf5d34bc7f3f9e51997fbfdf718eecec59f0fc69af88b0597b3d2d905918abfd7038e85b1cf01b4f6e8810184d790c53ca7cdab2497e1cd12fa94d308cee6bd0595d78b01dcc7d901dabad70186edeb2cf9f92cb1e11afcaf0ca1a108fee5048b8b02b9ed01a4b301ef00050298010ef902001c029801c10100060298018b6f91098602acf8dbe8899c8b01dcd8c3aa97e9f764a89ecdadded93c9892aeb585cf1fc3c0bcf18f910eaaa8f8e1fb9f08cccbe287c9f902eeeecbad98d301e5b58184c7cf01e2bcaac69fb701e0a88dd7c4994cbcab81c2c54bbee3c28abd2df1809ac1c314edc5f4e3cd0fa5d5b3c0c106f9ecd1cbef0495f4b0faa90297d5abf6f77f8fc2c1d94ca2f4dacf19b6a6f3c5198cc7d3bd0fd8f7f781059dd2d2ab0597a1f0e50391e4e4cd01b6d0dca30185f6f6ef3cf09ee124c3ac871390fed908d996d7059bf48101ded1ab01dcc1e5018890a12db08b2cb1e11b9ced0cb0830989cf04908102bce701a5f901ee00060298018b01001c029801ab0100060ce1018d6f93098602ada0ced3a6aa8d01dcf5e4ac82c18164b5c4f18ce3af3ca08fddbaeee91fc7d7bd92d2b70eac9c90948e9908cdddd6bfa28f02ef9f9ceab68501e5d3b688bce901e2daadd297c101e0c5ec9489ef4cc6bcd894a34bc8e4c687eb2df78ae88c9514f0a7e9bfdb0fa7d8f8848706fae2cdeac90496bb958cdf0297fab5dc817fa0afd8af4cad8381e919b9d6aba3198ff1c6eb0fdb82a1c7059eabb5ed0597f9e88303929a86db01b6e8f7b5018688d7c93cf8a7e724c897f11393c3af08daaaa1059cccc701deeeed01dcdf830188a2a72db68d2cb1e11ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01f5001c029401a901010000109702000f9d6fa3098601dedfecbad7f9d1659ff78f8588df3cdffad5e9b8b91fe98fbf9eece70ebbb5cba5a5e908d6ecf9fce3bf02f2a4a8d4a19501e7c6dea7e6b901e4cac6b1d89101e2b3dff8b79f4d97ca8da2934c98ece5f2db2ea7dfd4e1a51586b78fa0cb0fb7f59ca0b7078292afe099049af1b6a08f029aa38484d10180a7998ddf4cfdf5bbb919d4d1e99319aac0e1db0febd4f5f705a3f1d1fd059db9a1f30395c497cb01af000702940196dd993db8f09724eef6c113a7e8df08e3c6f105a290f701e0dafd01dec8f30189b2d72de69d2cb1e11bbdab12ccf30994b90494f702bfe101a7bf3b00060294019d01001c0294019601020000109502000f9f6fa5098601defd8dbcc2d0db65ad9db2e48db53ce7f884efa1d31feda6bfc0b08d0ebda8e2d7b8e308d7feeeb4bbd502f2d4fa91bec701e7e593abdbd301e4e8c9bdd09b01e2d1beb4fcf54da1dbe3f3f14ca2ede9f0892eadeaa2abf715899983fcd90fb9f8e0e3fd078388abfef3049bb89ab2c5029ac88de9db0180b886a4b54d8883e2d319d881a0f119adead5890feddfa0bd05a4cab5bf059e9199910395f9b9d9028ff284fd0187a8bdf33dc0f99d24f3e2ab13aaadb508e4dabb05a2e9bd01e0f8bf01dee6910189c4dd2dec9f2cb1e11bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01f8001b028c011094020005028c01fd02000fb56fbb098666bfc2bbf9c0e73dbfdb8aafa6f1209ba3c2b194af0ed29be3ff89a108e4c3ef9985c702f6ebfab381ed01eab3dad6e4f101e7b2ebc0f98901e598cdcefba74e919e9cf6fb4d90f995d3832ef0def7e0fd5a0007028c01d09fd2caff078d9a82d0d104a1c2e7fd97029ddff9c1c90181f1b79de74df7a191f119fd8b85fb19d2b7ca831084d0f4bf05ac9afc9505a5d8b8db039ac3b0f3400006028c0188ebe5d13e99dcdf25a984b913c6a0e708f1b1e905aab7bf01e3bd9501e1a7db018b8b9f2eaeb52cb1e11be8d312ebeb09a2f1049bbf02c3d901a9c73c0006028c01b501001c028c01fc010200000ff702000fbb6fc1098666e7b5a796cee93dd7d397c0e2bf20a7e8c395dea10ed7f5aa95c28f08e7f9ccc08e8902f7fdeeeada8301eb8ef9e2c4bf01e88cf4e4e1a701e5f1e984cca94eafd3a0ec954daefca1cb8d2f82fee0c0f3600007028901d6aaa095d1078ffbf7acdf04a39794b4b9029ecf96f0e70182a3fee1e94e95cc87bf1a8799ad9519dcb5a48d108aeff49105aea5a6db05a7e09eb5039be3979d400007028901a187df3eb1f7f125b7c7f713cdeee908f4ecc705acc19101e495db01e1ffb5018bc1b12ec0bb2cb1e11bf3bd12ebeb09a6bf049d9102c4d701aa893b0006028901bb01001c028901f601020000000fc36fc90986679cceb692e1c13df7c8d3d887a720b8c4c49bebb90edfc287de8df708ecc19e9eeee102f9c0b4dfcfcb01ec88cdf299a701e9858194c1cf01e6e8e2f6e3814ed899fbb38d4dd780b1c0c52f9ba996ebbb5d0007028201deb8b2a3e90793d3e8a7c704a5b2a4fe91029fe3be858f0182e7b3bcc14ebe85a4a71a94d78c8d19e9dcf1c51093999ea905b188b4e305aabffbad039db89fd50292c0ed930189e88ac73ed29c8925caf79f13d881c108f9baef05afa3a901e58be301e2f4ad018c89c92ed8c32cb1e11c81f513838509aba7049fa902c5ff01aae166a92c2ba50fc30189001c028201ed010006028201c96fcf09863e8fc0e0e9c2f520c589c580b5ab0ee59bcdf4c6e508eff6fbc5f7a302fad2a997a7e101ece3ecfdf8f501e9df8ab8a9ed01e7c1feacb4834ef6ceffa8a74df583bdb8cf2fadc8ffcbb14f000701fb01e4c2ffeebb0796b5dd83d504a786d1b5b302a0d2dbb4ad018399fb80c34edcb099f51a9ee5b3a719f3dacbcf1099b89dfb05b392dfa905acc7e187039ed885ff40000701fb019dacd53eeab79b25d9badd13dfcfc308fcf5cd05b1acfb01e5e4a901e3cc87018cbfdb2eeac92cb1e11c8cdf13838509aef504a0fb02c6fd01aba366a92b2ba50fc942001c01fb01e701000601fb01cd6fd3098620cdb7c5c3bbf70ee981fcd8ecd908f29ae4b5a7cf02fbb3cc91e2c501eda0d785e3a901ea9b90d09a8101e7fdbba5bfaf4f8af2accbe34e8985c5b3ab2fb9de9ae0d548000701fb01e8ca88f5c70798a1d5c18904a89499da9f02a19ceefec10183bbd5adef4ef0cce8a91aa5c4a2e319faaeb2ab109dccf38705b4c4a6ad05adf7cfc3039fc2ca9b40000701fb01c0ee893efac9a725e392b113e4d8ef08ff9ce105b2de8701e69fad01e486c3018ce3e72ef6cd2cb1e11c93fb13838509b1a904a28702c7d101abcf3b000601fb01cd01001c01fb01e301000601fb01cf6fd5098620d1cec5e4ff9d0eeaf5948affd308f3acd8ecffe502fbe49dcefff701edbf8c89d8c301eab993dc928b01e89b99e285854f9584839dc14e9386c9b0d92fbfe8e8aba748000701f401eacdcdb98d079997d1dfe304a8dafdecd502a1c1f8e3cb0183ccc2c4c54efadb8fc31aa8f3dac119fdd8a5d9109fd79dcd05b59d89ef05aecfc6e1039ff7eca940000701f401d2cee33f82d2ad25e7fe9b13e79dc50980b0ab05b3b6cd01e6bcef01e4a3e1018cf5ed2efccf2cb1e11c97c913838509b2c304a2cd02c7fb01abe566a92a2ba50fcf42001c01f401e101000501f4010fd36fd909860eeedbc2efa5c708f5d0c1dcb09102fcc5c0c9badb01edfbf691c2f701eaf599f4829f01e8d6d6db90b14fa9a7b0c0fd4ea788d1abb52fcbfe83c0cb1facc1fbb8dd0feed4d6c099079b83ca9d9704a9e8c691c102a28c8caddf0183ee9cf1f14f8ef7ddf71aafd2c9fd1a84ac8cb510a3ebf2d905b6ced0f305afffb59d03a0e2b0c5029689b68b018af690973f92e4b925f1d5ef13eca6f10982d7bf05b4e7d901e6f7f301e4de9d018d99f92f88d32cb1e11c9ee513838509b4f704a3d902c8cf01ac9166a9292ba50fd30ee10ecf0eb70983038101e701a5694d372321150f0b07050301150fdd010101f100330101000100
      (by decide) ⟨945, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1871,1,true⟩,⟨1879,1,false⟩],1881,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 3798 0x10ed02000ee16edd098605849fbaefc6b5d902a4ebb28494afd701d6dfe8fac291f361cebbac86e59d3ac8d6e79dd6ab1ed6eab689b9b50df8f698ca8ebb08aefa8edfd5bd02e4fe84f59cbf01df9e9e9ee0ab01dcafda8fedb301dbb7cde08d8b4ab4dfb4f5b949bac8dacf912cd2ecb9acef14a5d49a88e10ef0f9bde4a506e1f1b3adcb0487c4859bad029091adb2f37bd9abf49d4a9c80dfab18ded5cab918b6869c910fa2eba4e5058bceb6f70588eba8ef0386fbede101b1db9acf0182a9a4cb3b9eb3c523c5b8c312cf859d08bb99d30589f5e501d8d1f701d7dbef018595a32cb1e12c93d71ad1870c8dc908f0ad0484c302b5f501a2ab65812f2ba50ee10282001c029b01ec0100050fa101dd02000eed6ee9098602a6d9c0ecf8e4eb01d88eb88bd085d7629deaf9d2f6f93af8a6c8fec7af1eefe3b8c2a5b10e84a1c89e90ff08b5e0f8928a9902e7a0a88683b301e0d3e0e2c9af01dde2f2ceeb9701dcea84cbaf8f4af1a0a0ede549f6a69aa3dd2cf793ada8a314b694b7c0ed0efd86b9e2e106e7b1bd95cf048aeabea6c90291eed1b2d77cbdf6b9f94ad8adbcaf18f2e4bee518c9f48cdd0fafa0e9a1058fe0a38b058cfaf4a30389b9e1ed01b2ebdb83018393a0cf3bcec98123e2abe712de96f908c28ab7058e86a101da828b01d98ba3018681c72cd5ed2c93d71ae6db0c97b508f7c90487e702b7f101a3af01f20006029801ed01001c029801dc01000506cb010ef36eef098602a7d0c8a1aaffb501d8e5dfd496ffc962c5c2e0b8ffe73b908eb9eefff11efc9ff9dedbaf0e89f7a08892a108b994aceba4c702e8b1b9ceb6ed01e1aec284bdf101debcbeeeaa8901ddc3a08180914b8fc0d6e9fb4a9494fa8e832d89a6e7a5fd14beb4c69cf30f838cf7e1ff06ea91c289d1048cbddaec970292dda3b2c97cf09bdce74af6c3eaf118fcebf8fb18d3eb85830fb5bbcbbf0591e99995058f82d9fd038ad8dbf301b3b3fb9d0183c89ed13be6d3df23f0e5b912e5dfe708c5c2e905908ebf01dada9501d9e2fd0186b7d92ce7f32c93d71af1c50c9cab08fb970489b902b8ef01a3f101ef0006029801f301001c029801d501000506cb010ef96ef5098602a8c7cfd5dd99ff01d9bd879cddf9bb62ed9ac79f88d53ba7f6aadfb8b31f88dcbafb91ad0e8fccf7f293c308bcc7e1c4bef502e9c2cb96eaa701e289a3a6b2b301df968b8de8fb01de9cbbb6d1934bade18ce6914ab283d9f8a92d9bbaa1a3d714c6d4d4f8f90f8993b5e19d06ecf1c6fdd3048e90f7b1e50293cbf5b2bb7da2c0ffd54b94da99b31986f3b39118dde1fda90fbbd6addd0593f28f9f05918abfd7038bf7d5f901b3fc9bb70183fd9cd33bfedebd23ff9f8b12eda8d508c8fb9b059296dd01dbb29f01dabad70186edeb2cf9f92c93d71afcaf0ca1a108fee5048b8b02b9ed01a4b301ef0005029b010ef902001c029b01cd01000506c301b902000f8b6f87098602abace5f2f3e9dd01dbc2fdf6b2e79163e4a1fbd1a39f3befadfdb0e1f91fae91fed0b3a70ea0cdffb097a908c6e1ffd08dff02ecf5fff084d501e499c78c8ff901e1a2efeca5d101e0a88dd7c4994c88c2aedad34b8bcff9b79b2dd1f4cf9ce514dfb5818d8b0f9ba6efdef706f591d5d9d904938acd82cf029697ebb2917eb9b0e89f4bef9da4f919a589e1d318fbc6e69b0fcea6d4b7059a8cf1bd0597a1f0e5038fd4c48b01b5d4fc8501859c96d93cc6fed724aacc811384839f08d3a4b10598afb701ddbabd01dcc1e5018890a12db08b2c93d71b9ced0cb0830989cf04908102bce701a5f901f200060298018b01001c029801b801000608cf018d6f89098602abd4bdd9d9f2cb01dbe08b8ecabab763f1bf9df3a6993bf7a5f8abca8f1fb2a694af9ad10ea2bff1fe97df08c7f39198c1b902eda6b0b2eb9301e4b7e7c28c8f01e1c0decc8ff701e0c5ec9489ef4c92cd9684854b95ca99affd2dd7fb8d9c8314e29586818d0f9da984b48106f6878280af0493d18199e90296bcdc87b77eca92c9994bf9a4df8f19a8b6f58518feeeb8fd0fd0afcac1059ae598eb0597f9e883039089c28d01b5ed86e30185adebaf3ccf82a124afb4c71386c69908d4b797059987c101ddd7eb01dcdf830188a2a72db68d2c93d71ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01f5001c029001b501000608c0019d6f99098601ddc8f4d087d4e764dba9b083bde93cb6e5d0828bbf1fd3c7c2a5d5a10eb1cf86ee9b8f08d0fc9ddbdd8902f0a9b4c99f8301e6a9eaf1edbf01e3afd4cae2a701e2b3dff8b79f4ce3a3d0cf954be59c98f68d2e88aefd95f314f895ada19d0fadbaa9dcd106fdb1e4b5df049884a2d3b90298e3e1b1e77fd0a0d0e94cc9e0b0bf19c3a090951999abcf8d0fe0f6fb9105a0a7d3db059db9a1f30393b1b29d01b7addcd30186bb90df3d8f9ef124d5f8f7139adde908ddcdc7059ec89101dfc2db01dec8f30189b2d72de69d2c93d71bbdab12ccf30994b90494f702bfe101a7bf01e600060293019d01001c029301a30101000010a102000f9f6f9b098601dde681e89fa88d64e8c6d2a5c0e33cbeddcafcf3d51fd7dbd884bccb0eb3c0f9bc9bc508d28dafa490c302f0d9e58c85c101e6c88ba7e9d501e3cdc3aacccd01e2d1beb4fcf54cedaeb7f8c74bef96b8eeef2e8eb5bb959114faf5b2959f0fafbcbeb1db06fea790dcb50498cad6ead3029988d2878d7fe182b1e34cd3e7ead519c6cda3c7199cd3a1ef0fe2fff19b05a0fffb89059e9199910393e6b09f01b7c5e7b10186cce5b53d97a2bb24dae1bd139da0e308dee0ad059fa09b01dfe08901dee6910189c4dd2dec9f2c93d71bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01f7001c029401a001020000108902000fb56fb1098601e0a692f2a3bcaf65fa88cb9be1a13d968593c3edc72085b9c797ad990ec8a5e696a09708dec9f0c0c6c102f4edfaeaeceb01e994eff9bfc701e69685c8ddef01e598cdcefba74ddca5a8bfed4cdcd7989fa52ed0fce58cdb680007028901c5d4a1d9c90788b1f885e7049ed194e9f1029c9ea9b1af018199b5dca14dc2b9eac719ebbdf8ed19c187b0a50ff9e2848905a8cbac8305a5d8b8db0398ad9ab54000070289018f88e73defc9e9258fdfbf13b981a108ebaf8f05a6e98901e2a38301e1a7db018b8b9f2eaeb52c93d71be8d312f69309a2f1049bbf02c3d901a9c766a92d2ba50fb542001c028901880100050ca3010fbb6fb7098666a1e0b281ea8f3daded84b4a6892091f688b3e3970ecdfbbe80a1b908e1fda599e0ef02f5ff8cb3a0a501e9efd19bb48901e6efd1e89ce101e5f1e984cca94dfac5debc834cfac5f889cb2ee3909f8ab5570007028901cbdadfd8e7078b91fcf9e904a0a4b1afbf029d8cfbb1a10181cbdaff8f4de0d0998919f5c5b38319cafea8cb0ffffce6a705aad4a28d05a7e09eb50399cc94bb40000602890188c486e93e87d4c7259e999113c0ca8f08eee7c105a8f1a701e2fb8d01e1ffb5018bc1b12ec0bb2c93d71bf3bd12f69309a6bf049d9102c4d701aa893c0006028901bb01001b0289011081020006028901c36fbf098666d6d5bb89f5f73dcdccf09fc6e120a2c6dfaf80bf0ed5c388b8a39108e6c1ebbbaed702f7c0cebeba9d01eae8d2f3a4e101e7e78ce7c5f901e6e8e2f6e3814ea2f0fbe1cb4da2aef7ecd32efbaa9787ad560007028901d3e3b2ad8f078ee7ae94c104a2be828ca7029ea0be86b901828ee282f74e88ee81e11a82fa80cb19d89cf3d31088a0becf05adb5bfc505aabffbad039ba08cc3029186ec9501898ad9c13ea7e2ef25b1bba913cad5f708f3b2d905abd1cf01e3f0c501e2f4ad018c89c92ed8c32c93d71c81f512f69309aba7049fa902c5ff01aae101820006028901c301001c028901f901010000000fc96fc5098666feada1effee53de5b4e18fffa320af83a0cbb6bd0edb98e0a2a4b308e9f5a094c98502f8d1e086edd701ebc3b49599a301e8c0d98784eb01e7c1feacb4834ec191b1dde14dc09dd7d6f92f8dbdd185875d0007028501d9e9f0acad0791c7b388c304a4919ed1f5029f8f9086ab0182c187a5e54ea784b0a31a8d81bae119e293ebf9108ebba0ed05afbeb5cf05acc7e187039cbf86c9400007028501bfd7c33ebfedcd25bff4fb13d29ee508f6eb8b05add9ed01e4c8cf01e3cc87018cbfdb2eeac92c93d71c8cdf12f69309aef504a0fb02c6fd01aba366a92c2ba50fc942001c028501f3010100000fef02000fcd6fc909863df5a4d785cfcf20b7abcc8985910edefcc5bea59f08ec97c3a5aff902f9b2c18cbad301ebfff58191cf01e8fcb6c6d9b701e7fdbba5bfaf4ed5a780b0c54dd49297c8bd2f99cacd83c3590007028501ddee99d6c10793b28bd5ef04a59e8780a9029fd8f1b0f70182e2cae7d94ebb93a4cf1a93dbe1c519e8e391bd1092cd8d8105b0ef84ab05adf7cfc3039da982cd400007028501e380ef3ecff4e125c9c68713d7a4d908f990d705af8a8101e583ab01e486c3018ce3e72ef6cd2c93d71c93fb12f69309b1a904a28702c7d101abcf3b0006028501cd01001c028501ee010005028501ed02000fcf6fcb09863dfd9cd280b7e520bbbfe1e7ecbb0ee0eeb88ca5d508eda8d4ede3b302f9e2f1cfa19101ec9e95b78de501e99aa5a6c3dd01e89b99e285854edfb1e7d9f74dde8cb7c19f2f9fd18b82e153000701fe01dff0aeabcb0794a7b7fcc504a5e4bb97c3029ffde2869d0182f3acc8d34ec59adee51a9788f4f719ec8ae49f1094d6838b05b1c7abd905aecfc6e1039dde80cf40000601fe0189f4d5c53ed7f8ab25ceaecd13d9e7d308faa3bd05afe28b01e5a0d901e4a3e1018cf5ed2efccf2c93d71c97c912f69309b2c304a2cd02c7fb01abe566a92b2ba50fcf43001c01fe01ec010200000fe902000fd36fcf098620c3e88da5bb8f0ee4d29da8a6c108efcaf7fecaa702fac3d2d4ee8d01ecdad6a3869101e9d682e698a901e8d6d6db90b14ef3c7b6acdb4df280f7b2e32fabde87819d1f97a38786fb0fe3f4d7d5df07969290c9f104a6f1a3c5f702a0c7c3b0e9018394f08ac74ed9a9d3911a9de39bdb19f2da89e31098e7ef9f05b2f7fab505afffb59d039ec7fcd30294ccffdd018a97fef13ee7ffbf25d7ffd913deedc708fcc98905b1929f01e5dbb501e4de9d018d99f92f88d32c93d71c9ee512f69309b4f704a3d902c8cf01ac9166a92a2ba50fd30ed70ecf0eb70983038101e701a5694d372321150f0b07050301150fe80102028100370101000100
      (by decide) ⟨940, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1871,1,true⟩,⟨1877,1,false⟩],1879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 4113 0x10fd02000ed76ed10986058093cdbc9cdaad02a2fda39baffac301d5b199e9b49e8f60ff8bdebad3c13a998785bce5a71ebdf1b3d0cdb90dedcae8f68bf708a893a5ada0e102e2dbe1e4b5cb01dde8dbdaf7a701dafcc1d0efcf01daa2f5b1b0dd49f89ec8fd8d48feeb9afac52caec5c5b1bb149593fcd0d50ee4ecc1e5e906dcb1a9c5c704849dcc9091028eb489b38f7af4e1aec149dfd482a718cac6d68d18a298abc50f96b5e0a90587bccae30585b3d4d90384bdf9d501b0cada9b0181bfa8c73aee9e8923a8c59f12bff3c108b4a8ef0585e5a901d7a1e301d6c9d90184bb852c93d72c8dd51abf810c85af08eaab0481e502b4a301a1bd01fb000602a301d701001c02a301fc01000508ee01ef02000ee16edb09860583c7d7ea86b0bb02a4c3bf98f7a1d501d6c2c7f8d7bae961c19588a7e0c73ac0d9b897ed911ed2d3b5e7f68f0df7838197fbc108ade89aa7fda702e4cdb3b7ff8d01deffe99aeb9101dc91d783f5a901dbb7cde08d8b4aaacddea3db49b0c7d6d1e32ccce1ebe29d14a2f2a5acd30eeef5f9a0df06e0fbb78ef10486fda188f7028feca3cde97bc8beddc74a91f2b89118dba692db18b2dca8e30fa0e0fa9f058af5d3b50588eba8ef0386c6cbd301b1c2ffbd018297c3f13b96aabf23c0ccd912ccc0c708ba868905899d9f01d8b4b501d7dbef018595a32cb1e12c8dd51ad1870c8dc908f0ad0484c302b5f501a2ab65812f2ba50ee10281001c029801ee0100050b81010eed6ee7098602a6b1adc999d0d101d7f0ffa4cec3d56290b9edddf09b3af0a2dbb8a9dd1eebc9859dc0c30e82aceb8db4cd08b4ce8d8885fb02e6efaf82d7a901e0b593818fdd01ddc4d78dfc9501dcea84cbaf8f4ae786ab859f49ec9d84d4872cf183e6cff914b3b0a381b70efb81a29ad306e6bae180bd048aa3a0cd8b0291c9a9bad57cacfbc99b4ace96f8dd18efb2a89f18c6c7bf870fad94e693058f86f7b1058cfaf4a303898494b701b2d3ac99018381b1bd3bc6b9b323ddbc8512dbd09b08c0f5f5058dad9301d9e4b101d98ba3018681c72cd5ed2c8dd51ae6db0c97b508f7c90487e702b7f101a3af01ef0006029801ed01001c029801df0100050af9010ef36eed098602a7a8a4e1aae88f01d8c89afaca888b62b88ca0b8f8853b8887ad88c8831ef883ecf8a5dd0e8881e088919308b88186b88aa502e880ace883b701e18fe7f4a28301de9e9792ffcb01ddc3a08180914b85a2d1b6814a8a87dbd5992d8394e486e714bbcfa1ebe90f8186f6d7cd06e99ab5f9a3048bf6a0af950292b7ecb18b7cdf99ff854aeca9998318f9b8b38118d0bd8a990fb3aedc8d05918fc9af058f82d9fd038aa2f8e901b39bc2c70183b6a8a33bdec0ed23ebf3db12e3988508c4adeb058fb58d01dabcaf01d9e2fd0186b7d92ce7f32c8dd51af1c50c9cab08fb970489b902b8ef01a3f101ef0006029b01f301001c029b01d70100050af101d102000ef96ef3098602a89f9bf9bbffcd01d99fb6d0c5ccc162dfded393ffef3b9febfed8e6a91f84bed4d38af70e8dd6d582edd908bbb3ffe88ecf02e991aacdafc501e1eabce7b4a901def7d798838101de9cbbb6d1934ba3bef7e6e34aa7f2b2d6ab2d95a5e1bdd514c3eea0d69b0f878ccb94c706ebfa8af289048dc9a0919f0293a6afa7c17d91b8b4ef4b8abbb9a91983bebde318dab2d5ab0fb9c8d2870593989bad05918abfd7038bc1dd9b01b3e3d8f50183eb9f893bf6c8a723faabb112eadfef08c7e5e10591bd8701db94ad01dabad70186edeb2cf9f92c8dd51afcaf0ca1a108fee5048b8b02b9ed01a4b301f20005029b010ef902001c029b01d0010005029b01bb02000f8b6f85098602ab8481c1efc68701dba589d2b899e363d6d5eba597ad3be799f3c9c19b1fa9ef8be3bac50e9ed5b3f383ab08c5ccebf89bcd02ecc4a3fdb3ef01e3fabbc0eb9b01e18497a78da301e0a88dd7c4994bfe93eaf9894b81b2b7d9e12dcbd8d9e29f14dccb9d95b10f999dc8cbb506f49989dcbb0492c29fb7bd0295f1f88ae37ea893d6ad4be4f29a9b19a1d0de8918f893b6e10fcc96b3f50599b291a70597a1f0e5038f9e8ab101b5bc9bff01858a83bb3cbeded524a5d2b31381b7ad08d28dc30597d4f501dd9ca701dcc1e5018890a12db08b2c8dd51b9ced0cb0830989cf04908102bce701a5f901f20006029b018b01001c029b01ba01000508cf01b902000f8d6f87098602ababd3f4cacdf101dbc292ef8c85f563e3f1a6ee99fb3bef90e48ef5fd1fae82d981dca30ea0c785c6cced08c6dde9ddc7db02ecf4cdf4c2c901e498d7e79bfd01e1a281fe8eb501e0c5ec9489ef4c889da2b3ff4b8babaa84e72dd1deae9f9914dfaaf28e970f9b9fba8ab306f58ea684dd049388ca82eb029696e3dcf57eb8f392fb4beef8a4fd19a4fdb6ff18fbbacfe70fce9f85f3059a8aacd10597f9e883038fd3819701b5d4a3b901859bd5dd3cc6e19324aabaa51383f9fb08d3a0950598acf301ddb9d101dcdf830188a2a72db68d2c8dd51ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01f9001c029001b801000608c8019d6f97098601ddaadcd4aae78564cdcd83b6aeeb3caec7e8ba9c8d1fcf9fc2f3ea930eafd492e398fd08cfe5d888a8cb02eff79dadb89901e68aba9aa28d01e390d7b697c501e2b3dff8b79f4cd8e8de8baf4bdaf2bcdd972e828bd286e914f5a899d4c70fabaec682a306fcb888c6ed0497bb9edddb0298bdc0ee857fbeeef7eb4cbfa8fb8d19bfe2feaf1995f498970fdee495e3059fcc87a1059db9a1f30392fab7c701b794df890186a8e7ed3d86f58324d0f9b513988eeb08dcb5a5059dece301dfa4a101dec8f30189b2d72de69d2c8dd51bbdab12ccf30994b90494f702bfe101a7bf01e600060290019d01001c029001a501000608c1019f6f99098601ddc7e5f0fed39764dae8beffb1b93cb6bed8ffd0ef1fd3b390928bf10eb1c5e4b6e2bf08d0f6d5edd4d902f0a7c7a4c6f301e6a8d6c0d2ef01e3aec28d98d701e2d1beb4fcf54ce2f295c6a54be4ebaf889d2e8891a6c3e314f887eecdad0fadb0b7c1a106fdada4ef8f049881c9a9890298e2acc0977fcfceb4b94cc9af85ef19c38fd7a519999bb19d0fe0ece7e105a0a4a2cb059e9199910393afaead01b7ace6c30186baba8f3d8ef7c124d5e1a7139ad1b908ddc7f7059ec4e101dfc1cb01dee6910189c4dd2dec9f2c8dd51bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01ed001c029401a301010000108b02000fb56faf098601e087cbac98f8dd65ec96cea2ce933d8ddaaefb95a520818ae1defefb0ec6a7e6ce8b9508ddb1bdc8b9f302f4bb94c2e8d101e8f58de6eba501e5f6d7caa59d01e598cdcefba74dd1d9f7ceb74cd29d98e1df2ecacfc7e2a1680007029401c3c597f68b0787b6dcaa85049e879de683029bf7ccc7dd018187e8cf934db7f1fca519e7fba9b719bdcac4df0ff7cbedcb05a7eecf9905a5d8b8db0397f5c98f40000602940187fcc3853de792eb258ad88d13b6ae9308ea94fd05a68ccb01e2849901e1a7db018b8b9f2eaeb52c8dd51be8d312f3c909a2f1049bbf02c3d901a9c73c0006029401b501001c0294018a01020000108502000fbb6fb5098601e0dee78294bd936693e980fdd5fd3da5bf80cbb3cb208dc5c9b9e4950ecbfcdbc8e7db08e0e4b6f8be9d02f5cc92a894df01e9cfe2d9fdcb01e6d097cfa8d301e5f1e984cca94deff69dff994cf087efe2f12edce0c5998f680007028901c9caecb385078a96b1a2eb049fda9dc88d029ce68fbe930181ba8784fd4dd6849ccb19f281b49919c7c08ff10ffde5e3c505a9f7a19705a7e09eb5039994adc1400007028901b1b9eb3dff9aa525998fe313bdf5fd08edccf305a894c501e2dc9701e1ffb5018bc1b12ec0bb2c8dd51bf3bd12f3c909a6bf049d9102c4d701aa8966a92d2ba50fbb42001b028901108401020000000fc36fbd098666c8d6efa1e0b53dc59ac2e186d3209e93feb2eb8d0ed3c3a2978de308e5a8ae8deed502f78dba84cfc701eac8d3f3c0d301e7c7c2abad9b01e6e8e2f6e3814e989bfbeaf14d97ebb98f892ef4f7978cf75e0007028901d1d2b2aefd078deba2c3f304a1f3c7f5c5029df9be86db0181fd84f7b54dfe9cc7d319ffb497f119d4dcf489108688abbd05acd88ebf05aabffbad039ae888d90290e1d2af0188f882f33e9fa49d25acafab13c880b508f297bb05aaf4bd01e3d1bf01e2f4ad018c89c92ed8c32c8dd51c81f512f3c909aba7049fa902c5ff01aae101820006028901c301001c028901fb010006028901c96fc3098666f0a9a1fce89f3ddcff94b1a4f920aacee68dd0a70ed9989791eaa908e8dba7bdf2ff02f89eb7e9fbd501eba3a8e6d2f901e8a182b0b0d101e7c1feacb4834eb6b8a29bd34db5d690909b2f878894c3e5560007028201d7d886ebf70790caf7bcd904a3c6c7d7cf029ee880fd910182afa3ad9f4e9caee7f91a89baa2d319ded2bf9b108ca2a1b705aee0e0bd05acc7e187039c86ed8b400007028201acf9d93eb7abd725bae78113cfc89f08f5cfb105acfcb701e4a9bd01e3cc87018cbfdb2eeac92c8dd51c8cdf12f3c909aef504a0fb02c6fd01aba366a92c2ba50fc942001c028201f5010006028201cd6fc709863dececf5bc8ebd20b2f680ca93e30edcfbbab8fdad08eafda388cb9b02f8ff8bd8998901ebdfe1b3b4bd01e8dcd7deb2f501e7fdbba5bfaf4ecacb9191bf4dc9c7f4e6a72f9393bdbdd94f0007028201dbdbe9e9f30792b5b08d9d04a4d39ceeab029fb1d8a1b50182d0e2a6bb4eb0bafdbd1a9093d4bf19e5a0f1a71090b3c5b305b091979105adf7cfc3039cf0dad7400007028201d09e9d3ec7b0d325c4b6e513d4cdbb08f7f4d505aeacb301e4e49101e486c3018ce3e72ef6cd2c8dd51c93fb12f3c909b1a904a28702c7d101abcf3b0006028201cd01001c028201f1010006028201cf6fc909863df4e3e681c39f20b789cde8b5c10edeed8c8cc6ef08ec8ea0edf7a902f9afb5cfa7e301ebfdfdd9e59f01e8fac2b5b48701e89b99e285854ed4d4c8ccb54dd3c0e791ad2f999991fad34f0007028201dddddba8f10793aaccb5bf04a599c7b9d9029fd6c3f3c70182e1c1e3894ebac1889f1a93c0adb519e8c88aad1092bc97b105b0e9b2bb05aecfc6e1039da5d1bd40000602820189e1f0bf3ecfb39125c99ed713d7908908f987a705af84b101e581bb01e4a3e1018cf5ed2efccf2c8dd51c97c912f3c909b2c304a2cd02c7fb01abe53c0006028201cf01001c028201ef01010000000fd36fcd09863e84d1c78cace320bfb0e8a4f8fd0ee2d0afb3d9f308eeb09cb8cfc502fa9089bdc59701ecbab6a6c6e301e9b697e3b6ab01e8d6d6db90b14ee8e7b7c2a14de7b2cbe7b92fa5a4baf4c71f9383a2fd810fe1e1bea6ed07959585868304a6a69cd0b502a0a09b97eb01838380dca54ececd9de31a9a99dfa119ef96bcb91096cdbbad05b299e98f05afffb59d039e8fbf890294a7a887018a8595833edfb88d25d2eebb13dc95a508fbaccb05b0b4ad01e5bc8f01e4de9d018d99f92f88d32c8dd51c9ee512f3c909b4f704a3d902c8cf01ac9166a92b2ba50fd30ed50ecf0eb70983038101e701a5694d372321150f0b07050301150feb010100000fe30208040201011d1c05011a050101811008010302014111020d0118050fe1020302a9003d0101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1871,1,true⟩,⟨1873,1,false⟩],1875,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 4577 0x118502000ed56ecb098604fe8dfabaaa8d8b02a286ac839ee38501d4d9fe93b8d9d960d7b9abdfcbd73a81a2b3ecc7811eb1b6cbf5e89f0de7f5f3fbafb108a4e0abfd9cb702e1cae3ff89bd01dd8e86e7e58101daa381cbec9901da8596f4eb8749da82a2ccab48e180c3f9b32c9cb4c7facd148cf4fde6a30edee6eda8ef06d9d1d4cce10482caccae87028dc5c6bcd97ac2c2f8d749c1c1e28118c0c0cbab1898a2e0b30f909beaaf0585b3f8e50584dbddbb03839f95a301b082c3ed01818ab1e13ad696cf239a8dc912b8abd708b0f0f90583ddaf01d6c9e501d6acbb0184a8ff2c8dd52c81d11abbb30c83dd08e99104819f02b3f901a1a701fb000602a001d501001c02a0018401000606e601d76ecd098604fee4feab8ee6c902a2adf3cde3e8e701d4f6ffb984f7c360e4d199f6cdcd3a89978fc794fb1eb5c98892fee50de9e783da8b8b08a5f1829cb9ed02e1fb80dee8cf01ddac9aeefefb01dac0e4919b8301daa2f5b1b0dd49e488faaaa948eaf6db89812ca2b8c9b2ff148fd3f2e8d10ee0e898bbd506dac6d0f89b048390e3e1dd028deaa888c37ad39deccd49cbc58dfb18c3ecafa9189bc986810f92a3f49505868bfc870585b3d4d90383d3fdd101b09ac4df01819bff9b3ade96f5239ef49312baedcd08b283a30584b59501d6e78701d6c9d90184bb852c93d72c81d11abf810c85af08eaab0481e502b4a301a1bd01f6000602a301d701001b02a30111810200050da601f502000ee16ed7098605829891df86a5ff02a3f3d9c2bd85d101d68885f5828cd561a6c8c0e9d79b3ab0deda8c9add1ecaa5b5a4efc30df39cd2b3d5cd08abc4b1b8ccfb02e3ec90bdc4a901dec2ff9380dd01dbd5d0ec859501dbb7cde08d8b4a96aab1809f499cc5ced7872cc0ccd0ccf9149daebbf4b70eeaeef099d306df8fbed1bd0485efd8e48b028fa29083d57ba6e4b09b49fdd5e9dd18d4c7a39f18ac88c2870f9ccca5930589c48cb10588eba8ef0385dc87b701b192c9990181f482bd3b8698b323b6f58512c7b79b08b7def50587ec9301d7f9b101d7dbef018595a32cb1e12c81d11ad1870c8dc908f0ad0484c302b5f501a2ab01fa000602a301e101001c02a301f40100050d9601e502000eed6ee309860586a2a983e2bef302a5e18781dba89d01d7b68dd6cbbfd161f5d7d5f3e2df3ae09b80abeeb91ee3949ed3f6e70dfec3b0ebfbe908b2a8b6f3fdbf02e68dbcfbff9501dff7f7be9cb901dd88a08c9e9101dcea84cbaf8f4ad2d2bfb49349d88ad9b4db2ce4e4d99fa514ade7fa82cb0ef6f6f38ab706e4cda8d699048994e59a8f0290fed9cad17c8b85e7df4ab9e9f1b918e8cdfb9318bfeea3db0fa8fcdff7058dd49ffd058cfaf4a3038898f9cb01b2a2cec50182ddd3993bb69a9723d3dcc112d6c2df08beccf1058bfaf701d9a8fd01d98ba3018681c72cd5ed2c81d11ae6db0c97b508f7c90487e702b7f101a3af65812f2ba50eed0281001c029801e40100050d86010ef36ee9098602a6d7dde1aab9c301d88d91c7b0998f629d9fa0b8e8c13af7f993bbd8a71eefcbd3abbab90e8496e0888ef708b5dab9d1d5e102e79e939b9ccb01e0d2b3d3eaa701dde1c7dcaacf01ddc3a08180914af0e6c6ce8d49f5ed9ee3c52cf6f0ddc8bb14b684d989d50efcfaf4c2e906e7ac9dd8c7048ae7abb5910291ecfeae8f7cbd96c3c14ad7f3f5a718f2d1a78d18c9e194c50faf94fda9058fdca9e3058f82d9fd0389b7b2d501b2ead19b018392bbc73bce9b8923e2909f12de88c108c283ef058e82a901da80e301d9e2fd0186b7d92ce7f32c81d11af1c50c9cab08fb970489b902b8ef01a3f101ef0006029801f301001c029801dd0100050298010ef96eef098602a7ceb4c0f9cae901d8e495b894f2cd62c4e6eafdeea33b8fd7a6cbc2951efc838882fe8b0e89ea8fa4a28508b98cbcafae8302e8aee9baba8101e1acefe9b89501debaefacb78d01de9cbbb6d1934b8efacde8874a93cfe492af2d88fce1f1d114bea1b890df0f82fef5fb9b06ea8b92daf5048cb9f1d0930292dba391cd7cefa79fa34af5fdf99518fcd4d38718d3d485af0fb5ad9adb0591e4b3c905918abfd7038ad5ebdf01b3b2d3f10183c7a3f53be69bfb23f0c3fd12e5cea308c5baed059089db01dad8c901dabad70186edeb2cf9f92c81d11afcaf0ca1a108fee5048b8b02b9ed01a4b301ef00050298010ef902001c029801d50100060298018b6f81098602aab2b8dfe6fedb01dae9a18ac2ff8763bbbdcaccffc93bd6f1dffaffdf1fa1a9a689c9810e9ae49cf8dbaf08c3a2c4c8b6e902ebe0ec9892a301e3bca4aaa1df01e0c6e69cdcc701e0a88dd7c4994be9b6e3b5f54aecf7b49eed2dbfa0eeed9314d6f7d5a5fd0f958afaa4b106f2a7f1e1ff0491b1c4a1990295a691bc877e85d9b2c94bd09c84df199aded6f518f1acd7ed0fc7f5f2f10597fcd0fb0597a1f0e5038eb196fd01b58adbf30184e5dcff3cae9ed1249bdf9712fc9fc908cfdfe705969ff101dcdffb01dcc1e5018890a12db08b2c81d11b9ced0cb0830989cf04908102bce701a5f901ee00060298018b01001c029801bf01000608cf018d6f83098602aada80aaac84bd01db86a2b08f9cf163c8d5b8e481bf3bdee6bbd5cdd91fa5bbe2a6dfc70e9cd5acd7b78908c4b39ae7d49f02ec9188f7f1b501e3dab8b1bbd901e0e4c8e28bb101e0c5ec9489ef4bf3bdbb93f34af6edcbaebb2dc5a4f0a5c514d9d6caa8ab0f978ca5b79706f39cee8db90491f7dbd4ef0295caf387f17e96b4a6bf4bda9fb0d9199e8abaf318f4d2fdbb0fc9fdfcd70598d4d49d0597f9e883038ee5ffab01b5a2dce50184f7aab93cb69ef724a0c5e112fee1bf08d0f2910596f7d701dcfd9d01dcdf830188a2a72db68d2c81d11ba0bb0cb1d5098ae90490c702bd9101a68f65812e2ba50f8d01f5001c029301bd01000508c801ab02000f9d6f93098601dceeacdcf18bc164b294aa9c90ef3c9e8c99aabda91fc6cfc49093f70eabdeaacd94d908cdb8cce1bfcf02ef92eef5eac501e5cbd8eb8ba901e2d2dd8d828101e2b3dff8b79f4cc3f2f983e34bc69f84abab2df5c4fbe8d514efcdf2bb9b0fa796fecdc706fac4d0e9890496a996f29f0297f0ffe6c17f9c8bc5ef4caaba90a919b8e8dae3198f85aaab0fdabecb87059e94eead059db9a1f303928cc29b01b6e2e3f501868496893cf6a1a724c6fab11392f0ef08da84e1059cb68701dee7ad01dec8f30189b2d72de69d2c81d11bbdab12ccf30994b90494f702bfe101a7bf01ea00060293019d01001c029301aa0102000010a902000f9f6f95098601dd8bae82bda9ab64bfac98b392e53ca680f5858ba31fcae280adaabd0eadcfbaabf0b308cec9a380dd8502efc38bd5c9d701e5e9ecf2a5a301e2f0bfd2b0eb01e2d1beb4fcf54ccdf9d0e1e14bd0959bbaf92dfbc8fda18714f2ace7bdc90fa998a9e0ad06fbb9cd94c30496efaea5f5029895e1b2ab7face6b9e54cb4bdbca319bc94bee11992abcff90fdcc6d4ed059eecf1cf059e9199910392c1aac901b6fae4e7018695e3c33cfea1cd24cbe0fb1395b2e508db978b059d8ded01df84cf01dee6910189c4dd2dec9f2c81d11bc0f912ccf30995d30495bd02c08b01a7d501f000060291019f01001c029101a80100060abf01b56fab098601dfcabca083f1b965d0b2d4b0a7f73cfd84e5e9e4e11ff8ad96eea2bf0ec2abe7bde19108db80d7d8a0d702f3d5c7f2e09d01e8b5c9c1c2e101e5b7fbcdb3f901e598cdcefba74dbcc395ebcb4cbda999e6d32ebdf58d8dad5e0007029101bfa784af8f0785c0a4f2c1049cf3afdea7029baa92f4b90180e4ceb4f74da2e29fe119e0f68acb19b6d0edd30ff39fc0cf05a6b595c505a5d8b8db039786a6c340000602910187d7b7c13dd6a4ef2580c9a913b187f708e7e0d905a4d3cf01e1c6c501e1a7db018b8b9f2eaeb52c81d11be8d312eeb509a2f1049bbf02c3d901a9c765812d2ba50fb543001c0291018f0100060ab001bb6fb1098601e0a1c090e8caf765f7fa9ef5add93d94e2f8f9cecf2084e4cbc5e6910ec7ff96d9f49f08deb2dab5f8f902f4e69e91fdd301e99085d790cf01e691a39dc0b701e5f1e984cca94ddad79d85c54cdb8bdf95bd2ed08191b6c35e0007028c01c5ab85e7c107889f99f4ef049ec5f5f9a9029c98b7d7f7018196df90d94dc0eca3cf19eaf9b6c519c0c3debd0ff9b7de8105a8bd9fab05a7e09eb50398a4dfcd400007028c018c9fef3deea5e1258efd8713b8cdd908eb97d705a6db8101e29eab01e1ffb5018bc1b12ec0bb2c81d11bf3bd12eeb509a6bf049d9102c4d701aa8966a92d2ba50fbb42001c028c018901010000108102000fc36fb9098666acd9d7d1b5b13db4b5e7e486b72095aebcbac0a90ecfc3d5d4e38708e2f5b3b2eed102f6a79190fa9b01ea88d5f3f8b701e788adb2fbdf01e6e8e2f6e3814e82f1fbfdbd4d82e4bbd3f52ee89197988b600007028c01cdb0b2b2d9078bf38ba2d704a0ded3c881029dabbe879f0181d9cae0b14de8f9d3b719f8a8c6bd19cddcf4f51081d8859905ab9dacb305aabffbad0399f881850290979ee30188d2d5d73e8ea6f925a297af13c2d5b108efe0ff05a9ba9901e393b301e2f4ad018c89c92ed8c32c81d11c81f512eeb509aba7049fa902c5ff01aae166a92c2ba50fc30189001b028c011080020005028c01fb02000fc96fbf098666d4a1a296bb933dcc93faf3f0a520a1e5f19283fb0ed59784f0f69508e6a7b690c6f302f7b7e7b097d101eae39289c6a501e7e1d583889d01e7c1feacb4834ea1868397b74da0c78182df2efa9d9bc1a15a0007028501d3b4b3eb8b078ed280a58504a2b199e383029e99e2eadd01828bdbbc934e8783d7a51a82abf2b719d7cfe5df1087f0a2cb05ada5b69905acc7e187039b96ba8f40000702850187be853ea6a7eb25b0cb8d13ca9b9308f397fd05abc1cb01e3eb9901e3cc87018cbfdb2eeac92c81d11c8cdf12eeb509aef504a0fb02c6fd01aba366b72c2ba50fc942001c028501fa010200000ff702000fcd6fc309863ddbfdb2a98c9920aa8ae9ccb1870ed8f9a4aeadc908e8c8e2cf81df02f898a0efd5f501eb9fba97fa9901e89d9a8de5f101e7fdbba5bfaf4eb593b2d3b34db4b3afa1fb2f86a59eb285590007028201d7b78a90d70790bbf8fbf904a3bdc8caaf029ee3a682b10182ad91a3ff4e9b8aaf991a8983bab319de9cb0fb108c80b69705aed5bcdd05adf7cfc3039c808aeb400007028201aad8f93eb6a8b725ba98a113cf9eff08f5bcd105acf19701e4a5dd01e486c3018ce3e72ef6cd2c81d11c93fb12eeb509b1a904a28702c7d101abcf3b0006028201cd01001c028201f601020000000fcf6fc509863de3f28e83da9320ae9da5e9c7cd0edaeab48d89a308e9d9b8ee9f9502f8c8bdcfb58701ebbdce9f949301e8bafcd394db01e89b99e285854ebf9a8ab1b14dbea9c6b1c92f8ca99feab7560007028201d9b8b5a3bd0791b0f5a7b304a483dffe85029f8887ce9b0182bdec97f54ea58ddb931a8caf9eb119e1c2d6c9108e88bffd05afadbfff05aecfc6e1039cb4f399400007028201bca6b33ebea8dd25befeeb13d1e0f508f6cefb05adc8fd01e4c2ff01e4a3e1018cf5ed2efccf2c81d11c97c912eeb509b2c304a2cd02c7fb01abe53b0006028201cf01001c028201f3010006028201d36fc909863df3dbc5b8f68720b6c29ea3f4d90edeccd3cac0d708ebfae5acda8102f9a8f78ef3ab01ebf9f6adc88701e8f6c1ddf2af01e8d6d6db90b14ed3a7b9edad4dd295f4d0e52f98b1a2db9b4f000701f401ddbb8bc98907939aedfea704a5908ee5b1029fd1cae5ef0182dfa1ffe14eb994b3871a9386e6ad19e88fa1e5109298d3c905b0ddc6c305afffb59d039d9ec3f540000601f40189dfc1a73ecea9a925c8cbff13d6e4e108f8f3cf05aef8c901e4fdc301e4de9d018d99f92f88d32c81d11c9ee512eeb509b4f704a3d902c8cf01ac9166b72b2ba50fd343001c01f401ef01000501f4010fdb6fd109860ee69192c5afbf08f0bdbea9cfd902fae9ea8deff301ecf2c6caafef01e9edcbf3add701e9cdd0cda7894efbc298e5a54df9eed18f9d2fb0c1a8bce31f8ac3dae98d0fe5c0b894a10796eedfac8f04a7a8ecb48902a0e4d195970183a28dcfb94ee1a1e2ef1aa0b5f6a519f5a8b89d109ab8fae105b3bdd3cb05b2df9295039ef1e5ad0293dbf8db018aa5f78f3eeeaac125dbe6a713e0ecb908fdbcf705b1d7e101e5f2cb01e5d395018de2912fa0db2c81d11cad9d12eeb509b9df04a5f102c9f701ace966b7292ba50fdb0ed10ecf0eb70983038101e701a5694d372321150f0b07050301150fe7010101f100410101000100
      (by decide) ⟨937, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1847component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩,⟨1871,1,false⟩],1873,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1847component_01Block23 (.cons fangEightIntervalAt1847component_01Block22 (.cons fangEightIntervalAt1847component_01Block21 (.cons fangEightIntervalAt1847component_01Block20 (.cons fangEightIntervalAt1847component_01Block19 (.nil))))))
      30 2585 0xef36f85098602ab8bcee1acffd701dbaad3ade5a1f363d99aa0b9d59d3be8dcc6d5e6ab1faad586c5a9b50e9f83e0889ebb08c5e8d39ec5bd02eccdc6b4ecbf01e480a1b6f0ab01e189f3dafdb301ddc3a08180914c808b92a5b94b83a6c8ff912dcced8afcef14dd8ed6b8e10f99cf83d4a506f4afc7bdcb0492cfde8bad0295f980c2f37eabaee49d4be6e8efab19a2a2fab918f8e4cc910fccc994e50599c386f7058f82d9fd038fa89de101b5c0eacf01858db4cb3cc0a3c524a6c8c31381f59d08d2a9d30597e5e501dda1f701d9e2fd0186b7d92ce7f32cd5ed1af1c50c9cab08fb970489b902b8ef01a3f101f00006029b01f301001c029b01b901000504b301b302000ef96f8b098602ac8488cccabca501dc82fde2e9e7f96481adc498e9b73c80e88fa8bfa11fb7a4a0b3d7ff0ea4e1f7bab3d108c9a194bcd29702ede0b1bef0dd01e4dc8adb9da101e1e4c69dcab901de9cbbb6d1934c9ed8f3df8b4ba1c289ee932ddf9bdf85ed14e5bb93f7830f9fdecaaccf06f793dbfd810494a5b797e70296e8f8aaf97ede9fb6b74c85acbaa119acb9be8b1982eab5930fd2ed9e8f059bcf8a8505918abfd70390c9868301b689f78d0185c382813cd8d2af24b597e91389c9b708d5e7990599f18f01ddfb8501dabad70186edeb2cf9f92cd5ed1afcaf0ca1a108fee5048b8b02b9ed01a4b301f200050298010ef902001c029801b20100060ef1018b6f9d098602aeedb68ea2f28f01de8bfd81f7ba8b64f9e7afb6a6853cc98ae9a0ca831fdd91edfee3dd0eb5fcbdd0f39308d3cad896f8a502f198f2dcfdb701e6efc6c8a48301e3f4bde5b1cb01e0a88dd7c4994cfac2988c814bfc94ccbb992e96a7dba0e714fec0ccb1e90fb28d9eb5cd06ffc099bba30499a6c2bd950299b8dfe38b7ff6f1ad854ce0f79b8319cafd898119a0fbf0990fe5d9ba8d05a1f393af0597a1f0e50394abbee901b7e59cc70186e3eaa33da1deed24e185db13a0c68508e09feb05a0938d01e086af01dcc1e5018890a12db08b2cd5ed1b9ced0cb0830989cf04908102bce701a5f965812e2ba50f8b01f5001c0294019d01010000109b02000f8d6f9f098601dea9b5e8f8fc8d658798bbabace33cd18ed6e6e7d51fe1aca1a3c8cb0eb7f19ae1cfc508d4ddc3a0fcc302f1c9ebe0a9c101e78e94a9ddd501e492d9a6a0cd01e0c5ec9489ef4d84dc8df4c74c869de28aef2e9cb7a1f9911581a4e0f19f0fb492b5fddb0780b6f5d0b50499ede096d30299de87db8d018087ec9de34ceb8dded519ceaf9fc719a4a8bdef0fe7e5bd9b05a2ccbf890597f9e8830394e18c9f01af000602940186f5d9b53da9eebb24e5f5bd13a38ce308e1b4ad05a0ec9b01e0a48901dcdf830188a2a72db68d2cd5ed1ba0bb0cb1d5098ae90490c702bd9101a68f65812d2ba50f8d43001c0294019a0100050294018902000f9d6faf098601e094fca1858c9d65f2a19ad3e2d33d91adc398d4e52082ffbbc9efbb0ec79783e7b2d508ddf49bf19eb302f4d1b3fb8a9101e98382b5aae501e684b5ad98dd01e2b3dff8b79f4dd6abbcb8f74cd6e78f889f2ecdb3d7bbe11597c684eccf0fc4bbf2becb0787ecd6f9c5049ea7cde2c3029c88c79b9d01818fc3a3d34dbcc1fbe519e9c0d3f719bf8dab9f0ff8c5d68b05a8979cd9059db9a1f303988df7cf01a9000702940184d2c53deaebab258cf3cd13b7c2d308ead8bd05a6b58b01e291d901dec8f30189b2d72de69d2cd5ed1bbdab12ccf30994b90494f702bfe101a7bf3b00060294019d01001c0294018801020000108702000f9f6fb1098601e0b2b58886ce9f65ffd2a6c8e9b13d99b1b0def2b7208799eeeed4a90ec98be0f88f8708df8786fba2d102f582acfeb69b01e9a1d096e4b701e6a2d0ee87df01e2d1beb4fcf54de0c5b2a1bd4ce0f0a4d7f52ed3c39e948b159aaa99ac850fc6c18a86d90788e3b38ed7049eeeebbc81029cadef939f0181a0be94b14dc6d8bfb719ecf2eabd19c2b9f8f50ffad1d99905a8f0c8b3059e9199910398c3c585028ff284fd018896c1d73df2faf92591e3af13ba89b108ebecff05a78e9901e2afb301dee6910189c4dd2dec9f2cd5ed1bc0f912ccf30995d30495bd02c08b01a7d566a92d2ba50f9f01f8001b028c011086020005028c01ef02000fb56fc709866792eea9d0b3bb3df1dbe5e3b8bd20b5bca383a9e30ede8fe1b087ad08ebd6a0e9d19b02f99ce0a39b8901ebf2a7c6debd01e8eeffb7ccf501e598cdcefba74ed0e2c29fbf4dcfd592c4a72f96eea7dfd95a0007028c01dcfa8d9ff30792fda8f79d04a4feb294ab029fc8a6bbb50182db85ecbb4eb6d0a7bd1a929ae2bf19e7a4cfa71091d5fbb305b0c7a99105a5d8b8db039d9198d7400006028c0189db889d3ecca6d325c7b0e513d693bb08f8ced505aee2b301e4f69101e1a7db018b8b9f2eaeb52cd5ed1be8d312ebeb09a2f1049bbf02c3d901a9c73c0006028c01b501001c028c01ee010005028c01e902000fbb6fcd098667bb81cdafc7d53e89e7aeb691b320c28bbcf1d8ad0ee3edf8e29cc308ef8ee287ddf502faafcbad9fa701ecce90eb8bb301e9c9d1fa99fb01e5f1e984cca94eefb0a3d9914dedf0d3b3a92fa99cfbe8d75a0007028501e389d3f89d0795e1bdb6d304a6d48ba0e502a0b89ea3bb01838df6bed54ed593f2b31a9cb1a69119f1aab8a91097fa84dd05b2d3ac9f05a7e09eb5039eb280f940000702850190d5d33ee4d5bd25d6808b13dde7d508fc8c9b05b0eddd01e5cf9f01e1ffb5018bc1b12ec0bb2cd5ed1bf3bd12ebeb09a6bf049d9102c4d701aa8966a92c2ba50fbb42001c028501e8010200000fe102000fc36fd509863ea9f6e4cf87fb20d2f58a84ebe50eebc0eda58e8b08f3da8eafeeed02fbf3afbacfcf01edc8c7f0f1fb01eac2bffdd68301e6e8e2f6e3814f9897fafba94e9695a9f2812fc1db96c9ff59000701fb01eb9eb298d50799bcae8b9b04a8f18286dd02a1cdbe83c30183d1e281cd4efdee80fb1aa9fa80a919fedcef8110a0aa919505b5b8db8705aabffbad03a088b6d10294a087f7018ad8929b3f8593f525e9bf9313e882cd0980dea305b3d29501e6c68701e2f4ad018c89c92ed8c32cd5ed1c81f512ebeb09aba7049fa902c5ff01aae166a92b2ba50fc30189001c01fb01e001020000000fc96fdb098620dfc4a3f39aaf0ef19f84d7a3a108f792cfcdfbc702fd869ac4d3ed01eea4b1959ef101eb9d92c0a38901e7c1feacb4834fb6e5dcb4fb4eb4b0eae1832fd489ead2fd1fc680d3f4b90ff1adf8f0ff079ca0c2cad104aac6db939702a2bdb5ebc9018484d2d3e74f9cb1cbf11ab490c3fb1a88e2d88310a6ce9abf05b7c4de9505acc7e18703a1a99ef30297ebc48f018b8ddfd13f9dc2df25f88eb913efd6e709849be905b5ddbf01e79f9501e3cc87018cbfdb2eeac92cd5ed1c8cdf12ebeb09aef504a0fb02c6fd01aba366a92a2ba50fc90eed0ecf0eb70983038101e701a5694d372321150f0b07050301150fd9010100000fd5020e0102032015040609187c630109081010050fd3021b0501012020111315020203201b0202120a020414050402af00390101000100
      (by decide) ⟨936, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1847component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩],1869,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1847component_01Block24 (.cons fangEightIntervalAt1847component_01Block17 (.cons fangEightIntervalAt1847component_01Block11 (.cons fangEightIntervalAt1847component_01Block10 (.cons fangEightIntervalAt1847component_01Block9 (.cons fangEightIntervalAt1847component_01Block8 (.cons fangEightIntervalAt1847component_01Block7 (.nil))))))))
      28 2026 0xef96f97098602adf8e9b9dc89b901ddb6bca1e5d3dd64d2f8bdf483933cb1e1f1f8e8a51fd0f6a9b38bfb0eb0b5e4a2ee9508d0a0a2c88ef302f08ae0edafd101e696d59ebea501e2bfe1fefca701def7d79883814cdcf1dfbfb74bbff5ffd48d2e84c49fd9a114f6b6a5d78f0fac96dff38b06fce7b79d850497d7d4ab830298ccb2a2dd7fc5d184934cc3b0cfa519c1909ab7198cf8ad8d0fd996b191059ddce5db0593989bad0391eaf09d01b6d3bed30185f8fadf3cf194f124c3f2f71391a3e908d9a7c7059bfe9101ded4db01db94ad0186edeb2cf9f92ce7f31afcaf0ca1a108fee5048b8b02b9ed01a4b365812e2ba50ef901f7001c029401a301010000108f02000f8b6fa9098601dfc193d79686b765cc94cac49a993cfabfc6a8f68f1ff782e7f0eed10ec1deaf9c83df08dad29caab5b902f3c689b8e79301e8abf1e7b88f01e4d0c7b4fad501e18497a78da34db9a5f7e8854c9aed91d3c72ebbfd94d883158fd095858d0fbed4b1c88107859adcacaf049cdceacde9029b9eabd3b70180df9fbd994d9fc68b8f19dfecd98519ab95fec70fec8a9bd305a483b3f10599b291a70395ceebf701b8afbcd901879aa3fd3dbabef324eff2c513a8a9db08e3e4b505a2a2d301e0e0f101dd9ca7018890a12db08b2ce7f31b9ced0cb0830989cf04908102bce701a5f901f100060294018b01001c0294018e01020000108d02000f8d6fab098601dfdee4c0d4a8c165d9d0cbf7e3ef3d82c9faaea2a91ffba0d2b0cef70ec3d4d3fee9d908dbe5ff98f2cf02f3f7aab2fbc501e8cad8c4f0a901e4eeef90a59301e1a281fe8eb54dc3c896fae34ca4fab08cb12ec291dac9d51592b6cc8a9b0fc0db9e98c707869299ae89049da4c2b59f029bc3f283c10180f0a898ef4da9e4f5a919e3a1d1e319aec3f9b10fee978b8505a4dd83d7059a8aacd1039684cf8101af000602940187ac9aab3dc2d1e524f4e4a313aaf1bd08e4f9b305a2fc8501e0fed701ddb9d10188a2a72db68d2ce7f31ba0bb0cb1d5098ae90490c702bd9101a68f3c00060294018d01001b029401108c020005029401fb02000f9d6fbb098601e1cbeb8cc6b99166c5b0d794b19f3dc39d9ad983f9209d8fa6aed1a70ed386fa9599a908e584968cdbff02f781b2849ed501eac18eb0b1f901e6e1aceaf98301e390d7b697c54e95da9090d34cf5e4a3d3812ef3b689d6e515a8ea84b38b0fd192839cf7078dce81bbd904a1e280f0cf029df0a584910181f8edf69f4dfbdbc6f919fec997d319c9b3d0810ffefe869505aaaa8287059fcc87a10399b2e7d101a90007029401bbcd9b3e83e8f5259bf29313bfafcd08eea1a305a8c79501e2ed8701dfa4a10189b2d72de69d2ce7f31bbdab12ccf30994b90494f702bfe101a7bf3b00060294019d01001c029401fa010005029401f902000f9f6fbd098601e1e9bbf684db9b66d2ecd8c7faf53dcba7cedeb09320a1ad90eeb1cd0ed4fd9ef7ffa308e697f8fb999502f7b2d2feb38701eadff58dea9301e6ffd4c6a3c101e3aec28d98d74e9ffcafa3b14cfff1c28beb2ef9cacfc8b715abd0bbb8990fd398efedbd078ec5bebdb304a2a9d8d885029e95ebb49b018289f6d1f54e85fab1931a81fe90b119cce1caeb10818af5c705ab83d1ed05a0a4a2cb0399e8cadb0290e1d2af0188cdc3c93e8bfbe725a0e3f113c1f7af08efb6a105a9a0c701e38aed01dfc1cb0189c4dd2dec9f2ce7f31bc0f912ccf30995d30495bd02c08b01a7d565812d2ba50f9f01f2001c028c01f8010005028c01e102000fb56fd3098667e780e7ffa5a73ea49a8b9996b120cff5a4abd4ef0eea92b3b6e0e108f2f1b8baba8702fbd0bdbe93ad01edb2df91d4b101e9cd89b2f6eb01e5f6d7caa59d4f90f585f1bb4def8390fcf92fbdacd0aabd5a0007028501e9e49ae3bf0798e7ddd09104a8be9ec9d702a1b2f1c5890183c5d6c2a74ef6cdc1b11aa7c4c0bb19f1db91f9109898beed05b2ddbfcf05a7eecf99039eb88cc940000702850192d9c33ee5cbcd25d6c6fb13de8ce508fc9d8b05b0f7ed01e5d2cf01e28499018b8b9f2eaeb52ce7f31be8d312f3c909a2f1049bbf02c3d901a9c765812c2ba50fb542001c028501e0010005028501db02000fbb6fd909863ebcb9a7a99aff20dccee3eaf5e10eeff5a1df92cf08f6ace185f1c902fce4a0acd0c301ee8f93a9fcff01eaa880c4f6a501e6d097cfa8d34fafdbe3a9d54e8daaeca7b72fcfeaa1ffb353000701fe01eff8e0d591079bce94d59f04aa95a5fff902a2a3c4d5a70183f8f0d5a94f95a9ffff1ab1e3aad519fbe582b7109ebf8d8305b4eaaf8105a9f7a197039fd9b5e740000601fe018ac8bccd3efe84a325e59c9513e5e48b08ffdc8505b3848301e6ac8101e2dc97018bc1b12ec0bb2ce7f31bf3bd12f3c909a6bf049d9102c4d701aa8966d32b2ba50fbb43001c01fe01da010200000fd302000fc36fe1098620edc68de9f6f90ef7ceb4eaaab708fafbecbfe6a102fea9a495a28b01ef8aae9fdde701eba19fb2a09d01e7c7c2abad9b4fd8e4dff4cd4eb5dfe68adf2fe8bcb9c5fb1fdfdede929d0ff8949397a9079fac88dc8704acb4859dd102a3b9de95cf0184bd93c4814fbea5a8e71abfb78dcd1a899ceddf10a6f2cacb05b7d0ee9905acd88ebf03a1b0c28f02958fd5a9018b9096853f9ecfeb25f8e38d13f083930984affd05b5e9cb01e7a39901e3d1bf018c89c92ed8c32ce7f31c81f512f3c909aba7049fa902c5ff01aae166d32a2ba50fc30ef30ed50eb70983038101e701a5694d372321150f0b07050301150fd20102028100350101000100
      (by decide) ⟨934, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1847component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1847,1,true⟩],1869,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightIntervalAt1847component_01Block25

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  change rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1847, 1, true)] 1869 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangEightIntervalAt1847component_01_closed
