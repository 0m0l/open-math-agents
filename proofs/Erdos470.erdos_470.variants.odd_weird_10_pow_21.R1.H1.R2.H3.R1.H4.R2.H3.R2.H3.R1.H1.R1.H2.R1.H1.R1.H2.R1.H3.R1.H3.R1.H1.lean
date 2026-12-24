import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
  private theorem fangNineOnceNoAnchor1component_04Block0 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 182 0x10400810403040308000403080006c907a601ab01d16201f3060000000305c64c5401cf01a55102ff0c050a000000039802c301962c2d2c03c005a001d8010a00000004c404d101a91c019c02f80a06605c04010c00000001a704d803dc7a04ff0104801908000000070c8504d001ac3001b70c7400051101018a03cb038a2702aa01ff4001080e000c0101113001010800810005000c1a01070100051a0105040104030903000b0f01010600810400150101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block1 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 361 0x19101da018403f651481e700c000724019a2404b74c01d601870199010c00052301f60e0493019c02927f12018e02010e0005018a01a801d430492b02ad0f03b10800000001da02b133440707f13a08041b0005320105915701d428028601f010010800000f0012029101b8711e08a93d01a82502f3180c00054b0102fe6f039201a301c403e53005890800000006b801e402f804993c03be24010800000002bc70018602cf07b902827901d723020a00000001f2029804fb01d902b23004ac0c0846000f01a60132018104f305ef2903872d02190d000513012701ed03eb01a904bc4a02e806420e000577017602c0019c0385028602b40c0190781878190c0000006c7503ea2405af08083e424030018010010e28000d4c0104f003c63202a501a0019002c002c848250a00000007bc01d727347f03e402d64859375a0c06010e280007170102f73808c70902ce01921201f909010a0011001014010107008104000f0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block2 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],67,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 201 0x103008104030907000a01cb0105008103000e01d3015d040100001c2502db03ad280b028548601100054501502102d40203df08601c341050110c00000001e5261701c901a802fd2701fc457c0a0000004201ec7f05a604861101010800000002ed140484685702c3500e02010a00000005a5028101a81a0442180c019c144c18483024090301125c000701011444012b01e401d0029008d401cc019018245448190c1300091d0101060200051001050401040309000108008108001301010004034f040100000800
      (by decide) ⟨33, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block3 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block0 (.cons fangNineOnceNoAnchor1component_04Block1 (.cons fangNineOnceNoAnchor1component_04Block2 (.nil))))
      17 168 0xa01b7014f04d7784a1f01a74c542e030a0d001353014902cc01bd3777070102a80190010a0f00052e0103ff4e03c3018707d26002a22402c4010a0000000b8901e76c0504956e01bb018a080000000104270006100108060101080081040006130101070081000006000736010a0101092c014302039a66517010533c018c0194010a05020000040301040081040304030900040309000000260006080104030200050101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block4 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 272 0x68e01996201b50802e830182a69450f0005018301059603b5029003f0054802d706ed0800000007bc01bc04815b049e4702c101b010012200051501d301de7501d301f903ef6c01fc029a070a11000901b0010a019c010801860109010005019601087101570200000403560402000002bf02ed01837805e601fd0c02e70102940c1d0005240101895807b807d50492480574080000000304a90488340209d00c03b0485c341f0005170103fe07a201eb01c304fc0c3102db6c018010010c00000007aa135706f80803c40401082300090101070a01070100060a010403020011080108008100000000010600810403090e000a0101004b0202f5039f10084e1a1e221010011f3f020e050200001800
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block5 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 88 0x8c901b70a049224300c0c01d801903020407807121016000957010106008104000e29010a130106310153040103000808010806010108008104000501010b1a0101040081000000070005040104030903000a0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block6 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 311 0x1000802c301c302e102ab02d44203bf02c501fb0c010a11000c01010504010403090003814b06f001a6038e03831801e46c4801ca0e11120101100000000101b508b203860195039d04af02883c2f00051101410306db069009f37e3e340c0c00053e0102aa02ae078b019502ba591002f0185a66010c1300050a01082a0104030200081c0102d904b702980af003b02301ae0106010a110015019d0153010005019d0152040200002901b1028101d25e02b9180c0b120005100101e27e780191373808704f020a0000001b5502d91730180c6c220e187601020e0000001f4f0297018e02f502953612028d130190010c36000d3c017301907303c13701d8088101d702c55a12010c00000004fd04e104991f05c203d90d01082400070b010108008104000d01010049020000040348040200000c00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block7 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],77,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 262 0x10100817902019b03e4079201c15401f6029e01cf091600062201010802000c01cf017702760aac632769080193029b02010a0502000002cd0195019304bb03a301aa3a01b1273b019d010c00000002a40487088c3d01a70190301848142c4e02010e00000004f603f41302ee04fd0a076a0850000511012305d406db02a65a7d3b0602010a0e000512010a0101083d017104010000000002e04f1902ed04c04e0c019060184830181701011000000001b503aa02e6038403c403a22401082e000916010c1a0100000003000d2401090e01061c010504010403090001070600050e01070100060e01010600810000010800810a00110101005f02000004035e040200000c00
      (by decide) ⟨38, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block8 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block7 (.nil))
      12 327 0x2011038401c93d0502a75103a803a018100005520101e7069001946102bf587b45180d0006019b01c101cf02d2028d019603c201d247010f0005018601049901fc0132048e0280684903af02a10a0000002002c7028801eb059901f8080201fe01ff012600056f0104030000000002bc02fb03b209f6019b0e180108000016000e01c0010501000608010107008104000e01be015901000501c00158040200006801a1028e6703fa01d80103ab04011400052701c6049302a7494803af0c02162202010c000000028b02fb42491701e702d41c1801c12200052c018603ac018903d324039e01be2d0d000c45015703c96d264001c61202e22a01fd0a00000001830ac26c2101b501f5019002dc12010a23000a1b01d601ff038607c803ad752302080d000d1a010106008100050005040104030903000c0101004d02000004034c040200000c00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block9 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block5 (.cons fangNineOnceNoAnchor1component_04Block4 (.nil)))
      16 151 0x4030104008100000403040308000403080001db01d25002ac018102ac068d01d76c02a024010c0000001109d502ce680808019c039418019078190c0000003a069b018c01d76c048f0f02c26c4d00052a0103a401a704c103db072d02e401c4482402a0250c0000000284018055099a02a002d4701c60010a27000d310104030200060801101601080601010800810400150101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block10 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 84 0x40301040081040304030800040308001f018301f202ad02b502e96020070a0a0021000612010e160101080081000500121a0105040104030903000b0f0101060081040012010106080104030200050101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block11 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 190 0x4030403010606000801b8016302570b019207b103bd02a30802b0018001d404010c0561020300000101008104030923000a01a2010f68015d0401000075029302f403ec13039d282360059124010c0000002e06e603be01ca210401b501d601c3160a00000006c84b02f93002d02a06e63001c0010a00000001b507a201b301bd02cf01ab04a512019003b0241b09010e59000b01010a240101030081010800810800050101091601010600810005000504010403090300080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block12 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 351 0x1b07b407c90505da5c01ae01b60505f50a00000005e802a602c202a13e03fe4a03f801d8012500051501be0694019a02fc06bf5003ae3202b40f000501dd0102f6049805dd07924b05961f2838010a10000b02a401059750058106ed02c202c4038d01f80302c512000645010a0281016d026d06c201873101a303ac0802e81e01fa08010c056b020de271091d06048c104701010a050400001e0ca704fe330e76543015043500066701090003a002db1203ab04fc02ad7760113730190c000000038703e7019d01e7039508c5110e0226000527011802019d0d96038c04f438019030190a0000006607af01e902f301ae019003ba320c2200053b01038d099e05bf0802f801a8010122050a100005410109450107010008390106c45f06c801a304b101e402e83018010a00000007c10298019436028f07a404b901e30c030a26000928010c10010103008101080081080011010100040367040100000800
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block13 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block12 (.nil))
      13 193 0x4e401ca01cc4a0503cc18010800000002a41107b40c5a01c6015f30010a0000001a05896b01c902b4110600000071028704ff059d0c4b1502a060610a3d000c01010516010b01890106008103000501810107008104030906000601010f5f015704010000102e01f51e02b8048806001000105901184757058e04c01f01c53002fd01873018019001910e0000007d2501db029809b9120302d301d848246c36019f03011030000c01010504010403090300070601010800810400110101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block14 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 179 0x1924a02e103b0019441030180100a3e10000514010401bb0704b903b001906842042a480f000535016004cf01de0202821c2011080000005604a701d802b6102a0e03b1080000000286019c01e03c34038b06028e18018f01300005140102837501f402bb2850040284452b10010c00120012520101c001fb08d801ff02e62d1d01080e00052301018816296f11b304e0014101010a000000010413000d180105040104030900010600810800110101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block15 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 410 0x106008173020593038e01df02b905fc0193420708057102090189058202a125038b018c02a508056d0201ce01ae0294058704c603ae04010805060000515803864b03f701d404aa0c0c01b403d04e000513016905f403a80801905d0320112f5c050c00000005fc02b301a602920d01ab6402941001c1240005029901b302c003e5029301df029f7e0c039801e40c1200054901267802bd04f604ad01c001e460018a070a0000000b03ed01a905e902b6377902d040010a24000f01e90102e82501934804d304a701411f03b001d8110005590106c7693c01dc01d202810803b90800000002a206ee02a40202d8201001bc041f0005019401039703b102e1018c251b0c01d801d801d90a1200070101057f01bb1b01837308ff0197038903f8019001c0181200052a01018f02d304814801de08bc4806b923050a00000009e3435e6101eb04e902ac02881801b16f010c27000944012a06a109b901c22008083801880190200907605c030101120000007304d206f102d003ec0c019703d918010a2c000b08010108008104000f01010004036b040100000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block16 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 277 0x1ce03eb03e202cb02c51802d2029e01fc4824010c000000059a01ce7603ba0183044002c6049e050a00000001a106a531018a02bc01d3650c049c48019001b424010e43000d1d0103a202d54f062f01840fd40399080e00090c011201c00104035504010000087e02aa01d7471918106d2b2a361848302e01021200000002cc4b090a02fb3210038816030a000000394101dc02a65703940401080000003601d9630903ae01fc3c6018190a000000028c03d22a0c1901d7160243660a5e000d5c01059105c42901bb602803d902e00800000004f64702e80d02df03c0019c3a36010a000000049d0d01900601e4028101d836241202c401d836366c65075a0f020101164200090d010108008104000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block17 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block11 (.cons fangNineOnceNoAnchor1component_04Block13 (.nil)))
      16 173 0x1803d5500584042a01b3018b480d0005230103db4b019d029b0203f901d603080000005d05b903aa03853502833642181e000576010c5503e904ae4e03e402b44908000000082601a305ff01fe7a0205081c00051801060a01010802000612010a52010106020007120105040104030903000546010c0101092601a609e701bb028c4c02f56c6c60010a0f000b2501590201030007010105040104030800020400810403090b00120101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block18 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block17 (.cons fangNineOnceNoAnchor1component_04Block14 (.cons fangNineOnceNoAnchor1component_04Block16 (.cons fangNineOnceNoAnchor1component_04Block15 (.nil)))))
      15 193 0x51e019e028c058904c86f02fc03ef276c070a0000000014000710010b0e01070081000400050401050801060081040309060017019e015b02000004035a04020000000008170101eb02b7796401bc041900051201039f01ea03ac4826663c01c4240d00053b0102932c6604c1018504029f02080000000d04f8038001e204af02a92d6d081e000b3e0104c40a01bd081d01eb0c0802a4010a000000019e06871501e0048a1501cf0902c46c01d8010c2600090d01010800810400130101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block19 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 238 0x613011204d403a601c907b75d0701080d000a010105040104030900039c13069901a602a11d02ca3118120005390140028d52029d03af03d4019025080000007305e4039704af044f1201d801b41f0501d90c00000003d1089d0a01b87a46028f650c0135000c30011802ad4005aa03fb343101e401d6030a000000040301fd2b08e16b02f8018801802c371e0a25000f68014b01fa05a605aa221a038f110800000005d52102b001a30c8b01fc714c1b010a200007130102aa01d004b46b018403bd060c0009260101d701a104a50205e806ce1201ea6c484a018e22030e000000010800811d00110101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block20 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],71,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block19 (.nil))
      13 332 0x4901e401900a9d724c6603db390f0a000000700291049c163439019f02e8301001984830604601010112000000660c1604b8038f02c303d503b001d8010a3e000d45012d02fa026604e2019601d805890800000002bf04a1028101a501f105e36c01d602010a00000002d50ac13704ca4c6771010832000501c60105019e0108008103000a01a7016d022101da01c201870401c0186d02ab190a056b0202b903d50380170a01ef0e5246030a050400000000672b000501ac01660402000003f035334b0e018c040194181860130005210101ea7b09346a03de306108000000127604af038006019d2e053e1206010c00000002c602a803890f27642c019108000000019a3e01ad018b01ca01dc0401083f000a1a01a602c6048701cf02b801c7060c000c01010710010a0e010107008100050005040104030903000e01010057020000040356040200000c00
      (by decide) ⟨35, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block21 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 270 0x2d8103e01a507c00c0c01901e42184848190e0000005302cf048b05ad5804870297492300056301b802f4029e01b16704c101c001ec642e021100050182013903f42c02807203b0019024121201d84947246c484502010119000c019001019a01c801c65203c425019c03b0019002a10a00000001ed02aa1f02ac06e404f022030824000a01970105040104030903000d4f017f0201000006ca018101eb353e5102890c02944860010c000000080bc6085558411a3e42010a00000003cf030b807b5801c860180c019c601818305402040302021442000d3d01058801b202d4520ba0546c01080d0009230110a8260f6f0d0c01c009019f1301ad1206010e000000010800811a000f0101000100
      (by decide) ⟨60, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block22 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 211 0x4030403010400810800091401a7040100000403040309000b5e01a50401000001b401e502bc08ee3d019e01d306b72b1500052901071402a005068201bd03b3068001b03838610c0000001e03e92d01d209d33a01c003ee52010a26000508010a6301010700810400060101056e01a3040100001b640af001cf01ca01b102c0018f18140005140101ab03860787019301c102ef0b0104010a1100071f01480b05f30ae301a5773002b801d830180190018a040102101800070a01040309030012010100019b0200000403019a040200000e00
      (by decide) ⟨60, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block23 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 188 0x10802000c01ba0177025004a226019503aa0801d801903018150231018c040110057102030000240707ba01ca6c78019d236001910a0000000e01f00495058b03a61008010800000001e809f2080502b40301c44f51610a50000512010501010d3d016f0401000009963c1302b130242410050a2901910c15000b1b0108bb2a02e101b903ba5801df4b24250a10000701010c180108060101070081000006000b0e0106008100040005040104030900010800810800130101000100
      (by decide) ⟨46, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block24 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],71,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block20 (.nil))
      11 225 0x2f4c353904dc0391090903b001a72e040c150008010105040104030900076b08de01ff02fa4e03f65602c4120005120104a52d019206b81509c2153006010e000659010c01a2015302000004035204020000325001a30199310404018e622f0119000548017a01b9202d01a92f550c08000000351902a802c5361230010800000001f001903325181e1206029d040a2a000b4e01180e01de65019d280401941848300e0005130101e803693802b12b021b02a04848010c0000000e02e201a12a6a6c120c3f5748242401910e2500070b010208008104000b0101000100
      (by decide) ⟨35, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block25 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 143 0x6140101e6019d038002e87f01885f02080e001348015d038605a2294302d901c96d0800000005ba5503b93901a00303e213080000000207008124000b18011001010504010403090001ea058c06d902038d6b029f25712f02010c000000010800811d00061b014501fc01ea09c26c240f3c01c94201a26c02f9020e15001601010061020000040360040200000c00
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block26 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 431 0xc03a04005877f4932264805430d00051201656802a203fc44453878185f0c000602ee017f02ca470c04c44a48250e02b5480e000502db01395402c2392603e224180c01904824454b1e0302021216000b6d01066f01e706fd182c70482424018e030c00000003ac04b92808243c30181206302808220005180104fa029704c36101b22f095101ea6c3601a26c010e00000016068b01d801fd02b701cc5e32300190052c0c00000006aa1801fc02d8601801a839000501c20112028b016d020a04a3019b4d28086030180870010c056b023a01bb02cb04051c018b482c0202010c050400005d01da01b001b6076f5d0433000601b801090022063403f50186019c304b13030a00000001952a038e4701bd626002a10800000002b403685a6b05d84c0c0c30601860190e0000000802d435019c01982801b0114300065801056f01e104cc01e00c4b143401a27e01910a0f000b63010f3e04a603a00d01fc300a00052801254e08d512090101cd012401b301010c100007150102a604d302a401e50201dc6001080e00092401078201db039a01a9415401844908000000040300000000010600811b00110101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block27 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block26 (.nil))
      13 234 0x40304030400063e010403090002933206b8068a01b8018702912401d6030a16000601010823010801a8018901000508010188040200050005040108019b0107018901870201982001c405df018c02f4331302010a05018302207b04ed03ab4c5b70019d48010a0504000003a00102f501b7722002900e02010a000000184004eb0294019c315a2901e4190a0000004f4001c302b8380801f0047c110a5a00054d01062201450203a002c508605d5201110a00000001b908b00c306e02821607081c000601010908010107008104030907000d0101080b017f0401030005010100040367040100000800
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block28 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨43,1,true⟩,⟨47,1,true⟩,⟨53,1,false⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 124 0x82e0101a00c8801c1260562540d080c00066c01be04b1018703e502bf04cc5f03c916030a1100070a010757010d5301040301a50401000002eb04b7226703633003b1080000000391093b02ab03f97d010308230007230106ab01d31b01c8019101ec1b1602010a1000050c010107008104030907000c0101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block29 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],157,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block28 (.nil))
      12 251 0x4030080040007028b01b704010000040304030900056101b50100066101b404020000019a1d09806501cb0a068b3d12070a00000005b477018a018302b74a01a601901818605f01010e2c00071e0102b8337802038a0104e301f00c0d00050190010e019801074101ab0100060801aa040200063901f105915c04a03d03d31878540d0a00000004dd1a02eb02a207cb02f6038b010820000b6101064e0101b3020300055401b20402000002f90781018c02f601b30190246c4824210201010e001b0006200105cc01d506d03004df024e2424010a000000010800810000040300000403091f000b0101060c01040301a704010600050101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block30 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 385 0x40301de03a002b504f80c03ec028d5f03bc010a14000502a1010f7f01990100067f01980402000003c00b08e202c543019202485101f324010c0000000398058701d701d830185801c83801a03001981078160101011200000002c34903bd02e64802b801c03b0d1860417d01014b000b02a40103fb01803e0cb42526456c66070d0005320108008103000601a401075401970100065401960402000008049e01da6f0286018102ae058101df490a00000001041c0006700105bc02987c01ac01d83020029801d83019018f01840a010218000b01b701083e018d0200000403018c040200004a671d09fb01e4362412019801ac01d83601a201d60102100000000297363b0cc52a019a02b82423020a00000039000508010301000608010107008104000a5c01770205060503cd01e70801f0186b0a1b190c05020000018d018f01a902c62d028434147a030a00000034662603d3780c0c0190601818303027093a00051601245d03a034246010080188601050380602011013000e0101000100
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block31 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block30 (.cons fangNineOnceNoAnchor1component_04Block29 (.nil)))
      16 180 0x40304030104008108000b6401f5010006640103d63f02aa019d01b802b008bf04a802a0190a0000007301915207b30b8c01b4741802a0010a00000029000508010400810300057201f10100067201f0040203000620010403000004030600114301eb0401000004030403090001f1019a02ff05df02be01c201ee1202a603c713010c2100091801090100130101050f01d9040100000000019d0900050e01019c04020000000071020000040370040200001300
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block32 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block18 (.cons fangNineOnceNoAnchor1component_04Block24 (.cons fangNineOnceNoAnchor1component_04Block23 (.cons fangNineOnceNoAnchor1component_04Block22 (.cons fangNineOnceNoAnchor1component_04Block21 (.nil))))))
      18 197 0x4030403040005700189027502b1028d04e002dc5301d801d801903c0c010c0501830203000005af7d5c028c03aa59019801b365090a00000005f3530d14059f7005cd040800000002920f03f902d001a701c00380553b250b010c5200080101050401040309000005000b5f010181026d01d25701f704d902b8781908057f02031400061c01790100050d01780100060d015d02000004035c040200000b000615014704010300060e010080040300800000000004030403080004030813000a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block33 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block10 (.cons fangNineOnceNoAnchor1component_04Block9 (.cons fangNineOnceNoAnchor1component_04Block8 (.cons fangNineOnceNoAnchor1component_04Block6 (.nil)))))
      19 172 0x40300000000040304030900040309003a19059002f905d41b0c030800000003b005e50c01a90501963f01e124010a000000039d575c01a117676005950800004000086801830301940193018d06d702a902de0c03db01a21300054b010607db03de03d14101c06002a1080e000f45013b4201af048d03c2038a01b6241204d202c4370c0000002306d402c502bd20029203d42401a25a01ea010c2b00070b01010800810400210101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block34 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨53,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 102 0x53c010604010309000406df7b069a03ec01a94003a018480190010c0000001706e707c303c801f901877802d002a0246c01d90c0000000104008135000b1401070081040309000000000a00091a010106008104000501010504010403080300080101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block35 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 186 0x4030403040008390165021908e54c01d901fa0801ed050805610203000008db05a1018702a17b01d5038e2301010a2600072b010523010601000a018e0155020294252f02e502ae641703b90805530203000015000c6b0116049805d501fb019d031548781503010c110006140104008104030906000d480101fd0a01b304ca712d02d019080d00072e0102e7460588270503846c4818019c486c48240c01c00a010101140000000107008100000108008127000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block36 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 179 0x403040309050015250161020103000d010105040104030900010806000c01a201530201b732029b3101cf5301903108054f020300000000018673018102b60383041b02c401ae455101a201a2010e2e000f6a010aed04bf2a05965403e902c301c0018410000528010e6a049405880102b17902ff6c02bd3d010c00000006ea029a01900501f003db016a25010a25000921016204b1068503c60c12028e03c301fb010a000000010700811800130101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block37 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block36 (.nil))
      13 355 0x403010300810007000501b201018b0401000004f404960385601810019801045b1818302d2b070101120000001c018b01a50bf92703896b4946032e00057e018f029402c502a102ff532401a11303d50a00000001857802f507b6082d02a2011857213018190e27000901010c5b016f0204b428595b02e3018e02a20108056d025b1401872706aa18100198601848302c03010110056b020500007e04f304c8029a01a10f04a801cf6c01d90a00000004030944000d0601010700810400087b01670218019904dc018f02a901934503b10805650205c501ef04bd26184901860108010a0504000001f50d05c9038c165601018e01010a0000002d01d60290069a6d029b02801801d2370a00000003c70a9d019002e217367d2501873f0f040c5f000714013b03b304f803aa05fa6f2401080d001201010057025002df038e1d7901a7780c0c010a0502000000004502029977114c031d028202080543020300002a00
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block38 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 217 0x601f001080004030805000501c40155024b06e804e505ee01b83001180805530203000002a104a321023c04f0018b6501a8190a00000004a101b3058202e7550183773b0201f804390005150173038105ab018902e11c02e917604818010c00000001e9038e0389702024180c01d8360654246c48242203120000000804a108e104fc01db2001013b000a2f010808010523010801000a31011b06d2048f02eb6802e86001d9080e00091b0101040081000500050401040309000106008108001101010b160104030403040307000403070b000a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block39 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 184 0x7be05d202c004d104ac4b03f601860c10000514013504bd01ef078805d01c02d7029918011000057b010401000a7b016f020d06ad01dc03d5028615019201c003b0190a056d0201bc03d807b52701bd05a306056b02050028000662010601000842015d0208019305f901b301c25e180e3a3414190c0559020300001900073301062f01992a36311503e2039504a90e02c50a000000010314000c20010606010000000300050401040309000108008108000d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block40 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 291 0x403182d08e905c9029b02a5301001964a0190301848018f021000000004911c04de0ec41801883c5a02010a2c0008750101008100000500080b017d0402000501ca010601b50107a301fe069e03842b1e018f40742401b4250c0000000497018f355d7e0189068b06bc48010a2600072901038c019208df01bf019e23546402f07860010c0000004906ad7107d13f06b44e03082200060101061701d8039308a64a01db01be02dd04e844050a001200065301050801063c0109530167022c0605f5102f01c91848250536010c0565020105a6029c760396182c4c100404010c05610205280006190101060081000000005f020100000000010700810014000504010403090300080101005102180399028c10029208606018190a054f020300001700
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block41 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block39 (.nil))
      16 80 0x2a003a1058902e701cf019e03b53e03f84802a0010c180009500159020103000501010504010403080300100e01040100110e010504010403090001060600060801020400810400190101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block42 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 394 0x403310a09d32901ca02af09f36d180f000515011804cb03a401cd019339028308f804c81000057b01068507038107bc374201a24d16030a0f000a6b010101000801d901040301830401000001c7058601d402a304f56501cc246c4844050c0000007e02e503dd01e10803e202d0610800000004f0048101ec010190018e01f201c0635e0a0000002606b003b1029201ca01ac02e84901d7015500053f01086e01b903f83f6701b00beb0b0308000000018f02f2028816059802a0433518190a0000000baf01f9039702f44e02f56b60029f020a33000b3e0108cc03980299019802a501cf0205d024010a00000004ea059a0c02c902e504e41e0601904824250c2800070b0101080200084c010a6b016b02038601a701fe02a047191810084e4260181830303001120567020399190297049501a3544101910805650205002f0005040104030903000b250163026903b67f01a2029502aa0601ba18480190010c056102030000010700811f0009010100550201ea02c41970484c01f001a818010a0553020300001800
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block43 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block42 (.nil))
      12 168 0x4030900010706000601a4015d022c436b0c07fc04028c1848260a190c055902030000028701854a01b77d02c5038c4908000000276404d64403ad2f161b48190a00000002c103da0189222624180601962d0c0f2424482423021200000002cc01a103dd038f01bc1b18790860000a0101062d0107008100040005040104030903000924014f020100007601ee484901d71f590d0b010a12000509010108008104000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block44 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 271 0x403048501d904e201c501a00288019019080000001509bb3b01d6038e180c76626c4801904c1f0101102a000801a701a40801840cac01fd03e97a012401d90a100005380100000003000701a2010a2f017d02000004037c0402000001cf02a2029a03cd060647320183246c2301010e1f000610010c010105040104030900018d43059c04c701bc55018701d602010a0000004e05f006d901de01a223037c5a13260008170101d501e03c038707cd0201dc4204030a100009400102be01e704dc1d01d03c01ea0401fc01b301010c001500080601010800810000000007f05504e502ad3e3e0194726c01a236010c1a00180101006502141b01f101f701855b5e625c0301010c0561020300001900
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block45 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 343 0x4030ba80833028901e104962404c80190018c04010c000018000a7d01d10100061b01d00100061b010403010300810600076201a30100060801a2040200060f010700810300054b01a1020200056e01a00402000051038c2607d604bf02885319018a070a0000000904fa7d049505f801a80b0803030a000000068801921805a903a5029f605424253900051a010616019906ae05ca01e2029e480f01c306010f00060188010108008104000501010c2b01970401000004031a01961b09e101fa059503c80d08000017000504010403090300094f010403018904010000029304832101fc01aa6a7a0190242448018c04010e0000002b01f13002d7068401c502e603c268250a00000002ea03406105a901fe01d102c4028e02fb0a4600120101006f026304c91f08692401c36018190a056d0206f64f08225e77190108056b0201b801f2072403a57278186e0a18010c050600003400
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block46 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block43 (.cons fangNineOnceNoAnchor1component_04Block41 (.cons fangNineOnceNoAnchor1component_04Block40 (.nil))))
      17 240 0x4030403040308000403080001c8033c02cb04e004ab018202c46c6c6c1d000531012202ec07e6018d4830100401944830083256160101011200000001ca029e6d01a3019e02bb0602ca153301fc012d00057c01be0d049004ac03d7019c4825080d000c7f010600810000590201000002c3200204cd02bd04b725018408050a0000000d3c01ef01d602b903bc4e226803af01010c00000005da018d03f1018e02fa6301e1028e300743000a2f01049e06aa1601bf7a1806018c52242401910c00000004e50298039901a002df3f12018a06010a26000b12010107008104030907000b0e014d02010300110101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block47 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 315 0x40301d504f8028701c003a5049c481801e4016b480190390f2201021200000004f505d20e2e068f08f0760204032e000801f70103eb01f1018501f606fc0c0b0381246c6c010c1300070e010a0101052301ab040103000923010501dd010001000a01cf01a3010005080101a2040200050005040104030903000801b401850202ca01a7383401e301863b0c01d8242401910c0501830238048e6c01ce01b302e867050c190a057f020500007b01a703ca17029964019301800d3c0005520102de5401e401a35201d104ca1b080e000741014102fc3001c901f60c028203b06c02c202110005150101d402da01a304c00801080190181860010c00000005cb0c028e018c04e00c6c450322000b1a0109fc0a01ad019501e1155703b001d8010a11000910010107008104030907001201010004037d040100000800
      (by decide) ⟨47, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block48 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],139,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 221 0x403040301da039005fd038b029101bc0804a8186060411f010e1a00070e010a01010501ac01d50100064b010080040348028506d7068d04c402b84b01fd01f80d1500066a014102992601f305cf029f018a0c03f801d8018f020c00000000190010018701e90401000005000502010304a506ae03ef02b302da7b100801c001900190302e010101101a000718011908dd04e902f1018d7802e801f018010a11000801010d330101e5020300052e01e404020000040302f34a03e701ee049f0c01b403b024010a18000510010901000c010100040301d3040100000900
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block49 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block47 (.cons fangNineOnceNoAnchor1component_04Block48 (.nil)))
      12 211 0x403040301030081080005018101b9010006018101b80402000007f805be4303be7e36028e5a12010a0000000801de670401f702940c1b01b84d01d82401b401910e2d00072401079f01c305b9024b28049b028e6a030a0000000103008117000c390105250193040100000403070005610108008103000e6c01018b0200000403018a0402000c00054201062c017302018a02d916222301c801e8018e02010a05710202da0b03940601db01ab121908056d020526000901010504010c0801010700810403090700100101005f020100000600
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block50 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block38 (.cons fangNineOnceNoAnchor1component_04Block37 (.cons fangNineOnceNoAnchor1component_04Block35 (.cons fangNineOnceNoAnchor1component_04Block34 (.nil)))))
      20 125 0x40304030400060401080004030403010608000866016102010300055f01e93d0cac7303c93c018d2702f42001944824250e1400075801040309000106060006350153025d01aa01cb3d5904da1830301814050c054f020300002b03ba08be02cd0302ca0297246c5f55250c2a00170a010108008104001f0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block51 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 131 0x1060081750201dd058e01fb01a904b502e502f701080571020300000802b201d904b60635039f2401cc0d0a00002e00090401040309000103008108000617010e4c016102010000010600810403090c000932010104008100050007040108000403049ea1a301afe7a704ad8cd102f5efd30428a005d1030300891d00110101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block52 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 373 0x403010104000671010403018d0401000001ba1b0184028002a504b701e004917701d90a00000002bf018f06920401ae01c5171902a06030010c00000002c902c501880187150d05f702d018190a0000000b1a03ab039f02bd05d10c04d729090a58000b028801010300810400064c010801f301710201d102d4315b3501886702a001860b0a056d027f193601d2048a02cc029b65260604010c056b0205000003c308c801f77c6d0396018602bd06010a3d00051801061e010724079d099b5601c402ee7a08000000010800810000010600811a00066d01690202bf01ae0382049c0802a2480375190a05670201990494019302b60101d602f1018a0805650205000002d91703970190241801e44f311024190b48019001100000002403bd01ed06ed029704ed2f1306010a00000003c903854803934802e7247001a40d0a6700071c0106be175e2103ef1a02b21202c401d83601a268710e1500100101005902180102e501d304d818020e08010a050200001500
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block53 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block52 (.nil))
      12 127 0x40304030905000935010106008104000820016102010300061501361a09a42e03dc02b55c028936370a0f00080101050401040309005e04ce0a8901d701d8785f0101ae02830a00000001bd039e06e2029f01cd03e6240c0601d86c363601d701011031000a01010915015302010000010700810403090c00080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block54 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 242 0x61701051501a50100061501a4040200050d0104030000000001890200000403018804020000018b069901e0410390023402c808012200055301ab05c03104bf0228019602e801a8230d100005250101e702028c5009e4029a02ca490800000002c424162907af1801aa01ee6c3b55010c22000b3f01721707ce7a0287182f0158090a000000018602f56003cc0680435f55016b180b01010e2300080101065701070081000005001020017f0401000400053c010000040375040107000901010d1b0106c907e0581713091e06dc31060a00000000120005040104030900010600810403090b000c01010061020100000600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block55 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block54 (.nil))
      13 345 0x3201b51506a5680401038b1e01ba240f00057d0103e11d0cc702b1334e29010800000006ef039303bf04c901e602bb3b6a01d81f000501a40103af02b76b01d202a3180601de6c480190600b020e00000002c101f308a4487f01ad02a8030826000d01820106059101c9018e04a93c01fc0589080000005e04861803da02ed01c0604f4178182100061d0107008103000501b301d82e05890793517618680403b001d80110000501bd019b28140bb106e44d02d120019001fc180d0c1200071f017302ed059107f301ec2d039201f606010a110015018f016b020201955003e95f01f22e48301004019448306040040201021405670270029f6b0805c10f0103ad02010a05040000010600810403093700071d015b022401d7029801be04781c14041860010c05590203160009010105040104030900127c0198029e029007830201a4058601a26c370c000000010800811f00150101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block56 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 222 0x40303991809ca02b17c2904f77816030a1100070c010d4e01af0401000074048e02bf06e00580018401a101b001bf010a18000601b50103008103000924018f0401000004030700065d01056b0108008103000e4301018504010000079f019702fd01d501e701ff0389028f12240a1900092f01010602000663017b02000004037a040209000c0101091001083a010504010403090001a4791f0a811202a0049c170d110005140101a202d303fc038b3903e306e04f1d010a1100090d010107008104000f010100650205845c473957018b019402080561020300001500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block57 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block56 (.nil))
      14 257 0x2e75b059b048a01e50101bd1a01cc0d1000052801836b214503fc02e703a80401947801a810000501a101098701a9018d0283792c7a600b020a00000001080081000018000a2d0171024703ca0290160595018f3e0b08056d023801d16c01a90480410703b108056b020500000026000516010660010508010601000608010107008104030907000d72015d0201c84603c7181004065e301837112f020e05590216000519013905ec03a70602eb453c30531306010c1000050e010b0101050401040309001808a70289029f5616262222030a00000009fa6b5203d303ef018801bc3c66010a25001a0101004b02019c01a74730018601830f0908050200001400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block58 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 214 0x403049f3201c503af01a502ef7404f6121100052c0103d304a91601900a8601ca01a819080f00091c01058d0aa402e601e50102c3482401d8010a1100070c010d3201ad0401000001a001d401ad0c934824492348250a0015001220010b1c01a30401000400050401040309000108008108000857010403018704010000145403ef7602f604019072051a0a000000018102b0029801038b018a0601ba42240c3c48010e2e00072101145a019303e1075501ac6018010a0e00050c010107008104030907000e0101007f02000004037e040200000c00
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block59 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],139,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 155 0x403040308ec05c205cf2f0a048701912d72090a14000712010403020010760102db02000876010c09a102d002bf07d102a702010190018e02010c1400075101083c0101f1020300054201f00402030006420104037402b70784068c03d54a1801080f00051401099f03e0051103a103f6440204010a0f000901010d1a01e70401000004030080010800810d0009010100040301d5040100000900
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block60 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block58 (.cons fangNineOnceNoAnchor1component_04Block59 (.nil)))
      12 245 0x403040301fe04fc01e304a54202e66401dc48490a1500060c01030081000400084301bb0100064901ba040200007d018b04fb0483741b028e241202c401d836366c01d601010112000000049b018b019302954002b103f803fa46033300075d0105019b010000019702050005300196040200000c03d3088101ad0201b92425080000140006740108008103000601010c3901018b040100005102950198068202e7019d02ca028e02f4070a19000b4c0175020000040374040209000501010d1f0102a101eb7002fe01940602fa36357231010c00000000160005040104030900010700810403090b000e01010061020100000600
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block61 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],165,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 215 0x3103ba2002e124048d05eb03b601d801d90a00000002c502c308e501cc010c03806c4823000901cd011803df04bc0392019d09dd07019b6c0f0007590102f104c901e602e5018401c6049d02bd01a83601a2370c17000501010d4101c104010000019e04b602f602d102a001ea01b413081500085b01a45505a86403ac31058d34020c00075c01010800810005000c2901b50401000004ca01a26c01b201d204c76c0319090a150009180100000200080c0101af04010400061a010403090001e532028d048d05694802a00190010a1400100101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block62 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block61 (.nil))
      12 216 0x403040304030104008100000000028110000508010280040300054c01630ab31506ae0301d001a401d812070f000e019101090c01eb0401000000000700051b01a5040100000403090004030b00096d01a10100066d01a0040200001f02ec03c6745e7a0102c3024501250c00000001eb05a302d32c6042205f08240007300104ea01d701f460060601df01822b246c3b31010e140005150105d37a0e2802b15502a001fc02c4010a000012000f2f010195020000040301940402000003a902a6018202ba240c3d0302c0363001a90c20000e0101000100
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block63 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block62 (.nil))
      14 200 0x4030000040307ef0800062b010080000003b9020700051801b801000965018001000c6101039904010400055901fd07e309ba01ff58371504080c000c1401ff040103000c0101051901e504010000040307000a1701029f0200050801029e04030005190104030200060101050d01d10401000001cb0700064701ca040200003a01a902cc0396018901dd01ad1701a8190a17000634019202cf60018501e801a05b0510510a0f000d010106110101bd020000040301bc04020b0005010100040375040100000800
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block64 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 181 0x40302ad01aa049f2e05ef04e04c22020111000c01c1010283020005080102820200067401092f01fd0401000004820301af7202b802e501d603081300050801000100082a01090101053501e3040100003003a6059612120184038d0606010a1400092f010107008104000c4e0101b1020005080101b00402000004030800080c0100000003000504010403090005b401e704dc37183601a23303010a000000069929301f029947302868310a2300180101000100
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block65 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],161,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block64 (.nil))
      12 160 0x40304030403008004030000058b0e00050801058a0200081901092c0191010005080104900200075f01800989069d0504464a05018b4844040f000531010b0e01e3040100000500093a01bb040100007804e40796534701029108074848010c1500071d01072f01d90100062f01d804020005270100000200070a01b3040100000500051501ab0401030009010100028f0200000403028e0402000000001000
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block66 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block65 (.nil))
      12 238 0x633015c9302000573015c920402970a01f36801990203a503b00288018f19010c05010004032e89040420000857010c260111d70408ff020100040308eb040300001000060201081a0108590106f1040104000619010615010000039f04000613019e040200050b0100800000039106000521010390040200000600051701eb040103000c6c0102d5020000040302d404020b00065501040301a10401000033122703c94b01ac019c049c01ee01c31800051201ce02e9365801d64a0e01ee600d0a00000003a579244101db04cd02ff010800000001860202ec02a03101c402cb4a01d1060a3200140101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block67 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block66 (.cons fangNineOnceNoAnchor1component_04Block63 (.cons fangNineOnceNoAnchor1component_04Block60 (.cons fangNineOnceNoAnchor1component_04Block57 (.cons fangNineOnceNoAnchor1component_04Block55 (.cons fangNineOnceNoAnchor1component_04Block53 (.cons fangNineOnceNoAnchor1component_04Block51 (.nil))))))))
      26 73 0x403040304000750010632019601b403ca0197029b04c701b001dc01fa030a13000914016b020100000403070010120109000106008106000901010504010403080300220101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block68 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block3 (.cons fangNineOnceNoAnchor1component_04Block33 (.cons fangNineOnceNoAnchor1component_04Block32 (.cons fangNineOnceNoAnchor1component_04Block31 (.cons fangNineOnceNoAnchor1component_04Block27 (.cons fangNineOnceNoAnchor1component_04Block25 (.nil)))))))
      18 92 0xb010105040104030900771807e32a01933301ea7a5c030a000000028002e6731b1c08e9060d2000083f01010700810000060012490153020000040352040209000e20010403040308000403080900150e0104030200110101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block69 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 203 0x5e03c905b901c47f01dc01d803a0140510000513019501fa078a03ac01d942057b070a0a00000001cc06b2481802b70190300c01c02401903018480f39301912000000049d3a08af01e02a02962002020d0a0000000d1a02a309c501a701ba2001d802e83018010c00000002b33109bf019f028906955709018504fb451506010e6c000f0101061f010105008104000a3b015904010000040301070081000c00050401081c01070a010400810300060d010106008104030907000801010504010403080300080101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block70 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 184 0x317a01fe02d402f70df42f016048480f00056a0101d505e906a205a607f701e3019c160c030a00000006b84302a703e502b001b304e53c0c010a00000003ab05f604bb01fa0181028902a10680083a000d74010c68016d040100000a9301334c02f430607d070606010c1400051f01090004030403090002e003fa018201b6049709a202823a0a050a1a0005300101070200070e01060100050e01080081000005000806010107008104000d010100040365040100000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block71 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 126 0x7703c07401dc03c701d824121202a001d8242447496c1e0302021400000001e004ab04bb3202b805e601d701d7010133000822010e3d01585a04f301dc44300947040d0a0d000734013603a703f304eb1301a112049c48019001d2070c0000000107190007120105040104030900010800810800130101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block72 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 193 0x1040081000001b202f64a04f609a36d02c62d0701a236370c190006019401070081000005000e019e011f240197018c05b020483010019848300d0b018f021000000001ee04e303b0028d2a610c019c48300199100c000000290c01e2038a05d003b60303b001d805890a00000002d101d302e24201d60699015f03e04818010c5700051c010520019908bc029149028002a401dc01a501db010a1200051801080c010108008100000000080008080105010105040104030903000a0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block73 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block69 (.nil))
      14 184 0x10300810403010108000621016302028003ba0188088701cb075b02d506011200052b0104030200090a010b760155023d492415058e02fa01ac01aa78190a05021300074b01c60c05eb01d503894802c301e50a0e02a0010c0000000305dd132401fb01de0680130800000001c0059a019103a602940c3f01b10a02ae7801c10c3b000901010722010401000622010108008104000c1e01010600810400060d010106008104030907000a01010504010403080000000600
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block74 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block73 (.cons fangNineOnceNoAnchor1component_04Block72 (.cons fangNineOnceNoAnchor1component_04Block71 (.cons fangNineOnceNoAnchor1component_04Block70 (.nil)))))
      19 165 0x403040300800600057801040081030008019e0104030800040308000301dd07930a01a662483030010a0000001409de5802b201932102781801910a000000038901be23028d67180188601010402010110e0000002b67028506c2018e5a201830610a0000002e727703cd039501960a9101085f000b01010806010108008104000615010105020006080101070081040309000800101501040355040105000f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block75 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 235 0x40373040100005603ee56058f72602008019860011f4030301b00057c0103f8029e019101ce02bd3401d801d4041000057c0103c260038d1901a77f2d041001bc04011000051901d101b101d522029601a9019b01e401ba066001910c1500075701087b01360284018103cc0801900101cf01dc051000052f01e901c1410a8f3c300c01e40190306001840a0101011000000006fa03af0ad20497019a54018405af2d010a000000010430000608010108008104000624017807c84801b109b602b4607206190a0f00050a01010700810000000004030a000d0101006b02000004036a040200000c00
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block76 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block75 (.nil))
      13 273 0x5c297b03e9019a7c01bc445c090d0005390198035604ee02b60e0260100b00052801038303ae1d1f01b20190260c31019c3b1830610e00000001e8307f02ca1a1c7c6401a023000601a901fd2f02ad048904ae120601080000003f038702950701f50c18127e02885b4e0c2000113a01010600810400063d010d0801050081040309000108090012019e01080b0159040103000501010504010403090007ec500f02d26e02b832029e01d848246c01d6030e0000001004b201d3058b01d66303cc02e32a00063b0101e901a108d903a66702d54801fc282024010c00000002fb028a14078e5c02a2079a260800000003ac03d71003cc02d301c004fe0a18010a38000d11010103008104000f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block77 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 124 0x40304030104060006280165020100000500051f01cd03ed02ee03e803d201940398764a1206010c0000000108008100001c000a170101050200080f0157020103000f2a0107040108000403040008040104030903000706010106008104000501010d1f015d02010300080f010203008104030807000c0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block78 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨73,2,true⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 122 0x10100817b020100080009080100000200063e01028806fa1501fc02e8211c01bf24010a10000b3a010832010000000004000e3801650201000400061d01050100061d015d02010000000001060081000c00050401040309000108008108000d010100510203fc5a1c01af305f01c1018c04010a050200001600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block79 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 336 0x7201c0029202ab01d903b1019001080000004e0182028b039b01c1043001c00e030a000000029b1a2105956b250f01f901a832000501e10105c2019e01e165187f01900b00051001018602a803ef0b195801c749080d000f2e010a01ec010508010501000608010106008104000501dc010d01930104035904010000018d02a031018f301810080a56141507186010040201021400000055310e01c81b01be54019c187404010c00000003980290313347019018190800000003a503bb6e02a979180c0c431d301206483001105800092e0102b06a0d6701b803f9241201a248246c48010e000000018304d3500c33364802a00190010a2500060101082d01cd03a81a01bd05d0390f2418019c482401ae070e0000006e41079c029702de02c401d3720825000714010107008100050005040104030903000a0101004d0201834001d7410b018b210908050200001300
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block80 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 89 0x2f905e50390028e03fc30160101010a0000001402b301b801d701da05a102ff019f05d1250a2a00090101091001052401110e0105040104030900010706000608010106008104001301010004035f040100000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block81 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],103,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 283 0x3817a01ae04fd7a594703b90800000001926001de039d01b801eb049c6c02c002c90a00000005fa2f02bd06d3049c02982a030834000f43016f020185049703d03547140190019108056d0206bf5e1e02a80c491c02cc08056b02019c03de02c502b8018f780c3c48190a050634001101010504010403090001fc0603fc0f01bb089f5302080000005701a4058d01aa07051402f8082100051301038e6604c06202bb727801ae01a8010a1000092b010b02a407d34e02b301c018190800000005ff01b503bf03f912029b5f246c6816130c22000b510102d104dc01c102a45202e87848301818010c00000002f31a06e94e01e003de01c002e81801c10a2700071801081201050801070100060801010800810400130101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block82 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block81 (.nil))
      12 242 0x4030403040306000b01d30189040100003603a301e503c301ae07fa01cc0c01d80190306001840d0e00000006fe07e0019708264b4f018f01f101c10a00000003b903cc4908e648196602e1019c0d0a00000004d505db7f3e03f208019137018030506718020e5b00050a0107010105040104030903000501010562018302019c5302fc069d1a029801901108057f0203000004f82d079301fb1801c00701d118240006270102d602846101c201fd05932001b51b010a00000005c10906a701c618024702975001d90a24000b1c010808010107008104000d01010004037d04010000000067020000040366040200001500
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block83 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block77 (.cons fangNineOnceNoAnchor1component_04Block76 (.cons fangNineOnceNoAnchor1component_04Block78 (.nil))))
      14 163 0x403008001040600063d0105ed55070c058d3048300c0c019048250b18780c0a02011400000003876b02c302c5059d02af4801c8342a000c3801050100066001570201000001a7230298039c01d102b4760708000000340581028b3c01e57e01da02a00190010a000000002b0006220106008104030906000e010105040104030800000006000806010107020009140105040104030900010800810800190101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block84 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block83 (.cons fangNineOnceNoAnchor1component_04Block79 (.cons fangNineOnceNoAnchor1component_04Block82 (.cons fangNineOnceNoAnchor1component_04Block80 (.nil)))))
      16 172 0x801850103f3059c1901c202fc1961180c000a49010d7a01093003e706db2106a201dd680800000001aa05d801b303a101f516028e02c41f00066901029905d702996c020706e7322a0d0005570107230108008103000f0101071d01510401030006460101f802b50c484b018d0c0185080000000011000504010403090008fe038a02825b01a102a22f03b036130005150101de1703df0399039301a630058e02c4010a12001a0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block85 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 107 0x1ee03029d68019c01a9087f0c010a0f0007320103bd6f063701c0018201c760605d030f0005160101ae02a402ad5303850190019046380909010c13000e1801100101050401040309007f039c02b301bc029570039c4602010a1400090d01010800810400110101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block86 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 204 0x40309000403090001070a00074c0189023008d002ac2a3503e915050805018302030000019a01f804b803f7180c01d83438480a01ce22030e00000001b14108a8038b01cc0804038c01df1b02010c4000087c010566010a74010403018104010000612904c41206ce5b35029e02140005130102f02602c002e302a003b01873050e00091601320a01921a04f006de02c44824010a0f00092d0102825707b8068d09f61d480106010a0000000106008116000a08010108008104000901010077020000040376040200000c00
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block87 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 160 0x1c101d005e001da0181039812058b0294370a15000501010c230102f4078401e9038f0384171e4e23140a1000097e01090e01126e0109400104035b040100002c01ee01bb5804040827791860140005210102b71522019f01f02e02010800000001d7028e0613344f1848111e01010c1e00092a013807049a361b3c060d01cb0624246c250e000000010700810019000504010403090300080101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block88 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 199 0x73020000040372040200000504cf5b2501d31c484a1601170005019d01a3039c4d4102a07c060f0800000002ab03cc1202b101e40281730d080000006601c704a42803cd031001082b000d0185012702d9048302b203a101a93d02080000000195078632497701e001881c000525012657048b242906c102dd2608000d00091a01fc0285048e347501a81819080000000403110008300101ec0597038b01d17204af5901fc1d080a00000002b206ca1301ce5402d001ac7101a201a236010c2800160101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block89 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨53,1,false⟩,⟨59,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 358 0x38d01b102df0c06c506b20b039101c810141200054e01029106d006df01c05c01e4028c0d000502bc010801eb010901a9019f0401000002f57102fb029405891b01a819080000000284038201e002e1039e10182838062500061301796c5302b501af019e1230201e020e00054a0105b70586065e02ef721e2d030c0005018701000100083501a301b101ca08bc1e02f701ae180c01cc01901878610e00000002a401e604b11201069a01f3019078180190010c000000003100054a0105520103008103000701010a018b010301970401000003d802e201a15a02d53701fc01a56602fe1800051301be05c25201d10390400c04b20e010a00000001080081000000000107008100000197024a02d55602e670019c7848301818010c05019502030000583904b8038403800190180c5c7001901818603b1f040101011400000001c704c13201c109a8400a0163000a160104b901837c06d50c0398427f080d00100101000100
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block90 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],143,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 181 0x403040302e2294c059d01bf08d048340694190a000000010500811b0005120103008103000f01a301df0100081a0104030903000e018901cf0401000004030700073b01cd020200057401cc0402000001c801fe4e019807e103805b05104e021500052e012a5302a301cc028b02ad080d04b3010a10000544010000000001ba0503f407ac05242802d401945808010c16000515017b02c303dc01e501bc02d0306050110a100016010100040301c1040100000900
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block91 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],79,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block88 (.cons fangNineOnceNoAnchor1component_04Block90 (.cons fangNineOnceNoAnchor1component_04Block89 (.nil))))
      14 260 0x40301b101cd45500b8f503c0398204c6c250c00000001c506c1019a02a4039401e402d001d818012800064a01117e01a9010006620103a901fb01b805ef24180c01d87020246c38342201010112000000019201b9018c018e02fb5001a60102f8090a2d000916010900010804000830010b0e019f040103000e1c0105140104008100000107008109000601010570018f0401000056048c6503ac03af01ca3f19080000006b03817704d4600b04d101080000006d551105ed6901a503e2020e010a0000003506fa6004bd01b301c34801d85a070a45000c01010706010403040309000000080008130101830200000403018204020b0007010100040369040100000800
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block92 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨53,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block84 (.cons fangNineOnceNoAnchor1component_04Block91 (.cons fangNineOnceNoAnchor1component_04Block87 (.cons fangNineOnceNoAnchor1component_04Block86 (.cons fangNineOnceNoAnchor1component_04Block85 (.nil))))))
      19 306 0x1970198018f02a202fe48482c040e000501cd01113001d7019e0701b904aa4c23020a00000025019a05a701fd01d747010108000021000801bc01d804b303fa0202e401901c506c0c18250c000000028f03ae244c04fa02cc0192241e070a0000000c751701d802d204820c01c301c9250a00000002b5029901b201e07104b701a002e01e030a4c000f01b5010605fd01ac02ef03af6c25028c02a13204110005180104d902c102ed01e703a401de01d801f2526903010c15000b3f013605a63b03a008f801b46b028f6c0e00051301019d02c61c0acd01944802ed3310010a1000050101080601010800810000000008000c3d0169040103000a300161040103000621014f01000507014e04020300061a010080040300800600060c010a130104030403080004030809000a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block93 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 276 0x23028a02c10185049702b202d602e8400801d81300055b01564206cb029703b12f3c01a501a6030a10000b028a0103c95801e802ae04e5019c029501fc0800000004b3079704dd018a3e0403940190140523000501d1018404a904d801a206b201f001a502af48019024010c0000000c2609e801b102c524180c01a8300190246c018f2c00075c0105010009019e0108010008520109018a010b5d0169040100005602c90d1102be02c4184848190a1300072601000002ce03de01ee60180c019c601848430512050101101700074201071f01071b011806e20ac7011e373203f0080c00080101050401040309006f04cb06eb01a603bc04a8140103010a00000001071900080a01010300810400110101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block94 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block93 (.nil))
      13 156 0x40301d5039806ee2302cd04f0106c74019030607817010110000000078505a401c8088c03cf05a4504701d7030a2e00087a01030100081e0105080181040100000403010700810b000520010801000a4c01770200000403760402000000006102011000153c010501000b0e01051e010a2001020400810005000b220101060081000000070005040104030900010700810403090b000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block95 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨83,2,true⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 159 0x403018502028c0199048204d00b54048c4205020a0502000004031b000615017001fc048b5401de03f624484e430e00103c014606ec01a102ef01c02902bf78480e000b1d0104030a8001b61401ad01d1018903a5019018190a14000901010c46016b02010004000504010403090001060081000001050c000a230165020100001e03c001894104a9247e7e02e8250a000000010800811b000b0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block96 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],83,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 235 0x1c202c603c90504d304d001d86d080000001203f407cf600101d001fb2408010a21000701d401061e0101ac2702a609a305e40c02010c000665010c01c2010c01b001690202a601aa06ad04045034543001a90a05670201a1028504881e02b0040402887f2504010c05650201c703e52302b6153701ed4830190a05060000068e0103db1802a0433f0f0800004a00064701d907fa30280c01fa06f6590d070a00000002c1059701f1070101bf5801eb251206010c2300050801000000000400051001070c010107008100050005040104030903000b0a010108008104000f010100040361040100000800
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block97 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 212 0x4f701956f3202d60306d5028501a70d0a000000360c8c018403a74c2a02960b0800000005c702a003cf2f02c401da05cd26080000006901912403e001ea01976004a87801a814050c4900050e010e019301710401000001e202800d6906c539019f34060c02010c00000001cc010aac04d001a4019001830e0800000002b6019a05b6028202910c04a8090f02a10a0000007c07ab019c347503a7244401bc010a4f000501010e2301029107b301b901de3d65018b0d080000000107130006080101080081040011010100040369040100000800
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block98 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 181 0x40304ab03c502990205971f0e3a301818010c1300091e0105b002a505c66101d91001c801901818605e120006560107018a010f74017b040100000196049b018239058d18184d3f050a00000001e901c602f70c01b26228019858090a0000002601c3038102e501860868186010503e02010e0000007403bd03d81c5f49241301896018485a070e00000002b401ad03c427597202a001840c010a65000d1d01040301070400080a010108008104000d0101000100
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block99 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block98 (.nil))
      14 250 0x19a18070de203e83a1803e6019e050a000000010400810000010100811d00055a019f01000608019e0402000601cc0199029905a602ca03d101a301c01f02d101cc041300052a0101e2038704ae4b09a001e401c06001840303070c0000001d07941b04b9770102bf30507010010c27000c62010700810000000009a0049301c902aa4d01f001903c24610a00000005ba04ce2403fb4203b00190300c0c5801800190303030018406040101011600000001ef090fe6028a3201f4080801c001801a16507f010110540007310107180108008100000403090800090101061101018f0200000403018e04020b0005010100040371040100000800
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block100 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block96 (.nil))
      12 135 0x901010f018b010189490103cb019724205b15010a00000001f4422c02c5672e028e6460610a000000561605e259029e05b60901e001d901c612010c000000003900084301d30f03f4018d120c0641193648240190250e1200052d010b010107190153020100005b04e401c70903b92101d7020812000601010504010403090300060101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block101 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block94 (.cons fangNineOnceNoAnchor1component_04Block95 (.nil)))
      15 138 0x40309000403090001050a000a0192015d0201000004030700080101101401010502000767010704010801000521010183dedf0188ddc3018b9cf5018ddca7042d9b05fc03031700063201040304031bd581ad1a9d8fd9099cab8f18e59e850401ef810ddd03030089000023b0eba3010d898824aa030400892e00060a01010800810400150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block102 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨73,2,true⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 106 0x4030200066d0179020100000006000d1d0148058c04c6018e1b04922502a96c010a100007200104030900000003cf44028002ad047c02eb48049c2401e23f0c190009280106dd57048a02ca124702d601d83651516c36370e1400070b01010600810400130101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block103 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨73,2,true⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 181 0x40302f801974a048b01e66702c3070800000001ec01dc02aa07ae019625061b4a018e02010c26000d50016f0202991a029801f10195300c064f47483060300c06060112056d0203000000200005160100010005040105080105010007080106008104030906000637011157015d01000729017d03da1704d81e0c0601d6026c4801fc1000092c0101080081000000005702010000000002d901bf01a802f101c60901e16c3601b32e2c01010e2500100101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block104 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block103 (.cons fangNineOnceNoAnchor1component_04Block102 (.nil)))
      15 182 0x4030080040300800800060e010a0101054e01d4018c02e003f705e705f7019a2325010a00000006ed05fe01c503ce6805880186460a030a25000e6201ab020803bc02f86d01e703b905e101f7080501a70203000004030403000002ec038601f901fe01fc0c0801fa6678540d0c000000088a04947f7201a301900c01cd08420008010105040104030903000e0101000183020100000000630262029602e903e5031401010805020000001c00050401040308000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block105 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 148 0x6421039b01f402ee01c2170190018d040a0000003e4c20029a039818019001082200102d010d01840102f0096f019c04a104de01964503010a10000501010b1801095701010702000527010504010403090001b1048905ef01be4402de560108001300080601010802000823012202db03df02a30991240c066f696c350101d8360110000000010500811d00170101000100
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block106 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],77,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 199 0x1aa01d60f673603f301900108000000393403ce1604494705018b018c041e0005150105049c4103b001cf01d5173d01c03c6c010c0000002d0802fc05ab01992e7802a121000e70017208b005aa028c2d1c04b84e030d00116f01010800810400064101590200000403580402000002950283041939412e1858090a00000002ed7304f3621202cd320436018a18370c00000054069d2f60019b5201e76d0800003d000b27017902a76404b10804f9537312010a0e0006010105040104030903000a0101000100
      (by decide) ⟨38, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block107 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 229 0x1001616010e0101050401040309002202d404f318603315610800000002d001903403e9059840019848018402f448240005150107d80c05c62801c13701fc01b477071210000653010601000601a1011b03fe05d304a502ca04e5630503020a10000d018d0101d60401a001d3028501df0184048401d8010a00000005be018c02b601a501d301cd3002cb01a51308010c00000001eb02a230018a2304c001b4244801910a3f0009200104ba038d02f81324121201c15f01d824018c286c24011017000b210142048302e92201c003a5246c48490a000000010800811600130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block108 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],135,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 333 0x403146701cc03a0038304e002fc01b41811000524012809b60190262c03832a07f001d8490a000000595a01b406e7480802b816021f0005160101e304f4038e0288019306f5039801f903011200057e01097a010501e0010701000d01e0019d04010000440486029604ab6203ac019601a816030a00000005d301d302a205e905ac610292226e2422030c2c000b01d201028d50038f04b902a3560802e81860601000054701059101dd03a807a8018a03d44e6601ca0f0a000000001600092e01075a0195020200056701940402000001a301b503f106c1028818300427290c010c0000190007660102fd01872e01c105d1058801d71801a8310a000000089f02a303d002de03890d01d8039e12010a2700051a01000002000a3601010302000a30010403018f0401000700070a01060601040309000403090001070a000608010108008104000d0101000100
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block109 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block108 (.nil))
      15 224 0x403010300810600077b01cb040100000403040301e703a302892d01aa04b203a0028001e404c048010c0000000406af0504a1018706a001d602a931110a33000542010000000002b9058a40180899786002da5601d90a000000039101ca03a306d42d04ca04d001be0227000a5c010560010d6401bd04010000038b02e1019101be01dd1b018006890800000004be1a028e05b401f3300c4f35600190019001840b01011000000001ef1d0b8901c8235d2f510180010a42000b160109000107008106000c0101050f01b1040100000000018702000004030186040200001400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block110 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],77,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block109 (.cons fangNineOnceNoAnchor1component_04Block107 (.nil)))
      13 158 0x40309000400050186010601000845010187020005019a010186040200001404bd01ef01b101e801c0038033151500063601a902cb04a7018f3202b701e070180e000937010c3101240402de5902d101bf048438040d0005150104e701f106c00181018f03c201fc6a02010a00001400051001081a01040309000108008108000a0101060b0104037b040105000501010065020000040364040200000c00
      (by decide) ⟨38, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block111 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block104 (.cons fangNineOnceNoAnchor1component_04Block101 (.cons fangNineOnceNoAnchor1component_04Block100 (.cons fangNineOnceNoAnchor1component_04Block99 (.cons fangNineOnceNoAnchor1component_04Block97 (.nil))))))
      16 166 0x1860182321101d604ba0405080000002f015a029812029603981f4f0a301e0005160101ab018c03d602c80c01c00301a578411f010c00000006fc01d026019a066f01aa62080000000285183740013b02a50802c001a134000a1b015b0202a301fd02e8018f01d801b00401fd0a12000e01010710010a0e010107008100050005040104030903000501010a1a015902500291019e0180752c06055302031000090101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block112 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 122 0x1001224010512010193068501f6018401c901c10600000f0011350101fa6d761301ae06019b432401a80c010c00000006b4633b191601c601eb028e01a2370a24000801010504010403090005cd02b002e20c4201800301820e010a0000000403190008130107bb154d4c760603d86d080b00160101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block113 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨37,2,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],127,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 262 0x18704e36e04d801ba2418019c3018246c46011300061a012601c40691600182039a362401ea6c36019e5e1101011000000001080081000000004101945f08d11602e80190741c2f000501ab01721d03f902f105d3019301d801a2018d7b06010c1400085b01c702f704d9019105e44903b701d801d801d90a0000005634018f01d0028d04df02a04824180c0190482424018c0201010114320009150140039d01b203a0762c3736080c00135d01019502030005580194040200007301b304a4394103da0125081100054101090004c802bb01fc02038b7303f102a00190010a14000718010389601302db01e9069b09240a1406010c1100120101000403018b040100000900
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block114 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],165,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 243 0xaf2018601b3019203f61203ed070194011100051301027106b42702a507c002a00288190a0f00055b010000000006b705ad0181019b05d103d401a3360800000001040081000003bd3605db135804a31206e001d801d90a2e00062601cf01a903dd05e35b018f6c4801964224010c12000801010e3e01bd0401000005ba2308c8345d01e91201d824011300053e0196048002cd089516595c02020c000565010930010c2e01b1040100003104a004ac1c01fb04b1781403020a000000010800811b0008180100000200080c0101af04010400050101050401040309003301fb05d902896b475b3501010a1200120101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block115 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block113 (.cons fangNineOnceNoAnchor1component_04Block114 (.nil)))
      13 266 0x403040302e003fd3b04c322019e019a0e18447c010c1600050a01060101054401c70401000003bb01c91902e13a01d6029a019601d6030a17000512016408a26303cb01aa03aa7e6d080d00060e010700810000000600083601bb0100060f01ba04020300052701a5010005080101a4040204001c01980101870202b104018c4501c677190108050183026c01824502b301890401a6022a4f0a0504000050034d03c04f080401b00f020a0000000e04f87f020404029a030800000004a02002a151030a064d0009280173396f02d7080464102a2402010c00000003fc01af0585019f0601c02401081f00080101070a010606010403090004030907001401010004037f040100000800
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block116 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],141,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 340 0x28601e8048006c12c02b0028e6c028e370a120007018c0102a604e601ea04ad029e029036366c018155030c0000000103008100000107008121000b029f01a7040100005203945d0801a103db5502c3110008760103a201d701c82701ed4601ad01c1080f00072b016802ec06ff22028d019c039316028a250a0000001706a702ef069d1202b23602c103010a24000b01c0010901000d01ac01019d0203000501ab019c0402000005e5018201ad1c04ee54028702ab24486c250c000000048d01a901ec6d3202f418015f0e3a190c000000076e5c01b302ea47680448493b00052c018c04ae01b601aa2d4f243e020c000d7101039104a23a6d6b0244019003ac070a00000001bd02bc03e802b81601b01001bc04210009430105d26703b1018f01ee320f048d18019c0190010c000016000f26010403019504010000019602930113049a3002e87860010a17000e0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block117 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨47,1,false⟩,⟨59,1,false⟩],217,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 259 0x40304033c08df018901ad039e019002a064141914000601eb010c550102850200065501082803d402d964018c04c001b301cd01c10a00000002c101ed44018e01c51503c201d9082400071d01211204cc01a30402c5028701080d0011019a01050801ef04010300052a01e302f202b102f00804fe01b40c03e04817020c1300060a010300810300073c01fb0100063c01fa0402000002b44501d403ae04f3057f020812000515015303575707e201900801e060300f020c1000050101092f01eb0100062f01ea04020300063301107c040abd0203aa721818010a0d00060c010800810300081c0101e7020000040301e604020b0006090104030903000a0101000100
      (by decide) ⟨108, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block118 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],141,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block117 (.nil))
      15 232 0x4030200087e0100800200082c010508019504010000040303ba03a8049003e702ea01c601c0019040410a1a000701cf01093101fd0100063101fc0402000002f602f002b97c02e301c05b02a302010a16000601010e2f01e30100062f01e2040200000500060201040305d405e8018904d668404831080f000d5c010299020005080102980403000669018c02e604bf028101f62802f6126030081017020e1400062201df04ea03f7019f726f0190181001c8019001860a30181004020102141c000626010500810300140101051101ff040103000501010001d9020000040301d8040200000e00
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block119 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],97,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block118 (.cons fangNineOnceNoAnchor1component_04Block116 (.nil)))
      15 225 0x403040304030900010300810c000d2a01d90100052a010306fa01be02c83f01f5039703bd02ba04b20d0a14000b0101053e01cd0401000004a302ce01f404bc04903001a92f3c0309160005150103c5374e05e101fc02c41c019f05540c010c12000a7401c70100067401c60402000008f60269215b01ac01b7029a02a5020a00000059019901d20abc0103e0600108250009300154673302f50802844c226e5c02030e0006180103f66f01ae01e72501e301c00401bc4040010c1300110101071101bd0100061101bc0402030005010100018d0200000403018c040200000e00
      (by decide) ⟨48, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block120 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block111 (.cons fangNineOnceNoAnchor1component_04Block110 (.cons fangNineOnceNoAnchor1component_04Block106 (.cons fangNineOnceNoAnchor1component_04Block105 (.nil)))))
      19 228 0x40302000704018004030004000d01ab015302010000040304030800040308000186038601887e069d03a20186018f25250a00000003854601dc02f501de01c21803b13200053701080081030006018a01066b01010602000a65017b01000567017a040200000601e903f601c001d80b6d190800000001b1714501dc038d02d8780108000000049629028e325803b601900191080000003c01e203bd5c03885601c602eb090d0a0047000c43010107008104000a33017102000004037004080007200104035d040105000615014d020901940c7401a33f01010805020f000b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block121 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 279 0x403504703d306be05e02a018301cb02010a1200060a010700810300075401b5010006019101b4040200005401d106bc02bc02bd10061000076a012c04fd02b70c01d8254403486a6e2301010e1200051c0111019c039607ba180c02a001906c02910f0b13040102101700083d0108008103001101b401a70401000002ca01c403a901c501c8029f01d82202010a1700070195010901000a6501a102020005018401a0040200006d41019803d13a564701a9481100054101019801945b01af4030080404018040301c6c0702101500093f012b5c038901b72501e901a603080000005c018a029203a5123602b701c118010a2000091b0101c071028601ba61386705c7080d000514011101010004030195040100000900
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block122 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 208 0x323408870c6003b101bf018f01010a0000002d44028a03b5018303ed029908082000083701c5059402c12601f701a70d0501fc01b301110007160102b61a3b0202a5018901d844373924010c11000e2f01c10100062f01c0040203000a490103ee75039b028802a6071b03080d000d440101b5020300054001b40402000001ab02c602b23d01e30870485f020a1400050c010000000004000f26010800810300080101080c0101b1040104000501010504010403090001fc018801e601d7019c186902010a01020c16000e0101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block123 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],167,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 222 0x4030200081201051901bf04010300050281010400810300063c010b520106660102a70200063001a60402000528012603db6202e65a049b301102010a000010000540010901000c46018b01000611018a0100051101040081029f05000635019e0402000001a102b72903b44102b6018901f808010a00170006040104030200050101172601fd02e403ce1901891e7f01e9180d000b3b0102850200054301028404020000028a344b04b7211701f8018e01020a15000622018f0184049b1b0281018001807c04010a10001001010001ef020000040301ee040200000e00
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block124 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],191,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 144 0x3d801a22701c90d6c50018701ea04f602a0010c0000001700061b010000000300081901e10100061901e001000b1901061701d10100061701d0040200050f010403090300062201cd020000040301cc040200002f6a01a102b17701080189671040410c1c0005120101f901ba03a02f0201ee0101080d000512010f4403c43a01a82640300e030a0d00100101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block125 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],191,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 146 0x4030403040006230101050200087c01077601ef0100067601ee040200056e010403040304000d2d01cd0100062d0101b703ee028a019b018e540c03c068783001840c010e1600104f01c304010300063501028603c351038601ff03e202803c04010a110005090101080081040006110102b5020300051e01b4040203000812010901000e010100040302a3040100000900
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block126 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨47,1,false⟩,⟨53,1,false⟩],365,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 209 0x403040301a20394028d07fd018566280311000601b2017306ef05ae1302e87801901878190a0f000f01010508018104010300067301075c01b30100060801b2040200060701eb0100064d01ea040200003e058f01b001de01c8019802807808010a1600071a01013b08f002a102f0080187016010104040010e00000016000549010e2c01c70100062c01c60100062c01040309004303d1048a1303ab02136e0800000013000a2d0103a3020300050e01a20402000004030700070a01a10100060a010403038704010600090101000100
      (by decide) ⟨182, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block127 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],191,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block126 (.nil))
      14 143 0x403040304000a17010db702000508010db60402040006260112410108a904049d0201000403049404030000100006020104030882049f069826029f2001a202c001e0210a00001600113001050801d3040100000403040305c92c029f038f3c04bf01e10104c0010a1a00051001080101060c01040303eb040106000501010002ed020000040302ec040200000e00
      (by decide) ⟨95, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block128 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],117,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block121 (.cons fangNineOnceNoAnchor1component_04Block123 (.cons fangNineOnceNoAnchor1component_04Block122 (.nil))))
      15 251 0x40304030400051b01df0100061b01de0402000005000501d101080081030007019001cf0100061501ce040200050d01090100067b01cb0100067b01ca0100057b018003a202920701906c01a3120c00060188015402804404e47d48019a5c01ba0d0007290123028d029501897f04d7246c24250e0006150102ab01e2111502db038c1601920c010a1000150101051101bd04010300072f01a70100064901a60402000004ad019c44524601c113050800000001db485d1c01e3316702a50820000601010908010107008104030907000b2b0101810200000403018004020000427701903401bf060c0196482424018e02010e2000100101000100
      (by decide) ⟨58, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block129 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block120 (.cons fangNineOnceNoAnchor1component_04Block119 (.cons fangNineOnceNoAnchor1component_04Block115 (.cons fangNineOnceNoAnchor1component_04Block112 (.nil)))))
      17 177 0x1cf03ba47780c3d01e301fc6c010a0000004303de01ce01a501e45902d71801be030a00000001ac2b01c501c455623f02a40501d90a3600052e010726019901b5029127019702c83c02890800000001f23003f66c0197038e570d081e00060101070601040304030905000f290104037f0401000003861b03990195019704b401fc10029002c50a1a0007010108110175010005110174040200000500060f016102000004036004020900050101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block130 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block129 (.cons fangNineOnceNoAnchor1component_04Block128 (.cons fangNineOnceNoAnchor1component_04Block127 (.cons fangNineOnceNoAnchor1component_04Block125 (.cons fangNineOnceNoAnchor1component_04Block124 (.nil))))))
      19 183 0x403040301060081080007018e01f5010006018e01f40402000002ca01da02a805b9028e038d019f01b7080000005304dd04a81b029102ac02a06001873a0a2a00074d010c6b049203cb03f106a4173148010a0f00064101070081000000000700053c01ef04010300081b0101840198048701c01403c3094818010a10000738010403090300070101091301dd0100061301dc04020300081e0101bf020000040301be04020b00060b0104037504010500070101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block131 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 430 0x4030403040349dadfd301d7c9d0e70181ac96f12b8edcfb0431b6069f030300892100086d0156c495012ac305e508000602d90104030fe3f4991684f7951995b8d31ca5fa910402859f0ead180006390117acc58f0cfca6b307e4978502cc87d7046bc9099b0303008937d7e6d8ff14c8ddf8e331d5b3c7d54ee28996c7040ea4d925fe030335000e0282010bb0e4e30ac1e3b70a8aa2e109d2e28b0401a2b20ba81600061c0107fd87f509f29bc10aece5a70be7af8d0408f0e11df9160008780109f4cdeebbdd01f9d99381890dfc90a3f49f19fec7b4e7b504089c02c50303008903ba84ad05c4efd906caa5af07cfdb8504018bde0ac0370006390105ca8e8b05bac6bf1080fcd905aafef30439c406de0303008909ee869bbb16b8eccaaf03a4d7b3e92383d2f9a30407d2921be40303350005480109080104030080040308070005350101d5d2ea8f04d4bc85b3479bce850286d09bd7042ef8cb44ed030300890000068cf2fee10102c8cc9101b6960304008930000a3001040312f4d69d0102d9fc10c2030400891000061a010b8297870102a9d90fa9030400890e000a0c01040302000b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block132 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 277 0x18e04e802e53c7804801003b001d80f00051101039d1c4204b304b1193010080c001501e3016f0201b204d401d2533f01a53e0208010a056d024d03b802db7b0294029c3d7908056b0201a9019901e203ce018c0192492b02bc010a05063800081a017a1a03dd048f365e164001de7803a4019d0c12000a01010504010403090001a002ff03980c08652f48302a023448010e00000007c63003c103c351320103855a5a06010c2a00076801040306d44607893b052302884411010a10000f560105ec02d8077b02e3321803b10800000006fb02bd01b63005874812030f010a1f000b080101080081000000003b31018505cb02c6028d0bfe275a130a00000004031d001501010067020000040366040200000c00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block133 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 277 0x40303b001b901a302e301d001e40198601848302f01010e0000004607e801cc5e02c302d81878421f0a00000003d2038b7c028104f201d801b42401bf0d3e00066301018b02a504b0607d06dc01b42401b4250a000000069b02a80101b401c0086603d208010a24000f16010403090300055a010001000d4a01018304010000028504a706c70f7e0e01855f01240c1500056b013e03d406f102b50a02be01e003e0400f00056a0101b607ac04fb2b059213042004090e000c580104030900010300810800094801810203ae02e65801d3061002f41830610a057f020300002a042206f53b018b20018401f0018010010c00000003f2048b02d904e2010704a72e02010a3c000b0f010107008104000f0101000100
      (by decide) ⟨60, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block134 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],93,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 191 0x19b02ca7905e303f9142404e402c4250a1100095c0101060200065601790200000403780402000003cd29019102d803e201b2201017020a00000001b504e404a002941903a2493001a848192906010e000000774204b07d01f902bc06c90110010a45000518010000000001080600076c010b44016f0401000000005805d101a001f52a12019002a071680a1700112401029d02b305ad038a0432039303c10c010a000013000e0e0106010105040104030900010300810800130101000100
      (by decide) ⟨46, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block135 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block131 (.nil))
      15 170 0x403018904000648010618016e01fc0bd71f060c580290246c7e1101010e12000d18015e1804dd6e06b011051b080000000e000e0189016d0201000004030908000a1c019101e855019a1009ef02b201fc481e06010c1200094801010502000a4a01670201f801f3029502f33f01992a01961001c818010c050218000501010a08010400810403090600090801010602000608010204008104000d010105040104030800000000000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block136 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨83,2,true⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 117 0x619012004e60187039a04995565028668190a10000871010947010000710201050006160102e003fa7a02ea130101dc01d201010a10000701010a230103993b01dc01f805cb028103b901a101370a000014000f0e010106008100050007040109010007060104030200150101005f020100000600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block137 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨83,2,true⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 200 0x403000001030081000005f802ea019701d57101b405ff02cb12010a1c001301bf017d02010000039d59361701ac02fd36126f691878246c019001101a000621010515010604937005b777028904ab01ed480e000b73010403090004fa02a2029324180c7e5a2f61246c01840b010110000000018b03f4018b01e804a51201c502b32401b401903000051701029c03d804bd02a21902d701fd366c01d701010c14000f2e016204ed018803e501fc02d102b702ef41010a1200090d01010800810400190101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block138 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block135 (.cons fangNineOnceNoAnchor1component_04Block132 (.cons fangNineOnceNoAnchor1component_04Block134 (.cons fangNineOnceNoAnchor1component_04Block133 (.nil)))))
      17 280 0x403018607c7038a06957f0b0d06e10800000006f506c202db01b202ac038a04e704bf604814050c002900077f010400810300057701ad0100067701ac040200056f01040301040081060009019101a7040100000c8101cc07c201b15102aa043f018214000514015204d705ee03c0058902db02a00705010a00000003b206d501d903f50a53101001cd01c030110c270005080100000200077d010b2f0101a3020300053001a20402000001970180029a069e0501eb3004c1081400074801064201080101063a010199040100000000790200000403780402000000005d020100006a03ae018605f901bf1e0c038001d83501010c00000001070081000036000a0e01010600810005000504010403090300120101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block139 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩,⟨79,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 121 0x102401000004ad06b2018701a226018001c50d3811000a5c0106040103090004e301bc03d101a86c0a02ba0708000000089502d603a102de018e7401123418430c06010e000000028365019e03a538190b0801ac48240d0c0000006506e40298160185038163130d010a4e000f110104030200110101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block140 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 217 0x4030a880394240801de472e02020e00052b0109fe01aa01f96c48180601de6c2d1b6b463f0b02100000000305dd029f03e373028d2f01900101270006650108018d010403090004030907000b0191010183020300057b0182040200004903fe07cf260185374b48301007021400054701a002d748120c018658670302482501d6020e0000003c03b94733039403dd03e301a815040a2500053001072801df4c018a059701be0c0186019a483c0c010c0013000806010107008104000a1d017f040100000403010800810b000f010100040377040100000800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block141 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 111 0x1a003ac03b26601ac028a3f265e160a00000015000e12010107008104000b0e011755010e51015d02000004035c040200003801bf01a52801f7018b0602cd1f380c010c00000001be04fe5201cc02ef01b41e6d082e00080101050401040309000108008108000d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block142 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],145,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 278 0x40319793b02fd4808a70203e658060210000513010704df28099d03b0483b16330b010e000801dd01056d01094201ab0401000006b7700302a8019401903801a818606015000501b20102a204a74202a004b6262401d824010a10000874010301000a01c001050801a1040100000403070006170101a70200061901a60402000400060191010700810300053d019d0200000403019c0402000022028f01e002de41580801a0101020410c00000006851802b1038601e31902b701ce082f00054e01082c0101df0393029701e36a01a0200108000000019f018b01e5079701b20c02dc18784818010c2400092c016f01fa7603c87801e1019f01ba06010a1000060101050401040309000108008108000d0101000100
      (by decide) ⟨72, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block143 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 268 0x4030200061a010103008104000b74019101000874010566018d0401000004ab0b02b801f5081402b92301d0130005290107bd351501890d4101d801d801ab270610000501850103d610019202874601bc01c40201be010a1100050801050101070601040304030905000701010a1401018304010000010700810a00084001040373040100003b03b001ea1d6501b901860a0e14000510012002907c23019050160604010a00000001a86b6531371a019948302e02010c1f0009280102c70503c70102842801970508000000028c03ba01ba03d63330523e18190a1f00092d01099a02887066480d01ab01c8427d01010c000000018e03d301b6019201b6048a01f713082400140101000100
      (by decide) ⟨53, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block144 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block143 (.cons fangNineOnceNoAnchor1component_04Block142 (.nil)))
      14 262 0x4030200051b01e30401000004030403010400810d0007019b01db0100064a01da04020005420106ea06bc02d505a701df045f6117020a0000001c08fd0303dd04a130080869570180344c40300f0101122a000501a0010801880106510106019c01d204020000193204fd049201fe0201ac03a001c01400065701903b01cb0bef01ca0c0192563a4830190c000000472c07eb029801cc6002f90701803808010c2600050101052f01d34f048404d501b001e64028080d0005140103bd5401be01ce4f2b028804f901d8010a000000010800811800051c0107008103000c0101050f01c304010000000001910900050e0101900402000000006b02000004036a040200001300
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block145 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block138 (.cons fangNineOnceNoAnchor1component_04Block136 (.cons fangNineOnceNoAnchor1component_04Block137 (.nil))))
      17 115 0xa01890101b30200062701051b01e0684e5a09a301d70101b401be3f0a0f000c1a0193020100040005040104030903000e32018701000607016502010300061a0107fb02ba068b01c02901f701a604fb180324010c14000d14010106008104030907000c010105040104030800000000000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block146 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨73,2,true⟩],87,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 155 0x3a02d001fd1302b04801c103992e0e000517010601960101e7700684122503be3a115a010a0e00084501bc038303ee01b204a51b420b0c000626010691019004fb6406b06e5801b708000000018502fb018908910193039901ef4401010a000000040328000b320108008103000501010b300167025e0184018d019401e07901e25530190a050214000a11010106008104030907000a0101000100
      (by decide) ⟨43, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block147 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨73,2,true⟩],123,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 196 0x4030281040005080102800402000004030800081b011e480cf902d50192019c4902e84801d206010c0014000d018901c10201d3214304c87a04f602c403f824010a0501bf020300003003e37605fd02b107bf07018a302700074a0102cf02de7602ad03ed07e1028a19080f000c4001bb022a018b38028105b701843a01f230610a0501b5020300000595018901fe67019402e00d04e418010a2a0006100108008103000b01010001af0202df029e01bf019201bb02f3019707080501ad020300001b00
      (by decide) ⟨61, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block148 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨73,2,true⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block146 (.cons fangNineOnceNoAnchor1component_04Block147 (.nil)))
      13 276 0x501a801d24603b63502ab02cd018c2048010a00000004f905690192029401cc6101e6211921000651010601ce010712019d0100066a010901000501b601056a0185026306de01b4180c3b019d4b45245e0e6c23010110050183020300004002822905a0028902e7242101b5030a2d000516011404f006e8058020132401fc241e06010c0000001400127a017b020100000403040301040b00064401018d0202ab02922a03b7060190019001910805018b0206e302a91c4f063101ef018a06010a0501890205000001210af41b039202ef7e01d90800000001053e00060c0104030000010800810800080b0179020103000c01010616016f0202b0028101822c18411f0108050210000501010057020100000600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block149 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],115,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 300 0x4031c03d602ce05db38041201fe1001910a00000006d26d5d01d93c02f46c48180601de6c480201d61806040102142f0005010106018d0104b70208f279383305880285018701d824010c00000001051800050801136f0101a1020300056a01a00402000003b34502a1019502f7039b0190490800000002ea01ae03c51303841901b4120c062d01ab6c480184791000000001043400062301072b6f43058b04ef18018d030c000b370104030900010700810800110183019b0401000002aa22520199019701c06001029f1300051c01010800810000000002954528058701f802a6028e01a206010a0000003101e62309b3040401bc0430090701810c2d00053801061d017a03a905b202c32e32480c0601c66048225648120502121700180101000403018f040100000900
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block150 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 285 0x614203e618556a01e201863b0409010f000501d6018501c001ee780c080101880b483009573c0c0110000000643d03a353038c2901010822000a01de01955c04c72004019078025e05430d000501850103240591571601ee6d01080b000501c5010901b301c23b019002ff02a06c1c0701010a0000002404a4516c03c279281315100a00000001dc7502d74604c07d136c120c064701d901906c02c10202123a000801010d63016b02000004036a0402000009019e02820e0c061f2e4118781800053c015e01b301c84c080439343b182a370c00000001e601e030180c0606332d301818161a240b010112000000393d7b01e65406060190186513010c39000c01010710010a0e010107008100050005040104030903000c0101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block151 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 254 0x4bf4a0496038c33029301fc02c0040f0005019601028f03ba059e02f6121302f601c901a201d90a1300082c01bb028302a44707ae02b70394010800000005a34a04a95f02c401b54302da2e7401d822000901a4010108008104000b2a01930100052a01a503883a04822801b44405080c00051201090100060180010b720101890401000001bb01ec0c2d02c13201f02a06010a0000007c02cf0c028101af103a0620100e030c0000006105c3131d1a01d01e01900f0a0a3900092c0102f50401c10e01a21702c801910800000001f573028d06d40c2f5e038f5501cb24010c23000b1c0104030403090004030900010700810403091100100101000100
      (by decide) ⟨62, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block152 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩,⟨71,1,false⟩],181,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 224 0x40300800403010700810a00077d01d90100061301d80402030008700101c90200067a01c804020000091401fc02f75702891008018860603804030101100000005c04cb019e03c2636a1a01fc6012361701010e3000072b014a02a205d77f0194650801ca1620403f01010e0000006b5104a705b46d7b0c03803022000a4d010700810300050101083d01c3020000040301c20402000001e67d4001f001b101f33702a5301818010c0000000403090003c601d44f01bc029f6105a02c34010a3500071a0101f702a503d302bf4101b40c02c81a7e0e530c1300120101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block153 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],125,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block152 (.nil))
      14 211 0x502010304bc02d56001fe3201bb01e00dad17010a12000e4501bb0100061901ba0100082601010400810400052c01ab0100060d01aa04020000029d0700061f019c0100081f010901000d3b01028f0200050801028e04020400061d012625058f03cd03af06ff04ea120c010a1000050601061201040302000601010b5501e10401000057029901aa02c530028a396d0190010a00000001db02ab3e01c405d50c01d801870199226e010c2c00080c01070081030008130101d1020300050e01d00402030007010100040301b5040100000900
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block154 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],89,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block150 (.cons fangNineOnceNoAnchor1component_04Block149 (.nil)))
      14 192 0x40309000403090700092e01040301850401000045250703ba028702b90402a10800000004d84d08c54401d602b312010825000a018c0199018b7402ff7e7e4803b1080c00157c017d0100057e017c04020000019c01d801cb01ce01d00c01de24114e0d2424010e00000001ec02ca02e4019302c40901bb029036130a000000068d1904c2700c0501bf20246418010c00000001f501d204f00822721848240d0a0054001014010108008104000f010100730200000403720402000000000e00
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block155 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block145 (.cons fangNineOnceNoAnchor1component_04Block144 (.cons fangNineOnceNoAnchor1component_04Block141 (.cons fangNineOnceNoAnchor1component_04Block140 (.cons fangNineOnceNoAnchor1component_04Block139 (.cons fangNineOnceNoAnchor1component_04Block148 (.nil)))))))
      17 245 0x40300800403008008000611010e0101050401040308004402cc01de04b80d0280244801230a1b1400052901802601e4049702a201bb0102020d000552010901cc05fd02c704c701bf061375028e361100065601f201cd6904ff01900706000b000c01a00103a505fa01241f11590196170d6c250c0000005105a84001e3234102880b0d012000092e0186019734049005f208040184019c1779010c00000001c903fe03d805bf30038001a22922220a2600070b010108008104000a3a016b02028003b43a556001a602190805670260039301d51702951d040308056502052100060f0163020000040362040209000b0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block156 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 240 0x79401d402d1725806e0721c14010a0f000801f401ac03af03f95b07d72902ae0a0d0a0e00062c0107008103000b7b01b90401000004f102b702e80d2e019a2801b301d20501010c180006100105008103000d01a201a901000601a201a8040200004508a50127029903a10f040800000001994704a921018f506c02ec01d4050a240005060106160109000104008106000c0101055c01a3040100002905f90c0601964830181d280a3f02010e000000028801d3334d01dd271d2330110a2700071f010501c832018101b5050601cf019d01ae26010c000000040318000d010100019702000004030196040200000e00
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block157 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],169,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 293 0x3b70299573907f530482301250a00000001ed04c804744a01d96001c047170220000501960102c407b601c001c9120192029901060f00050196013701e701f14503bc018002e021080e000c4301fa05a904c26e01d8226c0917050a00000008d6018801f22002d74a12028201ab040a00000007a5029544018f10100180370920019f020c37000c4401070081000000000700053f01c504010000038c4e4144048d01ea2420019201011400075101038c5b4a0202029903b1019301010a0f00080101064701b90100064701b8040200002f018e018405d712222c01c058090a0000004b5a01cb02e001a61c018020180404010c28000a01010504010403090300051e0101b3020000040301b2040200005c5b061a029a01a702a6010819000c0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block158 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨37,1,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],241,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 215 0x4030403040301a401ac03924b09955c03842c01941500084a010401000d4a01b30100060801b2040200064201dd032d06db01c27b4703e0481701010c10000701a301019e0a029a019702906401d601010e00076801010800810005000a39019501000639019401000539010400810300052b019d0401000058049202cb690681019906100009330109010009250102890203000522018804020000018f1903b93e0183028c144818010a1400080101051c0102830401000003874802af01cb03e11601db551001810a00000004031c00090101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block159 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block157 (.cons fangNineOnceNoAnchor1component_04Block158 (.nil)))
      13 263 0x4030403068504b303866803d00401c0140194081001bc04010e1a000701a7010104020008410102c5020300051a01c404020300062601090100070101080c0102a304010400091601f10100061601040301060400061601051b01e50401000004030900010800810d00072501d50100062501d4040200003c0299029e039706d51d074b45010a14000a6d01cd0100066d01cc04020000617d028704bc02f8240101b4080000000403000000004901b42101c9018501eb0305012800072801049b243e049933155a0d05250a0d000624019746028c3c03ab019201fc01ae06010a10000d0101071101bf0100061101be040203000501010001a9020000040301a8040200000e00
      (by decide) ⟨59, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block160 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],193,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 191 0x40304030400072c01e50100062c01e40402000004aa03ae5f1e028401d86103b348490a15000666010309020007360101d7020000040301d604020000019602bd01d07a0c01e50c2f2a6006010c00000001d80203d1314d5f01833d032d00092601673a018402977702b83047190c000511010501c91603fa741b01e10e02010a0e000822019702ba0c105c01b778190800000002c6491102bc01ea1f0101081a00071901049f6d5502832401cc018f010190302f020c1200140101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block161 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],193,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 163 0x84f0109f90398069f02f84e4303a40b180e000701960101bc02f97e02d404b21804a80c0c6001be030c13000a0101107401f504010000050006020104030106008106000f5401dd0401030006290102c3020300054301c20402000001bd04bb0101d17803af30018402c401900180010c1a00052301000001bf019102d8710403df028402ca03b6010a0015000f1201b9040103000b010100040302a7040100000900
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block162 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩,⟨59,1,false⟩],371,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 275 0x403008004fd1c07c11103a4246c02ad081100086201b90100061101b804020300075101a90202000501c101a804020300064c0103fb020006018101fa040200007f04ff048a01ba03d501f90301081300052201090005a7049a04c43d02b10e04010800000000130010018701cd0100055a0103008001df069806c801d40302970924660402010c1500051601019901bf01b2079405ce2a01c62a06010a1100090101055d01e70100064e01e6040200054601010300810400092d01d10401000004981e2b039f03874f011010010a130007120104030903000b0101050d01ab0401000003c30700060f01c2040200000000039f020a00050e019e040200000108008100000403038f04011100090101000100
      (by decide) ⟨185, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block163 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],193,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block162 (.nil))
      14 161 0x403020008180104030200080199010edb04010400097f018001000c5b01080100065e0108e604327c01d906834302c0192562010a050100040304b30404000004031e00054601d54f02dd05a304dc02a001ad5319080f0006150101e106ba019b08d9150603840404010a00000013000d1f01e70100060801e604020000040304030403000000000f000a0e0103f70401040007010100040302f3040100000900
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block164 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],119,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block163 (.cons fangNineOnceNoAnchor1component_04Block161 (.cons fangNineOnceNoAnchor1component_04Block160 (.nil))))
      15 174 0x403040304bc2901c104ae3c0c028c1401d83b0d266a018f0101101b000601010a3a01fd0100063a01fc0100053a01de05c8795f01c101b34802a10c00074b019804e903019702aa02f40388703c0d0a001100095d01ef0100065d01ee04020000058f7d6101fd3a2701ed0d08110005150109001805e1230190111d04b7010800000000120007060104030403090500110101051301df040103000701010001c1020000040301c0040200000e00
      (by decide) ⟨59, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block165 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block155 (.cons fangNineOnceNoAnchor1component_04Block154 (.cons fangNineOnceNoAnchor1component_04Block153 (.cons fangNineOnceNoAnchor1component_04Block151 (.nil)))))
      21 233 0x403020007040180040303000621016302010000040307000604010800040304000506010c4f01b70100064f01b6040200000101ed04be05fa6601fc02ac4a5e018f01010c00000003e205a905875a02a1028d48019043571a250c00000001080081000037000a6701075301b1020200057001b00402000006ad01c002c22504217b2e02010a00000006b0300904d1220c0d257c03db0a00000007d7019a26480c01cb6126019a48195f233d480c090201011440000a0101070a01040309000107008108000c01010a0e0101a1040100000600080b017d0100080b01040359040105000b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block166 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 225 0x3001f005f74a5a02d6063001f00c11020c1100061701c002cd019702ed01ed029901d0621003100007690194706b0184049901fb02b202a034030f000653012201be02a802d001d50f45021602fa01d8370c00000000170012018901bb0401000004c40189350f01de6a23020811000614019501d71c1a02a60901800502010a0e00062701ec01b001d13007e2019b7301080d000c25010d330101ab020300053001aa04020300050101050401040309006d5201eb1b597b01a22302010a000013000d2101040301a50401000018141b334a7201901818010a14000c0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block167 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩,⟨53,1,false⟩],245,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 219 0x4037b01a47905bc01ba018401a81908000000623a06c502c60444100c018440202060210e00000002b0028705a539647f44460282240190010c3a0008010106019b011124015c1305d402ab019c18125f6760303001be030e13000c7501b904010000505801e201d705962d6c04bf01010a000016000b4101029b0200065d019a04020300074201a90100054201dc5e4102ee4620503010110a00000001ae01fc018603b6018d1401a30d081e000a010105040104030903000701010511018d0401000001080081028d0200000403028c04021400070101000100
      (by decide) ⟨122, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block168 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],245,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 214 0x701ab010306c30300102801071001830100081001064f0105d50401040006750104030200074901c10100060801c00100075c019b0286019a01d95803d504bf01b04d4340010c13000513014806cb01930593018001da2605080e0007019a010d018c01a30100061301a201000613010579018d01000608018c01000813010000048b04000608018a0402000004030403090001b304905d193f01803e03160006280103d402c603e91f072e0602a64602784818010e00000001d22701df01dc181003c0110823001e010100040303b9040100000900
      (by decide) ⟨122, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block169 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block166 (.nil))
      10 200 0x403048f01c5018502a402a101da02e17803c207140008018c0100000200073c019b04010300067a01028f020300052b018e04020004000e018801f70100060801f60402000634010700810004000546010281040100000407fc018002ad462c415808010a1400060a010800810300074c01ed0100062d01ec040200004b2401aa02a701cd02cd2602dd01df050a000000040300000403092000061f01e30100061f01e20402000517010403090004030907000801010001d3020000040301d20402000000001000
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block170 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],303,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 226 0x4030403010600810800053601e30100062301e2040203000601b90100000200073f01bb0401000001050081039f0b000613019e04020300084e0103810200061101800402000509010000039b020500050a019a04020300063501038104010000370a049f028801c303de421e02010a00000058048901d001e024624f040824000801010a3301e70401000002e9020800052601e804020000018c01c83f04d73101d80401a70901fd0a0000180006180107160102d104010400102701081b011102c75b018b02f0090401080c00050e010403040309000403090900140101000100
      (by decide) ⟨151, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block171 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],303,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 171 0x51a010004034ccb0426a7080005290126a504030400083301008004030400084c011bbb02000539011bba040ddf050005018c010ddd04040000040308000e3d011dc7040100000600050f01d3010006330113a7020005530113a604020000000008000814011191040100000403040300800c0008160110ed04010400070c01e70100080c0104030cc9040106000d01010009cf020000040309ce0404e9020100040304e7040400001800
      (by decide) ⟨151, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block172 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨53,1,false⟩],153,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block171 (.cons fangNineOnceNoAnchor1component_04Block170 (.nil)))
      12 129 0x4030200101d0109eb020005080109ea0200082d0108140106250107ff040104000a150106e1020005080106e0040300051901040300000400051101f9040100000403000005bd0b00061701bc04020300060101061b0105990200051b0105980402d1020100040302cc04040e000501010002af020000040302ae040200000e00
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block173 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block165 (.cons fangNineOnceNoAnchor1component_04Block164 (.cons fangNineOnceNoAnchor1component_04Block159 (.cons fangNineOnceNoAnchor1component_04Block156 (.nil)))))
      15 126 0x7560039241018408623248246c3c0c010e00000003d73b05aa5401b55516127e010a2200091e010403090004030900010600810403090f000d3a010403018104010000028e01c82301bd0601d0024e018e03170008150101b22c7a06fb02cd6c746103010a0e00130101060f017702000004037604020900050101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block174 : (⟨[⟨3,1,true⟩,⟨7,2,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],237,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 202 0x4030403000006d90800060801d80402000607019f0100053001069e0402000039048c01f902870180601804042b01d50180015f081801f8060201142200081701eb0100065401ea01000661010b3101cd04010300050701b9010005330105b8040200007001a6380680019103c9263050010a1500090101051101ab04010300074e01950100060d01940100050d0193020200051601920402000004030700072e01fd040100000403040309006e01a36f01d22202ca1301b0081800120101000403039f040100000900
      (by decide) ⟨118, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block175 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨37,1,true⟩,⟨43,2,false⟩,⟨47,1,false⟩],583,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 131 0x403040303d302c204fc4c15683e048230310a13000e3201c30100063201c20402030006450104031b0301c502861a5a09018d30010a00000013000e32010a8702000532010a86040200004501cc02b606a502a6018020010814000725010403020006010108130109b7020000040309b604020b0007010100040306cb040100000900
      (by decide) ⟨291, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block176 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],237,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block175 (.nil))
      14 232 0x924018001000c01c80110b9040804000601fd01089c0403000004030800085801051301f901000a46010d9102000508010d900200071f018001000821010c8b0401000007f9020900051401f8040200054c010c01990107e504010400050191010300000300055c01870401000036019f018c07823850380801bd01a320010c17000735010a5a0108c7020005390108c60402000062196703af01a301ee38028860210a1500050a010a3501069304010000040309090005100105ff020300050c01fe0402030008140105e1040104000d010100040304c70402a5020100040302a3040300001300
      (by decide) ⟨118, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block177 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],237,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 165 0xa10010403008004000c018f01208504108505000531011082040300000600051301800000210400063e0121a20200062b010a5e0112a904099d0201000403099404030e00050701b5010005080118b4040300050b01000000000fa30600050d010fa2040200000ab30800060f01b20100060f010a9f02000004030a9e04020b000f01010004030897040768375876322021018f1020410c0501000403048b040300001f00
      (by decide) ⟨118, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block178 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 257 0x3030f62613d200108000000018e470402e502d50c04d836630801d30501010e000000704f4d03c40189082806b030730a3100081e019103b12e01da5c090902c401a26c367901ca020e14000a100104008103000d7501a001ae0942018d01d85f7a0800000027100905880902f601a4050800000004a94802018e0193019f01ae090f2c00061201e301d64b5c300180594801900c00064601ed01b8080186018565100a561e3e050c00000003c90288034001a30951300e03200010340101c201e704c1038d0589048601ae6c09100005130102920903a802b16c039706893a36010a000012000f1e010403010700810403040309000403090f000e0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block179 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block173 (.cons fangNineOnceNoAnchor1component_04Block172 (.cons fangNineOnceNoAnchor1component_04Block169 (.cons fangNineOnceNoAnchor1component_04Block168 (.cons fangNineOnceNoAnchor1component_04Block167 (.nil))))))
      18 130 0x1701a9068f20180804020195652401910c0012000c2c0103930200062c016202b202f0480702ca02fa0802d401ee02010c1300050c010d3601e10401000004030403090a000501010f0d0102cd020300051001cc0402000005000a0e0102a90200080e01051101f50401030006110101990200000403019804020b00070101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block180 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block130 (.cons fangNineOnceNoAnchor1component_04Block92 (.cons fangNineOnceNoAnchor1component_04Block74 (.nil))))
      23 86 0x4035ff6d0d089010f9802f3030400890403040307000403070005d101f202b703d101a86402b4184801910a2c000b2c01010500810005000504010403090001080081080007010105040104030803001a0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block181 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 236 0x403201001fa028207ea4401d8341801910a1200095e010104008104000e01c6017d02000004037c04020000184004d402b10678127201a30e03010c1b00060c010801010504010403090003a602c7234703ac02800b192d570c010c00000001080081000000000183033405d37f04ca01c91808050a00000004bd0603df04b10e370c06019f01a536028f0c00000002fc070104bf029560660c0602fa01d8370c5a000b3001058707038102ad7405a60603aa060e0005150103df04de048f2c6d03be0290038d0190010a12001a010100650201a701a801a96e542d0801ac6c0b01010c0561020300001a00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block182 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 305 0x40305e33d048f05028806db01e60a02d0190a130010019301cf0100060193012101fe01b407c60284763860180d0005590106ad02e102a02e01d530018801cc01c0100005019b01140299038901a00393068002b8664e1212010c000000122a03de360c0601cf01b32e48018a070c27000b2b01039f03fd05e608043002a04107190a00001100060a010526010107008104000e0101051d0197040100000403040309000403090e00074401018902000004030188040200000000053e08a0070d01ac018f01d918010a00000028019707bc244e0803fa0187080000000d2b09b202c401d9046107083d000b21012f4a02db4203cd5602d901d924250a0000000108008116000b0101006d02029701a002a95c04174401dd08056b020497018b353c09019001bb3030010a050400002600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block183 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 234 0x403040300050006270187010006360104030900040305b802c801aa7d028601e00c058e6c3501a3010c1a000509010105008104000c01c00165020100000403010500810b00050101070401080004033ce99103d3948d01b6e4d70381fa95042ee306891800063f0104030e89e0b54ef5d8a141d199a734acdaad040199d90b810303008901c5f0d295f32eb9ea8d870280b3e684d101b4d8b2809b0408b3f31d9139000a420103fbe1890102c7b910890304008960f9dffd013aeba54d8b03041a00062001040331fcf19d1be1e9c910d4a5df05c6e1f504069b9d1986030300891c000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block184 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨83,1,false⟩],85,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 137 0x4030600075501b1020487049b04d92909038174018f01010a0501ad0203170008310103cf01aa019103c506af01c501d201de422a66070c001600102a017b0100055301093c0101050081000000007102010b00102901690204e165653248120c0601d81458487f591e07100567020319000f010100570201000500050401040308000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block185 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨79,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 344 0x403040304030600063e0102a5020005080102a4040204000501f5018803d303e103e401c5260380662a240c010c00000003b205029501e9018102b101fc05820605890a000000002c000701d8010901b101cd0401000005ca3103c101c570081126029d01d80c0803170005340101e601f602be03fb029c24120c06018a4e0190029e0101011000000001b87807d902c324120c060e01ca019001cc53020e310009510105ce01bb2f01aa04cd0504bb0c00056401068f02995402d501873f0c0602cb01c53c3d0c13000724012d6f0299058a01cc01c07c4401c0010a000000010815000537010300810300137b01bf040100000403048f03a3018d038101cf02d501eb01080018000606010614010b4c01a90401000001070081018f020c00053b018e0402000007049b1e01a501e802f201fe01840800000002b503aa1402b4038d018d24010825001201010004030181040100000900
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block186 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block185 (.nil))
      13 368 0x4035904b201f201a701a8019303be01f7140513000501dd01b803b902e93636038b6c039a01ee0e000502bd011b018403f001d1460288039803f848190a1100053801063e01490398028e02b201a0029a7403cd0800000002c103fa02e106019202ed276204900c6c010c25000734010701f301052e010a0101052b0195040100000183482108bc03807a02be01080000000108008100000107008100000000018125000510010180040204000647017702000004037604020000000003e302d76e6a131101b202ec221a0005130104d501a301b8310d01a302c42d1b250a000000019965019a7f01bf61202801d4050a22000b1e010e02ea01a901be038a600802c8460201d8250c13000b50016d0203b101de0c6c01e930091008056b020f4c019b029e02ba0801984430019c08050c05670205000002d5018d03ac33062e20038c01ae010a000000003d0005040104030903000a0101005b02685c01ab6e4101c70b010c010a0559020300001600
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block187 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 208 0x4030080000001f9080005080101f80402040006510103d903f401ae028302b90d69029a060f000801a2010a5a01990202e82715019a01e004ca019b2b02a0010a05019702029d36021a03c8019e5f7f02a04848010c05040000040304030101aa0193018e02a101ea06fa01d801d8028509010c004700053101082d0106290189020103000a0c01040302000c29017d02010000040309080005150101eb5701a9018b2b01b24602ef08010a10001201010067020a02b003de01df4f5324250805650203001400050401040308000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block188 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨71,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 256 0x403010700810600056001cb0401000001c41403921c5501ba01a101b4120c01de6c6c01d7010110000000019901a01a07f25f03de4e1602010a2f000722014e04a7018201fa0191038c01f604e21a130a000000001600146901bd0401000003a20b1b0bad0e1046030800000002a97601824b08b6195336240c01a7376c3601960c3630040101011600000001a27105e63f03f701d20602fa2a01ae3643000a6601050401040309000107008108000f58019d040100004101f101cb01b505ab019001fc240901880a00000005e6291501940397482f02082600091c010501a0250287035d04c003b001d8480190010c1300120101000403018d040100000900
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block189 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨71,1,false⟩],105,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 240 0x4030000040303ef08000874010080040300800000000002a1020d00050a01a004020300074f0193010005018f019702b3019902e73a01bc0d01d101d801884a071300075501e8048304b601e207302604a902010e00050189010901aa01124001028504010000040308000601820103b007ab03bc6606181f038e01c001db48250c13000d4b010e0101054401dd0401000006870e02c10a028b02b103834202f0050a00000003b903be04996801d71b51079531070a2900060101051f01010700810400052501b30100062501b2040200051d010403090004030907000e010100019f0200000403019e040200000e00
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block190 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block189 (.cons fangNineOnceNoAnchor1component_04Block188 (.nil)))
      13 177 0x276a03f35901d901f06a0390018c521a010c00000005ce0d01b6018c5803a001f30a2200077101070601040304030905000b5f010181020000040301800402000077029701c6040199494c018c01cc0d0a1d00051001377f0496231103b609050a000627010b03a302862d35028e0c02ca363601d2070c00000042039b049d6c01c04a029f600822001801010069021c0b01ae1703ed6c0607080567023701893c01df01e51f4805080565020500002300
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block191 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 281 0x40304030080040300000a00052301db0401000004030403090004030d000e02900103970200054001039604020000018f7004ee03b5039301b5028401b002030a00000002d002f71604ae6001c4018c1f01c50d0a2c000801d901050081000002b9020800052b01b80402000601cb01db03d2068e10540802a401916e150b020c1100050c010d2501990401000006a402e91a0802bc620c3101ad48018f020c17000d27010293040100002501f406d601a90c080460111f781701010e18000b0101055c01ff0401000007a201b301901975234331018b1200071301742105ab01fb234e02dd70020c000714015c1445028807b8039b01b73303010a0f0005080104030903001001010001eb020000040301ea040200000e00
      (by decide) ⟨74, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block192 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,2,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨59,1,false⟩],149,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 104 0x4030400081601081c010bfd0200084a010403008004000e5f0107df0200081c01051801800100080101050801cb010006120104030200093101e50401000004030080000002b7020e00051e01b6040203000812010901000e0101000403029d040100000900
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block193 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block190 (.cons fangNineOnceNoAnchor1component_04Block187 (.cons fangNineOnceNoAnchor1component_04Block186 (.cons fangNineOnceNoAnchor1component_04Block184 (.cons fangNineOnceNoAnchor1component_04Block183 (.cons fangNineOnceNoAnchor1component_04Block182 (.cons fangNineOnceNoAnchor1component_04Block181 (.nil))))))))
      23 60 0x4030403008004030403080004030e00101d0103bd1c2d02cf6003f702a103f9080e0006010105040104030900010700810403090b00260101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block194 : (⟨[⟨3,1,true⟩,⟨7,3,false⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨53,1,false⟩],205,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 122 0x61b01040302000c39010dc50406ed02020700052e010302ea038701b27002f03024080190346030121e01c001101800070e010e2c0104d50200062c01385c2f6b7a01af0460029e030a0d000710010900000004000d2401ed0100060e01071601eb0401000004030080090009010100040303a3040100000900
      (by decide) ⟨102, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block195 : (⟨[⟨3,1,true⟩,⟨7,2,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨53,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block194 (.nil))
      12 226 0x200077f018001000801a70108c3040104000507018f0100050801068e040204000801b50105b9020005170105b8040204000d7301e70100063a01e60402000601b801b402ad14038203bd04e703890191080f00087e010500810300083a0103a7020005080103a6040300050f0108570102ef020300052501ee040200005f01fc0403fd02a601e80190030813000b0101070a01c5040103000625010285040100005903fe2b01f5080401d825018301c10a1600050a01060101052301ef040100000403040309000403090e000c01010001cd020000040301cc040200000e00
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block196 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨47,1,false⟩],49,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 135 0x580804030197430401dd3a642c010c0000005c1801bd019503a91201fe130800000002b1028a029a01a901c8012202080000001701b901af02bf01b5050640000d2a01040304030403090004030900010d000935010107008104030907000701010821013b0201000001957c083601983e603017020a000000020800811900070101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block197 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block195 (.cons fangNineOnceNoAnchor1component_04Block193 (.cons fangNineOnceNoAnchor1component_04Block192 (.cons fangNineOnceNoAnchor1component_04Block191 (.nil)))))
      18 163 0x403010500810600072201eb040100005a03bc01b103c059021e058f081200102a01c9040100000403090063028c710cb2020291019f010816000f0101054101a5040100004d01c5212e1603b203af02081100062301ff0289475c10120c06019048246c24250e11000501010c3e0101950200000403019404020b00081d0102e1028948028b02b501b0702508000000010800811500080a01040302000b0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block198 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,2,true⟩,⟨43,1,false⟩],55,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 221 0x186019b5202dd03912a24250800000f000701a6010304a808b33f7c2312020800000005079d02a602c6028c018001d603b11d00051d010c01b401db05a54a04d401a702dd51520c0008019b0105580106540199180201b001944a2c1b02f5018202c4010c00000003b33a02049e2302ff01e502c301c6130a00000001e90492049c6d01bc01b803eb01a202c4010a3c000d1a010107008100050005040104030903000601010b2d01430201000043082e040282019001d0440a030a000000088f246701f75c02b90901080000002500080a0104030200070101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block199 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨41,1,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block197 (.cons fangNineOnceNoAnchor1component_04Block196 (.cons fangNineOnceNoAnchor1component_04Block198 (.nil))))
      18 202 0x403362f00823de99cd30109e4a314c10304008904030717000b2401061e0179a7043ced05000553013cd3040304001001ab010d97020006019701370251507f053625232f01010a050e000744010e7e0102af83030005240102af82040197cb02010004030197c1040411000530010301000643010c9b02000521010c9a040204000c44010aef0401040006200104a7020000040304a60402000007d5187b1501a026650186081900050801091401df01000614010c1001038b04010400090101050401040307000400
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangNineOnceNoAnchor1component_04Block200 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block68 (.cons fangNineOnceNoAnchor1component_04Block67 (.cons fangNineOnceNoAnchor1component_04Block50 (.cons fangNineOnceNoAnchor1component_04Block49 (.cons fangNineOnceNoAnchor1component_04Block46 (.cons fangNineOnceNoAnchor1component_04Block45 (.cons fangNineOnceNoAnchor1component_04Block44 (.nil))))))))
      24 161 0x18fa992870107d9eb1383030400893f818ba901069fea12990304008925f69ea1015b8206bd02cb030400892c00090101070190010a8a018e03c12e1101d905f34004c802a91b010c14000f33010107008104000c2b015f020100000000018b05c6261b01ef2e03bf0408140006010105040104030903000b1f0151020f4d01b101a0567c01901810090a054f0203140011010105040104030600000000000800
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem fangNineOnceNoAnchor1component_04Block201 : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons fangNineOnceNoAnchor1component_04Block200 (.cons fangNineOnceNoAnchor1component_04Block199 (.cons fangNineOnceNoAnchor1component_04Block180 (.cons fangNineOnceNoAnchor1component_04Block179 (.cons fangNineOnceNoAnchor1component_04Block178 (.cons fangNineOnceNoAnchor1component_04Block177 (.cons fangNineOnceNoAnchor1component_04Block176 (.cons fangNineOnceNoAnchor1component_04Block174 (.nil)))))))))
      20 131 0x403038b0400050801038a040204000a4e0102d10200060d01d00402000002c70700061b01c604020004000a30019d0401000002b5020800052301b404020000280c04af3106481401e801b1040a1300050a01090000000400070a018f04010300061601028904010400101e01040301ed047f02010004037604030e00110101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
end

theorem fangNineOnceNoAnchor1component_04_closed : (⟨[⟨3,1,true⟩,⟨7,1,false⟩,⟨13,2,true⟩,⟨17,1,false⟩,⟨23,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangNineOnceNoAnchor1component_04Block201

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  change rawFangClosedBelow [(3, 1, true), (7, 1, false), (13, 2, true), (17, 1, false), (23, 1, false)] 33 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangNineOnceNoAnchor1component_04_closed
