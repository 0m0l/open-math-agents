import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1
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
  private theorem fangEightIntervalAt1433component_01Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩,⟨1553,1,false⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 826 0x94e010f0601010107102e17020101320e010501021213000d4c0113071815180e080202011701160119011011000a4e010b02ab01d30100051e01cb02170402061909260f01020715032b020410050200000cc7020100000cbf1f000504d901010c051c03290403112e02040301120502110012068e0101070081000c972cbb098607e39aec81a303c4af8e97ed028fb5eef4db018e968fb78540cfefdeeb26e38fec8d0cf6aff9af0ab5b6e89509ceb2bfbd03bcbcf887039a90eabf028ad7e1d101afe2d29b58f2cb9b28b48af5189fa0930cd9c1cd07babeb903bba9950193e3870188adbf6df3c524d19724bf9115fdc109feef06de8503aaa50185000501d2013cf321cb200c9707001a01d201d1010100000304350c0c0e01020202260802120406100000001c031d13052b0201010115250c030e28000b0388019f2cc3098603c6d89ee1c50290e892bac3018ef3c0c39d40faa8fbd326fccbe3e50cfeeecbf70abca2d3ad09d4dad49503bee0f18f039c9e9c87028c86f78901b0d68c8359acfd8328ced08d18af96bb0ce1eda507bfb1b103bdccad0194c48f018987876ebbdd24e99f24bf91168bf90a85b706de8503acbd79000601a6019b21cb1f0c9f06001a01a601c901000502fc010ca32cc7098603c7ece786b10291c1a49db7018fa29989a9418fc5ca872789a9dfd10d838df59b0abfd8c8f909d7eedec103bff2edd3039da4f4eb028cdec1e501b18fe8f759ca95f728dbf2d918b791cf0ce6839107c1eaed03beddf90194f4d30189b3eb6edfe924f5a324bf911693950a88db06de8503adc97a000601d601af21cb1f0ca306001a01d601c5010100001804010118090f18120201010101171501030f04010103011800000041030202181701130302140202181402020b0a0201011638000a01a1010cab2ccf0986018fffca95c141b9fee6ef27a2e5d7a90d8bccc7e30ac6c4b49109de96f39903c296e6db039fb2a6b3028e8dd79d01b283a2df5a84c7df28f6b7f118c787f70ceeaee907c6dde503c181910195d5db018a8db36fa881258dab24bf9116a1cd0a8fa306de8503afe101eb8d7b933dd721cb1d0cab0c910b990983038101e701a5694d372321150f0b07050301130cbd0101019700150101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1549,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 1137 0xcdd02000c912cb1098607dce9deb6d103c1bbd9bbdf028dd782bdb9018da1b287e7409ae89ae926c3a4f6bf0cebe1d2950aacf0829709c9d4affb03b9d080dd0398c6e5a90288fce6eb01af8c86ed58a9ccf92892f4b7188baca10ccf8aff07b6e89f03b8bd970192e9dd0187eaa96dbdb324bf9124b38d15f2d709f9f906de8503a8d30184000601af01d521cb200c9106001a01af01dc010200000cd702000c972cb7098607e0d2dec5d703c399fcb6f9028edcb187af018de79fe5b140bac8d0ff26d6abca990cf28ec3b30ab1ff9a8109ceb2bfbd03bbaab3ab039a90eabf0289ffebcd01afe2d29b58d5a3ef28a6e1e11897a1870cd5a9d907babeb903ba97810193b2ab0188adbf6df3c524d19724b38d15fdc109feef06de8503aaa50189000501de013cf321cb200c9707001a01de01d6010200000402012d0201175b19020101190a0e0c01060518000501de01021403014915034301010101140425220207090303031617000b01e4019f2cbf098603c5c2ab85f102908e99e9f7018ec4b28ce940e4f3eec726efdf8f910cfacaafdb0ab8e8e4b909d4dad49503bdcdcc93039c9e9c87028baec7a501b0d68c83598fc2b728c19e9918a7928f0cddd2d154000501e401bcb9b901949393018987876ebbdd24e99f24b38d168bf90a85b706de8503acbd20000601e4019b21cb1f0c9f06001a01e401cd010100000e0103010301180f320e000501de010129041a010114000000100102010201191701220402030301011305100301020215010101011c27000b01ee01a32cc3098603c6d6c2adad0290e78e9b9b018ef2fba0c540fa89bdab26fcb8f1cd0cfee8a5ef0abc9dc9d509d7eedec103bedf98c7039da4f4eb028c85f59101b18fe8f759acd1db28cebcb518af8ad30ce1e78d54000501e801bdcad50194c3c70189b3eb6edfe924f5a324b38d1693950a88db06de8503adc920000601e801af21cb1f0ca306001a01e801c901000501e801010101030101010201010101012305010301021f1400070a0132011e04010501020101032d300330012c000000010215051e060c130332100305010e23000b01d901ab2ccb0986029298f6fde3018fd08dc7fd41a4b4daf32795ecb6c50d87a492970ac387948d09de96f39903c182b1af039fb2a6b3028db4d0e901b283a2df59e6f0a328e8f8ed18befbdb0cea908507b4aee303bfed8d0195a4af018a8db36fa881258dab24b38d16a1cd0a8fa306de8503afe101eb8d7b933dd721cb1e0cab7f001a01d301c10101000002021009120104010b0a03482b051831100000001900050f01150101010c06030201850601020201130513050c0b021a17000a01a1010caf2ccf0986018ffed6dbd941b9caa9d727a2c699810d8bc288ab0ac6bbf9a909e1aafdc503c293fde303a0b8ff97028e8bfed501b2bcffd35a83ffc728f6978918c6f49f0ceea4c107c997a103c0fea90195d4e3018aba976fcc8d2599af24b38d16a8e90eb79d07a3e903b0ed01fe917b933deb21cb1d0caf0c8d0b990983038101e701a5694d372321150f0b07050301130cbd0101019700190101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩],1551,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block0 (.nil))
      14 618 0x71e01c10100081e010f1f01c50202000601be01010100060488011003f5019f2cc9098603c8b98cab830291ef87b3b5018fba9694eb419ab8cfa5278feee2e30d85a4f6a10ac1b9b9db09d4dad49503c0bde8c9039c9e9c87028d8bbedf01b0d68c8359d994f528e2dafb18bb9cfd0ce895a307bfb1b103bfa8db01958dc9018987876ebbdd24e99f24d197168bf90a85b706de8503acbd79000601a3019b21cb1f0c9f06001a01a301c3010100000cbf07000502e401cd09860292c8c5a0e1018fe985e6bf41afdfdd91279cd384d70d89c6ac9d0ac4f187ef23000602e401c1d0ada504000602e4018de3b4e304000502e40159f6bca128f0848f18c39c890cecad9710000502e401c0baef0195bea507000b02e401d19702001802e4011a019d01be010203000701c101ab2cd509860190c6e589e741daadf8e927b69bc8bf0d928998950acbe0a49709de96f39903c3f5b6dd039fb2a6b3028f93a0eb01b283a2df5ab18af9298ad6b718d39aa10cf4dcff07c6dde503c2df9701969fdd018a8db36fa881258dab24d19716a1cd0a8fa306de8503afe16d000601c701d721cb1d0cab0c9708001b01c7010c0101130a010101000601ad010cb702000ca32cd509860293fcf1a5990190c7c1b88741dad7f6c927b6b4e0df0d9291caf50acbe786b709d7eedec103c3f7d7bd039da4f4eb028f94ce8b01b18fe8f75ab1c4d9298af0d718d3aa810cf4e59f07c1eaed03c2e1b70196a0bd0189b3eb6edfe924f5a324e99f1693950a88db06de8503adc901eb8d7b933daf21cb1e0ca30c9f0b990983038101e701a5694d372321150f0b07050301130cb6010200000107008101a700130101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1543,1,false⟩],1545,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 1189 0xce90200050601e50100050601df0100050601d5020103000505fb010100000cc9020a0b020101420716010117120501010c0106020414050200000cc50222001509ee010b079301e902000c8d2ca7098607d6bade9dc703bec99f9989028bf8dfc29f018cacfb96c13fe5f295ef26a3c4c0a90ce196eae30aa4ac859109c6c0a5cf03b6e481db0397c08cc50287a2b49d01aed2a9f957e0e6df27f1e8f117f7bef70cc4d7e95e000501ac01b5d2910191f0db0187bdc56d99a724b38d24a18715ebbb09f6d506de8503a7c720000601ac01c121cb200c8d06001a01ac01e801020000000c912cab098607d8ffbcd6d303bfdced84bd028cd1a7e98b018cdbad9ed53ffafda59b26b097fcdd0ce5b2d49f0aa7df91e509c9d4affb03b7f585f70398c6e5a90287f9b6e101af8c86ed57fde7cb27ff80c517ffb3c30cc8ea9d61000501af01b6e2e50192a0f70187eaa96dbdb324bf9124a18715f2d709f9f906de8503a8d320000601af01d521cb200c9106001a01af01e3010100000cdd02000c972cb1098607dce6caaca503c1baa1e5cb028dd694a3ad018da0f8aaf3409acdfc9d26c39597ab0cebdcb2b90aacebe4e309ceb2bfbd03b9cecca1039a90eabf0288fbfac701afe2d29b58a9a8ed2892e483188ba2b50ccf85eb07b0d8c903b8bbe30192e9a10188adbf6df3c524d19724a18715fdc109feef06de8503aaa501eb8d7b933cf321cb200c970195001a01ad01dc01020000010700810cd502000c9f2cb9098603c3e1bdbcb3028f87a4f185018dfddcbb9b40c4e49af526dcbc90930cf49485b10ab3d1fe8b09d4dad49503bbf0d4d9039c9e9c87028aa9ffcf01b0d68c8358e3aac528ad93ab189b8bcd0cd7aad307bfb1b103badd8b0193c9d9018987876ebbdd24e99f24a187168bf97e000701a901acbd02000601a9019b21cb1f0c9f06001a01a901d4010200000cd102000ca32cbd098603c4f58ba7e7028fdfed97f1018eac8ec3af40d9efaaa126e98fccc70cf8afeeed0ab7858adf09d7eedec103bd81d8f5039da4f4eb028b81829301b18fe8f75980abb128baaaff18a380990cdbbd8707c1eaed03bbeddf0193f9f50189b3eb6edfe924f5a324a1871693957a000701d201adc902000601d201af21cb1f0ca306001a01d201d00102000015010118251e0201010114050f04020a0c0612000000070301011918130515020116011407140102122e000a02c7010cab2cc50986029190fde5c9018f88f2d3d7418485c8f92782b6c5af0d80e7c1e50abdeba48709de96f39903bfa3e1ad039fb2a6b3028caf879b01b283a2df59baad8928d4daa718b2e9b10ce3e1ef07c6dde503be8f870194daad018a8db36fa881258dab24a18716a1cd6b000701a001afe102000601a001d721cb1e0cab06001a01a001c701000501a0010caf2cc909860291e9c68cb5018fb7a4dbeb419990d8a5278f8a81e30d8583aba10ac19eb0db09e1aafdc503c0b4e5c903a0b8ff97028d8689df01b2bcffd359d7adf528e1f1fb18baddfd0ce7f4a307c997a103bf9fdb01958ac9018aba976fcc8d2599af24a18716a8e90eb79d07a09b03b0ed01fd937b933deb21cb1e0caf0c870b990983038101e701a5694d372321150f0b07050301130cc30101019d001f0101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩],1545,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block2 (.cons fangEightIntervalAt1433component_01Block1 (.nil)))
      18 225 0xcdf02000d0182011105011702370b01022e020c0f010e0f00070186011d02260a2e18180102090202040403011011000701880104040d0d0115032504071008200d030110110007018c010d040501302c02010101180b041f01021011001c0192010cdd0200050601d7020100000ccf02180911011811030201310c010301010102041a00061a01cb02010202020311071515061105010117011819121500051c01c302150601173b04010202020101012702160205010214050200000cbf020205010101020317011817015c1a01011107100817021605023700210101000100
      (by decide) ⟨772, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1531,2,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 77 0xcfd0200050601f70100050601f30100050601eb0100050601e30100050601df0100051d01d7021711190101020327061a01010c050cd5020300000cd1020100000cc302012000250101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1531,1,false⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block5 (.nil))
      21 1277 0xcfd02000c872c9509860aac9382e19d07cb85b59cd103b9b180f5df0288ea9a93b9018adc99f1e73f878090e925eaccf0bf0cce99d0950a95868c9709c1e2968d03b1d7aedd0395f687af02849ae8eb01adfbdecb56dea2f927b6beb717d3f2a10cb284ff65000501ac01b0c797019097dd0186faaf6ce39524a18723fcfb15e0d109f1df0798ff03a5f520000601ac01a321cb210c8706001a01ac01fc0100060487018d2c9b098607cee8ddffbb03bb8cd9a2d50289ee82aeb3018ba19fdbad3fa6b1a9c325fdb798f50cd4bd88a70a9a8dd5bd09c6c0a5cf03b3af9cbf0397c08cc502859caad901aed2a9f95789b8f327ca8e9d17dfd5ab0cb89ab55a000501ac01b29ebd0190dfbf0187bdc56d99a724b38d23fcfb15ebbb17000701ac01a7c702000601ac01c121cb200c8d06001a01ac01f5010006048701912c9f098607d1aaf996d703bc9f9495f9028ac5f2c0af018bcfa3ccb13fbba7b9ff2689fe89990cd8d4d8b30a9dbdb18109c9d4affb03b4bf90ab0398c6e5a90285f2d6cd01af8c86ed57a69cef27d798e117e7c2870cbca8d95a000501af01b3ae8101918fab0187eaa96dbdb324bf9123fcfb15f2d717000701af01a8d302000601af01d521cb200c9106001a01af01f1010100000ceb02000c972ca5098607d58ea1f9c103bdfaecc2ef028bc9dadba9018c94a9b5f73fdad8d2d9269ce8b1cf0cdef890c50aa2c4faa709ceb2bfbd03b696fe8d039a90eabf0286f498bb01afe2d29b57d1b2e927eae8c717f3a5910cc2be8f64000501ac01b585a70191d78d0188adbf6df3c524d19723fcfb15fdc117000701ac01aaa502000501ac013cf321cb200c9707001a01ac01ea01020000000c9f2cad098607da92d8a7f903c09fe2a9b7028cf9baffa1018cf0b197ff4084c4f3d126b5f692970ce7a7b0dd0aa9a4b1af09d4dad49503b8b6e5e5039c9e9c870288a0f0a301b0d68c83588afae12884fdcf1882fec90ccadad761000501ac01b7a4af0192b6e5018987876ebbdd24e99f23fcfb168bf917000701ac01acbd02000601ac019b21cb200c9f06001a01ac01e101010000000ca32cb1098607dcd4f3bf9503c1b29d9cdb028dd1ab919d018d9eb589834099bb848d26c2bd82bb0cebbf80e90aacd48cf309d7eedec103b9c6d9d1039da4f4eb0288f79c9701b18fe8f758a7dedd28928893188aeba50ccee8fb61000501ad01b8b3f30192e6d10189b3eb6edfe924f5a323fcfb16939517000701ad01adc902000601ad01af21cb200ca306001a01ad01dd01010000010700810cd502000cab2cb9098603c3d79383a3028f818bb595018dfabceb8b40c3a7a58526dbcae3830cf3eea1810ab3b3c3fb09de96f39903bbe6c1a9039fb2a6b3028aa3f3ff01b283a2df58e1a6d528ac9d9b189ac4dd0cd785c362000501a901bad2fb0193c6a9018a8db36fa881258dab23fcfb16a1cd17000701a901afe102000601a901d721cb1f0cab06001a01a901d401000501a901d102000caf2cbd098603c4e9cdf6c7028fd8fbc791018ea8c0dc8f40d89db5c126e891d3a70cf885f18d0ab6e39fbf09e1aafdc503bcf6b59503a0b8ff97028afa9ff301b2bcffd358fe8ad128b9a7df18a2b1b90cdb93e707a9ac9503bbe2bf0193f695018aba976fcc8d2599af23fcfb16a8e90eb79d0798ff03b0ed01fb977b933deb21cb1f0caf0bfb0b990983038101e701a5694d372321150f0b07050301130cd0010200000cc3020201011835130c0203010a050cc1020301bb00270101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1523,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1634 0xd9502000bfb2c8109860a9afe8fa08107bebaada8c503b3d4dab5ab0285b2e9b9cd0188f686bcd33e9eb1bebd25abeabf8b0cb9a3bfd90a8497c2c309b8a5f78903ac87ebc10392e1fd830280eb8da701accec7ef55ceaf8d26f589e317acd2d50c9dbdcb05c7cac503aaf9c3018ea8c10185f4836bf6f123fcfb23e4f315cafd09e7f30798ff03a2d101fb977b933be721cb210bfb0196001a01b50194010200000d8702000c872c8d09860aa59dafdce507c5fbf8aab903b789e59ef70287b989c5e10189ffb5e1bf3edce9f29125d1a5f7d70cc5e1fd9d0a8e9ff2ef09c1e2968d03afb5a6a50395f687af0282ece3e301adfbdecb56a4a1a1279c8f8f17c489890ca9e0976a000501d401aea5ef018fb7a50186faaf6ce39524a18723e4f315e0d109f1df07949703a5f520000601d401a321cb210c8706001901d4010d860102000003011939060405220902030c07060e000000080e19191206212201021a010c0026000a0af5018d2c93098607c9dcddebb303b8e4aad3dd0288bc99cbeb018ac48db3f53efc868bfb25e483d3fd0ccc819bff0a93a48b8509c6c0a5cf03b18c83d70397c08cc50283edcf8101aed2a9f956cf9aab27afd1e517cfe4a30caff1bd5a000501af01affc85018ffed70187bdc56d99a724b38d23e4f315ebbb09f6d507949703a7c720000601af01c121cb200c8d06001a01af01ff01000502db01fb02000c912c97098607cc9da1c1af03b9f683cca1028993cefac7018af1f2c0993f90ee9d9725f0c291c10cd09685eb0a96d1c5e909c9d4affb03b29b97a30398c6e5a90284c3c19501af8c86ed56ebeb8727bcd3c917d7cbdf0cb3fd815e000501ac01b18ae90190aea30187eaa96dbdb324bf9123e4f315f2d709f9f907949703a8d320000601ac01d521cb200c9106001a01ac01fa010006048a01972c9d098607cffe8782a903bbd0c98187028a96df80d1018bb6ca92cf3fb08ab78126839fede70cd6b5a4cd0a9bd5ddff09ceb2bfbd03b3f1f4d5039a90eabf0285c4acb301afe2d29b5796e49127d0969f17e3a6f90cba8ea75a000501af01b2e0ff0190f5d50188adbf6df3c524d19723e4f315fdc109feef07949703aaa520000501af013cf321cb200c9707001a01af01f3010100000ceb02000c9f2ca5098607d4ff8eaea103bdf3faf28f028bc5c9de89018c9294ab973fd9dad9b9269c9ce8ef0cdedef8a50aa2b0d3c709d4dad49503b6909bed039c9e9c870286f090db01b0d68c8357d085c927ea99e717f2f5f10cc2a5af64000501af01b4fec70191d4ed018987876ebbdd24e99f23e4f3168bf917000701af01acbd02000601af019b21cb200c9f06001a01af01ea010200000ce702000ca32ca9098607d7bfd2849d03bf85d3ead3028c9cff8ce5018cbff9b7bb3feec2ead526a8dba6b30ce2f3e2910aa5de8eab09d7eedec103b79fafb9039da4f4eb0287c682ef01b18fe8f757ecd6a527f79bcb17faddad0cc6b0f364000501a601b68dab019284b90189b3eb6edfe924f5a323e4f316939517000701a601adc902000601a601af21cb200ca306001a01a601e601020000000cab2cb1098603c1a985dbdb028dcbe9ea9d018d9bc3d0834098938d8d26c1d8a1bb0ceb9db5e90aacb983f309de96f39903b9bdd6d1039fb2a6b30288f1e79701b283a2df58a5f7dd28919f93188aaca50ccec7fb5b000501a601b8aaf30192e3d1018a8db36fa881258dab23e4f316a1cd17000701a601afe102000601a601d721cb1f0cab06001a01a601dd01000601a601af2cb5098603c2baded49f028ea39f98f9018dc9a8dca740acfb9ea926ce96deff0cefb29fd50aafe6bed709e1aafdc503baccea9d03a0b8ff970289c7d9ab01b2bcffd358c2c8b9289ea0f7189293e10cd2d3bf540005019a01b9b9d70193939d018aba976fcc8d2599af23e4f316a8e90eb79d07949703b0ed01f9ef7b933deb21cb1f0caf2c001a019b01d901010000000cbd2cc30986018ee9cac7a540f5e7dacb26f9f1b6ad0cfdfb928f0abbc5ccb509ecb1a1df03bec1eee703a490b5f5028bf4a8f101b48784e959a6e2fb28cbe79518adbdf30ce0fbed07a4b99d03bdadb50194b9e7018bd6f570cab725c3bd23e4f316c28b0eb79d07c0d903b4d70286810182f13eb121cb1d0cbd0bf30b990983038101e701a5694d372321150f0b07050301130ccb01010000180401182f010627020d070401010e0000001401021a160e0c18140e090401190e01c100090d010cc7020104002d0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1433component_01Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1523,1,false⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block7 (.nil))
      25 127 0xd95020005060187020100000d81020602020101500203030212000645011701110401010c08020102011c050200000cfb1300050601f50100050601ed0100050601e70100050601df0100050601db0100050601cd020100000cc90203020a0005010101121e12075c130204010130010f02070118050214002f0101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩],1525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block4 (.cons fangEightIntervalAt1433component_01Block3 (.cons fangEightIntervalAt1433component_01Block6 (.nil))))
      23 138 0xcfd0200050601f70100050601f30100050601eb0100050601e301000b5f01d7021523184106011302010105040b02020210050cd5020300000cd31c00053201c301002a64010ce90200050601e50100050601df0100050601d50100050601d1020100000cc90207110716010111047434030405060107010112050200000cc502012300270101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1511,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2091 0x402010302010102010116030c060103010185060301010113041915041c00000013030515181615020101011816010d04030202021436000b01e201f32bed09860a89f4d9908507b1f7dafad903adfc9ddad70281fdded0810187918cff9f3db6a8e8b124edb28bb70ca4bbaebd09f3b49ccf09b1fde2b103a6bc89c50390d4cbbb01fdbdd2c34b000601e201bf9bc126b480ef1785cda90c8983f705bea4d903a5afcf018cbac501859abb6baed923e4f323c0e715bcc509e1ab07949703a0b901f9ef7b933bbf21cb210bf340001a01e201ad010100000406041d15030a0e730201140613180610000000030202180111020418551f05132902090101122c000a07b2010bfb2bf509860a90d7fd92bd07b6f3dbe2f103b09da9dbbf0283ab9983d90187ebfae9c73ddfcf8d89258695ee9f0cacdccfb509fa88aff709b8a5f78903a8d88ffd0392e1fd8301fee889cb01aaadf7ab54f8839926cdea9717958cc10c9192df05c1fcf103a7caf7018d98fd0185f4836bf6f123fcfb23c0e715cafd09e7f30798ff03a2d101fb977b933be721cb210bfb0192001a01b501a3010100000d9502000c872c8109860a9aecf3969107beaddcff9503b3cefbdcdb0285afb0d19d0188f49fc9833e9dc8c48d25ababc2bb0cb98ec0e90a8486ccf309c1e2968d03ac8299d10395f687af0280e7dc9701adfbdecb55cd9edd26f4c89317acaba50c9da8fb6a000501b201aaf3f3018ea6d10186faaf6ce39524a18723c0e715e0d109f1df078cfb03a5f520000601b201a321cb210c8706001a01b2019401000607a8018d2c8709860a9ff7ae97fb07c28addcda703b5a7e4dda90286b1bcb7ff0189b8b1f8e13ebcc59fcf25bdf6acc90cbfa7b9c30a8985dbb109c6c0a5cf03add79ebb0397c08cc50281e7c5bd01aed2a9f955f7ecbf2787f79117b7fad70ca3b48960000501b201acc8b1018eedbb0187bdc56d99a724b38d23c0e715ebbb09f6d5078cfb03a7c720000601b201c121cb210c8d06001a01b2018d01000607a301912c8b09860aa3a980999707c4c8de81b303b6b8aadddd02878899d1eb0189e5e8edf53ed198b1fb25caa89dfd0cc3b889ff0a8cafe58509c9d4affb03aee5a1d70398c6e5a90282bce18101af8c86ed5694a0ab2794ebe517bfdaa30ca7bbbd60000501b301add685018f9cd70187eaa96dbdb324bf9123c0e715f2d709f9f9078cfb03a8d320000601b301d521cb210c9106001a01b30189010103000608bc010d8302000c972c91098607c8a5decfc503b89193deab02888aa5b8cd018aa9fb9dd33ef0958dbd25dcf3888b0cc9d182d90a91aef3c309ceb2bfbd03b0baa6c1039a90eabf0283bccaa701afe2d29b56beee8d27a89ae317cba9d50cadc6cb5f000501e001afaac3018fe3c10188adbf6df3c524d19723c0e715fdc109feef078cfb03aaa501f7f37b933cf321cb200c972c001901e1010d82010200001202020315211204131916010117010110000000061b0005010101191701134d2c0202150316021602011611000a08b5010c9f2c99098607cda1dfb7dd03bab29fdf930289b7dfeca5018b84e987fb3f99bbb29525f5d6eaf30cd1f2a3d10a988386eb09d4dad49503b2d6acf9039c9e9c870284e781af01b0d68c8356f7d5e527c2848b17dae8ed0cb5d5b35b000501b001b1c5eb0190c1f9018987876ebbdd24e99f23c0e7168bf90eb79d07aed303acbd02818b0181ed3d9b21cb200c9f2d001a01b001f9010005048401f502000ca32c9d098607cfdfdfebe903bbc2e5dfc7028a8ebd8691018bb29ffd8f3fae8ec4c1268288dca70cd682f48d0a9bad90bf09d7eedec103b3e4b095039da4f4eb0285bc9cf301b18fe8f7579489d127cef8df17e2c8b90cb9dce75e000501ad01b2d3bf0190f1950189b3eb6edfe924f5a323c0e71693950eb79d07b18703adc90281df0181ed3daf21cb200ca32d001a01ad01f401020000000cab2ca5098607d4dbe0d48103bde3f1e0af028bbbf7b9e9018c8d8de7b73fd7b4e999269aecbf8f0cdea495850aa281a3e709de96f39903b680b6cd039fb2a6b30286e6d3fb01b283a2df57ccf1a927e8e28717f287d10cc1ebcf61000501a701b4eee70191cfcd018a8db36fa881258dab23c0e716a1cd0eb79d07b5ef03afe10283870181ed3dd721cb200cab2d001a01a701eb01010000000caf2ca9098603bef4b7e0e3028c92d4d3d5018cbac4dccb3fec87fbc526a79eb0c30ce2b4e5c10aa5abadbb09e1aafdc503b78eb9e903a0b8ff970287bbefbf01b2bcffd357e9a59527f5d6db17f9e79d0cc5f3835b000501a401b5fcbb0191fee9018aba976fcc8d2599af23c0e716a8e90eb79d07b8a303b0ed0283db0181ed3deb21cb1f0caf2d001a01a401e7010100000cd902000cbd2cb70986028ec29aee8f018dd9c4f6d140b4aafbdf26d2ccfdb90cf0eeff930ab0fecfa109ecb1a1df03baffc58b03a490b5f50289e68fed01b48784e958ccdacf28a2ef811894f5e70cd48cf958000501a801b9eca10193a48b018bd6f570cab725c3bd23c0e716c28b0eb79d078cfb03b4d701f7f30181ed3eb121cb1e0cbd2d001a01a801d8010203000601d3010cd502000cc12cbb0986028f98f887fb018e86fbebe540c8fe8e8b26defeeeed0cf4ffcfcf0ab4a8d8f509efc5ac8b03bc8dc8a703a5978ed9028abbabb101b4c0e1dd58e98ebb28afe3d5189cd5b30cd894ad079d8ce903baf9f50193d3a7018c83d970eec325cfc123c0e716c9a70eb79d07c38d03b5e30286d50181ed3ec523b51e0cc10be70b990983038101e701a5694d372321150f0b07050301130cd4010200000ccf021201020101151c0b020310100805020210050ccd0217210913020115090206030701010e050400000107008101d300330101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block10 (.nil))
      29 152 0xdaf0202020203180612220502050101180c1d02020301141800051801a502160502040212132d060218070a1f060210050200000d9719000506018f01000506018b020100000d830700052801fb020302030101011504150315035e0905050301010101300f0204041a050200000cf52300050601ed0100050601e90100050601db0100050601d5020100000ccf02010900370101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩,⟨1511,1,false⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block11 (.nil))
      29 151 0xdaf020b0204051307154918010106070202020204121600051001a502150c17260332160108050200000d9711000506018f01000506018b020100000d830700051c01fb0204070c0b010d38031701250404040e050200000cf71700050601ed0100050601e90100050601db020100000cd7020102030b041e0317015c15040201470210050cd5020300000ccf02012400370101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1499,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 2381 0xdbd02000bf32be1098615ffa2afeaaf09ffd5b8d3a107aab68ff8e503aac792f18b01fff7bec3ed018687dddab33cf7f0b4dd24c7f6d2eb0c97fcf0f909e9abeca309b1fde2b103a38ecee10390d4cbbb01fbbbfc8756000501b50153e9a9ad268cfbc316ee96f50bfce1ab05b8dae503a283a3018babe101859abb6baed923e4f3239cdb15bcc509e1ab07949703a0b901f9ef7b933bbf21cb220bf341001a01b501bc01000504df01b302000bfb2be909860a86b1eb84f907afad8a9d9d03ace5f981d30281a3c8cde50186e1ef96bb3da0ecdbd524e0c19db30ca095df9109eff99dab09b8a5f78903a5a8b4b90392e1fd8301fce585ef4f000601f001a1d7a526a6cacb16fdc6ad0c84e7f30f000501f001a49cab018c89b90185f4836bf6f123fcfb239cdb15cafd09e7f30798ff03a2d101fb977b933be721cb210bfb2c001a01f001b2010200001f022e1c010b0602010118031701090301020202020416000000040203020218181303025f110302010101170116020d090101011a3a000b07bd01872bf509860a90bcb6cfbd07b6dfc1d3f103b094929abf0283a5d7dcd90187e989b0c73ddea796892585b18d9f0cacbb84b509f9eda6f709c1e2968d03a8cf8cfd0395f687af01fee2d4cb4b000501b90154f69c9926cd81971794cdc10c90f1df10000501b901a7c1f7018d95fd0186faaf6ce39524a187239cdb15e0d109f1df0785df03a5f501f5f77b933ca321cb210c872c001a01ba01a301010300060e8d010d9d02000c8d2bfb09860a95c1dcb4df07bab8ddaf9b03b1eb9ee6f50284a6dfa4930188acd6bdcd3dfd84b3a32597e985950cb2cdd78709fee7abdd09c6c0a5cf03aaa2b99f0397c08cc501ffe1bbf950000601b601a0bed326e09cbd17a0918b0c96f6d50f000501b601a994dd018ddc9f0187bdc56d99a724b38d239cdb15ebbb0eb79d07a3e903a7c701fe910180e93cc121cb210c8d2d001a01b6019c01000501b6019902000c912bff09860a98eff5cdcb07bcf49ac1b703b2fad1ef990284fce4a98f0188d9df9bd13e91c2c6df25a48eaab90cb6da8e930a828e84a109c9d4affb03abafac8b0398c6e5a90280b680ed4f000601b601bcd5cf26ed848117a7e8e70c9af9f90f000501b601aaa1a1018e8b8b0187eaa96dbdb324bf91239cdb15f2d70eb79d07a69d03a8d301fee50180e93cd521cb210c912d001a01b60198010200000d9102000c972c8509860a9df59bb2ed07c0cdb69ce103b4d1debbcf0285fdebf0c901899daca8d73eb09fe3f925b6c6a2af0cbcece0e50a8788898709ceb2bfbd03ad82d8ad039a90eabf0281b4e89b55000501ad0155e6f88927809fa717b3acb10ca0feef10000501ad01abf487018ed1ad0188adbf6df3c524d197239cdb15fdc10eb79d07a9eb03aaa501ffe30180e93cf321cb210c972d001a01ad019001000604c2019f2c8d098607c5c4b0c19903b6f0c4cc970287a9f5fac10189f7bde4df3ed99c8af125cf90ecf70cc585cefd0a8dd5ba8f09d4dad49503af9cbe85039c9e9c870282ddf28345000601e5019fa6812799eeaf17c2dbe90ca985b70f000501e501ae8d8f018faf85018987876ebbdd24e99f239cdb168bf90eb79d07aed303acbd02818b0180e93d9b21cb200c9f2d001a01e50187010100007302010119120618090203010212000609d101151204051601021a0000001305065302010202220d0109030b0101101c000a09df010ca32c91098607c7ffedd3b503b7fff7d4bb0287fffaffbd018aa4c6c2e33eedda9ead25dbb6929b0cc99286890a90fc92d309d7eedec103b0a9b0f1039da4f4eb0283b2b6f746000601b001bbbcfd27a6d5f317cab3c50cad88db0f000501b001af99d3018fddf10189b3eb6edfe924f5a3239cdb1693950eb79d07b18703adc90281df0180e93daf21cb200ca32d001901b0010d8302000502dd01fb02000cab2c99098607ccf6e7f7ed03ba9edde5830289ac8589b5018afed7feeb3f96d6c5a525f480dce30cd1aaf4a10a97c9c3db09de96f39903b2c396c9039fb2a6b30284dbc0df49000501ad0156f3eaf527c0a4fb17d9e2fd0cb58fa310000501ad01b1b2db0190bbc9018a8db36fa881258dab239cdb16a1cd0eb79d07b5ef03afe10283870180e93dd72391200cab2d001a01ad01fa01020000000caf2c9d098607cfb2a58a8903bbae90eda7028a828a8eb1018babe0dcef3fab94d8e12680a682870cd5b7abad0a9af09c9f09e1aafdc503b3d089b503a0b8ff970285b085d34c000601aa019081f127cd8cbf17e1bad90cb992c70f000501aa01b2bf9f0190eab5018aba976fcc8d2599af239cdb16a8e90eb79d07b8a303b0ed0283db0180e93deb2391200caf2d001a01aa01f5010100000ce702000cbd2cab098603bfa483caa5028caf9bdfe3018cc9bfa5fd3ff2ee9cf326aba8c4c50ce3e2ec970aa6b7d28d09ecb1a1df03b7bd9baf03a490b5f50287d7f6e949000501aa0157f2d2a327f9f6ed17fcaddb0cc79e8510000501aa01b6ab8d01928eaf018bd6f570cab725c3bd239cdb16c28b0a9e850785df03b4d720000701aa01b123911f0cbd06001a01aa01e601000501aa01e302000cc12caf098603c0b3b6d2c9028d85a0e4df018cf6c884814087acb0af26b7cde9e90ce7efa3a30aa9deaad109efc5ac8b03b8ca8e9b03a5978ed90288acbbdd43000601a4018ee99f2886deb1188485b70ccba1a90f000501a401b7b7d10192bd9b018c83d970eec325cfc1239cdb16c9a717000701a401b5e302000701a401c523911f0cc106001a01a401e201000502c601dd02000cc72cb50986028e86a8ac99018dba95918740a689cdc926ca85e1df0cee81f5f50aaed8afb709f4a3bbcd03ba9dbabd03a6e193ef0289aba38b3d000601a201b98bd92899f9d7188fc9810cd1a69f0f000601a2018ab7019383bd018cc6ef71a4d525e1c7239cdb16d49116000801a201b501000701a201e323911e0cc706001a01a201dc01020000010700810cdb02000cc92cb70986018dd0d9c08940b0a8d7a726d098b4b10cf08891bb0ab0abdbd909f5edc0e303bae3f3f303a7a4c0a10289d5c5c501a980e0cf58c7979728a0adb91893b4ef0cd3a7f10795e0b503b9d0d901939af3018cdda171b6db25e7c9239cdb16d7df0eb79d0785df03b7fb01f5f70180e93eed23911d0cc90bdb0b990983038101e701a5694d372321150f0b07050301130cda010200000cd702010101010110200b020201100b010110030112050cd5021101010e02011f0108040201150c0302040812050cd3020501d9003b0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block13 (.nil))
      34 361 0xdcd0200050601bf0100050601b50100053b01a5020c060403090f170118090602071823020602030114050200000d9f021c091213020315020117010c0c010e050d9d020300000d99360005060193010005060189020100000d85021508024c01040d0501010a0e15010101110812050200000cfb2100050601f70100050601e90100050601e30100050601dd0100050601db020100000cd7020109003801010801c401010700810dcd02000be72bd5098615e98b89c6b309f5caed88dd07a383d8c29103a798f9d89f01fdf5afb4f9018580c3c0a73cbab5faa924a386e2ff0c8bd7cbd509dfb7e2d709a8c1c3ad039fe7f69d038dc0c18f01f9beadab71b3cee55394e4b925e6c4f716d78fe10bf0d7bf05b39c91039eddd7018a9f9d0184948f6ac2b523c0e7239cdb15a6f109d7bf078cfb039d9501f7f37b933b8321cb220be70bdb0b990983038101e701a5694d372321150f0b07050301130dcc010201bc00070101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩,⟨1499,1,false⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block14 (.nil))
      34 167 0xdcd0200050601bf0100050601b50100053d01a5021504041b1818040c030203121b0c0701060212050200000d9f02020101183c0201030202021515070b02040812050d9d020300000d99380005060193010005060189020100000d8502010402030103020116031818581c02010117310114050200000cfb2300050601f70100050601e90100050601e50100050601dd0100050601db020100000cd702010900410101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1433component_01Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1493,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 2566 0xdd502000be72bcf098615ddf487dbfd09f0c0b286f3079fa6d7f3ff03a5c090d7d101fcf3a3ce970184bcb190c93c9bb99ee72490bbf8f10c85bed2fb09dab8d49909a8c1c3ad039e92f1b3038dc0c18f01f8bec48570f9c1eb52ea96d725d395f916cbc0af0beaccb105b0b9ff039d89990189d8b30184948f6ac2b523c0e7238ad515a6f109d7bf078cfb039d9501f7f37b933b8321cb220be7019b001a01d301d401000501d3011a01350406041804011516010103011010000714ca010dc502000bf32bdb098615f3ffffa7c109fac5e8b4ef07a6d5aab7eb03a8eccdbca501fef4aebde30185c38687fd3cd8d49af324b598f6c50c91ddd29709e4a7d48d09b1fde2b103a1b7f1af0390d4cbbb01fabb90e956000601b901beb0a325f9b8ed16e2bbdb0bf6d08505b5f5eb03a0ad8d018ae4af01859abb6baed923e4f3238ad515bcc509e1ab07949703a0b901f9ef7b933bbf21cb220bf340001a01b901c401020000010700810dbb02000bfb2be309860a819ee1fe9707abc9e1bab303ab8aa0d4dd02809fe0b2eb01869ce9acf53d81bbc2fb24cdd6f4fd0c99f2a6ff09eaf1d48509b8a5f78903a3d0c6d70392e1fd8301fbe3c48159000501b20153f6c1ab2692fae516f1e3a30bfed2bd10000501b201a2c585018bc1d70185f4836bf6f123fcfb238ad515cafd09e7f30798ff03a2d101fb977b933be721cb210bfb2c001a01b301ba01000602e901872bef09860a8ba498ac9307b2f8b3fe9f03aeb6ddb9b10282a0eba2b70187a3bea4a93dbed6bf8724f2b3f2d10ca691a69b09f4e0d3f909c1e2968d03a6f5c6d30395f687af01fde090e54b000601b601cadaf726b99dd91788decf0c8ad6910f000501b601a5e8f9018ccdd30186faaf6ce39524a187238ad515e0d10eb79d07a09b03a5f501fd930180a73ca321cb210c872d001a01b601ab01000502e901a502000c8d2bf509860a90a6f3c39107b6cfdda09503b08cfbebdb0283a1b0da9d0187e6e8e0833ddda3fd8d2584e2b1bb0caca0e5e909f9d893f309c6c0a5cf03a8c886d10397c08cc501fedeb7974f000501b30154f4e7dd26ccaf9317949ca50c90d7fb10000501b301a7baf3018d93d10187bdc56d99a724b38d238ad515ebbb0eb79d07a3e903a7c701fe910180a73cc121cb210c8d2d001a01b301a401000602e901912bf909860a93d3b0a7e507b989f8e1b903b19be5b7f70283f789d4e1018893dab2bf3df1d7d191259181b0d70cb0ab909d09fcfd93ef09c9d4affb03a9d4b1a50398c6e5a901ffb2d0e34b000601b60190f0a126d9908f179bf0890c94d9970f000501b601a8c6ef018dc2a50187eaa96dbdb324bf91238ad515f2d70eb79d07a69d03a8d301fee50180a73cd521cb210c912d001a01b6019f01000502e3019902000c972bff09860a98d68bbee307bce1a283af03b2f283eaa10284f7cf8cc70188d784ee993e90a58f9725a3afefc10cb6bacfeb0a81f4d3e909ceb2bfbd03aba6f1a3039a90eabf0280b0f7954f000601ad01bafd8726eca1c917a7addf0c9adb810f000501ad01aa98e9018e88a30188adbf6df3c524d197238ad515fdc10eb79d07a9eb03aaa501ffe30180a73cf321cb210c972d001a01ad019801000602dd019f2c87098607c1d5d985f703b58fd782d90286a38181cf0189b0e893913eb98cb79f25bbededf90cbecfa4d30a88bed3e109d4dad49503adbfc6cb039c9e9c870281d9aaad45000501b00155f38e8f2785e3c117b6d5a70ca2ddb910000501b001acb0e1018ee5cb018987876ebbdd24e99f238ad5168bf90eb79d07aed303acbd02818b0180a73d9b22ff200c9f2d001a01b0018f010100000d8b02000ca32c8b098607c48ff4c79b03b69ec0cef50286f8d9fc930189ddd9e5cd3ecdc08ba325c88ced950cc2d9cf870a8be3d3dd09d7eedec103aecbf19f039da4f4eb0282adc3f94f000601ad018f96d32792c4bd17bea98b0ca6ded50f000501ad01adbcdd018f949f0189b3eb6edfe924f5a3238ad51693950eb79d07b18703adc90281df0180a73daf22ff200ca32d001a01ad018a010006048401ab2c93098607c984abc9e303b8bc93e7ad0288a48bf19b018ab7bd8ac53ef6a7b3ab25e0caebcd0ccaeea3ef0a92add3d509de96f39903b0e4c6c7039fb2a6b30283d5f79145000601ad01c7a7db27ac86b517cdd0d30caee18d0f000501ad01afd4d5018ff1c7018a8db36fa881258dab238ad516a1cd0eb79d07b5ef03afe10283870180a73dd722ff200cab2d001901ad010d8102000603fe01af2c97098607cbbec78b8703b9cafdb3c90288f9e4ebdf018ae4aedd813f8adb87af25ece9eae90ccef8cea30a95d2d3d109e1aafdc503b1f0f19b03a0b8ff970284aa90dd45000501aa0156e3b09f27b8e7b117d5a4b70cb2e2a910000501aa01b0e0d10190a09b018aba976fcc8d2599af238ad516a8e90eb79d07b8a303b0ed0283db0180a73deb22ff200caf2d001a01aa01fd01000506ae01ef02000cbd2ca5098603bdbeeefeab028ba5dc98cd018c81bcbdd33fd28fedbd2697d6a88b0cdd9ce2d90aa19493c309ecb1a1df03b5dc86c103a490b5f50286d0eaa743000601a701c5ce8d27e5bae317f089d50cc0e6cb0f000501a701b4cac30191c3c1018bd6f570cab725c3bd238ad516c28b0a9e8507829103b4d720000701a701b122ff1f0cbd06001a01a701ee01020000000cc12ca9098603becdd8cac7028bfbb59391018caeae908f3fe6c3c1c126a3f5a7a70ce1a78d8d0aa4b993bf09efc5ac8b03b6e8b19503a5978ed90287a583f346000501a10157e1d6d127f29bdf17f7ddb90cc4e7e710000501a101b5d6bf0191f295018c83d970eec325cfc1238ad516c9a70aa1a907829103b5e320000701a101c522ff1f0cc106001a01a101e901000601a101c72caf0986028cfbfacaf7018cf1d8cbe9408590ffc726b6a3e6910ce7b6ccdb0aa9b0d3b909f4a3bbcd03b8baf19303a6e193ef0288a3aaa539000601a1018be3b72885ad9918839b8f0ccae9d10f000601a101a8b90192b893018cc6ef71a4d525e1c7238ad516d4910aa69f19000501a101b501000701a101e322ff1e0cc706001a01a101e301000601a101c92cb10986028da6e78899018d8891b587408faae9c926bcb3a5df0ce9bbe1f50aab8393b709f5edc0e303b98186bd03a7a4c0a10288cdb78b390006019b0199e7d9288bddd7188785810cccea9f0f0005019b01b7eeb70192cfbd018cdda171b6db25e7c9238ad516d7df0aa7f107829103b7fb200006019b013eed22ff1e0cc907001a019b01e101010000000ccd2cb50986018db58387c340a3debdcd26c8d2a4fb0cedc68ca90aaea893b309f981cb8f03ba8db19103a8ab99850289a1d0d701a8aa95a158b5f09d2898bed3188ed8e50cd0ebbb07928a9b03b8fab30192fe91018d8a8571dae725f3cd238ad516defb0aab9507829103b98701f4f90180a73f8122ff1d0ccd0bd50b990983038101e701a5694d372321150f0b07050301130cdd010100000cd702120102032d0304070101010120090106010112050201b800430101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1493,2,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 133 0xde70200050601d70100051f01c702020203171814046c0402071107310e050dc5020300000dbb1a00050601ad0100050601a50100050601a101000506019901000506019101000506018b020100000d830700050601ff0100050601ef0100050601eb0100050601e50100050601e30100050601df020100000cd902010900470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,2,false⟩,⟨1493,1,false⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 156 0xde70200050601d70100053c01c70215060118300d010305021f0a07140201010112050dc51800051901bd020e04030203183d041804021207190e050dbb020300000dad1a00050601a50100050601a101000506019901000506019101000506018d020100000d830700050601ff0100050601ef0100050601eb0100050601e50100050601e30100050601df020100000cd902010900470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1489,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2474 0xdcb02000bf32bd7098615ecbeb4a5cd09f790ddcba307a494e6e1ef03a7daf4c3e101fe9cf98f87018595a0fbd93cc3ec89d724a8dab9810c8dc8e8ab09e0fa99a909b1fde2b103a0a8dde30390d4cbbb01f9e59ed556000601b501a1dfc725ecb78916dad49f0bf2c4c105b487ef039f9ea9018ab4e301859abb6baed923e4f322fed115bcc509e1ab07949703a0b901f9ef7b933bbf21cb220bf340001a01b501ca01000501b501c102000bfb2bdf098609fde7b1a4ab07a987c6a39703a9f7e5e1b901ffc7f0a0ef0185eee5bbf13cecc5b2bf24c19084d90c95dad6f309e7c1f8c109b8a5f78903a2c0d2eb0392e1fd8301fb8d988d4f000501b50153d9ddaf2685f0a116e9f6c70bfac49910000501b501a1b5c1018b91eb0185f4836bf6f123fcfb22fed115cafd09e7f30798ff03a2d101fb977ffb3be721cb210bfb2c001a01b501c0010200000db102000c872beb09860a87e9aee9f707b0b3d5c59303ada38fcdfd0281c8a2fbcb0186f58c9c953da9cbafdb24e5e0b69d0ca1f5bcdf09f1adc7a509c1e2968d03a5e4c2b70395f687af01fd898ea155000601b201adda8b26ac86851780ea830c86c3dd0f000501b201a4d8a5018c9db70186faaf6ce39524a18722fed115e0d10eb79d07a09b03a5f501fd937ffb3ca321cb210c872c001a01b201b00100060680018d2bf109860a8ceaadccdd07b489dd969103aef8e4c49f0282c8bca8f90187b89fcca73dc88eaea924f888ceff0ca882efd509f6a3aed709c6c0a5cf03a7b6ba9d0397c08cc501fe8789ab4b000601b501d7d8b926bf90f7178ca3e10c8cc3bf0f000501b501a6a9d7018ce39d0187bdc56d99a724b38d22fed115ebbb0eb79d07a3e903a7c701fe917ffb3cc121cb210c8d2c001a01b501a9010005039901a502000c912bf509860a9095d7b9a107b6c38cf6e503b0879d938b02839df7f1ed0187e581ecb33ddcbb82dd2584a3b4eb0cac8be6f909f9c79ea309c9d4affb03a8c2b4e10398c6e5a901fedb86874f000501e40154f3d7ad26cbedc31793f4f50c90c3ab10000501e401a7b5a3018d91e10187eaa96dbdb324bf9122fed115f2d70eb79d07a69d03a8d301fee57ffb3cd521cb210c912c001a01e401a401000505f40101191301032a01030101011701180d08010201140000000b01050305150310082b0516230c02021028000a0ded010c972bfb09860a9596d69c8707ba9994c7e303b1dcf289ad02849e919f9b0188a8959cc53dfafe81ab2596cbcdcd0cb29999ef09febd85d509ceb2bfbd03aa94acc7039a90eabf01ffd981914c000601b5019dd5db26def8b5179faed30c96c38d0f000501b501a986d5018dd7c70188adbf6df3c524d19722fed115fdc10eb79d07a9eb03aaa501ffe37ffb3cf322f3210c972c001a01b5019d01000502e1019502000c9f2c8309860a9beda9f58f07bf8bf4898b03b3f9e3a7850285c988b183018981d9dcdd3ea3d7aa9325af8199a50cbaab88b70a8584e4ed09d4dad49503acaca1cf039c9e9c87028180fac94f000601ac01d5d3c326f8b1cd17aed0fb0c9ec2e50f000501ac01ab9ded018eb4cf018987876ebbdd24e99f22fed1168bf90eb79d07aed303acbd02818b7ffb3d9b22f3210c9f2c001a01ac0194010006048e01a32c87098607c1c5a3e9df03b5889bf5f102869ec3f9f70189aebbfce93eb883fec725bb9bff910cbeb3ffdb0a88a8d4b909d7eedec103adb89c93039da4f4eb0281d4f7a545000501af0155f1d2b727858e9917b6a28f0ca2c2d110000501af01aca9b9018ee3930189b3eb6edfe924f5a322fed11693950eb79d07b18703adc90281df7ffb3daf22f3200ca32c001a01af018f010100000d8702000cab2c8f098607c6b883ab8703b7a58d93c90287c9bb8bdf018a8880bd813ee0dda7af25d3d1cae90cc6c5eea30a8ef0b3d109de96f39903afd0919b039fb2a6b30282fcf0dd4f000601b301a9d09f279ec7b117c5c4b70caac2a90f000501b301aec0d1018fc09b018a8db36fa881258dab22fed116a1cd0eb79d07b5ef03afe10283877ffb3dd722f3200cab2c001a01b301860102030006089e010d8302000caf2c93098607c8f1b38bdb03b8b3c5e2b502889ef6d4d3018ab4e2dd8d3ef589fbe325dfecb0d50ccacee5c70a9294a39d09e1aafdc503b0dc8bdf03a0b8ff970283d0edb94a000501a60156c5cf9327aba3fd17cd95cb0caec29510000501a601afcc9d018feedf018aba976fcc8d2599af22fed116a8e90eb79d07b8a303b0ed0283db7ffb3deb22f3200caf2c001901a6010d8201020000000cbd2ca1098603bca68bf6af028aca8793e9018bd1bacdb73fbca6a399268aca958f0cd8ee87850a9dd1e9e709ecb1a1df03b4c5f8cd03a490b5f50285f6e1fb47000601a901a7cba927d7e88717e7f1d10cbcc1cf0f000501a901b3b4e7019191cd018bd6f570cab725c3bd22fed116c28b0a9e8506ffdd03b4d720000601a901b122f31f0cbd06001a01a901f3010100000cef02000cc12ca5098603bdb4c4c59b028b9fc2dcdd018bfe9cedc33fd0d2f7cd2696e4fafb0cdcf6fea90aa0f5d9b309efc5ac8b03b5d1f39103a5978ed90286caded749000601a301c3ca9d27e4c4d317efc2e50cc0c1bb0f000501a301b4c0b30191c091018c83d970eec325cfc122fed116c9a70aa1a906ffdd03b5e320000601a301c522f31f0cc106001a01a301ee01000501a301e902000cc72cab0986028c9fdc8a8b018cc1b09dd53fef95f69b26a98d93dd0ce384b19f0aa5ebc0e509f4a3bbcd03b7a3eaf703a6e193ef0287c8d9e13d000601a301edc8cb27f7cfc517fafcc30cc6c19d0f000601a30191e5019285f7018cc6ef71a4d525e1c722fed116d4910aa69f19000501a301b501000601a301e322f31e0cc706001a01a301e801000501a301e702000cc92cad0986028ccab9eec5018cd7e1addb3ff9aca0b526af9ac6d30ce588ecf10aa7bdb8cb09f5edc0e303b7e9e89903a7a4c0a10287f2d88f3d000501a30157fbc88527fdfdeb17fee58d0cc8c19310000501a301b6d7cb01929d99018cdda171b6db25e7c922fed116d7df0aa7f106ffdd03b7fb20000501a3013eed22f31e0cc907001a01a301e601000501a301e302000ccd2cb10986028d9ff5b7b9018d84c3cde7408dd8f4e926bbb5acbf0ce991e4950aaae1a89709f981cb8f03b8f5e2dd03a8ab99850288c6d4eb01a7f0b8ad5897c6f9288adab71886b6a10cccc0ff078fd0df03b7e3970192cbdd018d8a8571dae725f3cd22fed116defb0aab9506ffdd03b98701f4a57ffb3f8122f31e0ccd0bd10b990983038101e701a5694d372321150f0b07050301130ce2010200000cdd0215021001100b0908020111100806010210050cdb024a01020101011f01100409010101091601080201020416050400000107008101d9003d0101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1489,2,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 136 0xded0200050601db0100050601cb0100050601c10100050601b30100050601ab0100050601a701000522019f0218170514090602040219090802020f010802010114050200000d951d0005060191010005060189020100000d830700050601f50100050601f10100050601e90100050601e70100050601e3020100000cdd02010900470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,2,true⟩,⟨1489,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 136 0xded0200050601db0100050601cb0100050601c10100050601b30100050601ab0100050601a701000522019f021507300b0b021004010101161004050101090f0114050200000d951d0005060191010005060189020100000d830700050601f50100050601f10100050601e90100050601e70100050601e3020100000cdd02010900470101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩],1491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block15 (.cons fangEightIntervalAt1433component_01Block12 (.cons fangEightIntervalAt1433component_01Block9 (.cons fangEightIntervalAt1433component_01Block8 (.cons fangEightIntervalAt1433component_01Block18 (.cons fangEightIntervalAt1433component_01Block17 (.cons fangEightIntervalAt1433component_01Block16 (.nil))))))))
      33 305 0xbdb2bc3098615c7e89090b909e6bafbd8f70797f885b09303a293d3f2fd01faf298decb0183b5dc99953bde9ea2db23ebdefb9d0bf99fd3df09d0c9d4a5099f85a4a9039aedf1b7038aacb6e301f6c1f7a17086d98f5295fd8b25acf38516b4c5830bdec8dd05aafe930399e5a50188ccb701838de369d691239cdb238ad515919d09cdd30785df0399f101f5f77b933ac721cb220bdb0bd50b990983038101e701a5694d372321150f0b07050301130de5010101b5000a78010d95020005060187020100000d81020404180318180d04040101011305060b07100402010216050200000cfb2500050601f50100050601ed0100050601e70100050601df0100050601db0100050601cd020100000cc9026d0404030729181104031716030f0204010101011405021f003f0101000100
      (by decide) ⟨745, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1487,1,true⟩],1523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 2584 0x3102021201140402032b051404010e0000001502021710041d16024403020c1f000a168c010bf32bd5098615e8ddcee4d309f5b69896bd07a2f4c4f6f103a7928887bf01fdf19eb7d90184feaeb5c73cb9b8818924a2bb9a9f0c8bbeb3b509dfa3bbf709b1fde2b1039fe193fd0390d4cbbb01f9baa5cb52000601bb0193b79925e5f69716d6e0c10bf0bedf05b390f1039ed6f7018a9cfd01859abb6baed923e4f322f8cf15bcc509e1ab07949703a0b901f9ef7b933bbf21cb220bf340001a01bb01cd010100000dc302000bfb2bdd098615f7b3aa86db09fc8bd8f7b507a7e6b8d7c903a9aec8a7e701ff9bf897f10185d7e3c3af3ce28aaaa124baecccc70c93ceeeed09e5ea8adf09b8a5f78903a1f8d8f50392e1fd8301fae282935b000501b20153cbabb125ffaaff16e680990bf8bd8710000501b201a0eddf018af9f50185f4836bf6f123fcfb22f8cf15cafd09e7f30798ff03a2d101fb977fe53be721cb220bfb2c001a01b201c201000602eb01872be909860a868bfa88e907af91a6a8cd03acd9a8d8a302819bfee8950186ddf3988b3d9f85e88524dfb6d8830c9fe7c88109efd480fb09c1e2968d03a59c80a90395f687af01fcddccff4b000601b9019f99d526a5ba9b16fcefdd0c84bac30f000501b901a48ffb018c85a90186faaf6ce39524a18722f8cf15e0d10eb79d07a09b03a5f501fd937fe53ca321cb210c872c001a01b901b301000902eb01ad02000c8d2bef09860a8b8c8ad1c307b2e6dd918f03aeaed8f0c102829c8290a70187a0fb82b93dbdc3c6f724f1dbdde10ca5f3f4cb09f4c8fc8909c6c0a5cf03a6edd4830397c08cc501fddbb2b54f000601b201c990e726b8c1e91788a7bf0c8ab9a10f000501b201a5e189018ccb830187bdc56d99a724b38d22f8cf15ebbb0eb79d07a3e903a7c701fe917fe53cc121cb210c8d2c001a01b201ac01000605cf01912bf309860a8eb6eb81ff07b59fd781bb03afbcf980d50282f1af80b30187cdd5c9ad3dd1ecdbc324fdf4b6f50ca9fc92a709f7eca3bd09c9d4affb03a7f9b6bf0398c6e5a901feafa0d94b000501b90154e58af326c59c9d178ff7ab0c8eb8b510000501b901a6ecbd018cf9bf0187eaa96dbdb324bf9122f8cf15f2d70eb79d07a69d03a8d301fee57fe53cd522ed210c912c001a01b901a701000905c901a102000c972bf909860a93b6fbcad907b8f58de9fd03b192a998f30283f1b2a8c5018890ddb3db3df0aabab5259099bcd30cb088bef109fce19ecb09ceb2bfbd03a9cb8a99039a90eabf01ffad868f4f000601b5018f828526d8a3eb179baf8d0c94b7930f000501b501a8bdcb018dbf990188adbf6df3c524d19722f8cf15fdc10eb79d07a9eb03aaa501ffe37fe53cf322ed210c972c001a01b501a001000501b5019702000c9f2c8109860a9a8cbcabd107bde781cad503b3aee9b99b02859c8c88dd0188ea92c1c33e98fce3cd25a8caeefb0cb898faa90a83a7edb309d4dad49503abe2cf91039c9e9c870280d4e2d74f000601af01c6f69d26f1d8d317aacee50c9cb5bb0f000501af01aad4b3018e9c91018987876ebbdd24e99f22f8cf168bf90eb79d07aed303acbd02818b7fe53d9b22ed210c9f2c001a01af0196010200000d9302000ca32c85098607c09ffbbb8103b4bd89c9af0285f1b8f8e9018996ed88b73eada5f89925b4e3c88f0cbca198850a86cb94e709d7eedec103aceeb1cd039da4f4eb0281a8d0fb4f000501ac0155e2f0a926feb38717b29ed10ca0b4cf10000501ac01abdfe7018ecacd0189b3eb6edfe924f5a322f8cf1693950eb79d07b18703adc90281df7fe53daf22ed200ca32c001a01ac019201000602df01ab2c8d098607c591ef9bd903b6d9c9e9d702879c92d9810189f0a2969f3ed5f8a1b125cd94fab70cc4b1d3bd0a8d91e3cf09de96f39903af85f6c5039fb2a6b30282d0adc345000601b3019ae4c12797e7ef17c1bea90ca8b2f70f000501b301adf6cf018fa7c5018a8db36fa881258dab22f8cf16a1cd0eb79d07b5ef03afe10283877fe53dd722ed200cab2c001a01b30189010103000606cb010d8502000caf2c91098607c7cae98c8503b7e7e9f9eb0287f1bfc98d018a9cfcdd933eeaa1b5fd25d9add3cb0cc8b9f1990a90b58b8309e1aafdc503b091d98103a0b8ff970283a49be74a000501a60156b6decd27a4c2a317c98e950cacb28b10000501a601af8283018fd681018aba976fcc8d2599af22f8cf16a8e90a92c706fec303b0ed20000501a6013deb22ed200caf07001901a6010d8401020000000cbd2c9f098603bbd9dab2b1028a9c9cd1b7018bb9b9d5a93fb1b1be872684848bd10cd6d6d99b0a9bf0d4f909ecb1a1df03b3faf1d303a490b5f50285c9dde547000601a60198c9f727d0fed917e3e5cf0cbaaf910f000501a601b2e9f90190f8d3018bd6f570cab725c3bd22f8cf16c28b0a9e8506fec303b4d720000601a601b122ed1f0cbd06001a01a601f501010000000cc12ca3098603bce7fac2c5028af1c9c1c3018be6949c9d3fc5dad2d326909ce4e50cdadef6f70a9f93fcad09efc5ac8b03b586d48f03a5978ed902869dcc8946000601a901b4c48327ddd98d17ebb5bb0cbeaea50f000501a901b3f5ad0191a78f018c83d970eec325cfc122f8cf16c9a70aa1a906fec303b5e320000601a901c522ed1f0cc106001a01a901f1010100000ceb02000cc72ca9098603bebdaadae3028bf1cce9d5018ca99c86cb3fe498b1c526a2c1eac30ce0eba3c10aa488f7bb09f4a3bbcd03b6d8a7e903a6e193ef02879bb1bf49000601a301debb9527f0e0db17f6ed9d0cc4ad830f000501a301b5c6bb0191ece9018cc6ef71a4d525e1c722f8cf16d4910aa69f1a000501a301b501000601a301e322ed1f0cc706001a01a301ea01000502ca01e902000cc92cab0986028c9ca3a1db018cbfc9aa853feeacfbeb26a8ce978d0ce2efb2af0aa5dacb9509f5edc0e303b79e998703a7a4c0a10287c5a8d13d000501a70157ecb89b27f78df517fad5930cc6accd10000501a701b68c9501928487018cdda171b6db25e7c922f8cf16d7df0aa7f106fec303b7fb20000501a7013eed22ed1e0cc907001a01a701e801020000010700810ce502000ccd2caf0986028cf1d091e7018ceca3f0f94082d690b726b4e6f0a10ce6f7d08b0aa8fdf2c909f981cb8f03b8a9fbc303a8ab998502889996f5470006019d0188b2a72883e8a91882a4ff0ccaabe10f0005019d01b797c90192b2c3018d8a8571dae725f3cd22f8cf16defb0aab9506fec303b987200006019d018122ed1e0ccd06001a019d01e4010005019d01df02000cd32cb50986018dafabdba740a193efa926c78bf5ff0ced83fcd50aadf2edd709fddfdad103b9fbcf9d03a9f59e9b028996fcab01a7d3c9f358b2a9b92896eff7188ddce10cd0aabf078eb48103b8e8d70192f89d018dcd9b7290f92685d322f8cf16e9e50ab08b06fec303bad901f3fb7fe53f9f22ed1d0cd30bcf0b990983038101e701a5694d372321150f0b07050301130cde010200000cdd02010301a100050101011c03114d10130807010112050cdb020311003f0101000100
      (by decide) ⟨761, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1433component_01Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1487,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 159 0xddf0200052201cf020102010101130c1218090303020601450101010114050200000dc51d00050601b50100050601ad0100050601a90100050601a101000506019901000506019301000506018b020100000d870202180309320602021701031701080904030112050d85020300000cf72400050601f30100050601ed0100050601eb0100050601e50100050601df020100000cdd02010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,2,true⟩,⟨1487,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 183 0xddf0200052001cf02040501011106131e1501010e2310051100050181010200000dc50500050601b50100050601ad0100050601a90100050601a101000506019901000506019301000506018b020100000d8702170233160207040203010302011913100204070114050d852000053501f70100050601f30100050601ed0100050601eb0100052301e7021f010c051e01290202020c0d18140101010212050ce5020300000cdf020100000cdd02012600450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1483,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 2682 0x505fb01d302000bf32bd1098615e19c83e2df09f2818dacf107a0b481a0f503a680af8efb01fd99e988fd0184d0c9a9a33ca4cfefed2495fcdcdb0c87a9c9c909dbf6819309b1fde2b1039ed280b10390d4cbbb01f8e4b3b755000501bb0152f6e6bd25d8f4b316cef9850becb39b10000501bb019dc8930189edb101859abb6baed923e4f322eccb15bcc509e1ab07949703a0b901f9ef7fb93bbf21cb220bf32c001a01bb01d2010200000dc902000bfb2bd9098615efecd8c18709f8d4a89dc907a5a49dc0ad03a89c8db4c301fec48885f50185a9dfd2ab3ccd9499e524aea5dca30c8fb79ee109e2baaf9b09b8a5f78903a0e8e5890392e1fd8301fa8bd69f5b000501cf0153aec7b525f2a0bb16de93bd0bf4aee310000501cf019fde9b018aca890185f4836bf6f123fcfb22eccb15cafd09e7f30798ff03a2d101fb977fb93be721cb220bfb2c001a01cf01c8010200001d02021a01182a030101011302031518030112180007148f010db902000c872be509860a82d190c6cd07acccc7efc103abc5daecef0280c3b6c1a90186afc18ff73d89fad8d924d2e39bcf0c9bcbdec509eca0f4a709c1e2968d03a48afc8d0395f687af01fc86cabb50000601b2018298e92698a2c716f4fb910c80a88f0f000501b201a2ffa7018bd58d0186faaf6ce39524a18722eccb15e0d10eb79d07a09b03a5f501fd937fb93ca321cb210c872c001a01b201b801000602eb018d2beb09860a87cfc4db8f07b0a0dd878b03ad9ac1c9850281c38ddf830186f2b1eedd3da8adf89324e581fba50ca1d5feb709f19496ed09c6c0a5cf03a5dc87cf0397c08cc501fd8484c94b000601b901ac81c326aba3cd1780aefb0c86a4e50f000501b901a4cfed018c9acf0187bdc56d99a724b38d22eccb15ebbb0eb79d07a3e903a7c701fe917fb93cc122e1210c8d2c001a01b901b101000902eb01ad02000c912bef09860a8af99293bb07b2d8eb96e703aea8b0dbe90282989d9dbf01879efd83a13dbcd08d8f24f196bb890ca5dce98309f4b6adf109c9d4affb03a6e7b9fb0398c6e5a901fdd7d5fd4f000601b201c7f1ff26b7f9d11787fc970c8aa2c90f000501b201a5daf1018cc8fb0187eaa96dbdb324bf9122eccb15f2d70eb79d07a69d03a8d301fee57fb93cd522e1210c912c001a01b201ac01000602eb01972bf509860a8ff7c6a7fd07b6ad80aeb103affd97b7ff028397f4bb990187e1ede2873ddb83acc92583b59adf0cabe788f509f9a9d0b709ceb2bfbd03a8b8c5bd039a90eabf01fed5908b4b000501b90154f1dad926cafad71793b0810c909f9f10000501b901a7abb7018d8ebd0188adbf6df3c524d19722eccb15fdc10eb79d07a9eb03aaa501ffe37fb93cf322e1210c972c001a01b901a501010000010700810d9d02000c9f2bfd09860a96cae198d507bb9d9ccde903b298f5ddc70284c293b8910188bb848b8f3e83c7d6c1259bde9aa70cb3f4de8d09ffedfebf09d4dad49503aacfaa95039c9e9c8701fffcb2f359000601ac01a9bbd126e4a6df17a2cab90c989ae70f000501ac01a9c1bf018deb95018987876ebbdd24e99f22eccb168bf90eb79d07aed303acbd02818b7fb93d9b22e1210c9f2c001a01ac019c01000602db01a32c81098607bdd5aaddc503b3a6e4f0ab028597a2f6cd0188e7cf9fd33e97e9ebbd25a7f2da8b0cb7fbc8d90a839095c309d7eedec103abdadcc1039da4f4eb0280d084a745000601af01c5ac8d26f0fce317aa97d50c9c98cb0f000501af01aaccc3018e99c10189b3eb6edfe924f5a322eccb1693950eb79d07b18703adc90281df7fb93daf22e1200ca32c001a01af0197010100000d8f02000cab2c89098607c2c5c6fcfd03b5c2c395f30286c1c1f3c50189c0e5c8db3ec0ae95b525c09bd9d30cc0899df10a89d4c3cb09de96f39903adf1c199039fb2a6b30281f7a78f4f000501ac0155fd8d85278aa8eb17b9b28d0ca4949310000501ac01ace2cb018ef699018a8db36fa881258dab22eccb16a1cd0a8fa306fc8f03afe120000601ac01d722e1200cab06001a01ac018e010006048401af2c8d098607c4fdd58cd903b6d0b2a8d7028796d1b2810189edb0dd9f3ed4d0aab125ccb099b70cc49088bd0a8cf6dacf09e1aafdc503aefcf3c503a0b8ff970282caf8c345000601af0198fdc12796feef17c0ffa90ca891f70f000501af01adedcf018fa4c5018aba976fcc8d2599af22eccb16a8e90a92c706fc8f03b0ed20000501af013deb22e1200caf07001901af010d89010100000cfb02000cbd2c9b098607cdc286c3db03bac0f7aab50289c0c7ccd3018b89b7e58d3f9bc7f3e325f6f7f8d50cd2a7fdc70a98aeab9d09ecb1a1df03b2e4e3df03a490b5f50284efd5b950000501a90156fac79327c3abfd17dbcdcb0cb68a9510000501a901b1d49d0190c6df018bd6f570cab725c3bd22eccb16c28b0a9e8506fc8f03b4d720000601a901b122e1200cbd06001a01a901fa010200000cf702000cc12c9f098603bbcee6bd99028a95d78b8f018bb682f9d13fafea88df26838cb8b90cd6aee8930a9bd0c2a109efc5ac8b03b3f0968b03a5978ed90285c3a6ed49000601a60196b7cf27d0828117e39ae70cba87f90f000501a601b2dfa10190f58b018c83d970eec325cfc122eccb16c9a70aa1a906fc8f03b5e320000601a601c522e11f0cc106001a01a601f601020000000cc72ca5098603bda3cd99af028b95aea8e9018bf8f3d8b73fce9da8992695ab988f0cdcb988850aa0c3e4e709f4a3bbcd03b5c1a1cd03a6e193ef0286c0e0fb46000601a601c0a0a927e3838717eeced10cc084cf0f000601a601afe70191bacd018cc6ef71a4d525e1c722eccb16d4910aa69f19000501a601b501000601a601e322e11f0cc706001a01a601ef01000601a601c92ca7098603bdeac4e2e1028bbff68887018c8f99a2d93fd8aeb2d7269bb5b8810cdebcbdab0aa294f0a909f5edc0e303b686fae303a7a4c0a10286eac9d53f000601a001ce98c727e9ae8917f2b59f0cc283c10f000501a001b4f5a90191d1e3018cdda171b6db25e7c922eccb16d7df0aa7f106fc8f03b7fb20000501a0013eed22e11f0cc907001a01a001ed01000601a001cd2cab0986028c9585c6c3018cbbe4b79d3fecd0c7d326a7c9f7e50ce2c3a7f70aa5b787ad09f981cb8f03b792ad8f03a8ab99850287be9b89390005019a0157ea898327f6848d17fa82bb0cc681a5100005019a01b680ad0192808f018d8a8571dae725f3cd22eccb16defb0aab9506fc8f03b987200006019a018122e11e0ccd06001a019a01e9010006019a01d32cb10986018cfed59683408b83e78d26b9e8d7bb0ce8cdc7e90aaaaaa9f309fddfdad103b8e3b8d103a9f59e9b0288bbd597330006019a0193f1dd288985931885b6a50ccbfdfb0f0005019a01b7d0f30192c5d1018dcd9b7290f92685d322eccb16e9e50ab08b06fc8f03bad9200006019a019f22e11d0cd306001a019a01e3010005019a010cd52cb30986018d94fae0a5409594f1cb26bff2f7ad0cead0fd8f0aabfbb5b509ffa9dfe703b9a991e703aab8cacd0288e5bdf101a799ecff58a1e9fb288fb09518899cf30ccdfced078bfac503b896b50192dce7018de3cd72a2ff268bd522eccb16edb30ab1dd06fc8f03bb9f01f3a77fb93fa922e11d0cd50bcb0b990983038101e701a5694d372321150f0b07050301130ce10101019700410101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1483,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 164 0xde30200050601d30100050601c90100052701bb02020301012e020e13080601180908040e01070201010216050db91c00052301b30100052301af020d0a0201062a290501012b0401140201010112050dad020300000da71e000506019d01000506019901000506018f020100000d8b0700050601fb0100050601f70100050601f10100050601ef0100050601eb0100050601e5020100000ce302010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,2,true⟩,⟨1483,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 176 0xde50200052001d5021503110501018e02191107120302020e050dd31500051f01c90100051f01bb020b07300f20181402030a070601010e050db91400052301b30100052301af021607020c25180b02040717010e1a0106010112050dad020300000da71e000506019d01000506019901000506018f020100000d8b0700050601fb0100050601f70100050601f10100050601ef0100050601eb0100050601e5020100000ce302010900450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩],1485,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block22 (.cons fangEightIntervalAt1433component_01Block19 (.cons fangEightIntervalAt1433component_01Block20 (.cons fangEightIntervalAt1433component_01Block21 (.cons fangEightIntervalAt1433component_01Block23 (.cons fangEightIntervalAt1433component_01Block24 (.cons fangEightIntervalAt1433component_01Block25 (.nil))))))))
      13 1245 0xdfd026a15490804020117021701090a0202021014000e32010d06dd01fd02110901182702030101010118230101060202010114050200000df7020100000def020125000c06a1012b051701080d720402010101160215030d0c120000000402030203181305187301042c030d0d1027000501010701bd0100000bd12bb3098615aab1aaf3f109d98ae4fabf078e90b8fbfb039dd8f6fe9501f89be0fef3018282acdaed3b8cda928323bae9a4b50be8f8b6e709c3b7acfd0997938abb0396bd8eff0387dbd8e901f3f1bc996eede19751a5e9b324f9f5dd1695f9eb0bcec5f505a3d9fb0395b5fd018791ff01829de968fbf322fed122f8cf14ff9709c5b906ffdd03979301f4a57b933a9521cb220bd10199001a01bb01fb0101000001070081000bd52bb7098615b1dc98c4f509dcb5c5aafb0790c9b2eca7039ee7978ea901f8f18deeff0182af87a1e13ba183a6cf23c781fdc90bed80d4c309c6dad4b148000604d00197c8f1bb04000704d001c5aabd6f93f0b351c1e3bf2586d091169dc9d70bd2c58905a5c2a70396c1b10187c0bb23000b04d001f8cf02001804d0011a01b701f501010000000bdb2bbd098615bcdcbcfebb09e1b5d5f3d507949ee9d4e903a0bcc7a6c701f9f19197910182f28f8c8f3bbfc185c123d9a783a70bf38d818d09cbcfcfbf44000704d3019ac59503000704d301c38ff36fcd879d51ebdad12599d7df16a981b90bd8c3e705a89ee9039892bf0188869523000b04d301f8cf02001804d3011a01ba01ed010005039901dd01000504d301c9098615d2dd85f1c709ebb5f78589079bc9d7a5ed03a3e7a7d78301fbf197e7b50183f89ee0eb3bfcbcc3a523fdf18ee30bffa5daa109d5b9c5db3b000604d3019cbdecc904000704d301bedadf70bfb4f152bfc8f525bfe6fb16bff0fd0be4c1a305add7ed039bb4db018991c923000b04d301f8cf02001904d301cf01001801df01dc01001204d301100a010df5020104000704af010bd52bb9098615b5b3c1e6eb09de8be3dda50791e6c0ccf9039faecbf4b701f99bfaaca10182c5c08aff3bab9d90d123cd91bd970bef85e9dd09c8ad94af099aa794e703988f86e50388e2b1cd01f4efb7a36fa781ed51cfe7e1258d80cf16a1b3c90bd4c5d705a6b6f9039787af0187d7e50182cacd699fff238ad522fed11586b309c8dd07829103989f01f4f97b933aa921cb220bd50197001a01ba01f3010100000deb02000bdb2bbf098615c0b5d8d9e509e38ce2c08b0795bcc89df703a184a0ead901fa9c93d9cf018388d3bb913bc9e08f9f23dfb9d5f90bf5939cd309cda2fbe1099f85a4a90399e0fecb038aacb6e301f5edb2ad6fe0a2c351f9e68f25a08bc116aceda70bdac5b905a993f70398d8e101889dcb01838de369d691239cdb22fed115919d09cdd30785df0399f101f5f77b933ac721cb220bdb01a0001a01ba01ea010200000ddb02000be72bcb098615d6ba86bfd909ed8ee085d7079ce8d7bff303a4afcad79d01fc9cc6b4ab01848efa9bb53c86e68cbb24848a87bd0c81ae82bf09d78ecac509a8c1c3ad039d84ee97038dc0c18f01f7e9a8c170d2e3ef52cde2eb25c6a1a516c3e0e30be6c4fd05aecdf3039bfbc50189a9970184948f6ac2b523c0e722fed115a6f109d7bf078cfb039d9501f7f37b933b8321cb220be70bd10b990983038101e701a5694d372321150f0b07050301130dda010201bd00170101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1481,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2432 0x2102011106013b03030103010101300d06040101140000001006030508100f21150230010c08020101012a000c129601872be309860a80f3dbe5bf07abaa98d2fb03aafbf3f79502809792adf3018698a88bed3cffb5918324ccb9bdb50c99bde9e709eac7adfd09c1e2968d03a3c2b9ff0395f687af01fbdb89994b000501b50153f3d8b32691d6dd16f180eb0bfe9ef510000501b501a2b6fd018bbcff0186faaf6ce39524a18722e6c915e0d10eb79d07a09b03a5f501fd937fa33ca322db210c872c001a01b501bb01000502e701b502000c8d2be909860a85f1a1dff507aefddd828903acd0b5f5a7028196d3c6b10186db8da4ef3d9de390e124ded58a870c9fc783ad09efb9e49f09c6c0a5cf03a593a1b50397c08cc501fcd8add34f000601b2019db9f126a4d4bf16fcb2d90c849ac70f000501b201a4879f018c82b50187bdc56d99a724b38d22e6c915ebbb0eb79d07a3e903a7c701fe917fa33cc122db210c8d2c001a01b201b401000608af01912bed09860a899aa5dc9907b1b5b5a1bd03adde8cc9b30281ebd4ac85018787d0e09b3db281e5f524eae7bd930ca3cd94b109f2dbb38b09c9d4affb03a69ebbd90398c6e5a901fdabf0cf4b000601b501b9a5c526b1a8ab1783fecd0c8897d30f000501b501a5928b018cb0d90187eaa96dbdb324bf9122e6c915f2d70eb79d07a69d03a8d301fee57fa33cd522db210c912c001a01b501af010100000da902000c972bf309860a8e97ebd6cf07b588f9d0cb03afb2cec7c50282eb95c4c30187cab5f99d3dd0afe5d324fd8389e50ca9d6adf709f7cde9ad09ceb2bfbd03a7efa38f039a90eabf01fea9958955000501b50154e3878326c4a68d178fb0bb0c8e93a510000501b501a6e2ad018cf68f0188adbf6df3c524d19722e6c915fdc10eb79d07a9eb03aaa501ffe37fa33cf322db210c972c001a01b501a801000501b5019f02000c9f2bfb09860a94e9f3cf9707b9f8aa8fb303b1cdfbefdd028495978feb0188a3bceff53df8ed8ffb2595a7effd0cb1e2cfff09fe91878509d4dad49503aa85d7d7039c9e9c8701ffd09b814f000601b5019adeab26ddcde5179ec8a30c968dbd0f000501b501a8f885018dd2d7018987876ebbdd24e99f22e6c9168bf90eb79d07aed303acbd02818b7fa33d9b22db210c9f2c001a01b5019e01000501b5019b02000ca32bff09860a9892f7cbbb07bcb082aee703b2dbd2c3e90284ea97f5bf0188d080aba13e8d8be58f25a1baa3890cb5e8e1830a81b2d5f109d7eedec103ab90f1fb039da4f4eb0280a3ddfd4f000601af01b6c9ff26eaa1d117a694970c9a8ac90f000501af01aa82f1018e80fb0189b3eb6edfe924f5a322e6c91693950eb79d07b18703adc90281df7fa33daf22db210ca32c001a01af019a01000501af019102000cab2c87098607c19fb2edcf03b4f6ffec8102869499c0e70189a987a1f93eb5c98fb725b9df89a10cbdf5838b0a87f5f3c909de96f39903ada7a6c3039fb2a6b30281cae3f549000501af0155eea1a72783c9a917b5abff0ca284e110000501af01ac98c9018eddc3018a8db36fa881258dab22e6c916a1cd0a8fa306faf503afe120000601af01d722db200cab06001a01af0190010200000d8d02000caf2c8b098607c3d78b8d8303b684d6c08d0286e99aa6bb0189d5cadda53ec9e7e4cb25c5f1bcad0cc1fb948f0a8b97c2b509e1aafdc503aeb2c0e703a0b8ff9702829ea6f14f000601ac018a8cfb27909d9517bcf7f30ca681ed0f000501ac01ada3b5018f8be7018aba976fcc8d2599af22e6c916a8e90a92c706faf503b0ed20000501ac013deb22db200caf07001901ac010d8c01020000000cbd2c99098607cc99fffaf903b9f4c5e6b7028992dd8aa1018af1b6ecff3f90d38ed125f0b1ef970cd090cfdd0a96cd96af09ecb1a1df03b299dce503a490b5f50284c2d1a34d000501ad0156ebc5e127bcc2cf17d7c1c90cb3f7d710000501ad01b189af0190ade5018bd6f570cab725c3bd22e6c916c28b0a9e8506faf503b4d720000601ad01b122db200cbd06001a01ad01fd01010000010700810cf902000cc12c9d098603bb829cbac30289e7ddeff5018b9dfaa8ab3fa4f1e3e525fcc4a2a30cd496e0e10a99eee59b09efc5ac8b03b3a4f78903a5978ed9028596949f4d000601a90187b1b527c996bb17df8dbd0cb7f4e30f000501a901b2949b0190dc89018c83d970eec325cfc122e6c916c9a70aa1a906faf503b5e320000601a901c522db1f0cc106001a01a901f801000501a901f302000cc72ca3098603bcd6deb8d5028ae79f88b3018be0dfc1ad3fc39fe3c3268edfeef50cda9ffaa70a9ee19bbd09f4a3bbcd03b4f5debf03a6e193ef028693b8d943000601a901b192f327dc949d17eabfab0cbdf0b50f000501a901b3e4bd0191a1bf018cc6ef71a4d525e1c722e6c916d4910aa69f1a000501a901b501000601a901e322db1f0cc706001a01a901f201000501a901f102000cc92ca5098603bd9dc9e2db028b91dfbb9d018bf7819f833fcdaf8e8d2694e988bb0cdca382e90aa0b282f309f5edc0e303b5bbabd103a7a4c0a10286bd9a9743000601a301bf88dd27e2be9317eea5a50cbfeefb0f000501a301b4a9f30191b8d1018cdda171b6db25e7c922e6c916d7df0aa7f106faf503b7fb20000501a3013eed22db1f0cc907001a01a301f0010200000ced02000ccd2ca90986028be6e0a0f1018ca3c4daaf3fe1cde3a126a0fbbbc70ce0a993ed0aa3d3d1df09f981cb8f03b6c6c5f503a8ab9985028790dd9343000501cc0157daf4b127ef91ff17f5f1990cc3ec8710000501cc01b5b4df0191e6f5018d8a8571dae725f3cd22e6c916defb0aab9506faf503b98720000601cc018122db1e0ccd06001a01cc01ec0102000018011603181809060402020115032508030112000000021e11010115020148280304012f010d0309122e000a02bb010cd32caf0986018ce6a9f3b13ffffbe2ff26b39788990ce6b2adb30aa8c6888109fddfdad103b897adab03a9f59e9b02888e81cd340006019a0184d5ef28828fe11881a3870cc9e7d90f0006019a0185810192acab018dcd9b7290f92685d322e6c916e9e50ab08b06faf503bad91f0006019a019f22db1d0cd306001a019a01e5010005019a010cd52cb10986018cfccbd187408a8b8dc926b9a0a1df0ce8b5b5f50aaa96efb709ffa9dfe703b8dcfabd03aab8cacd0288b7e38b01a6fcfec55892cbd92888b9d7188589810ccbe69f078adde703b7cab70192c3bd018de3cd72a2ff268bd522e6c916edb30ab1dd06faf503bb9f01f2fd7fa33fa922db1d0cd50bc90b990983038101e701a5694d372321150f0b07050301130ce30101019700390101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1481,2,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 160 0xde70200050601d70100050601cd0100051e01bd0216020116021921060213050414140b0110050200000db51900050601b10100050601a90100050601a101000506019b010005060193020100000d8d0700050601ff0100050601f90100050601f30100050601f10100050601ed020100000ce70215020202121f180908020101010112040218010c0104040201011a050200000ce502012b00450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1433component_01Block32 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,2,true⟩,⟨1481,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 188 0xde70200050601d70100050601cd0100052001bd020e0801010148080f011f0f0101090705030112050200000db51b00050601b10100050601a90100050601a101000506019b010005060193020100000d8d0700050601ff0100052901fb020402010306000639015e0211420105050101461a13020418050cf9020300000cf31800050601f10100050601ed020100000ce7020c0d020211094102100005010101180d04050b020204070118050200000ce502011400450101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩,⟨1481,1,false⟩],1483,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block30 (.cons fangEightIntervalAt1433component_01Block31 (.cons fangEightIntervalAt1433component_01Block32 (.nil))))
      18 1395 0x2e2e010e8f020005060189020200060390010100000e81020100000df702010d00130bda010bcb2ba709861594b4c6f3cd09cf8ca09da30786e6ecfbef039aaee089e101f69c86b9870180fcb491d93acfe993d72396a5bf810bdce1eaab09b9cf8fa90992b4faf903939aafe3038691d3d301f1f69cd56dfbc79b50d289c724d3ed8915ff8e9f0bc2cac1059ea1ef039294a9018686e30181dad368c5e122eccb22e6c914f4ad09c0c306fc8f0395c101f3a77b9339f721cb220bcb0197001a01b7018d01000607a001cf2bab0986159bdbcfd1e909d2b5a499c707899ec59ba3039bbcb6dded01f6f1879edb0181a8f7cd853ae487e8eb23a2b7f28d0be0e7fbaf09bcf0de950995c985a50394a5ca87038798acb701f2c9dfd16ea1c2df50edf59b24e0c0f51686da930bc6c7cd05a089a303939f950186b587018287b768e9ed22f8cf22e6c914fbc909c3e706fec30396cd01f3fb7b933a8b21cb220bcf0196001a01ba0187010100000e8502000bd12bad0986159faf9480f709d489e697d9078abab1aafd039c83a287f301f79bc7d1c50181bf99aadb3aee9793b523a8c18bd30be2eb83f109bec1c5cb0997938abb0394eb97990387dbd8e901f2f3c18f6eb4c0c150fbeb8524e6eaeb168ac08d0bc8c69305a0fcfd0393e4cb0186cc9901829de968fbf322fed122e6c914ff9709c5b906ffdd03979301f4a57b933a9521cb220bd101a0001901ba010e84010200000dff02000bd52bb1098615a6d69cdf9309d7b2ea93fd078cf289cab1039d90f8dbff01f7f0c8b7990181ebdce6873b82b5e8c923b4d3bedf0be6f194f509c1e394b7099aa794e70395f6b1bd0388e2b1cd01f3c7848b6edabc855197d6d924f3bed716928c810bccc39f05a2e4b10394efb70186fabd0182cacd699fff238ad522e6c91586b309c8dd07829103989f01f4f97b933aa921cb220bd501a1001a01be01fe01020000010700810df702000bdb2bb7098615b1d0e9ecbd09dcb0b08eb30790c5cdf9bf039ee5bada9101f8f089cfd70182aec1ff893ba0e3e8a723c6ef8bb10becfaaebb09c6d5cad9099f85a4a90397c798f3038aacb6e301f4c4a8c56f93b5ab51c1b8972586bcb9169dbdef0bd2bef105a5bfbf0396bfd90187bff301838de369d691239cdb22e6c915919d09cdd30785df0399f101f5f77b933ac721cb220bdb01a4001a01b701f601000504aa010be72bc3098615c7c684879109e6abbc839f0797ecd6d7db03a28ebed6b501faef8c80d30183b48cb18d3bddbfe7e323eba6a4d50bf98ce1c709d0bab79d09a8c1c3ad039ae8e7df038dc0c18f01f6bef1b97085a7f75294fb9325acb7fd16b4a1cb0bdeb69505aaf5db0399e09d0188cadf0184948f6ac2b523c0e722e6c915a6f109d7bf078cfb039d9501f7f37b933b8321cb220be70197001a01b801e501010000000bf32bcf098615ddbb9ea1e509f0a6c7f88b079f93dfb5f703a5b7c2d2d901fcee8eb1cf0184b9d6e3913c9a9be79f248fddbdf90c859f94d309da9fa3e109b1fde2b1039e8ab6cb0390d4cbbb01f8b9baad58000501bb0152e8be8f25d2b3c116cb85a70beaadb910000501bb019d80e10189d5cb01859abb6baed923e4f322e6c915bcc509e1ab07949703a0b901f9ef7fa33bbf21cb220bf32c001a01bb01d5010100000dcb02000bfb2bd7098615ec89afde9d09f6f8cff0d307a4838ff4df03a7d2effaf101fe988ffcf7018592ddd9e93cc2d991c724a882a4910c8dabb6db09e0e2c1b909b8a5f78903a0a0eb930392e1fd8301f9e0c0a501a6fcfec553a095b725ebdb9916da9d8f0bf2a7d1078adde7039f96b9018ab2930185f4836bf6f123fcfb22e6c915cafd09e7f30798ff03a2d101fb977fa33be721cb220bfb0bc90b990983038101e701a5694d372321150f0b07050301130dca010201be00210101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1471,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2293 0xdbd02000c912be309860a80c087c7ef07ab84a7d6eb03aaead7eda502808ce7f4e3018692f3b0fd3cfcfaa1f324cafcc7c50c98feed9709ea94cd8d09c9d4affb03a3b1c4af0398c6e5a901fbd0f5e950000501b20153f0a7a3269091ed16f08adb0bfde18510000501b201a2a68d018bb7af0187eaa96dbdb324bf9122c8bf15f2d70eb79d07a69d03a8d301fee57eb53cd522bd210c912c001a01b201bc01000602eb01972be909860a85b9a6bfe907aed4d7fbcd03acbde295a302818bbaf3950186d59eed8b3d9b8e838524dd88b5830c9f82e78109ef82e5fb09ceb2bfbd03a580f7a9039a90eabf01fccdadff4b000601b90199e4d526a2ff9b16fbb2dd0c83d7c30f000501b901a3f4fb018bfca90188adbf6df3c524d19722c8bf15fdc10eb79d07a9eb03aaa501ffe37eb53cf322bd210c972c001a01b901b501010300060bea010dad02000c9f2bf109860a8c85cfdfe107b3bfedd7a503aed79acacb0282b4a9c6ad0187add8e7f33dc3a8af9d24f5989cab0ca78889b909f5c0b1e309d4dad49503a795bba1039c9e9c8701fdf3a3c750000601b201d18bed26bc9183178abdb50c8bcaeb0f000501b201a688e3018cd8a1018987876ebbdd24e99f22c8bf168bf90a85b706f4f303acbd20000601b2019b22bd210c9f06001a01b201ac0100050fc1010ca32bf509860a8fabe4afdd07b5f5b8c59103afe3f6e59f028388e0eff90187d9f5e5a73dd7b5c5a92581a08fff0cab8adad509f8df97d709d7eedec103a89fdd9d039da4f4eb01fec69eab4c000501e00154ecdfb926c8d9f7179282e10c8fc4bf10000501e001a792d7018d869d0189b3eb6edfe924f5a322c8bf1693950a88db06f4f303adc920000601e001af22bd210ca306001a01e001a7010100001f01010216031815120701010c23010d0b011200000015010102110710081810030518170b03030305011430000b04b701ab2bfd098607bae0cea0e903b1fdaf9ac70284b1cfc3910188b2afe08f3dffcff1c12599aff7a70cb38ffd8d09ff9ce3bf09de96f39903aab4a195039fb2a6b301ffec93f345000601ac01a486d126e1ebdf17a18db90c97b7e70f000501ac01a9a6bf018de295018a8db36fa881258dab22c8bf16a1cd0a8fa306f4f303afe120000601ac01d722bd200cab06001a01ac019d01000601ac01af2c81098607bd96998ed503b38a8bb59b02858686ecdd0188deccddc33e93dd87cd25a5b7eafb0cb792cea90a82bbc9b309e1aafdc503abbec39103a0b8ff970280bf8ed745000501ac0155bfda9d26eeb4d317a8d2e50c9bb1bb10000501ac01aab0b3018e9091018aba976fcc8d2599af22c8bf16a8e90a92c706f4f303b0ed20000501ac013deb22bd200caf07001a01ac019901010000000cbd2c8f098607c5d1df8f8f03b6f6ce92c10287adc8bea70189f9b294b93eda8b94f725cfd3bfe10cc59beacb0a8de7ae8909ecb1a1df03afa2ba8303a490b5f50282e1bcb54c000601df01a0bee7279ab3e917c385bf0ca99ba10f000501df01ae9389018fb183018bd6f570cab725c3bd22c8bf16c28b0a9e8506f4f303b4d720000601df01b122bd200cbd06001a01df0189010100000501041d15030184150f1509060c13000501de01050e0301011818181202020218031003020c06030202160000001a000801c101c12c93098607c887a9fcfb03b883aaad95028881ffe7f3018aa5cf91ed3eee98ab8325dbdbb3b50cc99ebbe70a918693fd09efc5ac8b03b0acdbff03a5978ed90283b4b79945000601bf01bc92b327a6fcdd17cacaeb0cad94f50f000501bf01af9cfd018fdeff018c83d970eec325cfc122c8bf16c9a70aa1a906f4f303b5e320000601bf01c522bd200cc106001901bf010d850101000017031502311503050c1a040118010e15000707e7010cff02000cc72c99098603b9d6b4d593028980d2e6a5018ae7facdfb3f8cac8c9525ede7a0f30ccfa2b5d10a95f4aceb09f4a3bbcd03b1fc8ef903a6e193ef0284b0efaf44000601a901e5cfe527b9ea8b17d5f2ed0cb38bb30f000501a901b0ebeb0190a3f9018cc6ef71a4d525e1c722c8bf16d4910aa69f1a000501a901b501000601a901e322bd1f0cc706001a01a901fe01000502d601fd02000cc92c9b098603ba9ce2e2bd0289aaeebb8b018afe898cd53f96b2d79b25f3eb9add0cd1a3de9f0a97c3dfe509f5edc0e303b2c19ff703a7a4c0a10284daace143000501ad0156f3b9cb27c08ec517d9d5c30cb5889d10000501ad01b1b0e50190baf7018cdda171b6db25e7c922c8bf16d7df0aa7f106f4f303b7fb20000501ad013eed22bd1f0cc907001a01ad01fc01020000010700810cf902000ccd2c9f098603bba9befd910289ffa5e4d7018baaa68a893faabfeda725fff38eb10cd5a6afbb0a9ae2c5d909f981cb8f03b3cbc1f303a8ab99850285ada7c54d000601a3018f8d9727ccd7b917e19aef0cb981f10f000501a301b2bad90190e8f3018d8a8571dae725f3cd22c8bf16defb0aab9506f4f303b98720000601a3018122bd1f0ccd06001a01a301f801000501a301f302000cd32ca50986028afdf8e389018becd1c6973fc8d3ceb92691fefbef0cdbaaa9a50a9fd0dec709fddfdad103b59af4ed03a9f59e9b0286a9dfdb3d000601a301b8cac927dfc4e717ecc2f10cbef8af0f000601a30189c70191aded018dcd9b7290f92685d322c8bf16e9e50ab08b06f4f303bad91f000601a3019f22bd1e0cd306001a01a301f201000501a301f102000cd52ca70986028ba894b7ef018c82e084f13fd2da99bf269882f5d90cddabd1f30aa1a091c109ffa9dfe703b5e085eb03aab8cacd0286d39d8d3d0006019d01c6b4af27e5e9a117f0a5c70cc0f5990f0005019d01b4cec10191c4eb018de3cd72a2ff268bd522c8bf16edb30ab1dd06f4f303bb9f200006019d01a922bd1e0cd506001a019d01f0010200000ceb02000cdb2cad0986018cc58bc0ff3ff0edfad126aa8ee3970ce3afcbdd0aa68eaaaf0a8487efa903b7afb8e503ac82cfe30287cfd5a301a5ecd6a357eff1e127f8d6cf17fbcdc90cc6ebd70784ce9103b69daf019289e5018ea6e372d991269ddb22c8bf16f89d0ab6d306f4f303bcf101f1ab7eb53fc722bd1d0cdb0bbf0b990983038101e701a5694d372321150f0b07050301130cea010201a000350101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1471,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 212 0xde50200052301db0215020203230b02210c02192405030101010212050dd9020300000dcb1e00050601c30100050601bf0100050601b70100050601ad0100050601a901000522019f020602050101100815021801541d04091224010a02141700052c019b01000506018b020100000d8702060204031818170d0502010101010111070b06060111070118050200000d810205030201011305150102090f5e11020601300c09030116050cff020300000cff4800050601f90100050601f30100050601f1020100000ceb02010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1471,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block34 (.nil))
      22 1949 0x104110c130518140301151b090501040105120000001001181c1875062c0103110202010e25000b04de01c92b9b098614febfacd8f909c59194a8b706ffbfe49dd3039785dc8dbd01f49d84888b7ff6e9dfd53a938d949b22f1eea5dd0bd0cfb79f09afeaa2e50990eaf5e3038ff8e0f70385cea7a101effbd3e16d89d4cf4ffec6cb24adf1c515e8aac30bb6d39d0598ebd3038ef3e50184fbf70181c4a168b3db22e6c922c8bf14f0df09bef106faf50394fb01f2fd7b9339ed21cb220bc90195001a01ba019f0100050696019d02000bcb2b9d098615828fdcfddb09c6e49ed0b50780dac9d4c90397cc8a9ae701f4c79fdcf101808cf89eaf3a9d93dfa122f7f29fc70bd2d0dfed09b1b9d5df0992b4faf90390bdf1f5038691d3d301f0a591936d9cc1fd508cb0b124b495ff15ec8d990bb8d0870599dec9038fb8df018592f50181dad368c5e122eccb22c8bf14f4ad09c0c306fc8f0395c101f3a77b9339f721cb220bcb019a001a01ba019c010200000e9702000bcf2ba109861589b0bdc79f09ca8ab3a0b107839094c2b50398d8e6b5bb01f59bd786bd0180b9959be33ab1a0f5ad2383fa939b0bd6d3b18909b4d8bbd30995c985a50391c893f1038798acb701f0f88bf76dc29cd950a883fd24c0def315f3d2c50bbcc9db059bc4b50390c2d30185c0f1018287b768e9ed22f8cf22c8bf14fbc909c3e706fec30396cd01f3fb7b933a8b21cb220bcf01a0001a01eb0196010200001506040221122306010301010118120114040501140000000403010114040a0e0f1e02011718010c0c011230000a0bd3010bd12ba30986158d80edec8109cbddbdc8af0784aaf9f9ab03999f94c2e501f5c5f2dba30180cfa3dabd3abba7c0b32389fe8d850bd8d4d9d709b6a7eecd0997938abb03928da4ef0387dbd8e901f1a1c9a96dd58a8750b5ede324c783ad15f7b59b0bbec6c5059cb7ab039187cd0185d7ef01829de968fbf322fed122c8bf14ff9709c5b906ffdd03979301f4a57b933a9521cb220bd10197001a01b7019301000604a801d52ba709861594a1ceb5c509cf83d298ab0786e0c4e797039aabf0ddb901f69aaa84ef0180fbc0d7f13acfb4d6bf23968680d90bdcd7aaf309b9c6d4c1099aa794e7039397c6eb0388e2b1cd01f1f4c48d6dfae4e350d1c1af24d3cca115fefac70bc2c099059e9d97039291c1018685eb0182cacd699fff238ad522c8bf1586b309c8dd07829103989f01f4f97b933aa921cb220bd50196001a01ba018d010100000e8502000bdb2bad0986159f92dfa3eb09d3fcf190a5078ab0f58bf9039bfefb85b701f798fd83a10181bdec93ff3aedc8b7d123a891ee970be2dba4dd09beb4edaf099f85a4a90394e6f9e5038aacb6e301f2f0fca36eb3aced50fafee124e6b9cf168aa2c90bc8b6d705a0f5f90393e0af0186cae501838de369d691239cdb22c8bf15919d09cdd30785df0399f101f5f77eb53ac721cb220bdb01a0001901b7010e8402000504c0010be72bb9098615b4f58180b709ddefaf80990791d1d5d5bd039fa58fd5b301f996a380850182c2c38c9b3ba9eff9f523cca9c9930beee398b109c8919f8b09a8c1c3ad039885dfd9038dc0c18f01f4e9eccf6fa4bd8151cdf9c5258c94ab16a0f2cd0bd4a3d305a6a7bd0396fe8b0187d4d90184948f6ac2b523c0e722c8bf15a6f109d7bf078cfb039d9501f7f37eb53b8321cb220be70197001a01b801f301000504bb010bf32bc5098615cad7a2dd8309e7e1ecf08d0798f2b69f8103a2cba4a5af01fb93c8fce90183c79a84b73be697bc9923f0c1a48f0bfaeb8c8509d1edd0e709b1fde2b1039ba4c5cd0390d4cbbb01f6e2dcfb52000601d101a0f4a925b1ef8716b7c2d10be090cf0f000501d1019a9be70188decd01859abb6baed923e4f322c8bf15bcc509e1ab07949703a0b901f9ef7eb53bbf22bd220bf32c001a01d101e30101000069020301020201011307180d07060e14000704a4010dd902000bfb2bcd098615d998e3f08b09eeae969085079dddcbfad903a4e4dcdad701fcbcb7d08101849fd3ff9f3c8eb1e8b12488d18bb70c82f0aebd09d8ab9ccf09b8a5f789039db989c50392e1fd8301f888d2c356000501b20152d89bc125cb80ef16c6cda90be883f710000501b2019cafcf0189bac50185f4836bf6f123fcfb22c8bf15cafd09e7f30798ff03a2d101fb977eb53be722bd220bfb2c001a01b201d801020000000c872bd9098609f8a0d3fff907a4feacc49d03a88af1aad301feb9ddcce50185a4aaf7bb3ccad9aad524ace8e6b30c8ef8a29109e287ceab09c1e2968d03a0d7efb90395f687af01fa81c2ef52000601b201ab96a525f0dbcb16dd9dad0bf3f0f30f000501b2019fcdab018ac4b90186faaf6ce39524a18722c8bf15e0d10eb79d07a09b03a5f501fd937eb53ca322bd210c872c001a01b201c901000501b2010c8d2bdf098609fd99f2f7f307a8cedce8ff03a9ddfbd2d101ffb8b0cb970185e6d6b3c93ce8ed8be724bef4d3f10c94fc9bfb09e6f5e79909c6c0a5cf03a2a7a2b30397c08cc501fafdfb8501a5ecd6a353d4d3d72683c8f916e8c5af0bf9e7b10784ce9103a19c99018b89b30187bdc56d99a724b38d22c8bf15ebbb0eb79d07a3e903a7c701fe917eb53cc122bd210c8d0bbf0b990983038101e701a5694d372321150f0b07050301130dc1010101af00290101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,2,true⟩,⟨1471,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 200 0xde50200052701db020101020101010a0d0118250407171402030f0202020416050dd9020300000dcb2200050601c30100050601bf0100050601b70100050601ad0100050601a901000524019f020405010118160c0e0f020202022a040c0703020201011619000522019b01000506018b020100000d87021a16020f092d03290a08020406020e050200000d8102040714170f1b02021b13021704010e050cff020300000cff3600050601f90100050601f30100050601f1020100000ceb02010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩],1473,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block33 (.cons fangEightIntervalAt1433component_01Block29 (.cons fangEightIntervalAt1433component_01Block26 (.cons fangEightIntervalAt1433component_01Block27 (.cons fangEightIntervalAt1433component_01Block28 (.nil))))))
      16 995 0xf3e010901000646012808183d04070902020201010202041610001b44010100000e83020100000dfd021502121f21020113000503c40101010116021501010a090005010102041c050200000df502010b001007df010e8502000bcf2bad0986159fb186baab09d48ad4b1e5078abb8293b9039c83c6e5f701f79bddd6e10181bfa4f0bf3aee9cb39123a8c49ed70be2ec8a9d09bec2b1ef0995c985a50394ebbba5038798acb701f2f3d6e36eb4caad50fbf2a124e6ee8f168ac2890bc8c79705a0fdb90393e4ef0186cca5018287b768e9ed22f8cf22eccb14fbc909c3e706fec30396cd01f3fb7b933a8b21cb220bcf019b001a01b701840100050697010bd12baf098615a3859bd1f509d5dfbb8dfb078bd7899ba7039ccabeafa901f7c6a5b5ff0181d5cabae13af8adbdcf23aecebec90be4efbfc309c093bdb10997938abb0395b194bb0387dbd8e901f39dbfbd6ec7cbb35189eabf24ed9991168ea8d70bcac68905a1f1a70394aab10186e3bb01829de968fbf322fed122eccb14ff9709c5b906ffdd03979301f4a57b933a9521cb220bd10197001901ef010e81010100000318141c090604030119080f0e0a010110000000090d0303010f0a30110301010130010c0403020201011631000704b301010700810000000bd52bb3098615aaadc6818909d98988c6a7078e8f97ab83039dd8adc28d01f89bb4f4bb01828295cfa53b8ccfd2cb23bae2fead0be8f6aa8f09c3b5d4b5099aa794e70396bcc6e70388e2b1cd01f3f190f16eedcdbf51a5dafb24f9ef951695f5f30bcec3ed05a3d9830395b5b5018791e70182cacd699fff238ad522eccb1586b309c8dd07829103989f01f4f97b933aa921cb220bd5019e001a01b701fb01010000000bdb2bb9098615b5aa85c7e709de87bcdae90791e3acc2cd039fad949ea301f99b8c92950182c586ae8b3bab82f28523cd81de830bef80ca8109c8a8f6fb099f85a4a903988dd2a9038aacb6e301f4eecaff6fa6d0d151cfc3d5258cf09b16a1a9dd0bd4c0c305a6b4cd039785fb0187d7a901838de369d691239cdb22eccb15919d09cdd30785df0399f101f5f77b933ac721cb220bdb019d001a01ba01f3010100000de302000be72bc5098615cba384d5a309e884a583ed07998bd6f1e103a2d6e1d6cf01fb9abacdc90183cae7ebd73be7e9b0f923f1bf9daf0bfb9589e509d28fbc8709a8c1c3ad039bafe9ad038dc0c18f01f6e9bf9b7098d6f552a3958925b2f2a716b891b10be0b9ef05abebe1039aa7870188e2ad0184948f6ac2b523c0e722eccb15a6f109d7bf078cfb039d9501f7f37b933b8321cb220be70bcb0b990983038101e701a5694d372321150f0b07050301130de2010201bd001d0101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1459,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2345 0x110403451202040201181601010d02040501120000006a06030202011815031815020114140305080a0102020101182f000b10ee01912bd7098609f686fcfca307a3afe496ef03a7acfefee101fe81b2cc87018586e9ded93cbda4b6d724a4e2d4810c8ca0f1ab09dff2eca909c9d4affb039ffbcee30398c6e5a901f9ca95d54b000601b50198dcc725e8aa8916d8999f0bf19fc10f000501b5019ef1a9018aa5e30187eaa96dbdb324bf9122a4b315f2d70eb79d07a69d03a8d301fee57db13cd52299210c912c001a01b501cd010005049c01c702000c972bdd098609fafb86d7d507a6fcafc8e903a8feacf2c701feff81ab910185c8cff88f3cdb98d9c124b6dbcfa70c929ec58d09e4dbfbbf09ceb2bfbd03a1c9a995039a90eabf01fac5cbf34f000601b501c1eed125fb83df16e3b5b90bf78fe70f000501b501a0bebf018aea950188adbf6df3c524d19722a4b315fdc109feef06edd703aaa520000501b5013cf32299210c9707001a01b501c601000509d501bd02000c9f2be509860a81c0bea6ed07abe2bee0e103ab95bfb7cf0280a6bfd4c90186a0adc4d73d838987f924ced29eaf0c9a9bb4e509eb92e58709d4dad49503a3dbccad039c9e9c8701fbea949b4f000501b20153f8dc892693fba716f2b0b10bfefaef10000501b201a2d087018bc5ad018987876ebbdd24e99f22a4b3168bf90a85b706edd703acbd20000601b2019b2299210c9f06001a01b201bc01000602e701a32be909860a84e39a8eb907ae95c6acdd03aca188da930280fa9ee9a50186cc9caafb3d97819f9524dacdc5f30c9e99ecd109eeae99eb09d7eedec103a4e4ddf9039da4f4eb01fcbcb8af4b000601b5019492e526a0b78b16f9eded0c82f0b30f000501b501a3d8eb018bf2f90189b3eb6edfe924f5a322a4b31693950a88db06edd703adc920000601b501af2299210ca306001a01b501b701000505bf01af02000cab2bf109860a8ba8d1ddd107b2fbd5c4d503aeb89b9f9b0282a1dd92dd0187a3f9f7c33dbef1cdcd24f2c494fb0ca696dca909f4e583b309de96f39903a6f78191039fb2a6b301fde180d74f000601b201cb809d26b9aed31788e8e50c8adbbb0f000501b201a5eab3018cce91018a8db36fa881258dab22a4b316a1cd0a8fa306edd703afe120000601b201d72299210cab06001a01b201ae010006089101af2bf509860a8ecbadc59d07b5aedd90d103afc3e4c1df0282f5bca7b90187cfe8dde73dd2e9e4e924febfbcbf0caa95949509f880b89709e1aafdc503a88092dd03a0b8ff9701feb3a4eb4b000501ac0154e6b6f926c5eab71790a6a10c8ed0ff10000501ac01a6f397018cfbdd018aba976fcc8d2599af22a4b316a8e90a92c706edd703b0ed20000501ac013deb2299210caf07001a01ac01a901000601ac01bd2c83098607bde1b7dac303b3aca4facd02859ac9affb0188e9acc3e53e98ceb68b25a8af86ed0cb88fd7cf0a83a0b0f509ecb1a1df03abe090a703a490b5f50280d3a3b145000601ac01c6b6bb26f1bbd517aabdb30c9cacad0f000501ac01aad1f5018e9ba7018bd6f570cab725c3bd22a4b316c28b0a9e8506edd703b4d720000601ac01b12299200cbd06001a01ac01990100050a81010cc12c87098607c094bfa6bf03b4b7ee9d910285eea8c4d70189959baa893eacc6cda725b4aaaeb10cbc8e8fbb0a86bbe5d909efc5ac8b03ace9a1f303a5978ed90281a5c7c546000501af0155e1ed9726fdf7b917b1faef0ca0a1f110000501af01abdad9018ec8f3018c83d970eec325cfc122a4b316c9a70aa1a906edd703b5e320000601af01c52299200cc106001a01af0195010100000d8f02000cc72c8d098607c3e18ad8b903b6899c90f70286ebf7a3e10189d781c3bf3ecabaf09125c6a3a9d70cc28be39d0a8ba4f4ef09f4a3bbcd03aeb6fca503a6e193ef0282a0fde34f000601af018affa12790d18f17bd97890ca692970f000601af01a7ef018f8da5018cc6ef71a4d525e1c722a4b316d4910aa69f19000501af01b501000601af01e32299200cc706001a01af018e01000501af018d02000cc92c8f098607c4facebeb703b6cf80e299028795e6ee8f0189ecf8f6d13ed4b6fbdf25cca0fdb90cc48aff930a8cf2cfa109f5edc0e303aefbc58b03a7a4c0a10282ca8fed49000601a90198dacf2796ef8117c0f5e70ca88cf90f000501a901adeca1018fa48b018cdda171b6db25e7c922a4b316d7df0aa7f106edd703b7fb20000501a9013eed2299200cc907001a01a9018c010200000d8902000ccd2c93098603b7daca84dd0287e9c682eb018a98e7dcf53ee8af92fb25d89ca4fd0cc889b6ff0a908e848509f981cb8f03b084d6d703a8ab998502839cb48149000601a601b491ab27a3aae517c8b3a30cac82bd0f000501a601aef585018fd1d7018d8a8571dae725f3cd22a4b316defb0aab9506edd703b98720000601a6018122991f0ccd06001a01a6018801020000000cd32c99098603b9abf7f8c30288e794e1f5018adacdf6ab3f86a3b5e525ea95a0a30cce878ae10a94f7939b09fddfdad103b1d2b18903a9f59e9b028497ea9f46000601da01dda3b527b684bb17d3cfbd0cb1f2e30f000501da01b0c29b01909689018dcd9b7290f92685d322a4b316e9e50ab08b06edd703bad920000601da019f22991f0cd306001901da010d810101000011040518170c160501040505131302020119120000001c030413061e170b020102021914020c020b01011431000b01d401d52c9b098603b9f1dcc9e502899184aca3018af0c5a9bd3f909fc1b325f092f4850cd086a6d70a96c4edcd09ffa9dfe703b296f9ef03aab8cacd0284c0fca93f000501ce0156eafee327bca2ad17d7ae9b0cb3edc510000501ce01b186cd0190acef018de3cd72a2ff268bd522a4b316edb30ab1dd06edd703bb9f20000601ce01a922991f0cd506001a01ce01ff01010000020101034e09040f2001040109060406100000000202134702010101010113051102110d102a000a01a7010cdb2ca10986028a8ed38bad018bb2abc2f33fae93e49d26828befab0cd683fab90a9badfce30a8487efa903b3e4d4a103ac82cfe30285bcb2c701a4bfbfc7579490ed27cefc8317e2cab50cb9ddeb06fda1dd03b2d3e30190f1a1018ea6e372d991269ddb22a4b316f89d0ab6d306edd703bcf101efaf7db13fc722991e0cdb0bb30b990983038101e701a5694d372321150f0b07050301130cf90101019d00330101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1433component_01Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1459,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 194 0xdf70200050601eb0100050601db0100053701d502401c0b07010201010f14220301010e050dd3020300000dcf02071b120610080c0a011218070d09022a00065a010dc70200050601bd0100050601b90100050601af0100050601ab01000506019b01000506019701000506018f01000506018d010005060189010005060183020100000d8102150102150328130802033d040501010110050200000cfb020b0803020101152a12020402020202011817010b010702041805023b00450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1459,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block39 (.nil))
      26 2080 0xbbf2b85098614d6cb99c4c309b2ffa2f0cd06f29988c1c10390ffe0faef01f0ccd3e3a97e83caadf739a4c4dad922afc2e9cf0bbac0f8c5099e80f2a70988f8dbf5038a80a68d0382fdc9a701ecb3b0bb6bbaa1d54ee6bae923e8e0c715beed910ba0f68f058efbc10388fda70182ff8d0180d4a767d9bd22c8bf22a4b314ded909b6d706f4f303929d01f1ab7b9339bb21cb220bbf0197001a01b901c101000507c901b302000bc92b8f098614e8ca92bea509bb9688b3cb06f898dbbfb70393dcd8919901f29e81d78f7ef19fadd139d6b194df22cdb78cb90bc4bd849309a685b6a10990eaf5e3038cd7928b0385cea7a101ee818aed6c97e2834fab83cf2487f68115d1c6e70baadbf90593b5b7038bd3a10183f18b0181c4a168b3db22e6c922a4b314f0df09bef106faf50394fb01f2fd7db139ed21cb220bc90199001a01b901b201000501b901af02000bcb2b91098614ec96ddf09f09bce7b6a7b106f9b29fa5b50394a2bce2bb01f2c7f1a1bd7f8796e0e339e0ada0ad22d3b4e09b0bc6bca08909a7d390d30992b4faf9038d9bdaf1038691d3d301eeaa9cf76caabbd94fb8defd248e93f315d5a5c50bacd6db0594a7b5038c97d3018487f10181dad368c5e122eccb22a4b314f4ad09c0c306fc8f0395c101f3a77db139f721cb220bcb0199001a01b901ae010200000ea902000bcf2b95098614f3aff4d49309c08a928efd06fbe5a6f1b10395ae8684ff01f39bd0b6997fb385c78739f4a5b7c922dfb087df0bcabad7f509aaeec5b70995c985a5038ea4ecbd038798acb701eefcc18b6ccfef854fd495d9249acfd715dce3810bb0cc9f05968bb1038da0b70184b5bd018287b768e9ed22f8cf22a4b314fbc909c3e706fec30396cd01f3fb7db13a8b21cb220bcf019f001a01ba01a80100050abd01070081000bd12b97098614f6fcc0868d09c1dbc082e306fcfeead7af0395f3ead6a101f3c5c080c77fc8fcfa9939fea1c39722e5addbc10bccb9f3eb09acbc9fe90997938abb038ee9b5a30387dbd8e901efa5d3956ce2c8db4fe1f18724a0edc915e0c1df0bb2c7810596fdaf038de4e90184cca301829de968fbf322fed122a4b314ff9709c5b906ffdd03979301f4a57db13a9521cb220bd1019a001a01e401a501010000054b6c0c0101260a0d0602040c0000001b241d040c060201010113061502010208060306142a000a0aa7010bd52b9b098614fe95d6ea8109c4fe9beaaf06ffb1f2a3ab0396ffb3f8e501f4999f95a37ff4ebe0bd3a9299dab322f1a983850bd0b8abd709afd7d4cd099aa794e7038ff2c6ef0388e2b1cd01eff7f7a96d87fc874ffda7e324ada9ad15e7ff9b0bb6bcc50598e1ab038eedcd0184f9ef0182cacd699fff238ad522a4b31586b309c8dd07829103989f01f4f97db13aa921cb220bd50196001a01ba019f010100000e9702000bdb2ba109861588fbb8ffef09c9f2a5c5e10782febdd5a50398d0e1eccb01f596edf4ad0180b6d1f9f33ab08dfd9d2383a1feab0bd6b5ffb909b4c0e3e3099f85a4a90391c0a1a1038aacb6e301f0f3adc76dc0898950a6b9ed24c0838315f39bb50bbcaceb059bb7a50390bae30185bea101838de369d691239cdb22a4b315919d09cdd30785df0399f101f5f77db13ac72299220bdb01a0001a01b7019601000507b0010be72bad0986159ec6fdabcb09d3dab8fcc5078a97d4b999039bf3bdd49701f7928bb2c10181ba9eacdf3aebf6c2f123a793f4f70be2b1a6fd09be93828f09a8c1c3ad0394dbd685038dc0c18f01f2ea9a836eb0a38d50f8de8124e5b6af1689d3e90bc88db705a0e3990393d58f0186c7850184948f6ac2b523c0e722a4b315a6f109d7bf078cfb039d9501f7f37db13b832299220be70197001901b8010e8501010000000bf32bb9098615b492c1d7a709ddc2ccb3a90791b0eb9d8d039f9699bbe301f98da8f0d50182bdeadfcb3ba7df88c523cb85ebc30beeaccec109c7e5a0bb09b1fde2b10397f78ae90390d4cbbb01f4e186bf59000501bb0151cb8295258ae9db16a08c9d0bd3ee8310000501bb0196efbb0187cfe901859abb6baed923e4f322a4b315bcc509e1ab07949703a0b901f9ef7db13bbf2299220bf32c001a01bb01f5010100000deb02000bfb2bc1098615c2c4ef9f8f09e4888482c1079696fab58503a1adac80eb01fab4e79a8d018395c8ac933bcfcfb6fd23e2fcbacb0bf6a9be9909ce9c8a8309b8a5f789039a89ae810392e1fd8301f685cee75b000601bb0181efcd25a3e1a316af87950bdbd98b0f000501bb019981830188ab810185f4836bf6f123fcfb22a4b315cafd09e7f30798ff03a2d101fb977db13be72299220bfb2c001a01bb01ea010200000ddb02000c872bcd098615d890b3caeb09edf097b9a5079db09198f903a4d087e8b701fcb084d8a101849994deff3c8bb7fcd12486eeb1970c82a4e5dd09d7eea8af09c1e2968d039da4e2e50395f687af01f7fcbba35b000601cb01d493e125c994cf16c5bfc90be7b9d70f000501cb019c9baf0189b3e50186faaf6ce39524a18722a4b315e0d10eb79d07a09b03a5f501fd937db13ca32299220c872c001a01cb01da0102000001272230110402010804070301020e14000701ba010dd302000c8d2bd3098609f2e4a194d707a0fcdccaf303a6a1b5dc9d01fdadd3b7ab0184dafaf8b53ca9ac9fbb2498e7acbd0c88a2b9bf09dcd7b7c509c6c0a5cf039ef2bd970397c08cc501f8f7f1c101a4bfbfc752fda5eb25dbeea516d0dbe30beda9fd06fda1dd039de8c50189f8970187bdc56d99a724b38d22a4b315ebbb0eb79d07a3e903a7c701fe917db13cc12299210c8d0bb30b990983038101e701a5694d372321150f0b07050301130dd2010201b3002f0101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,2,true⟩,⟨1459,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 189 0xdf70200050601eb0100050601db0100053501d50205081b1020160119290403010c050dd3020300000dcf0202020d020c30150317220404020301022900055a010dc70200050601bd0100050601b90100050601af0100050601ab01000506019b01000506019701000506018f01000506018d010005060189010005060183020100000d81021704340f04010b0d301107690c02010110050200000cfb020e04040101190c2b040204060118180b020301081405023700450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩,⟨1459,1,false⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block41 (.cons fangEightIntervalAt1433component_01Block40 (.cons fangEightIntervalAt1433component_01Block42 (.nil))))
      18 110 0x21620105020201012f02180a03040712040221070107011415002c68010ec30200050601b30100050601b10100050601ab0100050601a70100052801a10213060118180e04060c02030d000601010118180c01070201021a050200000e99020100000e8702011800210101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1453,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2334 0xdd702000c912bd1098609f0eab7d6bd079fc5c2b6f103a5ce92c7bf01fcfbd7f7d90184c0e4f5c73c9db9c1892491d5da9f0c85f1f3b509dae1fbf709c9d4affb039ea0d3fd0398c6e5a901f8c6e5cb50000501b50152ecf79925d4b69716cca0c10beafedf10000501b5019d96f70189dcfd0187eaa96dbdb324bf912292ad15f2d709f9f906ea8903a8d320000601b501d52287210c9106001a01b501d601000502ff01cf02000c972bd7098609f5dbf6e3cb07a3909bafb703a79ed2a19901fdf8e4c78f018582a8bdd13cbb9e84df24a3c59cb90c8becb49309dfc8c6a109ceb2bfbd039fedc28b039a90eabf01f9c1daed4f000601ca0195f3cf25e7868116d7b6e70bf0ebf90f000501ca019ee3a1018aa18b0188adbf6df3c524d1972292ad15fdc109feef06ea8903aaa520000501ca013cf32287210c9707001a01ca01ce010200000e062d0301a70c0805130401010c1300070681010dc502000c9f2bdf098609fc9df5cab307a7f3e7a5bf03a9b4d1ee9101ff9fcadbd70185d9d7f3893ce2f9b4a724bbaf9fb10c93e58abb09e5fbfed909d4dad49503a1fed4f3039c9e9c8701fae5ccc550000601b501ccc49725fff0b916e6a9ef0bf8d2f10f000501b501a0f3d9018afbf3018987876ebbdd24e99f2292ad168bf90a85b706ea8903acbd20000601b5019b2287210c9f06001a01b501c401000501b501c102000ca32be3098609ffbef4fde707aaa5cda0c303aabfd1d4cd01fff2fde5fb018685afcde53cf6e78c8b24c7a4a0ed0c97e1b5cf09e995daf509d7eedec103a3879ea7039da4f4eb01fbb7c5b14f000501b50153e7ecbb268ca5d516ede3b30bfcc6ad10000501b501a1fbf5018ba9a70189b3eb6edfe924f5a32292ad1693950a88db06ea8903adc920000601b501af2287210ca306001a01b501c001000507d601b702000cab2beb09860a8680f3e4cf07af899996cb03acd5d1a1c5028199e3fac30186dcdf839d3d9ec2bbd324df8ea3e50c9fda8bf709efc993ad09de96f39903a598b18f039fb2a6b301fcdbb7894f000601b2019ebd8326a5908d16fcd6bb0c84ada50f000501b201a48cad018c848f018a8db36fa881258dab2292ad16a1cd0a8fa306ea8903afe120000601b201d72287210cab06001a01b201b601000607d001af2bef09860a89a1f3988307b1baff91cf03ade0d188810281ed9784e7018788b6ddf93db2b093b724eb83a5a10ca3d6b78b09f2e2efc909e1aafdc503a6a0fac303a0b8ff9701fdadaff54b000501de0154b9e5a726b1c5a917848fff0c88a0e110000501de01a594c9018cb1c3018aba976fcc8d2599af2292ad16a8e90a92c706ea8903b0ed20000501de013deb2287210caf07001a01de01b101010000170101010f212c1c1803090604010101100000000b0602010202142d1a020201011e10020c0b0101142e000b01e201bd2bfd098607b9e9a4809d03b1c790aed302849189e8e50188a1a9dbbb3df7f086d52594dceab30cb1c9ce9109fdfcf2ab09ecb1a1df03a9fefbb903a490b5f501ffcc96ef45000601e20199b2a526dcffcb179e99ad0c95f4f30f000501e201a8f1ab018dd0b9018bd6f570cab725c3bd2292ad16c28b0a9e8506ea8903b4d720000601e201b12287200cbd06001a01e201a101010000140513051806121101010f00051d01181203030f04061600000010021819180c0603020103152c0101010101121e000a09af010cc12c81098607bc9b89fba103b2d290958f0284e4bcf3890188cd81b6973e8bdddeb925a0d1ebef0cb5c5f9a50a8196cec709efc5ac8b03ab87c4ed03a5978ed902809e8fdb46000601af01b4dac926e9b4e717a5d2f10c99e8af0f000501af01a9f9c7018dfded018c83d970eec325cfc12292ad16c9a70aa1a906ea8903b5e320000601af01c52287200cc106001a01af019d010100000d9702000cc72c87098607bfe5e2f3e703b4a2cfeee90285e1c9c2bf01898ec4fea13ea9c2a28f25b2c1ae890cbbc0ba830a85fd98f109f4a3bbcd03acd4b2fb03a6e193ef02819984fd4f000601af01ddd6ff26fc84d117b0e9970c9fd5c90f000501af01abc5f1018ec1fb018cc6ef71a4d525e1c72292ad16d4910aa69f1a000501af01b501000601af01e32287200cc706001a01af0196010200000d9502000cc92c89098607c0fed5f1a903b4e88fe28702868ba387d10189a4b0ebcf3eb3b98e8125b8bbeee70cbdbecfcd0a87ca86ff09f5edc0e303ad98d7d503a7a4c0a10281c281b34f000501ac0155ebab9127829f9f17b4c5f90ca1cfa710000501ac01ac89ff018ed8d5018cdda171b6db25e7c92292ad16d7df0aa7f106ea8903b7fb20000501ac013eed2287200cc907001a01ac019401020000000ccd2c8d098607c3b0bbecad03b5f38fc8c30286ded691f50189d088c6ab3ec7a6e5e525c4b0f0a30cc1bafae10a8ae3e39b09f981cb8f03aea1a18903a8ab9985028293fa9f4c000601a60186d3b5278ed4bb17bbffbd0ca5c2e30f000501a601ad929b018f8689018d8a8571dae725f3cd2292ad16defb0aab9506ea8903b98720000601a601812287200ccd06001a01a6018f01000601a601d32c93098603b7c3cfa29d0287dbe2e1ab018a91cc8eb53ee58ba9bb25d6a0b2bd0cc7b5bbbf0a8fcaadc509fddfdad103afee8f9703a9f59e9b02838eefc13f000601a601afcfeb27a1a4a517c795e30cabaffd0f000501a601aedec5018fca97018dcd9b7290f92685d32292ad16e9e50ab08b06ea8903bad920000601a6019f22871f0cd306001a01a6018901000601a601d52c95098603b8898f95bb028885bca6bd018aa7b7fbe33eef8295ad25dc9af39b0cc9b3d1890a91979bd309ffa9dfe703b0b2b3f103aab8cacd0283b7ebf73f000601a601bda3fd27a7bef317caf2c50cada9db0f000501a601afa2d3018fe0f1018de3cd72a2ff268bd52292ad16edb30ab1dd06ea8903bb9f20000601a601a922871f0cd506001a01a6018701000501a6010cdb2c9b098603b9d9ceef95028982c8f5f3018ae8fbc3ed3f8ce6d98325ee8ab5b50ccfae91e70a95fde5fd0a8487efa903b1ffa1ff03ac82cfe30284b2e19901a3e8f49956e6a0b327ba8edd17d688eb0cb396f506f9cbc303b0eefd0190a4ff018ea6e372d991269ddb2292ad16f89d0ab6d306ea8903bcf101eeb17cef3fc722871f0cdb0bad0b990983038101e701a5694d372321150f0b07050301130d81010101a300350101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1453,2,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 181 0xdff0200050601f50100050601e50100050601dd0100050601d70100050601d10100052101c702072604061811020201010116022d030110050dc5020300000dc11c00050601b70100050601b30100054001a30222010127051c090602021d180408010402020301141700051e019f021508050129011e01110501012f05050204020202030116050200000d971f000506019501000506019101000506018b010005060189020100000d8302010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1453,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block44 (.nil))
      26 2222 0xbb32af30986228580bfda9f14b699f382f909a4a385deb706e7b3a6abd3038c8bd79fbd01edd3e7c68b7cbe97e1d538cae7f29b21f9d7f7dd0ba8c7fd9f098fc5c4e508ffbcbcf103859796f702ffe9befb01e9c18de16a91facf4deb84cb23b0d3c5159d98c30b8fa59d0586f9d3038495e50181b1f77fcdfb66ed9922a4b32292ad14c98509aceb06edd7038ef901efaf7b9338ff21cb230bb3019c001a01e401df01010000181b141601020101011318040e0c0e0000000204020102020113021a17025a1e300a0d02122a000a11a7010bbf2aff098614cbda88d69d09ae8683f8d306eec8d89cdf038facd6d2f101efce80e4f77dc19ef1e93986b0f9c7229db6fc910bb4bcfedb099992d9b90988f8dbf50388b0f3930382fdc9a701ebb6f8a56b81d9cb4ebcfdb723d5f39915b3c58f0b9affd1058ca2df0387aeb90182ba930180d4a767d9bd22c8bf2292ad14ded909b6d706f4f303929d01f1ab7cef39bb21cb220bbf0196001a01b601cb01000605de01c92b89098614ddcfc5b0fb09b698c2b99506f4c59790a903928896938701f19ec0bed17eaeba94cf39b883958122bb9bbfe70bbeb3eacd09a192ffff0990eaf5e3038b86aad50385cea7a101ed83e6b36bdee8dd4f81a29123f4f89f15c694f90ba4e0a70590daa9038a82ff0183abd50181c4a168b3db22e6c92292ad14f0df09bef106faf50394fb01f2fd7cef39ed21cb220bc90195001a01b901bb01000505de01b902000bcb2b8b098614e19a9ea9c109b7e98292ef06f5de8a8deb0392cdd686a501f1c89a83e37ec4a681fd39c1fa80f322c19680c50bc0b2809709a2dfee8d0992b4faf9038bcacfaf038691d3d301edace2e96bf1b8c74f8ef6a323fb92ed15c9f1db0ba6da850591cbeb038ac78d0183c2af0181dad368c5e122eccb2292ad14f4ad09c0c306fc8f0395c101f3a77cef39f721cb220bcb0199001a01b901b801000505de01b302000bcf2b8f098614e8afd09acd09bb8a81c6a306f88ff088ef0393d8d5ece101f29bcd8e877eeffddcd939d5e7d8d722cd8b82810bc4aeabab09a5f9caa90995c985a5038cd398e3038798acb701edfedbd56c96d89b4faa9ec72487c88915d1ab9f0baacdc10593aeef038bcfa90183efe3018287b768e9ed22f8cf2292ad14fbc909c3e706fec30396cd01f3fb7cef3a8b2287220bcf0199001a01b601b2010006079a01d12b91098614ebfaa9939309bcdac19ffd06f9a8e386b103949e95dfff01f2c5a6d3997f85e9ca8739dfdec4c922d385c2df0bc6acc0f509a7c6b8b70997938abb038d97bdbd0387dbd8e901eea7d88b6ca9a8854fb7f2d9248de2d715d588810bacc79f0594a0b1038c93b7018486bd01829de968fbf322fed12292ad14ff9709c5b906ffdd03979301f4a57cef3a952287220bd10195001a01b601af010005079c010bd52b95098614f38fdb849f09bffbc0d3b106fbdac981b50395a995c6bb01f398d9ddbd7fb1c1a4e339f3cc9cad22defac49b0bcaa8ec8909aae094d3099aa794e7038ea086f10388e2b1cd01eef9d0f76ccec7d94fd39afd249a97f315dcc1c50bb0badb059683b5038d9bd30184b3f10182cacd699fff238ad52292ad1586b309c8dd07829103989f01f4f97cef3aa92287220bd50196001a01b901a9010100000ea102000bdb2b9b098614fdefe5edf109c4ecffe0bf06ffa5a1f9fb0396f9d5a09501f495e6acf37ff384eced3a91b0e08322f0ea86b50bd0a3ace709afc6defd099f85a4a9038fecf4ff038aacb6e301eff4c6996d86b7974ffc97b324ace7dd15e7d7eb0bb6a7f50598d7fb038ee7fd0184f7ff01838de369d691239cdb2292ad15919d09cdd30785df0399f101f5f77cef3ac72287220bdb019f001a01ba01a0010200000e8f02000be72ba709861593affbc19509cecffdfadb0786bad3eb87039a9ad4d3c901f68fffcbdf0180f68bfd813accf9e7af2394c98ae90bdc98aea309b993f3d109a8c1c3ad039386d19b038dc0c18f01f1eab0dd6df6969350ce909f24d287b115fe84b70bc282a9059e8187039280d10186809b0184948f6ac2b523c0e72292ad15a6f109d7bf078cfb039d9501f7f37cef3b832287220be701a0001901bb010e8e010200000dff02000bf32bb3098615a8f09194b909d8b2fc94f7078dd085dc93039dbbd486fd01f88a98eacb0181f9938d953b88c2eedb23b8a88f9d0be88dafdf09c2e188a509b1fde2b10396a0adb70390d4cbbb01f3e09ba15c000601b801a0898b24f7a7851694b1830bcddcdd0f000501b8019599a5018788b701859abb6baed923e4f32292ad15bcc509e1ab07949703a0b901f9ef7cef3bbf2287220bf32c001a01b801fe01020000000bfb2bbb098615b79af4f6d109def4fafbdf0792b3d1d29b039fd1d3d3f501f9b0feff930182d0c2c2cd3bb09e9ea323d09292950bf086868709c994c0dd09b8a5f7890398b1c09f0392e1fd8301f5848cf958000501b80151d6d9d3259091bd16a3a48b0bd5c3d510000501b80197a9dd0187e39f0185f4836bf6f123fcfb2292ad15cafd09e7f30798ff03a2d101fb977cef3be72287220bfb2c001a01b801f301000601b801872bc7098615ccdb8ac9f509e8d7f995fb0799c983c3a703a2f2d387a901fbab989dff0183d3c9d2e13bebe7a5cf23f3f196c90bfbfb87c309d2e1d5b109c1e2968d039bcb9cbb0395f687af01f6f9f7bd51000601b801a8d2bf25b5b19116b9d0d70be19e890f000501b8019ac2b10188ebbb0186faaf6ce39524a1872292ad15e0d10eb79d07a09b03a5f501fd937cef3ca32287220c872c001a01b801e301000501b8010c8d2bcd098615d7bb95b3c709edc9b8a389079d93dcbbed03a4c392e18301fca8a4edb50184958d9aeb3c89cbe9a52485e0d8e30c81f5c8a109d7c89fdb09c6c0a5cf039d988ac90397c08cc501f7f4ecdf01a3e8f49952d1cef525c880fb16c4e6fd0be78ba306f9cbc3039c8edb0189afc90187bdc56d99a724b38d2292ad15ebbb09f6d506ea8903a7c701eeb17cef3cc12287220c8d0bad0b990983038101e701a5694d372321150f0b07050301130ddb010101b500310101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,2,true⟩,⟨1453,1,true⟩],1513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 171 0xdff0200050601f50100050601e50100050601dd0100050601d70100050601d10100051f01c702120716021f0b1201042c041707020e050dc5020300000dc11a00050601b70100050601b30100053801a3020207020102600c08040411020a100e1100051c019f02040202010101010201011405181107581948050314050200000d971d000506019501000506019101000506018b010005060189020100000d8302010900450101000100
      (by decide) ⟨756, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1433component_01Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩,⟨1453,1,false⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block46 (.cons fangEightIntervalAt1433component_01Block45 (.cons fangEightIntervalAt1433component_01Block47 (.nil))))
      20 108 0x968011a031b160217010607043103030909071000126801b501003c68010ee10200051e01cd02311628030601161301060c010101020810050200000ebd1900050601bb0100050601b30100050601b10100050601ab0100050601a1020100000e9102010900250101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1451,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2373 0xc972bd5098609f3fc9c929d07a1ec94d1d103a6d489b0df01fdcc85d0b90184eaf0d4e73cb0cabde9249d938bbf0c89dbd99509ddecdf9709ceb2bfbd039fa49fdd039a90eabf01f995dfeb4d000601b201879ff925e0b1b716d3b7a10beedfff0f000501b2019e9a97018a88dd0188adbf6df3c524d197228cab15fdc109feef06e8ef03aaa520000501b2013cf32281210c9707001a01b201d101000608df019f2bdd098609fabd8880f507a6cef4e78903a8e9d880a701fef2ceb3b10185c290d7ef3cd89eede124b4f8f5870c91d2fcad09e49f879f09d4dad49503a1b582b5039c9e9c8701fab9b4d34b000601b501bde6f125f997bf16e2a7d90bf6c5c70f000501b501a0aa9f018ae3b5018987876ebbdd24e99f228cab168bf90a85b706e8ef03acbd20000601b5019b2281210c9f06001a01b501c7010005039901c302000ca32be1098609fdddbdf8a107a980a4f1e503a9f4bfa88b01ffc5f2e4ed0185ede0d9b33cec8985dd24c0ebe9eb0c95cecdf909e7b89ba309d7eedec103a2bdb3e1039da4f4eb01fb8b9f874f000501e40153d98aad2685cac316e9dff50bfab8ab10000501e401a1b2a3018b90e10189b3eb6edfe924f5a3228cab1693950a88db06e8ef03adc920000601e401af2281210ca306001a01e401c201020000110405150330110416040117010c05020204120000001f01022d0518120302011206161203030201122e000b0ce501ab2be909860a849ea9e6f907ade385879d03ac8a8df7d30280ecbbc7e50186c580dcbb3d93ddb5d524d8d1d3b30c9dc5f19109edeac3ab09de96f39903a4ce96b9039fb2a6b301fcaef3ef4b000601b5018fd1a5269eb0cb16f8d0ad0c829df30f000501b501a3c2ab018bebb9018a8db36fa881258dab228cab16a1cd0a8fa306e8ef03afe120000601b501d72281210cab06001a01b501b901000506ec01b502000caf2bed09860a87bedfdea507b094b591f903ad94f59fb70281bfdff9a10186f0d0ddff3da7c7cdd124e4c4c8970ca1c1c2dd09f183d7af09e1aafdc503a5d6c7e503a0b8ff9701fd80dea34f000501af0154aaf4e126aae3cf178088c90c8690d710000501af01a4caaf018c98e5018aba976fcc8d2599af228cab16a8e90a92c706e8ef03b0ed20000501af013deb2281210caf07001a01af01b401000506e601a502000cbd2bfb098607b8c19db7bb03b0fadeead50283e39fa6b3018889a8e3ad3decfba1c3258e96e0f50cafb2a0a709fc9bddbd09ecb1a1df03a9b3f4bf03a490b5f501ff9f92d949000601b0018ab0f326d6969d179a8dab0c93e2b50f000501b001a8a6bd018db7bf018bd6f570cab725c3bd228cab16c28b0a9e8506e8ef03b4d720000601b001b12281200cbd06001a01b001a40102000001070081000cc12bff098607baf2cdc29703b285c692b90284b6c3d7ef0188b4f8e4f13e80e5b9bf259a89d5d90cb3adf1f309ffb4f1c109efc5ac8b03aabca5eb03a5978ed901fff0fd8d50000601ac01a5d4af26e2c9a117a1c5c70c97d5990f000501ac01a9aec1018de4eb018c83d970eec325cfc1228cab16c9a70aa1a906e8ef03b5e320000601ac01c52281200cc106001a01ac019f01000601ac01c72c85098607bebcd5d2a103b3d5e18e8f0285b3baa2890188f6b0e7973e9ec4ddb925abf684ef0cb9a7aca50a849acfc709f4a3bbcd03ac88efed03a6e193ef0280ebdcdb45000601ac01cec9c926f595e717acd9f10c9dc1af0f000501ac01aafac7018ea8ed018cc6ef71a4d525e1c7228cab16d4910aa69f1a000501ac01b501000601ac01e32281200cc706001a01ac019901000508fb010cc92c87098607bfd5add7cf03b49b94e2810285dd8cbae701898c98e7f93ea8b9e9b725b1efbfa10cbba5958b0a85e799c909f5edc0e303accd88c303a7a4c0a1028194d1f546000601af01dc9ba726fbafa917b0b5ff0c9fbae10f000501af01abbec9018ebfc3018cdda171b6db25e7c9228cab16d7df0aa7f106e8ef03b7fb20000501af013eed2281200cc907001a01af0197010100000d9302000ccd2c8b098607c286dde2ab03b5a5fc89e50286b0b0eca30189b7e8e9bd3ebca481b325bde2b4850cbfa0e6d70a8980adcd09f981cb8f03add5b9ef03a8ab99850281e6bca94f000501a90155f7bee32787e2ad17b7ee9b0ca3adc510000501a901acc6cd018eecef018d8a8571dae725f3cd228cab16defb0aab9506e8ef03b98720000601a901812281200ccd06001a01a9019201000501a9018d02000cd32c91098603b6f69785bb0287ada7b6bd0189f9a0ebe33eda83a5ad25cfcee39b0cc59aa1890a8de68bd309fddfdad103afa283f103a9f59e9b0282e19bf743000601a901a0b3fd279aaef317c382c50ca999db0f000601a90192d3018fb0f1018dcd9b7290f92685d3228cab16e9e50ab08b06e8ef03bad91f000601a9019f22811f0cd306001a01a9018c010200000d8b02000cd52c93098603b7bbcad9ad0287d6f9cf9b018a8f88ecc53ee3f8b1ab25d5c89dcd0cc79889ef0a8fb2d5d509ffa9dfe703afe69cc703aab8cacd02838a919149000601ec01ae85db27a0c8b517c6ded30cab938d0f000501ec01aed6d5018fc7c7018de3cd72a2ff268bd5228cab16edb30ab1dd06e8ef03bb9f20000601ec01a922811f0cd506001a01ec018a010200001603181812030101010611010f0404040603020104041b0006028c010502010102020107000701d4012d01011403561806030101012e01011701012013000b01e801db2c99098603b98be5d5830288d3f099b5018ad0c0eeeb3f81d7d5a525e7b4cce30ccd91c4a10a9498b3db0a8487efa903b1b2e6c903ac82cfe3028484f0df3f000501e20156d6faf527b394fb17d1f2fd0cb0ffa310000501e201b0a2db01908bc9018ea6e372d991269ddb228cab16f89d0ab6d306e8ef03bcf120000601e201c722811f0cdb06001901e2010d83010100001302021404161b0c0201021100060101013c020103010600051c011c0000001f0418072f0704020102010101181d070202030201010101181d000a01a7010ce52ca30986028aa48b958b018bbdc8f2d53fb3a1919b268593f0dd0cd786d09f0a9c97a5e50a8bfa899703b487e1f703aed3addd0285d1bae101a3cc85df579b93cb27d294c517e4bfc30cbade9d06f8aee503b2f6e50190fcf7018f96dd73b3af26bbe5228cab178aa30abeed06e8ef03bfcf01ee877cd93ff922811e0ce50bab0b990983038101e701a5694d372321150f0b07050301130cf90101019d00330101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1451,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 203 0xdf70200050601e70100050601df0100052201db0208050804320113190101010111060111020214081600062e01d30100050601c90100050601c50100052201bb020905030202021914041317030329070c0802010214050200000db51d00050601a50100050601a101000506019b01000506019901000506019501000506018d01000506018b020100000d85021318191814020101170a080202100208010112050200000cfb02150602020101010118011818120102030f1a0403140102021805023d00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1451,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block49 (.nil))
      32 2625 0x1f2b06022904181d0b010501010d000514eb0112010008039401ed02000bad2aeb098621ed8ec48bf714a7ef8fa0e1099de186f7cf06e2cfdab5cb0389f5d7d2c501ecad81b1c37be6e8ac9d38a38cc2d321e1edf4e50ba0cfa6f70989928cad08fadeadaf038386848f02fe9fb9e501e89d9c8969c7bba74db4b4832397e98d158ea5bb0b87bea50583b3cb038285ad0180d78f7f8ae566b7872292ad228cab14be9b09a7f506ea89038da701eeb17b9338e121cb230bad019e001a01be01ec010005038f01e302000bb32af1098621ff80ecdca914b2cda7d0ff09a2d1d7ead106e699e2c5d5038bc5f2ce9b01eda9f7fbdd7ca8a0aec338c0ebe6cd21f3daa3fb0ba6c8e1a9098df7eab308ffbcbcf10384d2ce9102ffe9befb01e997fbd769ffa0f94ddda99d23aab5d31599b9e50b8daabb058687d50383d1b301819b917fcdfb66ed9922a4b3228cab14c98509aceb06edd7038ef901efaf7b9338ff21cb230bb3019e001a01d101e20102000004031a30541a050203051312030315041016000711e9010ecf02000bbf2afd098614c889d8b1bb09acb2f9d0d506edadf2e5e9038ee6a8c5c701efa3e590917dab90b38f38fcaaaec12297b382a70bb2bbd68d0997c3a6bf0988f8dbf50387ebe2950382fdc9a701eb8dbaf36aeeec9d4eaf93d123cfcedf15afe2b90b9982e7058bafe90386e9bf0182a3950180d4a767d9bd22c8bf228cab14ded909b6d706f4f303929d01f1ab7cd939bb21cb220bbf019a001a01b901ce01000505e201bf02000bc92b87098614d9fc8181ed09b4c480bb8306f3a9ab80cf0391c1aae98101f0f4808be77e9898b6f939adf3eab722b592a6a10bbcb0e28b099fc298c90990eaf5e3038ac0ddc30385cea7a101ecda84f56bcbeafb4ef3aca723eecea915c2aeff0ba2e1e1058fe6cf0389bdc9018394c30181c4a168b3db22e6c9228cab14f0df09bef106faf50394fb01f2fd7cd939ed2281220bc90199001a01b601be01000605e201cb2b89098614ddc68991f709b6949bb6d906f4c28385fd039286debcf301f19dd2a4c57eae80b7db39b7e8f6b522bb8be0d30bbeaecaf109a18ee2cb0992b4faf9038b84f699038691d3d301ed82fa8f6bdeb7c14f80fe8523f4e7eb15c68b8d0ba4db930590d7fd038a81cb0183ab990181dad368c5e122eccb228cab14f4ad09c0c306fc8f0395c101f3a77cd939f72281220bcb0195001a01ba01bb01000a05e201cf2b8d098614e4da99b28b09b9b4d1ae8506f6f3b390d9039391c5e4d701f1f0f6d6817ed9d0b99f39cbd38eb122c6fed5b70bc2aa9cbd09a4a7f6cf0995c985a5038c8da7c5038798acb701edd4e4c36c83d0cd4f9ca1c124819aef15cdc3a90ba8cdf70592bad9038b89cf0183d8c5018287b768e9ed22f8cf228cab14fbc909c3e706fec30396cd01f3fb7cd93a8b2281220bcf0195001a01b901b5010100000eb302000bd12b8f098614e8a4a1c29509bb84eca9db06f88c8b96870393d6f9b8c901f29ac8eedf7eefb8ba8139d5c89aaf22ccf88fe90bc4a885a309a5f4c0d10997938abb038cd1c09b0387dbd8e901edfdd9dd6c969d934fa9f39f2487b4b115d19fb70baac7a90593ac87038bcdd10183ef9b01829de968fbf322fed1228cab14ff9709c5b906ffdd03979301f4a57cd93a952281220bd1019f001a01b901b2010200000ead02000bd52b93098614efb8b1e2a909bea5a2a18706fabdbba0e30394e1e0e0ad01f2ededa09b7f9b88bbc539e9b2b2ab22d8eb84cd0bc8a3d6ef09a98dd4d5099aa794e7038dd9f1c70388e2b1cd01eecfc4916cbbb69f4fc596db2493e7b515d8d7d30baeba8d05958ee3038cd5d501849cc70182cacd699fff238ad5228cab1586b309c8dd07829103989f01f4f97cd93aa92281220bd5019f001a01b601ac01020000000bdb2b99098614fa96ca92c709c395f3948906fe87c3b0ed0396b1fbdc8301f3eae3eab57fdcc0bdeb3a8791d6a522ead7b3e30bce9d91a109adf3b2db099f85a4a9038fa6bbc9038aacb6e301efcaa3df6cf39bf14fee8bf524a6b3fb15e3ebfd0bb4a6a30597e2ed038ea1db0184e0c901838de369d691239cdb228cab15919d09cdd30785df0399f101f5f77cd93ac72281220bdb019c001a01bc01a301000802f401000be72ba50986158fd2faf38309ccf794fa8d07859bd3d1810399d2b1d3af01f5e4d0fee90180dfb0c2b73ac2d09e99238eb0928f0bda90868509b7beeee709a8c1c3ad0392bfcfcd038dc0c18f01f1bfe2fb53000501b80150bff6a924cbcd8715fa94d10bbffecf10000501b80191b9e70185e8cd0184948f6ac2b523c0e7228cab15a6f109d7bf078cfb039d9501f7f37cd93b832281220be72c001a01b8019101000507d7010bf32bb1098615a58fabd3bf09d6d8b6e091078cafe3f195039cf2e7cadb01f7debe939d0181e2a0c7833afe8ee68d23b288f0bb0be682fae909c18aaaf309b1fde2b10395d8e3d10390d4cbbb01f3b5a29752000601bf0191e0dd24f0e6931690bda50bcbd6fb0f000501bf0194d1f30186f0d101859abb6baed923e4f3228cab15bcc509e1ab07949703a0b901f9ef7cd93bbf2281220bf32c001901bf010e81010104000702fa01f702000bfb2bb9098615b3b7cc93e709dd99a2cee9079192c486cd039f88b69aa301f98586f6950182b9c0ca8b3ba5e3968523c9eeda830bedfa9e8109c7bcd2fb09b8a5f7890397e9c6a90392e1fd8301f4d8f6ff55000501bb0151c8a7d52589cc9b169faddd0bd3bcc310000501bb0196e1fb0187cba90185f4836bf6f123fcfb228cab15cafd09e7f30798ff03a2d101fb977cd93be72281220bfb2c001a01bb01f6010200000de702000c872bc5098615c8f3fcf4a309e6fac4b4ed0798a6d4a6e103a2a8ec91cf01fafef48ac90183bcb0ced73be1a1ddf923edc7b8af0bf9ed92e509d1888f8709c1e2968d039b82daad0395f687af01f6ceb69b5b000601bf019a928925aee5a716b5d6b10bdf94ef0f000501bf0199fa870188d3ad0186faaf6ce39524a187228cab15e0d10eb79d07a09b03a5f501fd937cd93ca32281220c872c001a01bf01e601020000010700810ddf02000c8d2bcb098615d3d295a4c109ebeb95a7ef079bf0dcb6eb03a3f9878da501fbfbead4e30183fde8d0fd3bff8181f323ffb3e7c50bffe6cd9709d5eded8d09c6c0a5cf039ccfa4af0397c08cc501f7c995e95f000601e601c387a325c1b1ed16c0eadb0be581850f000501e6019bc68d018997af0187bdc56d99a724b38d228cab15ebbb09f6d506e8ef03a7c720000601e601c12281220c8d06001a01e601de010200001b04020311060104370601030101310c030202020101010118000000040102011602451a0118130301020e30000a01b9010c912bcf098609ef8bcb9f9b079ea28cc1c703a583eeb58901fccf8f869f0184a9b8d2c13c92eb99ef248ba6dca90c83e29ee309d987819109c9d4affb039dd7d5db0398c6e5a901f89b809d01a3cc85df52deaadf25cde4f116c8a2f70be8f3e906f8aee5039cce910189c4db0187eaa96dbdb324bf91228cab15f2d709f9f906e8ef03a8d301ee877cd93cd52281210c910bab0b990983038101e701a5694d372321150f0b07050301130dd9010101af00390101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,2,true⟩,⟨1451,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 193 0xdf70200050601e70100050601df0100051e01db010007018a0117021330020219290404100b00052801d30100050601c90100050601c50100051c01bb020204070a0e1808281618010811010e050200000db51700050601a50100050601a101000506019b01000506019901000506019501000506018d01000506018b020100000d8502090201010b0a020145020118170109020a0412050200000cfb0213020402020214390f01010101010b2301011003020101021805023d00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1451,1,false⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block51 (.cons fangEightIntervalAt1433component_01Block50 (.nil)))
      22 120 0xeef0204032907270203020101160213020212010712050eed1900052501e50100052501d102060601170f0a1701090602030201121f1302030114050ecf020300000ec12000050601bd0100050601b70100050601b50100050601af0100050601a5010005060193020100000e8302010900290101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩],1453,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block48 (.cons fangEightIntervalAt1433component_01Block43 (.cons fangEightIntervalAt1433component_01Block38 (.cons fangEightIntervalAt1433component_01Block36 (.cons fangEightIntervalAt1433component_01Block35 (.cons fangEightIntervalAt1433component_01Block37 (.nil)))))))
      21 121 0xea1021e01160d261105130717030b030501010101121600135c01010a1b0202172002100303010c0d002e5e010ea102161502240c0203080e010a0e000522019d0100050601970100051c019502140403180e0a2a041901021005020e050200000e8f020100000e87020100000df502012500270101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1447,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 2463 0x14022e052702020401181806090202020103120000001918120214180304310c030702010e25000b039c01912bcb098615d391e284d909ebcdf2b0d7079bdba0d6f303a3efa6909d01fbf5fda3ab0183fae08cb53bfdcecbbb23fec8e0bd0bffc2f5bf09d5d18bc509c9d4affb039cc5d9970398c6e5a901f7c3b5c151000601b201c191eb25c0c2a516c0a7e30be4ddfd0f000501b2019bbcc5018994970187eaa96dbdb324bf912280a715f2d709f9f906e6bb03a8d320000601b201d521f5220c9106001a01b201df01000608e501972bd1098609f0bce6efc1079fa487968503a5bef7cfeb01fcf2c7e38d0184bc8183933c9ba3affd2490aee9cb0c85baa39909dab5918309ceb2bfbd039e91db81039a90eabf01f8bde9e74b000501e40152e9f8cd25d388a316cbb8950beac88b10000501e4019d88830189d8810188adbf6df3c524d1972280a715fdc109feef06e6bb03aaa520000501e4013cf321f5210c9707001a01e401d701010000060433020414040d0403182d01010101100000001c0102010101011e12012a030216031414030501142e000a11df010c9f2bd9098609f6fbacedf907a4858fea9d03a7d3e4a4d301fe98d5e2e501859382a1bb3cc2e9e0d524a88ca0b30c8daee09109e0e598ab09d4dad49503a0a1ddb9039c9e9c8701f9e184ef4c000601b501a0aca525ebe5cb16daa3ad0bf2aaf30f000501b5019f97ab018ab2b9018987876ebbdd24e99f2280a7168bf90a85b706e6bb03acbd20000601b5019b21f5210c9f06001a01b501cd01000506fb01c902000ca32bdd098609fa9acfed9507a6b5d494a903a8de9acf8701feebdce2d10185bec2f0cf3cd6ccf98124b3fafbe70c91a8fecd09e3fd9bff09d7eedec103a1a9ded5039da4f4eb01fab2d2b34f000601b501bbc69125f8949f16e1d8f90bf69ca70f000501b501a09eff018adfd50189b3eb6edfe924f5a32280a71693950a88db06e6bb03adc920000601b501af21f5210ca306001a01b501c801000508a801bf02000cab2be509860a80d995ebcd07ab96dce8c103aaf387a3ef028091eae2a9018695c48ef73cfe93a9d924cbd8b2cf0c999dbbc509eaada3a709de96f39903a3b9e18d039fb2a6b301fbd5edbb4f000501b90153f1f9e92690f1c716f0c4910bfdff8f10000501b901a2aea7018bba8d018a8db36fa881258dab2280a716a1cd0a8fa306e6bb03afe120000601b901d721f5210cab06001a01b901be01000905c001bb02000caf2be909860a83f8b8eae907adc7a192cd03abfdbdcea30280e4f1e2950186c184de8b3d91f6c28524d7c78e830c9d97da8109edc5a6fb09e1aafdc503a4c1e2a903a0b8ff9701fca7baff4f000601ac018d93d5269da09b16f7f9dd0c81f0c30f000501ac01a3b5fb018be7a9018aba976fcc8d2599af2280a716a8e90a92c706e6bb03b0ed20000501ac013deb21f5210caf07001a01ac01ba01000606e901bd2bf7098607b5f190a5f703afe1fbe2d9028387caa1cf0187d9a6f3913dd791d79f25818acdf90cab83c4d309f8d9b3e109ecb1a1df03a89de6cb03a490b5f501fec58aad45000501ac0154ecae8f26c8c3c11791f5a70c8fbdb910000501ac01a790e1018d85cb018bd6f570cab725c3bd2280a716c28b0a9e8506e6bb03b4d720000601ac01b121f5200cbd06001a01ac01a901000606e901c12bfb098607b8a1d4d08303b0ecb28d8d0283dad1a1bb018884e7c2a53deaf4efcb258cf9a9ad0caefde38f09fbf1b7b509efc5ac8b03a9a5e7e703a5978ed901ff96d7f145000601af0187c7fb26d4f2951799aaf30c93aeed0f000501af01a898b5018db2e7018c83d970eec325cfc12280a716c9a70aa1a906e6bb03b5e320000601af01c521f5200cc106001a01af01a5010100000d9f02000cc72c81098607bbeabb8f9503b2bc83ccdb0284d79be19d0188c688b9833e88c9d48d259edfb2bb0cb4f590e90a80d5bcf309f4a3bbcd03aaf1e9d103a6e193ef0280918c974f000601b301b0aedd26e7b89317a4bba50c9998fb0f000501b301a9e3f3018df6d1018cc6ef71a4d525e1c72280a716d4910aa69f1a000501b301b501000601b301e321f5200cc706001a01b3019e010203000606da010d9d02000cc92c83098607bd82dda49b03b3819ee1f5028580dfa1930188dbe8e0cd3e92bba0a325a4d6e0950cb6f2a0870a82a1bedd09f5edc0e303abb5ea9f03a7a4c0a10280b9f2f94a000601af01bdfbd326edcfbd17a8968b0c9b91d50f000501af01aaa7dd018e8d9f018cdda171b6db25e7c92280a716d7df0aa7f106e6bb03b7fb20000501af013eed21f5200cc907001a01af019c010200000d9902000ccd2c87098607bfb3a1cea703b48bd58ca90285d3e6a0ff018987a9afe13ea69eb8cf25b0c5bbc90cbaecbec30a85b9c2b109f981cb8f03acbdebbb03a8ab998502818bc0bd4f000501ac0155d995bf26f9fe9117afcbd70c9f838910000501ac01abafb1018ebabb018d8a8571dae725f3cd2280a716defb0aab9506e6bb03b98720000601ac018121f5200ccd06001a01ac0198010005059a010cd32c8d098607c2fc888db903b5dba6cbf70286d0b0e0e10189c8caa6bf3ec3f39d9125c2abc4d70cc0e3ec9d0a8a9dc7ef09fddfdad103ae89eda503a9f59e9b028285f4e346000601a60181fca1278cc48f17badc890ca4ed970f000501a601acfaef018efea5018dcd9b7290f92685d32280a716e9e50ab08b06e6bb03bad920000601a6019f21f5200cd306001a01a6019101000601a601d52c8f098603b6a0c1e1910286f9f4a0d70189deaace893ecde4e9a725c8a2f2b10cc2e0fbbb0a8be9c9d909ffa9dfe703aecdedf303aab8cacd0282aedbc53f000601a6018fc9972792dbb917beb6ef0ca6e5f10f000501a601adbed9018f94f3018de3cd72a2ff268bd52280a716edb30ab1dd06e6bb03bb9f20000601a601a921f51f0cd506001a01a6018f01010000000cdb2c95098603b7f093a0df0287f6bee0b9018a9fcbc4e73eebb9cde925da88fbbf0cc8d8a9950a90cdcf970a8487efa903b099efdd03ac82cfe30283a98feb01a392a8eb56b8aff927a5a1b717c9c7a10caccfff06f5f5a903af8a97018fd8dd018ea6e372d991269ddb2280a716f89d0ab6d306e6bb03bcf10180000601a201c721f51f0cdb06001901a2010d8901010000010700810cff02000ce52c9f09860289c690a087018b8cad8ad93f9cf1cad725f7dde0810cd2c9f5ab0a98c9d8a90a8bfa899703b2edf2e303aed3addd0284f591d576ccc29b4c918ac327c4968914e1dffb0af093e505d2f0ef02fbd6ed0190c9e373b3af26bbe52280a7178aa30abeed06e6bb03bfcf01edb37cad3ff921f51d0ce50ba70b990983038101e701a5694d372321150f0b07050301130cfe010201a600390101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1433component_01Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1447,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block55 (.nil))
      27 2493 0xa260a14100604010117260204010401100000001c020101010215041813130a1815180101021227000b058c01ad2ae7098621e195c6a4e314a0d9ddafd5099ac087c49b06e09df4bac70388ead7ec8901ebd9cea79f7bbb90d1c1388f9eeaef21d5f8f3a90b9cd2fbe30985f8b09108fadeadaf0381fdbadb02fe9fb9e501e7cba39d69a29bd34d998bdf238bb3f11586ebf70b83cae90581d0c70380fd910180a9db7f8ae566b7872292ad2280a714be9b09a7f506ea89038da701eeb17b9338e121cb230bad019a001a01bb01f301010000000bb32aed098621f381c6e0bd14abb490ed8b099faefc838506e3e6daf9d9038abaa9abd701ecd698e7817bfcb1c89f38acf3cfb121e7defcb70ba2caa9bd098adcb5cf08ffbcbcf10383c9bcc502ffe9befb01e8c5d7c369d9edcd4dc1f2c1239df9ef1591fca90b89b4f70584a3d90382c8cf0180edc57fcdfb66ed9922a4b32280a714c98509aceb06edd7038ef901efaf7cad38ff21cb230bb301a1001a01f001e9010100002030021a13040f0a1303020c010403010301120000000f01044a031203020f08170201160102102c00050101060da8010000000bbf2af909862296d9c7d7f114c0e8f7e7f709a98ce580d906eaf8a7f7fd038dd9ccaaf301eecfade6c57cfef3b5db38e89d98b5228bab8ed30baeb984f10994a4c0cb0988f8dbf50386e1c0990382fdc9a701eabac08f6ac991c14e93c08523c385eb15a89d8d0b9589930589c9fd0385dfcb0181f5990180d4a767d9bd22c8bf2280a714ded909b6d706f4f303929d01f1ab7cad39bb21cb230bbf019f001a01dc01d5010100000f15031701762b060e0c0a00000006100101331b11040e0a171603010e22000a0ffc010bc92b83098614d2d4f8a3d109b19afcbedf06f0f1d2e19b0390b3d494f501f09effa6937debd4fbcd3999d595a322a8fff3950bb8aad187099ca0c9dd0990eaf5e30389b5c39f0385cea7a101ec86c1f96ba5efb74ed7c0d323e1fabd15bae38b0b9ee4d5058dff9b0388b2dd0182e69f0181c4a168b3db22e6c92280a714f0df09bef106faf50394fb01f2fd7cad39ed21f5220bc90196001a01b901c501000504a801c302000bcb2b85098614d69ddee2e309b2eacdfead06f289f4f6a10390f8efaa8f01f0c8c2e6897e81b5a39739a3c6e1b922aef7a0ef0bbaa7e0a5099deccbc70992b4faf90389f9c3ed038691d3d301ecafa8db6bb8b5b54ee58dc923e891e715bebdf10ba0ddaf058ef0a10388f6c70182fced0181dad368c5e122eccb2280a714f4ad09c0c306fc8f0395c101f3a77cad39f721f5220bcb0199001a01b901c2010200000ebd02000bcf2b89098614ddafabe18709b689f0fdc906f4bab9a0ad039283a5d4c301f19bc9e5f57eacf5f2ab39b7a9f9e522bae5fca30bbea1fee109a184cf9b0995c985a5038b81c589038798acb701ed80f69f6bddc1b14f80a7b523f4c0bb15c5f3bd0ba4cee30590d2ad0389fe9b0183aa89018287b768e9ed22f8cf2280a714fbc909c3e706fec30396cd01f3fb7cad3a8b21f5220bcf019f001a01b601bc01000602ef01d12b8b098614e0f892a09909b7d9c2bd9706f5d2dbb5b30392c8c0e9dd01f1c58da5eb7ec2d699f539c19bc5fb22c0dda9fd0bc09f8dff09a2d0d1850997938abb038bc5c5d70387dbd8e901eda9dd816bf087af4f8df4ab23fad7e515c9cea30ba6c7bd0591c3b3038ac2850183c0d701829de968fbf322fed12280a714ff9709c5b906ffdd03979301f4a57cad3a9521f5220bd10195001a01b901b901000502ef01b302000bd52b8f098614e889df9ebd09baf8e5bcb306f8839fdfbf0393d2f7949101f29894a5d77eee96e98939d4fedea722cccc85b10bc499acbb09a5e8d4d9099aa794e7038ccdc6f30388e2b1cd01edfbaac56c9593ab4fa98e97248786b915d183ef0baab8f10593a5bf038bc9d90183edf30182cacd699fff238ad52280a71586b309c8dd07829103989f01f4f97cad3aa921f5220bd50199001a01b601b201000602f101db2b95098614f2e492dbf309bfe7d9fb9d06fbcc869ed10395a2c8d3df01f394dee5b97fafb7dfe739f2d3c2e922deb28ebf0bca90da9509aaccda97099f85a4a9038e99c8dd038aacb6e301eef5deeb6ccce5a54fd1f4f92499ccb715dc94a10bb0a2ff0595f8d1038d95970184b1dd01838de369d691239cdb2280a715919d09cdd30785df0399f101f5f77cad3ac721f5220bdb0195001a01bb01a9010100000e9902000be72ba10986158898f9d6df09c9c5c2f8f10782ddd39cf50398c1ebd2fb01f58df3e4fd0180b1f9cda33aadfd8bed2381fea0db0bd5ffb5c909b494e59309a8c1c3ad0391b1ccb1038dc0c18f01f0eac7b75b000601b801a3c2bd24bed8b315f2b5850bbbf79b0f000501b80190ac930185b9b10184948f6ac2b523c0e72280a715a6f109d7bf078cfb039d9501f7f37cad3b8321f5220be72c001a01b8019801000505ed010bf32bad0986159dcde0d1cb09d3a3abf6c50789efa09b99039be18ed29701f78788e4c10181b4bbbadf3ae9a6d4f123a5cab2f70be1ee90fd09bddcf08f09b1fde2b10394c9d0850390d4cbbb01f2dfb08352000501bf0150f5908124e3e4af1688d5e90bc7cbb710000501bf0193c38f0186c18501859abb6baed923e4f32280a715bcc509e1ab07949703a0b901f9ef7cad3bbf21f5220bf32c001901bf010e8701010000010700810dfd02000bfb2bb5098615abf0face9309d9e1f1f4fd078ed0a8efb1039df5fba6ff01f8ad96e49901828bbcd9873b90ed85c923bda7e9df0be9e2cdf509c48cf7b709b8a5f7890396d9d2bd0392e1fd8301f482cb8b60000601bb01abc3d924fcc1d71697c1810bcfae9f0f000501bb0195d2b701879bbd0185f4836bf6f123fcfb2280a715cafd09e7f30798ff03a2d101fb977cad3be721f5220bfb2c001a01bb01fc01000501bb01ed02000c872bc1098615c1a5e1c8ff09e3bfdaf2d10795e1f5edd503a1959ea69b01faa6abe3dd01838dfec6c33bcc96cecd23e0f3fbfb0bf5d1a9a909cdd582b309c1e2968d0399f1d6910395f687af01f5f7b3d755000501bb0151fd919d25a1cdd316ade1e50bdb82bb10000501bb0198e9b30188a3910186faaf6ce39524a1872280a715e0d109f1df06e6bb03a5f520000601bb01a321f5220c8706001a01bb01ec010200000de502000c8d2bc7098615cc809586b509e8aecfb1bb0799aadcace703a2e4efe5e901fba2f6a3bf0183cf9fbda13be9ebb38f23f2da85890bfbc8d78309d2b987f109c6c0a5cf039bbdd7fb0397c08cc501f6f1e7fd01a392a8eb52a5f7ff25b493d116b8f2970be0ecc906f5f5a9039ab4f10188e6fb0187bdc56d99a724b38d2280a715ebbb09f6d506e6bb03a7c701edb37cad3cc121f5220c8d0ba70b990983038101e701a5694d372321150f0b07050301130de4010201be00330101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1447,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 156 0xdfd0200050601ed0100050601e50100051e01e102020602020516021811027b01013c0508101300052401d90100052401cf02070102031811060110075d170401181106010d0a010116050200000dcb1f00050601c10100050601bb0100050601ab0100050601a70100050601a101000506019d010005060199010005060193010005060191020100000d8b020100000cff02010f00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,2,true⟩,⟨1447,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 152 0xdfd0200050601ed0100050601e50100051e01e1020d040402191503160f04071804130119101300052001d90100052001cf0202180317010f091102021b1110070601010112050200000dcb1b00050601c10100050601bb0100050601ab0100050601a70100050601a101000506019d010005060199010005060193010005060191020100000d8b020100000cff02010f00450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block56 (.cons fangEightIntervalAt1433component_01Block57 (.nil)))
      24 339 0xef90200052201f5020200054f011713060f0702017101032c041007050f00062201eb0100054001d7022d0318182108010303181101040b010302020701141700051e01c70221022708020e1b010102010119150f0106020101010116050200000ec31f00050601bd0100050601bb0100050601b50100050601ab010005060199020100000e89020109002501010801c0010bab2ae5098621db9c9bbbc5149d90f6f0c30998f0b684cd06df85d2a5c10388a5bcd6ef01ebb08ae7a97ba5b0a9f73885ad9ed921d081c5cf0b9ad5ecc50984acaea708f994a8990381b9ba8d02fddc8db301e7a2bcbb698fd5d54d8bbee923859cc7158391910b81d28f0580dfc10380b9a70180938d7ef4b366a581228cab2280a714bacd09a6a306e8ef038ce101ee877b9338d721cb230bab0ba70b990983038101e701a5694d372321150f0b07050301130ef7010101b800070101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩,⟨1447,1,false⟩],1449,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block59 (.cons fangEightIntervalAt1433component_01Block58 (.nil)))
      24 148 0xef90200052001f502010102131f0118303d040729040309090304121500052201eb0100054401d7023411072502020202031602150201090404040301141700052201c7021a0101181812060d0401020101010129100202030103020101011a050200000ec52300050601bd0100050601bb0100050601b50100050601ab010005060199020100000e89020109002d0101000100
      (by decide) ⟨724, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1439,1,true⟩],1559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 2349 0xc972bc9098615cebbc4dcc709e9bdfcaa89079a93ec9eed03a394d48e8301fbbfcc88b50183dea1dfeb3bf0d594a523f6e6a5e30bfcf7b7a109d3c5f4db09ceb2bfbd039becd1c9039a90eabf01f78dfddf53000601e601afa9f525b8b5fb16bbb9fd0be298a30f000501e6019ae3db0188f6c90188adbf6df3c524d19721e89f15fdc109feef06e1d303aaa520000501e6013cf321dd220c9707001a01e601e3010100000c0203010118160230180f02040f0c01100000001a06010216031818150201270403020c0403020201011630000b04c8019f2bd1098609eff7f6c881079ef1c5f0c503a5a7fcedab01fce4e4c1cd0184b4e5b4d33c97ffc6bd248eb2f78b0c84e6a7d909d9f1bac309d4dad495039dfb93c1039c9e9c8701f8b0a5a74b000501b50152e5b78d25d181e316ca9ad50be9f5cb10000501b5019cf1c30189d0c1018987876ebbdd24e99f21e89f168bf90a85b706e1d303acbd20000601b5019b21dd210c9f06001a01b501d901000505fa01d502000ca32bd5098609f394f3d6fd07a1a0b2d9b103a6b1d19cff01fdb7b0de990184e0879f873cabd4dfc9249a999fdf0c88dddff509dd879db709d7eedec1039f82b4bd039da4f4eb01f981b98b4f000601b50180bdd925dda7d716d1cb810bede49f0f000501b5019df8b70189fdbd0189b3eb6edfe924f5a321e89f1693950a88db06e1d303adc920000601b501af21dd210ca306001a01b501d40100050bd901cb02000cab2bdd098609f9ceedf4f507a5fe8cab8903a8c4f9fca701fedcc997b10185b6caf3ef3cd2ff91e124b1e5f1870c90ccd0ad09e3b2e39f09de96f39903a190f6b5039fb2a6b301faa3e0d34f000601de01b6caf125f5f3bf16e0abd90bf5c1c70f000501de01a0869f018ad7b5018a8db36fa881258dab21e89f16a1cd0a8fa306e1d303afe120000601de01d721dd210cab06001a01de01ca010200000102301008152d01080c04060c00000007040203052d037811040210091d070b01011228000b079901af2be1098609fcebeb83f107a8acf993f503a9ceceabfb01ffaf95b3fd0185e1ecdea33ce6d4aaed24bdcc99db0c94c488c909e6c8c69309e1aafdc503a29897b103a0b8ff9701faf4f4b74b000501b20153d1d1bd268299b316e7dc850bf9b09b10000501b201a18d93018b84b1018aba976fcc8d2599af21e89f16a8e90a92c706e1d303b0ed20000501b2013deb21dd210caf07001a01b201c5010006048d01bd2bef09860a8891a0f8a307b0d0f682ef03adb0b5d2e10281d0a098870186f9a392d93dabbec2d724e6f2a8810ca2a68dab09f1d4e0a909ecb1a1df03a5f1cae303a490b5f501fd90f9d54b000601af01b0a8c726ad9e891781c59f0c86f3c10f000501af01a4e5a9018ca1e3018bd6f570cab725c3bd21e89f16c28b0a9e8506e1d303b4d720000601af01b121dd210cbd06001a01af01b5010100000db102000cc12bf3098607b2ffe2ebdb03aeba8a82b50282a2ecb4d30187a4c4fd8d3dbf93dbe324f2d8d0d50ca69dc5c709f4eac39d09efc5ac8b03a6f8ebdf03a5978ed901fde28db94f000601ac01cbaf9326b9c3fd1788f5cb0c8ae2950f000501ac01a5ec9d018ccedf018c83d970eec325cfc121e89f16c9a70aa1a906e1d303b5e320000601ac01c521dd200cc106001a01ac01b0010006079401c72bf9098607b6c68688fd03b088c8c9f302839ededfc50187e5b7dcdb3ddcd3c1b52584b28dd30cac90d9f109f9cb97cb09f4a3bbcd03a8c3dd9903a6e193ef01fedbeb8f45000501ac0154f3f98526cbfceb1793fe8d0c90c89310000601ac01b6cb018d9299018cc6ef71a4d525e1c721e89f16d4910aa69f19000501ac01b501000601ac01e321dd200cc706001a01ac01a9010006078e01c92bfb098607b7ddbcbdb303b0cdb2e1dd0283c884edeb0187fb88d1f53de6be8dfb258aa5a1fd0cae8cb5ff09fb96898509f5edc0e303a987add703a7a4c0a101ff84b58145000601da0181bcab26d28fe51797d6a30c92bfbd0f000501da01a7fa85018da8d7018cdda171b6db25e7c921e89f16d7df0aa7f106e1d303b7fb20000501da013eed21dd200cc907001a01da01a701010000060c05130630090501040506171f0a010101120000001b0e0901360d030101171f0d03030e2a000a06dc010ccd2bff098607ba8ca9a69f03b1d78791b102849ad18ab70188a6aabca93dfa93a78725968bcad10cb283ee9b09feabebf909f981cb8f03aa8eced303a8ab998501ffd5c8e546000601b3019cc2f726deb5d9179f86cf0c96ae910f000501b301a980f9018dd5d3018d8a8571dae725f3cd21e89f16defb0aab9506e1d303b98720000601b3018121dd200ccd06001a01b301a301010000010700810d9d02000cd32c85098607bdd2ccc3c103b3a5c5d8ef028596c3b5a90188e79d9bf73e97d38cd925a7e587cf0cb7f782c50a838cc0a709fddfdad103abd9c08d03a9f59e9b0280cfa6bb53000601af01c58ce926f0eec717aa8f910c9c948f0f000501af01aacba7018e998d018dcd9b7290f92685d321e89f16e9e50ab08b06e1d303bad920000601af019f21dd200cd306001a01af019c010200000d9b02000cd52c87098607beea82f7f703b3eaaff0d90285bfe9c3cf0188fcee91913ea1bdd99f25add89bf90cb9f2ded30a84d7b1e109ffa9dfe703ac9d90cb03aab8cacd0280f7f0ad4f000601a601d2d08f26f781c117ade7a70c9e8bb90f000501a601ab8ee1018eafcb018de3cd72a2ff268bd521e89f16edb30ab1dd06e1d303bb9f20000601a601a921dd200cd506001a01a6019a01020000000cdb2c8d098603b5b8eeb8970286bbdbeec10189bde0f0df3ebefdbef125bfb1d8f70cbfe5f2fd0a89b8868f0a8487efa903ade8828503ac82cfe30281f1ce8301a29eef8355fb9a812789baaf17b8efe90ca3f1b706f182b103acd98f018ef385018ea6e372d991269ddb21e89f16f89d0ab6d306e1d303bcf10180000601a101c721dd1f0cdb06001a01a1019301000501a1010ce52c97098603b89181afa902888a9ab5ff018aa9f5bae13ef092bdcf25dcf1bec90cc9d0bfc30a91aebdb10a8bfa899703b0ba94bb03aed3addd0283bcbfbd75f8cbb34bdb9a9b27a8999114d387930ae8bacd05cef1a702f9ca95018fe3bb73b3af26bbe521e89f178aa30abeed06e1d303bfcf01ec8b7bd53ff921dd1e0ce50b9f0b990983038101e701a5694d372321150f0b07050301130d890101019e00330101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1439,1,true⟩],1455,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block61 (.nil))
      28 2487 0x504e4010bb32ae5098621db82fae8e5149d81e3a5a30998e9c4b3ed06df80cbe1e10388a396e6cf01ebaedabdc97ba4d3fbd7388583a0f921cfe8adaf0b9acdb9e50984a5cc8708ffbcbcf10381b799ad02ffe9befb01e7a18f9b698f86f54d8b8589238582a7158381b10b81c9ef0580dbe10380b787018092ad7fcdfb66ed9922a4b321e89f14c98509aceb06edd7038ef901efaf7bd538ff21dd230bb3019b001a01bc01f701000604e101bf2af1098621fec1db8db914b2a7b6d4ef09a2c0bbe0e106e68d929ca5038bc093f5cb01eda6bf93ad7ca6b9baf338c082ec9d21f39ba7ab0ba6b3e2b9098de6f4e30988f8dbf50384ccfca10382fdc9a701e994cac769fddc894ddc98ed23a9f483159992b50b8d95eb0585fea50383cbe3018199a10180d4a767d9bd22c8bf21e89f14ded909b6d706f4f303929d01f1ab7bd539bb21dd230bbf019b001a01b901e301000504db01d302000bc92afb098614c486e6e79909aac8f4c69706ec82a2a2b3038e98a6ecdd01eef4fddaeb7d92ce84f538f197eafb2290db8cfd0bb09eaeff0995ddac850990eaf5e303879f8ed70385cea7a101eadfbc816ad9f8af4e9fe9ab23c8d2e515abcba30b96eabd058ab0b303869d85018289d70181c4a168b3db22e6c921e89f14f0df09bef106faf50394fb01f2fd7bd539ed21dd220bc90199001a01ec01d201020000140d031602302e0206120c010b010e000000100301032e03180f010302020117060e051402010101162e00050101060ad3010000000bcb2afd098614c7cd8a84bb09ac97b38dd506ed99d8d6e9038edd9184c701ef9ea3e9917da89efa8f38fb82b7c12296cea1a70bb29a8b8d0997a89dbf0992b4faf90387e2df95038691d3d301eb8885f36aecb19d4eadacd123cee5df15afa3b90b98e1e7058ba0e90386e0bf0182a0950181dad368c5e122eccb21e89f14f4ad09c0c306fc8f0395c101f3a77bd539f721dd220bcb0199001a01b601cf0100050f88010bcf2b81098614ced9d0beff09afb4b09cd106efc8c5bfd5038fe6e5b49b01eff0f085dd7dd3c0e4c3398ed7d0cd22a2b4c9fb0bb691c3a9099abe80b30995c985a50388ea8091038798acb701ebd999d76b91a2f94ec8b39d23db8bd315b6d3e50b9cd0bb058d81d50387e7b30182cd91018287b768e9ed22f8cf21e89f14fbc909c3e706fec30396cd01f3fb7bd53a8b21dd220bcf0196001a01b901c9010100000ec702000bd12b83098614d29ff3dca109b182eee48f06f0dffbf48b0390abcfcc8501f09a9694837de991d9dd3998c29d9322a8a7dea50bb88d9fb7099c88f1ed0997938abb0389add0cf0387dbd8e901ec81e3c96ba3dbe74ed5f6c323e19ecd15baabfb0b9ec7e5058df28b0388aaed0182e3cf01829de968fbf322fed121e89f14ff9709c5b906ffdd03979301f4a57bd53a9521dd220bd1019f001a01b901c6010005038c01c102000bd52b87098614d9acba96e509b49febf38b06f38ee8dcf70391b5a3fbd901f0ece2b0cf7e94b3c49139ac97b69f22b48e86f90bbc84d7d3099f9ed4e1099aa794e7038ab4f1cb0388e2b1cd01ecd2f7ad6bc8cdc34ef0fd8f23edc4c115c1dca70ba2b6b9058fd2f70389b1e1018390cb0182cacd699fff238ad521e89f1586b309c8dd07829103989f01f4f97bd53aa921dd220bd50199001a01d301c0010200001d02020f020307181812010201013113020412180007039b010eb702000bdb2b8d098614e3ffa3eecb09b98ba7c9c506f6d58bfa99039383e2c39701f1e8d4dbc17ed5a6a3df39c9d79bf122c5e7c3f70bc1f7ebfd09a3ffa98f099f85a4a9038bffe385038aacb6e301edccd5836bfff88d4f99c78123fffdaf15cce4e90ba89cb70592a499038afc8f0183d48501838de369d691239cdb21e89f15919d09cdd30785df0399f101f5f77bd53ac721dd220bdb019a001a01ba01b6010200000ea502000be72b99098614f9a4f79e9709c2e29ef6b906fde1d2b4dd0396a0dfd29301f3e0b9b1a57fd78be2fb3a84d6e79522e99abdf30bcdde94d109adc0d1eb09a8c1c3ad038f95c5f9038dc0c18f01efc090af5a000501e2014feadae524a4ef8b15e2f5ed0bb3e8b310000501e2018e90eb0184daf90184948f6ac2b523c0e721e89f15a6f109d7bf078cfb039d9501f7f37bd53b8321dd220be72c001a01e201a401020000072b27040516130407090b010c000000090d0303100a3016082702010c0705011026000a07b0010bf32ba50986158ecacacde309ccb996a3ad0784ee98efa10399bddce18f01f5d89e87890180d8f1a2973abfd6b2b9238ccdb7ef0bd9c4bda509b781fac709b1fde2b10392aba8ed0390d4cbbb01f1b3cbdb52000601bf01bbeec924c9e0e715f986f10bbfb4af0f000501bf0191a5c70185e1ed01859abb6baed923e4f321e89f15bcc509e1ab07949703a0b901f9ef7bd53bbf21dd220bf32c001a01bf0193010103000602fa010e8902000bfb2bad0986159ce3d7c2eb09d2f390c1a50789cbf2c0f9039bd185c0b701f6fdb6c0a10181afb4f6ff3ae780e4d123a49a89970be1b3addd09bdadc0af09b8a5f7890394b9eae50392e1fd8301f2d5f3a356000501bb0150f1fbe124e2accf1687e7c90bc791d710000501bb0193b3af0186bbe50185f4836bf6f123fcfb21e89f15cafd09e7f30798ff03a2d101fb977bd53be721dd220bfb2c001901bb010e88010200000df902000c872bb9098615b289aaf2b709dcca87ee990790d8b8fbbd039eee82cfb301f8f59b96850182b19ab69b3ba280aff523c7cd83930bed99d6b109c6eee98b09c1e2968d0397cfcdd90395f687af01f4c9aecf5c000601bf01c38fc525879eab169df8cd0bd2ddd30f000501bf0196c88b0187c2d90186faaf6ce39524a18721e89f15e0d109f1df06e1d303a5f520000601bf01a321dd220c8706001a01bf01f801020000010700810df102000c8d2bbf098615bcdc94ca9d09e1b5c3c4d307949edc98df03a0bcc196f101f9f18dc0f70182f28d95e93bbfc095c723d9a6c0910bf38ceadb09cbcfbdb909c6c0a5cf03999abf930397c08cc501f5c38ca55f000501b80151ebd9b72599d79916a9818f0bd8c3d110000501b8019892b9018886930187bdc56d99a724b38d21e89f15ebbb09f6d506e1d303a7c720000601b801c121dd220c8d06001a01b801f001020000000c912bc3098615c3e8db84e109e4d2c0d3cf0796cdc981cb03a1c695c6c501fac3d9ddc301839daf809d3bd395aed323e58ce8e50bf784a2f709cee5a0ad09c9d4affb039aa1e08f0398c6e5a901f694a08901a29eef835286e08325a5fd8d16b0b1bb0bdcb2a506f182b1039999ad0188b38f0187eaa96dbdb324bf9121e89f15f2d709f9f906e1d303a8d301ec8b7bd53cd521dd220c910b9f0b990983038101e701a5694d372321150f0b07050301130deb010101bb00370101000100
      (by decide) ⟨727, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1439,2,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 191 0xe8b020a010101282111060117180a0805020110050e89020300000df91d00050601f10100050601ed0100050601e50100051c01db0205080219043017161202070c0b020e1100052401d50100050601cb0100051e01c7020718110104166219011811070d020604101300053401b70100050601b10100050601ab0100050601a90100052201a5020f0101040201044414020119130202010908070114050200000d9d1d000506019b010005060195020100000d8b02010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangEightIntervalAt1433component_01Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,2,true⟩,⟨1439,1,true⟩],1525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 182 0xe8b021602012f19010b06191b07150c050e89020300000df91900050601f10100050601ed0100050601e50100051c01db02030404021405301817010b0d17021000062201d50100050601cb0100051c01c702041201194601010a0d0112050a100e1100053201b70100050601b10100050601ab0100050601a90100052001a502010304010101300b1d04020118191007010112050200000d9d1b000506019b010005060195020100000d8b02010900450101000100
      (by decide) ⟨762, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,true⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block62 (.cons fangEightIntervalAt1433component_01Block63 (.nil)))
      26 731 0xf8f022101020e0447020202010e0a17011104030112050f8d020300000f87020100000f832500050601f90100050601e50100050601d50100052001d1021d19060e0a1211080101020139040401050212050200000ecb1b00050601c70100050601c10100052701b902130616031701180405020402020202013b060202020216050eb7020300000ea7020100000e95021d030201011c142f2c0201010a02010104023b000501010118050204002201010e04d101210101171a2b020214032f040c0d000704b6010f8d02000ba72ad9098621b7c49ac4911487dc8ff5d7098f92cd86f906d7f485a79d03858699d7d301e9b6f5e7e57aa2eebcbb37ca83d5d521acb5b3b30b8ee7919108fae4a3ab08f6809ded02fea1b6b902fcd5b4cf01e5add3ef68a0b1e14cb9f1a522e090cb14ecf0ad0af5fdf304fbb99d02fda2ab7f8bb97ec7cf6680f52280a721e89f14b3b109a2ff06e6bb038bd501edb37bd538c321cb230ba7019e001a01ba018c01020000000bab2add098621c3aebad0ad148ee8d6b09b0992afca95f506daa2f2908903868fee87a701ea89c284b17ace90a6ef37ddd8eee121b89bdc870b92dec9ad08fdfa869f08f994a89902ffa8d7b502fddc8db301e5fee7d368c5a3bd4cd4f7f122ecb6bf14f4a0d90af9ecc704fd9a8902fea99f7fb8b57ef4b366a581228cab21e89f14bacd09a6a306e8ef038ce101ee877bd538d721cb230bab01a0001a01ba018501000501ba010bad2adf098621c9a3cad6bb1492aef9cdbd0993fe88ddb306dbbaa8c4bf0386d4d89f9101eab2e892d77ae3e19c8937e7c3bba721be8ef0b10b94daa5bb08ffc4f7d908fadeadaf02ffeca7f302fe9fb9e501e6a7b1c568d7dcab4ce2bb9722f2c9b914f7f8ef0afbe3f104fe8abf02feecd97fcef37f8ae566b7872292ad21e89f14be9b09a7f506ea89038da701eeb17bd538e121cb230bad0b9f0b990983038101e701a5694d372321150f0b07050301130f81010101b7000d0101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩,⟨1439,1,false⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block65 (.cons fangEightIntervalAt1433component_01Block64 (.nil)))
      26 172 0xf8f0212030201180a370623080301010e0402020412050f8d020300000f87020100000f832500050601f90100050601e50100050601d50100052201d102133502180a08010202011502012101030404030114050200000ecb1d00050601c70100050601c10100052501b90212070714041c240301010101191302120103020414050eb7020300000ea7020100000e9502130402010c0c181804143902020404041005023a00310101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem fangEightIntervalAt1433component_01Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩],1435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons fangEightIntervalAt1433component_01Block66 (.cons fangEightIntervalAt1433component_01Block60 (.cons fangEightIntervalAt1433component_01Block54 (.cons fangEightIntervalAt1433component_01Block53 (.cons fangEightIntervalAt1433component_01Block52 (.nil))))))
      28 120 0xeef021902020d08062208040d02043708080910050eed1700052701e50100052701d102020301010202010116020a0d011107581f2e0310070216050ecf020300000ec12200050601bd0100050601b70100050601b50100050601af0100050601a5010005060193020100000e8302010900350101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)
end

theorem fangEightIntervalAt1433component_01_closed : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1433,1,false⟩],1435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  fangEightIntervalAt1433component_01Block67

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1.H2 := by
  change rawFangClosedBelow [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1433, 1, false)] 1435 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp fangEightIntervalAt1433component_01_closed
