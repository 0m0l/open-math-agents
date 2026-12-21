import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1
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
  private theorem rankEight1155Head1201component_11Block0 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1319,1,true⟩],1863,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 2127 0xecb2b9d09860984eeaab0a506d0aee3abf90381cfb8e5b701e7afd5a3a17998fbf3ff378bacd7d12186e7ce970b82a2c4dd0acca0c9c709d2f5fc9103c48aeded039bd1fedb01c1e08ac170a1ffd33ae7928d54000501af0184edd503000e01af01a6ed60d7f72befcb1effa712e6d70c8c9506a29d02e8d501dae51a000801af01cb01001a01af01b901000502db01b502000ecf2ba109860987abcaf2e106d297b6f6a50382b998fbcb01e7ef8efdad79ba9a90f3379abab69d218fefedab0b85a5a4b90acf94c19b09d5c8d0dd03c586eb89039cc2f09f01c2959bcd70c0e4b73af7a2a956000501ac0189a0d103000e01ac01d08960d7f72bfbcf1effa712ebeb0c8c9506a3f914000501ac01a101000801ac01cf01001a01ac01b4010006048a01d12ba309860988ca9b93ff06d38be0dbbb0382ee8986d501e88eebeab379cae99fad37a281a5c32194b3fcf50b86e6d4a70ad0cebd8509d6f1fb8303c5c4e9d7039cfba98101c2afe49370d096e93affaab752000501af018bba8f03000d01af0196e4d760d7f72c81d11effa712eeb50c8c9506a4e715000501af01bf01000801af01d101001a01af01b101000505e601ad02000ed52ba70986098b87bbd6bb06d4f4b4a5e70383d7e99ce901e8cea5c4bf79ec87bca137b18f848f219dbc9c890b89e9b4830ad3c2b4d909d9c4cfcf03c6c0e6f3039dec9ac501c2e4f59f70eefbcd3b8fbad356000501af018fed8b03000e01af018df360d7f72c8dd51effa712f3c90c8c9506a6c302e8d501dbfb1a000801af01d501001a01af01ac0102000010ab02000ed72ba90986098ca68bf7d906d5e8de8afd03848cd9a7f301e8ee82b1c579fcd6cadb37b8d5f3b521a280abd30b8baae3f10ad4fcb0c309daedf9f503c6fee5c1039ea4d3a701c2ffbde570feadff3b97c2e15c000501ac019286c908a7c79d07000901ac0197a2c160d7f72c93d71effa712f6930c8c9506a7b102e8d501dc991b000801ac01d701001a01ac01aa01000604b701e12bb309860992bf9d9def06daaeaf84eb03869589dfa501ea8cd2d2e37acfe292fd37deb89ff321b8d4f9c50b92f1d3970adc9e9bd509e1bccdb303c9b4dec703a0beef9101c484a8c371cba9f93bbfeba752000501dc019d85ff08a8c2f107000901dc019889c760d7f72cb1e11effa71383850c8dc906abd702e8d501ddaf1b000801dc01e101001a01dc019d010100000e05062907060c0e0801191705021214000504c1010b0201010101025c174b0418240f15061211000c05ff010eed2bbf09860999f6fee5a306dfe8a9e3ef0388d2aaa1e101ebcaffe1877bb3bce9d9388be1bbd721d3edd7810b9bf9f2ab0ae4fa82d109e9b4cb9703cca8d69b03a391c3dd01c5a3dbe772a7d8a53bf09bfb53000501af01aa9ef308afa4bd07000a01af01859b60d7f72cd5ed1effa71392c10c97b511000701af01dee302000801af01ed01001a01af018f01010000108902000ef32bc50986099dd2efc8fd06e2c5a793b10389f0fac2ff01ecaa96a8997be5aa958738a2b689c921e1ba85df0ba0be81f50ae9a7f68f09edb0ca8903cde2d28503a4baee8301c5f3b5b972d5efbb3c88b4a55c000501a601b0ebad08b2d5a307000901a60199c38560d7f72ce7f31effa7139a9f0c9cab12000701a601dfbd02000601a601200ef303001a01a601880100050897010ef92bcb098606e5a2a4c2f3038b8fcae49d01ed89acefab7c9797c0b538b98ad7bb21ef86b4bd0ba58291bf0aedd5e9cd09f1acc8fb03cf9ccdef03a5e498a901c6c38f8b738486d149000901d001b7b7e708b6868907000901d0019a80ef60d7f72cf9f91effa713a1fd0ca1a112000701d001e09702000701d0010ef902001901d0011081010100000116011e13031703102f09010c00000002010201011008121e601006012d1c011027000b01d4018b2bdd098606edb99cd1b9038eebbbc7f701efa6f0c4e17dacdfc2bf38fd88c1912297ebc0d70bb2cec09d0afadfc48709fda0c5d103d3cac1ad03a9e0979b01c8b29c81748ecc9348000901d401cb9d9508c098bb07000a01d401baad60d7f72db08b1effa713b9970cb08311000801d401a501000801d4018b01001a01d401ed01010000050d2d02011e220e0909060c0b020e0000007828020402181303020a1f01060909050101122a000a04fa010f8d2bdf098606eeadc6b6cf038fa0abd38101efc6cdb1e77dbdaed0f93984cfb0b7229cafd0a10bb48ff08b0afc99bff109fec9eff703d488bffb03aa98cffd01c8cce4c7749dfec549000901a001cdb6d308c1a8dd07000901a0019bcefb60d7f72db68d1effa713bbe10cb1d512000701a001e2c371ad33c31ef51f0f8d0b001a01a001eb01000601a0019d2bef09860392c7acabd101f1c4b49a977ec2a7c4c939c186aae722c0d0ccf10bc09aeefb0b87e99ec10a8994c2a703d7f8b4eb03addc968d01caa1a8f7759991d542000901a001df82c308caaaed07000901a0019cf3eb60d7f72de69d1effa713d0b10cbee512000801a001b301000801a0019d01001a01a001d901010000000f9f2bf109860392fc9cb6db01f1e491879d7ed2f6d38339c8cd9a8d22c594dcbb0bc1dc9ee90b89a39aab0a8abdeccd03d8b6b3b903ae94ceef01cabbf1bd75a8c487490009018d01e19c8108cbbb8f070009018d019d88b960d7f72dec9f1effa713d2fb0cc0b7120007018d01e4d1020006018d011e0f9f03001a018d01d7010100000fc102000fb52c8709863a9bd8e2af22f78287e90bd2abada30b99a0ecb906e8b9b6e503b381bfa501cce08fbf76d1eead3a94f2cb1ab885c510f9b4ab08d7ee8503e3b7d302a287e5019eeb9360d7f72eaeb51effa713efa90cd2bd0699bb02e8d501e79b71ad41d71ef51a0fb50aa709b10983038101e701a5694d372321150f0b07050301130fc00102019000310101000100
      (by decide) ⟨931, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block1 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1319,1,true⟩],1749,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block0 (.nil))
      27 1730 0x1070081000dd92aab09861f8ee8eab9df12d5d8bfefb908be9ccbc9f7069cc895a59302ea89c3edfd01d99fa8dbcb71e5debc9533dce58fdb1f84bcd69d0aac949cdf09f9b8b7ad48000601b301a8bdbd8f01e7f3d09f09000501b301d1f6b92190c2a910c4f1e108a7c79d0582c0ad13000601b301908f60d7f72998d908001a01b301d901001a01b301df0100050798010ddf2ab109861f9cb9dda7a912ddefb7fdff08c1f8bcadd1069fa592d4d502eba8948f9b01d9febfa2dd7297cbe7c333f3b9ddcd1f928984fb0ab0d8aca909fde6aaeb43000601b001a9f7b8f901e8d99ce97cd1acb33cecbeff219f848f10cc919719000d01b0018dcdf960d7f729aadf1eff0b00100bba01070d92010ddf02001a01ad01d501000502dc01b902000df12ac3098612f6b4a0a9d108cd8c8ed8df06a7bc8ae39b02ef8484f2f501dc9c82f89373ad93e9cd34b7b7c7a31fbaee91950abea4db870a8af085a506e8b9b6e503aea5acb701eb8a82c775ad8c8f53000801af0110e1efb904000e01af0187b754d59329e0f108001501af011f0df103001a01af01b80100050dae010df72ac9098612fecb98b89708d0e7ffbcb906aa998892dd02f0a2d5949301dcfb99bfa573df8194fb34ce8c95951fc8babff30ac2e8ead10a8f9df8e3099bae8bd503afdfa8a103898faec701b984a3c56b9bbb9f55001a01b201c5a154d59329f2f708001701b201f701001a01b201af0101000011a902000dfb2acd098613848593979b08d3a59ffef506ac81dbdd8902f18cb5aaa701ddbad399b174809fb1ef34dd99f3e11fd1c2df870ac5ebcaad0a9291f0b7099e80e0a103b0dba5bd038a80a08b01b9b9b4d16bbaa0835e001901d7018feebd54d59329fefb09001701d701fb01001a01d701a8010200001c1c0902030101181704120101020e000000140407030743110a330f020223000b07aa010dfd2acf09861386e290c6dd08d4c3f0a09306acf685c29f02f1c1a5b5b101dddab086b77490eec0a934e4e0e3871fd686eed10ac7acfa9b0a93cbeca1099faa8ac703b199a48b038ab8d8ed01b9d3fd976bc9d2b555001a01af01838b54d5932a84fd08001601af010dfd02001a01af01a501000601af01892adb098613979080e3e908dbfbd1e7c706b2b080a1a302f3fec5f7ed01df98dd94db74f4c99785359289feeb1ff19fcc8d0ad0b599af0a9ca7d39d09a7a288ab03b48d9bdf038d8badb901baf3b0bb6ca680e154001901af0190fedf54d5932aa98909001701af018901001a01af019301000601af01932ae5098613a4e0f3d1b308e294e38ddd06b6f5d19b9102f686f6af9f01e0b7adb5f975c7d4dfa735b7ecaba92087f499ff0ad7fc88d50aa3c9beaf09adf0dbe903b6c394e5038fa5c9a301bbf89b996cf2fcdb54001901af0191e5e554d5932ac79309001701af019301001901af01118501010000000e9f2af1098613b58ee3eebf08e9ccc4d59106bcafcbfa9502f8c496f1db01e1f5dac49d76abafb68335e595c78d20a38cf7bb0ae184a7e90aaca5a5ab09b5e8d9cd03b9b78cb90391f89def01bd97cebd6dcfab875c001901c80192e1b954d5932aeb9f09001701c8019f01001a01c801f30101000018310b150a0104180118080b05010e140008039e01e902000ea72af9098613c082d9acc708eec785da8906c080f38eed02fa97d79e8301e2f4cdf8b576edebefeb3683b184a520b59db5e30ae789e7a10ab28d94d309bb8e82e503bbaf86f10393da80f701be81f0d56e8cf4cf3a94f2cb5c000601d501b6c302000d01d50193b3f154d5932b83a712ccb10c000501d801bb01000501d801b301000601d801200ea703001a01d801e801020000120907021812010218421b070c000000010b121401092b09271503010c22000a0382010eb72b89098613d5eac4a8d708f8bc87e3f906c7a3c1b89d02fdbed7f6d301e4f2b4e0e577f2e4e3bb36bfe7fed520d9beb2b30af394e6910abddcf3a309c5d8d59503bf9efbe103979dc78701bfd6b5856f8887df3a96c18159000501c901eeeee903000d01c90194d8e160d7f72bb3b71effa712ccf30c8c950699d102e8d501d8b91b000801c901b701001a01c901d301010000031506180a0d6903112c16030c12000701ba0110c102000ec52b97098613e8f5b1f5a5098192b9cccb06cdd1e5fcb70380b0e8c49901e6d0bedc8f78e78ec8d136f4d889df20f99b9fb90afddeb5930ac7f2d68909cef9fd9f03c2d0f283039aa8d4b501c190b0ef6ff3e8bd3acef9e31ab885c50ffea19b08a7c79d03e3b7d302a287e50195e98360d7f72bddc51effa712def90c8c95069fd302e8d501da8b71ad33c31ef5210ec50aa709b10983038101e701a5694d372321150f0b070503011310c0010201b3002f0101000100
      (by decide) ⟨874, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block2 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1319,1,true⟩],1623,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block1 (.nil))
      32 2300 0x13dd02000cdb29ad09861cf0c5febccd11a9f6e5bdfb07f0938b9c9505e3a7ccbfa902d086aeb48701c9d0cf85d169cee6adcf3080f4ac811ce6f980e709ccfdd5cd099df4be9708b496a8c10389fc94dd02e6dce2eb01d79e888d6bb991a55f000501bc01dfdccb03001101bc0182fddd54d593269ddb16f89d0c000701bc01a3bb02000b01bc01db01001a01bc01dc0100080bd60113c502000ce529b709861d87a2939df311b7c7d8abc507f6ac9cc2ab05e7ed9db99702d28edeebb901caef9fa6ef6aa1f1f5f130a6d6d8bf1cfdcdced909d4c4c4f309a596a9a908bae4fbff038cb28de302e8f6fed501d8c7b2b36c8dd59b3a94f2cb1ef7f4f567001101b50183e4e354d59326bbe5178aa30c000701b501a68502000b01b501e501001a01b501c401000504a5010cf929cb09861db4dabce0bf11d2e9be86d90882debf8ed705f0f8bfacf302d69fbfda9d01cdacbfe9ab6bc88986b530f29bb1bb1daaf6eabd09e3d2a3bf09b3d9ffcd08c882a2fb03919dffef02edabb6a901db9a86ff6db6dd875b000501b801a8a5c903001201b801b2ef54d59326f7f917aeaf0b000701b801ab9902000b01b801f901001a01b801050bc901138b02000cff29d109861dc2abafce8911db80b6959f0886baaff2b105f3d5bcdcb502d7be8ffbbb01ce8bd6b0bd6bf9f6b1e33188efffad1db8c3999b09e896b38909b887f38b08cbfea1ed0392d7fbd902eed4e0cf01dbffd3c96de9b9815f000501b801b6e7af03001101b80185f0d954d5932789ff17b9990c000701b801acdf02000a01b8010cff02001a01b8018a01020000138302000d8329d509861dcbb6d1c1e511e0bab0f4a30888f7d0b4ed05f5be90a6e102d8a7f091cf01cecb908ac96c9b94ced73197fdddf91dc1cbb8af09eb9992e509bafbeadf08ced0f6b90393d3f8f502efc5d29301dcc3b1a56e8ba0fd64000501b501c0bdf303001201b50199f554d59327968317c0b50b000701b501ade302000b01b5018301001901b501138201020000000d8529d709861dcffca2bbd311e397aea3e5088a96a0d68b05f6b2ba8bf702d8dce09cd901ceeaecf7cf6cabe3dd91319fc4cd9f1dc68fc7f909ecdac2d309bcb5e6c908cffaa0df039491f7c302effe8af501dce5a0936e9c94fb3a94f2cb1fc5a9950feeb6c36e000d01d00186aec354d593279c8517c4830c000701d001aea502000b01d0018501001a01d001fd01010000160302030c1b021f170115121d030101101600070bc40112cd02000d9d29ef09861e86bfedf1fb1283f38eddfd089985e3e4f30681a6afc9ff02ddd7a1a1d101d1e7c794976df3998ac931fa9784e71dfcc182f109feeb80fb09cdedb4c108dfea9ca70399f9e6eb02f5a3b48d01dffbd2bb6fe784e33ac8a0fd1fffb0ad0ffcb7c56b000e01b801a5eb54d59327e49d17efab0b000701b801b4bd02000b01b8019d01001a01b801cc01000501b801c502000da129f309861e8fcb8fe5d71289ad89bd81089bc384a7af06838f8394ab02dec181b7e501d2a780eea36e94b7a7bd3289a4e3b31e85c9a2850a81ede0d709d0e1ac9508e2bcf0f3039af5e48702f694a5d101e0bfb0977088ecdf3ad9fc81208986f11081a1e96a000e01b801cf8754d59327f0a117f6c70b000701b801b5c102000b01b801a101001a01b801c40102000012c102000da329f509861e9490e0dfc5128c8a86ecc3089ce1d4c8cd068483acf9c102def5f1c2ef01d2c6dddba96ea586b5f73290ebd2d91e8a8db1cf0a83af90c509d29ba7ff08e3e69b99039bb3e2d502f6ccdeb301e0e19f857099e0dd3ae2e9c3208df2931083d6fb70000d01b40188e3d554d59327f6a317fa950c000701b401b68302000b08d101a301001a01b401c0010203000805c401ad29ff09861eaaecf5c0eb1299daf9da8d08a2fae5eee30688c8fdf3af02e0fea1faa101d3e5adfcc76ef891fe9932b6cdff971ea0e1ffc10a8af5ffeb09d9bd939142000601b0019de9dbdb01e28ac9ab70eea4d33b8f8d8d20a68abd108fe0d519000d01b00189cadb54d5932894ad188c9b0c000701b001b8cd02000b01b001ad01001a01b001ad01000601b001b92a8b09861ec68edb9bff12aa88e9f79908aab2c7b697068e82f8d2b302e3bbc2bcdd01d5a3db8aeb6fdbecd4f532e3f79afb1ebbfadcfd0a93fe9eff09e298fa8d42000601b001a0ddd3af01e3d5e2bf09000501b001c49e9920c38e89109e9fc10b000e01b001c6af54d59328b8b918a1ef0b000701b001bbd902000b01b001b901001a01b0019701000601b001bb2a8d09861ecad4ac95ed12ace5e7a6db08abd197d7b5068ef7a2b7c902e3f0b2c7e701d5c3b7f7f16fecbbe3af32ebbe8aa11ec0beecc70a95bfceed09e3d2f5f742000601b001a19bd1fd01e3f7d1ad09000501b001cd8bdb20c7f9ab10a0d4d30b000d01b0018adafd54d59328bebb18a5bd0c000601b00103bc9b03000b01b001bb01001a01b0019301000504bd010dc52a9709861ee1b0c0f79312bab6da94a508b1eaa8fdcb0693bcf3b1b702e5f8e2ff9901d6e288998f70bfc7abd13391a0b6df1ed793bab90a9d86be9309eaf4e18943000601b401a3d1cb8301e5a0fbd37cd1acb33bf9afa520e091d510acdead19000d01b4018bc28354d59328dcc518b7c30c001401b401c501001901b40112810101000001070081000dcd2a9f09861ef3c784decb12c5aacfd2ad08b6e4ea82c306978e9ac68f02e7cca3abc101d7e0fbcda7718283e5b933afbbf3f71ee9a3f8e10aa38bfdcb09f0dcd0b14e000601d601a5c9c5bb01e6a8b78b09000501d6019ce5ad20f3bedd10b6b2f508a7c79d03e3b7d313000601d60194bb54d59328f4cd18c5fb0b001201d901200dcd03001a01d901f3010100001e120e0d0f243003050d03010c000000020102210a052d032a1606030c22000a01ba010dd32aa509861f8197f7cc9512cdc1c7e0f308bac0dae69d0699eb97f5d102e8eaf3ccdf01d8c09294b971b3f190e733c690c1e91ef6f0a7bf0aa7d08d9509f58ac3ef06e8b9b6e503a783c1a501e78e83d57cd1acb33cb7adf3218280c310bdd2ab08a7c79d0580a6ef02a287e5018cd2a560d7f72986d31effa712ccb10c8c950699bb02e8d501d8b371ad33c31ef5210dd30aa709b10983038101e701a5694d372321150f0b070503011311e9010101b000370101000100
      (by decide) ⟨811, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block3 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1319,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block2 (.nil))
      28 2267 0xc9128e309861bc8b5cb9fe710c586c6dff10be896fbd6e307c2a5f1cebf05c1d7c29ffb02c0e1fb9a9501c0bae3c2f364e7f796ed2de9b696831bbfa0c0b509958aeae708e893d8c508839d8bc302f886c89702d6b4aec101e1d0dec15e000501e701bdd68d2297efa512d6d1d509e49ecb0f000501e701d5c2c37d839771ebc124bf911effa715f2d712000701e701a8d302000601e701d51ef5230c9106001a01e701a5010100000c0117012f013c01020401050c000000160c020e0a111f18032c0109030803021026000b01e7019728e909861bd686be8db110cd9dbeeeb70bee82e3e19507c681e2b29905c4b4bfcfbd02c280cbbbb301c199fa8a856599e4c29b2e808ae3f51bccecef930999cefab108ecc1cc830887998ab502f9c0c48102d7ddd8e701e2c0a8e77cd1acb344dfc4fb22a8e3a312dfeff309e989ed70000501e201d6ebb57dc18172a3e724d1971effa715fdc112000701e201aaa502000501e2013cf31ef5230c9707001901e201159301010000021216021201041108180d020913000512011d010104120710081335240b01010e0f000b07bb019f28f109861be89d81f4e910d891b4acbf0bf5e7eec4ad07cafca3b79105c885e6e49502c3d48be7db01c298edbe9d65dca0fc832e9ea6a18d1bdefdadbb099fd4b9e908f2a9bbab48000601bb01fbb8beb901e3d58bef09000501bb018cd8e322bfa8cb12ec989b09efc3c50f000501bb01d8cccd7e93b972eeef24e99f1effa7168bf912000701bb01acbd02000601bb019b1ef5220c9f06001a01bb01fb01000502f301f102000ca328f509861bf1a8a3e8c510ddcbaf8bc30bf9dab3f5f907cdb9c3f9cd05c9eebaaec102c4bdebfdef01c2d8a798a965fdbf98f72eadb3ffd91be885cccf09a2d799c508f59db2ff4c000601b801fcb4bbd501e49fbdb309000501b801a3a2d722cacb9f12f2acaf09f2e0b10f000501b801d9bd997ebcd57394b324f5a31effa716939512000701b801adc902000601b801af1ef5220ca306001a01b801f001000607bb01ab28fd09861c83bee7cffd10e8bfa4c9cb0c81bfbed99107d2b484fec505cdbfe1c39902c691acaa9701c3d79accc166bffbd2df2ecbcfbcf11bfa968af709a8dcd8fd08fb85a2a706e8b9b6e502feacb68d01e5b4a0bb7cd1acb345d0b6bf22e190c712fed4d709f99a8905a4e7c102db9eb17f8f8d6fa881258dab1effa716a1cd0182000701bd01afe102000601bd01d71ef5220cab06001a01bd01d901000504cb01cf02000caf298109861c8cca89c3d910edf99fa8cf0c85b2848add07d4f1a5c18105cfa8b58dc502c6fb8cc0ab01c496d4a6cd66e199efd32edadd9bbd1c839eaa8b09abdfb8d908fdf999fb08978985fd02ffa8b3a902dd8381ff01d1b5819968c599d164000505fa01edc2c903000901bd01c498fb02a287e57fb8a954d5932599af16a8e913000701be01b0ed02000501be013deb1ef5220caf07001a01be01ce0102000014a902000cbd298f09861cacb1c098db1181848cf59d0c9382f6f8a707ddc7d7a9d305d5d6d9d1df02c9ed9d8df101c5f4dea1f767d5c3d4e92f8fcda6c71ca2fb979109b6a987db09888efce108a0aaae870382daa9cb02e08e8fad01e882ffad66000901d00192dbab03000901d001c9a9e103000601d001c8cb54d59325c3bd16c28b0b000701d001b4d702000601d001b11ef5220cbd06001a01d001a80102000005030308410192111e01010a11000b07c001c1299309861cb5bce28cb71186be87d4a10c96f5bca9f307e084f7ec8f05d7bfad9c8b02cad6fda48501c6b497fc8367f6e1f1dd2f9edb85931cac83b6a509b9abe7b7098b82f4b508a2fd82d30383d6a6e702e0ff80f101e8cdb0f15c000901b8019dabc703000901b801cae5b503000501b80180f1e754d59325cfc116c9a70c000701b801b5e302000601b801c51ef5220cc106001a01b8019d01010000148f02000cc7299909861cc38dd4fa81118ed4ffe2e707e3e0e8cfe905da9caacbcd02cbf5cdc5a301c793aec39568a8cf9d8b2fb5afd3851cb9cfe58309bdeff781098fb0e7f308a6f981c5038590a2d102e2a8ab9701e9bcfb977cd1ac63000502ed0121ada3f104000901b501ccfef303000601b501afd154d59325e1c716d4910b000801b501b501000601b501e31ef5210cc706001a01b5018e01020000000cc9299b09861cc7d3a5f3ef1191b1fd92a907e4ffb8f18705db90d4b0e302ccaabdd0ad01c7b38bb09b68b99eabc52fbcf6c2ab1cbe93f4cd09bfb1a6ef0990eae3dd08a8a2abeb0385cea19f02e2e0e3f901d4eda2af6aa0fdb761000501b801a0898b03000801b80104cddcdd04000601b801c49f54d59325e7c916d7df0b000701b801b7fb02000501b8013eed1ef5210cc907001901b80114890101000013ff02000ccd299f09861cd0dec7e7cb1196ebf7f1ad07e7bcd9b3c305dcf9a7fb8f02cd949de6c101c7f2c58aa768dabcc8b92fcc84a0f71cc79c93e109c2b486cb0993dedbb108aaf580b70386ca9ebb02e3d1d5bd01d5b1808b6ac2e5b365000501b801aaaad703001101b80181edbb54d59325f3cd16defb0c000701b801b98702000501b8013f811ef5210ccd07001a01b801fe0102000013f102000cd329a509861cdeafbad595119f82effff307eb98ca979d05dfd6a5aad102ceb2ee87df01c8d1dbd1b9698ca9f3e72fe2d8eee91cd4e8c2bf09c6f8969509988cceef08aef0ffa90388849aa502e4faffe301d696ccd56af5c1ad64000501dd01b9dd8903001201dd01aba554d5932685d316e9e50b000701dd01bad902000b01dd01d301001a01dd01f0010200000625090314272a09040c030101020e0000000f09181b25020612190308130c24000a01bc010cd529a709861ce2f58bcf8311a1dfedafb507ecb79ab8bb05e0cacf8fe702cee7de92e901c8f1b8bebf699cf982a12fea9fde8f1cd9acd28909c8b9c6830999c6cad908b09aa9cf0388c298f302e5b3b8c501d6b8bbc36b86b5ab3a94f2cb20beedef0feeb6c308a7c79d03e3b7d302a287e50182bff354d593268bd516edb30c8c950699bb03bb9f01d8b371ad33c31ef5210cd50aa709b10983038101e701a5694d372321150f0b070503011313eb010101b2002f0101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block4 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1319,1,true⟩],1471,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block3 (.nil))
      23 2683 0x1a0202270904140b0b01171c1202020f000c06e201060293011a8e8ed49bc90fd5a2b2c3df0b98aaed9e8d078fbe96fbf1059cb690ebf503ddb8f9dfaf02afea87d3fb029ebbe2d2e930000601e30101829b95c8c706000501dd013ce281c3ff05001901d8010503ac010a01d3010503ac010501ce0101c2ccc18905000603ac0198d3ee9d018affe5ab09000503ac0192bac158ba86a707000503ac019ecd8540eeeb833a94f2cb32f1a4df2eaaccb9130035019e01340bbf03001a03e401cd010be7024eaaabfcd2db0bbf2891098601b6a684cbfd5fbecbc6a32bb3dcc2ed1a85b7c1db08d792c0c908accb83cb07ccfec5ad02e499819902c4aa978f01d5dbe78f7cd1acb340eeeb8320b0e8eb11d8b4bb09a28fa504d08efd02c3bead76b6996bea8f22c8bf1effa714ded96f000702c601929d02000602c601bb1ef51d0bbf06001902c6010be601030000000bc9289b09861aa4eae8fcef0fe2f3a5b1a90ba2899ada8b0795d7a8a28705a0fbe1e5e303e0d8b3c8d902b1f2b88bad02a0b585abcf01b7c4d4ed9b01838cbcce816091d78ec53d96f1cf892bd9beefab1a9c8c8fcd08ded9afef08b3eceedd07d3cd98eb6c000603b601e6cefa9f02c6c4b2f909000703b60195e2f901c3f5ebaf08000703b601d8d8fb018bf8defd7cd1acb361e6feb7598782a14fa890cf47dccbd341a7a3e53a94f2cb339dc8a92ed2f4ff29c5e49120ccffbd1edec4ff1dd7d68b1bfec6991ab885c518f6d5d713c7e68b11e7e6ed0feeb6c30dfcb6d10cdcb7970baaa6f90a9fc1d509aa97b308a7c79d06c2ccd904d4929b02c5d7eb779d9f6cc7f922e6c91effa714f0df0187000702e20194fb02000602e201ed1ef5420bc906001a02e201a301010204040101100a06010c010340070206061b0d030116050bd102040402161b040104030404080419070110050bcf02030104021a120901040202031e01010906021205060000350f030f4f011604170e090101010e00000016050108060c052b1503032d0c09036a000d028f01cb289d09861aa9b0b9f6dd0fe5d0a2e0eb0ba482bdb2f10796f5f8c3a505a1f08bcaf903e1abbf90fb02b2a7a896b702a0e6f2d6fd01b7e4b1daa10183a3919bf360a2a69cff3da1bb9e8b2be185ded11aa0d09f9708e09adfdd08b5a6eac707d4f6c39164000608e001e78cf8ed02c6fcebdb0900060a9a01d7bafbdb01c497da9d01aebed7e10199f3a1c1018c90f7a718000501f101b2c8df20d2d0e711eaf0f709abe5e904d4f9a102c6909177b1ed6cdadb22eccb1effa714f4ad26000701f10195c102000501f10139f71ef52d0bcb07001a01f1019b010bcf020200001a0a08211f1302010216011b030112011019000b059e01cf28a109861ab2bbdbeab90feb8a9dbfef0ba7f582e4bd0799b39985e105a3d8df95a503e2d1d6a1bf02b39188accb02a1cacdadd901b8a3ebb4ad0183d0bab7d760c3c4b9f33db6cebc8f2bf093bd9d1aa9d8beab08e39dbfb908b89ae29b07d7c997dd02e888f68902c7eddd9f01d885ad9f73000501d201c992d320ddf3bb11f1858b09af82d504d6c7ad02c780dd77db896d809f22f8cf1effa714fbc926000701d20196cd02000601d2018b1ef5270bcf06001a01d2018b01010000178502000bd128a309861ab781ace4a70fede79aefb10ba9eea5bda3079ad1e9a6ff05a4cd88fabb03e3a4e1e9e102b3c5f8b7d502a1fcbad98701b8c3c8a1b30183e78f85c960d493c8ad2bf7daacc31aae9ccdf508e4deefa708b9d4de8507d8f2c28302e8c6f4d702c8a6968101d8aac68178000501d201d4b7cd20e3c4e511f48f9509b0d18b04d7aeb302c7b98377efd76d938122fed11effa714ff9726000701d201979302000601d201951ef5260bd106001901d20117840102000016f502000bd528a709861ac08cced8830ff3a195ceb50bade0eaeeef079d8f89e9bb05a6b5dcc4e703e4caf8faa502b4afd8cde902a2e095afe301b98381fbbf018494b8a1ad60f5b1e5a12c86e88b8f1ab7a4ed8908e7e1cf8308bcc8d5d907dbc596cf02e9c2f1f302c99787c501d8f4f7c57cd1acb341eb81c120eee7b911faa3a909b3edf704d8fcbf02c8a9cf7898f36db8c5238ad51effa71586b301a4000701ef01989f02000601ef01a91ef5260bd506001a01ef01f40102000004021c2b050a0b310f0c0a0000001a07031414171c0202010e210f0b0e22000a099f010bdb28ad09861acdddc1c5cd0ffbb88ddcfb0bb3ccd2f9a107a0eafacd9505a992d9f4a903e6c49bd38b02b5cea8ef8702a3f5ddb1ed01b9e298c2d161a79f90cf2c9dbcd9811ac4f19be708eca5decd08c0f6c99707dfc195c102eafceddd02cac0b1eb01d9e4c1eb7cd1acb3428cf0af20ffdbb71283c1c709b8d99904dbb1d102c9d2c178d6dd6df0eb239cdb1effa715919d0194000701bf0199f102000501bf013ac71ef5250bdb07001a01bf01dd01000601bf01e728b909861ae8ffa7a0e1108be5fdfa870bbfa4a38e8507a8a2dc94c905aeccd4d3ad03eab6e184d702b88bc9b1c301bba0c5d0f5628af9e7ab2ccae5f4e51ae089f9a308f5adfde108c9d2b0934e000601bf01edf0e5b101dbc3d6b7018ee3cbf34996c7bd21a1c3b313fac2850aba8a9b1e000501bf01cca4a579d2b16ee1b723c0e71effa715a6f112000701bf019d9502000601bf01831ef5230be706001a01bf01b101010000000bf328c509861b84a18cfbf5109c93ee97930bcafbf3a2e907afdabddbfd05b486cfb2b103eea9a6b6a302bac8e9f3ff01bcdef2df9962eed4be872cf88f90c91afba2d6df08feb69cf508d2ae978f55000601d801f0e4dd8504000601d8018ff4ddef49e0f98121c3abaf148ee6e90ac4dab714000501d801cef6897ace856fd28323e4f31effa715bcc512000701d801a0b902000601d801bf1ef5230bf306001901d80116870101000002071b09080c0721031502011a170e15000704c00115ed02000bfb28cd09861b96b7d0e3ad10a787e3d59b0bd2e0fe868107b4d4fee0f505b7d7f6c78903f0f5d4d7ab02bc9caaa0a701bddde693b163b190f7ef2d96aacde11b8db395870984bbdcad08d89686b753000601b901f2dcd7bd04000601b90190d5bf974a92c4d921d9f0d7149caa810acbe59f14000501b901d0d7a17ba0bd709d8b23fcfb1effa715cafd12000701b901a2d102000501b9013be71ef5230bfb07001a01b901ec01000502f9010c8728d909861bb1d9b6bec110b7b5d3f2a70bdeb8ce9ae507bc8ce0a8a905bd91f1a68d02bed9cae2e301bf9c93a1d56494ebcecb2dc3d3e9c51ba8cbf2c3098dc3fbc108e0f1edb349000601c001f5d0cf9104000601c001a090a1f54fa890cf29c5e49114b0cee50ad6b5bb14000501c001d3a9857c9c91718dd724a1871effa715e0d112000701c001a5f502000601c001a31ef5220c8706001a01c001c5010100000107008115b302000c8d28df09861bbfaaa9ac8b10bfcccc80ed0be4a4b6a59707bfe8d18c8305bfeeeed5cf02bff89b848101bffba9e8e764c6d8f9f92ddaa8b7b71bb698a1a10992888b8b08e59fe0f106e8b9b6e502f78acafb02a2e8bcf70192af9a914b828eff228cccd114bae19709e181df05a4e7c102d4d1f77cd9fb71c5fd24b38d1effa715ebbb0c8c950699bb03a7c701d8b371ad3cc11ef5220c8d0aa709b10983038101e701a5694d372321150f0b070503011315b2010201c3002d0101000100
      (by decide) ⟨735, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block5 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1319,1,true⟩],1399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block4 (.nil))
      21 3274 0x1000601d80118eac3f1f8d10ef38f9195970ad29d8ca1b512000c01c60103c689d9b5e706000601c0010290b982b9f106000601ba017bebafd4bf05000501b50139e5a7a7b705001401b001079daed2d505004c01ab012701001b01ab011ab1010d9d024abfcbd5e9f30af727c9098606e2efcdcfb904fbdab0b1dd02a0fac4c59301adaff5f6a55ae8abbdfb29a3e59c9518e2a390f308a0e185d107f8a499e302d2e1b3a102b4ba9bc701cba0ebc77cd1acb33dd8b8db1ee5f98310e9c9d308e8888d04b391a502b3d3d570d0a166c6c720eff71effa713dce17d000601f00102fec501d8b3679b36d31c931f0af70f001901f0010d98010300001f0134050b08150316021a0a0c13000c0697010601dd011981a086d9f70f80e08482e10adbfbb9ddb312000c01cb0103c9a9939f9106000601c5010292b2a592d706000601bf017cdcd6d9f905000501ba013a9a97b2c105001401b50107a3fda6930500050697014c01ab01280b8103001a038201f9010cff024b83e0948de50b8127d3098606e988def5cf0580a081abcb02a382f4fcc501aecec697c35bbbb7869d29c9c7c8d318f8f7dee508a8a7f4f707ffc684f502d597aca702b6d4b7b101ccdae7b151000501d70190f1bd1f828fd510f8fc8508f0909b04b794c302b5ed9371b7a767a4b1218e811effa713eee726000701d70181a302000601d701851c931f0b8106001a02fc01fc0103000001070081000a000601d80119a187bdaef90f93eaf1cfaf0ae9ccaccafd06f1df90dea118000601c00103cdeee498ff06000601ba0102958fa2c29906000601b4017dfba6fb9705000501af013ae49adbcf05001401aa0107ad9ece9d05004c01a501270b8f03001a03ce01ad010cdb024be396b88ceb0b8f27e109860586cea5efe502a5f585ca8b01b0acd092ed5cafe0ebb329feb7d3dd1998d4cbeb08b2f1c3f90889dbe7db02d8c9a2c902b9dfc4df01cedf94df4b000503ce01dff4931fa9c8fb118ec2cb08fbb59504bce5ed02b8f79d72c7c968a7df21b88f1effa714888926000702a901858d02000602a901cb1c931e0b8f06001a03ce01d6010300000e092a091e0d050e0a16021404010e14000a03d0010602960119aa92dfa2d50f99a4ecaeb30aedbef1fcc906f49cb1a0dd18000601fe0103cf94fba9c306000601f8010295f2fd98f506000601f2017ea8d096fb05000501ed013af9adf9d305001401e80107aff1a2e905000503d0010a01de010503d0010501d90101bce3ba9505000703d0018bb2990186ebce8f08000503d0019ec2ed55e7b1db07000503d0018dece13ef6be8707000503d001aebbb32cf99a8529c5e4910b003501a501350b9303001a03c80199010ccd024bfeb89de7ff0b9327e509860588b6f9ba9102a6dee5e09f01b0ec89ecf95cd0ff88a72a8dc5b2a919a1dceaff08b5f4a3d5088ccfdfaf02d9c59fe502bad0b6a301cfa9c6a37cd1acb33ef6be871fb4ebcf1194d6df08fed28104beb3f902b9e7e972f0e568cda321c4931effa7148fa576000802a3019901000602a301df1c931e0b9306001a03d701cc010300001a070313051105022b04010e10140a0d1016000a07a20106029d0119aed8b09cc30f9c81e9ddf50aefb894d5af06f5bb81c1fb18000602850103cfe886f1e506000601ff010296a4eac4a306000601f9017ebfa4e4ed05000501f4013b83f7c8d505001401ef0107b19acd8f05000503bd010a01e5010503bd010501e00101bd85a98305000703bd01a5fadf018783e6b908000503bd01afb6eb55f6e48d07000503bd019a9fd73f81e38107000503bd01b7a8f503003501b4013301001b01b401198f0109040402010b0a170d0302011f010e0410054c8c8990d5c90b9527e709860589aba39fa702a793d5eba901b18be6d9ff5ce1ce96e12a958ca1cf19a6a0fac908b7b5d3c3088e89db9902da839eb302bb88ef8501cfcedf855b000503bd0181e3811fbabcf91197e0e90980a0b704bf9aff02baa08f7385b368e08521ca951effa71492f326000702890186df020006028901e91c931e0b9506001a03bd01c701000507b10106029d0119b7e3d2909f0fa1bbe4bcf90af3aada86fb06f7f8a284b718000602850103d18e9e82a906000601ff01029788c59aff06000601f9017eecce80d105000501f4013b998ae6d905001401ef0107b3eda1db05000503e7010a01e5010503e7010501e00101bdc986df05000603e70194db8beb0187b4978d7cd1acb35ed19ee75695c8f115000503e701b385c33f98acf507000503e701c983f903003501b401330b9903001a048301fb01090406011901060e020801050121020f10054ca7aaf6b0dd0b9927eb0986058b93f6e9d302a7fdb681bd01b1cba0b48b5d82ecb3d52aa49a809b19afa999dd08bab8b39f0890fdd2ed02daff9bcf02bbf9e0c901d09990c95a000503f40198acf51fc5dfcd119df4fd0983bda304c0e98b02bb90db73aecf6985c921d6991effa7149a8f26000702cf0187eb02000502cf0137fd1c931e0b9907001a03f401bd0103000019030f0a0a2302050e201601110006120110040802160a210717310e0b0c0d000c0fd6010602aa0119c5b4c4fde90fa9d2dccbbf0af996c291ad06fbd492e89118000602920103d387c0db8f060006028c0102989e8d9d890600060286017fb0cbeaa70500050281013bb8e7d3df05001401fc0107b7e9a0cd05000503cb010a01f20102a2e8bcf705000501ed0101beaed3a901aebed7e10195aae5bd0187fce08b7cd1acb35f83fae156c3e0874fa890cf45d89ea53fba9be33a94f2cb31e3ccbf2da9cad929c5e4911fd6d3cb1deefad91cebf5ad1b98f9cf1ab885c518f6d5d754003101a5013a0b9f03001a02fe01dd010caf024cd09dcef9bb0b9f27f10986058df0f4999502a99c86a2db01b2aab6fb9d5db4d9df832abaeece8d19bcf5c8bb08befcc2e90895abc6ab02dcb997b902bda38aef01d188daef4b000501d901ba9be31fd6d3cb11a7939b0988a8c504c39e9d02bcb9cd73ecb969bdef21e89f1effa714a4f926000701d90189bd02000601d9019b1c931e0b9f06001a02fe01ae0100050c83010601de0119d7cb88e5a10fb4c6d289c70b80fbccf4c50780ced3ed8918000601c60103d5d3eefc9706000601c0010299e5c2cac106000601ba0101808b9ea1ef06000501b4013be38e8fe705001401af0107bd8ec9e5050005069d014c01a501280ba703001a03a201b7010c9f024d86e19aafe30ba727f909860591c29baded02aaefc6cf8301b3a9aaafb55df79698eb2ad98a8ba519cf8686e308c58282a1089b93b5d302deb191f102bf84edf701d29dbdf74b000501fd01e7afcb1fed98f311b3bbc3098ee29d04c6bab502be9ae574bef16a88f72280a71effa714b3b126000701fd018bd502000601fd01c31c931e0ba706001a039c019b0103000011080218181304010e1e110902010e000000210318130301012e01011814030409020902122a000a08de010601d40119e0d6aad8fd0fba80cce8cb0b84ee92a69107838bf4afc50593aaeef89903d6fa868cdb24000601b001029ac99da19d06000601aa010180b8c7bdd306000501a4013bf8a1adeb050060019f01260bab03001a02fb01a5010c97024da283808af70bab27fd098602abd9a6e59701b3e8e489c15e98b4b5df2ae897e9f119d88ea5f708c884e1fd089e87ada702dfad8f8d02bff5dfbb01d2e7efbb7cd1acb33ffdf9bf1ff8bbc711b9cfd70991ff8904c888c102bf8bb174e88d6aaebb228cab1effa714bacd70000701dc018ce102000601dc01d71ef51d0bab06001a02fb019201030000189d020009000601de0119e59bfbd2eb0fbcddca988d0b86e7b4fef70784aac4d0e305949f98ddaf03d7cd91d4fd24000601ba01029afb8acccb06000601b4010180cf9c8bc506000501ae013c82eafced05001401a90107c18ac8d706e8b9b6e50a004c019f01280bad03001a02ee019c010c91024dafd3f2f8c10bad27ff098602ac8e96f0a101b488c0f6c75ea983c4992aefded99719dcd2b5c108c9c691eb089fc1a99102dfeb8ddb02c0ae989d01d38d889d45000501cf01899eb91ffe8cf111bcd9e10993cdbf04c8efc702bfc3d774fcdb6ac19d2292ad1effa714be9b26000701cf018da702000601cf01e11ef51d0bad06001a02ee018e010400000006000601d40119f2eceec0b50fc4f4c2a6d30b8cd39d89a9078886b5b4bd0596fc968cf103d9c6b4ade324000601b001029c90d2ced506000601aa0101819399f59b06000501a4013ca2c7e9f3050060019f012601001b019f011881010c87024dd8c6cbc19f0bb32885098602adace791bf01b4e7d7bdd95edaf0efc72b86b3a78919ea9ee49f08ce8aa1b508a3ef9ccf02e1a589c502c1d7c2c301d3fcd2c37cd1acb340ab8da7208f80ef11c5f7ff0998b8e104cba4d902c0ecc975bac56af9c322a4b31effa714c9850c8c950699bb038ef901d8b371ad38ff1ef51d0bb30aa709b10983038101e701a5694d372321150f0b07050301130c80010301a300290101000100
      (by decide) ⟨699, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block6 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1319,2,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 269 0x11870200050601f70100055001eb0213100104440b0b013103030d02021000052f01e90100052f01d5022319160d0b020e3a0903010c0c0f00056701c302102e2103160101300306030901010101100510c11600052301bb0100050601b70100051d01b50209025f1c3f2001241b1c03030c0510b30203000010af1800050601ad0100050601a10100051d0191020b02010404240602140401882d0b010e05020000108b0201000010831e00055301ef02080f0401180e0604151b3c0104060101101300051a01ed02180a2303181502010c0c110601040903080112050200000fdd0214282804040908060118060d0104180110050fdb020300000fdb020100000fc302013e00430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block7 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1319,2,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block6 (.nil))
      35 244 0x138f020005060105690113810200052101cf02150410071910080f0603350903050102100512cd1600051d01c90100053601c502050c05072b160403410601010c0512c31200051901b1020305190130060c0333040d0403010e0512af02030000129b1a000506010501820112850200055001f702070a071533170921051109010c0511f51200053301ed021d12091c27020718180d010601020101101300054701e3021106030a052514150219140311050301100511e10203000011d91c00050601bb0100050601b10100050601ab0201000011a902050506010b0d450738010b010c05020000119702011d00450101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_11Block8 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1319,2,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block7 (.nil))
      36 248 0x15c90201000015b7021325041709103015031105030c0515b51900051701ab023c080f2a07210e010c0902020c0515a9020300001597021606041440062e060802010107042700050184011581021818150e251c080a01020a0514ff02150b25150416051a0208010407010e0504000014f52700050601dd0100050601d30100050601ad0100051f01a1020603211018093e030a05040101020e05149f0203000014931a000506018d0201000014830700050601f30100051c01ef02271a110502130401151b0d0803010e0502000013e10201000013c90237185c1207141b040a0507030c0513c702030000139b02013600470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block9 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1319,2,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block8 (.nil))
      36 313 0x19b302010000199f02110104020c0b10091010401107010e05199d1b00051b0195021a030403111720180729020604090301100519910203000019811c00053401e302180a020c02222b130420100402010e0518e1022d140401010118140418180f040a1301100518df0205000018bd2f00052001ab02010402120618210c010101081e090e090102120502000018a10201000018872100052101d3024106011701150314150715031a0f0701100517cf1600053701a90201000017a1020f031e04181c1214061802090207040110050200001791021e04160b110427040108280511030e05178d0203000017893800050601f90100051c01e3021e06090b042d1404350b010801020e0502000016b702010000168d0201000015f1020e0b010e1a0818302401020801010e0515ed02033800450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block10 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1319,1,true⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block5 (.nil))
      16 1873 0x103300213050e0505300202120101011011000503ad010107008104000503a901e3020003000601dd0117b9a89ce88f06000601d7010a86a3c39aab06000c01d10103ace196b3b906000601cb010281a0da9eef06000601c50174f7cbf6e105000501c00136c8f09de905001901bb010506ca014c01b601280aa903001a03a401e2010fb50246abf8d6b8ad0aa926fb09860e88e4f7d88906b2c593bfa704d8a1d2c8830290ecb1958d01a3dad0d9bb55e09e8aa526fd99a7cb17b1c2b1ad07e5ebbb8f07bfcfbcbd06e9e2e18b02bfefe9bf02a3a0f5d901bff6a5d9579ebfd73aa097c51d8a959d0ff1c0cd08a995d30493debb02a2c08b6aacbf60ead91f85a91effa712cfff08bbd105d2bd02e99b0190000601ee01cd1c93210aa906001a03a401b101040000040110350201130516090704040313000a03a4011eaf020004000601d80117c6f98fd5d906000601d2010a8c8faba4dd06000c01cc0103aedab98c9f06000601c6010282b6a2a0f906000601c00175bbc9e0b705000501bb0136e8cd8aef05006501b6012701001b01b6011eae010f9d0246d4ebaf818b0aaf278109860e90fbefe6cf06b6a184a38104dafecff7c502928b81b6ab01a4b9e7a0cd56928bb5d32793edf5bd17bf8ee08b07eaafcad907c3fdaffb06eddedffd02c1a9e5a902a4ca9fff01c0e5efff57d19bd13ac286b31d9b899b0ffadeeb08ae80f5049693cd02a3e8fd6aeaa961a2ff1f97af1effa712dae908c0c705d2bd02eaed0191000502d10133eb1c93210aaf07001902d1010f9701040000170218090f111c013b0301090213000c0af4010602be01189498efeda706000602b8010aad9cf98aa306000c02b20103b9defdd8e106000602ac01028985e5828706000602a60178bce88cc905000502a101389cb0ca91050019029c01050af4010a02970102a2e8bcf705000502920101b485efe701aebed7e1018d9ed8930180cdaba57cd1acb359f0cfaf51ebb2e94fa890cf41f4dcab3c81facd3a94f2cb2f8a9db12aef8eb729c5e4911dfaefe51c9fdeb71ba3e6a31ab885c519dca2a118f6d5d711fcf6a310af8a950feeb6c30cebc2990bd8be8f0baaa6f96c002d01b6013f01001b01b6011ca5010e930248bccacfc7f50ad127a309860ebfa8c38eb106cba9d8d7ff04eab896afbb02998df2f2d501a8d591deb358acccabad2894a2d9c3188c94e8f5088486f8a707dcd6e98507849daf8302c9c7cdd702ac89e58101c5de958159f0cfaf3c81facd1dfaefe510af8a9508c9b68b04a3ebb302aba6836dc8d763e2811ffdd11effa713989708dcb905d2bd02f49301910006028401951c93210ad10600190284010e9201030000141c1813050b01070518180a02010106040112190005120113010a1e241701260c0a0c010c0d000903c6011bfd020004000601d80118a1e9e2daf106000601d2010ab388e194d506000c01cc0103bbd8a0b1c706000601c601028a9bad849106000601c0017980e5f69f05000501bb0138bc8db79705006501b601270ad703001a03be01fc010e890248e5bda890d30ad727a909860ec7bfbb9cf706cf85c9bbd904ed9593defd029aacc393f301a9b4a8a5c558deb9d6db28aaf7a7b51899e197d30888cb87f107e184dcc3078899adf502cb81c9c102adb38fa701c6cddfa75aa3aba93ca3e9bb1e8be3e310b8a8b308cea1ad04a6a0c502accef56e86c1649aa7208fd71effa713a38108e1af05d2bd02f5e501900006028801b31c93210ad706001a03b301fe010400002f0a2715021906080901020b09030e00000011030a18092f0d1e18060f010c24000712011109150f0b311f0707040a0b000a0391010601d30118afbad5c8bb0ecfd6b3abbd0ab8f4c99f8712000c01c10103bdd1c38aad06000601bb01028bb0f5869b06000601b50179c4e3dff505000501b00138dbeaa49d05006001ab01260add03001a039b01d3010df102498eb080d9b10add27af098606d2e1ba9fb304eff2918ebf029bcb93b59101aa93beecd75990a7828928c1cbf5a718a7adc6b1088d8f97bb07e5b2d08102ccbbc5ab02aedcb9cd01c7bda9cd51000501f001c5d8a91e9cd7e110c1c6d108d38ccf04a8d5d702adf7e76ec4ab64d2cd20a1dd1effa713adeb08e6a505d2bd02f7b72f000601f001d11c931f0add06001a039b01e90103000008040422121818181208110104010e14000a038a010601dd0118c1d199aff30edacaa8e9c50ac0d9d4829f12000c01cb0103c09df1abb506000601c501028cf8aab3d306000601bf017a9fb697bd05000501ba01398690e0a505001401b5010791bad5ff06e8b9b6e50a004c01ab012801001b01ab011b9f010dd30249c4f3cc8fd90ae527b7098606d7dbfba4ab04f3c3b8a397029d9ed3e1b901ab92b2a0ef59d2e3bbf128dfe7b2bf18b9be84d9089394d6f307eb9abfa902ceb3bfe302b0be9cd501c8d28cd57cd1acb33cf2ec911eb39d8910cdeef908d9c6a704abf1ef02afd8ff6f96e3659dd520b9e51effa713bca308eced05d2bd02f9cf01c585679b35f91c931f0ae50aa709b10983038101e701a5694d372321150f0b07050301130dcf010301af00190101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block11 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1319,1,true⟩],1811,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 254 0x11890200050601f70100054e01eb021242130116250409070209070c0510e91200053101d7021102011c0d080e0c191818090c020101101300055e01c3020c3b0820111818070208020101040e0510c11400052101bd0100050601b70100051b01b5020317120f0427191701190a0510b30203000010af1600050601ad0100050601a1010005180193021b4f2b0103010207020e0c00053801108b0201000010850800054d01f1020508050601131c18071101181c0508040202121500051201ed02150e0d190f2439030a030a050200000fdd02060c01060118241f020310011e010b0e10050fdb020300000fdb020100000fc302013600430101000100
      (by decide) ⟨905, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block12 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1319,1,true⟩],1663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block11 (.nil))
      35 290 0x138f020100001387023f091619012906010c0c240507010e0513850203000013812100053601d10203080a230304440c0c10060101010e0512cf026b110b1a0601061215032f01090c01240005650112cd0205000012c90800053601c5020903041807110e0a1103041719190e0512c31400051701b10213051911111f011d091315010c0512af02030000129b18000506010501860112850200055001f7020c1202180a0e1815032d01050d0105010101120511f51800052d01ed0238120a041a0a042e0503030b04010e1100054701e3023007101603170102050a05030c0511e10203000011d91800050601bb0100050601b30100050601ad0201000011a902111407171913052803050305010807011005020000119702012100450101000100
      (by decide) ⟨831, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block13 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1319,1,true⟩],1533,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block12 (.nil))
      36 291 0x15cb0201000015b702642c0f010701181701180d0d12010301100515b51d00051b01ab020401050108320c02580e101929020601100515a902030000159902180d18040f1a01010116022c04010e05159702263c0616320303030d030a05040000158102150402250c300e150d11030301010e0514ff02250d0623010201020f20020306070801100504000014f56c00050601df0100050601d30100050601ad0100052e01a3020c1553031704220501090a0514a1020a050330116511091701081511030e05149f02050000149329000506018d0201000014830700050601f50100051c01ef020205101c180e03073207080303020e0502000013e10201000013c90219240b010a1b231a0a0a01020c0513c702030000139b02013600470101000100
      (by decide) ⟨766, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block14 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1319,1,true⟩],1411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block13 (.nil))
      36 547 0xb8f27e1098601ecb0b1dbc6fb4ee5bb9ec2a94be396b88ceb44ffbc9bfe8d19a187bdaef915a8d6a3d8c70ae9ccaccafd05e897c3f59f0385e7e0c3c101b0acd092ed6aa7f7b5a935c38aa0c91998d4cbeb08b2f1c3f90889dbe7db069ab2f7a302d8c9a2c901cedf94df7cd1acb33edff4931fa9c8fb118ec2cb08fbb59504e8a1a702b8f79d72c7c968a7df21b88f1effa71488890c8c950699bb03858d01d8b371ad37cb1c93250b8f0aa709b10983038101e701a5694d372321150f0b070503011319b50101000019a1020b1a0a0e28030530020e010402020e05199d020300001997021a193111071613040304060a04010e051995020e0b090103181503181818060306080210051991020500001983029400053401e50201051a2709040f0514041a0b0b010e0518e1020d07042e042d100b1809010602050101100518df0205000018bf2f00051c01ab020d0e440b320102050206010701010e0502000018a30201000018871d00052101d3021a100b03241d04011801190908050201100517cf1600053901ab0201000017a302141409241d050229060103060706020118000550011793026b07051d11031008170118170a0906011005178d02030000178b020f210b07020b293e060201020c0517890203000016fb3400051e01e3021f1d0b010a0c02150318180306050704100502000016b702010000168d0201000015f10211010d111502302b0501090d01020e0515ed02033a00450101000100
      (by decide) ⟨705, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block15 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1307,1,true⟩],1849,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 2481 0x10e102000ec52b8b098613d1eb8d95c108f6d3cbe6ef06c5f984b1eb02fcf199a2a501e4c3f5c7e377dab7bdfd36b4df84f320d2ec9cc50af0f9b4970abbccaed509cef9fd9f03bec48fc7039aa8d4b501bfafbdc36ff3e8bd3acef9e31a99a0e10ffea19b65000e01b901bac75fe7ab2bddc51edb9b12def90c8c95069fd314000501b9018b01000801b901c501001a01b901e00102030007039501d902000ecb2b91098613d9f8c28d8f08faab92b4c106c8d2ebaf8502fe8eb0e6eb01e5a29da48d788beae29336cb99a0fd20e0a8e0cb0af5b8a0990abff598bb09d2f5fc9103bffcb2e9039bd1fedb01bffebaad70a1ffd33ae7928d5c000501dc0184edd503000d01dc0194f7e95fe7ab2befcb1edb9b12e6d70c8c9506a29d02e5b101dae51b000801dc01cb01001a01dc01d8010200001b031d011d13132e0209080504040e0000001701181d1b010a030218290402020e26000a13fb010ecf2b95098613dfac9087c308fce5c1bdcd06cab9b082c102fef795e9ef01e5e18d8ca978ace2a4f736da95b3d920e9a6b8cf0af8b7bdc50ac2e5deff09d5c8d0dd03c0f79fd5039cc2f09f01c0b38dc970c0e4b73af7a2a959000501b90189a0d103000e01b901a0d55fe7ab2bfbcf1edb9b12ebeb0c8c9506a3f914000501b901a101000801b901cf01001a01b901d301000906f501d102000ed12b97098613e285f784dd08fe82d9829306cbacd2ac9f02ffabc8abb101e680c580b778bd9e86a936e1d3bd8720ede5a4d10af9f78c9b0ac49e82a109d6f1fb8303c1b4d68b039cfba98101c0cdb79770d096e93affaab75c000501b2018bba8f03000e01b201b58b5fe7ab2c81d11edb9b12eeb50c8c9506a4e714000501b201bf01000801b201d101001a01b201d0010006049001d52b9b098613e7b9c4ff910980bd888b9f06cd9396ffdb038094adaeb501e6bfb4e8d378de95c98d36f0cfcfe320f6e2fcd50afcf6a9c70ac78ec8e509d9c4cfcf03c2afc2f7039dec9ac501c1828ab370eefbcd3b8fbad358000501af018fed8b03000e01af01ddf75fe7ab2c8dd51edb9b12f3c90e000a01af01dbfb02000601af01210ed503001a01af01cb01000506e901c902000ed72b9d09860981da9fcfe506ce86b9a9b90380c8dfeff701e6deecdce178eed1aabf36f88dd99120fba1e8d70afeb5f89d0ac8c6ec8709daedf9f503c2ecf9ad039ea4d3a701c19cb48170feadff3b97c2e156000501af019286c9089df0d907000901af0195f2ad5fe7ab2c93d71edb9b12f6930f000a0bf501dc9902000801af01d701001a01af01c801000506e301bd02000ee12ba709860987ec95a6c306d2c6e4fa8f0382cedcb7c101e7fc84a1a779c0fc91b9379dc487f72191dc84e10b85f481cb0acfe09cb109e1bccdb303c5a089bb03a0beef9101c2a0848771cba9f93bbfeba756000501ac019d85ff089eeb9d07000901ac0196d8bb5fe7ab2cb1e11edb9b1383850c8dc912000701ac01ddaf02000801ac01e101001a01ac01bc01000602df01ed2bb30986098f9ba2c1e706d7fab2f4c30385898bc0cd01e9b8d3d9fb7aa3e2d9e537cab8c08b21acd58ced0b8ef1d9cf0ad8b1effd09e9b4cb9703c890cfff03a391c3dd01c3bdfddb72a7d8a54e000901b301aa9ef308a5c4f907000901b30197d2ff5fe7ab2cd5ed1edb9b1392c10c97b512000701b301dee302000801b301ed01001a01b301ad010103000605b10110a702000ef32bb909860992f2e98fb906dad499f1dd0386a6a3859301ea96fbb6a57ad595fdfb37e0f2dc9521ba91d0f30b93b0c5d10adcdad9e309edb0ca8903c9c8f3a103a4baee8301c48cfac572d5efbb53000901ac01b0ebad08a8f1e707000a01ac0190a15fe7ab2ce7f31edb9b139a9f0c9cab11000701ac01dfbd02000801ac01f301001a01ac01a60100050a9a010ef92bbf09860996caafdd8b06ddae80eef70387c3bac9d901eaf5a392cf7b86c9a29137f7acf89f21c7ce94f90b97efb1d30ae183c3c909f1acc8fb03cb8196c303a5e498a901c4dbf7af738486d14f000901a901b7b7e708ac9ed507000901a90198cdc35fe7ab2cf9f91edb9b13a1fd0ca1a112000701a901e09702000601a901200ef903001a01a9019f01010000108b02000f8b2bd1098606e5bbb5e6c5038b9b8197ab01ed909aa7cd7c9ae38ed338badbccbd21f083e18b0ba5abf5d90aedfe80fb09fda0c5d103cfaa80a903a9e0979b01c6c8eded748ecc9352000901a901cb9d9508b6a59f07000a01a90185a95fe7ab2db08b1edb9b13b9970cb08311000801a901a501000801a9018b01001a01a9018a01020000108902000f8d2bd3098606e6aed890a3038bcfb3d8ed01edafd29bdb7cab9ef08538c299d5eb21f4c2cd8d0ba6ebc4af0aefb6a49d09fec9eff703cfe7b6df03aa98cffd01c6e397bb749dfec552000901a801cdb6d308b7b49907000901a8019a99df5fe7ab2db68d1edb9b13bbe10cb1d512000701a801e2c302000601a8011f0f8d03001901a8011088020009058601f702000f9d2be3098606edc8eade93038ef2c7e4fd01efab91bccb7daefcfb9538fe8aa0db2298b9ad9d0bb2e8b9df0afaf8bead34000601a401addc968d01c8b5e4ab759991d50d000901a401df82c308c0abe907000a01a401bd8f5fe7ab2de69d1edb9b13d0b10cbee511000801a401b301000801a4019d01001a01a401f601000501a401f502000f9f2be5098606eebc8d87f1038fa6faa6bf01efcac9b0d97dbfb8dcc73985c8aa89229cf8999f0bb4a888b50afcb0e1cf340006019801ae94ceef01c8d08df975a8c4870d0009019d01e19c8108c1bae3070009019d019bd1c55fe7ab2dec9f1edb9b13d2fb0cc0b7120007019d01e4d1020006019d011e0f9f03001a019d01f4010005019d01dd02000fb52bfb098601f2a4b0adf37ef4ca8bed39d7f3918322ceabbdb50bc4e3e9e70b8c9be5c5280006019d01d9b3f797040006019d01caf1d7d35ed797eb080008019d0110f9b4ab08cddfa108000a019d01b2975fe7ab2eaeb51edb9b13efa90e0014019d01b501001a019d01dc010200000fd702000fbb2c81098601f382d88a9d7fa5fdb08339eeadad8d22dbe881bb0bc9a2d5e90b90c4cfab2e0006019601daec9ab9040006019601cbc0d4bd5efc85a50800090196018080e508d18c8f0700090196019defb95fe7ab2ec0bb1edb9b13f7870f00120196011d0fbb03001a019601d601020000010700810fcf02000fc32c8909863a8ca5d2c522ede3b1c30bcfa190c10b96a5dcb306e0c1b98103dce1f49102a095e8ab01cca9faf55fad979d39d194ef1a99a0e11188e6dd08d5c7f703df84d7029fb681019ec1915fe7ab2ed8c31edb9b1481af0c8c9506929f02e5b101d6b770a933871ed11b0fc30a9b09b10983038101e701a5694d372321150f0b07050301130fce01020199003d0101000100
      (by decide) ⟨924, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_11Block16 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1307,1,true⟩],1733,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block15 (.nil))
      28 2022 0xdc52a8b09861ebdc7adce9712a4f7cec8c108a887e9c3ef068ca7efc2eb02e2d7f8c1a501d4e7fbc0e36fbcc6e4fd32d5daadf31eb3b69bc50a9192899709dfbaddd544000601b0019fe8f4c701e5a0fbd309000501b001b3c7c120e091d51099d9a90b000e01b0019fc754d59328dcc518b7c30b0014098b01c501001a01b301a701000607dc01cd2a9309861ecfc8dc90ef12afdeeabda908acfcc7d687068ff4f8e9e302e4a9c2c7ad01d5e5db919b6ffeb5eac532f3d2d3ab1ec5b1cbcd0a9790c3ef09e59beadd42000601b601a1dece9f01e6a8b78b09000501b601d6d4a920f3bedd10a3a2d10b000d01b6018af19f5fe7ab28f4cd09001a01b601cd01001a01b6019901010000128f02000dd32a9909861edd89df82f112b7ec9fb4f708b0d48ea3d90692cedfe6fd02e5c6da8bf301d6c482edc570afe98edb338a8cefb51ed2ee8fd30a9bcfaff109e9c4d4c34c000601b701a396f1c101e78e83d57bc09ab73bf0fdf7218280c310aab9cf19000e01b701aec15fe7ab2986d308001a01b701d301001a01b7018e010203000703b8010dd92a9f09861eeacae1f4f312bff9d4acc508b4abd4f1ab0695a8c6e49702e6e3f1d0b901d7a2aac9ef70e19cb2f133a0c78bbf1ee0aad3d90aa08e9bf309ededbea943000601dd01a4cf94e301e7f3d09f09000501dd018ba7c52190c2a910b1d0cd0b000d01dd018bebe35fe7ab2998d909001a01dd01d901001901dd01128301010000060112063e0a08570160030f02050e000000160401170110103a06140411040426000c04eb01df2aa509861ef88be4e6f512c88789a49308b8839bbefd069882ade1b102e8818994ff01d880d2a6997192cfd78733b781a7c91eede797df0aa4cd87f509f296a88f06e0c1b98103a687b88501e8d99ce97bc09ab73ca5d193219f848f10b8e7cb61000d01e2018ca9855fe7ab29aadf1edb9b0c001701df01df01001a01df01f901010000160305111a302c0403080d010c000000170804190309241008211b0d0c220007039201010700810000000df12ab709861fa0ceedbcfb12e0afa88afd08c389efa7f306a08fe2d8ff02ebd8cfe2d101da9bc9bb9772a6e9c3c933faaffbe71f969ce3f10ab289cbfb09ff90e5c10997b28ce303aab0a1eb0387e684a101b6dde9f774a4b7e362000801af0110ceacc504000d01af018de0eb54d59329e0f109000f01af010709ff010df102001a01af01db01000509ff010df72abd098612e8bcdd82cb08c6e1b5f5c506a2e9c9d69902ecf5e7a79701daf9f197c172d89ce7df3490ea97f11fa3d9a7f70ab6c8b7fd0a83b9cfa7099bae8bd503abe8c58d03898faec701b7ace6e16b9bbb9f55001a01d9019e8d54d59329f2f708001701d901f701001a01d901d10101000010501504030115130803110302010e000000030314060e0a0f066e0c01182b060e26000a09df010dfb2ac1098612edf0aafcff08c99be4fed106a4d08ea9d502eddeccaa9b01dbb8e0ffdd72f994aac3349fe6aacd1facd6fffb0ab9c7d5a90a86aa95eb099e80e0a103ace3b1f9038a80a08b01b7e1b9fd6bbaa08355001a01b201c6f954d59329fefb08001701b201fb01001a01b201cb01000502e101c902000dfd2ac3098612f0ca91fa9908cab8fcc39706a5c3b0d3b302ee92feebdd01dbd898f3eb7389d08bf534a7a4b3fb1fb195ebfd0abb87a3ff0a87e2b98d099faa8ac703ada0e8af038ab8d8ed01b7fbe3cb6bc9d2b558001901af018edbaf54d5932a84fd09001601af010dfd02001a01af01c8010006049301892acf09861380e4fbe9b508d1e889debb06aaf6fecde702f0cdadf4e901dd94e8acbf73ecb6d4a134d498ec8f1fcc8ef4890ac484fc830a90b48cd909a7a288ab03b091aef3038d8badb901b999dd9f6ca680e154001901b2018fd5f354d5932aa98909001701b2018901001a01b201b50101000011a702000e932ad90986138ea5fedbb708d7f9ffb59906afb7aa9ebd02f2d3aabcb301deb1fff18574bee1bb9b34f9cf9af51fe2c990930acbc385b10a97cdbd8309adf0dbe903b2c4bf81038fa5c9a301ba9dada56cf2fcdb5e001901b20190bc8154d5932ac79309001701b2019301001a01b201a601020000119502000e9f2ae50986139ec0e8cad308dfa98cd0bd06b4eaf898f102f58dd9c5bf01dfeecfa9d975a1c883c735a6c3d3891ffdc2989f0ad4c0ddb50aa09f90cf09b5e8d9cd03b5b585c50391f89def01bbbba6f96dcfab8739d194ef62000501af01dbfa8703000d01af0191b6c554d5932aeb9f12b6dd0c000501b2019f01000501b201b701000601b201200e9f03001a01b2019401020000000ea72aed098613a9a884bfbb08e49deae2d506b8b881bfe902f6dfa3cbc701e0ecaefa9175e3b7898f35c4bbf8c1208fbdc8a70adabf988d0aa6809dd709bb8e82e503b7aadf9d0393da80f701bca4cdb16e8cf4cf39d680915f000501b201dda2f903000d01b20192889d5fe7ab2b83a71edb9b12b8a30c8c950692e102e5b101d6c91b000801b201a701001901b201118902000501b2010eb72afd098613bef6bca98b08ee87a7878506bfd2948dd902fa82b7d7d701e2e7ee9b8176e795949f3680acc3b120b3b4a8b70ae6bc8dbd0ab1c2b7e709c5d8d59503bb9692cd03979dc78701bdf79aa16f8887df3a96c1811a99a0e10feeeee9089df0d903df84d7029fb6810193abcd5fe7ab2bb3b71edb9b12ccf30c8c950699d102e5b101d8b970a933871ed1210eb70a9b09b10983038101e701a5694d372321150f0b070503011310f3010101af00350101000100
      (by decide) ⟨866, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block17 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1307,1,true⟩],1611,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block16 (.nil))
      28 2297 0xccd299309861cafb2f3e5ef1182ebabf0a90c94a88d878b07deb0e5b38705d6a3e3fae302ca90a1e6ad01c689e18a9b67e0c591c52f94cdfcab1ca5fbcacd09b7a998ef09898a99dd08aaf580b7038383b39f02e3d1d5bd01d5b1808b69c6dfb762000501cd01bdeddd03001101cd0180d69f54d59325f3cd16defb0c000701cd019fed02000901cd01220ccd03001a01cd01ad01010000021e13071804130108281101050213000b08df010cd3299909861cbcf3f6d7f1118af8e0e7f707e288ac80d905d8fdcaf7fd02cbadb9aaf301c6e888e6c56891f8b5db2fab8898b51cb3b88ed309bbe884f1098db383c308aef0ffa90384bbd6c102e4faffe301d696ccd569f980a95b000501b801ccafc303001201b80193c154d5932685d316e9e50b000801b801b301000b01b801d301001a01b8019d01010000149902000cd5299b09861cc1b4a2a8c7118dd2c7e59107e3a5c3c59f05d9f0eda1db02cbe1ebecb501c787c0dad368a2b4978d2fb2c6a1e31cb7f6fad509bda7d3c7098eeba6e508b09aa9cf0384f98cf702e5b3b8c501d6b8bbc36a89e0cf64000501b501d19ae503001201b501a7f754d593268bd516edb30b000701b501a1f502000b01b501d501001a01b501980100050ec5010cdb29a109861ccef5a59ac91195dffcdcdf07e6fd8a92f105dccad49ef502ccff83b0fb01c7e5e8b6fd68d3e7bba32fc980bded1cc5b3bedb09c1e6bfc909939490cb08b496a8c10386b1b09902e6dce2eb01d79e888d6abc81c15b000501b501dfdccb03001101b50181e59954d593269ddb16f89d0c000701b501a3bb02000b01b501db01001901b501148901010000000ce529ab09861ce5b6ffadf711a3a0ffcee107ed8effe9cf05e18affefcb02cf84fff8c501c982fffbc369a692a29d2feeb6ecd31cdbeddae509c9a4c8f7099aadc0f508bae4fbff0388e4c0a702e8f6fed501d8c7b2b36b8fe2ff39d194ef1ef7f4f56a001101b80182cba754d59326bbe5178aa30c000701b801a68502000b01b801e501001a01b801f10101000013c302000cf929bf09861d92bab3d4d311bea385b2e507f9b2eb978b05ea8bd790f702d390f987d901cbbdaf84cf6acae7f09130b9a3ca9f1d88e292f909d8a0dbd309a8e0a1c908c882a2fb038dcae0c302edabb6a901db9a86ff6cb7a5fb64000501b801a8a5c903001201b80197c354d59326f7f917aeaf0b000701b801ab9902000b01b801f901001a01b801c20102000013b502000cff29c509861d9ffbb6c6d511c6b0baaab307fd8ab1e4dd05ece5be8e9102d4ae90cc9f01cc9bd6e0f96afc9b94a730cfdde6a91d969ed6ff09dcdfc7d509ad898baf08cbfea1ed038f8383e502eed4e0cf01dbffd3c96ce9c6ed64000501cd01b6e7af03001201cd01d4e554d5932789ff17b9990b000701cd01acdf02000a01cd010cff02001a01cd01b40102000074022c180613040921070c0903010e14000a0bbd010d8329c909861da8fc8de88111cbe488a4e707ffc4e0ede905eecc82e1cd02d596f5cfa301ccdac6c9956b9d92d78b30ded9f9851d9f9caf8309dfdee58109aff9d1f308ced0f6b9038ffdf0d102efc5d29301dcc3b1a56d8b87b95b000501b901c0bdf303001101b90184fdd154d59327968317c0b50c000701b901ade302000b01b9018301001a01b901ab0101000001070081000d8529cb09861dadbcb9b8d711cebdefa2810880e1f8b2af05efbfa58bab02d5cba890e501ccf9febda36badceb8bd30e69882b31da3db9b8509e19eb3d709b1b1f59508cffaa0df0390bba78702effe8af501dce5a0936d9be7df39d194ef1fc5a9950fdbfa8771000d01b80185928754d593279c8517c4830c000701b801aea502000b01b8018501001901b80113a7020005079501f502000d9d29e309861de3c0c580df11eef3c380b9088fc092e8f705faa6c1809302dac086a2fd01cff39daecb6cf39bc99531c080f2db1dd9cdab9d09f399e3df09c2d59cad08dfea9ca703969cb48f02f5a3b48d01dffbd2bb6ee4eba73a8487b91fffb0ad0fe9eae16a000e01b301878f54d59327e49d17efab0b000701b301b4bd02000901b301210d9d03001a01b301f401000501b301ed02000da129e709861decc19ca28b11f4a790faed0891fac1f28305fc8d85d3cf02dba8eba68101d0b28d96e76d94938bf931cefd85b71de2cb83a109f699818b09c5c5e2f146000701b30197a0fb01e0bfb0976f86abf33a95cded208986f10feecfb518000e01b301affb54d59327f0a117f6c70b000701b301b5c102000b01b301a101001a01b301ec0102000012e902000da329e909861df181c7f2e111f780f7f887089397d9b6c905fd80a7fdad02dbdd9de7c301d0d1c58af56da4ceedab31d6bb8ee51de789efa309f7d8cfe109c6fe86934c000601c70197d4d7b101e0e19f856f978c993a9eb187208df2930ff181df19000d01c70187c4b154d59327f6a317fa950c000701c701b68302000b01c701a301001a01c701e80102000017060e1a1b02033c020603020c120007049b0112d502000dad29f309861e87c3a2868f1284c1faea890899a9cf8da70681c0d3ce8302dde39aaf8d01d1eedccfbb6df6f9d4a531fbf1bdcb1dfdc48bad09ff96d98f09ce97b6bd47000601b0019a87e7bf01e28ac9ab6feaedd73acaa18920a68abd0ffcfdb119000d01b00188aabf54d5932894ad188c9b0c000601b00103b8cd03000b01b001ad01001a01b001d401000502e3010db929ff09861ea2c5a7ea931294dce4d9a508a0d8dca8cb0686f4a1c8b702e09dc9b89901d3abac888f6ed9e09cd132a8e5f5df1e98bd93b90a8894b19309d6e98a8943000601b3019cf8ae8301e3d5e2bf7bc09ab73afef4a520c38e89108babad19000e01b301a58354d59328b8b918a1ef0b001401b301b901001a01b301bd0101000012bb02000dbb2a8109861ea785d3bae91297b6cbd6bf08a1f5f3ed910687e7c3f29502e0d1fbf9db01d3cae3fc9d6eea9bfe8332b0a3ff8d1e9cfbffbb0a89d3ffe909d8a1adab06e0c1b981039db5e4b901e3f7d1ad7bc09ab73b87d7bf20c7f9ab108dddd7089df0d903df84d7029fb6810189b9b954d59328bebb18a5bd0c8c9506929f02e5b101d6b770a933871ed1200dbb0a9b09b10983038101e701a5694d372321150f0b070503011312ba010201b600370101000100
      (by decide) ⟨805, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block18 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1307,1,true⟩],1551,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block17 (.nil))
      24 1813 0x15db02000c9128d709861ba8a8d6f1db10b1e59ac49d0bdab680d5a707b9c5a3aad305bba1de96df02bdecb6b8f101bedad3eef763f2c4a7e92db487e3c71b9f9ea291098ab4e0db08ddf1f7e14d000601b901f4d0d2cb04000601b9019fd9b5d74ecbe2a32995b3bd14a9d1a70ad2e1b914000501b901d5c2c37bf1cb71ebc124bf911edb9b15f2d712000701b901a8d302000601b901d51ed1220c9106001a01b901da01000609c4019728dd09861bb5e9d9e3dd10b9f2cfbbeb0be09b81f3f107bd9ce9f8a505bdfbc593f902bf89cdfdb701bfb8fbcba164a3f7cbff2dcac1ffd11bacdae697098ef3ccdd08e29ae1c748000601bc01f688f5ed04000601bc0193a893e34ae897c92280e7e714b3d7f109e989ed14000501bc01d6ebb57caeed72a3e724d1971edb9b15fdc112000701bc01aaa502000501bc013cf31ed1220c9707001a01bc01c701000509c501af02000c9f28e509861bc7eb88a6b510c4d9ebb0d30be7f783c7a907c291c88abd05c1c8cebaf102c0db9883bf01c0b6db9bd964e5e6d1c72de8baa5891bbed6969f0994f287b508e7fbeecf4c000601bc01f7fecfc504000701bc0188f58b4b99a9c1229792ef14c18ba909efc3c513000501bc01d8cccd7d80c56ebbdd24e99f1edb9b168bf912000701bc01acbd02000601bc019b1ed1220c9f06001a01bc01ae0102000015a302000ca328e909861bd0ebdfc7e110ca8db9ab870bebe584b18507c4cbf793c905c3af938ead02c1c3fd86c301c0f5cb83f56586de94ab2df7b6b7e51bc7d3eea30997f1a4e108eaecb59352000601e301f8f9bcb102a095e8ab0194b9a5df4bb1f2bd22a2a8b314c7e58509f2e0b11e000501e201d9bd997da9b16edfe924f5a31edb9b16939512000701e201adc902000601e201af1ed1220ca306001a01e201a2010200001b021908101811010303331004120005120115070206290118100403012f18020e000c08a801ab28f109861be2ed8e8ab910d4f4d59fef0bf3c18684bd07c9c0d5a5e105c6fc9cb5a502c395c78ccb01c1f3aad4ad65c8cd99f32e95aedd9d1bd9cf9eab099defdfb908f0cdc29b48000601f401faef968901e3a98d9f09000501f401d0b6bf22b8d3bb12fed4d709f99a890f000501f401db9eb17dfb896fa881258dab1edb9b16a1cd12000701f401afe102000601f401d71ed1220cab06001901f401158b010100001a400c1205190f10090305010c0000000203090324185414070c2d03120424000806c801260e060c0c17011814040e0b0c0d000b04e101af28f509861bebede5abe510daa8a39aa30bf7af86ee9907cbfb84aeed05c8e2e188e102c3feac8fcf01c2b29abcc965e9c4dcd72ea4aaeff91be2ccf6af09a0eefce508f3be88df06e0c1b98102fbea82f501e3f2e8937bc09ab745e780b322c3e8ff1384e8eb09fcb6f5059ed3ad02dc8efd7ea3f56fcc8d2599af1edb9b16a8e90182000701bd01b0ed02000501bd013deb1ed1220caf07001a01bd01ff0101000014d902000cbd298309861c8bb096e0bf10ed9cf486d90c84f089e09b07d4c7a98ed705cf89d1acf302c6ed8dda9d01c48ea1e9ab66dce786b52ed8ddb1bb1c8284eabd09abaca3bf08fdc7ffcd08a0aaae8702ff97ffef02e08e8fad01d3a2899b68c0dd876a000501ba0181a4a703001101ba01b2ef54d59325c3bd16c28b0b000701ba01b4d702000601ba01b11ed1220cbd06001a01ba01d801020000000cc1298709861c94b0ee81eb10f2d0c2818d0c88de8ac9f707d781d897e305d0f09680af02c7d5f2dda101c4cd91d1c766fddec9992ee7d9c4971c8b82c2c109aeabc0eb0980b8c69108a2fd82d3038092ecdb02e0ff80f101d3e5e6f768e29dd367000501ec018bc5f303001001ec017fdbdb54d59325cfc116c9a70c000701ed01b5e302000501ed013ec51ed1220cc107001a01ed01cd01010000150801061217010612082818020307070301010114000000201903170a0f10070415100602150301102e000b01d301c7298d09861ca1f1f0f3ed10faddf6f8db0c8ec38be8c107dad99ee5b505d3c9fcfdc902c8f38aa1e701c5abb9adf167af91edaf2efe93e0a11c98bf86c709b2eaaced0984e1aff708a6f981c50381cb8ffd02e2a8ab9701d4cbb3c16994bec560000501d3019af8a503001201d30198fd54d59325e1c716d4910b000801d301b501000b01d301c701001a01d301bd0101000011180f1a020612151b24020505010e14000a01c2010cc9298f09861ca6b29cc4c310fdb7ddf5f50c90ba8c9daf07dbf6b6a9fb05d4bd9fa7a702c9a7bce3a901c5caf1a1ff67bfcdcee12f85d1e9cf1c9cfdf2c909b4a9fbc3098699d39908a8a2abeb038288c6b302e2e0e3f901d4eda2af69a59eeb39d194ef20a0898b0fdbfa87089df0d903df84d7029fb6810180adb354d59325e7c916d7df0c8c9506929f03b7fb01d6b770a933871ed1220cc90a9b09b10983038101e701a5694d372321150f0b070503011314b7010101b800270101000100
      (by decide) ⟨775, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block19 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1307,1,true⟩],1487,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block18 (.nil))
      21 1951 0x150b1c1719150313021b020c0402010201011213000a0389010601e3011a93ddb78bc50fd8d1d4a0c30b9adef384f90791829ad4cd059dc5f1b5c103de9fd181d302b0abb3c6ef029ef9b0cde501b6cd9ef7a90182b7968c8b3c000501a7013cef8aa7e305001401a20107d7c997dd05000505e6010a0198010509bf0142019301290bcf03001a02fa01c901000502fa01bb98a5a2cf0bcf289509865fd39099f72bbd87aed91a8b84b5cf08d981bcc508aeb0ebff02e4e5ced502c7eddd9f01d689e2b333000501e701c992d320b7e49f11f1858b09af82d504d18ea902c780dd76cfd56d809f22f8cf1edb9b14fbc926000701e70196cd02000601e7018b1ed11b0bcf06001a02f501e4010300001a3702220c0201171b0c07010212000c0dcb010601d4011a989de2dc9b0fdbabbb9ddd0b9cd5f3b9e707929fb29993059eb993df9f03def1fbe8cd02b0dfe688b1029faae3f1fb01b6ecd6ebb70182cdd0a8955fe3cbfba93cf9c7cebd460060018e01260bd103001a02e701c1010be7024ec8d9a894d10bd1289709862bc4c5b8871a8fc3a1d108dac18b9b08afe98fa102e5a3858b02c8a6968101d6aecfed34000501d901d4b7cd20bdaf8111f48f9509b0d18b04d1f4b702c7b98376e48b6d938122fed11edb9b14ff9726000701d901979302000601d901951ed11a0bd106001901d9010be001030000000bd5289b09861aa19eb9fdc70fe0df8998910ba0c3f4a3c30794d9e1a29f05a09fd8b2db03e096d1b6c102b1c8cb8bb502a08dcabaa701b7abc6d3d30182fac4e0a96084c3be8d3d8ec29bf12bd3c1cae31a98c0f9d508ddc0a8c708b2d9d5e507dbc596cf6c000603de01e69df1f702c99787c501d6f8aae17bc09ab741eb81c120c8c4c511faa3a909b3edf704d3c0d302c8a9cf778cf76db8c5238ad51edb9b1586b3390007029101989f020006029101a91ed1280bd506001a029101b1010bdb020200000105030525060e080260182d030c01070401120000000d01010301300507090301870910212d000803d2010f201101100a6018161c16010c0d000b03be01db28a109861aaedfbcefc90fe8ecbe8fdf0ba6a8f5c28d0798b1a7eff105a2f9bfaff503e28dd1ebaf02b2e5e2cffb02a1a1e4a6e901b889eeaffd0183bdf3b4c760b5f6e2a32be9fbe6ed1aa5fdbddb08e1ff94c908b782bfcb02e7d6959902cac0b1eb01d7e6f38f018dd2b9f747f7d18520d9a4eb13cf968d0aa3b0937e000501c901c9d2c177ca996df0eb239cdb1edb9b15919d12000701c90199f102000501c9013ac71ed1250bdb07001901c90117990101000001070081000be728ad09861ac9e1c2d3cd0ff987a7fefb0bb1f2f7ffa1079fe0b58b9505a8ad8daaa903e5fbd2d58b02b5a091d98702a3ca97ffed01b9c6bde8d16198ddaacf2c96f09f811ac0f6c5e708eafceccd08bfd4939760000601e901eac6dbdd04000601e9018ee3cbf348c1abf920fae5b713e3a3a10aadf3ff14000501e901cca4a578c4dd6ee1b723c0e71edb9b15a6f112000701e9019d9502000601e901831ed1240be706001a01e901eb010100001a073201051c0c190215030d0b12000505a301160302131c010626040c0c1714060e0f000b01ed01f328b909861ae4e3c8b7d11089a291ee970bbdbcfabcb507a78fc2a6b905ade0dba4dd03e9e9d3bee702b7dac0e29301bb838da1a561fbc3f2fb2cc3e4d7951adbefcdf308f3fac4d108c8a5e6e34e000601ed01edb7a2a104000601ed018ff4ddef498b86ed219ca68313f7b0b50ab8b7eb14000501ed01cef68979bfa16fd28323e4f31edb9b15bcc512000701ed01a0b902000601ed01bf1ed1230bf306001a01ed01bf010100001002120e02140b072919180d0207010210000000120105011a1719080c030109092a0706102a000a03a4010bfb28c109861af6e4f6faa9109489ade2ff0bc598fc8fed07ac84a0b8d105b1ade4cbd503ecb2fedacf02b9ac8ae89b01bc80ecf1dd62bdb2f8c32ce1dcfccd1aedeafdfb08f9f8ffa908ce86f3eb4f000601b901efacfbf904000601b90190d5bf9749bc98e521b2d18b1484e3ed0abfbab314000501b901d0d7a17a90f9709d8b23fcfb1edb9b15cafd12000701b901a2d102000501b9013be71ed1230bfb07001901b90116a3020005039e010c8728cd09861b91e6fcdead10a4a497d29b0bd0e2fecd8107b3b3add3f505b6e1b2c68902bbe6b9f1a701bdbdbcaab163a099c0ef2d8ed1b4e11b88e486870982f6d7ad08d6d8c7b749000601e501f29dc2bd04000601e5019ed5e5d104000901e50198f1810ac9fe9f07000501e501d3a9857b8bbd718dd724a1871edb9b15e0d112000701e501a5f502000601e501a31ed1220c8706001a01e501fb0101000006010c090201305a0b1102060829050d100000000705184107183a0e4b060f1503010e28000a01c0010c8d28d309861b9fa7ffd0af10acb1ccc9e90bd6c7ffebcb07b78af4a1c705b9bb99c3a302bd83d1b5ed01be9be486db63d1cce5852da58bd0eb1b96a0ca8d0987b5c3af08db81b19d06e0c1b98102f3d5e5df02a095e8ab019fa4e2bb4ecbe2a32995b3bd14a2f7cb0acfa095059ed3ad02d4d1f77bc8df71c5fd24b38d1edb9b15ebbb0c8c9506929f03a7c701d6b770a93cc11ed1220c8d0a9b09b10983038101e701a5694d372321150f0b070503011315e7010101b600210101000100
      (by decide) ⟨743, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block20 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1307,1,true⟩],1429,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block19 (.nil))
      22 2809 0x19d9020004000601d301199193c5e8870f8aa5a9f1d10ae2e3e7888306edb3f090df18000601bb0103cbcbf7d88106000601b5010293e0e1b4e706000601af017dabfddde905000501aa013abf98c5b105006001a501260b9503001a039701d8010cf9024bb3bad1b8950b9527db09860583b78dfb9b02a4bbfadaf501afbdc9d0935bf5cb91cd29e3ff9fa31988e5f99508adccd3870884d0eda502d6f0a4b702bb88ef8501cddcfca14b000501f20181e3811f95ec851197e0e90980a0b704b9fd9302baa08f71ffb768e08521ca951edb9b1492f326000701f20186df02000601f201e91ed11e0b9506001a039701ec01040000100a1f0316022f010f210c020601010315000b09c1010601dd01199a949d89b30f8fd8f7ec850ae6d1e7f1df06efee9f99eb18000601c50103ccf0cda5f506000601bf010294c3c7fd9306000601b9017dd8f295fd05000501b4013ad49392e505001401af0107b3eda1db0500050380014c01a501280b9903001a03ad01c3010ce5024bcebcd79c990b9927df098605859dd2ced702a5a4dfddf901affcb9b8af5c96c2d4b129f2fbb1ff1991e3d19908b0cbf0b30887c1b3e902d7eb91a302bbf9e0c901cea6d7954b000503ad0198acf51fa181c9119df4fd0983bda304bbc9af02bb90db72a8a36985c921d6991edb9b149a8f26000702880187eb02000502880137fd1ed11e0b9907001a03ad01e10103000019a50200090006028a0119a7d59ffbb50f97e6ace3d30aecb6e990a906f3c5e5e7bd18000601f20103cee7cddae306000601ec010295d7e1e9d506000601e6017e9ca0ea9b05000501e1013af3cb86f305001401dc0107b7e9a0cd05000503aa010a01d201050cc3010501cd0101beaed3a90500060cc30193fcf1f90187fce08b7bc09ab75e95a5cd56c3e0874ecbe2a345878ac13fba9be339d194ef25003501a5013201001b01a50119a4010cd3024bf6ffdff29f0b9f27e509860587f7b9cbf102a6c1f7a2bf01b0dae194d95cc7f5f8c72a89b5ce89199fa0959f08b58adcb5088bea9dcf02d9a3b4c502bda38aef01cf959fc34c000501d801ba9be31fb1e1ef11a7939b0988a8c504bdfbd902bcb9cd72e5c569bdef21e89f1edb9b14a4f926000701d80189bd02000601d8019b1ed11e0b9f06001a02fd01d201000515f0010601dd0119b9d6cebe8d0fa2cdc8d8bb0af492eae3e106f8bac3f9d518000601c50103d1b0f8f6cb06000601bf0102979daefaad06000601b9017ef689dac305000501b4013b9dc0a1db05001401af0107bd8ec9e50500050999014c01a501280ba703001a038d01fd010cc1024cad83ebbaa70ba727ed0986058bc4c2f2e902a893c1a8c701b1d8c0e5915d89e4fe8f2aa7adf3c119b19bc5a708bb89978d0891cbaad702db998e9d02bf84edf701d0a8d5ab4b000501e801e7afcb1fc88cf711b3bbc3098ee29d04c1949102be9ae573b79d6a88f72280a71edb9b14b3b126000701e8018bd502000601e801c31ed11e0ba706001a038d01be010300000e040402120204180f180918181404011016000a12e0010601d30119c2d7a5dfb90fa88196d2ef0af880ebcdbd06faf4f382e118000601bb0103d2d5cec4bf06000601b50102988095c2d906000601af017fa2fe92d705000501aa013bb2baef8f05006001a501260bab03001a038c01e9010005038c01c885f19eab0bab27f10986058dab87c6a502a8fca6abcb01b297b0cdad5daadcc0f32ab6aa869d19ba999dab08be88b4b90894bbf19b02dc93fb8902bff5dfbb01d0f2b09f7bc09ab73ffdf9bf1fd3a2bb11b9cfd70991ff8904c2e0ad02bf8bb173e0896aaebb228cab1edb9b14bacd70000701e7018ce102000601e701d71ed11e0bab06001a038c01b40103000002021a0e0a08101608290103090d0e14000806ab01e1020003000601d30119c797d1b08f0faadafdd0890af9f7ec82ab06fc928ac7a718000601bb0103d3a7f9abb906000601b5010298b1c8e6ef06000601af017fb9b8aee105000501aa013bbcf895e905006001a501260bad03001a039d01e0010cbd024cd5c6f490ad0bad27f30986058e9ea9f08302a9b0d8ed8d01b2b6e8c1bb5dbb98a2a52abde88fcb19bed889ad08bfc8838f0895f494bd02dcd1b1bf02c0ae989d01d1979dd94b0005039d01899eb91fd8ed9d11bcd9e10993cdbf04c3c6bb02bfc3d773f4bf6ac19d2292ad1edb9b14be9b26000701f8018da702000601f801e11ed11e0bad06001a039d01b00104000018c5020009000601fa0119d4d8d4a2910fb2e8b2c7d70affdceda0f506ffe9d194f918000601e20103d59ef9e0a706000601dc010299c5e2d3b106000601d6017ffce782ff05000501d1013bdcb089f705001401cc0107c586c7c905000503b6010a01c2010503b6010501bd0101c181a7f505000603b601968492850189eed308000506cc015fbce8c904003901a5012e0bb303001a03b201c4010ca3024cfe89fce6b30bb327f909860590f890ed9d02aacdf0b1d301b395909de55deccbc6bb2ad4a2abd519cc94cdb308c486ef91089a9cfea302de89d4e102c1d7c2c301d285e6874b0005028d01ab8da71fe9cdc311c5f7ff0998b8e104c5f8e502c0ecc974b1e16af9c322a4b31edb9b14c985260007028d018ef9020005028d0138ff1ed11e0bb307001a03bd01a2010400000305021107182f01120b131404010e14000906ba01188f020004000602880119efdada86950fc3839cb6f30b8ba6efde89078798deb09d0596abdee7d103d98cfaca8324000601e401029bee96acb506000601de01018183c4abbb06000501d8013c9b9ff29305001401d30107ccfec5ad05000503a5010a01c9010503a5010501c40101c2ccc18901acf3becd0197a28bd9018affe5ab14003d01b0012d01001b01b001188e010904112b040401010119050101030505030112054dcf908e92bf0bbf2885098602ad889fbadf01b4d1dfd6b95ecfb28ee72b8196e3e919e78dd5bf08cd84c79508a2eed1ef02e0fa9ba502c4aa978f01d3e2f6e37bc09ab740eeeb83208b8e8f11d8b4bb09a28fa504caddb902c3bead75aca56bea8f22c8bf1edb9b14ded90182000701e601929d02000601e601bb1ed11d0bbf06001901e6010c870104000017e302000a000601e8011a869cb499c30fd0c49fa8f50b94f9f1e6af078daad486fb059aec8ab8a703dca8d0cce502af8e9c82a9029de596e1a330000601b8010181f3e7b7ed06000501b2013ccfd2b3d505001401ad0107d3cd98eb06e0c1b9810a000a01a30102a095e8ab050005019e0101c3f5ebaf05003d0199012a0bc903001a038101e201000503810192d59cccc90bc9288f098601b5eef79aff5fa1dcf5e12ba6cd92cf19fdc7f1c908d4c2d0c308aa88829902e3adabb302c6c4b2f901d59b9a8539000501e801a7a3e520a783f911e7e6ed09aa97b304cedbff02c5d7eb7692b36cc7f922e6c91edb9b14f0df26000701e80194fb02000601e801ed1ed11c0bc906001a038101f10104000006100c150c0610064a0e0a010c12000902f20117db020004000601d4011a8adcdfea990fd39e86a68f0b96f0f29b9d078ec7ebcbc1059bdface28503dcfafbb3df02afc2cec3eb029e96ca85b930000601a40101828aa1d3f7060005019e013cda8fdaaf0500600199012601001b01990117da010bf3024ea0969fbecb0bcb2891098601b68eaf8f8d5fb298d7932bae8b9bfd1a8286ddcb08d6829f9908abc0a5bb02e3eae1e902c6fcebdb01d5c087bf7bc09ab741b2c8df20accedb11eaf0f709abe5e904cfc28d02c6909176a6e96cdadb22eccb1edb9b14f4ad0c8c9506929f0395c101d6b770a939f71ed11c0bcb0a9b09b10983038101e701a5694d372321150f0b07050301130bed0104019d00250101000100
      (by decide) ⟨714, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block21 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1307,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block20 (.nil))
      19 2200 0x1c17020113392c020b0c0a0000001107080103482a050103240702010e1d00072e01201813092d010119100602070502080310000616016e0815011a06291605180c04040301011011000e17c5010601d3011885c8fda39d06000601cd010aa6fadaa1b106000c01c70103b7d3c8e0bb06000601c1010287e5abd3bd06000601bb0177f3f0f7b305000501b60137faac95cb05006001b101260ad703001a039c01d7010eb7024890daf7e9d70ad7279d09860eb6c5b1c8ab06c7ab96c3e504e7c1e5edb90297e3dcebf701a7ef84c0e157f78ec6bf27fbfafd9117fdc9e4d707ff98cc9d07d880a88702c8808dad02adb38fa701c4e6bb9b57000501eb01a3e9bb1de8dea710b8a8b308cea1ad04a19fe102accef56d86ad649aa7208fd71edb9b13a38126000701eb01f5e502000601eb01b31c93200ad706001a039c01ab0103000005180203260a13040117110206020c0b15000a0de6011cad020004000601d30118938a80959f06000601cd010aacdfdbbffb06000c01c70103b9cac995a906000601c1010288f9c5bfff06000601bb0178b79fcbd105000501b6013899e489d905006001b1012601001b01b1011cac010e9f0248b99e80bfdd0add27a309860ebed2e6bff906cb82dd91b704ea9bccead3029980f4b0bd01a8cdac9d8b58a8c1ead52892b5999b188b86a8dd0883d7b89f07dca991ed02c9b8b0cf02aedcb9cd01c5d583c958000503ba01c5d8a91df9becd10c1c6d108d38ccf04a3d28b02adf7e76dc3cf64d2cd20a1dd1edb9b13adeb26000701fc01f7b701d6b7679b35d11c93200add0e001901fc010e96010400001bf702000a0006028b0118a58baed7f70600060285010ab4bbdd93b306000c01ff0103bc93f4b19106000601f901028abf92d0d706000601f301799188bbf905000501ee0138c3d9a4c105001401e9010791bad5ff05000503eb010a01df010506ee010501da0101b6d8c4b305000606ee018e81bba30182bf9ec97bc09ab75aafbcff5385aadd15003901be012f0ae503001a03ca01f601090407080a2902031d07090201010e0548efa28c87e50ae527ab09860ec9ba82b4e106cff7bba3cf04ede8d691cb029ad2beb6c501a9cb8bedc358eab0f09d28b0adbed3189d81d8e50889d5f2f707e28a9ef502cbae8aa702b0be9cd501c6e8b9b17bc09ab73cf2ec911e8fe9d510cdeef908d9c6a704a6eac302afd8ff6e95a7659dd520b9e51edb9b13bca3018f0007028c01f9cf020005028c0135f91c93200ae507001a03b701fb010400000f040101021a1719181201021b0216011500060790011401010202181503301601011813020102011213000c0dba010601dd0118cdceb7adfd0ee1e2a19bcb0ac5eae0ef9112000c01cb0103c1f8f5cfdb06000601c501028dfbe0969d06000601bf017adb94b8d305000501ba0139a28180eb05001401b501079daed2d50500050383014c01ab012801001b01ab011b83010dc50249e8eba689f70af727bd098606dafe8f8cc504f5f68b8999029eaa85849701abe68382c159fecadcdf28f3dc92f118c5b7a4f7089792b6fd07ef84dca702cfd6f48d02b4ba9bc701c9b492bb7bc09ab73dd8b8db1ec28ac710e9c9d308e8888d04ae81c102b3d3d56fcd8d66c6c720eff71edb9b13dce17d000602a10102fec503000502a10136d31c931f0af707001a03d901c10100050aae010602b30118e49091c1ab0eefa3a48dcd0acfbde2f7b712000c02a10103c594cbd2bd060006029b01028ff2e0cb8b0600060295017bcbb7c58505000502900139d6b3c2ad050014028b0107a3fda69305000503f6010a02810102a095e8ab05000501fc0101bab2d4b701acf3becd0190f281e7018591f3957bc09ab75c9a819354dcec994ecbe2a343cee79f3e90f1bd39d194ef30a680cd2cb0d1872995b33b000501c8011cfd99fb1c9ef9b31ad0b0d11a99a0e110003101b8013901001b01b8011ac7010402020101011020090e071101110e054aacb0b4c4810b8127c7098606e19084e3a304fab6b6d9ef02a0b081cbe101ad839ac7875ad0f5c3d9299992c1d718dbf1c181089ed0c0ab07f69e8cd102d28a849b02b6d4b7b101caecb5dd5f000501f50190f1bd1ede80b110f8fc8508f0909b04b2808702b5ed9370b39b67a4b1218e811edb9b13eee726000701f50181a302000601f501851c931f0b8106001901f5010da3010300000e08150401151a14041006031a1401021017000903c80119f9020004000601dd011983d2c2f6850f8297f4fa830adcfee5e9b912000c01cb0103c9d4f7a39306000601c5010292ccc7c8a506000601bf017ce8cf89cb05000501ba013a9fe0d1a305001401b50107ad9ece9d06e0c1b9810a004c01ab01280b8f03001a03bb01f8010cff024b8af7c8e28f0b8f27d5098606e9dca9c38d0580dda6fe8102a39ee396af01aedfa1f3e95bc497edb729cdc5839918fba9b58f08a98de7850880a883bf02d5b8819502b9dfc4df01cceeb3f3510005029001dff4931f858bdf118ec2cb08fbb59504b7cae902b8f79d71c29568a7df21b88f1edb9b148889260007029001858d020006029001cb1c931f0b8f06001a03b501fc010400001a0a18061101171006033d0108030e00000024183c05020513140c1203010c2400071a0105270d0f08600b0b020218180203070a02011213000a02fa010601d301198cd39a97b10f87cbc2f4b70ae0ece6d39506ec96d8cc9918000601bb0103caf9ccf18706000601b5010293afae90d106000601af017d95c3c1df05000501aa013ab4db9ed705006001a5012601001b01a50119e3010cf9024ba5f9cec6930b9327d909860582c3ebd1bd02a487c899b301af9e91dc855be58fb09b29dcc195f51984a78d9308ac8d84b1088398ca8302d6b2ee8102bad0b6a301cdb88ee77bc09ab73ef6be871f90a1a31194d6df08fed28104b9978502b9e7e971eb8168cda321c4931edb9b148fa50c8c9506929f03869901d6b770a937df1ed11e0b930a9b09b10983038101e701a5694d372321150f0b07050301130cf1010301a9001d0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block22 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1307,2,true⟩],1831,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 239 0x11010006019901f50100050601e30100055601db02110701170112062905010117010f0b0d0802120510d91800053301d50214041c0b0606011811071707120d08010102120502000010d3021a13011510010e11041a190314020e0510d12e00053101cf0100050601cb0100050601bf0100050601b10100051f01a90202030418172a0403210a031604010e0510a70203000010a11a000506018d02010000108b0700051f01f9020207040c1f0118160101090337060e050ff7020300000ff71a00050601df0100050601d9020100000fd10202070f0923200301010c1a0901190e050fcf02031c00430101000100
      (by decide) ⟨915, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block23 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1307,2,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block22 (.nil))
      35 261 0x12f902200427090a0e1103041c130116030e0512f71500051f01f10100053801ed02161b1731270601120103010101020e0512eb1400051901d90201182404170416071502010d0b010e0512d50203000012c11a00050601bd0100050601ab01000506019d01000506019102010000128702390f13052f0118160202050a020101020101120512850203000011fd020508071f11018a0204120525010b013400064501df021d02011408261b1e250702040c0511dd0204060710272e02181502010d03050202100504000011d52a00051c01cf020107040230017809160c042609030e0502000011cb1700050601b90100050601a902010000119702010900450101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_11Block24 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1307,2,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block23 (.nil))
      36 261 0x15df0200050601cd0100050601b30100050601a702010000158f020a07200e0a0c371c0e0605010c05020000158302131001300c0c17110106011a16010e051581020e033102030118170a03240607060501100504000014dd4600050601d10100053501c102090a030218100730010f09180d050601100502000014bb021b010c2305290201131d03160c0514b92a00052101b10100052101a102150706180208102f082b0a06040101011005149f02030000149d02010000148d2200050601f50100050601c50100050601b90201000013af02120547060f06032e020216010c0513ad0203000013ab021c1b030e1005171c020a0c010c0513a902033100450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block25 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1307,2,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block24 (.nil))
      35 363 0x19c90204052b0301020c054f210d0218080e020217120519c70203000019ab0201000019832500053b01ef0210040a021c3029060108120a02090101100518ed1600051a01e702020211010615050d090190161602030e0518e10203000018c90201000018930217160b34111c031802060d0201010e0518913400052101e90100055301df021a0404020e0a0a0e0c1d0407141a1007100517dd1600051901cf02090f0104080c47142a01030105020e0517cb1400051901c70275010208091e18011731050903080e0517c30203000017b702010000179f021604141c081b0d210f05070d0c05179b02030604301804141615070b0104070e0504000016f10207021c070c0118180a0e170111050102100516ef0203000016c5020f080a2719110402181b070409030e0502000016a90205080718430401025e1818270807050e018900051e0115ff0201000015ed02060b1b04180c2103111a0508050209011005021c00450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block26 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1307,2,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block25 (.nil))
      24 1287 0x1fef02000aa726ed098601eca2d7e0ba9d4ee0f2cae8df4bdee496dbad45ccc2b2b9a7199fcc87c98f1799c0e6938d0f92fab7df8906f1ac8288a704d1f3ae83e902a5e480d88d01a1fcc6de9154ebf4a58f29fc808ccb1791e5c4a708b2b39c8f07dba1ec8d02bcbdf39d6b000601d101bdf1f8ab56a893e53a94f2cb1ce2dbf70feeb6c308a7c79d048e8d9102a287e5699c9d60d7f71effa71edb9b12ccb108b9ff05d2bd02e8d538000601d101c31c93260aa706001a01d101ee01020000000aa926ef098601ecd0c5b9b2d34ef0979390f14bedbde6e7c345da83b5aba919a4bfa2a2c1179e8191e3e30f95f2e1aea706f2d789aca904d2e6d0adc702a69d838ee301a29bfed29f54fcb086c12a8492ddc51796a4b0a908b483dfc107dce1bae302bcfba9d36d000601d101be96e5e556b8f48b3aa097c51ce8a6d90ff1c0cd08a995d3048ef39f02a2c08b69b0d360ead91f85a91edb9b12cfff08bbd105d2bd02e99b38000601d101cd1c93260aa906001a01d101db01000601d101af26f5098601edda8ec49bf54f9e84ec89a74c99cad78c854682c6be81af19b398f2aed717abc294d5e50f9edbde9c8106f6d89f98af04d5c0b7aae102a7c88ab2e501a2faa6aec955ade3aad72a9ccad0b317a3e0f4af08b8f5a9d707e1a0a6e502beb3ccf566000601cb01bf85ae937db28ddb3edca2c51cf986ff118dc3cd08ae80f50491a5c902a3e8fd69edf561a2ff1f97af1edb9b12dae908c0c705d2bd02eaed01c585679b33eb1c93260aaf44001901cc011fa302000601cc01d12797098601f3e5d7ac9b8b51a1f2b9b3d94e93bea8dafb1a86bfb89ea917f887fab19b0fd0d9a1deff2a000701cc01e4e7fef09f02af91b3d49b01a790dce4b757c5dba2a92ba787b0cd17f08da0d108d4cea3a907fad9e09b02c6c7ea8b2f000601cc01c3f7f2ed0180cdaba541a7fbcf1dd7fe8111e7fee715000501cc019eedb702b8e58b6cc98b68a1d91ffdd11edb9b13989716000701cc01f49302000601cc01951c93250ad106001901cc011d8b01010000000ad7279d098601f4efa0b784ad51cfe092ac8f4ebfcb98ffbd1a959988aabf1885c8fda39d0fd9c29eccd932000701cf01e7c1e5edb902b0bcbaf89d01a7ef84c0e157f78ec6bf2bbfbfa3bb17fdc9e4d708d9bfedbf07ff98cc9d02c8808dad2f000601cf01c4e6bb9b018195f4a341cce9891de8dea711f285b115000501cf01a19fe103000501cf0186ad68a1d9208fd71edb9b13a3810e000701cf01f5e502000601cf01b31c93250ad706001a01cf01df010100001cb502000add27a3098601f5f8e9c1edcf51fdcdeba4c54eebd889a3ff1aa3f2d8b6d518938a80959f0fe2ab9bbab309ed88cdefcd04ea9bccead302b1e7c29c9f01a8cdac9d8b58a8c1ead52bd7f796a9188b86a8dd08deb1b7d50883d7b89f02c9b8b0cf02b9cdacd901c5d583c90181debda141f1d6c31df9becd11fc8bfb08faf2d304a3d28b02b8e58b6dc3cf68a1d920a1dd1edb9b13adeb0c8c9506929f02f7b701d6b7679b35d11c93250add0a9b09b10983038101e701a5694d372321150f0b07050301131cb4010200001bfd020100001b8b023e080215010211070e0a170120100204100312051b870210241001160702150335070903010e051b85020500001acf0201000019ff02030601130301191f0e19021a12020201100519fb0203000019e902020215021911040131011d010c070e0519e5020b061430110712200b01040203020e0504000019df020102d8002d0101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block27 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1307,1,true⟩],1831,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 266 0x1101000601b001f70100050601e30100055401db020d0b2e07141817010b080401050e0501100510d91600053301d70219030f0d130d210403181809020603020102120502000010d302080116012a660f09040711210e020e0510d12e00053701cf0100050601cb0100050601bf0100050601b10100053e01a9020d1e1c0219160101181704030b02100005010101140510a70500051901a302080c062a2f1801130510010601010e0510a102030000108d02010000108b2000051f01f902261503040c081007012d030310060e050ff7020300000ff71a00050601df0100050601d9020100000fd1021308010810041c1103182c04030d0304010112050fcf02032000430101000100
      (by decide) ⟨915, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block28 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1307,1,true⟩],1671,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block27 (.nil))
      35 267 0x12f90203041815020112170403251506071100053801f70100051d01f10100053801ed02050a0b1d04040c08181830010c0512eb1200051b01d90203041f484c080a02162a270205090101100512d50203000012c11c00050601bd0100050601ab01000506019d010005060193020100001287020e3418120204180b07040203030e0302100512850203000011fd0213011c2e090c1d17040608080c3000054d01df021c14040b05041818160101181802040d0501120511dd020a0414111f1701240b01030607010602100504000011d53000051e01cf020f052c140c042c180306030401050102100502000011cb1900050601b90100050601ab02010000119902010900450101000100
      (by decide) ⟨835, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block29 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1307,1,true⟩],1553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block28 (.nil))
      36 304 0x15df0200050601cd0100050601b50100050601a7020100001591020a0408021649070f0318020707090e050200001585021e1318040c2507110505050a0c0515810202080d081c1817191a07010b03010e0504000014dd4400050601d3010005018201c1020c12021817190c0b12021c0304030d010101120502000014bd020301021818144c1f09080a0e0c0c09090601120514b93200051b01b3022b0419130419041301131d1103030101100514b10203000014a30224020c0c180d08030c1620070c0514a1021412170d121a1c041409070601020e05149f02050000149d02010000148f4c00050601f50100050601c70100050601b90201000013b102012f190c05040306280710040c0513ad0203000013ab02050b250c110402013003070f0c0513a902033100450101000100
      (by decide) ⟨776, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block30 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1307,1,true⟩],1431,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block29 (.nil))
      35 740 0xb9927df098601ebefe7ecebc94ecff7f9cec34bcebcd79c99199a949d89b31794c1b38cf90f8fd8f7ec852c000701ca01d0f3bdb5e502a5a4dfddf901a1d9d6c8ed54d9d1f5b329f2fbb1ff1b000601ca01b0cbf0b30782f8cabb02d7eb91a302a095e8ab0193adf58f489bf3c925ea85d712e0cddf09e9bb8128000501ca01bb90db72a8a36985c921d6991edb9b149a8f12000701ca0187eb02000501ca0137fd1ed1240b9907001a01ca01cb0101000019ad02000b9f27e5098601ecee9ce7a7ef4efa89cd8da54bf6ffdff29f19a7d59ffbb517a0f698fbbf0f97e6ace3d30986e5b7fe8704d3b19ecbf302a6c1f7a2bf01a2b0aba0ab558784afb52a89b5ce891588e9dfb108b58adcb506e0c1b98102d9a3b4c50288e6a7e10187fce08b45878ac11fb1e1ef12ead4a90988a8c504e8a1a702bcb9cd72e5c569bdef21e89f1edb9b14a4f90c8c9506929f0389bd01d6b770a9389b1ed1240b9f0a9b09b10983038101e701a5694d372321150f0b070503011319ac01020000198502020a0a4302060f220b0e0a05198301e000051701f10210011f2410040939020c07020c0518ed1200051901e70248063a1905010f0a1703070807010e0518e10203000018cb0201000018950209360107110d330a0d0a0a0518912f00052101e90100056401e10215030a140a19040201151b030f030301100517dd1600054301d102310710141d020419180b0c020c0517cf020f06190404383c09050801020c0517cb0205000017c9020f0b06121e2d1a010b0d080107010404100517c30203000017b702010000179f020409090907182906010a0e1701090108040101011405179b020416021815010d112c03060906010e0504000016f102120e0d0b130430161a01020f07010e0516ef0203000016c50205040c200c20181503180306010a0101010201a500061a01a9020b071903020b0d020e08720402181802080f120502000016810201000015ed020f0a2c0929191c07070503010c05023100450101000100
      (by decide) ⟨715, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block31 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,false⟩,⟨1307,1,false⟩],1309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block30 (.nil))
      24 2115 0x1ff102000aa726ed098602e9eccae4bdf101d98df9d5f1f748afa8c7a5fd45ccc2b2b9a71799c0e6938d15a8d6a3d8c70df5da8a8bbb0991b7a1cac304d1f3ae83e9028dfaa0c7c701a1fcc6de9154ebf4a58f26c8a99cc11791e5c4a707dba1ec8d07b5b9d9d702bcbdf39d02a2e8bcf701bdf1f8ab76000501d20194f2cb1ce2dbf70feeb6c308a7c79d048e8d9102a287e5699c9d60d7f71effa71edb9b12ccb108b9ff05d2bd02e8d52f000601d201c31c93260aa706001a01d201f0010006089001a926ef098602eab2e89aa6bf01d9b88ba9b0d948bdaeb8baf345da83b5aba9179e8191e3e315ace7f0a8890df8b3f188d509939a9deccd04d2e6d0adc7028eaed3898901a29bfed29f54fcb086c126cfe7a5ef1796a4b0a907dce1bae307b6f1fcf902bcfba9d302a3a0f5d901be96e5e571000501d201a097c51ce8a6d90ff1c0cd08a995d3048ef39f02a2c08b69b0d360ead91f85a91edb9b12cfff08bbd105d2bd02e99b2f000601d201cd1c93260aa906001a01d201dd010006088a01af26f5098602ec85c0bbe0a901dab6c0a3ecff48e7c08bf9d54682c6be81af17abc294d5e515b99cd696cf0e80c1a680a30998c392d2eb04d5c0b7aae1028fcbeacdcf01a2faa6aec955ade3aad726e6a1c1f917a3e0f4af07e1a0a6e507bb9ae6df02beb3ccf502a4ca9fff01bf85ae9371be91853ac286b31cf986ff0ffadeeb08ae80f50491a5c902a3e8fd69edf561a2ff1f97af1edb9b12dae908c0c705d2bd02eaed01c585679b33eb1c93260aaf01b1001901ce011fa5010100001d8d02000ad12797098601e082ecaf98814ad6a48fddab47e897ef93d117f887fab19b15ffc7ecdeb10eaeb7fcd0dd09b6d5d3969504e4e7fef09f0296c6c5a7b101a790dce4b757c5dba2a927e5c0e18717f08da0d107fad9e09b07d3d7bea102c6c7ea8b02ac89e58101c3f7f2ed7bc09ab73c81facd1dd7fe8110af8a9508c9b68b049eedb702aba6836cc98b63e2811ffdd11edb9b13989701a0000701cf01f49302000601cf01951c93250ad106001901cf011d8c02000501cf01e102000ad7279d098601e181a1a9d4a74b80b5e39c8d4890daf7e9d71885c8fda39d168bfcd2ccf70eb6c5b1c8ab09bbfec7fcb304e7c1e5edb90297e3dcebf701a7ef84c0e157f78ec6bf27fbfafd9117fdc9e4d707ff98cc9d07d880a88702c8808dad02adb38fa701c4e6bb9b018195f4a341cce9891de8dea711f285b109afc5ef0183000501cf01accef56d86ad649aa7208fd71edb9b13a38112000701cf01f5e502000601cf01b31c93250ad706001a01cf010509e8011cb702000add27a3098601e1ffd6a490cd4baac7b6daef48b99e80bfdd18938a80959f1698b1b8bbbd0ebed2e6bff909c1a7bce2d104ea9bccead3029980f4b0bd01a8cdac9d8b58a8c1ead52892b5999b188b86a8dd0883d7b89f07dca991ed02c9b8b0cf02aedcb9cd01c5d583c90181debda141f1d6c31df9becd11fc8bfb09b4e7e50184000501cc01adf7e76dc3cf64d2cd20a1dd1edb9b13adeb12000701cc01f7b701d6b7679b35d11c93250add0e001901cc011cb60200050899010ae527ab098601e3a89cf28bd54be2defbaec748efa28c87e518a58baed7f716a8f7eaf9c50ec9ba82b4e109c8b3adeaf904ede8d691cb029ad2beb6c501a9cb8bedc358eab0f09d28b0adbed3189d81d8e50889d5f2f707e28a9ef502cbae8aa702b0be9cd501c6e8b9b10182bf9ec942a2e8bb1e8fe9d51289bfb309bbeaad0180000501c701afd8ff6e95a7659dd520b9e51edb9b13bca312000701c701f9cf02000501c70135f91c93250ae507001a01c701ff01000501c7010af727bd098601e6a3bbe1c0c74ce193f5eaed49e8eba689f718cdceb7adfd16ce969cc5970ee1e2a19bcb2b000701c701c2eaec8deb029eaa858497019deecc83e352d8b481fd28f3dc92f11b000601c7019792b6fd06e0c1b98102cfd6f48d0288e6a7e1018498f9c34391b0e91ec28ac712a7d39109cbd08f28000501c701b3d3d56fcd8d66c6c720eff71edb9b13dce112000601c70102fec503000501c70136d31c93240af707001901c7011b8b01010000000b8127c7098601e7f69482fab14da7b1abd3bb4aacb0b4c48118e49091c1ab16e2ee9bd2e10eefa3a48dcd32000701ca01c6fcb8ddad02a0b081cbe1019eff83eaf553a4888dab299992c1d71b000601ca019ed0c0ab04000601ca01d28a849b04000601ca0190f281e704000901ca01b8b3b709d4b3a907000501ca01b5ed9370b39b67a4b1218e811edb9b13eee712000701ca0181a302000601ca01851c93240b8106001a01ca01cf010100001a8102000b8f27d5098601ea9d8fcbb1df4e89dac3e5f54b8af7c8e28f1983d2c2f68516ffe9b3ffaf0f8297f4fa8334000701f501cce1f0e6a302a39ee396af01a0c99ee1db548dfdea8529cdc583991b000601f501a98de78504000601f501d5b8819504000701f501aaa58903000901f501cfedb909e0d7e707000501f501b8f79d71c29568a7df21b88f1edb9b14888912000701f501858d02000601f501cb1c93240b8f06001901f5011a800102000019eb0206060806100503471009071a09070e0519e5021101041a110627091819020708010601100504000019e102000b9527db098601eb9bc4c5ee854eb3ec97a4d74bb3bad1b895199193c5e887178c9e99edf50f8aa5a9f1d10986e5b7fe8704cf9fd1fcb102a4bbfadaf501a19ff3b99954bbb0a48729e3ff9fa31588e9dfb108adccd3870782f8cabb02d6f0a4b702a095e8ab0192f9a1f3489bf3c925ea85d712d9f48309e5f9dd04e8a1a702baa08f71ffb768e08521ca951edb9b1492f30c8c9506929f0386df01d6b770a937e91ed1240b950a9b09b10983038101e701a5694d372321150f0b070503011319e0010201f9002d0101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_11Block32 (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1323,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons hcut03 (.cons rankEight1155Head1201component_11Block10 (.cons rankEight1155Head1201component_11Block9 (.cons rankEight1155Head1201component_11Block14 (.nil))))))
      21 1887 0x70bdc0102eddcdabcb6db01dbb7cff1879d4992c5a5d7df1400060bdb01060be10115ace7f0a8890e88e4f7d88909939a9deccd1200070bdb0190ecb1958d05000b0bdb0126fd99a7cb0500050bdb01050be00107bfcfbcbd0500060bdb01a3a0f5d90400050bdb0171be91850400560bdb01ed01000c0bdb01dcb799b3c79b49bd88bbed890c00060be101060be70115b99cd696cf0e90fbefe6cf0998c392d2eb1200070be101928b81b6ab05000b0be1012793edf5bd0500050be101050be60107c3fdaffb0500060be101a4ca9fff0400050be10171be91850400390be1012501001c0be101b90100050db301af020200080bde01e28a8facb1e54bae858ee5f70c00060be40141fed7c69b930600060be40115ffc7ecdeb10ebfa8c38eb106cba9d8d7ff04b38eafacbd02998df2f2d50199c9deaf8550b8f4bd9b2894a2d9c315f89fe2933300050be30107dcd6e9850500060bde01ac89e5810400050bde010501ce0181facd1dfaefe510af8a950b004a0bdf01ae010200001c8502000ad727a9098601e389d8eef1e34bd8c8a4fba148e5bda890d318a1e9e2daf1168bfcd2ccf70ec7bfbb9cf734000704e601b5cc90c2cb029aacc393f3019aa0b386c350e6a6f79d28aaf7a7b51684d0b7e50888cb87f107e184dcc302cb81c9c102adb38fa701c6cddfa771be91853ca3e9bb1e8be3e310b8a8b308cea1ad04a6a0c502accef56e86c1649aa7208fd71effa713a38108e1af05d2bd02f5e56d000601cf01b31c93250ad706001a0a910184010200001bdd02000add27af098601e489a2b1b1e14c838bbb90cb498eb080d9b118afbad5c8bb1698b1b8bbbd0ecfd6b3abbd09c1a7bce2d104eff2918ebf029bcb93b59101aa93beecd75990a7828933d2ad9fab18a7adc6b1088d8f97bb07e5b2d08165000601cc01ccbbc5ab01c7bda9cd0181debda142bf8def1e9cd7e112919b8709bfefd91e000501cc01adf7e76ec4ab64d2cd20a1dd1effa713adeb08e6a505d2bd02f7b71b000601cc01d11c93250add06001a01cc01dc01020000000ae527b7098601e5b3af8a87894cbbe583ad8349c4f3cc8fd918c1d199aff316a8f7eaf9c50edacaa8e9c509c8b3adeaf904f3c3b8a397029d9ed3e1b901ab92b2a0ef59d2e3bbf133f8efa9e318b9be84d9089394d6f307eb9abfa9069ab2f7a302ceb3bfe30288e6a7e10182bf9ec942f0d9c71eb39d89129ede9f09c6fac10186000501c701afd8ff6f96e3659dd520b9e51effa713bca308eced05d2bd02f9cf1b000606f601f91c93250ae506001901c7011ba702000603d301f727c9098601e8b28bd1c7834dbbaec5ed814abfcbd5e9f318eac3f1f8d116ce969cc5970ef38f9195970991b7a1cac304c2eaec8deb02a0fac4c593019deecc83e352d8b481fd29a3e59c9516c6d480c508a0e185d1078b9983c702d2e1b3a102a2e8bcf7019197bac5489bf3c925ea85d712bd95b509d6f2eb04e8a1a702b3d3d570d0a166c6c720eff71effa713dce10c8c950699bb02fec501d8b3679b36d31c93240af701a60019028c011ab9010100001a81020c0e1701182702060104200b01090b020201121c0026069f010aa926fb098601f0ffa38ac6db50aab6ae97c94da0cbf898cb46abf8d6b8ad19e099a8889917b9a89ce88f0fb9dbfeb88f0782fba299c104d8a1d2c88302abd3e0ddeb01a3dad0d9bb55e09e8aa52ae7b2b1fd17b1c2b1ad08c7f0bd9907e5ebbb8f02bfefe9bf67000601d101bff6a5d9579ebfd73aa097c51d8a959d0ff1c0cd08a995d30493debb02a2c08b6aacbf60ead91f85a91effa712cfff08bbd105d2bd02e99b38000601d101cd1c93260aa906001a01d101eb01000601d101af2781098601f28bb18091ad50d990aadb8f4dcdc0f99cbd46d4ebaf818b19ef95d389bf17c6f98fd5d90fc2d9e585d9078785f3dfd704dafecff7c502ad81fbf59d01a4b9e7a0cd56928bb5d32b80a3febb17bf8ee08b08ccedccbf07eaafcad902c1a9e5a966000601d101c0e5efff57d19bd13ac286b31d9b899b0ffadeeb08ae80f5049693cd02a3e8fd6aeaa961a2ff1f97af1effa712dae908c0c705d2bd02eaed38000501d20133eb1c93260aaf07001901d2011eb701010000000ad127a3098601f8a5aac58dd352e1e3c1d9f14fcc82d4b2c348bccacfc7f51ac480f1bbc1189498efeda70ff5cdaabda7079e97c1eda904eab896afbb02b4dd95f9e301a8d591deb358acccabad2c8da7dac5188c94e8f508e987f8c1088486f8a702c9c7cdd702bfb1eaf101c5de95810180cdaba53ff0aefd1dfaefe511b5f5c508c9b68b04a3ebb302aba6836dc8d763e2811ffdd11effa713989708dcb905d2bd02f49301c585679b35951c93260ad10aa709b10983038101e701a5694d372321150f0b07050301131cad010100001c83023e03050d25240b0111071a0c0404020110051bff020e2001011804110e06181b040d05060110051bfd020500001bdb0219012e1a0b0607300d0407010c051bd50210071a130621271a0b0104070c050400001ba702060815041f0c0e15190218020408090210051ba3020300001ab90201000019ff021602153f0b191803090203080c0519fb020302e300290101000100
      (by decide) ⟨654, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block33 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1303,1,true⟩],1873,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 2085 0xed12b93098613daa6e8d5c108fac098a6ef06c8e2a2f1eb02fe95b2e2a501e5a6b887e3788e84fdfd36cc99c4f320e0f5dcc50af5d1f4970ac08deed509d6f1fb8303c084cfc7039cfba98101c081fdc370d096e93affaab75a000501b5018bba8f03000d01b50194fac75fc1e72c81d11ecf9712eeb50f000b01b501bf01000801b501d101001a01b501db010005039301d702000ed52b97098613dfd8a7d98508fcf9cc9ceb06cac88d9dd702fefdeedef901e5e58f9faf78aeefcdb136db8fe8ff20e9eff2990af8cffbb30ac2fda4e909d9c4cfcf03c0ff8ca3039dec9ac501c0b6bc8f70eefbcd3b8fbad35c000501de018fed8b03000e01de01a3a35fc1e72c8dd51ecf9712f3c90e000a01de01dbfb02000801de01d501001a01de01d601020000140b0535100317181009040809020114000505fc011007290818090a05032a180102010e0f000b05ea01d72b99098613e2b1879ae708fe96a697e906cbbb82b3cd02ffb28cdda301e684baeb9578bfa4f58b36e2cafb8520eeacfd830afa8eff810ac4b4fff309daedf9f503c1bcaad1039ea4d3a701c0d0dbb570feadff3b97c2e158000501af019286c9089ad3ed07000901af0195b7d15fc1e72c93d71ecf9712f6930f000a09de01dc9902000601af01210ed703001a01af01d301000502db01c702000ee12ba309860984a5e7fedf06cff9cca19b0381b7a2d4f501e7a194e6937991afbbcd3787f2d5a32184deb3950b81ca91870acbcbc7a509e1bccdb303c3eec2b703a0beef9101c1d3f7f371cba9f952000901ac019d85ff089bce8107000901ac01969db75fc1e72cb1e11ecf971383850c8dc912000701ac01ddaf02000801ac01e101001a01ac01c601000508af010eed2baf0986098bd283e0d306d5ab8ba4df0383f0d6caf101e8dd9aacf779f3efa9e937b4d5c1c7219fccf4910b8ac4a6db0ad499e9e109e9b4cb9703c6ddf8cb03a391c3dd01c2f1b3d772a7d8a54f000901af01aa9ef308a2a58d07000a01af0197cb5fc1e72cd5ed1ecf971392c10c97b511000701af01dee302000801af01ed01001a01af01b70101000010b102000ef32bb50986098fa891d1cd06d883eae6c103858db0c5ef01e9bb9d90a97aa58fa0f737cb86f7d921ad8494cf0b8f81b1c50ad8c0faff09edb0ca8903c895d3d503a4baee8301c3c091c972d5efbb58000901da01b0ebad08a5d0d307000901da0197d4d55fc1e72ce7f31ecf97139a9f0c9cab12000701da01dfbd02000801da01f301001a01da01b00102000011020b09031b032b050f0801180a0b041000000001060105010c06131d18111f050d0601102a000a0ad0010ef92bbb09860992fe9fc2c706dadccaa8a30386aa8ac0ed01ea999ff3db7ad6af988537e1b8adeb21babbb58d0b93bebcaf0adce88c9d09f1acc8fb03c9cdaedf03a5e498a901c48eefbb738486d14f000901ad01b7b7e708a8fc9907000901ad019891df5fc1e72cf9f91ecf9713a1fd0ca1a112000701ad01e09702000601ad01200ef903001a01ad01a9010103000606be01109502000f8b2bcd098606e2e6e8edc9038a8098b1e701ecb3a89df17bea8efdaf38a4ccd0a121e2e196c70ba0f5dced0ae9ddbff709fda0c5d103cdf4bffd03a9e0979b01c5fb8991748ecc934d000901a901cb9d9508b2feeb07000a01a901c8fd5fc1e72db08b1ecf9713b9970cb08311000801a901a501000801a9018b01001a01a9019401000501a9019302000f8d2bcf098606e3d9de83bf038ab4b6b09101ecd2d3e9d77bfac4a58938ac87e2a721e79ea1b10ba2b4e0bb0aeb959b8109fec9eff703ceb1deab03aa98cffd01c695a8b7749dfec54c000901a401cdb6d308b48dad07000901a40199ddab5fc1e72db68d1ecf9713bbe10cb1d512000701a401e2c302000601a4011f0f8d03001a01a4019201020000108102000f9d2bdf098606eaf187b2ef038dd6a6a2e101eecdb0c8877cfdeee2d938e7e0f2d7228b86f8810baeacfdab0af6d2f3d13a000601a101addc968d01c7e7a2e7759991d50d000901a101df82c308bd81bd07000a01a101809b5fc1e72de69d1ecf9713d0b10e001401a1019d01001901a101108002000603e5019f2be1098606ebe3fcc8e5038e8ac4a18b01eeecdc93ed7d8ea48ab338ef9c84dd228fc482eb0bafec80f90af88acedb300006019e01ae94ceef01c881c28d75a8c4870d000901a301e19c8108be8fff07000901a3019b94c95fc1e72dec9f1ecf9713d2fb0f001401a3019f01001a01a301fd01000503d801e702000fb52bf709860392c98e8ed901f1c5bbd5cf7ec2eebf9139c1a6cb9f22c0e3f9f90bc0a1a8d30b87efb8c92e000601a101d7fabdc304000701a101a29aaf5eb28ca707000801a10110f9b4ab08caafd508000901a1019cf4c35fc1e72eaeb51ecf9713efa90f001201a1011e0fb503001a01a101e601020000010700810fe102000fbb2bfd098601f2a3beb9817ef48eb69f39d7d881b122ce9b9ab70bc4deb3bd0b8c96c9e7320006019401d9b298cd040006019401caf0f8a15ed6eba90800090194018080e508cddb9b0700090194019db1cd5fc1e72ec0bb1ecf9713f7870f00120194011d0fbb03001a019401e001020000000fc32c8509867fb5e3d58739f5c4c9c922e08fc5df0bcadac1f50b91f5b68f06ddeee4b503dba79285029fa4f6e701cbd9f5b95f87ea8139bacafb1a8eff951188e6dd08d295a303ddc983029ec5b5019e83855fc1e72ed8c31ecf971481af0c8c95068feb02e4a501d5e36ffd32f31ec51c0fc30a9709b10983038101e701a5694d372321150f0b07050301130fd7010100000fd102130d080f0110100d0310080107010e050fcf022f0d011002011f04020402060c050fcd020501c100350101000100
      (by decide) ⟨936, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block34 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1303,1,true⟩],1743,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block33 (.nil))
      34 2179 0xdd32a9509861ed18581bfe512b0cfe7a6a308adaff4e2ed06909acd8ce102e4bad1cbcf01d5effde0c97083e6b8d732f68bd3f91ec6edb2af0a97cf90e509e5d884df44000601b601a1f2d6f501e78e83d509000501b601d9c3a3218280c310a486db0b000d01b6018af7f55fc1e72986d309001a01b601d301001a01b6019b01010000129102000dd92a9b09861edec0df88cf12b8da85ebc908b18682d3e70692f3accec302e5d7abc6cd01d6ce80c3fb70b586afe5338cbd8a8b1ed4a4d2ed0a9c8c9bcf09e9ff95fd4c000601ba01a3aab1ff01e7f3d09f7b8fe9e33bf3e2c92190c2a910ab9af119000e01ba01b4ff5fc1e72998d908001a01ba01d901001a01ba019001000801ba01128702000ddf2aa109861eebfcbcd1b912c0e4a4b0ef08b4dc90c4e10695cc8c90a502e6f485c1cb01d7ac83a7ad70e6a6a6f333a2eec09d1ee1dbf3ab0aa0c9a6b909eea6a79b06ddeee4b503a4e28d8901e8d99ce97b8fe9e33c8e81ef219f848f10b2af8766000d01bc018bf2895fc1e729aadf1ecf970c0017039301df01001901bc01128602000905f4010df12ab309861f94afd5abf712d9838080e108bfdeba97cf069dd6aad5cb02eaca93b2c501d9c68bd1c371fa868c9d33e682e2d31f8a81d4e50aae80c6f709fb9bdaf50997b28ce303a9899ea70387e684a101b6969fa373f6f0ff39bacafb5f00050ea001c7ebc903000e01da01a9a75fc1e729e0f108001808d201220df103001a01d701e70101000022082814010101130618030312010e0000005405202d0517061e000a0fe9010df72ab909861fa1ebb2f4e112e18d9ec68708c3b4c888c906a0af8a97ad02ebe6edadc301daa48eb4f572aba683ab33fcb498e51f97b8f5a30ab2bdd1e109ffc2ec93099bae8bd503aac0f9b103898faec701b6e4fd956b9bbb9f5b001901af018de6b154d59329f2f709001606fb010df702001a01af01060ead010dfb2abd098612e6beddc9cb08c5edfbfec506a294f4c39902eccfa9aa9701dae2e5ccc172cc90d2df348baabcf11fa0b38af70ab5bbd8fd0a82b2a2a7099e80e0a103abbbb68d038a80a08b01b799bbe16bbaa08355001a01b2018f8d54d59329fefb08001701b201fb01001a01b201d701000502e501d502000dfd2abf098612e997bd8bad08c78ad5f9c306a387e9d98f02ed83c7a8c101db829198a772dcc5fab93492e5cef71fa4f095e10ab6fadccb0a83e9fdb1099faa8ac703abf8d4bb038ab8d8ed01b7b3db876bc9d2b558001901b3018ea3bb54d5932a84fd09001601b3010dfd02001a01b301d401020300070a94010e892acb098612f9abfa95f908ceb6f1dbb706a8b9a8dcd302efbcfb9ebd01dcbe96df8b73bf85e8d534bfc8bb9b1fbfded6dd0abff4f29f0a8cb89fed09a7a288ab03aee88acf038d8badb901b8d196eb6ca680e155001901b2018f9dcf54d5932aa98909001701b2018901001a01b201c10101000011b302000e932ad509861386e7d7dee308d4c6b3c2ad06acf7f2caa102f1c291968f01dddaf0da89749190af9734e4f095b91fd6908cef0ac7b084a50a93cee79f09adf0dbe903b19aa2b5038fa5c9a301b9d4b3a96cf2fcdb5e001a01b20183b554d5932ac79308001501b501200e9303001a01b501b201000501b501a102000e9f2ae109861396fc94e9af08dbf2cfa4a106b2a9b1cde502f3fbc58c8b01df96f6a0ed74f3d09db33591d381dd1ff0fecdeb0ad0aa99f90a9c9d89db09b5e8d9cd03b489d8c90391f89def01baf1ef8d6dcfab8739bacafb5c000501b501d5e5f303000d01b50190fdc95fc1e72aeb9f1ecf9712afc10f000a07b201d5e302000801b5019f01001a01b501a001020000119502000ea72ae9098613a1df92f0b708e0e5b7909906b5f586a5bd02f5ccbd85b301e094a4d08575b5a5bc9b35afbfc9f52082f2f9930ad6a6a8b10aa1fbf68309bb8e82e503b5fed2810393da80f701bbdaeca56e8cf4cf39d6809162000501b501dda2f903000d01b50191cf815fc1e72b83a71ecf9712b8a30c8c950692e102e4a501d6c91b000801b501a701001901b50111940102000010ff02000eb72af9098613b7a58efec708eacb86e88906bd8cafd4ed02f8eeacf88301e28f81aeb576b8cff9eb35eb98daa520a6dbcfe30ae29ec5a10aadb9ced309c5d8d59503b9e8c4f103979dc78701bdace6d56f8887df3a96c18163000501b201eeeee903000d01b20192f1f15fc1e72bb3b71ecf9712ccf30c8c950699d102e4a501d8b91b000801b201b701001a01b201fe01020000000ec52b87098613ca92abcaf508f393fcc4fb06c3b0e3eea702fbdbfeeca901e3eab2c0ff77abc58fe1369fb6d8cf20c6879bc90aecd7dec30ab7bfcc9909cef9fd9f03bd9599b3039aa8d4b501bee4c1df6ff3e8bd3acef9e31a8eff950ffea19b67000e01b20180b35fc1e72bddc51ecf9712def90c8c95069fd314000501b2018b01000801b201c501001a01b201eb0100050396010ecb2b8d098613d29cca909b08f6ea8ab5f506c689c3b08902fcf8d8e7a701e4c8b5a4b177dce586ef36b5e88ee120d3bebc870af194e9ad0abbe6ddb709d2f5fc9103beccf4bd039bd1fedb01bfb39fd170a1ffd33ae7928d59000501e40184edd503000e01e401bdbd5fc1e72befcb1ecf9712e6d70c8c9506a29d02e4a501dae51a000801e401cb01001a01e401e3010100000a083a27051710060204030609040e0000000102020402030202015a0c4c0d4615160801122a000701bd01010700810000000ecf2b91098613d7ce8993df08f9a3beabf106c7efaddbf502fde194e3fb01e5878cbbfd77fdcfd6a336c4deb2ed20dcb8d1db0af492f0c90abed693cb09d5c8d0dd03bfc7b199039cc2f09f01bfe7de9d70c0e4b73af7a2a91a8eff951089a0d1089ad3ed03ddc983029ec5b50194e6995fc1e72bfbcf1ecf9712ebeb0c8c95068feb02e4a501dba16ffd32f31ec5210ecf0a9709b10983038101e701a5694d372321150f0b070503011310dd010101b6003b0101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block35 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1303,1,true⟩],1621,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block34 (.nil))
      31 2298 0x14a902000cd5299709861cb69ed4c6b31186f8e5f78507e09fd19eeb05d7d2f7a7d702cadff0b4f901c6b9c3b9af67f9c7f3b12f9ffde2ff1cace5889909b9ccadb3098ba29ae908b09aa9cf0383e0dea302e5b3b8c501d6b8bbc369e099db5f000501b501d19ae503001101b50180f5a354d593268bd516edb30c000701b501a1f502000b01b501d501001a01b501a801000602ed01db299d09861cc3dab28f9d118f8384bcab07e3f5df8fe505daabd6e9b902cbfccaaff701c797c69ce168aae7eabf2fb6af99911cba9ca8d709be89b89d098fc9ac8708b496a8c1038598b9ad02e6dce2eb01d79e888d6a92a6f55a000501b801dfdccb03001101b80181b2ad54d593269ddb16f89d0c000701b801a3bb02000b01b801db01001a01b801990100050fdb018102000ce529a709861cda93a3b3a3119cbee2859507ea85a0f6db05deeaa0d78702ce81e0a7c901c8b4a097df68fcf2b1812fdbd6f3af1cd0cddee909c5c4caa30996dff3b908bae4fbff0387cad19302e8f6fed501d8c7b2b36ae5e7cb39bacafb1ef7f4f566001101b50182989354d59326bbe5178aa30c000701b501a68502000b01b501e501001901b501148002000504a2010cf929bb09861d878585fbaf11b7b69d96e907f6a4a4c4c705e7e7b4b2a302d28c8c96ed01caedd48ddb6aa187be8530a6a6a7eb1cfdb0cb8d09d4baeeaf09a58d829d08c882a2fb038caf80df02edabb6a901db9a86ff6c8ce8f75b000501b501a8a5c903001101b50183e3df54d59326f7f917aeaf0c000701b501ab9902000b01b501f901001a01b501d10100051097010cff29c109861d94c0e3c49911bfc0bbdc8f07f9fab2b5c105eac093f48502d3a8e691eb01cbcbd6f18d6ad2a7b59330bcd7ddfd1d8ae7ebcb09d8f7f99909a9b493bb08cbfea1ed038de6dbe902eed4e0cf01dbffd3c96cbef6915b000501b801b6e7af03001201b801a0e954d5932789ff17b9990b000701b801acdf02000a01b8010cff02001a01b801c301000502ed01bb02000d8329c509861d9dbdf79fb511c4f1fadfd307fcb3e6abbd05eca5fe9ff102d491a28ebf01cc8aae88d96af39284c730cbce82891d93e2819f09dbf680b509aca3c9cf08ced0f6b9038ee198c502efc5d29301dcc3b1a56ce0a9cd5e000501b501c0bdf303001201b501c9c554d59327968317c0b50b000701b501ade302000b01b5018301001a01b501ba01020000000d8529c709861da1fcc18d8311c7cadaa1b507fdd0c0a6bb05ed98f3b5e702d4c5c08ce901cca9d9d4bf6b83c7aca130d389948f1d989f8c8909ddb5848309addba4d908cffaa0df038f9eb6f302effe8af501dce5a0936cf183ab39bacafb1fc5a9950fd5e5f36d000d01b80184ddf354d593279c8517c4830c000701b801ae01000c0bf5018501001a01b801b501010000138302000d9d29df09861dd7ebb7b0ab11e7f3d4b6cd088ca8f7eaa305f7fbf1bcef02d9b8a7f8e101cfa1e4e2876cc8c788d931acceecd71dcdfc8e8109efa9afab09bef7e9d108dfea9ca70394fda39b02f5a3b48d01dffbd2bb6eb9b89339eda9cd1fffb0ad0fe3d19570000e01b301d29b54d59327e49d17efab0b000701b301b4bd02000b0abd019d01001901b301138202000502fa01fb02000da129e309861de0e8cb8bc711eda593ba91088ee2abe09f05f9e1dbe8db02daa0e3f5b501cfe0bbf9d36ce9b1d88d31bbc590e31dd6f6a3d509f2a7b6c709c1e79fe546000601c70195f7dff701e0bfb0976edaebcf39fee991208986f10fe8b3f919000d01c70186faf754d59327f0a117f6c70c000701c701b5c102000b01c701a101001a01c701fa010200000c0407030624100d18192b060c12000805e301f702000da329e509861de5a794f99511effdf2fbf3088fff85db9d05fad4d0fed102dad581f3df01cfffe7c5b96cf9e6ffe731c380a2e91ddbb3aebf09f3e6ba9509c39efaef46000601b30196b4fea501e0e19f856eebc5ad3a87c8f3208df2930feae5ab19000e01b3018fa554d59327f6a317fa950b000601b30103b68303000b01b301a301001a01b301f601000501b301e302000dad29ef09861dfbe0869d9b11fdb9d0c4dd08968ec7c29305ff939aec9f02dcda97ebb101d19cc1c0b76dcbf1c6a931e8a7fd871df1e4e4d109fba1cc9b09cab5c2a146000601b30198e7968b01f5a4a6ed09000501b301b3a7dd20a68abd0ff6dca50b000d01b30187f58b54d5932894ad188c9b0c001401b301ad01001a01b301e20102000012cb02000db929fb09861e96d7c1aeef128dce8dcfa9089dbae3a4870684c4d9efe302df93cbe1ad01d2d8c7879b6eaeb1b4c532958ae9ab1e8cd3a5cd0a849be1ef09d383e4dd4c000601b4019bd6cc9f01f780e0f909000501b401e7e6a920c38e89108584d10b000d01b40188ef9f54d59328b8b918a1ef0c001401b401b901001a01b401ca01000502fd01070081000dbb29fd09861e9b968b9cbd1290a6ed918b089ed7bd9f850685b7cf85d902dfc7e9dfd701d2f7f2d3816ebee6dc9f329cc5fbb11e9190b0b70a85dae5bd09d4bbbfe747000601c9019c93eacd01e3f7d1ad7b8fe9e33af0c68b20c7f9ab1087b68319000e01c90183cd54d59328bebb18a5bd0b001401c901bb01001a01c901c701010000140a061818092401023c090201010e14000701de0112b502000dc52a8709861eb1cefcc0c3129de2cad9f508a4e6ff85fb0689f698f3a702e1ccffd7a901d494cccdff6f90f1a2e132c1edd5cf1ea7c1e6c90a8d95f7c309dbd2879947000601dd019ec682b301e5a0fbd309000501dd019ca4f520e091d51093acfd0b000d01dd0189e9b354d59328dcc518b7c30c001201e001200dc503001a01e001b40102000001060b1f1e0201a803090306040c000000650e021b05011206121503121d01080a06011229000a01ba010dcd2a8f09861ec3c9a3f6fb12a8c5c8e0fd08a9d9e6f1f3068dc1edcaff02e39df7d0d101d591fafd976fd2c6c1c932dfda9de71eb9b691f10a939285fb09e1b0f3c106ddeee4b503a0bafbeb01e6a8b78b7b8fe9e33bbfa3fd20f3bedd109cf2c5089ad3ed03ddc983029ec5b5018abaeb5fc1e728f4cd1ecf9712afc10c8c95068feb02e4a501d5e36ffd32f31ec5210dcd0a9709b10983038101e701a5694d372321150f0b070503011312a5010101b000350101000100
      (by decide) ⟨810, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block36 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1303,1,true⟩],1555,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block35 (.nil))
      24 1922 0x18182b010101010a0f1807050801030f000503b701030b04060b0d1602032d1007190c030801011213000b0ca4019728d909861bab8ae380c110b3b9d580a70bdbcde1a4e507baa5ecbaa905bbe8c7808d02be8ccee8e301beedfc8bd563fcd3a4cb2db8d4b3c51ba1ffb8c3098baabdc108dee393b348000601ce01f4f6b19104000601ce019fe9cbf504000903a201abd8e50ad3ebbb07000501ce01d6ebb57bfe9172a3e724d1971ecf9715fdc112000701ce01aaa502000501ce013c0100050999019701001a01ce01d9010100001a192f0a14280c0213040a10000801d401c102000c9f28e109861bbd858ab6f910be9cd387af0be3a6dff2fd07bf98d4a6a105bfb49bd7e502bfddc6e28b01bfebaabaed64bea8c3b32dd6c0fbdd1bb3f3e3eb0991a6cbf908e4c1ffdb4c000601d401f6ebaac904000701d40188f58b4afbeef52289e0fb14b986fd09efc3c513000501d401d8cccd7ccfc96ebbdd24e99f1ecf97168bf912000701d401acbd02000601d4019b1ec5220c9f06001a01d401c0010200001a03011817010513131d1206020a0c011016000709830115b502000ca328e509861bc6829e929510c3ce928af30be7939f9a8907c1d2889c9d05c19a8683d102c0c682dedf01c0aa81d2b964df9392e72de5b79fe91bbcedf9bf0994a4d39508e7b1b5ef4d000601c001f7e5e7a504000601c00194b9a5df04000901c001bfde8909f2e0b107000501c001d9bd997cf8a56edfe924f5a31ecf9716939512000701c001adc902000601c001af1ec5220ca306001a01c001b401000901c0019d02000cab28ed09861bd7fcc5c8cd10ceb19091fb0beeec9de8a107c6c4f0889505c4e5dadba902c296fad88701c1a7b081d165a0e8b1cf2e83a3e8811bcee2a4e7099aa0e1cd08ed90a2974c000601c001f9dae0dd04000701c0019a878703000901c001cd8ca109f99a8907000501c001db9eb17dc9dd6fa881258dab1ecf9716a1cd12000701c001afe102000601c001d71ec5220cab06001a01c0019c0102000001070081159102000caf28f109861be0f9d9a3e910d3e2cf95bf0bf2d8dd8fad07c8fea3fe9105c6cbc5879502c2ffb6d4db01c1e687999d65c1d381832e929a8c8d1bd7dcbabb099d9ee8e908efffd8ab06ddeee4b502fad59db9029fa4f6e70195cab7db4eacfdbf2985a3a114d3e3ad09fcb6f5059cccd102dc8efd7df2b96fcc8d2599af1ecf9716a8e90191000701bd01b001000607e8013deb1ec5220caf07001901bd0115900102000014e902000cbd28ff09861c80afdea38b10e6cfebe1ed0c8094bad89707d1c799db8305cceff9a0cf02c5ed88c98101c3c1b8abe766b4c896f92ec6b88ab71bf78886a109a7d8828b08fa85d5f108a0aaae8702fe81f1fb02e08e8fad01d3a2899b6897e4f36b000501ba0181a4a703001101ba0180fb54d59325c3bd16c28b0b000701ba01b4d702000501ba013eb11ec5220cbd07001a01ba01e801020000000cc1298309861c89acf1fea710ec81aae5b10c8480f9ffa307d480cdd0ff05ced5e3ccbb02c6d5c4c5d501c4808fc3b366d5b2e6ad2ed5aeaec31c80829bf509aad689a708fcf58c8508a2fd82d302fefcaed702e0ff80f101d3e5e6f768b998af39bacafb208bc5f36f001101ba01a9d754d59325cfc116c9a70b000701ba01b5e302000b01ba01c101001a01ba01dd01000604f101c7298909861c96e8cfc79110f48bc9aad70c89e3d8f9f507d7d6dbc1f905d1aec38e9d02c7f29ec0d301c4de92a6e56786d2ddbb2eebdfe4d51c8db9bcb309af93949109819c9da308a6f981c50380b489e102e2a8ab9701d4cbb3c168eba5c960000501d201afabf703001101d201e6e154d59325e1c716d4910b000801d201a701000b01d201c701001a01d201cd010100000504180118602d030e0a0610021913000c01e401c9298b09861c9ba799b4df10f6e4a8ecb90c8bd9f8cdbb07d8f3b5bcf705d2a1b8a49302c8a6bcbefd01c4fdbdf2cb67978885952ef39af6db1c91f6c79d09b0d297df0982d3f8ad08a8a2abeb0380f1a88f02e2e0e3f901d4eda2af68fbffa760000501e401b4979903001001e4017ffb8f54d59325e7c916d7df0c000701e5019ee902000b01e501c901001a01e501c701010000210131131902031403100c10051200051201090302061c1838210601110601010e0f000a02f7010ccd298f09861ca4a4ad8ffb10fc95e7effd0c8fc6b7f4c707dbace9b2f305d487a2cfff02c98ef8bbd101c5bc958a9767b7f2d4c92f82919ae71c9af0dcf109b3d09efb0985c3aec108aaf580b70381ebe4eb02e3d1d5bd01d5b1808b699db2e361000501b501bdeddd03001201b501a3eb54d59325f3cd16defb0b000701b5019fed02000901b501220ccd03001a01b501bd01000501b5010cd3299509861cb1e08ad8e51184a086b5a307df82f7a3ed05d6e08291e102caabd2b6cf01c69a97edc967e992cbd72f98c2d0f91ca8a7fdaf09b88da9e50989eabfdf08aef0ffa90383a3bff502e4faffe301d696ccd569cfbffd39bacafb1eccafc30fd5e5f3089ad3ed03ddc983029ec5b50180e0f554d5932685d316e9e50c8c95068feb03a1b301d5e36ffd32f31ec5210cd30a9709b10983038101e701a5694d372321150f0b070503011314ad010101b2002b0101000100
      (by decide) ⟨777, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block37 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1303,1,true⟩],1461,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block36 (.nil))
      28 2758 0x15022f030e0307090d1a1701030f040f000b1ae60118a5020004000601d40119e5c9b1a9d90fbcf8eab2cf0b86faf0c8dd0784b6f697810594a8a3bbc503d7d3d0989f24000601b001029afefcf4f906000601aa010180d0feccb706000501a4013c83d4d6ef050060019f012601001b019f0118a4010c97024db0dc93fd8b0bbf2881098602ac92a7b2ab01b48afe84cd5eaaa9d1d32af0aa99bd19dcffdc8b08c9d59ed9089fcfebfb02dfeff9a902c4aa978f01d38ffbff7b8fe9e340eeeb831ffec59b11d8b4bb09a28fa504c8f7cd02c3bead74fea96bea8f22c8bf1ecf9714ded971000701e801929d02000601e801bb1ec51d0bbf06001901e8010c92010400001301010423080914154a01010c13000905f80117f9020004000601d40119fc82a2cddf0fcab4c7fbb90b90ca8eeabb078ac6b7fdf70598e6eda99303daee84f8e902ae97bda9fd029cf59cc8bf30000601a4010181c0f5db91060005019e013cb7f2d599050060019901260bc903001a02f501f8010c87024df486e7e99d0bc9288b098601b5a7d7ffcb5efcb498952b95d1f3db19f3b1929d08d190b0df08a6e6b3ad02e2a2918f02c6c4b2f901d4c7d7893f000501dc01a7a3e5209ab08d11e7e6ed09aa97b304ccf4cb02c5d7eb75e48f6cc7f922e6c91ecf9714f0df26000701dc0194fb02000601dc01ed1ec51c0bc906001a02f501fc0100050bc101f1020003000601de011a80c0ecbbad0fcd8da7bd9b0b92c0aebe81078be391f8f50599d9e2bf8903dbc08fbfab02aecbdba8a7029da6bcbfcd30000601ae010181d7a791a306000501a8013cc2abeebb05001401a30107d4f6c3910500050d84014c019901280bcb03001a038501f0010bfb024e81c2c5b2870bcb288d098601b5c783cbb15f8ce9bfef2b9d8d85e119f7ee9d8708d2cfb4ad08a89e8eb702e2dfafbd02c6fcebdb01d4ecb68b3f000501ec01b2c8df209ff8d711eaf0f709abe5e904cddab102c6909175f8bd6cdadb22eccb1ecf9714f4ad26000701ec0195c102000501ec0139f71ec51c0bcb07001a038501f8010400000a1206440c090329090c080101010e14000a13aa010601d9011a89be8096c90fd2bee6c0df0b96acede58d078e9cc5eef1059bbfcceaf503dce4a4ccaf02afb497a4fb029e88fcade930000601a90101828489fdc706000501a3013cd79ea0ff050014019e0107d7c997dd05004c019901270bcf03001a02e801df01000502e8019cba80c3db0bcf2891098601b685dae2fd5fadd48fa32bac83a9ed1a80e8b2db08d5cdbbc908ab8dc4cb02e3d9ec9902c7eddd9f01d5b5f48f39000501cf01c992d320ab89eb11f1858b09af82d504cfa5fd02c780dd76a1996d809f22f8cf1ecf9714fbc926000701cf0196cd02000601cf018b1ec51c0bcf06001a02e201ef010300000006000601d4011a8dfcca84970fd597c682c10b98a38db8d3078fb99fe9ef059cb2c280eb03ddb6af92f102afe8b5a3a5029eba9ca4f701b6a586aee301829abbb3d93c00050198013ce1d7baa1050060019301260bd103001a02ea01d7010bf3024ea9f5de8cc50bd1289309865fbe89b6fd2bb3bebbf31a85a5bdc508d78cbf9708acc59fd502e4978ac702c8a6968101d5dad39139000501d701d4b7cd20b0d2b511f48f9509b0d18b04d08be302c7b98376b5c76d938122fed11ecf9714ff9726000701d701979302000601d701951ec51b0bd106001a02e501eb0103000017c7020009000601d9011a96f9dddfb30fdac98586850b9c8fccdfdf0791f2d3dfeb059e98acacd703dedac49ff502b0d0f19ff9029f9cdc939301b6e3ddc6af0182c79e9ffd5fdef486b13cf6c9ece546001401930107dbc596cf05004c018e01270bd503001a02e101c6010be7024ec4ed999e990bd5289709862bc2b4dfff1a8e9fd39908da8ac6b308afb4d5e902e591c7a302c99787c501d6a491957b8fe9e341eb81c120bbe3c911faa3a909b3edf704d1d7af02c8a9cf76dea36db8c5238ad51ecf971586b35f000701d301989f02000601d301a91ec51a0bd506001901d3010be30104000017af02000bdb289d09861aa4b5bba89d0fe2d3a3cbab0ba1f2abdab10795c8e1d0e505a0f18beeb903e0d0e3f3bb02b1edcb9af702a0b0bbf8bd01b7c1e0a9e101838ab2c2b3609093fdbf3d95f5b8cb2bd8e696911a9bd6f3d708dec7d19d08b3dbe78702e6c9a2ad02cac0b1eb01d792ae9b018dd2b9f747dbba8920ccbda713c7beb10a9facef018e000501c801c9d2c1779bad6df0eb239cdb1ecf9715919d12000701c80199f102000501c8013ac71ec5260bdb07001a01c801ae01020000178102000be728a909861abfacf6b9f10ff2e7e0d5f70badb7e9cfd5079cf4fdb2d905a6a2caf1fd03e4bda39ac702b4a6ff90f302a2d7fbc39101b8fde5f0c560f2d3ebdb2c85c982b51ab6c5b4d308e7c1e6f108bcaa89c35e000601c301e9b8d8c104000601c3018ee3cbf348a4f88d20edf0e313dbc3d50aa9eccb14000501c301cca4a57895c16ee1b723c0e71ecf9715a6f112000701c3019d9502000601c301831ec5240be706001901c301178001020400070382010bf328b509861adaa4b1cbc51082fc9de0c30bb8fda7c4f907a4a19994cd05abd489f5c103e8a9e2c1d302b6e0b386ef01bab9ebb7a961d593d9f72cb2abeed91ad1b3f5cf08f0bbfcc508c4f8abff4f000601bf01eca88ed504000601bf018ff4ddef48eeb691218fa49f13efc8f90ab4aca714000501bf01cef689798fd56fd28323e4f31ecf9715bcc512000701bf01a0b902000601bf01bf1ec5230bf306001a01bf01d30100050382010bfb28bd09861aec9ed981fd108ddf9be7cb0bc0d6a6939107a9948180c505af9fdecd9903eaf28cdbdb02b8b1ab809701bbb799e6c16296e8f8df2cd098b6f11ae3a8a0f708f6b88afd08cad798a74f000601c301ee9d888d04000601c30190d5bf97499fb4e921a5c6c713fcf7910abbac8f14000501c301d0d7a179e18d709d8b23fcfb1ecf9715cafd12000701c301a2d102000501c3013be71ec5230bfb07001a01c301b70101000001070081000c8728c909861b87969493d1109df3d8f2970bcc9be488b507b0c09ce2b905b4d19dd0dd03eedecc82e702baeadef69301bcf39fada562f9a8e6fb2cfcfba3951afe96e1f308ffb2a0d108d3a5bae359000601b901f18cbea104000701b90197d1c503000901b90190fcb50ac5ebeb07000501b901d3a9857adba1718dd724a1871ecf9715e0d112000701b901a5f502000601b901a31ec5230c8706001901b901168d01010000000c8d28cf09861b94d1f1dcbb10a5fdf7b7bd0bd1fec3838707b496aad3b305b7a9fd92bf02bc87b8f19101bdd1a290d763aac8de892d93acd9a71b8bce82b10983efabbb08d7cccc8150000601d601f2c499ab04000601d6019ee6afb704000901d6019aff870acb8bd907000501d601d4d1f77b98ab71c5fd24b38d1ecf9715ebbb12000701d601a7c702000601d601c11ec5220c8d06001a01d601f9010100000f03100c1a18090f1818020a0306010101011218000701c10115ed02000c9128d309861b9dcf85b7d710abafb6bb810bd5eb82aa9307b6cfdec9af05b98fe7beab02bceff4ede501be8ff9a8a363cbb3adbd2da2a2fdb31b94c898850986edb2d708dabc829506ddeee4b502f3bed687029fa4f6e7019f9aee834eacfdbf2985a3a114a1d6930acecbcd059cccd102d5c2c37bc18771ebc124bf911ecf9715f2d70c8c95068feb03a8d301d5e36ffd3cd51ec5220c910a9709b10983038101e701a5694d372321150f0b070503011315ec010201ba00310101000100
      (by decide) ⟨730, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block38 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1303,1,true⟩],1401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block37 (.nil))
      24 2999 0x1ae3020004000601d30118dab5bfe3e70ee9b9d9bbf10acba99baae312000c01c10103c3e3898ea106000601bb01028f889f88c706000601b5017b9b82be8905000501b00139bfe7c7d105006001ab01260b8103001a038d01e2010db9024a8fa0bfabb50b8127c3098606debd91b2bf04f8bdf393fb029fbf85e69501acbfb6d6f35aadb582ed298980ea8318d29a8cb5089bb3aee707f390e4c502d185cc9702b6d4b7b101ca9cfac151000501e20190f1bd1ed1fba510f8fc8508f0909b04b0a3f302b5ed9370879767a4b1218e811ecf9713eee726000701e20181a302000601e201851c931f0b8106001a038d01b10104000016150605062117040f220d010a01130008038d011a93020004000601ce0118f9ebc4e3890efca6f6889f0ad8e4f8f3cd12000c01bc0103c8a1d2fbef06000601b6010291e0fecaa906000601b0017cb7dcb98705006501ab012501001b01ab011a92010d9d024aedc2cea99b0b8f27d1098606e786878fb104fee2a7adb502a2acd7dabb01ae9ae7e9bd5ba0aa98e329bd9ee8ad18f1c5d89b08a5ecc88907fd96e28b02d4b2a0d902b9dfc4df01cc9e93cf52000503cf01dff4931ef8f7ab118ec2cb08fbb59504b5ecbd02b8f79d7195d968a7df21b88f1ecf9714888926000702a401858d02000602a401cb1ec51f0b8f06001902a4010d89010400006413161b12030317012b05080c050e1500090d840119fd0200040006028e011982e8d8bea50f81d8b58be30adcd1b89ad912000c01fc0103c9c5e888f306000601f6010292c3beb8c506000601f0017ce4bfa5ab05000501eb013a9deaab8305001401e60107aff1a2e905000503bb010a01dc010503bb010501d70101bce3ba9505000703bb01a5baa90186ebce8f08000503bb018c99bd55e7b1db4eacfdbf44a2c5f13ef6be8739bacafb30e1e8e31b003501ab01330b9303001a03ab01fc010cff024b88ba89baef0b9327d5098606e9bfbb85ad0580c891d9a102a39593d78f01aed9bf81895bc194e89729cc958cb918fabfedef08a8eacfa5088086989f02d5acddb502bad0b6a301cce7d1d37b8fe9e33ef6be871f8488bf1194d6df08fed28104b7b88902b9e7e971beb568cda321c4931ecf97148fa57c000802800199010006028001df1ec51f0b9306001a03bc01fe010400000107008119f302000d0006028f011987a7a2abf30f84b194cdc50adec7d7ee9f12000c01fd0103ca97f2cfb506000601f7010292f4deafd306000601f1017cfaf0dbbd05000501ec013aa8a3c4a505001401e70107b19acd8f05000509c6010a01dd01050cd9010501d80101bd85a9830500060cd90192bfd9cf018783e6b97b8fe9e35d9cf39b55f6e48d15003901bc012f0b9503001a038d01f2010406011c0419061102070202060a0101010112054b95f5e783d90b9527d7098606eadc9580ab0581bb86ef9702a3c9b1d5b901aef8eaccef5bd1ca8ff129d3d09ebf18fefcf8d908aaa9d2f30881bdf3a902d5e9fbe302bb88ef8501cd8cb0d562000501d10181e3811f89d1891197e0e90980a0b704b89def02baa08f71d2e368e08521ca951ecf971492f326000701d10186df02000601d101e91ec51f0b9506001a02f601f90104000019dd020009000601d3011990a4b6878f0f89e2d3d1890ae2b49795ab06ed95c8f6a718000601bb0103cbbc87dcb906000601b5010293d79e9def06000601af017da7d3c7e105000501aa013abd95f6e905006001a501260b9903001a02f301dc010cf9024bb0eda295ad0b9927db09860583a0f19b8302a4b1edd28d01afb7c1e4bb5bf2b4dfa529e2c6c2cb1987f78ead08ada7da8f0884ada9bd02d6e4b8bf02bbf9e0c901cdd5eed94b000501ce0198acf51f94e29d119df4fd0983bda304b9e9bb02bb90db71fbbf6985c921d6991ecf97149a8f26000701ce0187eb02000501ce0137fd1ec51e0b9907001a02f301ee010400000006000601d301199de093cff90f91ecf296af0ae896f68ffd06f0ebd6e7a118000601bb0103cdb2a7afff06000601b5010294eafe839906000601af017deae7ea9705000501aa013adcc1c2cf05006001a501260b9f03001a03a501bd010ce5024bd9a0baefeb0b9f27e109860585f9d0dce502a5cec7cd8b01b095c4c7ed5ca3d4d6b329f8f7f8dd1995aeaeeb08b1e4e4f90888d4badb02d89c93c902bda38aef01cec48bdf4b0005028001ba9be31fa5bbfb11a7939b0988a8c504bc9aed02bcb9cd72b8c969bdef21e89f1ecf9714a4f926000702800189bd0200060280019b1ec51e0b9f06001a03a501de010300000e0404021305420605280f010b010e0000000412030105301304291c010423000b0393010601dd0119afdabb86b10f9ccff09db70aefeff4de9506f5debed39918000601c50103cffad1ca8706000601bf010296affddfd106000601b9017ec4adc2df05000501b4013b86a6a7d705001401af0107bd8ec9e50500050393014c01a501280ba703001a03e40195010ccd024c8f8fb193930ba727e909860589c5a5b4bd02a79fbfc6b301b192f2f7855ce5a9f59b2a96e4c0f519a7a2da9308b7e0f3b1088eb3a78302da918d8102bf84edf701cfd787e74b000503e401e7afcb1fbbdea311b3bbc3098ee29d04bfb28502be9ae5738a816a88f72280a71ecf9714b3b126000702bf018bd502000602bf01c31ec51e0ba706001a03e401ca010300000a437e04171207020609050311000b07af010602ae0119b8d7cee1cd0fa281afa0fb0af3dcb485a106f897f2c99518000602960103d19ee6d78b060006029001029792bdcded060006028a017ef190af830500050285013b9b98da9b05001402800107bfe19eb105000503d1010a01f6010503d1010501f10101bff9ecbd05000703d101e0b1f101898df28708000503d101d4cea557a08eb34eacfdbf45b5c1f93ffdf9bf39bacafb31cae5fb2dd9fbad2985a3a11fc6efb71de089fd1d8ada911bb5fd9b1a8eff9518cffbc712f7a9a13f003101a5013b01001b01a5011981010cc1024caa86eca4e70bab27ed0986058bab8fe0a902a887fbc38701b1d1ca8ed15d8694c4cf2aa5dae58119b09cefe708badefacd0891a2dd9702db8bc9dd02bff5dfbb01d0a0c5eb7b8fe9e33ffdf9bf1fc6efb711b9cfd70991ff8904c0fdd102bf8bb173b2dd6aaebb228cab1ecf9714bacd77000701f8018ce102000601f801d71ec51e0bab06001a039d01c00103000018f9020009000601fa0119bd9698cf9b0fa4da8ee2dd0af5d2d3d8e706f9b4ccc49318000601e20103d1f0f19dcd06000601dc010297c3ddc4fb06000601d6017f87c1e59505000501d1013ba5d1f3bd05001401cc0107c18ac8d705000503e0010a01c2010503e0010501bd0101c09bdbab05000603e00194fad1970189a68ab17b8fe9e35ee5a88311003901a5012e0bad03001a03d701f8010cbd024cb7c2c9edd10bad27ef0986058c9e84f69f02a8bc99c1b101b1f0f5dab75d96c9eca92aad95f78719b4d9fad108bc9dfe9b0892dab8a102dbc8e88b02c0ae989d01d0c5a4ed4b000502b201899eb91fccb88111bcd9e10993cdbf04c1e3b702bfc3d773c78b6ac19d2292ad1ecf9714be9b26000702b2018da702000602b201e11ec51e0bad06001a03d701bc010400001a09011602090c1b18100c140d090102100000001a07030e01201914020101180312030c030a122c000714010c310110066b0d02202206010c0d000c039a010601f10119cad1f698850face4ada8830afbb5b2d3b906fd8adab58d18000601d90103d3e790f19306000601d3010298d7bdaaa506000601cd017fcad687cb05000501c8013bc4fdbfa305001401c30107c586c7c906ddeee4b50a000a01b901029fa4f6e705000501b40101c181a7f501acafe0f10195c9af890f003d01a5012c01001b01a50118db010caf024cdff5e2c88f0bb327f50986058ef6e4b88102a9d8f3bcaf01b2cef8bde95dc7e9e3b72ac3c7ad9919c2919b8f08c0db8985089781c9bf02dd80c39502c1d7c2c301d1b3c1f37b8fe9e340ab8da71fdd91df11c5f7ff0998b8e104c494e902c0ecc97484956af9c322a4b31ecf9714c9850c8c95068feb038ef901d5e36ffd38ff1ec51e0bb30a9709b10983038101e701a5694d372321150f0b07050301130cad010301a900250101000100
      (by decide) ⟨700, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block39 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1303,2,true⟩],1861,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 260 0x10ed0200050601e50100052f01e10211031c1116011d032d03140201020e0510df021b020729051931070411090704010e0504000010dd2a00050601d90100051801d7021102141d0e2c251209030a0d00052a01c90100050601bb0100050601b30100053b01ab020d0201020131760e0b01090a1d0d0b0110050200001097020a0806011417160403150101013c07040101120510950203000010953600050601830201000010810700050601e90100052101e3020508031c480807094404461a0413010110050fe11600051d01db020100000fd50220041813051415030814240d0c050fd3020300000fd1020c0b060601072819240903010c05022e00430101000100
      (by decide) ⟨930, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_11Block40 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1303,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block39 (.nil))
      35 311 0x12f902040202012f027e0a07011814070c0505100512f71700051b01e5010005018201cf020a0e030507231a4818010a0512cd1000051b01cb0213040509530201011404121205010601100512c91600051b01b7023a040604181812061827070203130102100512b51600053101a902220f181302010119080c0301020208010b011205020000129f0214160230060d1d0a170d02010c05129d020300001293020100001289027206300413010f0201020429070210030301120512874f00051b01eb020d021904180a0e0e02071009180c0c01100511e91600053d01e1020b0b023e03061021020b050402010e0502000011db1700050601d70100052101c502110501030b250e1807020d0c18150301100511c30203000011b51c00050601a301000506019702010000118102010900450101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block41 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1303,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block40 (.nil))
      36 254 0x15c502160d01291f1105100a150f010b010e0515c11500051901b90218080f01182f01181114040402020e0515b51400051701a102130d144303012e03070509040c05159f020300001595020101050101090f0c78230c2e0d030e0515932b00052f01ed0100050601e10100050601d10100053d01cd020404015d011140100216022424030f040201120514c90203000014c1024102030c0e14040c100d0601041425080301120502000014b13800050601ad01000506019d0201000014850700050601d50100050601c70100050601bf0100050601b902010000138702310a151212050118180c09040c0513850203000012fd02012000450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block42 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1303,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block41 (.nil))
      35 334 0x199b021c110710072a06012f010204070c0e0502000019870225010625052f190a030109020c05198302030000182e000501e30118e10273031a18180c0c1c1402100501010e0518df0204100202041415032c0414011d0704080301120504000018ab021a0918082911062c0909010404030e0518a54200051b01ff0211020104300810041415011c0a020a01100517fb1600052101f50100052101e5021f1507010e0a18111f1b070703030101100517e11600051f01dd0100051f01cd022e1a090a0104150317010c2412070e0517cb0203000017b30201000017852000051b01d9021206022101281c1319190a0516d70203000016bb020100001693020c030f07306c0e1830010a0516912b00051f01ff0201000015f102040501045506010b24010d0108030e0515ed0203000015df020216021107280502070e1c020b0506011005023400450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block43 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1303,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block38 (.nil))
      22 2779 0xa0a100b0f1618160101141804010e0f000512010e080b0c021740220c01010b0c0d000903a8012185020004000601d80116f5be898ddd06000601d20109e99acd85f106000c01cc0103a388ef81fb06000701c601fbb8c2cdfd05000601c00172a5a9f4f305000501bb0135ab82bf8b05006501b6012701001b01b60121840110d10244e0ba9ba9970a9b26dd09860de08bd2a1eb06a085a5b2a504cad99bb5f9028ad78cbbb701a08187bda153e89699ff268cb8d1d116edeee49707cfa4f6dd07a9f7bfc706e0c1b98102b8d2bfed02a095e8ab01bbcb8cdb55a291b539d194ef1cb685e70fdbfa87089df0d90487dca1029fb68167f8ed5fe7ab1edb9b1ecf9712b6dd08b09305d2bd02e5b10191000602e801871c93210a9b06001a04af01c201000514f40102020216024401020109022c07040402011212000a04bf010602e2011790b5c49fb106000602dc0109f4e08afb9506000c02d60103a6f5aea98706000702d001fde08298d105000602ca0173abd2b9df05000502c50135e9d9d6d705001902c0010507d0010a02bb010507d0010502b60101aebed7e105000607d001879ca0a57cd1acb308000507d00186abe94fa890cf07000507d0018d97cd3a94f2cb39bacafb2d89b5b729c5e4912985a3a11cd7b9a31b85d3a11ab885c51a8eff9518f6d5d718cffbc7119aef950feeb6c30fd5e5f30ca5bd8f0baaa6f90b98db890981f18b08a7c79d089ad3ed05dea58705a4e7c1059cccd15f002901c7014401001b01c701208b010a0704031009050f12011509020802050101120545b1a0ccde930aa726e909860df0a08facb706a7b1c1949904d08adab9bd028d90c0b1b301a1bd8d848554cad6889b26b99bbdf51788dda59307d89f8cb107b2c5e28306e8b9b6e502bbc1f68102a2e8bcf701bda7c6e75686abe93a94f2cb1cd7b9a30feeb6c308a7c79d048cbf8502a287e568f38160d7f71effa71ecf9712ccb108b9ff05d2bd02e8d501a20006028401c31c93210aa70600190284011085010300000427026f21031615040c020c0c1300051601043572180101010318081002120103011011000b16d9011ff9020004000601d8011794f48e8cff06000601d20109f6d6aacedb06000c01cc0103a7c7b8efc906000701c601fe91a28fdf05000601c00173c283eff105000501bb0135f492eff905006501b601270aa903001a03b901f80110850245bedcaaa6fd0aa926eb09860df2f8eeee9906a8ce9b8f9704d0fdcfcfb3028dc4deafdd01a1dcb8cfeb54db8baff526c0d6cffb178d9aaffd07d9de8fff07b3fdbd8d06e9e2e18b02bbff94af02a3a0f5d901bdcca5e9569785c73aa097c51cdd81ed0ff1c0cd08a995d3048da4eb02a2c08b6987af60ead91f85a91ecf9712cfff08bbd105d2bd02e99b01900006028301cd1c93210aa906001a03b901fc010400001fc1020009000602850117a2afebd5e906000601ff0109fcb989c9ad06000c01f90103a9bdd8c38f06000701f301ffa581f58905000601ed0174859892a705000501e8013693bebbdf05001901e3010503b9010a01de010509de010501d90101afc6939905000609de0188859dbd7db28ddb7b8fe9e356c992e14fe5da974eacfdbf3fbe96a51c003901b6013101001b01b6011fc0010fe10245e78fc381bb0aaf26f109860dfb838db3bf06aca4a9809104d3d6af9195028ee1b8aadb01a2babbb39d558caba78326d788868d179ad1d0bb07de9b9ae907b8a4ceab06eddedffd02bdb6efb902a4ca9fff01bebac2ef56c992e13ac286b31ceddbcb0ffadeeb08ae80f5048fd69d02a3e8fd69c4b961a2ff1f97af1ecf9712dae908c0c705d2bd02eaed01c585679b33eb1c93210aaf019d001901db010fe0010400001da502000a000601dd0117eed7d39d9706000601d7010a9d93a3d5d306000c01d10103b4b18bf1f106000601cb010285eaa0ddf706000601c5017781e0aad905000501c00137c58ae9a105001401bb0107849daf8305000506a5014c01b1012801001b01b1011da4010ed50247cc86f9d7c50ad1279309860ea8e7e591c106c18ca2aaef04e2f7f785eb0295d9b68ea501a6cfa0bbe357a3b5c9fd27d5f5b8f317e6e088c507f7cad89707d0d7dad502c5c7f3c702ac89e58101c3ab929158000501e80181facd1dccadb510af8a9508c9b68b049d98e302aba6836c9ec763e2811ffdd11ecf9713989726000701e801f49302000601e801951c93200ad106001a039901d2010400000e081802090e012c01032e0a06080214000c09e2010601d30117fc93b0e68106000601cd010aa2f682d0a506000c01c70103b6a7abc5b706000601c1010286fe80c3a106000601bb0177c4f4cd8f05000501b60137e4b6b58705006001b101260ad703001a03ad01f7010ec50247f4ba92b2830ad7279909860eb0f283d6e706c4e2b09be904e5d0d6c7cd0296f69089a301a7ada39f9557d4d5c18b27eca6ef8517f497a98307fc87e38107d4feebf302c6ffced102adb38fa701c499af9757000503ad01a3e9bb1ddd879310b8a8b308cea1ad049fca9502accef56cdbd1649aa7208fd71ecf9713a38126000701fc01f5e501d5e3679b35b31c93200ad70e001a03ad01bb010300001ccd020009000601fe011889cf8eaeeb06000601f8010aa8d8e1caf706000c01f20103b89dcb98fd06000601ec01028891e0a8cb06000601e601788888efc505000501e1013883e280ed05001401dc01078c95ace705000506e0010a01d201029fa4f6e705000501cd0101b5d188fb01acafe0f1018ce0eda70181debda17b8fe9e359c9a2d352c7e19520003901b1012f0add03001a039c01cc010ea702489cedab8cc10add279f09860eb8fca29c8d06c8b8be8ce304e8a9b689af029892ea84a101a88ba682c75885f5b8992882d8a5971881cec9c10880c4edeb07d9a5fd9102c8b7a9db02aedcb9cd01c587cc9d57000501eb01c5d8a91dede0f110c1c6d108d38ccf04a1fbc702adf7e76d98db64d2cd20a1dd1ecf9713adeb26000701eb01f7b702000601eb01d11c93200add06001a039c01a601040000120103020e161a1d0202121f02140214000b039c011c95020004000601d301189bc9b5e5a306000601cd010ab0b1e0998f06000c01c70103bae5f5b38506000601c1010289d6e0858306000601bb0178e1cec88d05000501b60138adc6e5f505006001b1012601001b01b1011c94010e930248d2dca1afe90ae527a709860ec3dfa0a39506cdaba5f8db04ebf58ae1870299e3e1fdc901a988d4b1df58c7cad78128a0c4edaf1893c2f4e90886c0fca307df84e9b902caaca39302b0be9cd501c69ac8a57b8fe9e33cf2ec911e84839910cdeef908d9c6a704a592df02afd8ff6dea93659dd520b9e51ecf9713bca30183000701f201f9cf02000501f20135f91c93200ae507001901f2010e8a0104000018020c150c03300e06041802070b04011017000a038a010601dd0118c3fccebfe10edbfdfbf3870ac1d9fd898512000c01cb0103c0c8d4add706000601c501028d91ffb58106000601bf017aab8bafaf05000501ba01398bc9c9a705001401b501079daed2d506ddeee4b50a004c01ab012801001b01ab011b9f010dd30249cbf5ebbfa30af727b9098606d8adcfcbc904f3ffa9a6ad029db9efeec301aba2dcdbf559dbaabcab28e3d98fe518bbe8d6a30893f89ce107ebfa9d9302ced3b4b102b4ba9bc701c8e59fb77b8fe9e33dd8b8db1eb690b310e9c9d308e8888d04aca6f502b3d3d56fa1b166c6c720eff71ecf9713dce10c8c95068feb02fec501d5e36ffd36d31c931f0af70a9709b10983038101e701a5694d372321150f0b07050301130dcf010301af00230101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block44 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1303,1,true⟩],1861,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 285 0x10ef0200050601e70100054601e1020c18100829020301011e120213040e0510df020f0c2c0702161a231006020e0c0504000010df0206631c3b0c0117012c17160205010e0510dd3b00056301d90100051e01d7020104181005030b690f25081002070e1100072a01c90100050601bb0100050601b30100053901ad02010503040b040801302f22020803010210050200001097020f09040e22220b020513180103100501100510950203000010953400050601830201000010810700050601e90100051f01e302070204062a0205176114033107120e050fe11400051f01db020100000fd502030408090747191403010b0507020e050fd3020300000fd1020d0507042b0107111304010f0914030118011205023600430101000100
      (by decide) ⟨930, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block45 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1303,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block44 (.nil))
      35 305 0x12fb02060305180d0b185f1924080d01060207100512f71700051f01e7010005018401cf020d0204010a0509301701301501030e0512cd1400051701cb0205033a0b033206020a0103010c0512c91200051901b902120c241814042e0b0107040102010e0512b51400053501a9021c131918220d01180a0b010506010c0101011205020000129f0204041b181602303d0504022202180c011005129d020300001295020100001289020103160104180809060158130c310316100512875100051901eb021f011814161305031b1b080606020e0511e91400053901e1020f250a1213140401131c010306100e0502000011db1700050601d70100051d01c502181818111e0117100b0a0b020c0511c30203000011b51800050601a301000506019902010000118102010900450101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block46 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1303,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block45 (.nil))
      36 288 0x15c502073029040316020b0409090102050503100515c11700051901b9026d02071a181814040a26090b01040e0515b51400051701a1023c010c1811060b0421030e090c05159f020300001595021209031a0b0d2b011b0c0d0212010301100515932d00052101ed0100052101e3020a0b020114040c0c1404110711310601100514e11600051b01d30100054a01cd02113318180e0a110709100a0514c91000052f01c3020a0c024411070418040e060202050f01100502000014b3020702042311047c0c301602010c0514b10203000014ad30000506019d0201000014850700050601d50100050601c70100050601bf0100050601bb020100001387023c0507181719181811070e0802010e0513850203000012ff02012200450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block47 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1303,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block46 (.nil))
      35 397 0x199d021905022d01081d0c0115031a0707020710050200001989020b14014a011811070405010602070e0519830203000018320005028f0118e302020a130106110502167a300b0c020e0518e1020902020d27140e06041022170c0518df0219051a0414290402010f2001020707070101120506000018ab0206281505081016010111210702090401100518a55500051b01ff0206020202011937095e094819050c0503100517fb1600051d01f702370b04150517191502010d03070118120601120517f51800051501e50208490c0e032e0a01010f0a0517e11000051f01dd0100051f01cd02110718170130180b0b02130401010e0517cb0203000017b50201000017872000051f01d90212150109012d0201320e010403010e0516d70203000016bd02010000169302181a0d0a2b050112021c021402010e0516910203000015ff0201000015f3020a144b050a4823032c200c090c0515f10219015901030102060622020207100e0515ed0205000015df0211070a0e0e1a1d0317011a07010f0e05027b00450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_11Block48 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block43 (.cons rankEight1155Head1201component_11Block42 (.nil)))
      31 1478 0xa9b26dd098601e8d8b2dde6914dc890f4ccdb4acbefb7fbe144e0ba9ba99718eecfe7fecb16f5be898ddd0ef5c9beb2ad06e3febfa2c304cad99bb5f902a1aa958bc101a08187bda153e89699ff29aacc93f716edeee49708a28f9dcb07cfa4f6dd02b8d2bfed68000601d101bbcb8cdb55a291b539d194ef1cb685e70fdbfa87089df0d90487dca1029fb68167f8ed5fe7ab1edb9b1ecf9712b6dd08b09305d2bd02e5b138000601d101871c93260a9b06001901d101218f01010000000aa726e9098601eae9edd594b54ea3a4c786e74ba3c498ecc545b1a0ccde93198bec88a4971790b5c49fb10f878dd1e2c106ebfac889ef04d08adab9bd02a3fe9883a501a1bd8d848554cad6889b29db95dbf31788dda59308abeadf9707d89f8cb102bbc1f6816e000701d401a7c6e77cd1acb307000501d401d7b9a303000501d401a7c79d048cbf8502a287e568f38160d7f71effa71ecf9712ccb108b9ff05d2bd02e8d523000601d401c31c93260aa706001a01d4019501010000208302000aa926eb098601eb97b7beb1bb4eb2bd94e5e94bb292a8ffab45bedcaaa6fd1990dbb8aab91794f48e8cff0f8a83d4ffef06eda4c9c5e104d0fdcfcfb302a4b6edeccb01a1dcb8cfeb54db8baff529e3a1fd9d178d9aaffd08adb9ffb907d9de8fff02bbff94af70000601d101bdcca5e97ce9c4dd08000501d101dd81ed03000501d101a995d3048da4eb02a2c08b6987af60ead91f85a91ecf9712cfff08bbd105d2bd02e99b23000601d101cd1c93260aa906001901d101208202000603a001af26f1098601eca094fa88cd4ee086fe82ef4bddfcd9b7dd45e78fc381bb199fa9c8bd9f17a2afebd5e90f92e5ded7f906f1a2cdf9b704d3d6af919502a5e0efa8bd01a2babbb39d558caba78329fbc6e19b179ad1d0bb08b2a7e09f07de9b9ae902bdb6efb966000601ce01bebac2ef7b8fe9e33eab9a9d1ceddbcb118092e508ae80f5048fd69d02a3e8fd69c4b961a2ff1f97af1ecf9712dae908c0c705d2bd02eaed01c585679b33eb1c93260aaf44001901cf011fc9010100001dad02000ad12793098601f2a6fbf6f6b350e2a9a7d2914dd6acebf7a319f28ef9a7e117eed7d39d970fc4bc95cb8735000701cc01e2f7f785eb02ada4a2a6c301a6cfa0bbe357a3b5c9fd2b859797e517e6e088c508cdeb84e107f7cad89702c5c7f3c72f000601cc01c3ab92910180cdaba5418eb0db1dccadb511e181d315000501cc019d98e303000501cc019ec767d0911ffdd11ecf971398970e000701cc01f49302000601cc01951c93250ad106001901cc011dac01020000000ad72799098601f3afd9b2cdc5518ff390ef974e82979cafd51a80dd89bac717fc93b0e6810fcd9e9fa39132000701d501e5d0d6c7cd02aecea3e2b501a7ada39f9557d4d5c18b2b9dbbfbe317f497a98308d2d8e5c707fc87e38102c6ffced12f000601d501c499af97018195f4a341b38fdd1ddd879311eb84a515000501d5019fca9502b6f0b36cdbd167d091208fd71ecf9713a38116000701d501f5e501d5e3679b35b31c93250ad70e001a01d501ff010100001cd3020100001c9d02000ae527a7098601f5eede9398ef51fa9fb188a54ee8ba8db39f1aa2e8d9e6b5189bc9b5e5a30fe1d8b5f0d309e5ae8ddee504ebf58ae18702b1dafcc3bf01a988d4b1df58c7cad7812bd691e5891893c2f4e908de83c7b50886c0fca302caaca39302b7d8839101c69ac8a50182bf9ec94288edb71e8483991282b58f08f3f1bb04a592df02b6f0b36dea9367d09120b9e51ecf9713bca30c8c95068feb02f9cf01d5e36ffd35f91c93250ae50a9709b10983038101e701a5694d372321150f0b07050301131c9c010200001ba70209090205180126221602130710070e051ba301ef00052101e9020100001a9902160701061816021217060d1a0a0d0b0110051a93020300001a83021d010e0a2b0417011b10020103010e051a813500051b01f9026e0a17380c040c0c0104141204010101100519f70203000019e30201000019c3020124003b0101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block49 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1303,1,false⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block48 (.cons rankEight1155Head1201component_11Block47 (.nil)))
      31 2639 0xa9b26dd098602e5badfb5f98101d6bcecb9fbe747bef9bdfecd44e0ba9ba99716f5be898ddd158fecd7fbbb0de08bd2a1eb0986e5b7fe8704cad99bb5f9028ad78cbbb701a08187bda153e89699ff268cb8d1d116edeee49707cfa4f6dd07a9f7bfc702b8d2bfed02a095e8ab01bbcb8cdb71be918539d194ef1cb685e70fdbfa87089df0d90487dca1029fb68167f8ed5fe7ab1edb9b1ecf9712b6dd08b09305d2bd02e5b101a7000601d201871c93260a9b06001901d201219102000604f901a726e9098602e8deeaeff6e501d8b8f3a9c7a34892fbe397e145b1a0ccde931790b5c49fb115a8d6a3d8c70df0a08facb70991b7a1cac304d08adab9bd028d90c0b1b301a1bd8d848554cad6889b26b99bbdf51788dda59307d89f8cb107b2c5e28302bbc1f68102a2e8bcf701bda7c6e771000501d50194f2cb1cd7b9a30feeb6c308a7c79d048cbf8502a287e568f38160d7f71effa71ecf9712ccb108b9ff05d2bd02e8d52f000601d501c31c93260aa706001a01d5019701010000208502000aa926eb098602e9a4ece4a18b01d8e2f4bc93ed48a0fc9486cf45bedcaaa6fd1794f48e8cff15ace7f0a8890df2f8eeee9909939a9deccd04d0fdcfcfb3028dc4deafdd01a1dcb8cfeb54db8baff526c0d6cffb178d9aaffd07d9de8fff07b3fdbd8d02bbff94af02a3a0f5d901bdcca5e97b000501d201a097c51cdd81ed0ff1c0cd08a995d3048da4eb02a2c08b6987af60ead91f85a91ecf9712cfff08bbd105d2bd02e99b2f000601d201cd1c93260aa906001901d201208402000604eb01af26f1098602eaf6f2c19ffd01d9e0f7f3f9cb48cafda6d39945e78fc381bb17a2afebd5e915b99cd696cf0dfb838db3bf0998c392d2eb04d3d6af9195028ee1b8aadb01a2babbb39d558caba78326d788868d179ad1d0bb07de9b9ae907b8a4ceab02bdb6efb902a4ca9fff01bebac2ef71be91853ac286b31ceddbcb0ffadeeb08ae80f5048fd69d02a3e8fd69c4b961a2ff1f97af1ecf9712dae908c0c705d2bd02eaed01c585679b33eb1c93260aaf01b1001901cb011fcb02000604e501d12793098601dfab8bb08fb54ab983e5afe747cc86f9d7c517eed7d39d9715ffc7ecdeb10ea8e7e591c109b6d5d3969504e2f7f785eb0295d9b68ea501a6cfa0bbe357a3b5c9fd27d5f5b8f317e6e088c507f7cad89707d0d7dad502c5c7f3c702ac89e58101c3ab92916a000501ce0181facd1dccadb510af8a9508c9b68b049d98e302aba6836c9ec763e2811ffdd11ecf9713989726000701ce01f49302000601ce01951c93250ad106001a01ce01ad010100001d8102000ad72799098601e0a98ee7f5934ae384f7fcb147f4ba92b28317fc93b0e681168bfcd2ccf70eb0f283d6e709bbfec7fcb304e5d0d6c7cd0296f69089a301a7ada39f9557d4d5c18b27eca6ef8517f497a98307fc87e38107d4feebf302c6ffced102adb38fa701c499af977b8fe9e33ca3e9bb1ddd879310b8a8b308cea1ad049fca9502accef56cdbd1649aa7208fd71ecf9713a381019f000701cc01f5e501d5e3679b35b31c93250ad70e001901cc011d800200050b9d010add279f098601e1a7929fdaf14b8d868ac8fb489cedab8cc11889cf8eaeeb1698b1b8bbbd0eb8fca29c8d09c1a7bce2d104e8a9b689af029892ea84a101a88ba682c75885f5b8992882d8a5971881cec9c10880c4edeb07d9a5fd9102c8b7a9db02aedcb9cd01c587cc9d0181debda141d7eedf1dede0f111f586f709b18fe90180000501cc01adf7e76d98db64d2cd20a1dd1ecf9713adeb12000701cc01f7b702000601cc01d11c93250add06001a01cc01d501000601cc01e527a7098601e2cf96ea8d994bc587ce84b348d2dca1afe9189bc9b5e5a316a8f7eaf9c50ec3dfa0a39509c8b3adeaf904ebf58ae1870299e3e1fdc901a988d4b1df58c7cad78128a0c4edaf1893c2f4e90886c0fca307df84e9b902caaca39302b0be9cd501c69ac8a50182bf9ec94288edb71e8483991282b58f09b88fd17f000501c701afd8ff6dea93659dd520b9e51ecf9713bca312000701c701f9cf02000501c70135f91c93250ae507001901c7011c9d02000501c7010af727b9098601e5c9a191beb34cc38b85ea9149cbf5ebbfa318c3fccebfe116ce969cc5970edbfdfbf3872b000701c701c2eaec8deb029db9efeec3019deecc83e352d8b481fd28e3d98fe51b000601c70193f89ce104000601c701ced3b4b104000601c7018498f9c342f78abd1eb690b312a0bd8509c7ef9b14000501c701b3d3d56fa1b166c6c720eff71ecf9713dce112000601c70102fec503000501c70136d31c93240af707001901c7011ba70200050885010b8127c3098601e79ba6eebda54d898cfa94b74a8fa0bfabb518dab5bfe3e716e2ee9bd2e10ee9b9d9bbf12b000701ca01c6fcb8ddad029fbf85e695019eff83eaf553a4888dab298980ea831b000601ca019bb3aee706ddeee4b502d185cc970288e6a7e1018591f39543b4a8eb1ed1fba512b196e309d0cefd28000501ca01b5ed9370879767a4b1218e811ecf9713eee712000701ca0181a302000601ca01851c93240b8106001a01ca01eb010100001a9b02000b8f27d1098601e9c1aef0d5ab4deb8fd09cb94aedc2cea99b18f9ebc4e38916ffe9b3ffaf0efca6f6889f34000701ca01cce1f0e6a302a2acd7dabb01a0c99ee1db548dfdea8529bd9ee8ad1b000601ca01a5ecc88904000601ca01d4b2a0d904000601ca0191f0fbdd04000901ca01c8c7cd09dceed307000501ca01b8f79d7195d968a7df21b88f1ecf9714888912000701ca01858d02000601ca01cb1ec5240b8f06001a01ca019a010200001a8502000b9327d5098601ea95b195eebf4e8790b1fa954b88ba89baef1982e8d8bea517888ccd9eb30f81d8b58be334000701e301ceb5dc9fd702a39593d78f01a18381f1af54ac9fbbb129cc958cb91b000601e301a8eacfa504000601e301d5acddb504000701e301a5baa903000901e301cf9ed909e0aec707000501e301b9e7e971beb568cda321c4931ecf97148fa512000701e301869902000601e301df1ec5240b9306001901e3011a840102000019f9020501013e03060b0e1a020e0402010e0519f70203000019e502000b9927db098601eb93b4cdd49d4eb191c4c6df4bb0eda295ad1990a4b6878f1794c1b38cf90f89e2d3d1894e000701c701d0f3bdb5e502a4b1edd28d01a1d9d6c8ed54d9d1f5b329e2c6c2cb1b000601c701ada7da8f04000601c701d6e4b8bf04000601c70192f4989b04000901c701d9a1ab09e5ceb507000501c701bb90db71fbbf6985c921d6991ecf97149a8f12000701c70187eb02000501c70137fd1ec5240b9907001a01c701e401020000000b9f27e1098601ec91b885b9fb4edb92d793a94bd9a0baefeb199de093cff917a0f698fbbf0f91ecf296af09839fbfb9f304d3b19ecbf302a5cec7cd8b01a2b0aba0ab558784afb529f8f7f8dd1580c9a6a508b1e4e4f9078098b7b702d89c93c9029fa4f6e70193c2f68d489bf3c925ea85d712e3a3fd09eaeea304e8a1a702bcb9cd72b8c969bdef21e89f1ecf9714a4f90c8c95068feb0389bd01d5e36ffd389b1ec5240b9f0a9709b10983038101e701a5694d372321150f0b070503011319c5010101ca003b0101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block50 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,1,true⟩],1879,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 1900 0x3170a0c032b0401181203030f02070f000909df0110d902000ed72b97098613debff4ea8508fcb4a9bbeb06ca95a6f8d702fee6e393f901e5d7a1f2af78a7cedab136d7e9cbff20e7f2c7990af7fbc2b30ac2ac89e909daedf9f503c0e483a3039ea4d3a701c0aaef8f70feadff3b97c2e15d000501af019286c9089985b707000a01af019aa35faf852c93d71ec99512f6930e000a09cd01dc9902000601af01210ed703001a01af01d80102000010cd02000ee12ba109860982c2d1aaed06ced2fff4e10380ebc5e3cf01e6f3dd88c978f9c990d736fd89fbf920fe9fcaaf0affb598e50ac9c19cdf09e1bccdb303c395def503a0beef9101c1adf1e971cba9f958000901ac019d85ff0899ffb307000901ac0195fff55faf852cb1e11ec9951383850c8dc912000701ac01ddaf02000801ac01e101001a01ac01cc0100050487010eed2bad09860989edb4b08906d483b7bced0383a4bc908301e8afbdd6b579dbf5d1eb37a9e482a5219988e7e30b88adcda10ad28de6d309e9b4cb9703c684ccf103a391c3dd01c2cb8ed572a7d8a54f000901ac01aa9ef308a0d59707000901ac0196f9f15faf852cd5ed1ec9951392c10c97b512000701ac01dee302000801ac01ed01001a01ac01bd0100050481010ef32bb30986098dc2e5f2d706d6dbd3a0f30384c0f7a69d01e98dadfdab7a8d8bf2b537c09185bb21a6bdb6bd0b8ce9e7bf0ad6b48bcd09edb0ca8903c7bc83ef03a4baee8301c399dd8b72d5efbb4f000901af01b0ebad08a4808907000a01af01b6ef5faf852ce7f31ec995139a9f0c9cab11000701af01dfbd02000801af01f301001a01af01b501000505c601af02000ef92bb9098609919897b5a506d9b3ef84f90385ddb2bcb701e9eb9ea4a17abea292ff37d6be88d121b3f285970b91a681dd0adadab0c709f1acc8fb03c8f3baed03a5e498a901c3e8abc1738486d152000901a601b7b7e708a7aafb07000901a60197f3ed5faf852cf9f91ec99513a1fd0ca1a112000701a601e09702000601a601200ef903001a01a601ae01020000000f8b2bcb098606e1bcc2b18b0389b2e3ff8501ec84ef99837bd1e4f4dd3899c5929321dc8ff1a50b9edad0b70ae7cd9fb509fda0c5d103cd99dfe703a9e0979b01c5d496e3748ecc934f000901a601cb9d9508b1abd107000a01a601aae75faf852db08b1ec99513b9970cb08311000801a601a501000801a6018b01001a01a6019901010000000f8d2bcd098606e2afa0fd8d0389e6f7dbe301eca494d0d57be296ffcb38a0fee8c521e0cc8bc30ba099aec10ae984d6b309fec9eff703cdd6f29103aa98cffd01c5eeb0f5749dfe4e000a04bb01cdb6d308b2b9f707000901cb0199bf915faf852db68d1ec99513bbe10cb1d512000701cb01e2c302000601cb011f0f8d03001a01cb019701010000060d03020c010c602b0302010c12000502f3010606121305100817072207011801100f000b02f1019d2bdd098606e9c595dd9d038d8895c1d301ee9ec08de57ce5a7d6bb38dccc9bd52284adddb30bac8f9f910af4c08ea330000601a401addc968d01c7c08285759991d50d000901a401df82c308bbaca707000a01a401e1e15faf852de69d1ec99513d0b10e001401a4019d01001a01a4018501010000108302000f9f2bdf098606eab7f4a99f038dbca99eb101eebde5c5b77cf5d9e1a938e485f2872288e9f7d10badcdfd9b0af5f7c5a13a000601c701ae94ceef01c7da9c9775a8c4870d000901cc01e19c8108bcbacd07000901cc019af68b5faf852dec9f1ec99513d2fb0f001401cc019f01001901cc0110820102000011010f021914041305121e2901010501100000001101190512062b1d1206110104030e29000a0596010fb52bf509860391fa829abb01f19681a9bd7eaa80d8e339b680a8ad22ba80989b0bbe8088890b85d9a28b2b000601a301d79de0d904000601a301c9fabbdd5e9fc6c508000801a30110f9b4ab08c8d7ef08000901a3019cd5d95faf852eaeb51ec99513efa90f001401a301b501001a01a301eb010100000fe502000fbb2bfb0986039396bdb0d501f1f3f1d0b37edb96f9ad39ccadabc322c7b4e6f50bc2bca2a70b89ffc785340006019d01d8d597d7040006019d01cac98a935ec49eab080009019d018080e508cc82e107000a019d0192d75faf852ec0bb1ec99513f7870e0012019d011e0fbb03001a019d01e4010005019d01dd02000fc32c83098601f2f187aefb7f9cdfa4e539ea94858b22d9a5cfed0bc8b79acf0b8fdda2fd280006019701dac9e0ff040006019701cbb1f2db5ef593b308000901970188e6dd08d0bbf90700090197019de3ff5faf852ed8c31ec9951481af0f00120197011d0fc303001a019701dc010200000fd702000fc92c8909867fcdf5c5af3a80c188a122e6da9ec70bccf3b4ed0b9483c7f706dcc5ba8f03dc8197fd029eecbe8501cc80c1915f99eb9939afa6811a89eeaf118fb39708d3e6eb03dceb99029e8d8f019ea0fd5faf852eeac91ec99514898d0c8c95068ed102e3df01d5b96fe732e91ebf1c0fc90a9509b10983038101e701a5694d372321150f0b07050301130fd601020000010700810fd30205020101043c0c74030501080c050201b200330101000100
      (by decide) ⟨939, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block51 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,1,true⟩],1755,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block50 (.nil))
      30 2245 0x128d02000ddf2a9f09861ee5f4e8c6db12bd92f1f79d08b388cb87d30694b0fba7df02e6adc3d7f101d781dbe7f770d091cee93398e58cc71edbd6a1910a9ec7b5db09ecaea6e106dcc5ba8f03a48fb7cb01e8d99ce97af7d1b93c829a9d219f848f10af92e566000d01bc018bd6cb5faf8529aadf1ec9950c001702f401df01001901bc01128c0200080a9901000df12ab109861f8ea089a3b512d5acebfbd308be88dfcfbd069cb9ced3f102ea82f59abf01d99bacdcd971e3d4b0c733dbec96891f83f48d9f0aabfc84b509f9a195cf0997b28ce303a8b5dcc50387e684a101b5f2b9f973e08dcd39afa6816000050ee401c4cb8b03000e01bb018dc55faf8529e0f11ec9950b001501b801220df103001a01b801ed01000505f601e502000df72ab709861f9bd99497d312ddb5bfa7e508c1de91928b069f91eab7f702eb9fb0b0d901d9f99d83cf7294ead19133f299999f1f91a8dbf90ab0b89ed309fdc7bac9099bae8bd503a9ed93c303898faec701b6c188af6b9bbb9f5e001a01d901cac354d59329f2f708000e01d901080aba010df702001a01d901e4010200000a020c052f07133f020910070c0000004301011b0e0a0501121107120618150425000b08de010dfb2abb098612e2e5f6eff108c49787bebf06a0f7a7cffb02ec87d7ea9501dab7e7f2f372b5cee6ed34818cc6831f9aa190b50ab3b5dae70a80b6a8c5099e80e0a103aae7b897038a80a08b01b6f5bcd36bbaa08355001901b6018df39754d59329fefb09001701b601fb01001a01b601dd010103000705cc01db02000dfd2abd098612e5be92d3f708c5b3c2d4d906a1ea869bfd02ecbbebc6f301dad78daac572c680f1db3488c69cb51f9eddaad30ab4f4b8f10a81eddfc3099faa8ac703aba4cac1038ab8d8ed01b78fd6e56bc9d2b558001901af018e87c154d5932a84fd09001601af010dfd02001a01af01da0100060a9d01892ac9098612f5cfb9ac9b08ccdea5d9f506a79abde48902eef4e1f3a701dc92edf8b173a8adb2ef34b5a0a2e11fb9c6c8870abdecedad0a8abaa9b709a7a288ab03ae93b8bd038d8badb901b8acf3d16ca680e154001a01b20181bd54d5932aa98908001701b2018901001a01b201c70101000011b902000e932ad30986138388c4a0b908d2eccdc8f706abd896e09302f0f9c4c2fd01ddafa98ecb73faa7e99534dac0d2db1fcff3cb9d0ac5a6c3df0a91cfbcad09adf0dbe903b0c5948f038fa5c9a301b9aff6ab6cf2fcdb39afa661000604c701d2db02000e04c7018fe78f54d5932ac79312abf30c000607bc010501b5010704ca01200e9303001a01b501b80102000011a702000e9f2adf0986139399eaf8dd08da97b0ce9306b188cea89f02f3b2baefb101deeb89dcb774dcd4aaa935879ad9871feadce8d10ace9ef89b0a9a9c86a109b5e8d9cd03b3b4828b0391f89def01bacd93976dcfab8739b5dfd962000501b901d4bd8103000d01b90190e18b5faf852aeb9f1ec99512adfb0c8c95068fa902e3df01d5d11b000801b9019f01001a01b901a601000804ce01119b02000ea72ae70986139dfada88f508df899da6fb06b4d3c8d8a702f58389e2a901dfe89fbaff759e9cd5e135a581b2cf1ffccdd1c90ad499f0c30a9ff9e29909bb8e82e503b5a8cbb30393da80f701bbb5fbdf6e8cf4cf39d680915d000501dc01dda2f903000d01dc0191b2b35faf852b83a71ec99512b8a30c8c950692e102e3df01d6c91b000801dc01a701001a01dc019a0102000006110115082b160e0c1803160c0000000e0518100601012d02190903110112011026000a08c4010eb72af7098613b3bcb8a9a508e8ecf6d8cb06bbe9bdb8b702f8a4a7c89901e1e2caf88f76a1adacd135e0cee5df20a0afa3b90ae08fe1930aabb59a8909c5d8d59503b991de8303979dc78701bd87ccef6f8887df3a96c18159000501b901eeeee903000d01b90192d5835faf852bb3b71ec99512ccf30c8c95069914000502f201d8b902000801b901b701001901b9011183010104000701b901f102000ec52b85098613c6a5fae5cf08f1b494f48106c28cd3ccc502fb91b1d1ab01e3bdd0fdcd77948bf8d33694e2c2bd20bfd4db8b0aeac6f3d90ab5b99afb09cef9fd9f03bcbddea9039aa8d4b501bebf83ed6ff3e8bd3acef9e31a89eeaf0ffea19b64000d01b90193e3a95faf852bddc51ec99512def90c8c95069fd315000501b9018b01000801b901c501001a01b901f0010200000107008110e902000ecb2b8b098613ceaece91e108f589c6b6cf06c4e4efb0cb02fcadece7c501e49bc1a4c377c5a2999d36ab8fc5d320cd89a9e50aef838df70ab9dfbff509d2f5fc9103bdf595a7039bd1fedb01bf8dd2a370a1ffd33ae7928d66000501b20184edd503000e01b201a0a75faf852befcb1ec99512e6d70e000a01b201dae502000801b201cb01001a01b201e801000602e701cf2b8f098613d3df85d9ed08f7c2bce38306c6caacc8cf02fd9694a18101e4da8c93e777e686aef936ba82f2b720d681dea10af280ca8b0abcceadf109d5c8d0dd03beefb9fb039cc2f09f01bfc286c770c0e4b73af7a2a958000501b50189a0d103000e01b501c8fb5faf852bfbcf1ec99512ebeb0e000b01b501a101000801b501cf01001a01b501e30101000010e102000ed12b91098613d6b7a1bdf308f8def7f99d06c7bd8b94d102fdcaa7fddf01e4f9b1cbb977f6b8b9e736c1bcc8e920dabdf8bf0af3bfa8950abe85e4ef09d6f1fb8303bfaccca5039cfba98101bfdca0d970d096e93affaab762000501b2018bba8f03000d01b20194dda55faf852c81d11ec99512eeb50f000b01b201bf01000801b201d101001a01b201e001020000000ed52b95098613dbe7d985ff08fb97eea5d106c9a2c8acd502feb2cfb79b01e5b7fcbadd78979ccfc336d0aff5cd20e3b6acfb0af6bce4a90ac0f4d2eb09d9c4cfcf03c0a6f0f9039dec9ac501c090d4fd70eefbcd3b8fbad31a89eeaf108fed8b089985b703dceb99029e8d8f019585f95faf852c8dd51ec99512f3c90c8c95068ed102e3df01dbfb6fe732e91ebf210ed50a9509b10983038101e701a5694d372321150f0b070503011310db010101b500390101000100
      (by decide) ⟨877, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block52 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,1,true⟩],1637,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block51 (.nil))
      28 2268 0x148902000ce529a509861cd4c1b5b5f911998dd3a0af07e8c0b1bda105ddd9f18ae502cdc090bf8b01c88cf0a5ed68e8a2b8b32fd2a6f6dd1ccafde0eb09c3d4caf90994f98cdb08bae4fbff0386fdd9c902e8f6fed501d8c7b2b36ad0e9f139afa6811ef7f4f567001101ce0181fec954d59326bbe5178aa30c000701ce01a68502000b01ce01e501001901ce01148801020000090402014406651102040d1d1a1300090da00113d902000cf929b909861d81aaaf8edd11b3ffe988eb07f4dd819ba505e6d5a382f902d1c9d5deb701cac5e6d2a16a8c97a4ff309ce7d6d11cf7d7e79709d2c7f7dd09a3a3b2c708c882a2fb038be190ed02edabb6a901db9a86ff6bf7cab55f000501b801a8a5c903001101b80183c9ed54d59326f7f917aeaf0c000701b801ab9902000b01b801f901001a01b801d80102000013cb02000cff29bf09861d8ee3ba82fb11bc88bcb4fd07f8b2b2ddf305e9adbee6ff02d2e690f4d101cba3d6f9976abdadc5c930b394d9e71d858cb5f109d78491fb09a7c9d7c108cbfea1ed038d98c7eb02eed4e0cf01dbffd3c96ca9cde364000501b501b6e7af03001201b50186eb54d5932789ff17b9990b000701b501ac01000b0d99010cff02001a01b501ca01000511bc010d8329c309861d97deebfb8f11c1b8f3fd8907faeba98aa705eb92fbff8302d3ceb8ae8d01cbe2a1e8bb6ade91dba530c28886cb1d8e84eaad09da81ce8f09aab8c5bd08ced0f6b9038e92ecbf02efc5d29301dcc3b1a56ccafad75b000501b501c0bdf303001201b501afbf54d59327968317c0b50b000701b501ade302000b01b5018301001a01b501c10100060393018529c509861d9c9cc4f79911c4918fe18f07fc87e4a0c105ec85dacb8502d482cc8aeb01cc81c7a08d6aeec3e69330c9c1dcfd1d92c184cb09dbc0ac9909abeffcbb08cffaa0df038ecffee902effe8af501dce5a0936cdbd19139afa6811fc5a9950fd2dbe966000d01de0184c3e954d593279c8517c4830c000701de01aea502000b0aaf018501001a01de01bd010100001e04140612050d1905181605020c04041000000005010319030f061503482709062a0e0b102a000a0eab010d9d29dd09861dd280f0c89111e4b3dd91d7088addaaaaf905f6e6c9db9d02d8f4b8e3d301cef988bbe56cb39ce8bb31a2f5e9d51dc893bfb309edb1959109bd8990a343000601b00194addae101dffbd2bb6ea3dec939e1fad71fffb0ad0fe0c4af19000e01b001b7e154d59327e49d17efab0b000701b001b4bd02000b01b0019d01001a01b0018901000601b001a129e109861ddafca2c0a511e9e494d9e3088d96a0d7ad05f8cc86f3a102d9dce09d8f01cfb7d3ab896cd480fe9731b1e996b91dd18bf3ef09f0aed1a509bff7fe9f42000701b001a7ffb501e0bfb0976ec58bbd39f3b6e3208986f10fe5a69b18000e01b001e0b554d59327f0a117f6c70b000701b001b5c102000b01b001a101001901b001138102000602e401a329e309861ddfb9fbbcaf11ecbcb0bde9088eb2dbedc705f9bee5bfa302da90f3f9ed01cfd6f8e2db6ce4b3898531b9a2eceb1dd5c88e8d09f1edafaf09c1afb59d42000601b40195e591df01e0e19f856ed5e1f739fc94e9208df2930fe7d79119000d01b40186f4df54d59327f6a317fa950c000601b40103b68303000b01b401a301001a01b401fd010103000807a701ad29ed09861df5eeb8a8e111f9f5bbb2870894c183dcc905fdfcbebbad02dc95d6c9c301d0f3b3f8f56db6adbfab31dec39ce51debf591a309f9a785e109c8c4c89342000601b0019896edb101f4f48eb709000501b001a7eb8720a68abd0ff3cbdf0b000d01b00187dab154d5932894ad188c9b0c001401b001ad01001a01b001e9010006038a01b929f909861e90e0ce919d128a86e28aab089bebe6e1e50683acf683b902dececcf5f701d2af94c6e16e98da80bf328b9da3911e86deaed70a829fba9d09d191928742000701da0185dbad01f6d09d9b08000501da01dc9fab20c38e891081f1a30b000e01da01d4ad54d59328b8b918a1ef0b001401da01b901001a01da01d10101000003370c021e04181803160a0000000b0e0107111c181205131e1701010e220005010107049f0100000dbb29fb09861e959ea78da7128cdefdeeb1089d88a1f7ff06849fd4cfbb02df82e0d2d501d2ceb9feb36ea98c8bad3292d6f9c31e8b9ac8f50a83de98a709d2c8c98545000601b0019bc2edd701e3f7d1ad7af7d1b93ae4fdb120c7f9ab1084a29919000d01b00188e8d754d59328bebb18a5bd0c001201b301200dbb03001a01b301cd01010000000dc52a8509861eabd2e3f9d9129a9888e2cf08a396c9e7810688ddadcbc502e187c3a2ab01d3eaf594cd6efb86c1d332b7f7a9bd1ea1c7cc8b0a8b97eed909d9dddbfb49000601b6019df4c9a901e5a0fbd309000501b60190d3cf20e091d5109096e70b000d01b60189cea95faf8528dcc509001a01b601c501001a01b601bb01000502ed01ad02000dcd2a8d09861ebdc9c7ea8112a4f8f7f2e708a888b6bfe9068ca8a7fbcd02e2d89295a301d4e88af3956fbcceed8b32d5de83851eb3b8b5830a9192e78109dfbbb7f346000601b7019fe992d101e6a8b78b09000501b701b3cbe720f3bedd1099dabf0b000e01b7019fd15faf8528f4cd08001a01b701cd01001a01b701ac0102000001070081000dd32a9309861ecb82d2de9f12ad81cb9ef908abdde882b7068f80c3dfd302e3f4cdabbd01d5c5fb9a8b6fede58dd532ec8b869b1ec0ed83dd0a95cf819f09e3e1dced4d000601b601a1a0c9cf01e78e83d509000501b601cde5f9218280c310a0eda10b000d01b6018adccf5faf852986d309001a01b601d301001a01b601a101010000129702000dd92a9909861ed8bbddd2bd12b58a9ecb8b08afb399c5850691d8dfc3d902e59188c1d701d6a3ebc181709efbae9f3382b889b11ecea1d2b70a9a8b9bbd09e88881e706dcc5ba8f03a2d880cd01e7f3d09f7af7d1b93be8808b2190c2a910a88083089985b703dceb99029e8d8f018b99cd5faf852998d91ec99512abf30c8c95068ed102e3df01d5b96fe732e91ebf210dd90a9509b10983038101e701a5694d372321150f0b07050301131296010201b900350101000100
      (by decide) ⟨818, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block53 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block52 (.nil))
      23 1696 0xcab28eb09861bd2c4a1a7d710cb8fadcb810becc1e9da9307c586fdb9af05c3dab9eeab02c1d7d4bde501c181b2d8a3658cf5fdbd2dfa9eadb31bc9abe8850998b9a2d708ebb1d2954a000601e101f990c68704000701e1019a878703000901e101c9869309f99a8907000501e101db9eb17db1876fa881258dab1ec99516a1cd12000701e101afe102000601e101d71ebf220cab06001a01e101a5010100001b01062c121502061107011b090d0e0000000f1301110e122d03060834070c24000b038b01af28ef09861bdbbfd39feb10d0bfe5938d0bf0adc89ff707c7bff3e5e305c5bff786af02c2bffbf7a101c1bffdc7c765adda93992e8991da971bd2a49cc1099bb6deeb08eea0c09106dcc5ba8f02fa8aeadb029eecbe850195cab7db4e9dcb8d28fd9b9314cfdbf709fcb6f5059bc9a302dc8efd7dd9db6fcc8d2599af1ec99516a8e90183000701ba01b001000607d6013deb1ebf220caf07001901ba01159902000607d601bd28fd09861bfaefc284b110e3a9a7cfb70bfde6d3949507d08792819905cbe38d9abd02c5ad8680b301c39b83cd8566a0b8df9b2ebda5b6f51bf1c9d49309a5edf1b108f8a4c18308a0aaae8702fdb6eb8102e08e8fad01d3a2899b6883a8e960000501d20181a4a703001001d2017ee88154d59325c3bd16c28b0c000701d201b4d702000501d2013eb11ebf220cbd07001a01d201f101000507d10106131a0c2108011d130c0a01020d000c01d201c1298109861c83eaf3fcc510e8d9df97c30c81d2b1d9f907d2c088adcd05cdc8cab2c102c695adb9ef01c3d9cebca966c19cf4f72ecc98e3d91bfac288cf09a8ebadc508fb93aeff08a2fd82d302feb18fd502e0ff80f101d3e5e6f768a4d5dd39afa681208bc5f368001101d20190d554d59325cfc116c9a70b000701d201b5e302000b01d201c101001a01d201e50101000004100202110746020a08012c09010e14000b07db01c7298709861c91a3fef0e310f0e2b2c3d50c87b3ffc2cf07d695b9f09b05d0a0e696c702c7b1e8d08901c4b7bee39f66f2b395c12ee2c5e6ef1c87f6d7a909ada7c7e308ffb9d3f908a6f981c502ffe8c6d302e2a8ab9701d4cbb3c168d6d98b60000501bd01afabf703001101bd01cdd354d59325e1c716d4910b000801bd01a701000b01bd01c701001a01bd01d50101000014d102000cc9298909861c95e1d7eced10f3bacea7db0c89a9eee5c107d7b1f586b505d193c4e2c902c7e5fcace701c4d6e49af16782e5a0af2ee9ffbda11c8cb2f1c709aee6a5ed0980f18af708a8a2abeb0380a5d8fd02e2e0e3f901d4eda2af68e7afc56a000501ba01b4979903001001ba017fe1fd54d59325e7c916d7df0c000701bb019ee902000b01bb01c901001a01bb01d001020000000ccd298d09861c9edd89e58110f8eb85efe70c8d95cdaba507d9eaebb2e905d2f981facd02c8cea3e6a301c595af8a9567a3c9b68b2ef8f2ea851c95aba68309b1e3e2810983dff8f308aaf580b703819ffdd102e3d1d5bd01d5b1808b6988dcb967000501b501bdeddd03001201b5018ad154d59325f3cd16defb0b000701b5019fed02000901b501220ccd03001a01b501c501000504de010cd3299309861cac9694d99f1180f3d99bf907ddc09cf5b705d5d19dded302c9eadefcbd01c5f39fb18b67d4dfd6d52f8f9fed9b1ca2dff4dd09b69ffc9f0988869ded08aef0ffa90382d7b4cf02e4faffe301d696ccd569badfe75b000501ce01ccafc303001201ce01c7cf54d5932685d316e9e50b000801ce01b301000b01ce01d301001a01ce01b5010100001005020304300c1c0416190d0c010e14000701dc0114b102000cd5299509861cb0d3edd5a91183cbf4ffff07dedcd88bd105d6c3fcaad502ca9ef2d99b01c692c4e8dd67e591e1c32f96d9c3cd1ca79c8efb09b7dedaa90989bdd4eb08b09aa9cf038394c6f902e5b3b8c501d6b8bbc369cbb6a15f000501db01d19ae503001101db0180dbf954d593268bd516edb30c000701db01a1f502000b01db01d501001a01db01b0010200000f07050107132a2f1f020a0702040e000000010d240b6719021332070a22000a01bc010cdb299b09861cbe8cf8c9c7118bd4c8ac9107e2b289ce9f05d99c988edb02cbbbadefb501c6f0b58fd36896a8828d2fad86c6e31cb4d0ddd509bc9af4c7098de3f9e508b496a8c10384cbfdf702e6dce2eb01d79e888d69fdb9cf39afa6811edfdccb0fd2dbe9089985b703dceb99029e8d8f018198f754d593269ddb16f89d0c8c95068ed103a3bb01d5b96fe732e91ebf210cdb0a9509b10983038101e701a5694d372321150f0b070503011314a1010101b200270101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block54 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,1,true⟩],1493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block53 (.nil))
      26 2214 0x1000601d5011a91e7afd0a90fd7be82fcff0b99f5b8fded0790bf8cfed1059d94d6a9d503ddfcbdd4cf02b09584aa9b029ee4a4ffc901b6bfe8ffdd0182adcaffe73c00050199013ceacdd59f050061019401260bd503001a03ce01d1010bf3024eb5b68ef0fb0bd5289509865fcc8caac32bb9eeaacd1a898efffb08d8afd5a908ade295eb02e4cbb1f902c99787c501d5fa84af018d89f0f947a8d6e520b5b38b13b9d1ed0a988cb34e000502ba01c8a9cf76c6f96db8c5238ad51ec9951586b312000702ba01989f02000602ba01a91ebf1b0bd506001902ba010be801030000080202182a1918040118070d04010e0000000f210f08012b050e0703180e0103020528000c049a01db289b09861a9fa0bac4c70fdfc6d6a9910b9fd786e6c3079494bec19f059fecf28ddb03dff2acf7c102b1b1bfc0b5029ff7e7e1a701b79dd9a6d30182f0d289a95ffda2cb8d3d89f38cf12bd09bade31a96c3ced508dcebefc708b288bae507dfc195c1640006029901e682e8f702cac0b1eb090006029401d6e88be101c6a6d18d01ac8df2830199b888b3018dd2b9f77af7d1b961d29ccf5a91c7e34e9dcb8d47cdaecb428cf0af39afa6813392d8912f9bbdfd20c689c513c3d2c30a9dab9d48000501e001c9d2c17783f76df0eb239cdb1ec99515919d12000701e00199f102000501e0013ac71ebf340bdb07001a01e001b90101000011230205120118180402100218190e14000901f401178b02000be728a709861aba92d0ad830fefd7fd81b50bab9aa2b7ef079bbfa1c6bb05a59da9d5e703e3de8bbda502b3eab5ece902a29eeda4e301b8d9b9f4bf60dfcf8ca12bfcf5b48f1ab1acec8908e5e4a48308bad584d959000601f101e8f1d6f304000601f1018ee3cbf34896de9720e7b6b913d7d3ef0aa7e8f114000501f101cca4a577fdf36ee1b723c0e71ec99515a6f112000701f1019d9502000601f101831ebf240be706001901f101178a01020000160206180547130111070c0104080e00000008110717011863130206121805120127000c04f6010bf328b309861ad584e695bf0fffe9a3d9d90bb6ddbe899b07a2ea84cbd705aacde19df303e7c9ea838902b6a3ac999d02a4c5f2e89f01ba959ac2ab61c1fbcdb52ca9cfbabb1acc9689bd08eedcd8bf08c3a1cecd55000601c201ebe0c4ef04000601c2018ff4ddef48e08de32188e3ad13ebd59b0ab2a6130006099f01cef68978f7ef6fd28323e4f31ec99515bcc512000701c201a0b902000601c201bf1ebf240bf306001a01c201dd0101000016c102000bfb28bb09861ae6fbca85e7108aca92e9f10bbeb4fb94e307a7dbf1a4bf05ae98dbcdfb03ea91d3dca102b7f3fb8c9501bb92b0a0f36283c3f8ed2cc7b694831ade86f2b508f4d7d0e708c8ffaac558000601bf01edd58e9704000601bf0190d5bf97499182eb219f81a513f980e30ab9a4fd14000501bf01d0d7a179c997709d8b23fcfb1ec99515cafd12000701bf01a2d102000501bf013be71ebf230bfb07001a01bf01c001000606a4018728c709861b81eddfeea3109adbb9c2950bc9f896e68f07af86d4a9db05b3c993968703edfdb2a28502baacf1b8c901bcce90eedf62e5f0ba812cf4909aaf1af8f08fe908fdd085a308d1cbf4b94e000601e901f0c3fc9304000601e9019df8c7bf04000901e9018d828f0ac3e2d107000501e901d3a9857ac393718dd724a1871ec99515e0d112000701e901a5f502000601e901a31ebf230c8706001a01e90197010100007501020c1704092b0202010402121803090d12000000100918181811020206080805180c0c01102c000b069a018d28cd09861b8fa6eae2c110a2e48ceea70bcfd9e4cee507b2dc85eca905b6a1aefa8d02bbc9accee301bdac8195d5639786dacb2d8abd9dc51b86a4dec309828c9fc108d5f299b348000601bc01f1fbb39104000701bc01c795f503000901bc019782e50ac981bb07000501bc01d4d1f77b809171c5fd24b38d1ec99515ebbb12000701bc01a7c702000601bc01c11ebf220c8d06001901bc0116830101000015f702000c9128d109861b98a29cdad510a894c4b6b30bd3c5c394c907b594fc98dd05b886ec929102bcb1d4889f01bdeacc84f963b7eaf0a72d99b0caa91b8f9d92ff098589dbd508d8e187af53000601c001f2f5d7e504000601c0019efbca9904000904de019dd8c90accc0d707000501c001d5c2c37ba8e571ebc124bf911ec99515f2d712000701c001a8d302000601c001d51ebf220c9106001a01c001f6010200000107008115e302000c9728d709861ba5dba7cef310b09d97e2c50bd9a790fd9f07b8eaaddbab05badf87f69702bdce8f9eb901bec8bcabef63e98190f12dafddcdbf1b9cd1e1d90989c5f5f308dd87aca956000601b901f4ad8ee304000601b90193a893e34abc9cc721ecea8914a7d99f09e989ed14000501b901d6ebb57be5e36df3c524d1971ec99515fdc112000701b901aaa502000501b9013cf31ebf220c9707001a01b901e201020000000c9f28df09861bb7d28bbf9b10bafe86f2dd0be0fece88e707bddc9ab49305beaa82a69f02bf9ede91b101bfc5d28ab764aac9bca92dcdc4a7871baec2cad1098fc0ee9b08e2e588a14f000601e501f6a1d88b04000701e50188f58b4aed91cf2283888114b584e709efc3c513000501e501d8cccd7cb78b6ebbdd24e99f1ec995168bf912000701e501acbd02000601e5019b1ebf220c9f06001a01e501c901010000461a1107181303010104060805011803050e0201140000000f0e051a45020425170a0a28000a01c0010ca328e309861bc0cdbdb7af10c0aebebae90be4eaaccecb07c09590e0c705c08fbfbea302c08785caed01c0849cf9db64cbadd2852ddcb7d3eb1bb7baff8d0992beaaaf08e5d3f69d06dcc5ba8f02f79bfcdf029eecbe850194b9a5df4e9dcb8d28fd9b9314bbdacb09f2e0b1059bc9a302d9bd997cdfdf6edfe924f5a31ec9951693950c8c95068ed103adc901d5b96fe73daf1ebf220ca30a9509b10983038101e701a5694d372321150f0b070503011315bd010101b6002b0101000100
      (by decide) ⟨746, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block55 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,1,true⟩],1433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block54 (.nil))
      20 3264 0x809010135100806121607151004020f000c09c4010601d801198bacc2c5fd0f86e7c1c3cb0ae0a5aee79106ebe99de4c518000601c00103cae1e4f7db06000601ba010293a189ae9d06000601b4017d8f84a0d305000501af013ab1d7a8eb05001401aa0107b3eda1db05004c01a501270b9903001a03a101e9010cf9024ba285c7d1f70b9927d909860582a2c0c19902a3f8b4cc9701af9585fac15be0ade4df29daac8af1198380ecf708abd5cefd0882e3a4a702d6a18c8d02bbf9e0c901cdadbabb4b000503b00198acf51f8ed2c7119df4fd0983bda304b8f9c102bb90db71e58d6985c921d6991ec995149a8f26000701fc0187eb02000501fc0137fd1ebf1e0b9907001a03b001f40100050aaa01cb0200030006028d011998e5cdba9b0f8ef094efdd0ae686fccfe706efbecfa79318000601f50103ccd7d49acd06000601ef010294b4cc8ffb06000601e9017dd28baa9505000501e4013ad0fce0bd05001401df0107b7e9a0cd05000503ad010a01d5010503ad010501d00101beaed3a905000606c90193a5f8970187fce08b7af7d1b95dddfb8356c3e08715003901b4012f0b9f03001a039101ca010d040401051d190706170101010e010210054bcab0e8aed10b9f27df09860584fadca59f02a594efe2b101aff2f6a1b75c91c485a929f0d98e871990b5bbd108b091e99b088789c9a102d7d8c38b02bda38aef01ce9bc1ed5a000501dd01ba9be31f9fa98111a7939b0988a8c504bbaab702bcb9cd72a28b69bdef21e89f1ec99514a4f926000701dd0189bd02000601dd019b1ebf1e0b9f06001a038201e501000509f0010601e20119aadcb1aac30f99d183fff50aeddeb9dbaf06f4b0bbfffb18000601ca0103cf9fbdf3e506000601c4010295f9a592a306000601be017eabbfb6ed05000501b9013afad9aad505001401b40107bd8ec9e5050005039c010a01aa0105039c014201a501290ba703001a03f801a1010cd3024c809593ffc90ba727e709860588c5d6d5a702a6e5bed5a901b0f08bffff5cd38cb0e12a8ebfe7cf19a2a6a4c908b68ce1c3088ce7a59902d9cd8cb302bf84edf701cfaea1854b000503f801e7afcb1fb5c6f911b3bbc3098ee29d04bec0ff02be9ae572f3b36a88f72280a71ec99514b3b126000702d3018bd502000602d301c31ebf1e0ba706001a03f801d0010300001a080b0f1602080e0d0805182c01030115000b0a87010602be0119b3d7e3a2d70f9f81bbc8810af1ca98a19306f6e9b2acaf18000602a60103d0c3b2e0b106000602a0010296dbd1d3b7060006029a017ed899bd990500050295013b8fc7cfe105001402900107bfe19eb10500050a88010a028601050a88010502810101bff9ecbd0500060a880194c3958301898df2877af7d1b95ec281df57a08eb34e9dcb8d45a7f09b3ffdf9bf39afa68131c187812dd9fbad2d00050a8801c0d5f51dda9de71d8ada911bb5fd9b0f00080a880112f3cd9311b9cfd70800050a8801c0a4e90cbbb8f50b96c1cb0b002d01a5013f0bab03001a02f6018d01000502f6019b87a9e8850bab27eb0986058aab93edab02a7cde68ee501b1aed6efa35cf3f0c6bd2a9db394b319ab9ed98508b98a9dd7088fd6939502dac7b18702bff5dfbb01cff7d0d17af7d1b93ffdf9bf1fc0d5f511b9cfd70991ff8904c08ca302bf8bb1739c876aaebb228cab1ec99514bacd70000701d1018ce102000601d101d71ebf1e0bab06001a02f601c6010300001985020009000601d30119b895bc9ee10fa1d9d7ac870af3c087c48506f885edc2c918000601bb0103d195ad96d706000601b50102978ce7f48106000601af017eeec6c0af05000501aa013b99fee2a705006001a5012601001b01a5011984010cc7024ca8c0b4dca30bad27ed0986058b9df2b9ad02a881f9ebc301b1cdfca6f55d84a2d1ab2aa4eceae519afdaf3a308bac8fbe108918dca9302db84c3b102c0ae989d01d09ca8b74c000501ce01899eb91fc69db311bcd9e10993cdbf04c0f1f502bfc3d773b0b16ac19d2292ad1ec99514be9b26000701ce018da702000601ce01e11ebf1e0bad06001a02f301c201000513b0010601d30119c5cec792ff0fa9e2aad8990af9a1d5acdb06fbdb9f859718000601bb0103d38b9cb9c906000601b5010298a0aad5df06000601af017fb1cdc9f105000501aa013bb9a499f905006001a501260bb303001a04bf01e7010cbd024cd0ebd5b8fd0bb327f30986058df68e9db302a99eb581dd01b2abeccdeb5db5b8f1f52abb99edfb19bd8fc1fd08bf8595ff0895b3ef8d02dcbbfaaf02c1d7c2c301d18aafe94b000504c801ab8da71fd6f3ed11c5f7ff0998b8e104c3a2eb02c0ecc973edaf6af9c322a4b31ec99514c985260007039a018ef9020005039a0138ff1ebf1e0bb307001a04c801b30103000009091804081d071719180c0106060e1400051401290a0b0d1518062109040a000807c801010418260a0e030106140418021401021011000a04a0010602ee0119e0c0dcfbbb0fb9f3d1b0bd0b84e4f0fe87078386828ab30593a6c5e5bf03d6f6faffad24000602ca01029ac7b0999b06000602c4010180b7dbdcf506000502be013bf7ef899d05001402b90107ccfec5ad0500050d86010a02af01050d86010502aa0101c2ccc18901ac8df2830196c99ab7018affe5ab7af7d1b95fe8e2a358ba86a74e9dcb8d46a294ef40eeeb8339afa6813298b3bd2eaaccb928fd9b931ff8a0e11e8ed28b1dbe828d1be6adef1a89eeaf18cb90a51394fa8711d8b4bb0fd2dbe90dd88e850cd1b7e10b96c1cb0a84f0d909a28fa5089985b706b1d3ad05f2e6e9059bc9a304c884d7049b92cb03dceb9902deb6810194002501ae01470bbf03001a039501af01040215250403040f0c0203090202030110054da1c296f2b10bbf27ff098602abd7abae9101b3e7cd9bd75e97e5b3892ae7f3f4a719d7f8dfb108c7fdcabb089e80b98102dfaae8ab02c4aa978f01d2e6becd7af7d1b940eeeb831ff8a0e111d8b4bb09a28fa504c884d702c3bead74e7ab6bea8f22c8bf1ec99514ded97f000701e701929d02000601e701bb1ebf1d0bbf06001a038001970103000002010629270505181610050103020e14000a0390010601d40119f6f599e7ed0fc7acdca4db0b8eb29dacc1078994a9f9b50597e49ee1c903da90df8eeb02addc8dfde7029cbd9fbc8d30000601a4010181a7bcece3060005019e013cac82e5fb0500600199012601001b0199011883020005039001e4dfcdb7c70bc92889098601b58488b1f15ee9dfe9af2b8d94a4a119eea5e2c708cfb7a0ed08a595cbf702e1dcc3fd02c6c4b2f901d49df5cb39000501f701a7a3e52094869711e7e6ed09aa97b304cc80f102c5d7eb75ccfd6cc7f922e6c91ec99514f0df26000701f70194fb02000601f701ed1ebf1c0bc906001901f7010c81010300002d08370c070530060601060203010e0000000c04180b1c09170d0b0130010c25000a08d4010601d40119fbb2f2e3f70fca84f888e10b90a88ccfb3078ab0e58fcf0598d6fdadcb03dae2d9c59102ae90a1dac5029ceeb5dcd730000601a4010181bde9eff9060005019e013cb6b9f8c1050060019901260bcb03001a02eb01fb010c87024df298d8abe50bcb288b098601b5a3ade9c35efa91f49d2b94cdfad319f2e1fce508d0f5fef708a6cd82f502e299d6a702c6fcebdb01d4c2cdb13f000501d201b2c8df2099cdd511eaf0f709abe5e904cce6c302c6909175e1a76cdadb22eccb1ec99514f4ad26000701d20195c102000501d20139f71ebf1c0bcb07001a02eb01fd0103000017eb020009000601d4011a84aea4dc8b0fcfb5afd0ed0b9493eb9597078ce9dbbc83059abcbac5cf03dc86ceb1dd02aef8c99481029dd0e29deb30000601a4010181eac3f6a5060005019e013ccba89dcd050060019901260bcf03001a02fa01ea010bfb024e8d8aee94a10bcf288f098601b5e1f8d8e75f9af689f92ba3c1a7b719fbdab1a108d3f3bb8b08a9bbf0f102e393fafb02c7eddd9f01d58bfcfd3f000501e101c992d320a4dcd111f1858b09af82d504ceb1e702c780dd7689fb6d809f22f8cf1ec99514fbc926000701e10196cd02000601e1018b1ebf1c0bcf06001a02fa01f50104000017e3020009000601e3011a88ebfdd8950fd28dcbb4f30b9689dab889078e8696d29d059baf9991d103dcd8c8e88302afacdcf0df029e81f8beb530000601b301018280f0f9bb06000501ad013cd5dfb09305001401a80107d8f2c28306dcc5ba8f0a000a019e01029eecbe850500420199012901001b01990117e2010bf3024e9ac3f988bf0bd12891098601b6819e90b95faba894e72baafafde91a8096cbbf08d5b2999508aaf3a7ef02e3d18da502c8a6968101d5b0d4e37af7d1b941d4b7cd20aaa48f11f48f9509b0d18b04cf97b902c7b983769ea56d938122fed11ec99514ff970c8c95068ed103979301d5b96fe73a951ebf1c0bd10a9509b10983038101e701a5694d372321150f0b07050301130bf10104019d00270101000100
      (by decide) ⟨716, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_11Block56 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,1,true⟩],1363,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block55 (.nil))
      21 2520 0x1a022f020118080b1b021a0a010701010201120000001a091601020e011e03480f03062300071793010613c70100000003000601f60117f7b8cac7b306000601f0010aa0f3d6e7df06000c01ea0103b5d19cf7f506000601e4010286caaafb9306000601de0177adb6b7fd05000501d90137d9bbc4e505001401d401078899adf505000506ce010a01ca010506ce010501c50101b4ebbcb105000606ce018bf6cb8f018195f4a309003d01b1012d01001b01b1011d87010ec50247e6a9dfd6990ad7279709860eae88acde8506c3bdfd87eb04e4d88ef4d70296bfa9d7f901a78cb2ceaf57c3b8feb127e4bce7ff17efbe8b9907fabfaeb307d3be8de902c6bfafa302adb38fa701c3f2e99558000501e201a3e9bb1dd79bc910b8a8b308cea1ad049edfaf02accef56cc6a3649aa7208fd71ec99513a38126000701e201f5e501d5b9679b35b31c93200ad70e001a039301c3010300005803460205161a3d0b010a10000a0398010601d3011884f1d5bbd106000601cd010aa6d5a4d0b506000c01c70103b7c78c9ae706000601c1010287ddeddcf106000601bb0177f0bdc1bf05000501b60137f8e0fcb705006001b101260add03001a03bf01db010eb702488ed580b2f30add279d09860eb691808a9706c793aecab904e7b0aad8dd0297dbe4ee9301a7eaa2f5a557f4cf9efb27fae9eb9517fcf2d9f307fefbc8d107d7e4b2e302c7f6e6a102aedcb9cd01c4e0f0c757000503bf01c5d8a91de7f28310c1c6d108d38ccf04a190a502adf7e76d83a164d2cd20a1dd1ec99513adeb260007028e01f7b7020006028e01d11c93200add06001a03bf01ad01030000051d150201910c0c140402070704050e15000a10d7010601fa011896e8b9abf906000601f4010aaeace1dbfd06000c01ee0103ba8ef5f3ff06000601e8010289a2c6df9906000601e20178c9f1ce9705000501dd0138a2bdc6cf05001401d8010791bad5ff05000503a6010a01ce010503a6010501c90101b6d8c4b305000606b1018dae828d0182bf9ec97af7d1b959faaff111003901b1012e01001b01b1011ca3010e930248c4b9ac83eb0ae527a509860ec0f1ef9aaf06cc859ba3a104eafba588e50299acb3e18b01a8e7b8d3ed58b697cab32898d0c4dd188ee3c2eb0884f6c0f907ddc28edb02c9ebafc902b0be9cd501c5f3cfdf7af7d1b93cf2ec911dfe8ffb10cdeef908d9c6a704a4a6ed02afd8ff6dd4c9659dd520b9e51ec99513bca30183000701dd01f9cf02000501dd0135f91c93200ae507001901dd010e910200051182010601e20118bf93da88d30ed98be99ee50abfd1cb95ff12000c01d00103bff0c3dcd506000601ca01028cdd8f84b306000601c4017a9386eadd05000501bf013980adedc505001401ba01079daed2d5050005038b010a01b00105038b014201ab012901001b01ab011bad010dd90249bdbb8e99f90af727b7098606d785afeb8b04f383f8b4f7029d81e5a3d901ab8189c8cf59c9daac9128dbd7ce9f18b781aef90892ab8fd307eab4fdc902ce91d4c302b4ba9bc701c8bde5f57af7d1b93dd8b8db1eb093a910e9c9d308e8888d04abb9cf02b3d3d56f8bc366c6c720eff71ec99513dce17d000602880102fec503000502880136d31c931f0af707001a03b301d6010300001af10200090006028a0118d5c896f5850ee6c4f493830ac99ef7c4b912000c01f80103c38aa7ec9306000601f201028ed2fea7a506000601ec017b82e7facb05000501e70139b4c1caa305001401e20107a3fda69305000506c9010a01d8010506c9010501d30101bab2d4b705000606c901909cf089018591f3957af7d1b95be3ea9d54dcec994e9dcb8d43a789d13e90f1bd39afa68125003501ab01320b8103001a039201f0010db9024a80d8c4df8f0b8127c1098606dd93d7da8d04f7c1d1b181029f86c7f3af01ac9dc4dee95a9bd4e2b72980f7fe9918cdaeb28f0899e4e68507f1ca90bf02d0c3b09502b6d4b7b101c9f59cf351000501e70190f1bd1ecbf8df10f8fc8508f0909b04afb5e902b5ed936ff19567a4b1218e811ec99513eee726000701e70181a302000601e701851c931f0b8106001a039201b801040000110106080c1c2b0b121b0b0801020e000016000606c601a1020003000601d30118f4f885d9cb0ef9aeb6cfad0ad6d882b8d712000c01c10103c7c880e89d06000601bb010291ab9a8bab06000601b5017c9fa390e505000501b00139fdc3cc8d05006001ab01260b8f03001a03a701a0010d9d024adee8918ce10b8f27cf098606e5daf5f5c304fde4e7c58f02a1f3d1fcc101adf8cae4a75b8eb3aeb929b58bdaf718ecd3e9e108a49bf8cb07fbce91b102d3efb0bb02b9dfc4df01cbf683bd51000503b601dff4931ef2ed91118ec2cb08fbb59504b4fda702b8f79d70ffbb68a7df21b88f1ec99514888926000701fc01858d02000601fc01cb1ebf1f0b8f06001a03b6019001040000010700811a8b02000d000602890118fdf3b7d1df0efedeee97b90adac3e0febb12000c01f70103c8ebf5d4e906000601f10102928dc6ccbf06000601eb017ccbfd979105000501e6013a92b1f19905001401e10107aff1a2e905000503df010a01d7010503df010501d20101bce3ba9505000703df0188dbab0186ebce8f7af7d1b95cf9f4a710003901ba012e01001b01ba011a8a010404020809290501110801060105040810054af9daa6f59d0b9327d3098606e893eca1f704ffcaa4dd9302a2dbf9b5fd01aeb795d3cb5baf97c49529c3ff87db18f5cc9e9d08a799b4df07febcffad02d4e9d58f02bad0b6a301ccbfb3897af7d1b93ef6be871efdfc8d1194d6df08fed28104b6c8cb02b9e7e971a88f68cda321c4931ec995148fa5018c000802bd019901000602bd01df1ebf1f0b9306001902bd010d85010400000f0104021a12121a3a020c0703010e15000516011a0802140d0d081215110a26080101011011000c03d8010602a9011982b190cde90f81b789fbbf0adcb9d0a1ad12000c02970103c9bdf08b8f0600060291010292bedced89060006028b017ce2aa9aa70500050286013a9ce983df05001402810107b19acd8f06dcc5ba8f0a000a01f701029eecbe04000601f20101bd85a98301ac8df2830192a2f5bd018783e6b97af7d1b95d8acae155f6e48d4e9dcb8d44a1aea53f81e38139afa68130e0fcbf2d81a29338003501c2013401001b01c20119ff0200060301010102030a0526041007220102040403440b0218054b8793b1e9bb0b9527d5098606e9b0a7b8910580bd83a99502a3908d92db01aed6bb8b9d5bbfc9cf8329cbb8de8d18fa88b8bb08a8d892e907fff4b6ab02d5a6e7b902bb88ef8501cce48aef7af7d1b93f81e3811f83c3cb1197e0e90980a0b704b7ae9d02baa08f71bcb968e08521ca951ec9951492f30c8c95068ed10386df01d5b96fe737e91ebf1f0b950a9509b10983038101e701a5694d372321150f0b07050301130cff010301be00210101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block57 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,1,true⟩],1305,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block56 (.nil))
      15 1764 0x2228081a13040f060221050202040203101100060fc901171b08100e05051616011304020d001103f2010601dd0116f0fdddbd8706000601d70109e7a3ccd18306000c01d10103a2b6c49b8106000701cb01fb878fa9e705000601c501728eefd8e905000501c00135a0c598b105001901bb010503f2014c01b6012801001b01b60121990110d10244d2f998b7950a9b26db09860dddb1eba4d1069ee88deddf04c9e5f98c9b028aa2d9f9f5019fe1cfc99353d7dab8cd2684fac8a316e9aff89507cde5a88707a8bf9ca506e0c1b98102b89589b702a095e8ab01bba69fa15591b18f39d194ef1cb0bb850fdbfa87089df0d90486f693029fb68167e4b75fe7ab1edb9b1ec99512b6dd08b09305d2bd02e5b10191000603b001871c93210a9b06001a04fb01cc010300000401180c097a0a0a05230d020a01010b100000001a071e1203150d0a0f250c02010a27000804e70109040202020201013215030803080518180c0101090216170005160103010317290901081018180c060402011011000e0ee0010602e601178beff3a5c306000602e00109f2e6e8a2af06000c02da0103a6a2a2e0e506000702d401fdae94eda305000602ce017394fdebed05000502c90135df9087d505001902c4010507fb010a02bf010507fb010502ba0101aebed7e105000707fb0181d7df7cd1acb37af7d1b955f5b7eb4fa890cf4e9dcb8d3f80e4d73a94f2cb39afa6812d80c7f529c5e49128fd9b931cd1e7f91b80ab931ab885c51a89eeaf18f6d5d718cb90a51197beaf0feeb6c30fd2dbe90ca387fd0baaa6f90b96c1cb09808eb108a7c79d089985b705dd94e505a4e7c1059bc9a377002901cb01440aa703001a03b9019f011207010401110907100d020109040319020201010101160545a3cfd9f0c90aa726e709860dedc391fcf506a692f0f2fb04cf96b0d4a7028cdbd0a6a901a19db096ff54ba86f9e126b1d4cecf17849995c907d6dddcc307b18be69906e8b9b6e502bb83f7b302a2e8bcf701bd82ae8555f5b7eb3a94f2cb1cd1e7f90feeb6c308a7c79d048bd7ff02a287e568deb360d7f71effa71ec99512ccb108b9ff05d2bd02e8d501a5000601ee01c31c93210aa706001a03a4018f01030000181710095423191303010e08010313000a07a201208d020004000601d8011790adcca1cd06000601d20109f4dcd7c5a106000c01cc0103a6f49d978b06000701c601fddfab8ded05000601c00173abaaef8305000501bb0135e9c79a9b05006501b6012701001b01b601208c01108f0245b188e4e4e70aa926e909860df09bade0fb06a7afac899504d0898fa0a9028d8fe4838701a1bcd5ced154cab984cf26b98ea5811788d5afe707d89cbacd07b2c39d9706e9e2e18b02bbc189dd02a3a0f5d901bda785eb56868ea53aa097c51cd7afb70ff1c0cd08a995d3048cbdd102a2c08b68f2dd60ead91f85a91ec99512cfff08bbd105d2bd02e99b0191000602b401cd1c93210aa906001902b401108601040000220d0c1b1e240421030d0a0000000e07180317011816020c20120a0122000803f0011404020602100703181719151d0a07061011000c06e3010601f901179de6d795eb06000601f30109fabea5adf706000c01ed0103a8ea8cb9fd06000701e701fef2edefcb05000601e10173eeb1f8c505000501dc013688ecd1ed05001901d70106dcc5ba8f05000a01d201029eecbe8505000501cd0101afc6939901ac8df2830187eac0a77db28ddb7af7d1b917003d01b6012e01001b01b6011fd3010feb0245d9b485c1c10aaf26ef09860df8a4818d8d06ab84ddcbe304d2e1ab84af028eac9f99a101a29ac5f5c754fbcfa59926cfbba897179689fec107dcd8d4eb07b6e9c29106eddedffd02bcf8c0db02a4ca9fff01be958d9d56b891d33ac286b31ce885f10ffadeeb08ae80f5048eeec702a3e8fd69afdb61a2ff1f97af1ec99512dae908c0c705d2bd02eaed01c585679b33eb1c93210aaf019d001901ff010fe90103000008060505273106023208020206051400061401160408181108171a151b020a09040e0f000b038b011db5020004000601d30117e9ffbfd39506000601cd010a9b9288ff8906000c01c70103b3dbadd58306000601c1010285b6e899b506000601bb0176eaafaebb05000501b60137ba968d9305006001b1012601001b01b1011db4010ee10247bdfebef9bf0ad1279109860ea5ffd9b1f306bfe8cbc59d04e1fff390d10295a2eec1df01a6aec2a7b95792a2dde727ce8fe4e917e289bcbf07f683949507cf97e8ef02c587f8a502ac89e58101c384e1e37af7d1b93c81facd1dc6c58f10af8a9508c9b68b049caeb902aba6836c89a563e2811ffdd11ec9951398970c8c95068ed102f49301d5b9679b35951c93200ad10a9509b10983038101e701a5694d372321150f0b07050301130eda010401b500130101000100
      (by decide) ⟨652, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block58 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,2,true⟩],1861,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 255 0x10f302100c0810070109132a010b0e180301120102120510f11900051b01eb0206061d1d14011d01012b05030d040401100510e91600052501e70100050601e30100053801df0223011708040d141537060b0201050e0510dd1400051901db022a1101100817161b1804010c03050e0510d90203000010cf1a00050601bf0100050601b90100050601b101000506019b0100050601990201000010870219270708050d13043e0901020c0502000010851b00052001ed02240b011811071503182705040d010302040212050200000fe71b00050601df0100050601d9020100000fd5020f022a0c18120501052b010c04090e050fd302031c00430101000100
      (by decide) ⟨930, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block59 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,2,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block58 (.nil))
      35 290 0x13810200051b01ed0204190f2914042f1603010a0512eb1000055a01d50100053101d1021b010e1e15010632020d010204010e0512cf02180b242a04010101320a010103040301100504000012bf2c00050601af0100052301a5020301030a040a18290401160417010c050701120512a302030000129b02010000128f2400052101f10274031306181813010418090d040d0901100511ef1600053b01e70100053b01e102050802020101081c0b02100701783c010b01120502000011dd0210071918180e0307101f0103090b0101100511db3000052d01cb0100050601bb0100050601a902010000119d02011818041406040704010101181b15011005119b020300001187020901071817181801180f0d08010305041005023600450101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block60 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,2,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block59 (.nil))
      36 258 0x15cf0200051e01c1021d04021911062c050424070d010a0101100502000015a902010000159d0208120508130c0879011818040e072e00067701f50100053801eb021603211325040316020b0c040f070e0514e71400051901d90209050605131e0c0c1807290216010e0514d71400052901d50100050601c90100050601b90201000014b5020102081f09090322013e05070c0514b10203000014a502150904021606440c0c15030d08042d00054601148d0200051d01dd02360204171009090f350d05020c0513d90203000013cf1800050601c50100050601c102010000138d020503050b0f0c019703023903010b010e05020000138502012000450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block61 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,2,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block60 (.nil))
      35 338 0x19a70201000019930204040211040101220a1a02010c2402171005199102030000198b02200215050c0507121e36060208030e0519893600054a01ed0201000018b5021432101d02040801280d0b010c0518b10204030201111c0574160418041610060110050400001889022404111a1911040201100814060f07011005188702030000188102011b101904020118090f020b010604015c00062a01ef0100050601e70100050601d70201000017bf020c0501041a070436150a170e010702021800053301178f02120519181f0e0101010c2102030c03081005178d1700053701e3020302143411070b0d18020a0104060101100502000016c502010000169d0219011a1304192f010a07071107010e05169b020300001687021d072a0501210c0316020e170b010e0502000015fb0201000015e7022d1a0c01301006010118020412010e0515e502036900450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block62 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1301,1,true⟩],1861,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 280 0x10f3020b160b161a7701181206090707020e0510f11500051901eb02101424171204030f0918090806020e0510e91400052501e70100050601e30100053801df02131f111f0e0802100e1204080c010e0510dd1400051901dd0214111817011830060308020202020e0510d91400052301cf0100052301c1020c18141502051415031817010c0901010101120510bf0203000010b91e00050601b101000506019d01000506019b020100001087020d0b0b0c0113320101012b0e020108020102120502000010852100051e01ed021303082c041301172c040a020104050410050200000fe71900050601df0100050601d9020100000fd5020124181808030c011008170103010d02020412050fd302032000430101000100
      (by decide) ⟨930, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block63 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1301,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block62 (.nil))
      35 295 0x13810200051f01ed02202321040c0801280902020214010e0512eb1400055001d50100053101d1020e0c062c0a0a1306032f010301100401100512cf0212140125261818030303060603010e0504000012bf2c00053a01b1020d0c18122f0519010d0b0b0104090e0512af1400051b01a5021c081901090118040c08170130021106100512a302030000129b0201000012912200051f01f1020c0e131d1e182e020309050402020e0511ef1400053501e70100053501e10237100d100a0f0201082b060d0201100005560111dd020916130707050c1601012b0e030d0e0511db1500052701cb0100050601bb0100050601a902010000119d020c182d0108410901020e0a05119b0203000011870204080a06291524121704060707020e05022e00450101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEight1155Head1201component_11Block64 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1301,1,true⟩],1567,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block63 (.nil))
      36 357 0x1501000502af0115c3020b1d0f11192f19040f0302010c0515c1020b0201290b2208010114041802070f01100504000015ab022915150105250c0a06090a0515a902030000159f020a2d1f1c13011a0701060502014e000701b401f70201020b080302180b0805170110083001100514f51600051901eb0229180f09581f18011809080304010e0514e71400051701db021d1a0c012004170e2305070d0c0514d71200051f01d50201000014cb0204100103121e1818170c0d1206010e0514c91a00051901bb02081e0b0c2c0401070c19041602010e0514b91400051b01b50213053218101d03180405070102040101100514b10203000014a5020e05193f010701240c02070708010e05020000148d3200052101dd020b0c1907010f0529020114041c050b05100513d90203000013cf1c00050601c70100050601c102010000138d023a1a0c1403011404040f050306020d011005020000138502012100450101000100
      (by decide) ⟨783, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block65 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,2,true⟩,⟨1301,1,true⟩],1441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block64 (.nil))
      35 540 0x19a902010000000bab27eb098601eddedb81b7f54f9fc980bda74c9b87a9e88519b3d7e3a2d717b9dfe4d8cb0f9f81bbc8810981bcc397e904d8ace0f88f02a7cde68ee50192e78fc4994cf2fbf9872a9db394b314fcb989df08b98a9dd706fee8adf502dac7b1870288e6a7e101898df287489bf3c925ea85d712f3cd930991ff8904e8a1a702bf8bb1739c876aaebb228cab1ec99514bacd0c8c95068ed1038ce101d5b96fe738d71ebf240bab0a9509b10983038101e701a5694d372321150f0b0705030113199501010000198b0215010616010f370310010722020606011005198901e400051601ef020e0b0d1601922c040b08060a0518ed1100054401b7021902030f0a191817012a0f0708010e0518b1020c1218141a0416010133010509070e05040000188b0201170403180b0a190101321002030101100518870203000018810218020104225807030a030a5100052801f10100050601e90100050601d70201000017bf02250a3b01181a02070104070102010e05020000179102120d202217011818020b0302030102011005178d3200053401e30202040c0a0201180f2132070106060201100502000016c702010000169d020502190d11018f2d0414050a05169b020300001689020c080a0818180f0207181a02050903020101120502000015fb0201000015e902250b450118021c0c02070a0515e7020a010a2618150101012f030905050301100515e502057b00450101000100
      (by decide) ⟨720, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block66 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,true⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block57 (.cons rankEight1155Head1201component_11Block61 (.nil)))
      32 2260 0x711fb0101e7a294b387cd4d8bb1bbd7ef4a91b9e6e6dd13000613b40118db93a2a29f06000611dc010ee9f1fafaf906ded6dae6b70c000713ae019fc7c8f7bd05000b13ae01298a9cda9b05000511f801089bd2c59f05000511f3010511fd010501d4014211fd012601001c11fd01cf0101000021a502000a9b26db098601e7fd84a0adb94da9d6e08f934aaecacac48944d2f998b79518e4ee98ec8316f0fdddbd870eefdbdbdab506e1a9d89dbb04c9e5f98c9b02a0b8c889e9019fe1cfc99353d7dab8cd299aaeef8f16e9aff895089eefe38307cde5a88702b89589b770000601d401bba69fa15591b18f39d194ef1cb0bb850fdbfa87089df0d90486f693029fb68167e4b75fe7ab1edb9b1ec99512b6dd08b09305d2bd02e5b138000601d401871c93260a9b06001a10a901a401000501d401ab02000aa726e7098601ea8dd3e89efd4e84c6cdb4ff4b85fcf5dc8d45a3cfd9f0c91981fefcc9af178beff3a5c30f8198fdf8e906e9a2d0c2c704cf96b0d4a702a38bc5c0ed01a19db096ff54ba86f9e129cae5adeb17849995c908a8c7bcaf07d6dddcc302bb83f7b36a000701d40182ae857cd1acb307000501d401d1e7f903000501d401a7c79d048bd7ff02a287e568deb360d7f71effa71ec99512ccb108b9ff05d2bd02e8d523000601d401c31c93260aa706001a01d401aa01020000209702000aa926e9098601eabb8bdef1f34e93d99fd0d14b94c5a7cae345b188e4e4e71986ecb7eea11790adcca1cd0f848deea8c706eacc8f9e8904d0898fa0a902a3c4858a8301a1bcd5ced154cab984cf29d2eeb8a51788d5afe708aa968ba107d89cbacd02bbc189dd70000601d101bda785eb7ce9c4dd08000501d101d7afb703000501d101a995d3048cbdd102a2c08b68f2dd60ead91f85a91ec99512cfff08bbd105d2bd02e99b23000601d101cd1c93260aa906001901d101209601020000000aaf26ef098601ebc3b3c2ead54ec19196a3c74bc09ebd96e545d9b485c1c11995b4e9dcf7179de6d795eb0f8cecbfb7e106eec8cbb0cf04d2e1ab84af02a4edc3e5c501a29ac5f5c754fbcfa59929eb89d7d3179689fec108af81f7f707dcd8d4eb02bcf8c0db6e000601cb01be958d9d04000807fb011ce885f104000507fb01ae80f5048eeec702a3e8fd69afdb61a2ff1f97af1ec99512dae908c0c705d2bd02eaed2300050bb00133eb1c93260aaf07001901cc011fdd02000601cc01d12791098601f1c7eaa3ecab50c2ce8bf9b94db7ed8cf09b19e7f9d9d08917e9ffbfd3950fbeafb5e39f2a000701cc01e1fff390d102acadfcc1bb01a6aec2a7b95792a2dde72af4a489ad17e289bcbf08cabab58907f683949502c587f8a52f000701cc0184e1e30180cdaba54181cba11dc6c58f11ddc38914000501cc019caeb903000501cc0189a567a7b91ffdd11ec9951398970e000701cc01f49302000601cc01951c93250ad106001a01cc01bd01000601cc01d72797098601f2d09287e58d50f08682ccaf4de3c6a2bc9d19f6c28bbedf17f7b8cac7b30fc78e86f2b92a000701cc01e4d88ef4d702add7bb9cfd01a78cb2ceaf57c3b8feb12b8cbfa8db17efbe8b9908cfa6a1df07fabfaeb302c6bfafa32f000601cc01c3f2e995018195f4a341a6a3871dd79bc911e7c3df15000501cc019edfaf02b5f6ab6cc6a367a7b9208fd71ec99513a38116000701cc01f5e501d5b9679b35b31c93250ad70e001901cc011d8f02000601cc01dd279d098601f3d8b9ebddef519dbdf99fa54e8f9fb8889f1a858abdadb51884f1d5bbd10fcfecd881d32a000701cc01e7b0aad8dd02af80f9f8bf01a7eaa2f5a557f4cf9efb2ba4dac88917fcf2d9f308d4928eb507fefbc8d102c7f6e6a12f000601cc01c4e0f0c70181debda141cafaed1de7f28311f1c4b515000501cc01a190a503000501cc0183a167a7b920a1dd1ec99513adeb0e000701cc01f7b702000601cc01d11c93250add06001a01cc01e301000601cc01e527a5098601f58e99c6a9c751da88c28ded4ec9c0ffc2f71a98c0aac0fd1896e8b9abf90fdbc099c0cb2a000701cc01eafba588e502b0e2f89d9701a8e7b8d3ed58b697cab32bc4fef1f1188ee3c2eb08daccc9fd0884f6c0f902c9ebafc92f000601cc01c5f3cfdf0182bf9ec941fbeff51dfe8ffb11feeffd15000501cb01a4a6ed02b5f6ab6dd4c967a7b920b9e51ec99513bca316000701cb01f9cf02000501cb0135f91c93250ae507001901cb011cab01010000000af727b7098601f8a790f293ed52e2b0a686cf4fccccc0a6fd1ac499c08cff18bf93da88d30ff5dc8cee9909e1c1fee8ad04f383f8b4f702b4dfb4afdd01ab8189c8cf59c9daac912c8dd0cffb18b781aef908e9908fff0892ab8fd302ce91d4c302b6ddd2b901c8bde5f57af7d1b93e92dda51eb093a910f9bcad08f0b1f304abb9cf02b5f6ab6f8bc367a7b920eff71ec99513dce10c8c95068ed102fec501d5b96fe736d31c93250af701b2001903b5011bb5010100001af7020100001aa70204020202151b1404110301031206090f0d01040714051aa12700051f0191020406150201111b1902010b060601180e0301060114051a8f020300001a85021206160105112c0617020a1014030e051a83020e1c2a0b131e0507020b0a051a810205000019f1021619040e1b370c0105070a0519eb0203000019d102015f00330101091e0109060101020101023e14040704011815160104011400000018000603900121c5020004000601d80116e882abc4f306000601d20109e3b7ee8b9f06000c01cc0103a192cfaeb506000701c601faa4e2e8d305000601c00171e295d2bd05000501bb01358bd6f3a505006501b6012701001b01b60121c40110e90244b88782ced90a9726d709860dd881b3dcc5069caf97c1ab04c880bbf4970289bab2c0b9019fa384d9ef53b6f6a2f125f6879bbf16e0b7c3d907cae7ebf307a5d0aea906ddeee4b502b79ae4e3029fa4f6e701badcefd554f0849b39bacafb1ca5ac890fd5e5f3089ad3ed0485aaef029ec5b567bbe35fc1e71ecf971ec99512afc108acef05d2bd02e4a501c585679b32f31c93210a970a9509b10983038101e701a5694d372321150f0b070503011310e2010401ba00050101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block67 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1301,1,false⟩],1303,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankEight1155Head1201component_11Block66 (.cons rankEight1155Head1201component_11Block65 (.nil)))
      32 2385 0xa9726d7098602e3e8d9d8fa8f01d5bee98296894794f8abb28344b88782ced916e882abc4f31587c9bedcb70dd881b3dcc509839fbfb9f304c880bbf4970289bab2c0b9019fa384d9ef53b6f6a2f125f6879bbf16e0b7c3d907cae7ebf307a5d0aea902b79ae4e3029fa4f6e701badcefd573000501d501bacafb1ca5ac890fd5e5f3089ad3ed0485aaef029ec5b567bbe35fc1e71ecf971ec99512afc108acef05d2bd02e4a52f000501d50132f31c93260a9707001a01d501d10101000021a702000a9b26db098602e4f4c28090b301d692dae6bd8547b0f3cce9d744d2f998b79516f0fdddbd87158fecd7fbbb0dddb1eba4d10986e5b7fe8704c9e5f98c9b028aa2d9f9f5019fe1cfc99353d7dab8cd2684fac8a316e9aff89507cde5a88707a8bf9ca502b89589b702a095e8ab01bba69fa171be918539d194ef1cb0bb850fdbfa87089df0d90486f693029fb68167e4b75fe7ab1edb9b1ec99512b6dd08b09305d2bd02e5b101af000601d201871c93260a9b06001901d20121a602000606ca01a726e7098602e897faf5d39f01d88eb093b1f94884e5b190d345a3cfd9f0c9178beff3a5c315a8d6a3d8c70dedc391fcf50991b7a1cac304cf96b0d4a7028cdbd0a6a901a19db096ff54ba86f9e126b1d4cecf17849995c907d6dddcc307b18be69902bb83f7b302a2e8bcf701bd82ae8571000501d50194f2cb1cd1e7f90feeb6c308a7c79d048bd7ff02a287e568deb360d7f71effa71ec99512ccb108b9ff05d2bd02e8d52f000601d501c31c93260aa706001a01d501ab01010000209902000aa926e9098602e8ddef899eb101d8b8a985c5b74892e381ecbd45b188e4e4e71790adcca1cd15ace7f0a8890df09bade0fb09939a9deccd04d0898fa0a9028d8fe4838701a1bcd5ced154cab984cf26b98ea5811788d5afe707d89cbacd07b2c39d9702bbc189dd02a3a0f5d901bda785eb7b000501d501a097c51cd7afb70ff1c0cd08a995d3048cbdd102a2c08b68f2dd60ead91f85a91ec99512cfff08bbd105d2bd02e99b2f000601d501cd1c93260aa906001901d5012098010200001fdf02000aaf26ef098602eaafcbc3ffe701d9b693dbfff148bcdbf3fffb45d9b485c1c1179de6d795eb15b99cd696cf0df8a4818d8d0998c392d2eb04d2e1ab84af028eac9f99a101a29ac5f5c754fbcfa59926cfbba897179689fec107dcd8d4eb07b6e9c29102bcf8c0db02a4ca9fff01be958d9d71be91853ac286b31ce885f10ffadeeb08ae80f5048eeec702a3e8fd69afdb61a2ff1f97af1ec99512dae908c0c705d2bd02eaed01c585679b33eb1c93260aaf01bc001901ce011fde010200001dbf02000ad12791098601deff9af0cb8f4aaab3d0998547bdfebef9bf17e9ffbfd39515ffc7ecdeb10ea5ffd9b1f309b6d5d3969504e1fff390d10295a2eec1df01a6aec2a7b95792a2dde727ce8fe4e917e289bcbf07f683949507cf97e8ef02c587f8a502ac89e58101c384e1e375000501cb0181facd1dc6c58f10af8a9508c9b68b049caeb902aba6836c89a563e2811ffdd11ec99513989726000701cb01f49302000601cb01951c93250ad106001a01cb01be01000506b0010ad72797098601dffd85c785c94ad4acc2acc347e6a9dfd69917f7b8cac7b3168bfcd2ccf70eae88acde8509bbfec7fcb304e4d88ef4d70296bfa9d7f901a78cb2ceaf57c3b8feb127e4bce7ff17efbe8b9907fabfaeb307d3be8de902c6bfafa302adb38fa701c3f2e9957af7d1b93ca3e9bb1dd79bc910b8a8b308cea1ad049edfaf02accef56cc6a3649aa7208fd71ec99513a3810196000701cc01f5e501d5b9679b35b31c93250ad70e001901cc011d9101010000000add279d098601e0faf09dc0834afea5b4c081488ed580b2f31884f1d5bbd11698b1b8bbbd0eb691808a9709c1a7bce2d104e7b0aad8dd0297dbe4ee9301a7eaa2f5a557f4cf9efb27fae9eb9517fcf2d9f307fefbc8d107d7e4b2e302c7f6e6a102aedcb9cd01c4e0f0c70181debda141cafaed1de7f28311f1c4b509afa3eb0187000501cf01adf7e76d83a164d2cd20a1dd1ec99513adeb12000701cf01f7b702000601cf01d11c93250add06001a01cf01e5010100001cad02000ae527a5098601e2a2d3e68dfb4bb69bf7afa948c4b9ac83eb1896e8b9abf916a8f7eaf9c50ec0f1ef9aaf09c8b3adeaf904eafba588e50299acb3e18b01a8e7b8d3ed58b697cab32898d0c4dd188ee3c2eb0884f6c0f907ddc28edb02c9ebafc902b0be9cd501c5f3cfdf0182bf9ec941fbeff51dfe8ffb11feeffd09b6a2a30189000501ca01afd8ff6dd4c9659dd520b9e51ec99513bca312000701ca01f9cf02000501ca0135f91c93250ae507001901ca011cac010200001bb702000af727b7098601e59c93e9bda94cb486cde9e349bdbb8e99f918bf93da88d316ce969cc5970ed98be99ee535000701c701c2eaec8deb029d81e5a3d9019deecc83e352d8b481fd28dbd7ce9f1b000601c70192ab8fd304000601c701ce91d4c304000601c7018498f9c342e9f7a71eb093a9129cf1ff09c5fee114000501c701b3d3d56f8bc366c6c720eff71ec99513dce112000601c70102fec503000501c70136d31c93240af707001901c7011bb601020000000b8127c1098601e6edf0a49edf4cf9fae1b4f54a80d8c4df8f18d5c896f58516e2ee9bd2e10ee6c4f4938332000702a701c6fcb8ddad029f86c7f3af019eff83eaf553a4888dab2980f7fe991b000602a70199e4e68506dcc5ba8f02d0c3b0950288e6a7e1018591f39543a789d11ecbf8df12adc8b909cedce728000502a701b5ed936ff19567a4b1218e811ec99513eee712000702a70181a302000602a701851c93240b8106001902a7011af9010100001aa7020c0202022708311804040f0102070d0310051aa11d0005170191021002040d0a034117170b16010c051a8f020300001a8702190203020c0b010729280818020f010710051a83020406040405015c040b0d150c07090e051a8102050000000b9927d9098601eae59afe88c74ea1deaa82ed4ba285c7d1f7198bacc2c5fd1794c1b38cf90f86e7c1c3cb0981bcc397e904d0f3bdb5e502a3f8b4cc9701a1d9d6c8ed54d9d1f5b329daac8af114fcb989df08abd5cefd06fee8adf502d6a18c8d029eecbe850192d7a9e1489bf3c925ea85d712d5cb9109e3d88f04e8a1a702bb90db71e58d6985c921d6991ec995149a8f0c8c95068ed10387eb01d5b96fe737fd1ebf240b990a9509b10983038101e701a5694d372321150f0b070503011319f10101000019d10201028f003d0101000100
      (by decide) ⟨651, rfl⟩ (by decide +kernel)

  private theorem rankEight1155Head1201component_11Block68 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1323,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1291,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons rankEight1155Head1201component_11Block67 (.cons rankEight1155Head1201component_11Block49 (.cons (rankEight1155Head1201component_11Block32 hcut03 hcut04) (.cons rankEight1155Head1201component_11Block31 (.cons rankEight1155Head1201component_11Block26 (.cons rankEight1155Head1201component_11Block21 (.nil)))))))))
      22 1333 0xe0501020b03094a010b030a1a0c08031011000501010507ab01e5020003000601d8011799c0e6938d06000601d20109f8d2d0ace106000c01cc0103a89bc5b9cb06000701c601fec3dcefad05000601c00173d8fbd5c305000501bb0135feecf4db05006501b601270aa703001a03ff01e4010ff70245ccc2b2b9a70aa726ed09860df5da8a8bbb06a9eee1d6d504d1f3ae83e9028dfaa0c7c701a1fcc6de9154ebf4a58f26c8a99cc11791e5c4a707dba1ec8d07b5b9d9d706e8b9b6e502bcbdf39d02a2e8bcf701bdf1f8ab56a893e53a94f2cb1ce2dbf70feeb6c308a7c79d048e8d9102a287e5699c9d60d7f71effa71edb9b12ccb108b9ff05d2bd02e8d50190000602c901c31c93210aa706001a03ff01f201040000130203181305137804010b0c0118020b09010101140000001a0403260803011819030c170a030f030301123000072a01060a1404090f042a012f0d020b010e0006140114060a1335150201141a0e0209020e0f000e0ab3010601ec01179e8191e3e306000601e60109fac9d0e1cf06000c01e00103a8edf0a0c506000701da01fef59093c305000601d40173efb5f1cd05000501cf013689aa9bb505001901ca010503c0010a01c5010503c0010501c00101aee0c6cf05000503c0013d01b6012b0aa903001a03dd01d1010feb0245da83b5aba90aa926ef09860df8b3f188d506ab8bf99b9b04d2e6d0adc7028eaed3898901a29bfed29f54fcb086c126cfe7a5ef1796a4b0a907dce1bae307b6f1fcf906e9e2e18b02bcfba9d302a3a0f5d901be96e5e556b8f48b3aa097c51ce8a6d90ff1c0cd08a995d3048ef39f02a2c08b69b0d360ead91f85a91edb9b12cfff08bbd105d2bd02e99b0190000602a701cd1c93210aa906001a03ea01e801030000022707020201185f140302110218050c020b1218000503e60101070081000000001f9b02000c000602960117abc294d5e50600060290010a80aed2809906000c028a0103aae4f0d5b3060006028401028089aa808506000601fe0174b2e4c5eb05000501f90136a8e28fc305001901f4010503df010a01ef0102a095e8ab05000501ea0101afc6939901acf3becd0188bad7e97db28ddb7bc09ab756eb94fd4fe5da974ecbe2a33fd78fb13ac286b339d194ef2f003501c3013201001b01c3011f9a010701060d011219071e02020805020e054682c6be81af0aaf26f509860e80c1a680a306aee3bfe8ed04d5c0b7aae1028fcbeacdcf01a2faa6aec955ade3aad726e6a1c1f917a3e0f4af07e1a0a6e507bb9ae6df06eddedffd02beb3ccf502a4ca9fff01bf85ae9356eb94fd3ac286b31cf986ff0ffadeeb08ae80f50491a5c902a3e8fd69edf561a2ff1f97af1edb9b12dae908c0c705d2bd02eaed01c585679b33eb1c93210aaf01aa001901f0010fcd010400000b1102060f0346023206060801020e15000a0390010601dd0117f887fab19b06000601d7010aa195d982e706000c01d10103b5dcc8abcd06000601cb010286d191e6fb06000601c50177b0c2a39505000501c00137daf4a1bd05001401bb0107849daf8306e0c1b9810a004c01b1012801001b01b1011d83010ec50247e897ef93d10ad1279709860eaeb7fcd0dd06c3d3cff69304e4e7fef09f0296c6c5a7b101a790dce4b757c5dba2a927e5c0e18717f08da0d107fad9e09b07d3d7bea102c6c7ea8b02ac89e58101c3f7f2ed7bc09ab73c81facd1dd7fe8110af8a9508c9b68b049eedb702aba6836cc98b63e2811ffdd11edb9b1398970c8c9506929f02f49301d6b7679b35951c93200ad10a9b09b10983038101e701a5694d372321150f0b07050301130ec1010301b500230101000100
      (by decide) ⟨645, rfl⟩ (by decide +kernel)
end

theorem rankEight1155Head1201component_11_closed (hcut01 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1291,1,false⟩],1293,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1297,1,false⟩],1299,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩,⟨1321,1,false⟩],1323,2⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1323,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨1201,1,false⟩],1291,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankEight1155Head1201component_11Block68 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H4_R1.H1 := by
  change (rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1291,1,false)] 1293 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1297,1,false)] 1299 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false),(1321,1,false)] 1323 2 (10^21) ∧
    rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1323 3 (10^21)) → rawFangClosedBelow [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1201,1,false)] 1291 3 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankEight1155Head1201component_11_closed hcut01 hcut02 hcut03 hcut04)
