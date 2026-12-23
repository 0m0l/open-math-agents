import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
-- Source: OddWeirdSubproblems engine reused from merged Erdos470 proofs on github.com/open-math-agents/oma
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
private abbrev CB (b : Box) : Prop := b.ClosedBelow (10 ^ 21)
private abbrev MK {b : Box} {cuts : List Box} (hcuts : ClosedBelowCuts (10 ^ 21) cuts) (fuel count value : ℕ) (hlo : 1 < b.next) (hodd : Odd b.next) (hc : checkTwoTailBandBlock (10 ^ 21) fuel b cuts count value = true) : CB b := checkTwoTailBandBlock_closes hcuts fuel count value hlo hodd hc
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b0 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],311,4⟩ :=
  MK (.nil)
    28 469 0x020202f802d8008202020600020202e102d600820202060002020600020206000202060002020202020202020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202de02d5008202020700020203ab02f900820202038c02ed0082020202e102d900820000000000000202039302f50082020202f802e9008200000000020202020202020200000000020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060002020600020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000020202f902ea0082020202e102de008200000000020202020202020200000000020200000000000000000000000000000000000000000000000000000000000002020202020202020000000002020000000000000000000000000000000000000000000000000000020202020202020202020000000000000000000000000000000000000202020202020000000000000000020200000000000000000000000000000000000000000000000000000000000003d200
    (by decide) ⟨155, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b1 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨283,1,false⟩],311,3⟩ :=
  MK (.nil)
    32 411 0x020203b602ed008202020700020204e003a10082020204a403920082020203d402fa0082020203ab02ec0082020203ab02ec00820202008002020800039302000002020392040200000000020203890401000002020080020208000202008002020800020200800202080002020080020208000000000000000000000000000000000000000000000000000000000000000000000000000202038d02e9008202020700020203f303930082020203c9038400820202039102ee0082020202f202e10082020202f202e1008202f1020000020202f004020000020200800202080002020080020208000000000000000000000000000000000000000000020203d3038e0082020203ae03800082020202fc02eb0082020202e002de0082020202e002dd0082020200800202080000000000000000000000000000000202070002020700020202020202038302fc00820000000000000202020202020000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨155, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b2 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],283,4⟩ :=
  MK (.cons b0 (.cons b1 (.nil)))
    36 592 0x020203ee02fb0082020207000202059103a70082020204cb03970082020203f102ff0082020203c302f00082020203c202f00082020200800202080003bd020000020203bc040200000202008002020800039d0200000202039c0402000000000202039304010000020200800202080002020080020208000202008002020800020200800202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203ab02e8008202020600020203a002e60082020206000202039602e4008202020600020202fb02e2008202020600020202e202da0082020206000202060002020600020206000202020202020600020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202038702dc00820202070002020489038b0082020203dc02fd00820202039f02e80082020202fe02db0082020202fe02db0082020200800202080002eb020000020202ea040200000000020202e30401000000000000000000000000000000000000000000000000020202e602d8008202020700020203b702fe00820202039602f10082020202e902dd00820000000000000202039e02fa00820202038102ed00820000000002020700020202020202000000000202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cd00
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b3 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨277,1,false⟩],313,3⟩ :=
  MK (.nil)
    33 442 0x020204fe03a80082020204bb03980082020203e603800082020203b902f10082020203b902f10082020200800202080000000202039f040100000397020000020203960402000002020080020208000202008002020800020200800202080002020080020208000000000000000000000000000000000000000000000000000000000000000000000000000202039a02ee0082020207000202048703990082020203da038a00820202039d02f40082020202fd02e60082020202fc02e6008202020202090000000000020202fb04010000020200800202080002020080020208000202008002020800000000000000000000000000000000000000000000000000020203e403950082020203bd038600820202038702f00082020202ea02e20082020202e902e20082020200800202080002020080020208000000000000000000000000000000000002020700020207000202070002020202038f03820082000000000202038102fe00820000000002020202020200000202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b700
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b4 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨277,1,false⟩],283,3⟩ :=
  MK (.cons b3 (.nil))
    38 493 0x0202088403c90082020206e203b60082020205ab039b0082020204d7038a0082020204d6038a0082020200800202080004a1020000020204a0040200000202008002020800048f0200000202048e04020000020200800202080003e3020000020203e20402000003d7020000020203d604020000020200800202080002020080020208000202008002020800020200800202080003a7020000020203a604020000039f0200000202039e0402000002020080020208000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204820381008202020700020205b403ae0082020204e7039d00820202048403850082020203d302f60082020203d202f5008202020080020208000202000003cd020000020203cc04020000020200800202080003ab020000020203aa0402000003a1020000020203a004020000020200800202080002020080020208000202008002020800020200800202080002020900000002fb020000020202fa0402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203c502f3008202020700000000000000000000000000000003ea00
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b5 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨271,1,false⟩],313,3⟩ :=
  MK (.nil)
    33 477 0x020205a003af0082020204d7039f0082020203f903860082020203ca02f70082020203c902f7008202020080020208000000020203ad04010000020200000000020203a30401000002020080020208000202008002020800020200800202080002020080020208000000020202fd0401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203a702f40082020207000202049d03a00082020203ed03910082020203ab02f900820202038902eb00820202038802eb008200000202038704010000020200800202080002020080020208000202008002020800000000000000000000000000000000000000000000000000020203f7039b0082020203cd038c00820202039402f50082020202f502e80082020202f402e700820202008002020800020200800202080002020080020208000000000000000000000000000000000000000000020202e602e2008202020700020207000202070002020202039c03880082020202ff02fa0082000000000202038e038400820000000002020202020200000202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003da00
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b6 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨271,1,false⟩],283,3⟩ :=
  MK (.cons b5 (.nil))
    40 558 0x020208e003d10082020207a203be0082020205d203a10082020204f503900082020204f4039000820202008002020800020202020000000000000000020204b90401000002020080020208000000020204a50401000002020080020208000202000000000000020203f50401000003e9020000020203e80402000002020080020208000202008002020800020200800202080002020080020208000000020203b5040100000000020203ad0401000002020080020208000202008002020800020200800202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204970387008202020700020205dd03b500820202058603a400820202049b038b0082020203e502fb0082020203e402fb008202020080020208000000020203dd0401000002020080020208000000020203b9040100000202000003af020000020203ae0402000002020080020208000202008002020800020200800202080002020080020208000387020000020203860402000011a2a389a094a2b701e1d4cadc88f09704f4bcb984c4eb2ac0f9bddb34b3d4d50fe3dd50e501872b090a00000202090000000000020202ff040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203d602f8008202020700000000000000000000000000000004ab00
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b7 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],271,4⟩ :=
  MK (.cons b2 (.cons b4 (.cons b6 (.nil))))
    45 559 0x02020bd203da00820202099303c60082020206dc03a80082020205db03960082020205da0396008202020080020208000000020205c70402e7020100020202e304030000020200800202080004d3020000020204d20402000002020080020208000000020204bd04010000020200800202080002020202000000000000000002020489040100000000020203fb04010000020200800202080002020080020208000202008002020800020200800202080003c5020000020203c404020000020200000000020203bb040100000202008002020800020200800202080002020080020208000202039d0395008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205b4039200820202070000000000000000000202058f038c00820202070000000000020204c50386008202020600020203f502fd008202020600020203c802f2008202020600020203bb02ef008202020600020203b002ee0082020206000202039202eb008202020600020202f602e3008202020600020202e302df0082020206000202060002020600020206000202020206000202060002020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ac00
    (by decide) ⟨135, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b8 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],257,4⟩ :=
  MK (.cons b7 (.nil))
    53 501 0x020207df03ba0082020207c203b20082020207a603af0082020206d903a80082020206a403a30082020205d003a10082020204d90397008202020499038a00820202048803870082020203f803860082020203d003830082020203ab02f900820202039302f500820202038302ef0082020202fc02ee0082020202f102ec00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206000202079603a9008202020600020206f903a70082020206000202069c03a0008202020600020205ef039c008202020600020205a50399008202020600020204ba0390008202020600020204810384008202020600020203f10380008202020600020203e202ff008202020600020203bd02fc0082020206000202039b02f30082020206000202038502ef008202020600020202f602e9008202020600020202ef02e80082020206000202060002020202060002020600020202020202020206000202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020206000000000000000000000003f200
    (by decide) ⟨128, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b9 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨241,1,false⟩],331,3⟩ :=
  MK (.nil)
    39 537 0x020205cf03cb0082020204fc03b9008202020493039d0082020203e0038c0082020203de038c008203dd020000020203dc0402000002020080020208000202008002020800020200800202080002020080020208000000020203ab040100000000020203a3040100000202008002020800020200800202080002020391038b008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202058e03c60082020204c803b40082020203ef03980082020203c203880082020203c00387008202020080020208000202008002020800020200800202080002020080020208000000020203a104010000039b0200000202039a0402000002020080020208000202038e03870082000000000000000000000000000000000000000000000000000000000000000000000000020203ad0381008202020700020203a403800082020207000202039602fd0082020207000202038502fa008202020700020203fb03ae0082020203d0039e00820202039603850082000000000000020203e603aa0082020203be039a00820202038803820082000000000000020202020202020203a7039c00820000000002020202020200000202000002020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049600
    (by decide) ⟨165, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b10 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨241,1,false⟩],307,3⟩ :=
  MK (.cons b9 (.nil))
    36 505 0x020208ce03e600820202079503d10082020205cb03b20082020204f003a00082020204ee039f0082020200800202080002020000000004e3020000020204e204020000020200800202080004a9020000020204a80402000004990200000202049804020000020200800202080002020080020208000202008002020800020200800202080003db020000020203da040200000000020203d104010000020200800202080002020080020208000202008002020800020203b0039e00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204d7039c008202020700020207cb03de0082020206b803ca00820202059103ac0082020204c4039a0082020204c2039a00820202008002020800049702000002020496040200000000020204870401000002020080020208000202008002020800020200800202080002020080020208000000020203cd0401000003c5020000020203c404020000020200800202080002020080020208000202008002020800020203a50399008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202048d0396008202020700000000000000000000000000000003f600
    (by decide) ⟨153, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b11 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨241,1,false⟩],277,3⟩ :=
  MK (.cons b10 (.nil))
    47 711 0x020224c604930082020213db03fa008202020b8a03d600820202088003c00082020206fb03c00082020200800202080000000202089d04049d0201000202048e04030000020200800202080006b1020000020206b004039902010002020398040400000202008002020800000002020689040385020100020203840403000002020080020208000000020205ad0402db020100020202d6040300000595020000020205940402000002020080020208000202008002020800020200800202080002020080020208000000020204b90401000004ad020000020204ac0402000002020080020208000202008002020800020200800202080003ff020000020203fe040200000202008002020800020203eb03bf0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206dc03bb008202020700020211f90489008202020cd203f10082020208b703cd0082020206f603b90082020206b303b800820202008002020800068102000002020680040385020100020203800404000002020080020208000000020205dd0402ef020100020202ee04030000020200800202080000000202058b040100000000020204f504010000020200800202080002020080020208000202008002020800020200800202080004a3020000020204a204020000000002020495040100000202008002020800020200800202080002020080020208000000020203eb040100000202008002020800020203da03b70082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205c503ad008202020700000000000000000000000000000005c400
    (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b12 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨241,1,false⟩,⟨271,1,false⟩],273,2⟩ :=
  MK (.nil)
    50 406 0x02023688049f008202021db60485008202020dcd03df0082020208a603c90082020207b003c8008209ed020000020209ec0404f7020100020204f60404000002020080020208000000020208fd0404c1020100020204be0403000002020080020208000000020206e90403b7020100020203b404030000020200800202080006bd020000020206bc0403a30201000202039e04040000020200800202080005d5020000020205d40402ef020100020202ea040400000000020205b90402dd020100020202dc0403000002020080020208000202008002020800020200800202080002020080020208000000020204d5040100000000020204c5040100000202008002020800020200800202080002020080020208000000020204930401000002020080020208000202008002020800020203f103c700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
    (by decide) ⟨136, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b13 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],233,4⟩ :=
  MK (.cons b8 (.cons b11 (.cons b12 (.nil))))
    44 595 0x02020aaf0496008202020aa40491008202020aaa03fb0082020209ee03ef0082020209b603e500820202099203db0082020208f003d80082020208c803cf0082020208b103ca0082020207f603c700820202069903bb0082020205ae03ac00820202059203a90082020204f803a70082020204ba03a300820202048303980082020203e103930082020203ca038d0082020203c0038b0082020203b1038900820202039e038500820202038c038100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060002020a9d04820082020209e903ee0082020209af03e20082020208fa03d80082020208d803cf0082020208b803cc00820202089103c40082020207fb03bf00820202079203bc0082020205da03b10082020204fe03a30082020204e6039f0082020204d0039d008202020499039a0082020203e8038f0082020203c9038b0082020203b503840082020203ac038300820202039e038100820202038c02fd0082020202fc02f90082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600020209a303e9008202020700020208d203de0082020207000202088903d4008202020700020207d403cb0082020207000000000000000000000000000000000000000000020202020600000000000000000000000000000004d000
    (by decide) ⟨116, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b14 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨227,1,false⟩],257,3⟩ :=
  MK (.nil)
    67 409 0x02020ab203fe008202020600020209f603f3008202020600020209d103e8008202020600020209ad03e50082020206000202098303dc008202020600020208ea03d6008202020600020208bc03d3008202020600020206e803c7008202020600020205e803b7008202020600020205c703b3008202020600020205aa03b1008202020600020204e203ad008202020600020204a303a2008202020600020203fd039d008202020600020203e40396008202020600020203d80394008202020600020203c70392008202020600020203b2038e0082020206000202039f038900820202060002020391038600820202060002020202020202020600020202020202020206000202020206000202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨128, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b15 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨223,1,false⟩],337,3⟩ :=
  MK (.nil)
    45 510 0x020206c403eb0082020205d603d60082020204d103b600820202049203a400820202048f03a3008202020080020208000202008002020800020200800202080002020080020208000000020203e5040100000000020203db04010000020200800202080002020080020208000202008002020800020203b903a200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203ee039b008202020700020203e3039a008202020700020203d00397008202020700020203b70392008202020700020204e303cf0082020204a503bd0082020203d603a00082020203ad039000820202039d0389008203ab020000020203aa0402000002020080020208000202039d038e0082000000000000000000000000000000000000020204c403cb00820202048d03b80082020203c3039c00820202039e038c00820202038903830082020200800202080002020396038a00820000000000000000000000000000020202020202020203ed03ba0082020203c403a900820000000002020202020200000000020200000202020202020000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fb00
    (by decide) ⟨168, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b16 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨223,1,false⟩],313,3⟩ :=
  MK (.cons b15 (.nil))
    37 455 0x02020b9b04880082020208f103f00082020206c903cd0082020205d103b900820202059c03b800820202008002020800000002020589040100000000020204f30401000002020080020208000202008002020800020200800202080002020080020208000000020204a1040100000495020000020204940402000002020080020208000202008002020800020200800202080003eb020000020203ea040200000202008002020800020203d903b7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204f003b4008202020700020207b203f20082020206a703dc00820202058603bb0082020204bc03a90082020204b203a8008204b7020000020204b604020000020200800202080002020080020208000202008002020800020200800202080003f3020000020203f2040200000000020203e704010000020200800202080002020080020208000202008002020800020203c303a7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c400
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b17 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨223,1,false⟩],283,3⟩ :=
  MK (.cons b16 (.nil))
    46 707 0x020234f304ba008202021bbc049e008202020d9503f40082020208e303dc0082020206f503db00820202008002020800000002020889040489020100020204840403000002020080020208000000020207cb0403e7020100020203e50403000002020080020208000000020206bf0403a30201000202039f04030000069d0200000202069c0403910201000202038e04040000020200800202080002020080020208000202008002020800020200800202080000000202059b04010000058902000002020588040200000202008002020800020200800202080002020080020208000000020204cb0401000002020080020208000202008002020800020204a103da0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202069403ce00820202070002020dce0491008202020aaa03f80082020207ab03d400820202069703bf0082020205c403be0082020200800202080005ff020000020205fe040890ec81c0c3cdb508b3b183fbbfa73884ebfdfaf11ae985e8ff0b93958903ebc12b0108030100020202ff04040000020200800202080005a5020000020205a40402db020100020202d20404000000000202058d04010000020200800202080002020080020208000202008002020800020200800202080004b5020000020204b40402000004a7020000020204a6040200000202008002020800020200800202080002020080020208000000020203f9040100000202008002020800020203e703bd008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205ae03ba008202020700000000000000000000000000000005c000
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b18 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨223,1,true⟩,⟨277,1,true⟩],283,2⟩ :=
  MK (.nil)
    43 412 0x000002020cd70406c5abaaf793b3d913fa81b59bd99f15edbbf4a59502f380bfaf20dbbb13f301b90f08030100020206ab04030000020200800202080008e3020000020208e20404b3020100020204b104040000020200800202080008990200000202089804049d0201000202048c0404000002020080020208000000020206f70406a1809fc9d4b9f501c8d9f5ffd6bb8101c080a7b4d88903a8a3c5b3ed03c7e0b39709a194fd0997fd02951b050a030100020203bb040300000000020206cf0403af020100020203a70403000002020080020208000202008002020800020200800202080002020080020208000000020205bf0401000005ab020000020205aa0402000002020080020208000202008002020800020200800202080004e7020000020204e604020000020200800202080002020080020208000202008002020800020204b503e30082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b19 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨223,1,true⟩,⟨271,1,false⟩],273,2⟩ :=
  MK (.nil)
    49 406 0x020207fd03ee008210fd020000020210fc0408bf020100020208be040400000202008002020800000002020ec70407a9020100020207a304030000020200800202080009d1020000020209d00404e9020100020204e804040000020200800202080008f9020000020208f80404c1020100020204bc0404000002020080020208000000020207bb0403df020100020203dd04030000078d0200000202078c0403c9020100020203c60404000002020080020208000202008002020800020200800202080002020080020208000000020205e90402f5020100020202f4040300000000020205d104010000020200800202080002020080020208000202008002020800058702000002020586040200000202008002020800020200800202080002020080020208000000020204cf04010000020204bd03ec0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
    (by decide) ⟨136, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b20 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨223,1,true⟩,⟨241,1,true⟩],283,2⟩ :=
  MK (.nil)
    49 454 0x0000020262db0405d4d7c4e0e2f5b71595aff6dcfae54bbfd8d2b88b0197beb2998f47f69cc301bba9cf03bcb315d72b090a030100020231ad040300000202008002020800000002021685040b8f02010002020b8204030000020200800202080012e1020000020212e00409b1020100020209b0040400000202008002020800000002020d9f0406d5020100020206cf040300000c9302000002020c92040693020100020206890404000002020080020208000202008002020800020200800202080002020080020208000000020208e90404b9020100020204b40403000008b5020000020208b404049d0201000202049a040400000202008002020800020200800202080002020080020208000000020207950403cd020100020203ca0403000002020080020208000202008002020800020200800202080006ab020000020206aa040200000202008002020800000002020681040100000202008002020800020205e404ab008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c300
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b21 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],223,4⟩ :=
  MK (.cons b13 (.cons b14 (.cons b17 (.cons b18 (.cons b19 (.cons b20 (.nil)))))))
    51 714 0x02020aa104d800820202070002020a8a04d100820202070002020a9a04c400820202070002020a8e04b3008202020700020234b905b3008202022fa8058a0082020220de04ce008202020adf04ae0082020209f804ad00820000020212ff99040acd9102010002020acd8e040300000202008002020800000000000000000000000000000000000000020209c90495008202020700020209ab0488008202020700020208dc03fc008202020700020208a303f1008202020700020234dc04d400820202319b04b60082020220a204880082020209d803ef008200000000000000000202368504c70082020230be04a900820202158203fe0082020209ac03e50082020207c303e4008202020080020208000000000000000000000000000000020207a103de00820202070000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020abb04c400820202060002020aa404b800820202060002020ace04a700820202060002020ac204a200820202060002020ad1048a00820202060000000000000000000000000000000000000002020ac504b1008202020ab604a1008202020ac8049c008202020aba0485008202020a9a03f90082020209e003ee0082020209bb03e400820202099803e10082020208ee03d80082020208d603d20082020208a903cf0082020206cb03c30082020205d303b30082020205b403b000820202059803ae0082020204d403aa008202020498039e0082020203f3039a0082020203db03930082020203d003910082020203bf038f0082020203ab038b008202020399038600820202038b038300820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206000000000000000000000005c700
    (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b22 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨211,1,false⟩],347,3⟩ :=
  MK (.nil)
    49 405 0x0202048a03ac008202020700020203fe03a9008202020700020203ea03a4008202020700020203d0039d008202020700020205d303ec0082020204fe03d700820202049503b70082020203e203a50082020203b5039400820000020203dd0401000002020080020208000202008002020800020203c603a3008200000000000000000000000000000000000000000000020205a803e70082020204dd03d20082020203fe03b30082020203cf03a10082020203a0038e008202020080020208000202008002020800020203bd039f00820000000000000000000000000000000000000202038f038700820202070002020202020204b303d50082020203ff03c20082020203b903a4008200000000000002020202020202020202020203c603bf008200000000020202020202000002020000020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨173, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b23 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨211,1,false⟩],331,3⟩ :=
  MK (.cons b22 (.nil))
    33 416 0x020209de04930082020207f703fb00820202068503d600820202059e03c10082020204d203c0008200000202059504010000020200800202080002020080020208000202008002020800020200800202080004bb020000020204ba0402000004ad020000020204ac0402000002020080020208000202008002020800020200800202080003ff020000020203fe040200000202008002020800020203eb03bf00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020208a6048c0082020206f903f40082020205ba03d00082020204e503bc0082020204ad03b8008202020080020208000202008002020800020200800202080002020080020208000000020204a904010000049d0200000202049c0402000002020080020208000202008002020800020200800202080003f1020000020203f004020000020203ea03b900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
    (by decide) ⟨165, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b24 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨211,1,false⟩],307,3⟩ :=
  MK (.cons b23 (.nil))
    42 662 0x020218b404b7008202020fc5049b0082020209d003f10082020207df03da0082020205ed03d9008202020080020208000000020207b70403df020100020203db04030000020200800202080006b1020000020206b00403990201000202039804040000068f0200000202068e04038d02010002020387040400000202008002020800020200800202080002020080020208000202008002020800059302000002020592040200000000020204ff040100000202008002020800020200800202080002020080020208000000020204c304010000020200800202080002020080020208000202049a03d800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205d503d4008202020700020211d104ad008202020cbe04920082020208ae03ea0082020206f403d30082020205c203d200820202008002020800000002020689040385020100020203840403000005eb020000020205ea04089ceca0f7b4edc92397b28186b9f701fbf7aaffffad03d692aec4c725dbd5c3099c990183912503010a030100020202f504040000020200800202080002020080020208000202008002020800020200800202080004f9020000020204f8040200000000020204e7040100000202008002020800020200800202080002020080020208000000020204af04010000020200800202080002020080020208000202048903d1008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202059403cd0082020207000000000000000000000000000000059300
    (by decide) ⟨153, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b25 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,false⟩,⟨211,1,false⟩,⟨283,1,false⟩],285,2⟩ :=
  MK (.nil)
    46 407 0x0202178204960082020209e603fb0082020207a703fa008202020080020208000af902000002020af80405bd020100020205bc0404000002020080020208000a8902000002020a880405870201000202058404040000020200800202080000000202089d04049d0201000202048e040300000000020207e50403f3020100020203f20403000002020080020208000202008002020800020200800202080002020080020208000000020206a30408a8fba0efeabda70a95ddbbb3e3990a91e2b2c0e911f0b5aebb06b484a108d8d919e75103010a030100020203910403000006890200000202068804038502010002020384040400000202008002020800020200800202080002020080020208000000020205b1040100000202008002020800020200800202080002020080020208000202008002020800020204df03f80082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨142, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b26 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,false⟩,⟨211,1,false⟩,⟨277,1,false⟩],279,2⟩ :=
  MK (.nil)
    49 404 0x020220f204a1008202020ab804850082020207fa0484008202020080020208000000020215c7040ae502010002020ae30403000002020080020208000ca102000002020ca004069302010002020690040400000202008002020800000002020b950405cf020100020205ca0403000002020080020208000000020208f90404c1020100020204bc040300000000020208b704049d0201000202049b04030000020200800202080002020080020208000202008002020800020200800202080006d9020000020206d80403af020100020203ac040400000000020206b90403a30201000202039c0403000002020080020208000202008002020800020200800202080005d9020000020205d8040200000202008002020800020200800202080002020080020208000202008002020800020204fc04820082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
    (by decide) ⟨139, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b27 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨211,1,true⟩,⟨271,1,true⟩],277,2⟩ :=
  MK (.nil)
    49 417 0x0000020225e90412f7020100020212f40403000002020080020208001bd102000002021bd0040df102010002020de80404000002020080020208000e8102000002020e8004078b020100020207800404000002020080020208000ccd02000002020ccc0406a9020100020206a604040000020200800202080009ed020000020209ec0404f7020100020204f604040000099d0200000202099c0404d1020100020204ce0404000002020080020208000202008002020800020200800202080002020080020208000797020000020207960403cd020100020203cb040400000000020206f30403bb020100020203b904030000020200800202080002020080020208000202008002020800000002020685040100000202008002020800020200800202080002020080020208000202008002020800020200800202080002020599048d0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
    (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b28 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨211,1,true⟩,⟨241,1,true⟩],311,2⟩ :=
  MK (.nil)
    45 411 0x0202008002020800000002022ffd041887020100020217fe04030000020200800202080017a1020000020217a0040bd102010002020bd0040400001487020000020214860405a6a1a0a7a9b4e301918cec9593869911a7c1ece681dd04c1b6e9ebcf05e0baf3f904acc59d54dd04db0803010002020a83040400000202008002020800020200800202080002020080020208000202008002020800000002020caf04069d0201000202069704030000000002020bc90405e7020100020205e4040300000202008002020800020200800202080002020080020208000000020209ab0404d7020100020204d5040300000202008002020800020200800202080002020080020208000202008002020800020200800202080007bd020000020207bc0403df020100020203de0404000002020080020208000202008002020800020206f704d5008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨155, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b29 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,false⟩,⟨211,1,false⟩,⟨223,1,false⟩],331,2⟩ :=
  MK (.nil)
    49 413 0x02021ffd05ca008202020ae8059b008202020a9e05990082000002021293eb040bffd102010002020bffcc04030000018b8b0200000202018b8a0445db020100020245c5040400000202008002020800020200800202080002020080020208000202008002020800000002021a9b040d9d02010002020d8d0403000016ef020000020216ee040bbf02010002020bb7040400000202008002020800020200800202080002020080020208000fc302000002020fc20407e5020100020207e104040000020200800202080002020080020208000202008002020800020200800202080002020080020208000afd02000002020afc0405c5020100020205be0404000002020080020208000202008002020800020200800202080009b1020000020209b00404d9020100020204d80404000002020080020208000202098905960082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨165, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b30 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],199,4⟩ :=
  MK (.cons b21 (.cons b24 (.cons b25 (.cons b26 (.cons b27 (.cons b28 (.cons b29 (.nil))))))))
    67 777 0x02020acb05e9008202020afe05d5008202020b9b05cd008202020b8e05c4008202020ba605b1008202020bac0599008202020bba0591008202020bd104ef008202020bca04de008202020ba804ce008202020bcc04c0008202020bc104bb008202020bde04af008202020bbf04a7008202020b8204a3008202020a9404920082020209c903fd0082020209b103f700820202099b03f50082020207d703f00082020206be03e00082020205e803da0082020205b403d000820202059d03cf0082020204fc03cb0082020204d303c60082020204b003c000820202049603bc00820202048303b80082020203f203b50082020203dc03b10082020203cb03ac0082020203bc03aa0082020203a803a6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206000202308106e2008202022ccd06a3008200000000000002020a87058a008202020700020209f0058200820202070002020a8c04f2008202020700020209e404de008202020700020232e005f5008202022e8d05c400820202208b04fe008202020afe04d90082020209cf04d80082000002024dd50426ed020100020226ea04030000000000000000000000000000000000000000020209a504bb0082020207000202099e04ac00820202070002020993049f008202020700020208df0493008202020700020233d70585008202022ff904e10082020221cf04ad008202020aea04900082020208b7048f0082000000000000000000000000020234e504f5008202022ef404d3008200000000020207d603fd008202020700020235ae04e600820202308d04c6008200000000020206c103eb0082020207000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068600
    (by decide) ⟨99, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b31 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨197,2,false⟩],199,3⟩ :=
  MK (.nil)
    66 409 0x020209e40687008202020ac605f1008202020b8405dc008202020b9805d6008202020b8c05d1008202020bab05be008202020b9f05a4008202020bbd059c008202020bdc04fa008202020bd504e8008202020bc604d7008202020bea04c8008202020bdf04c4008202020bf204b7008202020bdd04af008202020b9f04ab008202020aaf04990082020209e204830082020209ca03fe0082020209b303fb00820202088b03f60082020206e303e600820202068603e00082020205ce03d60082020205b503d400820202059103d10082020204e603cc0082020204c103c50082020204a503c100820202049103bd0082020203ff03ba0082020203e803b60082020203d603b10082020203c703af0082020203b103aa0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨99, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b32 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨193,1,false⟩],367,3⟩ :=
  MK (.nil)
    51 525 0x020208a304a80082020206f8048e0082020205b903e60082020204e603d00082020203dd03a7008204dd020000020204dc0402000002020080020208000202008002020800020200800202080004a7020000020204a6040200000202049f03ce0082000000000000000000000000000000000000000000000000000000000000020207cb04a20082020206b9048800820202059103e10082020204c703cc0082020203c703a00082020200800202080002020080020208000202008002020800000002020499040100000202049203c900820000000000000000000000000000000000000000000000000000020203b40399008202020700020203a403950082020207000202020205ec048b00820202059203f30082020204a303cf0082020203ef03bb0082020203e803b900820000000000000000020202020202020204dd03f80082020204a103e20082020203d203c000820000000000000202020204b803f000820202048303da0082020203bc03ba0082000000000000020202020202020203f703e10082000000000202020203e903de00820000000002020202000002020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048a00
    (by decide) ⟨183, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b33 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨193,1,false⟩],331,3⟩ :=
  MK (.cons b32 (.nil))
    35 531 0x020215c204d9008202020ea904ba008202020992048c0082020207bb03f300820202058a03d500820000020207a30403d3020100020203d104030000020200800202080002020080020208000202008002020800020200800202080005f9020000020205f80402ff020100020202fc0404000005e1020000020205e0040200000202008002020800020200800202080002020080020208000000020205910401000002020080020208000202008002020800020204dd03ef008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020fc804d0008202020bb504b10082020207ef04850082020206cb03ec0082020204e103cc0082020200800202080002020080020208000202008002020800020200800202080005db020000020205da0402000005c5020000020205c4040200000202008002020800020200800202080002020080020208000000020204fb0401000002020080020208000202008002020800020204ca03e900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204bb03bf008202020700020204ae03bc0082020207000202049803b7008202020700020203fb03b000820202070000000000000000000000000000000000000000000000049000
    (by decide) ⟨165, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b34 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨193,1,false⟩],311,3⟩ :=
  MK (.cons b33 (.nil))
    43 406 0x0202069803f30082020207000202338a04fa008202022a8704d8008202020fe504a50082020209e5048900820202068403ef00820202008002020800099d0200000202099c0404d1020100020204ce0404000008d7020000020208d60404ad020100020204ab0404000002020080020208000202008002020800020200800202080002020080020208000000020206eb0403b7020100020203b5040300000000020206cb0406c6f38ccace84a70281afeb839387bd08c9abb6f8f8c91ed4c9e5ccfb768cfdcae501e592d4fb01d993ef01f6d705a36f05010c030100020203a50403000002020080020208000202008002020800020200800202080005e7020000020205e60402000002020080020208000202008002020800020200800202080000000202059f0401000002020587048600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205d103e900820202070000000000000000000000039300
    (by decide) ⟨155, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b35 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨193,1,false⟩,⟨307,1,false⟩],309,2⟩ :=
  MK (.nil)
    44 407 0x020231f00587008202022dd604e300820202158204ae008202020a9604920082020206b203f900820202008002020800000002020ce30406b5020100020206b104030000020200800202080009fb020000020209fa040581020100020204fd0404000009a9020000020209a80404d7020100020204d4040400000202008002020800020200800202080002020080020208000202008002020800079f0200000202079e0406faaccb85e899a501abc2a6dbc49df702f49df792bef71bd9fdf293e11cfe9eca8d05c1e3a107a09901d708030100020203cf0404000006fb020000020206fa0403c1020100020203bd04040000020200800202080002020080020208000202008002020800068b0200000202068a0402000002020080020208000202008002020800020200800202080005bd020000020205bc04020000020205a2048e00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨154, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b36 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨193,1,true⟩,⟨283,1,true⟩],313,2⟩ :=
  MK (.nil)
    40 426 0x179d0200000202179c040bcf02010002020bce0404000002020080020208000fab02000002020faa0407d7020100020207d504040000000002020def0406e2a5dec7bbb5ad2491b9ab9f86c770b185ead19301a8a884e303fd888f02b7eb01e10908030100020206f704030000020200800202080002020080020208000202008002020800020200800202080009db020000020209da0404f7020100020204ed04040000099b0200000202099a0404d1020100020204cd0404000002020080020208000202008002020800020200800202080007df020000020207de0403f3020100020203ef040400000202008002020800020200800202080002020080020208000000020206e30406f0c0b4d4b9c48101f1a9addcae8df305ceda8b93dcc311f3caf3e8ed0acef194e50da2c1fd0a8091098909010a030100020203b104030000020200800202080006b5020000020206b4040200000202069f04b7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a700
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b37 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨193,1,true⟩,⟨277,1,true⟩],317,2⟩ :=
  MK (.nil)
    40 406 0x02020080020208000000020212830406dec3af8889e4c305cdfe8dda99972ae88bf795ed44caf1b0f94f8bb3971ecae501ada1511b010a0301000202098104030000000002021085040887020100020208820403000002020080020208000202008002020800020200800202080002020080020208000add02000002020adc0405b3020100020205ae040400000a8f02000002020a8e0407aa8eeef3b1a1e127bdc197c2f0851daa91e1ecad0c90b8a7fd0fe1b2e10fe901e12d0f030a030100020205870404000002020080020208000202008002020800020200800202080008af020000020208ae04049d020100020204970404000002020080020208000202008002020800020200800202080007a1020000020207a00403d3020100020203d00404000002020080020208000000020206eb0403b7020200000202008002020800020206c504c40082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
    (by decide) ⟨158, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b38 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨193,1,true⟩,⟨271,1,true⟩],307,2⟩ :=
  MK (.nil)
    47 409 0x00000202428504218502010002022182040300000202008002020800000002022ba30415d9020100020215d104030000020200800202080000000202168b040b8f02010002020b85040300000000020213970409cd020100020209cb0403000002020080020208000202008002020800020200800202080002020080020208000c8502000002020c840406850201000202068204040000000002020ba30405d7020100020205d1040300000202008002020800020200800202080002020080020208000993020000020209920404cb020100020204c90404000002020080020208000202008002020800020200800202080007eb020000020207ea0403f7020100020203f504040000020200800202080007ad020000020207ac0403df020100020203d60404000002020080020208000202008002020800020206e904d100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨153, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b39 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨193,1,false⟩],257,3⟩ :=
  MK (.cons b34 (.cons b35 (.cons b36 (.cons b37 (.cons b38 (.nil))))))
    26 417 0x020208fa04db008202020700020208db04ce008202020700020208b804c0008202020700020231ac05f0008202022dcb05c00082020220ca04fb008202020bd604d60082020208a804bc00820000000000000000000000000000020231ed05da008202022daf05ad0082020220be04eb008202020bfc04c80082020208ab04b00082020200800202080027bd020000020227bc0413e3020100020213de040400000202008002020800000002021e83040f8b02010002020f8104030000000000000000000000000000000000000000000000000000000000000202088d04a8008202020700020231f105c6008202022ddd059b00820202209b04dd008202020bdb04bc0082020207fe04a400820202008002020800000002021cbf040687aceceba0f2bd2c83b7f795edef03aac1d5ff9cdf0f89cbafaa8711dbe88ef103d4d9e502d3a10cb719010a03010002020e9f040300000202008002020800000000000000000000000000000000000000000000000202078e04910082020207000000000000000000000000000000000000000000000000000000000000000000039e00
    (by decide) ⟨128, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b40 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨193,1,false⟩,⟨241,1,false⟩],343,2⟩ :=
  MK (.nil)
    45 409 0x02020bcf05b50082020209a605830082020200800202080002020080020208000202008002020800020200800202080028e1020000020228e00414b1020100020214b0040400002199020000020221980410d1020100020210cc0404000002020080020208000202008002020800020200800202080013d7020000020213d60405cd97c6f28dcec501b5a1b8eafb80a507b6d081d7b8f506d4d3b0cabf0484f998f704c988ef07ccc51dc102cf010a030100020209eb04040000020200800202080002020080020208000202008002020800000002020ebb0407a10201000202079d0403000002020080020208000cf302000002020cf20406bb020100020206b9040400000202008002020800020200800202080002020080020208000ae102000002020ae00405b3020100020205b004040000020200800202080002020aac05af008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨171, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b41 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨193,1,false⟩],223,3⟩ :=
  MK (.cons b39 (.cons b40 (.nil)))
    37 457 0x02022a8108ae0082020227ea07cf008202021d8f06d0008202020afc05eb0082020209bf05b700820202008002020800000002027aef043dbb02010002023db7040300000202008002020800020200800202080002020080020208000000020225e30406e38988dd91d1c114d7a0e5c8bd9d01b399f2c4b4f5078cdcdce1b10afcd785bb0cbe9cbb11ac8f38d343030a030100020212f10403000002020080020208001cd702000002021cd6040eb702010002020eab040400000202008002020800020200800202080002020080020208000000020213ed0409fd020100020209f60403000002020080020208000000020212c30409a3020100020209a104030000020200800202080002020fe90687008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020209cd05ab008202020700020209b705a5008202020700020209b40599008202020700020209a6058900820202070002022e82078c008202022b9806c7008202021f9105e700820000000000000000020208ff04ea00820202070000000000000000000000000000000000000000000000000003c600
    (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b42 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨191,1,false⟩],293,3⟩ :=
  MK (.nil)
    72 405 0x02020b8304b100820202060002020ab2049a00820202060002020a980494008202020600020209ff0491008202020600020209ba048b008202020600020207ef03fa008202020600020206f403f3008202020600020206ab03e80082020206000202068c03e6008202020600020205de03e3008202020600020205a803dd008202020600020204fb03d6008202020600020204da03d2008202020600020204c203cd008202020600020204ac03ca0082020206000202049103c6008202020600020203fd03c1008202020600020202020202020203b603b3008202020600020202020600020202020202020206000202020206000202020202020600020202020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨146, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b43 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],191,4⟩ :=
  MK (.cons b30 (.cons b31 (.cons b41 (.cons b42 (.nil)))))
    35 549 0x0202099d06ac008202020600020209a706a3008202020600020209c8069f00820202060002020abc068800820202060002020b8c05f300820202060002020b9e05ec00820202060002020ba705e900820202060002020bb505e300820202060002020bc805cb00820202060002020bd405c200820202060002020bdd059c00820202060002020bd4058700820202060002020bf304f500820202060002020c8104e500820202060002020bf604e000820202060002020bd504d200820202060002020c8604c900820202060002020bfb04c50082020206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020209bf0693008202020700020209be068b008202020700020226e709d700820202258d08d9008202021bd807b6008202020abe06800082020209cc05df0082020200800202080003a38d020000020203a38c0401d1d1020100020201d1c6040400000202008002020800020200800202080002020080020208000000020237f9041bfd02010002021bfc0403000002020080020208002ec302000002022ec20417b7020100020217a1040400000202008002020800020200800202080002021cbf06dc00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600000000000000000004a200
    (by decide) ⟨95, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b44 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨181,1,false⟩],373,3⟩ :=
  MK (.nil)
    58 518 0x02020bac04da0082020208fc04ba0082020206cf048c0082020205da03f30082020203e503ad0082020200800202080002020080020208000202008002020800059302000002020592040200000202008002020800020204f403f00082000000000000000000000000000000000000000000000000000000000000020203d103a7008202020700020203c003a2008202020700020203aa039c008202020700020207ed04be0082020206d204a10082020205a103f70082020204d503e00082020204ca03dd00820000000000000000020202020202020205fb04a700820202059e048d0082020204ab03e50082020203f603d00082020203ef03cd008200000000000000000202020205c1049d0082020204f0048400820202048b03de0082020203dc03c90082020203d603c600820000000000000000020202020202020204df048c0082020204a203f40082020203d303d000820000000000000202020204cb048800820202049203f1008200000000020202020202048a03fa00820000000002020202020202020202000000000000020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048300
    (by decide) ⟨186, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b45 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨181,1,false⟩],337,3⟩ :=
  MK (.cons b44 (.nil))
    35 468 0x02022e9b05920082020216e504ed008202020bfe04b70082020209a5049a00820202058903db008202020080020208000202008002020800020200800202080002020080020208000000020207cd0403e7020100020203e6040300000000020207a50403d3020100020203d2040300000202008002020800020200800202080002020080020208000000020206ab0403990201000202039504030000020200800202080002020080020208000202008002020800020205d704950082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204e103ce008202020700020204d303cb008202020700020204bc03c60082020207000202049d03be00820202070002020cfc04e20082020209fa04c2008202020792049200820202068b03f90082020203fd03b400820000020205f90402ff020100020202fc0403000002020080020208000202008002020800020200800202080005a7020000020205a60402000002020080020208000202058603f50082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d100
    (by decide) ⟨168, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b46 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨181,1,false⟩],313,3⟩ :=
  MK (.cons b45 (.nil))
    44 724 0x0202308c05c7008202022c8a059c008202021e8a04de008202020b9104bd0082020206b80480008202020080020208000fbb02000002020fba0407df020100020207dd040400000dfd02000002020dfc04078b020100020206fe04040000020200800202080002020080020208000202008002020800020200800202080009e1020000020209e00404f7020100020204f00404000009a1020000020209a00404d1020100020204d00404000002020080020208000202008002020800020200800202080007e3020000020207e20403f3020100020203f10404000002020080020208000202008002020800020200800202080006e7020000020206e60403b7020100020203b3040400000202008002020800020206b704b800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202068103f9008202020700020230b9059e0082020226a704f8008202020f9e04bf0082020209f304a20082020205b503e40082000002020ad50405ab020100020205aa040300000202008002020800020200800202080002020080020208000202008002020800088302000002020882040489020100020204810404000007d7020000020207d60407dfe1bce4f2a3e3639dc8a7e8878f04c1d6dfcf93e105d8a5f889e501f2abb381038cbcb375e32d09010a030100020203eb0404000002020080020208000202008002020800020200800202080006d1020000020206d00403af020100020203a80404000002020080020208000202008002020800020200800202080005f5020000020205f404020000020205d6049d008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d100
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b47 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨181,1,true⟩,⟨307,1,false⟩],309,2⟩ :=
  MK (.nil)
    43 405 0x020206e9048a00820202008002020800000002021cf7040ec502010002020ebb04030000020200800202080011d1020000020211d00408e9020100020208e8040400000fdd02000002020fdc0407f1020100020207ee0404000002020080020208000202008002020800020200800202080002020080020208000acb02000002020aca0405ecdf9c83a2bbf901f9cab4818bbed30194cba0dff3e56285f6fba90fcdb29f0ffeef4fab5119010a030100020205a50404000009ff020000020209fe040581020100020204ff040400000202008002020800020200800202080002020080020208000000020208a304049d02010002020491040300000202008002020800020200800202080002020080020208000799020000020207980403cd020100020203cc0404000002020080020208000000020206e304010000020206cc04c20082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨154, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b48 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨181,1,false⟩,⟨283,1,false⟩],315,2⟩ :=
  MK (.nil)
    45 406 0x02020ca804fa0082020207f004b600820202008002020800000002022ec10417b7020100020217a0040300000000020223a10411db020100020211d004030000020200800202080002020080020208000202008002020800020200800202080010ef020000020210ee0408bf020100020208b7040400000fb502000002020fb40407df020100020207da04040000020200800202080002020080020208000202008002020800000002020bd70405ef020100020205eb040300000202008002020800020200800202080002020080020208000000020209cf0404e9020100020204e70403000002020080020208000000020208f30408839ac2d8edf1b93b93e283d39dc501fb87efa5d69105afedc1fc8307deb4cef1069c8bf30d810308030100020204b904030000020200800202080002020080020208000202089204f4008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
    (by decide) ⟨157, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b49 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,false⟩,⟨181,1,false⟩,⟨277,1,false⟩],323,2⟩ :=
  MK (.nil)
    46 412 0x02021f8605b4008202020c86058a0082020207ef04c20082000002025599042adf02010002022acc040300000000020235e1041af902010002021af00403000002020080020208000202008002020800020200800202080002020080020208000000020214970406c9e6f7b3d9cad13c9ab79aa6ea85638585c18fb112c59ecc9f2b9fe0e93bfa8f47d7190803010002020a8b0403000000000202129104098b02010002020988040300000202008002020800020200800202080002020080020208000d9902000002020d980406d5020100020206cc04040000020200800202080002020080020208000202008002020800000002020acf0405ab020100020205a704030000020200800202080009e1020000020209e00404f7020100020204f004040000020200800202080002020080020208000202008002020800020208bc05830082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
    (by decide) ⟨161, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b50 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨181,1,false⟩,⟨271,1,false⟩],331,2⟩ :=
  MK (.nil)
    44 410 0x02020c8c059b00820202088a04cf00820587cb02000002020587ca0402c3ed020100020202c3e50404000076f7020000020276f6043bc502010002023bbb0404000002020080020208000202008002020800020200800202080002020080020208000000020219b3040cdb02010002020cd90403000000000202169f0406a394afbc9a8d835e90dfdf94d4f338ea94e1f8d348d1fc93a12bcfc0b301ec8505850f0803010002020b8f040300000202008002020800020200800202080002020080020208000f9f02000002020f9e0407d1020100020207cf040400000202008002020800020200800202080002020080020208000bf502000002020bf4040681020100020205fa040400000202008002020800000002020ae90405bd020100020205b404030000020200800202080002020080020208000202008002020800020209a2059400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039700
    (by decide) ⟨165, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b51 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨181,1,false⟩],241,3⟩ :=
  MK (.cons b46 (.cons b47 (.cons b48 (.cons b49 (.cons b50 (.nil))))))
    37 592 0x020229b908b30082020227a607d3008202021cdd06d2008202020bc505fe0082020208d60598008200000202080000000202018d870446c5020100020246c30403000002020080020208000202008002020800020200800202080027ab020000020227aa0413d9020100020213d50404000002020080020208001dc902000002021dc8040eed02010002020ee4040400000202008002020800020200800202080002020080020208000000020214a304079dcd8fe390e1db33f7c2bdbaff8364d284f29cc112b0f88abd14caffc908a3fb05852503010a03010002020a9104030000020200800202080012f3020000020212f20409bd020100020209b90404000002020080020208000202108b068a008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020208c104fe008202020700020208b704ef008202020700020208aa04e10082020207000202089904d300820202070002022ea206df008202022ae506a0008202021ed605c80082000000000000000002022ec806c2008202022b9306870082000000000000020207d304ba00820202070002022ed806a9008202022bad05f1008202021fa505a300820000000000000000020207cb04a300820202070002022ffb05d8008202022bd305aa008202021fa104e9008202020bc904c700820000000000000000020206cd048300820202070000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cd00
    (by decide) ⟨120, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b52 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],181,4⟩ :=
  MK (.cons b43 (.cons b51 (.nil)))
    32 406 0x020207f706c6008202020700020217a80ee60082020218a80ddd0082020214b60aff0082020208d406d800820202089206bd0082020204b9e70a8f0082000000000000000000000000020208ac06ad008202020700020208b606a4008202020700020220c50ca3008202021ff20ade0082020218ed08ee008202020a8606b30082020208cf05f70082020202f38c07f00082000000000000000000000000020224e30a9e0082020223c30992008202021ae807df008202020aeb069d0082020208e605ce008202020080020208000196df02000002020196de044bb102010002024baf0404000002020080020208000000020261c10430e7020100020230e00403000002020080020208000202008002020800020229f706fe008200000000000000000000000000000000000000000000000000000000000000000000020208eb05c1008202020700020208ec05bb008202020700020208e505af008202020700020208e8059e0082020207000000000000000000000000000000000000000000000000000000000000000000000000000000039300
    (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b53 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨179,2,true⟩],239,3⟩ :=
  MK (.nil)
    65 407 0x02020bc7068a008202020bba0687008202020bef05f5008202020bfc05db008202020bfb05c4008202020c8c05b0008202020c8105a9008202020c8c0597008202020c92058c008202020c870587008202020cb204ef008202020bea04d2008202020bcd04cb008202020bb104c7008202020ae104c0008202020a9004ab0082020209d404a30082020208f004970082020208b404940082020207df04900082020206ff04890082020206b304810082020205fd03fb0082020205d603f60082020205b403f300820202058b03ee0082020204ec03e70082020204d103e40082020204ae03df00820202049903d800820202048603d70082020203f503d10082020203eb03d00082020203df03cc0082020203d303ca008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨119, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b54 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨173,1,false⟩],317,3⟩ :=
  MK (.nil)
    82 413 0x02020bc304e300820202060002020aeb04cb00820202060002020aab04c2008202020600020209fe04b4008202020600020209e804b1008202020600020209c504ac008202020600020208bd04a5008202020600020207cf049c008202020600020207830496008202020600020206ce0490008202020600020206a0048c008202020600020205e90487008202020600020205c10480008202020600020202020202020204c003ee00820202060002020202049f03e6008202020600020202020202020203e303d8008202020600020202020600020202020202060002020202020202020202020206000202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨158, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b55 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],173,4⟩ :=
  MK (.cons b52 (.cons b53 (.cons b54 (.nil))))
    47 513 0x020205dc07a20082020206000202068e079d008202020600020207c50785008202020600020207ee0780008202020600020208a706f7008202020600020208c906f2008202020600020209d506d900820202060002020ab406c200820202060002020ad606ba00820202060002020aeb06b700820202060002020b8e06b000820202060002020ba206a500820202060002020bb706a200820202060002020be3069200820202060002020bed068900820202060002020c8005f900820202060002020c8605e100820202060002020c9405da00820202060002020c9405c500820202060002020caa05b800820202060002020ca805b200820202060002020cbc059700820202060002020cb604f600820202060002020cb604ee00820202060002020c9804ea0082020206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206f006fe00820202089c06e70082020208bc06e20082020208f506d90082020208ff06d50082020209f206bc008202020aec06a6008202020af1069f008202020b91069b008202020b9f06940082000000000000000000000000000000000000000000000000000000000000000000000202060000000000000003fe00
    (by decide) ⟨86, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b56 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨167,1,false⟩],347,3⟩ :=
  MK (.nil)
    85 413 0x02020adb04d700820202060002020ac404d400820202060002020a9e04cf008202020600020209ec04c6008202020600020209bd04bc008202020600020208d304b50082020206000202088404af008202020600020207c104aa008202020600020206f304a4008202020600020206bb049d0082020206000202068b0499008202020600020202020202058f04880082020206000202020204e404800082020206000202020202020202049903f000820202060002020202048903ed008202020600020202020202060002020202020202020202020206000202060002020202020202020202020202020202020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨173, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b57 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨167,1,false⟩],191,3⟩ :=
  MK (.cons b56 (.nil))
    48 405 0x020206dd07a5008202020600020206fa07a0008202020600020207c10797008202020600020207e207920082020206000202099106f800820202060002020a8a06e000820202060002020aa106d800820202060002020abc06d400820202060002020ad806cd00820202060002020b8706c200820202060002020b8706bf00820202060002020bc106ae00820202060002020bdb06a400820202060002020be3069b00820202060002020c83069200820202060002020c87068f00820202060002020c9d05fe00820202060002020c9705ef00820202060002020ca505e800820202060002020cab05c800820202060002020cc505a300820202060002020cb0059900820202060002020cc3059500820202060002020caf058c00820202060002020bd104f100820202060002020b8c04e7008202020600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨95, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b58 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨163,1,false⟩],431,3⟩ :=
  MK (.nil)
    64 407 0x0202020209cf05880082020207ed04e40082020205ff04af0082020205a10494008202020591048f00820000000000000000020202020202020207c004ef0082020206b104ce00820202058c049d0082020204c704830082020204bb03fe0082000000000000000002020202078f04ea00820202068d04c90082020204f504980082020204b503ff0082020204a903fb0082000000000000000002020202020205fc04d600820202059f04b70082020204ac048a0082020203f903f20082000000000000000002020202020202020202020204e304be0082020204a504a1008200000000020204c504b4008200000000020204b404b10082000000000202020202020000000002020202020202020000000002020202000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨215, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b59 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨163,1,false⟩],367,3⟩ :=
  MK (.cons b58 (.nil))
    27 583 0x02022b9205ec0082020225dc05bc00820202108404f80082020209f904d60082020204b503cc0082000002020b870405c5020100020205c3040300000202008002020800020200800202080002020080020208000000020208ff0404c1020100020204bf0403000002020080020208000202008002020800020200800202080007dd020000020207dc0403f3020100020203ee04040000020207a904cf0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022ab905e0008202021dc505b2008202020dd004ef0082020209d104ce00820202049a03c4008202020080020208000202008002020800020200800202080008c9020000020208c80404ad020100020204a404040000020200800202080002020080020208000202008002020800020207b304c7008200000000000000000000000000000000000000000000000000000000000000000000000000000202048403bd008202020700020203f203b9008202020700020203d903b20082020207000202149205b7008202020dd9058d0082020208f104d10082020207ae04b30082020203c103a9008202020080020208000202008002020800020206bd04ad0082000000000000000000000000000000000000020203b003a50082020207000202020202020b8c05960082020208e704f00082020206c404b90082020205d6049d0082020205c3049800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c400
    (by decide) ⟨183, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b60 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨163,1,false⟩],337,3⟩ :=
  MK (.cons b59 (.nil))
    39 424 0x02022abf06b700820202288005fd008202021cab05ac008202020bd305840082020205d103f50082020200800202080002020080020208000202008002020800020200800202080012c7020000020212c60406a0ccc1ca8cc2f101a7c8c9a1afa2eb13d186929ae89773f88bf8d2c301ba96ab94b3529787ed02b6df01e151030a030100020209a3040400000000020210e70408bf020100020208b3040300000202008002020800020200800202080002020080020208000cbd02000002020cbc0406a90201000202069e04040000020200800202080002020080020208000202008002020800000002020a9304058d020100020205890403000002020080020208000000020209ad0404d7020100020204d6040300000202098104fc00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205a403e60082020207000202059503e4008202020700020204fb03de008202020700020204d803d600820202070000000000000000000000000000000000000003a500
    (by decide) ⟨168, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b61 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨163,1,false⟩,⟨313,1,false⟩],343,2⟩ :=
  MK (.nil)
    42 405 0x020229fa078b0082020227af06c6008202021cb105e6008202020cc505b70082020206c4049b008202020080020208000202008002020800020200800202080002020080020208000000020228970414930201000202148b040300000000020220e70406a1eae2bcc5a1850182ea9babeabff90198eef9d2ddad01cdb3d68db7019799adfb15b0a70cb74308030100020210b3040300000202008002020800020200800202080002020080020208000000020213c50409eb020100020209e204030000020200800202080002020080020208000202008002020800000002020eb10407a102010002020798040300000202008002020800000002020ceb0407c2acacbadba2c779adfee6c1a0fd07c9bd95f7dd07d882b38104f6dae918e8bb609b0908030100020206b5040300000202008002020800020200800202080002020ba805ae008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨171, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b62 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨163,1,false⟩],307,3⟩ :=
  MK (.cons b60 (.cons b61 (.nil)))
    50 764 0x020229ed07a600820202278306dc008202021c9705f7008202020cae05c60082020206d604a60082020200800202080002020080020208003b8d02000002023b8c041dd102010002021dc6040400002cb502000002022cb404169b0201000202169a040400000202008002020800020200800202080002020080020208001793020000020217920407acdfe191becaf721ceeee386f7ad268aeea6caad34a2e4c2cd01898ca3bd0188870383090803010002020bc90404000002020080020208000202008002020800020200800202080010a1020000020210a0040899020100020208900404000002020080020208000ea702000002020ea6040797020100020207930404000002020080020208000202008002020800020200800202080002020bda05bd008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206ce049f0082020207000000020206af049400820202070002022b8806c90082020227a5068d008202021cd805b9008202020c9b058f00820202068103fe0082000002023e8f041f9502010002021f8704030000020200800202080002020080020208000202008002020800020200800202080015a1020000020215a0040ad102010002020ad0040400000000020212ff0409c1020100020209bf04030000020200800202080002020080020208000202008002020800000002020dd10406ed020100020206e8040300000202008002020800020200800202080002020080020208000af502000002020af40405bd020100020205ba0404000002020080020208000000020209ff040581020100020204ff040300000202008002020800020209af058800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f900
    (by decide) ⟨153, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b63 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨163,1,false⟩],277,3⟩ :=
  MK (.cons b62 (.nil))
    38 583 0x020226bd08dd0082020224cf07f6008202021ba006ec008202020c83069a00820202078904e10082020200800202080002020080020208000202008002020800000002023cb9041ea502010002021e9c040300000202008002020800288b0200000202288a04149302010002021485040400000202008002020800020200800202080002020080020208000000020218dd040caf02010002020cae0403000002020080020208000000020216d9040bad02010002020bac04030000020215c5069f0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202078a04d80082020207000202279908af00820202259407d0008202021b9506d0008202020c8f06910082020206fd04d4008202020080020208007dbd02000002027dbc043ee702010002023ede04040000020200800202080002020080020208000202008002020800268302000002022682041385020100020213810404000002020080020208001ce902000002021ce8040eb702010002020eb40404000002020080020208000202008002020800020200800202080013f7020000020213f60409fd020100020209fb04040000020200800202080012cb020000020212ca0409a9020100020209a504040000020211e606880082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206f704c0008202020700000000000000000000000000000004c400
    (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b64 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨163,1,false⟩],257,3⟩ :=
  MK (.cons b63 (.nil))
    35 412 0x020207ad0590008202020700020207a70582008202020700020207a404f3008202020700020225dc099100820202239c08a0008202021ae1078c008202020bff06a300820202079b04ef0082020200800202080000000202019dbf0406ea88c390bab6ef24d9bea8e4e6a101f8f2cd9fd3f125819094e142a1c5a722e8d701bab9079d1b090a03010002024edf0403000002020080020208000000020243e304079d8dfeb7cb92f90cf8ad95b898cf4cffdfd2efc91cede2cfc12ea18c9976d8e301fffb0bbb25050a030100020221f1040300000202008002020800020200800202080002020080020208002189020000020221880410d1020100020210c4040400000202008002020800000002021dc30407d3f899bea8dda917ac87f6b8a1d53fb9d091c0af01b69fa6a8ed03c0a9b49d048efff5059d9708b32d0f0a03010002020ee10403000002020080020208000202179b06ba008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039900
    (by decide) ⟨128, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b65 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨163,1,false⟩],179,3⟩ :=
  MK (.cons b64 (.nil))
    29 406 0x020203be07ae0082020207000202020201f50ef70082020205d4cc1a9e00820000000000000202059906f3008202020700020207840fcb008202020af70ebb008202020ca30bcb0082020208b49b10d600820000000000000000020205e206d8008202020700020205fd06d0008202020700020212e90ef50082020214dc0dea0082020211f40b8a0082020208cc078e0082020206df069f008202020ba7be0bac0082000000000000000000000000020218e00ec00082020219c30dba0082020214fa0ae40082020209d706f500820202078905f4008202020cd8a609ca0082000000000000000000000000020207a205e70082020207000202079b05e1008202020700020207ab05d4008202020700020207b705c200820202070002021ee30cbb008202021ec80af10082020217ea08fa008202020aec06d30082020207ab05bc008202020e928a07fa0082000000000000000000000000020207ad05a000820202070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
    (by decide) ⟨89, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b66 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨157,1,false⟩],449,3⟩ :=
  MK (.nil)
    68 405 0x0202020209d505a00082020207f104f900820202068104c10082020205a404a5008202020592049f00820000000000000000020202020984059a0082020207bb04f40082020205e104bc00820202058b04a00082020204fb049a0082000000000000000002020202020207a2058300820202069b04df0082020204fe04ab0082020204bd04910082020204b0048b0082000000000000000002020202020202020202020205c804e70082020204f604c6008200000000020205a004db0082020204d704bc0082000000000202058904d80082020204c404b9008200000000020202020202020204d304ca008200000000000002020202020202020000000002020202000002020000020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨224, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b67 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨157,1,false⟩],373,3⟩ :=
  MK (.cons b66 (.nil))
    27 481 0x020228eb06a50082020225f605ee0082020216f905a0008202020ab104fa0082020204af03cd00820202008002020800020200800202080002020080020208000bc102000002020bc00405e3020100020205e00404000002020080020208000202008002020800020200800202080009c1020000020209c00404e5020100020204e004040000020208f404f20082000000000000000000000000000000000000000000000000000000000000000000000000000000000202049803c60082020207000202048503c1008202020700020203eb03ba0082020207000202279105f400820202179305c3008202020c8b04fe00820202099c04db0082020203d203b10082020200800202080002020080020208000202008002020800020207f804d4008200000000000000000000000000000000000000000000020203c003ad00820202070002020202020210c905cd008202020bf905a100820202088f04e20082020206ec04c20082020206ce04bb00820000000000000000020202020dbe05bd008202020aa105930082020207a604d60082020206a004b700820202068704b1008200000000000000000202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003de00
    (by decide) ⟨186, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b68 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨157,1,false⟩],337,3⟩ :=
  MK (.cons b67 (.nil))
    42 648 0x020228ba078e0082020225e406c8008202021baf05e8008202020cbd05b90082020205ec03fe008202020080020208000202008002020800020200800202080002020080020208000000020229bf0414e1020100020214df040300000000020221d70410f1020100020210eb0403000002020080020208000202008002020800020200800202080013ed020000020213ec0409fd020100020209f604040000020200800202080002020080020208000202008002020800000002020ec70407a9020100020207a30403000002020080020208000cfd02000002020cfc0406c7020100020206be04040000020200800202080002020bf805af00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205be03f0008202020700020205ae03ed0082020207000202059303e7008202020700020204ef03df008202020700020228c206b400820202269105fb00820202199105aa008202020adc05830082020204cb03d5008210bf020000020210be0408a50201000202089f040400000202008002020800020200800202080002020080020208000ca702000002020ca60407bb9b84d0ab9da501a2e7d8c9ccf68b038e9afbd9c2d514fdaea69fbf0c9f92ebb1078583cd21b08f02cd0803010002020693040400000202008002020800020200800202080002020080020208000a8502000002020a840405830201000202058204040000020209af04fb0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058500
    (by decide) ⟨168, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b69 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨157,1,false⟩],317,3⟩ :=
  MK (.cons b68 (.nil))
    43 413 0x02020693049e008202020700020228a707a50082020225ca06db008202021bb605f7008202020cad05c60082020205fa0487008202020080020208000202008002020800000002023a83041d8702010002021d8104030000000002022be704079dcdd4ef82eddd1994f2a8d8b18b36d4bdffb49f02d3b0bdfb910586b2f2c106eeaac30bacc503d709050a030100020215f3040300000202008002020800020200800202080002020080020208000000020216fd040bbf02010002020bbe0403000002020080020208000202008002020800020200800202080000000202109504088f0201000202088a0403000002020080020208000e9f02000002020e9e0408bfd7b7eac5a3b10f8fd58391b1cf41a5dc86c6b745d1d9c5f94283c0ff61cbeb1ed56f05030a0301000202078f040400000202008002020800020200800202080002020cb105bc00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨158, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b70 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨157,1,false⟩],283,3⟩ :=
  MK (.cons b69 (.nil))
    36 525 0x020223f509c800820202228108cd0082020219b007ad008202020be806af0082020206d604df008202020080020208000000020201cccd0466ab020100020266a604030000020200800202080002020080020208000202008002020800318b0200000202318a0418db020100020218c504040000020200800202080029d7020000020229d60414ef020100020214eb04040000020225f706d5008200000000000000000000000000000000000000000000000000000000000000000000000000000000020206c804cb008202020700020225c108970082020224ba07bc008202021adf06c1008202020ca506870082020206b104b0008202020080020208000202008002020800000002024adb0425af020100020225ad04030000020200800202080002020080020208000202008002020800000002021fc30407dfffede98cce8f03e2b6ccc2f99f0dc1e990a6cb0cedbcc8ed03b1afa53a8d01870f03010a03010002020fe104030000020200800202080018f7020000020218f6040cbd02010002020cbb04040000020200800202080002020080020208000202008002020800020211fd05fb0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206a404a90082020207000202069a04a5008202020700000000000000000000000000000000000000048a00
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b71 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨157,1,false⟩],257,3⟩ :=
  MK (.cons b70 (.nil))
    29 407 0x020206ed059d008202020700020206eb058e008202020700020206e904ff008202020700020221fa0ac90082020220cb09b40082020218f807f7008202020bcd06c10082020206e704fa0082000002020ec5b10409a2bf020100020209a2af04030000020200800202080001f7ab020000020201f7aa047bf302010002027bd504040000020200800202080002024bb607920082000000000000000000000000000000000000000000000000020222fd0a840082020221c508fd0082020219a607d0008202020be706b80082020206e404ed0082020200800202080002020080020208005e9b02000002025e9a0406e790d2c6bd80af63e0f9bec08fe904b9aec8e1d3a9029f85e0d0d907e182cea511f5e9971bcddd0cb72b090a03010002022f8d04040000020200800202080000000202469f04239b0201000202238f04030000020200800202080002022ad206f2008200000000000000000000000000000000000000000000000000000000000000000000020206df04e40082020207000000000000000000000000000000000000000000039400
    (by decide) ⟨128, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b72 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],157,4⟩ :=
  MK (.cons b55 (.cons b57 (.cons b65 (.cons b71 (.nil)))))
    34 476 0x02020190d966840082020203848333ee0082020203cca52b8b0082020203f707840082020207000202020204f10ede0082020208d20be70082020206c7b0169700820000000000000000020204d306e8008202020700020204ec06e000820202070002020ce40f99008202020fce0e8c008202020f800ba50082020207d607b00082020209dde20dd4008200000000000000000000020213930ee40082020214f10ddb00820202128b0afe0082020208f407970082020206b006830082020207b9920b970082000000000000000000000000020206bc05f5008202020700020206c405ef008202020700020206cf05e2008202020700020206de05cf00820202070002021aa60e9c008202021ac10cfe0082020215cc0aab008202020aa306f40082020206e105c9008202020289d109830082000000000000000000000000020206e105ad008202020700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201b3b465f60082020203b6bf2dde008200000000000000000000020203b107d4008202020600020204d507c40082020206000202058407be00820202060000000000000000000000000000000000000000000000000003d900
    (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b73 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨151,1,false⟩],463,3⟩ :=
  MK (.nil)
    72 433 0x02020cde05d70082020209e805a900820202078904e900820202068d04c90082020205f304c10082000000000000000002020202020209be05bc0082020207e105920082020205f804d500820202059e04b700820202058b04b00082000000000000000002020202020202020202020206e3059b0082020205ed04f40082020204e004bd0082020204a504a100820000000000000000020206a9058d0082020205c104e80082020204c304b300820000000000000202068705890082020205a704e40082000000000000020202020202020205bc04f90082020204ed04d6008200000000020205a504f50082020204db04d3008200000000020202020202020200000000000002020202000002020000020202020202000000000202020200000202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae00
    (by decide) ⟨231, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b74 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨151,1,false⟩],373,3⟩ :=
  MK (.cons b73 (.nil))
    34 584 0x020226d707800082020223d506bc0082020219a705de008202020b9d05b20082020204c503d6008202020080020208000202008002020800020200800202080012a3020000020212a20409930201000202099104040000020200800202080002020080020208000202008002020800000002020dd70406ed020100020206eb04030000020200800202080002020ca305a700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204ad03cf0082020207000202049903ca008202020700020203fe03c3008202020700020226f806c300820202238106880082020213e405b50082020209fc058d0082020203e503ba0082020200800202080002020080020208000202008002020800000002020ad50405ab020100020205aa04030000020209f605840082000000000000000000000000000000000000000000000000020203d203b5008202020700020203b503ad0082020207000202020223c306940082020213b505df008202020afe05940082020208df04f00082020208b204e8008200000000000000000202020217eb0680008202020fa705ce0082020209c505860082020207ed04e40082020207c304db0082000000000000000002020202020202020e8305de008202020ac805b00082020207ba04ee0082020206b104ce00820202069404c60082000000000000000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c500
    (by decide) ⟨186, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b75 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨151,1,false⟩],337,3⟩ :=
  MK (.cons b74 (.nil))
    39 558 0x020224f208830082020222c307ab0082020219aa06b4008202020ca605fd0082020205c8048800820202008002020800020200800202080002020080020208000000020236f9041bbd02010002021bbc04030000020200800202080002020080020208000202008002020800000002021baf040dd902010002020dd704030000020200800202080016a1020000020216a0040b9302010002020b9004040000020200800202080002020080020208000202128405f000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205b603f9008202020700020205ae03f6008202020700020205ad03f10082020207000202058803e8008202020700020226cf079200820202239e06cb008202021a9105ea008202020bcc05bc0082020204e203de00822391020000020223900411cb020100020211c80404000002020080020208000202008002020800020200800202080014ad020000020214ac040a9702010002020a96040400000202008002020800020200800202080002020080020208000ee902000002020ee80407b9020100020207b40404000002020080020208000d9702000002020d960406d5020100020206cb0404000002020cc105b2008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ab00
    (by decide) ⟨168, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b76 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨151,1,false⟩],313,3⟩ :=
  MK (.cons b75 (.nil))
    35 449 0x020223a1098b0082020220f5089b0082020219810788008202020c8d06a60082020205eb04b000820202008002020800000002020185a90442d9020100020242d4040300000202008002020800000002023eef041fbb02010002021fb704030000020200800202080002020080020208000202008002020800000002021fed040ff702010002020ff60403000002021dc906b7008200000000000000000000000000000000000000000000000000000000000000000000000000000000020205ea04a90082020207000202249608a00082020222ca07c30082020219e506c7008202020c8a068d0082020205cf049200820202008002020800589d0200000202589c042c8f02010002022c8e0404000002020080020208000202008002020800020200800202080021db020000020221da0410f1020100020210ed0404000002020080020208001aa302000002021aa2040d9d02010002020d9104040000020200800202080002020080020208000202008002020800020212d6068000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003be00
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b77 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨151,1,false⟩],271,3⟩ :=
  MK (.cons b76 (.nil))
    33 450 0x02021d8e0cde008202021ccd0b8b0082020216be098c008202020ae906e20082020206a10587008202020385800888008200000000000000000000000002021eb40bfb008202021df30abf00820202179708d8008202020ba106d90082020206a104f90082020203ffe707df00820000000000000000000000000202069d04f000820202070002021fbe0ba7008202021edd09fe0082020217ae08ab008202020bb606d000820202069204eb0082020207cd9607bb00820000000000000000000000000202068d04d6008202020700020222e109b600820202219808bf0082020218f907a3008202020bff06ae0082020205f304bb008202020080020208007df902000002027df8043f8502010002023efc04040000020200800202080002020080020208000202008002020800000002022ad7040883debfef9de4d90be8faace6f6c312d6ec81a2d30299b0f2d901a9bdef01ef9b07ed1b08030100020215ab040300000202008002020800020224fc06cc00820000000000000000000000000000000000000000000000000000000000000000000000000000020205f504b400820202070000000000000000000000000000000000000000000000000003bf00
    (by decide) ⟨135, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b78 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨149,2,true⟩],313,3⟩ :=
  MK (.nil)
    67 411 0x02020bee06b1008202020bf706ac008202020c85069a008202020c970693008202020ca205fe008202020c9905f9008202020c9705f0008202020c9605e3008202020bf405d3008202020bc405c8008202020b9d05bd008202020af805b6008202020ac705ad008202020a9e05a10082020209f8059b0082020209c1059100820202099e05840082020208fe05820082020208de04f70082020208c904f500820202089404ef0082020207e004eb0082020207a004e50082020206f104de0082020206db04da0082020206c704d900820202069804d50082020205e404cc0082020205c904c60082020205b104c300820202059b04be00820202058a04bb0082020204ee04b70082020204da04b00082020204c204af00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b79 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],149,4⟩ :=
  MK (.cons b72 (.cons b77 (.cons b78 (.nil))))
    44 633 0x020202a208960082020202d808900082020203c108860082020203f008810082020205ed07e30082020207b007c80082020207e807bf00820202088307bb0082020208ab07b30082020208ef07a700820202098d07a30082020209d30790008202020a860786008202020ab906fb008202020ae106f1008202020ae606ee008202020af006e4008202020b9106de008202020b8706db008202020bb606cc008202020be906b9008202020bf806b4008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600020242db66a40082020201939365dc0082020203f1e327950082020204b19722c00082020203a206fa008202020700020203c206f1008202020700020205ca0fbf0082020209ce0eaf008202020bb30bc20082020207f3c411c00082000000000000000002020cd20f89008202020fb80dfd008202020ee10b990082020207ec07bb0082020208dd930dd0008200000000000000000000020205ce0684008202020700020205d305fd008202020700020205e605f0008202020700020205fe05dd008202020700020214d40ebf0082020216800db90082020212cf0ae30082020209b207970082020205fc05d7008202020bbd860ac700820000000000000000000000000202069505ba0082020207000202069705aa0082020207000202069c059a0082020207000202068f058c0082020207000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f600
    (by decide) ⟨74, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b80 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨139,2,true⟩],373,3⟩ :=
  MK (.nil)
    67 411 0x02020bd306a2008202020bbb069c008202020bd60698008202020bbf0692008202020bc4068a008202020bb50686008202020af705fe008202020acf05f5008202020aa905f3008202020a8405e90082020209ed05e60082020209d005de0082020209b505d800820202099005d00082020208f205c60082020208e305c20082020208d405bf0082020208af05bb00820202088305ae0082020207ea05a60082020207d205a20082020207bb059b0082020207a805970082020206fc05920082020206d405880082020206a305870082020205f104fa0082020205d404f60082020205ba04ef0082020205a804ec00820202059c04e800820202059204e70082020204fe04e40082020204eb04de0082020204df04db00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨186, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b81 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨137,1,false⟩],433,3⟩ :=
  MK (.nil)
    107 407 0x02020a9205f40082020206000202020202020202099305df0082020206000202020208f505da008202020600020202020202088805bf00820202060002020202020202020202020206e8059e008202020600020206b205900082020206000202020202020202020205c304fc008202020600020205ac04f80082020206000202020202020202020206000202060002020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨216, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b82 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨137,1,false⟩],269,3⟩ :=
  MK (.cons b81 (.nil))
    51 413 0x020208b307be008202020600020208cd07bb008202020600020208ec07b00082020206000202099107aa008202020600020209a507a6008202020600020209e3079600820202060002020a9f078100820202060002020aba06fb00820202060002020abf06f900820202060002020ac506f300820202060002020ae206e000820202060002020afd06d800820202060002020b9106cc00820202060002020ba006c900820202060002020b9b06c500820202060002020b9b06be00820202060002020bb206b500820202060002020ba706ae00820202060002020bbe06a800820202060002020bbb06a300820202060002020bc0069d00820202060002020bc4069500820202060002020bbd069100820202060002020ba0068900820202060002020af7068000820202060002020ad005fe0082020206000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨134, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b83 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],137,4⟩ :=
  MK (.cons b79 (.cons b80 (.cons b82 (.nil))))
    56 483 0x02020293ad46e80082020204b19720f700820202049f0893008202020600020204c3088f008202020600020205870886008202020600020205e207f90082020206000202068307f50082020206000202078807e0008202020600020207c907d50082020206000202088607c900820202060000000000000000000000000000000000000000000000000000000000000000000000000000000000020202b608ab0082020204b5088d0082020204fd08840082020205a208800082020205df07f70082020206bb07ea0082020206d707e60082020207d107d200820202088407c60082020208cb07bb0082020208ec07b100820202098a07ad0082020209b307a30082020209d2079c0082020209d80799008202020a900789008202020ac906f4008202020ad906ef008202020adf06ec008202020af606e6008202020b8f06d4008202020ba906cc008202020ba206c0008202020bbf06bd008202020bc106b9008202020bb506b2008202020bd006a90082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060000000000000003e000
    (by decide) ⟨68, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b84 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨131,1,false⟩],491,3⟩ :=
  MK (.nil)
    110 405 0x0202020202020202020202020202079005c3008202020600020206f605bf008202020600020202020202020206b305b00082020206000202069d05ac0082020206000202020202020202020205d5059b008202020600020205c90598008202020600020202020202059b058f008202020600020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨245, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b85 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨131,1,false⟩],311,3⟩ :=
  MK (.cons b84 (.nil))
    58 413 0x0202099007a40082020206000202099807a1008202020600020209b1079b008202020600020209e00788008202020600020209f5078000820202060002020a9206f300820202060002020a9806f000820202060002020a9606eb00820202060002020ab706e400820202060002020ac006da00820202060002020ab906d300820202060002020ad706cc00820202060002020ac806c800820202060002020ae306c200820202060002020ae806b900820202060002020ae606b500820202060002020ae106ad00820202060002020af506a300820202060002020afb06a100820202060002020af2069800820202060002020aec069600820202060002020202020202020a8106810082020206000202020209e005fc00820202060002020202020208e805e90082020206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨155, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b86 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨127,1,true⟩],661,3⟩ :=
  MK (.nil)
    75 407 0x02020bd307a000820202099406d70082020206dc05f40082020205d405ba008200000000000002020b8707940082020208e506ce0082020206c305ec0082020205c105b3008200000000000002020202020209e907840082020207fe06c000820202068905e10082000000000000020202020202020208b406e800820202078306a80082000000000202089b06e40082020206f206a400820000000002020202020207d806d80082020206c2069a008200000000020207c706d40082020206b60697008200000000020202020202020206ea06c2008200000000020202020000020200000202020202020000020202020202000002020000020200000202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨330, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b87 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨127,1,false⟩],547,3⟩ :=
  MK (.cons b86 (.nil))
    38 435 0x020219a308be0082020215e007dc008202020dfa06d90082020207ae05d5008202020aa7069000820000000000000000020202020202020217b0089300820202148e07b8008202020bc406be0082020206e705c60082020208db05f900820000000000000000020216de08890082020212e207b0008202020ae306b80082020206d005c20082020208a305f4008200000000000000000202020202020202020213fb07dd008202020dce078b0082020208ed069c00820202068305b000820202078b05dc00820000000000000000020212d907d6008202020d8107850082020208cc06970082020205f705ad0082020206f605d8008200000000000000000202020202020ef107c0008202020b8506f20082020207d806890082020205c605a30082020206a905cc00820000000000000000020202020ddd07b2008202020ab306e70082020207af06800082020205b2059d00820202068d05c4008200000000000000000202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b000
    (by decide) ⟨273, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b88 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨127,1,false⟩],421,3⟩ :=
  MK (.cons b87 (.nil))
    41 450 0x020217d50bfb0082020217a00aca0082020211f808e0008202020a9d06ba008202020accc507e50082000000000000000000000202039303bc008202020700020218890bbe0082020217b80a9000820202129408b8008202020ab106af008202020380ff07c5008200000000000000000000020202020202020218f20ac600820202189009b20082020212a407f6008202020aa006990082020202afc20790008200000000000000000202020218db0aad008202021891099e0082020212a107e7008202020ab00694008202025fba07850082000000000000000002020202020219c609d60082020218b708d80082020211e407b50082020209b10680008202021adb06db0082000000000000000002020202020202020202020219f008f20082020217b60887008202020f8406f90082020207f705e6008202020cc906aa00820000000000000000020219c708ca0082020216b207e6008202020eaf06e10082020207ca05d9008202020b8a0696008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bf00
    (by decide) ⟨210, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b89 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨127,1,false⟩],331,3⟩ :=
  MK (.cons b88 (.nil))
    32 434 0x02020f8a0dbe0082020210d50cc1008202020ed30a830082020208e807a40082020206b4b40bbd008200000000000000000000020210870daf0082020211b50cb3008202020f8509f8008202020981079c0082020209a8dc0b85008200000000000000000000020203c204a7008202020700020203bd04a4008202020700020203c0049e008202020700020203c00495008202020700020213e30ce80082020214ad0bf10082020210c409c20082020209d806f50082020205b9c209b7008200000000000000000000020214b10cda0082020214ea0be50082020210ec09b90082020209e806ee0082020203e5e00998008200000000000000000000020203b803f8008202020700020203b503f3008202020700020203b003eb0082020207000202168f0ca800820202169d0bb60082020211bd0994008202020a9206d30082020203eaa608b2008200000000000000000000020203a303dd008202020700020203a203d30082020207000202039d03c8008202020700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003af00
    (by decide) ⟨165, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b90 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],127,4⟩ :=
  MK (.cons b83 (.cons b85 (.cons b89 (.nil))))
    37 640 0x02021a9c62ce00820202758161e10082020201f1e84cfc008202020298e741e20082020203c5cd26ec0082020204a3861fc90082020202ab05d7008202020700020202c905c70082020207000202020204890dea0082020205dae316bd0082000000000000020201e30edf0082020205ef0dd70082020208c30afa00820202069cf4149500820000000000000000020202f705a8008202020700020203e70ecb0082020207c40dc40082020209bf0aec0082020206d4d512ae0082000000000000000002020395058c00820202070002020ab30e81008202020ce00cff008202020cc70ab40082020207e207c80082020202bffa0df0008200000000000000000000020203ae04e700820202070002020bdc0def008202020df30cef008202020d930aa700820202088a07be0082020203cd990d93008200000000000000000000020203ba04db0082020207000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201b0d462b100820202028da946cc0082020202b9a43c9700820202038bb02edf0082020203fdf523b100820202049f8620e80082020204f0088e008202020600020205c508810082020206000202068a07f6008202020600020206d107ea008202020600020206e107e7008202020600020207a107dc008202020600020207c307d5008202020600020207d607d10082020206000202089a07c0008202020600020208f707aa008202020600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fd00
    (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b91 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],631,4⟩ :=
  MK (.nil)
    25 469 0x020204f105a50082020204ef05a40082020204f005a20082020204f1059f0082020204f4059c0082000000000000000000000000000000000000020204f1059f0082020204ed059d0082020204f0059a008200000000000000000000020204f4059c0082020204ee05990082000000000000000002020000000000000000000000000202079205f300820202078605f20082020206f305ef0082020206de05eb0082020206d005e70082020206ba05e60082020206a205df00820202069505dc00820202068205d90082020205ed05d40082020205d905cf0082000000000000000000000000000000000000000000000000000000000000000000000000000000000202020206dd05e70082020206c805e30082020206bb05df0082020206a605de00820202069005d700820202068305d40082020205f105d10082020205dd05cd0082000000000000000000000000000000000000000000000000000000000000020202020202020205f705cc0082020205ea05ca0082020205da05c60082020205c705c2008200000000000000000000000000000000020205dc05c30082020205cc05c0008200000000000000000202000000000000000000000000000000000000000000000000000000000000000003d200
    (by decide) ⟨315, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b92 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],607,4⟩ :=
  MK (.cons b91 (.nil))
    34 603 0x020204e605c200820202020002020202020204e605b80082020204eb05b30082020204e905b20082020204ec05af0082020204ee05ac0082020204ef05a90082020204ed05a8008200000000000000000000000000000000000000000000020207e6068d0082020207c906850082020207bc06840082020207a7068100820202078f05fd00820202078005f90082020206e705f80082020206cd05f00082020206be05ed0082020206a905ea00820202069205e50082020205fc05e00082020205e705db008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020204eb05b50082020204ee05af0082020204ed05ae0082020204ee05ac0082020204ef05a90082020204ec05a60082020204ef05a5008200000000000000000000000000000000000000000000020207d606880082020207ba06810082020207ad05ff00820202079905fc00820202078205f80082020206f305f40082020206db05f30082020206c105eb0082020206b305e900820202069f05e500820202068805e10082020205f205db0082020205df05d700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204e805b90082020204ea05b20082020204ef05ad0082020204ed05ac0082020204f005aa0082020204ee05a70082020204ed05a40082000000000000000000000000000000000000000000000000020202000202000000000000000000000000000004d800
    (by decide) ⟨303, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b93 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],577,4⟩ :=
  MK (.cons b92 (.nil))
    49 559 0x0202020202020202020204d405d8008202020200020204d505d400820202020002020202020204de05ca0082020204e205c40082020204e005c30082020204e405c10082020204df05be0082020204e305bb0082020204e105ba0082020204e905b30082020204e805b10082000000000000000000000000000000000000000000000000000000000000020208c306a80082020208a106a0008202020891069e0082020207f8069b0082020207dc06970082020207ca06930082020207ad069100820202078f06890082020206fd06860082020206e606820082020206ca05fd0082020206b105f700820202069a05f300820202068405ed0082020205f505e90082020205e805e60082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204ca05da0082020204d605d60082020204d605d50082020204da05d20082020204db05ce0082020204d705cc0082020204df05cb0082020204e105c40082020204e005be0082020204de05bd0082020204e405bb0082020204e605b80082020204e005b50082020204e905b40082020204eb05ad0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020202020200000000000000000000000000000000000004ac00
    (by decide) ⟨288, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b94 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],563,4⟩ :=
  MK (.cons b93 (.nil))
    54 621 0x020204b105f90082020204b505f80082020204bc05f40082020204c105ed0082020204c605ea0082020204ca05e60082020204c805e50082020204ce05e10082020204cf05dd0082020204cc05db0082020204ca05da0082020204d205d30082020204d905cd0082020204d805cc0082020204d405ca0082020204d805c60082020204e005c30082020204de05c20082020204dc05bc0082020204e205ba008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202020204bf05ee0082020202000202020202020202020204cd05dc008202020200020204d405d800820202020002020202020204da05ce0082020204db05c80082020204e005c70082020204e105c50082020204dd05c10082020204e005be0082020204de05bd0082020204e405b70082020204e105b50082000000000000000000000000000000000000000000000000000000000000020208d906ae0082020208b606a60082020208a506a400820202088b06a10082020207ee069d0082020207db06980082020207bd069700820202079e068e00820202078c068c0082020206f406880082020206d706830082020206bd05fd0082020206a505f800820202068f05f20082020205ff05ee0082020205f305eb0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ea00
    (by decide) ⟨281, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b95 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨547,1,true⟩],577,3⟩ :=
  MK (.nil)
    53 409 0x020204ae05ff0082020202000202020202020202020204c105ec008202020200020204c305e800820202020002020202020204cd05dd0082020204c605d70082020204d105d60082020204d205d40082020204cf05d10082020204d705cd0082020204d605cc0082020204d705c60082020204db05c40082020204dc05c1008200000000000000000000000000000000000000000000000000000000000000000000020209c106c800820202099706bf00820202098306be0082020208e406bb0082020208c206b60082020208ac06b100820202088906b00082020207e506a70082020207d006a40082020207b406a0008202020793069a0082020206f606940082020206da068f0082020206c206890082020206af06840082020206a1068100820202069505fe00820202068805fc008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨288, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b96 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨541,1,true⟩],587,3⟩ :=
  MK (.nil)
    53 405 0x0202020202020202020204b905f0008202020200020204bf05ec00820202020002020202020204c805e10082020204cd05db0082020204cb05da0082020204c705d80082020204d205d50082020204d005d10082020204ce05d00082020204d405ca0082020204d105c80082020204d505c5008200000000000000000000000000000000000000000000000000000000000000000000020209e006cf0082020209b306c700820202099f06c50082020208fe06c10082020208da06bd0082020208c406b800820202089f06b60082020207f906ad0082020207e306aa0082020207c606a60082020207a506a1008202020786069a0082020206ea06950082020206d0068f0082020206bd068a0082020206ae06870082020206a20684008202020694068200820202068505fd008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨293, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b97 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨523,1,true⟩],609,3⟩ :=
  MK (.nil)
    49 405 0x020204af05f900820202020002020202020204b605ee0082020204bb05e80082020204b905e70082020204be05e50082020204c305e10082020204c205de0082020204c005dd0082020204c405d60082020204c105d40082020204cc05d10082020204c805cd0082000000000000000000000000000000000000000000000000000000000000000000000000000002020acb06e7008202020a9706dd0082020209ff06dc0082020209d906d80082020209af06d300820202099506ce0082020208eb06cc0082020208bf06c30082020208a606c000820202088606bb0082020207df06b60082020207bc06af00820202079d06a900820202078006a30082020206eb069e0082020206da069b0082020206cd06970082020206be06950082020206ad06900082020206a2068d008202020695068b00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨304, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b98 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],491,4⟩ :=
  MK (.cons b94 (.cons b95 (.cons b96 (.cons b97 (.nil)))))
    65 653 0x020202e306e60082020202ed06e30082020202f706de00820202039206d400820202039606d20082020203b406c40082020203bf06bf0082020203cc06b80082020203d506b30082020203da06af0082020203de06ad0082020203e006a90082020203ef06a20082020203f2069e0082020203f8069a0082020203fe06990082020204800695008202020486069100820202048a068f00820202048c068d008202020494068600820202049a068000820202049b05ff00820202049805fc0082020204a005f90082020204a105f50082020204a505f40082020204a905ed0082020204a805eb0082020204ad05e80082020204af05e40082020204b405de0082020204b505da0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202020202020202020203e106aa008202020200020203f306a50082020202000202020202020202048d06940082020202000202049406900082020202000202020202020202020204ac05fd0082020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204890698008202020200020202020202020204a20687008202020200020204a20683008202020200000000000000000000000000000000000000000000000000020202020202020204a1068300820202020000000000000000000000000000000000020200000000000000000000000000000000000000000000000000000000000000000000058a00
    (by decide) ⟨245, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b99 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨487,1,true⟩],631,3⟩ :=
  MK (.nil)
    49 437 0x0202048b06890082020204930683008202020495068200820202049805ff00820202049805fc00820202049f05f800820202049e05f70082020204a405f00082020204a705ee0082020204a805eb0082020204ab05e70082020204af05e10082020204aa05dd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020d8b07a0008202020cbc0795008202020c980793008202020be0078f008202020ba30789008202020afe0784008202020ac20782008202020a8406f70082020209e206f40082020209b506ef00820202098006e80082020208d206e00082020208a806da00820202088206d30082020207e706ce0082020207d106ca0082020207c006c60082020207ac06c300820202079706be00820202078806bb0082020206f806b80082020206e806b40082020206d206b10082020206b706aa0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b200
    (by decide) ⟨315, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b100 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨463,1,true⟩],631,3⟩ :=
  MK (.nil)
    56 507 0x020203e7069d0082020203e806970082020203ee06950082020203ef06930082020203f7068f0082020203f9068c0082020203fb068b0082020204830684008202020481068100820202048705fe00820202048a05fa00820202048d05f400820202049405f000820202049705eb00820202049505e6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020ff607d0008202020f8207c4008202020ece07c2008202020dfe07be008202020da907b7008202020cf407b1008202020ca307af008202020bcf07a3008202020ba1079f008202020ae5079a008202020aa107920082020209e5078a0082020209af07830082020208ff06fc0082020208dd06f60082020208c206f10082020208ac06ed00820202089406ea0082020207fa06e50082020207e806e10082020207d406de0082020207c106d90082020207a606d700820202078506ce0082020206ea06c90082020206da06c20082020206cd06c10082020206c006bc00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f800
    (by decide) ⟨315, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b101 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],463,4⟩ :=
  MK (.cons b98 (.cons b99 (.cons b100 (.nil))))
    49 431 0x02020202020201f6078b00820202020002020202020202020202020202d106eb008202020200020202f506dd008202020200020202ff06d8008202020200020202020202020203a506c6008202020200020203ae06c10082020202000202020202020202020203cf06ad008202020200020203d206a90082020202000202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020202038d06d5008202020200020203ad06c7008202020200020203b706c3008202020200020202020202020203d406b1008202020200020203dd06ad0082020202000202020202020202020203fd0698008202020200020203ff0694008202020200020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ac00
    (by decide) ⟨231, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b102 : CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨461,1,true⟩],499,3⟩ :=
  MK (.nil)
    66 409 0x02020292078200820202029b06fe0082020202ab06f90082020202c706ef0082020202c906ed0082020202f006de0082020202f906da00820202038b06d200820202039106cd00820202039d06c900820202039f06c80082020203a906c30082020203b506bc0082020203bd06b80082020203c406b40082020203c606b20082020203cc06ae0082020203d106aa0082020203d106a80082020203d806a60082020203e2069f0082020203eb06980082020203e906970082020203ed06950082020203f406910082020203f6068e0082020203f5068c0082020203fe06850082020203fe06830082020203ff068000820202048805fb00820202048d05f600820202048905f100820202049305ec00820202049705e80082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨249, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b103 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨457,1,true⟩],631,3⟩ :=
  MK (.nil)
    59 541 0x020203d806a20082020203df069c0082020203e4069b0082020203e806980082020203e606950082020203ec06910082020203ef06900082020203f906890082020203fb06860082020203fe06830082020203fd05ff00820202048505f900820202048905f500820202048605ef00820202048d05eb00820202048f05e8008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020210f207dd008202020ff007d2008202020fb607cf008202020ede07cb008202020dff07c4008202020dc607be008202020cec07bb008202020c9107af008202020bde07ab008202020b9d07a6008202020ad4079e008202020a9307960082020209d9078f0082020209a6078700820202098107810082020208e506fc0082020208ce06f80082020208b406f500820202089806ef00820202088506eb0082020207f006e90082020207dc06e40082020207c006e100820202079d06d900820202078006d30082020206ef06cc0082020206e206cb0082020206d406c60082020206ce06c50082020206c806c3008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049a00
    (by decide) ⟨315, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b104 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨433,1,true⟩],631,3⟩ :=
  MK (.nil)
    66 611 0x020203a206b80082020203ad06b20082020203af06b00082020203b206ae0082020203b806aa0082020203bd06a60082020203bf06a50082020203c6069e0082020203c9069c0082020203cc06980082020203d206930082020203d9068e0082020203d806890082020203e306840082020203e506800082020203e905fd0082020203ea05f90082020203eb05f70082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020216f0089c008202021587088f0082020214a2088c00820202138c08870082020211ef088000820202119207f800820202108407f6008202020ef807e8008202020eac07e4008202020dcc07de008202020ce107d5008202020c8507cc008202020bb507c4008202020aee07bb008202020abd07b4008202020a9607af0082020209f707aa0082020209d507a70082020209b007a1008202020998079c0082020208fc07990082020208e207940082020208be079100820202089207870082020207ed07810082020207d806f90082020207c706f80082020207b606f20082020207ae06f10082020207a706ef00820202079806ee0082020206fc06e80082020206e906e10082020206e206df008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e000
    (by decide) ⟨315, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b105 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],433,4⟩ :=
  MK (.cons b101 (.cons b102 (.cons b103 (.cons b104 (.nil)))))
    60 603 0x02020202020202020f07c8008202020200020202022907c2008202020200020202020202018507aa00820202020002020202020202020202020201ee07890082020202000202029806fa008202020200020202a606f5008202020200020202020202020202d206e2008202020200020202dc06de00820202020002020202020202020202038706c80082020202000202038f06c4008202020200020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202019107a800820202020002020202020201e2079100820202020002020202020202020202020202bf06f1008202020200020202e506e2008202020200020202f006dd0082020202000202020202020202039606cb0082020202000202039f06c70082020202000202020202020202020203c306b2008202020200020203c906ae00820202020002020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201a007a40082020201ae07a00082020201d607950082020201f0078d0082020201fb078900820000000000000000000000000000000000000000020202000000000000000000000000000000000000000000000004d800
    (by decide) ⟨216, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b106 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨421,1,true⟩],641,3⟩ :=
  MK (.nil)
    66 409 0x020219cb08b40082020218b708b10082020216df08ab00820202158308a3008202021483089c0082020212c3089900820202118a088a0082020210a70886008202020fad07ff008202020ea607f6008202020db307ec008202020cd007e4008202020bfa07da008202020bbe07d3008202020b8f07cd008202020aeb07c8008202020ac307c5008202020a9707be0082020209fa07b90082020209da07b60082020209bb07b000820202099107ad0082020208de07a30082020208b4079c00820202089c079400820202088807930082020207f6078d0082020207ed078b0082020207e407890082020207d307880082020207b4078200820202079e06fa00820202079706f800820202079006f70082020206fc06f50082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨320, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b107 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨421,1,true⟩],511,3⟩ :=
  MK (.cons b106 (.nil))
    70 405 0x0202020201be0796008202020200020201eb0786008202020200020201f90782008202020200020202020202020202a906ee008202020200020202b506ea0082020202000202020202020202020202e306d4008202020200020202eb06d0008202020200020202020202038106c400820202038c06bd00820202038d06bc00820202039106b900820202039606b600820202039e06b200820202039f06b10082020203a706a90082020203aa06a70082020203b106a30082020203b6069f0082020203bd06990082020203c106940082020203c1068f0082020203cb068b0082020203ce06870082020203d206840082020203cf06820082020203d505fe00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021caa08c200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨255, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b108 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨397,1,true⟩],661,3⟩ :=
  MK (.nil)
    67 411 0x02021c8708ee0082020218ef08dd0082020217a108d80082020215ae08d00082020213b008c60082020211e108b90082020210b608b0008202020fa708a5008202020ec6089c008202020dfc0896008202020dc30890008202020d85088c008202020cc20885008202020c9707ff008202020be607fb008202020bb907f4008202020afc07f1008202020ab307e50082020209f907de0082020209d707d50082020209bc07d30082020209a207cc00820202099507cb00820202098a07c80082020208f307c60082020208c807c00082020208ab07b70082020208a207b400820202089907b30082020207ff07b10082020207e707a90082020207df07a60082020207d807a50082020207bc07a30082020207a1079800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨330, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b109 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨397,1,true⟩],571,3⟩ :=
  MK (.cons b108 (.nil))
    61 415 0x020201c60789008202020200020201d3078400820202020002020202020202020202028b06ed0082020202000202029406e900820202020002020202020202af06dd0082020202bb06d60082020202be06d50082020202c206d20082020202ca06ce0082020202d106ca0082020202d306c90082020202df06c10082020202e406bf0082020202e906bb0082020202f006b60082020202f606b10082020202fe06ac00820202038706a600820202038c06a200820202038e069e008202020395069b008202020397069900820202039b069500820202039e06920082020203a00690008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022d8a099e008202022c9e098d008202022be9098a008202022780098400820202229a08fa008202021fd208f1008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
    (by decide) ⟨285, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b110 : CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨383,1,true⟩],557,3⟩ :=
  MK (.nil)
    67 408 0x02025d07a5008202026d07a0008202027c079b008202020180079900820202018e07940082020201a4078c0082020201b007880082020201bc07830082020201bf07820082020201cb06fd0082020201d506f90082020201dd06f60082020201df06f50082020201f206ec00820202028206e500820202028506e400820202028b06e100820202029306dd00820202029906d900820202029b06d80082020202ab06d00082020202af06ce0082020202b606ca0082020202bd06c50082020202c806bf0082020202ce06bb0082020202d506b50082020202de06b00082020202e206ad0082020202e706aa0082020202e906a70082020202ef06a30082020202f306a00082020202f6069e0082020202fa069a00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039500
    (by decide) ⟨278, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b111 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,true⟩,⟨67,1,true⟩],383,4⟩ :=
  MK (.cons b105 (.cons b107 (.cons b109 (.cons b110 (.nil)))))
    56 412 0x02023107b2008202024207ad008200000000000000000000000002020200020202000202020223cd12ed00820202258f12d50082020226df11c400820202278611a80082020228a910a90082000002020200020202000202020202020000020202000202000002020200020202020000020202000202020202020202020202024a07b100820202020002027e07a10082020202000202018e079c00820202020002020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020000020202000202020002020202020200000202020002020000020202000202020202024d07b700820202020002020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020200000000000000000000000000000000000000000000000000000000039900
    (by decide) ⟨191, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b112 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨373,1,true⟩],709,3⟩ :=
  MK (.nil)
    67 411 0x020218f109960082020216b209880082020214e808fe0082020213d208f70082020212e408f00082020211ed08eb0082020210f208e20082020210a408db008202020fce08d7008202020f8008cf008202020e9808cb008202020da008bd008202020cc208b4008202020c8d08a9008202020be308a7008202020bbb089f008202020ba8089d008202020b96089a008202020af40898008202020ab50891008202020a8a08860082020209fc08830082020209ef08820082020209ca07ff0082020209a807f500820202099d07f300820202099207f10082020208ea07ef0082020208c607e20082020208b507e000820202089d07db00820202088607d60082020207f807d10082020207ec07cf0082020207df07cc00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨354, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b113 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨373,1,true⟩],631,3⟩ :=
  MK (.cons b112 (.nil))
    47 415 0x020201c306f80082020201d306f10082020201d606ef0082020201db06ed0082020201e506e90082020201ee06e50082020201ef06e30082020201ff06dc00820202028406d900820202028c06d500820202029506d000820202029f06ca0082020202a706c60082020202b006c00082020202b606bb0082020202bd06b80082020202c206b40082020202c506b20082020202cb06ae0082020202cc06ab0082020202d206a80082020202d706a40082020202d906a20082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022ed50a9b008202022f8a0a87008202022ed20a83008202022df709fb008202022d8c09ef008202022cc609e4008202022bcf09e1008202022acb09cc0082020229fc09c60082020226a409bc0082020220aa09b0008202021c8909a1008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
    (by decide) ⟨315, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b114 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,true⟩],369,4⟩ :=
  MK (.cons b111 (.cons b113 (.nil)))
    79 404 0x020218b214810082020219cd13f3008202021b8113df008202021cef13c6008202021e8e13b9008202021fe313a10082020221dd13830082020221ef12fe0082020223e112e10082020223f112dc00820202258612cb0082020225b4129a0082020226a411cb00820202278810ec0082020227d610c10082020227fa10ad0082020228a71085008202020000020202000202020202020202020200000202020000000202020002020507ba00820202020002020202020202024707a500820202020002025607a00082020202000202020202020202020201980789008202020200020201a307850082020202000202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020200000000000000000000039100
    (by decide) ⟨184, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b115 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨367,1,true⟩],727,3⟩ :=
  MK (.nil)
    67 411 0x020217c7099c00820202168909940082020214fe098d0082020213eb09880082020212d408fe0082020211f408f700820202118d08f30082020210b008ea008202020fb508e6008202020ea808d7008202020dbb08ce008202020cfd08c2008202020ccd08c1008202020c9f08b8008202020c8a08b6008202020bf508b3008202020bce08b1008202020b8708a9008202020ad7089e008202020ac7089b008202020ab90899008202020a9008960082020209e9088c0082020209dd088a0082020209d108880082020209a508850082020208fd07f80082020208ea07f60082020208d007f10082020208b707eb0082020208a707e700820202089a07e400820202088c07e10082020207f507de0082020207e107d600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨363, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b116 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨367,1,true⟩],631,3⟩ :=
  MK (.cons b115 (.nil))
    47 439 0x020201a306ff0082020201b406f80082020201b706f70082020201be06f40082020201c706f00082020201d006ec0082020201d306ea0082020201e306e30082020201e806e00082020201f006dc0082020201f906d700820202028406d100820202028d06cc00820202029606c700820202029f06c20082020202a406be0082020202a906bb0082020202ab06b90082020202b106b40082020202b806b10082020202ba06af0082020202bf06ab0082020202c206a90082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022eb80ac2008202022ddc0aac008202022eb30aa8008202022ea10a9f008202022dea0a93008202022da30a88008202022cab0a84008202022ba509ee008202022ad309e70082020229e509dd0082020227bc09d00082020221a609c0008202021cf409b50082020219cd09a7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b400
    (by decide) ⟨315, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b117 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,true⟩],359,4⟩ :=
  MK (.cons b114 (.cons b116 (.nil)))
    82 406 0x0202020214dd14aa0082020216c414950082020217d114880082020219b813f4008202021bb713da008202021cb013ce008202021e9913b50082020220a113970082020220c713910082020221cf12f50082020222c412ef0082020223d712df00820202249d12d400820202258012bf0082020225bf11d70082020226ca11a80082020226ea11910082020226ed10e5008202020000020202000202020202020202020200000202020000000202020000000202020002020202020202022207ad00820202020002023107a80082020202000202020202020202020276079100820202020002020182078c008202020200020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
    (by decide) ⟨179, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b118 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,true⟩],347,4⟩ :=
  MK (.cons b117 (.nil))
    68 704 0x02020107a6008202020a07a3008202020f07a100820202280798008202023c0791008202024007900082020247078d00820202530789008202025d078500820202600783008202027406fb008202027a06f900820202018306f500820202018f06f000820202019c06e90082020201a706e40082020201b306de0082020201bc06da0082020201c306d60082020201c906d30082020201cd06d00082020201d506cc0082020201db06c80082020201dd06c60082020201e606c20082020201e906c00082020201f506b80082020201fd06b30082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200020202020a07a9008202020f07a7008202021d07a2008202022b079e0082020234079b00820202380799008202025007910082020263078900820202670788008202026e07850082020278078100820202018206fd00820202018606fc00820202019806f400820202019e06f10082020201a706ed0082020201b106e80082020201be06e20082020201c806dd0082020201d306d70082020201dc06d20082020201e206cf0082020201e806cb0082020201eb06c90082020201f406c50082020201f906c10082020201fc06bf00820202028306bb00820202028706b900820202029106b100820202029806ac00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000000000000000000000005bd00
    (by decide) ⟨173, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b119 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨337,1,true⟩],823,3⟩ :=
  MK (.nil)
    66 409 0x020213a609d80082020212f109d300820202129009d10082020210e709c6008202020ff909b8008202020fd809b4008202020fb809b2008202020edf09ae008202020e8e09a1008202020df5099d008202020ddd099b008202020d850998008202020cb70987008202020c930984008202020be108fd008202020bb308f6008202020b9708f0008202020b8008ed008202020ae608e8008202020abe08e4008202020a9c08db008202020a8a08d80082020209f508d40082020209de08d00082020209c908cb0082020209ae08c800820202099808c100820202098b08be00820202098008bb0082020208f108ba0082020208e308b40082020208d908b30082020208c708b00082020208ba08ab0082020208ae08aa0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨411, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b120 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨337,1,true⟩],631,3⟩ :=
  MK (.cons b119 (.nil))
    56 606 0x020201079a008202020d079600820202190792008202021c0791008202023207880082020239078600820202430782008202024f06fd008202025e06f6008202026a06f1008202027706eb00820202018106e600820202018906e300820202019006df00820202019406dd00820202019d06d80082020201a406d50082020201a806d30082020201b006ce0082020201b406cc0082020201c106c40082020201c806bf0082020201d306b90082020201d406b80082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022a890cc7008202022a850ca8008202022ab90ca2008202022a970c96008202022ac60c85008202022ab10bf5008202022ad90bf0008202022abf0bd1008202022ad90bc8008202022af30bba008202022ae00ba8008202022ace0b92008202022a910b8200820202298b0aef0082020228a70ae00082020227d30ad600820202278f0acc0082020226bf0ac50082020225e40ab80082020225a40aaf0082020224ac0aa90082020221990a9d008202021dbd0a970082020219da0a8400820202178b09f70082020215d909e80082020214d509e60082020213dd09da00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004db00
    (by decide) ⟨315, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b121 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,true⟩,⟨337,1,true⟩],379,3⟩ :=
  MK (.cons b120 (.nil))
    76 407 0x02020af31586008202020caa14f8008202020ead14e30082020210ee14c800820202128514bb0082020214a014a10082020216ce148200820202179413fc0082020219a113de0082020219d813d8008202021b8213c7008202021be013bc008202021ce213ab008202021e921395008202021ecb138b008202021f891385008202021fd312fb0082020220f912dc00820202229b12c90082020222a012bf0082020223be12ac0082020223e512a20082020224a412880082020225b011950082020225d211840082020226fb0ff70082020226f50fce00820202020202020000020202000000020202000202020202020202000002020200000002020200020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨189, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b122 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨331,1,true⟩],829,3⟩ :=
  MK (.nil)
    66 409 0x020214da09fb00820202138009f00082020211f409e00082020211ca09dc0082020211a209da0082020210b309d6008202020fd009c8008202020fb109c4008202020f9409c2008202020eaa09be008202020dcb09ac008202020da109a9008202020ce609a2008202020caf099a008202020c8e0993008202020bf30990008202020bd5098c008202020ba60987008202020afe08fd008202020aea08fa008202020ad208f6008202020ab808f2008202020a9f08ed008202020a8008e90082020209e708e10082020209d808df0082020209cc08db0082020209bb08da0082020209ab08d40082020209a008d300820202098c08d00082020208fd08ca0082020208ef08c90082020208e108c40082020208d908c30082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨414, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b123 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨331,1,true⟩],631,3⟩ :=
  MK (.cons b122 (.nil))
    59 594 0x0202060791008202020d078e0082020218078a00820202250785008202023506fe008202024106f9008202025006f3008202025b06ee008202026206ea008202026a06e7008202026f06e5008202027806e0008202027f06dc00820202018406da00820202018c06d600820202019006d400820202019e06cc0082020201a706c70082020201b106c00082020201b306bf0082020201bb06ba0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020228d00d900082020229ba0cee0082020229b60ce70082020229950cda0082020229b20cc80082020229d10cb60082020229c10cb00082020229a40c8f0082020229e40c850082020229d10bf60082020229e70be20082020229fe0bcb008202022a8a0bba0082020229eb0ba50082020229840b950082020228af0b8a0082020227e90aff0082020227980af70082020226bb0aea0082020225fb0ae00082020225af0ad90082020224e40acc0082020223f90ac6008202021f9b0ab2008202021bb70aa40082020219bf0a9400820202188a0a910082020216e80a8500820202169f0a820082020215d909fd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cf00
    (by decide) ⟨315, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b124 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,true⟩,⟨331,1,true⟩],383,3⟩ :=
  MK (.cons b123 (.nil))
    74 407 0x020209c01590008202020bc814fb008202020e9a14e0008202020fba14d30082020211e014b900820202149e14990082020214e0149300820202178413f50082020217cb13ef0082020218e213de0082020219c813d2008202021adb13c1008202021c8013ab008202021cd013a1008202021d83139b008202021dd41391008202021fb512f200820202208c12de0082020220dc12d40082020221e512c100820202228512b80082020222dd12aa0082020223ec128e0082020223fa128a00820202259710ed0082020225d710bf0082020226ba0ff80082020226bf0fd10082020200000202020000000202020002020202020202020000020202000000020202000202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨191, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b125 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨313,1,true⟩],907,3⟩ :=
  MK (.nil)
    67 411 0x020213b80ab60082020212e30ab20082020211ee0aaa0082020211860a9f0082020210c60a980082020210950a94008202020fdd0a8e008202020f890a89008202020ec309fc008202020e9f09f9008202020df609f4008202020dca09ef008202020da009e8008202020ced09e3008202020cc409da008202020cab09d7008202020c9809d3008202020bfd09d1008202020be209ca008202020bd209c9008202020bb209c4008202020b9b09be008202020b8509bc008202020af009b6008202020ae209b4008202020abc09b1008202020a9b09a6008202020a9209a3008202020a8a09a20082020209fc09a00082020209ec099c0082020209db09990082020209ca09940082020209bb099100820202099d098e00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨453, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b126 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨313,1,true⟩],659,3⟩ :=
  MK (.cons b125 (.nil))
    67 411 0x020225e30eb40082020226890eac0082020225f10e800082020225d40df20082020226b70dde0082020226940dc40082020226d60da60082020226f00d8f0082020226f20cf40082020226df0cdf0082020226ff0cd00082020226d70cc20082020227860cb90082020227900ca70082020226e80c9a0082020226ce0c910082020226f30c810082020226810bf90082020224ef0bdf0082020223ef0bcd00820202239f0bb90082020222dd0bb500820202229c0ba60082020221fd0ba20082020221dd0b9c00820202219f0b990082020220a80b8b008202021dda0af7008202021ce70af2008202021bfc0aef0082020219e20aea0082020217f40ad90082020217ad0ad40082020216ea0ad10082020214ff0acd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨329, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b127 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨313,1,true⟩],493,3⟩ :=
  MK (.cons b126 (.nil))
    60 405 0x02021baf1384008202021ca112fa008202021cff12ec008202021e9612d0008202021ebc12cc00820202209b12a40082020220df129700820202219e12820082020221ee11f500820202229e11e90082020222a511e50082020222e911da0082020223a211b10082020223d711880082020223c210e00082020223ff10d30082020224a810af0082020224cb108c0082020224e40ff60082020224d50feb008202020506f3008202020f06ee008202021406ec008202022506e4008202023006de008202023d06d8008202023f06d7008202024906d2008202024b06d1008202024f06cf00820000000000000000000000000000000000000000000000000000000000000000000000000000020225a40fae0082020225a70eff0082020225980ef60082020225df0ee50082020225e50ecc008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨246, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b128 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],313,4⟩ :=
  MK (.cons b118 (.cons b121 (.cons b124 (.cons b127 (.nil)))))
    38 471 0x020201fe15c70082020204f915ab0082020206ac159d0082020208fd1583008202020bf814e2008202020cc114dc008202020f9a14bd008202020fd614b700820202118d14a500820202128214990082020213af14880082020214fe13f20082020215dc13e700820202168413e10082020216dc13d60082020218e213b6008202021a8613a2008202021ac013980082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020506fa008202020b06f7008202021606f3008202021e06ef008202022306ed008202022d06e8008202023206e6008202024206de008202024d06d9008202025906d3008202025b06d1008202026506cc008202026706cb008202026a06c9008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000202039315ca0082020205d515b4008202020882159e008200000000000000000000000000000000020202e015d000820202069d15b20082020208d3159b0082000000000000000000000000000000000000000000000000000000000000000003d400
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b129 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨307,1,true⟩],937,3⟩ :=
  MK (.nil)
    66 409 0x020213880acf0082020212c70acb0082020211fe0ac40082020211900abe0082020210b60ab10082020210880aad008202020fd50aa8008202020f9c0aa2008202020ee80a9b008202020ea90a96008202020df50a8c008202020dd70a89008202020dc00a84008202020d9e0a82008202020cfe09fb008202020cea09f9008202020cc309f5008202020ca709ed008202020c8d09ec008202020bf409e5008202020be409e3008202020bb609df008202020b8f09d3008202020b8409d1008202020afb09cf008202020aea09cd008202020ad809c9008202020ac309c6008202020aaf09c1008202020a9e09bd0082020209fa09ba0082020209dd09ad0082020209cf09ac0082020209bb09a70082020209a809a30082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨468, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b130 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨307,1,true⟩],683,3⟩ :=
  MK (.cons b129 (.nil))
    68 413 0x020224eb0ec30082020225900ea700820202258a0e850082020225bf0deb0082020225b20dcd0082020225e00db60082020225da0da60082020225b30d960082020225e90d8c0082020225ef0cf80082020225f80ce90082020225de0ce00082020225f30cce0082020225da0cc50082020225cb0ca80082020224c80c950082020223f70bff0082020223b40bfb0082020222f20bea0082020222d20be60082020222b20be00082020221f30bdc0082020220f90bcc0082020220a00bb70082020220830bb1008202021fe70bae008202021f930ba9008202021dc30b96008202021cd80b90008202021bf30b8e00820202199a0b890082020217810af00082020216890aeb0082020214e90ae20082020213dc0ad7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨341, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b131 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨307,1,true⟩],501,3⟩ :=
  MK (.cons b130 (.nil))
    55 404 0x020219f11392008202021acd1384008202021c8712e7008202021c9d12e3008202021e8f12ba008202021ecb12ad008202021f8d1298008202021fe0128c0082020220b312800082020220aa11fc0082020220db11f00082020221b811dc0082020221fa11d000820202229911c500820202228a11c10082020222cb11b60082020222ef1199008202022383118000820202238510f4008202020206e7008202021006e0008202021206df008202021d06da008202021f06d9008202022306d7008202022506d60082000000000000000000000000000000000000000000000000020223cf10ae0082020224830ff90082020223fe0fef00820202248f0fdc00820202249b0fbf0082020224b20fa40082020224c10f9c0082020224e10eea0082020225810eda00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
    (by decide) ⟨250, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b132 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨283,1,true⟩],1087,3⟩ :=
  MK (.nil)
    66 409 0x020212a30bd00082020212870bcd0082020211ed0bcb0082020211c20bc70082020211920bc20082020210dd0bbc0082020210aa0bb50082020210820bb0008202020fab0bab008202020ee60b9a008202020ec60b98008202020e990b91008202020def0b8b008202020dcc0b83008202020db20aff008202020d960afb008202020cf00af6008202020cd20aee008202020cc10aeb008202020cad0ae7008202020c9f0ae3008202020c930ae2008202020bf70ade008202020bd70ad7008202020bb00ad1008202020b970ac7008202020b8f0ac6008202020b830ac4008202020af90ac0008202020af00abf008202020ae50abc008202020ade0aba008202020ad70ab9008202020ac60ab7008202020ab80ab00082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨543, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b133 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨283,1,true⟩],839,3⟩ :=
  MK (.cons b132 (.nil))
    67 411 0x020220c40ec90082020220d00ea80082020220e10e9f0082020220d70e9a0082020220d60e920082020220930df40082020220dd0dec0082020220d40de8008202021fe50de0008202021efa0dba008202021ec60db3008202021dfa0da5008202021db10d94008202021d810d87008202021cd90d81008202021cab0cf8008202021be00cef008202021b9e0cda008202021afb0cd5008202021ad00ccd008202021aa00cc40082020219f10cba0082020219b60cb20082020219830ca30082020218e30c9f0082020218ca0c980082020218a60c950082020217f90c8a0082020217b40c880082020216b60c810082020215de0bf600820202158d0bf40082020214c10bea0082020214910be800820202138e0be200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨419, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b134 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨283,1,true⟩],609,3⟩ :=
  MK (.cons b133 (.nil))
    67 405 0x02021ab61288008202021ad81280008202021ae311fc0082000002021bc711e6008202021c8511d4008202021bfa11d1008202021ca111ca008202021cd311c0008202021cc211b5008202021cb711b2008202021dbe119e008202021dca1198008202021ddf118e008202021e8f1181008202021eb010f2008202021ee710e5008202021ef410d6008202021f9410cb008202021f9e10c2008202021fb010b9008202021fc610b4008202021faa10a8008202021fec10a0008202021fd6109b008202022081109000820202208c108b00820202209a0fdd0082020220b10fbd0082020220ae0f9a0082020220bd0f9400820202209b0ef80082020220ce0ef30082020220ba0ee80082020220ca0ee300820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨304, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b135 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],283,4⟩ :=
  MK (.cons b128 (.cons b131 (.cons b134 (.nil))))
    52 645 0x02023f159f008202020299158d0082020204ab14f50082020205ac14e90082020205eb14e40082020206e614d80082020209bc14b7008202020b9014a1008202020bf41497008202020daf1482008202020e8c13f8008202020f8c13e90082020210f913cb0082020211a113c60082020213ce139d0082020214b2138f0082020215c812f900820202169012ec0082020216e412df0082020216fd12db0082020217bb12cf0082020218b812ba0082020218f112ae00820202199c12a20082020219c3129e0082020219ff1293008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200020201ae15c60082020202e815b80082020205c8159d0082020208d914fc0082020209a514f6008202020c8c14d7008202020cca14d1008202020e8f14be008202020f8b14b30082020210bd14a1008202021297148a0082020212fe13ff0082020213ab13fa00820202149513ef0082020216a613cf0082020217ca13ba00820202189513b00082020219a7139c0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020406ee008202021606e7008202022106e1008202022f06db008202023106da008202023b06d4008202023d06d3008202024106d1008202024306d00082000000000000000000000000000000000000000000000000000000000000000002020200020202000000000000000000000000000000058200
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b136 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨277,1,true⟩],1097,3⟩ :=
  MK (.nil)
    66 409 0x020215910ca00082020214cb0c990082020213fe0c940082020213b70c8c0082020212fd0c860082020212840c800082020211a60bed0082020210fb0beb0082020210be0be20082020210850bdc008202020fd60bd4008202020fb40bcf008202020f8f0bca008202020edc0bc4008202020eb60bbb008202020ea00bb8008202020e850bb4008202020df40bb0008202020de40bae008202020dc00baa008202020d970ba2008202020ce60b9c008202020cc60b90008202020cbc0b8f008202020cad0b8d008202020ca10b89008202020c950b88008202020c870b84008202020bff0b82008202020bf70b81008202020be10afe008202020bcf0af7008202020bc50af6008202020b960af3008202020aea0ae10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨548, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b137 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨277,1,true⟩],859,3⟩ :=
  MK (.cons b136 (.nil))
    67 411 0x02021f910fa2008202021eff0f98008202021ee80ef5008202021f8f0eec008202021f860ee7008202021f8e0ede008202021f810eb3008202021f9b0eab008202021ecd0e9b008202021e820e88008202021dd10df9008202021da90df2008202021cfa0de7008202021cad0ddd008202021bea0dc6008202021bc50dc0008202021b9a0db6008202021ae90dad008202021ab90da10082020219fd0d980082020219c80d880082020219a80d8200820202198e0cfa0082020218e90cf70082020218c40ceb0082020218ac0ce80082020217fc0ce10082020217d90cd40082020217b70cd20082020217950cc60082020216ff0cc40082020216be0cbd0082020216840caa0082020215f50ca60082020215cf0ca400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨429, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b138 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨277,1,true⟩],621,3⟩ :=
  MK (.cons b137 (.nil))
    67 405 0x0000020218ff11ff0082020219c311ed0082020219d611e90082020219f411e2008202021aa311d8008202021ac711cd008202021ad811ca008202021b9a11b6008202021bb211af008202021bda11a5008202021be41199008202021ca11189008202021ccb10fd008202021cef10ed008202021d9910e1008202021da510d9008202021db810d0008202021dbd10ca008202021ddb10bf008202021df810b7008202021dea10b1008202021e8c10a6008202021e8d10a1008202021eb7108e008202021e941081008202021edd0ff2008202021edb0fef008202021eef0fe3008202021ee60fe0008202021ed20fdc008202021ef70fd9008202021eef0fcd008202021ef40fb2008202021f820fa700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨310, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b139 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨271,1,true⟩],1129,3⟩ :=
  MK (.nil)
    66 409 0x020214c70ce50082020214900cce0082020213f50ccc0082020213ce0cc30082020213960cbb0082020212d30cb20082020212a30cad0082020211ef0ca70082020211a90ca00082020210f40c960082020210d50c930082020210b20c8e00820202109a0c890082020210840c88008202020fd40c83008202020f9d0bfa008202020edc0bf3008202020eb10be6008202020ea50be4008202020e910be2008202020e810bde008202020df20bdc008202020ddf0bd8008202020dd50bd6008202020dca0bd4008202020dae0bd2008202020d970bca008202020d8a0bc9008202020cce0bc5008202020c960bb1008202020c870bad008202020bf60baa008202020bd70ba6008202020bb70b9c008202020b9e0b970082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨564, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b140 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨271,1,true⟩],887,3⟩ :=
  MK (.cons b139 (.nil))
    68 413 0x02021dbf0fac008202021dc40f96008202021dcb0f92008202021dc80f89008202021dce0eff008202021dbd0ef7008202021dad0ef3008202021dcc0eed008202021cfd0ee1008202021cb90ec6008202021c930ebf008202021be70eb4008202021bb50eaa008202021b840e9c008202021ac60e92008202021a900dff0082020219f00df90082020219d60def0082020219af0dec00820202198a0dde0082020218f10ddb0082020218c00dd200820202189d0dc40082020217fa0dc20082020217d70db40082020217c00db20082020216fe0daa0082020216c20d940082020216b30d8f0082020216a30d8d0082020216890d880082020215eb0d810082020215c70cfa0082020215a50cf10082020215880ceb008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨443, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b141 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨271,1,true⟩],653,3⟩ :=
  MK (.cons b140 (.nil))
    67 411 0x020217cd11f10082020217f811e60082020217ef11e30082020218d911ce0082020218da11c800820202199711be0082020219b011b10082020219f311a1008202021aa51194008202021ac61185008202021af010f9008202021ae310f0008202021b9e10e7008202021ba010e2008202021bcb10d6008202021bd010ce008202021bf010c8008202021be710bd008202021c8e10b8008202021ca110a5008202021cb01098008202021cd71088008202021cce1086008202021cfc0ff9008202021cf30ff7008202021cf50ff2008202021d860fef008202021d970fe3008202021da50fd3008202021da80fce008202021da70fcc008202021d950fc7008202021dbd0fb7008202021db40fb2008202021dab0fb000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨326, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b142 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],271,4⟩ :=
  MK (.cons b135 (.cons b138 (.cons b141 (.nil))))
    56 660 0x0202019c14f000820202038914da0082020203fa14cf0082020205d114ba0082020206b814b00082020207cb14a00082020209dc1482008202020a8713fd008202020cea13d2008202020ddc13c5008202020f8313ae008202020fe013a10082020210bb13940082020210dc138f0082020211b113830082020212b812ee0082020212ff12e20082020213c612d60082020213df12d200820202149812c60082020214e112ba00820202158b12b20082020215a212af008200000202169012980082020216ed12860082020216f8128200820202179d11fb00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020209159200820202019215860082020201d515800082020202d714f50082020205c414d30082020207a414bd00820202088d14b30082020209d7149e008202020ab51493008202020bc21484008202020dbe13e6008202020dea13e10082020210b713b700820202119913a90082020212b9139300820202138513860082020213d712f900820202148112f50082020214c712e80082020215ca12d400820202168e12c70082020216cb12bc0082020216e612b800820202179112ac0082020217d512a00082020217ea129900820202189512950082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202020000000000000000000000059100
    (by decide) ⟨135, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b143 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨241,1,true⟩],1301,3⟩ :=
  MK (.nil)
    66 409 0x020211db0db80082020211d10db60082020211b60db400820202119e0dac0082020211910daa0082020210d00da70082020210920d910082020210800d8e008202020feb0d8a008202020fc50d85008202020f9e0cfa008202020efd0cf4008202020ee50cec008202020edd0cea008202020ed50ce9008202020ec80ce6008202020eb60ce3008202020ea70cde008202020e9f0cdc008202020e950cdb008202020dff0cd8008202020de40cd1008202020dd60ccc008202020dcf0ccb008202020dc80cc8008202020dc10cc7008202020db50cc5008202020da10cc2008202020d860cbc008202020cf00cb5008202020cdb0cb1008202020cc80cab008202020cbe0ca8008202020cb30ca6008202020ca50ca30082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨650, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b144 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨241,1,true⟩],1051,3⟩ :=
  MK (.cons b143 (.nil))
    67 411 0x020213f80ef90082020213f20ef00082020214860eee00820202148a0ee900820202148f0ed90082020214910ed60082020214980ed400820202148f0ed10082020214800ecb0082020213f30ec60082020214a10ec00082020214a30ebb0082020214950eb60082020214ab0ea40082020214b30ea300820202149c0e9b0082020214af0e940082020214ae0e8d0082020214a10e880082020214ad0e840082020214b90dfe0082020214ac0df50082020214970df20082020213fd0ded0082020213ed0de90082020213dc0de80082020213b80de300820202138c0ddb0082020212d70dd40082020212b10dc80082020212a60dc60082020212940dc40082020212860dc00082020211f80dbe0082020211e60dba00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨525, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b145 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨241,1,true⟩],821,3⟩ :=
  MK (.cons b144 (.nil))
    66 409 0x02020fd710f4008202020ff110f200820202108210ed00820202108c10ea0082020210a010dd0082020210e310cb0082020210f810c70082020210f910c400820202118810bf0082020211ad10ae0082020211bf10a90082020211ce10a70082020211d910a200820202128a108b00820202129a10870082020212aa0ffe0082020212c00ff30082020212d00fea0082020212d60fe60082020212dd0fdf0082020212f30fd900820202138b0fca0082020213960fc60082020213a00fc00082020213a60fba0082020213b80fb20082020213b90fac0082020213c50fa00082020213cf0f9d0082020213d40f970082020213da0f950082020213e60f8c0082020213e20f8a0082020213e80f840082020213f20efb0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨410, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b146 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],241,4⟩ :=
  MK (.cons b142 (.cons b145 (.nil)))
    64 407 0x02021713d5008202027c13c90082020201bd13c10082020201dd13bd008200000202039413a50082020204a113920082020204bd138e0082020204f213860082020205bf12fb00820202068b12f00082020206a312ec0082020207ad12d70082020207d612d000820202089612c50082020208ed12b70082020209ce12a6008202020a971299008202020aed1289008202020bae11fc008202020bde11f3008202020c8b11e9008202020ca011e3008202020cdf11d7008202020d8811ce008202020da411c8008202020dd511bc008202020def11b7008202020ebf11a3008202020ef11195008202020fae1184008202020fb811820082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020000000002020200020202000202000000000000000000000000000000000000039400
    (by decide) ⟨120, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b147 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨223,1,true⟩],1361,3⟩ :=
  MK (.nil)
    68 413 0x02020ded0dd4008202020df20dd0008202020dea0dcc008202020df10dc7008202020df90dbc008202020df30db6008202020df70dad008202020dfd0dab008202020e810daa008202020dfe0da7008202020e820da4008202020e810d9f008202020e810d9d008202020dfe0d9c008202020df70d98008202020e850d91008202020e870d8b008202020e850d8a008202020e870d88008202020e840d87008202020e840d85008202020e840d81008202020e840cfb008202020df50cf4008202020dde0cf0008202020dca0ce9008202020dbf0ce6008202020db40ce4008202020da40ce1008202020d970cdd008202020d8a0cdb008202020cfe0cd7008202020ceb0cd5008202020cd90ccd008202020cce0ccb008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨680, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b148 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨223,1,true⟩],1093,3⟩ :=
  MK (.cons b147 (.nil))
    67 411 0x02020bee0f9e008202020bfb0f9b008202020c870f95008202020c910f90008202020c9c0f89008202020ca80f84008202020ca90eff008202020ccd0eec008202020cca0eeb008202020cd50ee3008202020ce90edc008202020cf40ed4008202020cfa0ecf008202020cfb0ecb008202020d880ec4008202020d8f0ebb008202020d940eb8008202020d990eb4008202020da00eaf008202020da20eae008202020da60ea9008202020daa0ea0008202020dad0e99008202020dc50e8c008202020dc80e8b008202020dcc0e88008202020dc40e84008202020dce0e82008202020dc60dfe008202020dd00dfc008202020dd50dfa008202020dcf0df7008202020dd50def008202020de00dee008202020de10dea00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨546, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b149 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨223,1,true⟩],857,3⟩ :=
  MK (.cons b148 (.nil))
    66 409 0x020205d8119a0082020205e211980082020205fa11930082020206c511810082020206d910fc0082020206e410fa0082020206f810f50082020207d610dd0082020207e710d800820202088910cf0082020208b310c30082020208d210ba0082020208df10b60082020208f810af00820202098e10a90082020209be10990082020209c910950082020209de108f0082020209f01088008202020a891080008202020a9b0ffa008202020ab90fee008202020ac60fea008202020acf0fe4008202020ada0fe2008202020af30fd8008202020af50fd6008202020b830fd0008202020b9e0fc7008202020ba20fc5008202020bba0fbb008202020bbd0fba008202020bc40fb4008202020bec0fa4008202020bf10fa00082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨428, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b150 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨211,1,true⟩],1409,3⟩ :=
  MK (.nil)
    66 409 0x020208cc0de60082020208d20ddd0082020208d80ddb0082020208d60dd90082020208dd0dd70082020208e20dd30082020208e60dcf0082020208ea0dcc0082020208eb0dcb0082020208ec0dc70082020208f40dc00082020208f80dba0082020208fc0db90082020208f90db70082020209810db60082020209810db30082020209850db00082020209890da90082020209900da30082020209940d9e0082020209990d9700820202099d0d9400820202099f0d920082020209a00d8f0082020209a40d8a0082020209a60d880082020209a80d840082020209a50d820082020209af0cfb0082020209af0cf90082020209b20cf60082020209b30cf50082020209b00cf20082020209b40cef0082020209b70cee0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨704, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b151 : CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨211,1,true⟩],1123,3⟩ :=
  MK (.cons b150 (.nil))
    67 411 0x020205a20fba0082020205b00fb50082020205e40fa20082020205e80fa00082020205fd0f9800820202068f0f910082020206a10f890082020206ad0f840082020206ba0eff0082020206c80ef90082020206dd0eef0082020206e40eec0082020206f00ee70082020206fa0ee30082020206fb0ee10082020207870edd0082020207980ed40082020207a70ecc0082020207c00ebf0082020207c40ebd0082020207c90ebb0082020207cf0eb60082020207d40eb50082020207da0eb10082020207de0eae0082020207e20eac0082020207e80ea90082020207f10ea10082020207f80ea00082020207f90e9c0082020208a20e850082020208a80e810082020208aa0dfd0082020208b40df80082020208c20dec00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨561, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b152 : CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],211,4⟩ :=
  MK (.cons b146 (.cons b149 (.cons b151 (.nil))))
    57 531 0x000002020110f1008202022010ea008202023f10e300820202018310d300820202019610cf0082020201b110c90082020201cc10c20082020201ef10b900820202028810b30082020202b910a70082020202c810a30082020202df109c0082020202e7109a00820202038c1090008202020392108e0082020203a810880082020203ca0ffe0082020203d10ffd0082020203f10ff30082020203f80ff100820202048b0feb0082020204c10fda0082020204cd0fd70082020204d20fd50082020204dd0fd10082020204ee0fcc0082020204fe0fc60082020205910fbf008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021112a1008202025a1295008202027e128f0082020201f511fa0082020202c511ec0082020203a011db0082020203ae11d80082020203f511ca00820202048211c700820202049d11c20082020204ab11bf0082020204eb11b20082020205c011a00082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020000000202020206000000020206000000020206000000000000000000000000000000000000000000049000
    (by decide) ⟨105, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b153 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨113,1,false⟩],613,3⟩ :=
  MK (.nil)
    117 415 0x020207bf0682008202020600020202020202078005f70082020206000202020206e805f0008202020600020202020202020206af05e50082020206000202069c05df00820202060002020202020205ec05d5008202020600020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
    (by decide) ⟨306, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b154 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨113,1,false⟩],383,3⟩ :=
  MK (.cons b153 (.nil))
    69 407 0x020205ad07ce008202020600020205c907c6008202020600020205eb07bc008202020600020205fa07b80082020206000202069507ae008202020600020206b007a3008202020600020206b507a1008202020600020206d10796008202020600020206d90794008202020600020206e8078e008202020600020206f1078900820202060002020202078906fc00820202060002020202079606f600820202060002020202020207b206e000820202060002020202020202020202020207d206c1008202020600020207e406b3008202020600020207d906af008202020600020202020202020207df069e008202020600020207e406990082020206000202020202020202020207cf0686008202020600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨191, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b155 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨109,2,true⟩],491,3⟩ :=
  MK (.nil)
    66 409 0x0202068206fc00820202068f06f400820202069406f100820202069806ec0082020206ae06e20082020206ab06e00082020206c306d10082020206c306cd0082020206ce06c50082020206cb06c10082020206cf06bc0082020206d806bb0082020206da06b70082020206df06b00082020206e406ab0082020206e206a70082020206df06a60082020206e506a20082020206ea069e0082020206e5069b0082020206ec069a0082020206e706930082020206f0068c0082020206ed068b0082020206e806890082020206ea06850082020206ef06820082020206ec06810082020206d705fa0082020206cb05f70082020206ba05f40082020206a405f000820202069005ea0082020205fc05e60082020205e905e10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨245, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b156 : CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],109,4⟩ :=
  MK (.cons b90 (.cons b152 (.cons b154 (.cons b155 (.nil)))))
    57 699 0x00000202020002023108b400820202018f08a50082020201a008a20082020201c3089b0082020201f208930082020202ae08870082020202d607ff0082020202fd07f700820202039307f10082020203b607ea0082020203de07e00082020203f207db00820202049807d10082020204c207c50082020204ca07c30082020204ee07b80082020204f407b500820202058607af00820202058607ab0082020205a407a40082020205b9079c0082020205c407980082020205c907960082020205cd07920082020205ec07870082020205fb06ff00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020206000202060000000202048f5cb50082020201a5d05aa40082020201cec14def0082020201e29e46d4008202020287cc3be50082020202fd8e27d00082020203a8ee22f10082020203ebe01da70082020203f7b51cb600820202048507f6008202020600020204aa07ee008202020600020204db07e3008202020600020204fb07db0082020206000202059c07d300820202060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600000000000202010dc100820202040dc000820202080dbe008202020f0dba00820202110db900820202180db600820202230db100820202380da7008202023e0da400820202420da200820202440da0008200000000000000000000000000000000000000000000000000000000000000000000000000000000020206000202020206000000000000000000000000000000000000000000000000000000000000000000000005b800
    (by decide) ⟨54, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b157 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨107,2,true⟩],503,3⟩ :=
  MK (.nil)
    66 409 0x020205a907810082020205b206fc0082020205c606f20082020205c706f00082020205dd06e10082020205e506dd0082020205ef06d50082020205f606d00082020205fd06cc0082020205fa06ca00820202068106c600820202068906bf00820202068a06bb00820202069206b600820202069106b500820202068d06b100820202069206ad00820202069806aa00820202069c06a900820202069806a10082020206a2069b00820202069f069a00820202069a06970082020206a506940082020206a606900082020206a8068f0082020206a906880082020206a806860082020206a806820082020206a505fe0082020206a205f800820202069905f400820202068605ef0082020205f705eb0082020205ea05e70082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨251, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b158 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,true⟩,⟨103,1,true⟩],913,3⟩ :=
  MK (.nil)
    67 405 0x020202020202020202020202020207fe08e20082020208b00891008202020fdd0a9f0082000000000202020202020202088408d40082020208a20884008202020e9f0a890082000000000202088308d100820202088f0881008202020de50a840082000000000202020202020202088a08c4008202020ce409f1008200000202020207fe08bd008202020cb309e800820000020202020202088b08b4008202020bdc09db00820000020202020bb509d3008202020b8a09cf008202020ae509c3008202020adc09c1008202020ad209c0008202020ac309bd008202020ab209ba008202020a9e09b6008202020a8b09b10082020209fb09ae0082020209d909ab0082020209bd099f0082020209b0099e00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨456, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b159 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨103,1,false⟩],743,3⟩ :=
  MK (.cons b158 (.nil))
    47 406 0x0202020206c609f90082020207d0099d00820202078507b20082020204b9f30cdb00820000000000000000020206cc09f40082020207d4099800820202078607ae0082020204bde20cce00820000000000000000020202020202020206fb09db0082020207ef098100820202078e079c0082020201d9d90c8f0082000000000000020202020202079909c900820202088008f0008202020790078e0082020246fd0be3008200000000000002020202020202020202020207c209aa00820202089e08d400820202079606f800820202239c0ba10082000000000000020202020202020207ce099a0082020208a608c5008202021bad0b800082000000000202020207d809960082020208a408c10082020219fa0af90082000000000202020207d809860082020208a408b20082020215d50adc008200000000020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
    (by decide) ⟨371, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b160 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨103,1,false⟩],613,3⟩ :=
  MK (.cons b159 (.nil))
    41 409 0x020203b00b810082020205a90a9b00820202048fab10e7008200000000000002020202020203fd0aec0082020205e50a8800820202049c90108100820000000000000202020204aa0adf00820202068609fc0082020206b107fe0082020204a48f0fc500820000000000000000020202020202020204eb0acd0082020206b309ea0082020206c507f00082020204a0e60ef500820000000000000000020205910ac00082020206d009df0082020206d307e70082020204ad9c0ec50082000000000000000002020202020205be0aaf0082020206f509cf0082020206e107da0082020204b0d40e8400820000000000000000020202020202020206980a8e0082020207b009b00082020206f807c10082020204b6d00d9800820000000000000000020206a30a880082020207b709ab0082020206f807bd0082020204bbaf0d880082000000000000000002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨306, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b161 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨103,1,false⟩],433,3⟩ :=
  MK (.cons b160 (.nil))
    57 408 0x020201ccc83de60082020201e3cb36fa0082020201f0b733a0008202020284f92ed300820202029f9c29e60082020202ab8327e40082020202af9a26ed0082020202bc8125930082020202dbc020fa0082020202edd91ede0082020202f7a31de1008202020386ff1c8300820202038fef1b9f008202020397e11a960082020203b0ce18ab0082020203b3b6188800820202040bdb0082020203ccfc15f50082000000000202310bd30082020203870ae70082020203d5f615a80082000000000000020202020202020201d20bb40082020204820aca0082020203f1bd13a60082000000000000020201f60bac00820202049e0ac30082020203f68612ef00820000000000000202020202020202020203950b880082020205940aa100820202048fd9118d00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039500
    (by decide) ⟨216, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b162 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,true⟩,⟨101,1,true⟩],941,3⟩ :=
  MK (.nil)
    85 407 0x0202020202020202020202020202020202020202020202020202020202020202020202020202020202020f970af2008202020ed20ae4008202020ec10ae0008202020eb00adf008202020e940adc008202020df40ad7008202020dd10ad2008202020daf0acc008202020d940ac8008202020cd90ac4008202020caa0ab5008202020c940ab3008202020bf40aad008202020bd60aa8008202020bbd0aa1008202020bab0a9e008202020b960a9a008202020afb0a95008202020ae60a8e008202020ad90a8c008202020aca0a89008202020ac00a85008202020ab70a84008202020aa20a81008202020a8a09fb00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨470, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b163 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨101,1,false⟩],593,3⟩ :=
  MK (.cons b162 (.nil))
    98 414 0x0202039ae616eb008202020202020203d406e1008202020600020203db06dd00820202060002020202020203ef06d10082020206000202020203f806c90082020206000202020202020202048806bd0082020206000202049006b6008202020600020202020202049d06ab008202020600020202020202020204af0697008202020600020204b1069400820202060002020202020204b8068a008202020600020204ba0687008202020600020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b00
    (by decide) ⟨296, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b164 : CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],101,4⟩ :=
  MK (.cons b156 (.cons b157 (.cons b161 (.cons b163 (.nil)))))
    58 715 0x000002022b8450cd0082020233cf50b5008202024cd14fee008202025cca4fc00082020273b04efc00820202018fa94ea300820202019da04d990082020201a3ef49e40082020201b0b843ef0082020201d48d37880082020201e8d031920082020201f3ad2ed8008202020287922ac60082020202909c28e400820202029daf26b70082020202b5d622cc0082020202bab822850082020202d7821df30082020202e2d71ce50082020202f1c31b930082020202f7f91aa3008202020380db19bd008202020383d0199d00820202038ba818c00082020203979f17b6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020226ef5394008202023cb552df00820202658751f7008202020193b450f900820202019c8c50e10082020201c5a140c300820000000000000000000000000000000000000000000000000000000002020408af008202023908a6008202027a089b0082020201a808920082020201d2088a0082020201ed088400820202029307fc0082020202c207f20082020202d807ed0082020202ff07e30082020203af07d70082020203b907d50082020203e107c90082020203ea07c70082020203ff07c100820202048f07bc00820202049f07b60082020204bb07ad0082020204c407a90082020204ce07a70082020204d607a30082020204ec0798008202020587079000820202058e078c00820202059c0785008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060002020600000000000000000005c800
    (by decide) ⟨50, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b165 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨67,1,true⟩,⟨97,1,true⟩],1277,3⟩ :=
  MK (.nil)
    64 405 0x020213bf0d9c0082020213a90d9a0082020213840d960082020212e80d910082020212cd0d900082020212ab0d8b0082020212980d870082020212850d860082020211d50d820082020211ac0cf90082020211960cf70082020210af0cf2008202020fd30cd9008202020fb90cd5008202020f9d0cd1008202020eeb0ccb008202020eb80cbf008202020e900cb9008202020df30cb0008202020dea0cae008202020de10cac008202020dd20caa008202020dbe0ca6008202020dad0ca2008202020da40c9f008202020d990c9e008202020d820c9b008202020ce60c94008202020cd70c8e008202020cd00c8d008202020cc90c8b008202020cc20c8a008202020cb70c88008202020ca30c85008202020c890bfe00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨638, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b166 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,true⟩,⟨97,1,true⟩],1021,3⟩ :=
  MK (.cons b165 (.nil))
    65 421 0x020202db08e50082020203ed08930082020202e2ba0fec0082000000000202020202e508de0082020201dc9f0fd50082000002020202020202f408d5008202026cc60fb4008200000202020202fd08ce0082020257860fa000820000020202023cb30ef9008202023a910ef30082020238850ef00082020234f30eea0082020231cb0ee1008202022ea10ed8008202022bb00ecd0082020229990ec40082020224fd0ebc0082020222820ea00082020220de0e9d008202021f810e91008202021dbd0e87008202021ca00dfc008202021bb40df5008202021abf0dee0082020219a70de60082020218b90dd90082020217f80dd50082020217ae0dcf0082020217800dc90082020216d30dc70082020215f40dc10082020215890db500820202148f0dac00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
    (by decide) ⟨510, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b167 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨97,1,true⟩],789,3⟩ :=
  MK (.cons b166 (.nil))
    64 404 0x020202cca115fc0082020202cff515b50082020202d0c715a90082020202cdf614f30082020202cd8e14e80082020202d3ff14d30082020202d59d14c90082020202d6f114980082020202d6c413d90082020202d9e813c80082020202dbe213bf0082020202da9413ae0082020202dede12f70082020202dd9312e80082020201b209ba0082020202dfeb12e00082000000000202020201d809a90082020202e1dc128d0082000000000202020202020202020202020202020202a509840082020202e2fc10e3008200000000020202020202020202bf08f60082020203df08a30082020202e6f510ab0082000000000000020202c408f20082020203e208a00082020202e898109e00820000000000000202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
    (by decide) ⟨394, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b168 : CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],587,3⟩ :=
  MK (.cons b167 (.nil))
    62 409 0x020201a7923bb70082020201b09937e30082020201b8e434ce0082020201bbdd33d30082020201c3f930fe0082020201cafa2ed10082020201d0df2d9b0082020201d3b62cc40082020201e1cd28fa0082020201ebf926bc0082020201ee8e26820082020201f2ce25920082020201f7bb23f70082020201fd8d22e90082020201ffe222bc00820202028a9420c400820202028cba1ffa0082020202928d1f90008202020297d01e8e00820202029e811cfb0082020202a49a1c900082020202aa891b950082020202aeb71abb0082020202b28b19fc0082020202b4b619c00082020202b7aa19990082020202bad318d10082020202bdb0189d0082020202bde117fc0082020202c18e17bd0082020202c495179f0082020202c9bb16bd008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨293, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b169 : CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],69,4⟩ :=
  MK (.cons b164 (.cons b168 (.nil)))
    29 154 0x0000000002020600020206000000020201dc4bd70082020222804ae700820202278b4ad50082020251c149b4008202025ebe49810082020272dc48ac008202027dfc47fb0082020201898c47ca00820202018cc747ba008202020196fd42f70082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019700
    (by decide) ⟨34, rfl⟩ (by decide +kernel)
theorem target_e67_closed : CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],69,4⟩ := b169
end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  change rawFangClosedBelow [(3, 4, true), (5, 2, false), (37, 1, false), (43, 1, false), (67, 1, false)] 69 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp target_e67_closed
