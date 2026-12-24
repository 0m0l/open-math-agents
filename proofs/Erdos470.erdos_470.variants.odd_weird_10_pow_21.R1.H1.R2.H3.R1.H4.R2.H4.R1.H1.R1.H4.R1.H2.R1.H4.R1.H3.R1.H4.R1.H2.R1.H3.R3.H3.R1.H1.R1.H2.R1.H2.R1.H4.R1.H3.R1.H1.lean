import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private abbrev C1 : Prop := CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨83,1,false⟩],85,4⟩
private abbrev C2 : Prop := CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,4⟩
private abbrev C3 : Prop := CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨101,1,false⟩],103,4⟩
private abbrev C4 : Prop := CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],127,5⟩
private abbrev MK {b : Box} {cuts : List Box} (hcuts : ClosedBelowCuts (10 ^ 21) cuts) (fuel count value : ℕ) (hlo : 1 < b.next) (hodd : Odd b.next) (hc : checkTwoTailBandBlock (10 ^ 21) fuel b cuts count value = true) : CB b := checkTwoTailBandBlock_closes hcuts fuel count value hlo hodd hc
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b0
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩],163,5⟩ :=
  MK (.nil)
    20 547 0x0202029701db0082020206000202028501d6008202020600020201ef01d5008202020600020201dd01ce008202020600020201d601cd0082020206000202060002020600020206000000000000000000000000000000000000000000000000000000020201f701d1008202020600020201e401d0008202020600020201d301ca008202020600020201cc01c90082020206000202060002020600000000000000000000000000000000000000020201da01cc0082020201cb01c6008200000000000002020600020201c801c50082020207000202020201dd01d2008200000000020201d701ce0082000000000202070002020700000000000000000000000000020206000202060000000000000002020700000000000000000000000000000000000000000000000000020201ef01ce008202020500020201dc01cd008202020500020201cd01c7008202020500020205000202050002020500000000000000000000000000000000000000020201d301c90082000002020600020205000202050002020500020205000000000000000000000000000202050002020500000000000000020205000000000000000000000000000000000000000000020201ca01c50082000002020600020205000202050002020500000000000000000000000202050002020500000000000000020205000000000000000000000000000000000002020500020206000000000000000000000000000000000000000000000004a000
    (by decide) ⟨81, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b1
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨157,1,false⟩,⟨163,1,false⟩],167,3⟩ :=
  MK (.nil)
    23 407 0x020202e501e9008202020700020202b801e4008202020700020202a101df008202020700020201dc01ce0082020202bb020000020202ba0402000002020202029502000002020294040200000202028201f00082000000000000000000000000000000000000020202ae01ea00820202028701de00820202028701de00820202028701dd0082020200800202080003aeca94b4b09cab03b2c5e292849309d3b3cac1e102e186ddc75cdaff1999510f05030a000002020900000000000202028104010000020200800202080002020080020208000000020201e7040100000000000000000000000000000000000000000000000000000000020201f101d7008202020700020201c801c7008202020202020201fc01e6008200000000000000000202028601e10082020201e901d60082020201e801d60082020201e801d500820202008002020800020200800202080000000000000000000000000000000000020201e001d300820202070002020700000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨83, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b2
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨151,1,false⟩],167,4⟩ :=
  MK (.nil)
    21 431 0x020202c301e7008202020600020202ab01e20082020206000202028e01e0008202020600020201f801d9008202020600020201ee01d8008202020600020201e601d60082020206000202060002020600020206000000000000000000000000000000000000000000000000000000000000000202029901dd0082020206000202028001db008202020600020201eb01d4008202020600020201e301d3008202020600020201db01d1008202020600020206000202060000000000000000000000000000000000000000000000020201f401d60082020201e101d00082020201d901cf0082000000000000000002020600020201de01cf00820202070002020202020201e801dd0082000000000000020201f001d90082020201d701ce0082020201d601ce0082020201d601ce008202020080020208000202008002020800000000000000000000000000000000000202070002020700000000000000000000000000000000000000020201ca01c8008202020600020206000202060000000000000000000202070002020700000000000000020206000000000000000000000000000000000000000000000003ac00
    (by decide) ⟨83, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b3
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨151,1,false⟩,⟨163,1,false⟩],179,3⟩ :=
  MK (.nil)
    21 413 0x020202b801e5008202020700020201e501d2008202020000020202d504010000020202020000020202a904010000029502000002020294040200000202028e01f70082000000000000000000000000000000000000000000000202020202c101f10082000000000202029a01e400820202029a01e400820202029901e40082020200800202080000000000000000000202029304010000020200800202080002020080020208000000020201f5040100000000020201e7040100000000000000000000000000000000000000000000000000000000000000000202028001dc008202020700020201d001cb00820202020200000202028d04010000020201fc01ed00820000000000000000000000000202029901e80082020201f701dc0082020201f701db0082020201f601db00820202008002020800020200800202080002020900000001e3020000020201e2040200000000000000000000000000000000000000000000020201ed01d900820202070002020700000000000202070000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨89, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b4
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨151,1,false⟩,⟨157,1,false⟩],181,3⟩ :=
  MK (.nil)
    23 554 0x020201ee01d6008202020000020202f304010000020202020000020202bf040100000000020202a704010000020201e801e60082020202a001fe0082000000000000000000000000000000000000000000000000000002020000020202db04010000020202cf01f80082000000000000020202ae01ea0082020202ae01ea0082020202ad01ea0082020200800202080007e497ba8b94c1b909f4f8e2859cad0f80e6cccea106e8bbb3af01cac3d10296f90d811903010a00000202090000000000020202a504010000020200800202080002020080020208000285020000020202840402000001f5020000020201f404020000020200800202080002020080020208000000000000000000000000000000000000000000000000000000000000000000000000000202029101e2008202020700020201d801cf00820202020200000202029f040100000202028c01f40082000000000000000000000000020202ad01ee00820202028601e100820202028601e100820202028501e100820202008002020800020200800202080001af93ea9ae6dd8d019fb7acdbd7e91bd3bfe6df02feb79102a59301ef2d0903010a00000202090000000000020201ef040100000000000000000000000000000000000000000000020201fb01de008202020700020201e701dd008202020700020201f001e70082020201e601e2008200000000000002020700020207000000000000000000000000000000000000000000000000000000000004a700
    (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b5
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨151,1,false⟩,⟨157,1,false⟩,⟨163,1,false⟩],165,2⟩ :=
  MK (.nil)
    34 448 0x020202ae01e100820202020202020000020204bb04010000020203df020000020203de040200000202020200000202038b040100000000020202e7040100000202028201f30082020202dd029400820000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020200000202048504010000020203b9020000020203b80402000002020202020202f0028d00820000000000000000000000000000000000000000000000000000020203ff01fc0082020203fe01fc0082020203fd01fc008202020080020208000202008002020800020200800202080002020900000000000397020000020203960401d3020100020201cb04040000020200800202080002020900000000000000020202e50401000002020080020208000202008002020800020209000000000002b5020000020202b404020000029f0200000202029e0402000002020080020208000202008002020800020200800202080002020080020208000000020202850401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bd00
    (by decide) ⟨82, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b6
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩],151,5⟩ :=
  MK (.cons (b0 hc1 hc2 hc3 hc4) (.cons (b1 hc1 hc2 hc3 hc4) (.cons (b2 hc1 hc2 hc3 hc4) (.cons (b3 hc1 hc2 hc3 hc4) (.cons (b4 hc1 hc2 hc3 hc4) (.cons (b5 hc1 hc2 hc3 hc4) (.nil)))))))
    26 491 0x020203b001f7008202020700020202f001f1008202020700020202d001ec008202020700000000000000000000000000000000000202038801f1008202020700020202d301eb00820202070000000000000000000000000000000000000000000000020202ab01e00082020206000202029601dc008202020600020201fd01da008202020600020201e901d3008202020600020201e101d2008202020600020201d901d0008202020600020206000202060000000000000000000000000000000000000000000000000000000202028601d7008202020600020201f001d5008202020600020201de01cf008202020600020201d701ce00820202060002020600020206000202060000000000000000000000000000000000000000000000020201e601d10082020201d501cb0082020201ce01ca0082000000000000000002020600020201d201c90082020207000202020201e901d7008200000000020201e201d30082020201cc01c90082020201cb01c80082020201cb01c8008202020080020208000000000000000000000000000000020207000202070000000000000000000000000002020600020206000202060000000000000000000202070002020700000000000000000000000000000000000000000000000000000000000000000000000000000003e800
    (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b7
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨149,2,false⟩],151,4⟩ :=
  MK (.nil)
    21 507 0x020206a902900082020204eb02880082020203fc02830082020203a601fc0082020202fd01f60082020202d101f40082020202ae01ec0082020202a001ea00820202029401e80082020201fc01e60082000000000000000000000000000000000000000000000000000000000000000000000202049801ff0082020203c201fb0082020202fe01f40082020202dc01ef0082020202b601ed00820202029901e500820202028d01e400820202028201e10082020201ed01e000820000000000000000000000000000000000000000000000000000000000000202039801f30082020202df01ed0082020202c201e80082020202a101e600820202028701df0082020201fd01de0082020201f301db0082020201e101da00820000000000000000000000000000000000000000000000000000020202ce01e90082020202b301e400820202029601e30082020201fe01dc0082020201f401da0082020201eb01d800820000000000000000000000000000000000000000020202a101df00820202028701dd0082020201f101d70082020201e801d50082020201e001d30082000000000000000000000000000000000202020201e301d10082020201db01d00082020201d401ce008200000000000000000000020201ce01ca008200000000000000000000000000000000000000000000000000000000000003f800
    (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b8
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨139,2,true⟩],151,4⟩ :=
  MK (.nil)
    25 429 0x02020ab402a30082020206f5029a0082020205a30294008202020494028c0082020203d4028600820202039202840082020202e201fa0082020202cf01f90082020202be01f50082020202a001f40082020201f901ec0082020201e601e50082000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205d402900082020204c1028b0082020203d502840082020203a301fd0082020202ee01fb0082020202c501f30082020202b501f10082020202a701ee00820202028c01ed0082020201ea01e5008200000000000000000000000000000000000000000000000000000000000000000000020203fc02830082020203a701fc0082020202fe01f60082020202d101f40082020202ae01ec0082020202a001ea00820202029401e80082020201fd01e600820000000000000000000000000000000000000000000000000000020202020202020201ff01dc0082020201f501db0082020201ec01d80082000000000000000000000202020201db01d100820000000000000000000000000000000000000000000000000000000000000000000003aa00
    (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b9
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨137,1,false⟩],167,4⟩ :=
  MK (.nil)
    25 531 0x020203a001fb008202020500020202f801f5008202020500020202cc01f3008202020500020202aa01eb0082020205000202029d01e90082020205000202029101e6008202020500020201fa01e5008202020500020205000202050002020500020205000202050000000000000000000000000000000000000000000000000000000000000000000000000000000000020202dd01ef008202020500020202b701ed0082020205000202029901e50082020205000202028d01e40082020205000202028201e1008202020500020201ee01e0008202020500020205000202050002020500020205000000000000000000000000000000000000000000000000000000000000000000020202a401e700820202028901e00082020201fe01de0082020201f501dc0082020201e201db00820000000000000000000000000000020206000202028601df008202020500020201fc01dd008202020500020201f201db008202020500020201e001da008202020500020205000202050002020500000000000000000000000000000000000000000000000000020201eb01d7008202020500020201e301d400820202050002020500020205000202050000000000000000000000000000000000020201e001d300820202050002020500020205000202050000000000000000000000000000000202060002020600000000000000000000000000000000000000000000000000049000
    (by decide) ⟨83, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b10
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨137,1,false⟩],151,4⟩ :=
  MK (.cons (b9 hc1 hc2 hc3 hc4) (.nil))
    34 605 0x02020c8f02a8008202020500020207d1029e008202020500020205d70298008202020500020204b30290008202020500020203ed0289008202020500020203a40287008202020500020202f001fe008202020500020202db01fc008202020500020202ca01f9008202020500020202a901f70082020205000202028001ef008202020500020201ec01e8008202020500020205000202050002020500020205000202050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206900294008202020500020204e6028f008202020500020203ed0287008202020500020203b60281008202020500020202fc01ff008202020500020202d001f6008202020500020202bf01f4008202020500020202b001f10082020205000202029401f0008202020500020201f001e8008202020500020205000202050002020500020205000202050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204990286008202020500020203ba01ff0082020205000202038e01f9008202020500020202dd01f7008202020500020202b801ef008202020500020202a901ed0082020205000202029c01ea0082020205000202028301e9008202020500020201e401e2008202020500020205000202050002020500020205000202050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004da00
    (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b11
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨131,1,false⟩],173,4⟩ :=
  MK (.nil)
    25 445 0x0202038b01f9008202020500020202db01f7008202020500020202b701ee008202020500020202a801ed0082020205000202029b01ea0082020205000202028201e900820202050002020500020205000202050002020500020205000202050000000000000000000000000000000000000000000000000000000000000000000000000000000000020202c301f00082020202a301e800820202029601e700820202028a01e40082020201f501e30082000000000000000000000000000002020600020202a001e70082020205000202029301e60082020205000202028801e3008202020500020201f201e20082020205000202050002020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000020201ff01df008202020500020201f501dc008202020500020201e301db0082020205000202050002020500020205000000000000000000000000000000000000000000020201f201db008202020500020201e001da0082020205000202050002020500020205000000000000000000000000000000000000000202060002020600000000000000000000000000000000000000000003ba00
    (by decide) ⟨86, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b12
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨131,1,false⟩],157,4⟩ :=
  MK (.cons (b11 hc1 hc2 hc3 hc4) (.nil))
    32 571 0x020208a902a100820202050002020687029b008202020500020204d0029300820202050002020482028c008202020500020203b4028a008202020500020202fb0280008202020500020202e601ff008202020500020202d301fb008202020500020202b001fa0082020205000202028601f1008202020500020201f101ea008202020500020201ea01e80082020205000202050002020500020205000202050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020590029200820202050002020488028b008202020500020203cb02840082020205000202038c0282008202020500020202dd01f9008202020500020202ca01f7008202020500020202ba01f40082020205000202029c01f3008202020500020201f701ea0082020205000202050002020500020205000202050002020500020205000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203e30286008202020500020203ae01ff008202020500020202f601fd008202020500020202cc01f4008202020500020202bb01f3008202020500020202ac01f00082020205000202029101ee008202020500020201ee01e70082020205000202050002020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b800
    (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b13
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨131,1,false⟩],149,4⟩ :=
  MK (.cons (b12 hc1 hc2 hc3 hc4) (.nil))
    37 429 0x0202218802c80082020220ca02bb008202020ce202b000820202088d02a90082020205dd02a00082020204ea02990082020203fc02960082020203b1028c008202020395028a0082020202fd02860082020202d2028400820202029e01fb00820202028501f30082020201fd01f10082020201f601f00082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600020219ae02b700820202050002020baf02ac008202020500020207c202a6008202020500020205b7029d008202020500020204cf0296008202020500020203ea0293008202020500020203a40289008202020500020203890287008202020500020202f30283008202020500020202ca02820082020205000202029801f90082020205000202028001f1008202020500020201f901ef008202020500020201f201ee00820202050002020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa00
    (by decide) ⟨74, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b14
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩],131,5⟩ :=
  MK (.cons (b6 hc1 hc2 hc3 hc4) (.cons (b7 hc1 hc2 hc3 hc4) (.cons (b8 hc1 hc2 hc3 hc4) (.cons (b10 hc1 hc2 hc3 hc4) (.cons (b13 hc1 hc2 hc3 hc4) (.nil))))))
    49 555 0x0202239503950082020205000202249e02f200820202050002021c8202ec008202020500020224d902dc008202020500020225f102ce008202020500020215a002c600820202050002020a9802bc008202020500020207d402b2008202020500020205da02af008202020500020204c802a30082020205000202049702a0008202020500020203ee029c008202020500020203a8029a008202020500020202d9028f008202020500020202b50286008202020500020202ab0284008202020500020202a102820082020205000202029202800082020205000202028801fc0082020205000202050002020500020205000202050002020500020205000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020206000000000000000000020202020600020221d002b7008202020deb02ab0082020208a402a1008202020683029b0082020204ce0293008202020481028c0082020203b3028a0082020202fb02800082020202e501fe0082020202d201fb0082020202b001f900820202028501f10082020201f001ea0082020201ea01e8008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600000000000000020200000000020205000202050000000000000000000000000004a800
    (by decide) ⟨65, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b15
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩],181,4⟩ :=
  MK (.nil)
    23 499 0x020202b201ed008202020700020201df01d20082020202020000020202c50401000002ad020000020202ac04020000020202a50280008200000000000000000000000000000000020202d601fa0082020202a701ed0082020202a401ec0082020202a401ec008202020080020208000202008002020800028902000002020288040200000000020201f704010000020200800202080002020080020208000000000000000000000000000000000000000000000000000000000000000202029701e9008202020700020201ff01e70082020207000202028901f30082020201fd01ed00820000000000000000020201f401eb0082020201e901e60082000000000202070002020700020207000000000000000000000000000000000000000000000000000000000000000202028d01e40082020206000202028301e1008202020600020201ee01e000820202060002020600020206000202060002020600020206000000000000000000000000000000000000000000000000000000020201ff01e0008202020700020201eb01df008202020700020201f301e90082020201e901e4008200000000000002020700020207000000000000000000000000000000000000000000020201e501dc00820000020206000202060000000000000000000000000000000000000000000000000003f000
    (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b16
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩,⟨163,1,false⟩],193,3⟩ :=
  MK (.nil)
    25 522 0x020201f701dd008202020202000002020395040100000000020202ef04010000020201f901ef0082020202e502960082000000000000000000000000000000000000000002020202020202f9028f0082000000000000020202e701ff0082020202e401fe0082020202e301fe008202020080020208000202008002020800020209000000000002bb020000020202ba0402000002020900000000000000020202a30401000002020080020208000202008002020800020200800202080002020080020208000000020202890401000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202d001fa008202020700020202ae01f900820202070002bd020000020202bc04020000020202b40286008200000000020202ab028000820202028601f100820202028501f100820202028401f000820283020000020202820402000002020080020208000202008002020800020200800202080002020800000000000000000000000000000000000000000000000000000000000202029e01fd00820202029001f80082020201f101ea0082020201f001e90082020201ef01e9008202020080020208000202008002020800000000000000000000000000000000000202070002020700020207000202070000000000000000000000000000000000000000000000000000000000000000000000048700
    (by decide) ⟨96, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b17
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩,⟨163,1,false⟩],173,3⟩ :=
  MK (.cons (b16 hc1 hc2 hc3 hc4) (.nil))
    35 415 0x020204c90293008202020700020203fd028c0082020207000202029001e50082020204d1020000020204d0040200000202020203d7020000020203d60402000003a5020000020203a4040200000202028a01f600820202039602a40082000000000000000000000000000000000000000000000000000002020497020000020204960402000002020202020203b1029c0082000000000000000000000000020203b6028a0082020203b1028a0082020203b00289008202020080020208000202090000000000000000000000020203a10401d3020100020201d0040300000202008002020800020200800202080002020900000002e1020000020202e0040200000000020202c304010000020200800202080002020080020208000202008002020800020200800202080002020900000002a5020000020202a40402000002020080020208000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202f801ff008202020700000000000000000000000000039c00
    (by decide) ⟨86, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b18
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩],163,4⟩ :=
  MK (.cons (b15 hc1 hc2 hc3 hc4) (.cons (b17 hc1 hc2 hc3 hc4) (.nil)))
    30 423 0x020205fd029b0082020207000000000000000202049c028d008202020600020203db0287008202020600020203970284008202020600020202e501fb008202020600020202d201f9008202020600020202c101f6008202020600020202a201f5008202020600020201fb01ec008202020600020201e801e6008202020600020206000202060002020600020206000202060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203b00280008202020600020202f701fe008202020600020202cd01f5008202020600020202bc01f3008202020600020202ad01f00082020206000202029201ef008202020600020201ee01e7008202020600020206000202060002020600020206000202060000000000000000000000000000000000000000000000000000000000000000000000000000000000020202de01f70082020202b801ef0082020202aa01ed00820202029c01eb00820202028401e90082020201e401e2008200000000000000000000000000000000000002020600000000000000000000000000000003a400
    (by decide) ⟨81, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b19
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],193,3⟩ :=
  MK (.nil)
    29 599 0x0202028101e20082020202020000020203bf04010000000002020391040100000202028301f3008202020385029f00820000000000000000000000000000000000000000020202020202039d02980082000000000000020203880287008202020385028600820202038302850082020200800202080002020080020208000000020202d30401000002020900000002b9020000020202b80402000002020080020208000202008002020800020200800202080002020080020208000202020200000000000000000202029b0401000002020080020208000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202ed0282008202020700020202c502800082020207000000020202d504010000020201ed01e90082020202cc028e00820000000000000000020202c1028800820202029701f800820202029601f800820202029401f7008200000202029304010000020200800202080002020080020208000202008002020800020200800202080001fd020000020201fc04020000000000000000000000000000000000000000000000000000000000000000020202b202850082020202a201ff00820202028001f10082020201fe01f00082020201fd01f000820202008002020800020200800202080002020080020208000000000000000000000000000000000000000000020201f601ed00820202070002020700020207000202070000000202070000000000000000000000000000000000000000000000000000000000000000000000000004d400
    (by decide) ⟨96, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b20
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],181,3⟩ :=
  MK (.cons (b19 hc1 hc2 hc3 hc4) (.nil))
    36 404 0x0202029b01e9008202020000020205af0401000002020202049102000002020490040200000000020203d1040100000202029401fb0082020203c102ae00820000000000000000000000000000000000000000000000000000020204e3020000020204e20402000002020202020203e102a60082000000000000000000000000020203e802930082020203e302920082020203e0029200820202008002020800020200000202090000000000000003cf020000020203ce0401e9020100020201e704040000020200800202080002020080020208000381020000020203800402000002df020000020202de04020000020200800202080002020080020208000202008002020800020200800202080002020202090000000000020202b904010000020200800202080002020080020208000202008002020800020200800202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202039c0287008202020700000000000000039100
    (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b21
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨127,1,true⟩,⟨157,1,true⟩,⟨163,1,true⟩],167,2⟩ :=
  MK (.nil)
    44 411 0x0202008002020800020200800202080002020080020208000202008000000000020206b50403a30201000202039a04030000020200800202080003cfebbee089eea5029fb3ba85a6c501c8e4f19b9b018af69df34fe39163ad01e15109010a000002020900020200000202090000000000000000000000020205810402cb020100020202c00403000002020080020208000202008002020800020209000000000003f5020000020203f40401fb020100020201fa0404000003bd020000020203bc040200000202008002020800020200800202080002020080020208000202008002020800020209000000000000000202038304010000020200800202080002020080020208000202008002020800020200800202080002c9020000020202c80402000002c1020000020202c004020000020200800202080002020900000002b9020000020202b80402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨83, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b22
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],199,3⟩ :=
  MK (.nil)
    24 405 0x020202e202890082020207000000020202f504010000020201f601ed0082020202eb029800820000000000000000020202dd02910082020202ac02800082020202ab02800082020202a901ff00820000020202a7040100000202008002020800020200800202080002020080020208000202008002020800020202020900000000000202028d04010000020200800202080000000000000000000000000000000000000000000000000000000000000000000000020201e901e70082020202cc028e008200000000020202b9028800820202029101f800820202029001f800820202028e01f70082020200800202080002020080020208000202008002020800020200800202080002020202090000000000020201fb0401000000000000000000000000000000000000000000000000000000000202028601f5008202020700020201fe01f3008202020700020201f301f1008202020700020207000202028a0282008200000000020207000202070000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨99, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b23
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩,⟨181,1,false⟩],183,2⟩ :=
  MK (.nil)
    40 475 0x020202a601ee0082020206bf020000020206be040200000202020204e1020000020204e00402000000000202048f040100000202029f02800082020203fa02ba0082000000000000000000000000000000000000000000000000000002020000020205d104010000020202020000020204a304010000020203e102b1008200000000000000000000000000000000020204ac029d0082020204a6029c0082020204a2029c00820202008002020800020200000000048b0200000202048a0402870201000202028504040000020200800202080002020080020208000000020203a90401000006e3ba8bced9ba81309fb09bcfa9b501ecd093a2a5b101accc9a8f9903a59391850a9989d30985fd098905030a00000202090000000000020202ff04010000020200800202080002020080020208000202008002020800020200800202080002d5020000020202d404020000020200800202080002020080020208000202008002020800020200800202080002a7020000020202a60402000000000202029f04010000020200800202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d800
    (by decide) ⟨91, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b24
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨127,1,true⟩,⟨151,1,true⟩,⟨163,1,true⟩],175,2⟩ :=
  MK (.nil)
    45 405 0x0202008002020800020200800000088b0200000202088a0404890201000202048504040000020200800202080002020202000000000000000005fd020000020205fc0402ff020100020202fe0404000002020080020208000202008002020800020200000000000004bd020000020204bc0402a50201000202029e04040000020202020900020209000000000000000000020203f30401fb020100020201f9040300000202008002020800020200800202080002020080020208000202008002020800020209000000000003ad020000020203ac04020000020200800202080002020080020208000202008002020800020200800202080002020900000002e7020000020202e60402000002020900000002dd020000020202dc0402000002020080020208000000020202d304010000020200800202080002020900000002b702010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨87, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b25
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],163,3⟩ :=
  MK (.cons (b22 hc1 hc2 hc3 hc4) (.cons (b23 hc1 hc2 hc3 hc4) (.cons (b24 hc1 hc2 hc3 hc4) (.nil))))
    41 680 0x020202c601fa0082020202021ec502000002021ec4040fb502010002020fa2040400000202000002020d890406c7020100020206c4040300000202020207c5020000020207c40402000006870200000202068604020000020202bf028e0082020205da02db0082000000000000000000000000000000000000000000000000000000000000000000000000020202020000020211e90408ff020100020208f40403000002020a8302000002020a82040200000202020206b5020000020206b40402000005a7020000020205a60402000002020202020204d802d000820000000000000000000000000000000000000000000000000000000000000000000000000000020211c802b80082020210f102b70082020210d402b7008202020080020208000202008002020800000000000000000000000000000000000000020209bf02b0008202020700020206b002a6008202020700020205a3029e008202020700020203cc02900082020207000202028b01e600820202020203f9020000020203f8040200000000020203bf040100000202028d01f80082020203af02aa0082000000000000000000000000000000000000000002020202020203cd02a20082000000000000020203b302900082020203af028f0082020203ac028e00820202008002020800020200800202080002020000000000000000020202f3040100000000020202d30401000002020080020208000202008002020800020200800202080002020080020208000000020202b1040100000202008002020800020200800202080002020080020208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020391028b008202020700000000000000000000000000000000000000000000000000000005a500
    (by decide) ⟨81, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b26
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨127,1,true⟩,⟨151,1,true⟩,⟨157,1,true⟩],179,2⟩ :=
  MK (.nil)
    45 406 0x0202008002020800020200800000000002020ad30405ab020100020205a904030000020200800202080002020080000007a3020000020207a20403d3020100020203d104040000020200800202080002020080020208000202000000000595020000020205940402cb020100020202ca0404000002020900020200000000000000000000020204b504029b0201000202029a040300000202008002020800020200800202080002020080020208000202008002020800020209000000000003dd020000020203dc0402000002020080020208000202008002020800020200800202080002020080020208000000020203870401000002020202090000000000020202fb04010000020200800202080002f1020000020202f004020000020200800202080002cf020000020202ce040200000202008002020800020200800202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039300
    (by decide) ⟨89, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b27
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩],151,4⟩ :=
  MK (.cons (b18 hc1 hc2 hc3 hc4) (.cons (b20 hc1 hc2 hc3 hc4) (.cons (b21 hc1 hc2 hc3 hc4) (.cons (b25 hc1 hc2 hc3 hc4) (.cons (b26 hc1 hc2 hc3 hc4) (.nil))))))
    29 658 0x020202b301ff00820100020278a30401000002020000020215b7040add02010002020adb04030000020202020000020209db040100000000020207b104010000020202cb02930082020206f002e900820000000000000000000000000000000000000000000000000000000000000202268302000002022682041385020100020213810404000002020ea502000002020ea404020000020202020000020207f50401000006a7020000020206a6040200000202020202020202058902de00820000000000000000000000000000000000000000000000000000000000000000000000000000020226f402c40082020220dc02c3008202021fbc02c200823daf02000002023dae041ed902010002021ed704040000020200800202080002020080020208000000000000000000000000000000000000000000000000000000000000000000020202ba01f60082020202020202000002020fb30407df020100020207d9040300000202099b0200000202099a04020000020202020689020000020206880402000005890200000202058804020000020202b302890082020204e902cc008200000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202000002020ba90401000002020000020207c9040100000202020205a9020000020205a80402000004c5020000020204c404020000020204aa02c300820000000000000000000000000000000000000000000000000000000000000000000002020b9c02ac008202020af202ab008202020aec02ab0082000000000000000000000000020207a202a4008202020700020205a5029c008202020700020204c10294008202020700000000000000000000000000000000000000000000000000058f00
    (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b28
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩],139,4⟩ :=
  MK (.cons (b27 hc1 hc2 hc3 hc4) (.nil))
    37 415 0x020222dc02fa0082020222a102f400820202239502e400820202238502d50082020220cc02cd008202020c9d02c20082020208e002b80082020206a502b50082020204f702a80082020204be02a600820202048f02a10082020203c0029f0082020202e902940082020202c2028b0082020202b602880082020202ac028700820202029c0284008202020291028000820202028301ff00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600020220f602d50082020220e602c70082020214f602bb008202020ae202b40082020206f902ab0082020205d502a20082020204c302a00082020203e302940082020203c102920082020203a3028e0082020202f0028d0082020202b3028300820202029701fa00820202028e01f800820202028601f70082020201fa01f5008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600000000000000039c00
    (by decide) ⟨69, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b29
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩],131,4⟩ :=
  MK (.cons (b28 hc1 hc2 hc3 hc4) (.nil))
    53 745 0x020221fd03d6008202020600020222fa03ca008202020600020223b1039d008202020600020222f50396008202020600020224dc0382008202020600020223de02f1008202020600020224e702e8008202020600020223f602db008202020600020211ad02d0008202020600020209e302cc008202020600020206ec02bd0082020206000202068102ba008202020600020205af02b5008202020600020204af02b3008202020600020203ad02a6008202020600020202f8029b008202020600020202e80298008202020600020202da0297008202020600020202c50294008202020600020202b70290008202020600020202a5028f008202020600020202900289008202020600020206000202060002020600020206000202060002020600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020220e803aa008202020600020223b00382008202020600020223a202fc008202020600020223e602ea008202020600020222ee02dc0082020206000202239b02d300820202060002020ed402c8008202020600020209f602be008202020600020206f002bb008202020600020205a502ad008202020600020204e302ab008202020600020204ae02a6008202020600020203d602a4008202020600020202f70298008202020600020202ce028f008202020600020202c1028c008202020600020202b6028a008202020600020202a502880082020206000202029a02840082020206000202028b02830082020206000202060002020600020206000202060002020600020206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e600
    (by decide) ⟨65, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b30
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩],181,4⟩ :=
  MK (.nil)
    27 547 0x020203bd028e0082020205000202039f028c008202020500020203860288008202020500020202d90286008202020500020202a301fd0082020205000202028901f50082020205000202028101f3008202020500020201fa01f200820202050002020500020205000202050002020500020205000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202f30282008202020500020202df01fe008202020500020202ba01fd0082020205000202028d01f4008202020500020201f701ed008202020500020201f001ea0082020205000202050002020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000000000000000020202d801fd008202020500020202b501fb0082020205000202028901f2008202020500020201f301eb008202020500020201ed01e900820202050002020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000020202a601f60082020201fe01ee0082020201ea01e7008200000000000000000000020206000202020206000202050002020500020205000202050002020500000000000000000000000000000000000000020205000202050002020500000000000000000000000202050002020500000000000000020206000000000000000000000000000000000000000000000000000000000004a000
    (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b31
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩],167,4⟩ :=
  MK (.cons (b30 hc1 hc2 hc3 hc4) (.nil))
    36 561 0x020209a202b80082020205000202078f02af008202020500020205b302ac008202020500020204af02a000820202050002020482029d008202020500020203dc02990082020205000202039a0297008202020500020202d0028c008202020500020202ae0284008202020500020202a402810082020205000202029b02800082020205000202028d01fd0082020205000202028301fa00820202050002020500020205000202050002020500020205000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020205ff02a6008202020500020204dd02a3008202020500020203f50297008202020500020203d00295008202020500020203b10291008202020500020202fa028f008202020500020202ba02850082020205000202029d01fd0082020205000202029301fa0082020205000202028b01f9008202020500020201ff01f700820202050002020500020205000202050002020500020205000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202049002990082020203c0028e0082020203a2028c00820202038802890082020202db02870082020202a401fd00820202028a01f500820202028201f30082020201fb01f2008200000000000000000000000000000000000000000000000000000000020206000000000000000000000004ae00
    (by decide) ⟨83, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b32
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩],157,4⟩ :=
  MK (.cons (b31 hc1 hc2 hc3 hc4) (.nil))
    45 571 0x020229ba02e0008202020500020229ef02d7008202020500020210e902cb00820202050002020af002c1008202020500020207a902be008202020500020205c602b0008202020500020204fe02ae008202020500020204c402a9008202020500020203e602a700820202050002020381029b008202020500020202d50291008202020500020202c8028e008202020500020202bd028d008202020500020202ab028a0082020205000202029f028600820202050002020290028500820202050002020500020205000202050002020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021a9802ca00820202050002020b9a02bf0082020205000202089b02b60082020205000202068102b3008202020500020204e102a6008202020500020204ab02a3008202020500020203ff029f008202020500020203b4029d008202020500020202e10292008202020500020202bc0289008202020500020202b10286008202020500020202a702850082020205000202029802820082020205000202028d01ff0082020205000202050002020500020205000202050002020500020205000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b800
    (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b33
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩],149,4⟩ :=
  MK (.cons (b32 hc1 hc2 hc3 hc4) (.nil))
    48 553 0x02021eab0399008202021fa00385008202021f8602f4008202021ffd02ea008202021f9b02dd0082020212fe02d2008202020aa302ce00820202078b02bf00820202069902bc0082020205c202b70082020204bb02b50082020203b502a80082020202fd029d0082020202ed029a0082020202df02980082020202ca02950082020202bb02910082020202a80290008202020293028a00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020600020229c00381008202020500020225a402f000820202050002022a8902e7008202020500020224d802da008202020500020210dd02cf008202020500020209c902cb008202020500020206e002bc008202020500020205f802b9008202020500020205a702b4008202020500020204a902b2008202020500020203aa02a5008202020500020202f5029b008202020500020202e60298008202020500020202d80296008202020500020202c40293008202020500020202b5028f008202020500020202a3028e0082020205000202028f028800820202050002020500020205000202050002020500020205000202050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a600
    (by decide) ⟨74, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b34
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩,⟨137,1,false⟩],139,3⟩ :=
  MK (.nil)
    55 417 0x020224e6049b008202020500020226f603de008202020500020226b403d4008202020500020227cb03ba008202020500020228a603a4008202020500020227ab0398008202020500020228d60387008202020500020228c502f90082020205000202288c02f50082020205000202108b02e200820202050002020c9002de008202020500020209e202d8008202020500020206f102d5008202020500020204d602c5008202020500020203f302b8008202020500020203d702b5008202020500020203bf02b30082020205000202039e02af0082020205000202038702aa008202020500020202ea02a9008202020500020202cc02a2008202020500020202b9029e008202020500020202a9029a0082020205000202029f0297008202020500020205000202050002020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
    (by decide) ⟨69, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b35
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩,⟨131,1,false⟩],151,3⟩ :=
  MK (.nil)
    55 417 0x020225ad03fb008202020500020226d103dd0082020205000202279603c4008202020500020226f603b5008202020500020227db03a200820202050002021ff803920082020205000202289f038d008202020500020227a902f80082020205000202198002f4008202020500020210d902ed008202020500020209dd02ea008202020500020205ea02d8008202020500020204d502ca008202020500020204ae02c50082020205000202048d02c3008202020500020203df02bf008202020500020203c102ba0082020205000202039c02b8008202020500020202f502b1008202020500020202dd02ac008202020500020202c902a8008202020500020202bd02a5008202020500020202b302a4008202020500020202a702a0008202020500020205000202050002020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
    (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b36
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩,⟨127,1,false⟩],157,3⟩ :=
  MK (.nil)
    55 417 0x0202258703fa008202020500020226b103dd008202020500020226b603cd008202020500020226e103b8008202020500020227cb03a60082020205000202279303a1008202020500020227de0389008202020500020227aa03850082020205000202228802fe00820202050002020deb02fa0082020205000202078b02e7008202020500020205b902d70082020205000202058402d2008202020500020204d902d00082020205000202049d02cc008202020500020203f702c6008202020500020203c902c40082020205000202039902bc008202020500020202fd02b7008202020500020202e502b3008202020500020202d702af008202020500020202cb02ae008202020500020202be02aa008202020500020202b602a8008202020500020205000202050002020500020205000202050002020500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
    (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b37
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩],313,4⟩ :=
  MK (.nil)
    29 447 0x020206e003df0082020205e803d00082020205a203cb0082020204f703c20082020204e403c00082020204c803bd0082020204a503b800820202048703b20082020203f103ae0082020203e003ab0082020203d103a80082020203be03a40082020203af03a0008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020204dc03b90082020204b903b10082020204a903af00820202049203ac0082020203f503a80082020203dc03a30082020203ca039f0082020203bc039b0082020203af039900820202039e039600820000000000000000000000000000000000000000000000000000000000000000000000000000020204a803ac00820202049903aa00820202048303a80082020203e803a30082020203d1039e0082020203bf039a0082020203b103970082020203a5039500820202039503910082000000000000000000000000000000000000000000000000000000000000000000000202020202020202020203930387008202020388038400820000000000000000000000000000000000000000000000000000000000000000000000000000000003bc00
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b38
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩],283,4⟩ :=
  MK (.cons (b37 hc1 hc2 hc3 hc4) (.nil))
    43 455 0x020217ef04af008202020ef40498008202020da90492008202020c89048f0082020209c304890082020207e103f80082020206e903f10082020206a203e700820202068303e50082020205d703e10082020205a203dc0082020204f603d50082020204d503d00082020204bd03cc0082020204a803c900820202048d03c50082020203f903bf0082020203e703bd0082020203cf03b80082020203c003b30082020203b303b1008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202098803ee0082020208bc03eb00820202079103e600820202068c03d70082020205c003d100820202059103c80082020204fc03c60082020204de03c30082020204b803be00820202049903b800820202048103b40082020203ef03b00082020203df03ae0082020203cb03aa0082020203bb03a50082020203ad03a300820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000000000000000000000000000003c400
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b39
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩],271,4⟩ :=
  MK (.cons (b38 hc1 hc2 hc3 hc4) (.nil))
    51 585 0x020224e204ec0082020224db04e20082020224ba04dd00820202239b04c800820202159b04af00820202129204a8008202020ff404a5008202020be1049f008202020997048c0082020207f2048500820202079403fa0082020206ed03f80082020206b403f40082020205f103ee0082020205ba03e700820202059303e20082020204f603dd0082020204dc03da0082020204bc03d50082020204a403d000820202048f03cd0082020203f303c80082020203e203c20082020203d303c10082020203c503bb0082020203bd03ba008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020223f504d40082020223d504cf008202021f8f04bb0082020211b804a3008202020fa8049d008202020dd8049a008202020ac004940082020208b204820082020207a703fb0082020206d603f00082020206b403ee00820202068103ea0082020205c603e400820202059503dd0082020204f203d80082020204d803d40082020204c003d10082020204a303cd00820202048d03c70082020203fa03c50082020203e003c00082020203d003ba0082020203c203b9008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020000000000000000000004c600
    (by decide) ⟨135, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b40
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩,⟨241,1,true⟩],265,3⟩ :=
  MK (.nil)
    66 405 0x020222f705ef00820202239e05e800820202238405d20082020223a705c50082020223d305bf00820202248905a2008202022386058100820202249004f80082020223f204f40082020221f804ec0082020213ed04d4008202020ed604ca008202020ca904bc008202020bb804b9008202020a9f04b40082020208fd04ad00820202088204a40082020207af049d0082020206f504970082020206c30493008202020687048e0082020205dc04860082020205b6048300820202058603fd0082020204ea03f50082020204d203f40082020204bc03ed0082020204ae03ec00820202049f03e800820202049003e60082020203fe03e20082020203ef03de0082020203e803db0082020203e203da008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200039200
    (by decide) ⟨132, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b41
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩,⟨223,1,true⟩],277,3⟩ :=
  MK (.nil)
    66 409 0x0202219506b50082020221be06a40082020221f5069c0082020222a605f80082020222f605cd00820202238705c30082020222eb05be0082020222ff05b40082020222c005960082020220f5058a0082020219fe04f90082020216ad04f500820202129a04ef008202020ec704e6008202020c9804db008202020adf04d30082020209e704cb00820202098504c700820202089504c00082020207c804b800820202078704b40082020206b804ac00820202068b04a30082020205e504a10082020205c304990082020205ae0498008202020596049300820202058104900082020204e6048c0082020204d104870082020204c704840082020204be04830082020204a7048100820202048e03fa00820202048003f50082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b42
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩,⟨211,1,true⟩],307,3⟩ :=
  MK (.nil)
    67 411 0x020221b006950082020221d006890082020221b406820082020221ee05f70082020221be05d20082020221d005c50082020221cb05b000820202218205ac00820202208c05a4008202021bcd059a008202021496058d0082020210c10583008202020eb104fb008202020ce504f5008202020b8f04ed008202020a8304e400820202099404df00820202089204d60082020207cb04cc00820202079104ca0082020206dd04c10082020206bf04bf00820202069c04ba0082020205fe04b60082020205d704b20082020205ba04ac0082020205ac04a900820202059f04a700820202058104a40082020204de049d0082020204cc04980082020204bc04950082020204ac04910082020204a0048e00820202048d048b00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨153, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b43
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩,⟨193,1,true⟩],331,3⟩ :=
  MK (.nil)
    67 411 0x02021f9606db008202021fac06c7008202021fab06aa008202021f9406a5008202021fde069b008202021f9a068c008202021fd205fa008202021fba05ed008202021ed105e2008202021ded05da008202021ce605d000820202178105c30082020212f405bc008202020f8305b1008202020da005a3008202020bf505a1008202020aea0594008202020a9d05920082020209ca058b00820202098205870082020208ad05810082020207ef04f90082020207d304f50082020207b904f30082020206fc04f00082020206bb04e500820202069a04df0082020205fc04dc0082020205e004d60082020205cc04d30082020205aa04cf00820202059304c70082020204f504c60082020204d604bc0082020204c304b800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨165, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b44
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩],193,4⟩ :=
  MK (.cons (b39 hc1 hc2 hc3 hc4) (.cons (b40 hc1 hc2 hc3 hc4) (.cons (b41 hc1 hc2 hc3 hc4) (.cons (b42 hc1 hc2 hc3 hc4) (.cons (b43 hc1 hc2 hc3 hc4) (.nil))))))
    45 547 0x020206b00da4008202020200020207b90d9c00820202020002020d820ceb008202020200020211a90cbe008202020200020212bb0cb0008202020200020202020202020215ff0c810082020202000202020202020202020202020200020202020200020202021c9b08cc008202021d910888008202021e9f07bb008202021ded07a8008202021eb607a0008202021ed9078f00820000000000000000000000000000000000000000000002020200020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020600020202020600020217dc0bf5008202020200020202020202020202020202020002020202020202020202020202000202020202000202209f07800082020220b906f60082020220fd06c9008200000000000000000000000002020200020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202020200020202020202020202020202020000000202020002020200000000000000000000000000000000000000000000000000000000000000000000000202020202000202020202020202020202020000000000000000000000000202020202020202000000000000000000000000020202000202020000000000000000000000000000000000000000000000000000000000000000000000000004a000
    (by decide) ⟨96, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b45
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩,⟨181,1,true⟩],373,3⟩ :=
  MK (.nil)
    67 411 0x02021dbf06dc008202021d8406cc008202021dc606c2008202021d8c06b5008202021d9a06a4008202021cf5069c008202021bd6068d008202021af105fb0082020218ee05f80082020214c805e80082020212c105e50082020210bd05dd008202020ef205d7008202020d9405d0008202020bff05c6008202020bbf05c1008202020b8505bf008202020a8305ba00820202098105ad0082020208c105a500820202088905a10082020207d8059a0082020207b305970082020206fa05920082020206d205880082020206a205860082020205ef04f90082020205d304f50082020205b804ef0082020205a704eb00820202059b04e800820202059104e70082020204fd04e30082020204ea04de0082020204de04db00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨186, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b46
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩],181,4⟩ :=
  MK (.cons (b44 hc1 hc2 hc3 hc4) (.cons (b45 hc1 hc2 hc3 hc4) (.nil)))
    61 471 0x0202020202000202020202000202020202000202020202000202069a0da100820202020002020ba10cf200820202020002020ccd0ce400820202020002020daf0cdd00820202020002020202020210f50cb400820202020002020202020202020202178e0bd9008202020200020217e70b940082020202000202020218e00aca008202020200020219d309e4008202021b8608f5008202021bb008db008202021b9908ce008202021bd308b6008202021cbd07ee008202021cd407d4008202021cc407ac008202021d8c07a5008202021d920797008202021cf30784008202021db706ec008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202f10dbf008202020200020205990dad008202020200020206a70da500820202020002020bfe0cf4008202020200020210bd0cc7008202020200020211dc0cb800820202020002020202020202020202020000000000000000000000000000000000000000000000000000000000000000000000000003d400
    (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b47
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩,⟨163,1,true⟩],457,3⟩ :=
  MK (.nil)
    65 407 0x020218ff07880082020218d607810082020218ad06fd0082020217c506f50082020216c906e100820202168206d40082020215bf06ce00820202138a06c30082020211b406bd008202020f8d06b5008202020ddb06a6008202020c9906a4008202020ae40690008202020a86068a0082020209b6068000820202098105fa0082020208e105f50082020208c305f300820202088d05ee0082020207dd05e60082020207bd05e10082020207a905dd00820202079605db0082020206fc05d70082020206e705d30082020206db05d00082020206c105cf00820202069d05c700820202068a05c100820202068205bf0082020205f405bd0082020205e405b90082020205da05b60082020205ca05b50082020205b805af008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨228, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b48
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩,⟨163,1,false⟩],235,3⟩ :=
  MK (.cons (b47 hc1 hc2 hc3 hc4) (.nil))
    71 405 0x0202020205cb0d89008202020200020202020202020202020de50caa00820202020002020f8c0c980082020202000202020210950c880082020202000202020213c70bca0082020213ec0bc10082020214a50bbc0082020214c40bb30082020215f10b940082020216a50af20082020217830aa400820202178d0a960082020217a209fb0082020217d909d60082020217fa09a9008202021886098b0082020218b508ef0082020218b608dd0082020218df08c50082020218c208a70082020218a308990082020218db07ff00820202199707e100820202198807dc00820202198b07c10082020219b107bd00820202198507ae0082020219ba07a50082020219b8079800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨117, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b49
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩],163,4⟩ :=
  MK (.cons (b46 hc1 hc2 hc3 hc4) (.cons (b48 hc1 hc2 hc3 hc4) (.nil)))
    36 510 0x02020fed21f40082020218c721dc008202023ec920e90082020245921eca00820202020202000202020202000202020202000202020202000202060dbc0082020202000202760db4008202020200020202cc0da500820202020000000000000000000000000000000000000000000000000000000000000000000000000000000202098c22890082020224b421bf008202022cd121a80082020202020200020202020200020202020200020202020200020202020200020201cc0db6008202020200020203ac0da7008202020200020204950d9f008202020200020205e00d910082020202000202020208c20cf50082020202000202020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002023fcd20f40082020246fd1df900820202020202000202020202000202020202000202020202000202420dc7008202020200020206900d98008202020200020207db0d89008202020200020208c00d82008202020200020209f90cf3008202020200020202020cb60cd8008202020200020202020202020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020600000000000000000000000000000003fb00
    (by decide) ⟨81, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b50
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩,⟨157,1,true⟩],487,3⟩ :=
  MK (.nil)
    66 409 0x020216ee07b20082020216a807ab0082020215e4079d0082020215ad07960082020214ce078c00820202148806fa00820202139506f7008202020ff306df008202020ead06d7008202020d8d06cc008202020ca906c5008202020bee06be008202020bb806bc008202020ad806b6008202020a8606ac0082020209d006a70082020209af06a1008202020990069f0082020208e5069a0082020208c506950082020208b2069200820202088a06900082020207d206870082020207b706800082020207aa05fe00820202079505fb0082020206fe05f70082020206f005f30082020206d805f20082020206bf05ea0082020206b005e800820202069d05e400820202068505e00082020205f005da0082020205dc05d60082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨243, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b51
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩,⟨157,1,false⟩],271,3⟩ :=
  MK (.cons (b50 hc1 hc2 hc3 hc4) (.nil))
    69 417 0x020209d80cc700820202020002020b880cb6008202020200020202020ca60ca500820202020002020202109d0be60082020202000202020210f80bd80082020211b30bce0082020212ea0baf0082020213ab0ba20082020214820b8d0082020214af0b890082020214cf0b810082020214f90af50082020215a00ae50082020215e30ac10082020215f10a9c0082020216990a840082020216a309e40082020216d809bd0082020216e109ab0082020216e2098900820202179608e300820202178808dc0082020217b908bb0082020217ab08b500820202178208a30082020216e808970082020217af08870082020217c007f30082020217c907e90082020217d507e40082020217bb07db0082020217b807c2008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200000000000000000000000000000000000000000000000000039e00
    (by decide) ⟨135, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b52
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩,⟨151,1,true⟩],541,3⟩ :=
  MK (.nil)
    67 411 0x0202139a07c80082020212d407be00820202129007b00082020211df07a70082020211bf079f0082020211a0079c0082020210a60795008202020eed0789008202020df90782008202020db406fb008202020cf606f9008202020ca206f2008202020be306ec008202020bc006e8008202020af606e6008202020a9106da0082020209e106d10082020209cb06d00082020209a806cc00820202098206c70082020208ea06c20082020208c306c100820202089a06b800820202088306b50082020207e406b00082020207c006ab00820202079f06a4008202020782069f0082020206e606990082020206d306940082020206c306900082020206b6068d0082020206a8068b008202020698068600820202068d068300820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨270, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b53
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩,⟨151,1,true⟩],313,3⟩ :=
  MK (.cons (b52 hc1 hc2 hc3 hc4) (.nil))
    68 413 0x02020cfd0bf5008202020dcc0bec008202020fb00bcb008202020ff20bbe0082020210f80ba900820202118b0ba40082020211aa0b9c0082020211ed0b900082020212bb0b810082020212eb0af50082020213870aea0082020213a60ae30082020213d50ad80082020213f50aca0082020213ff0ac40082020214ac0ab60082020214cb0a9c0082020214d60a920082020214f309e50082020214e709dd00820202158f09c500820202159109b60082020215ac09a000820202159809860082020215af08f90082020215c008f30082020215b208e70082020215d908c60082020215c908b20082020215b308a90082020215e408960082020215d8088e0082020215b708810082020214ee07ea00820202148b07e7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b54
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩],137,4⟩ :=
  MK (.cons (b49 hc1 hc2 hc3 hc4) (.cons (b51 hc1 hc2 hc3 hc4) (.cons (b53 hc1 hc2 hc3 hc4) (.nil))))
    47 532 0x020206e021910082020211bb20eb0082020216c620d900820202209820b5008202022db320810082020231cc1ff00082020244951cce00820202020202020202020202000202020202000202020202020200020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202060000000202020002020600020203f221f60082020212f121ca0082020219fb21b4008202023ec820b900820202020202000202020202000202020202000202020202000202020202000202020202000202020202020202020204e90ce7008202020200020206a80cd50082020202000202020207df0cc4008202020200020202020c940c8400820202020002020202020002020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021ff821b90082020227a221a200820202358320f7008202023bbf20e200820202020202000202020202000202020202000202020202000202020202000202020202000202450da9008202020200020202020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049100
    (by decide) ⟨68, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b55
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩,⟨127,1,true⟩],701,3⟩ :=
  MK (.nil)
    67 411 0x02020bf508d7008202020bfb08d1008202020bf808c9008202020c8308c3008202020bfe08bf008202020c8208ba008202020c8208b8008202020bf108b2008202020bdd08ae008202020bc608ab008202020baf08a5008202020b8e08a2008202020ae30899008202020abd0892008202020aa6088b008202020a930889008202020a8008830082020209f708820082020209ed07ff0082020209db07fe0082020209b807f800820202099f07f000820202099707ed00820202098f07ec0082020208f707ea0082020208df07e20082020208d807df0082020208d007de0082020208b307dc00820202089707d100820202088907cf0082020207f507cb0082020207e107c60082020207d507c10082020207ca07bf00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨350, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b56
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨113,1,true⟩,⟨127,1,true⟩],467,3⟩ :=
  MK (.cons (b55 hc1 hc2 hc3 hc4) (.nil))
    67 411 0x020207d40ad20082020208a00ac00082020208c90ab50082020208db0ab00082020209840aa50082020209910aa00082020209aa0a980082020209c40a890082020209e60a87008202020aa109f1008202020ab409ea008202020ac509df008202020adf09d8008202020aef09d2008202020af109cf008202020afa09c9008202020b9209bf008202020b9709b8008202020ba809b2008202020ba309b0008202020bb209aa008202020bb309a4008202020bbf09a1008202020bc3099f008202020bc30993008202020bd0098a008202020bcb0988008202020bc20985008202020be60980008202020bd808fa008202020bec08f9008202020be308ee008202020bf308eb008202020bf708e6008202020bf408df00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨233, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b57
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨113,1,false⟩],127,4⟩ :=
  MK (.cons (b54 hc1 hc2 hc3 hc4) (.cons (b56 hc1 hc2 hc3 hc4) (.nil)))
    59 464 0x020208ff20870082020214921fd8008202021ea01fab0082020221ba1f9c008202022ab01ef00082020230861ed40082020232d41ec6008202023eb91cd70082020202020200020202020202020002020202510be700820202018e0bdf0082020201e50bd40082020202d00bc50082020203840bbd0082020203e30baf0082020204cf0b9d0082020204e30b9a0082020205c40b890082020205d60b8600820202068a0afc0082020206a90af60082020206db0aed0082020207950ae00082020207b00ada0082020207be0ad700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202028920dd0082020206e120cc008202021bf71ff80082020227911fc800820202319b1f9a008202023aad1eed008202023da31ede008202020202020002020202020202000202020202020200020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cd00
    (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b58
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨109,2,true⟩],157,4⟩ :=
  MK (.nil)
    33 597 0x020229e002f5008202021bfb02ec0082020229fd02de0082020213ff02d3008202020ac702cf00820202079d02c00082020206a602bd0082020205cc02b80082020204c202b60082020203b902a9008202020380029e0082020202f0029b0082020202e102990082020202cc02960082020202bd02920082020202aa0291008202020295028b008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020229f102dd00820202159002d1008202020cc302c600820202088402c30082020205f902b50082020205a702b20082020204e602ad0082020203fd02ab008202020390029f0082020202e102950082020202d302920082020202c602900082020202b4028d0082020202a7028a00820202029702880082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020489029a0082020203e102980082020203bf029400820202038502920082020202c202880082020202a301ff00820202029901fd00820202029001fb00820202028401f9008200000000000000000000000000000000000000000000000000000000000002020202038402880082020202d702860082020202a201fc00820202028801f500820202028001f20082020201f901f10082000000000000000000000000000000000000000002020202020201ed01e800820000000000000000000000000000000000000000000000000000000000000000000000000000000004d200
    (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b59
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨109,2,true⟩],127,4⟩ :=
  MK (.cons (b58 hc1 hc2 hc3 hc4) (.nil))
    55 591 0x02021d9106cb008202021fb905e300820202209a05c800820202239104e00082020222d504d00082020224fa04a70082020225be04860082020226ab03f30082020226ef03db0082020227c603c600820202278e03c00082020227f003a50082020227bb03a00082020226d403970082020220fd0393008202020a8a02fd00820202078702eb0082020206b102e60082020205ec02e400820202059202df0082020204da02d900820202049902d70082020203d802cd0082020203b302c800820202039502c300820202038302bf0082020202f402be0082020202e202ba0082020202d902b70082020202c902b600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020228e6039b008202022a8b0388008202022ab002fd0082020221aa02ef0082020229dc02e2008202020fff02de0082020209b502cd0082020207f302ca0082020206ea02c50082020205a402c20082020203f002b40082020203a902a800820202039502a500820202038402a30082020202ea02a00082020202d8029c0082020202c2029b0082020202aa029400820202029a02910082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cc00
    (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b60
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨107,2,true⟩],173,4⟩ :=
  MK (.nil)
    25 487 0x020209dd02bd0082020206e402ba00820202059d02ac0082020204dd02aa0082020204a902a50082020203d302a30082020202f502970082020202cc028e0082020202bf028b0082020202b4028a0082020202a402870082020202980283008202020289028200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020204bc02a100820202048c029f0082020203e5029b0082020203a102990082020202d5028e0082020202b202850082020202a7028200820202029e028100820202029001ff00820202028601fb008200000000000000000000000000000000000000000000000000000000000000000000020203c802940082020203aa02900082020202f4028e0082020202b6028400820202029901fc00820202029001f900820202028801f80082020201fc01f600820000000000000000000000000000000000000000000000000000020203a0028e0082020202ed028c0082020202b1028200820202029501fa00820202028c01f700820202028401f60082020201f901f4008200000000000000000000000000000000000000000000000002020202020201f701ed0082020201f001eb0082000000000000000000000000000000000000000000000000000000000000000003e400
    (by decide) ⟨86, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b61
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨107,2,true⟩],157,4⟩ :=
  MK (.cons (b60 hc1 hc2 hc3 hc4) (.nil))
    35 561 0x02022af00382008202022aa502f7008202022b8a02e90082020223f002dd008202020de402d90082020208cd02c90082020207a902c60082020206b202c100820202058202be0082020203dd02b000820202039c02a500820202038902a20082020202f802a00082020202e0029d0082020202cf02990082020202ba02970082020202a30291008202020294028e0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022afe02e80082020227db02db0082020211aa02d00082020209e202cc0082020206ec02bd00820202068102ba0082020205af02b50082020204ae02b30082020203ad02a60082020202f8029b0082020202e802980082020202da02970082020202c502940082020202b702900082020202a5028f00820202029002890082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020216e502d2008202020d8b02c80082020208a102c400820202068902b60082020205b302b30082020204f002ae00820202048402ac00820202039402a00082020202e402960082020202d602930082020202c902910082020202b7028e0082020202a9028b008202020299028900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ae00
    (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b62
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨107,2,true⟩],137,4⟩ :=
  MK (.cons (b61 hc1 hc2 hc3 hc4) (.nil))
    50 557 0x020223c404f00082020226a4049f008202022687049200820202279d03f10082020227d703d60082020228e403c600820202288903b20082020228f703a00082020228bd039b00820202298b03840082020228d40380008202021a8f02f9008202020ca902f50082020206d502e200820202059802d30082020204e902ce0082020204c002cc00820202048a02c80082020203e602c30082020203bb02c100820202038e02b90082020202f302b40082020202dd02b00082020202cf02ac0082020202c402ab0082020202b702a70082020202af02a50082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020222fa03aa0082020226c60396008202022ad1038a008202022ab902fb008202021ee002ed0082020218e202e9008202020bf202d70082020209ca02d400820202088602ce0082020205fd02cb00820202049e02bd0082020203cb02b00082020203b402ad00820202039f02ab00820202038202a80082020202ee02a30082020202d502a20082020202ba029b0082020202a9029700820202029a029400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa00
    (by decide) ⟨68, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b63
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨107,2,true⟩],211,4⟩ :=
  MK (.nil)
    28 419 0x020201e602d40082020201ec02d10082020201ea02cf0082020201f102cd0082020201f802c80082020201f702c70082020201ff02c000820202028102bd00820202028502b900820202028402b600820202028802b400820202028b02b100820202028702af00820202028502ae0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201f802c80082020201fd02c60082020201ff02c400820202028002bf00820202028302be00820202028702b800820202028c02b400820202028a02b100820202029102ad00820202028f02ac00820202028902a900820202029402a7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202028e02ac00820202029702a800820202029602a500820202029002a200820202028e02a1008202020295029d0082000000000000000000000000000000000000000000000202020202020000000000000000000000000000000000000000000000000000000000000000000003a000
    (by decide) ⟨105, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b64
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨107,2,true⟩],181,4⟩ :=
  MK (.cons (b63 hc1 hc2 hc3 hc4) (.nil))
    40 467 0x02024c038d0082020253038a008202026103860082020268038400820202018b02f90082020201a502ef0082020201ab02ec0082020201b002ea0082020201b502e70082020201bf02e30082020201c102e10082020201cb02da0082020201d102d60082020201d902d20082020201dd02ce0082020201dd02cd0082020201e102c90082020201e402c70082020201e502c60082020201e802c00082020201ee02b9008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202018b02fa00820202019102f80082020201af02ed0082020201c402e30082020201cb02e00082020201ce02df0082020201d302dc0082020201d902d70082020201d702d60082020201e502cf0082020201ec02cb0082020201ed02c70082020201f202c40082020201f002c20082020201f702bf0082020201f902bd0082020201fa02bc0082020201fc02b600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020000000000000000000000000000000003d000
    (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b65
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨107,2,true⟩],157,4⟩ :=
  MK (.cons (b64 hc1 hc2 hc3 hc4) (.nil))
    42 480 0x0202160395008202023c038a00820202470387008202024c038500820202560381008202026302fd008202026702fb008202027a02f300820202018302ef00820202018c02eb00820202019202e700820202019502e500820202019c02e20082020201a102df0082020201a202de0082020201aa02d80082020201b502d00082020201b602ce0082020201b802cd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206039b008202020e0399008202023a038e008202025d0383008202026602ff008202026a02fe008202027402fa00820202018002f600820202018302f400820202019202ed00820202019d02e80082020201a402e40082020201ab02e00082020201ad02df0082020201b202db0082020201b602d90082020201b702d70082020201bf02d10082020201c802ca0082020201c502c80082020201cb02c70082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200000002020200020200000000000000000000000000000000000003dd00
    (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b66
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨107,2,true⟩],127,4⟩ :=
  MK (.cons (b62 hc1 hc2 hc3 hc4) (.cons (b65 hc1 hc2 hc3 hc4) (.nil)))
    56 592 0x02020000020202000000020202000202020202021603920082020222038e0082020228038c008202023303890082020242038400820202460382008202025b02fb008202026602f6008202026f02f2008202027802ee008202027902ed00820202018202e900820202018702e600820202018a02e500820202019402df00820202019f02d60082020201a002d40082020201a302d30082020201a502d100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202209405d20082020221aa05b80082020223ac04d40082020224c504c5008202022680049d0082020226cc03fd0082020226c903eb00820202278d03d30082020227e503bf00820202288703b900820202288f039f0082020227d9039a008202021f8503920082020219ea038e0082020209a502f80082020206d402e700820202068702e20082020205c902e00082020204f702db0082020204c302d500820202048702d30082020203ca02ca0082020203a702c500820202038a02c00082020202f902bc0082020202eb02ba0082020202da02b70082020202d102b40082020202c202b3008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cd00
    (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b67
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨107,2,true⟩,⟨113,1,true⟩],131,3⟩ :=
  MK (.nil)
    64 413 0x020211d20aca0082020215ab09ff0082020216c109af008202021af707a3008202021bd206fe008202021d9806a4008202021eea05df00820202209405ba0082020220dd058b00820202228d04e40082020221dd04d90082020223b604a900820202238704a10082020223af04920082020223e8048b0082020223b203e70082020224da03ca00820202248703c200820202239003be0082020214ce03b7008202020f8003ad008202020aed03aa0082020207ff039b0082020206df03940082020205ef038d0082020205b5038600820202058503840082020204d302fe0082020204b902fa00820202048e02f90082020203cb02f00082020203a502e600820202039a02e300820202039002e20082020202f602e00082020202de02d800820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨65, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b68
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],197,4⟩ :=
  MK (.nil)
    22 449 0x0202038902930082020202c402890082020202a5028000820202029b01fd00820202029201fc00820202028501fa0082020201fc01f7008200000000000000000000000000000000000000000000000002020600020202bf02870082020202a001fe00820202029701fc00820202028e01fb00820202028201f8008200000000000000000000000000000000000002020600020202c6028c0082020202b4028600820202028f01f800820202028a01f500820202028a01f5008202020080020208000202008002020800020200800202080002020080020208000000000000000000000000000000000000000000000000000202028201f3008202020700020201fb01f20082020207000202070002020700020202860281008200000000020207000202070000000000000000000000000000000000000000000000000000000000020201f201ec0082020207000202070002020700020207000000020207000000000000000000000000000000000000000000020206000202060002020600020206000202060000000000000000000000000000000000020206000202060002020600000000000000000000000000000000000000000000000000000003be00
    (by decide) ⟨98, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b69
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨193,1,false⟩],211,3⟩ :=
  MK (.nil)
    26 442 0x03b5020000020203b404020000020201ee01e90082020203a602a8008200000000000000000202039402a00082020202d8028f0082020202d0028c0082020202cf028c00820000020202cd04010000020200800202080002020080020208000202008002020800020200800202080002ad020000020202ac04020000020200800202080002020080020208000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202fd029d0082020202e402960082020202b402860082020202ae02840082020202ad028300820202008002020800020200800202080002020080020208000202008002020800029702000002020296040200000202008002020800000000000000000000000000000000000000000000000000000000000000020202a302810082020207000202029a01ff0082020207000202028c01fd0082020207000202028201fa008202020700020202a8029000820202029902890082000000000202070002020700020207000202070000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b700
    (by decide) ⟨105, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b70
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨181,1,false⟩],211,3⟩ :=
  MK (.nil)
    34 600 0x04810200000202048004020000020201fd01f10082020203ed02b700820000000000000000020203d502af008202020385029c0082020202fc02990082020202fb0299008202f9020000020202f804020000020200800202080002020080020208000202008002020800020200800202080002cf020000020202ce04020000020200800202080002020080020208000202008002020800020200800202080002a3020000020202a2040200000202020200000000000000000202029b0401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020201f001ea0082020203b602ab0082000000000202039502a30082020202d902920082020202d102900082020202d0028f0082020200800202080002020080020208000202008002020800020200800202080002b5020000020202b4040200000202008002020800020200800202080002020080020208000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202c3028c008202020700020202b8028b008202020700020202a702880082020207000202029b0285008202020700020202c9029d0082020202b70296008202020292028600820202028d028400820202028c028300820202008002020800000000000000000000000000000002020700020207000202070002020700000000000202070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d500
    (by decide) ⟨105, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b71
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨181,1,false⟩],191,3⟩ :=
  MK (.cons (b70 hc1 hc2 hc3 hc4) (.nil))
    43 413 0x020205b302ae0082020207000202029301e900820202020200000202069b04010000000002020595040100000202029501fc0082020204f502ce0082000000000000000000000000000000000000000002020202020205b602c400820000000000000202058902af0082020204f002ac0082020204ee02ac00820202008002020800020200800202080002020900000003fd020000020203fc040281020100020201fe0404000003c3020000020203c20401e302030000020200800202080002020080020208000202008002020800020200800202080000000202038704010000020200800202080002020080020208000202008002020800020200800202080002cd020000020202cc040200000000020202c304010000020200800202080002020900000000000000020202bb040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204b702a7008202020700020203dc02a5008202020700000000000000000000000000039a00
    (by decide) ⟨95, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b72
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],173,4⟩ :=
  MK (.cons (b68 hc1 hc2 hc3 hc4) (.cons (b69 hc1 hc2 hc3 hc4) (.cons (b71 hc1 hc2 hc3 hc4) (.nil))))
    39 633 0x02020fdc02cd0082020206000202099e02ca008202020600020206ca02bb008202020600020205e702b80082020206000202059a02b3008202020600020204a002b1008202020600020203a502a4008202020600020202f1029a008202020600020202e20296008202020600020202d40295008202020600020202c10292008202020600020202b3028e008202020600020202a1028d0082020206000202028d02870082020206000202060002020600020206000202060002020600020206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020207c102bf0082020205d302b100820202058902af0082020204cd02aa0082020203ec02a8008202020385029c0082020202d802920082020202cb028f0082020202bf028e0082020202ae028b0082020202a1028700820202029202860082000000000000000000000000000000000000000000000000000000000000000000000000000002020600000002020490029f008202020600020203e8029b008202020600020203a30299008202020600020202d6028e008202020600020202b30285008202020600020202a902830082020206000202029f02810082020206000202029101ff0082020206000202028701fc0082020206000202060002020600020206000202060002020600020206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203db02990082020207000202039a029700820202070000000000000000000000000000000000000000000000000004f600
    (by decide) ⟨86, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b73
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨163,1,false⟩],223,3⟩ :=
  MK (.nil)
    35 552 0x020201e501e500820202028a01f70082020204d402c900820000000000000202049a02c00082020203b402ab0082020203a902a80082020203a602a80082020200800202080002020080020208000202008002020800020200800202080002020900000002fb020000020202fa04020000020200800202080002020080020208000202008002020800020200800202080002c3020000020202c20402000002bb020000020202ba040200000202008002020800020202020000000000000000020202b3040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202039202a40082020207000202038102a3008202020700020202e7029f008202020700020202d6029b0082020207000202039b02b80082020202ff02b00082020202c8029d0082020202c2029a0082020202c0029a008202020080020208000202008002020800020200800202080002020080020208000000020202a30401000000000202029d040100000000000000000000000000000000000000000000000000000000000000000000020202a802930082020207000202029902900082020207000202070002020700020202b302a30082020202a2029c008200000000020202a702a000820000000002020700000002020700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a500
    (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b74
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,false⟩,⟨163,1,false⟩,⟨193,1,false⟩],195,2⟩ :=
  MK (.nil)
    45 408 0x020208af02cd0082020207f202ca0082020207e702ca00820202008002020800020200800202080002020202000000000000000005df020000020205de0403dafacdd0bdde8517e5d0feaedeab0186a2ccc4eec702adbcbe86fb0efa97c101e2e101c10903010a030100020202ef0404000002020202090000000000020204eb0402b7020100020202b50403000002020080020208000202008002020800020200800202080002020080020208000000020204810402810201000202028004030000020200800202080002020080020208000202008002020800020200800202080000000202039f0401000003930200000202039204020000020200800202080003870200000202038604020000020200800202080002020900000002e1020000020202e00402000002020080020208000000020202d904010000020200800202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039500
    (by decide) ⟨97, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b75
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨163,1,false⟩],193,3⟩ :=
  MK (.cons (b73 hc1 hc2 hc3 hc4) (.cons (b74 hc1 hc2 hc3 hc4) (.nil)))
    41 490 0x0202029d01f6008202020202000002020bff040681020100020205ff040300000000020208d104010000020202b402890082020207f802f400820000000000000000000000000000000000000000020202020000020209af0401000000000202079704010000020206d902e80082000000000000000000000000000000000000020206e002c40082020207000202059e02c2008202020700020201f601eb00820000020205e7040100000202029901fd0082020205be02d80082000000000000000000000202058f02cd0082020203fd02b70082020203ef02b40082020203ec02b30082020200000202090000000000000003e7020000020203e60401fb020100020201f304040000020200800202080002020080020208000202008002020800020200800202080002020900020209000000000003a3020000020203a204020000020200800202080002020080020208000202008002020800020200800202080002020900000000000000020202df0401000002d7020000020202d60402000002020080020208000000020202cd0401000002020080020208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e700
    (by decide) ⟨96, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b76
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨163,1,true⟩,⟨181,1,true⟩],223,2⟩ :=
  MK (.nil)
    42 410 0x020200000000000000000202069104038d0201000202038804030000020200800202080002020080020208000202008002020800020200800202080004ef020000020204ee0403f58587d4ceb2c521b3c4e3c0faeb50b783b4dfc75ca0e9f9d519b7a7a126bd9759a95108030100020202b704040000020200800202080002020080020208000202008002020800020200800202080000000000000003e5020000020203e40402000002020900000003d3020000020203d204020000020200800202080003c3020000020203c20402000002020080020208000ad8a8e2cfbaf30d87f6b4a5ed06efd38efb0fbeeabb4488ad199901e1190800000202090000000000020203910401000002020080020208000000020203870401000002020080020208000000000002ef020000020202ee0402000002020202090000000000020202e7040100000202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039700
    (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b77
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨163,1,false⟩],173,3⟩ :=
  MK (.cons (b75 hc1 hc2 hc3 hc4) (.cons (b76 hc1 hc2 hc3 hc4) (.nil)))
    22 410 0x020219a202ee008202020700020218f302e20082020207000202029f01fe0082020200000202199d040cd302010002020cce040300000def02000002020dee04018cd1fe9bcad0bcd302d3e6d0dc87ca930db5a9a6c796f51caaaed2cbef38c5ebc58b328ac1e912b2b50f8f25030a030100020206f704040000020202c80292008202020c95038d0082000000000000000000000000000000000000000002026095044abd02010002024ab70403000002020202000002020fef0407fb020100020207f7040300000abd02000002020abc0402000002020202020208aa02ff00820000000000000000000000000000000000000000000000000202128202e2008202020ffb02de008202020fde02de008202020080020208000202008000000dbb02000002020dba0406df020100020206dd040400000202008002020800020200800202080002020080000007d5020000020207d40403eb020100020203ea0404000000000000000000000000000000000000000000000000000000000000020209a502cd008202020700000000000000000000000000039700
    (by decide) ⟨86, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b78
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨157,1,false⟩],223,3⟩ :=
  MK (.nil)
    35 615 0x020201ee01e900820202029401fb0082020205b402d60082000000000000020204e702cc0082020203e502b60082020203d902b30082020203d402b20082020200800202080002020080020208000202008002020800020200800202080000000202039f04010000020200800202080002020080020208000202008002020800020200800202080002020202090000000000020202dd040100000000020202d3040100000202008002020800020202020000000000000000020202cb04010000020200800202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203bc02af008202020700020203a702ad0082020207000202038802a9008202020700020202f302a5008202020700020203c702c40082020203a402bb0082020202e302a60082020202dd02a40082020202da02a30082020200800202080002020080020208000202008002020800020200800202080002020900000002b9020000020202b8040200000000020202b104010000020200800202080002ab020000020202aa040200000000000000000000000000000000000000000000000000000000000000000000000000000000020202bd029c008202020700020202ac02990082020207000202029d029500820202070002020700020202ca02ae0082020202b802a6008200000000020202bd02aa0082020202ab02a200820000000002020700000002020700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e400
    (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b79
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨157,1,false⟩],197,3⟩ :=
  MK (.cons (b78 hc1 hc2 hc3 hc4) (.nil))
    44 416 0x020208ba02d10082020207000202069a02ce0082020207000202028001f0008200000202078304010000020202a402820082020206c802e60082000000000000000000000202068402db0082020204c202c20082020204b102c00082020204ab02bf00820000020204a504029502010002020292040300000202008002020800020200800202080002020080020208000202008002020800020209000000000003d1020000020203d00402000002020080020208000202008002020800020200800202080002020080020208002fd0ebe3efd1f356e58bb9c487049cb0f9bb8103f3aaf0b501e5ffbf029de907e71b03010a00000202090000000000020202ff040100000000000000000000020202f30401000002020080020208000000020202e904010000020200800202080002c9020000020202c8040200000202008002020800020200800202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039d00
    (by decide) ⟨98, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b80
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨157,1,true⟩,⟨193,1,true⟩],195,2⟩ :=
  MK (.nil)
    49 404 0x020200800202080002020080020208000202000000000000020206f50403bb020100020203ba04030000020200000202000000000000000000000000020205d30402ef020100020202e9040300000202008002020800020200800202080002020080020208000202008002020800020209000000000004c7020000020204c60402a5020100020202a30404000002020080020208000202008002020800020200800202080002020080020208000202090000000000000003cd020000020203cc0402000003bd020000020203bc04020000020200800202080002020900000000000000020203ad0401000002020080020208000381020000020203800402000002020080020208000202008002020800020200800202080002020900000002e1020000020202e00402000002020900000000000000020202d904010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039100
    (by decide) ⟨97, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b81
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨157,1,true⟩,⟨181,1,true⟩],223,2⟩ :=
  MK (.nil)
    47 444 0x020200000202020200000000000000000000000007c1020000020207c00403e7020100020203e004040000020200800202080002020080020208000202008002020800020200800202080002020000020200000000000000000000020205d70402ef020100020202eb04030000020200800202080002020080020208000202008002020800020200800202080002020000000004a3020000020204a2040295020300000202020200000000000000000202048b04010000020200800202080003d3a0dd8cf6ffd103ad8e8ae9ca8702b98af9e4bf01a3d588a30192e4d334df4b030800000202090000000000020203f704010000020200800202080002020900000003bb020000020203ba04020000020200800202080002020080020208000202008002020800020209000000039102000002020390040200000389020000020203880402000002020080020208000202008002020800020200800202080002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b900
    (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b82
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨157,1,false⟩],181,3⟩ :=
  MK (.cons (b79 hc1 hc2 hc3 hc4) (.cons (b80 hc1 hc2 hc3 hc4) (.cons (b81 hc1 hc2 hc3 hc4) (.nil))))
    19 539 0x020202960283008265eb020000020265ea0432f9020100020232f5040400000000020217d1040bf302010002020be804030000020202d5029700820202138b03a00082000000000000000000000000000000001e9102000002021e90040f8b02010002020f8804040000000002020f9d0407d1020100020207ce04030000020202020202020209cf039100820000000000000000000000000000000000000000020226fa02f1008202021bd002ed0082020217fb02ed008202020080020208000000020216bb040b9f02010002020b9d040300000202008002020800020200800202080002020080000009f7020000020209f6040581020100020204fb040400000000000000000000000000000000000000000000000000000000000002020cec02da0082020207000202029801fb00820202020212d7020000020212d60409b1020100020209ab04040000000002020bcf04018bbee891a7c9e0e107effe86fafb92a1019fcddd8c99af4dfdf5d69162f3a9a9029690fd7a9103950f010a030100020205e704030000020202c0028e008202020ab4038500820000000000000000000000000000000000000000020202020d8102000002020d80040200000993020000020209920402000002020202020207bc02f70082000000000000000000000000000000000000000002020b9302db008202020aae02d8008202020a9702d700820000000000000000000000000000000000000000049800
    (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b83
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨157,1,true⟩,⟨163,1,true⟩],271,2⟩ :=
  MK (.nil)
    44 419 0x0202020200000000000006b1020000020206b0040399020100020203980404000002020202000000000000000005ff020000020205fe040491aab1bfdb9cb7049cbf90f8b3a5179db19098b303aaa0ccd301958abb4bcb4b0308030100020202ff040400000202008002020800020200000000000005d5020000020205d40402ef020100020202ea0404000002020080020208000000000000000000020204db0401000002020080020208000202008002020800020200800202080004910200000202049004020000048302000002020482040200000202008002020800020200800202080002020080020208000202008002020800020202020000000000000000020203c90401000002020900000003c1020000020203c00402000002020080020208000202008002020800020200800202080002020900000003a3020000020203a2040200000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000
    (by decide) ⟨135, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b84
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],157,4⟩ :=
  MK (.cons (b72 hc1 hc2 hc3 hc4) (.cons (b77 hc1 hc2 hc3 hc4) (.cons (b82 hc1 hc2 hc3 hc4) (.cons (b83 hc1 hc2 hc3 hc4) (.nil)))))
    46 665 0x0202028b02910082020202e702a600820202688403dc00820000000000000202020202020000020220c50410a3020100020210a204030000020213a703c90082000000000000000000000000000002022aaa039f008202021be2039b008202021adf039b0082000002022b910415cf020100020215c8040300000202008000000000020211fb0408ff020100020208fd040300000202008002020800020200800202080002020080020208000202008002020800020200800000000002020a9504058d0201000202058a0403000002020080020208000202008002020800020200800202080002020080020208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021b82038e00820202070002021a9d02ff008202020700020218c002f10082020207000000000000000000000000000000000002021b8e02fd00820202070000000000000002021ba102e500820202060002021a8702d900820202060002020ca102d5008202020600020207fd02c5008202020600020206ef02c30082020206000202068502bd008202020600020204e602bb008202020600020203ce02ad0082020206000202039002a2008202020600020202fe029f008202020600020202ee029d008202020600020202d8029a008202020600020202c80296008202020600020202b402950082020206000202029d028f0082020206000202028f028b0082020206000202060002020600020206000202060002020600020206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059600
    (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b85
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨151,1,false⟩],239,3⟩ :=
  MK (.nil)
    27 409 0x0202039a02b00082020207000202048202d20082020203d602c800820202038602b20082020202ff02b00082020202fb02ae008202020080020208000202008002020800020200800202080002020080020208000000020202d3040100000000000002cb020000020202ca04020000020200800202080002c3020000020202c2040200000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202d902a7008202020700020202c502a3008202020700020202b3029f008202020700020202a9029c008202020700020202e802b90082020202d202b10082020202a7029e0082020202a2029c0082020202a0029b008200000202029f040100000202008002020800000000000000000000000000000000000000020202d802b60082020202c402ad00820202029c029b008200000000000002020700020202c002b2008200000000020207000000020207000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨119, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b86
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨151,1,false⟩,⟨211,1,false⟩],213,2⟩ :=
  MK (.nil)
    42 405 0x0202028a01f40082098b0200000202098a04020000020202b002870082020208a902f70082000000000000000000000000020207bf04010000020206fb02ea008200000000020205a402d000820202058e02cd00820202058502cc0082020209000202000000000000000004fd020000020204fc0402cb020100020202be04040000020200800202080002020080020208000202008002020800020200800202080000000202048d040287020100020202860403000002020080020208000202008002020800020200800202080002020080020208000000020203a70401000002020202090000000000020203990401000002020080020208000202020200000000000000000202038d04010000020200800202080002020900000002e7020000020202e604020000020200800202080002df020000020202de04020000020200800202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨106, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b87
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨151,1,false⟩],197,3⟩ :=
  MK (.cons (b85 hc1 hc2 hc3 hc4) (.cons (b86 hc1 hc2 hc3 hc4) (.nil)))
    44 404 0x02020bcf02e0008202020700020207e002dd008202020700020201f701ee00820202029f02800082020206c602e60082000000000000020205d702db0082020204a802c200820202049902c000820202049302be008202020080020208000202008002020800020200800202080002020080020208000202020200000000020209000000000000000000020203cf04010000020200800202080002020080020208000202008002020800020200800202080002020900000002ff020000020202fe040200000000000000000000020202f30401000002020080020208000000020202e904010000020200800202080002c9020000020202c804020000020200800202080002c3020000020202c2040200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020203f402bb008202020700020203d902b9008202020700020203b302b5008202020700000000000000000000000000000000000000000000000000039100
    (by decide) ⟨98, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b88
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨151,1,true⟩,⟨193,1,true⟩],211,2⟩ :=
  MK (.nil)
    47 445 0x0202008000000000020208f30403c7fab0dacf96a707e2cdef83faf306c5eaec88ad14ef94dfb1079a83f116b39d299b01e10f050a030100020204b90403000002020000000006f5020000020206f40403bb020100020203ba0404000002020080020208000202008002020800020200800202080002020080020208000202000005ab020000020205aa0402db020100020202d504040000020200800202080002020080020208000202008002020800020200800202080002020900020200000000000004890200000202048804020000020202020900020209000000000000000000020203f30401000002020080020208000000020203e10401000002020080020208000000020203a9040100000202008002020800039f0200000202039e0402000002020080020208000383020000020203820402000002020900000002fb020000020202fa04020000020200800202080002020080020208000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ba00
    (by decide) ⟨105, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b89
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨151,1,true⟩,⟨181,1,true⟩],223,2⟩ :=
  MK (.nil)
    51 429 0x02020080000009f3020000020209f2040581020100020204f904040000020200800202080002020080020208000202008002020800020200800202080006fb020000020206fa0403c1020100020203bd04040000020200800202080002020080020208000202008002020800020200800202080004f9020000020204f80402bd020100020202bc0404000000000000000004db020000020204da0402b3020100020202ad04040000020200800202080002020000000004c1020000020204c00402a5020100020202a004040000020200800202080002020900000000000000020203f104010000020200800202080003e3020000020203e20402000002020080020208000000020203bd040100000000020203b304010000020200800202080002020080020208000202008002020800020200800202080000000202038904010000000002020383040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa00
    (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b90
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨151,1,false⟩],181,3⟩ :=
  MK (.cons (b87 hc1 hc2 hc3 hc4) (.cons (b88 hc1 hc2 hc3 hc4) (.cons (b89 hc1 hc2 hc3 hc4) (.nil))))
    21 490 0x020202940288008262df020000020262de0431b3020100020231af04040000020202e2029c0082020231c103b70082000000000000000000000000010002025ef904010000000002021ded040ef902010002020ef604030000020202020202020202020d9003a600820000000000000000000000000000000000000000000002022baa0383008202021dc702ff0082020218f502fe008202020080020208000000020251830428c5020100020228c10403000002020080020208000202008002020800020200800000000002020ec90407a9020100020207a40403000000000000000000000000000000000000000000000000000000000000020215f202ea0082020207000202029b01ff00822ee702000002022ee60417b7020100020217b30404000012c9020000020212c80409a9020100020209a404040000020202cc0293008202020fd20399008200000000000000000000000000000000020202020000020216ad040b9902010002020b9604030000000002020cf904010000020202020202020208d4038a0082000000000000000000000000000000000000000000000000020211b102eb008202020fd302e8008202020f9202e60082020200800202080002020080020208000000000000000000000000000000000000000000000000000000000003e700
    (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b91
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨151,1,true⟩,⟨163,1,true⟩],277,2⟩ :=
  MK (.nil)
    49 421 0x0202000000000000020207b50403df020100020203da0403000002020080020208000202000000000000020206f50403bb020100020203ba0403000002020080020208000000020205c70402e7020100020202e30403000002020080020208000202000000000000020205a90402db020100020202d40403000002020080020208000000020204e104010000020209000000000004cf020000020204ce040200000202008002020800020200800202080002020080020208000202008002020800048502000002020484040200000000020203f90401000002020080020208000202008002020800020200800202080003e7919a86efad831ee8ff9efa9352edc499f111caba8108e7af0f8f0f090800000202090000000000020203d30401000002020080020208000202008002020800020200800202080002020900000003b7020000020203b604020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a200
    (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b92
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨151,1,true⟩,⟨157,1,true⟩],307,2⟩ :=
  MK (.nil)
    47 411 0x020200000202020200000000000000000000020206d50403af020100020203aa0403000002020080020208000202008002020800020200800202080005c7020000020205c60402e7020100020202e30404000005ad020000020205ac0402db020100020202d604040000020200800202080002020080020208000202008002020800020200800202080004c5e093f6a5a0fd03a08f918ef9890cd18c93a58911fcf9998b57f5db6fef01e1510800000202090000000000020204cb0401000004bd020000020204bc04020000020200800202080002020080020208000202008002020800048d0200000202048c04020000020200800202080002020080020208000202008002020800020202020000000000000000020203e704010000020200800202080003d9020000020203d804020000020200800202080002020080020208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨153, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b93
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨151,1,false⟩],157,3⟩ :=
  MK (.cons (b90 hc1 hc2 hc3 hc4) (.cons (b91 hc1 hc2 hc3 hc4) (.cons (b92 hc1 hc2 hc3 hc4) (.nil))))
    38 757 0x020201fc029b0082020202d602b10082020263e3049b0082000000000000020202024d8b0481008200000000020229b003ce008202021cdc03c8008202021bcf03c800820202008002020800020200800202080002020080020208000202008002020800000002021bc1040df102010002020de00403000002020080020208000202008002020800020200800202080002020080020208000202008000000ac502000002020ac40405a5020100020205a20404000002020202020200000000000000000000000009c3020000020209c20404e5020100020204e1040400000202008002020800020202020000020200000000000000000000000008db020000020208da0403b593a4a2d9aba942c289b582b9e301f8c2b5dbd6e503e3cce5afd50b88dca8df08cfd9bd07eee717b567010a030100020204ad0404000002020080020208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202028602960082020202db02ac0082020264cb03fb0082000000000000020202021fe203e40082000000000000020229d203b6008202021cb303b1008202021aa803b100822ac902000002022ac80415a9020100020215a40404000002020080020208000202008002020800020200800202080002020080020208000202008000000f8f02000002020f8e0403b19d81f5cc869d0df5f3c080d6db0cae88ae8ec703d6e691a9079ff1d907eee709b52d1b050a030100020207c704040000020200800202080002020080020208000202008002020800020200800202080002020202000002020000000000000000000008830200000202088204048902010002020481040400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021abf03a3008202020700020218d803920082020207000202199b038300820202070000000000000000000000000000000000000005f200
    (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b94
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨137,1,false⟩],167,3⟩ :=
  MK (.nil)
    55 409 0x02021df603ea00820202060002021f8f03d300820202060002021fb603bf00820202060002021f8903b900820202060002021f8f039e00820202060002021ee6039a00820202060002021e960391008202020600020219ab038d0082020206000202099d02f8008202020600020206d002e70082020206000202068402e2008202020600020205c602df008202020600020204f502db008202020600020204c102d50082020206000202048602d3008202020600020203c902c9008202020600020203a602c40082020206000202038902c0008202020600020202f902bc008202020600020202ea02ba008202020600020202da02b6008202020600020202d102b4008202020600020202c102b300820202060002020600020206000202060002020600020206000202060002020600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨83, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b95
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],137,4⟩ :=
  MK (.cons (b84 hc1 hc2 hc3 hc4) (.cons (b93 hc1 hc2 hc3 hc4) (.cons (b94 hc1 hc2 hc3 hc4) (.nil))))
    52 413 0x02021a8005b600820202060002021bb504d300820202060002021cac04c400820202060002021dbd049d00820202060002021df803fd00820202060000000000000000000000000000000000000002021bf404c1008202021cdb04b3008202021dc1048e008202021de403ef008202021ec303de008202021ee003c7008202021ec303b4008202021e9803af008202021e9e0395008202021df50391008202021f8a03890082020212ee038500820202089a02f100820202068a02e00082020205c902db00820202059402d90082020204cd02d50082020204a002ce0082020203eb02cd0082020203b402c400820202039402bf0082020202f902ba0082020202ea02b60082020202dd02b50082020202cd02b10082020202c502af0082020202b702ae00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020206000202020206000000000000000000000000000000039a00
    (by decide) ⟨68, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b96
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨131,1,false⟩],173,3⟩ :=
  MK (.nil)
    56 415 0x02021eed03fb00820202060002021fe603e300820202060002021fdb03dc0082020206000202209a03bd00820202060002021ff003b800820202060002021f9d03ae00820202060002021ef503aa00820202060002020fa90391008202020600020209a302fe0082020206000202089202f8008202020600020207a502f50082020206000202069d02f0008202020600020205cc02e9008202020600020204f302e70082020206000202049c02dd008202020600020203ec02d7008202020600020203c502d2008202020600020203af02cd0082020206000202039c02cc0082020206000202038702c7008202020600020202fc02c5008202020600020202e802c3008202020600020202c802bd00820202060002020600020206000202060002020600020206000202060002020600020206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00
    (by decide) ⟨86, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b97
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],277,3⟩ :=
  MK (.nil)
    28 499 0x020204d902ff00820202049d02f20082020203b602d70082020203b002d50082020203a702d20082020200800202080002020900000000000000020203a104010000020200800202080002f7020000020202f60402000002020080020208000000000000000000020202ed0401000002020080020208000000020202d70401000000000000000000000000000000000000000000000000000000000000000000000000000000000202039a02cf0082020207000202049202fa0082020203e302ed00820202038f02d200820202038a02d100820202038302ce008202020080020208000000020202eb0401000002020080020208000000020202e304010000020200800202080000000000000000000000000000000000000000000000000000000000020202de02c7008202020700020203a802e700820202038a02dc0082020202d002c30082020202cc02c20082020202c702bf0082020200800202080002c5020000020202c40402000000000000000000000000000000000000020202c002bd0082020207000202039302e30082020202f702d8008200000000000002020700020202e002d900820000000000000202070002020700020207000202070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f000
    (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b98
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],241,3⟩ :=
  MK (.cons (b97 hc1 hc2 hc3 hc4) (.nil))
    46 789 0x0202029e028d008202020b8d03ab00820000020208e8039b0082020205f502fa0082020205e302f70082020205cc02f40082020200800202080002020080020208000202008002020800020200800202080002020900000004cb020000020204ca0404d1b7b8efdcd4991c978e938ed5c7029ec4b498dff76bdee1a0b372c2addd49bcd32ad50f05030a030100020202a504040000020209000000000004b1020000020204b004029902030000020200800202080000000202049904010000020200800202080003d5020000020203d404020000020200800202080003c7020000020203c6040200000202008002020800020202020000000000000000020203a504010000039d0200000202039c0402000002020080020208000202008002020800020200800202080002020080020208000000020202f70401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020204dc02e9008202020700020204a002e3008202020700020203f102de008202020700020203d702d80082020207000202058c03850082020204c702f80082020203d102dc0082020203ca02da0082020203c002d700820000020203bd04010000020200800202080003f8a0f0c4cc96cb0e889de6d990fb058d97f59ab501da87a5f76fd5db67e701e125080000020209000000000000000000020203af04010000020200800202080000000202038104010000020200800202080002f9020000020202f804020000020200800202080008979bdeaa95b1f5358be9aca3cac17eecdda5a3ed04d9ae8fcd9723b0c2e903becd25050800000202090000000000020202e1040100000181def2b6ae94b3048ab2909ce5ad04df9897d2a5028bf8f48501abd3ff04878301872b0800000202090000000000020202db040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069200
    (by decide) ⟨120, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b99
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩,⟨223,1,true⟩],241,2⟩ :=
  MK (.nil)
    49 422 0x0202008000000000020208c30404a3020100020204a1040300000202008002020800020200800202080002020080020208000202008002020800020200000000000005d9020000020205d80402ef020100020202ec04040000020200000000000005b1020000020205b00402db020100020202d8040400000202008002020800058f0200000202058e0402cb020100020202c7040400000202008002020800020209000000000004ab020000020204aa04020000020200800202080000000202049704010000020200800202080002020900000003eb020000020203ea0402000002020900000000000000020203dd04010000020200800202080002020080020208000202008002020800020200800202080003ad020000020203ac040200000000000003a5020000020203a40402000002020080020208000202008002020800020200800202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300
    (by decide) ⟨120, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b100
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩,⟨211,1,true⟩],257,2⟩ :=
  MK (.nil)
    51 408 0x0202008002020800020200800202080002020080020208000000020206fd0403c1020100020203be040300000202000000000000020206c10403a3020100020203a0040300000202008002020800020200000000000006910200000202069004038d020100020203880404000002020080020208000202000000000000020205850402cb020100020202c204030000020200800202080004ed020000020204ec040200000202008002020800020209000000000004b1020000020204b00402000000000202049f04010000020200800202080002020080020208000202008002020800020200800202080003e1020000020203e00402000003d7020000020203d6040200000202008002020800020200800202080002020080020208000000020203b5040100000202008002020800020200800202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039500
    (by decide) ⟨128, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b101
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],211,3⟩ :=
  MK (.cons (b98 hc1 hc2 hc3 hc4) (.cons (b99 hc1 hc2 hc3 hc4) (.cons (b100 hc1 hc2 hc3 hc4) (.nil))))
    22 425 0x020201fb028a0082020202c7029f00820202439803e9008200000000000002023a9b02000002023a9a041d8f02010002021d8d0404000002021a9203d4008200000000000000000202219103a9008202021d9903a60082020212d503a2008217df020000020217de040bf302010002020bef040400000202008002020800020200800202080002020080020208000202008002020800020200800000000002020be50405f5020100020205f2040300000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000020201fe02830082020202cd02970082020260b603cc00820000000000000202020202020202168d03ba00820000000000000000000002020de00393008202020d820390008202020c96038d0082020200800202080002020080020208000202008002020800020200800202080000000000000000000000000000000000000000000000000002020aa50387008202020700020208fa0384008202020700020207b402fe008202020700020206c302f7008202020700000000000000000000000000000000000000000003a600
    (by decide) ⟨105, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b102
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩,⟨193,1,true⟩],307,2⟩ :=
  MK (.nil)
    49 417 0x02020000000000000785020000020207840403c9020100020203c204040000020200800202080002020000020200000000000006d5020000020206d40403af020100020203aa0404000002020080020208000202000005e7020000020205e60402f5020100020202f30404000005cb020000020205ca0402e7020100020202e50404000002020080020208000202008002020800020200800202080002020080020208000000020204e104010000020200000000020204d1040100000202008002020800020200800202080002020080020208000202020200000000000000000202049d0401000002020080020208000202008002020800020200800202080002020900000003f7020000020203f60402000002020080020208000000000003e7020000020203e604020000020200800202080002020080020208000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e00
    (by decide) ⟨153, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b103
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩,⟨181,1,true⟩],331,2⟩ :=
  MK (.nil)
    56 426 0x02020000000000000000020207e30403f3020100020203f10403000002020000000007b1020000020207b00403df020100020203d804040000020200800202080002020080020208000202008002020800020200800202080002020000000002020681040385020100020203800403000005e9020000020205e8040200000202008002020800020200800202080002020080020208000599020000020205980402000002020080020208000202008002020800020200800202080002020000000004df020000020204de0402000002020080020208000000020204c7040100000202008002020800020200800202080002020080020208000000020204a1040100000202008002020800049902000002020498040200000202008002020800020200800202080002020900000000000000020203fb04010000020200800202080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a700
    (by decide) ⟨165, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b104
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],181,3⟩ :=
  MK (.cons (b101 hc1 hc2 hc3 hc4) (.cons (b102 hc1 hc2 hc3 hc4) (.cons (b103 hc1 hc2 hc3 hc4) (.nil))))
    39 701 0x020202b702b6008202025a9504dc008200000000020251a504bc0082020226d803fd008202021fb003f90082020216c503f500820202008002020800020200800202080002020080020208000202008002020800000002021789040bc902010002020bc4040300000000020212d70409b1020100020209ab0403000002020080020208000fe702000002020fe60407f5020100020207f3040400000202008002020800020202020000020200000000000000000000000002020a9304058d02010002020589040300000202008002020800020200000000000009b3020000020209b2040481e7a5b9c893c91c968cd3c8968f0ec7bf8cafaf04e3b9e1b1099ecc971cb99b278302cd1b050a030100020204d9040400000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020215a103d3008202020700020202c402ac008202025ddb04a4008200000000020254f7048900820202278203d40082020220ba03d10082020215ad03cd0082020202020800020200800202080002020080020208002389020000020223880411cb020100020211c40404000002020080020208000202008002020800020200800202080002020080020208000202008000000bbf02000002020bbe0405e3020100020205df040400000202008000000aa502000002020aa4040593020100020205920404000002020080020208000202000002020000000000000000000009ad020000020209ac0404d7020100020204d6040400000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202158503c2008202020700020214fe03bd0082020207000000000000000000000000000000000005ba00
    (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b105
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩,⟨163,1,true⟩],373,2⟩ :=
  MK (.nil)
    50 443 0x000002020acb0403e3fa89dccfa5c360e59bc5dcd4a701d593b5ef949b02e686eedec30bc083e0a9079ef8e10bc6bb08b325010a030100020205a50403000002020080020208000202008002020800020200800202080008d9020000020208d80404ad020100020204ac040400000202008002020800020200800202080002020080020208000000020207bf04058490bdc9efa0cf0ccea79fa392a936d7faecc89d53ccf4cb9f51f8aa830cddbf15dd5109050a030100020203df0403000002020080020208000787020000020207860403c9020100020203c3040400000202008002020800020200800202080002020080020208000000020206ad04010000020200800202080000000202069b04010000020200800202080002020080020208000000020205dd04010000020200800202080002020080020208000202008002020800020200800202080002020080020208000202059804ca0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b800
    (by decide) ⟨186, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b106
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩,⟨157,1,true⟩],397,2⟩ :=
  MK (.nil)
    43 423 0x0bdd02000002020bdc0405ef020100020205ee040400000202008002020800020200800202080002020080020208000000020209d30404e7b5b0f2ea82ad118f8fbbe4b4fb3ad6a3d8f6fb02a5fccbe9f75bfea4814295ab04fffb03d725050a030100020204e904030000020200800202080008f7020000020208f60404c9e2b4d9a5aecb4089e2f6bcd2cd66a4c3e885c3039292e7b9a351b7b7bf5289c15bff0691510f0a030100020204bb040400000202008002020800020200800202080002020080020208000000020207eb0403f7020100020203f504030000020200800202080007d1020000020207d00403eb020100020203e8040400000202008002020800020200800202080006f5020000020206f4040200000202008002020800020200800202080002020080020208000202008002020800020200800202080006930200000202069204020000020205ed04f4008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a400
    (by decide) ⟨198, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b107
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],157,3⟩ :=
  MK (.cons (b104 hc1 hc2 hc3 hc4) (.cons (b105 hc1 hc2 hc3 hc4) (.cons (b106 hc1 hc2 hc3 hc4) (.nil))))
    34 572 0x02024e8306a90082020248b905f20082020222d10587008202021c8b05810082020216dc04fd008202020080020208002f9302000002022f920417cb020100020217c9040400000000020223cf0411e9020100020211e704030000020200800202080002020080020208000202008002020800020200800202080010f9020000020210f80408bf020100020208bc040400000fbd02000002020fbc0407df020100020207de04040000020200800202080002020080020208000202008002020800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020252b305e4008202024c9c05b50082020223fb04da008202021d9504d40082020216dd04d000820000020208002fed02000002022fec0417fb020100020217f604040000020200800202080022d3020000020222d20411ad020100020211a904040000020200800202080013cd020000020213cc0409eb020100020209e6040400000000020211a30408d5020100020208d10403000002020080020208000202008002020800020200800202080002020080020208000ba102000002020ba00405d7020100020205d0040400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020216d704b7008202020700020217830498008202020700020216c103fd00820202070000000000000000000000000000000000000004b900
    (by decide) ⟨78, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b108
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩,⟨151,1,true⟩],373,2⟩ :=
  MK (.nil)
    51 408 0x000002021ee9040fb502010002020fb4040300000202008002020800020200800202080002020080020208000000020212e90409bd020100020209b404030000020200800202080002020080020208000202008002020800000002020dff04078b020100020206ff0403000002020080020208000cc302000002020cc20406a9020100020206a1040400000202008002020800020200800202080002020080020208000abf02000002020abe0405a10201000202059f040400000202008002020800000002020a8d0405870201000202058604030000020200800202080002020080020208000000020208f10404b9020100020204b8040300000202008002020800020200800202080002020080020208000202008002020800020200800202080007d5020000020207d4040200000202079a05aa008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039500
    (by decide) ⟨186, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b109
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩],353,4⟩ :=
  MK (.nil)
    30 455 0x020205ef03ee0082020205b903e600820202059103e10082020204f403dc0082020204db03d90082020204bb03d50082020204a303cf00820202048e03cd0082020203f203c70082020203e103c10082020203d203c00082020203c503bb0082020203bc03ba008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000202020204e603d5008202020200020202000202020202020202048503c400820202020002020200020202020202020203bc03b600820202020000000000000000000000000000000000000000000000000000000000000000000000020202020202020203f903bf008202020200020202020202020203b403b20082020202000000000000000000000000000000000000000000000000000000000000000202020203fb03be0082020203e803b90082020203d703b60082020203c103b20082020203b303ac0082000000000000000000000000000000000000000002020200020202000202020202020000000000000000020203aa03a7008200000000020202000000000000000000000000000000000000000000000000000000000000000000000003c400
    (by decide) ⟨176, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b110
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,true⟩],331,4⟩ :=
  MK (.cons (b109 hc1 hc2 hc3 hc4) (.nil))
    39 543 0x020209da049f008202020200020202000202020202020202020206a203fe00820202020002020200020205ee03f800820202020002020200020202020202020204e203e400820202020002020200020202020202020203ff03d40082020202000202020203e503cd008202020200020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202068103f700820202020002020200020205d103f100820202020002020200020202020202020204cf03de00820202020002020200020202020202020203f203ce0082020202000202020203d803c7008202020200020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202079103fe0082020206d303fa00820202068c03f40082020205d103ec0082020205a703e700820202058803e20082020204ed03df0082020204cc03da0082020204b203d400820202049c03d20082020203fe03cd0082020203ed03c60082020203dd03c50082020203cf03c00082020203c603bf0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202020002020000000000000000000000000000049c00
    (by decide) ⟨165, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b111
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,true⟩],313,4⟩ :=
  MK (.cons (b110 hc1 hc2 hc3 hc4) (.nil))
    48 497 0x020202020feb04c30082020202000202020002020cae04ba008202020200020202000202020202020202020207a3049500820202020002020200020206de048f00820202020002020200020202020202020205aa03f900820202020002020200020202020202020204b103e800820202020002020202049103e0008202020200020202020202020203d803d3008202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020ed304bc008202020bcf04b3008202020a8c04a60082020209bf04a40082020208d4049f0082020207de0498008202020781048f0082020206c1048900820202069304840082020205eb04800082020205bb03fb00820202059803f40082020204f903f10082020204d103eb0082020204b903e40082020204a503e300820202049103dd00820202048603db0082020203f803d80082020203ec03d60082020203dc03d200820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200000000000000000003ee00
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b112
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,true⟩],307,4⟩ :=
  MK (.cons (b111 hc1 hc2 hc3 hc4) (.nil))
    54 571 0x020202021ef504ed0082020202000202020002020202129004cd0082020202000202020002020ddb04c4008202020200020202000202020202020202020207dc049e008202020200020202000202078f049800820202020002020200020202020202020205c8048100820202020002020200020202020202020204c503ef0082020202000202020204a303e7008202020200020202020202020203e603d9008202020200020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021ec204e5008202021ba704de0082020210c304c6008202020ce304bd008202020afa04af008202020aa004ad0082020209a404a800820202089d04a10082020207b504980082020206ed04920082020206bb048c00820202068f04880082020205da04830082020205b403fc00820202059203f90082020204e703f30082020204ce03ec0082020204b703ea0082020204a303e400820202049703e200820202048803df0082020203fb03dc0082020203ea03d90082020203dc03d50082020203d603d300820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202020000000000000004b800
    (by decide) ⟨153, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b113
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,true⟩],283,4⟩ :=
  MK (.cons (b112 hc1 hc2 hc3 hc4) (.nil))
    61 679 0x020202021f9e05b600820202020002020200020202021ed105a700820202020002020200020202021dea05810082020202000202020002021ac204f600820202020002020200020202020202020202020acd04ca00820202020002020200020209bf04c200820202020002020200020202020202020206f604a900820202020002020200020202020202020205b4049400820202020002020200020202020584048a00820202020002020200020202020202020204b103fa0082020202000202020204a003f70082020202000202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021f88059a008202021f9c0591008202021f82058c008202021ed00584008202021ca904ea0082020212eb04df008202020f9004d0008202020de904cd008202020c8e04c8008202020ab104c000820202098f04b60082020208a404af0082020207db04a800820202079e04a40082020206d5049e0082020206a104970082020205f404930082020205bb048c00820202059b04850082020204ff04830082020204e503fc0082020204d603fb0082020204c403f60082020204b303f400820202049e03f000820202048e03eb00820202048603e90082020203fe03e80082020203ec03e60082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200000000000000000005a400
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b114
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,true⟩],277,4⟩ :=
  MK (.cons (b113 hc1 hc2 hc3 hc4) (.nil))
    67 751 0x020202021ea1069600820202020002020200020202021eec05c900820202020002020200020202021f8f05b900820202020002020200020202021ebd05910082020202000202020002021d89058600820202020002020200020202020202020202020bea04d70082020202000202020002020abb04cf00820202020002020200020202020202020207b604b400820202020002020200020202020202020205da049f008202020200020202000202020205a5049500820202020002020200020202020202020204ca04840082020202000202020204b7048100820202020002020202020203fb03f30082020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021eb80686008202021ed505e4008202021ef605bc008202021f8605b2008202021eed05ad008202021ebb05a4008202021e850586008202021cd404fb00820202158504eb0082020212cc04e8008202020fd104e2008202020cee04d9008202020afd04ce0082020209e504c700820202098104c00082020208ad04bb0082020207ce04b500820202078a04ac0082020206d104a900820202068b04a10082020205e304990082020205c004970082020205a1048f00820202058e048e0082020204f9048a0082020204e504870082020204cc04830082020204b903fe0082020204b003fb0082020204a703fa00820202049203f80082020203fb03f100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000202020000000000000005ec00
    (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b115
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨263,1,true⟩],283,3⟩ :=
  MK (.nil)
    67 411 0x02021dad06d7008202021df006ad008202021eb905fd008202021eb005f1008202021ed505eb008202021ea405e0008202021ed205be008202021ecf05b1008202021dc8059d008202021d880599008202021ca005920082020215b505880082020210d404fc008202020e8904f3008202020cc004eb008202020ba404e60082020209fb04de00820202098904d50082020208ae04d00082020207c004c800820202078404be0082020206d104bc0082020206a404b300820202068a04b20082020205ec04ad0082020205d004aa0082020205ae04a5008202020594049f008202020588049c0082020204fd049b0082020204e104980082020204c204910082020204b1048c0082020204a2048a008202020494048500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b116
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],263,4⟩ :=
  MK (.cons (b114 hc1 hc2 hc3 hc4) (.cons (b115 hc1 hc2 hc3 hc4) (.nil)))
    73 457 0x02021cc0079f008202021cd40794008202021d9606f3008202021db606e0008200000000000000000000000000000202020002020200020202021de606ca00820202020002020200020202021e8206b000820202020002020200020202021eeb05dd00820202020002020200020202021ef605cd00820202020002020200020202021ea005a30082020202000202020002021ddb059700820202020002020200020202020202020202020db904e60082020202000202020002020bdb04de008202020200020202000202020202020202088404c1008202020200020202000202020202020202068804aa008202020200020202000202020205cc04a100820202020002020200020202020202020204e7048f0082020202000202020204d2048b008202020200020202020202049003fd00820202020002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c600
    (by decide) ⟨131, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b117
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨241,1,true⟩],283,3⟩ :=
  MK (.nil)
    75 407 0x02021bb907eb00820202020002020200020202021cdd06f100820202020002020200020202021cfb06da00820202020002020200020202021db8069e0082020202000202020002021d9a068e00820202020002020200020202020202020202021cc505ca0082020202000202020002021bd205bf0082020202000202020002020202020202020f94059900820202020002020200020202020202020209b204fb008202020200020202000202020208a804ee00820202020002020200020202020202020206d704d8008202020200020202000202020206b004d200820202020002020202020205b804c000820202020002020202020202020202020204b704aa00820202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b118
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨227,1,true⟩],347,3⟩ :=
  MK (.nil)
    67 411 0x02021cc406c5008202021caf06bf008202021c8606b4008202021ca006a5008202021cbc0692008202021ccb0684008202021cca05f8008202021bec05f0008202021aee05e5008202021a8705d70082020217af05d00082020211db05c4008202020fa605b6008202020dc505b3008202020c9405a6008202020bb405a4008202020acd059d0082020209f6059800820202099005910082020208c605890082020208a5058500820202088605830082020207bf04ff0082020206f504f50082020206cf04ee0082020206ad04eb00820202068e04e50082020205f704e20082020205d104dd0082020205b704d500820202059604d40082020204f304c90082020204df04c50082020204cd04c00082020204c004bd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨173, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b119
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],227,4⟩ :=
  MK (.cons (b116 hc1 hc2 hc3 hc4) (.cons (b117 hc1 hc2 hc3 hc4) (.cons (b118 hc1 hc2 hc3 hc4) (.nil))))
    40 426 0x02023702b1008202023d02ae008202024502ab008202024802a9008202025302a3008202025802a0008202025e029d00820202610299008202026302980082000000000000000000000000000000000000000000000000000000000000020210b60bf30082020211bc0be60082020212f10bd30082020212fd0bcd0082020215800baf00820202169a0b9e00820202178c0acf0082020217fe0a850082020218a109ef0082020218f509b2008202021993098e0082020219b308fe008202021a9508b3008202021b8a07e1008202021bb207cc008202021b9b07c3008202021ba907b1008202021bf406f9008202021c8506e4008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200020202020202020202020202020202021aae08c00082020202000202020002021b89089300820202020002020200020200000000000000000000000000000000000000000000000000000202020200000000000000000000000000000000000000000000000003a700
    (by decide) ⟨113, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b120
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,true⟩,⟨223,1,true⟩],313,3⟩ :=
  MK (.nil)
    77 411 0x02021ae907e900820202020002020200020202021bd607990082020202000202020002021bf4078300820202020002020200020202020202020202021c9106ab0082020202000202020002021c9d069d0082020202000202020002020202020202021ac305ec0082020202000202020002020202020202020fd705c600820202020002020200020202020cf205b600820202020002020200020202020202020209ad059a008202020200020202000202020208e1059400820202020002020200020202020202078b04fe00820202020002020202020202020202020205bb04e20082020202000202059404d7008202020200020204fe04d300820202020002020202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b121
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,true⟩,⟨211,1,true⟩],333,3⟩ :=
  MK (.nil)
    82 405 0x02021a8207f600820202020002020200020202020202020202021ace07880082020202000202020002021b8106f60082020202000202020002020202020202021aea06bb00820202020002020200020202020202020202020202169605f90082020202000202020002020202020202020db705d800820202020002020200020202020ca005d000820202020002020200020202020202099a05b600820202020002020202020202020202020206d10595008202020200020206990588008202020200020205f90584008202020200020202020202020205b004f40082020202000202059a04f000820202020002020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨166, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b122
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],197,4⟩ :=
  MK (.cons (b119 hc1 hc2 hc3 hc4) (.cons (b120 hc1 hc2 hc3 hc4) (.cons (b121 hc1 hc2 hc3 hc4) (.nil))))
    44 458 0x020241029800820202520290008202025f0288008202026302860082020264028500820202670283008202026c01ff008200000000000000000000000000000000000000000000000002020600020202020600020209970cc100820202020002020ac80cb300820202020002020202020202020ec00c840082020202000202020202020202020214ad0bac008202020200020215ba0b9d0082020202000202020215f70b8d0082020202000202020218a209a5008202020200020202000202020218db08fa008202020200020202000202020219f00893008202020200020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202128f0bda0082020202000202020202020202020217930ab10082020202000202189409ee0082020202000202020218ca09b400820202020002020200020202021ab308890082020202000202020002020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c700
    (by decide) ⟨98, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b123
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,true⟩,⟨193,1,true⟩],411,3⟩ :=
  MK (.nil)
    76 405 0x02020202189907ae008202020200020202000202020218d40792008202020200020202000202020202020202179406e2008202020200020202000202020216c806d800820202020002020200020202020202138e06b3008202020200020202000202020202020202020202020acc0686008202020200020209c105f3008202020200020208f805ee008202020200020202020202020207db05d9008202020200020207af05d40082020202000202020202020202020206b505be008202020200020206a305ba00820202020002020202020205e405af0082020205d405a90082020205cc05a80082020205c005a60082020205b305a30082020205aa05a000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨205, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b124
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨191,1,true⟩],449,3⟩ :=
  MK (.nil)
    65 407 0x0202188307870082020217b306f700820202178c06f00082020216e606ec00820202168506e500820202159106d10082020214cf06c50082020213ab06bf0082020211a206b4008202020ff106af008202020df806a7008202020ce00699008202020bb70696008202020a9706830082020209c305fd0082020208fa05f40082020208cb05ee0082020208ae05e900820202089205e70082020207e105e20082020207b505da00820202079705d600820202078505d10082020206f305d00082020206db05cc0082020206c705c80082020206bc05c50082020206a505c400820202068205bc0082020205f105b60082020205e905b50082020205dc05b30082020205cd05af0082020205c405ac0082020205b405ab008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨224, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b125
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨191,1,true⟩],243,3⟩ :=
  MK (.cons (b124 hc1 hc2 hc3 hc4) (.nil))
    65 468 0x02020f02be008202021802ba008202022002b6008202022702b3008202022902b2008202023002ae008202023402ac008200000000000000000000000000000000000000000000000000000202098f0cb2008202020ad30ca0008202020c8d0c8e008202020dac0bfc008202020de20bf7008202020ee90be6008202020fc50bdb008202020ff00bd60082020211aa0bbc0082020212e90b9a0082020213a70b910082020213bc0b8c0082020213e10b830082020215810ae50082020215ce0ac90082020216950a8000820202168509f200820202169109d90082020216d009b60082020216f1098b00820202179d08ee0082020217ad08d40082020217c408c30082020217b608ac0082020217eb088f0082020217cc08820082020217fb07e900820202189407cc00820202188607c70082020217f007ae0082020217e207a90082020218a0079c0082020218ad0793008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020003d100
    (by decide) ⟨121, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b126
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],191,4⟩ :=
  MK (.cons (b122 hc1 hc2 hc3 hc4) (.cons (b123 hc1 hc2 hc3 hc4) (.cons (b125 hc1 hc2 hc3 hc4) (.nil))))
    70 497 0x020246c31c9b008202020202020002020202020002020202020002020202020002027d0d84008202020200020201e50cfd008202020200020203ab0cee00820202020002020202068f0cd30082020202000202020000000000000000000000000000000000000000000000000000000000000000000202020202000202020202000000000002020200020202000202390d8a008202020200020202900cfb008202020200020202f60cf400820202020002020202020207920cca008202020200020202020202020202020ec70bef00820202020002020fd70bde0082020202000202020210cc0bce0082020202000202020213d20b930082020202000202020214a20b850082020202000202020215e30ac9008202020200020216960a9a0082020202000202020202020202020217ae08e800820202020002020200020217be08cd008202020200020202000202020202020202189207f300820202020002020200020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ee00
    (by decide) ⟨95, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b127
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨181,1,true⟩],457,3⟩ :=
  MK (.nil)
    76 419 0x020216ae07f9008202020200020202000202020216ab07ea0082020202000202020002020202020215e107b80082020202000202020002020202020202020202020212b106fc008202020200020210a406e300820202020002020ed506dc00820202020002020202020202020bd106c000820202020002020aee06ba0082020202000202020202020202020208f4069e008202020200020208d3069900820202020002020202020207de068a0082020207c106830082020207b4068200820202079f05ff00820202078805fb0082020206f905f70082020206e105f50082020206c705ee0082020206b805eb0082020206a405e800820202068c05e30082020205f705dd0082020205e305d90082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000
    (by decide) ⟨228, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b128
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨181,1,false⟩],199,3⟩ :=
  MK (.cons (b127 hc1 hc2 hc3 hc4) (.nil))
    79 410 0x020236ff1ffb008200000000020202000202020000000000020202000202020002020202020002020202020002020202020002020202210cff0082020202000202020202020202020209820ca000820202020002020aa60c8f008202020200020202020bbd0bff008202020200020202020f960bc1008202020200020202020fff0bb30082020202000202020211eb0b8b0082020202000202128c0afe00820202020002020202020202020202149c0ac4008202020200020214b60ab9008202020200020202020202020215b009c6008202020200020202020202020215f908e30082020202000202020215fb08bb008202020200020202000202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039700
    (by decide) ⟨99, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b129
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨173,1,true⟩],547,3⟩ :=
  MK (.nil)
    67 411 0x020211ee07c50082020211ad07b60082020210ff07ad0082020210e007a50082020210c207a3008202021089079b008202020fa2078e008202020ea80787008202020de00781008202020d9e06fe008202020cc606f8008202020c8406f1008202020bdf06ed008202020b9206eb008202020aaa06e00082020209f806d70082020209e106d50082020209bd06d100820202099506cc0082020208fc06c70082020208d406c60082020208aa06bc00820202089206b90082020207f206b50082020207cd06af0082020207ac06a900820202078d06a30082020206f1069d0082020206dd06980082020206cd06950082020206c006910082020206b1068f0082020206a1068b008202020696068800820202068a068500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨273, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b130
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨173,1,true⟩],317,3⟩ :=
  MK (.cons (b129 hc1 hc2 hc3 hc4) (.nil))
    68 413 0x02020cce0bcb008202020ea40bab008202020f8e0b9e008202020ffa0b8a0082020210900b850082020210ba0afd0082020210db0af20082020211b10ae20082020211e30ad70082020212820acc0082020212870ac50082020212d10abb0082020212ee0aad0082020212f00aa70082020213a10a9a0082020213d30a8a0082020213cf0a870082020213da09f10082020213f609e800820202148c09d000820202148509c000820202149e09ab0082020214a5098f0082020214bb09830082020214b008fc0082020214be08f00082020214b308cf0082020214d408ba0082020214bf08b1008202021494089e0082020214d808960082020214c308890082020213fd07f100820202139e07ee0082020212b207cf008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨158, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b131
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],173,4⟩ :=
  MK (.cons (b126 hc1 hc2 hc3 hc4) (.cons (b128 hc1 hc2 hc3 hc4) (.cons (b130 hc1 hc2 hc3 hc4) (.nil))))
    45 444 0x020201db219900820202109120ee0082020216ef20d9008202023aa41fe0008202020202020002020202020002020202020002020202020002020202020002020202020002020202020202020302bb008202020602ba00820000000000000000020203e60cca0082020204aa0cc40082020205e60cb20082020206da0ca70082020207920ca200820202098e0c87008202020bb90be3008202020c850bd9008202020c9c0bd40082000000000000000000000000000000000000000000000000000000000000000002020200020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020b02ba008202021002b9008202021a02b6008202021f02b4008202023602ab008202024902a3008202024e02a00082020250029f0082020255029d008202025b0299008202025d0298008202026602920082020269028f0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060002021cec20d00082020223eb20ba0082020230f6209000820000000000000000000000000000000000000000000003b900
    (by decide) ⟨86, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b132
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨167,1,true⟩],571,3⟩ :=
  MK (.nil)
    68 413 0x0202118e08860082020210d307fc00820202109907ed008202020ff007e4008202020fd407dc008202020fba07d9008202020f9307d1008202020ef407ca008202020ee107c5008202020eb707c2008202020df807b4008202020dbd07a9008202020d9307a7008202020cd307a3008202020c8c079d008202020be10797008202020b9d0795008202020ad7078a008202020aaf07860082020209fd07810082020209c206fa00820202098e06f20082020208e006ec0082020208b606e500820202089806df00820202088006db0082020207ed06d70082020207d706d40082020207c006cf0082020207b006cb00820202079e06c900820202078d06c40082020206f506c10082020206d806ba0082020206bf06b4008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨285, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b133
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨167,1,true⟩],349,3⟩ :=
  MK (.cons (b132 hc1 hc2 hc3 hc4) (.nil))
    68 413 0x02020da90b9f008202020dde0b96008202020e9e0b8a008202020ef30afb008202020fa00af0008202020fdb0ae5008202020fec0add008202020ffd0ad30082020210d30ac50082020210e10abe0082020211850ab10082020211c00aa10082020211cc0a9e0082020211ff0a8f0082020211f40a8c00820202128e0a8300820202129409fd0082020212b109f40082020212aa09e90082020212c709e40082020212d309e10082020212d409dc0082020212d409cc0082020212f109c20082020212f509b6008202021387099f00820202138c09940082020212ef098400820202139c08e700820202139308e200820202138708bc0082020212c108b00082020211fd089d0082020211cd08930082020211ad0889008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨174, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b134
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨163,1,true⟩],607,3⟩ :=
  MK (.nil)
    67 407 0x02020fc3089c00820202020002020fa308940082020202000202020202020ea407fb008202020e8207ee008202020df107ec008202020dd607e7008202020db607e0008202020da107d9008202020cfe07d7008202020cd707ca008202020cbf07c6008202020c9e07c0008202020bca07b8008202020afe07af008202020abb07a80082020209ff079f0082020209d507990082020209b4079400820202099a07900082020208fc078d0082020208dd07870082020208c707820082020208af078000820202089806fa0082020207f906f70082020207d206ef0082020207b206e800820202079f06e100820202079006e000820202078106db0082020206fa06da0082020206f306d70082020206e606d600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨303, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b135
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨163,1,true⟩],319,3⟩ :=
  MK (.cons (b134 hc1 hc2 hc3 hc4) (.nil))
    85 405 0x0202099e0bd7008202020200020209fb0bca008202020200020202020202020202020cfd0b8c00820202020002020dba0b8100820202020002020202020202020efe0ad50082020202000202020202020202108b0aae0082020202000202020210bf0a9b0082020202000202020202020202118d09f900820202020002020202119409f000820202020002020202020211d009d1008202020200020202020202020202020202128209a6008202020200020212810992008202020200020211ff098b008202020200020202020202020211c408d90082020202000202118708ce00820202020002020202020202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨159, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b136
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],163,4⟩ :=
  MK (.cons (b131 hc1 hc2 hc3 hc4) (.cons (b133 hc1 hc2 hc3 hc4) (.cons (b135 hc1 hc2 hc3 hc4) (.nil))))
    50 463 0x02020dcd20db008202022ddc1fe80082020236c51fc4008202023ba01fb300820202438f1cd60082020202020200000000000202020002020200020202020202020200000000020202000202020000000000020202000202020002020202310cd10082020202000202020205c30c910082020202000202020206c60c820082020202000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020220e720a8008202023f8f1fa5008202020202020002020202020002020202020002020202020002020202020002020202020202020202180ce10082020202000000020201e70ccf0082020202e70cc30082020203a40cbe0082020205bd0ca200820202088a0bfe0082020208db0bf40082020209850bef0082020209d00be5008202020bc00bc5008202020c970bb8008202020d9c0ba300820000000000000000000000000000000000000000000000000000000000000000000000000000000002020200020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cc00
    (by decide) ⟨81, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b137
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨157,1,true⟩],659,3⟩ :=
  MK (.nil)
    66 409 0x02020de208b8008202020dbd08b6008202020d9508ad008202020cfc08a9008202020cda08a5008202020cb1089f008202020c880897008202020be20891008202020bbc088a008202020ba00884008202020b890880008202020af607fc008202020adf07f8008202020ac607f1008202020ab407eb008202020a9f07e8008202020a8b07e10082020209ee07de0082020209c807d30082020209a607cb00820202099207c200820202098107c10082020208ee07ba0082020208e307b90082020208d807b60082020208c307b500820202089c07ae00820202088107a60082020207f907a30082020207f007a20082020207d907a00082020207c207980082020207bb07960082020207b4079500820202079a07930082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨329, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b138
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,true⟩,⟨157,1,true⟩],419,3⟩ :=
  MK (.cons (b137 hc1 hc2 hc3 hc4) (.nil))
    74 405 0x020202020db30ac7008202020200020202020df20ab400820202020002020202020202020ee60a91008202020200020202020ee20a880082020202000202020202020fba09e80082020202000202020202020202020202020ff909bc0082020202000202109d09a8008202020200020210a509a1008202020200020202020202020210b109880082020202000202109b098200820202020002020202020202020202108f08e500820202020002020fed08e00082020202000202020202020eea08d0008202020ec608c7008202020eb508c5008202020e9908c2008202020df808bd0082000000000000000000000000000000000000020205b105980082020205a3059300820202059c05920082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨209, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b139
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨151,1,true⟩],673,3⟩ :=
  MK (.nil)
    67 411 0x02020dd808c2008202020dbe08be008202020d9b08ba008202020cef08b3008202020cc608ac008202020c9d08a6008202020bf7089e008202020bda0898008202020bc10894008202020bad0890008202020b96088d008202020afc0887008202020ae90883008202020ad40881008202020abe07fb008202020aa007f90082020209f807f00082020209d607e90082020209c007e20082020209ae07e100820202099d07db00820202099407d900820202098c07d70082020208fb07d60082020208db07d00082020208c307c80082020208bc07c60082020208b407c500820202089e07c200820202088907bb00820202088207b80082020207fb07b70082020207e007b50082020207c607ab0082020207b907a900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨336, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b140
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨151,1,true⟩],465,3⟩ :=
  MK (.cons (b139 hc1 hc2 hc3 hc4) (.nil))
    64 405 0x0202020202020cf60a810082020202000202020202020202020202020dcc09d400820202020002020e8009bf00820202020002020e8b09b900820202020002020202020202020e99099f00820202020002020ea30999008202020200020202020202020202020ebe08fb00820202020002020ec108f60082020202000202020202020ecc08e5008202020eba08dc008202020eb408db008202020ed008d7008202020ebf08d2008202020ea808cd008202020e8208cb0082000000000000000000000000000000000000000000000000020206c105d50082020206ad05ce0082020206a305cd00820202069405cb00820202068305c70082020205f805c30082020205e705c20082020205d305bc0082020205c805ba00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨232, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b141
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],151,4⟩ :=
  MK (.cons (b136 hc1 hc2 hc3 hc4) (.cons (b138 hc1 hc2 hc3 hc4) (.cons (b140 hc1 hc2 hc3 hc4) (.nil))))
    78 726 0x0202088b20ab0082020215e81ff7008202021a961fe6008202022dc21f940082020237d71ee50082020240e01cc10082020200000000020202000202020000000000020202000202020002020000000002020200020202000202000000000202020002020200020200000202020002020200020202026d0c91008202020200020201ea0c840082020202000202020202020202020205e40bc3008202020200020206b40bb7008202020200020202020202020208ca0b8b00820202020002020202020202020a9a0ae2008202020200020202020aed0ace00820202020002020202020202020bed0aaa008202020200020202020c920aa200820202020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202109720b6008202021a9c2091008202021f871fff00820202288e1fdc0082020234c31fa80082020238b11f980082020202020202020200000000020202000202020000000000020202000202020002020000000002020200020202000202020201990cae008202020200020202020202020205b00bf40082020202000202069d0be60082020202000202020202020202020209d30ba700820202020002020a970b9b00820202020002020202020202020c800aef0082020202000202020200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d300
    (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b142
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨137,1,true⟩],709,3⟩ :=
  MK (.nil)
    67 411 0x020209bf08da0082020209bc08d30082020209c508cd0082020209cc08c80082020209cf08c40082020209c808c10082020209d508bb0082020209d808b70082020209dc08b40082020209dc08ae0082020209d608ab0082020209d008a20082020209e5089b0082020209d808930082020209d508920082020209e8088c0082020209e5088a0082020209df08880082020209dc08870082020209cd08810082020209b307f80082020209ab07f60082020209a207f500820202098a07f20082020208f207ea0082020208eb07e80082020208e307e70082020208c507e40082020208a807d900820202089a07d700820202088607d30082020207f207ce0082020207e507ca0082020207db07c70082020207ce07c400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨354, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b143
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨137,1,true⟩],479,3⟩ :=
  MK (.cons (b142 hc1 hc2 hc3 hc4) (.nil))
    67 411 0x020204ac0acc0082020204e20ac10082020204fb0abb0082020205ab0ab00082020205c20aab0082020205e20aa30082020206990a940082020206a60a920082020206f009fc00820202078909f50082020207a509e90082020207c009e30082020207d309dc0082020207d709da0082020207e909d300820202088309c900820202089209c300820202089909bc0082020208a409ba0082020208a909b40082020208c009af0082020208c809ab0082020208ce09a90082020208dc099d0082020208eb09940082020208f309920082020208f9098f00820202098609890082020209870984008202020984098200820202099a08f80082020209a008f50082020209a108ef0082020209b008e90082020209b808e100820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨239, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b144
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨131,1,true⟩],727,3⟩ :=
  MK (.nil)
    67 411 0x020206dc08e60082020206e808e10082020206ea08dc0082020206ee08d90082020206f708d30082020206fd08cf0082020206f808cc00820202078b08c600820202078e08c400820202079308ba00820202079c08b30082020207a608ab0082020207a708aa0082020207ab08a30082020207ad08a20082020207ae089f0082020207ab089e0082020207af08980082020207bb088f0082020207bc088d0082020207b9088b0082020207ba08890082020207c108810082020207c007fe0082020207be07fd0082020207ba07fb0082020207c707f00082020207c207ee0082020207cb07e90082020207cc07e40082020207cd07df0082020207c907dd0082020207ce07da0082020207ce07d70082020207cd07d000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨363, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b145
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨131,1,true⟩],491,3⟩ :=
  MK (.cons (b144 hc1 hc2 hc3 hc4) (.nil))
    67 409 0x02022b0ad900820202670ace0082020201830ac90082020201ac0ac10082020201f80ab10082020202830aaf0082020202e70a990082020203840a910082020203b30a860082020203cf09ff0082020203e809f80082020203ef09f600820202048709ef0082020204ac09e50082020204c209de0082020204d309d80082020204dc09d60082020204ee09d000820202058109ca00820202058d09c600820202058f09c40082020205b209b80082020205cc09af0082020205d009ad0082020205d909a90082020205e509a40082020205f3099e0082020205f8099c00820202068e0992008202020695098e00820202069b09890082020206ad09820082020206bd08fa0082020206c908f40082020206d508ec00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨245, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b146
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩],719,3⟩ :=
  MK (.nil)
    67 411 0x0202179e09910082020215c509870082020214a508ff0082020213af08f80082020212b108f30082020211af08ea0082020210dc08e300820202108208df008202020faf08d6008202020ec308d2008202020dc508c4008202020ce408bb008202020cac08b0008202020c8008ae008202020bd708a6008202020bc308a4008202020bb008a1008202020b8d089f008202020acb0897008202020a9f088d008202020a91088a008202020a8308880082020209dd08860082020209ba07fc0082020209af07f90082020209a407f80082020208fb07f50082020208d507e90082020208c407e60082020208ab07e100820202089407dc00820202088507d70082020207f907d50082020207ec07d20082020207d607cf00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨359, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b147
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩],733,3⟩ :=
  MK (.nil)
    67 411 0x020204cb08f20082020204d708ee0082020204dd08eb0082020204e708e50082020204f108e00082020204f608dd0082020204ff08d700820202058508d500820202059508cb00820202059e08c40082020205a908bc0082020205ac08ba0082020205b708b40082020205b708b20082020205bd08b00082020205bb08af0082020205c408a80082020205ce089f0082020205d3089d0082020205d1089c0082020205d208990082020205df08910082020205dc088e0082020205e0088d0082020205e3088b0082020205eb07ff0082020205e807fd0082020205f307f90082020205ee07f30082020205e807ef0082020205fb07ed0082020205f707ea0082020205fd07e600820202068007df0082020205fd07dd00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨366, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b148
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩],577,3⟩ :=
  MK (.cons (b146 hc1 hc2 hc3 hc4) (.cons (b147 hc1 hc2 hc3 hc4) (.nil)))
    48 413 0x020201900a8300820202020002020202020202020202028e09e3008202020200020202a509dd00820202020002020202020202e209cb00820202038009c100820202038709bf00820202039309bc0082020203a309b60082020203b409b10082020203b909af0082020203d609a40082020203e009a10082020203ec099b0082020203ff0994008202020495098c0082020204a409860082020204b508fd0082020204c308f700820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020259940aa60082020258c90a9100820202598f0a8d0082020257e00a8500820202569309fa00820202558e09ee008202024b8009eb0082020237ee09d60082020230ac09cf0082020228e709c500820202228e09b9008202021db409aa0082020219f6099f008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨288, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b149
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],127,4⟩ :=
  MK (.cons (b141 hc1 hc2 hc3 hc4) (.cons (b143 hc1 hc2 hc3 hc4) (.cons (b145 hc1 hc2 hc3 hc4) (.cons (b148 hc1 hc2 hc3 hc4) (.nil)))))
    78 685 0x020209b51dcb008202020f8d1da90082020217e31cf30082020219b71ce8008202021cba1cd30082020220f51cb40082020226951c8c0082020229f61bef008202022db71bd3008202022fda1bc10082020232e31ba50082020236a11adb0082020237e619cf008202023bc217dc0082020200000202020002020200020200000202020002020200020202020202000002020200020202000202000002020200020202000202020200000202020002020200020202020202020202020000020202000202020000000202020002020200000002020200020202000202020202020202730a8a0082020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020a9a1ea0008202020ef31e870082020211941dfa0082000002020c0adf00820000000000000202020002020200000000000000000000000000020208af1f92008202020ec11ef50082020211b91ee7008202021ef61ea3008202022eee1dca0082020232db1db20082000002020c0baa00820202240ba60082020201930b950082020201a80b920082020201e50b8800820202028b0b820082020202c20af80082020203880aec0082020203a80ae60082020203b70ae30082020203d80add0082000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002020200000000000000000000000000000000000000000000000000000002020200020206000202020206000000000000000000000000000000000005aa00
    (by decide) ⟨63, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b150
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩,⟨113,1,false⟩],227,3⟩ :=
  MK (.nil)
    60 409 0x020220ae03e90082020206000202208903e40082020206000202218d03dc0082020206000202208103d00082020206000202159203cc00820202060002020cbb03bb008202020600020209d603b3008202020600020207fc03aa0082020206000202079303a3008202020600020206c203a0008202020600020205f0039a008202020600020205c70395008202020600020205840393008202020600020204a3038a008202020600020203ee02fe008202020600020203df02fb008202020600020203d202fa008202020600020203af02f70082020206000202038f02ee008202020600020202fa02ea008202020600020202ec02e500820202060002020600020206000202060002020600020206000202060002020600020206000202060002020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨113, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b151
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],113,4⟩ :=
  MK (.cons (b95 hc1 hc2 hc3 hc4) (.cons (b96 hc1 hc2 hc3 hc4) (.cons (b107 hc1 hc2 hc3 hc4) (.cons (b108 hc1 hc2 hc3 hc4) (.cons (b149 hc1 hc2 hc3 hc4) (.cons (b150 hc1 hc2 hc3 hc4) (.nil)))))))
    38 653 0x000002020200020202000000020209a70ad400820202060002020c9d0abf008202020600020210a20aa1008202020600020211b70a980082020206000202169b08d9008202020600020216c808a5008202020600020218c207a800820202060002021a9f06cc00820202060002021be7069b00820202060002021d8505df00820202060002021dd705ae00820202060002021e9d05a000820202060002021fb804e500820202060002021f8f04db00820202060002021ff804c800820202060002021fcf04c0008202020600020220bd0494008202020600020220f803f20082020206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020213fb08ae008202020700020215ce078b0082020207000202169406e1008202020700020217a105cb008202020700020248cd078500820202449106c00082020221e105c1008202021bd905b90082020217b705b50082020200800202080002020080020208000202008002020800020200800202080000000202259f0403ebb7d8afbd94ff26fda3f9b7e5a144858e91ade901cac4e5cebb7c95ea83018a8dcf01c38f6f09010a030100020212cf040300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020217f306b4008202020600020218ee069200820202060002021be8059600820202060002021bb9058300820202060002021cbb04d300820202060002021df904ac00820202060002021ec4049600820202060000000000000000000000000000000000000000000000000000000000000000000000000000000000058a00
    (by decide) ⟨56, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b152
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,true⟩,⟨109,2,true⟩],159,3⟩ :=
  MK (.nil)
    64 405 0x020218e107d30082020219fb0792008202021bab06c3008202021cba0685008202021cf105f3008202021df205a9008202021ebb059d008202021eb10586008202021e8a04fc00820202208604c70082020220e5049f0082020220b904930082020220f3048e0082020220ab048400820202218403f60082020220e003f2008202021a8e03de0082020210a203d4008202020bfb03ca008202020a9b03c20082020208fb03bf0082020207e503b700820202079f03b20082020206b103b000820202059b03a50082020204cd03980082020204b903940082020204a603920082020203f6038f0082020203cb03850082020203af038100820202039d02fb00820202039502fa00820202038802f70082020202f802f400820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨79, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b153
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨103,1,true⟩,⟨107,2,true⟩],165,3⟩ :=
  MK (.nil)
    64 405 0x020218d607e0008202021a810784008202021bb506bc008202021be306a8008202021daa05d4008202021dd605c6008202021e8a05ac008202021ed405a1008202021fdf04e6008202021fbc04ba00820202209e04ad0082020220b504a70082020220c8049c0082020220db048d0082020220b80488008202021ff003f30082020219b703e80082020210a303dd008202020d9903d4008202020b9703d10082020209b503c80082020208d003c30082020207b703c10082020205f203b500820202059003a60082020204f703a30082020204df03a10082020204a6039e0082020203f203920082020203d2038e0082020203bd03880082020203b403860082020203a50384008202020393038000820202038202fc00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨82, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b154
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],103,5⟩ :=
  MK (.cons (b14 hc1 hc2 hc3 hc4) (.cons (b29 hc1 hc2 hc3 hc4) (.cons (b33 hc1 hc2 hc3 hc4) (.cons (b34 hc1 hc2 hc3 hc4) (.cons (b35 hc1 hc2 hc3 hc4) (.cons (b36 hc1 hc2 hc3 hc4) (.cons (b57 hc1 hc2 hc3 hc4) (.cons (b59 hc1 hc2 hc3 hc4) (.cons (b66 hc1 hc2 hc3 hc4) (.cons (b67 hc1 hc2 hc3 hc4) (.cons (b151 hc1 hc2 hc3 hc4) (.cons (b152 hc1 hc2 hc3 hc4) (.cons (b153 hc1 hc2 hc3 hc4) (.cons hc1 (.cons hc2 (.cons hc3 (.cons hc4 .nil)))))))))))))))))
    27 512 0x0000020202a70ba00082020205fb0b8a008202020ad30aeb008202020c840ae10082020211ed0ab20082020212dd0aa90082020215ae09c60082020217a808ae008200000000000000000000000000000000000000000000000000000000000000000202060002020600000002020200020204f60b860082020208ad0af0008202020ce70ad1008202020e890ac70082020213bc0a990082020214b40a840082020216d408d100820000000000000000000000000000000000000000000000000000020202000202060002020600000000000000000002020a0187008200000000000002020600000002020ed00adf0082000000000000020202000000000000000000020205000202050002020000020202020202020200000000000002020000000000000000000000000000000000000000000000000000000000000000000000000202000000000000020202000202050002021ecd05e5008202020500020220fc0594008202020500020220c004fe0082020205000202249d04a9008202020500020224c5049c008202020500000000000000000000000000000000000000020222bb04e3008202020500020221fc04d1008202020500020224ff0487008202020500000000000000000000000202020206000000000000000000000000000000000000000000000000000000000000000000000000000000000003fd00
    (by decide) ⟨51, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b155
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨89,2,true⟩],193,4⟩ :=
  MK (.nil)
    30 481 0x02020fe502eb0082020209b502e80082020205db02d60082020204cc02c80082020204a602c400820202048602c20082020203d902be0082020203bc02b900820202039802b70082020202f102af0082020202da02ab0082020202c602a70082020202bb02a40082020202b102a20082020202a5029f00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020203d302b20082020203bb02ae0082020203a602ad00820202038802a90082020202f302a50082020202da02a30082020202bd029c0082020202ac029900820202029d0295008200000000000000000000000000000000000000000000000000000000000000000202038e02a30082020202fd02a20082020202e4029e0082020202d3029a0082020202be02990082020202a60292008202020297028f0082000000000000000000000000000000000000000000000000020202f2029e0082020202db029b0082020202ca02970082020202b6029600820202029f028f008202020291028c008200000000000000000000000000000000000000000202020202020202028c0286008200000000000000000000000000000000000000000000000000000000000000000000000003de00
    (by decide) ⟨96, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b156
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨89,2,true⟩],173,4⟩ :=
  MK (.cons (b155 hc1 hc2 hc3 hc4) (.nil))
    39 643 0x02022bc603c6008202022b8803c0008202022bf403a5008202022bba03a0008202022ac903970082020221af0393008202020a8f02fd00820202078902ec0082020206b202e60082020205ed02e400820202059302df0082020204db02d900820202049a02d70082020203d902cd0082020203b302c800820202039502c400820202038302bf0082020202f402be0082020202e302ba0082020202d902b70082020202c902b6008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202021c83038f008202022c84038b008202022b92038300820202108002ff0082020207ce02ec0082020205e002dc0082020205a602d70082020204f502d50082020204b502d000820202048b02ca0082020203da02c90082020203a602c000820202038802bb0082020202ef02b70082020202e102b30082020202d402b20082020202c502ae0082020202be02ac0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002021bb102f60082020211dd02ef008202020a8902eb0082020205f902da0082020204df02cb0082020204b702c700820202049502c50082020203e602c10082020203c602bb0082020203a102ba0082020202f802b20082020202e002ae0082020202cc02aa0082020202c002a60082020202b602a50082020202aa02a10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058000
    (by decide) ⟨86, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b157
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨89,2,true⟩],163,4⟩ :=
  MK (.cons (b156 hc1 hc2 hc3 hc4) (.nil))
    47 559 0x020228cc04a40082020229a304860082020229e603ee0082020229ab03e6008202022ba803c7008202022aef03c1008202022ae003b7008202022aa903b20082020212ce0399008202020ab103850082020208fe02ff0082020207fa02fc0082020206db02f70082020205fe02ef00820202059802ed0082020204b702e200820202048202dd0082020203d802d70082020203c102d20082020203ac02d100820202039502cc00820202038902c90082020202f402c80082020202d102c20082020202bc02ba0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002022a9b03f3008202022aec03dc008202022ab003d6008202022b8403b8008202022acb03b30082020221ee03a9008202022bd403a5008202020de7038d0082020208d902fa0082020207d902f40082020206f602f20082020205fb02ed0082020205b102e60082020204de02e300820202048c02d90082020203df02d40082020203ba02cf0082020203a502ca00820202039302c90082020202ff02c40082020202f402c20082020202e102c00082020202c202ba0082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ac00
    (by decide) ⟨81, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b158
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨89,2,true⟩],151,4⟩ :=
  MK (.cons (b157 hc1 hc2 hc3 hc4) (.nil))
    54 653 0x020223fc05cd0082020225c905960082020226a504f700820202269604d10082020228a704b10082020228b704a70082020229a603ff0082020228ef03f800820202298003eb0082020228cb03e5008202022aaa03c6008202021d9403ad0082020214a603a6008202020fd903a2008202020bbf039c0082020209c103930082020207d4039000820202068e03830082020205ad02fd0082020204e502f60082020204bd02f100820202049c02ef0082020203f902e90082020203e602e60082020203c602e400820202039302dd0082020202f602d40082020202ed02d10082020202e502d0008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020226fb04e30082020227ec04c90082020228d804a80082020229b5048c0082020228fb0484008202022aae03e0008202022aa203da008202022abd03ce008202022ae403c90082020229b803ad008202020f850397008202020ca30391008202020ab7038d0082020208b203880082020207a4038000820202069202fd00820202058e02f10082020204c902eb00820202049302e60082020203f502e00082020203dc02df0082020203c002da0082020203b102d700820202039702d50082020202ee02ce0082020202d602c60082020202cf02c40082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058a00
    (by decide) ⟨75, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b159
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨89,2,true⟩,⟨137,1,true⟩],149,3⟩ :=
  MK (.nil)
    64 413 0x02021ad108e6008202021bad08b0008202021ddb07b1008202021fe706d30082020221af06a10082020222d005e40082020223fc05b30082020223ca05a50082020225cf04e90082020225db04de0082020224f904cc0082020226a904c30082020227af04970082020227f603f500820202279c03eb0082020226f003e700820202289003de0082020226e503d20082020216b303ce008202020cf203bd0082020209f603b400820202089203ac0082020207a503a50082020206d003a20082020205fc039b0082020205d1039700820202058d03950082020204aa038b0082020203f303800082020203e402fd0082020203d602fb0082020203b302f800820202039202ef0082020202fd02eb0082020202ef02e60082020202e802e500820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a00
    (by decide) ⟨74, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b160
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨89,2,true⟩,⟨131,1,true⟩],159,3⟩ :=
  MK (.nil)
    64 405 0x02021cdd07df008202021e9c079c008202021fab06cc0082020220f1068c0082020221da05fa0082020223a105af0082020223f705a20082020223eb058b0082020223bd058100820202248904cb0082020225ea04a30082020226a204970082020225f70492008202022691048700820202268503f90082020226d003f5008202021cbe03e100820202119403d7008202020cb803cd008202020ac703c400820202099d03c10082020207ff03b90082020207b503b50082020206c203b20082020205a603a70082020204d6039a0082020204c103960082020204ad03950082020203fc03910082020203d003870082020203b403830082020203a202fd00820202039902fb00820202038c02f90082020202fc02f600820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨79, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b161
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨89,2,true⟩,⟨127,1,true⟩],169,3⟩ :=
  MK (.nil)
    64 405 0x02021d8b07aa008202021f9f06dc008202021fe406c60082020221a605ec00820202228405dd0082020222d405c20082020222f405b600820202248404f70082020224f204c900820202249f04bb00820202259904b50082020225ac04aa0082020225bf049a00820202259704950082020225af03fe0082020223d403f300820202148603e8008202020fca03de008202020ceb03db008202020ac903d20082020209ca03cd00820202089103ca0082020206a903be0082020205ba03af00820202059d03ab00820202058303a90082020204c203a500820202048a039a0082020203e703950082020203d0038f0082020203c5038d0082020203b6038b0082020203a20387008202020391038300820202038302ff00820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039200
    (by decide) ⟨84, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b162
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨89,2,true⟩],223,4⟩ :=
  MK (.nil)
    33 461 0x020243038a008202024803880082020252038500820202600380008202026402fe008202027702f700820202018002f200820202018a02ee00820202019002ea00820202019302e900820202019a02e500820202019e02e20082020201a102e10082020201ab02db0082020201b202d30082020201b702d10082020201b702d000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002020202020202020202019702e80082020201a002e40082020201a802e00082020201ae02dc0082020201b102db0082020201b702d70082020201ba02d50082020201bb02d30082020201c302ce0082020201ca02c60082020201c802c40082000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020202020201d102c40082020201d302c10082020201d502c00082020201d702bb00820000000000000000000000000000020201d702be0082020201d802bd0082020201db02b70082000000000000000000000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ca00
    (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b163
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨89,2,true⟩],181,4⟩ :=
  MK (.cons (b162 hc1 hc2 hc3 hc4) (.nil))
    46 541 0x0202000396008202020e039200820202120390008202021e038c008202022503890082020229038800820202390381008202024c02f8008202025102f6008202025302f4008202025802f2008202026502ea008202026a02e7008202027202e20082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020002021a03930082020228038e008202023503890082020240038500820202440384008202024e02ff008202025402fd008202025702fb008202026502f5008202027502ec008202027802ea008202027a02e9008202027e02e600820202018702df008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202020202110399008202021e039500820202230393008202022f0390008202023e038b0082020243038900820202590381008202026402fd008202026e02f8008202027702f4008202027a02f300820202018202ef00820202018702ec00820202018902eb00820202019402e500820202019f02dc0082020201a202da0082020201a302d90082020201a702d7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049a00
    (by decide) ⟨90, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b164
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨89,2,true⟩,⟨113,1,true⟩],223,3⟩ :=
  MK (.nil)
    65 407 0x02021dda06af008202021e870696008202021eb4068a008202021ed605f4008202021ef105d7008202021fa805ce008202021f8d05a6008202021fec0591008202021f8f04fe0082020220b104ee00820202209204e8008202021fed04da008202021fb304d1008202021f9704cc008202021d8a04b80082020210e404a0008202020ee7049a008202020da30497008202020aa1049100820202089e03ff00820202079803f80082020206c903ee0082020206a803ec0082020205f703e80082020205be03e200820202058e03db0082020204eb03d70082020204d103d20082020204ba03cf00820202049e03cb00820202048803c50082020203f503c30082020203dc03be0082020203cc03b80082020203bf03b7008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039400
    (by decide) ⟨111, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b165
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨89,2,true⟩],113,4⟩ :=
  MK (.cons (b158 hc1 hc2 hc3 hc4) (.cons (b159 hc1 hc2 hc3 hc4) (.cons (b160 hc1 hc2 hc3 hc4) (.cons (b161 hc1 hc2 hc3 hc4) (.cons (b163 hc1 hc2 hc3 hc4) (.cons (b164 hc1 hc2 hc3 hc4) (.nil)))))))
    32 538 0x0000020204a90bf60082020205ee0bec0082020209fa0bcf008202020db70bb3008202020fbb0ba200820202129d0b880082020214bd0af000820202158e0ae900820202189409940082020218d508f00082020219b508b1008202021a830894008202021c8c078d008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202000000000000000202020000000202020002020202000002020b02fc008202020d02fb008202021202f9008202021802f5008200000000000000000000000000000000020200038800820202060386008202021902fe008202022002fa008202022b02f5008202022d02f4008202023102f20082000000000000000000000000000000000000000000000000000000000202020000000202020002020000000000000000000000000000000000000000000000000000000000000000000000000000020205aa0bff008202020af90bdd008202020cc70bd20082020213c10ba00082020214d30b960082020217dd0a8e008202021aa208e4008202021bda088f00820000000000000000000000000000000000000000000000000000000002020ed50bc60082020210970bbb0082020216af0ae80082020217d90a98008202021ab808e1008200000000000000000000000000000000020214e60b9b0082000000000202020200000000000000000000000000000000000000000000049700
    (by decide) ⟨56, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b166
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨89,2,true⟩,⟨103,1,true⟩],277,3⟩ :=
  MK (.nil)
    66 409 0x02021a9e06a9008202021ad20698008202021aba0691008202021ae105ed008202021afb05c4008202021bb105ba008202021bae05b5008202021b8205ab008202021ad2058e0082020219b5058200820202179204f100820202149b04ee0082020210e104e8008202020dcf04df008202020bc304d4008202020a9d04cc0082020209af04c50082020208d504c10082020207ef04ba0082020207a604b20082020206ea04ae00820202069f04a60082020205f5049e0082020205d1049c0082020205b1049400820202059d0493008202020587048e0082020204f2048b0082020204d804870082020204c404820082020204bb04800082020204b203fe00820202049c03fc00820202048403f50082020203f603f10082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039600
    (by decide) ⟨138, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b167
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨89,2,true⟩,⟨101,1,true⟩],283,3⟩ :=
  MK (.nil)
    67 411 0x020218ec06d00082020219a506a70082020219e305f70082020219db05eb0082020219fb05e6008202021a8605db008202021a9e05b90082020219f505ac00820202198305990082020218cd05950082020217f5058e0082020214b0058400820202108204f8008202020dcf04ef008202020c9204e7008202020afe04e20082020209dd04db0082020208f104d100820202089904cd0082020207af04c50082020206f504bb0082020206c404b900820202069804b00082020205ff04af0082020205e104aa0082020205c704a70082020205a604a200820202058c049c008202020580049a0082020204f504980082020204da04960082020204bc048e0082020204ab048a00820202049d048700820202048f048300820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨141, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b168
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨89,2,true⟩],101,4⟩ :=
  MK (.cons (b165 hc1 hc2 hc3 hc4) (.cons (b166 hc1 hc2 hc3 hc4) (.cons (b167 hc1 hc2 hc3 hc4) (.nil))))
    42 511 0x0000020202920bda0082020205a90bc10082020206a60bb9008202020ac00b92008202020b9c0b8a008202020cd20afc008202020d9d0af50082020210b00acd0082020213950aa80082020213eb0a9c00820202148a0a960082020214ce09df0082020215cd09910082020215e608fa0082020216a908970082020217d107e700820202188707bc0082020218b807970082020218bc078c0082020218f606ec00820202198306d900820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020000000000020201f20be60082020205ae0bcb0082020208b10bb200820202099e0baa008202020da40b84008202020dfb0afc008202020f9c0aee008202020fef0ae70082020212fa0abf00820202158f09e00082020215ed09a600820202168e098b0082020216f308db0082020216fe089c0082020217d508890082020218dc07b80082020219a707900082020219df06ed0082020219d106cd008202021a9606c40082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202060000000202060000000000000000000000000003fc00
    (by decide) ⟨50, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b169
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨89,2,true⟩,⟨97,1,true⟩],313,3⟩ :=
  MK (.nil)
    67 411 0x020216fb06e900820202178c06d90082020217a806ab0082020217cb069a0082020217b006800082020217ce05fb0082020217cb05f20082020217c805e500820202178705d40082020216a905c90082020215df05bf00820202159705b80082020213cb05ae0082020210b705a2008202020e9c059d008202020bf40592008202020ae205860082020209ef058300820202098e04f80082020208d704f600820202089b04f00082020207e504ec0082020207a504e60082020206f504df0082020206e004db0082020206cc04da00820202069b04d60082020205e704cd0082020205cc04c70082020205b404c400820202059d04bf00820202058c04bc0082020204f004b80082020204dd04b10082020204c404b000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039800
    (by decide) ⟨156, rfl⟩ (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem b170
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],75,5⟩ :=
  MK (.cons (b154 hc1 hc2 hc3 hc4) (.cons (b168 hc1 hc2 hc3 hc4) (.cons (b169 hc1 hc2 hc3 hc4) (.cons hc1 (.cons hc2 (.cons hc3 (.cons hc4 .nil)))))))
    53 305 0x020202020500020205000000020204a50baf0082020205900ba70082020206da0b990082020207b80b91008202020ba20ae8008202020e980ac2008202020efb0ab7008202020f980ab10082020210920aa50082020211960a950082020211b80a8f0082020212d709f50082020213bb09e300820202149e09a20082020214cf08e90082020214f408d800820202158708a90082020215c7088c0082020215b307ff00820202168f07c40082020216f207810082020216f406f0008200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202050002020500000000000000000000000000000000000000000002ae00
    (by decide) ⟨37, rfl⟩ (by decide +kernel)
theorem target_gA_closed
    (hc1 : C1)
    (hc2 : C2)
    (hc3 : C3)
    (hc4 : C4) :
    CB ⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],75,5⟩ := b170 hc1 hc2 hc3 hc4
end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro ⟨h1, h2, h3, h4⟩
  change rawFangClosedBelow [(3, 4, true), (5, 2, false), (37, 1, false), (43, 1, false)] 75 5 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp (target_gA_closed (box_closedBelow_iff_raw.mpr h1) (box_closedBelow_iff_raw.mpr h2) (box_closedBelow_iff_raw.mpr h3) (box_closedBelow_iff_raw.mpr h4))
