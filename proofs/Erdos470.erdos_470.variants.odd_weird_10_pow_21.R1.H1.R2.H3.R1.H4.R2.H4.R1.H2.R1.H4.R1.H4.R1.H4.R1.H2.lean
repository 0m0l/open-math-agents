import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1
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

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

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

open scoped BigOperators

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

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
def buildCofactorCover8192 (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 8192 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private theorem oddPrimesBelowThirtyThree {p : ℕ} (hp : p.Prime) (hlt : p < 33)
    (h2 : p ≠ 2) :
    p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
  have checked : ∀ i : Fin 33, i.val.Prime → i.val ≠ 2 →
      i.val ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide
  exact checked ⟨p, hlt⟩ hp h2

theorem fangSupportPrefix_of_divisibility {n next : ℕ} {ps : List ℕ}
    (ho : Odd n) (hnext : next ≤ 33)
    (hvalid : ps.all (fun p => decide (p.Prime ∧ 3 ≤ p ∧ p < next)) = true)
    (hdiv : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ),
      p < next → (p ∣ n ↔ p ∈ ps)) :
    n.primeFactors.filter (· < next) = ps.toFinset := by
  ext p
  rw [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hmem, hlt⟩
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hd := Nat.dvd_of_mem_primeFactors hmem
    have h2' : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hd)
    exact (hdiv p (oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) h2') hlt).mp hd
  · intro hmem
    obtain ⟨hp, h3, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hvalid p hmem)
    have hp' := oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) (by omega)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, (hdiv p hp' hlt).mpr hmem, ho.pos.ne'⟩, hlt⟩

theorem pseudoperfect_of_fangSupportPrefix {n next remaining : ℕ} {ps : List ℕ} {head : Slot}
    (root : Box.ClosedBelow
      ⟨head :: ps.map (fun p => ⟨p, 1, false⟩), next, remaining⟩ (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient)
    (hfirst : Slot.Fits head (head.prime, n.factorization head.prime)) (hnext : 2 < next)
    (hcard : n.primeFactors.card = ps.length + 1 + remaining)
    (hsorted : (head.prime :: ps).Pairwise (· < ·))
    (hprefix : n.primeFactors.filter (· < next) = (head.prime :: ps).toFinset) :
    n.Pseudoperfect := by
  let tailPrimes := n.primeFactors.filter (next ≤ ·)
  have memSmall (p : ℕ) : p ∈ head.prime :: ps ↔ p ∈ n.primeFactors ∧ p < next := by
    rw [← List.mem_toFinset, ← hprefix, Finset.mem_filter]
  have memLarge (p : ℕ) : p ∈ tailPrimes.sort ↔ p ∈ n.primeFactors ∧ next ≤ p := by
    simp only [tailPrimes, Finset.mem_sort, Finset.mem_filter]
  have hsort : n.primeFactors.sort = (head.prime :: ps) ++ tailPrimes.sort := by
    apply n.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine List.pairwise_append.mpr ⟨hsorted, tailPrimes.sortedLT_sort.pairwise, ?_⟩
      intro p hp q hq
      exact ((memSmall p).mp hp).2.trans_le ((memLarge q).mp hq).2
    · intro p
      rw [Finset.mem_sort, List.mem_append, memSmall, memLarge]
      constructor
      · intro hp
        by_cases hlt : p < next
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, Nat.le_of_not_gt hlt⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  let xs : Coordinates := (head.prime :: ps).map (fun p => (p, n.factorization p))
  let ys : Coordinates := tailPrimes.sort.map (fun p => (p, n.factorization p))
  have hcoords : primeCoordinates n = xs ++ ys := by
    rw [primeCoordinates, hsort, List.map_append]
  have hvalid : PrimeCoordinates (xs ++ ys) := by
    rw [← hcoords]
    exact ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have hslots : List.Forall₂ Slot.Fits
      (head :: ps.map (fun p => ⟨p, 1, false⟩)) xs := by
    apply List.Forall₂.cons hfirst
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro p hp
    have hmem := ((memSmall p).mp (List.mem_cons_of_mem head.prime hp)).1
    have hp' := Nat.prime_of_mem_primeFactors hmem
    have he : 1 ≤ n.factorization p :=
      hp'.factorization_pos_of_dvd ho.pos.ne' (Nat.dvd_of_mem_primeFactors hmem)
    exact ⟨hp', rfl, he, by simp⟩
  have htail : TailFits next ys := by
    apply tailFits_of_sorted hnext _ _ (List.pairwise_append.mp hvalid.2).2.1
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ((memLarge p).mp hp).2
    · intro x hx
      have hmem : x ∈ primeCoordinates n := hcoords.symm ▸ List.mem_append_right xs hx
      exact ⟨(primeCoordinates_prime_pos hmem).1, primeCoordinates_odd ho hmem,
        (primeCoordinates_prime_pos hmem).2⟩
  have hlength : ys.length = remaining := by
    have hlen := primeCoordinates_length n
    rw [hcoords, List.length_append, hcard] at hlen
    have hxs : xs.length = ps.length + 1 := by simp [xs]
    omega
  have hnumber : number (xs ++ ys) = n := by
    rw [← hcoords]
    exact primeCoordinates_prod ho.pos.ne'
  by_contra hno
  exact root xs ys ⟨hslots, htail, hlength⟩ hvalid (hnumber.symm ▸ hn)
    (hnumber.symm ▸ ⟨ha, hno⟩) (hnumber.symm ▸ hproper)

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
  private theorem rankNinePackedWholeSevenV12component_01Block0 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],39,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 352 0x2ead78dc4e917ef92dee7af0985f0ebfd8301d19ff2c7ed0b8ef9b68fe103daa8bcdacb060a95028601946c0303008903030533000701810102030203080500067101a70201000002b1af8f01c8b0c165e585038794a702a4c8eb051ef204911d000a01bc01020365f0f50484a7e508f0e6f30b84dab505d3c39d02faf7d10ac082ab07e7b6df081b9a03f1030200895acbe8b14ae68ddb0218fc03e301fe030400893d00107d010701000d7101020346a8a2a30195cce3f74f98918969cefca5239aa9b70515d603bb01ec1e0006390102033792dda6b922fdeecfbd2ceec3f5931fc790e9db40cfeec0bf29b7e68fb14ac0c3e69533a8bbb5870811c2039401e201a733001458010303040306003ce2e5e7348e8d8311afaf8103178a03bc01e503020089020304befda880df06a7d887e9bb06cebcc2baf5079c85b7dde907c2e9f2afa3051083038201db030200894800101201040302000f0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block1 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],39,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 544 0x76879ebbeb27ad8a93f9020aef028f01976e0303008903030519000503ad01070100055501d79aa701938ba30294caeb3183e101b2c3a905218304a317000833010a9f020100000bc6918a06d0fac30bda9fa806d7d4cd0a88c2bb0be0f9b203adc0e90585f7e0081ff8049a030200892f000702cf01d18acf02fce4e909bf9a9109c8f5a509cde2ef039588db0399f6a509d7be83081d8a0482240006028c01169eb0999d03edc3cff121f2b4f0df0ec3a8f9bb04ebe2fde90517fe03ec0284030200892400142201070001080400060801010200810000000008000d02b7010501ce0101b394e7d14ce4acb501d8eaf8a319cc8ee701a5d2dad5051afb03e00302008922e5bfb926e6f98543acc5bb7cb7dea70198fdaadd05179503ca01f13c000601e50103b4d9c8e702cfa5cbbb03eb9bffc507e8a18d029ccbcce501a3ded59703b8c280ef02bfd589a10816b403c301ee030200895dede6beb10188d8d6cdd5018feabed09b0199acf3fea3019e8e8ed5a701a0bedc80e901a59ff6d7ed01a7d0c483af0812dc03a26600065b0103030000040016019e0102030303060036bd87ed31b4e4e110bca1cb0318d503cb01ea03020089289f8aaa8b199f8c9bf70db583b8d92ddda8b7bd21f39fd49f0514c003af01e70302008904d6f9a3bf03a5e2d3bb078efadaa9031190039001e001a65900102b01030303f49dc9f68f039ea4bdf38b02f3a7f7f1c90310aa038101d7030200891f00150101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block2 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 257 0x201000501b201079f9fff9d0f8db4b107818596bb031bda04d61300060183010203020307000892d7dd0cdcbde70baab3eb0595c5f508c69ff303e3bbf9079495f702b1b1fd0822db04b10302008901baa3bd4fead11ace9b031fed04a10302008941eb95e73caeba9301abfbc0ad01aa91f79138dba7db051cd0049a030200897581a0af58b08e8b01809a8ba54a87c4f971f1c2930519970485029403020089018100060101125f01063101030302000a4901070100093f010901000d2b014f020100000500050101030800000001080700052601040100080a01010302000e2201030303030700010408000506010300810000010500810900130101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block3 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 76 0x52f01072701061d010700000000050016470103030200060d010000650300061f01030308000303008003030303090001041000081301590201000003030800010600810d00190101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block4 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block3 (.nil))
      18 196 0x201000701940100000203020307004ebd9ef9e3ab4dbde4e9a1b74cfe87e180bd0316c604dd1f00065301019ecff72896f74ea28903258304cc03020089020330ec90ef14f7be8b61afdfa506fd94d953b5b5f3051da204ad030200892db4ff9123fca5c535d482eb5983bdb76adb9add0519fd04a002a20302008951001501010b0601070100050f0100800303080500082201092001040100070a01091601081a01080003030900010308000608010107008104000609010303070300160101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block5 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 120 0x3030200086201083301010802000c3b01018b02010005000942017d02010004000635010527010501010309000000010600810000010500810f000a3c016b02010000030300800303080003030303080000005d020100000103008100000585f3e701d7a6cd0201f6b20df80303008932001f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block6 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 121 0x51701820100085101093e010b230107fb02000624010865010833010c3a0102d10201000500154701052a0107010103010006310109010011520101c1020100000600070a01050f01008002000b0b010303080300061f01030301927700820eb683ab09f089b10202b5a70fcf030300891900270101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block7 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block6 (.cons rankNinePackedWholeSevenV12component_01Block5 (.nil)))
      22 301 0x20309d605c600821faba921ab8924d5a926d58927aaa92cd4a92da9c92fa9a9083aa305a20303008903030203070001cbc7cec0a7af01cfe9c9a4aecb43ed9a95b7e501d1fac6d6b29945fe97c7bbb305139a04f95500066e0170d9fd0128bc04e603030089020309c5b98306a1c0c703979381099ae6e90c9cd0dd0690b9a30992a39703868bdd081ffe04c603020089030312aba7a7cd35a0e29fa13b89d6ddef42eaf286d746dbbfdb8b48d3e6c5a54cc4b499d94ebcdb83f30818a504a502ab030200896c00060101165f01060b0101845900820303070003030b00080f010000650201000600054301063b010639010901000d5101082c010801000c2c010c220103030800030300800303070b000512010800010504000c120103030700010400810800190101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block8 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],39,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block2 (.nil))
      17 421 0x2ba9bb8aabb68debdb8e9020cfc02a801a0730303008903030500031c000702880160deb6f129bae0d5209fbcfb0de8f5c704cdd1ed051bd3031800057f0103030ab293b6bb208a9db4a723d8f4b3f92af6a2b39d2ec4f9b2ef0516e703e020000502830180ecd79fd36e8a80e8ff24d8d5cdd503148703cd02801600060180010d019801b2c7a2db03adf9a09f0190ed8bc902cdb0c399018fa8b5b530a4aec303aaeff3f702cbebed850816ac03c801f50302008904dd8fd5d70dfcbee4930a9de2a5b10312fa03b501f00302008911f09edfa10dd1a088c513f2e0ff8b0bc1e0dd9711e3a1d3dd05109b039f01ee01b1030200897100110189010514010108008104000c01ab0103030600020323cbedff29a8ebfb0de2f9a90319a603df01f8190006440102035be696b744f0fbd363c3bc9d01a0e8bdb101bfbafdfb0514b903b501ee1f00065b0103b3a0dec3bd02dba2f7fad102afa484d69b030eea038c01e7030200891d000b0101090a010601000729010303020301b1f299dabb02e197988d8775dd8884ad0310a4038601dd0302008920000c0c0102030200150101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block9 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block8 (.cons rankNinePackedWholeSevenV12component_01Block7 (.cons rankNinePackedWholeSevenV12component_01Block4 (.nil))))
      23 299 0x2a7d3a68322e9f1f101ff87ec86058996dea704b29ea2a10489d2e8a403b2daac9e01adf0f88c0812ca02ce01a80303008932000604010601000701f40102030203070054bdccff0281e19ceb72a8fbcd55f5def901c8fae3c3052091049c21000601ad010203018cfaf7c55185f9bd5f91a18b7ba7f0a70189b397f50517a803f1028d0302008923000c018a0102032ac4b6c34da7d6ef5ed9a7850319fc03ec030200897cfef7d503dac2ba8101cdaeffeb0a99dfc7019e9693ab01e894ad9d02fc90e18103c68efaf30817ab03e50282030200894800084c010300020308a993e793e12be68add8502e386cd86cb07d1c7d1d9d70a88e894839d050fba03a301f40302008903032e001901010506010600030303030700010200810000010400811200170101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block10 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩],31,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block0 (.nil))
      14 239 0xabc96d6e7c702fab8dcc3810cefb9b8d5ad03e0eefd92a30dd5efd9a4cf04c7a59de1c50606b001db0188680303008907eb94d2d8a309b7d1f9b6e10392c5fde7cb0304bf01bb7f66030300894d000801ab010400040301828ad3c903b684ef8d0f8a8384af0313ed039c01da030200891292f0a4d3168ec099ff0686a5b6f107afc088d518e0f5bdc70510c0038301d7019d0302008944000a0c010401000b49010101008104000a3b0110d2eaa09113c89bbaf31582f488a446ae979be147e8efe99217f8a5a3860605ab01c8018064540303008904030400020300000034000d100103030303000c0101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block11 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 108 0x303030304000f010107400105018001080100144d01670100060d01064c015f020103000a4a0100010005040103030900010500810009001245010c01010a0f0100800303080500081c01030308000303010308001218010303080300070601010200810400090101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block12 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block11 (.nil))
      20 196 0x20100077c0100007e8c85a5c58b6282ad8fd29753fdc184d8dd03139804dd1900061c01148191cbf548b5c0c082e91891eaead6a30314c004c1160006290102010005400102033fc69cdf2eacdedb41e49f9568d3a0897c8ae0c3051acd049302990302008921000c01010a6401070100112c010558010501001028010181020100050007380106280107000000010706001043016d02010300070b0105010105060108000200050101030900010605000d1301030308000102008108001d0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block13 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨37,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 392 0x201000601a00181bfe7af01be95d19b79dccda901dcc0c691019887c29f051f8d04840302008902030323000502ec0133e3a5f9318fe88d11a18cd3018e88bccf6e99e1950519ec03e401fa0302008978a6e3a73582e3dfa3299ecdca8d11d6a19fe105f28b8acb0515cc03c101f20302008903030598e1a5b506ad9396a906f7ac8ee3030fd5039801ec01b00302008961001228010303060001080081000001020c000608010103008104000c01010601ce0110a080f09538f89ee4e13487d8b4b72aa6cbd3e325b685a3b90514cb03b001e80302008921c389fecb19aa9a95e724e0b6b3e93bcceeefed47838b8def05119a039001e14400065a0197cfa104b1cb8ae507bdc897b7030ecb038001dc01a6030200891a00066a0123e991f4e501b9a29afb9101aac3cb95e70196f08bb9af018d86abcb93018891bbd4857ea7dbe5e979b2ebeedb0810d2038a01de03020089079d94c0b70f8bddcf831588c3d79d0583f4c5810b80dacd9b050e8e02f901da01a4030200890000000003036400170101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block14 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩],39,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 493 0x6d28ae09ab5029baea088e70208cc01fe019670030300894be28bbad901068701d9018c6e030300897acad0faf734c4c7a2b311c1c2b691034d4844413f3e000701b3010a01c3010002030303060038cfc6f97da2b0f901affec2db29e0e5d35cbcf7b5051ae203df030200890e8c9ae3c108d481e50dfaf2dff70316ff03c901f13a0006680118a0ffd9972fb78af7d333a5b7bcdd3b8290c6f13ef0bd8bfb05169f03c101ee030200891dc1c2fae902bf94adad21c3ff8fa318c39aa08f37c88582850512cb03a001e74400050181010303de8b9cfb03fedce9c7048f85cfed030dbd02fa01e001a91900087f010e028f0106010009028501049c95818b01e7bfee9737b58cbcb94d95a4dd369ae1f2ff0511db039101dc030200892a97be96a544ecfb9bd90e87ea87b75297d9deb31bb2c8ca91050ee702f301d60302008903f7a7ecaf0396ecd48b0883cfcbd9030cc702e401d201a05f000a660101a990939a8301e5f0ae8eaf0194989cbff127a2daacc90284a0bbc8c501e9838b83db01b2c8a9fa870197aaf9b59d080ea902ed01d30302008905f8fef1d919d8efcabd0ce4a2edd313aef38b9f06baa6aeb5050c9202de01cf019e03025e00062e011038010203020303030300049f81b6fb010d8d02dd01cd019b030300891a000c0e01030302000f0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block15 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 237 0x201000501ba0102030203070001c096978f2db7cdd301ecb0a0f565a6fbe921e2a9a3051ff2049a21000645013a8cd7f521cba1c933def883031aa70483028c030215000c6401020310ecdbdd5febeb91018fbcb2df1ff9a3db4fc9eba90519e303ea02810302008903031283b496ff1feaffc4db18e1b8c3d50aceaac1c903c4e3c0c30512da03bd01fa0302008905a8eb8ad1010fab03a201f301b7030300895a000801010f5101050601070100054501080000004d020100000303000001040f00061a01090a010201000616010906010300810004000f1401030303030600010500810a000b0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block16 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 133 0x3030303060500065001050f010080030308050008250105130109260157020103000626010901000545010816010800010504001037010303030307000000510201000003030f0007460102010007100109300112360102e1c8dbb0a1b30103ef01bb018503030089030306000104180005060103008100000106008109000f0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block17 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 136 0x824017b0100081101008002000613016d0100061301086e01070000005f020100080009018b01038bd2b3058aeef10201cb9e0cd4030300891200060101102401050101030902000a2f01080100122f0169020103000c2a01030308000000010508000e24010a2a0103030080030308000303010300810e000e0c01010200810400090101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block18 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 97 0x52301122b010b01010a5401c901001f2001bb02010000050006010106040100800303070500094401019d0200091401090e0101810200060d010303080000007302010000030302bde3df04f0f4d50201f4c90df2030300891f001f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block19 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block18 (.cons rankNinePackedWholeSevenV12component_01Block17 (.nil)))
      22 235 0x5018301820203069e0593008202030a8f04e0008202030bd703e500820bbbeff672deb80d99b8f00aecdfd409d6b386098b9cdf07f4f09107a9d9ea08248d04dc030200891a979ecb01dbdef3d708dd8a99499fd19d69c0f4df051fe004c4030200892580b0c56fb78c9938f7d0b751df99d31b9fddf1051c9704b602aa03027c00170191010b060107010006460106180107010103090003030900010600810b000a520101890200082601010500810400060101051d0100800303080500090d016702010000030303030800000003030bfed8f70c8dc4bd0201d7af0d84030300892100290101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block20 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 146 0x801c301063b01018502000c018501052101000303090400124d01008002000c4b0108000000610500064b010103008100000893c1d506e2e9a70201c7b10cc50303008918001801010c1701008002000613016702010300062a01080100072401000001060081060008320110300103030303070003030800010800810000010412000a0c010102008104000f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block21 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 180 0xa180100800200071401b50201030007640109019f0101910200065d01053501082a010c91f0bd0c93f6ff0201ec980dd30e0008540114500106540100800303080500090b01000100060d01080000006d020100080005340101e8f7f0e501cfb292f70201d4a30cf80303008914000f010105120170630082030307000303030307000000030303b2f2a30597f9c10201bcb60c9803030089000000002800050801050100060801010300810400150101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block22 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block21 (.nil))
      18 104 0x30303030705001646010701010301070081050008560101d502068e03de0704b208a40284080108050200001500070a01050f01008003030805000628010303030308000000018f0201000003030587b49909e5e2f30201faa50e860303008922001f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block23 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block20 (.nil))
      17 384 0x602d801020307c504fa008202030af80486008202030c9603aa0082020342e7c3f14889bfb501e0ffe1bb01e2e0b5a74bcae78d051db204ae030200897c8a8cb929ae8493021a8b04a102a3030300894c001201f6010203060035d0db8134c3998533fcb8870320df04a90302008902030483b6aeb907bfb4929d01abe7ba93019bcbdbfb0598b8b8bf0391f49b91078ee0f7d505889cdaa70819f1048c0302008950d1b7f6b71182b38ef31af0bda7bd79f0a1c4f52eccd1d8d108fae9e2bf38badbf19b12e8f3fb890816fd03ff029703027d000c5f01020303030300020301899d89fd8b11c5aed2972ddf83a9d953abf49eb16692acd8dd6fc5c8f5f30182ac81b09f018bdf9dcdb50813be03d702880302008909ac9cedb30cdfaab391020fef03bb028301c3030300895500150101051c01060006c1c6ddf6e8fd0104bf01ca018b0303008903030617000506010800030303030707000812010801000912010b0e010201000814010303070300070601010400810400130101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block24 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 227 0x30302000a7201061601029502000801bd01080100080d01083a0108019b0101a90201040005018201fa8c9908e1aaf3020282950ea20d000a5e011258010285790300065801070a010d0f01000100064e01008003030800000001890a00063c0109f5a7c10bb589ab0201e8820dc30303008912000701010b2c0101906e0300061901030302000613017302010000030303036e6900820303071000050101061c01786d008207f9dbcf02d39ec50201bcfb0c9a1200061801000003030ad2e5e307cda0810201b1fa0bfb0303008900000105008100000102008122001b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block25 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block24 (.nil))
      21 209 0x30306e501b20600050184010507010801a20109e3021427051f10080404070a0c230126150510050216001601960103c70201000500055a010601860102c1020006420108df82fd02f580ff0202b6d60fd40e001701a901050e0106e8019100820303070000000303030005d31200122a01082401030302000c630102e7020100000600080a01030302000b1401ef020100000500060401008003030800000001c5020100000303028d01920082030301dd018a008202b0c3e1a565c1a0b7020291c90ed8030300893100270101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block26 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],43,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block23 (.cons rankNinePackedWholeSevenV12component_01Block22 (.cons rankNinePackedWholeSevenV12component_01Block25 (.nil))))
      26 249 0x601a8016f90e2812585cbab0202dcca11c50303008912000a018a0106480101d297f08b01b4efe58f4687fad901869593a901a69bdfd117ada8f337b3f59b01e6a8f8a1081aff04ce02c303022e001901e001820203020305cc04f1008203034dade4db11cd8766e9a7e94d8acacd409b9bff051c8304cd02ba030229000c019e010a6a010701000721010fd30228031401062405040404040937013b0510050fcf020319000741010005f103000e24010620010080030307050009460102ef020100000600050801080d01062a01050101030800000001c70201000003030b8da7b103d9e2bb02029c9d0efc030300891f002f0101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block27 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block15 (.cons rankNinePackedWholeSevenV12component_01Block19 (.cons rankNinePackedWholeSevenV12component_01Block16 (.cons rankNinePackedWholeSevenV12component_01Block26 (.nil)))))
      19 561 0x2fac6b88c0495e2e69b02ef99be8f02d8bfca9501b1f6a28902cd92d0980617b702f701b6030327000503b6010003030604000501c7010cf2ebc5b33c87ebf4c529e996868758fe96b5990410ad02cd190006039f0116b8b18ed92cdf8badc707bdbb84f31de495a3e1040bf602ac01a87a1c000601c30103030503000502bc0106000203020307000194ecc907f18b8504d984e904e0b2bf0b9f9aa301c8aca3088794870ba6c7f90822ee04b22d000602b001018898b4e1018ade87bd01e8f5eea3018c80f0eb01ea98d7d1051ce1049b030200890186f787a10199b38ce5019cbd8ddb01a2d18fc701a5db90bd0519a50486029442000601a5010c01fa012bdf89bf12dfcd9b069fef89031c96041000055c0151e7998703f9f4f0d101d8e8f9b548a2fde70419a903fa0289030300891d000601c2010303030013da86b6f31ec5e7de9f3a91c38cd10192bfa8c4e971a8f9e9b513b0c1849b018cf4d597e72efc9cb2cd0814b803d202810302008910dcc5abcb09c79aa6d710dcdcc1990eaaf8ea9d04e3d2f8df0510e203b501fb01bc03025d000c570116019f01020301f3eeb8f143cb92fd01fdcdd6eb6cd892f7249db0fd0514c403b601ee0302008903030695e191ad010ef3038d01e801ad0303008937000a5201020313c5a4f2f504d7aad9e90a96cfbfa3030fab038901e00302008911bfb3aaf316a2aab99f05eabbe3d118d3e680b5089bf7aae7050d8f02f501de01a803020089420006120110150103030303050500140101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block28 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 143 0x30303030104060006460173020103000a53016902010300105101650201000005000940010b52010600810004000d4c011244010801000623010701010305020005140159020103000626010900010304000a35010800010304000a4101081f0103030700000053020109000b1201020100081a0103030200060601010302000608010108008104000b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block29 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block28 (.nil))
      16 88 0x3030303060500050d01080000005705001415015502010000030307000a390105370102008103000c3b010303070000004f020109000c3601081e01090100070801142001030302000c06010103008104000f0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block30 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 126 0x303030308000000690900062b0106018401000001070400050c01077a010e2e01650100083c01096101073a010600810004000561011001010a0d015d02010300061f0107000000550500072d010f39010303030309000303090001040c000a150153020100000303080001030b000a0c01010200810400090101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block31 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 99 0x6350100006f03001415016b01000653010963010c24010800030301030081000001020c000e69010d0d01061d01050101030700000059020108000c23010a11010303008003030607000d10010201000a100103030800010500810800110101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block32 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block30 (.cons rankNinePackedWholeSevenV12component_01Block31 (.nil)))
      20 122 0x30303030605000513011122010537011315010a6401060401008003030605000537016f02010004000606010547010800000061020107000a45010493f7b709bfa3fd0201c9b70ccd0303008912001a0101080b0103030703000c12010c200103030200060601010302000c0e010102008104000b0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block33 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 205 0x30302000a0b010611010c7701080f01770201000400075701070000006b05000642010492a79105b7e0bb0201d9a00d8b0e00146201082b0106040100800303060500064e01870201030008130103030200050b010627010303030308000000670201000003030783d7bf0ab9eed50201d3a60cf4030300892100100101054201c1a68501c1cbd301c296ef01c2bcbd0401edcc0cb41500051a01c1ae9901c1d1ff01c299cb01c2bdb10401d2f30c8e0303008901080081000001022100060801010500810400110101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block34 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 102 0x303030304000523010701010b420102a702001416010289020008160100800303030306070005180101d10201040008130103030200050b010628010303030308000000018d02010000030302d0bda304f792c10201fcef0e900303008922001d0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block35 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 118 0x51d01000dbd0205ca530a021403a75901e02004810a050dbb020318000b2401062701ef02010004000b380102df0201040015110106150106010006010108160103030200090e01b10100060e01030308000000019902010000030306b6f1d50aa0a287020285b80eae0303008920001f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block36 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block35 (.cons rankNinePackedWholeSevenV12component_01Block34 (.cons rankNinePackedWholeSevenV12component_01Block33 (.nil))))
      23 150 0x53e01820203068204f800820203078904ef00820203099604d1008263c4b6b7778ee0f32196e7bd0180f3f6912afbfcdb051e9004c902b1030237000a0181010c29010701000b3f0101cf020104000d1301070101071c010080030306050005180101a102010400081301030302000d0b010303080300061a0103030899fbdd0aebfadf0201e69c0dbd030300891400290101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block37 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block29 (.nil))
      16 526 0x20303030600020300000a9dc0c9069dc58b0c83ac8f06ea93cd0ad8d8a50ccffad103c89db705bfbfe308228c04ac2f000601f4012daa84e70adebd8317ed8ae1031c900495029213000e01ad0101bd91a9bb03a8bbcd9304d59e86d11aa7c8dd018dbec4b101c78a829b02baa0fdef02f3ecbbd90820fd04a32c000501a1019c8de70eecb1eb43e5ddc9031ea204930302008917c3fdf5b967c1c28afd07ebffa79322c0c0d8ff2feae1b1f5051b9a048c0302008941ccb2adef70a483c18b15eee68fa54cdaabf7d968908eebf30517f603f8030200890c8cada4a1038a9eeaa505f7efcfd703159e03eb028f030270001002a3013ce5d29f01ade0efdb5998d0957eecafa92aa48fe3051bc703fb02871c000601a3010564011101010501c5010601eb019ef788e922b983d90183c4ade75a8581b701bb90abc5051aa203e801fb030200890190e7e9d362feb2d730a2cdf101cda8aa8d019accc5a70515fa03c401f40302008902030303034800074c014b9dd3a105cf87acdd1989f18b03b39fa4f701efd7e49f049ec69ec102dafedde90589ed988b08159d03bd01f103020089030306c2c5c989010fb3039401ea01af0303008945000a48010695beeaf107a194dfd507e6ffda87030e83038201e301ab03021a00061801020303b1a0dedd010ac702da01d701a7030300891400122801030303030500010808000a0601010300810400170101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block38 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨61,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 99 0xe13017b0201000400065301090d016902010300073201052a01059ee2a501dfcbb70201c2c40cb1030300891200150101050e0107000303008003030800030303030800000001040081000001021a000e1401030307000103008108000d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block39 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 77 0xe13016902010300062a010801000624010758010e3201132a0107320101030200090c01091801081c01030307000303080001020a0006080101040081040006090103030603000a0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block40 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 125 0x51301082001050101075201080f016f0100060f010637010000650300074301c08ec308ce81810201c9900ccc03030089110015010105060107010007060103030303080000006102010000030301030081000007d4d9bb0ad4efa90201b4e10bf803030089000029000e1601030307000102008108000d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block41 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block40 (.nil))
      18 138 0x1001ac0102bf020104000d4101fd01000a1e01060182010c7e0101bb02010400076201080d0110420101830201040005780190e09906b79e930201ea8d0dcb0d002078010939010b190107260100800303060500070101070601080f017b02010000050005010103080200061a0103030784dd8706b39d8d0201d5910cfb0303008914001f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block42 : (⟨[⟨3,12,true⟩,⟨7,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 370 0x2030303060500063f01820203059704f20082020307a704e00f000650010a9203fb00820303030304f5cd8ff508c79cdc890ab084c293031584048902a920000e6401105a0106cf04e80082020308bd04d60082020302030ba703bd00820392bcf49301ecbacbc503b0d6c9cd038be4a49102f9ab91b301909cedef7de3db9102d4b8ebf7081afd04aa02a646000877010c73010bba03b9008202031097fdf304d5dfc39f05b2d4d104d2938ae906f8c3a5f501e69c9b02a896b7a703bbaec4ed081bd5049e3200056701a8cacaa57f8dd6d903aaa29dff02ce84f59b2aaf9cf3018e8bb4d502d5c3e49903b99ffbfb0818c70490029d2c000e790102030303030002031ac3d4aed911e8d6d6fd26f7dd9db3248488d5bf0c81adc7950514ea03e7028e28000625010203020303030185b4f29db102c5b78ba59503a5b897e987030a8f02f701f703020089020303e9d583a7f343fef386df02e1d79d9ab50307e202e301f20302008941002d0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block43 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 192 0x10160102a7020104000766010b100101d10200065e010d0186010bdbfd9f07fafd950201fcbd0e8e0e000a5101154b0107130103030200050b010a320108000000018d02010000030302afc5b704ec959d0201e2f50db0030300891e000f010107060103030303070500081c0108d592a10affd7cb0201c9b50ccd0e00081c0106180106c98db90298af930201b8e70c890e000618010000030303e4898501a1add70201ae850bea0303008900000104008100000102008122001b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block44 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block43 (.nil))
      18 134 0x20008019a010a780106f70200147801038b02010005000b680102a3020006380107d494cd0ad4d8af0202a5ef0f9d0e001873010937010006d903000c1a01061801060100061901850201030008130103030200050b01062801030303030800000001cd020100000303069fb7b3028abd9102028bc70ec30303008922001f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block45 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block42 (.cons rankNinePackedWholeSevenV12component_01Block41 (.cons rankNinePackedWholeSevenV12component_01Block39 (.cons rankNinePackedWholeSevenV12component_01Block38 (.nil)))))
      23 101 0x3030303060500093e0101a90200062801062a01063501090003030900010800810a000a4601018902000615010080030308000600080f017302010000050005010103080200061a0103030780dc8106b1f28b0201ce930ce0030300891400290101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block46 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 181 0x66101070a0105120100800200071001eb020103000868010800000001c102010000030305fea3cb0a8db2d90201f8820dfe1a000c3c010a340101d27d008203030708000c2901053e01e388ed06d2d6af0201dc930d97030300891100085c0105010103070200054d0103030293d2a104e2eeeb0201be9d0caf1000091601f2fd9306d7fd910201b3c80ca00d000618010303070003aae8f9099c9f930201a0d50bf4030300890000010400811c001d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block47 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block46 (.nil))
      20 276 0x3030196af0408000501bf010889020d01ea029e10972101fc020201f0060a010c05021700055c01f2a09f09b486f50202cc8c100c000501c3010e01cf010d870208b606a4028001ee01d2202001813f201008040201d30f10080402020116050d85020b0518100827100801103a0b28030e050400370008019b01950242083121041f140a02100e030c05020000030306faa68902a8e2830202c19a0ff523001a4f010c9f020006210100800200095b01063a0108380102d30200083c0131c59fb70102a4b90f980a001a6401081201050a010005ab03000816010801000c1001dd0201000005000501010307000000028902010000030304cdbcb305cbbcf1020293fc0ee0030300891f00230101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block48 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨37,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block45 (.cons rankNinePackedWholeSevenV12component_01Block44 (.cons rankNinePackedWholeSevenV12component_01Block47 (.nil))))
      23 222 0x1c9b399fd0294fedc8602ae97f28903f7e1a2a10490fab8a404dcc5faad061986038401ba030300890303060003030630000556010acaa0ab03c3b5b902029acb12910e000a690102030200060601052a01820cd0a9dee508fad6e8f10cbe848aef13c4deceeb17888bf0e905189e04c502ca03020089000027000e2f01000002000c1f0122cacbef58c89fc5021ab304c802c10f00084901081d01070003030db5020100000a00051101060901000000000400050101030800000002d902010000030309e2f1db07a7f9a90202afea0fbd030300891f00290101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block49 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 158 0x303030300800303060900104001071e010a40017d0100083301776d00820303060700050101144401080100090d017b02010004000937016f02010000030308fef8a50b8dcef70201b3a40bf20303008919000f01010506010700030303030600000003030adbbfe303c995a102019f910b9a030300891e000822010aeae5cb07d59ff9020192810add0303008900000000010200811a00110101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block50 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 225 0x3030200062e010107008104000901d001cb020103000a4e010910019f01000852010742018b010006420109e89dd703a2df9d0201cdcd0cde0303008912001401c201070a0105120100800200060e010189020100050005390108010008240102b9aee104efb8ab0201bdfe0c9f0303008912000a01010817017f68008203030700080005010103070200061a01030305dcffc705fba8cd0201a8d20bc4030300891400083a0101b0fbd301b4f1e501bcde8901c0d49b04019add0b860303008902a3ada308ef8ba1020191dc0aea030300890000010200813200150101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block51 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block49 (.cons rankNinePackedWholeSevenV12component_01Block50 (.nil)))
      17 200 0x130f0100800200061101000100074d010901800101a90201000046d536fb17c707ed0401dc8e0cf5140006460112440100800303080500090d01750201000400053901080100082401079fba8b06bc91b90201aeaf0bdd0303008912001258016e6202000658010303030307050005460108e0d28d06fcc48f02019ae30b8603030089120008220109c4eaa50ba4f4f702018e810aca0303008912000a2c010e36010303625d00820303070900050e01061401050c010401000a0c010102008104000d0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block52 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 134 0x50601090e0101bb0200084b010801000a2a0101b30181008261e99bd90101d7df0d86030300891400127c010508010b1001018302010400091001094d01050101030700030006300101fbd8cb04daf0f90201a5bd0bc50e00061801030303036e6c008231868ef101019c990bb6030300890000000003030700010300812200190101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block53 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block52 (.nil))
      15 124 0x50a0100058903000b23010b65010c1001fd01000a65010700000001cd060006550102fbfc91098cd09b0201f0870de10e001265010a1501060401008003030605000842010508010c1001e7020100000500050101030800000001bf0201000003030886dddf02d7c9f50201e9bd0dc9030300891f00190101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block54 : (⟨[⟨3,12,true⟩,⟨7,2,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 289 0x20303030605000501e20140e6b2b702f7a795f30492c7c7d10317d104ae02bb0302008919000c48010203060300063501820303020305b504ad00821ed7d588cf16b0f3c2eb0a9d9cadc5129dc2dff90689ebcad305168d049602ae030200892f000e01c6010201000501b3010203059504b6008203033dc4dea5039c91bb9901aac483970194b6ffff0189b0beb302e4f0f39d02d9eab1d173a3bb9b081782049602a63700082e01062a0120de9bcdc323e08adaaf0af4dec4c125a182a0e50cb5d68af70515a30481029e03020089000000000303020302030303459684eccb02f0bef497d77aeaa6dd9d030c8a039a02860302008902037c94c4e9c1039bcdd489e5018999f1adf70309a30384028103020089030303036d00310101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block55 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 296 0x3030c8f021609140319061c0421143b0e02010e050c8d0203000003030abaa3c507c589f70202adac0fb52b000e330147d1020005080147d004020400050801cf0100062e010780b0ab02aae5b90202a58c0f9a030300891200103b010800030306f1020108000740010624010480fbcd05b1fccf02028eea0ecf0303008912000e0101076701080d01081001055201050101071801a380a30692d3c10201dcc90d980d000618010000030306ef8de702a584cd0201cfdd0cf612000816010b8daac50be7dfd70201c48a0ce60e00091c01030700030304e6ce8f09daebc50201afb90cb91300061601030303b9a5b309a188d1020196ca0c9c03030089000049ecb49d01bb97b2b318cee6df0189f9e4f5040181f10bc303030089010200813600290101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block56 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 297 0x501a0010518013f86e9ed010295cb10cc030300890e000b018001d801e3008205000a7a010b86a1af03d7b5e50202aeb20ff303030089120008240142fd04030005300106ae92890696aee30202a8830fa40e000f3001c401b800820500066e01059102010000030304fb98ff01d3ddd5020286e20eb31600072c01070c01064201081c0103b401a600826ebcd8bb0101e3860dc210000c1c0102df01a40082659f93a10101d6a80db11000061e010000030303030700030307c1b9c30aceba810201bfe20d811800061601030308ee8bd7078181fd0201a4cb0ce303030089000001a69df101acc5a701b9949301bfbbc904018dfc0c86030300891fd2c9bd0ac698bf020183ce0bef0303008903031dbfcdcb0172850bc203030089010200815500390101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block57 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block54 (.cons rankNinePackedWholeSevenV12component_01Block51 (.cons rankNinePackedWholeSevenV12component_01Block53 (.cons rankNinePackedWholeSevenV12component_01Block55 (.nil)))))
      25 184 0x30302000a1e0105e3d0d905fdc3d30202a0b310f50e00071e01073601030309e7c18103a2c0ab0202bfab0fef0303008914001b01a201053001070100050c0117bb0401040008018801040000000af90202461512091235200b1104010c05021600086c010080020008680104bf020100050007060108100102bf020100000600050101030800000001f702010900053401d8af9d05a4b8bf0201feb20e950303008911000f010111160103030303060500100101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block58 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 351 0x30303034cc8b4a30101b4be11f20e00051a0107660108ace3af0af29da50201cab511b00e00061e010a7c0106de80c7029faaed0201e99910bc0e000a240102d601e0008206000658010293a99108e9df9b0201f2ed0fc20e000a240106380107180181c0b50c8ebca70201fe800ec90d00061801000003030c90ffcf088cd3a50201f9890eb61200081c010303070003030bd88a8d0c80d4ef0201deee0e83140008160104dad1f901c8f0d30201bfa30de30e000816010bf99cf703fddefd0201a4ff0cff0e0008160107d7adc302c7e4c1020198f90ce5030300890000030305c1f0b5010184c50cb50303008911fffafd38d7a6af027a800bff0303008948a8c5bf51f6b89165929db56ee090870473e50bf50303008901a6baaef566e2fbe301d7d283f70197fad0e5046ba10bd70303008930c2fef341b995cd63a5c381749bd9db0464eb0bbc030300890303030301020081018b004d0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block59 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block48 (.cons rankNinePackedWholeSevenV12component_01Block37 (.cons rankNinePackedWholeSevenV12component_01Block36 (.cons rankNinePackedWholeSevenV12component_01Block32 (.nil)))))
      23 534 0x6ee9fbb48b30d6d1abaf24f8d3e6d957ae80aadf0411be02d801b10303008901f7bb9ae011d9cfb3ca020cdf02b601ac7c31000602e4010303050002030303060002030ba703fb00820cb19a8d05a7afe10490b3af06eec3bd01e2bacb05d7c78b4bbe9904c0cad90825a204c5360005028a010313bed4c70180f3d6d706bfc6ed2afbf29d01c9ecadb7051edf04ad030200895caaa1b301879297ff56c3bbb9019cc693a56bf7b6df051b840497029b03023f000e02e90106a181ed0bf4f4b7028b80cf069bbe8708a3dce309a7ec910bb08aed0cb49a9b08248604bc03020089389196fb40bad6df15be9cf503218a04ac3a000501b701a2f4fcfd7cd6da910383d188a1019cf5b39d29c7c8db03a3efe1ad02b0c1f6eb05aaea8fbd081dde04a4030200891a9eeded02fdcb9ddd01b5c9adcb0284c4ffab02ac82e89b3cc38f996480f88902fafeb9fb081a93048f029703025c000c01c00120bfe99557e3dcb93fdccec3031e8f04920302008903b8b3f1dd59e6de93048df3ddaf01afa6c9e5041b89048b028f2f000801830118b6ffdf30d9b6fb3cead2c90319c503fc028a1300055501b2839bd104bd96a6a96681899b5cceedef038daae5f701f0a3dc9d04a0ffd4a50383f8cacb0815ed03e10287030200890da9bce7970d96d1d69304b8bef7dd279e9ee0b11ec08c81fb0511f603c3028003020089020325c3cebf010bff038901f601bf0303008967002b0101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block60 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨23,1,false⟩],31,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block27 (.cons rankNinePackedWholeSevenV12component_01Block14 (.cons rankNinePackedWholeSevenV12component_01Block13 (.cons rankNinePackedWholeSevenV12component_01Block12 (.nil)))))
      22 430 0x37eebdbe8f20d2eadfa053b7b2fb8b3c9be09c9c040dda02b001a3750303008903030523000702ea0116b6c9bd9a9f0696bbc98fdb0fbf81d1d3d50a89d2aafae913b298b3bee30517be049b2300064501019ff3d99169baabcd018bbaffd301cfbca7df01f1bcfbe5051d9b04831d00055c0103018390deb33899badf63bafab912dde8f53dffa8cf05188c03ed02851d000e01e60104f4b2f5df02ffe495bf01d1bbd1f501f491def105968efffd45e99ba703e7e6bcb305b8e58cf9081ca0032b00056a0103e2ff9b8902e39193a503fad39afb01be98dfcf02a39a8fb302d5dae7a503badc978903ed9ceefb0819f703ec02820302008933000501870183c8dfb302c8c9aeaf02bedee69903ef97a1d902ab89d5ed03e5acd9c302a19f8dd703dbc291ad0817ce03d501fa030200890bcbdcd9a710a8c9e5a312d780aba103148203c101f503020089020308d9c9bcb106c8b5dbf509c2ccae9b0fb6f9d2e712b190a58d050e86039001ec01b30302008974000901010b1f01030306000303060006150103030903000e290103030903000812010201000a1201010200810000010300810a00190101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block61 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 82 0x303010704000729010600810300086301010702000f5d010538010500810300091b010a2f01062901090100050901010402000c25015302010000030307000c100103030000010800810800110101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block62 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block61 (.nil))
      16 130 0x2da9af86b18b0105b401cd0187030300890303061400071f010a59010a39014d0201000003030700075801060100060a01114e01020100052401030081000005000a2201081a0108010006380108010005160108008100000500091401800105008105000c1c01030300000104008100000a00080c01010200810400070101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block63 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block62 (.nil))
      22 715 0x2030303060050f985896683a6f51afdd78370c8b7eb25c2e7f90520b3048f0302008901a188c4ef01b3e78993018becce9d3bf7d8b113fd9dbb051beb033e0005019b0104fae2c7ad0b8af4a58103d8fc8cab0319c603e8028016000a02ee0105ccb1daf501c0c6fae50684fe978f03dec1f5f702cba3e5ab0281d4dd856eb6ccb924e7c493081af603ee0302008931eaae95cb02ebb2e9d7269bab96d92c93c8c29d0edbedc0df0518db03e001fe4f000802950145b2cb84b546adf8b1a946c2bff8e746ebcf87e3478096cfa10516bf03ca01f62000064f01208294e2e723e9a4dee324babcde8d25dcecdce126ae84dc8b0510a903a001ef0302008909d4d3a687f109dee4a285d50bf79cd2f7fb039fcc8bacc705b884bc9eed050db1038601e9490006760103030203040016010110038d0103034dcbf4fddf2ce9f3a7ab4fefd790d544f9d6c99916fdf298b30515b903b901eb0302008933889c8dc13bfbb4bcc51182ded9eb13febc949741f2efb19d0511f6039901e40302008903030dc881fc8318bda7a78f15f8d7e0c110efb8d3a50eaae98cd7050d8002f301dd01a86e000e028b0101db9da1bcb70185a6f39fa301a4f1f6cbad01cf80d0b0e501e487fda3c101eecbd3dcef0283d380cfcb028e96d788f90811aa039201e10302008908abce97d30cead1febf0f8a93f1f5030ed9038101dd0302008929a7aac3e534b68ccce90de2b8ebf7109eced1bf11bcd9c4a33accc38add3beacdfdc113f8efa9eb080cc902ed01db01a60186000c77010cb38ba6ad14c5ece4c106eccef6eb030db102ef01d60302008950d5d1a59b48d3b8fdc71af1f0b78936dcee83c1189be8a9ed08fba5bd8343a7a8e38f3486e5f6a5080bb902dc01d401a24b0008200104f8a1b987058da0f6830597e0d4c1030ae702d201d001a0030200891c000501010b250119f4f89f9ec513e2e1f088d70203e501b47d68030300890303051a000a0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block64 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 158 0x2f7db94bbc97d9eb1bec30205a101d4018c7013000801a70103b6d4d0a291e70103b501b07f0d0006019201060100065901080100104301550201000003030403090001040d00080e010403080300092001091c01800100060e0101020081000006000c0e0103030003000d3501082d0130eac7859cb92aa9e8c196bd2789b99f93bf0302e101a07a690303008903030500010300812500070101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block65 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 109 0x6040100800303090500092a016f020103000a4d0103030000030308000000010800810000010412000c47016102010004000b28016c68008204000801010c220103030403080003030800061e01030300000102008100000a000a120104030700010300810800090101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block66 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 92 0x30303030400070801071d010601000517010900010404000b2f01081801062e010108008104000b4801091c010a01010f1e010201000c1e0108120104030800030306000a1401050801020100060801010300810400050101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block67 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 114 0x30302000541018001000a24010a4601018f02000621010403080300051b01010800810000010500810a000822017702010000030303030900080c010403080300051301090100103001030306daaef51cf89a8916c1868709d2de83039bca810501aeb20bdd030300892000130101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block68 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 116 0xd1701080101064701051c0180030307040007290101970200062d01040308030005270100000303070000000106008100000104008112000c18017d020100000500050101030902000c2c0103031bba82bb0be2818713a4e6d903f680ad0bb8e5ff0501b3a70bf2030300892000150101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block69 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 126 0xd6701162701070101142301082b01062701090100053f010f760103030403080500051a01051601800303080400072301018b0200062701030300000403080000000107008100000106008114000c31017b02010000030309c9db8f1e95d1cb0398c9850a879b990dbec4a30501be810c9f030300892500190101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block70 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block69 (.cons rankNinePackedWholeSevenV12component_01Block68 (.cons rankNinePackedWholeSevenV12component_01Block67 (.nil))))
      21 114 0x3030303070500056d01080002000501010309020005170108000200061b010f4601084a010104008104000a3001159adde3168fcfdf1babeb8107afeff50ccc8b970501a1920ba3030300891e00102c01030304030700030301080081000003031000080c01010200810400170101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block71 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block70 (.cons rankNinePackedWholeSevenV12component_01Block66 (.cons rankNinePackedWholeSevenV12component_01Block65 (.nil))))
      23 138 0x4030303060004e083a8cbb4d30104a401c50189030300890303061b0005190106040100800303070500090101051501010400810400092b01040308000303030300000303070d00050f01010500810000010400810a000d35010303010300810000030302b1edf305af91cf1588f0b11687fca507ada9b705019df20b94030300892800250101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block72 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],49,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block64 (.nil))
      20 443 0x20303030500020301baafa0dd01bed38bf93e8fe09f3fc6aed301c1c0a8e10518ee03e101fe26000526010343d2aecfa712f8ecdda316c68fc58d1de0d594e121adf7fccb05128403b501f70302008903afc6c3b142cde3ff951abbc0eebb1699f6d5873a8acfccad050ee5039a01f0030200892291af9f10b3eb95fb0bb0bab505bbf987a908949dade3050c86038201ed01b6030200896d001002ab01020319828189d10783d29ab50afadcd4e70312c803b101ef0302008946a2ed9fbf1e8ef7fb9b17b6a4b5950ec08aad8d0a84fda98907e7b6e78703aca9e383018ee3a181080ff0039a01ed030200891fb0ed8df73bcdccafb30abaf9d9fd1f8bedb5b529b4a7a3912ec8c499ff38f0fe87db3e859afec9080d83038101e601b0030200890184000601890113e1cca09b04b9e1b7e70aee89b0cd030efe038f01e80302008905f7e8d5f5010ca502f601e201ae03030089000034fba48efd3ef0f5d09140c4c39aff2ba6a4b3e743ebdeb0db2cf9f1fed545bfabfbc92ecdbfc9c3080bfa02f101e001ac03020089040304d1ab8da1c301fea4e18eaf54e1cb84e50307b202b501d203020089020182000d0e01040302001d0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block73 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 117 0x303030304000e010105080108008100000500064c010a2c017f0201000003030403080a00052701060e010621010613010901000801010a180103030000010600810000010400810e00082801030305d0ffbd13e59c9101f0aabf1aefaabb08fab8e905019eb20b97030300892000130101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block74 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 201 0x80401030300800106008108000701f6018d020103000b7101050192010a0183010762010601c1010e60016b020100000303018a7400820befa3e9058b8fad189dad8301d9858f14eba2e50501a7ed0bc12600086b0114670108000200050101030900000001050081000001040d000f690104030403010400810800063401786e008205fbafcf0b9fa2cb01febac50df19c8904d0b48305019b8d0b8803030089000024000e2a01030304030700030301080081000003031000080c010102008104000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block75 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block73 (.nil))
      17 137 0xa7901066b01080000000400076f010f01b0016102010000030301030900066b010986f8eb19ccfbe717a59ed912d5e4bd10ae87af050192af0adf030300891e001651010c20010303040308000303030300000108008100000105008116000d1e0106300103036967008206000801010d10010201000a1001040307000104008108000d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block76 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 210 0x3030403080003030800051e01080081000001050081000a000a6801850201000400054c01086a0177020100000303019f7b00820dfebfd71bdbd18318f7e0fd13b080f110cc90eb0501b0910be52600056b01113b0104030700030303030800082b010701000919010107008104000617010900010404000963010a280117acea810eacfdd507e4a3ab1987a0a712bec5fd05019cac0b8d1a0008280106240119e88ed913e094bd12deeae310dc97af0fdaedd505018fb90ad1030300890000000003030000010200812a00130101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block77 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block76 (.nil))
      18 129 0xf040180030303000c01010f25010403080300091f01030100051f01010502000f34010501010300000403080000000a8302f902b802e6350401f101bf02f8090a0000000107008122000e3a01018702010000030301be0184008218a6daf10ab594d5129eaeeb03bcb1c70ba5cbdd0501bece0ca1030300892c00150101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block78 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 149 0x2000f7b010a5b018f0100142801064f010c260102db0201000006000804010a31010303020019018d0103030403080500072001060401008003030805000a2801bd0201000005000501010300000403080000000403010600810f000e3a0101a102010000030301f8018f00821a8397e306e7cc9f1cf9a9810cb3ffa50491aab70501cfd70ce6030300892c00190101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block79 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block75 (.cons rankNinePackedWholeSevenV12component_01Block74 (.nil)))
      21 169 0x3e8cacbaeeab03f1b0cbefc8b712badaa2b88dbd0304d701ce018d030300890303060003032500081f010303070001070600135b01063201000100080c0105040103030903000b0101051a019501000642010403080300052701000001070400060e01010800810000010400810a000f440105010103090200092e016f0201000003031e98cee70cf8a1e31499d5bd04a88ba10bc9befb0501acca0bd50303008925001f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block80 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block79 (.cons rankNinePackedWholeSevenV12component_01Block78 (.cons rankNinePackedWholeSevenV12component_01Block77 (.nil))))
      24 149 0x33bcfeaeabdb02f5b88e99dec902089901fd019b0303008903030600030305a80186008203030727001c1d01084d0106040100800200061f010b43010403080300072a010633010700000004030900010500810c000c450101a302010000060005010103010500810500092901030311a3c49f1d9089eb1a848d9513ec93e910e097930501c3fe0cb7030300892000250101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block81 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 319 0x30304030805000b2001051c010b200102af0201000500095c01008003030080040308090009350101ed02010400055501f101a8008216de97830e8ba39f11dbc2f118fc82951ccca1e70501dd8d0d9a1f000856010e1f010401000501be010301000516010601b0010001000c310103030382bae4b502b0d1e9a90180e8f6e705eea3c5e304bebad3a10501c4a10cb8030300892500060101062401098ea8ad1dfc97a10d969dff09fedd8b17cd95b90501b48a0bf51a00062401000003031ca990991995e5ad13c9eba308b1f78f02e5fd850501a9cb0bd71e00062801030301b60186008202b0e3fb0e86e4d70af7879904d7cc9d01c7eedf0501a08a0bc82200062e01040303030700030301990182008210e0f6911cf3c3e505cafcdb13e2d1e71aeebcad05018f9e0b9f0303008900000102008132001b0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block82 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block81 (.nil))
      24 291 0x501bf0107530181028500821185b2970bd2f88305d790dd1893f3e112988cbb0502a8870fa41f000a5301057a01f101bd00820303070800096e0107a10201000006000501d9010801c4010cf901cf00820ec6eabf1bfad18b0efeb48513baabc906be8ec3050284da0eab200010690106018e010fcb020502011017080110052a010c042f012f100112050fc902031b000a5e01048d0201000004030303070002e30e000644011194bb9b14b1c0f70fedcef906e5eafd02a1f8ff0501f6820df71a00227b0108ef020006310104030800040006110106000000000500070101030080030300800403080a0009350102b902010000030307fb01b8008210a2fbc50fd4e7d905b6a9970faddde3058f9fa10501efa40dde030300892c00250101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block83 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block80 (.cons rankNinePackedWholeSevenV12component_01Block82 (.nil)))
      28 495 0x1ef197e1c11bc99aa1e515b8f7fdeb0998b3b5f703889191fd0515ce04a502be20000c018401030100093a010634010188f6eb956abc8e9965b2a9af5b9edfdb5694faf1051b9604ac02a71c00064c01084a010203060300063f0182020304e804ab00825ecf83bd03beddcf9901dd8bc7c702abab9fbf02d2bb8bbb49d997ed70e983e903a0dae3b3081afb0497029a0302008939000602d101020306ae049b008227e8dde92496facd22ae88ff0319b804870295030200890000029cc88f9304b3fcfcb303fbb48cd901e1da9ecd038aa2ada501a991aef302d1d9bdcb70c8bf990818df04800292030200890184a38dade168bce5ff852c8bd9e4cb13aaa4bed35ac9d2a7d77e99a99c991e98c68d9d41e89d81df0814a603e0028b030200890403028fc18a9a87039f82fe86830295dbe2e681030dca03a3028101a2000601a30104feaae2eac303dcd4e3bfaf0988c4abcbc108d2d2abe7e502f0f0e3f7f7050ad202fd01f6030200890fa29a9bcfb90bb2de81cdbd10b4f4c6d593178d92cdb4db1ab9a1d0e4bf1c8fa992bcb11fbbb895ec952191bfd7c4870809ee02f201f50302008903031fecf3d1d7cb1d86b5b3e2d716cc8d8be99902819bbba5f109d7bcbbf69d1fbea6e590b3039d9493fcdf1983febd96f50807c902de01f003020089020301a300350101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block84 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩],33,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block63 (.nil))
      21 574 0x30301c38583db010ce302b601ac7c0303008903030203030319000f03950105018201040000002598b8c1f30ff8989c9f31f5daafc705a88889b527a5ca9cdd050ab3029801a07603030089388292cea104e0e397fce503dbe8c2d4970307aa01ef01967303030089020301b0e1dadeef02f091eef1db3af5f3caa5028394acfb9902e7a3c9d3d305059201d2018b70606e000e58010403040003031092d0d6bb13c5de84c706c1f4d6ed0313cf03a601e4030200891df08fcbc51684c3baf9128eddb2d30310b2038701dd03020089020306ebe082b9010bf202e301d701a403034c000c7f0147d282a8b3028aff8bdf5ad3dac59143bc8490f537f098f6e7050fee038001db20000601850103b3fbe78bd108e18ec9fbb506e7fd8eee9b02f5da98d3e77cc8ddc6cd050bc002dd01d4030200890ea5e8e89705a7bce5bcd304e1f8a2dd07f488a3e6f102d1adb6ccfb0509b802c701cf4b001201f70111f9b8cae707d8cf8de31bc2f681cd02c89aafa116b2c1a38b050c9f02df01d0019f0302008903032800090101090a010501000701ae01030367aaa4d2d773e9f983d322b8e1c69d7a89e39c9128d8cbdedb050cd102d701cb0302008918d1f280f71aabdb97e308e3f3dda1030adb02c901c7019903034000062a0116f696d6cb09e9c0c9d7158da098f903a395c39d0ec6f592bf0509e002ba01c1019622000a3b0156ede2fc8d48ffc3d3811cf9f6a9af0bfb81ffa74288b3febb5d8f8cfe851682e6d4e93189bfd4b30809b702b401be01950302008935001d0101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block85 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 117 0x5010103008003030706000a3b01063501070000000005000f37015902010300063301030302000a1e010c430100800000030309000009000621010b10010746010e2a01052e0105008100000500082001030304030905000b0e010403080001030600081201080601010200810400070101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block86 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 89 0x303030300800600050101111d010901000623010e6101081a010403080300061401070100052e01030100080e01030302000e20010a18010800030301050081000001020c000a100104030700010800810800090101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block87 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 105 0x303030304000b5801054701000303090000000403090001060d000c5e01018702010005000521010734010701000a400177020100000303040308000b0005010103008003030800000800081401000001080081000008000a0c010303010300810600190101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block88 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 141 0x61301008002000b0f01050101030702000968018bcba539976fb3c301a6f0d90401a3ce0aa6030400891600050101061d0108008103000c17015b0201030006180103030200081c010a1a010403080300084401102e0183eedb708f9f01add9e1669fc101a3ea8305019de209ef03030089040308000103008100002500080c01010200810400070101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block89 : (⟨[⟨3,12,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 498 0x1d9cba9e902c298b3b548c3e3a30291eb9bf302f6bef89b1896cbe17ceaa88904bfe6b0eb0819da03ea02810302008913b9aacd4bd5dbc938d2daab0315e603d501fc0302008927b693bbdb24ae839fef0d9286bec922e9fb91f90bcdfeb0d30512d203bd01fa0302008919dad186ad2087d589c1218f95dfaf239e978b8b24a5d7e0f9050fa503a101f3018b000a01d00104cf87bebac701fda7e3f4c354b7f6d1c103088202cb01e018000501860197fcf4de850c86cafa85f90b84c694e5d70980bccaa59307feb7e584f10507b702c101df030200890229000502bc011c01ca0135d9af8b34c6f3f733fdd6ad0313ec03bf01f40302008943f3e5dce51d8d87839948b989eea709d9d7d6b33585dac1c10510fd03a801f23700052801b3f2d0a7b306ef95a7d9df05abe5f49b9102a5878d9df561d7d9dfa7050df6038e01ec23000801b501020301a699fb9dd9028bb2e4f89d02bdff99e5bf0307a602bc01d903020089048f9fb9fcbb08e682f5d48706ebe5e9dde902f7abd1f1ad7d8ec5fb8f0506e102b301d803020089000000004b00186a01030309bddcc2a7079a80bebb0abe98e5c51186c9b3d914aae1dae3050ce302fd01e501af0302008907abd4ef9909f7c6a79d0aaeeec5f30b9dbf839f0bd4e7a1f50509cf02d901db01ac03020089030303035200170101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block90 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block85 (.cons rankNinePackedWholeSevenV12component_01Block88 (.cons rankNinePackedWholeSevenV12component_01Block87 (.cons rankNinePackedWholeSevenV12component_01Block86 (.nil)))))
      20 78 0x40303030505000f2801071901008002000d1501040308000400050101030702000b2a010300810000030307000e0101122601030301080081000001020a00060801010500810400110101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block91 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 164 0xa018501090003030900010700810a00195c010860017901000613010c5c016d02010300064b0101d783ff01d9f6f6bb01ae80f7c90301a4940bb014000a5b01105501061b0105010103008003030806000a3c01030304030805000730010dbe8be91793fced18e2a5831bfef5af1dcd9dc5050197d80af803030089000020000e2a01030304030700030301040081000003031000080c010102008104000d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block92 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 197 0x619010080030306050010018301070f01070101077201060100076001178084bb0e99e4b71bf8a2c91980ed9d08aaf9df05019af40b8703030089000000002200115b0184cff10192b3a701adfa9301bbddc90401ae980ad003040089040307001d00065b010a15010403080004000501010308020008120103030200064601030302000c01010536019d959b01b2c8d701b691a101bda2b501c0eaff050196b00a9c0303008901021f000a18010403070001030600060801010800810400090101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block93 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 228 0x87c0103010005018701175b010801000601dd0193020103000643010401000c4d0110a6d4d11482b9c50fc9828b06d69397029cdbdd0501b4a70bf61a00085e01145a01080100075a01008003030805000c410101070200060191017302010000030313a694a710fae0831adaa7ed0fe585f119c4cddb0501a6ce0bbb0303008925000b0101071201040307000400050101030702000525010303038fbee10eafb09515a88bab04e590870bddeb9d050193f20ae6030300892000082601019ae5fd01a3d2db01b5ac9701be98f5040187d80aac03040089010200811e00110101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block94 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 100 0xb6901062a01e10100142a0114240102b70201000500072901062301175d01061b0105010103008003030806000601010612010403080300052601019902010000030303035bdf88c37e99ecef018fb79f850301c4ba0cb90303008921001b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block95 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block92 (.cons rankNinePackedWholeSevenV12component_01Block91 (.nil)))
      18 77 0xc2d0101b702000a2c01008002000d2a0104030803000f13017f0201000005000701010307020008230103030303018f88bbf13da899d514b888c70301a8e40bc5030300891b001f0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block96 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 161 0x51c010859010712010189020100050005450104030803000a30010ea498e11bebe4f51984a9ab13b5b29710cdf6cd0501aca10bd41a000c47010a1701040307000400070101030702000a28010d82c1d705ca9c9318ceb6fd01ee89b114f2a49b050198f30afd1a000828010624010cc9a9bf0185d3eb18bbaef50abe81e903bfaba305018ca50ac2030300890000000003030000010200812a00130101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block97 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block96 (.nil))
      16 160 0xf11010b2b0106010107018001101401a90100061401066a01070100065201930100086a010299819da921c6a3ad01d5f4d6cf0301bfd50ca6030316001a7e01030302000a0401008003030600000700061801cd020100000500051c010612010814019f020100000500050101030403080400052701018b02010000030304dc94b30ab6f09d15eca7f11bc783db0401bab50c90030400892200190101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block98 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block97 (.nil))
      18 115 0x2000c520103b502001b1c01f7010008360106040100800303060500075b01028f020100000600061e01070101081401c5020100000500050101030403080400052b0101a70201000003030fbdac9513d5a89919b7afe706c78db30ca995810501cb8e0cd40303008926001d0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block99 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block98 (.nil))
      19 115 0x50a01099b02000e1601050100051a0106ad02010000000008000606010303008003030607000a5501061b0103030200060f01080100083c01050101030403080400052b0101db0201000003031dfba48b0493cab709feb6d915d48f9d1bbefbbf0501df8b0da20303008926001f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block100 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨47,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block99 (.cons rankNinePackedWholeSevenV12component_01Block95 (.cons rankNinePackedWholeSevenV12component_01Block94 (.cons rankNinePackedWholeSevenV12component_01Block93 (.nil)))))
      22 82 0x3030303060500121301082d01008002000d2b0104030803000f1401019b020100000600070101030702000824010303030370a2e9ef01ddf1928b0294d8a6990301b9b10c8c030300891c00270101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block101 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],73,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 135 0x30304030805000713010867017502010000030303030080040308000010000947018874008215dfd99314a5caed11b1aea10ff79ffb040198960afa030400891e00183e01084801080e010104008104000a1a010636010a2a010822010303040307000303010800810c00061401050c0103008100000500060a01010200810400050101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block102 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 170 0x6170105010103080200070101074c01080100052f017902010000030301a37c008210ee9ca518cd96990fe0efa71cbcd39313d0aca10501a5e60bb826000c47010a1701040307000303030304030303070d000a280114e39bb31aa3f19f1187ef811d849c9513e899f7050193960ae31a000828010624010fa6aedb06c7a6a719afdba90297e28d1580978f050187840aa9030300890000000003030000010200812a00130101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block103 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block102 (.nil))
      16 153 0xb13011001a201081a0101db020104000a7301070f010e75010701000c66010294ccbb9d1fd49df101d5a3ffbb0301b8be0c881400110183010d190100800200061d010107008100000007000a190104030803000913010301000a13010501010300800403080600082e01030301c40185008203a089d31bbad39f0b9c93e10993c6b517a9b8c70501b3b70bf3030300892600190101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block104 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 253 0x3030403080500071401030100081401a9020103000601870100800403080500053101019302010000030301d60189008216c0fddb1b82f6e71be3a0a91da3f3ad1e849cef0501b68e0bfe28000c45010a1501040307000400050101030702000a280108aea5fd07f6e0c102e4e1ff16f596cb11e398890501a1d30ba51a000628010826010303756c00820186f9eff501bc94e0893edca083030194a80ae8030300891e0006560103030dfefdb11383dda50ee6baab06abf4b7028ed1bd05018bd60acd1c000826017a7200820594a4f306c784cf0bedc7c116bacda51be19097050183ec0abf03030089000003030700010300812c00190101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block105 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block104 (.nil))
      16 167 0xa018e010d41010a790107010006018d01bf01000c018d010c120101dd020100000600050101030702000c7b0101d3018800825eb6e9a301d69ea48f02929281c50301cad00cd21a001c0194011004010622010e6601029d0201000003030403080b000811010c150103030080030300800403080b00082e01030302930193008212c3a58d1dd4c5d110a7f29f1482fd8b06d6a9d90501c58a0cbc030300892600190101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block106 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block103 (.cons rankNinePackedWholeSevenV12component_01Block101 (.nil)))
      18 185 0x303020006040100800303060500066001ad0201000003030403080003030d000f0f01050101030602000a018c0103f6a3df1387bdfb0bb8f1e51ad08b891381bef30501a9a90bc7030300891e00100101055e0183c6f501a7cbd901adccbf01b9ce8b01bfcef10501beb20b8e0303008903030403070003030303010400812b0006280118dfa29f0ef9baab1cc2d79519a0df9908b5cab305018af00abb030300891e00081201030300000000010200810a00190101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block107 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 229 0x30304030805000757010801000c4201040308000400050197019f0201000003031392ee9d159ec4c11ad3f0bf078a96eb0cbfc2e90501bca40c9821000c45010a1501040307000400050101030702000a28010584e2bb13c4c6c715f9ecc91ae4b8cd1d99decf0501a7900bbd030300891e00087001030302b6d9b305b19b8f158abef11688d4e507adc6f7050199ac0aff1c00063e01000001828af30190b6c501ad8de901bbb9bb040190b40ae30304008903030e8c9ab50ab1a4d90eeaeed717de82d31c97ccd1050188a80ad603030089000003030700010200814600190101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block108 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block107 (.nil))
      18 170 0x30304ff020106000a7201092b01070195010a140106019701fb0100067b010657010701000a360105f1b4b50b9b80890c8cccd70defe5f30ee1b2c10501d1c00ced1a001a019701060601063601050a0107280116690102d102010000060006200105010103008003040007140101e5020100000303040303030403080f00082801030312d1d9cb07feb8d710acd98902d4e89d0b8388cf0501cbe10cd7030300892000190101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block109 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block108 (.nil))
      19 161 0x18b1020005080118b004020400077b0106018e01056601030403040002fb070006600113a894bf1dffe38b10c9c2851491b1c906db90c30501f3ec0def1a00120184010a430115e5040104000616010ac902010000000700091c01081f0104b7020100000600061b010501010300800304000e0f010403080300082401030303030289ecf69101f4a1be9551b5ea870301de810d9e030300891c00210101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block110 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block109 (.cons rankNinePackedWholeSevenV12component_01Block106 (.cons rankNinePackedWholeSevenV12component_01Block105 (.nil))))
      22 157 0x4030303060006000555010008d1020181011f1f1a06100804040105051627190f111205021a000a1401061c01068b020100000000080008280100800200051e010000000300091f01b1020100000500061b010501010300800303080600060101051201030403080400052d0101d9020100000303039e01a200820303029589cdc71feeb88301d5acddc10301d6dd0d82030300892800270101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block111 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 404 0x3030bd30204b3029d01c10501f2028820029e0201e020010c050bd10203000003030581f9bd0ad4a2b315f8f49f1bcb9d95040286fe0eb303043a000c3f013a8702000003033a8604020000040307b70201000003030b8da5f711e5a5c303d9e1fd05f78cc1169ffacb0501ffe40e9a030300893500104a010800030306dd0201000004030403040f0008420105ed01b200827cfc83c101b7f18d853da5d9d70301ecad0dd419000c3c010c340104030703000701960100010006018d01029d97b5877a9ca98328dee3810301d1e60cee03030089170006010106240102b39adf12b3f0fb0af7eee51ab49c8912f899f30501c0bf0ca91a00062401052201fde89305f7ca8f1ca299910c8ed3f50484f1a70501b5a40c89190008220117c29aa901b1fd8d11fceed314dea08f06f4e0850501ab8f0bfa1a000828010303070003030bcfc3bb1ad9e4f703efebe91384dced1acf95af0501998e0bd00303008900000303070001b0ca89f101baf1cfd501bccdc5fb01c085b2c701c1e1a8ed0571ad0ae203030089010200815000290101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block112 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block90 (.cons rankNinePackedWholeSevenV12component_01Block89 (.cons rankNinePackedWholeSevenV12component_01Block100 (.nil))))
      28 385 0x203030306002cf0bbad011df904b402a4030300891500092b0193dbd5ad5a9eea91319ec78f019be2e7fb72e2c4f9051cfb04aa02a10302008920000901b2018201c1a7ccd370b1c9df40b7eef101afa8d7b57faefcc7051dfd04a60298030200890000000003032fafa0e10194f1e3c55ae6a7bb01c7d384f7018dc7c8ed05189903fb029046000501e80190ee9af705e2e1b0b30ecc8abc910313ec03db028915000c01e80101babea0cbdf03b0f1cdfcbb02b581d1bae90309d202ee01f31900061e012b978cddfd02bd95c8a39103c694e685db0307b302da01ee18003801c90102030303050001b3fe91b101b291e3913bffb0bb3bb0cbdb01b0f499d1051fe60499028c0302008970bfdbd925bff3f3021ac903f2028403040089030311a5d2f1950ac6c5c0a11295b5defb0313a303c401fc0302008907afd5b3bb17c2f88f8707ebd2daad030fe803a801f66d00062401020302030303028bf48aeac31ac9dde4af01d6e0cfa1e50307d702c701e10302008902032400330101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block113 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 365 0x30304030600030304a1a4bd1399f59101b5e1bf1ad69dbb08f289e905018d800ac60303008926000601840109c1b0f915b9fabd0395e5d31bb69f9f09928ab5050184e50aab1a0008210111f1d4ab03a99d87108cd7a90b9f9a9d1882d4bf057dac0a9e190007270105018301030318dbc0a11bfc8185089ec08b1dcca1b709eee0bd05709409f91b00083b01107d010a01b6011481c9f119fa859506d5edfb1cf6a2e709d28bcd0579eb09f3190006210103030fe4c8b302b5f3af0fb2fe810af8e1d517f5eca705738109e703030089000004030303070007f8cbe903b3d7ad7292f9f301919d8f6ff0bfd50566f409c440000645010e01830101a088a77c9a9b769d996aa39564a693056eba09cd030300890303070020a9c8e9e51ac5fbf6b917d495bce30362ea09ab31000a3201083001070036b3e9b3af17a8bfbacb3fb7a7dca507e2eabe992ff1d2dff30560f4099f0303008901022600080c010303010400810600150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block114 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 368 0x4030a990203f403a104f901c301c102c0202108050a9702030000030308ea01ed008211b4fbbf14a6ced11a89f4f51cfbc8870401d38a0cf30304008900003f000a36010401000501b00103cd02010000030306f4c2a518d7adc902a6ebb712aecab31ab2b9f10501bbae0c9422000629010a270103aa01a300827fd4feed01b984f8e13dd6fdcb0301abf40bd219000629010727010302d3019e0082019bdd87a90199cfecad0198c99eef0301a1f20bb41c00082c01030303f101b000820303029e019b00826fafb18b01ddbfd5970294c7e79d030198e80ba624000630010000040303030700030302c901a8008210e6cfb102edd1e519efe69b0b8babe703d98ecd050188de0afe03030089000003030184018000820303070060c6a8f360fdf79f618799d16199deb561a380e705659d0a960303008942acd69f2fc6ae9b26939a99035dec0a82030300890de587cd0ff3b0e933f6e4f30358b809e603030089010200810187002b0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block115 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 348 0x303188aaefb0ed588f70883baa91994cedd12c3808f0501ddd90dce030300892000083201149d040300053801068af29d18aa8ba10283d0df129fbefb1aadb6890501d9830d8b1a000638010a360104010005019e0104af02010000030308e8dccb10e7f3e70d89da8905cda6cd01ef8cef0501c0d20caa22000828010624011cbbf7c303c1c9cf09bed2c115b8e4a51bb5ed970501b0e00be71a00062401052201abcfa718e080b3098ec58d08a080911782f6bb0501a6ba0bc919000822011bfee9e503a7b1b91dcd99d715b086f311a1bdc105019d8f0bba1a000c2801030315fe9fcf058a86bb07aa8ac50bea92d90e8a96e305018ccb0b9203030089000003030303070042b08add1cb996f10197efc69f09bddcfb0184f48ca905688a0aa90303008909e6919120efb9e50afabdf70360be0a940303008907a491eb218ca2cf0b848bc5035af709f7030300890102008175002d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block116 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 421 0x30315d9b99116aac08511afa3cb07b8ead702bdce9d0501cbc10e9a1c000b2a018e02c400820cadcfef09d1f2bb18b2918517be9cc907ea89c30501c5f70e811f00062a010501a601e50295008215b6c5890dc3b6fd0792978318e488df12b2e8e50501e1c20dbc1f000a5a010401000501a401088f0201000003030b94beef11e8b09b0dedd09505f8908901fdb0830501cc920cd822000828010624010daffa970a89e0830ecc8ecd17d0ebe11c939aab0501bba70c941a000624010000030318f1d8eb1c85c2b708a5f2f91dcfb79d09efe7df0501b0b20bf41e0008560108e101c500820de3b1f112f7f3e504cbe5fb06a7fbf716b09fdd0501a6c00be62000062e01040303030700030304a401bb00821d99c0931df280ff1e80e1911e9ea1b51ead81c7050194fe0b270005420100000303019001860082030307000f92f5d93e8cbcdd0186e5e9f355c9a09f019ea2cdb5056ea60acf0303008921acd0ed17ecde9134c6b4fb03669f0abb03030089298fcdcf2fcccec30feeefc10360ae0a9d030300890b8ad98517fbe9b70258cd0a9303030089010200816c00330101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block117 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 488 0x802a4011aeff1f914f3bc9708fad0d302fe9af10401ade00fcb030418000824011ce1eaa919ae8bfd13dcded308ba83ff02e8d6d50501baf80f921a000a24010f8883b717eac2b30582d6bd1c9be1f109b3f5fb0501bfca0ef71a000a240113d8d3f10ce4ab8506c89bfb18c4afb712a8a0ad0501c9ae0ead1a000a2a010401000501920110e5fbd7149dcaa30fde8f8d06df98e1029fddcb0501d6e70dc31a000a24010e9491df0ab4d7eb04dc85f517df93d91286c1e30501d4da0cfa1a000a6f011bdfd7831da2afaf1dc2e8e11e83dbc51ea494f70501c8a80cd91a0008220119b7fcd906c7aead12cee4e30ca99fff18b0d6b50501bd8a0cc91a0005290105060107000303030305ea01c500827badbfeb60a7bdd701eaeab4dd0301a9970c9c0303008900000000030301a4018f00820303070053db91950181fde0bb1bf3db874a96aaad047da00ba90304008933bd8de51fcf9ce93791f4c303748e0b9203030089059ac1ff2a99adfb3cd8e3f9036db70af30303008913a4daad1ad9e9ef0264ce0ae9030300892ba6a9b307d992a71bf484e5035ccf0ab903030089030301dad0c1eb01c4d3f08f48f095f941c6d08501b680e4a70551b70a970303008920d8c980e502f0bfb4991af7ca98b3034cc609ff030300890102008101db00470101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block118 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block117 (.cons rankNinePackedWholeSevenV12component_01Block116 (.cons rankNinePackedWholeSevenV12component_01Block115 (.cons rankNinePackedWholeSevenV12component_01Block114 (.cons rankNinePackedWholeSevenV12component_01Block113 (.nil))))))
      30 298 0x4030303060004e0aeddda97a10106f901fb01a103030089030306000303041f000501a80102b90201000003030303039601a20082669de09301d9cab2bf0293a0dbd50301ad910bd80303008928000601010624011ca3e9ab07e3a6871dd9c4990cdd9d9d049f89df05019eed0b991a00062401000003030fdc808f0b8aabdb19c1cbe517fbdaa907fec8e3050195cd0afc1e0008550102c801a100821994818d06b7f9b112c2e69f0ca48eab18aefb9905018d9b0aee2000062d01040303030700030301f5019a00821492c3f71eadaea31afeb7dd14a0cad110f1d48b057ead0ac7030300890000030316d9ddc50194df8af948b8ab9772ba8fd32693aff1055dc509e40303008914d4d5f938d2858d29978cbf0356db09d103030089010200816600390101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block119 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨47,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 498 0x8c5e7b56bf68da953f8a6e723fcd9e30bfef3a10575eb108a190006300103030403000801aa0105240116f9acab09eaeeb71bf6859903a3cfbd15aee69f05019bf10ec11a000b2401aea9bf0c93ed9b13cbc9850486cf890bbeaaf305019ef20e9c19000a24011cd999fd10d2a4c11deba9df19e982cb08cdd6990501a1e20e8b1a000a2a010630010b9bc5870dbfabe31881b88d0ed19f911993abbb0501a1880dd81a000a320101bc01a00082030307000303030304e2029600823fa1b28501f4a98a9901b6e6fe9303019d9e0cd7280008029701030306e3ced914a4879d16c490d31b84a3bf1da4acf5050191e10cbe1c000601f30118b2b7ab3cb4e99f2bb9e2dd030189af0c9b0303008914ca90bb017ea70c90030400892ea296b71ed89bab3cf4dbe90374a20bdb3400060187013be2f2d701e7c3fdc313f6a69d4d96d4c169e6ebd305669c0bb4030300892b82d3c93687d2fd0eabc6c301b8a0f7df0190c4eba505608c0b9903030089040303030eaad5fd0150de0ad70303008913bcb5b713d5c0f5024bd50ad00303008905f8faed990146fb0aac030300890bce8ae29b0fc1a9f5e711baf9bfcd0344e60aa50303008903030ac2f3b7cd1fd4cbbfa1179cd8c18b033ea60a910303008910ad86d2d90ce1e5ebdd1f8eeff59f0337cc09eb0303008901b700590101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block120 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      52 571 0xa019d0117f611be008203033b8509c3008203030403070001b7abd7f30161870feb1e0006130106bdf2c70294d0ed0272d90f960d0006170122f1f29b16ab9fdf29f4baa5037bcf0eef1100062001599bbe890fd2c9ed0187948dc339f6aaaf13a7b8e5057cbd0edd1a000627010403030307006bb08db345f4d1a723e5af910186e6fbdd64d7d9c7050185940ea821000b03a501820303070029dab7e165a495854ee39ecb21e1b1d70ba0bb9d05018fb30da11f0006180108b386d529ea83893ac5c1a3030190c50d8712000644013b98ebcf19af9beb08bab3f9030196920ce20303008909bee69d0da6b2cf02018a870cd62400050282010306ccb2bfe30ba7f6f5af07ddbbb7c5037f8a0c9f150006029f0103030189fb89f301e6dcaec701ce92a2a1019cfe89d50184b3fdaf056fdd0bf60303008923f2a19901a6b9a6c701b299e7933bb3a2b10469850bda030400890403030308cc90f90158a00b950303008915a4a2cb21b9bf890252da0b8d0303008908f0e2a1579bb9c51d899397034dc80ae80303008927dbf6f7028deda08301d1f1b5ad59f9e0811dfdf5ab054b990ae10303008914d7baaf0148f70ad303030089549aecd1e95fe9a2a9ad61e180cda365d0bd958f67c89bb98505448c0acc0303008948baa08ec51f86d6f3f93d8b85f4d70aacf2a6d328b1a1a7b1053ce20aa501e200051301e1f7f4c10cb3edaeeb0238bd0a810303008903af9fa59f069cbdb7fb06d9ad90b507d38cc1a9088ffc99e305378009f505cb030300893600650101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block121 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block112 (.cons rankNinePackedWholeSevenV12component_01Block110 (.cons rankNinePackedWholeSevenV12component_01Block111 (.nil))))
      33 610 0x403020005040103050003e0e1e89601badeafde03c6a485ea01a0a0cdb23e9fbaca04cc86f0f003ea85de8801c482a5d008159502fa01bc0303008915d8d5d4e514ff80e9e914d296b4ab030fb602d501b70303008910d79faaff0ebaddeded0dacbd8fa4030bf102b001b001826700090197010504010403050001b6b1bfbdab0189f2fcd7b773d3dba4bd030d8103f202c5030200892000064e01070003031bd3e8ad1d9da4c1099bf88f1e8282cb0a80d6990501fbd80fe61e000a240111e397ab10a7989705f6b2b90fc998cd0598b2ef0501f3b70fc51a000821010303030301a5c0e6c5019de8a7b90199fc87f3030296d80eea030300891d0016010106018d0106006fe2a8b777ca98cb0194e0ee8d27ee88994584dddb0518ee04ab02ad1e0006330103d4b0bda934ccb79502c8f9f2df01b2f9a7a302eb97ceff03c7a6e2ed7987efd501d59783c3081c8c04b502aa2d00063201018cae8def01ded09ddb01ecaba0ad4188ddbd0287e1a5d14ee3e08f0295bca8a35cbee2e1081ce904a902a103020089000002030303040001f095fdad02f092a8ad029eaad8a301b1a0c2eb7adbb88f5fb8f2e128f3e8850dd1a2d7081aba04920299030200891b90f9f0cb30fb8194972bf1d6e99921df82939d1cd5d7e89f0515d903f102910302008903030303020302e5cb989ac159e4cd8bc501b281fe83b7030bb0038a01fc03020089069bd59ac6d302d4fff98bff05ce98e1b1f171d5a8aed503eaee90d4c7050ac502ff01fa01d100062a010984aa9389f903efc8f5f1fd0381b8dbd8d301a598a7a5ff37888d8cd505088c02ea01f50302008902032a003f0101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block122 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block121 (.cons rankNinePackedWholeSevenV12component_01Block120 (.cons rankNinePackedWholeSevenV12component_01Block118 (.cons rankNinePackedWholeSevenV12component_01Block119 (.nil)))))
      38 341 0x4010005710103030600018ad89ae901d8e2af9c01babbac810288c5c0b403fcf0fed603f2e3fdcd589795bc01a6a1a9ef08249803d201d20303008904030600043b00053301030333fe0bd40082030300000bdfae8991ef015aa110dd030300891b000e01010612010600000002030203060900050a010203030304000203000003c9e0d99e87039db1f6b6830593b483bfad03879ac5828104fd9cd28bab0509f003b502b103020089000004030303020301afc1fc9ef501a7c4b9cde901a3c5d8a5a3030fe303d002990302008901dafcf6e3ef069fe3b2f58b0392b6c199a504d483aac9d901c6d6b8edf3050ecf03c302977d00072b01b4b1c190ad0690acc68f8106caabdca48f07beaa88ceab07f8a99ee3b9050b9d03ab02922400062b01039887c2a0d70893dc81d793018882c0e09d05f1aec0f2b108a684c0fbbb0507da02ef02840302008902032b00490101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block123 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨67,1,false⟩],73,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 201 0x617010501010c0f01030304030805000a340101927700820d98d9850eabeb9918d5e9b70ef5b4a3199fb2c1057b9209ed03030089220016590158c1af019592bb019f9ffd01b3bb8101bdc8c30571e809a403030089030308eec88b1deec9b7179d8eb909fa98bd03a8ddbf0564a508f2030300893b000651010c610108160104030700030300000009000b4101030305adadb506d1e3d901e4b9e716be97d311d0ede105658008f6030300891f00080c01010202000a100104030600010300810800090101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block124 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨67,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block123 (.nil))
      16 203 0x61c0100800303060500066201bd0201000003030403080a00067a010b110105690104010007670107640107b2feed1d9e97e116decbaf09dfb2cb039fe699050189820ab2030300891e000c01010957018cf7c301abce9f01b0dcd901baf9cd01c0888705019a8809ff0303008903030403070023000501010306020005240103030ef9ecbd0f8caab104fdf9bf0f95c9ab058798b90570b109b5030300891f0008270101b0fda967d3a97beeef01a4a5fb01b8c1c105678e098203030089010200811f00150101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block125 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 219 0x3030403080006000501010811010801b401040303030605000a0180011afde0c51cf8b3b908ffa0971df5dcf309fcc9d105018b880abc030300891e000c0101057b018a9cf501aab9d96ef9b301bac88b7f87e50501969a0a9c030300891b000857017502010000030309f8c8f308cdb8cf0db9d3c1179289a51bfea497057bb809ef200008270106230106f6dcab0bd4919702a7c9b90e82ebcd04d6a3ef0571a109ba030300890000000003030303000000000187f9c501a9bce96e98a301ba9ebb7ef9f50564d7099603030089010200814800150101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block126 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨61,1,false⟩],73,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 350 0x51e010764010080030300081201970201000400054e0104030803000602c0018501000602930101b9018200820cbfc7bb16dddfc7049597e91becebcd09a4a3ef050187a00aaa20000c44010a15010403070004000701c6010a270111cae5ad07c4d0810fffdcff02c1c5ab0afcd2a905788709dd1900082701062301099eace515aaf8d9038a8ef71bb19ed30990b4f1056e9409a919000801a101030312c0e0e119a7b3c51ab8c1ab1cdadcf71debeadd0567de09911b00067e01018a95ff55ebed01afe6ed7bbcdb0461f609861300050184010301000c0184010c7a017c9d9d6ceca901ab93f76593ef01a3bbbd050186ff09d8030300891b00050101030702000529016502010000030302b28cdb16dfbb970af7bfb911dbf9cd05f3fdef056ef809ad030300892400082301018da58b58a2a101b0ebf17be9870465e508fb0304008917000614010a120104030600010200810800090101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block127 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 247 0x3030403080500060f01091301075701008004030805000a3e0101ef018e008203030303019879008206fdd5d58146a9ee83a565fffa9ab7030193af0ae40303008928000c01010a40010403070004000501010307000300055101810201000003031aeffcf718c6b8c31d9dcadd0897bdc10ceecfdb050182e70a94030300892500087301030309ce91bf0ce7a7fb0dabc1850eb3f3990ef88ca305788209dd1b000642010000018cf0c301abcb9f6feacd01baf8cd7f97fb05718309c4030300890303018275008202a1a6f916d8a1ed60b7d311d9c6bf1a968df5056ad809b803030089000003030700010300814a00190101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block128 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block127 (.nil))
      16 156 0x513010801a101040002f9020106000a7c010c120101f702010005000768010701000a36010bec92990589e39d189ca79301d8cbdf14eb8fd50501a3fc0baf1a001a0183010a0601061b010501010a190104030800030306000611010301000c1101030300800403080700082e01030302be019900820b8da4a7098d96d317fcd7ed17a7a8d107e2b89b05019fbd0b9b030300892600190101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block129 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩],63,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block124 (.nil))
      19 144 0x71ada96897e501a7c3fb63cd8301a2f99905018db409c90303008901998c9d018cd9b773f3eb67c185047dc209ab030400890303000000003800105701030319b1c1ff0298c4fb1cde8cb51580b8891191cdf30567930982030300891f001230010a2a01030301080081000700112201051601020100081e0104030700010206000e0801010300810400090101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block130 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 212 0x61b01030302000501b40180030200060f010801a3010403080300052b01018f02000647011bad81fd14b4c5f113a0bbef10f8a7eb0fe49de905018beb0ac01a000c46010a3e010403070300055b0101050200060180017702010000030308f3cabb1598cec7179ee4c91bab90cd1db1a6cf057c9009f2200008270106230112e9f8831de58ddf06a3a8811488bfe51afb8bd70571f109bd030300891d0006080103030000000003031acba185148ad39908eeb5d710eaaca305ce8ee105659e0999030300890000010200812b00150101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block131 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 227 0x3030403080500101401af01000614010c48010197020006470110c7b7a31490bf9f19e5b3c106daeab50cafded705018fe30ad31a000c46010a3e01040307000400050101030602000529017d0201000003030693f6c518adfae90286d29712a0e4931aaded91057fcf0a84200008270106230112c096ed07f6f7c110a6edbf02d2a7eb0b829de905758c09ce1900062301000003030984e2f9089be8ad0381cbd31781c3ef11e7a795056ea309b51d000821010ad186db15f7c3e703c5d7c91bcae2ad0998f68f05688b09aa03030089000003030700010300812700190101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block132 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 230 0x51901060f0109110107470104030803000601010501d701c7ef8718fb89f316e5c68d12babec110a4fadb050198ae0afb030300891d000e010105018601030700030007010103070200052b01018b02010000030310fb94b11cfee3850fe597ab13e6b1c706cce5ed0501879f0aaa220008270106230112d9afc91dde80fd10afa0b3148690ef06d7b0a5057c8b09f21900062301000003031e808ff50495d4890a8085a715d4e7e31bbf99810574ee09d91d0008210104f4fcdf06b9ceeb15f4cad516b690d907bcdaf3056ea709cd03030089000003030700010200812700190101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block133 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨59,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block130 (.cons rankNinePackedWholeSevenV12component_01Block131 (.nil)))
      16 223 0x30302000501ac018003030604000c5f01080002000814010501e701d50201000003030700064b010601000a36010ecb88e513a4aba90effe8e706b6e3e30292a1a105019bcc0b8a030300891e000e01010a1501040307000400050101030702000a27011c9f8dfd03b59cb113c6bfef15b4d59b0791c7890572d909c1030300891d0008300103030303040006240151a8b55abaa1019cecff5f839701a1b5f505638e08f71600053201020100123a010403060055958f01afc1d7019e919d7bb0a969ffef055db508ca030300891e00080801010300810400110101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block134 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 320 0x8490107bd020104000e4f010399020100000403040900084301098098bf1df690bb0380889509fcdae90dbb84930501b58d0bfa030300891e001402a101061301050b0100000000040005010103040308040005390101e502080801240311280f03030a010c05021200057401a0cc9906bdabed12c6ffa30ca5f4bf18afc7f50501a7ac0bbe030300891d000c01010644010403070001a185ff01a8c0f901b7b6ed01bef1e704019ad60ae90304008903030fc6d89713d9a8e319babebd06c8b8a10ca9cdfb050188a50aaf3a000624010000030319bcd99b06c9b1b708bef3890ca9f6ad0e9fb7ff050180ad0a941e000821010ceffe9112c6b98518c8a0bb0697bdd70c99a58d0579940a88030300890000030303030700018f93f301acc88f70cbdd01bba29d7fa5eb056cb409e4030300890102008144001d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block135 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨59,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block133 (.cons rankNinePackedWholeSevenV12component_01Block132 (.nil)))
      18 156 0x303079b0400071a01db02010300087101061001029d0200061401066301070100067801e3010006780113fd909f049bedcb10e5eba50bc5b589188fb2e30501a9c30bc81a001c7801081b010b5801061d010501010300800303080600083c010303040303030403080900052b0101d102010000030312978de11dc1cdf51aaad0ab13fcd59710e5d7cd0501a4f10bb40303008926001d0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block136 : (⟨[⟨3,12,true⟩,⟨7,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],63,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 365 0x369c9dc934e3c7ed34879cff03198303f702881300053101ddba9deb7aedcb8b06c7b391f106c6b5cf8502e7df87d504d6cbc9f777f582c702e6e1c4e90815b403dc028503020089040320d39488d120baa6ddb50af186d89b20adf087e70ae4d082cd050f8303af01ff52000e01c301489f90c19301bbf2c796bf01f5dca2c19503099a02e301eb0302008901d09e96a7a90bf9abc9f8ed04f5b9c483e303fde3edfdcf0a8a809decc50508c302d801e90302008945000a01db011a01d50102030303040002ff95df9b0baa8bffe718b88dc08932d490c0cd3fe29280ef05108e03ac01f70302008907f8d8e6b50ffb89b4890eaf8bb2a70b978faee309cb91ad81050d8f039301f301ba0302008950000b5f01e698db87b73d99a2d4f301ebe695ddd10307e702c601de030200890ce284def6d505bca6cda0c90ec6b58687c701e9b7c4b5c30af3c5fd9cc105079d02bd01dd030200894400141a0103030303020302030800190101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block137 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block129 (.cons rankNinePackedWholeSevenV12component_01Block128 (.cons rankNinePackedWholeSevenV12component_01Block126 (.cons rankNinePackedWholeSevenV12component_01Block125 (.cons rankNinePackedWholeSevenV12component_01Block135 (.cons rankNinePackedWholeSevenV12component_01Block134 (.nil)))))))
      22 217 0x403030305050009600106a5020100000407000658011e9dd4ed1eaad3810a89f1cf1eb1928b0a90b0d90501c5a90cbd030300891e00146f010bdf020181040c0f21033c011409021d03112b0510050217000a67010749010701000640010dfbd8e101d28cd518f6e9ab0ad7bfb703c7eabd0501ba9a0c8f1a00230181010719010080030306050008560103030403080006000501010a1401bf0100061401030304030303060700052b0101a302010000030309cfc8c31193fdbf17bdb9a105dbff950c85baf7050196bf0af2030300892600250101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block138 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 284 0x30304030600030307e5989f03abaefb16efa995018ebaa914d2b4c30575a209cf0303008925000601880111b5bbe31093ccaf0ff8cf910fc2d4d50fa7d7b7056eb709b6030300891d0005670193f8a906fddf9d0286d2e316ccebbf11d5df8505689f09aa18000667015990e15af9b35ecad760b3a90462c009940304008904c7efd319ecc4c701c2cff1788ef7bd5fe582e7055da309890303008932000e580108780106a1d19b0bafd5c7028b9b890df6d7dd04d29d9f0565a9098319000821010e8eb3d101da8f8504da919b0ada95c70dda97dd055fd208f8030300890000030321000e3e017696914eb9b168a1e7019bf2d301b5db89055bed08e10303008903031c000a140103030200080801010300810400110101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block139 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 260 0x30304030805000501e5010400049302010600063c01040002e50400063e0119a3bac11c9aeca51cd9b4cb1dd6c5971e958dbd0501afc50be21a000c3e010a360104010005019d0101ef02010000030305ad98871881f6f31687a98d12928dc11097bfdb05019be80b8b22000828010624010695988f06fea3db0287888516cd82a911d5e6d305018efc0acf1a00062401000003031bf39f9307cebd8f13b7f0a10cd6a4f518bfd887050186d20ab41e00094801d693d9128c809d14eaa7d31aa6f6bf1d859df5057f8b0aa7180008270103030700030306cd92cb0bc2a8b716bcd1f90dfcf3ad18f79cef0571db0a820303008900000303010200812b001f0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block140 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 367 0x10a5020e034c010f08070213054709090f0e0510a30207e5029001cb085505b8480481080510a102050000030305cd2f00063c010d919de909fccadd18d3ab8317ccb9ff07eee8d50501c3a90cb5030300891e00124601080003030599020108000501d3019d0201000003031debffdf08b98b8b148ae5e50cf9e9c918cbc4a30501b4be0bf70303008925000e010105790105019b010528011abee4b90fd99fed1d8d97f319c0d6af08c09ce50501a09a0b9f1a000828010624011be0c4e10bf2c2851dc38dab03fbc0d715cc8bfd050192ff0ae21a00062401000003030ad9a6dd15fb88b117ebadff1bcbf99b1dbc9ee905018ab70ac61e0008220104a58fb70697b2a30bc8c0ad16aadcc11bdbeacb050182d50ab91a0008270103030700030315acf4e511ebadf91bb1f2d7108acac319d18fa10574f50a9403030089000003030187a8c4cf018db3aceb2d8dc1c52f918ef90191bac7d30556c709b403030089010200814b00250101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block141 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 409 0x30329df0401000003031b82bafb079e92971392a4990cc696cd18baa8cf0501d4e80cfa26000c41010de10201fa069904cb059c1b0524029c0201f210010c050ddf02031b000601ee013ef7f3b501c8dedfa9019480cee30301cefe0ce314001037010bc302010000040700064d011cf3be930885b88f1df48b910ce8cdf504a2efa70501bfa10ca4030300891e000e02990101988def01a1c78901b4b9bd01bdf2d70401cecb0bfe030400890303001d00056e01bca1c51bfdcb9915e1d6f709a9eeb3038dfa910501a9e30bc9190008280106240105adc9dd0fa9fe8101e4c39f058dffab15fcf69905019be20b8b1a000a3f0107a098e91d9690cd0cc6ee9309dcdaef17c1ea85050192d90aee1a00084401040306e8b0db02f5f0a77cd08d03018abc0ae113000629010000030303030700030312ffa7c1159693f506aab7eb0787b1a716d086ed057bf30aba030300890000030318a6b0e30ab582cf0189eca8a103bcabc50182f3d197055bdd09d803030089128a97bf24b5e18b0c91f5d903558409c5030300890103008163002d0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block142 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 412 0x30314bdce8104b7bef506e9efab0bced0970e8180cd0501c4ff0dfd1c000a24011d96e9f51df0eea91dffef871e9df0c31eacf1a10501d0f60dca1a000a01ad010ba6af8b1ac8938703e28fd912feec9d1acd9abf0501d6cc0db2030300891e0008300134af04010000030305e9a2ad06ebbab101f8b68f16c6df9b11d3daf90501d2890cef22000e330104010005019b01062801f3b49b14e1d7a716f487e91b98e8ed1dab99af0501babc0c90190008280106240107f09fe303b08dcf16f38181019084c514d2f7f70501ab8c0bcf1a000624010000030316f5e3f701919cd311e3b1ed14d3aad106f18e9b0501a1900bb11e0008220111bab0e51095d9f90ffaa0e70fc3aec30fa7f5b10501988b0ba31a000828010303070003030fb0c68f0fa3e38b19b38de50f9db1c919acdca30501888b0afa03030089000003030184018000820303070001978f9a9d24fb98b101b48fa0df4d98e9bb19ddcde90564e00a930303008905cced913bdf93d513f586c7035db209ff0303008903030de7da8904cd9e830250f709da03030089010300817d00370101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block143 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 431 0x3030dfdc9b91bdb9ead04d4c39313afefff1addc6b50501aea50ef21c000b02dc01d3b4870aa0b6e315bedd8d0dc6f89118e59ebb0501c5b90e9b19000a6601099fd59f14daca910d9c82a518d6f7970401c0990de7030418000a0298010185a8f9ad5bf1ff8101c0e888ab0301d28b0dcf140006260107018e01dc96cb1b9688c70eb098891398e8dd06b2f89f0501d9990d8b19000a6a010401000501ae0107e1023401c402ad0bb35d01bc340e02010a05020000030310b5a0dd0784c4f119dfabff02ac96fb1586fe890501c0e50caa320008280106240106ccc1850fee8cc90caafbc705a4d9c301e1c8c10501b0f20be81a000a68010cadeac105a5f6e50ea0dedb01e1fcf70adce4ed0501a6cb0bc91a000822011cadc9e314ebd2af13cba991118ad6d50feaadb705019d9f0bbb030300891e00072401051e017f9db0897c84aacd7ab7e7ef03018cd90b9203030089000000000303030307001bcc90ab0be9e2b74a8991b903f8cbbd4297fabf0568950aa90303008914c3fca72f83c7e33ca3adc10360c80a9503030089030310edbecf19f28ba50253d609ef03030089010200816900390101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block144 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨47,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block143 (.cons rankNinePackedWholeSevenV12component_01Block142 (.cons rankNinePackedWholeSevenV12component_01Block141 (.cons rankNinePackedWholeSevenV12component_01Block140 (.cons rankNinePackedWholeSevenV12component_01Block139 (.cons rankNinePackedWholeSevenV12component_01Block138 (.nil)))))))
      26 200 0x3030303060003030403070b000501930105018f01082801030317e7b5811bcaa0e51289a29b1dbbd6d713fad88d05018ffe0ad403030089200008018d0101b7b09101a4a0837dffe76aefd90401848e0a9a030400890303178b8ed512cacba91bfbfba710aaa9d319dbd9d1057cb50a8033000821011a979bcf0fc8a59b12eec4b519bb82e91ce1a2830575b809f4030300890000030303030700018ee088bd0184ede6a967aadde72ca4cce30ee1c4a105698a09d0030300890303010300814a00310101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block145 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],49,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block137 (.cons rankNinePackedWholeSevenV12component_01Block136 (.nil)))
      26 503 0x2030303050044edcbf3f3029a81fccc9f5e80d499b50310ad03dd02a203020089000047b0f0b501b2a5d88901c48ebed701e7e08bf301f9c8f2c10521c104af029942000602dd0101c6b38d977d9b90af019ff2c88901e5a1b7bd0287f8ef970518a703fc02911f00052401b080de8901adddb8ad01cad9c4e30284d1ddcf02a1cdea850513f803dc028a1f00072401030203030303ad8dcb828101b7f3c4dca53da6c1c9b70309d702ef01f31d00061f0102a8b5e586a303f4aee3b38f02d581888e850307b802db01ef19002e02c6011ebdd1877fc4988704a0ace9951fdd8ead04c0d9d69503c0c5dfbb01c09df2874089fbad0820b404a602960302008939a7ddef2683d4934bc2e981031bbe048f02900302008906bba9b6d569b6eaf504b6b7f0e912bbd3d104e8bbe0eb03dfbcd9c501cdbecaf944bfc3d30817c103f3028e0302008905eb97eedf32f18a9b06edc2d1955eaa80ad0585b5daa90798fbc7a70491af9ef306a4f58bf10813a403d4028701a300052201030303020304f78cf1ad019199c5f18101d7aae2b0eb030a8e02f401f20302008903d0b9f0a3d70be88aa192930599b8a6db9d03f883b5dbb109a5a0bf92bb0509af02e901f04600062a010999e5c2a2e529ebdb9e990388ccc0e0f708c68e8be6b30ba4eef1a99105079802d501ec0302008902032a00310101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block146 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],81,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 378 0x30304030600030304a2e9f3139ac9df0bc7dec11ad6b9d51383ceb7050180960a8722000802e3010501010301997b0082030306000a000702d00189899504e6e6b914d0cee715efedf307a5a4d10571f809e118000701cf01a9ebad0199dca779be9b69af95046bd509c90304008979d68be71ca0a79b28c7aecd4195bdb14dbcc4e30565f909be03030089033400086c010d66011ad2e49f18b9f78b1d93ed950893a7d90ced9de3056ee009b819000666016ddbcd66d09965b8fb638abf61f3a10568c509ac1400061f010303070004d2b4c3bbb3ad04ebd1f3ebc78f02048801f201b90303008904030400000023000a5b011cabe4f91dc2febd09b9a1d31e8ecb9f0a84eeb50564b309941900065e01018c839d57a4af01b0b5f77bd789045ef008fe0304008904a8d5b3db01eceddfa74ef9f58d0359eb08f3030300892e000834010626014d87f89d7bb1adb14eb2e4bf0192c687fb65c7bf8905588b08e8048503030089000000000303010300812a00150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block147 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 317 0x403098102164d0801a608e0028001e8081002810a0508ff020300000303088301ea00820ad3f7cd08f4ccd10dd88ddf179f8ffb1c82d1890501bfef0ca63e000a3801075a010501940103b90201000003030bc18bdb09a3b0d7188dfaa917aedbfd07e4f3ff0501aaa80bcb22000828010624011dafa1c30ccb8eaf13f6c6b1049984e50bc4bce705019ca20b8d1a00082001030304035e92a7d701d68ed1930198bb9fb1030193950af018000649010000018dd9b90199badf01b0fdab01bcded104018af40ae303040089040303030700030302be01a600820dcab9bf1799a2db0ed4f9851c80d7a913bcadd3057ca50abc03030089000003034ea8d4ad01acca87815afda88f7ab38eab28e6afb9055c8209da030300892ce984d1139addb506b3c9e70355a609c7030300890303010300810184002b0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block148 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 321 0x3031691ada509bea5d91bd3b0970394e1f315a9ecb10501d1ac0cfd1c00082a01108502000638010dc3a58301b9f6bf18e482e10acfb88503c592d70501c5a30cbd1a000638010a360104030700030304910201000003030cd89dd516e8a989049db4c71bf0aee309a5baa10501af8e0be028000828010624010ee3c6cd13aeeab11999b8cf06baa3bb0ca4f1d90501a0d50ba11a00062401000003030aa3d1d91a908fcd03b6c5f312ec95df1ac6fdd5050197a70b841e000822011aceabdb18b883b71380f4b90892d6bd02dbc7bf05018ee90af603030089000003030303070001a7b5cd01b6fb9178d6fb01beddf30180b9dd057fe60acf3e0006360119d9e483019683d6ef08c8cc8172f0fea501a88597b7055ece09eb030300891b9ebadf31f3bdfb3d9dffc90357da09d8030300890303010200813a002d0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block149 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 398 0x1bf84b301c18acf01c1b6a901c28ddd01c2b9b70502c1ea0dc61a000602e40107b002be008209b1c6f115b3969517b3b8db1bb3fde71db4a0ad0501ca9b0dae20000a2a01088e02910082199cf8870f93f1b312c5e39d19a9c6f11cdbb8db0501d1870ceb20000a5a010401000501a40107ad0201000003031bc294811d95dbe51db8fd8b1dffbfd71ea2e0fd0501b9c80c8c220008280106240113a59f8908a29fcd1ada80e302e0dfef1598c1850501aaa10bcb1a000624010000030302a2afd516d8dcb90af2a0b711d9da8305f39e810501a0ac0bad1e0008560107fb01c3008216a6bbcf09c7abeb07b7bec50397e3f90187f6d3050197ad0b9f2000062e010403030307000303048701b900820cfddffd019c8fe118ccebdf0ac5c0bb03c1eae9050187b60af70303008900000303018301800082030307002cd586874adfd6830ef1d7ad59e4fe811df6ffab0564a10a900303008916efdfd31cf5b29f1ff89bc5035cf809fc03030089030310fb97db0fe598b90250c509d70303008901020081018300330101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block150 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 479 0x303059903ac0082089f88cd1dccc0c11782cecf09eeeaeb03a4f8f90501a7e10ece22000b7401afeb950a94b3db15ddc4e71bc28dad0401ad970e9903041700082a0106a1039a008208e8a7df19bfebab179b83d512d1b4a910acccd30501b7980e802000062a0105019a018702d500821dd9e3b91e8dc6fd09f3a1931ea7b8df0a8d92f50501b6ce0dba1f000a2a01040100050198011bddc6af14c9acab13b0d2d510ff9fa90fe6c5d30501cbe80cd71a000a2401029fad971b83bdf30af19fcd098194d117a3a7fb0501bb810c921a000624010000030316f790bb05bdedd71bf5a6c90bfbb58d03febcaf0501b08e0bf31e0008560107af01e300821cfdc2c119b9faf509d4c0eb08bdfea7178cf5ed0501a69e0be42000062e01040303030700030307ea01d6008204e4e8d317e2f4ef01cca2f11287e2951aa5c1e7050194df0bba03030089000003030190018600820303070014abf8f908dbfcfd06e3fdd302f3feff7bffd5056e8f0ace0303008942e69acd42edd4e142f1b1eb03668a0ab9670006280112d0dfa510acb0a70258bb0a920303008914b8c5eb49f69ac718d288ed0351b709e603030089030370c5a88dc3309ddaaaaf4ca6cbeef11089f3b8e52c92e4fda70547cb09c603030089010300814e00410101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block151 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 442 0x3030cb9fba50e839eb90ea4e4a70ee7f0830f89b5f1050181f60fc91c000a240118bffe8b0abfff971cb8a0b903bfffdd15b8a0ff05019df90eee1a000c01b3017be2c8a77ac6c7a379f8c6e10301a9f70eb71200062101084501019d84dbc920c6938d5bf8b5af0301ae930e9e130006260106240112eda3df19babdfb10b5f1e51ce18b8913dcbef30501bce60dd71a000c6e010700030302b1a2990e86ffad1588d79304d7d58f0bd9acf50501c6f40cf21e000b4401b0fe811bf8e0c501baffab09a8a0970d9ef0cd0501c1ac0cad19000c3e01228289fd0199cbe79101d5b0d5db0301b68b0c8d14000a1e0104031eff9b8775c5c883279798810301abf00bfe030300890000000003030303070001b8fd8501bebea901bfb3ef01c19efb01c294c1050199e50bd33c00063f010195018800820303070039a8d8af6bfcc7cb0194ed8ae523feed994cefb0b30571ed0ae5030300891b8defab31ecaff73d9bd09d0369c50ad0390006280111dbd5931a96e891025bba0aa80303008904b190d517cce1b9219ac9eb03549809fb03030089030324c1c4b1c51fde8afed90aca83d4f3034a8209da03030089010200814400430101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block152 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block151 (.cons rankNinePackedWholeSevenV12component_01Block150 (.cons rankNinePackedWholeSevenV12component_01Block149 (.cons rankNinePackedWholeSevenV12component_01Block148 (.cons rankNinePackedWholeSevenV12component_01Block147 (.cons rankNinePackedWholeSevenV12component_01Block146 (.nil)))))))
      28 241 0x4030303060003030409000501970100000003031ea282ad15d4b3e11eaea1ef11adccbb1a87bac905019db00b920303008923000801bd0101928fcd019cf38b01b2ba8701bd9dc5040190b30ad60304008903030ed099c101f6a8b50f81c3db0ae3c8d717eee3fd050187fe0aba360008550102be01a0008214eb9db315fba1ef118ac58107a98ba502b8aeb7050180ae0aad2000062d01040303030700030301ef01990082149fea991a8780dd1b82ef931cfacbff1df6bab50572ed0a88030300890000030314d1a79b788780e747e0998901a9e1edcd79bb85ef05558409aa03030089010200815100350101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block153 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 462 0x30332d00aec00820303000058b9bf869d0387c2fd80b1049f87dbfdbb0355f90ff92400061f0143d4fceb5190c1b716c6fef91b85c0bd5a8dc4bf056cd40faa19000816010403070004d9fd91010187cf0eb90e0006220103031c92e6c503aff9991dd3edf715b2f49311a2b7a1050192e50deb1c000a240107e1d3c114da89a502cb9beb1b96a4970987b6dd050195fa0dc71a000a240108bfdda30caaa3ef02eac9e10e9fc79504dfed87050193850db71a000a2a010630010daaabf9178bc1bd18dbdab31bfc8c9f1dcca595050192b40d8703031c000601ee01030301ad0199008203030700030318ece9fb13aba9a708a4a3a910cac8fd05c3c2ff05018ef60c8c0303008900002eebc8b73aa6e8b34084b8b1030184bf0bf4400006280114a698df1b84fed50272e70bc7030300893fddf3f93184c2ed29d7eaa70369d80b9503030089030301ef97c9a121efa4b501eff18cdb01abb980b701899cfaa5055cf50af00303008901ab9cafd701b49fd8e301dfa7ebfd3c8ac8a16792dbbb0557ad0ad665000624012686de9142d9d9d5518397b7034ce40aae0303008917f4f9830149b20a9703030089040306adf185f904f48caed30240c009ee05a0030400893900570101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block154 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨43,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block153 (.cons rankNinePackedWholeSevenV12component_01Block152 (.nil)))
      30 204 0x203030306000600050401050a01020303030400020300006790dcf903aabea9fd03e0b0cc936a9df79b04cc9590bf01a09099b1058287b2d501d682bbc7081bad04ae02a70302008904030303020302cefd87d3eb01c2aae3ecf702addbe3f8fd030eab03bb02900302008901dfaabc9eb10396a9a6fe95069f99b2e7bb03f1e8dcae8706fad8e897ad050da503ae028e018300062b0103bdcea6b3b307f4a69abedf0194c4e2919105d0dbdaa7f507eee796b3a7050a9a0397028903020089020302032d00390101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block155 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 464 0x40303030600030350b193929d22b9d1acb1018aa5e780df0bbdf0b9bb73aa868de90555be09ad030300890e86e9f28137a6d6f8e512b7c7d2f7034f9f099a3f00062d0106bcfb86e90294a982a30244d508f8030300890ae3bca5d73ccf8d9cf3149aaf89d1033f9b08d127000601c90128dcb4fcbf4cb88ab1fb52b283a5c55ea5f58cd9649fee80a30537c908b41e000501f80184fdc9ef8157cdb585c52ca9edfaab01ac87f5bdd70180e4aeb2bd05349f08a020000602c601329df5eddf15c3d78abb0796c7d8e9032df608810303008906b9f5f2e31ad4a2d4cf0293a7a6a124e1b985c50ca0bdd797052bf207f004b6030300893c001401011601850130bff8aff327f398a29f23cce89bb503448108c41400062c010497dc8cab0bc484c9b9023af708a4030300891a8693e9b526e4bea919b8caece30336a00880260006510121d397e1ed01ba828ff6c10b9bdda0cf018e8ad4e4eb01cfc290c6f9052fd907e521000c44011340010319a6d9c7bd0134cc07f003030089030313b199b4d1148db4a8953de0d2dfc7032e9e07d60303008901022b00123b0103030495c7f497a6f304e7e3dedb97d102029301cc01b703030089040304000303010200810000010300812b001b0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block156 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],99,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block155 (.nil))
      29 526 0x30307f692cd10b6e6b116f4fccf05bcf7bb0bfb8dd9050183ef0ae51c000902a4010701f30106afbdc718b9e2b3028fe9ed12a4dc811aaf958b057cce0abe190006019a0103032f8cceafe505b58d929924a2b48bb3035ca009db030300890bfc9c95ad0155c209c824000612010403028fc8facb01449c08fc0c00063201179ae8eeb709f99ad3f303a8b3c6d1033bfd08de0303008913c3f4c8a924e0eed78d0ca0a4f2af0338b108c92c0006100106e299a5c30131c808a90a000601bd010ad3b7f99b02dc80ece7059bb69fcd032cb2089104c516003802e001040303030700030304f002980082030304dd01fb00826b9bf1a501dbdbf0d9019aaaa9f3037a980ab129000801ff0103034fd8dea0bf2293dfa09b4fa386c0950bb19fe08938c0c78083055abb09cf0303008911cfd3c0eb1eecc787f70aa497d7fd0353ee09bc3800062d010bf9dca9e314baa4a9a10248d509990303008937f5f0affd29ced1c49122bb828e9b0342f208f1030300890303019efdefdef54491aff1e97687b0bee716db8ffba348d190c8a1053ae708d3030300893ea38c9fcb54c9cfccd758a5b094995fdcf1a39d63b8d1eadf0537a508bf03030089040305e4feada52bb6b1d3d93e9f8ba6f30330cd089f0303008916adbaaf87012eba088d030300896af29ec11ccc95f2e51ad184a4eb16dae188f714dfcfbafd052bc4088704c10303008901bd00370101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block157 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 503 0x3030403070004dcf0a3b50168bf0d8f100006130114b9f7910df4ef830271820cc90d0006170133a4d2d533c2cca933d1c9930377980ca8110006200119afd7ef0192b4e5cb3d95af8530e6f79979d7f5f30574f00c991a00063201040303030700030303fb02db008218fac9d7ad0eb6fbb1a11183eee3af169dd5c7cb18eac8f9d90578e90bee2c000d02ea0182030307001ccfdfd701b38ada934ab5819d3bd8f3b10195d2bebb0575f90afe030300892eb4e5c30aaadddf19dfaa85036dab0ae83500062b0104e0e3eb0bdcb1e9025edf0ac00303008907ad809ec510dcfae9f915b4f88fd303579b0a9203030089030303030195b9d09ac313c2ebffaf31e8c5b3c16eb3f89be5018cd9d1cff705488b09d90303008904031aa8ad9aed1393b78ac12b90b8feeb033faf09b40303008905f484fadf013cc809a0030300890db0e4f4a514f7a797b70238e1099a03030089108bfebf970fcafb9fd32ddeeb9ff103359d08fa03030089018ced98fbe9018bb08788ad01a9edbbc7a32ebad7d88f4cf88c97850533ce08f4030300890297d7f9e38901328708e9030300891cc880ad948f05ba82e4f6ab09c2d5b9dc8511d3fae3a7b915dccdb88d93052edd08e3030300892fc9c0e5ec9305ffedb6f7bf20d2e0ffb9b123c9e5f7fd950bedf7a7ff870529da08c30303008902a600550101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block158 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 487 0x3033eaf06cd008203030403070005fe9de3c30158d90dd3180006150107f7ccf08f06dfcced950262960d890f00061a010189d2fe8308fffec3cf0cfb94a6b5036add0ce814000624012dc086aeb947decb96bd4c8eabfd9354ededcabf599dceb195056bf80cd81e000626010403030307000ff2dbbb1edaa9cf3d86a49179de999501988a93d70570ce0cab20000b02d301820303070046fbd19171e99ff558c3d1db25f8b5a70cd2e78d057fd20bb60303008919bdecb527cbf3990d99a6b30376a90ba0330006280114c7d5ed06ed9ccf0266c40af6030300893a94cfa32ed2e9ff28f1f7ad035eb10ac60303008903036ccefe9b3bf1b0add7249aaa8913fb908f9d639f9bf7ff0552fd0aa30303008923f7d5e1a576afc4e5b96c8ae593f757c1a5f0f34d9cc69fb1054e810a8b03030089040319d2e5b3ab19c7b7c99719c1e0d48d0344c909e5030300890682d8b0a90141c509d0030300890acecd8dc303c4ef84c1023db609c90303008935feeab9d11f96beb2b52ff2e388e70339cd09a8030300895fe687b39f59e3d6c8db0191cf9ab29556e2be93b9018ece81fcf30537ed09a2030300890c8ad9c6ff0136950996030300891198fed3ef13b6aaef8b05ddd4f1a506bce3cfd914f4c8abf30532c90990058703030089029300530101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block159 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],73,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block158 (.cons rankNinePackedWholeSevenV12component_01Block157 (.cons rankNinePackedWholeSevenV12component_01Block156 (.nil))))
      23 339 0x3030403060003031ac3a3ff078388ab12fd9cc50cbd93a918b7a7c30578c20bec21000a23010ed1b6f301f6ebef1993b3b10ae3df9503cbf587057df00bcd19000a240109aacf9915b099dd038e9ab31bb2feff0990ffd50501818b0bbf030300891e000926010520014893839b41d6a7e701b889c0cd037de90b9603030089160007580105019e0170f0968101bbb1eca525d087ab7fab85b701ac98c4bd0568d90aac0303008926bec68939b782a30261860a980304008903030333001b01a90106230115a28eab1692e4c7078bafb907b0f6ed16ddf3af057ccc0b8f1900082301030306d7a9f1149ee595029d8dfb1b82c2e70980ebcd057a960b811b00062a01000004030303070003030bab83930dc5fd9f03e3d6b10ed3baa504f193b7050181e00ad9030300890000030302e8fce4f3b2910291ccd38c98db020496028801cf030300890403044800220101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block160 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 520 0x801970121b20dc10082030330ff08f000820303000008e5ceb28d06d9d9accf0251b40dd32100061a0118d0fae6e91aa082adad1b87c690cf03578d0db014000624012fa4f9dfab14a28fcdb72be1f281b906e0dac4bd1ea0bcf8bf0559bf0d9f1e00062a01040303030700209e9a83e10de8afdd8528aeb6abeb04cdbac9d71f93c198bd055f980cf024000b02f70182030307007096e8b367d7a4df66a2849163b7c2f56282a2a70569a70bf71e000602ce0112e3d58f1b94e4cb1fadaca9030180f60bdf120006280114cafb8710ffe49d026fdb0bb3030300894adbd7d92af0ee9540fcf7b70366eb0b8103030089030301cffdedf936e8c3f501e5bdeea362ace68f20e4a285055ab40a42000575013398b0b28f0381eca0eb69b0a2b1852d94d7f0b90f86f2d0930554ff0a1d000601a701031dd0d194e10680def9a511cf93a297034adb0a9c030300890c8ebbee9b0147b50a8603030089059b9aacd90fdec2eab30242f609ff030300890aed84b9f313b5f1e49f17daa8b9b5033ee209dd0303008972f3aa8e8d04bca5e4a1018ee2b5a8ef69fadec5cb57c6f393f9053ced09d6030300890ebffaadad013b8209ca0303008962988883cb6fa8b8ffd7018cb6f2b799258dbdd59d429bf78cdf05378d09c30303008904efa3f2cd0d9587eea10a9ecd9cef04b1d7fa8b01bb9da8d905319609a0059a0303008901ca00590101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block161 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      52 377 0x30310e40f9600820303289f0ac100820303308b08a10082030334b007c0008203033acd06b300820b95968ae1fd013ef80ddc33000b02c301820303070011cbdadefb109d90bfc70fc5ebafed0350c00cdb190006029f0101a1b18301a8e2b501b7c59901bef6cb040192b30cc203040089030311dac5df05f3c1f5027eee0c93030300891c93bb9116f6bdad3aa9bcbf0374e40bde3e000758018c8de946b2a5bd51b8d48b67c5b1a772cbdff50566d60b17000501bc0101eaef8ac701abf3bea301a1b49c9d018cb5d8910181f6b68b0560c30b9c1e0006730151b28cd155a39295579bd4f70354ec0af21100062a01040302ea96e3870147a30aae0303008919aaf4d8e50aede8ef9903cfa2fab303458d0aa80303008903031aa68cdbd304bde3c1ff11aac5d7d5033ec90a940303008909f5fce7c70bb99ef98325b2a18e810337eb09ee03030089045b000601010301c6ebc3bbd7012dce09a20303008917bdb297b9012bb7099d05b7030300892000650101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block162 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block161 (.cons rankNinePackedWholeSevenV12component_01Block160 (.cons rankNinePackedWholeSevenV12component_01Block159 (.nil))))
      39 416 0x203018d9ccec71efdf8e32f89c4ed4fa0dd815faca98b0513f2048a02af030200891ccc95f2e517c6b1e19916dae188f71583bfd8b31497ef80910512b703fb02ad4200072a01b7d4e6b4cf02aa9287a8eb0695b285a1c563b0d7e2f904ced0d5dbd3050e9403df02a8230006460105abdf8ed5dd0f80d2edf104a8a3ebc79f058ddde8f9fb01d9f4cdd3a90509db039c02990302008974d4ae9ce102a0f6d0ca8501cfe7d0e8d70308f0038d029603020089020346001e02860146b4ccf29f7f8ee0d1b5020faa02da01bf1100081501128fcae7cbcb0108e1029a01ae0d0007018f010003031cc10fa30082030336a607ef0082030304030716000904010303000008e0cb9df30164bb0cef0303008900001400062001019fcee101a7b2b701b6f9e301beddb90401b1a20cc10304180006610107005c93c6df5f8cdfbb1edbecf560c9abe92098b9a30501839e0bcb0303008923cfe99b0fa29ae7058bb3cd0379d40bb4310006280106c9ebe316bbc5810269b60b89030300892ad5b7ad48cba79931c4e18b0361850ad9030300892600050101030402004a0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block163 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨31,1,false⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block162 (.nil))
      44 164 0x20006060105019a0182030311dc0d9200820303030317fa0ce6008203031bea0ba81900064201218509810082030323af088e00820303249d07130005080126fd06ee0400050801d306da0082030327fa06b50082030328c306a4008203032acc05d20082041e00080101032cf904d9008203032cca04d3008203033999c0abcd0130e60a81030300891ee2ae85cd012ecf09f205ee030300892f00550101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block164 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block154 (.cons rankNinePackedWholeSevenV12component_01Block145 (.cons rankNinePackedWholeSevenV12component_01Block144 (.nil))))
      35 324 0x403030305000303050001ebffd7b10287f6d48f03e7aeb9ff0483a5b6dd02b2a4fe9604d78aacf7038689f4b003a280f18e081ad803a901cc030300892683ecd1a70ab9dbf6fb1190b4e3b10313b902ff01c603030089020306e5e9bad514baa58ac10ff4b9a4cf06e8e1d8eb02a2f5f2f9050efe02d601be018a030300897f000901010504010403050300052b010601000504010203000001d98eebecb15d86ae9c951f828fb4870309d803b002af03020089000002030303040045c1a7bb019eb0afc701ad989bc901cae7f3cd01d9cfdfcf051ec204b902a60302008901bde0a0bf51a9a09b1b8de0890319830495029f03030089030302030203030347ececc5b502f1d1e9e2a97b9ba3a0e3030c94039b0286018100061e0101f5aa92d8bf2db4a6c49b019ac1c5d0890309ab0385028103020089020302032000430101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block165 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 498 0x303030306000303019b91a4a69f2acbfaecfb6bbb91dfb545f9aecca90186e8c5bee3055bb009d50303008914fc958dcb19b4f8b6971bd1aa8abd0354da09c24000062d0114b8a89c8306e88db4810249b3099f0303008912a3d9b4ed1ac083d1e11ece98e09b0343c908f627000601da012bc3f280d501c3cec2e3e9019892b3f8a7419a96a1a315de87b5e1053bb408d9200005039201a4a8fdac8b6584cb8db736e2ff8ed901b0c4fceafd0182a3b0ec9f0537ec08c403030089040303030bf4e29787012ef6300006018f011cac90cdfd09b9b099ff022bfc088c0303008905dcf7a4f102ba8ec6d568da97c703299e07f104c328001a01a7011a01910151dde4b35ad190df019cfee4915f8ae6f501a1b8baa70548da08e904a61d00061201040318ac82e2df01389c08920c0006320122fae39cfb26c9eb8b8728b1af828d0331b707f71400057c01f5998ac53ebcecb0b931b2eba4d3032ebc07e4030300890303059bae91eb0128ec07c704a10303008929000e01010c5401040304030400030343efa2d2cd02a39b8c813fa8ecbacb032bba07b80303008918afc7eb9318ae88f69f49879cf8f50328ed07a6030300890282ae8fed0126bf079b048a0303008948000a2a0103030f9c94a9f10194c5d6b50cf388fd870326e3078e048103030089010300812000210101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block166 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],99,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block165 (.nil))
      30 489 0x28ecb0c8cf17c0e4c6ab23eb95ceb9036af40b930303008918000801e2010190d9d7e555f495e167fdf89f018c91bd9b019e9b9fd9056def0aec1c000801e4011cfaa4c1b71b96ffc2f31aa5ad83d10362cf0a85030300890ed198ffef015bb509f22200061201040308c4bce2a90148f609a30c00063201339bc4e4bd0cead5c9c119c699d1bb03408e0984030300891e81db97a332db8aaa8f3d87e1f3c5033ca308ef03030089300005010103040303c680f7bd012cc1089804d20f003a02d5010303030307001a87f381f76c9e84a1f308d7fbd5fd51b086819175dc8b96db056bde0ade24000601f70103033fb0ba8cd5018c8e9aaec949eafab9c763b4efefc32191cffac10560da09f92100051801ebeed9b928bcc5d4bd1fce87febf0359d209e51300062d0118d9fce3e1089dfef6cb024dd709c10303008919d9aeedbf3791959cdb26fbee81890347c1099703030089030301b0d6ebafa701bba0e5eea33af2a3e58d01c0c5e38de14097a184cb053eef08f9030300890181b98194d937bd80bfdd01b29bd8c4f312bf80959f018d9dd89ab5053b8d08e4030300890403030303b9c0aaed0131d408b0030300890fb7dba39f0fed8283f5022ec408aa030300890bdb9ffbeb0c8a9089f70ca1c890fd032bd2088e04ce0303008901b600390101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block167 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 417 0x3032e9908bd0082030300000cb4fed5830d80f8d981024cfa0cff1b0006190115e1e4d1e70ca59ae315c99a9ca10350e70cde130006240143ee80f6e51d8ac9c59916cfaafcf709d8edecb3039dcfa4910554c00cce1e00062a010303030307003b8faaa9cf19ab9291eb59b2bfeac508b98685f948c0b3ded30556a60ca124000b029b0182030307001eccb5dd7ca9bdf1018bf8ff9f01ab9881fb01bae7c3a9057e8a0bae030300890ab2d5913de69bd514ccdec70374f00b973600062b010dbcc3b90ed0a7830265a40aed03030089189f8bc5d725c59efc932c98a8d7b1035d9d0abe030300890303030329c3c9e2816aed9ed4a575deece7ab018bc2898db70196b3d7a0bd054d870a834d0005120103030307cffa99b50140df09c803030089048aa1e6f709cca3affd023cd609c10303008902c2fcc09d1b92dff2b109869ffbbb0338f309a1030300897d91dfc4e335d0dfe6cf29db9feca111f09ff7c505fadffd97053795099b0303008914da9afac30135c0098f03030089018bb392a305f2e7f68f08a6c2a8850331fa09890585030300890186004f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block168 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 457 0x8760116a00ece00820303299a09d3008203033af90694008201cbaf92e2c50140e20da02100061d0105c0a9d1f9d301aba0edffff02e9e7f5f9d50342ca0d8f1700062a0103030303070029edbeecf91fe09398cd4eb4f0e7f34b85e2a18f1981f68b85054b970ce0030326000902d70182030307003aa1fce19b69aba6aae75eb79bbb8948cf85dbcd3ddafaebef0554db0be80303008900002294d3f70ed1ffb304f0d591037ebe0bd13a00062801069fee9f028acfb5026dcd0ba5030300892eb8deb134be94bd11bfb1bf0364f20af42200056a01030fa391a89906c5f5919d058bdb8db30297a785df5d8d81f50558da0ad0030300890dc7b9bad72effeecad364d086b1dd3fdc8992d175aca0f9db0553b20ab7030300890403030305ea9fb58301468809fa0303008916b0c691e116d98cc1ab0241d409f30303008903b2eaaedb19c8bbaaa708c2e98e8d033dca09d10303008966b3dbe2f513c3abacb95afd959c973fad858a830186e6eef9e1053bda09ca030300890ef5b7e2a50139f309be0303008922bfecdff30ee4c0f29f0bbff9cad104f6eafbb501d2a3d3e705368809b80303008906ab82bcb90585b1cdc302309f099505960304008901e900550101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block169 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],73,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block168 (.cons rankNinePackedWholeSevenV12component_01Block167 (.cons rankNinePackedWholeSevenV12component_01Block166 (.nil))))
      23 179 0x3030403060500050401030300000bf7cafe8f0163ef0bf10e000c160102d5e58dbd0166a40bc60a000c0198012eebbeeb01baf282f750bea0f93ea680fd0196c1c2ff056ff50ad9030300890ebed5a70fe296f331edc7f10367df0ac430000744011f640104030000018ec69f01aca6eb01b1a1cd01bb979101c091f305019b810bb1030300892200061a0153b689b106a8a7fceb0269980b8803030089000003030303070004030403041f00220101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block170 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      50 426 0x82e0121d70be40082030329db0983008203032e8b08910082030334d306ec0082030337bd06b0008226000502fa01820303070040bdd4ead13996bafbb537facbfe9b35c2ee83e734a6ff86cd0548b20caa23000602ce01249cb6d505fbdbf918a4fee3030189e80c9212000628010dcef5ed04c4fccf0277b50be50303008938a3a5cb2debb3c728cfbac5036df70b2100055401030340f7b1cb01c7b69aff15d2bb990192c6d8bd01d180e78f0560d30b8c0303008901f5edcfa5228fd5f901f898a19701b1cea3b3018ea9a4c1055aee0af13f000801b30158d99dc9014cab0ab109000501a201ecc38c9301ceebd9b10247c50aaa030300892bd7fc9b911a8ded95f52b95a9b7a703438c0a870303008975b5fcd1cf018bef8df8eb2791fef0c501978bd6ccb932aec7c4930541860a8003030089058ac7bcef013f8b09f30303008968fae9d7d95b91efbcdd58eb85e2f3549db2af9f51f6c8d5b5053af309ed030300897ab1d7d0b534b9eed9a9019afac8c9e711bdfa9de377fed48ea10534c809c8030300890401a200060101030af9fbe7cb012af808fe05a9030300891100610101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block171 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 384 0x606010502f40182030315910e890082030318ff0df9008203031fe10be40082030330dc06e700820303349e06950082030317b78fa311f995d1020183950cad030300890bfaecf546a4f4b917b6fc930378df0bf703030089030301b1d3bfbd29e8d4c93b9beabf5e8296ab6fb5aca1056a930bd06e0005018e01b082bfab6f87caa7018de5ade901cba0f4ed01e9fed8af0563e60bb41c000501c70103030307e6dde1b70153ec0af10303008905a6fbe4cd0ec4a89d8f024eca0aea0303008923a2edb1ef0f8ef8838b0584fdabd90349d80ac50303008943f685d8b11d8e82b89546a287f18b09da80e88732ee86a0fd0547b90abe5a0005550183c9f7d10145a50ab003030089018cd6cb94a751aac0a1e301918baed18d7da7ab80a129e2b9808b0540d90aa90303008911f6bae7eb779aa9be9705fce8f7f95be3e29cfd0186d79eefbf0539de0a830303008906fafbbdcf12848788c50235d509e00303008904dd93df8506be96cbf70234a109d505bf030400897c004f0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block172 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 236 0x606010501e70182030313a40df60082030326aa08f8008203032a8f07ee008203030303309c06b9008230b8eab335abf58711e3fcad037ceb0c913400066f010cd4cbfb6cb186df049c99a92490acf501ac99adf7056de00be90303008901a58aab8d6aafc1d1018a92d1df01c9d8f1fb01e9bc82890567970bcd3b000560010662010307df92e6ed014c980adb030300891391b68f970ee4c38ab323d3e395d10349ef0ad403030089030317998b8bb10393d0c49510f1ea83870342f20ac0030300892890d9baed18b2b4af8129dad2f5ab033bd80a9903030089045a00060101030402004e0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block173 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block172 (.cons rankNinePackedWholeSevenV12component_01Block171 (.cons rankNinePackedWholeSevenV12component_01Block170 (.cons rankNinePackedWholeSevenV12component_01Block169 (.nil)))))
      37 200 0x7ef485bcdf61eaa4d5bb01ebabacb1e9030ab103aa029f0302008903030203020321000e01ae01049dffa9d50383fa9bf30210b202e501c41100065c010601000601880182030320b50ccf0082030333c3079f008203033a9a068d008219000a0a01030300000303030307000c88c3aaa90152b40bfd03030089000015f7a6b909b390bd039185bf030182860be62c000628010fb5d4e10591f1cb0270d80bba030300892dce8acf1eb496a33ce8da910367de0b8703030089260005010103040200460101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block174 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block164 (.cons rankNinePackedWholeSevenV12component_01Block163 (.nil)))
      35 168 0x403030306000303060004da80baee03839c8ac804f9e1fbb103a2fdcb8b018189ae9803adc8e0cc018bd4c3d904c3e8b9e6082dd0048b01e3030300890403060004030600000047001806010559018203030e8a0bc50082030311b30b9d0f00081c0113d40afe0082030314df0aec00820303158c0ae60082160005010103188b08ec00825792ddbdf50184f5e8cce958f48de4a30331ba0a9d0684030300892200430101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block175 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨19,1,false⟩],25,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block122 (.cons rankNinePackedWholeSevenV12component_01Block84 (.cons rankNinePackedWholeSevenV12component_01Block83 (.cons rankNinePackedWholeSevenV12component_01Block72 (.cons rankNinePackedWholeSevenV12component_01Block71 (.nil))))))
      35 392 0x403030305000303050004eaadf48b62c7a785eb01ce8fa6d920ed8d81f930bccbefc90513e602ee01b80303008903ed81c2c7df07bfe5c8b4bb09a997cbaae9030eb702ca01b303030089020301f8d4f8b2f104beb19895d50487c1ecb2fb0399e394edc702e2f3e98aed050b8f02a601ac0180030376000b3f010504010403050002030303060900062801820303020304ea04b600822cdcc0d11bedbc9531eaabc7031c8104a1029e0302008922000c01d7010203020306000203088d049b00826bbba4996991bcdd01add6caf367fcc8ff01acc1d795051c86049402920302008900000000030301d3a2c5b301db90f39f46b6979101df888a954aadae870516d203ea028a030200892086edb6a50ddeaef2d91efac5c7b704ca8fd0f315e6a6a5d10512c903cb028303020089030303030203028984abe18f03e2ebdb87ab02cda28cf2b90309de02ed01ef0302008907febdd0dadd08dbf386e6f102d4e9f09e9f02f3fbd7ccfb099a96d5c4a905098202e201ed030200890203020301cb00430101000100
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block176 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩],21,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block10 (.cons rankNinePackedWholeSevenV12component_01Block9 (.cons rankNinePackedWholeSevenV12component_01Block1 (.cons rankNinePackedWholeSevenV12component_01Block60 (.cons rankNinePackedWholeSevenV12component_01Block59 (.cons rankNinePackedWholeSevenV12component_01Block57 (.cons rankNinePackedWholeSevenV12component_01Block56 (.cons rankNinePackedWholeSevenV12component_01Block58 (.nil)))))))))
      22 270 0x3031e8c148d008201a9b4f3eb06baebbab90271e0138819000601bb01030302000665010b028901c4f1e68301a1cae3fa6b938df702c6ce8492029096ae8f6cefac86061df203a801c50303008926000604010600030304000601ca01030303a202c706000616010303030306c5038f0082030303f602a5008203030715000701011e01ac0108bdd4b0c88305e18eb0ed9d0206e801e2018b6a03030089038eed8fdacb0104e701c1018268030300892a00085001040003030fc0cad28303d49fd7ef08988ba2a503159d03aa01df0302008915bcd28ac537bfba93b907949bae97288d84c0d338c9b989f10511d1039001dc0302008942000c1a010301000b0c01020302001d0101000100
      (by decide) ⟨10, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block177 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨17,1,false⟩],33,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 437 0xcd6848daeaabb07c1d1c5ece6ef0c9c8fc2c3adb503018b56463e1b000602a301050032eba5dc44d5f8d738a892b94a92e5b43de4ff9618dbccbc061f8903e401e70303008932d9f490a28b15ddb1e2b39710f3a6dae0d9079f90cbbbdd02b585c3e99f0503b501a3745f4a0006650109d4eed796890af9919795ed23b3f8c5c18f0312f8039301d6019b1b000e7801028ef68fc90115f4039d01d801980e000501b001aeffccabcc0181edc5a4fc01d2da9ea9e52ba4c1e1d47c919ae6bd0502990189685a510302008903030180d296dfdd010bbc02c201bf018f030300890bff9e97aedf2bbfc195bbfb3b9fd2d4c2c90309a202a601b7018e5700080198011401940106019b011d83d5fbe5af28bef3e2febb2e9cc2d6cb81035747403b381800062a010301000501a80133c2b1c7cf0112ec02ff01cd0192030300890289d7d3a70101f17f63574f0303008903030ec1ddf682b30109ef02ab01b5018a0303008930f7cf97a0d12b96e3e4a9f528a6ae8aeec70307fd029101ae018952000a48011818010901010804010001000601010300000ac502c601c601990181720303008912000609010303040300140101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block178 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨29,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 493 0x2182d3fc3986c8f72dbbf6f945bfebf439f599f61795a3fc0651dd05bd0294030300891a87a992679fd0bf0ae4e19757fd88c4709b9e87449cd9e5063f9c058e02900303008953b6f1d245d0e6c96fd5b78061efabf7179af7c320cfe3fd062e8a04cd02880303008926c2e4c2c742808cc7cf73000567014fdee0ca9354a8fccaff05058901c701846912000501ce01ca9bc6b70398a0bbc303bfa2f6890323c0048e01fd03030089208cf491d1011c8a03ea01f4030300890192bfccb48b01bffdead5f701d6dcf9e6ed0317ab03cc01f20303008976bfbfb48746caa8c8bb73f4cc82990313c003aa01ea01ab0303008962001e0295010293ced9a1939f0101b2614c420d000601dc01050006e79dc0bb011a8803e601fb0e00066e012cb18e89db2fd6ab9c930194c187c8c10195cdbbf9a931ef93fde30504ae01b87e650302008902fdeb96fd02a981b3f901feccc2b7031ec603e801f1030300893dc5ddf2df01189503c701e8030300890c9e8abc811c959eca9574ae83fae703148a03ab01e601a5030300896c00106c016efdf2d102fcfdbef9029acb9bb7031bf903d301ea030300891e8ec9e38901168e03b301e201a1030300892b000623010501010310d19cccdac3010bea02cc01c60197030300890303030318001b01010504010303030300060101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block179 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨17,1,false⟩],31,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block177 (.nil))
      21 561 0x6a96e2986deb84c06ea5c8e571f9eb8d72b4afb273e3fca1064cba05a6028e030300892efb96f460cb80fd3b83ccb66cd3b6bf478c81f84b8ee98e063b9204f9028a03030089018199c3b7011a8003ec028252000601860101fbdccbe7f3028aa0c2bddf53f499a2d101d2a8b1d1a90291c2bde8d51bfc88b69b5b9694cdc7038ff6d697ad0804df01c00181670302008901adb2aff1018cffa9c902e697f08b03219b03fd01f80303008948b0c281d3011aa303da01ef5f00065e011bc1ce84e4fd1ad1dde38c9108f0c9f6aedb03129f039c01e501a8030300891f001e02eb010bb88bcdc79b8101b2d4a088dba508d2e38db5e4b70301a65d4a401b000602a201050031b1a0956ca88d80658bea802ba9d280248daf800eb8c68006258b049101f50303008944d8ef999d01d4e8ee8eb103c2e48c90df04aa8feba587029cf0edc8fb4200064101048aec8bcba903849cccdda308048a01b27b630302008902b883eebb4385d19301b1f8cc95031cca03d801ec03030089598aff89d30181ef9eeabf0196a1aedaf50316cd03b801e301a24a00084701074301ceedbdb3d101de82b290b50192dfed839b01e5ccecbee7019aaaa7b1cd0503de01aa776124000642011e86e8989b0114d703a501dd019e03030089120006490101a7dfca828f019789f9ee8b37f598d685018edf91e4892fcab0cc830502cf01956f5e540302008903030b9e91878c8f010dd802e001ca0196030300893d000501010301001b01010504010303030300080101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block180 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨23,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 599 0x66c2bff038dba3d615e88ef85cd9f7c939e6e2eb45e6a9bc066786069302aa030300897284b1d63689d1d268f6e8872cfc88835fe99eb80efed881064fdc05df02a60303008940cd98de2587c2811383d6c86c9784d65a93999d2487d6f2063a8c0596029d030300892683bbe4ab4bd7f8d3df7300057001199da89bf508b4b889a70506b201df018f6f12000501cd01f7e2b0951bd6d8a102c0b4ffd3032ce204cf02921400053401b0bf97ab03c48b958703cdf193f50323b404a70288030300892f8badb5c954e3efa4bd67d0909bf7031db6048502852f000652010189ade997fd3aef88c19113cfd895db0314ed03cb01f801b5030300891d0022038601018aadb1f4d6fd0101e06d52460d0006029b010500030300000194b387bef53fccded1e911000564011599ca9ba30788c3b3e10505c001cf01886b0302008902829a83836ed4a5ef24f1b7a50326c204a4028403030089448b8cfa85011ebc03ff01fb3a000501a601cbc2b5bbaf0197e997a6fb7dfcc89ce10319a903df01f80303008908b9d395fb31bbd7eaa745fcda94bd03159403bc01f101af0303008937001301cf01d0d3db9b038f97f8c3018587fdc103239e048c01fd0303008928c8c7c5f9011bf003e801f4030300891eadfba88301179503ca01f101ab030300893b000d018701030aabb48cd70112ba039901df01a103030089019fccc6f2f501c5ccc3dec901d8ccc294b3030ef502f501d601a02e00062a01030310b3a4cab3a50107b502a201bf01990303008911eac688b5e30105ca028701b701960303008903032a002501010504010303030300060101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block181 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨17,1,false⟩,⟨19,1,false⟩],23,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 658 0x303000055cff5d8c5010f9003ba028a01ca0303008916000546010504fc0118f6c993cdeeeb04e6b8ede8aef70fa9d7b7fd90fd03533c34300303008965e7d6b3cb2bd180bad70ec5d5be9d030c9c039101fd01c7030300893a000504f5010704f1010604eb01050007ccfbaba2ac950188bda1e7f9a905bc80e7d2b9c303028f7857491d000802db0102a1b6d092c109b6e983b502ebf3cb90db22a0bcd893028ec8fe8bd70384dd9ee5b901dff3d7c99502d687f8a2f70806d401e4019170030200897482e7a701b78bc48b01d8cff2bd032ed004db024e000503920130ebe5ad02e2accbc50291daf4fb0324f104b2028c0303008937fbe1a08358caf39b9f68f2bc98ed031ed3048f02892f000501e70199e5ed948f2afeddeabb43e8b1bf990319ce03e9028101b7030300891c000e02e50118a1f8f1d53489e3a08938db8aa7e741fdd8b7a346ceffbf8105068c01da018d6e030200892ec7be8b029ed7eee70396e08795032ad404c1028d0303008902aef3f2a903cf9de3b102b680d29f0321df049902840303008907f4a3cdb764a4f4b5bb21b6fc91e9031c8503f80281030300891bc4e98d870117b703d301f901b3030300890184000e01ff01020300000186c4b6acb39d0148454240100006350105001befb5cccb0116ab03c201ee01a9030300890191ccc887f101bfccc49eb501d6ccc2a9d7031287039a01e401a82f00084201068ac9e69ded20dce699a4e118fba9b2fdeb0308fd02bf01cb01a00303008918e3c3dcb1db2b96f6d4a7a71dcb9e97af8d0306e002a101c3019d3a0006170103030280cdb588950103c501dc01aa0195110006210136f8b0b5f9a32081bd9fba8f3296d1b1b0850302e801c901a40193030300890303210037010105040103030303000e0101000100
      (by decide) ⟨11, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block182 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨17,1,false⟩],19,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block179 (.cons rankNinePackedWholeSevenV12component_01Block178 (.cons rankNinePackedWholeSevenV12component_01Block180 (.cons rankNinePackedWholeSevenV12component_01Block181 (.nil)))))
      24 448 0x2b6aebbbf038fdfb6eb03bcb7f4c1032d9704ee029e030300896cf181ad01b483f3e901d7cdad870325c504c8029b33000801b80123c3e688dd35e3cebdf901c5eabca4a30316e103eb028b030300891f8c8ff6f10112d503cd028401c1030300892d001c01ab0104a9b59ad59df3014536312e030300895cf4e4d6f94994d18cfd1a00055a013fa4c7a7ff158c97e2d50507d101f40198740302008901b1bba1ef0399bcaecf02a48aeba90335b7058502a22c00063c0101b192d2eb0399aafabb02a48584cd03238f04b4029516000801da0121aef7ae971efca1c7d3588fb989f10315a503db028501be030300891c002401e20104c8a7f68bc2990136302d2b0c0006280169ebe8dde68ca90102b077550c00067401060001a589b3adccab0104e502dd02a01000067e010303000078fca4c8cb72ae8dd8b70e00055701268faf9dbd0cdabab4bf05068601d9018c6e0302008902cdf2f6dd0294bbcad901f7dff4d7032ab004bf028d030300890284b198df02b7d2a59767f0e1dd0321c20498028303030089030303035aecb5998558f998efb91dd388a5930313de03be01f401b30303008969001d010105040103030303000c0101000100
      (by decide) ⟨9, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block183 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨13,1,false⟩],49,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 238 0x303030304000501b201d197f4ab05c88ce2c705dbf5caa105f6abff990683c799d5068a94e6f30697b081af069dfdcecd080de502f501d801a3030200893400081d01f002be01cb01a0018909000c31010201000601ac01088a02af01c4019c01860a0009140107d002a601c1019a018477030300890f000e6a01ad01ae7e695e0600061b01040008cee4b5b707e486e8dd0209f802b001bb019015000817010480fea9c0890107d6029601b2018d0303008913000a2f0106ebb480e5e30104f801ed01a7018a0303008903030316000c01010c06010610010b1501030303030300010200810a00130101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block184 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 319 0x3fd9c9ea51d849697b909d6dcdd930304cd01bd0180660302008948cdd5c11899f1eb02209e03f501f50303008909e39abfc50119bf03d301ed01a73c00097401050401050c01057801030302000a260122cae7a2dda92087f4a690b50ad7fc8cdae70301c07b675e18000825010201000501a70119c0a28989af2a99aa96f5f71cd49af6f689037c69615c030219000642010009bd02d701da01ab09000601af01110101056101050009e88a939103a2d8dbdb0210f0038701d9019e1500092001cba3c3c71990fcfbad1dfdc5b8cf030dd202e501d0019c17000820010aedd6dcf91ba885dad3098dacc8f1030ac402c601c6019918000a4001030303000dfddba3dfb304d4c98bf5910206e4029501b901961900091d01aa8f8cdce5018e85849ef702058d01fb01b20193030300890303030003031e00210101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block185 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨37,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 314 0xafbfca8bb2495d0b3c730e2bab98d0305ad01cc01876a030200891fdedafb0aca9ea90225bb049c0282030300890e8582a4e1011dd103f801f93a000601c00101b096cadc8b0114c903b601ee01ad0f000f7d01050401050c01057f01030302000a270115e7c989f4f713a2f58ffc8b1280cb92ffd50301df01846c61030200891d00060601050190010326a19eb1b09b10b2e8b9dde705bbcdbdf4cd036c66615d03021a000641010008cf02cd01dd01b00197030300890f0015010107600141d69defbf0113ce03a601e401a40e00082e01060601073a01001d89fde5b709d8d4ccbd0dbb9783df030c9f02df01d0019f190008160102d98d96d30109f002c401ca019c0e000c2301050001d8acaeceeb0c84d0d6d6f90205f7028f01bb019803030089030303001f00060101030003030400290101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block186 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨31,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 396 0x16c4b6da8924948fbecd2afbfbf0ef0306b101df018f6f0302008916f69ebd45bcccf7022cdb04ce02920303008914cbebd344d991a90223af04a602883d0006029c010af8ba97c90118c703df01fd01b50e000a0196010a01d201050c010701980106230112818cd4dccd03c4f8b2cfe10af79befbd8b03028b0191736619000826010201000501c9010df7dbb4f4ef0ac2ce8cbdab18ddcfd4c8f90301ac7b6c641800081e0101bb94ee80a9509b9ceded1adeb4a4cf0301817067620302180006018501000aa402ec01ea01b8019c030300890f001501010a01a301edb0c0d2970113c803ab01eb0303008901f6d6e4df850110cb039901e601ab0303008923000501010504010a69010b8cd591cd03d9c785ef12bbc4efa5030ece038001dc01a618000a4301073d010043efb882ef098ec2bba2a50209b402c701cf01a21500081d010ac2c291faa90d95bde888e302078a02a801c6019f150007250105060105000303040006190101d5f1f39a9b0103a601d601aa01960303008903030300030319002f0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block187 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨13,1,false⟩],33,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block184 (.cons rankNinePackedWholeSevenV12component_01Block183 (.cons rankNinePackedWholeSevenV12component_01Block185 (.nil))))
      22 362 0x1a3ec8ca9b08d02addaeaf6e49f0201ee70544714000a02c901050064fbcea8cca10102ac029c02950f00065901018581d990c723afc3c6b72cab9ddaed3ea2d283d9479eac988f0505ec01d5018b6d03022400060181010600039b9880ad0120b2048f02800e00076b01b3f2be99ef07b8fdccf6e50216be03ca01f601b10303008918000f01010504010a6b0131a2f2baff10b6a693d505bce286c7030f9a02d201b601820303008914d8dcb2db2297f5ddd9020adc02a101aa7f03030089320005280105ce01e101967868030300890c00050101091c010400020300061801030100065e0109018c01055201050002ddbdb1d5010fb802f601d3019a1000081b0107e79fe8e30abacef2a1020cbd02d501ca01991300091b01bca3959d05bbc1d7df0209d102b801c001951200081d0103030303030006999598d9df01069a028901b40192150008170102bbecfbddb90104d501f001ac018f030300890303031600280101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block188 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨29,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 238 0x3034eeff5e31aa5a7a1022fe504e20298030300891cb4aef909bc8fd30225e704b9028e240006760107a693b0c3011aa003ef028301b80303008912000c01010601e601050c01053401020100110c01020100073c011301be01077d010daa9caf8701198303dc01f701ae0e000829010a2501051b01f2feb2cf06d7cdcb85020fcf038d01e101a91200071d01073e010199f3fbdec5010a8702d201d301a50f00071b010548010497f18caea30107c802b201ca01a2030300891300080c0105000200080801050601000303030303f5b3cc838101028b01bb01a401950303008900000303031d00340101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block189 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨23,1,false⟩],49,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 196 0x20303030505000606010802870106018e010301000c3e011501ef01070181010d83b5cccd011fc70497028b01b90e000e2901081f0115fdeef4a52896c5e3970213d803be01f401b313000821010b6701de83fdadf7010cd702fc01e401af0e00071b01057301029ac0f4f6a10109c502d801db01ac0f000c2f01050002000a0801081b010281f7cad38b0102d101d201b1019e0f00071d010003020005180101c49799a2d10101da01ae01a00198030300890314000f0f010303030300360101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block190 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨13,1,false⟩],25,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block187 (.cons rankNinePackedWholeSevenV12component_01Block186 (.cons rankNinePackedWholeSevenV12component_01Block188 (.nil))))
      20 424 0x2b6edda88addb67cf9e82e4c90201a0534138030300895e8bba91930107ad02df01fa01cd0303008929000a400104cbf8ace0edd1079bb2d9f1c9bb0269463b36030300891700051f0103028185c3edb90113ec03db028901c403030089140010710101ee8ae8cdb50102b07f5b4b0c000c01e50100001cf2c5e928c68dff0229a904d302961100060185013180e6f7ad3197c38eef021cd90485028b0303008905acc8c9d71784e792bd0218ab03f0028501bc030300892c0022028e0109def5e2ea91e315b7afc485afa119aa988f8eb98b0363443a351a000630010185b3e8a9219987b4c3021f99049b029211000643010ab4e1b8d30cd388b2990216d103ea028a01c00303008917001401a0014a8dd18ba0b718d9f0aeb5bd02029c7a594a0303008916000601820105003dc8e0aab55185ab94e90c00054c011b81e3dca35e8387dbe10506fd01e9019372030200894498f9c954c895fb0230ef04e9029a25000630010303318380afa73198a0f6ed021aec03f40285030300891dd7e9f3c514c2f5b8e70216e203df028001b9030300892e001101010504010303030300100101000100
      (by decide) ⟨12, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block191 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 277 0xa39010203000a8102f501f601c601ad0d000902bf01070195016dcaf5c7d90102cc01eb01d001c20e000602a1011229012fade58ac130d197eacb0217eb03ea028401bc13000e4a01081f012de9f8ffc30fa3a8aac1020fad03a201f301b813000c210105f4f4abf68d04fee0c5a5af020bc602fa01e901b415000829010925010003030300071901e98284b9e70105b1029201c801a90e000a2101030305fda6a9f78f0aa5ebcef7c502039801e701bd01a617000a4d0104b9b69ffefd06a890d184ff02028801bf01ab01a01500092e01828cd2e4c10101e101b701a7019e0e000817010182e1a7c78b0101c301ab01a3019d03030089030303000303000ee204ab02ec02a401ff030300892800470101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block192 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨13,1,false⟩],15,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block190 (.cons rankNinePackedWholeSevenV12component_01Block189 (.cons rankNinePackedWholeSevenV12component_01Block191 (.nil))))
      20 293 0x69f01e7019475640900070291010305003cbeaecdaf44e4c6f1850220d304a0028e01ba030300895c9cabcba96a8dcefe9b23af9aaa89031ab103f0028301b932000601a50104034e94c9cfa501cdfae5aa8701f8c7c3f2fd030d8f038201e701b01c00050f0109ef02de01dd01ad0194030300890e00170101050401040304000005000d0a01087901000002001001ad010808010e380130d89ed7c9cb109db4f2c3990201854f4039120006330105d3d6c6830101f701dd01d501cf0e00065101000002000a4d012083f4e5b9bf010380018e6250030300891100063401050005ffad93e5d7c507a1ccfaa6d79702403d3a370303008901e8d8bed18d0106d702ce01f201c8030300892c00050c010708010001000504010303030300200101000100
      (by decide) ⟨7, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block193 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨67,1,false⟩],69,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 206 0x17e7aeabc7db01019770635c0c0006690105007d809501a3cacf36c3c50342f106e80303008937b0efecf342efed94fd4596869cff03399e06ca038e030300892f000b6901d4ca94c69701238805b502ef0303008913b68ec980fb268db292ddf50cd9e6869fa70320bf05a102ec030300892d0005350189f0c3efc30114e104ce02e10303008910000801011e500106c7a3b8d8c10120b3059a02e50303008901bddafc8dfd20d3b8bec8931cb1a6879db1031e83058702e3030300892e001c23010a01010301001a0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block194 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨61,1,false⟩],69,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 227 0xafbc8f38ea50101a675665e0c0006660105000303716300820303070003031dda83ab8d1cbefcd98338b0b689810337b206ce039b2400080195010a0191010dd0ecc8fb890126c205d6020c000501920109f9facec8851a91f8c2988b269df5e3ecd90323d805c102f819000615010303108d91edc2dd0116e704ea02ec03030089030315002001010622011e98b2a9b526d8cbd8db3496c3ffc9032db705fe0380028a18000838010501010313e1e3ddf10119e504d702d101fa030300890ec9d6b5ed4a88abe0a318d88ecae103178704c102cb01f9030300892f001b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block195 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],67,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 327 0x629012180b6f09abd013ccb099a0b000612010289b98ea88e8b0142af08ec0c000b018b010d01850126968db1014c8d07e90303008925cc82bd14ebb5f370aee0910347eb07df030300892200053701faafb8b3e501379507b303d20c0010018f011c02800145d183a7d705a087dcd930d0e4b4f30348b608bd1400054f010606010501da01070003031ac4e2db0145ed07bf030300894bd4c89f0197a1b3f16790cddb0341f707b62300065e012c88898ad916dfb084c707cabad6ed033aff079b03c51600057d011901a10101c0d9814ab4b759d6c9035af307f90303008901ad92bf01bdd4f901c0fbeb034de307d6240006280104f3edddcd0140c6079a0303008923dbc8aed92ea0bb84f730ae9ee2fd033cf60791030300890303089e989adbe10136c206f703b903030089390015010105060106000200080101030100180101000100
      (by decide) ⟨33, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block196 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩],61,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block193 (.cons rankNinePackedWholeSevenV12component_01Block194 (.nil)))
      18 303 0x888f29a80fff70101cd7f690c000618010600018a96f35be2cd01a0ab870361cb07fa1200061e017a6c0200067501019dd28501ab8edf3984f5034a8f07bf10000601e2010b82ff93013dc1078403030089489d92ced74ffac3ba991ad3c193b3033a8806fb0303008902faddd6a12ed4e1f0ef37b3c98fe50336ee06ea03b23b00054c011701cb017b6700820303070700053c0105a4abe0d50138eb06e10303008907e9dd83a710dbf7d38905c9a7f1830335d306d903a70303008928001401850127f488b7c92fdde285c731a68dc8ad032ea5068d038b029603030089001d00154f0166a4e6bbd10171645e5a560b00062001040035eef6cc9932a5f49eb73fd2ddf5bd032e9905f502f201ff030300891e000501010f1b010e1201030302000e0e0103030200130101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block197 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩],53,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block196 (.cons rankNinePackedWholeSevenV12component_01Block195 (.nil)))
      21 236 0x30303030405000c01b501fb9af7014ea2088b080007510107060106710103030ef3b885013fcc07930303008952b698c8c1218af1e58f29c09098c5033c83078a0303008921b9f2dc8707dc90d0a902c9b09ae30338dc06f903b70303008941001601d30155b28b01a9b4ed01ba9be70352e107ca1000065e01030307007498a0b1409ed89f66c0ccb5033eb3078203ab1700105d01060002000d5901115301050066aefd53c0e3019dcab9034bfa07a20303008903031ca9e4b8bb26ff8c92b50cffd9b0e70339a206dc039f0303008931000c16010d1e01070c010a0a0103030303030500160101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block198 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 275 0x6028a013fc6e2f3d6930135ae09880b000564010701980101a7aaa3018fb4b901b1c6ab03609908c411000a7701239aa2d1014fea0881030300890bc6ca9557e7f2db0186d89f89034bad07f71f00084e0130ad8a9bd318f9edf4fd08a8cfa6ff0339ef07c903d9030300891a001c01ca016faae301afb39501bc9b9f0367f208bf030300891400050601055b0107002ea2feaf0149e207da030300895cdee6d3019b99f5fd68b8e3df0345d107d0210006660122f3edb0a52fe98baeeb25bdbca2f9033ea707b503cd030300891a001501010506010600030303030cb3e1d0c10136bb06df03a9030300893bdae297dd34c6c1a0b311c295e0910332bc06c703a603030089030303030335001c0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block199 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 255 0x7029301d19bf5cab8ed0129d709bf0b0006730157b48b7cfbd101abb3b3037bbe09a2030300891300067e014ee6f97afdc301aaded9035d8e08c90f00061901000007c0b2ab6385a2c555dcc7f70352e208a813000801800110ecbf89d3013fc807f80303008925f5def7bd1ddb90b6831c8980dc910336ea07be03e80303008928001f01010c0601055e01070022dcc3990151830889030300893efda2cd57c283831d968181034cbd07ff20000861010ad5f0e0db1dd3f2da9509f1a69e87033ade07d103dc030300891a001701010b060106000200081f0149abbae3729dfd8d5ae4e68f0337b706ef03b3030300891700060101030100200101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block200 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨47,1,false⟩],63,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block198 (.nil))
      18 183 0x3030303050063c29d01bbd2af7fb5f1035fad089215000870010700030305d2d2c50143da07b0030300895ef8aab73bab81f964efafd3033ff407a703c00303008928001a50011af4aeaf9b0131fe06bb039d030300892ee896c69f2dfbb185d12de5cff8db032ea906a3039a030300892a001b6c0106060105460106b9d9c5ed012e98069b03920303008937fab29cf91c8f86eed72aa8b8869d032ae60684038f030300892a00181c01080101030100160101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block201 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 221 0x801e6010d6d01096101000065c7fced0ba3858338bbe8e10355c908ba130006018201030315f9aa8fe50141dc08890303008908a7f1b3b50138d807ce03ee0303008920001f0101060601056901070072dfbd65aad762d3a90358fa08b0030300891ed2a1ff0153e3089a030300894beae1fb5abde0b51e94cae7034f8908903200064c016fa4a1dd3f8de2b36690a5910346e007f303e1030300891700150101060601052d01060003032ae2a1c1013ded079803bb03030089030311c691cdfb0136a206f503b8030300890000000003030303032e001c0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block202 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block201 (.nil))
      23 164 0x869010e870aa600820303179708bb008203031fda05d30082160006040100000200086101189294f1014ed208ea030300890d00050101030402002c018b018203030c820abd00820303188508a4008203031ea206a300821900050601051f01070001a4a3d5018edaa701b1a8a50362e308f503030089030300000303030324d1f4d70147cd08b60303008907f399a7ff013de107f903fc030300893c002b0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block203 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨11,1,false⟩],49,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block197 (.nil))
      16 384 0x3030303000501f501030332a9eac3dd57dfc0f49910e3a3c19f01e6fd80e9b702d289efbdc301a080e3b6bd028b8dd28ac95984c683c3080df8038001e30302008902b4d18ce19b0184a2e0f2e703b4dfc58c890885a8cba12c8bcafbcd02b8c28ce4c302dcc8af94ef74988fdca5080bb702e801dd6d00067f0111c6ba92f10107d302ba01d401aa03030089120010730106c9d2968306dafdd09706ddefc4c504bf88818b06e3d3ada104c1f9f5b906e6c5a1cf04c4ebe9e7080abf02d901d601a7030200891bd9c2edd118bfc5e9f5099debcf9b089597a3a716ae9d928d0507f302b901cd01a45700065a010a58010c500105c0c1b3f705a5c6a19506dfb792ff0309c702c901d001a30303008916a7ebbbef17b4ade68b129ac088a507e6e4ccd902ccf6eef305079802aa01c701a03e000634010a480103030a9fb799a522c3d6c6d90f91aaedf70bc19cecf31ba3bac4d10506cc029e01c1019c0302008903032a0005140104e201f801b5019701867b030300890f00150101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block204 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩],69,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 219 0x39c9e789f1dd0102910196796a0d000c01b60105002ec6addfbbbdcb01018c746a0e000813012bc78ecefc91f3016b68650b000630010600030319d4adb187013ad6078003b30303008951e1e2c4ab03d4fdf6c5438deaea970336af06e603b0030300892e00055d01e589fba6f30122df05fb03a30c00064401018ddba9e5c3011cd405c4039302ae0f00247b0138d1c9d3f5c5016d6966620b000623010501000a2f010525010dbdcefffafb011ad2059c038003030089030313000e270108010103000001bd01a201990193018f030300891100290101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block205 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨61,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 260 0x808010000000004000664010fae08e7008202f9c08abb0146ac08d604a01200147001038ad5a1fb83810102f401ab01810e000d018d010645018203030f9709a30082030312ea08e30082030314b607f6008219000601b4011ab205c400822be7d9d7d10185eda4ff27d0a4c3d50340ad088e04831c001e01a70101f197dda7b4890101b60184740d0008140129e59b89c0f18101018b766e030300891000080601060002000545010054cec4a9449796a7018092d5cd0346b507df03d7150008270118bdc4f3e1012cff06e403c90c00061301589da9c8f9cf01258e06a603b8030300891100070101036b8d9ec8e7f70115f105a3039f0303008912003f0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block206 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block205 (.cons rankNinePackedWholeSevenV12component_01Block204 (.nil)))
      33 253 0x10bbc0d9eaddff0102d301a37d0d000a01ac010601a6010cf209c900820303149f0899008203031bff05c4008201f6c1ceb1b1ed011f8408d7220006200109c5e7ea9bdff909b2e4e4e0f3d70390f6f6f5d19d0320a608cc030300891e000601840113f1d8d4af409ec4c98115b4ec98ab0343f6089a03f3030300891a001801950160a2be8db5f70101a57e700b00081301209cd9df9cc6bf017f716b0b000640010600020008500103034e8eff9bd752d2e4acd953c6defcf3033cda07a903c90303008900000000030303030d899cdddf0128fb06bc03bb3000061301249edfc38bb10121e4068103aa0303008911000701010301003f0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block207 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨37,1,false⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block206 (.nil))
      25 161 0x30302000618010bd2b2ee93f7d90101a3019601910e000b220109320118dc84b4c181a70101aa0195018d030300890303051500146001063b018203030dc1099f008203030f9409930082030312b008e0008203030303168e06ee0082030301afc08e990142c508a00489030300893500190101110601060100062001051a010bcdcdcab1013b9507d403dd030300891000060d010601010301002c0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block208 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨47,1,false⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 110 0x7210106040103000003d1dca8a2e10120af07c904d20303008914000e220100000285dbf3ad013de208c404b20e00074201110601060100083a010d2c0108f108c90082030304bcfbf9a5014088088c04820303008918000d0101050a0106060103030303030500380101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block209 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨11,1,false⟩],39,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block203 (.cons rankNinePackedWholeSevenV12component_01Block202 (.cons rankNinePackedWholeSevenV12component_01Block200 (.cons rankNinePackedWholeSevenV12component_01Block199 (.nil)))))
      33 217 0x3030398abeedf010cd502ba01b401840303008914000501b101a5f7c7c6e30106d101f5019f7d03030089448988eec10105ae01df01987c6b1f000d01b40109240104010007140103030400020500071601060c01030100050101065501050003030ea90ab90082030312f70aa7008203031e8306b500821a000b0601052b01070058d9eb7da1f101abc093035fc508e20303008904a1b1c5b6edaf0132c208d72100062d010303030302a4e6e90145a008a5030300891bbeb3d3a706abf89d89028ed2df83033bde07e803f6030300892b003f0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block210 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨31,1,false⟩],75,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 235 0x14a484ce8c93c90101a77f710c000814010cc4c8ccc4c681010180716c0c000626010600020008019201588397c5e914a88fa3e706e2dab6cd0340f207b703cb1600061401030302ad8eba810129bb06c103bd0e0006560101a4d0d3eb8f012299068603ac030300896c89ffe3f1011f9f05e903a702bc1f002601a2015197ed9a87010183736c670b000623010501000a41010537010ad381ec8ad9011fe705da039703030089030352e3b6c8c9011a9d05a6038802a72100123a0108010103000001e201b101a2019a01940303008901a0f3978ea10113b804cc02e90298030300892400250101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block211 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 257 0x15b49da3d1d0c501039401b201840e00084d011796bfd1e333a9f8becd38fad0d4af0337fb089004a01600061c010992d899d50c86d5e7bb19c7aab5e90345f708ba049216000655011f87eac9d4cbed0101c5018a770d0008140116bae5e7f6d8850101977b72030300891000080601060002000551010524013cdbf89f8d018ba19f8338aef3a381033e9707ed03e5030300891a000670010303030313c883b1e50130f2078903d6100006130102dafdafcdcb0128aa06c803c40d000c3b014e80cefaf1930117e405c003ab030300893591cbb59df90115c105a603a50303008916e28fff81c70113c2059103a0030300893300070101030100510101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block212 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨31,1,false⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block211 (.cons rankNinePackedWholeSevenV12component_01Block210 (.nil)))
      26 197 0x3030303050034f6a8d8dc8f0102c601a401806f1400063501050003031f9d8bd8c71cebfecfe938bfb6dba3034ab408cb04831a000855012fe68798d0c5cf0101b50184740d0008140102a1c092c0d9d701018b766e030300891000080601060100052601030003033b9785b8af0dd48b8d8104c6d984ab0342bf07d403d71a00083d01030303031affad8187012cf006e303c903030089030301cca996a09901258106a503b70303008946c79388e70121e8068703b302c2030300893900310101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block213 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],49,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block212 (.nil))
      27 117 0x303020305070005060108300102010027019a01086b01050100093501082b0102cd82a3bbc5011eb107a304b70d000612011288cec7c3012ddd07ee04a90c00052e010c0601052401060002000925018206d6fda3cb013cf507f203fa03030089000000001500080101030100320101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block214 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],157,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      61 250 0x34e6c7ecaa8f0126f9079004810303008939fc85c7b2b10123ac06f403fb1e000e540142f7cc9db7f30115ff05ec03df0d0006240146f398d3ceb50111e305c803da0303008923ad8583aaa1010fca05a003d11e000815010683aa81eab7010d8604f703c5030300891100080101063b0119b9fb9e999d0107f2049403ac030300892ab7e09ba0a70107c7048b03a91e0006130122eeb0d5e9c90106c403fa03a60d000a3b0139aa93d4a5cb01058803cf03980d0006240164f0aecfe3b90104a603b50390030300892bc4c8a1d4c301048a03aa038e0303008922000501010307f9e9dcb30103b10392038602fe030300891300770101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block215 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],33,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block213 (.cons rankNinePackedWholeSevenV12component_01Block214 (.nil)))
      31 172 0x30304acd098cd01498308eb04a710000601b601030100054f0101e7a190e7c5012b8907b304880303008911001c01a0011382b9f1fdef0103d001da01a901930f00054d01080e01051001030100050401030305000400080c01000003030005000c0601051d0106000303000002ad9983fa8701199006d604a203030089170005060103000003030300030309d3bdd297ff01019c0192018d0189030300890303051f003a0101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePackedWholeSevenV12component_01Block216 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],75,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 124 0x100601060002000677010fdba28ae34fd38de38d5cb7f08eaf0345af07d703d5160008710102c1f0c6eb012ca906de03c70c00071501e286f7afb70101a10194018e018a0e000648010401001601010f34010501000a2e0105240104fda692f30121ff05f303a00303008910001014010801010301001c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block217 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],63,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block216 (.nil))
      25 233 0x62c010284fddb8baf011ccd078704ac0d0006130102c9a683b2a901289507bf049d0d001801a30119e4c9e8bb013abc07de03f30c00067f014fe890cf4389b1e17fe3b48b0351e508ac03f0130008140101ee8d9ff70134a207a803e10c000601a001030302002a01b101085a01050028d3f3faad34d488e1e328ff8996a10332de07de048e1800053601110601060100052601030003032fbffafee52e8fd288eb2decb0a4b903478a07f503e203030089000000000303030309a3a692bd012ffc078003d3320006150115fdadca9ad10101ae019a0192018d0303008903030416002e0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block218 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨29,1,false⟩],55,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block217 (.nil))
      28 173 0x200070e010704010d7b010b520116bcf581d901309307c404850c000653010801010301002901b501030302000a1d01000003f38bbb84d7011aa306ed04af0f000524010c060105330106001790e791c5012fbf07be04830e00061b0140aada9117d7b996bf3afab9cb9503378207dd03ff0303008900000303030301a8d9d4990139b407d503f02b000615010bac9ddc99ed0101d001a9019b0193030300890303041600340101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block219 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨29,1,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block218 (.nil))
      27 94 0x61b011ff4eb99c50101b701af01ab01a70303008903030415000a7001080e010638010504010572010c0601090e010a3e0106010008340100030200052f010401001801010f16010612010301000d120103030303050500160101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block220 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩],75,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 95 0x200090601050e01060100070401063c011fb79db6b90137f107c803eb0c000b50012001010b0601050002000c3401029984fe91012aef06cf03c20303008910000616010401000e0101050a0106060103030303030500200101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block221 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨23,1,false⟩],25,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block220 (.nil))
      31 103 0x303050500062201070401050100070401074c0106080100000003000724010d2e010fd8b6bdfd0141f3089b04870c00193e01091001050100050a01060100052001030303031bd5eda1af013cbd07ef03f9030300891400050101030402003a0101000100
      (by decide) ⟨12, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block222 : (⟨[⟨3,12,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩],97,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      52 197 0x30303030500000008000601d3015fc395e9ad0114db05a503a802ce030300891200082a010a260150daa489e50116b3059e039802bd0303008912000a019a010a2e016abef39797010dcb04a402f102ac030300892089cedfa9010bf5048a02e902aa2000061c010858014db3a2d9db0106a5039c02c3029d0e0006270127f293c18d0104dd02f202b8029b0303008901c3c5b68a9901048d02db02ad0297210008170101ccdcb6b2ff0103a202bd02a00291030300891300070101030100650101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankNinePackedWholeSevenV12component_01Block223 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩,⟨11,1,false⟩],13,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block221 (.cons rankNinePackedWholeSevenV12component_01Block219 (.cons rankNinePackedWholeSevenV12component_01Block215 (.cons rankNinePackedWholeSevenV12component_01Block209 (.cons rankNinePackedWholeSevenV12component_01Block208 (.cons rankNinePackedWholeSevenV12component_01Block207 (.cons rankNinePackedWholeSevenV12component_01Block222 (.nil))))))))
      36 205 0x303040500074d011d9b81d1e7cb01049501d201977e0e000a310112d8a6e5f50104a0039c02f702e50303008900130007760133bbd7adb18b0101a0018076700d000741011d01a20103d1e8b69d02e7b2d6ae0485e7d4e202d28ea9cb041cd403b801d1018c1d000a1a01050001dfcda0d10112fe02fa01c40189030300890303051700053e010501000b040100000303020309eec7d88909b1b4edcd0fa9cbc5830992ebb8af0f8b828fe50508b002d201e301b903020089000003030303020303033600450101000100
      (by decide) ⟨6, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem rankNinePackedWholeSevenV12component_01Block224 : (⟨[⟨3,12,true⟩,⟨7,1,false⟩],11,7⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePackedWholeSevenV12component_01Block223 (.cons rankNinePackedWholeSevenV12component_01Block192 (.cons rankNinePackedWholeSevenV12component_01Block182 (.cons rankNinePackedWholeSevenV12component_01Block176 (.cons rankNinePackedWholeSevenV12component_01Block175 (.cons rankNinePackedWholeSevenV12component_01Block174 (.cons rankNinePackedWholeSevenV12component_01Block173 (.nil))))))))
    37 73 0x100050401040306003fd3c183e3012aeb0a910696030300890000000018001806010523018204020008010103119b0add0082030311b70ad7008203030303041400460101000100
    (by decide) ⟨5, rfl⟩ (by decide +kernel)

theorem rankNinePackedWholeSevenV12component_01_closed : (⟨[⟨3,12,true⟩,⟨7,1,false⟩],11,7⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankNinePackedWholeSevenV12component_01Block224

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro n hn ho ha hp h3 hc h5 h7 he
  have hfit : Slot.Fits ⟨3, 12, true⟩ (3, n.factorization 3) := by
    rw [he]
    unfold Slot.Fits
    decide
  refine pseudoperfect_of_fangSupportPrefix (head := ⟨3, 12, true⟩) (ps := [7])
    rankNinePackedWholeSevenV12component_01_closed hn ho ha hp hfit (by decide) hc (by decide) ?_
  apply fangSupportPrefix_of_divisibility ho (by decide) (by decide)
  intro p hm hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hlt <;> simp [h3, h5, h7]
