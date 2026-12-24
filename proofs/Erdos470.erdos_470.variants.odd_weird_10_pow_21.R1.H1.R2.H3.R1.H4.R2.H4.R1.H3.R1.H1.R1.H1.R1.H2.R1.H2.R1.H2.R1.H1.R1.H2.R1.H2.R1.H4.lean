import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Source: OddWeirdSubproblems engine adapted from merged Erdos470 proofs on lefttosolve.com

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
private abbrev MK {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts (10 ^ 21) cuts) (fuel count value : ℕ)
    (hc : checkTwoTailBandBlock (10 ^ 21) fuel b cuts count value = true)
    (hlo : 1 < b.next := by decide) (hodd : Odd b.next := by decide) : CB b :=
  checkTwoTailBandBlock_closes hcuts fuel count value hlo hodd hc


set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block0 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],83,4⟩ : Box) :=
  MK (.nil) 24 388 0x50801800100060189010a01e60115039e01a101000610010901f80191040103001201de010181020300060186010402020006490177020200042a01760402000005b0e2cef6afc68102b4aeea95b7cb038982f9c0a95fb0f0b316f78702eb2709082600082c010d04c3010a01e2010703c801040102000a02be0105070105018e019b7b02000c21010755018001000501f7017c010005029b017b01000d02fc010a6f01730100090398010a31010a4501130196019a7a0200080196010667010d7901870100050701018874030012028f01736c02000a06016f6a008204000801f7016d04010300040c010e02b6010806016867008204000655011f018b018d77020008018b010806017d7102000c2a011401950108060175700200160195010573017000820300160101180191010189740300040c010416010806017a6f02000c340106160169670200083c010e2401080601720100054a01080c010c180103066f6d008206001118011730010306716c008203070011120104060200250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block1 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],109,4⟩ : Box) :=
  MK (.nil) 30 103 0x142c010e6a013e01d201200196011801a0012e01ba014c01b401200194011e7c011201c8012401d0012c72010602010e06011810010e3a010306020016019201260186011808012a4001019a01980082030608000412011c22012e180103060200210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block2 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],103,4⟩ : Box) :=
  MK (.cons z8Block1 (.nil)) 34 155 0x30019d0178730200040b01050d018a7a02000a0d010184780082050008060119018a018801000763010e05ae010a2c011603e2012803a2010527018179008204000a2f011801c101018078008205000a01f201360380013001ee014602f8012002f6016802e8012456010c48011850010e0c011e36010620011028014220010c3a011616010402010e0601160c0116080103060200450101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block3 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],109,3⟩ : Box) :=
  MK (.nil) 31 265 0x60801180187010c79010673010507010501be01847a008204000c01f3011603950107029301837a02000464011603a6011801b8010c01d2011402fa010f019c01c401c90300061001070c01c601a20300040c010520019d01900082050005018a01ba019d0300051601d601a3008205000901fc01dc01a50300050801cc01a003000501a001c9019f03001201a8010842010e01ec010830010a06011201b601029b01be0400113401b4019d00820500140601076801fe01bc030006680106640104320101a3019c04000508019a01980300044c010198019700820600141e010c3e010c0601060c010c1a0101bc01af008203060800081a010a0c010a0a0103060200490101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block4 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨97,1,false⟩],127,3⟩ : Box) :=
  MK (.nil) 29 335 0x30602d101d206000d01cf01ce01a503000601bf010502e701930100041901045101060801da04020300051c01c601ab0300051c01c50100042a010801010901b001a00100051601eb01a90082050009038401f101aa0300050801de01a50300057e01db01a4030018019a01161c0108028e01106c010f6a01a701c603000a6a010532019f0100065a010501d201a9019a0300051401be01a10300097a01c201a20300050801b6019e0300054c01b4019d0300044c012001b201028f01c40400061001070c01a6019e0300040c01051201af0100040801081e010514019c01990300051401ab01a000820500073001ae01a10300050801a4019c030004280101a2019c0400043401120601074001f401bb0300064001063c01046201019f019b00820600140601131a01cb01b50300161a0101bd01b2008203060800081a010a0c010a0a0103060200450101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block5 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨97,1,false⟩],103,3⟩ : Box) :=
  MK (.cons z8Block4 (.nil)) 18 292 0x60a012802c9010602f2010604a101877902000816010608010502c701a3018203000a3f01072b01977f008204000406012302c501a1018103002202c4017f7502000518017301000e18010806017a7202000e3601080601767102001401ea01080601716e02000c01f601080601726f02000a65016e6d008204000a03b1010e7b013201d601051301887a02000406017b750200081401050701051601967f02000d01c501907c02000501af018f7c02002501c501947e02001401c5010c4a010806017370008204001e01ef0108280124019901060185010507010516018c01000b3d0109070101867b03000627011206010c2f01018a7d0082030607000c1a010a0c010c32010a14010a0e0104020103060200061201100e01030602001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block6 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨97,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box) :=
  MK (.nil) 23 432 0x202018d018d0600052a019501ec008205000a04ea010701c601b801b900820500077a01fd01a503000412010b018401fc01b30300052401f101cb0300183401069501cd0400041001094e01bc01c60300054001b001c503001e0184010b01c601e20199008205000872017b7102000d3401ac01950300053401ce019d030018340102b7019b008206000b3601c4019a0300055001c2019a008205001c03b7010a1a01044e01018c008204000c2a010b028e0189010005250193018900820500145e01051501987e0200050701927b0200055401b502020006450104020200073b01a9010005019101a50100060801a4040200064501890100040801057a010f0186010d5601b40100040801030601b30183008200000a000901bf01b10100061501b0040203000661010501aa01a7010006019701a604020005018f010b1001a101000622010912019901000568018702010300095601850401030012010122160104120101950181008206000a5701065501050d01a704010000019f07000613019e01000b13019b01000613019a01000a13010193020300041a010192040204001001011006010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block7 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],97,4⟩ : Box) :=
  MK (.cons z8Block2 (.cons z8Block3 (.cons z8Block5 (.cons z8Block6 (.nil))))) 23 382 0x903d801b1018303000d039a01b40184030006260110019d010703a80189760200051a01847502000e1a010507010502b601837402000e7f016d6b008204000402010e01c8017f0100050385017e72008204000601010503f901041401095a01077a010401000d67010c029d010e6f01080601786f008204000c0294017a01000502ac017a70008279020600040901780402030006200173040103000a03fb017101000620010c2601750100070289017501000405016f0201000005001e0289013202850105140185780200051401827702000814010507010516019901000b3d010407010601ed01927c020025028301977e0200140283010e7801777202000e1001757002000c1601080601716e02000e0192010e0186010c7a010a56010814010e62010864010a7d010677017d76020004060176720200040d010716018e7c02000516018d01000b3d010907010188790300062701120601061501061301018c7b008203060700080e010c10010406010306030604001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block8 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨89,1,false⟩],109,3⟩ : Box) :=
  MK (.nil) 37 220 0x80a012d01a801a101850300051801a0018503000c1801019a01830400050190019901000e01ba01190192019e018403000c0192010c03da010a03b6012e01e6010a02fa010a0801018502000a2a01180388010766018401820300062601100198010d01ae01f001dc03000a01ae01052e01b3019a0300040c0105019001b601b903001222010d0182019d018f00820500300188010c16011e5e010e3c0102a701d200820600060401082c0101d001ae0082030608001a018001201801041401141a010408011428010a0e010c1801100601030602005f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block9 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨89,1,false⟩],101,3⟩ : Box) :=
  MK (.cons z8Block8 (.nil)) 19 418 0xe038501069001e30082020272720a000c02d3012702ed01b5018903000516019f018103000b02ec01d8018c03000502d701d7018c03000c6201091a019401000c1a010f058b018900820300083e012302be01d3018b03002302be019d7d02000f02be01967a02000d2d0181740200092d01907802000613010b018901877502000d02b4018a7600820400076f01847402000c02b301123c016d6a020004500110010139029701ab01880300051501947e02000b029701c1018a030005028201c0018a03000e340123029d01bd0189030023029d01907b02000f11018a010010028c018577020010029c017e010007028a0107720180750200080a017b7302001a029b010a01db010e14010e018d010c7f01051501a10185008205000475017a01000a01960101af0187040004080101ae018604000f5f01a5018403000428010e019e010c019201072601ac018603000e25010a6801063801051101867902000e11010181760300061001080e017c7400820400083801061801760100050e01081e0178720200080a017370008203060600080a010a0601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block10 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 27 406 0x703c0018e780200040e010703c901ab01ad0300043a010c04d1010c0393011603e60106028901018c0200050801b00186030006019d01063101f604020300091601eb04010300077801d90100060c01050801d104010300050701c50100067601c4010005018901a70201000005000502a101970203f298f7cdc08afb21f1c3c3b38106d58a89b31a9fb11b8f01950d0108030195020324000401011201bd011302bd01f8010006080101f701900082060004110101f10200061301f001000601ab010d019801053801d50100062b01d4040203000d01f401cd01000801c6010b6001c10100066001c001000501e601a50201aaed8cdda3c09901a7a5abc0ebad01b1ef9eefc5049696cf03cea105e53909080301a3020328001a01c101114101e70100064101e604020300061e01061a01019d018d00820600105301143d0101e10200064501e004020300071201d70100081201091c01c7040200052f01103b01050d01c10401000001b7020800040e0101b604020000019d02010a00040e01030602000c1a011401010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block11 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩],127,3⟩ : Box) :=
  MK (.nil) 34 356 0x202018501880600073001e401000a70010704b001b301000902b001c0019f03000702b001e301ad03000502a6018a01c5008205000966019d01c70300050801e701c10300042a0102e001bf0400043c011b01a401b4019803000c0182010b5c018a0187008205002802c2010e02ae010f01d601d801db03000a5e01052e01a701990300040c01054001a401bd03001222010d01aa0198019203001001aa010b7801bd01da0300061001070c01c201ab0300040c010520019a019800820500056601b601a50300051601f201b90300041e010701d401f901bb0300050801e501b5030005019c01e201b403001601a4010c3c01075401a301d20300115401da01b3008205000e06011001bc01082801144401028001cd04000c4401045a0101b901ae0400050801ad01a8030004280101ac01a700820000080018280101f101c900820600060401160601081201102a01030602000c1c011a120103060200450101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block12 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩],107,3⟩ : Box) :=
  MK (.cons z8Block11 (.nil)) 18 296 0x2e02aa010602bf01071501907e02000b02aa01cd018f030005018301ca018e03000e34012302b001c7018d03002302b001977f02000f1101907c02000f01c0018b7a0200052b01897a02000815010b7501837702000d02f00185780200056701847802000a67017f76008204000634014401f001051501b0018e0300051501867c0200040e010701f501ba018d0300057801b8018c03000f5f01ae018903002501e301b6018c03001c01e3010701bd01877b020008180107640182790200056501817902000866011601b8010c018a010e0182010e0e010a420106620105480196018a03000518019401000e4001018f01870400040801018e018604000628011206010616010614010193018900820600080c01040201030602001a120103060200270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block13 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box) :=
  MK (.nil) 26 381 0x72f018f7a0200040e0107038201af01b303000422010c04bd010f02ea01c8019c0300042001147d010601e1010193020004080101ab0185040005710185020200056201840100070f01ef0100060801ee040200060701e50100067901e404020300075801d5010004580101b302000902ec019f01001201c5011601c7010287020006080102830194008206000416010d3301fd01000f3301e90100063301e804020300081c011101a401df01000801b4010701ca01d101000601ca01d001000501ca01af0208db98c3ced0bfe10a8fd591e0edb113948ce1c9bd04ee96bbbb22aeaf0af5210308030226000701a7019d020103002601c901080201057101a70191008205000a01010828010d1001eb01000410010b1401d901000e1401051901d1040200051f010a550101c5020300040e0101c40402000001a702010a000438010306019702038480a3c8a483059bca92f4b30689868e9706d3aac904d5951fb70b0108030195020328001018011201010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block14 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩],101,3⟩ : Box) :=
  MK (.cons z8Block12 (.cons z8Block13 (.nil))) 18 357 0x30602f701ff06000a1601097401f101b203000a01890105ec01f90400042e011603a1011103a301fe019303002303a301b4018303000f03a301ab018103000615010d03b5017a7102000b3f01a37f0200052b01a27e02001303a201987b02000d02e4019b7c02000501bc019a7c02000b01bd01947a02001e03a2017701000902b601080601736d02000818010e52016c6a0200045e010c10010e02d0010a62010c01fe011402ae010820010b01d801c401000716019e018303000b01a601e5019203000501a501e3019203000644010d2e01c0018f008205000808010e01c6010c01ba01072601df019103000c26010801a6010a019601051201a4018203000e3a01019c7f0300081501062f01053e01716f02000b3f01957d0200052b01947d0200081501064801050f018d01000716010714018f7b0200040701018e7a00820500081b01018978008205000404010a1601060c01040601030603060400170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block15 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 23 392 0x642016d6a0200041401084601051001ab019803000c300102b6019904000420010c029801085601056801c7018703000a24010602011101ee01be0184008205000b02b0019e7f020005730187760200060287010468010b0c01ad0100040c010701e401a3040103000701eb01850230e3c89bc08cbb38ecccbeb69919f6c5eebb0bd7fce90aa59509b9060301830203230004010117029a01b40100040801030601b3018200820800071301b10100061301b001000b1301ab0200000400047f01041301073c01a10100061501a0040203000b7d019d0100067d019c040203001801870105560183020103001401010a1501052201a87e00820400061301061b0101aa7f00820500041201093501a701000c1f0101a302030006470104020200071601990100066401030602000d2701950100043001018f020300051a018e04020300100101071301a27d00820400050a019f0100090a019b0100090a019304010300070e018f040103000406010618010189040104000a01010e0a010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block16 : CB (⟨[⟨3,7,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨83,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 24 468 0x30601dd019606000501a401bd018b03000602b3010801ed0111028901b304010300050701a3010006029b01a20100061b010501ee018701000702fb01fd0100067701fc0100067701054401e9040200043601c10209cebe9390c4b3950289f7b1ccd6f362a88095df0e86e6f70cb89501bf0d0b080301bf2500066f01052e01ad01000502b201ab0202000602a4019e019a00820306019d0900105b01063f0101bf02000602a601be01000801890101a90201abee94a2e5e1e930efc7edbefb23a0f980df25a9bc85228cc135f101ab21080301a702032800040601070193019c0100042c01220101052101b7010006080102b3019900820600041901091b01ab0100061b01aa0100061b01061f01071b019b0100061b019a0100041b010e2d010281020005080102800200066701091c01f50100041c0104020103060200040c01060101070a01e30100040a01050801bd04010300052901ab02010300044d01040601019b020104000c0101073101bb0100061301ba040200050b01051e01b30100060d01b20100051e01a90100061101a804020007390101a7020000030601a604020000019902018dd7fbd7cfaadf04d0bfa6cef3ff03a7f39ee3c32784af8d15bccb14bb27030803023300290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block17 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z8Block16 (.nil)) 26 377 0x306029901a900820800047d01051101987d008204000d7c01d101a40300053e01ed01bd0300163e01054a01ca01ba03000406016867008204000c3c0102cf01b90082030602c901b800820e001a03d101176f01e501a4008205001247010501c001f90401000005000b4301d901a1008201d70700060801d60402000601f301cc01a0008205001a02dc010a020104770101b40195008206000e4f0116c9ddef9cbf8bd724d6a68ba9aff716eaa6c78fbb10e0d8dcb303a3e3bd70eb03ad390b010a000019d3d98ef5e1eb2ca8d1e3c09d1fe78af6fb68e8e958d509064100140101052101910100083d011001ad01028502000508010284040204000606010c1601072501ed040200052b01030602000b3701e50100063701e40100093701d50100053701b302010300051f01a3020103000536010101000e3d0101b10200061701b00100041701050d01a90401000001a10700060d01a00100040d01019f020300042c01019e040204002201010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block18 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 23 528 0x30602001330019701000619019601000411010501c901a9010005080102a802000601b601061801030602000b4f01f50100095d018001b69696d2cbeefbf7038bbab28ef3d7b71494a7bb839934c6d8db17b1eb15c75d22000602bd010804eb01153201e50100060e01072401d5040103001c04c701051b01d104010300114a01d70100064a01d601000a6c01028beebffee5f3b3049d849283d3df01ffab9f94f70a9af5f724fb630d031e000901a501114301c50100061301c40100061301053001a70100063001a6010008028b01730100050701720402030016039c01019102000501dc010190040200001cebbdd2def7915cafd898f58d71d6c681ef09f7b9c504c8b302fd060000218eaf89d5a59d0190b497f0bef101bbdf938de120b790cd09ab891340000b01c8011e81b3ebfabfdb0ca5b0adf5f116e5cbd0f51db2cdab0587af01ab27010800000297e1f9e98eb1a90ec0b681cfe1b907e4bb959abd05c6fadeab05ee9797029dc50ba1390d010a47000a01ed010e08012c01d9017f01000507017e04020000050008019a01710401000011dcf39aab94b526bad2a2bcc52b99a9dca70183b9810181cb63090108000024001676010683a3ae90ae9d18f6c3b6bdf30c88c8f6dd0683eccb01e189018f210d081e000e440108b1c691b4e78310d6a2c3abfb0ad780b4830883868508ae8b02c11b00091a01060a01080801030603060400310101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block19 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z8Block18 (.nil)) 24 491 0xa028c0106b90403a3020107000503970104030200050701d90100051b0113d80409fd0500051b0109ec0404040006640105fb0200051d0105fa0402ff02010700045901fd040403000901ca01f10100060801f00100065901151a01eb0100041a010704018001000412010902aa01ab01000410010b01ad01cb0401030008130101ff0203000510010501a1010b02af0195040103000608010c01cb011001a501096f01ea01cb0300040c01706c00820202686800820a001202d5010b028701f1019d0300054501e1019700820500096b01b301a5030004080103b001a40400086d01050701ff010005080102fe04020400042a010901d8019201890082050005019c01a0008203000a01010c42011206010a1a010722019c01a303000e26010e019c01076c01d90190030008120107018e01e6018d03000d019401ac01850300051601a1018000820500094601d8018a0300056701d7018a03000e1601052801c6018603000e6601053401b6018700820500040601095801bf0185030012018a010a018401050701051601917702000a16010507010520018b7502000820010c560104070172010004070101817103000a20017f7102000614010c12017c6f008204000822017c7002000628010a240104080104020106120108060169670082030606001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block20 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],83,4⟩ : Box) :=
  MK (.cons z8Block7 (.cons z8Block9 (.cons z8Block10 (.cons z8Block14 (.cons z8Block15 (.cons z8Block17 (.cons z8Block19 (.nil)))))))) 26 582 0x51401e2028503001003c101029601cc0400040e010704ba01f001b603000601a90102a901c6040004180119c8028304000620010703a301f302870300040801079801fb040004350128d201f9008206000801aa0112038b010f02d7018272020006120109070101807103000a14010806017b6f02001005a3010a018901080601736c008204000875017101000475016f0202c1befa96da8ecb06e6e6cca99bdf1bf7cda6ffeb0987fe939712c09917fd630908030226000c4d017101000504b6010c3f010839010581a0b9c7cdd703fc93f086d91598a68b03ad65010616001144010c64016f6a00826f0229ddd1f5bb89f175f2e88a9bb101c2bdaaf19737fec7a70187c305eb270d0b010a036d020300002d0008019b016b020103000a0a011a03e3010964018301fc03000a18010b01b701f201b003000a018d0105d601ee04000a2e010e02ff010c02d701072601f1018f03000626010a4f010e5901051201ad018003000e028f0101a47d03000d4301897702000943019d7b020008290108020110029001071a01937802000801a701050b01967902000801c601018f770082018d0202a5c786b5c4f7cd0795b794e99ca502acf1fcb0d50bc4acaf05dc9504f327090803022b00070a01890201030006390101830201000001810279b1a58fc6a6b376d7c6d1f0fb389dd4dceb04e997d73ed36306037f0203000029000e70010e6601063001080601746c02000c1401706b0200040601706a02000c2401061001061801690100050a01040e016867008203060600140e0103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block21 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],89,3⟩ : Box) :=
  MK (.nil) 25 635 0x415010503bd01bf01000603bd01be0402000005000604010080020004300117038501b301000410010b03e4019f01000624010a05c7010c02b9010801bf01040102000a01b1017f0401000044eee2a898e5c3028a89b9b69bdf0587cfaaf906e5f89b03b3fb06e9270d0824001e3a0107019a010801ae010601ac010503c2011002e7011301c501c801870300080495010a0701ab7f0200051e01aa7f02000e04a101070192018b010006048301867402000501ba018573008204000c63010406010472017c7000827b05000514017a04020300072b01040100007305000507017204020300082c017102010300122d01770201000005000e0384010c01ae010f02d101a97f02000602d101019b0203000602c101064d010602c20101857a008205000a5f010a0701947802000502b401937800820400050a019104010300071f018d0100041f01018702030005120186040203000601f7010901e201830100084f017f0100056b017e040203001001011001ed017b6f02000506016e01000502c9016d0082030004090175040103000701d00104010200084a01103601706a02000501b5016a00826f04000507016e04020300041b01040602000a01ec016b020103000c37010c330169020ed09ab1a3f38138ddf1fd9ae10599c8a4c752a6e31ac77513030803021f001001dc010b19019a7c0200041901060193010a1f0104070176010005070188010005070101877503000e2201061c01736d02000406016f6b02000406016c6a02000426011674010626010430017f01000506017e01000506017d7402001236010401000d300103067a7404000406017701000606017201000406017671008203060600140c0103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block22 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 20 463 0x84b0101e10200065301e00100045301080401042e01047c011101b801d101000610010901a801b701000701a8018001000619010704ae019d0202000602ec01040202000b02de018d0100057d01efceeefdf688870490ebbed8c1cf08c4a7d8b2af02aae3ffc701c6f9e30ed9390b09010a24000501a9010b01990102b6effe97db8e91019fe7a8daa9d91fa1aee3c90bae90cd0ba5b12bc927010820001201011202d7010a0299010b02ed0115a495fba3abf1a13698ffefec92e51ddddcf0a5cf01f38ec1ad4ede934cc51b010822001230010406030604000c2e010e08011001b401112c01ef018e03000640010a0201045901018902000e01a2010c1401030601be01860600072f01c6018603000417010a5c010721019c7b0200070701055301967900820400050a0193040103000717018f01000555018901000655018804020300073e0185040103000616011601a5010707010306018a75008207000c0101050d0187010004270101850200063f0184040203000870017f0100052d017e040203000615017b0401030012480108460101810203000410010180040204000c29017d010008090177040103000617017504010300122e01081a010e06016967008203060600150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block23 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],139,3⟩ : Box) :=
  MK (.nil) 33 337 0x30602cd01df06000d01b401cc01af008205000701a801a2019c0300056001ea01bb0300051201a401c60300075801bf01aa03000516019c01c400820500096801a501c603000508018901bf0300042801028501be040012019a010b01ee01a0019b03000556019f019a0300070a019d019903000701e40199019703000842011002ec0102b201d80400081001052201bb01a90082050009019801b001a40300051401f401bb00820500077201fb01bd0300050801e701b70300057c01e301b603001801a0011a20011001fe0108018601155e01fd01ce03000c5e01062c01051c01c001b30300070a01bd0100044e01053001c101b30300050801b401ae030004280101b201ad0400043401193201ee01cc030004320108420104400101b501b1008206000c06010c1c0101de01c80082030608000e22010612010618010c1a010a10010e0e0103060200510101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block24 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],113,3⟩ : Box) :=
  MK (.cons z8Block23 (.nil)) 22 418 0x80a012403cf010b02a501a301000638010b44019b01000644011601ef010901ed01a2018f03000703b901a1018e008205000a16010501cf019a018c03000652010c710114028f0102020181018b06000526018601ea008205000d01a101fe01b703000902c901c901a300820500057101b9020200056801b804020300050294018001c403000502ba01ec0100042a010a0101056001ee01b10300041601048401d204000a1e0104a501d40400050801cb01cc03000501f601be01cb03001f029e01ca019f008205000806010b2a019f019003000512019c018f0082050005180196018c030005180195018c0300041801097e018c018703000501dc018a0187008205001801e80110019a01081601140188010874010c01b601093c01ea01e10300061001070c01de01b000820500064e0101b0019d00820600054801d001ab0300051601d401c603000a1e0102e201c80400050801ba01c10300042a0102b401c004000a32010c2c01042201043a0101a801980400050801a60100040801030601a4019700820800081a010828011214010a1201120a0103060200250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block25 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],107,3⟩ : Box) :=
  MK (.cons z8Block24 (.nil)) 16 345 0x1002e5012702e30197018103000902e201e6019403000e01a6012102e801e401940300073a01e301940300113901d5019103001902e801a6018403000702ae01887b02001102af019e018103000545019c018103001302e601967f02001502e6018d7b02000f02e601917d02000502a2018f7c02000b02e6018a01000702c101018702010400056e018279008204001402d7010c02c1010c01a9010a69010e53010855010a018301097d018d7f008204000701c201cf019303000412010b4401c2018f03000630011206010b7301cd0100040a01051401cc01920300113801c1018f0300041c010e019201071c019a0183008205000412017f7802000c1b01051d019301800300054401917f02000615010c1301018c7d03000a170104020103060200051101847a020008180107140187010005070101867b00820500081d010181790082030607000a12010a0601030602000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block26 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box) :=
  MK (.nil) 22 538 0x610016c010005068b010a5a0102ac019a04000a4401050c01b7019b0300086f01029401970400041c010e03e901074801cb018900820500053e01a2018203000422011001eb010b7101bf018603000503c001bd018603001101ed018074008203060600064a010501f401a90201c0d0eac9dee8d108c4b980b1c9079ff2e6e903a284a7348d02df060301a7020323000701b201870201000005001501ec01b30183008205000701c101b10100061501b004020300064f010501ac01a7010006018f01a6040203000d01b401a1040103000a7f01075e0185040103001001010e02ab011202d401062601018002001001ff0101aa0181040006029701094201a70100054f019f0100061d019e04020300072b01990401030006010105570105180192040203000e0101070d01a37e0200066b010557019f0401000001970261b5a889daec8f0b8589ef80c504d4f8e1cb2fd2c31cab510301080301950203000001930201000030000e019a011201f0010812010507010182730300040b010417010180720300060181010e1c017c01000606017101000406017b7002000e4f01080a010c2301084501736d00820400080d0171020103000410010414010c6201716c02000410010a5201706b00820400040c01043a01062e016f6b00826f020c92e3989ab8cb169387cca2e706e3e1be9f02a4c2f50de713090108036d020326000812016d6a00820400040c01080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block27 : CB (⟨[⟨3,6,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨79,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box) :=
  MK (.nil) 27 557 0x5018901b401890300045b0102b502000601f001b404020300090c019501000664010501a3018901000502d701f50100060d01f401000501f701c90100064f01c801000a4f0101b302000501f301b1020103000605e601019c020005039601a2019c00820500105101072301c501000865010901fb01080182010901d201a10100042801120101111a01b3019b008205001002db01051b01ab01000802fc010b02c7018f01000613018e01000613010502b4018301000602b40182040203000a02ce0105018e01ef0100060d01ee01000502ee01c50100060801c4040200064b01b10100050601ad01000502e101a10201000005001201db0111028601c1010009039f01b90100051d01af0100061d01ae040203000d01c501ab04010000019f07000611019e040203000701e0019d01000601e0019c040203001a01011b280198018c0082030601bc019800820d0010300106020104160101ba0197008206000a010116029c0102930200050801029204020400061a011101b301f90100081a011101c701ef01001601c70101df020300050e01de040200043301b902010300056c01a70201000001a50201cbbacebe9be2c514b3eefb9be107eb90d1cb03d898c74e8f04813909082600042d0101990201e6fbefe9d687b304a0d4bbdcfc9704fb88dcf58104ecf5a4fb02d7d2ab01bfdf790b09010a03022b000a01010d1a01b704010300071001af01000410010b1401a501000e140104080101a304010000030603060a00290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block28 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],101,3⟩ : Box) :=
  MK (.cons z8Block25 (.cons z8Block26 (.cons z8Block27 (.nil)))) 22 464 0x30602e10286008208000a01ed010564019801cd03000b058d01df01b703000703d2019f01c7030004180118d5028a04000c200105d8028e0400040801078402810400042c0121ce01ff008206000a55010e02ea010702b4019601aa0082050009029a01977d008204000b7401d301a503000522018a01c1030018019f016d6b0200050801c501be03000602b5010702a501e701bc0082030602df01bb0b000e32011203e9010a200107028901a701000a330111019d01e301a3008201e10700060801e0040203000502b501d501a20300060188011203c001120182010e16011402de010c02d00109018e01a6018603000801c5010287019904001001c501054e01b40195008205000c52010e0280010c01f401050a018301980300061e01028101980400113901f001940300041c010e01aa01071d01b6018700820500051301967f0200101c0101ad01850400054f01ab018403000612010a1c01777200820400071801a301820300041701081901046501051101997e02000819010715019d01800300040701019b7f0082050008350101957d030006460101930200040601018f02010400100c010c3a01062201041e0103067403000b0601736f0082030606001a1201030602000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block29 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 17 556 0x52201055c018d760200041b010601bd010f3a018b750200050195017000820189020600050a018804020300081e011a0580010a0701850100050701018473008205000c04c401018302000604b2010614017f01000414017b01000501e0017a040203000702fa01040102001201010617017c70008203067a6f00820a00040f017b0202000703e801030602000d018d01054601070391018fcc9d829e9b05a4d28ce89702a9d0c4fd46c3e93fd701f7061900084a01140184017b6f00827b05000405017701000601f30173eec298bcbce7118eb9d0b3ff0c90c9ccaf089b9aa506fbf901ab270108037102032200082f01010100103901796e008279020600052f01040202000626017504010300060f0171010005270170040200057801107401786e00820306776e0082770b000501ef01760402030004680103a88d94f1f09fd109d4c596bbadd915aaf5a19fc904ba9bebcd04e0cbed7e9f01d10b09010a260006630102a4d7addfe4818101859a96d9a2e5709189bf8725f2cb83028fbd51031d000860010c019701776d0082040007580154e689efecc9ff01c0c39ad2879335bbb9ba932eb7df8565ddb101e4b902d51f000622016f0234a7d198c6c1a11ecaa6d1fb8f0bc994819f0182d4cd4f99390b1c000437010c610175020100007302029e96feb4f99af3039c9787beb9f301baafe6d5f161e3ffe538eda3419701f70108030200002d000615010811017301000c11010407017104010000030603060900150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block30 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨79,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 22 554 0x43d010185020004670101cb018704000709018e7900820400064c010b0c01c10100040c0107029201b5040103000a05ea010522018f01000602b9011b04d801c901870082030607000a3d0128e0999cf9f9c9e50dd9bccfd2ad8701fd958bb1bd4fdecda11ddfb74fd951030821000d3101c501000831010901c601bf0100062d01be01000e2d011003f80120058901a301000901f2018d040103000904da01890100064f01880100044f012001e701066f0104010200230284010a01df01091a01a30202000502d101070c019b020103000901e201870201030019028b01b90183008201b70700060d01b601000502f301b10100067b01b0040203000f018101a501000410010c0281010a03a90109039f0185010006018d01180199010602010442010185008204000b2501bd0184008201bb0700062501ba01000802ac010f019001b301000501c601a90100061301a801000613010501f401a501000601b301a4040203000d10019b040103000d1e01870100066c01176801b40182008205000b1001b101000410010b01a801ab01000612010b3601a10100060e0108019a0106018801071a01950402000f4701096001af0100057c01ab0100060d01aa0100050d01a10100060d01a00100050d019d01000627019c0100042701019502010400105c0106150101ad0200063b01ac040203000f1201a704010300040a01030600000400070a019d0100040a01050d01990401000001930200000306019204021000170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block31 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z8Block30 (.nil)) 27 434 0x51c01d301930300042b010a7b01130290010703eb01a4019d03000503b001b501a4008205002001c301726c02000e78010504b701a2008203001401010e01f6010604830104010200054d01cd0100043001146301051201ed019f03000412010b4d01d801a00300064d010d01a401b90100064701b801000a470124530102cb019b04000c018d010901ce010801f701055e01af040103002a01e9010c24010420010b3001a7019100820500113c01f5019000820500053201dc018d03000432010b01b40107029b01197d01b3018703000501bf01df0100061701de04020300076401d5010005029201c70100060d01c60100051c01c10100060801c0040203000601d001060d01b4010005019a019b01000635019a0100104a011d4201e50100061501e40100081501041101019d02000643019c040203000660011001010d3a01d7018a030004080101d501890082060008340101d10200060d01d00100040d0101c90200064f01c8040203000d2201bb04010300040a0103060200091001b501000f1001ab04010300080101050d019304010000018f020800042801018e040204001e01010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block32 : CB (⟨[⟨3,7,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨79,1,true⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 26 541 0x30601c7018e008203060cbdff889bf2a7c3088982a7b3eab303efdfa3baed50eac3b319babf05e5210b082b000847011202870104010200050701e10100060801e0040200060701b90100060d010504c10102a902000602d601a801000651010501d0018f010009018001d901000a02da0101c1021addc5bdb5c1c8c901f0e5b5d2a1a501ace5e794e540c3d8ab05ea9703ad1b01080302000028000a02e701062301af0100040801030601ae01a106000a510107039401d701000602bc01d601000a01da010602a501040102000d039101ad0202000d01d4010701f701ac0100042a0114010111019401f901a000820306008006b8ebf2b5d2b48b4181b2c895979119d1a6dba3c90695ee8eed03b3b1c325a30901082c000f5901eb01000802a70113d4ddfc94f6c3f768dad5f9e1e5f727d7aaf8c31fb19524ef01d12103081e000a0101073101d50100063101d401000a31010f2f01af040103000c170102a1020300051801a00402000529010a3b01060a01028704010400077e01d504010300050701bf0100065801be0100055801bb020200046901ab020200057a011201890133cdf4838b95a3c37ad8aecd9495871f91f7cb92f90cc3cfc4fd08efff8304f48701ab210800002700054101d30100060d01d20100040d0101c90200061701c80100091701bb010004170101b90200061d01b80100041d01051301a904010300040b01040f0101a7020000030601a604020b00290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block33 : CB (⟨[⟨3,6,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z8Block32 (.nil)) 27 628 0xa5601029302000602f701920100063f0107029c01e7040103000501e401d001ae008205001c06a2010401000605c70104bc02000f02b80187018400820306028a01ac0b000e01ad0109049201c48ff9c7a5d6aaeb0aa9a1ac9698e0c921f0b8f6dcc48f17fca7fba9fb07d6eed7d901c99daf01bfdf01d103010a2e00063701288ec48dbce3aeff30b6a3949ecee3339ced908fbb2ae6c1d89512d3d4bd28c4e91889210825001303ea01e701000f6301fa01a9008201f7070006039001f60100047d01054c01d801a8008205001c04c6010602e001019e0200042601038101a1008206000901b601d9040103000d37019f018f0082030601cc019d0b00062f010f01c601d301000601c601d204020000050006020104790101c9019c008206000e019b0124adb299e7afcbd724efcd9883b0930eb0cab6a1cf07c1afc383039498ed01ef8b750908000001b1c780f4f0a0eb29f4d9a4bb9911c59685bb1099af9f0c8de108d70d0b440005028d01136901c701000a6901158efdc681fba3bb70bac1e1a6fdbb41bbc3909ec52cfdaddfbb71d3dd4e87510b08220012018b0102b5020300052201b404020300060601081c0111180195040103000660010e500102890401040008380101f50200060d01f40100040d0101c90200060801c8040200066701b30100050601b1020200045401a3020103000414011401a50103060200052a0198d3ffcb9f93930198e3868ac9a9258492c8fb1099af9f08a2d50ab30b01081f000d1d01c50100051d01bd0100061d01bc0100083401071701b10100051701af0100061701ae0100041701050d01a104010000019f020800043201019e040204002801010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block34 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 26 479 0x80201062e0104a501ab04001103ae01da01a7008205001003ac01073a01f0019703000702d401d50100121c01028c0200060801028a019304000c6c01057d01a9018303000902f101f701900300044c011202ba010965019d04010300041e011801b5010b01c301e0018c03000f01d201e70100063301e601000674010501a701c5018d008205001101df01d9018a0082050005029201d30100060d01d20100050d01cb0100060d01ca0100050d01bd0100060d01bc0100050d01b70100060d01b60100050d01ad0100060d01ac0100040d01019502030005360194040203000e18011801ee010a01f6010509010721019f7c0200056a01917a02000f5201987a0082040004130101977903000c38010a02010c0193010930018b750200040b010511018974008204000a6f01070701040d017400820300086b01018673008205000801b20101830200042d010181020188c4b1a4c3efa902d0bee9d485ab7bb1bff2e715dfabdf01bedb13090108037f020300007b290004050179020103000801010a60010a5c01040201030602000a4e01706a008204000a3c01696800820400042e016d0202e1cdce99aac7e903f8ee95b2b78301bbe9ffd9db018dc7c9f71282ad09b9210108030200002800080c01060401030602001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block35 : CB (⟨[⟨3,6,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨79,1,false⟩,⟨89,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 31 409 0x502a601ec019b0300046e0104c102000601a801c00100063301050187018701000b0c01b5040103000902f2019704010300050701e901000601da01e801000675010901bd018f01000614010801a101050801e5040103000501bf01d001ae03000502c701cf01ae008205002201fb01051501c801ad0082050008150104a1020005080104a0040204000f1201ed0100111201a30100110286018701000801b8010601a8010c68010701f601db04010000028907000602920188010009029f01e1010006028e01e0010008028e010601e60101b5020a91f6f29dcda3c72edefde7a5debb03e2f09ed4970287fc9d8f73ffd7019ca706030226000620011e01f3011a01d901050801ef01000872010701a30199018c0082030601f801a800820d001001010f1201d301000c1201052c01ad0100111201f304010300056d01800100041001051701dd04010300040f0108590102bb0200050d0102ba0200040d0101f50200061101f40100041101051301d3010005080101d2040200000600040201030601ad02010600040101181a0103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block36 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 26 691 0x30602000c33011003c101049902000802e50102e90200067c01e80100087c010404010418010a4501055c019f01000c01a4014ec484dd848ca8870ebe97bed1bef714849cfeaf8d03e785b6fd04e1d29d03babf039313240005039d011e01dd01028b0200050801028a02000671011b2601f501000626010801880117019001ef0100070190018001000425011501ad01f701000601ad01f604020300063f010d5101e7010004510104948bd9939dceb703f0afead7c7fb02bfc3b394c101f2e1ead371d3dd198b01f32100060297011c04d801091001df01000a1001053601b90402000b04cf017b040103000c2901132f019f0100062f019e040203000a0e010a03d001110199018f0100060199018e0402000002dafcf296b8d5b303f382dca683eb25c3bde5931fe2f8d31799e51f83018f1f03010a000041a99ebc93aca51384d3d3dcaf0dd39ffb02f7d7043f000a02ff010c0182013aefbb82ffdd98fd7cf597b39289ad66e1f487d09d03a190fcfb01aec9ab01a8fb590123000701c6011202c301018902000508010188040204000a02d10179040100001ce9fe8da9db9701f4aa84ae8185708bf8e9c33cc58cef3ef5e72c8b028b23000674010c01f101710202000462017004020000018a93d0fcf7a33fd9cbeaad729df9d92bc7db19810b090108000005fc8ac88585f9218cedc8f0ed3ce8bb9d972da59d9302e4d905e5270d3d00044d01a68fa8aec9fd018e988295a1028698ccbb028394d5068aa304cd0d031c000b6b0144b0f3f7abef9903efd6eec4d5d307d881eaa5e70c92fe93b75a8d9301b0c702b50908000001dedab5e89eb3738dd7cff361a3eef302d99b02df270600003b88e8a5b482e904d8d0f9eebadb1cd690d6a9e30abbb6c1b905a4b9976caf04cd1b0861000a0801080e0106350103060200220101040b0165020103000806010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block37 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],89,3⟩ : Box) :=
  MK (.cons z8Block28 (.cons z8Block29 (.cons z8Block31 (.cons z8Block33 (.cons z8Block34 (.cons z8Block35 (.cons z8Block36 (.nil)))))))) 31 561 0x642010ceb02000572010cea040194b2c6e082ae8b02d5d6a5c5c5bd0589b08df6cd01f2ffabeb01e6dacf02b1b301f70d0b010a032b00041a0106b5040404000c02ac010b810405c502010700041001c001000605a6010901ba01c301000c330104580105ef020300051a01ee040203000a1a01000002000c038101042d010804010306008004d5020700051401d4040203001001e00104bf0200081001073a019d0401030008130102ad0203000501db01ac0402030008190101a50203000501ea01a4040203000c3a01073801da01c30300040e010701fa01a602c8008205001208010e66010502f2019c0185008205000a01e801757102000502e401e601d903000428010e01c8011201de0102c401b7008206001203be01120394010c039801071401d1028b03000a1401072a019501d10300040e010701bc01e801bb030005018e01cf01e00300052c01ef029d0300041401054c019201cb030004180111e6029904000c200105b9029d04000408010780028f0400042c0130e7028d008206000e01fa010a028c01071e019101ad008205000412010e02010601d20102f104010400052e01e501ba030004480102ba01ca04000848011a019201019d01800082060004500117eb040104000c500101dc01a80400052401d401c800820500185201736d0200052c01e101c500820500041201128b04098b020100030609850403000010000902010603a401c400820306039a01c200820f001401010c10010c060106040103060200270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block38 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 16 488 0x413017b01000405017901000405017301000c6f017102010300103b017b6f00820400040b01790100045801770100050b0176040203000a4d01096a01126201786e008204000402010c02df01770100085401083d017504010000730600050392017204020300053301a3a395b5cdfd3aaec38ae30289b6e503b4ed07d51b0616000601bf010e02fe011673010a02de01706a00826f020bebe8a09dd8bb019f99dfaee918d3a2c51080b5048127131e000601fb010802900102898bf4aac8c31ab7fedd850eb7e1850dfce90aef63090108036b02031d000801010a01a30101010004560109540185c6ef8c96ee9303e6a689bf8df107b593cce29f01c2be87b102aafa9f20cd1b20000a028d0176d6f9bef1d79574ebedcba19902819883e1c76983b6a70587af01ab21031e00053101050180010437014adaaed3c9b8cb02908ab7c3dce3039ea7cfb3eb05cbf38ee505ded3a706f09f05d909082400084d01115c016f0204f8ba8c9ccdcd0af896ed93d904cbd7e5a501a9b9cb41bf018f0d0108036d02032300041101030602000b24010a13016d020200051e01040202000417010926010c4a0103066c6900820600070d010a31016b02010300042401690215ccfe83b0f74ce1a6c0df0190c1fb8703b4deb90396c901d1130308030220000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block39 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨79,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 26 537 0x56001c2018d0082030602b30900061b0105028e010702fe01a1040103000507018701000603c301860100041b010705d001fb04010300050701e90100061101e8010008220101bf0200061101be01000801ae010d01c3010804c20123049201b60199008203060700091601a901000816010d02c2019901000616010f02c601ff0100061001091401f501000414010f038a01e30100054301bb0100061901ba01000802e70109029701b30100060d01b201000f03ce010d01df01a501000502a4019902018e90cfe781909506c8cfb8d69bfd03a990b5de9902d48ab1b142eaa70f910d0108030226002601010801e20105540192019400820500085401065c011496a2f7d8ada58b03fcafa0eeecb505c1add082d702bce8e58d028cef8b02969719a5270d0b0a27001201b1010291020300051201900100067e010b01aa01830100081a0106029d010b6801ed040103000801df01092001e50100060d01e4010005019001d50100061301d40402030008320101b10200061701b004020300072301a90100055901a10100065901a0010008018d01063a010736019d010006018501200181010288019300820600045101050d01fd0100044f0101f30200060d01f20100050d01df0100060d01de0100050d01d70100060d01d60100050d01c90100060d01c80100040d0101a9020300050e01a80402030004060103060200042401019704010400160101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block40 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z8Block38 (.cons z8Block39 (.nil))) 22 409 0x51001f701000a6901055901867502000a03920108029c0107d401b804000f44019301ba030008018c0105fe01b30400041c010e5801061e01028101a0040007018a01f5019e030028018a0102d6019d040004080102d4019c0400041e011003dc01071401b001830300051401ba01830300040c01051a01b6018203000501cb01a7018203000c1c01080a0104140101ad018004000c0196010a02011202ee01090188019d7b0082019b0207000657010a23010b1f01950100041f01018f0200060185018e0402000701af010922018b010009560185040103001501a2019a7a0200081801081401050701019779008203060700070f019679008204001e6e01126c0149df838680e7df01f9a2e5f7c58b03c9ff81dbd14eeee9f951d0af6fc701830d2000097001066e017f02010300100101070a01930100040a010511018f04010300063f010189020005360101880402000001850202cbe486c28de5ed14dbaca4f7bbf50a93d482ceab18f7ade0af10a786e907ddf703930b03010a030232000810010c0c01060101060a010806010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block41 : CB (⟨[⟨3,7,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨79,1,true⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 34 555 0x306029001a6008208000c02f10108af04010400050701fb01000602a801fa04020006070106400105a202000b02a001dd01000702d101fb0100067801fa0100152501db04010300050701a30100064b01a20100064b0108038501080297010502a101fb02010300050c01f501bb00820500076401f801ba03000c64010502f901d50100061501d4040203000a2101029502000602e4019401000671010501e201d90202000701b101180299010703ab01f401b90082050020010106220101ba00820400042e0100000703000601b80107c6040300060701b1010005080106b00200062101051501f7040103000a150104bb020005080104ba020007018801800100041a01051201e10100091a01cf01000801ef01070a01990401030007019d0191010005028801f30100063801f2040203000601c80101d50203d2d688e29db8bd05b9abc6c7c9b922df80a9d119dda7b10390c921060301d30203000001cf2900060d01ce01000501d001c701000601a801c60100063b0124010108130102c9020300051001c80100066d01093801b1010004380169f7d29ebeb1e2b506a4f1c881a68dd330bed69f80eb10eaa9a89901ecd5870184a102a90d03010a28000b1401950100061401062301061f01028d0401040006110101ef0200061b01ee040200051301072401e90100052e01dd0100060d01dc0100040d0101d30200062101d204020300070a01cb0100040a01050d01c30401000001bd020000030601bc040210003d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block42 : CB (⟨[⟨3,6,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z8Block41 (.nil)) 36 443 0x30602000d019d019d018e0082030603eb01ca00820d0018650117bd040be702010003060bde04030e000d5b01b701c600820500050801ab010008028c0102cd0200060801cc0402000601d0019e01c4008205001e01010804010801cb010601c50101b9019a0082030602b901b500820e0014028b01042201068f0200051101068e020008039e0105eb020300051201ea040203000e1201058d0200101201049102000c1201051501e501000701b901800100051e01a5010006029301a40100040d0102b1020300050c01b001000601fe0105018b0183010005029c01fd0100064c01fc0402030007019c01e101000801ef010701aa01c70202e7c9af90fc91a317dd9ac092cb9b1eb5adceb4910c8ad1b9ff0286fbdf01d8d1390308032700040d01c30100067f01c20100057f01bb020103001a01010f1601ab01000616010e01ca0102970200111201ff01000412010d4101f90401030008019e0101df0200060d01de0100050d01db0100060d01da0100040d0101cf0200063701ce040203000614010b1601c504010300040e0103060200080101050d01bf0401000001b902080004420101b8040204003801010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block43 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 19 537 0x3060200062001112801bf010007280180010006540119019901b50100050199010b22014194a3c9c7f78704efc6bed0fd019887d09b04a2a71b010618000a01da0128330101a10200064701a0040203000865010624012001010511019901000803fa0101870200050801018604020400041e0138f3faa1ccdb8f139aaefdd8f727dea8f7d92094f7d306c51b061a00043801043601018ac8cee5ba98a501bae2a89fc0d91acee29f9508c4af9d0b8a9101f9061e001622010306000004001e02ea017b0401000001c5cbc2819b8103ddc6e2bfd305cfe7cd58d501ab210b0108000011feaae7edb4c77ea4f4fa8fa741d9dbaf8d3596a6a10cf1df10d5273c0006440111b393fcc9d9c114b7b08ee2a51fccfcefd506f9d4d301e3cd08b753090800000ce3d580d5b2a147d1c98a91d562ccbe85d901c58ab1d7388de53db1018f0b03010a000009fd9aa2e1c7d335b8d187d0ff14b1c2b3811cc78ed50ebff11e9501d11362000d01a70132a1fdc890f0d959cabfe78ccd449ab5b8e30fea9eeb0dc5a319000841016dff8f93d3c306e8a9b8fec30bffc1af8b13ee8ea512f28315b301ab1b0800002d988f8ab29c8f7babece9f8c74bd0abeb8f18af96a307cfa711c1018f130800001fcbc8a686e2d703968ea3adeb02f484a5b961f1e117bf0b06000011dc858f91c4812da4f1d1abd12fb3e2aa8b50fcd79374e19119a55d03087a001a01010407016d040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block44 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.cons z8Block43 (.nil)) 24 444 0x2000802c0010ce30200064401e20406b504000502a30106b1040404000a3a01067f010fe1040104000645010ee102000508010ee0040204000a0384010c01000601ce010cb002001201a901051701f90100061701f8040203000c02a30108ad020005080108ac02000a130104eb020005080104ea0200080185010701a0018b041ed89df2c2acf301e2adeb84daa902c7f6c19fad01abeccdc724a9a311fb791308032400056701c5040303000d02f801bd0100066701081d010aaf02000508010aae020008018b01144e0107b1020005080107b0040204000701ca01fb010006018601fa040281020100030601fd04040d000801d601050801a50100061e010a018d010d01e301f5040103000a1d01092901df0100062901de010008540108018701116201d30100062b01d20100062b01043101076801b104010300061901093701a90100063701a80100043701060401008003060400060a010e29010c400102b30200062501b2010006250103060200040a010b23019b0100042301029b0203000516019a01000c3701081001028f04010400082101051101d9040103000611010189020005080101880402000003060800050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block45 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],109,1⟩ : Box) :=
  MK (.nil) 20 502 0x506018001000424011401af010702d001d9010006058d01060a010a03980111018901c1010006018901c0040200000191bfd490a793bd3f86e9c7d1cf4c89badba36dc08ac3019eebd14c9303930d03010a2800040801083501028b8dbb9acab9dee503a1beb9f09bd8bd04afcdb2de95b356e9f8e8bf0b9899ad03e0bf752126000503c7010a01b7011902a701bd010006018a01bc010006018a0159909adeb6e7df02ffdcc6ae998d1598a59c8f0cc2a89f08ae8b02a90d0b1e000f2c011bddc9efa5c7a707b4eaada3f50e9ff3a3bf08e39bfd08c8c104cd03011d00076a01080e010e02bd0115019d01b3010006019d01b20402030006580105018f01990401000030949392cffbeb4491dcfb848f0182be8092992b83a0dd0fd4cb1da95d0d08240006330102ac87b2af8fe6871381dccb84e2f10ca98bb2daab05da91d4c7019ea0c558a13901082300040a010a01b8011601c6011601b401018b020300043001018a040200001ad19fa38688c30189898ff2c9a101a2cfb0adaf32b0cd8147d2e54a85270d03010a28000401010801860114bef8a8ede0c57de3b2b38bad02cde6a6cfd3048fe7a5df05878dbb02dca101d10d0800000ce38c8f9893c95ec9c18f871babe1d715b1b929b502a91b01083f00122a01040e010c1a010306020014010104070179040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block46 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z8Block40 (.cons z8Block42 (.cons z8Block44 (.cons z8Block45 (.nil))))) 22 426 0x62701040801cd01000601fe0194cc0401caaf02010800044801caa602000e37010b8f0405cf0500051d0105c704030400081d0104eb020300057501ea0402b7040005190102b50404040006180107028701e5047f030005150172040303000802900136f7041bbd0500051b011bbb040304000601cb0107b30200057b0107b20403df02010700040801d904040300041a01106f010b01ff01b701000a34010a49010d02c301e9040103000602970109028d01a704010300081b01094401970100062101960100082101081d01093301ab0202000501d101aa040200000500070401800100081601091001e901000e2701028f040104000b23019b04010300060f016d040103001201ca01056401e401e20300086401020201bf01ca00820800055c01fa01db030004180115c302f204000c200104fb02dd0400056601a102e20300042c0136fd02de008206000a460114600101fe01bb0400041001072401060195018a0500040801028101b50400041a0112e201f204000e220103bf01ed0400040801068501eb008203060aea01ea00820e000401010a0801060a01080601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block47 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],97,3⟩ : Box) :=
  MK (.nil) 22 567 0x30601cd018806000434010803b301066c010903b5018601830082050011038d01af01810300050801ae01800300057c01ad018000820500071301ab0100061301aa01000a01910101a50200062b01a4040203000d02c7019b040103000b310197010005480191010006480190040200110282011102ce018d760200050701887402000502a201817300820400050d0185010004490101830203000602aa01040b017d01000507017c040203000612011402b3017e71008203067d7008000801c80105028201085401790100044b0175010005070174040203000a01ee0171020103001603a2010c02a8010e03b9017501000409010901d0016f0208b8c7efaab4c70fc9a6ca8dc9039285d2c72bc6ef20cd390d1b000a01dd011601f2010b2101b7018400820500066c010702a301917f02000602d6010725019f01000607019e7d02000501c6019d7d02001402940101827303000406017e720200042b01756f0200062b017b04010300041201100293010601a101766e0200047701746e00820400043f017304010300060101043801018cab9ab0d6e1fd04dca294b6cba90780ceb2e1cb01d7d6f38756919720c1090108030224000d6c01054e016f020200054a0104020000040010019901052901064701927c0200050701917b0200054001907b02001247010406030604000418016e6d0082040500072b010c3501053301880100060701877902000407010186780082030607000a1201081d010a1101030601837a00820700080a0103060200230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block48 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 22 436 0x95e01ed0100064901ec0100044901080401064101030602000803c7011902de01db0100063601057501bf0100061501be010007150180010004110101a30203000602e601040202000b02d80191010006018d0131e984f0b888b8dd1da0c08ad4e49901c5dee7c4c323aef1cb11f6af1e95271303010a2300087d011001c9010902d6019501000602d6019401000602d60109bab1e7a8a5fac96084dfc1fe9d1297adb8cb0bbae0bd29b5750901081d000e3d01120284010d02ad010401000d0601067c01125e01670401030005570182c6ab82d7cdb58501c8cafcfae4e6b301c6beebb89fc707bab182f970eb790901082200040c010c018d011201011301b901fc01910300061801050a01d10189030006490101ce0188008206000c6801073901a27d02000507019c7b0200051a019a7b02000c01ae010518018f770200040701018e7600820500043b010929018b040103000c170101890203000512018804020300040a010b2701810402000527010a35017f040103000601010c18010187020100000600040201060c010e08010a1a016c6902000406016b0100050601696800820400080801030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block49 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 21 456 0x30602bc019a060004160108038001072e018501830300055e01ae01930300080492010f02e801fb01910300041801052601da0100040c010701e601f80190008205000c01d4010802a40101b4018300820600051401b201810300055b01b1018100820500070c01ad04010300093c01a701000502b9019f0100060d019e01000501a8019b010006019b019a040200050193011601c001056601a17d0082030601a07c008268d89cd6adfdfabf03ae9d98999295f501cb898ceb90a1079ba5a6ad02b5c4976ef1390b03010a000005cefbb2eed2c2cf05f091c4f1f6ed0397f9e49be701b19eede1419df94ebb02d5010857000f3c019d04010300097a01990100060d01980100040d0101910200066d01900100096d018d0100064a010b2e018704010300166a010e018201070a0193040103000723018f01000423010c600101890200061701880100041701050d0185040100000181020800041c01018004030005018c0112018801081e010e0601766d00820400040201030602000e56010a0a01030602000415016b68008204000609016902010300062b010306690201d98780d8a8d101ffdaef8ca104aba0ffeb50c88d0197ed06c5390b09010a03022500110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block50 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z8Block49 (.nil)) 23 647 0x30603060400051001df01000610010903c8019b040103000603d001061101e001000801c80101c30200064c01c201000a02fa0179e2d68db58dcae303d1ff9fdafceacb0398d88acc80e501d18b9ddfd173f2d5e501c1ff1b0326000501b9010f04e101c70100063901c6040203002103f001b701000625010702d001a301000602d0010701f5010902ce0189040103000a53017d01000e01ab0179010005070178040203000c73016f040100003bffbcbff78eaf028aa7ba86d5cf0ec3d3ae87a70a93ecd107cfa70aeb0d010825000a01ed010601f3012801010a039f010c7e01141f01630402001904c701061501041f0102a3020300052e01a20100045b010804010836011801b801028902000610010901a801e104010300051d018001000427010901d801bb01000601d801ba01000601d801077d01a501000a7d010a8cb4ddb8dc8bff1681a8bac7b5b314c68bf188c5159be3ecb304b2bdfb05f78b06c50d08000053cb8581cca79ffd58b5fefaa4a5a571fbe598f0e503c4e3908f18ecd1048139090800004b001c02b5010b5f01a704010300080285011aaea1c9f6a9d557a2d2cbe3b31e98b0b78715ed81a10384e102df1b03081e001c01e701019d0203000512019c0100043301081401040801018d0401000006001601a80171020200042901700402000054a7a3b2e8f6f9019e8bebb68eb101a3ee86e3936e80d6990df29104815d010825000620013bc2e99cbc9ec727c2a383d9cf03babbbbdb01ab82cd2fab791900071e0108a4dde6a787af0d86d2d1bda143b68bc55cd8bb20c109170005040104210146a8d6868eaddf0b92e9a3e8970484abcabd01d2e7b74c9301f90b010800001f00040201030602000601011e210165020103001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block51 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],149,3⟩ : Box) :=
  MK (.nil) 37 380 0x30602cb01e006000a01c4010503b801b001000601b401046201045a01054801bf01aa0300051601c601cf0082050009018801d301d10300050801ae01ca030005019c01a801c903001232010d02ca01a4019e0300050801a2019d030005019001a1019c0300046a0112019e01080298011a039e010b7a01a301db0300061001070c01b201ab0300066a010501e001b701000512018801ca0300077001a701a60300041401028101c8008206000738018901ca0300050801f201000701aa01ee01c203002566019201d703000a6601056801c001b40300051c01f001c50300070a01ea0100045601077c01c60082030004440107018801db01be0300144c011001ce01028201d40400114401de01c30300050801cd01bc0300053c01cb01bb03000a4401123e0101f101d0008206000404010b3801cc01bf0300050801be01b90082030601bc01b80b00042801162601062001041e0101c201bb00820600040601121201080601061401081001180e010306030604006b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block52 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box) :=
  MK (.nil) 22 597 0x30602e801f306000a019b010525019301be0082050007019501da01aa0082050004710106a5020005080106a404020400051c019501cc0300041c0104c40200042a010e01fd01028201b8040004160108cb01eb04000a1e01058f01ee04000508018701e40300042a0106b701e3008206001404c9010601b901030601ff01ad008208000806010b2a01bd019b0300051201ba019a0300072a01b201970300051801b0019600820500067701051201a4019203000502f101a1019103000702f101990215d1908981cde1cf0ab6fbb7cde4d907e0cde8b4ad0495cbd6c307818d159d510b0803022600053c010da0fddb93a4e8cb3beef5b19d80914985d6aaa58b22c1c6ca8b19c1bfb508d6f502a90924000d01a0010801da01019702038e90aac9d7e7ab0285a9cd9c9fef0197aed5bea527fffcdb07c78704f30d0903010a2600046601049ae6a0bb85819909a3f587ada28702d2878481eb01c5caeab12290dd01d10d03082200080c01019502000601b8010e01b4010204ef98a8d8f29ee10a87a7b983b9d103b1b7dcae8901d680a9f901d9a521030108030224000d60019e0190008222e4bdf88fbdfff53cd0b7909a848d1080919dd0836eae80c33e94ad2c8b01ab1f2600050185010914019d04010300040c01030602000d7501092a010d22018a018700820306019a018e00820d0005100191020103000d3b0197018c008220dbcdb6bd9eb0f31e9ab3d7a294e91083c4c4b4af10a599b49b01c0fac30294e902eb01082a00040c01080101050d019504010000018f020800041801018e040204000e01011006010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block53 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],127,3⟩ : Box) :=
  MK (.cons z8Block51 (.cons z8Block52 (.nil))) 20 408 0x602011401ba010c01ac010648010701a40191018d03000f03f8018d018b03000e03e60110660105029a01ea01000d01c601f001b703000901c601be0100047601054801e101b20300041601048a01dc04000a1e0104ab01df0400050801cf01d603000501a601c201d503001601d6010902c0019a01930300051401d201a8008205000702d201cb01a50300050801c801000701de01c501a30300041a0110019601050194019100820300060e010e01e40102e801e80400041001096a01dc01b60300096a01af01a20300056a01fd01c30300051201a101dc0300076201cf01b003000501e4019001da0082050009019801a301dc0300050801ed01d4030004260102e501d304001456010901a001970100097601ad01a10300051c01be01a80300070a01bb01a600820500055a01b501a40300050801b301a30300053e01b101a200820500082401147401146601019e0200060801019f02000b1e019d018f00820500082001050c01a001900300040c010414010197018c0082030608000e3601182a01040201040c01120a0103060200250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block54 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],109,3⟩ : Box) :=
  MK (.cons z8Block53 (.nil)) 17 292 0x3002e1010501d1018401000801f9010286019e04000f02d701f3019b03001e02d701050a0185019e0300061e010282019e0400113901f2019a03001202d701071d01b7018c030007029d01897d020011029e01ae01890300054801ab018803001302bc01a3018603000e01aa010734019801820300081a010716019e018403000501f4019b010008028a01050c0196018100820500063001019201800400045e011802800112019e010a32010e0188010a7a010b7401c401000638010b4401b9019703000630011206010b5a01c30100040a01051401c1019a03000c3a01051e01b80197008205000412010c4a01091e018e01860300040801018c0185008206000a1e0104020103060186018300820800040801141a010a0601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block55 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],103,3⟩ : Box) :=
  MK (.cons z8Block54 (.nil)) 19 496 0x35049e01b4018b030009049e01e801a603001001c101056401dc01a103000c02810125048801de01a4030011048801c101a1030019048801e2019203000701c401a201001304d901d3018e03000501c601cf018e03001137018176020009048601c4018b030015048601b5018703001103b401b901880300060e010703cc0186010007048601ab02010300075201a70402000503fc010428010184008204000801011403f20107038601897902000702c401887802000406016f6e0200081f010703a001840100060701837602000502ba01827602001a03d1017901000902b101777102000e01c00176710200040601767002000a02c90175700200085c01736f02000c0194011002c901104a010e0186010c02a901097201a4018603000801a90102ae01a104001201a9011206010a018b01051401a701a003001039010292019d0400041c010e01ab01071d01ca018e00820500051301937f0200115201be018b030004080101ba018a0400103601757200820400071801b1018703000418010c7a01052201a50184030010600101a801850400060e01051201a201830300063e01019d02010400040a0101950181008206000e5a01082e01061e017b01000606017401000406017a7302000c1c0106020103060200061a01727000820400041401101201030602000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block56 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box) :=
  MK (.nil) 23 430 0x50a01f2019400820500053e01af018703000422011002bf010b019501ef01900300051b01ea019003001102d5018b780082030601dd0800060d01dc01000502e701cd010006019f01cc0402030009029a01c504010300054a01e68b85b3f298c902adb3999cfba538aaefe69301dab6ed24891b0600001d000702bd019d0202000730011d02d901db018d00820500051201d70100081201091801c701000835010f02a501c1040103000d01c8010d16019b040103000641010d01f20195010005028a018f01000675018e01000875011a01bf010802010438010501820101010004160116019501052101c90189008205000801ee0106370101ce018a008201cb0800061301ca0100041301073301bd0100060d01bc010005018201b70100061501b6040200050d01044e010c60010701880101950200064f0194040203000720018f04010300160101070e01c40188008203060700070a01bd0100040a01050d01b1040200041301ad02020004400101ac0402000001a302010000018d0202c3cc9ab791a3e701988fa2b3ceb339bcf6d4d30db7ad198b650603022c000801010a0c0103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block57 : CB (⟨[⟨3,7,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨101,1,false⟩],103,2⟩ : Box) :=
  MK (.nil) 28 462 0x30601c2018e060004650103c3020006018101c20100061b010575018304010300050701ed020200050c01ec0100065e0105029301c5040103000b039501fb0100071901dd0100063501dc01000435010802b601052301c401aa0082030601c301a90b000a01900107038501f90100061101f801000811010b0381010601b00101b70201b8b892cca5baa924ef91a8f6df36ffdeeccb0fc9e8ed0cdd09061e0004280101af0204c082bec087c7b506bf8ca6ef81c501a294c096fd17b990e90bf4b9078d2103080325000702d7010d02d1010528011c0101071201c101a800820500081201051a01af01000750018003060300072001f501000a20010a1c010b1401df0402000736010a560102bb04010400075201f5040200051801054601d7010005019e01d30100051201bf02010300042c01042a0101b3020004060101ad020104001201010c7b01075801f101000458014fb6f99daca7cc8376e98dfe8edc9903b5e18aeed10eabf2a504c8d9018f030108210006420101e50200060d01e40100050d01d50100060d01d40100040d0101d10200061701d004020300071d01bd0100051d01bb0100061d01ba01000a1d01050d01b10401000001ab020000030601aa040210002f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block58 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box) :=
  MK (.cons z8Block57 (.nil)) 30 405 0x30601f401b1008208000472010701bc019a018200820500097001e501ab0300042001059501d604001670017b730200050801d801d20082050008360104b901d00400043a0104a601cf008206001872010a6c010b6e018c01860300046e0102bf01b604000422011a6c0102a801b20082060005018001a3040100000500053001f901b1008205001601010804010d2801b301970082030601eb01a500820d0010420106020104280101e601a4008206000f01d4018003060300072401fd01001424010f1801cf01000c18010b1401bd01000601a2010c018401029f02000501c201e50100060801e4040200060701cb0100060d01ca0100050d01c70100063301c601000501a601b50201e5e38f96e8f5ed07d5abb9a0d7b903aad0fefae70495d1a7851d9a8313cf270b03010a032700067301ab020103001a0196010b2c01e104010300071201d50100112201c704010300040101091201c304010300040a01065601050d01b30401000001b10700060d01b00100040d0101a902030004340101a8040204002a01010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block59 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 16 626 0x44001018f7703000503f5018c76008204000567018d0205b7fcafab8ef2bb04a79cb983f5db08dcbadcb0eb02d1f793e955c18b5d8904811303010a03022900060588010e04f8010dcdf094d4a3aad30c91839ae5cfdd01aef7a9d1d70e9388a706bef102af0b010821000903f5018b021498f0e6f6caf324fbebc0d1f34caeb8f8c301b1d39ddd43cfc523a9650d0803018902032600170191011db4b8c592d6c711b4b489a5e909f0b1a7ad12c79d891bafb52fd302df09081f0008038e017f01001502c9018d76008201acf4f6c993c59b893dc8dbd3818cbb0ffc8ac180e702e0bbcbdd0199e4df0fb3018f0d03010a2b00040a010b7c018b0402000a0c01870100085c01050393010292baa5add3b9d112d6ece291ded71ebcb5ade4dd01f88dd5a35bd7a906fb2720000602c1012485b1c2a996b3ef09ba99bfe6c9ab06819299a9d10197dbd1b927aba509b927090822000609017f02010300114e018a75008204000701ba018902000004000443010402020007320185040103000a45017f01000446017d0100052c017c01000602980113450189750082030601880800043e018701000601d501860402000558010a01ba01061a017d040200105201090196018774008201850264cedd80d59cc151e1a7d8e2f567d4a0cf9f1788e6c507f7c31cab390b09010a030229000652010b4101046c010101000e7d0101850202e38a99d3e1baab0386a1ecd094a147feb4d2b10887ae9d3aed2721030803020000018327000405017d020100000500060e01080a0103060200040101050d01830401000001810700050c0101800200040b017b0100050b017a0100040b017902000003067804020900130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block60 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 20 625 0x60201051401c0018f008205000801010601b50101e1018e008200003792e8d9ae91fc8702a48ee3f9a3951d8592e0e93490d4f50394e5230004660108000001fe8787b2a8eab30499a8ae938eb70be2ad96b6a30af2b8bb912eb8810c83018f010826000c03a1010d7e01e50100047e010898e4fdc0b6ac93058e9597e5f7ed02d8c2dee19d3cd98ebf1a9fb12f8501ab0d0b010a240009039801dd0100060d01dc01000502bf01cd01000601dd01cc040203000801be0107c1eec3a0e39baf03a1e2d0c3c1e16c859bcca113c3b0fb0bc3b301c70d030820000d018601c501000e02e70118ed979df4fbfed509d891d0b5a7df028bfad2e59b018790f9cb42eaa75ca301ab130800000d9ed9efc5d9b2a11ff4d39083dda71efa8dc3d6bf2bfbfbb9a30eeccdd102d69b0d030800004980d3d7dce2cb60ab8bbb82ab01a6f8e09de122b084b151c76313010868000f45019d0100064f01044d010d018901910100065501900100180189010d028d01df018b00820500051201d901000612010e01f10109029801c30100060d01c20100040d0101bd0200062701bc0100060181010901c101b10100094601970100055a01930100062501920100062501175a01d70100063501d604020300070a01cd0100090a01bf0100090a01b90100096701af0100057701970100067701960100067701120101056501e09c85f6ae98ad02e5eaaba5f58502e3f4c0b7b701bb9a9ef10193d9936caf04811f09010a25000d1a01d104010300071001c9040103000d3001bb0100053001b70100061301b6040200050b01040f0101ad0200061d01ac01000a1d01050d019304010000018f0200000306018e040210001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block61 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 25 617 0x30601cd0190060004110102820192008206000606bf017d0082030605000a019301060c01050801f1040103000605cb01060d01de040203000b05c401070f01a90100060801a80402000667019902038bf2fdb0f285ed72e4e1cba1d15cf4dce2b320d4a8a71792990bf1210308032200053f010c01d70121048d01fd0191008205000703bc01f70100067001f601000602aa010f02a601eb0100096a01d901000437013fddb391bd83d8d145dcaae8ba81ed4b89c9cbd8cd04c9e2d08f029e86d13ed3751303010a25000d2901d101000a33011101f1010d02fa01a501000901bc019f01000601bc010d019e0197040103000979019501000679019401002403f801067301046f0101ce018d00820600084d01209699f4d795efa31d87988f91e7b11aaab4a8e7bf0c948cad970386b0fb01e189490323000b029201073701e50100063701e4040203000f6b01db04010300072501cb01000625010801d901055b01c501000601e501c404020300073c01b90100083c011ee8c7bfa2a2ad76dff3fd86b11ea6a6bbd90ebbc78503aec30481270b03010a2000080a010b53019d01000601b1010701af0197021cddfeb7b6ebf101f38685b0e10ef991ad01a9b101f713030108030200000191020124001401010d3f01e5018d00820cb2a3c8ca9bf8eb1cf0b5b8feeac93ac0eaedc1a340a5d58ff74ac5bac50feffb14f11b082a00040401083301091f01df0100054401d70100062501d60100112501c7010004250106150101c10200061f01c00100111f01b50100051f019b0100061f019a04020005170103060200040101050d019504010000018f0200000306018e04021000230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block62 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z8Block60 (.cons z8Block61 (.nil))) 32 539 0x56a01e4019903000801c901104e010604bd010702e501b201a30300042c0101df01b3008206002001fc017c710200080187010c01f80101b102000e3d011402df010702d9019501000603ac019401000903e601ef01ae03000e01e6011002820104c801ad04000412010b04ba01f501af008205000c020108150101e30200066d01e201000a029801070a01bf01000902c501b70100065f0122010111019901fb01a903000d01ab01f901000601ab01f8040203000b0e01d50100060e010701e401b50401030005018701ae01a8008205002401010c02b80108019e010b3801ca019c008205000c01010631010502a6019b00820300090298018201980082030607001901c6011201d3010d039501c2018d008202a10700067c01a0040203000701c20191040103000701f901f901000601d601050d01ef040103000f01fb0101b70200061101b60100095701a30100064601a2040203002602bd0102ab020300055001aa0100081501051101bb0100061101ba01000801aa010f01c4011601010d1e01960195030004080102900194008206000439010c019e0102890200042301076901fd0100062b01fc0100042b010b6b01e701000a4401091301df0100061301de04020300040101052b01d10100062b01d00100062b010414010b3701ad040103000a150101a7020300051201a604020300040a01030602000910019d040103000c3001019b040104002601010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block63 : CB (⟨[⟨3,6,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 30 440 0x4080104870401000006000802010306018c01860082030601fe01aa0082100010010107430192dbd6cf9a93fd07ebf080ff8cf10d9880c9bc831af5df9509f3e71a8501f7090821000638010b5801ed0100061501ec01000c150103c3020300051201c2040203000a1201051a01830100072c018003060300071a01eb0100070293010601001001b20102c502000610010901a201fb0100072301dd01000601a001dc01000901a001d704010300077f01c304010300057701b70202888f94959191bd01daaacc9686bf0182e9d5c4e938eb86e90886ed05e5210d082300042b0101af02039ba7edc2d8d8bb08d28c99b0f4c305ccf7acaae72e9fdccd23ddab20c101ad1303010a030229001a01010d4701f70100051701eb0100061701ea04020300073001d9010004300101d50200061301d4040200050b01040f0101c1020300051001c0040203000d3301bd010006330103d499c0a0d4b8b73488aecfc0a71a8290b3f707d4c8d502f4dd049f0b011e000e3b01b50401030004330117f3f1c0b0e5deb701ad91ed89bc9cb902a19cc09c838f01a5b1eebf8b03f7e1d90197ed1b030827000a1001030601ad040106002f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block64 : CB (⟨[⟨3,7,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 32 664 0x30601d7019400820800053101ff01000503d10182f5c5ccfba7f371f1dcd1adf14ec68f9e8157eaf9a108de97211a000901c00104f50200061d01f4040203000b02b101e704010300050701a70202000502a201a60100061b01050801cb010007019401ab0100062701aa0100061f01051301f70100062d010504b9019901000602d6010702b7010904d501f1010009058401eb040200067601d501b00082030601d401af0b0010019401288c95b9c5ae8911b1e5ceabf90e938fd4b104dbe2bd02cff502951b000704ac010701e3019301000b029601ef0100061101ee01001103cd010501db01d302010300052601c50100050601bd010005029001b7020103000801010f03d601d10100042a011c0101091601e801ae0082050004040104120100000200071201c30100101201048902000c1201051501b7040103000a15010399020300054d0198010007028f01800100044301050d01e90100043301029102000601e30190040200060701ed0100060d01ec01000501d401e701000601d401e6010009028001cf0100060280010501c801c10209e184d3fc81e7cd04d0e0e1e7d301abdba9f302c6edc70384e104813909080302000001b90201000001b502048a92f18f8bdbd10ff1cada9da0bf0682cffba1eb0b9eb4a7ad0485d59503a6cd0aeb1309010a0301b302035a001401010e018f011289cbccffa1d7d3119b8cc69bd4910bb3fad3df9302e7ebe8c103e6cdc50282b502a30d082500085c01028d0200050d01028c0200040d0101fd0200061101fc010008110101e90200061b01e8040200051301071701e3010004170101cd0200063d01cc04020300071801c90401030004100103060200080101070a01bf0100040a01051101b70401030006110101b3020000030601b204020b00350101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block65 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z8Block63 (.cons z8Block64 (.nil))) 26 423 0x306029e02960600081401090e01f601000601f3010701ad01d101c203000502b601b901e903000501af01cc02cd0300041401050284018901d3030004180116e602c804000c200105a102ce040004080106af02bb0400042c0148e102030005038c01100801084901052301fe01b40300042301000002000a019b0104d302030005038d01d204020300052201f801c10300052201cf01e20300125a01050189019b0185008205000501c201ee01af0300041a01078601df04000e2e01020279760400050801d101db0082050006300105cc01da040005029501c301d8008205001a02bf010d019601fd010006019c01fc010006490107019a01af01000671010198019704000543018801bf0300200192010aed02000508010aec040204000d01a70192018903000501a701ee01bd03001a01a70107cf02000e710102d001b9008202cb020900050c01ca040203000932019504010300052a018e01b803000a5801185001041601029e01ab0400042601058801b000820600083601049d040100000600080201030601ba019a00820306028301ab008210001201011006010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block66 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],97,3⟩ : Box) :=
  MK (.cons z8Block55 (.cons z8Block56 (.cons z8Block58 (.cons z8Block59 (.cons z8Block62 (.cons z8Block65 (.nil))))))) 25 681 0x705fe01a30100062401a47e0200041d01080281010f4c01a27d02000505da0184740082019f0600060d019e0100040d01019b0200060186019a0402030007220191040103001003a4010f06bf019b7b020004120107058c01051101997a008204000d220197040103000d068c019301000812010904f2018b040103000b15018901000615018801000c019901018302030006058b01040202001c029b01080e01706b008204000e01cd010541010a01b0016f023880e397d7c4df01a6fde2dfcbf102c3a4f9a7b90ff6caab0e89cf0c83630908030224000a3001716b020006028a01710100050701700402000559010a41016d0402000f5801676700826f0202ae94a8f2dea7c367ec8ab3e4834da9ace7cd08e48b07d50306036d020324001401e8016d020200041a016c0402000005000704c701101c011018010c02cc011401010e74010d01a401b5029003000a1401070190018501d50082050009029e01d701be030006018e01028f01cf040004180117a502b304000c200105b002b9040004080106d802a8040004340140bc02a60082000008001008010a52010c1001756e02000412010b018e01b101a703000e590102df01a9008206000702b4018601a403000423010e029a01087001071201957a0200052901960100050b01051701947a0200040601787002000411010b0188018e7802000507018d0100050701018c7703000e7a010c0e010601b8010c5c0107450182730082018102019eb1a6dfe9c3fb05a898ccdc93fd01fff2c4c9fd0181a29cbf04d8c5210b0108037f02032c000756017901000438010c5b01018072008205000a48010806017e720082030606000638017d7100827d05000405017701000405017501000e34017b02010300040801767000820400040c010a19010406010306030604000407016b020103001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block67 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 30 611 0xe01940109e801bc0400103a0107b501b700820600140597010501e901a401000702fd01e601990300101c0102f601a0040004080102ee019f04000a2001073401b7018900820500076701cb019b03000467011002e60107029901bb040103000701ce01a7010006018f01a6040203000b02db019a0100044e011601010f1601a3019603000e01e101052601ad0402000703e701056b01e50198008205000a7001090e0199019503000a029701028b0200051701ff0100061701fe0100091701e90100051701e10100061701e004020300077b01d10401000001af0700061101ae0402000509010453010201000601b70104020200100101107101106501076c01c001850300072301be018403000572019d7f02000f5a01b50100040a0104140101b3018204000c3e010c020110019501093001a37d0200040b010511019f7c008204000a6d01090701019c0200050d010747019b7b02000601860101990203000537019804020000019302010000018d027080fac9c2e28f5df880dbf6b93797cfef873db6c0970895e16b0b010803018b020330000618010189040104000810010a0c010e18010635010c5d010a3d017e71008204000a23017b700200062f017b020103000814010e4001081a01067501736c00820400060a010402010b1c01080193016f010010018001710100046f016f020dcbc5aea5b5a502ae979fcce303d2b9e5d903c385b105b1c10c83630108036d020324000808010841016f6a0082030606000837016d020dbbc983b2f3bb47ebdfcec4db1b87c189d90bfcb8a107a78b0ff1090108030222000609016b020103000c0a010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block68 : CB (⟨[⟨3,6,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨89,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 36 386 0x55c018001a100820500060c010b8102000a270108d7040104000507019b020200057e019a01000b019c01070c010501a401bb0401030008480102f90200061101f80100091101ad01000603a401ac01000903a4018301bf00820500077b01860100042c011016011601ad01068001be0082030609d10a0005080109d0040300060701e701000601ec01e604020300090c01074b010501e6018d040103000507019d01000601ec019c040200000500050e01eb0100080e0105028501a3040103000b029601eb010009029601df010006560108029401280292011a01f801053f01f101000801c0010601bc0101a601920082030602cd01b800820e001001010a1501078102000508010780020010270105fd02000c270104d9020300051201d8040203000e120104a104010400057401800100042e01051501cf0100042c0102c70200061101c60100081101028d0200050801028c04020400061801050a01db0401030006340101d1040100000600040201102801181a0103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block69 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],101,1⟩ : Box) :=
  MK (.nil) 19 502 0x5080180030603000a04df011b01a801bd01000601a801bc01000601a8011ee9cfb4ec87c937bddfafc8d712acb6bcbb0ef0a79306b4db04810d0b08000002b9d6e099a1f3ef40a9f5f6c2d540d3edeb9d08b5b4fd0282b502a30b013e000b02f8010c5b0126fb81b083c7d7e71bb2dd81edd78b04f1898dc0c701b9f986d54ff5a367f339092100070296011d6801a70100066801a60100066801080291012de8c19ddcd5aa91609ff28ae2e3e353b6f3e9ede10ce48fbcbd04ac9d9f01ed8d02a91303010a27000c0a011e01d801019f02000611019e01000802bd01018b02000501d001018a040200002b9faf908bdf8b0182e0ee9ec1df01d3e9d1ffef03f6b4ca8701f8d19302aaa502d50d032a0004290103c9acacc2aceffb0dedf9cbdac99b16dcbeb0dac33180cefc8301b9dbe901e18903930d0b010a000001cac8ea9c9c87c144ab9fe6ee9b5de99ebcdd2f97edfd348d4200047d010601a50106019d01309c84c0eec8d35ac387b2d4f30debfcecd7049b84c7019f8f018f0d1c000873011c01010a5d017f0100055d017e0100045d010181fed9a99c9901ffdef4f9b307e1f3ca8113ee8ea51e95490d0108000007d4a289dc9dd706a5c0ada5e106e1d4938501b3d6ed019ca701ab1b03083c0004080104060104100106010104110171010005070170040200000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block70 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z8Block67 (.cons z8Block68 (.cons z8Block69 (.nil)))) 25 478 0x20005070193010005480114920415e4a2a396a58d9d01cff4b7daa7b08702c7ddbcf3f6dd52ceaeace91388e6cd07a8c50481390b010a03012e0004550189040403000801e70104230113990200050801139802000427010e01d2010c04c5010c8302000517010c82040204000c02c3010afd02000508010afc040204000c100105cd0403000e02d701b10401df02010600041301d80403030009029401c7010006029401c6046502030500050701af01000502830109ae04109c93f3deb6afb95cbaf6d2bab1e50184fd82aed6ed40d1c6b5890280e2c507d31b030803012900040e01d704040000050009028701bb0402a502010600043e019d0403000005000626010e6a010901c3019701000a36010630010b3201ed0100060c01050e01d50100040e0109019501c701000a18010d3c01bd0100082201061e01092401c904010300071a01b10100071a018001000a01c901074101a104020009290101e50200061101e404020300061601018d020300040d01018c0402000065020109000c3001081001020201c101cb0082080008260104ee02df04000a2a011432010830010196018b0400081001051c01c301f0008205000a08010a2e010d02010603de01ca008203060900100101060a010e060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block71 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 17 506 0x42c01018d0218f4fd83baaff358e0dccde6cf42dbbff4d11ad49fb305d0b502af03010803018b020326000612010901b101890100040e01092901830100040d010b01f5011401da01057a018b01000653018a040203000d1001870100041001107f010601a9010501c5010401000702c6010f46018b7500820189020700050a0188040203000c30011018010187020104000c50010b1201850402000502d0010a2c010181040104000b02a9010802ca011502eb01080298017f0100097301770100052c01120289017e71008204000c01d5010b470110bccf8bf3ebd52edb99ab87e102c0a2e2d701c59fa902969706c5060371020320000801010f0188010405017b010005018e01073a0192e988e7aabe8b03f6a3b582f09b2bb4fda8d93be0a8ad45f58910971b0b081f000e02af017b02010300044f01047d01042e0149e5b9fbbbc0fb01baacc1a3bbf5029dd8eccaa10198f8f0d71dbefd0ca9750b0800002300172e017d0100053e017c0100043e0179010007018801041901030602000734011038017904010300062f017701000c79010527010f33010e4a017a6f0082790500054b017804020300083701161d0177010004050175010008090171020103000a0101040b01750401000073020000030672040200006f0209bfb7bfbbad21b9f2bdc318cac8fb358521010603022800110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block72 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 32 650 0x56a01d20192008205000701f001bf01000746019d01000601fe019c01000b1b01e704010300050701d301000601db01d20402000005000703d601b101000610010902c101eb0100080e010601fe0108018c0101af0201000001a90204fbc1afbbf9b49b0189bbcac6f5c945e4f9ad8f08b888cd04d8c5750d0b0803022a001222012302bc01c701a6008205000d1201ab01000705f2018001000902a6018b0100043b010c02b8010d02c201db0100062301da040203001302e801c701000504f701a9010006029f01a801000413010703c701e70100060d01e601000503c701db0100064c01da01001004ee010599fccca6f1e2ef0592bbd1f8fce901a492cfcfcf6f92be912c86ed14d113010821000d2301c701000502ae01b701000602ae01b601001004c7010604aa01040102000d038b01ab040103003001010c2601706b0200041401081801053b01fe01a000820500081a01060a010c4d011403b70102fb02000602c101fa01000c7b0113029001e10100082c010626010d1001b9040103000d1801a904010300062f010f01cc018f04010300072501d701000501f401cd0100062b01cc0100062b010601fc010b6b01bf0100066b01051501bd0100061501bc01000c01ee0101ad0200060d01ac0100040d0101ab02000601a701aa01000801cc010be2fdcca5e8e317f680edc9e10dc0a2f1ab06c5f9e9059db307b52703081e00080101077b01a304010300280101071b01d1019f0082050004490102d70200061701d60100091701053a0102a1020300050a01a001000817010293020004170101fd0200062501fc0100042501050c01cb0100060c01050801c104010300050701b3010005080101b204020400042601030602001a0101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block73 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z8Block71 (.cons z8Block72 (.nil))) 23 370 0x40d010501ed01897a02000418010a66010640010ebd01cb04000e4c016f6c0200051601ab01ce03000a0389010bc301c60400041c01105801050a01ad01af030006018a01028901a4040018018a0110019401049601ab0400040801048b01aa0400041e011003bf01071401ce0100071401e5018d0300040c01051a01e0018c03000501e701b5018803000f01cd01d40100040a01051c01d2018903000c01b101080201041c0101870203001702800109019b01bc018400820500066901081001080181010401020006110101a70200061f01a60100041f010d4801a1040103000b018a0105700187010006630186010004630117018501b70183008205000a01c40104080106160101b301820400040e01071201b1018100820306030609004d4b01073101ad010004310101a90200060d01a80100050d019f0100060d019e0100040d01019b020300050a019a040203000616010193040104000601010c0c01060101060a010806010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block74 : CB (⟨[⟨3,6,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨83,1,true⟩],103,2⟩ : Box) :=
  MK (.nil) 35 409 0x41c010866010fc10407e502010700042a01e0040303000a15010901000602a201098602000c15010701000603d50107c8020007028d0180010004200105e30200050d0105e20200050d01bb0100060801ba0100085701070a01e10100090a01d50401030007029801a5040103000507018b01000601d1018a010009029c01fb01000502c501f30100060d01f201000502dc01e7010006029501e6010008029501050a01cd040103000701ea01cb040103002601010c10010c01cd01053601af040100000d9a85fdd9cbe9f92985e1f6cfb7bf12fe8ef091099dc9bf7c9f0591271303010a2600095601870100060189018601000619010b1501db0100061501da0100082201053601cf0100060d01ce0100040d0102a10200062901a0040203000604010844010513019901000a1d0102870200051d0102860200094001f7010004290106150101ef0200062301ee040200051b0103060200060101071701e30100051701db0100061701da0100041701050d01d70401000001cb0700060d01ca0100040d0101c9020000030601c804020b003f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block75 : CB (⟨[⟨3,7,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 42 689 0x306029501ad06000603d40150a704289b05000503d601289304030400082a01118d04010400050701bd01000508010cbc0403000607019f0100050801089e02000629010e04e60105018a019b01000703dd019d01000627019c01000a04c1010703bc010505d50102d1020006019101d0010009018001ae01cf0082050009028c01cc01ce030010028c0107fa828aebd587a90cc8dbe4f19fd90a87a9f69db103ccecf1d10391acbf6c9b132100086901048b0203000501fc018a0100070f01d10100060801d001000615010f04800108038b0102a902000602ba01a801000502c701aca6e79d8182a905fdb5c2b2aca503bcde9fc5ad08d3cdb502e5cb06fb0b01082000064001029502000410010602010802c7010604bb010202e3bdb0cdd5edfd7dacc892f6b72ed6e7a7b9128ef6cd05ddff05d906030220002401010902ec01c601cd03001e03f5010802c20106e201ce0082060004150104bce30403cac502010900044b01cac204030400050701a5010005310127a40413d9020100030613d204040e00080c010d01000725010408010add04010400050701b9010005190107b802000901be01ff040103000507018d01000655018c0100050d01fd0100060d01fc0100051c01c30100060801c2040200060701a30100060d01a20100040d010291020300050a019004020300070192018501000501d801f90100061701f80402000650010601db020105000b01e501065e012c0101073201f10100061d01f00100041d010513010c33018301000508010382040204000d1001f301000f2801bb01000d2801b3040103000710019d0100081001070e018b010006490106170102810200051701f50100061701f40100092401e9010004240101e70200060d01e60100040d0101d9020300050a01d8040200000500050801d504010000030601d001cb00820d00430101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block76 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],111,1⟩ : Box) :=
  MK (.nil) 19 383 0x64c01073301ef0100063301ee010004330106040100800200062f010601b00113018901df0100065201de01000652010b5001da86cdbff094d909defca58281e507bfbeaaf1e503a5a5d1ad49f3e34c9303ad3913030a2400155c01c50100063701c401000637010c08010801c3011501cb01c10100062501c00100080180010641010f01a601bd0100065b01bc0100045b01018ddcca87c69fc304a5dbbab4c6e344bae492b711cac5c507949902e9270b08000022001e5901051101b5010008029b01019d0200064b019c04020300061e01081a011001cb0106018a011201bd010b150193010006150192040203000a3001018d020300041f01018c0402000006d5aeaee5e103a7ada18750c88d059139130301081b001068014ea4af9191a8f701c0ffccb2ecab02a6dedfdf9f01f7adaff529a5b520c11b032000072d010a330117cad4fbccf1871ce6a2e0a7970d8de6abd1028dcbf342dd03ad2101081d00040a01030602000824012001010407017b040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block77 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z8Block73 (.cons z8Block74 (.cons z8Block75 (.cons z8Block76 (.nil))))) 28 634 0xe04b2010d01000603cb010d980406d5050005560106cc04040400083d0105019e0197041d9a889a9ae6cf6e8689e294850187f3ec89f302c68d86cd02faa8d504e7af03ad390b010a270005510102cb02000818010703e601eb047f03000550017501000639010502f101f2ff040fd5a59bd6ec93ad15a5f894bcb3890ae9f6bdf9d90783f09eb9029793cf01e4b9210d0803280004180179bf040304000a5c01089f04049d02010700042f018f04030300050701e7010006048101e6040203001001b5010d6801dd040103000a7d0104ad020300050e01ac0100066801074501a101000e720103a198aed6c79c99048eb39b88fcd164f2c8c7a501b490f90182db750d01081f001201010501c001850100062d010702f701bd0100063d01bc040203000818010d02bb01a9040100000500080401061f010b029b01bf0100060801be0402030008039301084801051301f90100061301f801000a2f010299020005080102980200081c01019f0203000561019e0100040b016f01000507016e040203000c3801083e010802810104a502eb040004080105b8038b0400042e0124ed03ab04000c5c0116540101f001c300820600063e01054801fe01bd030004160115f3029500820600094c01c101f903000408010687028c0400042a011dc00289008206000a2c010c7301077d01aa01940300047d0107de01e204000a3b01085901048001dc008205f9080005080105f8040300057901073a01f7040103000732018701da00820500140101145d0108020104240101d901a70082030603d401c800820e000801010c270103060080000018f7020900041a0118f6040cbd02010003060cbb04040e0006010110060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block78 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],123,1⟩ : Box) :=
  MK (.nil) 20 426 0x3060200080401066e010c3001029702000c028b01091a01ef0100081a01112601f101000426010a2c011701e701e9040103000501a7018001000608010801a9011501bb01e30401000005000a02da0115d0cd9ba09ec3e333b5ee8ebeb0a70fa6eb969ff703f5d8e8eb019f9eb3169f0d0b082300192901e10100062901e004020300100298010f038c01db010006038c01da010006038c01073201b501000632010a019401214401a90401030006640101addab1bff2aad718dae0b885a704c4a4afdb0399c502df39190022019501a10401000053d2bcbeb2dfff01b2e7cfc7f5f714c2f1c0dd1dc1ffa517b3914903010823000425010a23011ae9b8ca9289b1028c91ecfaa703a3e3bd6ca1018f0d061700040a010a1c010a3401041001060801082201030602001c0101057301910401000013e4c6a0a2b1e716d3cbdfff9339e6ea8d208fb105d9090600000fb2959fa4d0a3089880dee8d104c38fbd8102d4d98105bbd5079121010800000cf5d699dfc1eb18beb099c1f70dc9aeb7830bd0a6c10ca5bf11d77509085d000a0101041301018b0200050801018a040200000306000000000c00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block79 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 21 441 0x1d30200060801d2040200063101ca018900820500051a01c801870300057e01c301000440010d03e001c1010004240101bb0200060d01ba0100040d0101af02000601fb01ae01000903e101a901000803aa01018c0186008206000b03a2018b01000601c4011a028f0105019e01b301820082030601b2018100820181e1c7f4ffa4a0fd0c99cacbc5f9c88309dcd4d3ab91eb09f5a7dfbefb01b483e39b1199fd1a85490d370004290108e2dec1d1a6959b2593e2ea9399eb39febfe6dfeb18e7938ea30492abeb02d79305e50b03010a27000437013af285e4bfc998cf41e8c2e9e6d3ff09dc96bdf5bd15f6ffa903c29d04810d0b0821000801010f4f01ad04010300091301a90100061301a801000b13019f01000613019e01000413010701c0019b01000601c0019a04020300137d0193040103000a01012618010602010449010e018f010284fbbfe28cbfef0cc1d8d686dd07d4f8b9cd02fa96cf01eaad01ab1b03081f000a2e01091201a101000a12010725019d0100082501064801051f01950100061f01940100041f010515019104010300040d01062701018b020300041c01018a040204001201010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block80 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z8Block79 (.nil)) 30 677 0x415010504bd01e10100062901e001000429010c04010c7901051301bd0100061301bc01000a028f010285020006048101840402030008490102e3d1a4f2d7c3e94fa4c4d2c0e31ee3d49ac31c91bb991bd9ef1cab790b081f001101ac01d10100060e0107019e01b7010007019e01800306030014720107018601bb010006018601ba01000a038b0138e094a1a181c501959c83dfdfd55ffefa98c769ccb5ed1fd48508c1630b03010a00007ca3cb93aeaf8f2394f09697eb0de3edcedb02c0a0ad05a08f02d5030108410012028101132f01ad040103000a1501019b020300051a019a0402030010018b010702ee018301000802ee017901000501db01780402000058ce8f8394f1850590ccfffdba8103daa6e695972fc4e6d7348d2106210006200146edaeb68cb8b702e3f4d8d4b30289b6e503b4ed0883210d180008240118fed794a3ccc30ce1dafcacc110df978aa7059e90db05b1c106a31b01081e00041001101f016b040103001801010803bc012a01e8010519018601a10300042101000002bf0400064701be01000847010743018c0186030004220101c2019a008206000a01010b3101a80100040801030602a5040004190102a50200062301a404020300095201f1019700820500060101050701990100060801980402000607018b0100057a01028a04020400071601f30100061601050a01e90401030006200101d90401040008590101a30201000006001c01dd011401c1010a06010431017f7100827d05000507017c04020005018b01061e01106201041001730100071001084e01726c0082030606000e6a0171020100006f025de987bdebdeaf5dd8edf4ddab018f93c0facb4bc5ee8b0fe0ad1097270b08036d020300002c000e24016f04010300040c01061b016d0202000411016c040203000c0e0103060200150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block81 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 511 0x30602000622010703cc01bd0100082201071201d5040103000623010801e201028302000801a70101dd0200065701dc0100045701060401008003062cbad684c0d3e0cf01f88ef4edb2d1e72fb4e6fed8831694819ae70fab85ff01d8d103ad1309010a2c00080a010a7501075401e10100065401e0010008540134f7ebae8a968aa527cffcc3b6e2ef77efefefdca56f8ef2bb0aabd90ec3090108210015018501cd01000c01850101b5020300051801b4040203000801d2010d5801950100060e01074a0187040103000624012fd9dca0c6cfa132e687c0e99124ccd3a6b115c2b0f503e4f905912103081e0016019c010c7e01018104010400040801086e01770401000062a4c0b3b7e483039bfdbeacb5db0591c4c5b0d37793aec7018ded852d8704f30b26000929013cd1c0c289dfbd03e799dabfc2dd06d8b3ca9c9f0798fed6af3d90ad04f30d0903010a00002500040c010602010c0e01042201030602001a01a9016502000003066404020000238cb1c9c6c191049a89e6fa9ebb09f1c6a5bcdb08ffdefa8f0383929d01fcb303ad4f0800001ce7f4f0b38cfd488ec1a1c4df76d7f6a5f75aa8c6ed02cff50fb3390d0800000ea1d698d0d68b29daffebba9149abc594c7019bec82dd0190e2e501ac99637000041d010483efb79a84e535fd93f5bf57c5f5f963e29d02aaa501ab2701081b001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block82 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 21 424 0x601c80106fd0200085f010a340105b5020005080105b402000b3601d7010006019201d60401ef04000501c50101eb04040400082701076701c70100066701c6010008018e010559018b040100000500060401008003060385a9c995b498c914caeaece6faab1efbbb84b3b903c4abf0e315afff0aeb5d030826000608011a02fd0102930200050801029202000869010602c801117701f70100061501f60100064201076201d30100062d01d2046b02010003066904040b00085a01095601a9040103000646010199020006350198040203001010010601d7011401e1010191020300051001900100046c010a01b80101830401000074b9c2a9a7fcab02c7aeeec1a09901fba38dafa501c0ece7b153d2ad02d797039321280007220137e2f0bcfcfcfb07bcbc91b0ad04d5a6c8b10ea28f932397631301081c000c69016d010005018d016c0402000001db8e94f196970da58aa2bbc508c6c7d3a10bc4d4b30dd6a5018f0d0903010a250006200153d5d58cc69503838caa8be55383a4eb27cfb7779901f91b01081a000612010602010608010432012b01010063020000030662040200000c00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block83 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z8Block80 (.cons z8Block81 (.cons z8Block82 (.nil)))) 21 556 0x10029e0173040100003fcda2ebd8af870384f98bf1c8830396d98db89101c5c0949564c58b01d2bb05eb3903010a00000195e3b181dcbda107fcfb84d1b6812de1b1edcc8934bafa97d77883d361c303ad4d00046b010189939ff7bb87910794c5818cab8505ffb4f6b7a905c3b186e702cca49f02ccd301a9090800001de49dcd8cc19f10bea6a7c4b30da0aca7f705889ae33be90d40000d03c0010883c582b494ed08f4ddacafbf07b8bae8c1018190ff20cd210b010800001e000802e3011001f60133d9a7ead382f536a48485aee30a8d82b9a508aafeb902c68f02a90d1c000602dc0128039c016704010000449fc0e9f5cdd144a29b869ee71290fad9d90a93ecd10ca5bf0d9b2121000421014fc0c5cfe1b2a901f1b2898acfab2be08bdef910faefd311cadd02df390d08000031ffc8d5c0fd8b2fb2979c9aa361e7c4c6a562d0e8bd14888f188963030800001e90eec6c7b2d17cb58ed4f18f0298b69dfbcb6bb4ede32f8ce34bef01ed090861002001e801085501120a011001ae016b0202000429016a040200001fdacce0eef1db019486c5c4a09f01a5a7d7f2892c8e8ce30af4d901ab210b240005350104080106390104290106e7c7eda5afaaa315d4ed97f8aa930dabcedbf1f903d0faac8d068ebcc961c34f03082300040401040a010a5a010306018186d6fa828e999901f59bdc93dcd09701a6ceddd4d1fb2abce286db0e93bda90a9bf10bf17513010a2c00042a0118010110150103065f040105000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block84 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 14 489 0x43901130188015ba1a4a6b7d4c568c9b1878a97018ff6f2a88301a4b4beef09c0bd01f3060302200028018a010701d0010b02b201170184010f7c0189020103000576013a8aa286eff78d059ea4d0c8a703d0b3daa301c8adff3fd7018f13030803018302032200066f010502a9010774010d33018701000601c7018604020005460105200183020103000601a4017d040100007b020108000f028901850201a9e7a98abf8101bee79498f9798ed3f31ba9f52e99018f06031c00057901030602000b01dd01010100090284010d02ec0129a2d3b591bde16ae288d4e19101a39ad88af35ff5b7e916e1dd3be9018f0308000015c4fec2ff8dc71dc4a1ac82cb11a1bbe8d1019dfa933ff51f063c000d3b018304010300057501052e01800100040b017b0100050b017a01000541010536017801000c46010b0f018473008204000401010601b7010181040104000f019e01104e010e01ab0101810209c6dac0ebe3c51efe86d18a8130a8b68fe109c6edc504a5f508d71b0b08037f02032500081b017d0100040501790202000c54010c5d010c8effb1e98fb2893188db83beb7f128a9d6b1fbcb109cab9395018ae6d11ae56501082300082e017f01000514017e01000814017b010004140177020200040901760402030004090103067304010500110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block85 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 21 471 0x306756e0400091e01d5018a0300051e01cf0100041e010601ae016c690200040c01054501d401890082030601ce018800820d0005019001d7e0bcaaeefacb04e6d3d89887b507a994e7db9f07c1afc38304e6b5a7029ced751f082300093a01d30100061501d20100083a01043601019502000625019401000625011702d001cd0100061b01cc04020300112501c50100062501c401000902db01b7040103000601bb01040d0107019301b30100060d01b2010005019301a90100060801a8040200067e018d020781f0e28486dd07c4f7cd9ef105d3d8e58703a9c78f0c83630d0b1d001801b8010d01f901cd010005650180c1d0b0ffdefbdf01efcbe1b283a1d30186ccb880ddad01a097abf6991380e0ab06eddb03ad03082800077d01c70100060d01c60100040d0101b90200067001b801000670010306020009019e01b30401030007018401a90402000406019102010000018d02019cbcebeef3fdd504a0f68ac18bab01bac9f286e76bdfa1c533e6ed159d0b010803018b02032e00140101051301c90100061301c801000b1301c10100061301c004020300092d01b50100062d01b404020300071001af04010300080101051301a504010300040b01040f01018b0200000306018a04020b001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block86 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z8Block85 (.nil)) 24 612 0x30601d8019206000602f3010601a801028a0193008206000c02011403a0010504a4018301920300057601fb0100061901fa040203000901ea01ef01000502b601dd0100060d01dc01000502b601d50100061501d40100041501094b01970100065f01960100045f012701c301f3018f03000501c301f1010004100106020104250101c0018f008206000e04d60101e90200061b01e80100082e010b03fe01df0100061301de01000413010703eb01cf010006018701ce01000804dc010a01b9010826010801c0010601e101050a019901000901b40191040103000e0101196901c9010006080101c802000461010b03f401c3040103001003a501b10100061701b0040203000803ab01054e01a30100062d01a2040203000858011501b301c70187008201c30700062101c20100092101bb040103001701a9010801af011a02eb014f9cd4b5ffa0b8c70196c4cfc987b2890294cad1a3d0ab01d3bfbcb98543bef19936b1c924d5210d010a2a0004310102fddda18ba6dd07d6dcd793a90cb182d1e501aca9d56c9b01c10d01081d000801010d3401c10100051701bb0100061701ba04020300071d01af0100041d0101ab020006018a01aa01000f019701a1040100002eae8fdfeaa8c5db20f387b990908b17d3f0b4fdf108eed788a922aeaf05e51b030827000b41018b0257d8aabee39de501e5d4d2c0f1bf09a4acddbb8d588ddfc90a8e8124d527030803022400120101063201053001bd0100060d01bc0100040d0101b70200062301b604020300040101092501ab01000a250101a7020300051201a604020300040a01061001040801019d04010000030608001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block87 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 25 445 0x30602f401a700820800050a01b7040103000701970195010005019701e30100060d01e20100040d0102cf020006018a01ce010009018a01ad0100090a01e901000901ae01dd010005018001cf0100060d01ce010005018001cb0100067301ca040203002001940111028701b301000601e0010503870105570191010004170102df020006028001de010009029501cb040103000701d701ab01000502e601e90100060d01e8010005029101dd010006028401dc01000902c201cd040103000702b801c9040100000500040201030602002602bd0105a2828bd1a6fe970dafccb2decd01eeb4ba9f359fcd6c9b630600001c00063d0143fdc19fb5f8cf6ee3d382e4d11cbafdcfa9078ef8c704b2b703ad3909081e000f27019701000508010396040204000804010412010c0101073401f9040103000b1501cd0100061501cc0100063f01061b0102bb020300050a01ba0100085b01029d0200045b01073e01e10100060d01e00100052001d50100061301d4040200050b01051e01c70100060d01c60100040d0101c30200061101c2010008280101b30200061701b20100041701050d01af0401000001a9020000030601a8040210002b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block88 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 27 434 0x50e01ff0100040e01091001e701000a1001050801bd04010300091301810100060801800100140396010902f101e901000602f101e80100080291010f02be01c30100066d01077701f70100061501f6040203000b5801e90100060d01e80100040d0101d902000602cf01d801000601c20125cdb3a9c089bb26938e8ef6af098efa829102baf59f01e5eb01db0d0903010a2000066b010b02e0010c1801c10100040a01050e01bf0202000501b9010701ec01b50201000001af0209d2a7d5f8f4d517a3f4f89ba928dddca5ed07acef9701b3bb01ed0b0108030228001220011c010105130180000003d10500062b01d001000a2b010c23010d1f01ab0100063d01aa040203000a1a010d3501f101000435010e1d0102dd020300051a01dc01000a2d010301000d4801020100057b01064a0101f10200065e01f0040203000835010281e9fca1f6c8a359ddaf8785f70fb59ce0f904c4e4f504dae703931c00051601091201e304010300040a01030600000400070a01d30100092101cf0100052101bd0100062101bc04020300070a01b90100040a01050d01b10401000001ab020000030601aa040210002d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block89 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,3,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 31 432 0x51101f1010008019a0104e50200060801e4040200060701a501000602b101a40100076401cb0100065d01ca0100061b01055101a904010300050701f70100060801f6040200063201e1ecf9e9efd08b1990e4bea8ad10e1d88c970685eba704dbe303ad0b011d000501d30109029e0193010006029e019201000601cd01042f010b038001ed01001302aa010702ae01d3020103000602cf0101bb0201000001b70204c2bc9b8bf9e1b905f1b7bd8dd3c308aad5c3f9c536d6c28106f6cf159d270108032b000b02d0010c01b5011e02ba010cd893fbeaa0e2ff3afb9debe3cf9b27df8cb0f9df069687c3ab03b4aa9103889101f309082500064f0104c1020300051201c0040203000e120104870200111201b50100071201800100040e0105018501970100062f010c170102e90203000514010533010e6401028b0200060e01075601fb0401030006110101e90200061501e80100062f01074d01e30100060d01e20100050d01cd0100060d01cc0100040d0101c90200063301c8040200052b0103060200060101070a01bf0100040a01051301b70401030008130101b3020000030601b204020b00310101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block90 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z8Block87 (.cons z8Block88 (.cons z8Block89 (.nil)))) 33 408 0x30601fb01a0060004120105840200041201056a01e8019a030004140104fa01af008206000826017c71008204000d6801cc0100041c011748018801a900820500162e010501cc0183040103000501ef01f401ab008205001203a801080201044401028101aa008206000c0101081701053a01eb0100061501087b01800100051301c10100060801c004020300060191010845010d02ac01830202000574018201000441012781d8cbd99caadb728b9cfafaa8b523b9c782ebd50aa2c19fd3738cf1019f8f048121082400111b01eb0100061b01ea01000657010c01d00102c50200052f0102c402000f5101f70100085101093f01e90100043f0101d90200060d01d80100040d0101d50200061501d40100041501042701052501c10100062501c0040203000d6a01bd04010300040d010306020004520101b50200060801b404020300054d01b589ccbfd09cf501dfc381c29eed1eb6f5c101ac9903930306000013a089d7d1eb97b5589a8dc0baacb50cd3ade1b48114bfe2b9af0bb58aa705c70901083e000c1201030601ad04010600330101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block91 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨31,2,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 33 480 0xf6201fb01000b6201ae01bf03001c028d010a260104b501bd04000e01e301052201a401ac008205000402010d028d010b01fb01028d02000603f9018c0100063c012004e30106e70203000502bc01e60100040d0105eb02000602c601ea040200060701cd01000602cc010702f3010502c001970100071d01c901000601c101c804020000050009019801bd0100040e010978018501000a660105018d01cd0401030007018d01c001b6030005018d01bf01b603000c018d013401830107c70200061201061001051201c901000a12010701d8018d010006019d01051101d301000601ed01d2010008019f0101c401b8040004420101c301b8008206002801010c6901069401b40400040801068401b30082030605b10a0005080105b002000c150104e1020005080104e004020400081201072b01f30100072b0180010004130103cd0200060801cc0100043b010c0181010518019104010300082501051501a10100043f01085b01028f0200050801028e020004130106480101f90200060d01f80100052401f30100061701f204020300073001d9010004300101d50200060d01d40100040d0101cb020300051601ca040200000500040201062401070a01c10100040a01050801bb04010000030601b501b1008203060f00390101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block92 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z8Block84 (.cons z8Block86 (.cons z8Block90 (.cons z8Block91 (.nil))))) 38 631 0x5038b01df01a9008205000a01db010b02c401cf04010300052201da01b50300052101cd01e203001238010605f5017d01000a018e0104af02030005028601ae010009029701a801df0300103701140380010802f501e3020200065a019801db008205001c06f8010eb002000616010f02b301990100043f010c028e0109029901dd0100067301051101bf02020005018101be010008710102a001d90400043e01029e01d800820600307d010bb701d304000408010ac801d2008206000a210104cb0200092101a50100060801a401000603ca010801d80102a3040100000600076601fb01d1008205001801011a04ea011804da010804010f1d01867b008204001201f0010601ea0101857b0082000007001102fa0199022fb3d8b4949dc302eeafafa695f306c181bbe29b04c3d7dde301ec9391018cef5d0d2400093b010635010902c0010101000502f5013b9aa696f6f1b901e9a69cce87b54dd2cbef9d0997f9b501c68f27210308031f000c01b5018b021198b693b4bebf069ae9bfa1cf098cc3dca505c99a9502ddff06fb2709080301892300042a0101850216bba6b3bed3eb01a0e0c5e5e1fb01c5cde693e160e1fa9f24f5e707c10d0308030183020328000e0101080197010b100197040103000d580193040103000f01dc018b040103000b1501890100061501880100084a01055801830100062801820402030010010109019601987a008204002230010f2e01950100060d0194040203000b2101063b010439010e540101910200060d01900100050d018d0100060d018c0100040d0101870203000512018604020300040a01030602000810010183040104000c1d017d040103001401010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block93 : CB (⟨[⟨3,6,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨79,1,true⟩],107,2⟩ : Box) :=
  MK (.nil) 37 396 0x674011dfb040f04000619010efd04030400050701930100054d01129204098b0201000306098904040e000601d401081a010ab1040104000701c801db01000801c801070a01c1040103000701c201ad0100052b01e50100062b01e4010008028c01051001a70100064301090286019b0100043301028d02000601d4018c010005038101ff0100060801fe040200060701eb01000602aa01ea01000902aa01e7010006500105029401df04010300340101053c0180010006140104c502000814010b1801ff01000618010c2f01051901b50100045701064101074301a30100062e01a201000801b301093801dd0100060d010501ba0102d30200062b01d201000a3e010d3a01b704010300091301a30100061301a201000a0182010297020300051401960100064f01061201061d01028704010400093b01fb0100061701fa0100041701050d01f70401000001e70700061101e60100041101051301e50100061301e4040200050b01041c0101df0200060d01de0100040d0101dd020000030601dc04020b00410101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block94 : CB (⟨[⟨3,7,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨73,1,true⟩,⟨79,1,true⟩],109,2⟩ : Box) :=
  MK (.nil) 39 812 0x503b601b9f10401a1fb06000504d50101a1f904030500050701cb010005410116ca0200044101050196019f01000802ad01091801a5040103000805b3010d01c201870100057801a70100060801a6010006029f0105029d01d401dd008205000d01ce01a001dc03001003ba0101f8d6eaeca688a903a1dec786af068aee96c505e4ace903efcd7f0b1c000a018e01068f0200051b01068e040204000904fe01f904010300050701850202000503a3018404020000079c80c9e7fa8889109afac7b884d11bd3dac6c9ed05e6d1dcbf07c096f503ddad03ad0d0b010a2c000801010704be019304010300054701b8bfdd95ba8cd902cd9bdb95c4e901fff0c0cfd503d4bfe50281af05d909010820000f01ec01f701000902ca019b01000d02ca01cd0100060299010702d301bd01000502bc01ab01000602bc01aa040203000602a10102810201000001fd02049f8ac3e4c2e4bb01f59c94e5d5cd03a3f799ec8b32c2ae8901b3bb02970d0b08032b000602a101f30205fc84ec83dadbbf0881ceccd6889506debf9696c703ed9dbccd1bf69d0bdd1b01080302000001e50219b0abe693a18f2a8c84d4baa90b91d1d7bf03a4b1f901d2bb03ad0901080301e302034e002a0101075e019501da008205001c01ef013e91041f9502010003061f8804030e00050701bb010005190111ba040204000701cc01e304010300050701890202000501c7018801000901d401ed01000901d4018f040103000501b801060100050d01c50100051701b70100061701b601000901fa01a301000501af019501000601af0194010007029e01fd0100060d01fc040203000b01e80106028201050d01ef01000501cf01e101000601cf01e004020300380101060a0105c3020008210104dd020004170103f9020300050a01f804020300070a01df010008550103850200044b0102f90200060d01f80100050d01d90100060d01d80100050d01bf0100060d01be0100050d01b10100060d01b00100040d01029f020300050a019e04020300070a018f0100040a01040d01028b0401000001f90800060d01f80100050d01f50100060d01f40100040d0101ef0200060801ee04020000030601ec01d800820d003d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block95 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],173,1⟩ : Box) :=
  MK (.nil) 19 471 0x29f02000643019e01000804c8014ef3d683eecf94f90181afc299f295b335b3c1d2bf8f298eb586ab47efdb61cd04812713010a26000d2b01970100062b01960100042b010a040100800200125301028102000508010280020008530101a5d1c1b1b3fb9e9f039cdbfed3e5aa8f01a0dbefcee9c54fece28efd119bf9f50592c5089d132700095101041f010f01c401e301000601c401e20402030006300172c1f7fdbec1cde303f5d3e69db8e5cf04d5c89ea0b5d701a1cfb2ae934286e1a33db11b0b0826000a43011301bc01e1040103000625010a8fe0fcc4eff301b2bca28bc50197bbf99f0f9dd914bb210d01081b000a018d01062c01078c87bdf4bea68f1b8990a1bdde8b18eec8fff9870d8df6d1eb0297d1e32e9901d1010824000645011301c301df0100065701de01000457011f81caba9ed3db2ad7c1a89f9732fad2f4c303b2a8af01cdf103931303081e00061a01160101051301d904010300096c01d50100066c01d40100046c0152e9a8abc9a8b7f101f9fcedb1828be101df90f1e4abaf29de9ab1930cd991bf6caf630d0b010a2700042601389becb1add4d9d50a8dbb92bfd8d303b3dbfdd0810193fc91e707949907b503010822001101010001cd030005080101cc04020000030600000a00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block96 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.cons z8Block95 (.nil)) 25 604 0xa03bd0116d3040bab02010003060ba904030e00061501046a010abf02000508010abe040204001602d80107b9020005080107b8020008490107ceb2fbeceb97d70698ec83a9e4eb02bfc29d9cb95ac5aeb72eed95358501ed20000a058201051101c301000805a4010601000602c1010601000502c1010a640105ef020005080105ee02000649010602a8012a8f8dece08eb753b5c8f3859f19b389ebd505aa878305b1c11dc70b01081e001602b60104df020300051c01de040203000a1c010f7201bb01001072010487f8eff0cbc69103c788b196d2c301d9f5f99eab0de7fc9f0b91b901f30b01082100056c01ad82ce9fbff9b902aaf792e6a18b0189d2e5d7dd268ed09f03a6cd0a87391e00060391011601d30104e302000446010804010306008004000d7101e70100063601e601000a130102d1020005080102d00200061b01076f01af0100046f0101ad020300056201ac01000602e30104340137efb1c8a2b2fd01e2aca4f79af101b1feeca6912adef2df22ecb510c71f0108000022000c1001062c012301f001a1040103000636011501d201990401000020f4f69283d5329182a3ef49b2f6d70289ff02df19000468010306030604000c0182013991a397d0f1b548e785ce90c165d68b8bb31cdab5f10ddd9107b5270b03010a000030c4ad83c7bb970adfefbeca9105c980a0b7029ababd03bead02a30d3e000436015e84bbd280bd5d83d6e2f502f7c9ad4fa3270906000019a79ba381f6cf70ce8586c68d71a383a4e93f95c79d78caaf18890b010834002a010104080101850401040008110177010005070176040200000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block97 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z8Block92 (.cons z8Block93 (.cons z8Block94 (.cons z8Block96 (.nil))))) 26 427 0x1001990108d10404ad020600043d0104a804030400087f0102930203000501980192040992c4e9c9b0a1289d90b2bdaf028dc1ded6b701e7cf859570faed01cf8303930308030126000460018904040300060801084e0105029a01d003bf030004140111b0049100820600076e01f202f40300056e018a03940300042e0137f003ea04000c6e01106601072201e501c80082050009028101a101d6030005029501e502b200820500077001ed01c10300041601159702ae00820600093101b101ff030005028b01ed02a303000430011fe002a004000c52010809010b01d401062201bb01a7030004220104b101f50082060014770101b301980400047d010fb801f20400084d010533019a01eb00820afd07000508010afc0403000607018d0100051701068c0402040006390105d10401000004990800050801049804020400075801c501ea03000430011a018601071401ba01bd030004140107af0200041401061a0102a201b6040004200106e701dc00820600132401e401ab03000524018c0100122401060201030601d301a400820306058001d50082100014010110060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block98 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],133,1⟩ : Box) :=
  MK (.nil) 21 807 0x30602000a04010080020004020106029e011b01f801cf01000601f8010a049f012080fd90b8ade9d907cc96a885b7b50ab8808a9bb101bb8b99ad75f48b5d8903ad092200057f011501ab010507990102ad8280a8ffa99bc50dcbe7fe9bb8a48f28c1fdc7a6ed03fee7f68f01f4f18d01bbf902e91303010a2900066001029b020300056f019a0402000012bfc3e6e7ff9fbb0c87c293d3d4f51fe485ffbaf711e3b3f8b102fd9a9d0180ff03932800087c0106a6d38b8ccd9a9315d691bf97cda721dd8b87e2ad06ce98e7d51094c323977503082200180101050c018f0100060c010408010287040104000579019c85b4a08698bf02bab99fdfbaf10187a3e8bd8d01ebaf93e1019db2ed779901db21000a01900126b6c7ecc690d955e188d49bd9329febc0d10b9ea2cb0ec2c91289390d08000020000c04ea011b019c01fb0100061101fa0402030006370101cd020006018b01cc010008018b010bd9a9e3b387af24d5dbb8fda74d8a90e0e167889cd101d299d10195fd0d031f000d03f6012dafd6fcddadedb30189cdb69788d2f30dd4aa8187b701acf0b69b41dfe31e9502970308000026001002b4011902b201bd0100063701bc0100063701060c010c01ed011701fb01b30100060801b20402000601f30185889fecd287e901a2c8a3a998cb08bcf8fd9f26d59d358549190005019b0126c2ebb7dadbc8856e8f8da891f6bf01b7929e8991fd01cee7ab848f72a29db7498bf909852126000b02900164aacde6b696a53184d69ec8914dded494ab35a8cae971ab03e90d030800001eebca869782bdab01b8b68cd9f8bc9f04a0a5fad78101b2cf9cd501b1e1e115c721410008250132a683bbb890b75a919a8abca3018dbffbe19149d9dfa968c59f1cab0301081f000c01c201040c010a01b4011a019601019f020300050193019e0402000019deaef1e68ea7338d89f1d2ed079eeafcf742e4d542dd210b1e0004200117c8d3d5dcfbb70faaaad3d4c70ffdb3c9a703eabbb704a5f506a1130108000013a9d892f4d9dd769effc8c79d7effc9839b0180c688ef01e1aef31cab5d0b08400004080108240103060200061c011801010408010197040100000306000000000c00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block99 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],173,1⟩ : Box) :=
  MK (.nil) 19 410 0x44d0139c3f3cd8fe69d01b9b7988dd8870982b4f9ff04c3c4cd348d210301081d00042a010f9f8fa8909c9710f38080e9a706fcb283e502d4d9810296970481390b09010a20000822010e7401083d011202bb01197001df0100062501de01000a2501134b01d10100064b01d0040203000614011302f3010d01b1011a01c70101bd0203000501c601bc0402000058c7c1ff819f9b40a2b0dcb0ab63f598b8c775fba6f709fe8907911321000441010286ede0f585af0ca3cce4efd507bff8d6a508e5eb9108f9e508b7270d0800005384f0b1a48aa101cfb1e7a2cc9555f7e0efed5eb8ac9902e08d03930d01080000229ba385b493c101f0878486b4c37fd49ef0b923c6ebbf3c98ad0cdd06000060001201a4010e0a0116019e010a6e0101b50401000015edeea3b3a7b727cca09fa1d73ef5dead9b04ab8b9f039fe102a9270123000422019da9bff9e59101ec81d2a19ba9019be5bdb8b727c9ee931dfa9b0ca9210d0800001180c884eb98b31a90d7f7bfd909b2b7b49701e7efd162d55103010800003f000e1001080a01030603060400150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block100 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z8Block97 (.cons z8Block98 (.cons z8Block99 (.nil)))) 27 557 0xa03fa0104850203000501c501840402870400056f010282020008410107018601eca3020006018501eca2040282a6a68bacc1d902a6c0f4b38daf6dd9bae0f5169bbf9904f7b106a3270d08032400042e0176910200060584011c04aa01178f040bc90500051d010bc7040304000801c301069f02030005048d019e040391020106000421018f01000904a001fb010006028e01fa047f03000502d1017d0404000005000602f1010a5601049502000856010e0389010b7501cb0100060801ca040203000a02ae01077c01fb0100062501fa01000625010b01dc01e70401030008029c0102ed02000657010702c50106040108260112010109019901db0100060c01051b01cd040103000801b201091f01c90100061f01c80100081f010e01fa0102bb020300055301ba0402030007029201f50100060d01f40100040d0101ad020006028501ac04020300061001070287019501001002870169040103000808010801a20102ed0401bf05000601b501b6040300000500050701cd01000525013acc041db1050005019a011da60404000006000602010838010ad30200063c01d20100041b010e480109ad020005080109ac0200102101087b010aed02000508010aec0402000006000c04010306008004000601010a520106ed0200064001053201e70100051b0103e60401fb02010700041101f30404030006230101d1020300051201d0046b02010003066804040b00061201018504010400040a01080d0103066104010500090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block101 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],73,4⟩ : Box) :=
  MK (.cons z8Block0 (.cons z8Block20 (.cons z8Block21 (.cons z8Block22 (.cons z8Block37 (.cons z8Block46 (.cons z8Block47 (.cons z8Block48 (.cons z8Block50 (.cons z8Block66 (.cons z8Block70 (.cons z8Block77 (.cons z8Block78 (.cons z8Block83 (.cons z8Block100 (.nil)))))))))))))))) 28 527 0x80101081d010d9d02000552010d9c0406d5050005530106ce02000a01f7010501dd01ab040882a2949f8efd019193e19985f7059fc7af95e728f3b6ef03d58f07910d0b080323000501bf019504030300060801d101000602c501fed0047fad05000516017fa804040400080498010acf0405ab02010700041701a7040303000c02b50105ed0200063901ec01000439010e3d01052101b70100046d011401b30105f5020005080105f4020004210108018e010c01e30104bf020005080104be02000601940105018101f9010006018101f80401bf02010600040e01bc04040300040601077901b904010300063e017b040103000a60015d020103001c01011201d1010f04018001000a4d010283020005080102820200061f0109018401db04010300050701b70100061101b6010008630101a30200062d01a20402030010028501132501a50100062501a401000425011801da01019b0203000512019a0402000005000814010575018b0100041b010a0193010c018d016f0401000044bef0eefad1fd018292a18afcf372d78ca69b3b93b5956fd49b558127132300092b012aa0d9e882eac301b195f6de8487049aeda69cbb08b2b2f4b908d8fd8902bccf390b03010a250004040104240101e79f89dec5aced0696fcd4b89cb11ed48ed8e50bfad9f708d8d10ff11303080000220010120106020103060200262f0165020000030664040209002b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block102 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],89,3⟩ : Box) :=
  MK (.nil) 21 527 0x30602000404010424010b1001ef0100061001097101cd0100077101800100051101ad0100061101ac04020300065c01019b02000627019a0100062701142b010503b9019d01000603b9019c040203000c36011502c20193040103000a0181010602ea01040102000a060108019d010e0181016b040100001afea6f3adcedf0781d5b19ea707b5ccc99f01f1e99d01caab02970901082300040401055601f1a99e9caef59505c4e3b086fdfd089bf3f1fff102cccbd9ab63fcf911af270d03010a23000408010a02f6010a77011a018b010297019504000b018b01e3018c030011018b01ad01800300051801a67e02000f018a01977a0200057201967902001002c3010a02bd01710100050601706b008204001c01c901072201de018b0300040e0107038f01bc018403001101bb0195790200051801907702000a01a101051901857302000501a3018301000901fe01018302030005018a01820100083e010d2b01060901790401030006300177040103001033017f01000507017e04020300041001086c01186801115e01a901800300105d0101897603000501c001857402000e5b017b01000506017a7000820400100186011953019b7f02001053017f7502000406017c7302000a1601041201730100050601726f02000a25011447010523018f7c0200082a010824010e22010306018a7c050004070101867b008203060700100c01030602001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block103 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 20 394 0x30602000404010427010306020009039501a70100067101051901f70100061901f60100071901800100097001c90100061101c8010008700101b10200065f01b004020300060a010c03910114029c010b3d01b30100063d010601a8011601cf0101a7020300051201a6040203000a1c0105790195040103000601eb010801f1010a019c017f040103000801910175040100003de392c9d8dd8501dec688d1bc8740ae8db5bd05a4c7bd04dc8707c3270b03010a260006240127b09d87a6cbe312c4a7f89bdb47f1d8fcfb3191fdb7378fd30ac52101081e000901a401e2c0eee3c5aabd0fb88ca4c89ca137a5dcdb83ab4ec9b094d71c8cc4e50de8ab04f313082400041601162f0169040103000c01011001c10110630102e7019e0400040e010616010296019504000816010a290101c0018504000e510101ac0180040004070101ab7f03000838010802010c54010a06010a26017c7002000406017b6f00820400061201061a01700100051001040e010610016f6a008203060600080601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block104 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],137,3⟩ : Box) :=
  MK (.nil) 42 152 0x1e01a6011a03ba010b01be01df01eb03000a01be01052e01b401a500820500071e01f301e6030008220116440101c301a90400120192011402cc01202a011e019a010c0186010a3e0102ab01de04000614010b3401a601d203001634011001da010a6201028901cd00820600060601282001100196013216011412010806010614010c10010a0a01081a0118180103060200630101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block105 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],113,3⟩ : Box) :=
  MK (.cons z8Block104 (.nil)) 23 335 0xc16011e03e1010b6201d401000838010e36011602ff010b03e301d3019f03000d03e301c7019b0300041a011001dc01050389018a0100082a010c02e5010701d6018a0185008205000701840184018203000422010c0196010e01a80102dd01f604000822010b02e701e001ac00820500061e0105a201f904000822011601db01029a01b3008206001401bf01054601af01960300054601ac019503000946019f0100101801072e019d020103000c4b010b01950191018b0082030601a3019200820d000701c101970209d586bcd2acdf0debe0dfabf905a1c5b3ab5280ad14d10106030195020320000c7e01165c010a64010e44010c01ac01080601063a010c12010196018f00820600060184010c0601127a01073e01a801940300081001052e01a0019003000e2e010c2a010a18010620010193018e008206001418010402010a0a0103060200310101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block106 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],103,3⟩ : Box) :=
  MK (.cons z8Block105 (.nil)) 18 328 0x3502b201b9018d00820500075201a101ab03003902b201ef01a603001502b201f2019603000d02b201e6019303002102b201be018903001602b201070b01917c02000904b4018b7902001002a9017c01000506017b7302001a02a9013c02a1010503b5018801000902a101d501a603002e02a1010b02a701b301a103001502a701db019203000d02a701cd018f03001a02a7010702ad01ad018603001202ad010d01d101817702000412010c01e40174710200040601747002000454011024010a019201104a010e7a010c01c8010966019c018603000801940102a402000832010a1e010e018e010c018201051001a301a303000c2801028b019f008206000c5601071001c60190030004100108120101ba018d0400041e01083001061401040e01050c01a801870300080c01019f0184008206000a140108060106040103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block107 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 27 511 0x602010a280104f901af008206000c01ef0107100190019d03000c02f00102b80199008206000801c7010559019400820306029f019600820b000404010e680106019001ac0100045101052a019b0201000005001c01de01092d01d80191008205001001c601028902000508010288040204000c01e00101ad0193008206000a01010b01a501f4018f008203060700072701ef0100062701ee040203000601a1010b01ad01e3040103000901d601d30100061b01d20100091b01cb010008250101bf02000601a801be04020300070a01a101000901bf019b0401000005000e53011001af010c02dd010b4701ae018000820500073b01a57e00820400040e0108018e010e02cb01074a019779020005160194780082040008580107070103060190770082018f09000613018e01000a1301018b020300050e018a04020005018401070a018304010300061601018102000801cd010c01dd010c25010c019e017702010300040e010306706e008206000c0198016d6a0082730204f1c7dc889a91a50683d0fc9894ed019ac8daca9335a6d2ab24e3b304ff630908030229000c7f010c71016d021c95d6f9daf8b72ef5d393c79f688ea5a68735ecf88b02b1b327130108030221000609016b0202000b1f016c6902000623010a0d016b040103000a18010414016867008203060600060c010a08010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block108 : CB (⟨[⟨3,6,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨71,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 33 448 0x30602ae01af060004120106e40200046f01056501dd019600820500061b0106a304010400050701b9010006018d01b8010006018d010501a201ad01000b0c01fd0100060c01051801b5040200070490010703d201b9040103000601ae010501a00183040103000501a901e801b6030004340101e601b5008206002201f301050f019801b40082030605e70900060801e60402000607018b01000601de018a040203000f029c018f01000d029c01e50100062701e401000a029c010701d701a301000502b101b101000602b101b001000902b101fd01000602b101fc0100080187010502a301d10401000001c70207f7b6b1c0a7d2d70cdaa9a2dce2f11de9ac82edbf0cbc99d7d90b828abd029cc711fb0b08032e000545010624013802810105af020005080105ae02000465010602010601a401019f0082030602a101b100820c001401b0010d1201dd040103000e3c01049f040104000b1501c70100061501c601000c150103a70200062701a604020300054001800100043c01050d01f3040100000297070005080102960200091101eb010005080101ea04020400041001030601c5040004060101bd020104000a2001181a0103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block109 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],97,3⟩ : Box) :=
  MK (.cons z8Block106 (.cons z8Block107 (.cons z8Block108 (.nil)))) 24 363 0x30602000b04c401c901c503000a03ac01058602d504000a2a0116019a0107048c018e018703000a160102027279040004080103aa01e504000e02c6011048010901aa018201c003000856011201ae010e06011201f6010a08010f01de01027b7603000420011202c201061e01029d01ac040004120104bd01af008206000501cc01c80190030008028a01049e01ae0400041801112801bd019c0300042801028201ab04000e28010f01a601850182030005018001fc01a9030006019e0110019a011006010a0c010d5801cc01a9008205000c7a0107100180019803000c018801028801950400087801053e01cc01920300057701f50192008205000e019801060201055201a1018e008205000801010b2001d5018b008205000870010856010b30019e7d00820400072501967b0200062c01063801018b7703000516018876008204000a200101850200050701018474008205000a14010a0c010406010a040103060200150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block110 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 20 551 0x40101055301e0e1040498e70201080004470198e2040304000411010a01c70117c90200052d0117c8040be70500052d010be4040404000c04ab0107d902000a04b80104870200051d010486040287050006730183040403000901ea01d701000601ea01d60409c8a9e2e4c5c15d89f4e5fae709b4e3c5a3b71798b1b3b3329fe1c339d0e52cf76103010a0328000418016b04040300050701990100051b0111980408cf0500051b0108cc040404000601920105db020005290105da0402ef02010700044901ed0404030004170104040104190109019301e30100061501e20100082a010501bd01a90100060801a80100082a01052e01e90100061501e80100072e0180010004130102f90200061901f8040203000e01dc0102c5020005080102c402000613010501db01fb0100061101fa04020300077c019501000625019404020300061201095901cb0100065901055701b30100065701b2010004570164e8cd81adf6a549edb683ba9f4b91ebcefb1983ed9d02cdeb0d9b131c00065401085601125201051101a901000801a20101930200064e01920100044e010585a5b1c0a3db02a3a0bca9b1018fa7e0e511f79b1981750b01081b00040601065901030602000e01010c4901018502000555010184020004540107e593b1b09dbdc306adbfe689cbd101d7e1c4a5db51ebc2cf1295dd38c701d50b03010a2400040801080e010a010104070175040103000811016b01000507016a0402000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block111 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 21 475 0x402010a03f80102026f6f04000a56010bfa01ce04000622010e01f6010a3c0105a301b0008206000b03ba01fd01a0030004160104b701ac008206000a01c401776e02000c01aa010a01b001074601f504010300053e01e801a80300046a011603990102e501a404000820010a0185010b3c01da01900300091801e7018d03000a3801766e00820400071801cc01880300051801c7018600820500081a010a080101c001850082030608001002fe010a02010306018279008207001301fa019378008201910600060d01900100040d01018d020300050a018c04020300081c0106019c010e7501086f01023c86d586eb85d927e5eaafb9eb219591f1ad0e9b84b305d8a70eff01d5130820000a01de0101810279ef828895f3830485d196d689ad07a599c7c2eb09caa4e89f04b8d1f1039b83018f0108030200007b2c000405017901000a4601091101857300820400081201053b018304010300040a010a0188017f01000441017b0100052d017a0100042d01770100043601105b01040f0101807100820500040d017f0202000409017e04020300063f017b040100007502010000730210f6b2c797d1e761afacf087c90383bc82808720c696bb139af724fb530b03010a03022f000801010a08010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block112 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 22 556 0x629010801c80124ef0200055b0124ee0412c30500055b0112b704040400083e0105018701f70419a2b4b29ea28503fbf0fa91b99701bd83e2f19b01abebb5e901a3c3c501c9ad04cd1303010a03012a00042501bb040303000801ad0102830203000501aa0182040183020106000604c301040100084e010de502000529010de40406f302010700041f01f204040300080194010819010503a201930100050801069202000827010801a4010583020006420107019401fb0100065601fa01000c1501049b0200050801049a0200043901043b010a4d01052901b701000e03b30102b9020008640101a90200063301a8040203000773018003060300093d01f3040103000621010d01b001d901000601b001d8040203000b3201cf040103000f4401cb01000612010b3201c30100060e01072401a5010006029f01064b011701fb019b0401000005b3e9e59d97eabd04abfcadf4a4e9029de6bdd1f103c3d1ada1028ccd99018a8f0481390d030a0000032f000556011001b00101950203000501af01940402000071bffaf7bcdf0792acb7edb90cf0b3a1ff0babafb306fdbb0ca9270d080000068bed92eedb951682cfa8a70ddfd38706b1d71f01063a0008280106c592f0a5edbd05abc4c7d0fb0e9e91a9ab04b786c307e5f903ad271303010a20000c34010ff68dd79ed2872de7acc0dff70ba9edaccd13cbf1a705eca30ac51f01081e00040a010a24010c0101081001018102000a0f01040701730401000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block113 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z8Block111 (.cons z8Block112 (.nil))) 25 501 0x1004cb01258f0412c90500051d0112c70403000006000701af01d301000601af01d20401ad0400067601a90100041b01050701ff0100054b0115fe040b810500055b010aff040404001003ed0107b1020008120108430108a5040104000677010a790105df020005080105de020006490109048c01b70401df02010600040e01db040303000b7001c7046502010003066304030b00041101042a01062c0102b90200061301b804020300084f01028102030005038c018001000702ab018001000438010f5401f901000612010b4201ed0100040e01091001c30100081001072401b5040103000601b201083a01136a01ab01000501cb01cea6b99d918301dbd0d498d9058a96d3018a8f01ab0d0b17000a6e0174aca8d5e6a6e51c82ffbfd3850b968eaeb1120004480101e3cd02df3903080800060101164e0109610199010004610106c3b18cfcddf1029ac88bf9c70399f2f48b02ce8be702b7d902df0301081e000a52010c01e8011001c001019302030005100192040203000c3101018102000411010c73015f040103000404010e1a010a12010a4e01084201083c01071401c701be030004140107d701d700820600060e01029801af00820600084a0106d901d604000418010c260104220101e601ac0082030604bd01d100820e000801010a0c01060a01100601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block114 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],83,3⟩ : Box) :=
  MK (.cons z8Block102 (.cons z8Block103 (.cons z8Block109 (.cons z8Block110 (.cons z8Block113 (.nil)))))) 29 591 0x404010e1a0112120110018a010901b4018701a403000801f401069501c50400041a01132c01d601a60300042c01038801c0008206001602f60108420101ab01940400044a0102fe01bf008206001001011002a6010e60010e05cd010baf01be04000618010e01a20102a901a9040004100109059b01b601a5008205000a7c01087a0167670200061a010c038c010501e001b6019a03000a65010c019801070c01cb018800820500071401c301850300061a010b2601a7010005070101a67e0300061f010c5201061c0105018a01827202000c3501790202000b6c010a1001786e00820400081c01050295016c008203000a56010a01a10118039f0105180195010006100108580102bd0200061001096501d10401030012028401051501d70100061501d6040203000a02da0101c50200062101c401000a2101071d01ad040103000507019101000601de0190040203000631010501d0018301000602bb015ecd82a9aeec8d02f6d5ffc9e58309e296cab30ed99ccf05f5990ca50901081f000a02a2011674017f0100050f017e04020300065b01750100056d01740100046d0136cfc281c1969f03b883a19baff908c78fd3ad990ecbbce1d35fa1d92e850d03200007210112c8d3d8e6ebd766dccbacdfc341b6fda5ad64acf33991271301081b000a01a201164f016301000507016204020300042c0101d487d986d5f5d4cf02a7bf8c97dcd1df01dd988391819d20efe4c9cf189281cb27d10d0b082600082a011628010a0801182d010617016704010300040601060401080601030602001417015d02010300130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block115 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 24 600 0x704b5019704010300062b01042701061001051301e701000a350102a10203000503bc01a001000745018001000577010901b8010b03da01e30100064401073601c50100043601095301c90100061101c8040203000704a901c102020006038e01062501100396010f03c1010c048401090391018b0100060391018a01000803a4017f01000542017e01000442014f97aafbbbc2a96f88d89ee3f13fff87c6f905eef0e15eed07f9061b001c5c017101000502bf01700402000013a1db91cefbe1b113e78a8dfe99cf14a0d5abb4cd48e6d4d955ebe727b165032500075201064e012a5c010bdfd3a982b1a7c9018a92d2cfb7f74bb7ebbd26adef07c10d0301081c001010010a0194012403dd01072a01cb01a60300080a0169680082040006280102ce019c008206000c01e5010501bd01d9018a008205000801cf01051801c0018503000501d201bf0185008205000b1a01b9040103000406010601ce010d3801b304010300091301a90100061301a80402000902a00101a50200064301a404020300061a010969019b040100000189020109000a4b0116330101b3020300053801b20100046201060201045c0101840182008206000801010c4e010e01aa01018602000c0701018573008205000a018d01040a01786e00827705000507017604020300040e01030602000c6201750201000073020286f18d93e98c8705d6c1a1c9c6bd01b9bcdf8aef1da5c2af069aa90883270d082800042c016f02019ac99da2e8b9a1039b91cecdf79f03ebea80dd9d01e5bbe2a302f4e8a924ef03ad3913010a03022a000401010e0801030602001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block116 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],95,1⟩ : Box) :=
  MK (.nil) 17 498 0x4530104990203000504b801980100063a01054e018901000601a601880401c502010600041d01c404040300086801029f04010400077701f10100063701f00100043701060401008002000a02cb010b2701f504010300065501052f01df0100062f01de01000c01c201051d01c104610202050008028001090193019f01000611019e010008019301018f0200060182018e04020300065b0101c5e7d8c2ff96f901dae7e9e994b902b79eba96fd02d9c1d68301ada3ef69fb01d51309010a2600042f01074101cdadd1d4a39eb902f79d86fcc7d902f0dcea88c902b795cacf0196d0a90198b9028b0b082400087d011402a6010189020005080101880403000474010901ff017d040100004582d78c87e68140e7d8ada2df50fdd6cb876cffd7e565d6d1489b028b0323000701c30122b1d5cee7e2a748fdd6d3eff316ccfff08d04b0d79703e28302a91b000744010602011401ab0169020200042201680402000001d2b4ede1edb308aae0edf6a30784bfc1c77ca2e30d9b13061e00065d0120bcd5e3c9b38b37f9f5f0a88f02bab886b301dae19715d10b091a0004200111cd9bfb84ebcf30e68b8cb7c315c599cf8101cce4c90382fd04ff211c00041b0101c2939ec1d8dd2a98cdf4d12cd185992babf327d15d0d01081900061401080a0104010007080103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block117 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 19 562 0xa01a70104bd0200053b0104bc0402a502010700063e0104010006018401073e01a90100043e010b040180010008220102b30200060d01b20100040d01029f0203000510019e040203000c058d01028f02000628010b4e01e5047f02010003067204030b000b0e01b50100060e01072a01a10100080383011c02d2010513019904010300083601018b02000503e101018a040200000182d2ca8d8ab9e101ac92f4f485d701d5b5b7f49b3f9598a90fc687048121010827001e02af0171010005028201fc9780a4b6a304d4b48d8fff03fc8fa2e501e1c2bf01a1d301ab1b031c0007230102f7b1939dcceb01a5f0a791ad04e4b2d59104f5c3b16ef10481091b000802b00167a9b0b2cfdd018ae486d9cb4cfef6f749e3cb1bcb0916000701a80145d1d58c81f6fd78a2b1d485fd4d9aaadad70db19be902bccf01d50600003b80a0cf8094eb61d3e587f5c501f2ac92f0bd04bcace35cdd270d093a0005280131dafe939fddf1059c96c1c6eaf509ecd9a2e2e306fbee97f501d1839701a4df02eb1303010a2600040a010a26010c37011a2d0165040103000677010406011801c001085b01790401000028d7aaea9ed7b302e7f69be684df04bfbff199dd038aa597af74d5ed08bb0d030800001eb6d881dabe8542cfc790859778e5ead0d102afba9cb368f5c508bb214500064901060a01164b016d0202000427016c0402000004868fe1a7f79534b4b3a7b8a737faa198990edcaed311bec509851b01082300040a01100801030602001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block118 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 23 514 0x30601e5019700820800065801028c01930400060282010505a70171008203000602011601aa0113019e01e9018d0300051801e2018c008205000b01ab01da018b0082030601d9018a00820d00050a01d30100090a01cb0100090a01bd0100090a01b7010009018801ad010014019201180490010e01820111018001a5040103000a6001018d7e008205001302d701a17d008203060600070a019d0100090a019904010300083a010401020008019701140388010602010477010801010901d80191770082000001910800046401018d021acbfca6cfe89b01a9e0cbd5f1cd0da7dcbbe50b8cc6b90dfce94fd502b50b09010a03018b02032a000501fa010184a888d4a389e902b9f2ee94bce702a3bce786c12a83fda921f29b0ff1270d0b010a032400076901051f018301000a0b017d0202000b6c010735018f01000635018e0100043501049e92acc2debdcd09c1b8f5f8d6b502e880ddfdef01c79791ff02f4dd04cd1b0121000867018b01000667018a0100067401042801070a01830100040a01051a01810401000005001072010531018b750082478e869ba4d1a101a7c683bdc1cd2a9cc5ac9b09c6edc501ef8b04813903082300063a0101890200060d01880100040d01018502000508010184040204000828017f0100050b017e0100040b017d0202000413017c040203000801010a08010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block119 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 47 365 0x76b01a7028203000a20010c18010703a301aa01f703000416010a65010501a401a701c203000502b401f70100062f01050701fd0100066801fc01000c6801058702000d02fb018601e603000f028501ee01e6008205001601c30174cd020005170174cc043ab505000501ed013aa604040000088508000508010884020008210105028301df0100043601071701f30100061701f2040203000c0280010293020300050c019201000423010701dd01870100040a01050d01f501000501f301e70100067a01e601000601f3014001ef010f1c01f101b00082030606ea01df00820d000c01c3010408018301000679019c82044e9705000516014e81040404000855011581040ad102010003060ac004030e0006018e01068f02000821010481020005080104800200043d010a140102cd0200041401080201070c01fd04010300040401050d01f30401000001e502080004400101e4040204002801011414010e01010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block120 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 21 478 0x50701d701000529010bd60405ef02010700043e01eb0404000005000601d701089b0200083201000007a30400050f0107a20402040004130106d30200062501d201000e02950105d9040104000a15010601000601820106010005018201046b010a01840104d5020005080104d402000b018801830100065c0182041eb2cff6a7d19d02aba3d7efadd10480928cd591078bcfc6c90294b1e70192a1470b03010a03012900040e01c1040403000b4801bb0100094801800100061901029d0200050801029c040204000a2f010d02c201f90100064d01f8040203000b5d01ed0100061c010301000501d8010f01a701e701000612010b019501dd010008210101b902000601f501b801000601f501097401b104010300040601076601ab010004660106f4bec2dfe48ad902fdc2f9e1e6b30497bca992ef2ea0c7c901e18902d51b1f000827015bd4f985dfc7d701f8a496c6febb01a6e79ef1eb62e7e58f24fc8d2cf702d501082100146801057101a3040100000f94a8e0bcf4955d94b2ae92911eeb9ab4b171c8ab02df091d0007290108270143addfb0d3bfdb3bf9ab9ee8d503c0b69a9b03d19fe72e810297061b00080801041d01120101041301018d0200050801018c02000a11017d01000507017c040200000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block121 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z8Block118 (.cons z8Block119 (.cons z8Block120 (.nil)))) 42 445 0xc74010e01000604a2010ef20419f985f0e382ed01effdded6c2df7bd3d885b901c58de39318fa850ca5018f0908032500041a0107b90404000006000b019201b104019d0201000306019804030d000608010d3001ce02f9008205001208010e0491010c01d8010c18010bb901dc04000424010c018c01084d010801a40107ec01ba00820600041a010702ca018a01a40300041501069e01b6008206000404010528018374008204000a75010501ad019f01000602c501061f0101f1020006029901f0040203000902b001c10202000702a40112010107028201d701000474011c01010637010933019701af008205001801ff0105ab020005080105aa02000615010601ab0102a10200066a01a0010004390105019a01f701b1008205001801b701051a018a01ad008204930700050d010492040300040501e30100061701e20100041701050d019b010005480181020200054301800100040d0102d7020300050a01d601000824010281020004240101f30200060d01f20100040d0101e10200061d01e00100041d01051301db040100000500040201030601b302050004340101b2040204002601010e0a0108060106040103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block122 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z8Block121 (.nil)) 25 665 0xa1e0105068f01830402cb04000603f201c1040303000c02e40108fb0200051b0108fa0404c102010700043101bd0100041b010504a9019501000667019404018b04000602c9018a01000a03f3010b039601ab040103000803dd010904cd01b10100060e0107029b018f040103000602c201072301ff01000c01cd0102e502000603c201e40100062e010703c8018d0100064b010502c901f30100060d01f20100040d0101ed0200061301ec0100087a010b02a9011003810108039b010d02fd01c3010012039f010677010a500117048c01b901000601c201b801000423010b02ce019d040103000a0187016f01000516016e0402030004010109028701a901000601cd01a80401df02010600047e01d404040300063f010a029601119502000508011194040204000802d90116fd040bbf05000522010bbe0200042201087b010a01a1010aa30405930500051a0105910200041a010a01b70104d50402b302010700046901aa040303000701d601e301000601c501e20409dcc18c84adeb21859096e2d101f0fdd2fcd3069ed8b99711c8a0d105b1bd01ed0d03010a03010003067104042f00071901800100073a018101000608018001000a130102af020300051401076d010c02830102950200040e01091001dd0100081001071201cb040103000a1e01052901bf04010300040c01040a01087d01030602000d018501af0100061101ae01000801850101a90200067401a801000474010bbce3f28bc3cb13a6e3eab7e505d19093bd03d2a4f702dbe504ff2703081e00040401042b0105d4b0a8ac96e68b17b4ebf6e5f18d0dfa87ac8ba108c2d5cdfb01a9d8ef79ab210b082300084201120101051301a10100061301a001000a1301018d0200050801018c04020400040a01080d0103066504010500090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block123 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 24 421 0x30606e301b60600080a01716c00820400073e018b01a9008205000c02a6010501f401f2019503000412010b02b501f0018f03000501e201ef018e008205000606011302b501e50100062401060281010d3001db04010300071601cb04010300080188010b1001c5040103000d01eb01b904010000019f020693eaf6d9d7aca70e98c7f2e6ffb5088ee4c6cfc902ddcbfdb36f84e1198b1b28000a01e8010e5701163f016767008201db0600066f01da0100086f01066b010199018b040005310197018a008205000801010e55010c01a5010a07019b7b0200040701019a7a008205000a018801050c01897500820187020700051a0186040203000801ab010e560101850202af95dcde878edd0dbec6f1bd82c51ddcaeb6918944b1c085c502c6facf018cef04cd03080329000b018001018302000a10017d01000405017b0100046f010c6d010c65016f02088299aac2cfe2c71bf0b6f7b1f1cb0deb8184adfd05e9f7d0c304e4a687078cb907ff2709010a036d02032d00040601062a010813016d01000507016c040203000415010613016b020103000a0c01030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block124 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 17 605 0x3060200042f010801f00104b902000b01e2019b0202000501b5019a0401d302010600042401cd04040300062401000002a9040005080102a80200087e0101f70200062501f60100042501060401008002000477010d01fa01fd0100064801fc0100044801398fec95efeabf9729fab4cde1c8812ec9c7feb9b5629ec0951ddbb50a871f01082100060801092501ef01000625010501b201e501000601b201e401000601b2010b2201c5040103000c03ec010c7101070e01a104010300065b01052e0191040100000bcda992dfaab4bb16f3dde8c6efd50af9fcdcdbf50da6a1edc103b8b1f758d502eb21082900054201dab3c282928dff03e3af838bf3d102e2b283f28503f5acdac938ca8f61c302eb1b080000240016018801018b0200050801018a04020400080291017f0202000428017e0402000058d2e3d082c8fb04adb5b2feb1f52eb0a0a78f1993cfab059fa109991303230007270139d5efb595df9776bda2c3f7a901f296d0e3df01bbc094e50187ffdb40f3031f000601b8010601c0011201eb010c01a001690401000052dbcedeb2b5b30bdbcf979e8303c5f3dcf7029a94970197ed390b2000046e014d909aea89b9d5038dc1b6bde6ed04d4f298aa810896cdbdf90ae58b990abb8709b90b09010a000037dea3d8c7deab01d490d7e28acf01889dcf8db123e2cbcd10ddd301ab210308000031c3a0ebcc90d104fcb287a69fed0790fdafcea7019cc198e10180ae9151c763010800006e00063f010a2f011fc3d495e2bdc1bf3fb68687cac6950fa9b899bcc70481f7e0ff03fc99ef4fd5060000042400070c0104020103060200230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block125 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 426 0xa01fc0105910200051d0105900402cb0201070006340104010008340102bf0200062101be01000421010b0401800100041701051501c90100061501c801000c03e30102a1020005080102a0040204000f3d01f1047f02010003067804030b00050701bd0100065701bc0100065701071801a7040103000c028a01094101a301000641010801f0011a038301019f0203000510019e040203000c02d801018f0401040008029d011201b1017f0100050d017e0100040d0100007503000501ac01740402000001fba59fa7f9d11bf5f5a0f18901adc9f5d29510c1b4f30cc2bf0aeb090108240006210101949a87b9b7cf5d9b809daf01aaa8a68f02b6aaeb04c7b702eb1a000745011b8e94f2b8e2dd07ebd4a9fee701959ac1a923a9a104cd1306000016eebef4fcbea309c3c78086df0284f7eaa302beb6c3018cef02a9270b3800076c011c019901690100050701680100086201106e017d01000543017c01000443011af9fbdef782a767a996e6f59d0194fde28eff019289c1cf18e4db02a90d03082000040a01041f011029016f01000507016e04020300040a01100801030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block126 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 19 618 0xa05c8010aed02000501c8010aec0405bd020100030605b604040e0004080109048901ab0100041e010b040180030603000b3401bd01000434013bd1f497b9cc92a54da5a9b189a18d12cbdcc8d2e907adbfd1a93dacdb079b1b0121000505ba0109029e01950100061001091201f70100045a010c04c70102ab041c85dbdb86ddb703c4b2ccbd89fb1196bea5b2874bc88bb88319efc9d3018981490908030128000408019504030300050701df0100062701de0100062701073f01c10100063f010b4f01bd0100064f01bc040203000803c2011203d601091001b501000a018c01051901a1040103000f01a6018d01000611018c04020300063c010181020006740180010004740115aebf95fca9a69b46e3c0ddfbd1a901c1abf8aae18d0180e5ebb38706d8a9f702a6d702970d0b270008019301080199011601a7017b01000613010c01940171040103000507019301000621019204020300165801018b02000502de01018a0402000012c2b795aed6c6935fcafa98e3a1bd2bed95d3b2cb02ada3ea9501acf2af03fffd06c50d03010a2d000608010c01a6010c01b0011a01a601790401000059d2b1f0ea9fc76ec9ddd8fddf19be97c6b30d8cf98b08d18d22d165210004200101cda886f1f3abaf0be2c99a82bd06c9a2fca5039791b901e5eb75210b081e000833012c96ebeff9c8c102b28d9180828d01d8aba9c1db168fd3a32c98936ef101db1b082100083d01081201062d011851010c37016504010000050004020103063b84a9fca1cfeb01b0b7aee1d9d7018790f6d2db399dcdcb2a8ac91e956309082200080101041c01100101060f015d02000003065c04020900050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block127 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 28 553 0x30601f70400040c0107018501f2019f008205000823016968020004070101867500820500100201090e01a7010006028b010772019b01000428011e0101051e01b201980082050004640102960197008206000a0185010515019c019600820306029801950082028f0f00060d010504f70102810200051701028002000901e701eb01000501d001e30100060d01e20100040d0101d30200061301d201000413010743019d0100060197019c01001201c9011c04b4010d3201910201000005000c01af011101a501c7040103000c018501018e0186008206001702fc01c10185008201bd0700061901bc040203000902e301b5010005029b01ab0100061901aa01000902ae01a50100065a010f02fb011802f701060201082b010d1101ab7f008204000d01aa01a9040200092001090c01a30100040c010773019b02010300047201070195019702369bddddcf9a8101ffb29ab5aaf921a9b1e29503bdb506fb0b06030195020321000501c601110182010de9b7cbb0deb68108dc8ffce084df0c99bad8ed8f05def6e5b301cfccc90486b503ad390b010a270007019601a70100061d01a6010008018501072a01a1010005680199010006130198040200050b010566019501000634019401000934018d0100043401145a01050c01a37d0082019f06000621019e04020300070a01990100040a01050d019104010000018f07000611018e010008110101890203000418010188040204000c01010a08010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block128 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 42 395 0x30602001028010b8201f7040004280110029a010a4101064e0108aa01ce04000410010901a401a001ab030004150106e001c8008206000903b601997d0082030606000a5b010775019701000608019601000601cd010701dd01bf010008018a0101ff0201000001f10216e89793cffacdb10f8fd7a99280a3348e98cccd02d4d98102cff513030108032900050187012402e5010701ee019501c2008205002202d7010e8d040104000635010731018601c0008205001802ad0111e9020005080111e802000a01d801073a01990100060c01050801cb04010300056b01c001c2008205001c01da0105019401cd01be0082098d0700051701098c020008170107b9020004170105c7020005170105c60200041701050d01054501048f0200051701048e0200091701dd0100051701c30100061701c20100041701050d01a30100041701029b0200052301029a0200042301050c01f904010300040401050d01e50401000001db070005080101da040200000600060201030602003201010e0a010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block129 : CB (⟨[⟨3,6,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],113,2⟩ : Box) :=
  MK (.nil) 52 327 0x52c01ff0294008205000a34010701b201a801ca0082030607a202850b000802b7010859010ee102000c02bd01075c01f90285008205001401e1011001d3010611010ccd02000508010ccc040204000a02860105b70200043d0104d70203000501f901d601000f028601ff0100060801fe01000702a901e90100061701e80402030007018501c7010005028301af01000601e001ae01000b01e001a3010006018e015e028401077e018501b70082030616c001fb008200000f00085c011f990200085c010ffd02000814010a01c20108b90401040004060106300104bd020004300103fb0200060801fa010008490106450102d70200062301d60100062301050a01c50100040a01050d01a90401000002950700060801940402000607018d0100050801028c040200000600040201030602004601010c0c010601010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block130 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],103,1⟩ : Box) :=
  MK (.nil) 21 562 0x601bd0134990200051d013498041a8f0500052c011a8c02000a6f0116010006038f0116d0040300060701fd010005250121fc0411830500055d0110fe040404000601eb010a03bb010c8302000553010c820459ec89b3989a9501a68581f685d501c3b49edac97bcbaf912a9ced159d0d0308032400041a010681040404000c490104ff0402cb02010700043f01bf040303000701ea01e901000601ea01e8047f02010003067404040b00040e010473010b02b501910100061001094101d901000641012afccbdfd4e18dc526aae4af9580df2280d7add5eb0494f5eaf101e3fed501e5eb03ad1309010a27000c0101070e01cd01000801a301054701b9010007019501800306030613a0b5dce4ac8eb308d3a69fbffeb502afb7c8b4ff029ad5e7e95280bb19b15d010827000a0101071501af0100061501ae040203000a4e01029f0200050801029e0200091e01e30100060d01e20100040d0101d90200061101d8010009018101d10100067001d004020300071001cb01000610010901c501c301000601c50145a7eeaebec5ef44d1d081e0b924b3d1e4f344f599018cef03ad0d01081d000a01860106020116780105018201b30100061101b201000801820101ad0200067101ac01000471011daafabdaac28920aec1b0fce148e594cbfb06fff3c502b7d9470301081d00061d0105fffd9e8780eb56f3f8fcad05aee4c503fffd07b5271600050401041601120101051301a304010300081301018f0200050801018e040200000306000000000c00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block131 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z8Block127 (.cons z8Block128 (.cons z8Block129 (.cons z8Block130 (.nil))))) 25 602 0xa1f010ee302000604d401e20407b30400051a0107b1040404000d068c01810401c102010600060580010301000801ab010a8b04058702010700041001850403030006430107029f01a5040103000601b501000004f704000602e801f601000c01e5010502d601b10100040e01091001f301000802d801074201c304010300091301b90100061301b80100084e010c01ef010201000804eb010c1a01051f018704010300120581010b029f010902cd01f50100064301f401000743018001000603ed010f02f201ed01000612010b02e001e30401000005000701e001bd01000601e001bc01000c01e0017d0100054c017c04020300101e0105ef0402fb02010700042f01f7040303001002d2010c850406850500051b01068204030400075801a70100065801a604019504000602b701930404030007190180010006150104fb020005080104fa02000635010902d101b7040103000825010901f001830401000005000513019f01000613019e01000a1301028102000508010280040204000601e701051901ef0100061901ee01000a018201076901d50100061101d4010008690101cd0200065801cc01000658010ea2e7fef38dc0c575c1e9bcc6bde568a9f3f89b87029b8b90d1048a9ef30980830aeb630d030a27000c3d01092501c701000c250101c1020300051001c004020300091001042f01a304010300061501080b0171040103000a3f01074d01bd0401df020100030601de04030d000421016701000507016604020300061801052c010202da03880500202a01040201030602f8028d008208001c080108060106040103060200110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block132 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],123,1⟩ : Box) :=
  MK (.nil) 17 521 0xa01f40142ab020005190142aa04219d05000501d301219504040400050701b5010005080107b4020006019501072401bf01000424010f04018001000a01aa01056301e101000473015be2e7ffb3bcc89713849cb793fc9904ceab81b9ff01bf99b58d4ac5f305c70d20000628012fafeab6b4e890c548acc58bb7be91019ee39fc7c0eb0398d7afbb04d9fead12a7270323000d01ae0104990200050801049802000a01b201052701e501000601b201072b01ed0100062b01ec0401bf02010600043201b6040403000a0193010d0295018101000508010280020008620101db0200060d01da0100040d0101d50200064401d40402030006540104d8cdb79c9d8fe31291c399d681f306cfc696fac905afc0cc9d03aed28f36f55d0108230010330101cd020300051001cc04020300040801092801b301000428010402010e0184011101d8019901000601d8010701ca018b040100001fc7d999c5e0b4990ce2cdf3f993ff03a981feba9701f3b8dd8d36a19b489b2400055e0118d2a4aadee5ca8901abd6bfabf3f5ed0183f8c394f3a93fc8bfeb8b0bf181f903ddad5d0125001760010282fbe283f8e6c903ca8d8e9dd2a35ed7b39ce94192e4d107afd70ed90d03080000018fa4f6e6e2c1d6eb01ffcbd6f9e9e3d7018ff1aed0e79532c7d5dddf13aab68101a9b101db0b084a000a10010c010104080101850401000003060800070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block133 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons z8Block132 (.nil)) 19 466 0x7b01000507017a040200060701a10100062d01a004020300060290010e4e010f019b019701000646019601000446010c9585bcc7c2da930800070385010df4a7939fa90aab89d28d01d3b6d301bf8503a10915000902c0010d55018b01000655018a01000455017dfd82f9e2f5f705c1b6b6f08a8306f6e6b2efa704f6ddb48102e3f8af02a4c902df22000c0396011a02b801018302000566010182020004650140a3ac81ef95e32af795a7cfa7518efde7ab659f85b90ea7a30efd1b1c000462013783fe818298ff018fa782cffc8d02a9d9d9e4b701dfd1d9219b6d0d0903010a20000a019e011001d1016d0202000442016c0402000002c9a992ef85b50baed687af9320c1cceda774c3c90aeb47031e00041e0105f5fe9e99fefb0dc997a586f3039fc9c8a702c6edc73fd7490d1a000a01c70153cdbb86d0d7970692e4c4defe950ab5e39bcfdd13b78e8fab1adf8fa712f5d101db03230005019b010408010406010c3b01063501030620bfe9d39a91cba12cc8ebfea1f89747c9a3e497810bc1b3aef307fc97f117cf9d38bb210b010a2900040801082401200101042801610401000031c2ffe7c0fb8701e0e8d592cc8b0183b39ebd911790f9f1068ffb630b01080000030628000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block134 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],79,2⟩ : Box) :=
  MK (.cons z8Block123 (.cons z8Block124 (.cons z8Block125 (.cons z8Block126 (.cons z8Block131 (.cons z8Block133 (.nil))))))) 28 535 0xd04ee01f50401fb0400067401fa01000a74012dbf0416e50500055e0116df040304000c21010bc1020008210108f9020005080108f802000802860106230107f902000c02c60106d1020005080106d0040204000b3c01dd0401ef020100030601ee04030d000c01fd01090c01c70100040c01070e01b3040103000b03be019101000501e7018102020005029e01800100062a010901ca01e50401000002c10700060d01c00100040d0102bf0200064f01be040203000a0194017c9791faa8d6eb0288cddc80c69301a1e2bae9973e92cef124cfd51cab0b010820001a03a00102af0200061101ae010008018601029f0203000550019e01000775018013a2b7c0a9dcd0df01c3e1e996dc8bc702dfe4bcda96b702a8f38b949d27d889cf3ba0cb2d87470829000a01eb010a18010b12019501000412010c01d101028704010400040b01051501d50100061501d4040203000a01b6010187020300040a010186040204000616010c0191010a0189016f040100002fdb9bdca9f1ff32d1d7f6a995259e83f3d720f899e309f3e742dd390308000037b6fcadb3f9a933b5c1f3d1d327fb92bb8317c6a9b50c8dc503ad0301084300083001109c86bbd895b70cd3e6c59ab312e68effa52395f9891ed7df02b50d01081e00040a01080e01083f01080a01143b016502010300040101061601726b0200040a01040c016d6900820400040e01040801686700820000030608001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z8Block135 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],69,4⟩ : Box) :=
  MK (.cons z8Block101 (.cons z8Block114 (.cons z8Block115 (.cons z8Block116 (.cons z8Block117 (.cons z8Block122 (.cons z8Block134 (.nil)))))))) 26 96 0x5f03000507015e0402000510010a5e016f020200042a016e040200001cc0aef0b0d8ff6ab1cea293e942e792bff92285858f41978740f301f70d03010a26000610010e16010408010c0601061601141901030663040105001f0101000100 (by decide +kernel)

theorem target_z8_closed : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨31,1,false⟩],69,4⟩ : Box) := z8Block135


end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  change rawFangClosedBelow [(3, 3, false), (11, 1, false), (13, 1, false), (19, 1, false), (31, 1, false)] 69 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp target_z8_closed
