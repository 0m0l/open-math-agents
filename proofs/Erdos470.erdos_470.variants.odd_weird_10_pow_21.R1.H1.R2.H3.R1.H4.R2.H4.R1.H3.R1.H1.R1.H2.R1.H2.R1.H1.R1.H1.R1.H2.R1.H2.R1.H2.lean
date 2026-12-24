import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
lemma zb25Block0 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨89,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 21 290 0x413010419017b01000507017a040203000801ad0100800200100298016f020200050482010801b9010bbad9b890eef5d10ef2ec80d2b8c112b7affdf3ef13b390cda1028ea7b932cf01cf01230007250107b7bde2caeba89b01e4ded4f9adcf34dbe2d7bb12819b9706bdcf450b03081f00080e010a0c010c64011a60016502010300106701163301670100050701660402000005000c44010a02bc0125018101800100040601081d01122b0167040103000601b1011c5e011201b3012201011008010c1e01180183010835010186730300040a01041801776e0200040601756d02000418010a3001040201043401686702000a14010818016d6900820400081a010c28016e6a0082030603060800061a01100101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block1 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 19 469 0x81c010e03970101870403000703bc01105601790100050701780100103b017d01000507017c040203000e059d017501000c01d0016d01000507016c040203000601a401081b011101b3010c039a016f0100050385016e0402000002d4bd86e486efd513a3a3cdb9cabf37f9ffb0dff506b4e7be9d7389cd69eb04ed1f270007250101c1e4d49e93cded13d29dfeaee90bd6e4cff503eacacf0788d52cdf5d03081f000404012202c3010601be011015017101000602d3010e02a4016f040100000cb0c8b79aebe7b3269ef1cfc193d933c8f9a6dccf14e5e8b1a90ba183c711e5972cdf2103012b000701970107e888c3b096bd8319c6c083d9aaad0399faee90ad309a8bdd0becb15706000020000801d2010c01ce010a5d012002be01650202000601ae01800186d6bcc4accdcb9f018a808b8bebd1bd01e892bfcfb49313ed9c9a930edadcb708c18b0c832113030a2b000804011633016701000507016604020300060c010c2a012601b6010608010402010306020010700167040103000e5501109fc0c2acfb83a103d9a8f7e0f0bd168e8e930ce4815301060000118281af88e5c8d916c1a3b8d8f6811297e1bdbc9f0484aad6bb17cab106c91f09083d00040101141e01120a01030602002d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block2 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 17 596 0x801b2010e04c70177040103000a01a3016f01000507016e04020300055901800100141901710402000704b3011003b0016f0401000003e4d09bb8cc8a890d8591d48092fd1e85bab7da9f17bbc0969559f2b70184a10626000702c201b1eeaff0b18cf909a3dce5a1f0fb03d2e4dde0d11484d1b71286a11bb5791b1f000901a7010602bf011c048a016501000507016404020005018e0110e2b4afcde2fc9712939a8cd2b5950cd7adcdd78967e5a9db0add9907ff211f00082a0106a7a488ea83e3cd0ca0fc93fef7990ddbe7bd93e101c39db5b3018e969b45b101ab1d230007250101928eefe2e2999d0182dab8bbbafd38aab6c0b50193b7bd678502c71c000501f8011601a0016701000502f501660402000012db858099c5f2d94791f288aeb7af0ef9ffa6abbd05f4aaffc901e7a5db01c4bd5d0328000753010c97b0a6b6b7a7b101ada1e7e9cda0e903d4b3b8c4a3af11b0d8ea8d0af2df956c9b791f03010a2700062601029390e19ee6bbf5019781bacbf5e732aacae29309de978b07b8c302eb1f13080000220020019101650401000001b7dfcdc2f2b95bc7e883d933c3cedf1295dd06a11a000834011098f8c083d2db04ccc8c2a5b706d08aa308afef0fd10b0901081a00040e010a12010623011a67015d020103000a060103060200103e01087501670401000002a5a48edba0c4a77bbaa3a6b1e931c4dce7d717b191bf02afed08c17901082400084b011449015f020200042f015e040200000181b4d6f7a4c4ad03ead784daf3e3038fdffb88ab02ebdc92d51af8871da7590308270006080103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block3 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],83,3⟩ : Box) :=
  MK (.cons zb25Block0 (.cons zb25Block1 (.cons zb25Block2 (.nil)))) 23 435 0x30602000404010855010d28018704010300060e0106029a010e03d6010b01ef0183040103000a01840179010005070178040203000548018001000801a4017d01000507017c040203000801f2017b0202000427017a04020000049088bce7aef5af02e7dfcfe6dee550e9b2aff3049ccbb53787630301220007290101f5fa85b583d6c109a3dce5a1f0fb068289ba85f7039ddd80c90392eded2bd521130823000e02ce010b02f601040102000c0601071801967902000518019378020006330109220184010005220101827203000406017101000527010e01d50101867303000c2601041c01726b008204000816010e01d6010a3001062a010e01a0017901000506017801000501ac01746c008204000a10010804010801c0016867020006018e010c62010c019601690222d3f2adb1f9deb301c8e6d081de80cb02bfabdfcdd6f101e0e4fe81cb06b0c2d901b1b302eb450803022c00122001043401146c01125a01776e0200040601756d02000624010814016c6802000414016a68008204000a30016d690200043001030602000622012246016f6b02000406016e6a00820400103a012a2c0103060200290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block4 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 17 411 0x84001084c0179040103000a03c401770100043f0173010005070172040203000a40016b01000507016a04020300052d01800100081d011021016d040103000a06010601e5010e75016b0401000001c0b3dfd1ac95cb65edd6a99e8110bfe79a890481bc8f04ace502eb13030824000802de0103060e8aabb685c4a0932089a2fbaab9b92f86fffca98101fb84a7d345edb7638102a9010825001e02e9010a01ef016f0202000430016e040200000bcbf29cc093f1c501e98181a6d1b3d70381a4b5e9f1c101b99394b2e501ba8cc3c30eff45012b000701af0107dfbabeb2bc868906dadeb5aeceb911d4d7d3fac7028abdf3018cd9791d000504010c01b101080401180185010998f0d4b2f0f08f49e68ecb80def32bbbdb99b2c32282bcb3bd0bb980d90287df04a70903012600050194010f4e01cbaa9df3e4b6db08e1f9f1af95c902c3d893d0b95debafa71295dd2c8b01ab03082100120601184e010436010834016ad9e694ddd98ed103add987aaa081d10adaa586f5e8a102ace5a8e4c730b3f0e10390ab08ed7921090a000003062e00210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block5 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],97,2⟩ : Box) :=
  MK (.cons zb25Block4 (.nil)) 22 531 0x81c010f039b019304010300062101041d010c02ac010901a401080193010815010187020006018b0186010006670109029f0183040100000ffee9f8ccbca4e127c7cbd0ddf1ef01d1c583c0fea51ef2a7c0871096b0cb09e4d505c901082b000601c0011008011001b0017f01000507017e040203000a02a901750202000503ed0104020200051e018001830204000602e801040202000a01870177040103000a018901750100047a0102feb485e1e0f7b11bc381e6b7dbe95bd5f28ee7c703efaeaabb55b0b501a1d305c922000829010283bde0daa7e2a902f3a1c2c8af8109a9aba198d30187ecb8a901c5afa725c76d0108000025000676012003dd016901000801f001071801a57e0200051801a17d02000411010b59018f770200040701018d7603000613010b01920192780200140192017f7102000812010806017a6f008204000a080109530181710082040006210179040103001001c4010e3c016e0100055a010701b8010e01f8010c6d0101827203001074010a66017104010300070d01040102000a14016f6a008204000615010a26016d04010300041f010e3301053d010c2601081e01746c008203060600126901085901064d016b02010300042e0169020ec3aaa1ffd1c58b1c9ac6e4d0b8ed10dfb0d0dec905ec81fc8702d0a2c90394e5791f03010a03022a000812016867008204000e2401061e0103060200120101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block6 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 20 633 0x649010705fb01890100061f0188040203001003da010505dc01810100050801018002000601e5010a2b01750100072b01800306030605000802eb011603b6017901000603b60110039f017704010000048ab080cad4eff11fb7d99acb90f379f788c88c933f94cfcfcd02f789cb19f521260009028e0184b9c1efd3bfa503c1a79a89fddd05958697d3eb6faa94f754b98901e7e301ab0b03010a240006420141a08fc18b9ab501998ecbccfaf102bc93d3d4cf02d4caee950bdc9b2397131f001404a7016b01000507016a01000c13017701000507017601000620010801bb016d040103000801aa01750100050701740402000501e80106019d016b0401000046cfea969dceb70281aac1fe82e913000502d30105f6a4e12c8b791f080008210119cec694e0cb951ec39dc7c0fb02cfcddedb03faf103b51d13011a000801c801b6f89bf9aacb04888dafa0ef02809aeab9258dd707ff210b1800060293010421014df3e2d2caf29d26cdfda99d9d269acca88f0fb3f1a302eda72117030800001f000c120118019b011e018d01610401000005000a66016f020200042d016e0402000003c5eb899487ebdf49c4cdc7fcc39332d7cf97c99141c4848efb078ba3ed03d0e11f132800076c0102af9da9c282c3eb03ededdc88f1b502acf2e3d1951fe6bb9b1d9ce329b55909200005019d01040201030602001a0101042101630401000002c8d3c5b4cdb70ad48a81b50c87fbfd039d8d210b03011c0005300108540102f88ef288abfef108a5fca3cafca908f38cd0d19105b8b6e6a1048d86e90287df791d08000003062800042401019084fceef699df0184afd4f6ce87178c8ae3e301e091a50185b902eb5903082000290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block7 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],97,1⟩ : Box) :=
  MK (.nil) 16 501 0x30602000501ed01890100061d018804020300132c01830100062c01820100062c01085e0177040103000e73010503ad0181010005080101800403000501c6010634017501000434016a848befc9d2db3182d2f2989515909cea8d04b3f0d9059e875d1a00052c01042a010c2e017101000611010a1d0169040103000404010412010e038701042b01790401000004f1dce3b8b6efbf04f6b7c5bea3af09a6c79196b5028be3e49f56c3fb1ab30925000802cc0101fdbec5d5fdcccf4faf9d8cb4914498c586ab0e98f9ad0a91c30783031d000e0189016d0100050189016c0402000005b09fede197bc8709d5cf83d3d9e302d4899fc0cb04edfc8ab371b9e70187c301fd03280008018701e8a28399a4d59f0581b7cde9cb890ab5ffc1c19b06e5c082b30790e1c305a28107c1032300075c015282a5d0a7f4cf0296dbcf94a8bd3a83de82b31ce4dafb09db211f01081d000c01a2016b020200042b016a0402000011fb99d999daa53cf7ed9f96cd62dddeafa3018598d79901dcc1eb02a98302a30b260007650103ce80a9cddc8b0fe0e085f1e9098988d4e109e586af11acc502eb211d081e0004450101c7d9aef5d4e0f501eedb9c9df3c50783e4d88102e7e4d70fa51f1b00051f0101a3e2c48897f4e709d6d4ad82d1068897e39b34beab529f01d10301080000030621001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block8 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box) :=
  MK (.cons zb25Block5 (.cons zb25Block6 (.cons zb25Block7 (.nil)))) 23 319 0xa1c010d7301c5040103001b03e801a70100115501af0100065501ae040203000e03cf010c01b0010d03a501a101000612010b03930191040103000f59019701000627019601000859010c02ea010b19018d01000619018c0100086d01095401810100061901800100116901990100063b019801000869010812010869010901ff019504010300080386010715018f01000615018e04020300420282012b028001061b01610100050701600402030008040110130157020103001c01d801061501041b0101ab0200064f01aa0100084f01044b01111c01930100085a010c5601073e018f04010300066d010519018301000619018204020300055801800100081501018702030005100186040203000610010637010183040100000600040201042b011a290175020200040901740402030004060103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block9 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 18 499 0xa0701967900820306018f7709000657010a02c00101830200086d017f02020011240101810203000567018001000833017d01000833010e3e017e7000820400050198010414017901000572017801000b0282010a690171020103000e01010c028401018473008225cac385afa0a6d127f989bec2d6fd31e6ebbef7c509e6b0eab1019185ed01bfdf01f303082a000a20017f01000453017d01000507017c01000821011201bf017b01000507017a0100060195010e76010501aa016b008200000500097d010c51016d01000535016c01000801b5010c1a01066a01770100040501750202000d1e017701000526017604020300061301730100124b01746c008273020600054101040100054801080f016f040103000c230108018b01030602000613017104010300040c010c2801726c02000601db01710100050b01700100040b016f020200040f016e040203000c4601064c0106070101010004250169020be3ba96c8d1ab1cf3d996dde711a9cebbc101a3adaf0287df670b030803022100146d010306716c00820600040401042b01696700823883bffda9a6b89d15f0dab8e79bb511d1b999f28d06e4b1aef502fabaf503b5450308270004340102a0aca993f2b2e305ca87acaff0d15ab5bcd19d1ccaa3cd0294c503b53909082000121a0103066867008203060800110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block10 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 19 719 0x5019101ed96f3fbdc8efc8705dbb8929882beb305b7cce6a9c781018cebc3d5cb0ddcc0cb02a983570326000501a7010513019901000613019801000a6101018b0200064e018a04020300061001071c01870401030014730105220181010006110112029c0180018703000508010186040204000801f8017b01000543017a01000443013dce9feac682a3fd0acdb0f4c7f9c101b5bdef9ee344b494e34df4bd4903010820000601a701120392017901000501a00178040200000597aaa9c6b69ee5069ebefea0ce9105c4d9dac88b018fe1f3d552e1eb6381570126000803b001f5acbefc8ed6db06adb5b2ede3f704feefa9a3ed05d9e080cb04fea4c301f99d4921000803860101b0e9869bd99ab70794db88f38e8902a9ee86c3b30386a8dce748cdaf05c91b01082200160297016b04010300080290017d01000528017c04020300080c010c20017701000a20016f020200040f016e040203000c01cf01750100040d010301000702bd016d0401000025bffe9c8da8dd0293b4f0e6fcb904abb9bd98af01f3a0809918cedd01ab172400086e011089aadb8cbe97298ccc909dab1aef96b4df14f1c1df169ac701db1b000923011db7d8f0c4cee912ffdfb0edd307bfd8f58d02d5f5f9659302a91f090800001f000c53010896e19db5a8f707a2a3d6c504dae2b302adc703b51f1301081900240296010a0c010433010801e0016f04010000059399a88c959a9b04a6998be99efd4eab93e1ff2780b0d10788d507bd4503240007270103b8c9becdac958f03a0a5c5edf0e703af99e09cdd1aadb1f506d1eb06a31f01082100061f0104c6f0e1b7ddd32a94eba6970bb0b0c90494990591010617001a7101650201000003e8caf9bfe596ab26cef8b9b1abff0188d1e0ea958348a987d6a133c3cedf17a4bd1a851d09010a2d00082c0102a0d3bad5fe858101a2cddb9bb0bb6dbedbb8d33ea8feff0185b90481090108200006080103060200210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block11 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 17 472 0x602d301075b019f01000637019e04020300080190010a55010d01e501930100060199010f01a7010802830101990200061301980100061301050183018b0100060183018a0402030006350107019c018701000450010183e2b2e7e6a8ef02b4c7d9a6f88901af9ae0bd9727d5d2bf0fcc9f02a90b010821000624011603a5010e4b017701000632011402fa0101870203000529018601000649010819017b0100061a010602c8010c01e8010183040104000406010601da0179040103000a01cb0175010005070174040203000a4b016d01000507016c040203000538018001000434017d0100053a017c040200043301eeeea5d48dfff120a4b29cbc91f723838ee5978309898da2d101a193eb43a55d010822000c69016f020200042f016e0402000005f5e3b5a082bcd10ee094a9c0dee149fe97dffd8f1be0a0c6c70198da9d01cadb4909032900082c0102f48fa198ffa69f05ed92eafb97bb078ec0fdf49111efef86d76ac0ad0198a302d51d092400045a01085e010650016d040100000bbc84ddf6f0a75c87879490ab5195d5afff52c1fbc70cf6b10de721090800002500042b0104f59c82acdcf51397daa4f19f5b8cc5de896ec5b7875ce4d147f702850903010a2100040801030603060400230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block12 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩],89,2⟩ : Box) :=
  MK (.cons zb25Block9 (.cons zb25Block10 (.cons zb25Block11 (.nil)))) 24 451 0x902cb01cf0100065901ce04020300100296010c0294010a04ed010604e701155e01a701000c5e010b02fe012902860110620118028f010f028b010601cd01630100050701620100060183010c0c011073012e01010c1c010d038101ad0100082d01042901053d01a70100063d01a60100043d010f520195040103000667010d01f9019b0100080296010f1301072b01990100062b019801000a4f010b028201910401030006260105240185010006110184010007110180019703000613019604020300084201018902000602a101880100045a010b0191018504010000179ebdfea5eef918ba83c5d58f05f4f8e2fd34a5e11bb57f1f010820000406011076011068017701000501c6017604020300040601093701c701860300051901c1018503000411010b018f01a87f0200050701a47d0200056a0180720200043701095401970402000501a7010825011001b301094a01ab7f02000414010e65016d6a0200040b01050d01920100052b01071e018c760200061e017501000417010c2c01050e0194780200042f01018b0200050801018a04020400142701061301040d017c70008203067902010900040e01030602000c1401120e01030602000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block13 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],107,1⟩ : Box) :=
  MK (.nil) 19 590 0x7018c0180000001cf0500062301ce040203000d018701b50100080187010d19010f028b01b10100063901b0010008029e010839011301ce01a701000627010f01d2010a6401071001ad0100061001092b019b0100062b01054401990100062f019804020300040101116c01910100066c01096e018501000615018401000d0296019f01000659019e01000659013ef2ced98ee8d99701e4bbe4cfcbff954f8a8ed2e5d104c1ef9aef018fc6855c975703230009018d010d44019d01000644010b019501970100061301960100061301050182018901000629018804020300105101051101930401000005000501810187010006590186010004590126f7bd9aecc893018be481daf1d163eda79b991dfed7d902dcff4903011d00070182011401ef011401e301018102000628018001000413010801c2017701000507017604020300053601800100043201018b020300042901018a0402000002d1dcdbedd6d3db02e5a1c6dcdff302f0a8ecb6c138838db70fd1211723000801ba0120fcbcffbe80e375f596a898834ccaf88fd53aeeb9a322f8fb45810183210b010a21000601011a500179010004500101a5d0b4bea890dd03da84d8e8eaf102a6fde7acc504ee96bbbb04dbb0ef069cdd0fd15703010a2700040a010402010306020016010104270177040100001582e7aedabccd4082d2b58c876293dfdab942abd1c11d85f52cdf5d0322000722010ec6f992b5dce770def7c0f5e70188aeb69ac74fd8ef32cf7939090800000306000003a1f0f8e7f0c70196fee9979f04acd19308c18b048121063a00130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block14 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],115,1⟩ : Box) :=
  MK (.nil) 19 352 0x117a01cb01000f7a01c50100086a01097c01c50100063b01c4040203000e02e1011502f901b90100062b01074101a50100064101a4040203000855010b039a01ab0100063f010901ba01a701000a038a01090382019f01000629019e01000629010e02cb010a02a0010d1301093301af0100063301ae01000433011b3501a50100063501050293019501000601da0194040203000655010a01ec010f019201a101000601920107018401910401000069e097c59bba910488d3c9dde2a90383cab39a9906e6ade7e104e3fbb701bdd1631b082800062b011fbe9ed2b9b1fb05ecbfeef7b548ddb6e95393a34fa301ab1f01081b000e3e01040e010c1c010a2201133c018b01000611010a2a017f0100072b01800100054a0197010006390196040203000a01010910018f040103000834010513018304010300082801018d02000611018c01000811010181020005080101800402000003060800170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block15 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons zb25Block14 (.nil)) 25 432 0xc1c010a1e0102a10200081e010c1a01091601e501000a0284010b019201f301000f019201eb04010300082701093101eb0100063101ea0100084601080a010a01bb010f5f01db0100061501da0100061501074a01bf0100061101be04020300067d0101e70200063901e60100083901071001c701000a018501051901c1040103000401010b1901b70100061901b6040203000e470101a30200050e0101a2020006580173010005070172040203000a1b01570100075901800100040201080601060e010e30016501000430010a01a201650100050187016404020300182b015b04010300040801081c011c02a9015d0401000006caa8eeed81a5c91fc0f6daad83df06ecb6bde5db02d6c2bac11796e908bb631f082700143b01550100050701540100063d011801ab011801990157010005070156040203000601a4010bd18ad0aee7b98d5a8ef0a4a6ac8d01e68b9cb8b0f76bcd8dbef321cbb4e119d0f54c936309010a28001c4c01369290e780c0e3bb01bda7eedbd3d09d369fa2b0aa9b02b2e6dac501cbe28d018acb01db0b0800002800060201030602001a01011414010e01010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block16 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 16 482 0x4370154c7ecbef397e9c302f89a99b5c48aab05d6c4db88aad10395baa4a7e1018ecad6cf05a9a306c91d09010a2b000406010c02c8010c26017d0100060f010817017301000617010813010803d7017b0100040d0108780171040100003c8cefd88cadab02cebcc1868d8d0683dbd2a4e303d39e918701c0b9f3211f2400081f0113a0dabba5c1bd25e4dbeda106a8b2ed02d8bb02a90b03011800070192016ebbd18a86adc3018caeed84e6c901ac96ca9feb018ad2fbbb1ac8a517fd390908000023000a01d4010420011a02cc0167010005170166040203000e02a50175010005680174040200046101d6f9ccf2fec1a103c4a5989dd8dd3696f8d6d101ae89fb1fcf03b521131d0007019d01028cb8b0869daddf018ee9c5f5dca14f9b8ee3b937ac96f911acc502eb210b0820000649011201c5016902020004270168040200000ca290f4e695e912cf9087a4970cece7d1fd0494e4a702bdc101ab2000056001040201030602000c7e0105f78690e6eccfc506dcc4b2d4fbe5019accb48bff01adc2e9f10f9ab307c1211f0822000e520102c0c5aefdffaedf1bc9f4aed7b9049be8e7e55791df1bcb210b031b0007240161cfe5b6d1ebf54eebd882dcc771eae6c8df1381b39504e09112ad6309081e0006080103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block17 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],97,2⟩ : Box) :=
  MK (.cons zb25Block16 (.nil)) 21 521 0x41201097b01b901000855010651010b77019f01000677019e040203000801a2010a32010d03f4019901000801ee010a048a011558018f01000a10010801b6010a039701097a01870100067a01860100067a010e0292017b01000876010d02910191040103000802a5012eebc5f1f38cb1d748ff8780b0e1ed53ecb5f0bc8f5deca8d0ed06bde7b947f701ab1f03010a26000408010e019f0105320189010006320188040203000e02ff017d0100070e018001000513018d04010300084401018102000602a9018001000a02a9017f0100053f017e0100043f01049caf96a98c8d931fc4b3d7e9fa896aabf0eeecf71e8d85b101b8931b061e001623017101000501d80170040203000820011001010e038201053401d1018903000412010b3701b40182030005018a01af018103000419010c01b301075401957902001354019d7b02000415010c6f010446017201000c6e010928019f7c008204000408010a5d0101847303000e5c01050e018b750200042f01018302000508010182040204000614010c01bf010c018d01766d020008018d010a5d010414017a6f02000a1401085d01786e00820400084701064b016d020ccc8bc7f3b3ecb319bbfce2b0db9508e7f7df95f301a492e38b7983857c9f02eb4508036b020329000c42010c1e01082c01060a016e01000510010406010616016c6900820400081001080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block18 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],103,1⟩ : Box) :=
  MK (.nil) 19 420 0x30602000404010457011102c001b901000c0199010801f2010f019701b3010006019701b20100110197019f010015019701a501000f019701a101001001c7010f16019901000801bd010d01a7018b01000a01b7011001eb010755019d01000655019c01000655010e6c010801e2010b66019101000810010746018f01000830010d5a01890100065a01880100045a010e15017d040103000a30010910018d01000a63010521018101000653010408010e3001018b0200065a018a040203000632017f01000507017e0100084b01081201127f0179040103000a6801710100050701700402030005550180010004130101830200050801018204020400041801083e0110380173010004380106cacac5998eeee10c8c8c8299a9b30298ab84f5d34bbc93f91599ff01f3061f000e7f01066f017104010000139ac680b8ddd505ba86c0dab90388b687bf679b8b419d01d51701200007440105f1e7e1dff6c707a9dfbf9ae30dfed993b731998f06a1091800062901ec8ecabaeb82d50aca9194dbd7ad07b082aab5976bb68a9d5791df13cf1303082000080601030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block19 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],111,1⟩ : Box) :=
  MK (.nil) 19 431 0x627010623010b02ac01db0100061d01da01000a019801042c01072e01d10100061501d001000415010904a301b70100061901b6040203000801a30107029401bf0100064d01be040203000d01a001b901000c03dd011702f501af01000656011301e601080194010e0190010d01bb01b30100066901b201000669010c77010802b0010d02be01a5010006100109019101a1010008029c011137019901000637010952018b01000633018a01000633010631011301a8019f01000601a801051f01910100061f01900100061f010a01b6010701d7019d01000601d7019c04020000050009018b018d01000468013be9cadd9ce2d701ade3859583e75ea294c0bb27f9b8db05e497068f1c000b01930111ceb68a80d7cd068c98bec6a302e78ed9a30188edcb4ebb01ab0901081d001601010935018701000835010823017b0100072401800306030007120191040103000a2701052c018b04010300062c01062a017f04010300060601040f0108400101890200050801018804020400062b010425017d0401000011d5a9ada18ba314fde2f4c8d120adf588cb16f2cdfb6ae9791d01080000030625000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block20 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],119,1⟩ : Box) :=
  MK (.nil) 20 449 0xc01850102c50200084d010620010f02a301fb0100062f0108019701077c01ef0100066301ee01001103cc01cd010015019401d70100061001091201d101001103a601c30100064a01150295010a4301057601dd0100065501dc01000855010426010b2801c7040103000f02b801af01000a16010b019d01b701000802a2010501b801b30100062101b2040203000a01e0010d018601a90100065701a801000657010d01a5019701000a5301458980ecc7bec2a75cb1bff194d4a94682b5e3a59d34b1a0c1ef3dfbbd0ac5210b08000024000d018301b10100062f01b001000f01c2019d01000652011101c601ad0100061101ac0100085401019b02000643019a040203000622010e61010b33019901000e70010b3f01930100063f01920100083f01093d01850100071201800100095c019f0100042b010f330199010006330198010008330107310189040103000606010415010a6c01053d0195020200050e019404020300065101044b0101870401000003f0f8e1b3b0cd15d6ab83c5bb21979c9a9112c5eefd0f9ab31bb57f2108240004270101a6dfddafc7c79547eed2bd818d21e780e6a50cdf80a506d8cf108b390b080000030623001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block21 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩],79,2⟩ : Box) :=
  MK (.cons zb25Block17 (.cons zb25Block18 (.cons zb25Block19 (.cons zb25Block20 (.nil))))) 23 417 0x40701770100060d010d0290010631012033015f01000507015e01000605c50108570122510161010005058e0160040200001093c1b2fff7c4f90c87d494a6b3a102e682d9a7a907b2d7af19b102e921092400074f012204a90157040103000501a201e581e3c5abd3ed01e990a3d0e3c34193b8eebb0ef9afdd0ddaa3068f2103081f001203cc010a048b011f02ca01179baef6a48ff0e30cacf6b2f2f19d0afbdd8efabd39a0838d0a96fb0cf50b1f000a0284010a01d10114740101e8b6918fa0bbb907bfd7a1c38ea724b8e48df1fb1a9bcce39b0795d59701b4f50622000c360134e6d8bdf0cdd102b99eebe89ef306cca1a7a8f57aa8c2ad44d0b10cb30b1e00060190010c01f2011e24011c01e801186b016f0100064a0106270101f69282c88ff4d703f6c1b7a6a59702b197db99d127f3b4cb0d89cf068f0901082100066c011621015904010300041a011a65015b040100000185eeed97c0e5d105ced5a1abe495119d8989f8a738bbce9b01ad916339090825000e320103060200100c011c3f01162301670100050701660402030006040103060200270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block22 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.nil) 18 535 0x30602000a0490011a04f2015b010005019f015a0402000002c9b3a58ed8fbc304fdeba1bcdaa301e987a680d70187d2f0ed15bed917fd05c90b270005029e0102bbfdfdfdeaa9128a9edffb129aaf8b02d1ff02d51f0317000632011003950102f0d8a9d9b58cad02e0caaea6e2cb61dac899f504e489dd70d5630b01081e000a01d7011803d50153020000030652040200004b8594bafda4c101e59592c7dbb30491efe58fb944a1e2db02b1d101d10b010800003595f2e9e78ea909a0bae3aebef305b2e188f2f706b5eb83bf0783e9ad01a4df02a94f000c02dc0120ac8bbaf8c984cf52998dbcebf5a102d3b1fdeadabf01aa96fc9ca35bcfeccb01ab948569eb03b51f29000429010d9ea6c397d9e0c14d9bc8ffbca3db0186f88ec7dd850bf5ebd2d778a29f01f99d0cb32109010a00002900080196010801940106d4808ee1cbca9d138dac81e7ff850bb5f3cbbeb922e0b1f722bff726df211d0821001401db014d0201000002f1e7e9d6998bff49af9f9ec69f3bbaf5b6cd2fc9fb8d0fa7c507c113220004250105b6f890fb9ec1b30bfba0f8dabbcf0192b290a0f30381dbd1d502aedf8335d91f0108230008140103060200060801082f01042b012be3c0d4b8e6b2ef0191dee2b6ddde8b639fb9c290dd0db7f6aea710aed711991f0908230010370136ffe2d9918ee712948fccbab111a8a99aaf12b7a2df0681ad20c101ab0b081f000e100103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block23 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],135,1⟩ : Box) :=
  MK (.nil) 19 435 0x30603e904000601c401e801000867010c48010b2c010702e0010a019a01091201bb01000c5401051b0183040103001001a001029502000615019401000d40018b01000640018a01001102f301f501000676010b02b301d30100063001d201000c72010201000603d701029c040204000a01860107038b01fb0100061501fa01000d028301d70100062d01d60100082d010f5601e1040103000b1501db0100061501da01000801d60105018701cd010006018701cc0402000005000f6201b30100061801112601d701000410010b1601bb010006160106018301092401d10100040e01097301b7040103000627010d01de01bd01000901de01b70100062501b601000e01de010f7501ad0100061501ac01000615010760019b01000660019a0100076001800306030007018101bf04010000749dd4e8b2eae4e902c296ac93eea29f01fbccbc80f6d95ccae5828307b4838d03f2d507ff3903010a2e00143c01051301b50100061301b40402030008190101a10200063101a0040203000c3701113501af0100083501019d0203000524019c040203000a060103060200101801040801019504010000030608000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block24 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.cons zb25Block22 (.cons zb25Block23 (.nil))) 24 396 0x408010187040104000a2e016301000802ce010ce8a2a5a99e8f0cf7f6eb899507fcc3e8ed02cff5db0188b1451a000d02b5011c01f0016901000507016801000702af018001000801fa011201d9016b0401000013868c89fc9891e10ebce4affae0a106f3b5d0a2bf02efc3b49317a4bd01db1d010800005786c68788b784f701b0d0a89394b5dd01a0d8d2cefbab01caaa9995cf17b6f8a320c102bf1d08000052000a01900108cc9ed9b1c0a38d5391d2f8e29ee96386a0dc96db43ddde86db07b08fc901ebc902e90b082500063401049ce7b2adbbf185098cd2f0c2e9eb01f7ff9a8eb90281c294bd5c90ad068f210321000b019a011c01f5010a0199015f040103000801a101062b011c01ba0163010005070162010008550159010005460158010004460102f2ecfd9df4b89108f1e0c3b5f3bf0bebe5dcc1f102d0b7f7b13af2d919b102a9090823000406011461015b01000507015a040203000813010609015104010300040601080a01082501121f014f01000507014e04020000030603060900270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block25 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 18 437 0x606010b7301890100043b01018702000624018604020300156601887400820185060006660184040203000738018101000809017b040103000962011402be010803ab010718018301001203ae01050c018573008201830600051001018202000869017f0100055a017e0100045a01051b010446011001d8010701e401020100052b010702d2010601a30101010010010107028d01044f0109028c010a01c10140a3da9bbdb0fb779efec5c3bf0288b8dd9bbb0bc097c503b68f0783210903010a03022300106001057d010601dd0129a2eeccdac0e1fd01fcee84feccf0ff01edab8687e5c501aae0e2c5eb09d397e30788d50ec70b03010a2a000a19017101000507017004020300081c0110019a0108540106019001796e00827705000554017604020300063b017304010300082a016f027482e18b909fbd438dc8c0f3fb57f5a0ae910d8fe0bf079fad11e51f0908030222000e3e01061f01776d00827505000507017404020300040e010413010a19017104010300041201030602000c0101060401030602000407016b02010300041d01690264efc1bbf89f03919ab49f05c9eb89019ecd450906030219000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block26 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb25Block25 (.nil)) 22 429 0x602010b01a301d301890300050801cd018800820500041901770100095c01b901000602db010702d9018c01850300055b018b0185008205001603b5010b019801d8018a03000e4c010503fd016e00820300074201b10181008205000901e101aa7f0200053401a87e02000418011102e701b4018203000e4c010601bd01780100043701018f02000643018e04020300063001120183010d018701b8018303000a029a01064f01019b02000601bf019a04020000019ee7d386e5a5b58f2b908baaeaced1109ba8899c9507cee590bd02a1aa9101e9fd01d10903010a2d00040401097e01950202001501d9010b710197040103000d27019301000a01a70101847a008205000c01a0010b0f019579008200000600095e0191040103000721018d01000667010501860187010006018601860402030006310106660108019b017f01000568017e01000a6901140184010513019d7b008204000414010b20018f010004430104020103060200104d0105120183730082040006110101810203000412010180040204000e25017d01000809017704010300061301750401000005000c0e01030602000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block27 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],101,1⟩ : Box) :=
  MK (.nil) 18 570 0x8019501094e01a501000b01e201a30100065a01a20100045a0102f69dbbbaae88a102fff3ff81a2d90194e3ebdb810ba183c70af7930491130108210015018101a101000e650109019b019b0100062b019a01000638010c01a7010802ef01045f01057001910100060d01900100040d01019d02000650019c01000450010902cd018d01000a1c011157018701000613010c43017b01000801a7010d1301081d010193020300051e019204020300065c010658010f56018b0100060f010846017f010006470111e5d49fa6f4aec519cf9ea5decafd2cbae0de9bcb239ad1d7a707abccd504e0910481030825000a1e010a500107018401890100040d010876017d040103000602dd0107c5a3febae3b7bb0793ed9dc5bfd505e0b0eae19d0597fde28301c8f69101b0c701ab1b082500100e01107f0179010005070178040203000866010611016f040103000555018001000451010420010181040104001601f001730100053d01720100043d0105f1b5fbcc96e8f309d3c8d4abec811893b6b1b7eb05b8b6e6a17c9ac901c917010822001001a90171020200042701700402000016d4919396e2e551e99b8386b34d9cdadcf308da80a309b3b108d7570122000726010f98cd98de9b9b01988684c8d7bb01f190efa6a961ef93f701b2bf01ab1703082000064a0102c7f1bec7c8bd02ce90bf85a339c1a8df1c9a930ab301c90301081b00042d0102b1bbdeb39cff8b06d5cc9186bcb5029cc195ead502ecd6cb11b71f0301081f0004060104040103060200230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block28 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],111,1⟩ : Box) :=
  MK (.nil) 18 391 0x117901c3040103000a01f5016eb7a69e939aeeb704cae4fbb9e7f7bd01cbc9ea87c7dd3eb7f4f9e705e1d6af0587af0cdd130827001d02c101b301000612010b5c019f040103000602c201041201094601a501000646010502ae01a30100061f01a201000869010f37019b01000637019a0100063701100297011401fb01051301a10100061301a004020300091f01910100061f01900100061f010601c3010a7101019d02000601a6019c0100060191010770018d010004700148a9cff3bef3d54f84efb48feb0295dfa0fb54ceb90197ed02a91b01081d000c01ae011cce8ca9ef88b3398ed79fb8b517ebe086890cadf4ff7f99028503011c000901c7010c01bf011144018701000c44017d01000507017c040203000531018001000415010193020300051c0192040203000c2b010d2f018b0100060f01081f017f04010300060a01081c01084001060e01018904010400062c010426017d040100001383e7c6badcb303a08b9584b102a6e9d89f01b3a1c902adc7450b0308000003062600150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block29 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩],89,2⟩ : Box) :=
  MK (.cons zb25Block26 (.cons zb25Block27 (.cons zb25Block28 (.nil)))) 25 279 0x41501041b01029302000508010292040204001002bf010c02bd010a048a0108340115048601d1040103000f03aa01b7040103003302af011002a5011f02be010e02ba010815016f01000802f9010c01b401041a012022013602e401061c010618010d01a701db01000801a70104280101d10200061701d00100061701094601b70100062901b604020300137b01bf0100087b010d1d010878010b2301bb0100062301ba04020300064b011201b00101b1020300051201b004020300040a010b4a019d0100074a01800100041201093401a301000810010724019f01000424010402010c20010f160197040200051d010e2b01018904010400040b016502010300041c011c32011a010116180103060200150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block30 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],123,1⟩ : Box) :=
  MK (.nil) 19 370 0x1101a501e701000d01a501e101000601a501e001000801a5013cc5d2c6ebe0b79b6988d4b0bfbddd2fac9184a1e71befce8ef153e6e747f745030822000a1401151e01df01000c3001116501d101000612010c0190010a16010b018a01bf01000c02980101bb0200063f01ba040203000675010a61011501a901af01000623010902ae019d0100060291019c010006029101051a01c30100061a01136c01b70100061001091e01a301000c01a001115e01b30100060e01123001040801081801196c019f01000844010832010f4c019701000612010b3a01890100073a01800100096601a501000428010602011601ab01073e019d04010300040b01051d018f0100061d018e04020300127601019b020300050e019a04020000030600074701018b040100000d9eebfaf6e98d01d4aba3c69502a7bab4e701ab82cd01c5c9530b01082300062c0103ce96a6f4a99902868db5b4cd2f8ca5dd19c3a139a979061800060c010a0a01030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block31 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.cons zb25Block30 (.nil)) 20 409 0xe1c01093901df0100086c0110019301028b0203000518018a0100043901081c010a01fd01029d040104000601e901040401062b01075a01fd0100062b01fc0100062b010b5e01d701000c2b01052f01e30100062f01e204020300081201073301db0100144d0101cd0200065301cc01001002ea01053d01b3040103000411017b01000507017a040203000a01a0015b040103000552018001000c0287016d01000507016c040203000501c801a58799bf9db3b70381b3eaeedaa701d4dde1e1f30fa1d08b049edf068f061e00060c010e01bf01040c012a02aa016101000507016001000601b1010a01f5011c01ef01630100057e01620100047e01159e819fb88de28944858bcaa187ed5b8cce9295db2bb0edd3b904b4cebf01ed8d02bf2300061e01018cb3a38bacf301d8c982dbbf2084a8b50aafad08bb450901081a000a3901040201227b015901000507015804020300124e015b01000507015a0402030006330106c880ebfc95e2ed0381b0c7c7989b028ed1b99aa941b380cd1dbdbb03b54301082100103c013601010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block32 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 19 696 0x601ab01750100050b01740100040b0173010005018f01720402000001abb3888dc58d8306cdb1ddc8a58508c1e6f9839106f2bffcef01ab94854fd51b260008049c012df7e3ca908c830cf7fad7d48901f994b1c716edbf0c830918000502ab0116039c012801ae016701000507016601000702930180010016018b0169040100000dc7abe495cadaf56ca0bf8e95ebc502f385ada5abe302a58febafe109a7fb850587af01fd0b03010a2e000833010486e892898be3e105b5f0bf9686cf03a2eaa8eff113e5e0a703c7c704a7061f001c01e8011a02cb015d040103001001a1016b01000550016a01000450017ebbd3b6ebe3db03fedcadb9d3f50fe5e6b5b105d8e7bd0ec701061b000c0a011e04dc016101000507016001000871015701000562015601000462011895e7f1959db79f18ebd99190e28f32d3e4bcd1ff38e1ba87fd23c2df8d0fa7c502e92113010a27001479011c03e50159010005070158040203000408010838010293dae8b6b2b9a102adafaf8dd68506c290edf38129c4a0d91abfad17fd04f3010822001202cb011202a3010a02970112028f01590401000001fbe998bee6a3d95f98d7b488a777c1a68cdb13fce9c5248f211f200004240101e3acd88fdc89fb048090dc9ab38d02f0999da0a901cebaf3cd45a8e50de7210b0800003e8da4f8b8f6a547d498ca84b714aaa2f3a54f89a10ca93b00040601060196010ca6a9f5c2f7951afa92a9e7df04ed8fdca90481bc8f01ebc91edd431c00142f015d9be2dcd99dc51aaeccffaff522fccdf89f08a0a89909af99631b01081d00145f0119b3e4ccf8ebc1e701bda7eedbd3d09d0ddc9ec8f0e5a301dfca8af5cb26e3c59114a3dd409902bf0b032a00175b010445011a430102dac798e2b1b3d303e9d4cb9fc3a1049dcbadf683038fca85cb02db9cc701c0cb02970b03010a0000290004020103060200230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block33 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],133,1⟩ : Box) :=
  MK (.nil) 20 435 0x81501028d0203000512018c01000a049d01071c0183040103000802ce011001cf01028102000e64010802b4011103b201ef01000612010b019501cd01000818010414010b01b801d701000a1201076b01d10401030008038b010a0489017af89d9d83d0a5c307fffeebca9dbdb50c9c94bbf891b30dda9681a08903b893f9fd1ef8bf1f9903b503010a2c000f01d501c50100063f01c40100063f011402e301051f01dd0100062f01060292010b019601cf0100062701ce040203000d02b801b501000601d001096f01c90100061101c801000611010f5e010e01d401064e0104ba85b791fc878304a9d4cec89b990484c9a5b58572a9a1a519a7cf01ed0301082100160101075f01b10100065f01b001000874013589aead8fd5ab36a2c6fdcba515b6dcc6ef12cac7ed04f7b106c50301081e000a080119018801a701000c5801019702000615019604020300052701800100056f01b90100066f01b80100046f010602010438010a1401153001ad01000610010920019b01000620010c37010d2d01a90100082d010199020300051c0198040203000408010406010c140104080101910401000003060800090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block34 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.nil) 18 622 0x3066d03000507016c0402030006340138dcaf91ababb920d3f0f5b9b10498adb4e30195d0f5068f210b1a000462011214012001b7016301000501bd01620402000002d2b1c0c9a69b8f0bb887f7a0e49b0bfff0d8ea9109f7e5dd9b03f8e6d916b71b012700041e01cdeab5b898c97f8194a79901e6a8bfab0296adf303b0ef211f0b081b000a4701102f0101fd98bbdcf8ff8377cf9bdb968748e3e9b98f24c8a3e50ca5fd0f972103081f00060e010c01b00108019e011e03a60159010005480158040200044101def2b9dfe2cccb058082a8e0c79102bbaadff3a3018193fdfd41ac81198102a30921001b0182015b020200042c015a040200005cc2a2b7c287b555e5a0f998ef04b9d4da8e8f07849ab2df0294b18707ff632113030a28000510010d01df0104020103065bc09da8f6c9fd8303f88889d88ed901c5eee3dfb50edff9f905ebd720c102a90b03010a26001e01d801510401000000000ba4fed1baa9eb10eae7adf2cf22abbcc3f306aa8cb90497bd0783032300044a010193f8fbcd97ab810ac09bf3bbd6f3098f84bcdbb515a4a0faa706f2d2ab02a4c903b51d13010a000001828fb3d3a783f32386d4b789c92dc1c094ef128187cb0abbd502d55d01080000599f8398aea7c955969eee88b92695cf91d901dcf7e12ab31b63000d01a70143af86ffd3e1d502f991d4d995e704aba6b0da9d02fcdadaf73ed3d116f939030821001601010a3d015304010300062c014d02010000638be5e7b8ef9d0380ade09ceffd0792b7bde9cf02aed8ffaf38bbc92acb1f1308000003290009270103060000029ad28ada91eb07f889dfd6ff0cedbba6ed05f980870188cf39061f00110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block35 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],153,1⟩ : Box) :=
  MK (.nil) 19 462 0x3060200051501f301000d01d501e10100064901e0040203000701b601eb0401000037e684befa87fe9f01a6baafeba5c0ad01ac9ca5a4f58529a4aef8e303aed28f638102eb4509010a2d000b4a01df0100064a01de01000e5f0119b287b9cfe390eb0eaafeaf95bdb10692a8a09de706d398a7d301d1c6c102d1ff02a923000a029b01071501bd0100061501bc01000c03e70102850200062d018401000e2d010973019501000c029a01028b0200063d018a010008029a010442011101d501f501000440010b5901d30100063c01d20402000607019f020200051a019e0100062d0112028d01028502000b01e201df0100061d01de0100061d0106019201094d01fd0100064d01fc0100064d01075701d704010300063f0101afeeb9dd9cdfeb39fdb9bdc6f319fb89e7950495809303d2b1790b0308000020000f01ca01d70100063f01d601000801a1010f4d01c901000612010b3b01b104010300061501056201e30100063901e201000839010602010a33010d2b01d30100062b01055201b90100062901b801000752018001000a3101051101cd0401030006190101b50200062901b40100062901040601040401081d010a190101ab020005080101aa0402000003060800090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block36 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.cons zb25Block34 (.cons zb25Block35 (.nil))) 22 611 0x81d0106b5020005080106b40200084a010e720109038001d5040103000507019501000508010494040204000601ee010b1701eb0100061701ea01000f4701ab0202000501c401aa0100085701051b01cb0100061b01ca0100081b010a170102e70200062701e604020300081201072701d50100085c0104580102c1020300051201c0040203000e04eb0102b302000c04d901050f01ff0100060f01fe040203000413010199020300052b019801000c02d1016b04010300065101151a01830100084b01100183010181040104001067017301000507017201000701f3018001000609017501000803d501730401030006300101d8a8c783d1d49514c1bfc9a9e2cf14a888ceed870af8b6fb9d74e6bd27ad13200006028e01081a011a02ea0167040103000802c301770401000001d7eaf6e480f08f079b91cfa5f3990f91b4e086f703f09dcfe755e38b20c16b5108000029000602010a32010cc6a8f08fecfb20fbf7a89a8b10e2a193df1aade6f71ccbd919b16d0b03010a20000601011a01e4016b01000507016a040203000406010601b3015f040100001bb7d3abd782fdcb37a0ebed82c68551c5b79cd5930189809ec4bf11d3c2cb058d9707831f2a00052601030679d5e38aadc2f301dfc681fe9a890184c5978ed70dd6b6d70ca5fd01ab1b010822000c66010fb1b4faeb8599df739b8fc6db938f14ffdfb89c9d02ede0c69b0283e7bf01b7e904ed0324000729010ab783afaaafa8e908a3f385daf6850cfbffd2a2bd028aabeead679b8b01a6fd67430823000401010804010418010e01010a1101610401030008130106090157040103000406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block37 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.nil) 19 595 0x3060385dde0e2beb6f30cf1e8dbd0cfd111c5cadde4bb02e0f0e29702b2d5ff01d50b0124000f018601018dcfafd1868fd901d2f4e5fda9fb0881a785c121a9d304ff0b0600001d001e5f011801f701650100047a0101dcef82d4db9dab01dbb9bfc285eb62bbeed585279ae09f01bfdf068f2109082000080c012a02dd016501000507016401000602e501167d015b0100047d0110d786c4b2f1f0f544efd8f5a0c9eb01a3c6e0a881b56febe091b51dcdafa3248f210b09010a260006320102f1d393d289df9308a7e484fccbcb08d1a4c58eff02e8dfc5b141849d0cf557030822000c01bf011001a5010e019b015d040100002482cacee7a48b25f981a288972eea9ae6f34991d1df13829d38a9470922000d02f001550100050196015404020000028ac0f3f29fb9c509a7f2ccba81a518d9d487c1f70298f8cda102dde18b3787631308000050a7f3aabeb8d751a388eef4ff369ae8c5a719cbce9324ccd140d5210b03010a4a000c18010e1201040201030602000801011e01ec015701000507015604020300062f014f0202000427014e0402000004d7fbd8bbb38719acf1daecc30fbbd3aecf18c0acd506e19f05e10301082300066c01019d9fd1d1d39dbf03c6dd81c593c54ce3cddab35ed683cd01bdd1210b1d000420014798b7e9cacdb301b189dd87bec93cebe1add515e6aaef3f9b02d5090108000040ad8b8c91a9d103ddb7b1ff90b37cf5c582b102c7c9c1f90684ca9f02e2b904ff210b010a45000408010626010306000042c9ea808dfddb1481bfeae2d306e59f8dc701edb08f25c7210b030820001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block38 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],163,1⟩ : Box) :=
  MK (.nil) 19 462 0x3060200040401084e010a018b0104bb0200052f0104ba0402a5020107000425019d040403000408010903e501fd01000d018a01fb010006018a01fa0100081b010b17019f01000601d6019e01000c038e01053a018704010300155d01db01000c3001094701990100040c010702e901af0100060e010701a401e701000801a401054801a10100062d01a00100122d01051501b5040103000a02870102a90200061b01a801000b01f201800100061301028f02000628018e01000617010901ab01e50100062401e4010008410102a3020300051f01a2040203000901f201f30100061d01f2040203000864010297020004320105019401eb0100061101ea0402030006019e0101f50200065901f401000659010901a101e901000601a10107dcd382ebe6a7c30eaa81f2dcb0e70df6e8ef810a97d0fd0b83db08c179010820000673011501d501db0100061501da010006150107018701bf0100061501be010008150104170101f90200064101f80100264101075201e50100065201053101c70100063101c601000731018001000806010604010415010f3901df0100063901de0100083901052b01c1040103000c0601081f010c1b0101b7020005080101b604020000030608000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block39 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.cons zb25Block37 (.cons zb25Block38 (.nil))) 22 674 0x1a3020005080101a202000803870171010005070170040203000861011a05f6011001830177040103000602de010406011006ac017b040103000c5701790100065701180599016d01000507016c0402000602a701dff9addcb4ed77b2ed9cc2d13b86c89ec90ddbf28f0416000617010e05c6016f0401030006019f016301000501b101620402000019feecb0e2d7d8ab01bb96909bed9ec3068be48ad6b9951498eee2e3b503d6b1f39102bdc1172b001002b60115f2d7e3d4b3dccd19e3dc83ab98c91ac38e85c11f96b91ac702bf1b00070386010903f701c4f088b994beab5ea885998fe7b301d3e592b3f6cb02989fcaaae12fbcfcdd609bfb1fcf02c10b010a29000801de0114049c0165010005070164040203000a02b7015b01000529015a0402030004060109029c0180010012019e015701000501a0015604020000129586edb6fbf39b0292e69be9d4a101e894ce9db91894e58302cebd01060000039e90cdba82ebd143b485ffaca7ad028eed91c6b19303aeb1a8eff9448096f52089a939b37917030a4e000801b00104b0f0f584a1e68f0285baaec3a48d61c480998b34c3c0990bc4bf07c11d010820000802be011c01c7014f0202000450014e040200000ef1bbc1bfd3a96cf4b486ebed01c6efc285fd01f4b4e6ad01a4e0d5458101d51708000006faf2d685d2c987068feecceb83f729879da9ca89178aa9d2ef01bde3ad108b03010800004e00080601063d01114101a08188cb86a8e127c7a0cbd9f8c336ccb18895f166e58a85ad28aa94cf05c9c50c852113030a26000618010a0c010c7b012079010acfe4f5edd5cde9198886c9d2c4fb08a786e69b8507c9cd9f977ef0d94ec301c90108000008f78cd2938ea31a8af8dbd09108d7d9acff028cff8f259903063f000818010402010e0e01030602001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block40 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],67,3⟩ : Box) :=
  MK (.cons zb25Block3 (.cons zb25Block8 (.cons zb25Block12 (.cons zb25Block13 (.cons zb25Block15 (.cons zb25Block21 (.cons zb25Block24 (.cons zb25Block29 (.cons zb25Block31 (.cons zb25Block32 (.cons zb25Block33 (.cons zb25Block36 (.cons zb25Block39 (.nil)))))))))))))) 31 482 0x3060080040014079001530401000009affbffc8b4bde31daccdedec82db01fcc190bcb7498fd08b04868501db090108000054bc83efc3dfb711a2c9e8f1b50cf287c9d104a4be857c9f02a91f090845000601ed012225014d01000806b9013a038a0107059501bd010008018a010e018601053701bd0100060801bc0100070f01d90100060801d8040200060701c90100061901c801000619010b4b01c70100064b01c60100084b01082c01080101052d01a901000612010b5c01f7040103000a3001063a010287020005080102860200081501041b0101fd0200065101fc01000e01dd0108040115029201e901000832011001b90105018c0185010006018c018404020000050008029a0161010006019d015c01010c1f01097601f70100063701f60100087601081a010d4301c9040103000a5801053f01d50100063f01d401000801e801043b010e01e4010f7a01c10100062b01074f01ab0100064f01aa0100074f01800100041201094f01b10100081001073f01ad0402000701bc0118019b0101a5020300051601a401000623010e68010193040104000417016b01000507016a01000437010e3d010a2d01143b016101000507016004020300060a01040601062f01264d015702010300040c01030602002c240103060200490101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block41 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],119,1⟩ : Box) :=
  MK (.nil) 20 411 0x30602000a4d010b029501f90100066b01f80402030017018101eb01000612010b5501cb01000818010f5701d5010011018201cf040103000b02ef01c30100064501c2040203001302af01ab04010300080194010429010b2b01c501000d029501af0100066501ae010008029501042401093801b5040103000601ff0109019701b1040103001002ad011302a901a70100063301094c01970100062f01960100082f011301c101af01000b01c1019d0100061d019c0100061d010429010b3301ab0100063301aa010006330107410199040103001425010731019901000631019801000a46011142019101000842010540018501000615018404020300052d01800100055e019f0100062b019e0100082b010f3501970100063501055e01890100063301880402030006060104140110700105110193040103000656010187020300044d01018604020000028e929783cfcb0ab49bd78fbf44be89ad54b98944bb631701082000042d0101cc8d8990a297e9049cdf88bffc8d098ce0c3e3df09b7c1e1c502e4ed8504ace502970b08000003062900150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block42 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩],97,2⟩ : Box) :=
  MK (.cons zb25Block41 (.nil)) 20 284 0x9048e01061001080186010e01d0011830010e02b1012216011a03d9010e039b010601e501091c01b00198030004080102a3019704000414010c01bd010292019904001236017a7000820400072c01e4018c0300135c01f4018f0300135c01bd018403000c5b01092e01e2019003000e2e01075a01c0018503000c440107019401cc0187008205000408010d6d01a37d0200086d010a01b401051501aa7f02000a1501083b0101a67e0300043f010c01a0010b22018b040103000c0601081901062601051101937802000811010624010190770082030607000e52017f01000514017e040203000627017b04010000770600050b01760100040b017502020004110174040203001012010e14010406010306030604001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block43 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 21 349 0x30602000404010e4401054001c10100061301c001000a01ef0102ad0200062d01ac01001102b601f90100127701028902000508010288040204000f1201ff0100116201eb010004160111039301cb04010300087501051201f1040103000f01bf01cf01000818010614010901a701d90100111201d3010011019501c50100063e01095a01af0100061701ae010008170107019c01b70100064301b604020300141001094701b101000a4701117a01a90100065901a801000659010b3401970100073401800100096401b901000622010c0182010f7e01af0100067e010521019d01000621019c040203000a53010d6501ab0100066501aa0100066501073c01990100043c0101dc84ccd8cbd4ad6ac0caf5bbf97389b38b9f02b5d1a16ca102eb4503081e000404010410010c1601051b0191040103000413010801010413010185020005080101840402040004060100000000030661040100000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block44 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 18 527 0x4260101b08c9dbd89f39f01d7efa8b09da902c7fd98c7b76588e2b504ddcd0b091e001a05c301710100050701700100077a0180010006110173040103000e440171040103000a03d0011801f1016501000601f101040c010a2d011a03a101690100050701680402000005000801ee015d0401000015f99abab597f1d9018d8fe5dde2a7f104eef1ed9585e50193c99bc1bf018acf81e326faef631b2c000b03f1010acb91f9e5f4e6f721f694e0e9a593018dd2a697ecfd01e3dfcdd4ff2aa0ddf508c18b10db5103010a2900063901049ce2f48d88859340ddc5829bb5bf0293a9f4a591f502b182add4830299fa8702e9db09876717010a2900061a01105f010a01c1015f040200050d010901de0104230101b2fdb7919be1a706d0bfd5fca4e5198beb90c9b724bf949716b79d0eb3061f000c01e901180186016102020004540160040200000292fab2c29698ff02b9e4a9cce79d06febfba94f30a96a6f1c303deccd701cadb631f280006019401bad5f8dfa3adef03fe8893c19ff302a1a6d0ca9f64a8dff774c189098763210b032100056f01080c010a71010a08011e01a60157020100001bfeb3a183a384d90188cbe08b859ffb02beaa90f7d58f04a49ed188d705b4adaceb45a0c5018ff75103010a31000608010c0a0120410103a9a2a4cfeedb8503daf1c2dbd2d5029ad38eceef5df2e0bb52a5bb12e763010800000306030627001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block45 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩],83,2⟩ : Box) :=
  MK (.cons zb25Block42 (.cons zb25Block43 (.cons zb25Block44 (.nil)))) 23 614 0x601a6010e3e010904f301af01000610010902ce018b010008018a01097801b70401030010018d0102d10200061501d001000d1501c10100061501c001000c018a0102a3020300053301a201000619010b01f701f30100062f01f201000a0185010f2d010701ef01075601f90100062d01f80100082d010e5601028702000801c201057401ff0100062901fe01001101e401eb0100062f01097201cb0100064b01ca0100064b010526018001000b1001f90100061001095c01d50100061001095e01cf0100064c0105019301cf0100062701ce01000627010c04df010d01a901c30100064901c201000649010b7c01ab0100111201d9040103000f2501cb0100062501056001b30100062301b2040203000801d201073301c5010008330101af0200063d01ae0100043d011801b301051b01a50401030010019701019502000602be019401000602b6010b018a010a2e0101dfc6d1bebc94ed0187e0e6e2c59929ddbdfc991dd0a2eb15d58f09870b1e001202a50108029b011e02cc016704010300050a018003060300060299011402a70169040100000f9f98ff94e989a14ee1cab7b896cb18acaeafc4d9108c9c8ac10ad6e2e703aa9501d11b29000b01a0010597c4eb83d0fdfd0fcddac7aba9c72af5e5c5a4d30aa4858ac504cdc58302bdef0d9b3d2400051e01048ebe81e2cbf304a49ed188d7039bedc3835dc3ab671f0301081a002201b8015f01000507015e0100065b0101b3aad6fcaf93f104a0bf8dd4878306dfeaa6b4b70bcfe2a5ff0baab2c303bead5903082400080801062f011c55016101000507016004020300040401042201142e011a0e0103060200390101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block46 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 19 584 0x402010461012005fd017901000507017801000701a1018001000404011075017b01000415011005a10179040103001a7e016d01000507016c010007018f01869183818bbdf503d5c5e58bc9eb32a5d9b8e51282ecd908968512ad3d0903010a21000635010e3f016f0100083f016301000507016201000804de017101000507017001000801e6010654011202df0165040103000a4b015b01000507015a01000601b20101b4f292e9a6fba511c783b99abbbf5db6d791918f07c4c480b534c1b735d9630321000f57011e03bc016701000557016601000502b30196fefbf085aeb10392abefdebfe133c4d6968707b3d5e50188b102d539011e000502df010c0c0108019c0114019a0165010005070164040203000673010810011079015b010004790112e1b9a1b9beac9107e0a4f185cb850ef3b3c5efb30efab7810fa7c503b51703082100063b010495d1a0d9f1c3b31fe4aba3b9a8f707daa5e1f2ab05b1a98aff0487dce50988f702970b03010a27000801c3011201c7010c01a3015d0401000029a999edaff2db0180aca397dcaf01fbf8b5aed12193dfd734a1bb32cf01fd0903010a28001401870155010005018d01540402000002a0cce59293a9a10bf1f3ef81a3a10dd99bc4a6d9049fb392d702a8b8890185b904f31f08000002d396adf8c7e4b305d7dacfcdef890bae83aabdfd078c9591e901d1dbab028ddb04f31b0851000618010a0c010a0a010301001b44015701000507015604020000030600004a8a84aeffaac30694feb3a8bf05b680cd8902d4adb527c701cf0624001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block47 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],113,1⟩ : Box) :=
  MK (.nil) 19 384 0x601aa010848010a2e01051a01c70402a502010600042201a3040303000408010803ea01048702000801db010901a201ff040103000e018a01071201a501000c12010536018d01000d7801e10100061901e001000a36010732019d0100061d019c0100080188010d01ad01ed0100061501ec010008018401056f01a50100062d01a40100082d01081401072701b901000c01c80102ad0200064201ac01000c01c8010530019101000a01c801057801e70100065301e60100061901062701052901a70100062901a60100062901096101f50100063a010a7401029b0200050801029a020009019701ed0100062501ec0100062501094e01eb0100062701074c01dd0100062701dc01000627010b018e01bf040103000b3a01fb0100062501fa01000a2501076701e701000a670101c90200061501c80100071501800100051101e10100061101e00402030006210101c3020300052e01c204020300060601040a010608010a1e01111801b7040103000410010d010100030601a3040100000900 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block48 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],79,1⟩ : Box) :=
  MK (.nil) 18 499 0xc01d301730100053601720100043601028cc59c9dbc85cd29a7ce8acd8f1bd1bbfeab0cdfc6df0299cf0a9f1303081f000c02b8017101000502cc017004020000099d90d8df8bf105a0ffd3d3b702b4c4c1f10380d7ef02e295654920000425010193a3c2b3fcb5b304bfeec8fa9bbd03af8794f6b7028cdcdab50197bdf370d50b21000a01940164fcd495f5e303f2fae6c5df0398f7b5d72faddb51bf671f010800001c000814010e03be0106019f011002ca011448016504010300063f01730100043f010eb9d2f6e8cd93cb1ec0c0c2cbacbb0480a4a2e6dd039f948fdd3f97f513db67032100090193011002dc016704010000388bcfbb8dc2dd02dbe6a1f695d503b3d7aa8ac32cae98e73fd1e34da117030825000a01af010e4e011601a7015d01000548015c010004480108fecfe5cda1dd09bb939fbbb30eb9d1f887029ef1bd3b9101d10301081d000a5f01165d01690100055f01680100045f0105bb8387c999af8709f0b8d3cea6a703bdfba7a49d03eb96d3cb01a189c320f101b7090824000404010a6a010a06010a68010e60015f01000507015e040203000a3d01550100044f016cd2f5b4a8fff702ef85dcfc99f307f6e0f9dc9907948afdcd03cbcca70780b50d9b3d09010a2600040801080601061201030602000c0101040701570401000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block49 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.cons zb25Block48 (.nil)) 22 497 0x3060bad04000525010bac0405d702010700042701d601000668010c03a30104f90200066001f804020300090c01e5040103000804d201059f02000c7501053601a7040103000f018a01910100063201900401d3020100030601c804040d000802bd0104c7020005080104c602000d7901a10100066401a004020300061801081401071201cd01000c1201053101b101000d01a601fd0100064801fc01000a2501092101ad01000901c201a50100062b01a401000423010b3801c704010300091301b90100061301b80100061301054b01b70100064b01b601000a0395010724019b01000612010b6f01ed0100113701d101000c250102b1020300052201b0010006028401093801fb01000801b901080e0102a302000d2601f30100084b010f019d01ef0100060e01071801e10100061801113101c30100060d010d029a010a01a801132a018f01000c46011061010d1c018901000701a0018001000e3701051f018d040103000c0193010946018b01000646018a040203000c2901124401790100064401062301101f010183020005080101820200082e01085a010e2c017d0100085f016f01000507016e040203000606010c17010833017f010006330108130171010005070170040200050c01060f0165020200040b0164040203000401010407014f040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block50 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩],73,2⟩ : Box) :=
  MK (.cons zb25Block45 (.cons zb25Block46 (.cons zb25Block47 (.cons zb25Block49 (.nil))))) 21 420 0x804a9012003da015f01000507015e01000603f0011c01be015d01000445017ced82e584f2d3069fcaabd8b4a70e83c6b0dadf05928cd0e302acfd9705a2810afb1f13010a26000416011679015501000479011081ac81db9a969966a6d788d6b7c359cbe2e6a7c91cbec6cced0d80b7df1e8fef0afb0b03010a000002cbd7809b958fbd07ed85b3ad9c8507afc6caef9f70d6dbb331b0a908c121134900070182010a02fa011a028701510401000004c3b0a79db2dd05c0fbf1a1993ddfe5dd2acbcf0987792117081f000601a20108019e010a2b01019cf7c3c4e4c1c908d4a9f0a49aaf02b5d5fbfcc7138290b12be8ab0d8f391f000442011c7d010bfabac98bc1af9121bb95bde9908729e984a3878b0883a2b3d103fc98910382fd45030800003febac8bf4b9e102cfe7c1aeef8b19dabc82af32e0d5b92fd7af0ee3210b0845000c01a1013c01a901060f017101000507017004020300064a0105440180010012460157020200042401560402000005b29babb8fad5ad16cff3cfe8c70785ddc48371b9e701ebb103062000060c010406011e1a01030603060400710101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block51 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.nil) 19 579 0x306008004000e350116310163010005070162040203000a06010c01a8011466016101000466010490c9d6f0f9d9cf0ad79ee0fc8e8f09fae6ba9ed307f9db95fd2697ad0efd4520000601bd011a01f501590100050701580402030008019601103a015b0100043a0106ae8fddcea89aad2e82b5eabaab1dbcf4928b04e6f1e35dcb5d1a000504010a02b5010c03b50153040100002cee88d1ea9cc304ad9fcfe2f0f971e1a6c4e30288cfc4b54ec1a303b517032400041f01ea84a5a690830ccecda4b7b112b0e3b8a903b8b1cb69eb059f0b01081c000834010598b38bd4c196fd0df3cc9bd4c7d524fef28f87e71cabf9c08903b6f18b01c5c96322000802f8011202fa011202ad014d01000501a3014c040200001884f0e5c5a78bcb10bbecbeb8e8b938aefad0d1f325adf2eeed08c8d9b904f0e304cd0908000004aee79fe2feeda73e8bbcb5d59aaf01c1ac8abdf2b13caee1b2af1eb6a5f313a0b707ff210b030a540008018c0104efecd7e4ca90bd0b93dcbfa385ad09dbf3bcbbc503f68ec8ff0185c7a51bb5631322000501c9010a01d101100186014f0202000441014e0402000051f6b097adc1e54db4ba8deead17d7bc9dfb11cfd2b507aedd07833d030800000e8fcb8be0f1af02a197b6e3c70795d59702c6db07831f3c00052501052b01bb98c0f69dfeb57386bbf6da8d09a5db90db03eea1ff01d2bb0783061c002255010990a2b6b193bbd310dd809ea4ab9b04bcf388ac850cb8d18b05a28106c94901080000230006060103060200040801120c0103060200110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block52 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 17 524 0x30602000a01d1011401c9017704010300041401147c01750100047c0101e1d2b1bec2f903f2fae6c5df24dcb8e92b8fd935af450618000e3f0102e9f1ac89c6cfaf12ae9bf3b487df0fa5f3eadb830f9afbb1b30a81cbe304a09302970908000027000a0e010a34011601f0016904010300081d0179010005070178010006039e010802cb011201be016b040100006b9d8688d8c69704ae9ef8ff8ec30db6d1d2feb919dfddedf116ea838f1ba4cb03b5130800000ab1ddf685f6f510d1b893aec510c7f7e5db618baf0186e5631d0908470008029201379a87e5fec0ad6b8cfabda1b9038284f8a49101bef8f5f30ea0b30eff21010820000833011c94a9f3e7d1a30bad94dfbb8112bdb7f98d0bcae5fd089ef9630600001d000c52011801bb010634015f0401000003859fc8e9b898ad04819fd8aa81bd06b5fac3c2850392b9bac350e2e944fd02a9090828000608011401c1016d01000577016c010004770104ee8cfe8ba4ead9119a8cd580cab90ae59c88e8dd0ff091e0eb04c49ce30bcad757030824000404010c7c010694b3f8c0ffe50eead7f290d303bb97a7b951f9cf0184a1390600001c000a580112500163010005070162010008500159010005410158010004410115b6b3a6a98dff0d8fc79cfdcf1dfc829da30c9bc7e1749d5d13030800001e00041a01030602000c01010613015b01000507015a0402000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block53 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.cons zb25Block52 (.nil)) 22 483 0x601960119ad040cdb05000531010cd60403040014680106bf04010400050701890100053701088804048902010700045b018401000637010c02810105b9040104000f6b01d90100065201d80401ef020100030601ec04040d000410010c5a01053001ef0100060c01050801af0401030005070187010005080104860200080199010502b901bd0100064301bc01000863010b6101d501000a01fe01094d01f504010300091301e30100061301e201000a130102e10200061501e00100061501074601bf0100064601be01000a01890107210108019d0183010006029a01820100112501d701000a2501029702030005120196040203000f2001c70100040e010912018b04010300060186010837010287020008290101f70200066301f60100066301117501d30100060e01080299010614010601ad010753019701000653010e01bf010d47019101000647019001000701b7018001000c4301156e019501000648010f7001930100067001920100047001122d011425017f01000626010406010e4c010d44018901000655010413010c3c01018502030005250184040203000636017301000507017204020300040e01030602000c1201018502000622010a1101750100081c01080b01670401030004010104070151040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block54 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box) :=
  MK (.nil) 19 684 0x3060080030606000a04dc016b040103000c5b01690100057b01b4efb39eeddaa513a6f8d9fa87d551da8993e2a3019eabfbaac74eafa9bb07f0d302eb1f24000905d90107a9a0c5b790930ef5afccffb102e4e0b98f63a1b3170117000701d0011204e0011876015f040103000a060106490114470163010005018f01620402000006cfd5faaf8782b109e7c1f38898ff0ca89edbd3d305c8e9a9ef1da9eb1bb55d0326000d01e80116018901590401000005ced3fdfbb9d9b103d9879dbd9bc102b7e3b8c0e37c99e8ab0599b501d123000701a0011645015901000502b80158040200000d8fab89f09fc911e2e6d2c5d94be9b68929d6b319b10b031d000661010606011a03ff0151040103001203ea015b0100044201079fcfa88af6e2e711efcaf3faaac937b39cbe9bf5338980c1d905f2f49b38b520000702f7010601f2011003a801530401000034e38fe1c0868504ec84c4f784f105ba9cb18c8722b7b0c514a5df43a506000004fae2fb94b0d704d094eab99b0eeba891d502f7c7fd01928503b53d034200092d0105f6fb89c38fdcbd1ffea98dcf90d367ecf8c096e33497b583c934af9bf917b5dd0fdd0b08250010080118028e014d0202000442014c0402000066b6adc6cdbd02f5a4fc85fb11acda99ff1edda5c706ca8b03b5210b03220004730111ba99b5bdf131b490d38154a7fe891ba8c533e947091600060181010601c6010c77017791dde6cfaaa905a1bafbda93cd0884bf90baf901c6a8acf727addf52cb631b08000019c0cdc1c1b3ed50e1e79bbcdf4a8cf89ea10bf4c8b301f99d0ab3210b09010a430008280113a293a8f5c9c323a180dcc1cd01ca89caea8d01819ce9d30df29107c11f011f0011310106a3fa8be0c6b08324fcd6bedf9ee501f9fcf584f7789fecbb1bada73b91790b0800002300161801030603060400190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block55 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],87,1⟩ : Box) :=
  MK (.nil) 18 565 0x30602000a4101155f0189040103001202c0010185020300052201840100085b01061c0113200187040103001039010d2f0181040103001001bc017301000507017201000801be010c01ca010185040104000a018d017701000501950176040200005f8ab8eac1d8c502c19bb39df1b901c6d081fff70282eaf6cb4d879d78c903b50b03010a00002b000c01fe0141b7e9a4fad68b07ffd7a9a185871ac592ba9fe554c3b8b722b3d94da13d1e000a260119cf97dcaff3e50caea1ccaeeb13a99cdca316d0b7a516c8b917eb2101081e001201c801690100050701680402000005000c019f011003860177040100000b89b9c28db0cb198ed5d1ad8f2ef1c18df50b92d8b30f968d01f306000001b4c7d2c480f59503d8bdebaf9099028c81f7fad1048e8dfaaf03bfcfff0483f15d030847000830010280c787ddddfb05cbfe9cfec305e7f5ec970db588b70cfea516b71d0908000020000a12010a01e5010a01e1011401d9016b01000507016a0402000005000801b2015f04010000019b80c7efb19d8f06a486b6dbb6c115cab8ecc5bd21a8b79eb30cdbeca903b89b634308000042d7ef9abee7cf01fab8c7ccdecf03bedfbabea502abf79ad90192f6cb02b4a707ff1d13010a51000827015ccb9fbaded0a303e283cec0f1bf09e6c8bed0cb0bebd9d6c516a9c90297061f000a5d013adbb5c9eca6cf0595b5ccaa928304d597b8d5b102e2d8a3870285c8d135f54313082200080801062001030602001a0101040701610401000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block56 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],71,1⟩ : Box) :=
  MK (.cons zb25Block55 (.nil)) 22 551 0x106b0114010006230114f2040ad105000523010ab9020008460108019c010cf302000523010cf20406bb02010700041901b9040403000e019201068902030005220188040385020106000408018401000a038a010c01c60106c704010400083601089304378bc89fb580dab969b193c1ffe1b50cc7e183a7eb0284f7d9d357cd8569eb51010803012700044c01890403000005000603a001078d02000c01b80105bf020005080105be02000a019301094901db040103000c039401049d02000653019c040203000d1001f50100061001096a01f101000a02ef01075801af01000412010d6d01cd04010300050701b9010005080104b802000848010501fd01e101000601f201e00100063301093901e9040103000a2301056e01c1010008270102d9020300051601d801000e6c01070e01d10100040e010801d00102b5040104000e01dc010701b801ff01000601b8010c0284014f02010003064b0404090008018d01054b01ad0100061b01ac01000a1b01095b01a50100061b01a40100081b01061701054001ab0100061501aa01000701810180010004130101a70200062b01a601000c019a011741018f01000641018e0100064101061001052f019b040103000c5d010a76010f2e01950100062e019401000853017f01000507017e040203001525019701000625019604020300060601041701081d0108170101830200050801018204020400061c01080b01710401030004010104070157040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block57 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 21 650 0x30601ea01960600052401dc01960300041c0102890193008206001002d3016c690200055c01d50100063701d4040203000b028a0199018c0300043501144b010702ca01d1010006018701d00402000005000701d501b30100040a010501cb0198018b03000579019701000801cb011703bf01d7018a030007018101cb040103001105a801c30100040a010602eb010b03b101b104010300050d01aa010004150101a90200060801a80402000601bb01920188030005520190018703000428011803a001096a01e5018d00820500050a01d501000902da01cd01000d01fe018f01870300042e010195018a00820600140195010d019901b4018200820500041a011101d401ab01001002fb01092801a70100061501a601000d03c7019d01000613019c040203000903fc01990100063d01980402030009530191040103001801bf010f02ac01bb01000601cb01ba01000601cb011201c901095201b70100085c010558018a018503000e58010d028701bd018400820500071a01b3040103000b02b701ad0100040c010701b101a3010006028d010446010401020007280185018203000828011601f101071401b801830082030607000c2b01019f0200066c019e01000e6c01120293010901aa0197040103000842010e0184010c3201062001051201a17c00820400070188019b0100062b019a0100062b010629010a01b701072c01950100042c01018f02000615018e0100086a010548018b01000648018a04020300071e0185040103000601011063010520019d7b0082030606000852010a500101890200060d01880100040d01018502000508010184040300050c01062a017f0100050b017e0100040b017d0202000411017c040203000a010106040103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block58 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨97,1,false⟩],127,1⟩ : Box) :=
  MK (.nil) 19 500 0xd04ad01f701000701ed01ef0100067401ee01000a02d7010f4501ed01000a720106dcee86c2ecc6f909fdb5a7e2fad10483fccf89e710dc8de304ace507bd1f010821000810011101e501dd0100062d01075601c10100062d01c0040203000618010414010b03c101c90100080380010501ec01c50100062901c401000829010823011101b201b90100062301b8010006018d010d1f01a304010300050701cf0100066a01ce040203000d4701cd01000802d00102a0a4c68ffec5ebbf09edb4a9d4f7f193048eace3a7e5e1028aaf8bb1a91ba68f990f9fb12dd1211f0b2a000901b1010b01c801c1040103000902e701ab0100062501aa0100042501060201133c01bd0100061101bc01000611010d2b010606011b01ba01a70100064201a601000501cb01f9a1a9b2cde9930ebbdbbfe4f58110a59bcb9af70ac287e1fd01c7eeff0f9b210b03010a24001143019f01000643019e01000843010941018f01000712018003060300072f01ad04010300153501a50100063501a401000a0181010525019304010300040601030602000417010c0101054c01a10100061101a00100084c0101910200063b01900100043b01049c82c0adc1c9fb0f9e9589daf6ed26e3a7b3ffdd04feaafca16fb6e501a1d302eb0903010a2600081301018b0200050801018a0402000003060800090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block59 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],97,2⟩ : Box) :=
  MK (.cons zb25Block57 (.cons zb25Block58 (.nil))) 19 421 0x404010b3a0185020200053d018401000823010e6101052d019f0100062d019e01000a42010703f701b50402000702bc010a3001028f0203000503bf018e040203000a510101e5020300051801e404020300061801061401093a01f10100111201e904010300083901071601d9040103000e6e0105038b01bd040103000419017f01000507017e040203000404010661010c01d1016f0402000501940124bea59febdfa93aa6e8afe5e70abbdfe0af01dca8a770d5651303081c000c74010e0188011766018001000a01be0159a69c80d8b5e9a73dccc7fc8bd1c50295e8fe879b59d6e1930ffbe917fd3b03082100141f01650201000005000a01bb01165a010a10010e7d012e01011201ec010602010a64016867020004120102ec019f00820600051d01da019d0300040701019f7f03000a53010937019b01a003000415010e3f010182730300040c0105160185019203000852010a4c01029a019504000406017e7100820400060c01083401062e010842010a2601041601776e0200040801061a0103060200080c01030602000a0e016c6900820400080a0103060200110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block60 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 18 476 0x4270101f5e29a87d8edef02c98b84b2c9a103e2cce7b0c917bdd487198aa10acd1f090821000e02d901065b011201e3016d01000702e501800100043c010e01c8016f0401000012e68194e99f9ef37ed0f3cfd2bea165a9deb3a4e10db1ee9edd03a895eb38a90326000c01c6010edf9cafb9f4a8b71dbc9bf299dd832ba286e1e7c106bb889a8525dec51ac702e93922000903a30105a7f49ef1c2f3b504a4ffe3d993f503bcd081d983018bda91e969cae569eb059b2113012400052401439199bbde98db57c785eef6913080c4b3db11a6fcd50be0db1fe76d210b030a2000220182016301000601820102e3b1c0adfc91e908b783b8ee95eb44aeb6bfe50b99c9a301cdf9210b01081f000a2a017e9eb4fd96cfd571eaddcf9d973db7a4d6fd0b95efe108e3c318f9210b03010a2000060801100188011c018a016504010300062f010f9af2e2c4abcccf338ed1d6e2e38501bafcbd87cfa732fc8d90a9039ed98d0399c5631d0825000a360102bcd2c88bc3bdf71093e6dbe79dc506dcc0b9fbf101ace2b8ff05f9f7029713010822000401010a7b011e460106530106220142b2c0c2a3d3e70bbcaee190a10abbdfe0af09ebda853f9b6109010800001e00202d015f01000507015e04020000030603060900270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block61 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨89,1,false⟩],143,1⟩ : Box) :=
  MK (.nil) 20 366 0x30602000404010844010b01a7018501000608018401000f018001e701000c01800102a10200062d01a004020300107d01051501b5040103000b1501a90100061501a8040203000a6801028f0203000529018e040203000f03c801e50100064f01e40100064f01085101029502000612010b5d01e901000818010414010b029901f704010300061501057101ef0100064701ee01000c01ce01237a01dd0100067a010901e801c10100061701c00100061701041501056101cb0100061301ca01001d130101c50200063b01c40402030010018601134a01b90100064a01077001a50100060801a4040200060701cf0100066101ce01000761018001000832010c3601091001c104010300061c01073901ab040103000a06010c50010b4a01bd0100064a01bc0100084a01053c01a70401000001cab0f5bd8589ed05d5db86cdf902ca83a89f01a1a19f06c5210b010822000404010e1901019f0200050801019e04020000030608000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block62 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 19 640 0x30602000e05d0011c03dc017704010300050801800100100489017b01000511017a04020300081d0179010005070178010007028101073a01160387016b04010300041b0142d2f489c2f0d75d95c9aeb91ec7e5e9138bb71baf1f0617001002bb016f01000507016e0100080195016301000501860162040200001ae0e0f0c392f19f7e9ed4e892c0b90f8be4a1949308deddfae10697a4ff02a181028528000c02c00115c1ece7a19cf4c353b9cce9ddfbe31cdccfaabaff0a9084aabb02ccc98757b703b52109010a26000a01bc0107028a01055301190292010a01f3015b01000507015a01000701ff0183cd8cd5928bfd01b8ead8c6e2e501b7f785a68b4be581f702c4d102a9061e000e02cd0178b7bfe4a5e2897cb5e6d3c2e90380b4d4cbed13bdd0f707e5f91b0600000dc2acc2e3d2c3fb12a9cb8b9cd8f9169c98e2efc307cbeefaf7048bb5bd02f6c106c5090843001c03a5011801f00165010004730101c0d79cb395c0d709889980b5c59d0a9fc5f9d7911facf79d1ab5f312e745090821000a08011e019c016501000507016404020300067101061001107d015b0100047d0110ac81b8f39ac18b5cd0e5f8e398cf74f0cd84e1d70fdedb8d8d07e789cf02b3b907c11f03010a270006310102aabd9de8dc889b02d3edbbccb9e3029b9fe58d854a8a9fa117e1f7148d2109082100060c010a01ad010e01a5010c7f015d0401000022d88881fb91bd03a5bbf19e8b03b4ae8bb57de5ad72e30b09010820000c6d0101faaeeffce787cf16fdc089ccee9355c5c6f9c3d30dfdfbc9fd01d0fbdf69eb633909010a000001d8f7afc5db88f346f2b6d7b6bd04dc9ae5815daa9527d11d09010843000e0c010c0e01030603060400310101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block63 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],161,1⟩ : Box) :=
  MK (.nil) 18 376 0x601ad010841010a27010401000601cb0104b404029b020107000418019a04040300087c010d018e01f7010012018e010508019b01000701cf01850100063d01840100110182010b028b010b3f01970100083f0105029b01ad0100060801ac0402030015018301e501000857010945019f0100122d0102b5020300051201b401000a028101071801a7010008019b010f2c018d01000614010d02b601e30100082801046b010a100102a102000410010b3501f10100061001094901e9010006250105019b01e90100066501e804020300064001091201d901000612010b01c701bd040103000f5401f704010300064201080601067d010c018501051301e50100061301e40402030008620101c70200062301c6040203000512018003060300076101dd010008610101c1020300055001c0040200000697b8f0e5f2d18d0bb6d488eec4830a919adf89cb03dac688c132b9b711c1090108270008040104060106160112010104080101b504010000030608000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block64 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],89,1⟩ : Box) :=
  MK (.nil) 16 487 0x30601d8c4b79ffa82af0c92c28d9687d519c591d99c9706c9bdfaaf06b386ed0d80c725c75d03010a29000a4c01086e0116048e016d01000566016c0100046601029baab0d8ce99b15bb2ade8ffa533e6bab120b1b5288d450619000a2e0118c5f1c3be9eef20fab7cbd1b70998edeed303cef4910294c502850b031d0005670106019301100199016b010005019b016a0402000005d7a0e6e1d4991daa82bfe4d368bd83b4fb01a38abcb920be8f0f9b21000523015f97e4e18d93f501b58680dec2ef01d2c6adbea1018298fa8f119ae907bd0b1f000a7a011ce38bfe838acf35c3cffbaecd4accdea5b518d8e8d511e59704a7210b09010a2000060a010c0801147c01610100057e01600100047e0117f6939df3e58cb51abdc1ba8a90db09c2f0de88df04b9b5d5bd11a7dd1d130120000d01c90110c2ade8cce0cd910183cea69dd998d970fdae90fef102e59fd79702d8aeaf11f3090108240004010108040116018d0163020200044901620402000071dcc1aca6c5e704b8b5ebaca8c504b888aef0f30898c8ea9170a8fd638163390800001decd398e988b10c87c2d8adff02abb6879d01d1fddd02dcd71d13014400092c010e90c3fab4f9faaf1baeae968eddaf19d4d59cf1db08d2cda69104cfe2a9058d97611308000003062800150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block65 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],179,1⟩ : Box) :=
  MK (.nil) 18 511 0x601c7010858010e02ad0106d70403af02010700041701ab0403030008018d0108c50404a30202070006018a0105d5020005080105d40200062d010b02b101e501001201910104a3020300054c010b03f401075201fb0100086401052a01b5020200052d01b401000419010d01f101d10100065101d001000a02840104c1020008018a010626010901b201c701000612010b4c01db040103000a30010701b301fb0100061501fa040203000b02ce01e7010006018b01e601000c02ce010f02d201c101000614010d02be0109400136bd92c0b0b0e2b35bf39ad7e4b6b301bcdcada4baff19eee9d1ed0fffa3830be1f125ab0903010a28000a0101050801870100063a0104190109018c01df0100061301de01000613010579019b01000629019a0100062901050e01cd0100060e010701b6018f04010300050701a50100061101a401000411010576018f0100063f018e0100063f0114d8acf2af9ff19b5be288ca818ba9028cbdb4bf828f20adc4ded109e6f0d50be5c71bb53913010a2800082701028d02000637018c0100063701091201f901000612010b7801d5040103000a480102a3020300052001a201000833010a2f010c4301028902000a250101e1020300051201e004020300051201800100090e01ff01000d1e01d904010300060101070e01d70100080e0104080101cb04010000030608000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block66 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons zb25Block64 (.cons zb25Block65 (.nil))) 22 409 0x1b30200063801b201000801f101790100050701780100087401082701114b01970100064b01960100064b011801d50105270185040103001046010d1f01810100061f01800100076e0180030603000e01df01061b018404020300062a010b01c401830100053501018202000e43017301000643011801d2017701000507017601000801e201690100054c0168040203000c21017704010300060601060181011202ac016b04010300040a010a029b015f0401000059060005018701580402000064feb2b385dcd11f948880d9b906bf8be499019fbedb3db161091f000e01d901018591c48accdf9302bcdff2b1c2e12ac8dbb4b908fb9a9f07b8c308e11303082000060a010801b5010306020010010114018d015b01000507015a04020300064701530201000001a1f08087f0a8e354bb9ad2a2956ad0e196b101b1a3aeef0a83eb02a90b030800004efdfdcee8bddf0182ea9ac6ca831dc2a5b9d71184d905c7090641000406010835011f81fac6a1e4bf1ab5c69ea2c10ae3d3888501fe989952cb04810301081d001001010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block67 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.nil) 19 594 0x3060080040006300153fcf382c3e0a9f50195c7eadee5cf9702ce80e6fcbdf5189cc0969929d6b310db21000503ec011e2b01650100050701640402000526010650011a4e0163010005730162010004730105c4bdbaa9e4d19f06a88fdfabf8e518e3d99c86f371c183bf52d2ff1aa3491f000801be011004c8011803f60159040103001601d4015d0100052c015c0100042c0104cdf4d2e3decf35aa888c9d07fcd2fb57f55d010615000c038d0155020200044b01540402000043a6d3eddf88d101899ea9a284e113000501af0105a4ce8107d9f910db63010800000ad4abc7ddffdb11a3e4b784993f8ccdbfff3af2c89f5fb6b121d301ab0903010a2f00083d0106fac48f8cc8c3ed08dec3c28fc78f0dbdbfd1efb30df9a3f7cb0795a59d028fbf02bf0b09010a27000404010801d701080283011e0281014d020100001d8e9bfed3b0b98b20aede9ca8e9e12786e6d186bf15f08e9dab13939eff01f99d04a70903010a00002e000801830116b4c2879c92c518f6f3b9c2fb2fc3c3c2bd0b98f9d10db5d1211a000a0181010a98fb9c93bda0b52a8c9de7edaaab6cebcbcfdbcf6c9fef9ff702859ecb01a9b1630908000001bbc8c0eab4e8a6f703a2bf8ddaacaee90e9ae8d0f0a1c7019ae4ddb29106c594cb04a7bb04ed17084f000801920106c6ae9da3dfbbdd07a0aaa8be9fa907a9fcbee8bd099f8fa1c31f828764f91b012100055a011076010658011656014f0401000005b6dbffdfe8bedb05bdad80aaa9990becd9d58bd50bc2e684970b86dda50cec9b08e109082a0010280104020116160103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block68 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,2,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],97,1⟩ : Box) :=
  MK (.nil) 17 477 0x3067defefdc8ce182d50296a4e2bea3afcf1dbcaba8a8dd0b80aadeeb05ffef8b0390ab05c90b03010a2a0007028d01a4eb98a7d9b49f05a5b1eda9b7d502b9ceca8ec101c184c1f769819570d51f090821000e14011c0283011021017901000421011c029601770401000009a0d9aabcd5a50bcce3fcabff0ca68bb0ef01f39cbd60ab1f1e00054501019c83e3febaa4af07ccc795b2bffd06b8cee3a7db76bba6a104d4830589171f000a400101cff8cc8bf1a501b596899fe14cc6b8eb7fbbe702d5211700054c010bcca3b59bbaa7078d83f6f8f70582d8f4b10283e7bf4f996d0b031b00072e01086a0101b7b5b3f2e3a7b3cf569bf9c1abbfd502d6f696a6d91d8cc6cb74cf63031e000e01d101160280016b020200040b016a04020300080c010c25017b040103000601be010a01c2010c01ba010601a0016d040100000186b9ccb6f4fdf520d8b181aac351c0faf98942f7f0d931d8b343c95d030800003be8c496fcacef12888a8488b9279884b49b2e99afbb02a9836321094200092a014db19c8293d4cd02f2fbd38f8f8908f5f8d7eef30481978ad501dfb0b51aa3572000042d010a39013189ada29ed5e1048bb5bd95aaa701bbb0edf39172cbafd92e8fff70d501f3010821000c08010306030604001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block69 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],83,1⟩ : Box) :=
  MK (.cons zb25Block68 (.nil)) 19 481 0x66601061d010b4301b30100064301b201000a028a010755019b01000855010e019d011372019501000649019401000449010404010306008004001201010525019904010300082501134c01970100062901960100124c010f23018301000623018201000423010a57010d23018d01000623018c01000832010a019b01092e01870100062e018601000841017501000507017404020300066f010e01e501018902000514010188040204000a01e40179010005070178040203000e01bb0169040103000601b20161040100006d9586e5b9b7d30394fc84a6d5e1068f8bace2d90289e5bcfd2cc2b707ff390925000554010a7c016f0202000444016e0402000004f8b39dd5f5fb12f789fdb8c311e485e3d70fabee8103d7c56513030800004bd3fca3f0f9fb3be687dae1c91cdddbc5bd03d0c0e518bb210301084000082a0104dce5809dcee28501e5e6b5e694f101deb794889969a388a734c1b7391d0005040108120108570110018101127701630100040d01082e01590100046a0132e09adff5ea913895cbe18da501f1d18a8b30f1f12aef1d1301081b0006080103060200062a010fa4f4bf9edfeabd21a5ddbb8281b109a3d7e7a5c303e1f1c3dd10d09308ed67010822000812010e01010407015b0401000003060700070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block70 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],219,1⟩ : Box) :=
  MK (.nil) 19 548 0x30636fb04000501950136fa04249b86ccb5dffce902b095e8c3ef9a890391eb9dd1d2e3029ec4d98f9d01c5fecfbf02ac92b901ecbb06c517010a0332000434011bbd02000a019b010c01b10107c502001001c90109dd0404f70500061601ee010006160104120108a304049d02010700042e0191040303000a01970106950203000558019401000c029c0105028301810100060283018004028104000519010280040404000507018901000501d3010b880405c5020100030605c404040e000601b801082a010a120106d50200080188010918019b0100081801081401071201e901000c02850105018801b701000801f3010a02810106a4d7ecf5f680a304a2b7d6c181cb0ffe8e969d0888f8d93aed5d030108000020001002fb01094c01df040103001102bd01e90100083801058f0200050801058e040204000c01820104a3020005080104a20200083601076d018d04010300091301f90100061301f8010006130105019101f70100061301f60100061301055901f30100065901f201000f5901cf01000612010b01aa019101000812010801a601039d02000835010631010e019c0102ed0200062501ec0100062501096301a304010300062601051101db0100061101da04020300063a010299020300053d0198040203000529018011eab58d9ff38ab90895a6fc97e8dd038bf2cd8cc13ebcaa930885b903b51d0908000024000a2201070e01950100080e01040801028104010000030608000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block71 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.nil) 18 719 0x306008004000411010801f00167040103000a06011845016701000557016601000457010190f79da78dd9ab01b68de483f3db01d4fab8b6cf63bcc7cd05b7a9631d000501c4010637012402c9015d01000507015c0402030006060106080106590110410161020200042d01600402000003f780d3eee9e39303c19ee7c0f6bf02caa8a09ed90186f7988320e6b708e1240005038d011a02aa0157040100006b8ff7a0b7db9902d9a4c5f6af8501c3dcb79f8b74bcdecb0ba68939130108000019ec87b6d9b29303d3f4afd3bf1e8796e701e08507bd173d0009470125f2e58ec5d79705abc7b3ccc4c90add9980b7fb0ec9d1b0d306c0beb1288d210b21000502890101c8afa8fcf8d106c5e69aa7bd01f3c4e8d73da8f704ed0118000a03b901c9c786b2c5a6bd0ce0c6dc8ad6830282bad599b101afd9ba89518af729b579032000150292011651014f04010300041001030602000e3a01590100043a0104a4cd8afa82adaf3cfff8c6fffd38e992f6fd07edc9c91bb513061b001601b101047001510401000013cfe5d1e6aea34be694fde1b734cfe2bd814b9ef8a5379f9f10d50b0308000002abf2a6d698d1cf02e29c9ac48eb7069bb8cdc5ef0390f5f8a91d9ce3288d791d09010a00003cbf9fb3dfabc902b794fca1fbf901b2c4c2caa101faccb0ad36bae12ef339096b00072b010701cc01e9c7e0bed1cfc949b094dce9db35be8ec5e306a6b7bb05f9f712e71d011d002101d0014b0255cdc9f6b9d301d7aef1ee9d4ae6e9852fb2890185b901b1090108030200004eb69f8989f8cd03e6fec0abc6ad02fc9ca789f731ececc303e4f906c921030800000ac78b94a6bff714ddca8ce68701e3e9d5c501b08f8770d503065d00042601052801da92dd80abf113e4b4ccc0d528a98996910690d5e905b7a905c903011c000b2d0102b7988eca81baf30bb691ab81aaf10595f8c6acd905a79ddeff01d6d3ab0bdd630b080000030627001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block72 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 19 813 0x4020112029e010185020300050299018401000607bc012df8aca98bfcb4c76ea3d6d2d8d69522d6b8a1b3f906dbc9b6af01fe989901d8e9059b090800002700085001185c017f0100045c0101cfa0bde6e8a0e10b9cbecfdbc9a510d9bed3e6af22e48ea0cb16e5b6cd07b9bf1589630b030a27000508010f0696011c02fa017d010004550104a1e3a9eeeec3118f9d9ba5d90296cab095018394dd528d47030108000041baf299c4f8e12b8bb5c8f0f151f8eb96c73d99d2b127d5870acd21170800003e001219016f040103000602820110028c010181020006028b017301000503db0172040200000182dcbbb5b0cff102a2dc8cb6cd970389eca5a4d905fac8cb08d5f765092300044f0133a4c2abc7bbe302f2c39ba7efef08bd91d18bd307aebbf6b502a68db10381e7068d1b2300090288016782e099d399a504cf9c8292f9d302b3cf99faab018689a3a508de9712c1451f000501be0187adf28eeea303a8cf9fddcd02e78ed9a36cbba304ff0917000903a10138c8b1f58c8ee52ff5a381f9f928c3ed9c8f0f96a0cf05dbc102850b01081e00082f011f80ea80a1decd48889e9ee1d301eccdace8dd3c9db4850eebbd1ab36d03081f00080394011a01ce0165040103000e01bd0173040100000f9be4f5d4efdf07df9bd3d1a713bd86b09b0ca2a0b709db9302970b010800000293ed909b8283b56cb6abd0bdb331df8ff1c515a1afc511ede50ed90b034300095501059dd4d5c6c08ae30cd8b8f0bde6fd5ce991c3a114c88b870a96fb068f1d000504010c01f5017bf6d6d6dbeac34cf4bf9b98af01e58cd297c50dccd6a90484db07ff3b091e00050184011a01010601aa016704010300065d015d01000501bb015c0402000072f59ee4e890ef01a4a7c986d98b01b5ae93adb51f9bcfd9288bb508e1210b03010a000017b4dcd9b4d5d5c701dadb80e5848fcb019a88ba8caeff028aaf8bb1a917eab5fb02b3b903b5470851000404010869012fb080d2a1e58116b68ebbbedd0bb0fa81fb0397889511e51f1301081c00041c010d96c8e1c4ddd305dca0fc84af1eefbdf9128ff53291210600001a00042001030602001201010613015f01000507015e0402000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block73 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.cons zb25Block72 (.nil)) 23 496 0x1061010bf502000523010bf404068102010700045701fa0100083c0108680108e7020005080108e602000c6a01055101fd0100065101fc0402cb020100030602be04040d00062a010a03b501050100060f0105a60403000607010601b50106a602001401980104cb020005080104ca02000617010903bb01a301000608010702fa01091501d50100060801d40100062301097f01b701000b02e501b50100060801b40100061501073201810100061d01800100083201053001b10100063001b00100061d010404010b2a01a7010006018a01a601000a560102c90200064301c801000c01e6010565018f0100040e01091201b9040103000a01c601051101b501000802f3010201000676010201000576010f02a201ef0100061101ee0100061101110291010901b101a50100063301a401000e01fa010e01a5010f2d019d0100062d019c0100082d01042901083701116e01a30100065101a201000751018003060300072a019f040103000c01880116010105150189010006018301063f0101950200061d01940100081d010d2c018f0100062c018e040203000651017b01000507017a0402030012230101910200050801019004020400060601041801030602000e0101081e017d0100061e01060f016f020200040b016e0402030004010104070155040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block74 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box) :=
  MK (.nil) 16 661 0x40601060801065401103e0161020200042a01600402000004cfdfec9fb4feb502f9addb93fbd30383e5b8c8cb4aa492a90fe6830acd1724000601cb011401db0157040100007ed58ee9d9eb9b18a7aeb4928106f0b8f38f0789fbfd0ad6d50ea51f090800001db99df6fcb2d94cbafdcdb89136b8ada5ad52f0cce123ce9b37e31b41000a038c0132a7c5b5f2f3ab50aac393e58d0199bc9cf9ef01e4e2bdb966b6c51bb5451e0004480102a6c6cbc8c88507000602c8010bc8b18dcf0ad1bfdb29b51b0c000503aa01054a0192b68caadde9bf05e3b0c7d483ad0683fbb4988506e9bad38101bcf59f018ed33b21000803c00122029a014f0401000033b79bf3d2c1910da2839388f502d6d0cbfb04cfe2a90cd1b71bb501cf09080000078ff0e595c18ce717c18ae2d7a6c503cdd59bc8a904c0cfeee704cfa4c702c5875701080000069badb9b382ffc715b69ebcc7c3f1098aecf983e704f2a3ab8d02c1bcc102d489028517080000058ec1e0eca8dca71ad98c9dcfcebd44a5908d8b8376c891d8b74dedd3df01e5dda94da17917030a000020aba4bad4f3ff018bf3e2dcb1f301ccc9cf9381019cc7d6e30d86af1bb5790b03010a01c0000a3401082a0105e7e78bcff8e0cf04cdb5facecee107fa81bb9acb07d8d9fdad79c8e50cb90b0121002301cd010440014b0401000002e9c286f5fad70b8ce9e2ef9b05b8e6f09f42ddd125c743091e00043e0138819c8ed5db01ab8cfbece908bae9abad0490ad9502a6c563061a000842017bf397b3ec9304e49fd5c3cf02e092c09723ce9b08e121130108000010a09baad29ebf1cf2b1bcd4b518fa83b5cf29fcfea102b4a702972138000c290103e08e909f82e4cf01f1d3cdb6edbb3cb1bf81f32196c0db6381068f0b03080000030623001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block75 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],93,1⟩ : Box) :=
  MK (.nil) 21 697 0x602011004bd01125401131d01950100061d0194040203000601010d0287018f0100060287018e01001203d901151e0191040103000e0288010d03af018b0401000005acb5d994a992ef0bf9959f97949b04de92f2e8c703c4d8b5ef01d7e79708f745030800002a00067d0108060106360104670101b08ac692abf1b2cb28f3e8aba4f4bd11d0c1d3ddf506ba88b7fd54ebd901a595510108000026000c0189011401011202b6017b01000507017a01000801f30110500101910203000501ee01900100044e010c81888dcfa0c0ad1ffb8b95fcc7ff2990aa86958105cc8fdba103b9a4d505f18903b5210b010a2700065d01160184017f0100050184017e01000502b601fad1cbf4a7e4e502d8fba7e4f3a905bacba3d501ddb1fd52cb01ab031c000602dd0110018b017b01000868010fe5acedf598c3e91bca92c2a0abc30484c894aac30193e5adb1018ae1a701d7e502d54513010a27000601011001a1016f01000507016e040203000c1c010c24010185040104000606010416011664017f01000464010ea9ecbcbeacad1ee9b4998cc508eaa2d1c11195989d09febf1fe7710308000001fff8f4d6a0f8f905e9cba3cceda10fadbe9f95a519cbef9e9102ccc98702fdcb03b51f03010a0000034a001101de0104070171040103000657016501000501d10164040200000194b19ccba3c9b708eba18088f8ab1a82c7c2b48903b4d1b1d501f88bb101e7e367210b030a000039f88380bacde128e2a2deadbb2dacdeb9c30994dff707cf9506c91d014a000929015eefd0eceef0eb03a4dfd0b1dc9306b59b959c9d52badfaf05f9f71bcb01f3030821000a6001449493f2fab9dd37f3f9bbcdc96fb0afd3893eebed9303b98f01b10b01081e00041f01098fef8efe85e120e39e82e3d347fef6f09f10f9e8c12083ff13061b000a0101061301670100050701660402000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block76 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],163,1⟩ : Box) :=
  MK (.nil) 18 480 0x40101060801060294010183c40441e3060005640141e2040404000e01da010a01000603a2010ac20401ba99c7b085f8d70aefb4ee89c0f305d1d7bcd7a37286dadb16d18709f9172200075d0105a1040404000601b6010a0192010501af018d04069304000601af018601000a3b0112fb0433c6d8ed98cedf9302c299f3b795d0fd01e3acf6cbddab2bc58eb1a502d6a29307cf9507ff0308032b0004160109bd040304000801dc010e8f04078b0500054301078704030400060191010c01ce010817010801000602cd010801000b02cd01093501810402cb0400051b0102c004030400062b010cc50200053d010cc40406a902010700047401a204040300064301071001fd0100081001072301b3010006230104210105ab0200066201aa0100087501000002000552019f01000a770104b5020300056401b401000a3f01076001970100060c0104080106b70200044601080401042c0108019401058b0200050801058a04020400092501c30100065b01c204020300062001080e0104d304010400064901053b01a704010300053b018003060eb0efe5ea96d3fd39b8a9e78ed503f7a4abcb3befd304cd090301081f000d2e01a1010005080103a0020008110102f5020300051801f4040203000410010d010100030602a9040100000900 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block77 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box) :=
  MK (.cons zb25Block74 (.cons zb25Block75 (.cons zb25Block76 (.nil)))) 24 623 0xb02d4015302010003065104030900050701e30100061501e201000801f20105029601bf0100061b01be01000a1b01093101b50100063101b40100083101042d010a01bc0113019101bd010006019101bc01001101ca01b70401000008f08bdbb899e7b717acb696c1adbb0dfd939ed6af03a095cce302d3d18740ef01f30928000702b3013ff9ecacbfb9b4e702fcb9e7caf4ecfb05bef197d4db930184f1f3d3ef04f5f9977c9f21030826001604bb010d66019b01000639019a01000802e001093901a9040103000c2701072301a1010008230101890200062d018804020300065a01040e01051b01a3040103001003c501018d0200050801018c0200061e010a03ba017901000603f1015d01000507015c0402000005000a150149040103000547018001000411010803890171040103000c02e0016f0401000004e893d1ebccf2c303bdca9ce7ecb301c8dcc09c8922a386973da8f709f9210b2500072c0102f2d3b586e081b92a94e580aad39701c1afcfe9e0bd61f38584f73ae2b08f21a9d305c9172500082301d08dc6f59fb709a9b3c0fadf0384a286fb72b8910287df02e90301081c002e7c0165010005070164040203000806010e4701690100056701680402000460018cb1feb4f3e3e70599bef49fcfd90399d2dd8dcd01a3eecb871abfad17fd630903010a2300065f01060201146101184f015f0202000425015e0402000001df92c8c5b594d301afa0dc8cefa502edee95a10197a3c325c71720000504010408010406010e41011037015d010004370102de9a9185a7a701df81ffb1ef02abb78cb701d1fddd03c3a104810901081e00041001060101080d0103065504010500070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block78 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],77,1⟩ : Box) :=
  MK (.nil) 18 524 0x306008004000863016f0401000005f8e7e0e1ec82892fa48cc2e9e4d313f0c09bcec90486d2e5c50ad89b7913012500082b01f491ecd88c98ff15d4f3ad84d0930ca3d8b8e6b902d1f88ed101a7d99b02e9db01d1030824000e0e01287d0165010005018101640402000004f18ad38ebccfcf03e199e1e4afc109c4daeffe9901c7c6f6d77dd8a30ee324000701a30102bacc889fd5dff703ccfec8cbf5a501efb7d39ea12bcd8f872394d120f102eb1d13010a00000327000702e8010a7101186901630100056901620100056901a8ca8496f3d4e104d9fcf0a0f2fd04ded19fc0a37eacb7d932b9b715fd21170800007487fd88e4a5c1068fedb490e6f716f7ea93e0910f90ddedfd05f79501cf0641001c48015b01000548015a0100054801efaebfc3c8bce30499c29eb0b6fb08e08b96edb959bcfefd1c9f9119c31f131f000742011601dc015d0202000424015c0402000001e0a2b4bcd3ff05ec96d593c50399e092bd669ebd39a90b03010820000c019c0104430155040100000389adc5f0d7870994f8acf69b02989582b92df6cf74cf03b50b1f00041e01428ee9ec8589739bd8dbcb02cb998aad02acf2ad01a2c101cf0301081c00041a01052201f3a69fc5a34afed6ff1d99d72cdf79011000050601030602000a2d010580aab4a6b6e9f504ac8c82b2bebf01b1e8a4f4df76a686dd7fe88137e363210b030a000003062700150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block79 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],107,1⟩ : Box) :=
  MK (.nil) 19 480 0x40201041601092a01bd04010300063d0108500119039601b301000b039601b90100061701b801000738018003060300052101af0100062101ae01000c01f0010d01a401a3010006018b01a2010006018b010702bd019b010005039d01e4f5f8e1d7c5b704df81878afccf03eeddf19bb579ca8297379f9f0a9f0901080000220005029c0186a7fef5d0b1f50992e3f8b4dda907e1f4e8eeb50bb6a7bad31d86dbef05b7a904a51b08000026000c75011701fe019501000619019401000619010b2b01b70100062b01b6040203000a3101172b019b0100062b019a01000e01ba0115018f01970100066401960100046401438bafb5c5979b01bbc7afdd85b302b2b8a9b2d738f0aff939aacb69eb05c90b09010a000025000a6c010a37011360018301000a01cc0101a50200062b01a40100072b010b018e01102701019d0203000522019c040203000e018e01115f018d0100045f0101ade6afe9a0c5a103beb8fdb4f8ff06e480cedd97769ca2cf028dd7a516b701b10308230006220133fbb2fca48d890beae5b0a8b105cdda8cef02fbf5af01f4e102a90600001e00132d01870100060d01061f017504010300060601041201030602000c0101040801018904010400081701061301790100050701780402000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block80 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box) :=
  MK (.cons zb25Block79 (.nil)) 18 470 0x80191010c03ac0143d9020005530143d80421f1050005180121ec040404000801d9010fe4d5040ca2060006018a010ca2d3030006190105029901e5f90401b389060005220101b2fc040305000c028c0117f50200051f0117f4040bfb05000536010bfa040404000a7a0107df020005080107de040204000c02b7010a8902000519010a8804050400066601058404040400050701a90100051b0121a80410d90500051b0110d404040400062b0108c30200054d0108c20404a302010700042801a10100046a010a01e40106a502000a01fa010c7101048704028702010700044f018304030000050005018901d7010006018901d60402e4d395c08acb2a97cceee78d01aac4b9bbb50382edd4e111f2eb09991f090803010003066b04042a00040f01087601028702030005360186040203000618010f4901f30100041e01080401105301028102000c3d0101f90200067301f804020300085e010b2801c70100084801092401df01000e2401070e01d10100040e01091201a904010300052701800100041001051501d504010300040d0103060200051501b10100061501b00100082201040f0101930200050e010192040204000411016b01000507016a040200050a010000000053020000030652040200000f00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block81 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box) :=
  MK (.cons zb25Block59 (.cons zb25Block60 (.cons zb25Block61 (.cons zb25Block62 (.cons zb25Block63 (.cons zb25Block66 (.cons zb25Block67 (.cons zb25Block69 (.cons zb25Block70 (.cons zb25Block71 (.cons zb25Block73 (.cons zb25Block77 (.cons zb25Block78 (.cons zb25Block80 (.nil))))))))))))))) 25 581 0x616010b06b0018701000a52010705ff0185040103000a0a010802e4011a028a017f01000611010d22010603cb01041e017b0100052f017a040203000c01d70175040103000c05ac016d040103000801a90175010005070174040203000a0188016b0401000018b1f9d7fea7cb6db5ace2b5cf3090b6f0e510c590ff0b99830acd210b2200072301089c9cf4d3939711d1d7a3b6bb0dfcc1bdd313df82c30ad6d52103011c00072a0105d9acb2dbddfacb12f2fdffd6ef9530a5ae9cb9c158bf9edbe3099d99c501c3d71f130824000804010a0c01086a010a01a2011603c5016104010300083d014d0401000021aafcfddfedda8901b9c2d3b0d89fdf08a8d58a95b689018fa5d9e4d913d4dacf05f9f707c145082d00040c01080a011601b20102b59bf2999dc8bd76929fb98ee7419cf188d504dc8d8d0180cd631f09081e000c0e012003a00101db0200061101da0100081c01018902030005028901880100040b01530100050701520100062b010c02b0011221015b01000507015a0402030006018b011401b5015901000501b6019dfafbbaddb9db3f819ed9879ce101afe597f792df3d8ec5ffc90af3dfc706979d0a9f0b03010a2700186e015301000501c80189e5ead4fdbd9b05ffc0fd9dd2a30fe9feb6a9a30dbddaa1dd05dbfdb101d9dd02a90b09010a260006019f010c1c011a1201106001091f01a10100081f01710100050701700100061f01082501018f04010400060f01670100050701660402000005000c1401041b01008002001217015702010000030603060900410101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block82 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 23 422 0x80e010c10010c01d501116001a2018100820500072c01e601ab0300125f0104d901ae04001228010c7d01074f018401a303000637010d02a20186750200096a01f4019f008205001101fb019301a203000448010a5801070a01950100040a010532018704010300055f01f10195008205001202d9010a03b2010801b90102aa019704000a160108019301029e019604000a02de010a02f80101e502000601b101e4040203000b3a01a3018f0300043a0101a102000462011803a501073e01d5040103000a01da01019b02000442011601a2011002b101051201ea018e03000f1201e3018c030008019a01073401b901000c340101b30200060d01b20100040d0101a9020300051201a804020300065601091201a3040103000f58019b040100000189020109000406011401cd010c26010c71010a4d017b6f020012310101877403000406017c700200040c01061e017a6f0200080a016e6a0200041c01105201061a016a0100053201706a008204000c1a01040e01716b008204000a08010a1a016b68008203066a6800820a00040a010a1a01030602001201010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block83 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 19 518 0x402010406011803c4017f01000501dd017e0402000002a2e7bfc8efce909d06ca9482e8efb58b5ec198d0d3a30abea3e8ab77c6c14ec3510b0829001a0385017904010300050a01800100081b010e3a017d01000c19010c21017b04010300050601073d011202ac016d040103000501a301a4eab387aab8e904cde5ca81c98757928e97e348e989dd1b908d0ed9061d001601e501710100050701700100085a0165020100007306000546017201000446010b81e69bf3b4848529be94c685c0cf2aafa280dab51af1b1ae8f0680b3dd02d1ff08bb2300067b0112039101670100050701660402000005000a640102e2eabded89ebc5178ce0e49488df45cffaaca5e329a3c3acf908b0f9bf01a89702d5390b030a00003bf2c2c091e8808d01d1d0ffe2918bc301ee89f3d5ea990fcbe3b8af0eb4d7fd0dbdc5198103085000060294011801880114028001670401000003c6eff5eccfcdfb13e3bce3aab5bd2bd1eadfefaf12fc96cca506a08bd111b735090828000c340107018201aab4d6b0deccf504febb80b6e48d68fe8ff3eb23f1d1fb0ea8a308ed210903010a2100060a010a0c012a018a0108fd85e8c4def5d50ee5efe5c7fae907c3f0adf8cf03d1dcc8e124ccd114bb1f0007360101bcfec9e5c6a68902b0fa8fcfadc320c5f1d2e31ca7a2d309b2d30ed9210b03010a000024000a06011416010306030604001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block84 : CB (⟨[⟨3,5,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨97,1,false⟩],165,1⟩ : Box) :=
  MK (.nil) 21 417 0x601d4010875010a01ac01054401ef042cf8d9c7b3c4c6a50188edd3e7f5e1fb028ccfe5d3cadf15f3d7909d09ad81990c8bd303b50903010a03012d00046701b704030300087d0104a7020005080104a602000d02f8019101000601e50190040203000e018101071201b901000c12010533019f040103000b7201ef0100065d01ee01000a0187010b2c01a50100061a0113018601fb010008018601097401ad0100080284010617010501ac01c50100061501c401000d1501b70100061501b601000c028b01029b0200060182019a01000a0182010501df01ed010006018601ec0100066b01112601af040103000d6e01fb0100061601087e01077c01a3040103000b2d01f30100064a01041d010c01cd010289020300054f018801000d018901f1010005018901f50100065901f40100065901091201e101000a3601072401c30100101201028104010400062501093601ed01000a510101cd0200061501cc010007150180010004110101e70200061b01e601000d1b01c70100041b0101c9020300050e01c804020300060e0104080101bb04010000030608000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block85 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 18 481 0xc3901730100053d01720100043d01029ba3c1c680f1c128f7ddb787b501a0ecbd8b0186b5c55c9702851701081e001401d30171010005039a01700402000009b0aab3ceb8af33d89785e9f721dcabdf8334a7bfd518c28f38a9450308000001cff2d29f97adb701f3dfb592efbf0182b8ebefc75be4d9fd638bcd7c9f43000746010502c601a0b884dc9901a6a9e3cec902a3f6cfb90491b08b039ce7019f1d1a0004210133a0d0a0aed5a90191b289d0e5af0198b4a985af0a8bc2854fd505d90b1d000a250112ddc1faacf1a11ad2aaa5d7fb0c80dfc48306bac8eb64cf02d51b1b000801c301107b011228016504010300061f0173040103000847010a4b010a2f0167040100003bb5a2d6a9bea502e3cfa9c2f7ff01d48d97dcb519c98ebb06bdcf0ed945090825000401010c08011e01c4015d02010000088a9998c5e4a30a9d82cad28901c8b8fddf3ae8f30d9b1d13011f00097a01187e0169010005018401680402000006fdd9a7b6c8ede10daaa7bfd1fabd0c8789c4cca90dd5c799f703a58ac525c7350b2700072c0151cbb3ebc2d1e38d02bcbbe0acd7e7ed07e8b4a0b8b906ef89f1df02a2aaaf01d8e901d1030800002800060c01042401102d010e21015f01000507015e0402000005000406010306030604000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block86 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.cons zb25Block85 (.nil)) 21 443 0x3060bab04000551010baa0405d7050005510105d50200105101071601f701000616010e01f60104a7040104000f6d01910100062501900401d3020100030601c804040d000633010b019701a10100066201a0040203000601c8010a01a201050801cd01000a018c01053e01fd0100062b01fc01000a01cc01094f01ad0100044f010a01ed0102c70200061301c601000b1301b90100061301b801000a130102b7020300051201b601000a02a5010726019b01000612010b7d01ed01000614010d2201af0100061001095901fb01000801a401080e0102a3040104000b2101f301000621010501aa01f501000601aa01f4040200000500093901e10100061801114b01c30100060d010d02840106019401072a018f0100084401145d010d1a018901000701a0018001000c01af01051f018d0100043e010a40010944018b01000644018a0100084401164801790100064801040601121d0101830200050801018202000832011001010a26017d040103000615016f01000507016e040203000617010826010631017f04010300040e010813017101000507017004020300061501040d016502020004090164040203000406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block87 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 19 559 0x4020114038e01018302000502a4010182040200002afa9ac7b2cdb1c70ab2b0c3cdaad70fb6f4fab1991cb5a4a50baded0106000026001601cf017d0100044c010fbb91d1ead88f03f3ddfd989501afcd94ab188f9b0cf5170008029b010c04bd011c04bf017b040100000dc6b49ac290f71dfdd7c7ac9b10d3a9a7d90ff2efdd07ccd10a9f39090800000290b3ca8c9feab508a0cbf8cec5950bc6848398d30b80f5fabf0c9aaed50981875d47000801a0010802c8010bbe9c8de482ed0eecf1f5afef069c82f1b16bbfdb631600160184016d040103000619010a01f9017f01000507017e01000e150171010005070170040203000c39016f01000554016e010004540123aea7dbb1d5d7628bbbeee7e1619080c5bf1ccfc9bd23bed70eff57011d0005019c010601a2011402b80163040103000a0193017301000501a101720402000008ebf8989a84bb11d7e0e3f7c908e385c7ab0b89e6cd0de75706000001c6d584938b9f9b0499ccddc1ffe1129fab96d3b10da9fbd59155e1b311e5064100096301b8a4ebcca7bf8916b0b99d9aa6bd1da9b280a397029cffb9fd0cdcc105f71f09082100040a010a01ac012201860167010005070166040200000500085b015b01000477015fdae3d3dfdcbf03b19b84c2ed950386e28fa7e50196dafeb32ce7f15c9705f70b03010a2400042601082c011a8a8ddfdfed9716b685d1991beecd8305e7a3651d090108180006080103060200061c011801010407015d0401000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block88 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.cons zb25Block87 (.nil)) 19 453 0x106f010a810200057b010a8004058102010700046a0180040403000871010ea1040797020107000414019001000634010c01fb0107db02000a01cb010b2201cd0402b3020100030602a604030d00065f010a019501053001f104010300050701dd020200050c01dc0402030008019601059702000c01960104a3020005080104a2040204000d63018f01000608018e040203000d02f701bb0100060801ba01000b02b801a10100060801a001000677010942019d01000612010b4001ef0100081201092e01a50100040c010701f301cd01000c220105018401910100085601072301bb01000d2301fd0100062301fc01000d2301ad01000c018b0102b1020300050e01b0040203000a26010293020006180111018d01e70100060e010e01d4010d7d01a10100086b010d5501990100081801061401093d019f0100076f01800100041301019d0203000528019c01000869010834011732018701000612010410010720019101000620010e47010b23018b04010300062901790100050701780100063301061801063c01018d04010400040601030602000a19010613017d01000507017c04020300061501040d016d0202000409016c040203000406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block89 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩],83,2⟩ : Box) :=
  MK (.cons zb25Block82 (.cons zb25Block83 (.cons zb25Block84 (.cons zb25Block86 (.cons zb25Block88 (.nil)))))) 22 244 0x4080101a504010400060f017301000507017201000643011a02f2011c02ec0167010005070166040203000c06010a6701164401650100054401f7c4da8b9f9708f081e184fd09c5b5b7fd06a3cea501bfdd1f03010800001e000627011a01d5015b0401000005000801d201060198011901da0102da89deebbbc5cf0cc3e4f4daec930bddb2c49ed308d28acac501d29dc101f6dd5d092300173d01570201000001a8a3d1d68c94fb0681dbdade949905c18ed1fa9306a194a3cd2fb28927d1790b03010a00002b00161a012a5d01040a01008002000406012029015f01000507015e0402000003060306090001870101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block90 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 20 461 0x3060080030606000a04ab016d040103000c0187016b0401000005a8d99ae9e9a9b509f6c3ead397ff05aab4e9e9f90183eb81ab2781d502a91701260008029f01e3c791f2e89ea30bd98cf4dfbbcd0fcced839fe704bec880d701ba8ee901e085652103010a25000624010dd1d1a0e8eec70bb1adf3f3f9209eb3d6ab2afda8ad0c9acd0ab3670308000020000a37010e5e011854016101000854010a2501124601650100050701640402000547010504010902af0114019f015b040200050182011802d0015b0202000428015a040200001586a0a7ef87a366bc9d9393c10292938ea1b1448096f53ae8f30ab3631323000725010194f0f9a3bbc3e965b9b5bac4bb3e90e5aacb08efa9f905a28104ed03011e001501e70153020103000e0196010c36015d010004360143cfe58be490c901cbada19ce1d501c7d1e3f8a911fd8db516fab719c301d11b200009019001084a015504010000038fd8fad7b791039dbafdecc502f790aae101a09de1068f4f0600007bfa93ceaab98703bb89c496d4e3758e85dbdb01a6e7be9101a1d35d063e00084201043a0112380154ffff98e8a4cb02f9baa9b9cdd906b1d4cd99b7059cbf95d304d4eda903ec9509c35708000003062800190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block91 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],89,1⟩ : Box) :=
  MK (.nil) 19 618 0xa01ca011120018d01000820011739018704010300141f01018b020300051a018a01000e0288010b6701850100075101c5f080a3abda9d069cadffd6e9ef26c0b3a4c116939fb708fde902851701081f000a01ca010802b7011804ea01750401030006019d01030602000a02ea010189040104000c680179010005110178040203000853017701000561017601000461013282ada0aff9db14c09994aff702e5d188a37a9f8143db02c1031a000801ba0105f1c9cf82b7f10ae8c7c8a6e302a1ead691018089b70197ed02850b01081e00162f016b01000507016a04020300080a010e03a20116039c017b0202000449017a040200000d80cdc6ce8d9f1a8eda9f9d9f0f9bd8b39110a690891ba4cb2c8b1f090800000294c4bbc496d4ab01bdd1dfc4ecb959cdddf49d3da0fa995792b710db6d0144000901c001068cfbb0d0d3f4fd1ee2c5ad8f97cf01ed89ecdabb25cbd8e514fadb17fd019f030800000325000522011d9bb4a6a0a9a2eb49be87efba98af31d2d4fdd6c528f5899f03e3a163061e000414011401eb016d01000601eb010601c40161040100007fd5fdb2a6feed06c7fad9f981a304ded3b592ef06c9c6c28306c7b4a901d4b502d55103010a000018a0b1fca0979775c7af89a6852ba5fdb1d30fa9a7ab0294c5078d39094a00092c0163eeabcaeac4e701e0efde98dd950588bed7dae503e98bc9c9049ecee30294c50a9f1d08000026000a4b0123fd8afb88d2c53aa5b3e4c8ab0beeedb8cf01ecff910587af17061b00052001e5b3f182b6bb03d0aa89c2ff02a9c1f5e320fef33da301d11303081b00061a0103060200140101040701630401000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block92 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons zb25Block91 (.nil)) 22 635 0x30602000e01a4012bdf0200055c012bde0415f105000501b00115ef0200067f010804e60113830411f6ce9af2e799fd039de2ffb6d3d104929c85c3f329b6c5ef0d86af1f991703230006460109c1040304000e01a2010793020300054501920401c897b7ae989a91088bf0fab99bdb2c8bcb8bba972bf1fcd0c710d5cfcf068aed0297090803012900040801c9040403000a038a010a580107eb040104000507019f01000535010a9e0405930500051601058f040404000801b10108d10404ad02010700042901a8040303000a01a70106af020005080106ae02000a61010914018b040103000a03ac01077c01db04010300091301ad01000613010b02d20104a70200061301a6010008018c01000004b5020500053101b4040203000d4301d70100062101077101e50100065401e40100064301051201ff0100082201086101049102000a61010515018501000801a9010501d701ed0100066d01ec0100082e0102f10200061d01f00100086b010c01f40102f5020300050e01f40100063701071801c901000818010e02c901028d02000640011301f8010701f401b30100063301b201000a33010d028901a904010300061b01061701054801b10100061501b00100070181018001000501ac01ad0100063301ac040203000a06010872011739019301000639019201000866010935019f01000635010c37010d2d01990100062d01980100062d01075f01810100065f01104501019b0203000540019a040200054c0104280101cb84f2f0dcc0c7039e82c09487b702b7e5eb97fb52b685d115b3e948a3019f010822000a1601081f0101850200061e01060f0175020200040b01740402030004010104070159040100000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block93 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.nil) 17 484 0x3060200080494010e6d016701000501ba016601000501f601f5fba6c5fc8a9b54f8fdd6c5fb24b9c088fb13d2f4f305918f02bf0b1c000876014283c098d9d383e702a3b796f5ece5d301b2cdb7d281c53ef48fddb707eadac503e4f901d125000601eb01061c011c02dc015d0401000014e8ddc5dcade71ad18cfcdfc513ae8590cd07a2969904ed8908ab03210006460116028f015d0100053c015c0100043c0105ccad8fa0a3f3a90dc287c49dd4a50bcacdd4dd8542a6abfd0c82910285170120001101cd0155020200044a015404020000019ca89ce6b4fe9502c581ccd0829960e2f7ad950199cd99af1e8bc108c1570b08000025becdd1ea9ecf34b5bcb0e9eb24aad0c5990f9585d30894d70aeb1d09450009480140a1dcf697e0df0181c2f3978ef302dd84f5cec505dd9eb38719d0f543c9211f00051f01d8f8a38dc68f0ac9819fbfb307af9396ed029ff3fd01c2bd6309011b000929010490a6de8cae9be9048dacecff8af9019cea9e8aa35fd1f0b31df6bf13db210b20000549011e01010427014f040100001fe4a1a09ec7cf11b0b1edc597069fcd91ed04b5f19905f78b05c9170322000537010433010c31010784b6db92b8a0eb12dec1a283fce1048194b698c903e9f6a38102ac92b90b97211308000003062700110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block94 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 20 588 0x3060200050e01af0100040e0109018701a501000477014e97c6a9a8d1e0c301958fb1fd9da7ef02d8eadca59fef3b89faa2b902cdd69164cf01ab0b25000903820117e3c4d48cb192833be8f0acbaf3ed72ca9193e4cb41d5e68fc101ede6932dbb390322000b028c01170286019d01000610010901b001a1040103001b02d6019b01000602d6019a04020300040c010802ab01080e011402ce0160a49fc5e698e56fe29da692e730dcbaddd54180b5b119a3ff0aeb35091d00076d0152b584e5e9d509aadd86e306dfdbf732cf01cf0114001601fb018504010300053a0180030603000746019f01000a460110ca98cdaef594c503c7f9849cc8ff44b5e199cb47fecc9b1cef8712e95701082000064d011501a3018901000a5a0106e49afad3b894b9219c87bcd8d5f5269d949584a72186f7caef3aa6acbd03e4cf12e96309010a2700040c010d60018704010300144801770401030005060105018e01160196010193020300051e0192010006019a010c71010a5d01018b040104000853010fa6e48ccbfc9105c8dcdef18502a6b1f68f0491b08b01f3f102a91f09081e000629010287cb978c979bef0684d3cac4f6ef01ab878dcfed27b49cbf02ccbf03b51e00095f01062d010e01010c47017b01000507017a01000877010428016b04010000098af3e88acac5f51ae8d28ccb9fb301b9a1ce88cd1ba3f0970185b902d523000934010830017d01000530017c01000430011599aaaef2fdf30a91c49edbd304f5e5c4a926faef2c8b510619000615010613016f01000507016e0402000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block95 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],77,1⟩ : Box) :=
  MK (.cons zb25Block94 (.nil)) 22 565 0x402010803a0010e02e80174b5043a9b0500051c013a9a0200041c01063b010605820126d70413ad050005210113ab040304000c02aa0108eb020005210108ea0404b9050005210104b5040404000c03ba010cb102000563010cb004069d050005029d01069804040400083c010549018f0407a2d59588fafc8b0de4a3eebffee308978ee0ebcf07eda0f085048ca7d50188bd35010803012800066901030100040801094901ef01000449010abb02000508010aba02000a130107910200064e0190040203000a290104b3020300054701b201000639010c45010901000510010a01be01058702000c230107e5020005080107e40200047901091201d1010010028a0104d90200080e01053c01f101000663011002d00102f30401bf020200000900051f01b90100061f01b8046102010003065c04040b00087d01054501db0100064501da040203000818010d028501cd01000818010614010901ed01d701000c480101d10200062101d0040203000862010801ce01072b01ad0100062b01ac0100042b01040201092701bf0100082701087f0101b5020300050e01b4040200000500091201950100077e018003060300076c01b70100046c010ecfd1c0d4e49ce3668888e6edc3bf3ec0fafdbb8f20c4d9a6c503b7f88b0390ab631d09010a2600061e011b85f2b3c7dd18fe9bd2c311d7cffb06fb8902970b0301081800040401041a011001010b12019b04010300040a01060101040e0101830401040004110163010005070162040200000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block96 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],75,1⟩ : Box) :=
  MK (.nil) 18 461 0x30602000c01d1016b0100050186016a0402000006b0d4f1d3f0d7eb1288a996dff7811faaebf296ef158ee8afa30481bc8f01f6dd029728000803de0101cef4b6d2b5d0b704b08b8d8bf49305948097fbdb02eccbf8e7019998e1589901d5210b0325001102be011a5b016101000502c601600402000004fda1928cb880cb12f9afe7f79fef269197b3d5d101d6c4f29d0186ecbb29b501ab130829000e01e5010e01e9011840015f01000440010ecfdcc3fbeb8927c7b7fbf6b90196ffe0a6b929d790a731d09117cd170308000021000e01a1010c02970157040100007aeced9193cc9d0381e1c0e5e2b306d0d5b98def02c0c085ad019ffea709c30b0108000017ed8bcdd3caa901fae79dc8b1dd04d8e691eb04a7bb01d509420009380109d5c3f8bcc2978b10a4829093c7e505cab6d0e7d303f99df29704dfe6cf0283cf5d0903010a2600040401050e0105018c010c01900118018e01530202000440015204020000019797a7cdd9eb01ca9be786a53ff0d3cb549dbb15df1d06000018c89d8bf48cbd35a8d18089b122c98c8eed18ea8da30c9acd631301083c000a220112e6e2a8faa9e50184dac29bd134c4faf91388890cf5010600001a000c0e01030603060400170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block97 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],101,1⟩ : Box) :=
  MK (.nil) 20 518 0x3060200072901b10100062901b001000a29010b029e01a70401030009038401ad01000601b101ac01000704c80180030603000901f701a30401000004c8f6b4ed9a9cd5169f878b8a88eb0999adcab9d711cf90e2d1029e93d701db854527000802920102dadbf8cbc7cc8505dde3c0acc3e702fc808de6a101b698b28d01ee91f904fd9f633923000728016b86bad5c9c3c3a7299bd3c3a4a9c509afafa986810394deb1c147a5e52cf7210b21000701c001150397019301000627019201000627010802b8011102f0018d01000608018c040200060701ab0100064701aa010023019d0191040103000845011102c8018f01000656018e01000443012684d0ee81b3e1018b9c85878c99268acc95ed0bea9d02fd211900057b011a3a017d01000507017c01000a1301019b02000601c4019a040203000a6d01120199010501a001930401000006d4e4f0b9d1d119f29882deef35a2a4dbef16cee0b15f9702970b010800000199b8d2fba5cab510839da7f5cdaf0ba7fb819b9906b598ddd957f9f92fad63174500073a010666010a2e0154a6db8eceea93028987f7c89fd705dca0fc84af039d8edfd901a887ab04ffcf02d5510824000a5c010f2e01810100062e01800402030006390171010005070170040200051701030602000801010611010183020300040c01018204020400040101040701730401000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block98 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.cons zb25Block96 (.cons zb25Block97 (.nil))) 21 816 0x807ec010d06f701042001bd040703000601ef0107de04030400080196011f97040fcd0500051a010fcb0200061a01091c01f90409fd040005530109fc040304000e038c011301000903e6010a03bd010af502000a7401075201cb010008520110990200051d01109804088f0500052901088c02000a6c0106db02000400041601da040203000804a6010cc30406a9050005430106a1040304000a430105fd020006100108330104e502000601e1010d02f301b1010006018a01b00401df02010600040e01d80404000005000b01d1016502010003066204030900040f01097901ef0100061b01ee0100081b010b4901df0100061b01de0100081b0104170107019101eb0100061501ea0100084301052e01e30100061901e204020300086701077801b90100061501b804020300064e01052701cf0100062701ce01000c2701097d01c104010300070382019f01000627019e04020300085601075a01c5040103000601f201051501a50100061501a401000c5801018b0203000530018a04020300080f01650100040f010a15014f01000a160103060200082b0101810200072a01800100040f017f01000507017e0100062a011002a20179040103000a740171010005070170040203000a02dd017504010000049f9eb996e8eff717edcf8e8fd5bd1400066f010494aceedb01bcd0b306c947030d00086e01c9cfc587d1a2b701c1a2a8b4b3dd6d96d8b2b1148aa5f505c9c539091c000649011802880169020200042b01680402000006ebc7a5b5b1e4b31c8fd590a1e4dd07a196b98cd901d197a1e938fcf108bb0301260008019001fcbaf5aeb5fbf30ad7a795e9c6a7068fd2c3849103b9d5e0c707f5fd01ab1f1f0008260101869fa7a2959ae5558bf2c492b30185c2eaacbf0aabb6e302dbe502eb0b011f0005420106710114018301670401000008c08987fce0d546ebb98b9dfd568b93e99740bdebd34a82cf529f019f09082400062d0102de9096bfb0f5f30ec4a0819fcec73acebcb5c2cd1ad9cdc9af02e7bb8304dc8704ff1f03010a2700040601062801030602000422010e010112330103065d04010500041c014b0204ecb5f4afb30d96afa7db0294b1870ac51f090603021800110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block99 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 18 616 0x6028f01750401000004ff8a99c290acb11a87e8c9fdc6b90e8c8a81cc8f09ffd4e9b10298e3eb0cf52126000904ad0183b9c898d8e58d08bac782ecb7e907eeafcfefad0497ab908701e4d5870e911f000903be011403b8016901000503c001680402000007e89691b4a186f331c1f0c8f0f6dd46c6f4e5cbe901b0fc8aa38701dbe1f6e302e5d3952dbb0b03010a2f00075101ceab8bc6a7d2db038c9ad2ace9fb01abc08b9fa115bad8df09cbb908c15d0903010a220006280101a8ebd8aeaff18b0497e9ee8df0e901b9da80e4910188acb9a32695c307831f0921000b0292011401a801670401000009daf7bc949a950193f290a8c9d503a9cda8c9dd2bd6d0cf0d8bc31edd1b0124000801cf01adcafaffe7cfc511b1edf9d4b4c50ad3d1c2d5dd05999bbf8147b1d318bb63092000070182010601a501030607c1aab3c3d09e9f0dcad384c9a79d15b9c2c492e702c8bfbaf7029c928102972200090c012002cc01042b015d0401000008d1dca3ffaee0c108e2acf0a3e0f50ea7f9a98ba1098ab3ede542f1c902eb24000902810102bce8a8f88bb68506dc8dab88e4ff07c9cd9f9702cafecb7dbb068f1f131e000952010604011a01ce016101000546016001000446011b8293a2dda4b54f84efb48feb01c79a91dca90ef5d4b501cbd701ab13031e00056401041a01140184015902020004460158040200000297fdb9ffb78d19eea4dbb9c30dbce1d0e917a6e2e517fd9f1cc9210b0800001bc3eda3b4fd02b5dce8aef306b2cdf1bb0591c08701c0cb02851740000a260114bb9493c3d7e71a97f1e6f4e70ba2daf689129fbdfb0ca19106c5090108000003062200210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block100 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],111,1⟩ : Box) :=
  MK (.nil) 21 563 0x3060200072c01cf0100061901ce01000a2c0107038401c30100061301c201000a03840101c9020006029801c8040203000601d9010b01f101bd0401030008048801028e9acdcdb5b2f101f5cabfb6d4fb2a9d9fecc9168cd7c9068b9301b51d00090e010e0393010a02a7010b01be01a70100047101018eaa8ba7c9f9951184cfa285abf91af5f5adf2a92c9887c1d90eaaf4ff0ac9cb0cf51b24000724010c8ae9e899ae8f10fbc4cce1b30aa382fba709dfbfbd079cf501fd091c000a0195011b02eb019f0100071c01800100093b01c504010300071001af01000610010902bf01a50100067c01055901ab0100065901aa0100045901095b01a10100045b0152928588ce9a8d02c7f4f586da9f01b1abe880d966b7c9b71292e9078335010820000c0185011333018b01000633018a01000833010701c301b101000a01d001115201a90100065201a8040203000801ad017e8ed0eee0e3cd01a3c899a3ca9d779c9cf1eb24b3b7b7088fdb0481210903010a21000404010606011401e0010197020300054e0196040200004fb2c9d49cd3b701bde5c7c6a5d101c7b39eeae35fa4e1f52afbad07bd172300047b01063b010e3901132f018f0100060d010621017b04010300060601041401030602001262010191020004610164dde6b6d3deed01a9dc86c29d9322d2f2b6e10292b0bb17fd02bf1b0009240117a2a5cfd4ed9b448392ed8be321d7b6fdd925a2c9a504b8f305e10901081e000416011201010407017f0401000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block101 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box) :=
  MK (.cons zb25Block99 (.cons zb25Block100 (.nil))) 22 757 0x801010e04cf010dd90406ed050005570106ec0200083d010a03cd011797040284fc83fbfce9a509a9e78ea2cadb11db9ac8d48904b5f19901b7e904a7030108032500041a010bcb040304000c06ea0110ab0408990500054301089504030400067301062901119f02000802ea0109df020005080109de02000652011003a30105a10402d102010700043001d0040303000409010c7e017f02010003067604040900040f0108018b0102a90200061b01a801000e3601051b01910100061b0190040203001001fb0102a3020300051201a20100107f01029702000601bf01094501ed0100061701ec0100084501072e01db0100061501da040203000601cd01052a01f90100061901f80100082a01095801e70100061101e6010008300101b70200061f01b60100117c01eb010004400101cd0200061301cc0100041301074a01bf0100061501be01000801d7010535019d01000635019c04020300080f016f0100060f010852015501000864010a1701019102030005120190040203000f49018d01000c49011247010723018701000611010a02af017b04010300051801800100080282010181040104000601f0011401f4017d0100050f017c0402030006130173010005070172040203001001c8017b01000507017a040203000635017101000501d00170040200001a91a4d2b0ff9301a5ceadbafabd07b3f994e0ff06ffec8cbd0591a5e102f8b10c851f280007250112a6b9fec5a197019d85888bb59357a895c2f32aecb9e31789e126df35011e00084301cec6c8cbcdd501a1b8c9d2dd109de98508dcdd02c10916000729010583fac1fc98fe9563aedb94bbc52ff5a080fd0b97b5b504df950ed9350b081f00080401040a010a5f011601010643016504010300043a0151020200042e01500402000014b1c0f085a7d18f07a18683b6b4f30ef1f68deed90bb0e394e908c5bdfb05ed8511a317082a00040801060601030602000a2f0104c9f984dfcd84a52fa2a7f7acb39919acf1daecc30cf0c9d9af03caea9b03c0b7029709082500210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block102 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 18 533 0x30600800400041301018d02000625018c040203000a3401081d01092c01870100062c01860100062c010801a5017b040103001202d30101850200050801018402000671010b7b011b988280f5beb957f5aca5a7fd0ba7a5cfe106ac86c903dff302eb171c000801ba010ab0b78bd1939f0192deb5fb89d13fd5b791d302e999e302d5131a001b01ee016d01000507016c040200051f011001d301790401030006370171020200042f01700402000021e88eaa84a1e502a296c6e9a58f06d8a284d3e10cf7fa9ee902bfc18701b1b302eb350929000802f30117d2dbacbcb4ab01aedfece2baf703c1bc91f1f903d6f6869f01a189c3068f09200008490102ddaea79ecae70fb88fffddf306b2808bd504ddd38f7ceb02d51a0007340105fbccedcdd287b70ea2c2c0cd80a50aeefbdae5a501d28fa8d30abad504ed03010822000a01b801030100053b011801b40165040100001d9fe189c1e4e31980bf8be4cf01bbfad4a3018e969b1da71f1e0007220110f7b899dbfddb3c90c18fbbe912e1c2fa892289c1b70dfbcb0ee31b00074f01078fe7abcad0b0b7099af3c1b39e9d0afda48889d703aaa4f48f279a9101d1130308220008270102ab93b69bd9829d07b5aff1f09ccf06adcae2feef09befffd07c78707ff061f001e4a01063001630401000014afd4b882ecf16db8bd80f0993fabdcedcb0f9faec10c9acd11fb01fd0b03010a2600080601030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block103 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],63,1⟩ : Box) :=
  MK (.cons zb25Block102 (.nil)) 19 602 0x40401061701053c01b70100062701b60100113c01b101000d5e01a90100061501a8040203000a39010197020006490196040203000f12019f01000a220107100197010006100109710189010007710180010005110195010006110194040203000632010187020300054b0186040200045901dceeedb8cfc8c502e4d0fee9b6a701faa3e2b79520e8eaf303c8890fdd1d000504010a01f9010c02b6010c03c7010181040104000c02a401770100050d0176040203000474015b01000502a3015a01000502a3018cc9d18db388cd03f2d883ba87c102c8bbdea2a505c2d2ccc901abaceb6fcb0b0108000001818dbda7b4bfb50283eaaae9e58b25adf2eeed01b795b902d3e51f06000025bddc8fc986837aa9b188aadf318acb87e119e4c59b6c8901d113030860000a540152f591cd8e98fb0599db96afbfa715d59addd302e5d3950396d163210308000045cad6d9cccc974f88ef8593a503ad92daa6f503e3a1b9e3018bf9cb39a902bf210b030a44000637010a390115ddd0faae99cad346d29f90ddf79d7df5cd9bf4bb0295aac1d0b901fdaaf1cb5aafcd0a9f57260005018301080181010a01a50107019b011501c70147020200044f01460402000001b2e5fb9cbe9ad90a8fb7a3b69ebf079d8d84c6cd0dbedbc1c711d4e2e104b6f1059f1f09010a000065f2c4ecb9bcd110a2dde2e28f049ff6da8f02a1d4a30185b963134900042a01063401042e011bd2a2b8d1a3c30b8bdfa394fd0aeb8f96a70dcab4e314e18505c93501081e000a0e010306030300132a012296a9d1a9a8f5058f81cd99db6df885e97fd4930ee31f0618001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block104 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨61,1,false⟩],133,1⟩ : Box) :=
  MK (.nil) 22 507 0x30602000a66010401000601ab0104860200136601c1010006080108049401f50100062d01f40100062501050801d301000c6001055c01bf0100065c01be01000617010415010535018301000662018204020300136c01d9040103000b01a801f70100060c01051501e5040103000a01f301028702000650018601000615010701a301cb0100066401ca0100063b01042601071601a501000c3d010927018d01000a4a01029b0200060187019a040203000c01eb010573018301000801d70105018d01ef0100063f01ee0100043f010901c601db040103000857011001f9010f6f01df0100061701de0100061701095801cf0100062401ce04020006070195010005080102940200081501053401d90100061301d801000b01d401d30100062101d204020300140184010b01b301065d010d6901ad0100112601ed01000a1401094301dd01000712018003060300073101cd0100094301c10100064301c00100084301080195010f01a501c101000612010b019301b504010000050005130197010006130196040200050b0104320101b9020300056f01b8040200005d8be3be859ac303d68bcdfcd8d303b6d4b792f701b8a38881589cfb329123000728010a85f284b9abbf26fbd9acb3df46f796edab26ae9aad0cdcc113db5103081e00040401041e011a0101040801019b0401000003060800070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block105 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩],61,2⟩ : Box) :=
  MK (.cons zb25Block89 (.cons zb25Block90 (.cons zb25Block92 (.cons zb25Block93 (.cons zb25Block95 (.cons zb25Block98 (.cons zb25Block101 (.cons zb25Block103 (.cons zb25Block104 (.nil)))))))))) 27 481 0x30602000802d6011002d80101c1c90300064b01c1c80460e702060004330160e4040404000702fb01e70100052f0102e60402e2b0d3b4f7b306cefa93c2cd04a896a28304ade88307ef210603011f00040d01b3040400000185070005080101840200043e010a1c0161040103000411014d020200091501030602000835017b01000c35017901000511017801000a03ad0175010005070174040200051d010a02b6016b04010300053a0180010004360171010005019f0170040200000680ebaac284d0830fd4bdcca7c2a10cb5b6919ddb0c8bf9889d02c0edf504cb8504cd2800084b010491cab3e0f690810283dbf48e97cd0a9fb3f7970392eded03f8c505f70b1e000801a5011989c29dbf98bd47a5d5d2e5e701928ec0afc93f9dae8105cdbf0c81390b1e000d0180011801cb016501000501d901640402000004de8ed7b19cdf8117d5c5d8ecd8f313d3bdf7ad9915d48a89cd16b7eb95078cb90c81450b010a2c00062a0102e0a1a7ad93b3c30390c5e1a1a48b02ebb1c2b79702a4d9e89901e4abb75ad701d12200065701060801061e011a4901042d0163040100000393b9cbc4efb5b30e87f8b094ff8d2a8de38eb08f04878ede8501b6f7d3529f019f010829000428010401011e27015b02000003065a040209001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block106 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],61,1⟩ : Box) :=
  MK (.nil) 16 549 0x13c1e5bcf38995c761bca385d1e2d5018ccf98f7fbe546c8d8cedb11c386cf04ef930fd12113030a2800166601510202000448015004020000019b8b94dbbf9f8302c997b58db58f01f0afaa8fa912f4a9950d95d30ed91d0108000053c591b0d4e6df01a1e3afabb7db3cf89aa08745dbd7c903b98f4543000b018801080180011401e20149040100000385a584ffaccb03d991eaa7c105b88ebba706d4b68303f4f701c920000741010184c7828adca0f904a3a9ade1f8e702ca8bd2b8ef419da3a916a9c9059b1d0908000007b6cec8e080fd03caf4bbd9a917b191bf01dbef048101063b000406010852013dce89fde2e29f27e2beec8b890180839380bd08e29efd29b53b1a000501d80101bac5afdffcc2b8f504b4fc83daa69e8505d0e393ada7d5018ab4a4b3ff29b0ed8f2982ef02a90b09010a2b00060801071c01057e0116029401030641040100000789e19be0c6eb43aa86f4c0ef02bdd5d1e1e9079298be91028be2ed7afd63210800000784a3ebe7c7b50bde99a7c3dd29b7d8c9fd02d1d08f03dd1b4300041c0181ddbf9d98e705f0a9a4d2e107efc1bac702baabd954ad1d18000b01840102faefbd8fb8a774a4c785a51de8f1ef07aee908e1210b01081900146b01019bf8baabadb7df02e9fca1eb97bf01fd9edc908702fefcb902c8d307bd131f000420010cbde595aebab91d9df1a6ebd306e5a7bfd301fe9899068aed0fd11f01081e000406010a10010c0c010a0a0104060200150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block107 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],95,1⟩ : Box) :=
  MK (.nil) 17 509 0x81501019902000625019801000725018001000942019101000601a10105210185010006210184040203000a54010d018e018f010006018e018e010008018e0105018001810100055f01a8f986fcc495fd10f5f583a9bc9b059eaaa0e0cd01c9f6c4bd4af68d2fad02bf1b21000d02d2011602c6017d0100052f017c040203000c02b301730401030004060112029601018302000508010182040204000a02fd01770401000022d2f299afa2dd0294bc8df18cbb01b6f8bae68301ef9681c10cfea504cd23000901a0011abbb381b7bbaf2097b1cdb1e938bee8af9960ec8ac35c83d53ae1131c0008220106b4a4e8b49ac90e8a83c6c2a30deee7d58d01c28cff3da3710901081c00100185016b0202000426016a040200001dd9f3af9b86bd1fb5eca59fe51ea0cfdd8d099f9b9d11a7dd7921200008490112c5e0abefb7af37a4d684b68b24b29dbbbb018e969b1bb52103011b0007270108eea6f4b098def90afab6d7d590c305c1f38ce19d0edfb19706bcc50b970b1f00060186010e01880106780169040100005f88cac8f5f703d8c792bcb702aaf19aff53b3e31fe702eb39131f0007260122faf4c69dcbb101dca9e889dbc175a5c990b701ce80d7fb02bdc104931d091f0005280106240110a5d6e0a2fc991feb8a8ef1a71ab4ba86db21c6a09f03d9fb07bd3503081e0008060103060200210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block108 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩,⟨53,1,false⟩,⟨59,1,false⟩],143,1⟩ : Box) :=
  MK (.nil) 21 490 0x30602000a5601052001d301000856010e039c0104d104010400050701b1010005080105b00200081b010b6c0181010006080180040203000c6701051901e9010008670109029401ab01000619010904e901029f02000617019e04020300062901076801b30100063f01b201001103b801e301000614010d2b01dd0100082b0109019801bd0100062901bc0100112901cd01000a3701056f01af0100066f01ae040203001001b5010d02d001f901000a0195011101a90109028401e9010006019201e80100062301051701c50100062701081501028d0203000558018c0100066f01092201f501000f01f101ed01000a12010801df01084f010b01ad01bf040103000e29010291040104000617010701fb01fd0100062301fc010007720180010009018001e7010008720101d70200064f01d60100044f0159fcf5a0d181918301b9acceb1a1d68902f5f2b28da3ff05809eabd302b5d1a103e4cf6321082600062f010c21010b7601d90100067601d801000a7601070e01c90100040e01091001a304010300040801043b01054601cd040100002ce1a6ead7c1f1cd02f8fcb3eaeae88b03b2bcf58fefbb03808dc4829301b49fc8d336e4ab24890b09010a30000a2c01051301b50100061301b401000a130101ab020005080101aa0402000003060800070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb25Block109 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],49,3⟩ : Box) :=
  MK (.cons zb25Block40 (.cons zb25Block50 (.cons zb25Block51 (.cons zb25Block53 (.cons zb25Block54 (.cons zb25Block56 (.cons zb25Block81 (.cons zb25Block105 (.cons zb25Block106 (.cons zb25Block107 (.cons zb25Block108 (.nil)))))))))))) 24 261 0x6250105029001bd0401df02010600040d01de04030000018f0700062c018e01000a5601670100050701660100081b01041701077c01cb0100061501ca01000d1501c50100061501c401000d2a01b90100061501b801000a3f010b2a010d1501af0100061501ae01000c280101a50200061301a40100061301057201950100067201940100077201800100090e01a104010300063301055201910100047201069b95bbd5e3fb8b07cc8d9bd994fd08b5db9f8bf549b7aff71beea91bb5450b03010a2300080a01060401041701104801018b0200050801018a040300050e01081c017f020200040b017e04020300060b0103065f0404000b0d0147020103001d0101000100 (by decide +kernel)

theorem target_zb25_closed : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨23,1,false⟩,⟨29,1,false⟩,⟨31,1,false⟩],49,3⟩ : Box) := zb25Block109


end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  change rawFangClosedBelow [(3, 3, false), (11, 1, false), (19, 1, false), (23, 1, false), (29, 1, false), (31, 1, false)] 49 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp target_zb25_closed
