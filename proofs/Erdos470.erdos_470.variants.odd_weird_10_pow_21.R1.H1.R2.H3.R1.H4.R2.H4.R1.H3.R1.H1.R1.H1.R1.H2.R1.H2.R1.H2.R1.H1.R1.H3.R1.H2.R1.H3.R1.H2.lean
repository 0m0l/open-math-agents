import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
lemma zb32Block0 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],101,3⟩ : Box) :=
  MK (.nil) 27 629 0x30606d601c4060006049a011406b301052201940197030004080102880195008206000e01e401070494018101000e330101ed02000601b301ec01000801b3011306ca01e30402000518010b6801d30401000001b10201090007019b019f0207ad9b86e7de93d908a69dd6e89ab903e3aeb0808124a9b6f30fb8a70a870d0108030225001216011849010905d001ae01820300050e01aa018103000406016e6b02000502e901a70100063c01a604020300061c011401e4010902de0190790082018f02010800066701018902030005029e0188010004730101850201c481e7dacfdedf0d8d858cb3b6a503a99ad2a3e102bdf0d781019da0c93eb76d030803018302032b000a029e017f02010300127c010c02a3011001f701040675030005070174040203000a39016f021fcbb389e7e5ed01d9b8aeb7f18d03a588bbe4db01cabebfcd06b4870ed91b0108030225001204c3011402a7017c7102000406017a7002000856010864016c6a0200062c010c03c10107400110018301b0019f03000d018301f00194030005018301e601930300140183010406030604000701f101867702000e0182010c019e0104060200107e011a70010286019a0400061801076601d501910300056601cd018f0300166601080c017d750200043e01061e01100298010e4401134a01c1018f0300054a01ba018d0300104a010a22010c740101f301a704000e4a010732019a018c03000408010196018a0400080188010824010b4801da01a40300094801bc019b0300081201072a0193018b03001036010402010406010f2201b3019d0300040c010516019e01940300041601040a010a160101a2019b008206000e0e01030602002f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block1 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 18 489 0x30601c10185060004080101be0200062d01796f00820400050801b904010300050701b30100064801b2010008018e0105280188018403000627011601c60108018d01019e7c0082030607000561019d01000621019c01000646010731019701000577018f0202000471018d01000625018c0100042501018702000c03b6010b4601990100061b0198040203000625010a02d701019502000631019404020300071a018d040103000606010c3b01050d018901000445010185020005300101840200084e011248010617010801f5017d01000514017c04020300062b017904010000750600050b01740100040b017301000529017201000834010c01f701041001716b00820400061a01710100050b01700100040b016f0100052e016e04020300080193016f0222a2e4c6cfe4b947f587b9fbad08f1efa18901d6acbf028fd3210603021f000868016d0213d294bdcae08308d588c9e68b1ecedb8d248df31bcb01d10d030803021f000645011d99998ab0e3af67b59abda2e165c7a5cba134bed88f619901d106000014eae2aae6e0e9198a93d4ea8506969bdca703e885e302f59308ab033900062f010a38016d040100000bc5fd91f3a78b08fab281f6f70bfaa2dff309bfebaf08c12709010821000813016b0201030004010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block2 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 19 604 0xa01f60111c70200053c0111c60405af9afd839ab48b04aba6c9c8fbb50382ffda88c903fed6d9e903ffe98506a1270b03010a032900045c0108e304040400050701a7010005080106a6020008200104890200050801048802000703d101fd0100061101fc010008110103a302000603b901a2040203000e01dd0102c50401a302010700041901a204030300064e010903a101f501000602fc01f4040203000b01de01d10100077301c4edadd5d9f5ed338996a1f883b526c1becaacf108b2bbb7eb018bd2f563cd3d210800002400160a010a01e401176d01bf0100061001095d01a90401030008310158a9b8e2f29f972fd7e2bfa7db1a9e99dbcf2bceabfd10b5b70fdd01ab091e00050187010a24011e03ab01070e01950401030006510105019001870100046c016bb585ffc5e8ab069f8ffeea8ed352a0a1d9cf0dcbb0f904ee8d0ab3270908000041d2e499cd8d9302f8b9a09ef993439795d0ef4395d1d5018893b51e9509010841001802aa010e11017f040103000601010847017504010300086e01019302000625019201000625010859010e530101850200050801018404020400060190010601b6017d0401000006b0a0ea8687e37edce8c3839701eea4bcecd302a7dbc8e302ccab9303db930aa1130d030a2a000e018801057801d1ffbca3fcd50f9abddfdcd310fdb295b503efabdf06eea706a13901081d000a5e0142ae8dfb86b6ad52ceb9f2e98d01978cfdedf31dbea6e307d2ad348d01f70d08200008280115f3c1ffafeaa30ecef283e2ff0bafe6ecfd0ae5fcc30693e10b893d0d0b010a000022000608010306030604001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block3 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],89,3⟩ : Box) :=
  MK (.cons zb32Block0 (.cons zb32Block1 (.cons zb32Block2 (.nil)))) 33 640 0x30606f401e1008208000a0c010c039c01094501da01a703000503b801bd01a50300041a010a2b0109018e01d2018e0300050801e5018d0300053301907902001302b401ba0183030006029e010d02ed0186018303000501fb01850182008205001402ef010e01c2010406018d0400062f018c0100052f010702da010d01a901890100080391010503ff0183020200050194018201000602e801100397017f0402001305af01083c017b0100040501790100043901730248baf2cc9bc58b03f6a9e99ebfdf089e8882cccb09fde2d3c708d7bccb029bb101d1210b010a032900090283010504d4011001a5010f03d701967a02000503d70195790200040601676702000415010a7901054f01827202000434010c049b010601a30108048b0112400106f901cc008206000638016a6802000652010802fa01019201890400053801f601be008205001e02b40104060200060401052b01ca019b030004080102ba0199008206000a23010d3101b10100063101b0040203000c1401051d019f01000433011001f90102850200050801028404020400131601f90401030008018e010b01a601e70401000033a4bdf0f88099e756cdbba5c883af28d1d1ded2ab0aecc3c08509daf0ab05809304bd210b010a2c00063f0101bf02010400056b01ad0100042d0101a9020db1a1a69188a8d308a6d5e1a0dea54481dee4d314b396f70ad9af03ad0d030803020000019d2900100199010e019d011432010a24010186020005070101837300820500040201041601104d010449010306746c0082730201cfc3e495a2b9c10dda85a7a7b2b50b959eebada30581a7a1d502b09bfd37fb02850b03010a03710203000071020137000c01010a060103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block4 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 20 519 0x30601e20197060004080102990195040004080101a6018200820600070c018f04010300081b01028104010400050701ed0100065f01ec04020300093001e301000803870101b10194008206000601a8011401a401070c01e1018c008203060700050a01db018b00820500050d01d50401000001cd0700060801cc040200060701bf0100060d01be0100050d01b90100060d01b80100050d01af0100063401ae01000501990197020cadcfdde5e48bc35086929c8ad19f5fc1d7808d9f09d5fcbee50e94aec301a9d502850308032800063f0191018a00820500041601140185010c018b010801ce010713019f01000613019e01000b13019b01000613019a04020300092601930100060d01920100040d01018f02000619018e0402000701bf010a0186010601dd01880100065f011202a6010636010b01e4018b01000622010b10018701000601d2010901c20181040103000b5a01054e017e01000e01cb01063b010b570189010004340101850238c3c1e3e2e6bd0184c7aab3859d0282fc94cdb72784af8d208f9338b5270d08032400052f010656017f01000a0b017d0202000550011068010187020300053101860100044d011d8bd3e199e4a3018ecac983d7bf29bfd2b0e90fbea3d30d88a1018f2103081f000408010812010183040104000e20017d040100007b0207000415017a040203000a010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block5 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 22 405 0x40801091c01fb0403c102010600043801bd040303000642010801f20106d902000801b40104f7020005080104f602000d02f501b90100064601b80401df02010600043401dc0404030005230180010012580102b1020005080102b002000901eb01fd01000601b101fc01000a01eb011101a901e9040103000a060112039401153001e1040103000d01d201c301000620010c02da010d4501a90100060e0107370197040103001971018f01000629018e01000a7101096d018104010300062601054801b30100061101b2010008480101a70200063701a6040203000e0a010801c5011601bf010195020300051001940402000501c201081a01018b040104001001010674017304010000028ebbe3d5f99f09c0c0edc6a701cefd9eb339bf8f348d75061e00064c0154b9adaea8dbed04a1aeb2adcf8d03d7bfd1a18303b3abcbf501b2f7bb02bfe301f90d03010a000022ad978ac4bdd7109399e5d4d102f1a6d0ff02e08a9d03b38d04a70d01084600060601040401042801030602001a0101060f016702000003066604020900050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block6 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 456 0x2000602d401268f0413890500051d01138702000a39010bd502000551010bd40405ef02010700041201ea040403000e02a50105e30402f502010700041001f10403030008028301051b01c7010012038801029d0200050801029c0200061301051701ef0100061701ee040203000d01fb01c90100061101c801000802f20101b102000601ea01b00402000075fbc19881c2ad02f78ca3d3a58d0fba8c8d8ad92798fcc1f111edb1e507bfa903ad27132900044a014bceaad5bc87a302d0e7a7e08e9f0bc2d4828ce5209ab9ad2fb19b4bef3d0b08000043e6d3e99ec8d501f882e5f3c6f704a7f0f5cdcf028b9df3d902ea95970396c90ca9270d010a48000a31012cbed1d7b6a7d17fed81b2eff137e79fabcb299fc8871bf5c520b301d10b09010a21000c650114019301134f01a30100062701097701930100067701920100067701097501c301000a3801083e010c3a01091001ab04010300063f01073d019f04010300040e010c6f011465010189020300050e018804020300062d0104270101810401000002dea5f4eec9e501adf09cf1cb028ea8e2e702e6f6b9019883750d0108000025000a19017101000507017004020000050004020103060200270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block7 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],139,3⟩ : Box) :=
  MK (.nil) 26 320 0xb03d401e101b803000602e0011d02b001bf01a803000702b001af0201000001a90206bffafdd2c2eead01fcc7d58eeea95794d2d0dd3fcedac915eddf159d1d090803022a00173f01b701a5008201b70208000602d60104020200092601b304010300077801ab01000e78010d01c401b401a403000501c401ae01a100820500087a0101ad02030006018901040d0101ab020300053201aa040203000654010fd7c196dbc3a91dc9be95a5e705b0ab82e101e18d970cf509190009018601074a01a3040103001201dc012466010c01b801051e01ac01a100820500043e0101a6019e04000a1c01076001a4019d0300040801019e019b00820600060c011830010e3e010c019a010c06010e320101b601ad0082030608000c62010624011422011432010c18010e14010c12010e1001030602000c0801030602003b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block8 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box) :=
  MK (.nil) 30 391 0x62e010501a2019901c00082030607000a70010806010803f6010816010b03c801eb040103000603d8010702bd01c70206d5baf6b5bdf48b23d6eaf59295fd0f90a9c885e904e4f7869926cdf763cd04cf0d03010a03022900060a0101bf020300190184010e6c010511018401af03000602ca0102810200050d0102800200050d01ed0100060d01ec0100040d0101e70200062101e60100092101cf01000901bb01cb010004170101c30200066d01c20100096d01b90100067d011e01010b01ba01fd01ad03000501d401f101aa008205000601dc010d2d01ed01000b5401dd0100062d01dc0100092d01d70100062d0109018701c304010300040b01052701c1020200050a01c004020300070a01b704010300076001af04010000050007019401ab02010300120101160182010c4801050a019600820300042a0101aa0194008206000b3201a50192030004080101a10191008206000a1a01080a01040601060801082401018d018800820600081c01018902010400080101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block9 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],179,3⟩ : Box) :=
  MK (.nil) 60 126 0xc039c01336801fa028f0300122a010a04010b3e01ef028d03001e018e011d2801cc02890300252801a8028203000e28011736019301fb0300323601028501f7008206000606011e2801082a01102e010e2a01081c01103201120a010408011034010a24011608010c0a01085001224e012c2e01030602002b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block10 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],163,3⟩ : Box) :=
  MK (.cons zb32Block9 (.nil)) 30 315 0xf01f701c002a503002101f701f001c90300040801038701eb040004260102fe01e90400042e011701e701d601bc0300050801d301bb03000501df01d101ba03000601e701072001cd04010300041001100397010901d101c901b7008201c102038e84a3deff8ad701aee1e3f6b48702a0f7d9d28d01b4b2adab6fa38301f4bd01bf0d03010a03023000080a012001ae010d01a601b502a2008205001601800109028a01e201c60300041e011201a201052a01c701b90300050801c401b803000501e401c301b8008205000c6a01090e01bd01b50082050008160101bb01b4008206000606010e44010e12010618010c2601123e01140186010e1c01086401141801040a010c1801082c010e4e0104240101e301d30082030601df01d200820e000a06010a0a0103060200081e011c180103060200430101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block11 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],149,3⟩ : Box) :=
  MK (.cons zb32Block10 (.nil)) 28 313 0x30602000d028501bb02b303001e02ed01052001a201d203000420011802fd01029a01c50400045d01029801c500820600080401050d01ff0401000001f10700064501f001000652010c5001224c01028901c104000502a001ed0100060d01ec01000502eb01e1010006029f01e001000602eb010e02a7012202df010e68011676010c3c010a62010b01d501f30100060188010a30011201fb010a2201052401c302ab008205000a0801122c01053001ff01cd0300050801b801f1030004280103be01ef008206000c5701080601062f0101e501bf0082030601e301be00820e0006330101df0200063f01de04020300072801d704010300041801064001163e01050d01d901bb008201d10700060d01d00100040d0101cb020005080101ca040204000414010c26010a0801100601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block12 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],137,3⟩ : Box) :=
  MK (.cons zb32Block11 (.nil)) 36 447 0xf02f901a602c003002002f9010501d101d701db0300042d0117039d019d01000625019c01000703b301dc01d1030005039001d801d0008205000902b0018d01000608018c010006019b010703fb01ab04010300076501970401030011018301dd04010300050701d7010006039201d601000602ef012c7401080186010701c601e1040103000701ec01930100060d0192010005028f018301000601f301820100080394010b039001cf04010300062a0130029c0112038c01086401052601a402bd008205000a08011001de0109019101b501a503000414010eaf029500820600077101bb01d9030004080104a0028c0400042801099a0289008206000c019c01080601064b0102d001cf0082030602cc01ce00820e0006500102c30200060801c2040200060701a30100060d01a20100040d0102910200066e019001000423010555018504010300087b0101db020300046201d90100066201d8040203000628012e7601050801a5040103000507018b0100051701028a04020400072701fb0100041d0101f3020300051001f204020000050004020103060200050a01cd04010300062a0101cb040104001e01010a080110060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block13 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],127,3⟩ : Box) :=
  MK (.cons zb32Block12 (.nil)) 43 350 0x30602000d0498018702cc03000a28011220010901b801d901e3008205001903ea01bc01f2008205000e03e40104bd0200063901bc01000439010528019b0100076901a301df0082030603ad01de00820d000e01ba010507019d0100052301049c04020400070a01ff040103000701a3019b04010300050701e90100060d01e80100040d0102cd0200061d01cc010009019d01bd01000a01c001028102000601a3018001000901c001fd0100060c01050e01f301000874010601ae01040102000401013401b1010d01ff01d10100060d01d0040200040501bb020200053501ba0100092301ed0100062301050d01c5010004170102af020300050a01ae0100081d0102a10401040008780101ef0200061901ee0100041901050801eb04010300050701e3020200043a0101e2040204002801010c7c01185a01102e010a26010c2201080601040e010c0c01040201040801100601030602000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block14 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],113,3⟩ : Box) :=
  MK (.cons zb32Block7 (.cons zb32Block8 (.cons zb32Block13 (.nil)))) 21 281 0xa03fe010e01b801103a010c52010701a201a1019000820500074c01e401f603001401a6011203f0010c28010a01d6011a038001051601db01bf008205001001cc0102d501ba04001f01f401cd019d0300050801c8019c03000501c201c6019b03000a5c010d4201a201000e2001050c01aa019200820500072201a501000601aa01060a010e4401075e0188018303000c4a0112018e010a160110018e010f019201e201ab030011019201dd01aa0300052a01d301a703001a019201055401960190030005080194018e030005600192018e008205001474010a20010e2601062001061201040201030601ce01a6008208000a220104160101ca01a5040004080101c101a2008206000a0e010a0601030602001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block15 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨109,1,false⟩],111,2⟩ : Box) :=
  MK (.nil) 18 385 0x30602000c1a011212010c56010f7c01a8019500820500094401f902800300066d010b02bc018e018703000459010c9b01f600820600040a011202b0010c67010a1e011001d8010829010901e2018b7e00820400071401a301c503000416010e01a90104e201bf00820600080e010c01bb01074d01e501a200820500043d0102a601a4040004070101807903000e2201029701a104000508018e01a00300040801028a019f04000a5c010d4201c401000614010d01ca01da019500820500072201d2019300820500087d010c6f01093001a40186008205000c1a0101890201040004010110720103060200056c018f7f008204000730018d02619e8f89a6b8df01acd2c3e1b0dd36f7b8aa9b05d3ceef0a8775061d000a3101082d01018b0222bdcbf5a2eb931e9ac4dfabeb1999bcffd701dfcdef348d3d031d000c3d0108350101897c00820500042e0101850211c4b0f0f1f9b901899dc8cb8c952bec86e7d146d0e09d0fe9ef159d390108030224000c0a010a060103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block16 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box) :=
  MK (.nil) 23 455 0x850010e0486010c08010c03ec010501e501a5018503000901d501ef01d003000430010e019e01080e010c01cf01076801800100042e01053801a401ab03000408010198018004000f1c018701a90082050004140102ee01a604000a5c010d4201e8019d03000c2001050c0198019b0300080c01028b019904000831010e028601094901c6018b008205000b02c2018e7c00820400062e01042601019302000802bd0116028f010601c901051901a80183030006028901091301a50202000501f001a4040203000901b6019f0201c6b495ded987cd06e0d7f3c8ccf702eed5a3c5a340c1ecc11d839f348d02c70b08240004530101990215cffec2e9bfe71abd9ac599d51688bcf1ad039baad14fd53d0d010803019722000501cf0185026f85adab86fead02c0a2c4f383df04eb8fff94b9029f93df8301d49d8d02b2cb018f0b03010a03022a00145001093001a10100060e010756019d01000a1201071001950100063801041c010534018301000658010e5401084c0101a0018100820600040a01019b02010400083a01019702038dd1d4c4b9c718ef84c19aff2dbbe0ff32b4e517ab2709010803019502030000018f020128000401010e0a010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block17 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],103,3⟩ : Box) :=
  MK (.cons zb32Block14 (.cons zb32Block15 (.cons zb32Block16 (.nil)))) 21 396 0x40a0108f206b2040039019601b1019e03000b0196019c029103000801880109740193018f03000438010cd6028800820600080a011608010c039c010abe06a2008206000a1a011212010c46010f6e01a7019803000a019001048c028604001201cf011203a3010c1c010a20010c7b010c0280010a0286010196018104000901da01c301c903000416010e01a30106ea01c304000a01d4010c02ab01074701f201a30300072301d801a60300040701018a7b03000e1c0102c401a40082060004140102b201a104000a5c010d4201d3019803000414010d01ce01f4019700820500072201ea019503000831010e018801092b01b30188008205000b01900181770200041c01080a010814010575019a0180008205000801980107450197020182fdae80d099af0896cfb4afbde10ff9f3e09cd50aaaea89ab03e0928f05f6df12cb02850d0b0a03020000019130000c1c01041801052f019502010300041f010c290108210101947e00820500041a01018f0200080a010189020104000e0a010a0601030602000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block18 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box) :=
  MK (.nil) 20 442 0x803ab010630010d03e701df0100061301de01000b01dc01cf010006019701ce01000801a401091401c7040103001101fb01bb01000532019f021cff8d95d4afbd49a7cfb2d2d51883fbe38923818ccf03fcff018f09010803019d020325000801c9010703ea0101000003001e01f90101ce018d00820600094501db0100060d01da010005019601cb0100062501ca010006380111038601c3040103000d02b3010901f8019d01000615019c01000801f8010501e301970100063c0196040203000726018f040103001401010f02a101997e008201d90600060d01d80100050d01c90100060d01c801000501b501c3010006018d01c2010006018d01050181019b0401030020540106020106300101970204bfd79fcbf6f499098f81dba9c49d18d2f6f5979107bfd2abbb018bbbc53ed33d1308032700072d01160101071b01cd0100061b01cc0100063501030602000a520101bf0200060d01be0100050d01b90100060d01b80100040d0101af0200070801040100063e01aeb781c8d3939d0889c2aeb2cb0ab4e39ebf09fbf2d102f6c104f31d01081e00040e010a0101050d01950401000001910200000306019004021000230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block19 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box) :=
  MK (.cons zb32Block18 (.nil)) 24 416 0x402010812010e59010a02f50109c3020005080109c2040204000842011002f6010a01a00101ab01880400060e01055a018301d5008205001201bc0106760108d101ce008206001003ed010c02f3010772019001a8030004080102a301ae0400084a0104a201ae040004080101a4018304000f1c01f201ab00820500051401cb01a9008205000c3e01094001fa019f03000c2001050c01cb019e0300080c0102ba019c0082060010019e01066201051701ba0185008205000656010501d901b5010006019c01b4040203000501cc0101a2fe9bd7e3fda303d58ca1fbc18f01d8cf87a0fb01bdb28283028093f577c503ad270d030a030200002a000b4001a50100064001073e019d01000b01b701890100165101061201094b01b10402000a0c01a702010300040b01057901a30100063d01a20402030008600101870200065a01146201051101b001820082050004520101a902030004490101a804020000019f0209edd3d7ec94d1068ad5afe5bf01ecceb8ed59f2b720b3030603019d02030000019b2b000a0c010193020104000601010e0a010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block20 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box) :=
  MK (.nil) 57 333 0x30617d20de70600040801089306ba04000424011622010701dc01a201ff008205001404a301077201c1028f008205000a3d010901fc01ac01a10300063501067101e20299008205000c01cd010caf029d008206000a01c10105320185029600820500041b010a9b02000521010a9a02000421010501db01e901000e01eb01048302000508010482040300060701dd01000601dc01dc04020300077a01a3040103000701eb01fb01000b01eb01eb01000c01a50102bf0299008206004c01f90106200101990191008203060d97028f00820e00084c011f8b02000429010c750107a7020005080107a6040204000c01c00105ff02000f4601bd020200050c01bc040200051101052b019f010004170102f5020300050a01f4040200000500050c01d30100060c0104080102c70401000006000a020103060200480101100c011208010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block21 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 20 421 0x1cb0200062101ca01001304ac01c30100052f01b701000601a901b60402000005000b1201b101001101cb01a70100050383019101000d0390018b0201b8c5a0c5e9c2e70ba4df90e6e8c106cf87e4c6bf02f396c2bd53d8f165a902a90b0803260011049d010901c201a7a6e7dcb6fe8d02df87ffb5ae9107ccb8dafeaf04e7cdc6bb0194a6bd0181cb57030823001d01ba013801b8010a02bc011501b0016cc3b295df9eef018e8dfc88d8b318dbffd08310bcbbc501f8d93d1303081e000828010a018e0118018c01076a01c70100064f01c604020300151801bf0100081801040a010b018c01b3040200072501097a01ad01000501c501a50100065901a4010005018e018f02020005710103060200053e0189020103001801b10108dbe2a1ea828d02e7c5f9ebd947a4fc892091f53fd70b0301081a00093501c30100063501c2040200042d010e4b01bb04010300074101af0100044101030100092d0101ab0200063701aa01000437010192c9d7a8d5a501b0bcf9f2a732a3e1e708929f01d113061800080101050d01a104010000018d0200000306018c04021000170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block22 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block21 (.nil)) 20 502 0x3060200043f010c72010901c201c9040103001202da01057601b70100061501b601000676010702cb01ad0100066101ac04020300096501930202000448018f020103001d018b01d1018900820500051801cd040103000601ca01040a010c6901053801b90100061701b801000601a50109018e01b30100062101b201000c71010731019101000543018d01000643018c01000803c4011b7b01c501860082030607000b02c301c1010004240101bb0200060d01ba0100056f01af0100061d01ae04020300072701a9010004270107019601a10100064501a0040200053d01030602000b1e018b0100041e01197901bb01000b4701b501000601f801b401000501f801a902118691cd8591c901cabbd8fb99b10da7cbdcd516d082e7018ef902df06030221000d3201a504010300042a01050a019d020103000701a70189020103000c01010d3001b70100043001058c83c9989aff1bdedad0c1eb0db4d09bb107c8eddf09f9ed04a7031c00066101093101b101000431010ec280869786914290869ba7a949eadeb7ef0883e3c708b3ed1e9501a701081f00040801040101053101a704010000078a8eadd5a3f309b99199a48d17a9bba8cd14d09c8d07e58d04a71301082300062b0101a30200060d01a20100050d019b0100060d019a0100040d0101870200000306018604020b00190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block23 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 24 607 0x60201084001103a0102810200050801028002000d02d601f50100063501f401000e01f00113038f01e101000b4801d90100060d01d801000501ea01cb01000601ae01ca040203000e02df010803a8010f02c701a3040103000973019b020103000501f3010dd79a8d98c8f30ccfcfdfa0f50c84a884f30f8d8a8f0bf5bd0fdd01970b08030197020324001e01010a038a0101d90191008206000a2f010f03ea01fb0100062f01fa0100083c010636010c02b601040102000b3701dd0100060d01dc0100054a01d50100061501d4010008029b01051501c70100061501c6010006019401071301a70100061301a601000b038401a10100060d01a00100055f019901000611019804020300070291019701000641019601000602d30123018f01a9018300820500050d01f701000502fb01ed0100060d01ec0100040d0101db0200060801da040200060701d30100066301d20100046301076901c501000902dd01a50100085f0107100197040103000d028c019501001802bd010d01f601ef0100065101ee04020300061201040e01053f01a104010300061e011001010c01b7010306020006019f010b4201e90100064201e80100055501e6f0ce8bb286a73992ecaefb851c83ade581059eb3a306aeb70eb3270d03011f00055b01085701091301df0100061301de04020300084c0101cf0200065601ce010004560105bc8585b9f3da871ef0bfb6f9b0bf0fa5e3eacceb12e5a5b6bd12ca8daf0384e107d5270d0b0a2700040801091001c70100083101071701bb0100041701019f020300050a019e04020300070a01990100060a010306019104010600210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block24 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 30 387 0x51001b801a7008205000610010a02010901da01e90100080e010601be010901cc01af0203cc87f6a2988a930694fbd790e9cf39f3ab98bf02fca4c958d56306030220000e20012001b4010523019501a503000901b801a301000555018501000601d00184040203000701de010502a90102c30200060d01c20100040d0102a502000601a401a40100050d01e50100060d01e4010005029f01d90100062901d801000901eb01c90100060e010701dd01c501000801920101ab02000601e901aa0402030030029901050c019c01a300820500072b018301a1008203060700082101076101f50100066101f404020300060601081a010f1c01db0100082a01040e01080101070e01b50100083901051701a50100062b0108019401028d0200052701028c0200093401d504010300072a01cb04010300040b01053701bf0100060d01be0100040d0101bb0200061701ba0100041701050d01ab0401000001a9020800043c0101a804020400080c0101a10201040024010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block25 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨97,1,true⟩],109,2⟩ : Box) :=
  MK (.nil) 38 415 0x637011ca7040af6e9c4e4fefbc118aa97c9bdb39920a591e4ea8362b392d313b3c12e9d751303010a03010003060e9304032f00087e010d8902000a440104c2d68d98cda4cb03f396cad7b9970e97f4cabddd0292b3cceb02e19111af1b0121000503a3010e4c01051501ff01000702a40180010004130104ab020005080104aa020011018f01d50100062301d401000623010672010f02d101bf0100065b01be01000b1301f10100061301f0040203000901c001e50100062d01e40100042d010d019b01c704010300117001b10100067001b00100080193010b6c01a30100046c0108020104770101e50203e1dca4cbd0abc508f7e48ff4dbdb42ecab89855dd8c0f504848907bd270b03010a0302270018010105230193010006230192040203000801010513018501000425010615010281020005080102800200062c0103060200095401ef010004540101ed0200060d01ec0100040d0101e7020300053a01e60402030004320127b2b2a793ebe6852b9d98fd8a9efd2cb1bdcad8ab0f88feebc37ad49f33bf39030822000e1401030601e3040106003f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block26 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],103,2⟩ : Box) :=
  MK (.cons zb32Block25 (.nil)) 45 461 0x30602000a360112e10409b105000502c00109b0040304000802d00107f502000638011601eb0105018201b0018e008205000602a20128eb04010400070e01f90100060e010701fe01df01000c230104ad020006028401ac0100060284010701b201a101000a02f101000002ff020500050a01fe01000902b801df0401000005000502d4019e01df008205000602010602c20101fd0205d3b5b0cac8939102fd87c9c398eb68d5f0c2db54efedab11a9e9348d630b03010a0302000001ed02012d003202c3010a01010f7d019101de008203061ad709000535011ad6040dad05000502ad010dab0404040005100180010006540106990200060c01040801059b04010400050701a30100060801a20402030005310198d9dacce3bfd510a1dfeb86f2b50dce9e9ec29f01bdd0b4a301b5d381159d3d030822000e01ae01048502000742019f01000608019e04020006070191020200052c019004020300071001eb0100061a01092601cf0100092601bf04010300086a0102990200082201070a01ab0100040a010508019b04010300043e01029601dc008206002c0101102b01040201030649d3020500041a0149d20424f1020100030624e904040e0004010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block27 : CB (⟨[⟨3,6,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨97,1,false⟩],129,2⟩ : Box) :=
  MK (.nil) 56 373 0x5029201b101a70082050009028201ea029f008205000c01e4010cda02af008206000801da01054a01a902a20082000600085e0115cf0200043b010d930200050d010d920200040d010ac702000508010ac602000a530105a1020005080105a002000840010501eb01cd0100051701f90100062501f804020300077d010702a801050801a901000701b5018b01000608018a0100067d0105028b01e202aa008205004c02c601064c0101980197008203060d92029f00820e00041f0117f7020005080117f60200041f01060184010bdd040104000801950108d90200051d0108d80402040006270107bd0401040008130104af020005080104ae0200063701064401070a01f30100090a01b50100040a010526018904010300050701f90100060801f8040200060701e10100061f01e004020300060e01051101bf04010300040901030602ad020500051001ac04020300067601070a01a50401030006640102a1040104005401010c0c0109010100030600000500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block28 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block22 (.cons zb32Block23 (.cons zb32Block24 (.cons zb32Block26 (.cons zb32Block27 (.nil)))))) 33 367 0x3060eb60e8b0082020206a306cb0e000601a2011a4e0102a102840400057e01fc02d60300044c012c8503c100820600181c011830010a02e601052a01bf01dc00820500120397010e03e5010502c901a001ab008205000e02010676011e01a90106a901b40400056b01b50188008205d902080005019401d80100041901050801ff0401030005070189010006019401880100070f01df0100060801de0100070f019f01000608019e01000b1301f70202000501c401f6040203000801930101cf01b30400043e0101cd02000436013001fa0105c301b20082060004490104a101af0082030604d5020b00050c01d40100064f0104080104970200111201c10100074301800100041201050801a101000841010e730102f1020005080102f004020400040a010b1001ff0100061001091a01eb0100062e010c6601070a01e50100090a01cf0100040a01050801cb04010300043a0101c201ae0082030608002c010110060103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block29 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨89,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 26 441 0x30602000603ca010284019204000603be010d6001fb0100061501fa01000d3401ef0100061f01ee040203000f03e301db0401000001d50700061501d40100081501051701c70100061701c601000801d001071301a70100061301a604020300094401a101000601a601a0040200000199021fc098d6c8bdcb03b380d4e4c902dcfbdd9520a4bd16b7210b010803019702032800043401084001096201950201000005001e01c501071201f3010006029e010b7a01e901000901f801d7040103000d01de01cf0100042701075e01c30100065e01c20402000556010d01dd01a301000439012792fee4a6c3ebc15a88dfd8feb2cb50a288c7bdc73881bbc48b1c99fefb0599b503d70b09010a27000d3b019d040103001101bf011e01c901094301f1018f0082030607000437010451010986a592cbcaa28f17def58383a6cf0bb79485e3810e8ce9c5e705b29ec50a8ee904810d0b010a000029000b2601e30100090a01d90100091c01c904010300086201070a01c304010300072c01b7040103000711019d01000611019c04020300061b010197020300050a019604020300062201018f0401040016010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block30 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],129,1⟩ : Box) :=
  MK (.nil) 24 458 0xa1f011ee102000563011ee0040fb50500051a010fb00404000006000b018201af0401df040006018201d7040303000803a80115e9040af70500056c010af40200086c01082b01078d02000e03ac0106c1020005080106c00200062b01085601051701db01000e0198010501000601ca01059802000801e3010512019d0401d3020100030601ce04030d00040d0107018b018501000601a50184040203000666010d5001f50100063e016ea4d5f9bf8fdba751c8efe4f0f2fb6cf7f3e4ee9518d3c7c4b50a96f98d03c8893903082400060c010d01e901dd01000612010b01d701cf0401030005500180030603000701c501a101000801c501061f010f01c10199010006190198040203000601a0010901a8019701000611019601000801a801028d0200060197018c0402000055cb84dfc3e7b30199f3bdab90bf09ceb389bf9b04ae9bbadb019af7992b99750b03010a290006240105a991ffb889d705e996fc8d9b04a1d5e7b503b2a8af04a0b7018f210d081e00040401040601061a011601010521018504010300041901041f010e1d010283020005080102820200061d010a0101051301f30100061301f201000a130101c7020005080101c60402000003060800050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block31 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩],97,2⟩ : Box) :=
  MK (.cons zb32Block29 (.cons zb32Block30 (.nil))) 31 354 0x18102000603f50180040200060393010201a606f00500043801166601125401097a01b801b603000b7a01aa02bc030008140109018001f702cb00820500140188010e1c010a1a01123a01081a010820010501ed01ba019a0300060e010501aa01af01f803000e4c010862010d8e01ef0400042a011202cf011001840107f201c5040004080101d7019404000e1c0107b001c100820600041401058701bf00820600082601064a016d6a0200081001054701c901b303000414010c5b01059701b00400080c0104df01ae0400044f010e01c301061501053d01d30100063d01d20100065a01074501fa019c0082050010018801053201c9018f008203060700062e0102b3020300050a01b20402030006610102a10200041f01040201030601bf0400061901be040200051101050d01ab0401000001a90700060d01a80100040d01019d020300042801019c040204001a01010e0a010a060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block32 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 25 399 0x43a01051901cb019b00820500040601091301bb0100061301ba0100061301051d01a90100061d01a80100081d010d01bb018d01000617018c01000617010901b9018101000601a401800100042b010f02a101ed01000801ec01073201c10100060d01c0010005039b01b90100062501b801001102e901ad01000801a6011301c2011e01dc010e01ea010b01fd01b10100061501b001000615010701cf01a101000601cf01a001000c25010501bd018501000b01e801fb0100064101fa01000441010d4501e701000f01fb01bd040103000f01a101b5010004230101ab02000601a701aa01000669010446010b01b601a7040103000774019b01000601ac011e01d3010a4401060401040f010919019701000619019601000419010c4d010289020005080102880200083201093801f104010300040b01054601e90100060d01e80100040d0101d90200063901d8040200053101045d010d1001b30100081001071b01ab0100081b0101a3020300050a01a204020300062401019f0401040018010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block33 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,true⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 26 337 0x602a201097101cb040103000b02a501a70100060801a601000a130102ef0200063701ee01000837010702a201d9010008490116430102b70203000501fb01b6040203000a0a010802a3010d02a701ef01000801d9010a1d01092801e30100061501e20100062801072601d30100061301d2040203000601010d01fd0108200101bd0203000601fb010d7c011602b001124401091501b70100061501b604020300051b018001000513019501000608019401000801a601063401111a01e10100061a01131801cd0100041801121c0102ad0200061c010a1a010b1401e904010300083801093601dd0100051701cf0100061701ce04020300071f01c90100051f01b9020200051201b804020300040a01043a0106320101b50401000001af02019fb0d3ededa3db7ad4dbc188dd029aa2cef5e901a2cdbeef0b8f990ca903010803022c0004060103060200290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block34 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block32 (.cons zb32Block33 (.nil))) 30 478 0x30602b801b9060004080102ce01c00400040e01071c01ff01d5030004080101ea019f040010220107bc01d1008206000803e30105d901cf04000c01e201065801048301c30400040c010622017e710200041001097f01fa01c103000614010a32010b8901bd0400080c0108f001bb00820600060e010e01ac010602ef01084d01019a0200046a0103af02000608010802ce018f01000648018e010007019101dd010006018201dc0100063101050a01c9040103000701f701a9040103000702d601e70100045301051301c901000602b501c801000801ff01030601ad01a5008203060a002a039201055a019904010300050701fd0100060801fc0100070f01cf0100060801ce040200060701bd0100065b01bc0100062d010501ba01e101000661011302b901930100061101920100091101830100065a018204020300135801e90100063501e801000c018e01052301bf01000469010c25010b2301af0100062301077f010604010e4f0102950200051301029404020400092301db0100062301da01000423010b4b01cf04010300091901c30100061901c2040203000e400101bf0200060d01be0100040d0101af020300051201ae04020300040a010a400101ab0401000001a502010a000630012a01010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block35 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block34 (.nil)) 75 329 0x61c011018010a8005f200820600041001100492010903ee01c502b6008203060ad003990b00066201090492019c02d200821ddd07000519011ddc02000801dc010f8f04010400050701ab01000508010caa040204001001a801050a01fd0100040a01050801d10100065a0105b70391008206003802a60109039601ee038000820500060c013d8702000a20011bc90200080a010de10401040006310109c102000a310108a902000a3101083b0104ed020300050a01ec0402030007029f01cf0100060c0105029301b501000410010b1201db01000612010601b9010508019b040103000701a901850202000501a00184040203000474016801010e0c0112018c01107c010a1a01143c010c580108280101b601a60082060008180104cb0294008206000c220106120103060dfd0289008203060a000e0a01080c0106040103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block36 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],89,2⟩ : Box) :=
  MK (.cons zb32Block35 (.nil)) 29 578 0x40601080195010cfd0406c702010700047901be040303000802d6010b910203000503970190010009039701c801000a03b2010e04e701098b02001603d10108910200050801089002000823011203ae0106970200050801069602000a29010702fd01bd01000a02fd010502d4019f01000615019e010008260105028e0199010006028e01980402030007048001f30100061301f204020300093a01fd0100061501fc01000d04d401db0100062501da01000a02ee01077b01d1010008028601000003b90400061701b801000f01e1019f0100066e019e01000613011903f00101a50203000503eb01a40100043e010802df01059302000400044b01920402cb0400065c01c90100045c01061d010c0193011301000601cc0113ca02000a019b010c02af010b8d0405cf0500051b0105c604030400062b0104eb0200063101ea0402b7020100030602b504040d000410010a3701065a01093701bf0100063701be01000c028d01052501b304010300065601042501102901049502000508010494020008018201042d010c01860111018001cb01000659010e019001f90100061701f801000a1701056401eb0100062501ea01000a6401093b01e70100043b01055401d70100063f01d60100063f010406010804010412010e0101051501db040103000b2a01cb0100061501ca010007150180010004110102c70200061501c60100061501071701bb0100061701ba040203000c270102ad020005080102ac04020400040801091201eb04010300040a01080e010306018f04010600090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block37 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 26 584 0x30601ed040006510101b70189040004490102d3019c04000801c901050c01c301000b0c01b104010300093f01930401030005070187020200053001860402030007018801c6019b0300063a011c03f2010285019204000414010d04b901fe01910082050004110101f50200062d01f40100067401050a01e90100090a01d701000904be01cf010005018d01c30100064701c2010005058701a5020103000701e101970190008205001801b101081d010b02a701ed0100062501ec01000825010a40010b049b01e30100062101e201001301d501d101000502c601cb0100066b01ca0100086b0111048101bd01000b038a019d020103000901aa01010100101a011801b3010802a40101b50200064901b4040203000e0293011301aa01af01000412010d2701a904010300092d01a10100062d01a00100042d010f5b019b01000801940109130195010006650194040203000902860183020103000818011602e4010410010671010b16019701000639010f61019301000501e2018d01000671018c01000601c1010f01bf018904010300062201092c018301001469010402010622010d2d0195040103000723019104010300040b010543018b01000643018a040203001054010d44018104010300040101147e0101930200060d01920100040d01018f02000621018e040200051901080101050d018704010000018507000532010184020004310109c9e3fadbed852aeaabbacdb728cc9ef4f71ae5a08b03e9b7059f210d081e000823017f0202000419017e040203000e010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block38 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block37 (.nil)) 40 539 0x30606b5028c0600040e010701b701b30198008205000806010c01df010406030604000929018601bd030004080104d501bc0082030600800a0004110108890200050801088802000a270106df02000a3101059304010400050701d1010005080104d0040204000901e201f10100091601d70100063701050a019f01000801de01029702000501de01f701000601de01f6040203000601ad0101d70203000801bd01d104010300055a01c001b7008205001471011a61011749010903a101075b01aa018403000507018374020004080101bd0184008206000a02010a4f0116019501070c019b04010300040401050a01970100040a01050d018f0100044901018d0200050801018c040300052c010c01010c01ec010617010801dc017d01000514017c04020300062b017904010000750600050b01740100040b01730202000519010832010b01da010501c301726b00820400041801710100050b01700100040b016f0100052f016e040203000801ae016f023db7c8af8be1e701acf18688c3f31bf5aaffed03aee98b03cfb73906030220000850016d023087b9dfe2a6b35fcebbacfe972288f5ffaf08acded50be9cf0ff13d0b03010a030224000628011ac3e5acaaf8eb159ba4eea4f903afb9a0fd02edd6b302828304a70d0b081e000408010836016d0401000005c5dfe5e98bf3099dacc8928f01e89b99df37b1e937fb04a5061f000813016b020103000a0c0103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block39 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 20 638 0x80193010f870200051f010f860407c702010700042601c301000845010411010ded02000508010dec020008110107f9020005080107f8040204000a560104d90200052d0104d80402b302010700042301ac04040300052301800100062d010d2f01f50100062f01f40100066101077d01a90100067d010c590107320191010006320190010004320115ecedcf9cc09f9314aef7c4fe9106a888eebd12ddb8b50181cb02f90b1d00087401028f020300052a018e04020300086b010803d9011601f101028502000610010901e101dd040103000801f801069aedc6cca8cdef07ace1b5e78be9098f8bf686f12297dfe725a8bf1dc74f1f000462011001860113029c01bd01000601a001bc01000601a001077b01a70100047b014d9cd2f9e3bbc9018eb3b6ecda8902a0f7aab6a9058294fbed03bfccf3529f04f3010800001cf4db8896b48b40f6afa6c8e30fa1a4f0db19bdd0e107f0d307bd1d0308000045000e4f01180284010b2d019b0100062d01097c018d01000627018c01000427010c01b701051101c704010300063d0101b90200065501b80402030006320102fc81ede7b5e1870df3c7f4fdd1cf0adae2afb9e105ccc395b704e7b38303c9ab3d0d0324000601bc01066c01106a01051301a30100061301a20402030008490101990200055e0101980200045d0135fdff8cdac89d01b78a829daeef07ea94f7c2c944ff8a9107abc703ad061e00061601080201080a011068010e5c017d020200042a017c0402000002e398c3d58ea104e1ceeec49b0c86cb9bf52c8e8ce369f5dd58d504a70d0b010a2600061e0110e7bba38ffb4dface9e991bded1f71d9ce30bf11b0301081800041001080101060b0103066d04010500050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block40 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 427 0x410010701d401dd01000601d4010c02dd010288a4e7f9a69fa309eae984f087c71c86ffa7b39d4eb0bdf7810ba1c2ff0a9ea504c3210d010a27000854010a02a40158f2c7b988f4a4e350d0b8dc9cf9b13e86e6bcc5f764dfcee5b32382f0dd51e5750d0823000e01010702b601bf0100061301be01000613010502a301b10100064701b0040203001002f7011e02eb010511019504010300067f01018d020300047601018c040200007bd0e8c59580ef0181daa3fecbb5048a83cdefb106a0f3c4a10199baa501e1e301b70b09010a000054e9c6e7f3fba301efc9e7d4c3c508f98596cb9701b593c8ed01a6c98f0182db03ad0b0800004787c4c5c1bea71dc8c3eda0ed0af4b98fa90bc9cddd0780b520df1301087200060801080e010a01b8011401b20110018a01790401000005c1888bada0d314aef7c4fe9117edebb9e323f4a5bb2fb19b1e952000075901019cb3a98d97a4a106c8e592d3e5c70cf7f9db8fd507aa99fe9907f0e7db09ce8108d709080000119ab4fd999edd27ffa2afa2eb41fbe9efe129e491c50684bf03ad3d0b03010a4700080601121601060201030602002d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block41 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 22 792 0x507018b0100050801088a02000801ca0104df020005080104de040204000a03f6010d028a01fb0100060801fa01000a04f0010b06ab01d90100080380010703a101e501000a03af014bd6f2fcaeaed503b6baa8fbe3cb0592ceb8c0e5038fd592bb02aba6d701f6dd059f130d032500070187011fe3e79fe987b8d918c8b98589dbd104cca6dea9950fd2cbf108c7cf0699210108210012700102970203000502af0196040203000703c701eb010006028401ea0402030008028c0102fafec8efc1a9e90fc4a69ba492f51f9aec83e28f63abe0af8701df98fcf501dec1a90190cd630d0b0a2a000e060119038b01df040100006588f8e4cfe2cb09d0c084e7e5a90ca48a9facfd1ae4bbd5e11dcde126df1d0308000066d6d48ee0e88301cbaac3c7c3d77f86d7e4ad05cd9eb74493028513440004200104e7d39b9aa5e315d9fdbce4cd16fad8a6f507f6ddab069aa9098779011d000b03c70121019901d301000e01fa0101b902000601c301b8046102010003065c04040b00051201800100090e01af0100060e01065a010201000701bb01086801028391cad399fad902b2fe9a9ffa8b78d38abdfd308e86c321e4b72c8b3d0b03010a22000404010e6901176101e10100061001092001cd040103000801fa01153101a90100053101045e019f0202000520019e0402000005001001cb010b12018d040103000e019f010185040100000298f8d09cbbc3bf7c92c5a9f1f935a8a991f731b0c3a307ddf701ed06000001a2d6b8ef96fdf507b990e4c0c7890693f19191f908ec9ddfbd08e1869f08e3c30cf56303010a00001ef7cea288cdcb018f8f95a3e3fb57d3b2b28b0fed9edf0fe9ef0de9210108000001938ba3e7f4c7e7038abeb0c8efc109df84fadde9029bf8a2ad3dc5e713db270308019100040a010a2001047f011c018d016d040100000787d392b7ffa541b1d0d080df3ac3d996b10595c5c14099571e00043601d6c49e9692f11397db91c3d319f3ffcd8702c9dced0198b9751b0108000052eae5be9ac7149f9895df0cd0afa705bea10b0132000914010a0601030602000420010a010114190103066104010500130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block42 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 24 463 0x4190109038b01d10100061301d001000620010502f801bd0100060d01bc0100040d01029d02000602eb019c040203000634011202a0010f2201f90100095101c90100083501061201092f01bf0100061d010502be01b501000602be01b401000902e201b101000602e2010b039b01a3040103000702c601a101001c0391010f018701bf0100042d0108dea494b49fff038ac2fadcd302f08986c709dab310d5210b01081b000d5a01ad0100045a0120aafeaac4f0b301a89aba81b7d304a88886ccf505c8f58b8307a193b57cb103ad390b010a25000601980102cfe9f4f3b7f301d8b6e0bfef4bcefb83318aad018ef96b1b01081b000a01010533018f0401000009ea99ad98be8b01e9ff9bfaf303aca8968b0ae0fab908dfb904a7030108230008490102850200053201028402000432010fc8d8fedc84db0190d78ade93d559d4b5aa9d25a48bd70badff01f71d03081f00071701f10100061701f004020300062e01072c01c30100060d01c20100040d0101bb0200061f01ba0100091f01af040103000a3b0101ad020300050a01ac04020300072c019f0100042c0103ac968bb8d08f07c1c1a9b58736d2a28316e5ff08eb0b0301081a00040801060c010306019d04010600250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block43 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 28 629 0x306020005019e01fd010006019e01fc010006019e01074b01ef01000a4b01019b9fff8ea5c1c3359aaff6e0f328c18c8ea1158eb4cd1b9ae517ab210d1e000902fc01192e01d7040103000a45010624010c01eb010f3301b101000633010901ed01a301000601ed01a2040200056401080291010d028f0189040103000501c901abc4ebd2dfef01a9bbffe6b301b8dda3c507fc9b0a87510b0119000501d8010b039401d3010009039401c904010300040d01071d01bd010006048701bc040203000a02f501082f0101ab0201000001a902029293f8e48cf703eacee9f99b01e6eac6fd62f4d702c4d163210308030227001720011401010c4b01077e01e30100064b01e20100044b0175bfcb8688d98902f8e0deea8a8f0599abaed4b105f6cdb49702c1d2db09febf03ad1323001101b601050d01cb0100047d0102a90200063301a801000433014df1bc87a1bedd018ed2b385bef551bed8dcef5091f3bd01939f872a81390b0820000733019b01000633019a010004330102f0e5aff3f2ab08a2ae99f08b12c8d5e4e3048af9bf03fbc116cd710b1d0009019b01028302000501d501028204020400073901cf010004390138eca7e1f3f3a920c48ba7e8a537c9f4b39f13eb879b28ecdf52f302bf1d1e0005018d01040c010d5501c504010300074b01b90100044b0140809484d8f0990ba7e7e4bd9b0986d3c0cd0493bedd01b3d501b70b1c00041b012fa4dafaa8a2ad32dbaa89cd1280f4cb0589f3089d270d01081900040101093001b501000430011fc48abdca938f42fffe9fccd90499d2bf8b0395f1a302a3cb02bf270b081e00040801040101050d01a70401000001a5020000030601a404021000250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block44 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block43 (.nil)) 28 507 0x30602000415010501db01970100067a0196040203000803e701073c01f9010008048c0109028701cd0100061301cc01000613010501f401bb01000601f401ba01000634010901b3019d0401000005000b04c601e10100060d01e00100040d0101d50200061501d4040203000b05ee01c70100061301c601001901e6010e01e401260483010b1f0187010006530186040203001704a601eb0401030010028d010a03bc012302890110028701094801db0401030011029001064601170290010d03f701bf01000903f701af01000903f701ad01000601b701ac01000903a301a5040103002a01010a1201052d01850401030005480180010004230102eb0200062d01ea040203000d3901c101000a0293010b01af01b101000601af01b001000642011501d0019504010300091301db0100061301da04020300092e01d10100061301d001000413010701e501c30100061b01c201000e1b010d01ca01085c011c0101131d01f70100061d01f60402030012230102df020300052001de04020300082a010a26010b2201b704010300071801a70100082f01040a010a4601028d020004170101d70200061f01d60100091f01cb04010300040d0103060200053501bf0100063501be04020300071001bb0100081a01070a01ab0100040a01051101a90401030006110101a3020000030601a204020b002d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block45 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 28 484 0x30601ff01a100820800070c01c50100060c0105019e010802ee01b90100060d01b80100051a019b01000624019a0100040d0102eb0200060801ea0402000607018d01000602db018c0100067501090e01e90100087101080189010703dd01cd0100043e0105019401c101ad008205000675012801960104a30200073301f10100064d01f004020300090c01a50100060c01051401890100060c010501c20185010008019d01051301e3010006018f010501db01df01000601db01de0100065501047a0101bd01ac0082030601bc01ab00820e00240101081b010901fb01f90100061501f80100081501052501cd0100063f01cc040203000518018001000410010508018b04010300122501091d01f30100061d01f20100061d010e580102cb020005080102ca02000c01ad01093b01fb0100063b01fa0100043b0109bb9cd3a2e99d0c9eb7adbcab059de093df03b9dd9503869f01f70b01081e00040401040f01095501ed0100064201ec0100044201088e8ca2e8deefd707b5dde8bb9dbf0697bddde0c702a5ade505ce9702bf1d0108000023000d3601db0100053601d70100061301d60402030008190101c3020300051601c204020300040e010426010a1a0101bf040300040601b9010004060101b102010400080a0103060200290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block46 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 29 454 0x404010c250105870403000902a80104fb020300051201fa040203000f02f301b501000d02f301d70100062f01d601001102f301b301000c02ba0102ff020300054801fe040203000a66010802a1010ad1e1ee90aea2db0aff87c8d4e7e918caf6dba301d799d901de8f06c90d01082000131e01970100081e011502a0018501000601bf010f02d901f101000a02d9010e02d10105039401d5023ee18fddceccdd33f0b2d2ed8d31ef96b3b723d583a530a1d763cd630d080302000001d102270006038001bf02010300100c012802f80106260106040110019e01071201d3040103000e2701049704010400061501052501c1020200051201c004020300055d01800100041001050801a101000863010e5d01113b01ef0100075f01f0d8efbac2c0873e8fc488f5ef43cde5ed9b1db5c7c709b2af0cf5570b081e00106701052c018f0100062401030602000b1001ff040103000d4301eb0100065a0102bdbce5caefa6a711939ad5d3f1bd3c85e3f780d913c09ad3ff0591d2cf02c7b307bd1303010a27000e4701071701e5040200041f01cf020200050a01ce040200000500050801cb0401030004180101bb020004060101b5020104000c0e0103060200270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block47 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 42 592 0x3067a7300820600051401ff01cf008205000c0392010d02ae01fd0100060801fc0100081b010b049901fb01000601e601fa01000801e6010701c9019101000e01ea0101d9020300056d0128028a012201ea017d8d0200052f017d8c043ec902010003063ec604040e000634011ef302000a34010ce104010400050701ff0202000501d201fe0402000607018b01000601fe018a040203000701a301e30100060c01052101b10100062d01050d01fb010004210102ed02000602b301ec040203000a14010702a901870100041401080201030602000501c201070295013c010113019e018601000616010cd801c90400040e01067e0109e601c7008203060800050701a3010005080115a202000628010408010e8104010400050701c30100050d0108c20200040d0107990200050801079804020400053b018000000504000602a30105c60403000601cf019584dff1c6eddf019ab1cca6bd8335ca959fcb1ff8e89b2ba4910af5510b081f000e02b901050801a50100062101091f01ff0100061f01fe04020300074f01d30100084f01054d01c90100064d010501a20159d29c8decebaaa902d597bbe0b1a89f03faa18d92baab0297eec2a28318c5ece90d8cf301ab010828000810010513019b040103000801b70102950200060d01940100040d0102830200050d0102820200053b01f50100061701f40100091701eb0100051701e10100061701e00100041701050d01d70401000001d50700060d01d40100040d0101c90200061101c8010008110101c702030004460101c604020400380101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block48 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block42 (.cons zb32Block44 (.cons zb32Block45 (.cons zb32Block46 (.cons zb32Block47 (.nil)))))) 29 448 0x306029a01be060004080101d901a7040004080102ad01c40400046801074701e50100064701e401000847011767018901e40082050004120153c90429e7050005710129e40403040008130104c1020006019201c004020300090294018e01e20300043401038701e1008206002601bf0107b701e0040004080105de01dd00820600062f016687043393050005170133830403000013cf080005270113ce0409eb020100030609e704040e00061d01050801ef04010300050701850100050801048402000619010b02c401eb0100066701ea0100065f01055b018d0100040c01076701ff04010300055f01e301da0082030607002c02e001050701c3010005080105c20200080291010c3e01063801054c019b010008640101f401b0008206001c0101063c01060401151801dd01000a45010d2d01c70100062d01072b01a50100062b01a401000654010c31010513019701000a1d0102810200052901028004020400071201cd04010300061f01094301c3010004430101b90200061301b80100062401051101b50100061101b40402030006170101a7020300051201a604020300040a010306020008320101a3040104002801010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block49 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],167,2⟩ : Box) :=
  MK (.nil) 41 411 0x306078104000508010780040204000a4a01049302000601fe019201000701e501eb0100060d01ea0100050d01af0100060d01ae0100050d018501000601c401840100043101071801f301000418010c020103060200050d01a901000502cb01a301000602a101a2010006018b01400101073601f501000636010501cc0160e591989793ebe92accaaf7a4b8d334f7fd8c84d311c3e5b3b50f90e7a11ac9130108230006170105950200050801059402000a2e01071501fb0100061501fa040203000a2901049902030005140198010006290106120106430104890200084301051301ef0100061301ee01000b2001e30100060d01e20100050d010601900103a80200061f01072e01ff0401030006110102f50200061301f401000b4401ef0100061701ee0100041701050d01e50401000002d90700060d01d80100050d01d50100060d01d40100052001c30100061301c20100063a0104400102b90200060d01b80100050d01b10100060d01b00100050d01a90100060d01a80100040d0102a70200060801a6040200000306029f029a00820d00430101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block50 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],147,2⟩ : Box) :=
  MK (.nil) 53 436 0x411010e01000603aa010e01000503aa010501b401e001f7008205000a01a00107048101a501000670010d8dd196ccb290f70bd7c8e7a4f8f704bfd583cb9d01c5aec8c378f2950289ed028509230007380104e502000602fe01e4040203000503c001dadbb2e49ee7cb048ba1c1efb89d01c2f8a697e74d9df9cf5c9fe101c0ef03fb010822000801010502b801890100080e01050c01cd0100060c01050801b501000a028c010802860102d3020004060102cb0200070801c302010300052201b601000422011c4a0102f702ad008206002c01011801bd010801b50154d304248a8ed395e891b50186dfbf99e1b6bf01c5cd86b894897cf8c5dfed08a5d2c305a5a90fdd1308032b000414012aa904030400067c012ba10415d9020100030615d004030e00081f01128b040104000513018000000be105000508010be00200042d0106120109d1020004120106020103060200050801f90100075901c1020200055201c0040200052b0103ef02a80400144a0106240107d7020004240106bb0200060d01ba0100040d010693020300040a010692040200000600040801058104010000030604ec02a700820e00230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block51 : CB (⟨[⟨3,6,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],211,2⟩ : Box) :=
  MK (.nil) 67 391 0x30605aa03940600040801049c02e304000503c101a402be008203060a8e03d300820d000b04ad010801b1011dcb0200060e010701a301bd01000801a3010b8b0200050d010b8a0200050d01fb0100060d01fa0100040d0109ad0200060801ac04020300057e018903c8008205002a03af01018eaa03c1008207000c039c01119203bd008203060d9e03b300820e0004080123d504010400050701a1010005080117a002000a01b4010f8b02000c5c0109d30200084e0107df0200060d01de0100040d0107970200050801079602000b1301ed0100061301ec040203000802a80106db020300050a01da04020300066a0106890200085801050d01990100044a0105890200050d0105880200052401d50100061701d4040203000c300104a30200060d01a20100040d0104990200050801049804020400091e01fb0100041201040201040e01050c01df04010300040401050d01cb0401000003c70700060801c604020000030603bd03ab0082030603bc03aa00821500700101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block52 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],367,1⟩ : Box) :=
  MK (.nil) 19 499 0x3060200064a010801d501051301ed01000601a401051f01d50100061f01d40100041f010821010a6b0106910200050801069004020400087201046e01729eb898e5a7d302ddb0fba1e2e3048cd0fe8fbf01cffcdaeb1198a543a51e00052b015495cac68b8bc70199f7b595c29b37ee8b81cb2aecceb50e98e715fd270d03010a21000802ed011601d40104f90200063701113501e70100063501e601000a01fd010d019d01cf04010300061d0104790109018501cf01000601c801ce01000801c801096e01b90100066e01054a01c301000462010480a4c882fee905ecc7d6bfab62edeed101a495b101cdb30987511b0006210102c1aab9ddb6bf03e8b9dfada90486c1d48901dcfbeb01a595210b01081d0006180108720111019501af040103000650014fbee5c4d0b1dd05edb8cff08f08d1aac4ad0da5e4cf23f18d75db03ad3d0b010a21000801010f29019d01000629019c0402030005080180030603001729019701000608019604020300051c010601000614010410010e7901030603850401000028f9e9eeb6fa870190aea7efe28702e4d9d6f6df31b0c3a34edb810de93d0b03010a2a0004210117bcf490dca08f1acdb7f5c70180c2ccd103b585a102d4f905e539031c0005200104d9bc85e7f69b13d484a083b31297f3e5d123f18d348d01b70d01081c00150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block53 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],89,2⟩ : Box) :=
  MK (.cons zb32Block48 (.cons zb32Block49 (.cons zb32Block50 (.cons zb32Block51 (.cons zb32Block52 (.nil)))))) 29 565 0xe02f3014ea104279105000552012790040304000c25010e230115010006230115e20200083e010801b1010a0292010be30200051b010be20405f502010700043c01f10404030006280106ed0200061701ec01000a019201052701a50100062701a40100063601045e01094c01e50100064c01050f01a30100060f01a201000667010601000604ab010601000704ab01070a01c704010300071201d301000c04af01051b0197010008048d01041701064e01058702000508010586040204000803f20104dd0200061101dc04020300071701d10100061701d0040203000c680104a902000400044301a801000a01950105018501ef0401bf020500090182010701f801b704610202050008300107038e01c30404a30400052a0104a104030400087a010674010e0382014d8f0426c90500051b0126c70403040006280107d9020300055901d80403f302010600046901ec0404000002ef0700061301ee01000a1301029302000508010292040204000a1901019d0203000560019c040200000500141a0107d506850400064601106c011208011001e4010a260101fe01f40400044201080a01102201100a010a01a001066a0103060e9802a10082030613d70c00053d0113d6040c8eae82f2ccbeab20a0f0b7d7d88d7d9be1dc81c106cd96da8101f4f18d51bf06993d09010a030100030609eb040432000507018d0100050801108c040204000844010acd04010400052601800100061e01088704010400100101100a01080c01060401030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block54 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],83,2⟩ : Box) :=
  MK (.cons zb32Block38 (.cons zb32Block39 (.cons zb32Block40 (.cons zb32Block41 (.cons zb32Block53 (.nil)))))) 24 520 0x60101066f01061b010841011101000601a0011101000701a001044e010626010ea702000508010ea6040204000803e4010cfb02000508010cfa040204000e01e5010df5040104000e0395010b8b04010400061901041501042f010abf0203000501ba01be010007370180000009970500060d0105028c0109830200051701098202000e04910107df020005080107de02000a01c10105018901870402870400055701028302000657010703b401d701000603b401d60443f8f6aedd9f05dbc2978985089aa0c0f7059880a3119893059f390108032000041d016b0404030008010108320173970439e10500051c0139cb0200061c010a52010ab30405a10201000306059904030e0004040104080104b50200083c01039902000608019801000417010a400102e70200062701e601000e02a201051301d701000a700102970200050801029604020400066b010a670104064aff85a9a5e7c701c599c789ee9701c7dccee58301dac09097018fdaeb1bb5018f1324000901a1011d3c01e30100060e01072e01c504010300040a01040801061c01185f01056201bd0401000056c7908a82e79101adc980929701d08df2bf3ad0b701abdf3d06000043d9e9cfaa9e9102e8cfb9edf3d967809caa8117bcb1d102f18902bf270b084000041d010e0101091701b50100061701b4040200050f0108130101a1020000030601a004020b00110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block55 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 25 499 0x4110101df0200067701de040203000e01d901113201d501001102f501cd01000a01c701040602001302af01bf01000f01d701b901000601c7010504a901af01000604a901ae04020300064601019702019ac886a0b2b29148afbc96969f2cf8debaff04e89bf70398cb0ca503010803020000019102290007540116180116019601060c010608010616010d1801b30100171801ad01000828010f5801a3040103000d48019f0100116e0197010007018601010100061601160390011101ea01b101000826010e01d6010f2a01a101000812010918019d040103000406010301000501fe010b019a01950401000001850208c7c8e684d3a90edbbfabb0ed028ad2829f03cab6b10385f703890d0b0803018302032b000668011201e80111c9e4d8fbc5bb1badaeaf88e710c2e3e5bd06f089af0488ef03ad0d0308000002a4f9cefdcda0c70befddb9aaf18f08b9bfb2c09901c3eee6df01f385fd458101d10d03010a46000a0101077c01ab0100047c011d80b992adaab122e2cda2d1fd2c82888ecb09cdfbab02c2a105e51301081e00093201a70100063201a6010004320128f5d7c2908aeb589f8fc5d9f702afbcf49afb73e9ecc90198fd01b7061d00083c01019d0200060d019c0100040d010199020300050a019804020300061a010191040104001001010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block56 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 29 515 0x306028001a2060004080101d601940400040801048701aa0400054601800100051101e5010006039e01e4040203000902e501bb01000701a001ff01000601a001fe04020300093001e7040103000602970101f901a9008206001c04bc01051e01e4019e0082050006020113028c01c7019d00820306000001ebbac5aeb5e8e707ca8dd2b2f6d7068284f6ddb1069cd1b7c768af02f91b01082a000d01d501c504010300050701b30100060801b2040200060701950100060d01940100040d01028902000601bf01880402030007029301f30401000001c70210a1ac9de09ff58f2e95c8dfc1bd95018eb5c081b4c502a999a7e0b30194b5f1c312f4f9148139080331000601c201b30202000601dc01b0019b008205001c02c301082b0111f4c0c2878ac4c521ade7bafc8e8d15eddcf7ffe903bdbdbfcb1fca8d1d00040401123301051501b70100067301072501a70100062501a601000c25011001cf01028b0200050801028a02000e1f01095901ff020200051a01fe04020300040601030602000c018d01050801eb0401030004790101b90200053001af0254cfafbcf2819b3cd3cce2dcc1269183f9ed0ee3e4b56ecd02eb031d00063101072f01ab0100042f01019f025784b497b5c5a701b5a2a2d993dd49acbe879b0cefa8c101cf83210d010803022300060a01019d02010400161a011401010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block57 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block55 (.cons zb32Block56 (.nil))) 48 571 0x306068702b70600040e010701f701a5019e03000422010e9f0297008206000606010e04830109df01e704000414010c03f501069601d200820306059401d000823b9310000519013b92041dd102010003061dc904040e00050701f301000508010ff2040300060701e901000508010be802000a02f00107f902000802f0010491040104000902af019701000517018701000601f001860100091901c904010300050701a901000617010502a801050d01950100043201028b0200050801028a040300061301d001be0082030607000502c701df0100061901de04020300077501db04010300050701d5010006018401d404020300180101227c011c64010d01f701b701890300050701997d0200050801eb018e0082030601e50900065901e401000459010c020112039e011601b901070c01b904010300091901b30100057001a90100065101a80100065101050a01a30100090a019b0401030007430187040103001601a8010a5401061101018f0200061f018e04020300064101091d018b01000501ba018502020005100184040203000c160101810403001501c3010402010601a2017f01000514017e0100086d017b0100043101770100050b01760100040b0175010005430174040203000601011277017d01000413017b010004050175020103000829010d4f017b0100050b017a0100040b01790202000409017804020300063b01730401000001f98485fdcde102bed3de84b90184aca1971199fd198b09061e00081901710201030010120103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block58 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 18 468 0x3060303000550010f5801fb0100060e01074a01e3040103000a5d01063601358e80b5939eb301d29fd7b5b0b966c2d797a512f1a08306d8d1091b0005018e01174701c30401030008250101b50200064501b4040203000603b8010603b401200197010511019704010300062901018f020005019201018e04020000568987c08bcd1df8f8adc30dadc8d12182a906a301061c00064c0138f39496ae9daf0af1f6dfbddf038bab9e9302c7a2a905a0b304811d030800000ec088b198c7fb13b0909e919913848c98e91afdd0cf12c58922e56309083e000a0c0122029d017b02000003067a0402000002bf88aba086fca701a9b0b9d1948f019bc4819695549debeb21dcd929bb632a00056c01f48fd181a2dfb104d3bcb3f1d5ad05fada9bb5ed05f68ccac304f095af6caf750b09010a000029d0bdd1fb9cc502acfed1dd8d9903a7ca95a3a502afcdf8ff17a9830eff210d46000422019581ca87dddaed01aacfc2a8decf7fdbdae7ed18a6c5b106eae103ad1d1d000453010188aceaadbba39d018e959589a1991e85f0abdf078f95cf0491bb07bd39090800002200103f01318dfab8f2b8bb0294d5b3dafb8501e4f6fbcacb1d8ab9ed039ce7671301081f00040c010a0a01030603060400310101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block59 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 18 515 0x61701029f0200050801029e04020400060a011002ee01113201ed0100061001092201d701000622010601be010e03f701070e01af040103000601c3010501b501a3040100003c8ad1d28cf9b30b89a9d7c9f102fcbdc3d3038ebfb73cbf01d103010800001083f1acb3bffd0cd2d8eff4c70ee2b79add09b3b4f30bbffd02a9060000079ff0b8d5eef6f10eeef7f8b2f89110e584e4efd906c6eb9ab105ead0af03d2c71b953d0d010a69000a3001088888a3f98ee71abba5838dc1148ab6839f03d8908304839d0bf1490b09010a2000147e0107150193010006150192040203000a029c01018b020300044601018a040200000192e9cd85c3d0a31bb0c0d6bef309fbc6e3bb079dc5a77f9f04a73d0b08000025c1b1b7fc90bd25ba80eaefa910c28daec77db4972c8b018f0d030842000c01d5011201df016f0401000004bfb3fe8c95bee30accebacb68b9135a99882f19b02fcb5808909c6d7b908c6b712e90b092a00047f016eb79dafcb9e93028cb7c6caffbf05c1d9d6ae8d0691eeb7bd06cebcc50af7d520c101db0d03260009560134ace2caeabdc101baa6e3a9e1b932a6c39aa517d1c1c909febf0d9b0d0b081f00062f0156feaac9a88c83ed72cb87ae92c2d701cee7c6c2d5890285b0dcceed2fb4d69b2bffc512e91b03010a29000c18010a060103060200041801100101060b0103066304010500050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block60 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],89,2⟩ : Box) :=
  MK (.cons zb32Block57 (.cons zb32Block58 (.cons zb32Block59 (.nil)))) 23 464 0x2000a04820105bd02000a039d010471010a7701049102000602ee019001000b02ee0185010006038e01840401c5022888c0a2f0b2f709ffd094d6f703bff481e70591acbb0488ef130603042200064401040100072a010502d101a901000d03b101f701000701c301800100041c01040e010f1e01eb01000802860115018501e704010000479895a3a0d6e301a0b8f9f7f9b9028fb08ce0b501dcbef4f902e0defb02e19102bf0d0b010a2b00065d0102e0c19ec58701add9f3e55fdfb901abdf630b0301081600054901f2f1a5c1e7f69b04dd99bb9ea1cb068ebdaeecf963f694b30be6f90aeb27010820000601011301e001dd01000663010902b201c101000602b201c00461030005260160040403000401010e01fd010c9902000519010c980406930201000306068c04040000040604db140005080104da0200084a01050801ab01000a018b010b1f01f70100061f01f60100061f010c4401051301e50100061301e401000a01aa01029f0200050801029e020006019701083a010e3c01113a01e90100060e01072c01c90100082c010c28010a22010d4301c104010300040a010608010e25010c2b0101b9020300051401b804020300040c010a1001030601a3040106000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block61 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 16 491 0x3060080040005049801b90100061901b80100082c0102f50200061b01f40100061b01082c01051301a50100061301a4040203000801ae010285020005080102840200142e0101cd0200061101cc04020300067e0101bd020300052201bc040203000c019901136501ad01000465014dedd2cdac9eb176d5febc92d701c8d7c5abb10fccbeb903e0bf0a87270b08000033b0cfa5ceed9f039f8e85ebeb9906f0d3c9dca304f4b39cb502f3d0dd01d78104f30d08000047000e36010b1201a501000612010a02b701019b04010400040a0106028b01060185011a0287017b0202000463017a040200000af3f6b7f5909905accbdece8502b9e9bf9f04a8c69503bec703ad272100043c0108c6beb389e3fb2ba1a08798af4fa3f388a962cee5c701d4e7eb07c36b1d00054301d593b9abacdd0bb782f5f510a6ecd902ccd311c1270b010818000b7601b2e5f89e97f70a8ccfde80ff03eb81aecd02e1f4bf02e5cb059f130308000001858189f68de6d506bbc7c3d1fdbf02a7f3b4aebf1fe1b58507f0f103ad0d0b3f0007270167bcba99c3bf89069c9599faebd31db8f2caeaa9029ea2a8ad4cf98f05eb0d010800002300080e010a46011842010624016b040100002acadc90a6f301cac7d7d493039fbf84c101f1fba944eb1c00060801030603060400170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block62 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 30 610 0x4150104210104890200050801048802000777018001000718010701970111038d019501000622010604010630010f1801fb01000618010c03ac010503b5010e04d301ff0100061301fe01000b1301f10100061301f0040200050b01055601df0100063b01de0100093b01d90100111201c504010300056d010601000903ea01c1010004170101b90200061b01b801000902fe01b1040103000703a401ad01000603a401ac040203001e010113018c01f3020200050c01f204020300097b01db0100047b0126b7ee83e0dc85279de5a3ecf911b6928f9f28a68742dd3918000501a7011aed8bd8b4f0bd7fa6adf8bd8703f9a28dba83078afcbaf902f9aa9364af018f2000067b010baa90c2b6fdf11ffc95b7d99f05b9c6c28f079be8830b8fbf0a87210d1d000901e5010c02800103b30401000020a7b3f9d2e7e538f197a4ad9701cc92ccb18f2fcfc7bb26b08d0999270b03010a2700041e01138bbecc83cdcd20f181c9cb0fd8c3df3fc1e352e101f30b010800001c000c01a901093201f90100063201f8010004320112c8e5cdd1e3f541b5a5aeeffb62d58cbdb90199e6e48d59f2b7089d1c00096f0102e30200060d01e20100040d010201000674010201000a7401f30100054101d89c8afff3bde901e9c4fbcbfd9d4ae2fcb7c91183bdbf02cd8f07bd210b1e00056f01073301e70100063301e60100093301d501000c1401071f01d104010300040d01073801bf0100063801be0100093801bb010004380162e98dbcc7c701c9f1cce1fd0183dcf6e701cdf5cd02850b0901081b00061b0101b3020300050a01b204020300040a01030601ab040106002d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block63 : CB (⟨[⟨3,7,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],103,2⟩ : Box) :=
  MK (.nil) 27 520 0x40f01048f020007039d01f7020200054301f604020300062b0145c2fbaae5ddff02b2f8d1d580eb059284ad90b704b98ef5bf019984c301bbf97521082300061001115d01a90100045d017be2ccd9dfa5d303e08a8abd88f3149dc1daf303c6d6ab02b38704811d01081f000a3c0106adbb87d2ec9101bd97b6bb8d03a9a79ba302f3b0d538bb0d031a000602ac010e7e01038d040104000404010601d801073101e10100063101e0010004310142fdf5f3b79d8147d0cdbeeded0dfdaac783059eb3a304ee8d159d630d1d0007310102870200056801028602000468015fc8f9d49581ff2bd2aaa4fc8b21fc96dbdf0afbbbb904bd8f01db130308000020000d01fd01f701000470012aa38ed993f9f178c6d9eaedc30284c4b6e89d0590c5e4bf05c5ed8f02dcd703ad272200087301e50100067301e401000473013b91fbeab4fb8f0182b8a4a5cfc1028fdcc0b2c705f8d3a1eb0bfddad70fe39905e51303010a2600040a010b018d01df04010300073901c901000439010498c9869ebaa302fdd381a58b01eacba89921808b6c9b02851b01081c0006550101c70200066101c604020300074a01bd0100044a010ed6f5eb8caef557fffba0ccf92b9fd5cb8704dc988b01a9b105e5030108000003e1bda785abfd1589ca8ebab126d2cf915b85b107bd09063800080101050d01b50401000001b1020000030601b0040210002d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block64 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block63 (.nil)) 32 692 0x3060503000602fb010594040300060701cb01000604da01ca010008150105028f01e50100065d01e4040203000f1201bf01000801bd010904e5018704010000029d07000617019c040203000d05a0018b01000601f6018a01000505ff01f50100061501f401000815011502940101c90201c9f29087ebf5ff27bfc7fc93cd20eddbd4c91ce9b0ff05a1b151060320000563012806a40106120109039701eb01000701980180010007038701a9010006018801041b010b2501cf0100060801ce010008018201067c010f039701ad0100066501ac0100061d010f1901f90100061901f801000640010b01b9019501000603910194040203000d02cc0183040103000d03c901ef0100065501ee01001302ea01e901000f1a01d10100091a01cd01000410010b02c001c3040103000702b601bb0401000001b707000602bc01b6040203002a01010901d8019d8eaa9b938dbb02fd8e94def68f02fde2d2e7af01f3d8c7c901d69b9102c4d106990d03010a26000e01a30104f10200061101f004020300064a0104cd020300051001cc0100082301070385019101000b2301bd0100060801bc01000a6f010508019d0100062a010604011802ae01053501ed0402000501a0016ba6fabbc9ed2ff9b9d3c955a8c8e909dfa3018f01061600105f01028f0200050801028e0200062701084601051301fd04010300093801eb0100063801ea04020005300159dcb8ba858301eab1e6f4953afe9ff104a1e5089d270b0108190008019101093e01e502020004140101e40402000001cf0800053101cb010008310102e7e0d9fce2eb1096aab8b50fa0aca90bf4b902a9131600075501051401c1010004060101b902010400043d01063b0101b5020285a1eac1a79709f2a1ea80910bc0eb9be9089d99f305ddff16b706030221001622011a0101090c01cb0100080c01030604ab04010600070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block65 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block62 (.cons zb32Block64 (.nil))) 35 555 0x4750105b9020006029301b801000a270107029101e7040103000b1501f90100061501f801000d1501d10100061501d001000801d70105029101950100061b019401000b029b01a3010006029b010704b9011104de018f0100061a010902a201f9040103000802860108019f0101cd0201000001c30201b3bb80b4c9c7c776e8bfbfed95019ed68bb0930cefa8c1018cef1b0301080329000703ae011820011601010e02d101058b0200050801058a040204000d02be01c301000802be0103060200071c01df0401030008028c011101f8010703fc010d470185010006028801840100060288010513019b01000613019a01000413010702dd018901000602dd01880100095c01f30100062c010b1a01ed01000903b701d5040103000d02db01d1010006019901071101c70100061101c604020300071b01bf0100061b01be01000902d501b90401030007028a01b301000601f301b2040203003801010633010a028801061001067901049f020007790180000003ed0500060801ec01000a4601174201a30100061d01a2040203000823010b25018701000608018601000642010804010c018b01051501db040103000a220102850200050d0102840200040d0101f50200061701f401000a3401053001e30100061d01e2040203000d4201dd0100042a0101c90200061301c80100041301061f0101c5020300050a01c404020300071801bb0401030004100103060200080101070a01b30100060a01030601af04010600350101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block66 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 33 489 0x30602ab01ae00820ba30a000517010ba202000417010501ab01eb010004170106a50203000502e101a4040203000702e901c304010300050701c101000602ef01c0040200060701f30100061101f201000801d00102b30200060d01b20100040d0102a9020006019b01a8010009019b0183040103000701a801f101be008205002a049d010a0100060d010a0100050d01088f02000601b1018e0100050d01f50100060d010501f201059f0203000501bb019e01000640010501c401a70100060e01071901e704010300050701ab01000601f901aa040203000701d201a1010004530101ff02000602d701fe01000801a50101ec01bd0082030601ea01bc00820e00240101061f01051101c104010300066701089502000508010894040204000e120106e702000a1201064a010597040104000a150104d5020005080104d404020400053b01800100053301f50100060801f40100063d01061e01136f01d101000853010c3b0102b9020300053601b8040200056d016decd0bcaf8eb901d0ecb1eab4af0291a8bd889b31c9e59d0cef9b0cf5570b082000040a010b1c019b010008260112530102930200040a01051901f30402000f2b0101ef020300041a0101ee0402000001e30800050601d7010004060101d10201040004160114140103060200290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block67 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 36 540 0xa01cd010e9502000c3c010ac502000508010ac402000c1501078d0200050801078c02001103a10193040103000b03b601f501000603b601f401000802fa011da9bc8cf8c3ecc739a4f9e0fed2f508bc89c9a3c50797c2d9c5479983038d0d200004720116039001052a018701000a029d01071001e5040103000d54010702a2010a02ca0118f2b9cefce88d831ef8bdeaa9e1a909f0cde4a3c1029abaa1bb3da889118b2703082200040401080185011a02e501029102000602920190040200000289025cf7e0b78d84f9558397ccce910186ae8f95c178f094fb4fb0d304810d03080302290006320101fb020004060101ed02000803bb010603b7011a2c012803a70106160104120108019a010bfb02000c270109a3020005080109a20200082701083a0106bf040104000a150105d9020005080105d804020400051d0180010004130104cf020005080104ce04020400144901095901f90100065901f80100085901061c01132401d90402000701bd011601cf01051301b5040100000500071701ad0100061701ac01000a170105150187010006150186010004150108710102810203000462010280040300042b01f3020288e5b8b8cccaad04abd0d4eeafb107b8ede294c502c0eda6ef01dcafa1779901f30b080302000001e702549abea3ebdfd35dfbf4febae9018197eabf931cdea0cb2fb6a5348d570b080301e50203000001df02010000590004020116160103060200270101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block68 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],107,2⟩ : Box) :=
  MK (.nil) 45 774 0x5018c01d101e803000804ba01070592018000000804000606b70108a4020008650116e6a6bf9899e5cf25e985d7b59b873aa3c190f39321d4b3f49d02c9c7f1029bb704a71d240005230119bae2edff81c7fb32b9e3ca8d8119bf98a6c313b2ea9503d4f50cf52709081f000c018d0104eb020006028301ea04020300071f01a1010006029301a001000604870107028f01fb010013028f0197010007028f018b020103000505eb0101000001eb02028786d7e494f58905a2d1fb9fb6e708ca80f8bb9708c3b08bf902dfd8b102fed70a871b03010a0301e9020332000436013601f4011001010c02b70165910432c905000502910132c80403000006000503ad01bd0100082d01068b0200064401050d01eb010004170104c7020006029501c604020300070a01c70401030007019901b501000517018b01000601fc018a01000902d701e90100041401080201030602000508018d040103000507018301000602aa018201000503c801f10100067e01f004020300460481010901a7019801d703000408010ca301e0008206000a3b010aa001de00820600062b010181c303000602ca0181c20440e3020100030640e104040e0008450114b9040104000c540105e5020007290180010004130104f7020300051401f60402000627010601000a02f90104890200062b01040f010902e301ef0100062301ee01000a01f9010513018f040103000901e90183010005080103820200095701e101000646010501e001053c01c50401030004340107f9e88a86de82cb0991a194f5e3dd0addc0ddaa850a8381b4a903bcefff01cdf1068f010800002700074b01b70100061101b60100087f0102a50200063a01a40100043a012591b2cbfda9cfd930cfa6ffbec28124e889e3d5e51389f1b083169daed90ebcf904a74909010a270006600102950200060d01940100040d0102910200050d0102900200050d01fd0100060d01fc0100050d01f90100060d01f80100040d0101f30200061b01f204020300065d01050d01ef0401000001e1020800044a0101e0040204003c0101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block69 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,3,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],165,2⟩ : Box) :=
  MK (.nil) 54 397 0x306119002d9008203060ea702d40082100004120157cf042bf705000501fe012be7040304000a4a01098d020006028d018c040200060701db010006029801da0100040d0106830200050d0106820200040d01058502030005029201840100063d0105029001d70100041801080201062901050a01ab01000902eb019d01000702f501910100060801900100041301040201030602030006028e0102e00403000575015801010621011ab7040d9d02010003060d9b0403000010811200051701108002000831010e9b02000431010901000601a1010901000501a10108e30200050d0108e20200040d0107ed020300050a01ec010008350107bb0200080a0105ef0200090a01f70100092101d9010004170104cd020300050a01cc04020300070a01b30100090a0193010008480104890200055201e10100060d01e00100050d01cd0100060d01cc0100050d01bb0100060d01ba040200040501ab020200050a01aa04020300070a01a50100090a01970100040a010508018f040100000306038b02ca00820d00510101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block70 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block65 (.cons zb32Block66 (.cons zb32Block67 (.cons zb32Block68 (.cons zb32Block69 (.nil)))))) 58 614 0x30602000c1a011002b5010a02ad010c06b10102f0028104000803e60111ab020005080111aa0200045b010703d701f104010300080588010504ee01e301000451010edde891c5f688ad3db6c385dff3a32fd6bcf48f871889c4efc3018f8a9d0286cb630d0824000e02e10106eb020300051201ea01000604d8010a02c0010699040104000a05a5010703af018901000604b3018804020300077a01f30100060c01050801e1010009038601a902e503001e26010503ed01e102e403000c5a012803f4010a048e010561018d040103000902840181040103000501d701ee02de0300145f012acf02000517012ace0415a9050005170115a702000417011ff702000517011ff604108505000501b0010ffb040400000ed70800050199010ed60402000006000501f901a90401030005019d01a702dc03001001b1011012010a40010836010702f601a701c5030004080101f701b4040004080102bc01cc04000c0195010cef0200084101136101b6028203000431011cd50200050183011cd4040eb70500056a010eaa040404000801da010b8302000a01de01048701ff04000530018e01fe03001e0289010744019301fd030004080105fd01fa04000462010801c1010dc30406ed020100030606e104030e00050701cd010005220108cc0404ad02030700055e0180010006560107db040104000507019f0100050801059e0200070f01f90100060801f8010006690104ae01f60082030608002a7501063701148d040104000810010a390108020104110103950200060801940402030004060103060200050801bd04010300042e01029301c2008206002201010a06010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block71 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],97,2⟩ : Box) :=
  MK (.cons zb32Block70 (.nil)) 61 629 0x801b2010410010605b40135870200046c011231011f01000604b7011fb2040fdb05000531010fd902000431010c04010e01f5010e8f0203000503bf018e04078b020106000412018701000602a501064c01052301c9010008018301043a01073801f30100063801f2040200060701850100060492018401000c019401051701b901000803c201071101990100061101980100081e0106850200060d01840100040d01068702000603e4018601000601b7010b2e01cb0100081601041201091801b704010300062501030602000874010503ac0193010004250104f3020300051801f201000702fe0180010008010107018801cb04010300095401ff0100053f0102fe0401dbfbd388c8b913c98fc8a0cd19e9dd8eed50c18fa179d8f902c6e50ed9130d030a03012700041501bf040403000a03a40101bb02000501a40101ba040204000a1e010202039806a406000408010eca0a99008206000408010c3201082a0104ac03a5040004080103da03810400052201dd02ca0300041a0108a704bc00820600060601061b0118f504d30400041b01029f9604c8008207000c029c010e8f04c1008203060c9c04b400820e00040a0152ed0200083f0144bf020004350138950200050d0138940200040d011e9102000508011e90020008520110b3020005250110b204020400060a010f8f040104000601c1010c8304010400062d0109db0200060d01da0100040d0109ab020005080109aa040300060701a3010005080108a20200061101030607b1040005080107b00200061901050d01e50401000006d3070005080106d204020400046201058c04850082030606b104a100820e00480101100c01160801030602000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block72 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box) :=
  MK (.cons zb32Block60 (.cons zb32Block61 (.cons zb32Block71 (.nil)))) 27 707 0x401010803ec010702f901d90404ad04000601fa01ac01000601fa010704900193010006049001920441e2e198d7b102b7e793f0a309eeb2e2c55181ff04a703061a000506a9010189040404000801010507018d0100055901248c04128705000501a401128602000601c1010408011ab50200082a01060c0123b7040104000872011edb02000c02f40114cd02000801e301084a0110a1020005080110a00200041b010e01b4010eff02000508010efe0402000006000c019d010d81040104000614010be9040104001002820109f904058102010700041301fc0403030009019001cd010006019001cc0402b3040006019001a60100060190010b048e01e10471030005230170040303000c01a5010a01ec010cc30406a9050005520106a104030000060008040104120108019101089b0200080191010a5f010797020005080107960402040008480104b502000501880104b404029b020107000459019a04040300067e01087a013198bea5b0be9b32dfa78eadff018aeac3814caa8122e53d0301081b001a02af01053b01850100060e01074301b301000702a30180030603001201fb0102a3020300051e01a20402000005000402010801d2010d01e0019b040100007d8c8cdeccc1e706cadefe9efcdd13c38e9bb6a314dae2e7ad21b7fcfb2bd0ff24fb790d0b0a000006cbdca0bdf2853bdc82a6a68512cd8ab999049de3970885b912f53909084b00087001678e9b99aa8b9f02ffe693acbce70cd7e093e9f303afb4d9c308cee3810d8ef70ab3270d030a000003c9e4a0aaa0b701a0908a93cb5499a58901d2f0836ef1391303084300062f011cdf9ab7a3f9cd4bad80a5a2c35f89e8c4ab1bab9ec126b08d792701081d00060601061a010e01010c1401028d04010400040c010a3601030601e30401f38f91e9ebc308979393d7e31092ccac890ed2c4951b80d561c301db0b0803010003067104032c00090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block73 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],89,1⟩ : Box) :=
  MK (.nil) 17 432 0x6600104d70200060e0107018d01df01000c3801071401f501000a1401091001e301000e7d0102b504010400083d010a4701061a01114101e9010008410101d50200065b01d40100045b01147201122001052b01c1040103000a0801176001b90100061501b80100061501074b01ab0100064b01aa0100044b010802010e1201060a010c02bc011602c6010185020300040c010184040204000802910173040100006dcaf49c9fe522e294b7892f898ef37fba8f01f4d503ad390b08000015e3fee6a991049ec7b2bb46f7f90fdd490b06000003c3fc89cbf51194f582f126c1d2810288e306a3270901080000168cabb884879501c38ccbdcf9a30ad7a7dba70bfddad712f1cd4fc3018f0d0870000c01af0107a1aaa28ddb08dfd4c4972598ec8d1eacbb1e9501f71d03081900057601ccc7dc90f581e705f3f4fe99e7b907d1abf8c0b30a9dd4b7b50489c89b0d938911f31303010a000002e893c9c8dbb2df0fb6b8a7bf82cf11b0e1a6fdf50fc0d8e38103a0f09d51c74f03080000678da090eeddd701d2c6c9dd8dcf02abad958be50ecc819d09dab310d5210d086d000a0e010c0c0103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block74 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],73,3⟩ : Box) :=
  MK (.cons zb32Block3 (.cons zb32Block4 (.cons zb32Block5 (.cons zb32Block6 (.cons zb32Block17 (.cons zb32Block19 (.cons zb32Block20 (.cons zb32Block28 (.cons zb32Block31 (.cons zb32Block36 (.cons zb32Block54 (.cons zb32Block72 (.cons zb32Block73 (.nil)))))))))))))) 48 606 0x601010c019f011ab7040d9d0500051f010d9b040304000a01850102c9020006028d01c80401a70400061801a4040403000901ce01edf90401b7870207000502b901b6fc040304000619010865011601000603bd011601000503bd0106540112b3020005170112b202000e029b01108702000501a70110860408870500051a0108830404040004080109029001d70403af02010600040801ab04030300040c010834010502b1018d01000c7f010701fc01fd0100060e01072401f901000824010a2001111c01df01000739018001000635010d1d01d5010005028501d3010006028501d2040203000d1401c1040103000c02d1010501d401870401dbbeaefd9ebf1387a3eededf6bd28aa4f30188f1babf73cbeb458101d10d03010a0301000306018304032d00060f0159010005640158040203002201e60106cb01f80400080299011402a80108320105e001b304000508019d01b10082030604fd0900060801fc040200060701b9010005080104b8040204000901d301d70100075801b50100062101b40100061901050d01ff0100043d01029d0200050801029c0200091101ef0100061101ee04020300071f01c9020200050e01c801000601a901075a01bf04010300077301b401b1008205001e01010c01c901167c010a6e0101a10180040004070101aa7f0300040601766e008204000a36010619010191770300044e010c6f01060f017501000507017404020300061101081b0171040103000414010e4701062f01042b016a6800820400042501690202ced0a3abb28953ad81c7a90dbd93f709febf08b71303010803021d000a060103060200210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block75 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 25 494 0x30605ed02ca06000a04da011034010e019601069e01db0400052e01ad01d90300041e01127201052e018801a40300054001e301980300040801058701af04000412010c02b3016b6902000803fa0102da01a2008206000802010503dc01da01a103000503c001d701a0008205001201011503c401f3040100000406030609000414010401000d16010a21010d2b01e90100062b01e8040203000c01a2010a1f010b019801df0100061501de010006150107018301cf010006018301ce01001101a201c701000c7b010b01e901bb010005019401a101000506019b01000406010193020104000801011801a1010a01c3010a01f1010901fc01bf0100061f01be04020300072701b7040103000615010501dd01ad01000601ca01ac0402030006018301095f01a7040103000755019f04010000018b02039ed4fdd3c9dd91028e84c5faf9b12cd0d6add559dbbcdb2789cf08eb0d010803022a000c1a011a01a201053801bd018b030004080101a20181008206000e340101cf01880400080182010c64010521019b040103000404010c4e01066201018502000613018401000a270101810200051501018004020400061c017b040100007902070004110178040203000401010a2a01060801081c016a680200040a0104120168670082030606000a0a01030602000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block76 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 20 676 0x1206d2011dff040f8b02010003060eff040300000311000504be01068d0200060e010706ae01fd010008038b0126e18aa6c1a0b0f520d6abcaa4928d02a9a2adf9fd1ab4c69702b6cf06e921030821000b018801c10100061301c0040203000903ec019d0100065e019c01000a01b2010535010702ac01040602002402a80102010006048801028002000902a801db0100065c01da040203000a0581010d01a901d10401000066b290b1cbd39902e4b398fc84e50d8ebebebe8503acc4a9e501b4d98b02938b47092700050287010f01bb01c70100061701c601000617010901a401af0100061301ae01000613010501a201f90100060801f804020006480194e18d86ffe7d28556bd80ddb2e7ad14dbbebfa5bd0291a3e08d0da39f44931d030822000a4101092301db0100062301054101d30100064101d204020300081a01053101c1040103000601c701080199011901e001a10100061101a004020300062f01019702000601cf01960402000001f5e3f1bcc3fd04aebae8eb9f038adea7a102c2f9f565a90b0301082100063d0154cb94fff2989d01ad9ab6b5a3dd018599e7948145f18ea501edfb02851d09080000368aa4c0fdbbc72cc5c2cbd512a8a4df198b210b0637000406010801ee011a8afbc4f588c5318ed097c9cb2787f587f343a9ddcd2182a912cb210d1d000701bc014fa0e9cef7a6d902f6b5f6f8c769a781ff0da39f30a102850d0903010a1d001c01b7010181020300047a0101800402000006eef3c7aaafbd6fb4c0f6f9b30ffec1cafb1eecb38112c3f111af0d012300052a01096001b389f2d1d1a10cd684cabaa5088b84eeb703d7e1db02aae701d52703081d000632014f8082e6c69fe303caf5c1acd3c9048c908881a901c7b28fd30defc70aef018f010822000618010a14010a0c01030603060400290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block77 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 536 0x80192010701000602d30107bc0403df02010700040801de040403000c01f5010597020005080105960402040009038a01c90100065301c80401e502010600045e01e4040403000413010801bf010501bd01cf0100061101ce0100041101051501910100061501900100073201800100041301028302000601970182040203000670010d01b701ff0100061301fe01000613010501a401f301000601a401f201000667010d029401cf0401e78eb6a68b811da5f19fefaf01eafec1b08d0997e2bdf910baa9df21c6f916f90b03010a0301290005039d01030100083f01051701c10100062701082d010285020005080102840200063d010901b101eb01000601b1010406011a01830101bd0200061101bc0402030006580101af020300057301ae04020000518cf785f7baf10595d89eded7f104f3b6d1bbbd06f399b3a146ca9975db590108000031fcaaa993a6ef0292dea39c8b8502c8aabd9dbf26948ed309febf07d3630b03480006019001061e01030602001201010b12019b040103000e018e010191040104000a018e017502020004460174040200000898cd8abac78d2fcccfe3f30ae0c39503d2c7018f130d0308000005c2cde4bda9cf38e786aebba301a7a3c6b697019f9b80e91aa1fb06a1670b09010a4200082a0141f096fbf3eeab26beedf7b8f931b99db8c723f2cfa714ab9319b1390b081e00080e010a1601041201080101080d0103066704010500070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block78 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],87,1⟩ : Box) :=
  MK (.nil) 19 656 0x805cf01208d04108f05000501d401108604030400067f010454010a01df010b8302000a01df0105cf020005540105ce042491fa97a3e7bd11e9a798b7d73185b2e89f34ae8ca101f082c712e7630d03010a03012600042b01e704040300067f010a27010775010901890102dd0200062501dc0402030006120103060200076601c5010007660180000002bf0500061301be01000a130102ad020300054001ac01000675010d018301f9047f02010003067c04030b00085901050801b101000824010b1001c9040103000c04900102a10200061401042301093301dd0401030006510101cb020006018001ca0100060180011603e101055e01b90401000049e1efa2f786c110a79a86c3a512b8c9d39505c594f963cd27091f0008039b011af68bc8a497a301b5afe28fb0b1019bb9abdbd901cf82b2ad38a78711c1531f000602a6010b018101b10100061501b0040200050d01076c01a50100066c01a40100046c0172e6d5e2f3cfaf05a3a6a7a0c2fd49a8a7efc70ed0fcfb0794f304a7270b080000118fe8839cacd107f4c7c5e3b706d58fa1b50190edcf108b270d3b00066c01080a011601ff010181020005550101800200045401068fb089e0c79d07cd92c183950cbfe0c0ab03d7e1db01bf85391a00047301a6f196a0eef91ea6d0b498c169c1f58af901e79ea08b5fb6e301a1c75703081f000c510171020200043f01700402000055cea6db93a1018faaae9f93089ca9fd2fad21180004250108d3ff82c7eee715b4eed6b2fd18fcc896d311e4e4f71bc0af6ef101f7091e00054e010e5201068292dec5f8c50aaf84c3cde111f2cfe1f922a0d4d92ce7f127c7018f0b08000002a7848ca1bd93028bbac4d0bb01d5b688eb2ea8f509873d0b01083c000a0801030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block79 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨71,2,false⟩],101,2⟩ : Box) :=
  MK (.nil) 32 424 0x30606fb04000601e201fa01000627010501e901f90100060c01050801d5040103000507019f01000601f3019e01000801bb0105028501cf0100063701ce04020300070a01bf04010300072f01a904010300081b010901f0018f01000601f0018e01000a01af010a01ee010802c50101db020004060101cf0203000902b5011c20011c010108130106b1020005080106b00402040008250105c3020005080105c204020400061201042301051301b3010007290180000004830500050801048202000441010c01ac01053301b90100063d01083901092501b504010300040101052501a10100062501a001000c570105130187010004570106470102810200053201028002000432010cc1c39cf4c9b5bd02b1e3dda2a98f02858fff97db1ae2d7a145e3270d0b081f00074801e50100063701e404020300061201091801df010004180104020103060200080101050d01d30401000001cb0700061101ca04020007430101c50200060d01c40100050d01bd020000030601bc0402000001b70202898ade96bcef0ab6e8d4e7bd0d86e1e49d03c3e0c101d18f02bf13030803022f00390101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block80 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block79 (.nil)) 35 421 0x202676804000472010503f50100030632ad040107000a02aa010501a501df04010300050701f90100060d01f801000501a501eb0100060801ea010007018901b501c9008205002001c2010702f501bc01b3008205000801c20114bb02000417010dd502000517010dd4020008170108b10200041701078d0200052301078c040204000701c201bf01000601c2010b7401a30100063501a2040200060701d30100060d01d20100040d0102c70200061101c604020300064301029b0203000501f3019a040200000500054e018401c40082030607002c02f9010e01850108020104710102b101b40082060010710106120103060200061001058d02000e100104c50200071001800100074301e10100044301172501bd0100060801bc040203000620010412010e0101050801850100085a010b10019b01000e360102890200091c01f301000412010d2e01ed04010300071001d501000410010b1401d104010300040c01067001071b01c70100091b01bf0100061b01be0100041b01051101b90401030006110101b3020300043a0101b2040204002c0101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block81 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],97,2⟩ : Box) :=
  MK (.cons zb32Block80 (.nil)) 29 497 0xa01a3010a5d012d8f02000561012d8e040191b59681ea84cf0dbeffb3d18ca713f3afe5f29b1896d3bbcf16eae2cd12d9f74fc301d113030a2b000501e70116c704040400084c01073a01b1040103001002f601050f01cb0100060f01ca0100060f010b01000647010bb2040204000816010aed02000826010612010703f201c104010300083801051501d70401030006150104240107b3020005080107b2020007130180000006f90206000502e401f8040203000c02ac0105f5020005080105f4040204000d01b301bf0401d6eadcd2c7fd12ed9bb484f71182eac7c930edc4ab33d2b32fad61090803012200041501df040303000a6d0101c9020300040c0101c80465020306000a1401020201a806af0600041c010c6e010901fe01ee03ab030004080103b9038b04000c6e010ced0503000501bc010bc404fa00820600147c01106c01041e011dc6059004000628010e2601060a010a7a0104c202cf008206001030010ff902f104000408010dd902ed008206000c12010c08010a019201029e01c8040004080101fa01ba008206000a480106e802890400040801069002870400061401092e0106018901850500040e01071e019b01e50300041e010cf001ed00820600080801082801038001de04000a0e0109d201e8008206000e1601060a0108060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block82 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 668 0x2000803e30149c50424f10500051a0124e2040304000c06ac0109f304058102010700043301f90403000005000c0401043501000005910400050801059002000c01ab010701c501f70100040e01091201b901000912010601000705cf019501000701e3018003ddf1b4d0a4a9df079a8080a9c4ed05c2abd488bb73e1e4e708ad930de957010822000501de01aec2cbd9c186eb018db4c7ba8ec768cdd2cea95bf7e2b723a9a112a70d03081f000f029f018b01000658018a01000b5801ef0100065801ee040203000c01ed01054401a504019502010600044e01920403000005000a02fa0104c902000f02e8019b0100061b019a0402030008270102df020005080102de040204000802be0109019b01ff0100060e0107018d01e7040103001203d601077f01d10100067f01d0040200000196889bf3b2d4ab01c5fa8dffc6930296d496a7970183ca8d8b01f4bd0cf52125000803870168c2c3b0aed5fb08b0c590ebb8851290b4c7ceb101eacad885018188a10ec30d0b2100057b0104120113018f01c5040103000a630101b7020300057a01b604610203000002f7c489b0f6f3b5039aeba5ced8c103d1ee95acd701d0dbe4b90a8ee908eb0d0b08000002b9bcb19aa6e1a303c7b192b09bf301deada59d870afe8c8303c9ab274800050181010836011838010c1e01018b040104000601ba0103060200100c011001a601790200000306780402000033b5a99088a501899ac0a1cb01d5a7d2e70196f1d30382fd4f03010827000a710104a5f4828ded18ebe2d7ef36d1dec17f8dd7388301d5130308190004440106a0fe9bd0ad9b3195afdf9ec34fafec99f720fff8b907fc9b06c90b0108000002f285f4e7deff028ff9fb8fb305a2b4c7894287ff188901f71d030800003e00080a01030603060400210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block83 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],101,1⟩ : Box) :=
  MK (.nil) 18 636 0xc019a010bbb0408bbd1b0f8df97cb0bbf9be2def3cb01f3abca9b9742d88c8b25a9c3098747090803012600041801dd04030300065f010433010a02a90105c502000a59010401000602b30104a20402950201070004190191010006019101062801054801db0100061101da010008480102af0200063701ae0100073701800100040e0105250189040103000606011455010285020005080102840200061301051501f90100061501f8040200050d01072d01e10100062d01e0047102010003067004040b000406010504010502f8010d7301ab0100067301aa0100047301029fb5da878cf79b06bebdefc8a0e90db7a9f6b1e503fcab878701ca92c11f831321000801cf0109a8e98f97f5cf01fedbd2aeeb02a18aa79778a29f5d897513011a00046a010b02f7011402fb0101a30203000501ab01a2040200000af69ceaa3df890ed3e9b99ea711a7d1fbcf13e3b0e3579b04a70d200004430108d9c1d9cdeab521a6bc93a7c50e84f1d1ad0ce5af449304a71d091b0009440105f8bafcdec9e70f9ea9d5cca915f08fd3833ac5f4c501b9d9390b1b00046e0102f8cbbce9dec515bafcaeb88108a7c593c505f0caf502ba9f130d03081d000a01d1011401c9010801af0101890401000073020800043b0172040200002aaeaae8edb75f90bc9cef03c49ceb05ddff0618000443010800001ca7aac6b09502c48688fa8302d8e4f3a34ec1a305e527061b0008680118d1d4d2dfc8b53a8cc0b3f8f732cf8684bf2aab91bd06cb8517ab018f0b03010a2100063f0110bbacfaa182ef4eeae5a682e15ad3a985910fc3ccb505c9f10a870d0308000002fbdcc4b6e3b17bd9edb546f7f901c89702f91306000037000a060103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block84 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 25 432 0x30601c8018f060004080101b601880400050801c8019b0082030602bb0900060d01ba0100040d0102a9020005080102a804020400084501073f01ab0100063f01aa0100043f01147c011e02820101ef0200060801ee040200060701e5010006018301e404020300091601d30100091601cb0100061601050a01bf01000901d601a101000e6901140192010a3b010812010c0e01087601074701ad0100064701ac040203000f1201a70100086d010910019d01000f018001990401030009019601930100064d0192040203001602c60104100111018b0195040103000725019104010300040d010701e8018b01000649018a040203000d100187040103000d4c018101001201d901062601095801950100060d0194040203000c4b01051b010801b301074c01890100044c0101870200060d01860100052801810100061b018001000e6201054701910100060d01900100040d01018d0200063a018c0100043a0105300185010004410105cdb2c284ffab03a589cdd5b101fbadf8b30df0831b95271301081b0008360101830203000412010182040204000e19017d040103000e010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block85 : CB (⟨[⟨3,3,true⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 20 485 0x44a0102f3a493abf2e1b50cf2e4e3b8e0b925b696ee89d71ad9f9b8c341c2e3a32798e337fb01b70926000a03a7011101f501e501000824011101a601db0100092401cb01000803ce010670010b018201c501000901b701b90100050188019f0201dacbf7e3cf84a902e1c1afdf92b901d19cd0c6f947888ed364f08301f6dd01b7090803022700180193011402bc0106080106390113029e01e3040103000d2501d90100052f01cb010006018301ca04020300060295010f01e901c3040103000701a001b704010000019d0201090005530191020103002002cf01119dc486baa09706c790afd1d10ed8efd6f90aa7c2850286cb02f90301081e000b01b101d901000601b101d80402000005cbe4e6cfd9f4c9058aacb0a6dce914cccaf3c5c72496bcbaa31dbeb3f52088d1019bbb04a721010a2e00115301cf0100043f014cd1dafbdbf4f50ef1d79095f901b4969bd301ccaeff0181a5430d01081d000404010c1c010d1401c1040103000c018801051f01bb0401030004170110720101b1020300045d0101b004030004210199020295f4fbccdcef01f8e1c4c8a178fc93bf1ed09b0ab30b091a00062a01019302010000018d0201e8f5bff9c1fd0bba9eb69ec302d0f4acfb01bac5d32fad04a7030108030228000c0e0103060200150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block86 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 31 454 0x306029701a9060004080101fe01a10400040801078201bd00820600062a01099104010400050701bd010005080107bc0403000607010602b90105c804020400090c01fb0100060c010573018f010007019d01e501bc008205001803ef01086f01796f0200050801ab01af008205000802010c01aa010701b8018501ae0082050006028f010a019a0100000499040005080104980200070f01e70100060801e6010007019f019f0100060190019e0100062801056f018304010300050701d90100060d0105028b01028702000601aa0186040200060701e501000601ef01e4040203000701a501df0401030005019d01c901ac008205001e0291010a1201051501f30402000601b501800100051301c90100060801c8040203000923018901000608018804020300081001051f01ef04010300061f010e01ad0102c9020005080102c802000454010402010b5a01ef01000433011384868bc1bfaef90f92f694a78dbb018fd2ea8ea128f594891987b902f90901082100040101092701dd0100052701d9020200051a01d804020300060a0101c502010400040801082e0101c1040300040601b9010004060101b1020104000401011a1a011401010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block87 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block85 (.cons zb32Block86 (.nil))) 43 432 0x30605b602ed06000a0e010daf02d004000e160105290187028d00820500080601072e01d601f00300046901059401ef00820bc108000508010bc004030006070106300106a004020400060a0105e30200040a0105028901a104010300050701cd0100060d01cc0100050d01a10100060d01a00100050d018901000601a4018804020006029001e301c700820500040201071901af010004190102ab0200067701aa01000677010508019d040103000563018801eb008205002001011802ed010c4501060a010c350102b30200065f01b20100045f01060201041e0101c001990082060012018f01103b010523019f040200050189010404010401000f5d01029102000508010290040204000c2301071d01f90100061d01f80100081d01081701053f01ef020200052001ee040203000406010601a50112770101dd040300040601b90100051201b10201030008630101a70201000001a50226fef3d1b596c703e1d6aca3ed5284dbd10fe4ff02850d0301080301a3020300000199023790f0ffdcc68550dcc4acf48b2fd0b0aebd0383b88502e19101ab0603024b0014180114010106040103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block88 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 21 723 0x802990106f3020005410106f20403bb02098aa4ac92cbbab102e6e39b92db9108fed983b19d05c593f4df03e7f29701e5e5270d03010a032d000b5901000005ad0400061101ac01000801a20105010006019101058a04020400106c0104f10200046c010703c101b7010006019501b60401df04000502b20101db0404040006018301045c012bc587f8d0cd8be104d4f2c2819a8102faddde83bb01afb3e3ab6fd9d37ceb04811b03010a25000e02fb010f01fc01c501000901fc018b01000601fc018a040203000801d10111028c01fd01000601a601fc01000701d901147301f901000473013892c9efa7e08f50cdf59af9e50ceebc9f8302bcb6e701c5e504f3031c00041c010196b681a082ed549dcbe9c13cd0d2cd6bd5db7d8d02bf170009048501139eacad8cf3f93f88fad5a1a96dab97a1f90da89f930eacdf79061b001301b801ed0100063901096601cd0100066601cc0467020105000503ea01040100051a018001000c3301051101e70100087f0102b9020005080102b80200084601040601083c011701b001ff0100061301fe010006130105019d01e70100063901e6040203000602ca011470010b018701b90401030006500101ad0200066401ac010004640120b49fd29293dd01dfddf8e2febb7a9e84c181358ba8ed01c5e89f28bd430d03010a000006f3d7c085cda90493bfa69d6de4dd45f502a90938000708011801d4010199020300051201980402000501d5010a1001018f0401040004010108018b01730401000004a891fbdcdc9f0b8f91ddf8c907f2b99d8703f692bb01c6e102851d0908000002c290fbbf9f8d07b28bb8f8a30eb2c5b2b50beaefe101c6e1130d400004200167dafbba82f7b710d3999b9abb04aaeac4830680fafb01b3d502851d030800005a8d95dcb2e2fb02e1aad9809fe5528ab1829303fb819f02aae701d11b01083f00060801060a01042801030602001801010811016702000003066604020900070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block89 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 551 0x74201b70100060801b604020300062b010a01f10102cd020300051001054d010a04ef0102a3040104000601ca010802bf011b02cf01df01000801bc0101cd0200062701cc040203000806011401890101bb02030005018401ba04020000698d9ed4dcf4ed7ed7a198eaab3b9ad89f9b34ffdcb57bdac14fdb20000501bf0131b8dad9c2fff301e7fc95f49c8701ee97fb9edb18bedcd70e82cd0d0b01081f00062b013deebeafcdcfef019199ace9a3ab59c1e4b7dd05bfee95028cc306a1391d0008790115019301b104010300040a010b018101a504010000019c9cc4f2b2a3d305bafa9dcdf5dd05a1dfacc2e506eaa0d8a701d3acc3058abb0ba10b08000062e5cce9b3f9f702b2a8bd87a2e301d0e0e1ded713cc888502979b04a72101084c000606012402a8010a01fe01018104010000078beba285c9bb2de0b2f993a96ebcd4ef02a3a7ad11af27130108000005df8fdedf8bf314f5cf83a0c12a9cceb5f11fbeefe9109ec90e91210d0800003de0c4e1e2e903a083cfa09303dfb5c3bd028e93ed19cd430600005e000c01a001710200000306700402000007b1c89fccdcd32ce8c98dcac1158bb0f0a106f1e5ad04e5ab01c906000005beefc0c0a6cd03e8f1bcca8b40c8a2f137b1e951bf03ad0b01080000069385aed0ccd48d0ebce49cd7b8f710dbf0d6e5ed03c7f4c3e710ffd702df0d0308000047fbc285d0b89b0afcdeaeecc5439199b943eaa106e90180000808010a0c010306030604001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block90 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],89,2⟩ : Box) :=
  MK (.cons zb32Block84 (.cons zb32Block87 (.cons zb32Block88 (.cons zb32Block89 (.nil))))) 22 503 0x804a60123f90200052f0123f8041285050005420111fc040404000a018201063c010a4f010bb902000508010bb802000a380105010006250105dc0402ef02010700044001ee040403000603c7010b5701dd0100061701dc01000617010902c401cf02020005039d01ce0100042901092d01df04010300061b0106170105018d01c901000601c801c801000701c8018001000436010501b601c3040100004b9091d5f5e49901bec2daacaae504a098b5b2fd08e5b1c4ed02b197ad03d2c706a1270d010a2b0006018e011ca3f3b4caacff12ecfe88bbef099fb0cae306f089af04839d03ad1b00057001049e9fcfab8c990ab8b8f7e58107e1908a8903dc8dbb0599b507ab0d0b081e00053b01cc84a9e9aba7f905bac9f5f7f29d0fa6f185e9fd05d6c4e89502fac69f0de9090108220018028a0102af020005080102ae0402000006000a01e30101fb02000501aa0101fa047f02010003067d04040c00061601746c00820400132e010e0f016f040103000c018801736c0082040004490108780171040103000449017bc3fddcb4b28b769cd1c395e103c1e3ef80c3019ddf9eb50181bac716b70d0b08036d020325000c3e01710201030004150103060200061c010101000613016f01000507016e01000413010823016d0202000411016c040203000c1401030668670082030608001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block91 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],93,1⟩ : Box) :=
  MK (.nil) 19 594 0xa02c80105a3040104001102a801c50100061b01c404020300083e0102fd020300055701fc040203000901fa01999393baa2a1f704b3f6f6d59e8908e6b3dce1c310c584e4b34caa8101afdd3d0d21000702f40109260119018c01028f0200060e01071e01f30100077e018003060300136001db010004600152eeca80d6bbfd02afdd8ead99db02b1f4db98a303c7c3f39d04b1878d4bef01b71303010a00001ec0bb909a948f019ebd9be4a7d751d9dfa7bf02c2e4c57cb1274100156501051501cf04010300040d01076301bf0100066301be046102030500040e01060c010c14010c16010803a1010c03af012003ab010191020300044c0101900402000005a89ad2a7949b8f14ceb18588afaf0a9c9395d3dd67c5c89d53eaff2dc501b726000420017ba9e0d98be7ad62e6a0e0ffb5258b878aff27c68b870789ef02e91303081e00085b015ad1ca939b97c331f48bdec3c73a969fa0d503a0f09d04848f12ed018f130d030a210006320111c4cc8deea4bd21c09790f6ff06d1e2b7970bd3869b019bbb01d10d031d000501a8010a01d5011401dd010c01c1017b040100004bbaaae186dd03aa83fb9ec502a2f4aef301c6feeb0182ab04db1320000458011ced89a4eef715a2b1d9a33892b6af14a3dd02df090616000e0183012087acf3e9c11eb8a2bfc116ebb2bd03c88911af0b1500054d0108e594a7f88520b1fc90b50a9594cb02afaf15dd210301081800043101069cb0ef8dd3e78b14db9da9f6b0dd30c391b8b9f13fdba3e6853cc880fd22b8d707bd03082500040c01040a01080e010c0c01030602001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block92 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],103,2⟩ : Box) :=
  MK (.nil) 33 509 0x7ef020300051001ee040203000c1a01079704010400071001df040103000501da018000000300050d01b30100042601058d0200050f01058c04020400051901eb0100061901ea0100041901050f019901000602f00104850200055a0104840200045a0112e1e696f6dabd67b6cfb0cc9571c3ead5fd01988f94c35080ed629d7f1d0006720109de9bbbd9e08707bce4c8cee516dbe4c7e12f86f2e53491a702aae702fd0d0820000a540102d90200060d01d80100050d01bf0100060d01be0100040d0102a1020300053701a001000444010cdddcf398c5af32c2c1cb8fc33ec696fbb1018e8cf7248901b70d0b081d00080197010c0195010297020005019501f7010006019501f60402000013f9ebe29e9f9369ecbedd85a51489ffe88b09f4b18521aac5018dc521000e01e201f10100045901149385e9e6e1ab0187decfd6a08901dafdf6fcb901f3e0c5c364e69b038ce304a70d03010a00000cb6d5a0b895af10bcbbaf94fb73bb9a9912bba306fb393e00050801112101e3010004210101d9020300051401d804020300083d01093901d104010300072f01c90100042f010d88d994fc94cd35c895a5f78902b29d8dc103a0f09d4fdb018f0301081d000d2f01c10100042f0107f9d98dc8db8923ce8a91eef5019f8ee4fd813fa3e0ff1ceef90fc7061d00040801060c01030601bf04010600370101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block93 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block92 (.nil)) 36 517 0xa0201030602001602f6010cad02000508010cac040204000a22010502f601bf01000a0399010502f901cd01000a12010702f701e301000c02bf010502f801d5040103001302f801fb01000602f801fa01000a7f01061c010f1e01db040103000e02f1010d1001b7040103000d02dd01ad0100111201870100080395010902b901810100053101f30100063101f201000601a6010d02e201e5040103000d02ea01dd010004170101d502000602ab01d404020300070a01cb01000902d301c901003c0383010612010859010bc30200083801044701098102000602e7018001000a130106af020005080106ae0402040006100106210105cb0401040005130180000004c7050005080104c60200041d0108018201091901f50100061901f404020300061f01093701d70100063701d60100084a010a4c01070a01b30100040a01051301a901000a0192010285020005130102840200041301074d01ff0100064d01fe0100085a01060a010b1801ef040103000c4001093a01e304010300073001db010008300101d30200060d01d20100040d0101cb020300051201ca040200054f010306020004010104450101c704010400320101084c0109e30200050f0109e20402040004390108db020000030608da0404fdb6b685dab5318497ecdfc902efb9d1f4ab08fb99888516d3f4f302f5931d0108030100030604ad04043500070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block94 : CB (⟨[⟨3,8,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 37 496 0x3060080040006430115db0403000503c70113ed020005080113ec04020400067d010ff702000508010ff602000a13010bbd02000508010bbc02000e230107c102000a02ee0106bb020005080106ba040204000c02db01058d02000702cb01bcb0efe3c4f712b3d8f5ffeb07a1cecdd508c4acc703fcff0ed92103081d000856010f4601910202000501f101900402000001f3998686c89eb101c2b8efc4a29d60dfe3d8b912f2d4e904c0a75721000904010842010f7201ed010004720104b2afb6abeccacf1cf8ea8ec7e98d298d9eb496b12181cf97e54addb101e0fd06fb270824000801a7010b6c01c70100067a01c604020300057c018c8f9fe7bbc904b389a6a5e30692b9f8951ba2e718d71b17000b3a01054b01bb0100055501e99a8a8dbff39509b9938f86b5e701bbd2cec5b348de9fdd41a3b901b7dd0b010821000a3901050e019501000c019a01028f020300040a01028e0402040006100101fd040300077b010601a101070c01ef0100067301055301e70201f891d7b59de909a5f39bf6ab269f85e4c337d3c88b45a7fb7cb12103080302000001dd26000534019581f182c8caa704c4d6d4f089e705beddf8bf01fb9fef0299f101d321010800002100071401d3010004060101d102010400042e01062c0101c5020104000401011e2001030602001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block95 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,true⟩,⟨67,2,false⟩],101,2⟩ : Box) :=
  MK (.nil) 38 416 0x3061ce704000508011ce6040300060701f7010005080110f6040300060701c3010005080109c20200061b010502a601f104010300050701fb0202000502a701fa0100085f010b1e01b70100081e0110019c010508018d01000a02c5010b02af01df040103000d01fc01d301000601fc01d204020300063101028b0201000001fd0214e1d6ad98aa8308b284afcfc50fecc4bbf70483afa101fffb270d03080301fb020300002d00080201030602001e20011c010108510114f90200081201030602000623010def02000a230108bd020005080108bc040204000c100107930200071001800100063e0105c30200083e01094e01a5020200053f01a4040200051301082101054101ff0100064101fe04020300071201d30100082401091201c701000612010610010513019b04010300040b01041c0102950200060d01940100040d010283020005210102820200092101f304010300071701eb0100051701e10100061701e00100041701050d01d70401000001d50700060d01d40100040d0101c90200061101c8010008110101c7020000030601c604020b00410101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block96 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,2,false⟩,⟨67,1,true⟩],101,2⟩ : Box) :=
  MK (.nil) 38 411 0x60c0122c102000a270112df040104000507018901000508010a8802000657010502a701a1040103000801f901069502000a01f9010e1e01050801bf01000877011103940195010006210194040203000f2301e50100062301e401000a2301086b0113029b01081a0105028b018f0401030007038a01ff0100046401080201030601cd0205000d02a9012020011c010108018e0117e90200081201030602000610010f8902000810010601b30108f30401040008130107bb020005080107ba0200074d0180000005db050005080105da02000a1f010d1b01ad0100060801ac01000801a0010b580185010006018d01840100061b01061701071501d90100061501d801000c220102cd0200060d01cc0100040d01029f0203000516019e01000a35010b12019704010300081f01063f0102850200053f01f70100061301f60100041301071501ef0100061501ee040200050d0103060200040f0101e30200061701e20100041701050d01d90401000001d70700060d01d60100050d01cb0100060d01ca0100040d0101c9020000030601c804020b00410101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block97 : CB (⟨[⟨3,6,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,true⟩,⟨67,1,false⟩],105,2⟩ : Box) :=
  MK (.nil) 38 529 0x4410162f3045488d1deeab3f3fd02cbebafdc9c8fa703faf8cbd9bde101d69aed9bd151ef969f72dda10184a101b70b010a030100030631b9040300001fb33c00050d011fb20200040d010dd90200050d010dd80200040d01058b0200050801058a02000903c801db0100061501da0100061501074701c501000602b401c401000602b4010502de01f301000801db0102ce01d60082060022048d010a1f011a01000602d3011a96040d9d0500051c010d8b040404000e1c0110d70408ad0500051c0108ab040304000e600109f104058102010700044401f804030300064401045201067a015891c6fa91cff360baf992e58525ad9bc0d111d68ea901b7dd01b70d0b081e001201950104b9040104000540018003060300076301f5010008630106260160da9ad5e483e75f89ce9792d72a87c9a6c10a8aeadb02e19113db0b01081e00082d01113b01af0100067601ae040203000e01ef010508019b01000620010e01d7010b1401d704010300040c010601b701070a01cd0100040a01050d01b70401000002a30700060d01a20100040d01029702000508010296040200000600040201030601e70244a7ece8abde8302a69d9696baa316fadda4810ad9c1db02918909874301080301e52700042a0101e5020986e7af8f9dfb05f2b595bed703ccd4f3cd029a90bd04bd8f0987630d03010a0301e30203280004280101dd0201040022240103060200230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block98 : CB (⟨[⟨3,7,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,2,false⟩,⟨61,1,true⟩,⟨67,1,true⟩],109,2⟩ : Box) :=
  MK (.nil) 39 617 0x3067e03000639017eae040be2cfa3aea8e2b70be196b7888f894effddc5f32e83c8e13a8497019ca706c9030803010003063f9704042e00050701af010005080114ae0200082901082501051301f701000625010503e101e501000603e101e401001103e101f504010300080484010513019301000613019201000a300104890203000503b7018801000803a5010d03ef01f70100061301f601000613010f03aa010a01e601050c01950100062001051c01870100090a01e9040103000703ca01cd04010300060391010703ed01fd021580e5ecaaacc2b32b95ecf5bca1f128e0c094b6b902d7d39baf02d58aaf018e8704810b03010a032a000603c401f3021cc388a2f884a8937cad8bebae8cf9018280e4f1c19146f181e6bf12c4d4810df08318d703080302000001e50202cbbe98cd838ef705adaeb9a0e0d502bcc291d701d58fff76e901d10901080301e302035300040101240389012002fd01050701e70100055c012fe60417f5020100030617f304040e000e5201108d020008520105e6a8b4ecc4acd924f193bdd4bd9501efe1d1f1d5059eb3a31ce3210301081f00100293010501000601ae0105b00402040008120106750104cf04010400062301030602000413010d5701ef0100061901ee040203000501c501800100091901d70100060801d6010008190109250181010006080180010006470114019101050d01f3010004440102d90200060d01d80100050d01bf0100060d01be0100040d0102b1020005080102b00200041301040201030601f90400061901f80100041901050801f504010300050701ed02020004280101ec040200000600202201030602001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block99 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.cons zb32Block93 (.cons zb32Block94 (.cons zb32Block95 (.cons zb32Block96 (.cons zb32Block97 (.cons zb32Block98 (.nil))))))) 37 496 0x3060200060e010502c401ab04010300061101048d02000602eb018c0100067c010501ad01ef01dc008205001a01010b02f501be01be008205000503b001afe90472cd050005170172cb0403000026a7080005170126a604139b02010003061393040400000eef1200050d010eee02000501e0019f01000601d3019e01000633010501e301c101000b0c01e50100060c01051701cd04010300050701fb01000601ea01fa0402000601c9010602d301d70082030609002001010c0293010820010d990200050d010d980200040d010bab02000508010baa0200076201800100060e0109fd020006019201060c0107b3020006019601050d01eb010004780106af0200050f0106ae0200061c0105fb0200060d01fa0100040d0105830200050f010582020006740104e5020005080104e4040204000b01b80181010005080103800200081901093701e10100063701e0040203000f1201bb040103000a7801051301b1040103000913018b01000613018a01000a200102850200050d0102840200040d0101f50200065001f40100065001093301e7010004330144c5f4e3c7e1ab01f3adc09ca4e9068bb4b4b2b301cdd8a3c76099f325eb3d0108210004080100000200071701df010004170101d7020300050a01d604020300070a01cd0100060a01030601cb04010600430101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block100 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,2,false⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨67,1,false⟩],123,2⟩ : Box) :=
  MK (.nil) 50 643 0x51201d601fe03000804ba0109140180010007029d0191040103000a06e90106c702030005058801076c0107058401bd01000e03830111a4bcbafcbbec8310d0a6cfd5a4d301cbc3c5a4a339e9a2db26e0cf10cb1b010821000b03b801a501000601c901052e018b040103000d05b701c70100060801c6040200060701bb010006028a01ba01000c01d0010299028a008203060298028900820e004602980110028c0169e7020005390169e60434fb020100030634f304040e00060a0113a102000866010fa90200060c01050801f304010300050701a10100050d0107a00200040d0105f10200061101f0010008280105810203000502c7018001000617010944018f010006039d018e01000b2301f701000903cd01d3010005039e01b9010006038701b801000601b3010502fb01ad01000801b3010803bf015803bd010701dd01a201eb03000408010bc402830400081001052b01c0028200820306070008530137dd04010400050701d1010005080114d0040204000844010aff04010400060290013b81f0dacad7a921d797efe1d70392a2e6fd02c7e5e501b7dd01ab061c001202b60109cb02000601b101040a010685020008560105d30200044c0101d88cd0e9d1988103e5a38d8ab4897499a6f5fb01b3a1bbed53cba745f5018f090822000601a60104e50200060d01e40100040d0104990200052b01049804020400070a01f10100090a01c30100040a01050d019f0100053b01950100065d0105550102eb0200061701ea0100091701e3010004170102d70200063101d604020300070e01d10100061801070a01b30100040a010508019d04010300050701950100050801029404020000060004020103060200480101080a0103060200070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block101 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,2,false⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨61,1,false⟩,⟨67,1,false⟩],191,2⟩ : Box) :=
  MK (.nil) 64 451 0x30604c002f40600040801049a02e3040004080102b9028c008203060009001001d0010b66010701bf01bd0100060801bc0402000601b701a103c7008205002a02e101128403c6008206001802c301073c01d203bb03000420016ec103b8008206000c02a301061c010ebc03b4008203060d9603b000820e00040a0147e502000802cd0116e10401040008340110fd02000a340108690106f30200060d01f201000502d701b901000602d701b80100061f010502cb018701000a3b0104e7020300050c01e6040200000500060e0104ab02000d0e01ff0100080e01050801dd0401000005000702010603bc039f05003602b8013e028401409504208f0500051701208a0403000014e7080005210114e6040ad102010003060ab304040e00061701119902000417010f01000652010f01000952010de30200040a01050d01cb01000424010b830200050d010b820200040d0108f9020300050a01f80100082401088b020004240107b50200050d0107b40200040d0106ef0200061701ee0100091701d9010004170106a3020300050a01a20402030006590106830401000005f50800060801f40402030004440105b5039c008206003801010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block102 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],97,2⟩ : Box) :=
  MK (.cons zb32Block99 (.cons zb32Block100 (.cons zb32Block101 (.nil)))) 27 593 0x85c01060201044a01071e01cfbf0401040005028d01bcd3020006028c01bcd202000601b8010501ff01949d040104000621015a9f02000523015a9e042d9305000566012d8f0200083d0108018a0129c3020005430129c2040fb8a7fa9096d50b868a9e88f7109bdc86ef01ccbfcd4fc32703010803012100045301e1010008290108250106450122950200052301229404119b0500054b01118a0200044b010404010306008004000420011c01000645011cc604020400063201149302000517011492040204000c0385010fed0200051d010fec0407fb0500051d0107f602000a1d0105c7020300054f01c60402e70400051e0102e3040404000a01990101f102000502e50101f0047f04000502e60178040403000c01ba010a01b0010cf80803000501da01074901d404d503000a7c0111ec07a104000501be01c8cd0787008206000837010a8505f8040004080109ac0503000501af0105c702000675013d9006ae0082060006130105b4e3069a05000601b6011608010b7a01f3068403000501a401cd05990082050008180116d6078404000420011001e4010822011987049c04000422010c5a010e01ba01028d01ce040004080101f401c50400040801029f01d50400061201092a01df02b20300040a01030604b502ab060004200118c302ac0082060012680106d202aa0400040801068602a80400043e0115aa02a500821bc508000517011bc4040df102010700041f01e2010004170115810203000412011580040ad102010003060ac004040e000422010da102a000820306080014010110060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block103 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 17 789 0x402011401d6010b06c301a50202000501d501a40402000002e6e4a09594e8811491a493a1bbd744cfd7cee3991bbe9de2f908b0f8fd0cd6ef0ed91b08000002bac980dc9daf870284dc96a9e7a104c9bd82fda903b1ee94bd06b6aec303e9b706e74f0004210140d2b7b78d90b901998aafe0fae920e1fe9ba305d6919d0b8e970987271d0004240116b3f5f5cbefeb6cf4a3a085ef01e4c3dced9b01f38bb4a901cdf5cd02bccf39030822000c1801060201030602000c02d6011f02d2019d0401000001b5c2b6c09a8b048fd3dab0a905d5b4e3d31689bfe124a58723a91d0122000521017ed088c4ebd3c712bd84ef87816b83cbc702e1dca10297ad05e53903081d000801eb014982a0f9f599e101d3a189f58ead0686c1f5e7d109959b8dd50192f8d501b3d50285130824000b01d501e4eac6bfefa4a902998ce3ebde9f018be7d581b301afff80970188f9b326df210108000002c9929aa9c0f2d701cae8e8b8d5e901fef5a0a8dd0397d6e6bf02b999c701e8d708bb1d0b49000445013cab95bae8b7ff47dcd4c0b714aa82c905a8f107bd390617000902ff01a28ed9b18cedfd04ffc79ad19ba107eddbaa95ed0792cbf1e114a3dd25d3750d2000056a0112f7e5e0d38d8316e5d5fce2b703d3b4a3f50381a6e701f5af02bf131c000602b1011202d001105c0101850200045b0105adc7d7efddc70fe682d7d9a50bbcd1a4db7a8ee32fad01c90d0903010a000002e5fdb6c6ea9911c9a2eed0ed50b092eb8d019d92d0ab2cdadf51bf03ad3d0840000412011001e60103066f0401000018dda9c7a2dbef0187bfa0bc9bf702b8a3fdd2bd02d793d3c123f7b951bf05e10108000014b6f0e0c1e1fd57edafebdefb03aa80eccb01b8ebf3028cc304a71347000468010ed3b4a3f484bf39fa9aeb8f8d40a3d5e6c504d3ecb50bcc9d03ad39091d000948010ee5eda894fab16ec8c0979feb049899f8f8fd51ef969f19cbb55ca902a90b08000006dcba8f92dacf2491d7c4b6c91dd0ad92dd16a9fab725aec135d965030840000a270101a0b4e8d3888703c6e0c4c69905ec88d1df2ba49101f7170004040103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block104 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],99,1⟩ : Box) :=
  MK (.cons zb32Block103 (.nil)) 19 533 0x20010029c01030602000c01a3010aa9020008500105b7020006028e01b6040203000c01e9010b7801e101000c02fb0104e90200062d01e801000801df01080e01065301074501d1040103000501c901bd01000601c901bc040200005de3e692f5c501b988c283b956888ba902c29b9b0693e101c90d0903010a23000e0101050193018d040103000d039f0183020200052e01820401d392fae595e10882abc6a2ed058beee69301b3fba501b7dd03ad1d0108032100057001c1040403000408010801b60108f10404b902010700043c01b801000456010c04010c01a00105a9020005080105a802000e02a30104ef020005080104ee02000a6201051201ed0401fb02010600047701f604030000050004020104520101b7b8cafba1cfd50485d4d2dfa7fb05a4d4c0a8f706c2d9feb701d1e4ef69c5430108000025000e2f0102c5020300050e01c401000c2f01029d0401040005210180030603000f7b01fd0100067b01fc0100087b010875010b7101f9040100005e93c783e0b3ff02ea92a080b4fd23e9a9e4df51ace8f901b4b0a723d30b0124000524013dd3b1a29db3bb01afbcf7d8bdad02a09eddf68717b1f7b90399ed03ad210308200006010108170101ed020300051201ec04020300040a0100000200063801030601d70401edd5e2f69c8113feebce90db01a6c4b9c0d902968ac4fb01bcdde103cccd09991b03010a03010003066b04033200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block105 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],111,1⟩ : Box) :=
  MK (.nil) 17 747 0x30600800400040201122a011302f001c504010300060a010902c4010a03b701c501000601b501c404020000019bace68fb4d8dd0aabd39cd39cad1580ef80a9df10b4bd98a32687850ed91b2500041e011080c792d599a106fccbb086c7019089cadf4df58701a0e1270b011b000701e3012ea8fbb298dad929dcadbdd3ed2cade0f2871fe5d2c5418dd316b701db0308000001e2c980aaa6cb875c9fcd82ecbd53eddedeb706ddf28f13db010600003e000a03e6011b02ce01bd01000602ce01bc04020000039f8880f2f7a5f313d489d19f85831ff4918c95d533d0afdbdb11d5d3e91789e11ff71308000002c9c8fead91fedf07bdc2d6b089c107c6c8bd9edf06d499ad9705a5e0fb018e8704a7210d010a000026e3b3f0d9f49d25e8d0b5a2b954aaa4c9c91c95dfd72dd3912fad1d090873000c02bb011401ad010501b601a10401000004f9b0b2fdab8d0df099efd4f917a8c5f4990ebda2b51992a35fe5018f132300045e01a483a28b9b8b08d6caabe6a51a82f3b9fd29f0b9870387a3130d030800000d9f8cb5b0ab04efef97ff02eec0ab07d8f74909063300094c01abbbebcc9596d302b8cfcabbe3d32283b0f5f14fc29fcd02aae70bbb0b011e000502d9010c12011c019201019b020005019301019a0402000009baa6b78dbcff0bb0f4f0f0c3049991e4e302f7b59d02c89903ad390908000007a3fde6cca4ff379782f3a11bfaf5f34aadd542bd0d033d00047401059095c2b59ebf11efff93a4c73c8fc48ee31dbdd9cb05a1d51b95750b1d000b019e010402010608010801b3011201af017f02000003067e0402000018c3f9b0b4d38716c8a28cd8ab039ad4afbd25f2f70aeb0d0b0108000015b3c487a0efa141c4a7df948f01d48a96d19f02aa8890b9038099bd02aae702f90d0b4b000425010995c2acb4ca954da7eec4d4b75decd79f9301cead81c501c0c0974493018f0d03010a2300082b0110a7b4a8bde7cd4dfa9cd586b92a9df1f7a3019be29aeb12decd1ac11d0308000003062300110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block106 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],111,1⟩ : Box) :=
  MK (.cons zb32Block105 (.nil)) 23 478 0x2000801910112f5020005290112f40409bd05000501be0109ba02000c02a8010a03c9010cdd0200062b01dc0100080397010501c0018b01000a01a901051c01ed0100044b010cb10200050f010cb004020400042a010ba302000544010ba202000444010cc5fcb5ebeddd0f8bc9dfbab70bebc7c5d158d4d375db170006038b010c02dd0109c9040104000a01e10108f3020005080108f2040204000c39010581020005390105800402cb05000502f70102c00200046a010e680104080111d10401000006000a01e4010d01000602a9010d01000b02a90107e702000501b60107e604238adfcf8689f34383ab9aeb91178fc9fdf1319fd7a723eedd31cf270b03010a03012500041a01f304040300067501087101040601080197011b96f9dc818491dd31c6ef85c994dd3699adfbaee907e4bac6bf05b3c9e905c9b50987130d030a27001c0101070e01e50401030006018701053c019304010300061901041501051b01d50100061b01d401000760018003060300094501cf0100064501ce0100064501084301053101cb0401000002bcfb9dee95bd05d59d8bc9d33ce1d28907aedd07bd1b1c00071b01071501b90100061501b8040200050d01061b0102950200000306029404018b0201000306018a04041500050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block107 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],73,2⟩ : Box) :=
  MK (.cons zb32Block90 (.cons zb32Block91 (.cons zb32Block102 (.cons zb32Block104 (.cons zb32Block106 (.nil)))))) 27 438 0xe4a0109d3020005300109d20436c4ae9eafd56897cee48752f69bc574ccc10693e1059f3d030803011f00042801e901000632016f0100051a016e0402030010300104a1020005300104a004029502010700046a019004040300080d0163040103000c27010602e5010601d8019a0401d30400064401cd04040300104a010ff30200051f010ff20407fb0500051f0107f9040404000a2d0102b50203000502e001b401000902e0019a040403001201bd010801b5010def0421a8d39c9d92997cb7b2b2b5eb17d38badf90b84e3cf0399ed03ad3d0b0803012300041e01f7040303000a46010a3e01067101068302000e01e00105e1020005080105e002000411010501a501eb0100062701ea01000827010823010f2701bf020200052201be040203000571018003060300041c01136f01b504010300050e010601000d5901a7010004590107d2b8e3fae5ed16d5c3c0bd930af197878912a4faa9019883630d01081d000530019bd3fbbaeabd01beafc8ba8b1bd4ba8763cd13030615000418010c01010c1401038f04010400040c0104010108160102b904019d0201000306019c04030e00060b0103065d040105000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block108 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],115,1⟩ : Box) :=
  MK (.nil) 18 634 0x601f5010c480126f70200051d0126f60413c70500051d0113bb040404000877010c01000601fc010cca0406a9050005019f0106a5020008019f01082b010c02fb0104d30200083c0103dd0200061901dc01000819010415010517018701000601b2018604020300065701040e01051301ff0100065701051301fd0100061301fc0100041301071501e30100061501e2040203000b03b801b50100055d0102b404019d020107000412019a04040300051a01800100092201d501000c2201154d01d304010300061f010f01c801cb01000601c801ca0402000501c0010a0801085b0110018b0105019a01ab0401000005a4ee97adaff704ceacd5b1c502a4cef5bd01db84b71e95010600000484aafeeeb4c70cbcd586b99911fc8595e903d7e1db05c9f139063c0004060106320104260132eab2eb8fd5979103adb5a396b5f356e782f2ad6cd3aec135f4ef0ac5630d0820000a0a010421010c01010f029201a5010006029201a4040200000699ee9dfee0edbf0becd0d7eeabd52cd9a982d3a901b0f3afe3bf5d8ac1d505abf702852108000005c7eabe94d1a1d51adcbaf38cfb9b29af8cb0bfb948dfb8ada107adeacb03b89b079b0b085200082f0104add58a81c0efff0f9b80e1f2efab30cdafab9de13baefef4b14ab3808b1ebaf32595570325000457010306020006530102c8fea7cbb3a0ff06c0b9cabf97bb06a99097cdcd04f0dbc9a102869aa516b703ad3908000001eaf6b6bda6fed103cd8cfbb892dd07ed9ec4bca508d5e9e6fd01f496fd06eae113db0d0b010a4d00062401149df3e3a9e4cf08f5e8d7a58b08fea89eef02d6e0fb03fffd06990301081e0006010108130101850200000306018404020b00070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block109 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],67,3⟩ : Box) :=
  MK (.cons zb32Block74 (.cons zb32Block75 (.cons zb32Block76 (.cons zb32Block77 (.cons zb32Block78 (.cons zb32Block81 (.cons zb32Block82 (.cons zb32Block83 (.cons zb32Block107 (.cons zb32Block108 (.nil))))))))))) 28 610 0x1203cc01129704319effc8cbeb04bcfffafba115a5d9c8af1f9ccdc5018afadf01eec902f939080324000504f6018b01000603ae010804a20101efe9030006058d01efe80477f5050005160177f4020006570104120121b70410dd050005410110db040304000507018701000508011c860402040006018d01000019eb040005080119ea02000801e0010502e401d901000602e401d80407f104000602e401ec040403000c01e40106cf02030005018101ce0403af040005360103a702000c01e401730100046a010e028f0105019701e3010006019701e20402b304000603bf01b101000801ae010804010635010a7b010dff02000541010dfe04078b02010700040e01ff0100047b0108120106a502000a1201072701b50401030006029c0106130105b3020300051001b2040203000d02bb01950401030008130104cb020005080104ca040204000d3401a302020005019801a20401d30400062f01d1040403000a0d01650100082d010a4c01054f01f70401bf0400064f01bb04030300080f015b04020009028101081d010f8d0200051f010f8c0407c70500051f0107c602000c01980102b3020005290102b204019d0500052901019902000601b001087901081f014df902000539014df80427810500051a0126fc02000650010306020006500137bf041be505000536011bdf020007500180010004110125010006170125a4040300050f0108540113a5020005390113a40409d50500051a0109d204040400081a0104120105f50402fb0500051e0102fa04030400040d0106190101f7020000030601f6047f02010003067b040413000a0d0157020103001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma zb32Block110 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box) :=
  MK (.cons zb32Block109 (.nil)) 4 4 0x00000200 (by decide +kernel)

theorem target_zb32_closed : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨29,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box) := zb32Block110


end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  change rawFangClosedBelow [(3, 3, false), (11, 1, false), (13, 1, false), (19, 1, false), (29, 1, false), (61, 1, false)] 63 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp target_zb32_closed
