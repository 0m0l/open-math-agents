import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
lemma z2Block0 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],89,3⟩ : Box) :=
  MK (.nil) 23 416 0x80401042701083b0101d3020300050e01d20100047701091201b70100071201800100040e010601cb01040102000a65011326018f01000802bf010631011767018704010300081f017d01000507017c040203000a0288010e01a101080601080a011604a501157f01da018a0300077f01d3018903000e7f010a07019378020005160189760200040f01094401907702000562018a7502000a029801770100050298010a01cc0108028001686702000802c4010f02ec01b5018203000701b901b1018103000e01b8010907010182720300042b01736c008204000407017b04010300085d011247017f710200046a017a6f008279020600057501040b0177020200057c01040202000e01870171040103001201010862010a12010a24010d01b201a47f0200075401a07e02000c5401041201780100050601796f02000a1201766e0200040601726c0200082a01041b01133801967d0200073801937c02000e3801040603066f6d008208000c30010b26018b7b0200072601897a0200122601081801018279030004090103060180780082070008080103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block1 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩],89,2⟩ : Box) :=
  MK (.nil) 21 367 0x1402920102c90200061101c80100085b01028d0203000503e1018c010006330108028d010c02cd0111028301bf0100061701be01000617010901b701b101000601b701b001000f02b8019d010006190112300175040103000a018e016d04010300183e010c028801160c011403b90114019501080401062701073501fd0100063501fc01000435010902a101d704010300062701087f010f4c01a70100062301a60100074c01800100081f010b2901a30100062901a201000429010c3d01100294010199020300051001980100084d0108019e0104010200040a011410010e0187010e01c1016b01000507016a04020300062401081a01028801930400040a01030601fe0191008208000c48010a0701a77e02000516019d7c0200061601071401a37d0200040701019b7b008205000819010189760300103c01061a01716b02000406016d01000506016b69008204000a1c016c690200080a0168670082030606000a0801030602000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block2 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],131,3⟩ : Box) :=
  MK (.nil) 41 209 0x1402ac010c02be010803b6011430010d01ae01d501ad008205000501de01f301da03002201ae010f01fe01a701fc0300061801076001c401ab0300051401ce01b0008205000728018201d8030004080101ab01a004000622010e4c010b018a01af01a1030012018a010c01a80101b401a60082060004200102bd01cd0400064c010e2c010c0180011a56010e01b00102d601ed04000412010a6a0101fb01c600820600060a010e1c010c78012618010a3e01141201060a01061001040c010c0a010a0e010c0c01030602006f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block3 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],109,3⟩ : Box) :=
  MK (.cons z2Block2 (.nil)) 23 293 0xe01a8011d01a601b3018f03001001a6013401ac010503800186008203000c26011034010c64010a0184010c7c010c5a010d500194018a008205000a1e01053c01b201950300180196011002ca010c740105018401870183008205000612010802a4010e02d0010b028401b70287008205000d3c01f401b30300040801028001b800820600061e01068201e80400053201d501a80300143201092c01a70100042c01045c010191018b0400052201f201aa00820500104c01051201a901940300051201a6019300820500051401a0019003000514019e019000820500072801a501920300052801a301910300062801163201019c018f00820306019b018e00820e00040c011456010618012c1c01040601040a0103060200100a01030602002b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block4 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],101,3⟩ : Box) :=
  MK (.cons z2Block3 (.nil)) 22 373 0xa02b401028001c90400062e0106a702af04000636011002c2010b02ba01fc01a600820500053601e0019b030004080104c001ce008206000a01b2011001f6016c6a008204000b4401fa01a90300054401f601a803000444011402a3010701d001e4019a03000801cf010f2801f101a70300052801ee01a6008205001401e3010702850197018b030005019801dc01a1008205001001b9013401fb010b028101db018d030028028101070b018d770200082601018775030004070101827303001201be017f7202000e01f6010e03c8010c0192010e01ea011901e801d3019703004501e801d0018e03000d01e801c4018b03003001e8017e740200040601797202001201b0017771008204001001b0010e44010e42010e7601054801c001910300044801101e010c22010c56010836010a2601071001bc018a030004100108120101b1018704000838010a0a01082e010a2001061a0106160176710200040601727000820400080a010306030604001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block5 : CB (⟨[⟨3,6,false⟩,⟨11,3,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 29 366 0xa510105018201b301000b028801fe01b403000a4901187601726c008204dd0600067a01dc01000f029c019601af030005029c019101ae008205001401010d01ee01a70100060801a60100075f019301b203001401e701076001fd01a00082030604a309000601a201a20100041b010702a8010802cc01a50100060801a40100070187018901000601800188040200060701dd01000601ed01dc040203000701c401890100080e01051a01e1010006018f0105028501bf01ad0300040e010701ed01cb0100044f011016011a02800104af020005080104ae0200045301060201042401028b01ad00820306028701ac00820e00147a01081201051501bf040103000615010544019d01000639019c040203000512018003060300074701e7040200156c0102d3020300052801d20100084301062c0118490102b10200040a01051101ef04010300071101cf010005080101ce04020400040a01030601b1020106001e1c0103060200190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block6 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨97,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z2Block5 (.nil)) 26 456 0x30602e802ad0600061c010b03db01fa01cd0300051601fe01d203000a01820106aa02c304000503ac01e001c00300083e01100387010b02ff01fd01aa008205000b01b201dd019f030004080104c101d7008206000a02ad010c04010c02bd0107018601cb019000820500085e010702a501b1018603000802ab010c01fb010b019301b301950300060193010d018f01900100081001766e0200045d01029101940400087f0115018101a70401000005000543019702020005240196040203001801010901b601fc019103000801a6010c2c0101d20193008206000c480102860192008206000a3e010a0201095401a304010300041e010a02a00112029801105e010941019a7a020005180195790200082701071601930100051601018c760082050006260105130192780200081301084d01018a75008205000642010a4b016f0216eae6bbbfb78897019a96d2b888e5db0fefcec4e0ed0880b3e18502edadaf7889390d03010a03022a000a1b010a60016902010300082501061f016b6800820400040d016b0202000411016a040200073001082a01690220d1f89fa386b332c4e69bda8164f5becdf138da8fe90997af0ac91b01080302220006080103060200110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block7 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨89,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 19 442 0x2000a7e010e7a010801000601ad0108c402000801c001057801f101000b02ec018f01000642018e041a9483bfe89ac50197c7a2bf97ed019dbedffac3119c8cbd03f0e73903010803012300041301c7040403000901ad01bf01000601ad01be040203000a35010c01800107c302000801800104810200052701048004028102010700041d0180040403000415010e01870102c50200061301c40100061301052301d50100062301d40100062301072701a90100042701084d0102b5020300051201b4040203000e01850102910200065901053601db0100061101da040203000660010189020006250188010009250180010012690101a9020300051001a804020300040801093a01a10100061a010818010b1201a501000a1201070e019901000c01b101018702000601a30108010112018201750401000001ab8a8a999f950bd2f1d6ba9706ccd7cbc3078192cb0180f11b0600002081bcadf0c89f7ab2dea9f4f302b69494ddcd0486a9d1d104c0a399069dfd09af29084500060801083e0108c6ccabdd81b903a0c2e182cf04adabd49303c6eccd0184a1630901081d000c0101060d016d0401030008060103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block8 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 21 402 0x3062197040005410121960410d1050005180110cb040404000a4c0106e50403b702010700040801b204030300041701040401041901095c01b70100061501b604020300062301057901d501000602b901d40402000005000912018701000842010902a101990100081201091001dd0100061001084401028902000d018501990100081201093401cf01000765018003060300080298011101d501c30100061001093f01b901000a3f010d7c01bf0100067c01be0100067c010b019401af0100060e01070186019704010300065c010a31010d9acba1f7ad82d726adf4afeaa4a138ea82fefafd0cdaed878f1eac9ca904b1c502a927240005760118019f010187020300052a018604020300060801061a01167201042d01018104010000399add99d4df8104eefcdee7e7e10381b7e8f8e101eee3dca101cfee8528d7018f1b2800052d0104290108270102b987ceca8ac102e0a6c3d7cb01c691b1a935e0c901c3db04955301081d00042e012401010411017901000507017801000a11016d01000507016c040200000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block9 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z2Block8 (.nil)) 23 381 0xa02c50145af0422d90500051b0122d704030400061b0109e90200051d0109e80404f702010700041301f401000a1d0104c90200051d0104c80402a50500051c0102a40404040008330101e1020300063c01047102010003067004040a000c5201020201d201de06000422011030010b038401e001b70300062e0101d501ab04000601be010c01f8010c44010502f50175008203000b4201c701ce0300044401048201cc04000644011240010c7e010e48010701e4018d01cb030005019c01e001c9008205000401010e02a8010c01c2010a20010a2a01075601c301910300180182010901e201be01a503000c0197011a01e601092c01d101890300041001095601c401860300041c0110019e01053a01b50182008205000e019c01086a010a0198010e7401070f018473008204000a4b01018104010400083b017f01000514017e04020300061e0179040100007702070004130176040203000801010a12010c2a010c0e01060601030602000608010a060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block10 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨83,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 20 492 0x601ba0121b1020005290121b00410d9020100030610d804040e001401810105dd020300052c01dc01000441010601ca0106b30200082001052701e10100087401086201058f040104000a15010483020005080104820200062101082d0102dd0200042d01054101b30100064101b201000641010404010626010b6c01ed0100061001093801df01000703aa0180010004110101e70200061501e601000615010701b601d101000601b601d0040203000b6101af04010300064b010301000501e1011502ce01990401000007ec97afa5c3dc9b3281e680ea92b119918dc7efa518858fa4e12ed5a6b50eabdd01f3032900057d0108060107029101c0acccabcf838ad12ebe8e9cd193c36fc2e68fa5a52dc0fcc29347eeb570b704950d0823000a01e30113640193010006640192010004640102ebb5b0f79c950786b0c798eb10b79cc99b089dd6bb18f4af11c10d0b1d0007670113bbf58fb6b1d91ec3aff1f2b51bf6e3c4ed09a9d7f92afb018f061b00186901018d0203000566018c01000477011796d7edd3c3eb5b96af9fcef902e9a4f8fca7018883c4b327ddf515b301ab2120000723010fb587ccccfec90e8aa9c0cdd503c89be6f50392cfef0185c9270301081d0004180114010104080101870401040008110179010005070178040200000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block11 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 22 481 0x804010624010b028c01a90100060e01071601f7010008160104120104010106028e0107340180030603000a0c010669011902bc01b3010008230101b50200062501b401000625011202b9010502c1019701000601c30196040203000e02d7017901000802950101f587f7a0b8c5d70295f78ca494b166e4d0a3b106b6d8fd12decd26e102a30b08000023001001d80171040103000a02f90169040103001c0101051201b901990300040601786f0082040006140102ac019800820600065801093a01b90100070801ba01830300050801ae01810300055201ad0200000400044b0104020200065b01066f01a601000b01ca019d040103000e690117018a01b50182030004080101ac018004000601d0010f6a01a70100042b010e01840101a30200063501a2040203000d3f019901000657010649010b2701950100043f01018f02000626018e04020300120101050c01977c008201a9020700050c01a80402030004040104080101a3040104000416010a34010c2e010826010620017a6f02000a0601756d0200081a010a180167670200040601736c0082030606000c4a016f022dadaeb5abcfd501eaf39fe3f68d019cfc9d95fd019cf293bf06d6c702f11b0108036d020327000415010a13016b02010300100a01030602000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block12 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z2Block11 (.nil)) 21 386 0x42301053c01990100067a0198040203000a03d70102bf0401040006150104190101df0200064f01de01000701c0018001001402d8010b1401d7040103000c6f01051301c504010300040b01051901af0100061901ae01000619010a460101890200050801018804020400062f017fd0aaaa818acf27f486c3b6e31f90f2ace12c80a6892ce7eb38c701f70d0b010a21000c02cb011c01cb017f01000507017e04020300065e017501000502ca0174040200003baa96feb2fcf701a1e6efa1dc8102d4a8b3f4cd2ffac9911ed3d30d9b1b03080000229585928595990186dabaf782fb5f9487b3b547d789f716edf5018f09440008019c010a420106018c016aa0bfd7fbfe8697078bee91d797b90384d080dfcf01b6fabffd02fcfa9101c2f32f0b03010a26000a018a010c018e0112018a011e7c014591b59def9ea301e7c8a3a9a160f1d5852ca3bf4f8f630301081a001216010a0c0108100104020103060200060801100c010424011201010c15015f02000003065e040209000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block13 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 21 522 0x12300104df020004300109049701ad0401df02010600045501d6040303000c18010926018f010004260106040100800200041e011403ab01028304010400065f0107019001eb0100061301ea010006019001057d01cb0100066201ca041a8291b8a0a6fb03c0ae9eff98eb2a93d4fbc69501c383898be501b2bd80d706b9dcc714fd9774a302af2703010c030132000503fb0104000003001201fe010511019904010300072c01970100061b01960402030010028501018d02000611018c0402030006018b01018102000502860101800402000068eea4bfe982c105e5a6d0fedd018299b7ef028de1f942f902f120000502a701529fcfb39ac0c904889095e99bb901d0aae5c38118dbb8870cf5b903a70b1e000421011ac48a979380b9239686dca0ed0187ce96b49544fedfd736bcaf58a1530108000015dace92f8a3a301ddeec6c4c903d1fad107910d35000e0287011c82a3e593e3ef3fc084e5d59174899b976fddd169c5018f13030800001d000e18010c12010a4a010846010a16011601b0016701000c01b00161010005070160040203000a0a010662010c6e016d0202000423016c0402000035eea789d5b9a703afa7d3eac52dc1e7eb12cefb05eb13091d000827011adeafacfdbacf01d482f0bdcea101c7b29082d301f4f1edf709a5a902f129010821000c0a01060601030602001a21010407016504010000030607001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block14 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 19 375 0x30601ef018e0600050801b10100076901e4018c03000414010d01fd01df018b0300052f01d10100040e0108690101b50189008206000a0a010b02c2019b7e0200051e01d7018b03000416010c0399010a080101cb01870082030608000e0192010701b20195020103000a01d2011001bc01056a018d0207ade9d28ba9d72b90f8f2b499018b98fc8bd160aba0b105ecc90f8765030803018b020326000412010c01e401060e0108029e010d01dc010c01e7010d1c0190770082018d06000621018c01000601f20109590189040200050199010f01d10101810200062b018004020300105101084f01095101850100060199018404020300080101050189018101000809017b01000b019101100101084a010838010548018901000406010187020104000a49017f01000a0b017d0202000d5401080e01040a01041b010a420101830200050801018204020400040a010a2d017f0100080901790401030006130177040103000801010a08010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block15 : CB (⟨[⟨3,6,false⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 44 363 0x85e0105018201a6019e00820500052a01e401001a560102026f78008206000701a301de01db03000501f101e901da008205001226010701c6010601bf01b201e00300187d010902f30187d10443e905000501c70143e8040304000802dc0122ab040104000507019d01000508010e9c040204000601ac01063d0105af04010400071101d70100060801d6010010028101029e02000448011402bc01103c0114029e010b01b501a101d80082030605a401d700820d000c0101060191014ad70200051f014ad60425af0500051f0125ab02000c1f0110eb0200053b0110ea0408bf02010700043101b504040300081c010629010ca904069d0201000306069404030e00055a0180010004560108970200051701089604020400060183010499020004470103dd0200060801dc0100070f018b01000608018a0100041f01100201030601dd020500050c01dc04020300040401043c0101d5040104001c01011c1c0119010100030600000500 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block16 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 22 528 0x659010ea10200057d010ea00407970201000306079004040e000f2c01d70100081a010a1601073201d30100102001058b0200082001052701ff0100084501083301049f040104000b1501bb01000602a001ba0402000005000a02c90102bb0200060e01072001a90100082001177d01ed0100045b01040401030600801ae69bf0ffb9f7ed67f98b97a0e4cd0280969dd1d3e70288f5fda1ed7caaefa10e8fc30ac91b03010a2d000804011d03c401dd040103000606010879011103a201e504010300073b01d10100061501d0040203000b6601d70100061501d60100061501075101c50100061101c40100091101a70100061101a601000802e701019d0200062f019c0100082f01042b010c0293010f019b0193010006230192040203000601c1010801ec010b78018d01000678018c0100047801468ad6a2c2f4f901eeb680f8a5f70ac9d8afa7b505ccab94e309ea81a70af5f11b032200072a012aa6f2cec6e1bb03c8d892dba9a102e5ddb9cdf7018bfff39f029bc0e30187bf01ab1b08240008018401160180010187020300057b0186040200001885c3f3c6cdbf018f92e5baaf8516ffb8afe908e9ba9515b5e51fdb01ab21082500040401043501030602b8c7f2de95efb31392c7e4f9c1b50a81dcd3dbe101f895bda102cdae9301c8eb04953903010a29000c180114010104080101810401040008110175010005070174040200000306000000000b00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block17 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z2Block14 (.cons z2Block15 (.cons z2Block16 (.nil)))) 37 365 0xa6e0128b50200051d0128b404149f0500051d01149a02000a1d010701000603cb0107860403c902010700042401c3040403000836010501c901830401830201060004380181040303000608010a6a0104e8039304000a3c010e7a01091001e001bc008205000b4e01cd01b0030005019c01fd02940300082e010e03c4010e03b80107019701de019f03000e01de010702c601c201950300044e010a0384011101e801b30100060801b20402000644019d01b400820500147b01053701917a020004780103b401b300820600060196010d019c0191010006019c0190010008110101e70203000501c001e6040203003c01c00104e101ae008206000a01bc010b2a01a601b2008205000c01010c04010c4c0102870200050801028604020400063501478d9999f3b1d8b557b391dfc6efdf74bcaecfbae308afe8dded4f8f018d09010821000a400101df040100000600080201030602002a01010c120108060106040103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block18 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],95,1⟩ : Box) :=
  MK (.nil) 22 478 0x40101081d0128dd0200051d0128dc0414b10500051d0114ae0200041d010701d501d501000601d501d40401ad0400066501aa0100047e01080481010a9d02000a01920107c3020005080107c2020004150108670108bb020005080108ba02000c150105e9020005080105e80200060180010901f701bb0401df02010600041101dd04030300077b01c90100066a01c8046502010003066404040b00041a01040401082c01083f0107100195040103000801aa01051b0105039301070401800100061301028b0200050801028a0200061501073c01ef0100061101ee040203000601ae0101c50200062b01c40100062b010a029401136a01a90100060801a8040200063f01f7dfa5b7c4fcc8fb02d4fbebd9b0e091199685c9969d4cb9da812aedff42f901d10b03010a2500040101061901092301ad0100062301ac01000423011601a60101a1020300052601a0040203000601810106790117018701a50100060187010779019901000479011a898eeccfe6b124ebab92c8af2aefeafed33bf6c8813e859569c57b09081e0006290112c3e9a7adcccd42d0f9a4cd9f01f5ec9ccaf102d2929ae10adc810fab01ab0d03010a2300063001040201030602001801010910019301000a100104080101810401000003060800050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block19 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨79,1,false⟩,⟨83,1,false⟩],103,1⟩ : Box) :=
  MK (.nil) 23 468 0x406010b03f401d30406eb9ae6ced4a10eced593c9dd0181f0f08f52a1eb4cdf018f06031d00041e0101e90200041e010e03f70121850410d1050005190110c204030400050701c1010005390140c004200400061c0120a0040404000e01ac010eb70407a10500051d01079b040304000801900105af0200051b0105ae0402db02010700044801d70404030007018501ef010006018501ee047f02010003067704040b00040401052b018f040103000636010832010a420102e50200061301e4040203000802880102c5020300051801c40100043b010704018003060300091201d301000612010a660102a702000802a40101e90200066801e804020300074b01d501000601e90118b7d0e1dce6f301e8b59484a10385e1bc876f91c727b3390b011a00117d010c018f010d01be01c304010300091b01c90100061b01c804020300116201b90100066201b801000662012e92cda0ace3ad48fbcb8199a123e1c6b88916bcf1e90ca3a315b301bf0d081f00060e010a47010c4301123901074301bf0100064301be0100064301072001af0100062001040801060e0103060200080101051501b304010300061501051301a70100061301a601000a13010191020005080101900402000003060800050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block20 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 19 530 0x404010a66010b04c101ab0100040e010802f60102cb040104000a3e0111cfc69da9b9f6e32af0a2d4dbe8cb01e1ddb5d9e364f4ee971992a30cbf061f000b5401e50100065401e40100045401060401008003062ea4cad3849ac39323f4ffa6a2d1c507ffbac587c702fddfe9ed3e98ff2f8502eb030827000a4b0111028901dd01000601d201dc0402000006cd9680a18ffeeb23b4d9dbb8c3ef0a9fff8ee1c504b9e985c97bc88370b72f0108000029000b1201dd0100081201091001c904010300087501057c01b10401000006a9a3c788c3b6d1b705b186dbdda0dbf70ed4c8e1a6e9b90df59986e2c902b3df8b9f7abff34cdf01f72f000701bf0137ef89f0fcc886e103b0aea7b3acce910498e5f4bfbaa714a89eac871bc2e3ef259f9b74a3018d27000f01de010937018b01000637018a01000637010470010c08011801ee01018102000508010180040204000601c301770202000433017604020000219ac488b4baa6a702c4f3c6c5c9accb0a869ba0c0a5810e8691f3d6d35295c5c913abe303c30b09010a2f000655010dbf8ed5a7ddbded0197e8fadadbe4eb29c69cafd1f50698d3a6d72ac29512a11321000453016ec4abe5c3978b06b0b4e499f0fb02beb8e196cd0399d7a908caff1a852f030820000e330103060e85a589d38eecaf1bc586acec88c902a5e8c3ddd327b98fe90df29115a749010823000e1601040601040603060400290101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block21 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z2Block20 (.nil)) 25 446 0xcf382eefada9e8736c783c0f685cf50f8beb298f1019d8cafa9c103b3d6855f9121030800002600181a010803f3010601bd010c0a0112048201220101051301ce01a60300053b0181010005039201056401b201a5008205001102e301e504010300050a01db018d030007028001e6018d0300056001cb018a00820500072001d10100090a01c904010300073801bb01000b01d801b50401000005000501e70194018903000601e70119019601de018b03000501f001d20189008201cb0700061b01ca01000628010d2601c30100060d01c2040203000d7c010e390101b10200066301b00100086301092e01a7010005440191020103000a0801144f01075b01b1018600820500050c01cb04010300040401050d01c30401000001b7020800053801b60402000005000645010191018800820600061601123b01083301062d01018b75030005070186740200052501857302000c2501102301796f0200040701018372008205000602010451010e41017d0100040501790100040501750201000073020bb1d5a8fd84c9069bd2858d9303c4f9a0dd04b9c7b90ce8fb0b892f01080371020329000e18010a0e010c12010306696700820600150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block22 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 19 486 0x3060ccb0400050194010cca0406a9020600043d0106a5040404000a029d0105ff0403df8cc4c3d6c5cf30da92cc8c83c960b88e84aebf29f9a9d3d11cc1cda51dd58b01f91309010a03012c00041801ff040303000c1801091e01f70100041e010804010c6701051701e101000e650102b5020005080102b402000601930105018001ff010006018001fe04198ae0adc688ff02cecd82e1a2db02ba889bb0ef21c9c9d103f0e7018f090108030124000501f0010401000559018003060300091401b501000c01dc01073f01b10100060198010608010601a10116580101a5020300050e01a40100067a01064701019302000446010bd5d2c095f0dea764d7dedbbfb3af288cd2a98ec10acadcbd91018faac501d9a501f90b03010a2700080101125e017b04010300104b017301000c4b016b01000507016a040203000606010617010e1b017f0100061b01041901101701790100061701080101080f017704010300084b01044301710401000005858fb9b6a0af03b09e98effb01de98e3934eaf9d5ad92f0d030800005295dedda4b1039b93adc1f5029cd2fec905e196e30182db04810b010800000306430004260114c8b7dad68eeefd54b2a7f8ecb4dd0df9d8c9cbc502b389e58902affd0aeb290d0822002e01010609015702010300050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block23 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 19 406 0x1b10200067001b00100047001120482010e03e6010f029501a301000501c4019f0214fbcaedaca0a720d2bbd8c7c906dafce4b72eb1e501d2b903c31b0b0803019d02032400040d011103b7010c02d4010d03b80147e1cef287ae916c9dd4a8e8fd56d893dce36ba0e8c15bcfcd61c302df0d0b010a03022300125b01097f01a97f008201a50600062f01a404020300070e019f0100064b01070a01970100093301930100042901018d02000677018c01001602e501050a019d040103000c1e010c01d9010d16019904020007018d010d01fa019504010300075b018d0100045b010f01cd010501ab018501000629018401000601c0011401dd01072501a10100067501a00100060182010b0195019b010008019501045d01040601018f02010400085e01077b01890201030012018401081801060201042e010a3d01072201970100060d01960100040d010193020006150192040200050d01030602000521018b01000621018a01000a2101051101870401030006110101830203000418010182040204000c010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block24 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z2Block23 (.nil)) 36 378 0x501bb01d601a603000e0292010704ac01bb019b008205000a03ba010e03aa01095c01bf0100060801be0100045e01074b01d701c6008205001c019f01054b019d7f0200051601d801c5008205000a02d2016d6902000c038c0102fb020300050e01fa040203000b01be01ad01000901be01f301000601be01f201000b01be01d501bf03000501be01d401bf03000459013401bc010b8a01bf008206000601b8010c33010601e101fe01c403001265010c0401083301090e01e70100080e010601a101040100000400051301eb020200057401ea04020000050007019c01c801bb03000501b801ce01bc008205002c01011001ba010e7e016b690200051201bc019a0300043e01053401920100051c018a019703000c5001055201a10100063c01028d01930400064a01074601d0019303000646010a4e0108440101b50188040004080101e8019600820600060a010a2a010283019200820600040201030601e00191008200000a000c1201060a010806010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block25 : CB (⟨[⟨3,4,false⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 48 363 0x3060dc708fe060006100107028c01f103a3008205000a0e010e02ae010703b501d201c400820500042a0101b901b7040005018b01ec029f03000427011231010e5c01b301a40300045c01049b028200820600125e01050181018501f70082050004120118dd040caf02010003060cae04030e000415010e8b01f504000924010a01ba010602a0019c01990082030603d601fd00820d00145b010801ec0112a10200080e01050197018b01000801ae01049302000508010492040204000c01ab0102ef01f3008206002c01fc010a01e401091601c301f000820306119e01f100820d000801c4010801800109af0200050d0109ae0200040d0107a50200050d0107a40200040d0105c9020300050a01c804020300063a0105970200080e01050801ad01000416010a0201070c019d04010300040401040a0102910200040a01050d01fd0401000001ef070005080101ee040204000442013201011010010a01011006010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block26 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 21 488 0x507010634011601000f34010bfb02000508010bfa0200051d0105049b010fad020008230108b5020005080108b402000873010801a20109cd02000c01ba0106ab020005080106aa02000a7f01056401d10401e902010600041101e80403030007019d01cd010006019d01cc046702010003066604040b000619010801e90102b90200063301b8040203000641010e3d010939019d01000a01ef0102ad020300050e010701a1010718018901000418010704018001000a6801029302000612010b01a401f5040103000701c901c90100060d01c80100040d0101bb0200064b01ba0100064b011cd7ac9bdea29b39e3c0caf68312a3f0e49102d7cf8902908b06a31b01081e000606010c02ab010d6001ad0100061701ac0100081701074901b10100064901b0040203000624010a01ed011101cd01a301000601cd011601a30101a90200061101a804020300063901019d020300050197019c040200002290a6d5f6cbed01e9d8fddff29309a5ee8a9a9d079187c4f70381f98503bca307b53903010a2b000622011caba2bdfabbd13bb5bea1c78d25f3f299f31afed4f70afedf01f3061c000625010785d8b5ddeffd0c98f1fe8ad10182f7f2b340b3dd0297d101ab0301081d000620011801010910019501000a10010408010183040100000306000000000c00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block27 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],107,1⟩ : Box) :=
  MK (.nil) 21 475 0xa03ab01048b02000602f7018a0402870400061c0185040400000500061b010502dd01f2930402b9970600051f0102b9890300061e010c04810118cf040cab0500051a010ca7040304000c03f70106ab04039902010700041e0195040303000b7801fb047f02010003067d04030b00041d01040401082f010b03a7018301000608018201000802ea01071801dd0100041801070401800100061001051501ef01000c02e80102bd020005080102bc020008029c010649010401020006029f011aad8da495e1daaf039a9f9bbdc78b438dccbfa91692c2f707ace109851b030820000413010d4901cd0100060801cc040200064101f5acccc7c1e0f9c7098b9187b1ebf1c50883f1d5eca5bd0d8bd592bf9b7e9684a74595a155c301ab0d0b0a2b000f4a01d30100064a01d20100064a0104d3b5ca89a2bebf0c86bbbeb6d9df02a095d7bc8f03e09ebf06b0a11b8f7b030800002300127401073a01c10100063a01c00100063a013d93e1d2d69db374b6afd5deed31e0a1cadb2aa3e7ab17f8a525bd018f130d030a21000a2e0101c70200061101c60402030006190101b7020300052601b604020300040801030602000616010c01010b1201bb0100081201091001ad01000a100104080101950401000003060800050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block28 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],115,1⟩ : Box) :=
  MK (.nil) 23 427 0xa0285011297020005380112960414f0f98aabb38101f1e8cba683bf3b95d790c11e9ee9a132f1c52c8b21032100063701098b040404000601870102bb02030005019601ba040787949e9291b941a7f4e8b28120eae3ed8f1e93a5bb10d89508d35101080301000306019d04042900041d010404010e2f01052b01b10100062b01b0040203000d01df01e501000801aa010a01a60104890200050801048802000a7d010701aa01a70100064601073801b101000438010f94a4fc8be59ea14afdbcaebfaebb12e2c5a4c4bf0db8de8f04e7af270901082000060c010c018c01029102000637010801b3010f01b901fb0100062d01fa0100062d010b5501f3010007028901800306030009018c01fd010006018c01fc010006018c010e08010651011601010901b401e30100066001209ccec6e6b2a96ac1a7f2e2e701e69aafa9e301b3d9c88902abdc8f70b70b01082100080a01060401041701113d01ed0100063d01ec0100063d01075401d50100065401080601063e010c0101071501dd0100061501dc01000c150101c9020300051001c80402030008100104080101a9040100000306000000000c00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block29 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z2Block21 (.cons z2Block22 (.cons z2Block24 (.cons z2Block25 (.cons z2Block26 (.cons z2Block27 (.cons z2Block28 (.nil)))))))) 26 568 0xa550107830200053d0107820406b2fcd1a1aa8102b6e0b880e916debca5c318e0f5d3078ff74693630d200006590103c10404040008180173040100006b06000518016a01000605b6010a02b6015fc302000569015fc20414d3d6f69f89ff01eebce6c5aaf901c9b3b1909b7ffb8ead01b288b701c8970b0108032600041a012fe10404040004080109018e01e10401b30400063d01b0040303001001010a2d0105bf020005080105be0200062d0107038401db0401ef02010600045b01ed04030300061501041b0102a1020300053201a00100047d010604010080030604000c03ce01167d01029304010400062c010b6901f70100066901095901d3046b020105000502a8010301001402bb01019f02000643019e010008029c010c02e5011801d6010511019101000801d701018502000501da0101840402000047bca3c6fea1ad06b483eba282d505caaf92be810cecc181ab05b5ed8702819b0d9b3913030a000036affa9e8cee850384e3a19ab3029c88bf87038bfe9902a6ed630d4900043101105a0127d4feecc787eb01aa9d90c5b29b0bf88aed830791c2cd04cb9101ab031d00041d010b93a5bbf787bb22a089d186d925accab0a903d1fb03ad0b0901081b000c2201063a0118010104070169040103000a66016301000507016204020300064301104f016f0100054f016e0100044f010997e09aaba08b4ca29087e2c15cc782cca929aeb8d701f8a301ab2103081e000c0a01060601030602000414010e17016902000003066804020900110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block30 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],115,1⟩ : Box) :=
  MK (.nil) 18 603 0x5029501c0d30401d3c506000602a601d3c402000618010641010b910405cf050005028d0105c8040304000648012cf5a3c2ec89c6fd02b6f0b381c6c2a703b0cda687cb850bf6e5be910bde95c105b2d705912f08000029000f3201e50100061901e4010004190109040106008003cf0500067a01ce0100067a010d03e201c1040100002fd292a38ff8a2bf1bec9b85f5b8ed27a9f7e9b5af13d69bc2ed03aaa3d904aebf05c71b082a00067d0111b4d5bed2f3a3e51c9b80e5c0d38b019ee9b6b9f909ecb9b5489b01ab09010820000f02c601c701000601a901c60100081501051301fb0100061301fa040203000801920102ad020005790102ac0401970201070004160196040403000575018001000d01f901cb040100006e8ec9a8c6ab98c303af9ccaa5f6f0b75580c2ecc4d14f86c1e902858902a929030800000dc5dadf858edbd708bf8aebdaab8f2fdeb887f919f988d304f7ab01f70d01084900092301c70100062301c6040203000601d3010415010e7c0101b70200061101b6040203000601a20101a3020300056c01a2040200000fbaaecad7fbcfa927ecb7aabd96af14c8cee593b70ac4c2d2a90197afb102c8fb4f1b2800092c01068092f7a285e6a71ad2dfd1ee9e9906f6ff80a1c503869dc38501da8c990fb301ab090824001601890101850401000029aad6ced1a49101c798a6bac4f90488c1c3e18d02dcdfcff17bfa850296ad018f09082900040e010e4e0103067fd5f7c4fbaffaeb01e28280edcce3c901bef290fc89fb01f2e8808d8d01d2ae91c301caaffd6ecd01082c001e01010407017b0401000003060700050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block31 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons z2Block30 (.nil)) 26 888 0x2000c068f010fa70407d702010700045201d30403030009029e018501000602b801840401c5020100030601c204040d0008290108f302000801df0104360108470106cf020005080106ce040204000801da0107d90200043801051501af0100061501ae040203000601a50104110105f7020005080105f6040204000e06d70104b702000647010739010502c00118a4aba6dba0a5eb4ee2b490e4afef21c7c6eddb853ae6d1ff3ed89319f90301082100060c010d3701c70100084701038ab1fdc4a9a90389ead18a8f0282fe88eb22f79f01db0d0301081b000c01010710019d01000701ee018000000300052b01a901000a01c0010804d40111018701870100060187018601000802e00147f8f4bd99859958c9acacdfdf13c6f6c5c101c18be151c702950b1b000622010cb0d7e8d2b3c930bdd8e2fffd1cab899c871dbec1e5049e9f068b0d01081e000425014692e391e4b6c50a89f0d380bf0ab0f987af03c9fded25bd018f210d081d00160286010293020005080102920200064101071e01f5040103001601d101051501fd04010300040d0107019801e50100061301e4010006130105018501bd010006018501bc01000c01d7017d0100050b017c0100040b017301000566017201000467010781ffe8b59ef1bfb307d39bccc3f595a319dac5a9c6ed0cd6c4eea90197afb14ba1130d0800003ae19ae4aaaa88950edab793cbddf308aed4ffb89103bfdbe6dd358a9161c303c30d0b010a4c000f2d018b0100062d018a01000c2d010a01c9010f250183010006250182040203000606011402cd01018102000508010180040204000c02920179040100005c8aae91ffe6f702cab099b3eaeb0c9e9db1a9f103afc6d2df0285bac977990d0108000002e59990aedcb899068182e78dc7ff03ab93d3a2d902b88e8ad302c4e6890fb3290d084c00082b0142fab28ec3c69502b4b984d0ffd341d080dcd31fa7e9f716b7e303c3290d1e0004350109570125c4c7b2ef8098b102b2d6a19a9389dd01a6c4b4c293cd01b8d7fef4f70184c0ddd938fda73eab390829000630010ee2f2f1b3a8b18717f7dde58dbcc91dbd9fbcc6d709eed8988316b7e30485062000040a010c4a0143a68bafa2d4b4e703dfcbebfe8ae9ed36d7ced7a78d44fee39cbd1edaaabf0187bf01db0b03010a2800040801081401100e01043c01030602002c01010811015d02000003065c04020900070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block32 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 17 425 0x4260105018201ff0100064901fe010008580102010006150102010005150108190101fb0200061b01fa0100084501044101072a01f10100061701f00100084b01073401db0100061301da0100061301052101bf0100062101be0100074801800100081f0109270193010006270192040203000a02850112039901018702000508010186040204000a7e017b0401000047c1d2e6ccc5d509b9cfa983e0f305bbf4d6cbdd0885abbed501dd9def0f870d0926000502b70139c7c8f1e698ed2bbaacf698b901efc3bbccb101d5ae83b131e09138830495290b21000602920116dcf59ab09d8ded56b3d1f29cdfbb48f98f88cee90790efd2ff3a93ff2cb727200004540108019a010a4e0126edd9cf86f8e753cfc39ccdef02a9b9fbcce701fbf1ecc541c7ef02d99b01f70b08000009bdc1ed82c9bb19bad5c48abf12909ffdd3049aaeb9159d1b03010840000801010a0190010c0e0122018e01100a01064e0112560169020200042e0168040200000af299eec3e7d76a8af088f2fd04e5a0f6ffbd0a9acdd9bd01a1c0d305d8a701d50d03010a2a000c0a0106060104040103060200210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block33 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z2Block32 (.nil)) 20 483 0x41a010703b901c30402a502010600041d01a1040303000415010704018003060300051701b50100061701b4040203000c01ef0102910200050801029002000a02860101e70200061701e6047f020105000501fe01040100050701a9020200052601a8040203000601ae01140296010902e30199040103000b0385018b040103000c01860175040100006980e2d0e6dde301f9f0cb89d4c164ebb6b9e743b48ce9029ee303c30b0108000041aafeeecbbdab0282a38cb0c5b7048ddcb493bb0498c288b111e9ab0d9b79090847000842011aa7d2a9e8add143e5ba88ecc901a0f3c5e5f737d5fae103d8c90bbd1b1d000662011502c101040102000a1301670100050701660402000556010c6101730401000026e489879cace16ee28fc4c9a30186b8efceb936cfa2ab0e8fc316ff390b0824000404011c0289016d0202000417016c0402000005001201ba0104b101ac00820600041601048901aa04000c1e010601ae0101fc01910400051801d7018e0300061801071601f2018f0300052f01e4018d03000b2e01bb018a03000e380109140193780200040701018d760300060d01050b0180720200080b0101857300820500080c01080e010838011032010612016d6902000406016968008204000c080104060104040103060200110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block34 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 19 448 0xa01d20108bb0403c7d6d9c7de91873a8592d8c9b1d93ac9de8bd5fb1be0dde1b139ff8ae912a106032500044e01049d040304000415010704018001000701910199010006080198040203000c4501051301dd04010300087001029b0200055301029a04019502010700040c018d04040300040401052c01c30100062c011201cb01133501af04010300061b01019d0200060190019c01000670011802e801056501810100045d0113d3d8b3dbbbcea753e2b4e5eda3fd01c7a8bccaf69102fdb9f486cb0383d1baed43d8e37a85068d2f090a2b001602b1017901000507017801000620010a36016f040103000507018701000508010186040204001427011001d2017f040103000406010601a7011601c3017d01000507017c04020300085c017701000501c001760402000027e2daebd3eebd3edac7ecc4cb03acb4b5948d0dca8f92bd5ed9cb0182db02f11309010a000001a69ca2f9f79d8f3f86b3bff5bf04ae95e7e3a303cff0eab14cd29b039ead0c8f09084e000828010686e0a385baf503c08df3e1dd0299d096bd6fb3ad029ee3610901081c00060401080801030602001210010428011c0101060f015b02000003065a04020900050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block35 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],97,2⟩ : Box) :=
  MK (.nil) 25 677 0xb04c4019901000601a401980401d302010600046b01cc040403001004f3010e9f04010400087e011285020005080112840200046b010c04da0109930404cb02010700041001c9040303000c03c80104b504029b020107000435019a040303000b069701dd047102010003066e04030b00041701040401042c01093a01c10100061301c001000a01e60102a70200062701a601000727018001000904b0010901e5010502da018f02020005049b018e040203000701d001d90100062d01d80100067e01100199010f5101b90100065101b8010004510102869ee2a3faeeedf701e182fd8f9fca9302db9ef5fc91d701e8cecdc48309e3e5cd14e4eb28a501d513010a2c000801c701111d01bd0100061d01bc0100086f010d5201af0100063501ae0100063501080185011503d601b3040103000704ce01a70100061d01a601000e03fd01071501ab0100061501aa01000815010513019f01000613019e01000a1301018b02000603a1018a040203000a190165020103000c01b4011001b201020201c60400042a011842010c6c0102b30200065a0118b201f500820600080c01102801181c010a01df010a02b3010812010bb201c604000c4a010a50011602d801055801dc0100083601052801c4019b030004080102ac01980400041001097301c0018c030004100108180102a0019600820600060c010c01f6010a01a30101850210d88ad8a58897933ca5f1b8dbe2b523f6f9ced7e5019af5bf9353d8f14a8501f3090803018302032b00060101117201b101810300067201071b01b5018200820500056801a90100061701a804020300074701a304010000019b07000651019a01000451011020010c5901143501051701ad0180008205000a2b0101a5020005080101a40402000006000602010a2201080c010608010a060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block36 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z2Block35 (.nil)) 25 593 0xe02f2010ad50405ab02010700046301aa040303000c04e3010605df01cf0416948d9988d1df43a198b6cb46dbc5449d06fd090617000502ff014fa7040304000b6501e50401b302050005039b01b2040303000411010a039f0105c90200061f01c801000e018a0104d304010400050701890202000501e60188040203000b01b101f90100062d01055601095801d9040103000c1701028d0200060286018c01000e038d010b02e2019701000802ab0107039501f90100062101f801000821010702bb0183040103000703b001e90100061301e80402030009038c01f101000602e101f0040203000f03ad01d901000410010b029a01b5010010038b0179040103000608010a01f501058b0402cb02010700045001c5040303000401010801b00109010006390109960416ea9f92eb96db70d481eaca8901d4b3fdcbbb01a098eb950190ffa5390b210007340104cb040404000701870197010006018701960407e7c3a3a9b7a70798b6caf1d502aba0b5bb68e5dd4fa93913010803011f000478018b04040300041401040401042601061401071001c501000a5c01051501930100072701800100054a01ab0100062b01aa01000c01cd01051101e7010008019601028f0200050801028e0200063901041201093d01dd0100063d010604010c6701057101e50100062b01e4040203000818010d3401cf0100063401051101d70100061101d6010008460101c50200063501c401000435010b1201c9040103000a2501051301b904010300081301019f0200050801019e040300050c01060f016f02000003066e04020900090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block37 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 18 679 0x63a0118ab020005270118aa040c970500054b010c9504040400041501040401044501061501049f0200050801049e040204000a04ce010704b801b9040103000c02f90102d30401ad02010700041501a904030300051501800100053501dd0100063501dc040203000f1201cb01000612010b01ee01c304010000050005029501ad0100062101ac040203001601c101018d02000601f4018c040200004eef8cd782be8302a5d7c2dfa9df06f9f8aaff890695da86cb02a5bfa9058dfd11af0b08000015f9e49bcfc8c720eba7aacb893492db85b71aaceba3259da91fdb4f094800095a0119a4f581f6dad0d14ad6b4d0e1a3f76caddb81cb8945b0e3acad159adccb20b48f27b1390b010a27000c2b0109d9b19799b0f3fd0987ae8abcabfd0ffcac89f10affdaad1fdb01f7130d081f0010029f010925018101000611010a02990177040103000c01de0105130189040103000801d4010187020005080101860402000006000a01c3017f0401000054879fecf8ffc905eed8c6a7a99d0a91dfdfb7b90bcdbadddf08ded4e706f6f90d0b08000002d291e4f9b0d3eb07e5b3f79588852ce6bf938d8901efc3bbccb101b8fdeda178a4fd2afb0b0351000a520129e1bdca81e8cf0180fc9fd58fbd018ed1a8f3fb5db69f9f0bc2ff068d2f0d03200004280101add1f9a6a2c0bb0299abd4deb4d511aff3f2fc9711bcd38dc705c9dbaf769908ed750d010a00002800080a01040801060a010608010648011e01950165040100000181fa8186f18706b180fef0b30789ddba83238183bd119dff25bd018f092300072a013df1d8c3e6c89301c0dbe6e2d9cd039ddda18fc9059993c2870c9a908b01a8890ec3130824000a210108c0cce483a1df11accea1d711b28fdf0adc8103a7011600050401041e011a01010407015f04010000030607000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block38 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.nil) 19 653 0x406010602cf0109c502000614010c02e10106a70200062f010505a101890100054d01048804028702010700041201840404000005000602c601071c019d0100080196010448010e7a01028102000802840105029a01f50100061b01f40100061b01075701d1010004570101b102000601ff01b001000a01ff010491fab5fb91b5850da0dabfd7b8a11089eff591e508a2acc681028b85c120c101f72903010a260019018a01a3010008019c011170019f010004700141a38294a5d4ef05bdc3efb98bd105fd8ab694e902d3f28189018ed5fd048eb30aeb0d0b010a260006280120b3f0f7fcb9fb0193b2efed999902f6ebaaeded01978cb9e101bed8f550b57520001402bd010b120195040103000a0196010519018704010300071901800100072601a10100061301a0040203000802fa01019d02000613019c04020300085801019302000569010192020004680158e5d19c90a5a331faedb8c59910d3a19faf09e3c9ab0ad99f0d917b0d031e0005028801d480bbc2f4ea97048590bd89a88b0197e194a7bd0ac4e8ff02a7d306fd0d0b08000022001802910171010005018301700402000001bdd5e7fea6b505b2b78ab7db0bbf848ddb32babb38bb01d51e00071f013f9ccdaa8ce70288ab97d9c37eb49ba301aabbcb38bb03a71800072d0137e8a0a295a6f7059abe8b92fab50ef9d2c1d2c9149bcbdaff05b781ab01e69d21210008018001100186016b0202000468016a04020000109eccc6b8f921b7ecb1bb58a9eea545b1f916df0d0b01081d00044b0104ec9bc9c996e91dc7a3ce9bf137e888b9af14c5df8f47bed720c102a90d0b010a000002b0f8adebd4df05fae3c8e5ad0db7a0cce125d2c8fb428eef01fa9501d1010800004500080a010306030604001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block39 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box) :=
  MK (.cons z2Block33 (.cons z2Block34 (.cons z2Block36 (.cons z2Block37 (.cons z2Block38 (.nil)))))) 27 682 0x802e10106d7020300055301d60403af0400065301ab0100061d01040801c701000602ac0199c6044ce50500051e014ce304040400040c010c01e50115fb040b8105000518010afd040304000a019801069304038d020107000408018901000602e2010c5601050f01ab04010300054a018f0100064a018e0100085901075701dd0100060c01051501c501000d058501a101000608010702a9010a570104850200050f01048402000704aa01eb0100063101ea040203000b01aa01bf0100060e01072701f5040103000602ef010501c2018b020200050187018a01000a25010802d8010b02b5018101000602b50180040203000b0482019701000604820196044f020305000601010c03d5013c8f0405f6e1eeb6dcbb02d485d4ceff069cf383b30caa8dc701c3db390901082000053a011e870200043a010b7801c70406de81b4edacd924d0f2c687bd31d19b86f701ab8ac3fb5d8fa302afa1510d0b010a032500055801e3010006580104080109df020006340104200107a1020005080107a0040300060701a9010005080108a802001002a60105d30200085601051201b30401df020100030601d904030d00042801030616ff85ca83a7b49306a49ec4a9c8ad63dcc19a9728f3edc337fcf73d8d0d0321000f018001072301d50100062d01052f01c10100062f01c00100076e01800100070a01cf0401030007018001b5010006018001073f01a50100063f01a40100043f0126be92b187d48fd713f28ea5d496a90d98f48697d906aee6e18b01f680fb73f7018f0908000026000c540102c70200061101c60100091101b30100061101b204020300071b018f0100061b018e0100041b01051101a9010008230102990200050801029804020400061201091001f901000a1001051501cb04010300040d0106110101830200000306018204020b00110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block40 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 28 651 0x30606d501b906000542018d78020008430105e801b7008206000c03ed0102bd020006039b01bc01000801ce01028d0200040c01077301be019a03000503d301f1019703000902e201970100040c010702d6018901000501e101f30100060801f20402030006019b01060d01e801000502c901d90100060801d8040200066701b5019603000c02d701132c01af01980300040801029c0196040008039a011401c5010501d7018b01000801ff01093501ff0100063501fe040203000802b3010d019a01e901000601a601087601075801e101000601a501e00100080397010b6901d101000502f601b1020200070197012282f1cfcac2cbaf01a69ed0b7b0c1d1378786c39aa51b83b3b98902c5c18d5f910ac90b09010a2700070281019d020103001274011701a501d301920300043e010508018d04010300050701810100050d0102800200040d0101eb02000601f201ea01000601f201053601e10100084d0101b0019400820600184901084101073b01a77e0200050701a17c02000534019f7c008200000600042b01040100000400122c010d680190790200040701019b7b008205000402010801e701186e0101910203000438018d02028fbcb9d384819f019e9ad4b78ec303dbdecb88a3078dcefb03f0e702f1290122000b01f201050d01870401000001850700050801018402000c59017f0100080191010c59010c01b8017501000525017401000425010406030604000c34010a26016f01000507016e040203000a1b016d020200040f016c0402000005000c3001060e010413010a1a016d040103000d13010a39010637016b0201030004240169020c9f8de4a5c563b2fbffcf03d3c9d0f915a0fca91dd5a90ac94303080302200004010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block41 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 18 537 0xe330106f5020005080106f4040204000a01f40104a704029502010700041c0193040303000c1c010d2201bb0100042201080401045a010c01ba01051301ab01000601c601051501af0100061501ae01000c1501028b02000656018a010006370109018e01e1047102010003067004030b00051f018001000402010b1701a70100061701a6040203000c450101a3020300055001a201000602bf0102dafc8ebf98f9af05e6bfe9c2f89f08dc8c9cd3c16bf6dec10293b9a902deaf0ab30b0824000928011501ec01070e0197040103000406010602ed0101890401000069eedf8ee3fcdd01a29196fcf5b77cc5abc79501ccf4b8bd15b8e11e95630308000053beadefc7c7a703dbf4c8edb5fb02af88d287a302de8ed0c301d2b8c16ecd430b09010a000029a6fe9382ace136c0d281ac816ea18dc6bd48c6ef8b12a39f1fdb018f130d030a6f001601e4011fb3d1ebdcd6db049984dbcdd6dd08d9f8e5e18b04c0b2cfaf01d0b3f94b837b0108000003f8d6e9979a830785bfa0d0f701e9ead7c32ba6af0189b505e53e000b0199010e018f016d01000507016c040203000a740165020200097e0179010005130178040203000a5a0173020200042301720402000033ccaa9d90858d1ab6bacab3f913a9b7cfcf0386defd27a5431e00071d011bf59fd8dcfe8f4ad49f8fd77cd2aeb764c58b04e30b060000190006060103060200041001060101080d0103066b04010500070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block42 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 447 0x6700108db0200053f0108da0403e18399a2da839125809fbddfc59501f681c8ecb5cf02ad8684bb9b01bea1e8cb55de911deb1308032c0004610104ad04040400050701bb0100066f01ba0100043501080401044a01061401075d019d01000a02c201051301e10100061301e001000a6901029d0200051f01029c040195020107000415018e04040300054c0180010004170101c50200063701c404020300080c010a0397011a03af0101b1020300050e01b0010006018801072a019d010008018b010c02da0114018b01018102000661011187a2a482badb890bc79586bbe4f10f86a6bdf78f13e3deaaff03ef8cef049dd307d31309010a2700040a0118029b0179010005070178040200056b010a29016f01000629012227017f040103000606010c01a4011201a6017d0401030008540177020200044a0176040200002fb4e69ed0ecef05acfca4adab018faef5f31686a3098521031e00044b0101b29ea8c892ad8d0ecabed4fabdfb0bb1b68bd6f30193f88bdf01888aa320d702a9210824000829010dbed6ddf7c5a729fcf1b8b6e70493f9acf901ce98ab0191a92f0b01081d00040401040601060a010306020018120103060200250101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block43 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 18 627 0x3060200081c0152a70429990500056101299302000861010801bd0105ad0200041e010804010447010c04e30104e90200046e010b04c501eb0100064301ea01000e03800102ef0401bf02010700042101b7040303000602bc010639010b3f01e90100063f01e801001b01ff01e101000601d0010801e1010d3801cd0100061b01cc0100061b0107019f01b304010000019b0700061d019a040203000e6a010501bb019101000601bb01900402000035c08893d1eead01a4fc95b9ce934ce5a9fed9028d98c5e559f78903e8dd04f30b08000029000e03fd011a889e9da1a8d107d09695d4cb04e3f99e9f0ffad30cbf390619001602c5010f2f0185040103000a19017b01000507017a01000833010a4001093a019704010300052a01800100062601018f02000613018e0100061301050296018b0202000510018a0402000005000a01b001018304010000638f9fd2e5ff9101838cb0a9a8ff0191bab5b581039097dc9d03df94bd01e69d04810908000002ebb7f484f5fce913cea193e7e6a116f0c2c0fde114c780dbcf0281adbf019bbb430b03010a520008480108d4cc8afb9eff09ad86e1b6cd09f1e0c68909ddf2a705aacd290d0b08000032dbcfaf8094af02e6b891fa87c501eba9b4d1ad02f384d4db49f9a952e1273e00085f010c01a501060199010a1a011a019b01670401000002a9b6e0cce2ed07c6fca8fba7018fbaaefd01dad2d501c3db04e309210008440101e6bde7eb83178df2ab2492a302908b09011200072f0142c7e7d290a9ad07b2d2d09ea1855382e5f2868b0192f8daeed30fffa8f901c8eb0ca901082500060401040801040201030602001c0101060b0103066104010500050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block44 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 23 650 0x1fb8f29db6caf0f73ba4d5beb2c5c55beac0c5ce9309bbe1dedf02ead6bf02ec8f0495290d0b0a27000b7d01df01000640010706a7019b02010300052a018f0100047a011c03f0010901be01cb01000c04ba011101f8010a05f3010e0481010d01ea01a9010006018101a80100050181019101000432012dc78ecaabebf3c32091cccace96f1089fd1c3a2c759c587e30c80c50f87018f0d03010a2400090397018b01001a04b0010b01d401d6018a00820500050c01cd0100063a01050d01c501000f049e010b02fd01093b01a90100093b019101000601b501100101097c01c50100062101c404020300070a01bd04010300080483010503b501ad0100060801ac0402000607018d01000627018c0100140185010b5e01bd0100062501bc01001101eb01b501000b01eb01ab0100063901aa040203000f038901a5040103000f01b4019d0100060187010801f1010658018801000458011a01e8012793b4bbf69094e341f3e0f6e9bdc903a0b68bfedcd705a68cc1fabf01def8bbe501f6c9db15bb010829000902b201c70100063501c601000835010a2f010801a2010801f001040d01072501b30100062501b20100080194010901b101ad04010300093f01a50100066f01a401000501d8018d0253b19b95e88dbd0481a09d9acfd3489ef387fb1cb9939710ccd101f7130d08030223000a018a010501860189020103001401010c0601073c01bf0100043c0101b90200061301b80100065601043f01018b02000643018a01001070010b1201b7040103000a6801051501b104010300040d01071301a70100061301a60402030008410101a30200060d01a20100050d019b0100060d019a0100040d010187020300041c0101860402040010010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block45 : CB (⟨[⟨3,4,false⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z2Block44 (.nil)) 34 362 0x6018501094a01ad0100060485011003e5010b01c7010801c001a401e10082050014018f010703b30199018403000502ff01cc01df03000b01ae010701840105b9020005080105b8040204000b01af01d90100060e0107039001d5040103000901b201fa01d103000501b2019c01d803002201b2010f2d019801d803000476010b01a201072c018f01de008205000e0187010bac01db0082060010018701080e0104fb0200080e01050801bd0401000005000501ab01c70202000501de01c60402000005000601940101da01c304000552019201d4008205002801011001c0010e7e01756d0200051201e001a900820500055001f7019f030004080102a201a704000414010c7e0103bb01a504000508019301a20300042c010948019601a103000448010a0a010a3c0101d70194040004080101fd01a100820600060a010a300102fe01a000820600060201030602a4019f008208000601010c1201060a010806010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block46 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],157,1⟩ : Box) :=
  MK (.nil) 19 505 0x73601f70100062301f6040203000644010840010b01cf01b50100060801b401000a048f0103d7020006048401d60100063b010718018501000418010704018001000610010567019b040103000a4f0102dd0200061101dc01000803b0010289020005039f01028804020000249bdea5bac7a5b36988c0d68383fb36a9a6ad99f30be4f0da870ec6e5fd039c9f0f87630800002d000d01b001ef040103000602f701139feaecc6989949a3f9a99d0182bdb39b5280bb1dc70b03011900090180011001ad011101a301d904010000048596d986a1b1bdc717b4d385c6c1fcff3ea497ecb3abad1b84a3b1a6cd0dd0e4b4990484c4f1029e8508d32f090a00000c9ad2caec93c3bf0af29f8d92ac9301cafff2eaff42c390d12385ab1fdb1b0b56000501a901093f01f086eab780f2eadb0adfea82bba1e69b2daac1a9b4e10586e5eab90392d58d05ffc103c31309010a2800061001113501df0100043501019bb6cea385a3d17fef828ed4d9438dccbfa936f98fdf05a4dd01f30b01081f000c0101054201cb0401030004250148a5ebc6c4d8af01e1da84ebe99707da87d4d88945eae2ab03a9f5b714f71b03082100061d010d2e01d30100061101d20100082e0101c10200061d01c00100061d01081b01071501c70100061501c6010008150104130101b7020005080101b6040200000306000000000c00 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block47 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z2Block45 (.cons z2Block46 (.nil))) 61 386 0xa01a90104e902000400045201e80402b702010600041e01b404040300040c010e03da0102bbb703000603ae01bbb604019de906000636019ddb02000a1d0108a90200052f0108a804049d05000518010494040404000406010702e9018f04018902010600040d018704030000019d0208000553019c040203000e01de016d01000a02ab011203c001096e01a802ac0300041c010e019301073001b901ab0300041a0104ad02a80400083001073601e0028c03000416011dfc02a00082060008570101a801a00400046d0103f902950400080c010c8202a70400061f01070191010e01820104aa029d008206001e01f90112028101052d01a301fb0082030613d0029a008200000f00050701061b0127fe04020400063d011a89020008560106ff020005080106fe040204000c4501070c01b30100062f01052b01970100040a01050d01ed010004190102cf020300050c01ce0402030004040104080102c10401000006000a0201030602004e01010e1c01080e010c080103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block48 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z2Block47 (.nil)) 29 657 0x2000b5501fb04028104000603a701fd040303000803c3010dc90406ed02010700042701e4040303000813010901000604b9010901000504b9010e05f90106e10200064a01073001e3041ea88f9db79bb919988b859ef332fdb8eb95099488b94692eb24d50d0308030122000605c501030100070c01a901000605f40105080197040103000f5601e501000656010b018401d9010004440102eb02000625010b04e80113038501b90100066701b801000802ba01091e010565010b019c01c90100060e010722019f01001802f601096c01ab040103000b02b30189010006750188010006019e010903e201d501000d03e2018701000602bd0186040203000608010a1e010b870405c502010700044801c3040303000c039901051e01cfa70401a7db0600061c01a7d304030400075e01e90100065e01e80401b5020100030601b404040d00040401051b01d501000a01b40104010006350104dc040300060701950100050801059402000615010702b501ff0100061901fe0100085c0102dd0200064b01dc0100064b0108018d0126a09ebec3b2b8fd5aacf1cfff96810cb98d80faa704cacdfd817cc2d334c1750b0822000415010f019a01970100061501960100061501070185018f0100060185018e0100062f010579019901000601b3010e52010701a501fb0100067a01fa01000c7a01399bd59af0b5be89698ff5fcdbb4ab599ac0fde39d1b9ef5fbeb0597f5e501c3db02f12709010a27000404010419010e01010513018d01000613018c01000a4f010285020005080102840200083c0101eb0200062b01ea0100042b01040201081201051501f104010300061501051301db0100061301da01000a130101b7020005080101b604020400040a01080d0103067904010500090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block49 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 20 804 0xa1601081801098f02000818010a03fe01051301d704010300064501000007ef040005080107ee040204000a01aa0105b9020005080105b802000b03e701d901000601a901d80401ef020100030601ec04040d000603a501018fa0d8b98bf8918503879088d7b3e0b7058087df9a9a9d019bc6efba810bba9711fb23000503e1011bd2d4b7f789daef23d4fed9d1e6b3639a8be8b5951f9eb1d307caeb03a70d01082100062d012cc699b4bdd0e9d101e3a3fda5e3a501c8fbc7e1ad16acc18707f0d501ab13010821000a01cd010d1d018f0100061d018e01001464010201000601ca010201000701ca01060185010a03f50115018901e9040103000b01ea01c90100047b0101ab0200062101aa01000a21010f1f019f0100061f019e01000a62010d6a019b01000643019a01000643010641011804c2010950019101000650010727018501000627018404020300060a010802af010a01a501054601a70100062501a60100072501800100041001071f019b040103000701fe01a30100062101a204020300060e010513019704010300085701018f0200056201018e020004610123f08cd1f2f9f502b3aeddac84850483c0eee3d717958593188dc915bb211e00042201019decc29191f6b502d7b7c4fad5db04e19e8ec7a10a93fb836db301ab130d0820001401ad016f0202000427016e0402000002aadaedad9fff0fc3d0ce84910a93d3d0dd078ff4ef04dac10fa52721000820012acd9ee6bfed58ffe4f6d101e98b9bc3039fe3bb02a913090119000727015efbf0dbe2f4d901de85a8f3b9f901cab5919e8502b4cab8d33dbeff36914f0920000b250101f3a3c49bebb506dda0a2c3d90298a2dddd10e8e969c5431b03081b000404011201b30108019d016704010000689d84a884810287bdfe8eb765c8c7e7039c9f0ea90b030108000001bc9aa4a5b9a6d10e9592a5bfb1bb0d968f82c0d36b85c9b2ab26ccf0af0da4d302a90d0b450004250174a0af88a2aae538f9ddcbe4c72becb5d087519dfbe10199f49704dac11f8313200005250111de8e9cafdab553b6df8feee30794ac97d98116ec9fb501a9a4eb5f9102f12f03010a23000a0801030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block50 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],79,2⟩ : Box) :=
  MK (.cons z2Block40 (.cons z2Block41 (.cons z2Block42 (.cons z2Block43 (.cons z2Block48 (.cons z2Block49 (.nil))))))) 28 526 0x2000b6d01db0402ef020106000503da01046d01086b011fb302000517011fb2040f0400064e010fd9020004170146cd0200051f0146cc0423a70500051f0123a6040404000a01a9010e8f02000547010e8e04078b05000518010787040404000a01840105a90402db020100030602d404030e00040e010a7001050f01bb01000602a001049d0200050801049c02000801d30173a0a5e6d2a99f078182d887eb49d0c4e127de9f0f87290b01081a000803a7016c98b7d3bc98db02869af3b7f3d17b96a5e5fd4dc8a6ef5ef48d4a85290b1e000559011301ae01c90100066b01c8040203000f019701b30100043e012380b9b7d2e98db91cbac3bf9bc6d715ebccb985db2d8bbf96b914cdc59b08eba70b010824000a028f010b5901cf0100066901047801094301810100060801800100045f0104020103062aa8e3bc95ca8921a6a8fbcae710cade878d05a7b1fb10e8e969c5290b0820000801cc010d1001ad04010300040101082701039b020008270102dd0200062b01dc0100042b01040401030600800400040101051501ed040103000a280102bb020005080102ba0200061301051501f50100061501f4040203000a5b010193020300040a01019204020400061a01786e0200040601756d0200040601746c0200062801061401736c02000514016c00820000050008120167670200040601726b00820400040601060401030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block51 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.nil) 18 492 0x41301000001c90400061701c80100074f01800100075901b90100063801b80100063801028095c3eeccbeff50c4a0c6a3cb07fbe3c6b904db81c903fda501c90d1d000801b401052101c30100062101c201000621010701a901b304010300083d0101a702030005019601a6040203000601bd01030606c2be8fdcd1f5db04ed95e9b7929d069dd5f2bb9f02c1e2b9c352f3ad3aab0d0b0824000c01ca0108a895d29ee1e08b019cfec2dbc9e302aceec593d503cfe4f2896ca28340b1018d09220007250105e2dfaff8f7beef698ae6f7c9d553f4de8dc520e891f90afaa507b51b03081f001402d00101830401000001e0fed4a3f4c0f1019a97f3da95e9018ee08ff58b2e8fb7f70490eb169f1b25000c0184012ed0d8bd9a8792cb01a0d5bea3dcc0a901eaa5a8e8e0bf5e8cc6e6f331b7e59f09d4dd02a9130d030a29000608012001c6017d01000549017c0100044901149dbbf3f980a5518bec89a3e701b2bac3a9a50182a39ebb65a9b736e3031e00067701041c011677017b01000507017a040203000a560175020200044401740402000005d3fdf282b2cf06a9cd92e88b07b69dd98508c1a7db5d8949211f00051f018a8187cfd5bd03d6a2bdb8c505a5c0f4e37994f302e7bd05e52701081c0004060106240110010112170103065704010500110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block52 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,1⟩ : Box) :=
  MK (.cons z2Block51 (.nil)) 26 763 0x81d0116ed020005370116ec040bbf0500051a010bb60404000006000a04ad0111d50408ff05000502d90108ea04030000060006690109bb020005080109ba020008049d01051101fb04010300071101f30100061101f201000801900106d90200061501d8010006019001076a01950100060d01940100040d0106f50200065d01f401000c018f010e0101056f01fb01000802e90101f4b6d181a7d9914285f8f1fce30aefa696e101c2fcc102bfe9630301081e000404010a66010601000601cd010692020008510105ff020300051001fe040203000c01f50105c702000802b201049d0200061f019c040203000901e4018001000a01ca0104c9020005080104c8040204000b04b401d1010006029001d001000a130102c702000601c401c601000d04b501ad01000601e001ac045903000523015604040300061001040c010c7c0113850409c702060004420109c204030400080183010793020005700107920414a1dfa7c581bf0296d5acb9918b01d8b4aedfaf06c7b3ebcf1fcac4d527b2a340b101f70d010a03012c00043801c904040300061a01042c010d3d01f50100073d0180030603000b2701e30401030006420102c1020300051601c001000c02f1010801800102b3040104000602b201050d01fd0401000001cf070006018201ce040203000c5d010bf0b68b9290ddb139cdb88f9e968709a9f3f2c68f078aa081d909d9bdef08dda508d343240005260107bf89a48b91a58b0584d3e6b19ecd0185c9d5aee923e0a2eb02e5cb08d3018f0d03010a2400040101062501155001bd0100065001bc01000601be010601930105e9b5b3c6bdefed03b3f4eebcefe304adcb95e8a903ab9bb99f01f7e1e91fdb39012200076401136e01b90100066e01b80100046e01288c9cbfe0edc7018cdea7e8dccf28b194d793128aedcb15afe52de77b1d000420011c909bd182fec31fbfdd81e3990bb9f0ece307f68bd903aaab01f70d0b081e000c08010419010c0101071501ab0100061501aa040200050d01061301019902000003060198044f02030d00050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block53 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.nil) 17 560 0x51901800100072601c70100061301c6040203000802b70101c10200061301c0040203000904ae01b30100065101b204020300060291011183d0b6b89189bd09f6a3dcc1b48902aa9ca7b3a702e1fbf2cd0180ad9301c8eb290d23000d01a20111019a018b010006019a018a0402000002dc9aeba6a0a9cd1587a7efe1f6f91ca9a7cef4f93c9785f4fd2dde9aff08ecf915d121290007240125cbe9beeae3c13ddce1aba3f92a8383d59104e1c6c902cebd02f12f1c000a710148fcc99888ec8b8d02b0c4e2928f8add038eb3e8d1c58d01c0d9e4fad135a4bcff20b3990a8713082800154f01830100064f01820100044f013ff5e7d4c9fae90298f1b69c8afd02dabce3928550e5bdd50ed3fb0ed9291e0006028e0106630114019d010501f4018101000508010180040204000e6401790401000001acb8c8ada8d6b50ad5c2ffecd3ad0c85acaf82ad2396f5d5ef04fae2b1038dd501f7130d030a2c000834010e9aee96b4ec84b31beb84fd90cded0ae7c7be84cf0aefd2bf9302f0b99901bcaf062200040a010a10010c0e010863011801ab015b0202000441015a040200002e94b9baffb9068ec99ac2a106c38784e713ccf0d503bdb50aeb2f2000041b01258fa3dcc5fb04b3ad89dfe34f9de6d3048eb3269b270301081900084c0101ebaa8b91aa99c515b1cfb5bed8f3528fa1ca8736d8bedb1ac1f504850d0108000001c0eea2a095e99b24dddefdc48d56e99ccba11094dcf31d908736f502a90d0b010a000003064800170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block54 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box) :=
  MK (.cons z2Block53 (.nil)) 21 532 0xe04dc017ecf043faf05000501e6013fa7020006028001084a010ba302000508010ba202001004da0108e504010400065c010858010a02a20106c7020005080106c602000415010601f40100000903000651010901000b510107cf020005080107ce0200083e0105a9020300051801a80100042d010704018001000a730105ef040104000a2b0104b5020005080104b402000801a5010c01920101bf02030005380107039401b9010006039401b8046103000519015c04040300062101056401878b040183cb060005038d010183c50300063c01085b010afb0414e5fdccb0fd8701849b82a3a1d102c8fa9fb4f302f6d9dccd04bac19503f7ed0c8f0908030100030605bd040330000413010701b40180010004110102f5020300051401f401000c029a01070e01db040103000a01d9010299020004330145c6ecbfaae184f10595d2cde493a302f5cce5cce50180e79ddd0ebbdd08d3018f0d0823000b4601df010006460167afdfeebbbdf9ed0897aadcb38dbefd1baf98b59491e71e8ef0d4eea504e3f99e9f54ceb91fdb02f12f010a2c000601010d4601cb010006460106440119b1acde9e81bdcf01f084d6dfdbf4e503c7d3e59b93e304ba84be8101b9c3eb0199f5630b03010a28000620010b4b01c504010300040c010c370106310110010108170101b7020300051201b604020300040a0100000200061401030601a1045302010003065004030e00050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block55 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 20 408 0x30601dc018b0600050801c701890300055101ce0188008201c90200000a00044401040202000901ff01c10100044401094601900100082a01194401ae010006440101c80187008206000701bb01c301000464010602010501b9018d018600820500107d010b01c601c201850082050004130101b90200061501b8010008039001052f01b30100062f01b2040203000b0e01a7010006570107018401a301000b0184019b0100060184019a040200000189020109000614011001010c43010802a801040e0106018601066e01018be59e90f693f74988a987b1c90fc38797a90abc978304c1cb02af270108000021000d4b01830402000901ec01018102030005380180040203000901a9010f40011249010a3d01018104010400153501790100050b0178040203000b3301107c01065f017f01000514017e01000834017b0100043401770100050b01760100040b0175010005150174040203000c3a017b01000514017a040203000633017704010000730600050701720402030004060103060200081b0171020103000e01010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block56 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 20 636 0xa068e011595040ad102010003060aca04030e000a018801052501c10401000005000c0401046a0108700104910200050801049002000b01d001b10100067401b001000a01bd0102cf0200054c0102ce041aeffa8fa1fe851590eccda2db4ff2edd4933efafba10194a7fb02fbd502f10d03010a03012800042101a704040300050801800100062e010b5e01db0100060d01da010005038901d50100065101d404020300065f010602cb010cc399b2c7d183ef78efea84c2f58f5abda09babad0396be87bf3f95eb0ac93d130d030a2400087f010f01eb01c301000601eb01c201000d02b801ab040103000601aa010bdcaae2ddc0a7892dbbbd969d8ce920a596a8eff901cae682d117b0f90e8f0d2000041e013289d597f48ef572b7c1dea2cf63d59ba1db08bbb191449379091a000602a8010f01b0018b0401000046b1b7e1c7bced01d2c1e5e8f6df05828df4f2af01e7dfaf9502dde4a9449305e51309010a00001bc9bfb4ecd9c71996c39c97a906e7b7bc9b03dbb8c727f501f70b010849000601010802b5010a0e011802bd010181020006400180040203000a1701770100050701760100063a010e01f301072c01910100082c0101890200060d01880100040d01018f020300050e018e040203000a01af010185040104000862017f020200042c017e0402000050e7f5e9c5a0a701a692a1e0a5cd06c4e0add1ff01dff59aeb0194fda301a4a9030127000728012fd58af6ae97ef04bdcdcdeebb910daeb6bf9a9d0798eaad9301b3ef8d58d50d030822000c3f011de2f0af9a8ebd02a592bedacff103fdfccfa8f1018388a2c15092fb25e91303082100040401061801041401081e010a1a010e12010a0601030602001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block57 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z2Block55 (.cons z2Block56 (.nil))) 37 633 0xc430105cd020005080105cc040204000d01cb01e10401f102010600042601f0040303000f04e9019101000836010b01fa01f301000614010d3001eb0100060e01072201cb01001022011126019f0100066b010c0684011345019b01000445011ce3aff6b2a3e954bde3bbe7df238dd6bbb10c85e8d108f9970ac901ab1d000a0193011003d4010a04e501040102000a3b01018502000613018401000b13019d01000613019c0402030008039001019902000603a40198040203000d049a018f0100043d012fd3f9eed9d3cf02c1cdb9cea5f705ccab86c68f02a0b0bfa974a7ab70b704a52000065f011203b6016f040100004ab2e9af95db02a5aedaf48b01e4eec48301cdfafb01d6f706a13d0d0b010a24000625016acfa4dc9aa69704d2e4a9d7f2cf01aa98a686e50cb5c4a10db2995903011e000b28010ea7add88dd6e91afed794d9a70dc99ae5ad0db6f3ed0780b50a872103081e000404011402a101690100052f01680402030008440106f401d604000502c101927e02000443010e029f0104c7020005080104c602000801980104180102ea01ad008206000c6b0106550103ec01a8008206000412010902a401b301000827010501f70193010006530192040203000f1201df040103000575018003060300071a01cb040200073101106d0102ab0401000001ed02090005018601ec04020300070a01cb020103000601b20101af0204cfe7f5fdbad58f01f0ca9590dc8b0189bc81adb36fb2c3f11ab4a152b904a5390b010a0301ad02032c001a1c01186c010a06010a1d0101917803000507018e7602000519018b7502000619010a17017c710200040701018974008205000a120108080106060103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block58 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 19 435 0x1001b4010d930406d502010700041001c9040303000c02ff01068f04038d02010700041a0187040303000a02af01051901dd01000802e3010802990102af0200061701ae040203000c2e0102a3020005080102a2020009028201f30100062901f201000a02820117029e01b70100062f01b601000601b301060a01186c010f01aa013f9bfdb8aaefe901a29991ebd3d10285eea6e09b01ebcee6ab47dbf72de73d0b08000015b4a5c1a8c0af29a8e8e9f2b30aaafdea8f03d5d1af03f99105eb1b0340000702c9011a018101095b01a50100064b01076b01950100061501940100071501800100051101c10100061101c0010008560101b30200064501b204020300062001071001ad01000a6101052501a101001c3201018102000508010180040204000a019d01790100061f010e0194010a11017704010300087101066d01710401000001d8c6c1c5828107e9efeeb99106c2f0f08f028290c701a7a33d1b0308000002bbbac7b684a9b307c6c79b94e9df2d95d8e6a513dbe78706b0a104950d4200041f01258abcf7a9c6db01bca1df8abde71d8eb6a0910ae0b9812f972f0301081d00080601030602001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block59 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨41,2,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 26 413 0x306786f00820600060a0106190109049101a1010006029201a001000c3d011302f1019101000c75010903e701f90100061d01f801000c039501096c01ef0100062b01ee040203000e3b010d1d01dd01000501c101b701000601a801b60402000005000b1401af040200092a010903c701a50402000716010d02f701a302010300060293010a200120019e0109019601bb019a00820500050d01055e01090186010b1b01fb01000645010d0184010701a701df0100056b01b90100060801b8040200060701a70100065c01a601000643010a028d01042601220101050701950100067901940100063a01056d01870100052101f10100062101f0010009018c01e7010009018c01d7010005018c01b30100065201b2010008018c010544019f040103001c01010a2c010283020005130102820200041301071901f70100061901f60402030006040108380101e30200062101e204020300070a01d90100092901cb0100052901ab0100062901aa040200052101030600000400070a01a30100040a01050d019b0401000001990200000306019804021000230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block60 : CB (⟨[⟨3,5,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z2Block59 (.nil)) 27 404 0x50a01aa01ae00820500053001b901b4008205000404010c7001098901bc040004080106fe01b800820600060201065e0102c00200043e011001af010b56018401a30300040801029601a800820600060a010a1c01068c01b6008206000414010a01ea01082e010806011520019501000620010804010c2d010501b1018701000639010702d901f10100063f01f001000a0386010f038401e7040200084501d701000c2b01072701b30100067401b201000f01e501ab01000c700105029301010100073d019f0100227401086e01028b0200051701028a04020400072901fd010004190101e90200067101e80100047101071e01df0100081001073c01ad0100086501052e019b040103002001c3010b2901f90100062901063701053501ef0100063501ee040203000d6a01db04010300065201095801d304010300091301c70100061301c60402030008630101a70200060d01a60100050d01a10100060d01a00100040d0101990203000518019804020300041001030602000e26010195040104001a01010a08010406010306000000000600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block61 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box) :=
  MK (.cons z2Block60 (.nil)) 65 338 0x2020cef0cf500820a001403a80105049801c002ba008205000a0390010f038a019c0299008203061bd602eb00820d00103b01072e0104d802da008206001002ab011202b3010a6d010c01970109930200050801099202000c370107df020005080107de020008110106850200050801068404020400066c0105870203000502cd0186040203000a370104d9020005080104d804020400083201082c01050a01ab040103000710019d01000610010901a0019101000614010c01960102e102000601f2013e01012401c6010e01b8011001da01086e010e01ca010c3101051a01019a01980400054f01ce028703000a4f01051b01e4028a008205000e6b010bdd02000508010bdc0402040004060106720105a104010400043601043c01029301db0082030603e301ff00820e001a01010c28010c0e01080801030602000c0a01080c0106040103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block62 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z2Block61 (.nil)) 27 610 0x6060107048201f10402fb0400067901f8040303000a04930125b30200053f0125b204028bb883f0fabe950181c0b5c48c9701a78891babb149dffa301f3852f03010803240004210112d9040404000c04a3010f9b0200051b010f9a0407d10500051b0107cd0404040006290105bd02030005038901bc0402e1040005028f0102de020008039a01051101ed01000902f101d10100062f01d001000a46010701ee010702ce01061b01096e01870100060801860100061701093901b50100061301b4040203000901ac01a301000601d801a201000903e301e10100064301e001000a01d2011203e5011103db01f301000601b6010701f301bf01000601f301be01000613010f03c8010f03d8019301000603d8010c03b2012bf30416830500051a0115f90200041a010b029601bd0100097101de04030300041701040401042c01083a010999020005080109980402040008019f0106f9020005080106f8040204000676010801c80107f502001002ca0105bb040104000701f701ab0100067c01aa0401df020100030601d504040d00040c010a4b010d018901c70100064501c601000645010b1601bb01000701c1018001000d01ab01c9040103000846010b4401a10100064401a001000868013ad981f4aeed9761eab6aaaebd47a7d6d5d108b0e7d71b9501d127010800001f00084901084b01051301b90100061301b801000a5f0102af0200061101ae0100084c01028b0203000526018a0100043b01040201030602000614010a18010a3701029502000c250101f7020300051001f604020300040801091201c904010300040a01080e010306018104010600090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block63 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 19 597 0x2000c03e6010bc90405e7020100030605e4040d000702e8010d04af01bb0100060801ba01000619010603bd01051901f30100061901f2040203000e01960102e10200061101e001000802d501029d0200050801029c02000840017f9eee8fefce8d9f0683dfd2a4c2c102d99ef2bedf2aeddfa501ccb909872f030821000f03c001cd01000601c601cc040203000602bc0101ad8ddbca99d09306cbbcd3ebb4b109d1d4d4c3c903a4b0eecb01b3db991fdb03ad0b09010a26000a65010c01d20106c4b5becaa99109bf89b6cc8109bbc0d0cb02a4a5bf0185a5018d1b000b02bb016dceb6ecb9df9303a2a094c9efe139f1b0cfcb1ed1a2974f8f3d0301081d000a1e011603af0109018b01b70100066101073e01a30100063e01a2045302030500053c018019e5cffdc6fca1d502e2b9a990f3eb01cddc9fc6d515c7cc910edee502f129010822000b5501db0100065501da01000d5501c70100060c01050e01d3040103000b3b01c104010300062d01072b01b3040103000801f0010b67018b01000667018a010008670105590183040100004bc7e68baad4cb03c8b3e4f6aff70eb9a6e6988d26e5fafde90eb9f1c914e1e506992f03010a2b00040401060c010a018d0112019f01018102000508010180040204000a60017b010005019a017a0402000001dbf9da9cabeaeb07a8f5eff3e2e70ea1b4f0b8db03e0a6a4d302e1dca1029e8501ab0108000027b49dc399fbb130a48cd1c7fd35d9e4fde70dcce8b717c1a318891b03084a000612010e20010402010e10010426011801010811015b02000003065a04020900070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block64 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],79,2⟩ : Box) :=
  MK (.cons z2Block57 (.cons z2Block58 (.cons z2Block62 (.cons z2Block63 (.nil))))) 31 443 0x8018d010702a201c9a30401a4e106000602a001a4d102000a02f10101e7dbd683a6fecb05a4fce4c887f13cf2bebcff26979fb72ea5bb3fd701d10d03010a23000408010e01ad010b8d0200050f010b8c0200070f01f70100060f01f6040203000413010ab702000508010ab602000449010e7601099702000858010854010d5801e101000802b001063e0108e9020005080108e802000c560107f5020005080107f4020004410109028a01bb040103000c01da010e01d801068502000c01ec0104c10203000501c301c001000f02a301f90401bf02010600041201bc040303000f029901b904610300051d015c0100061e010c1a010eed0407b90500051a0107b6040304000406010875010cbd0406a90201000306069e04030e000411010a550105e50200061501e401000c019e0105b10200060d01b00100040d0105f9020300053001f801000851010a1a01092401b90100061401063301061001059f0200061001092701f5010008270103ed0200062b01ec0100042b01040401030600800400082501048f040104000b1501ad010005080103ac0402040004080108120102b304010400040a01080e01030601a7040106000f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block65 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],79,1⟩ : Box) :=
  MK (.nil) 17 512 0x8c9e9a1b89fab0fc7d8d1c687099be8fdcb01f48afb61c32f06000006b4edca8c96a101aeb3c2c7d93598cce75b9ef573d1491303350009410104a4dab3de929f1ae3acc2f7b310d3dcd69905b6f09901d6f70aeb3d0b08000001c4d3acc69ba70ed8a2f28d04ecf69707e5d30aeb0d36000b6d0102b1f3d4fe80ddd307bb8289a8cd9b03c2d3cddec902d1aaafdb4a82c527b301d10b03010a00000190daeac7a1f5bd01e0acd7faf58766a8f5d5e535cceca509fcdb0aef3d0908000025959dbbc987e50385a0dba3f3019da8a6f74692eb66e901b70b010865000c1601083901104b017ae1a3a1edb8e102a7a5a7a9fd8305978e94f99b0290a289a55fb2fb04a5211f000464010402011618012002860165020200044001640402000035cdb09b9a9903f1ebc1c9d302f5e6deaf01a390ed029e8502a9132000041a012da8eddff4d101f4b0f381c16884d8f1779905e52103010818000801a4010ee19e89c98e8f1092edbdf1f30ca8b1f89d01cec4ad02cf9f04a5210d08000008d4b7a4ebd99504b4beb9e6c303bbd7f6a701c1e0e563cd01db0d0108000004deca98e2fba903c2c4bcfdff02e2c4def304acb7dd03bca302f11b0b0800000280d1e7a9adbf05cddad3b2e90ba893bba7710004200109d4dd0cbf05000b25014cd4e7dba0a70189a0dcd3a10886ed9b06da8f07b52f06000003061b001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block66 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],79,1⟩ : Box) :=
  MK (.cons z2Block65 (.nil)) 21 518 0x200040401041801082f0106a902000d019a0180000004d5020600051601d4040203001201c00104a70401040007770191010006018f01900401d302010600047d01c8040403001250017ff1e3bfd8e3f5659a8ec4ebd336fb9b808f23e0a2eb1390e302f1290b1d001901fb010502ff0183010008038d010c33011103d901fb01000603d901fa040203000a0380010c02d6010f01aa01ef040100004aaa99c3a7b6cb03f4dfd4b19de906baedeecdd70394b797951693dd29d16324000440010193e7cafbc49d3698beb5b92392b4d131a0a51fdb391303180007250136aa82cda190b102bbb9b8c5aded69f59be9e333a4f49106cc9507b5211d000a23010de18381eed9c706fef8e1cacf02dbcfbde53fc2d13c893d0301081b000801011901da01e1040103000f029801c30401c5ba97d5d0a503c782a7f0bd03958a8de901e486a7018dc5049513030803010003066104032800054f01939b8bdafab1ed8709cbcfca9591cefb0290f0c8c9d6e522cfa8e0f108aaa3b103bca306a3130d030a29000404010c5101029902000508010298040204000b5a01fb0100061001094a01f10100061001092c01db0100062c010a38011030010b5001a10100060e010742019704010300041701082e01082801019f02000611019e010008110101950203000512019404020300040a0100000200060c010306018b04010600050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block67 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 20 661 0x414010802bc010c059e0105b9040104000704f401d90100065201d80401ef04000501d50101ec040404000d2901b10100062901b001000a01a3010727019f01000427010a01e001029502000601b70194040203000d019401870401000040c1d6c496e7db2ab9aade9cad01a7c7f5d2e50189c6f7e90295c6a75c95630d250005220108e9cffd97ae874feda388ba910df9bebafd53fba4970ac39f1fdb3d03081e000801011301ac01f70100067801f601001101bd01d3046b02010003066904030b00081001051301950100062301050288018b0100050801028a0200063b0109018201ef0401000005000602010802c601113401ad0100061101ac0100093401a10100062301a00402030018029a0101a90200061101a80100081101019d0203000512019c0402000550010a01fa0101930401000001bce2d6abd2dfbd0582bf91d992e302d8deb9c68901cad6b3bd09d4dd09872f0927000541011401aa016f0202000427016e040200000b868c9ac5d2b718f3b0e7c6a91bb591d8bd01f585f5049bf90cef030108230007210184ed908aaea309d4d1988b9906c68fabc772efa702d2f503a7061a00064401029bf8c3d2fda9c103cad28bbeafb90197c180c7e951e7b8f326baf17b06000001c8c6eb9be1c59101e1d8d1cc9cbb26dba3fd9d01a0b48373f7750d3c000c01ba01041e011801b4010601980167040100001fd0e2def7d51ac39082b924c396ef71b3cf12cb63031b000471011196bfe6fdb91c95a2abd90ef9cc9111ee895f9102f1210318000a5601b4b6a69d9fccf131b5dbbff8e18d018bebd0e296d10196ddfbdfb5018c97b6972ac8d920d73909010a000002b89dadc1ba9daf15a9ffc3a0adef02beecc68add02b8fa86ed71b3cf02a92901084d0008060103060200170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block68 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],87,1⟩ : Box) :=
  MK (.nil) 21 693 0x200044301018fbb0300046e010c04010603920110d7020005080110d6040204000e01a4010cf102000501a8010cf00406bb02010700040e01b8040403000a03be010687040385020107000408018304030300085f01090498019b01000a03a0014ff0f1a18cb3a904a1eec4ceb4f502afb2cebba502e1d388cd01d1a78d769901d10322000705dc011701aa01f901000802d5010427010c01a001072d01e70100062d01e6040203000601be010306030604000b6b01d10100086b010501db01cd01000601b501cc01000501a401f2cffff38acd178081a1b2971ea3d594ef04c6fbd70584e507a51303081d000503fa01eddaebd9acd947a7d6d5d101c5edfba509f09d05e10916001302bb01055f01b5040103000f01da01ff0401a6ccb5b2dcc711aea3d386c36683f787974abdee8901e4b6e37a8502a90b03010a03010003067f04032c0005130180000003a90500061901a80100041101051301e90100061301e801000a260102d50200061301d401000a680102ab020005080102aa0200065501112c01c90100060e01071e01b9040103000870010827010b2301c30401030006110101b5020300051201b404020300040a010a370101a70200045e0124808fc087a1e319e8ca85b6f709e093b7cb0adbddad0cb2c10af5018d1d000601b3010e2801144b011439017901000439010ad586b9b8839930dc8dfdb98905a1e4b6f708cbaa914aed130d031b00055801100101044401710401000021f5ba89a29f01baf9f6cce7039ac8fcd113f7d68121aac520d702df0b2200054a0114a1e3eac6977bc0b3ec9903aa98cfa51ff3d536e33d030108000003061d00044e0101e6bca8a9aac9d706d2aee3e3a3c716f8d2a1a7d319fcfc85c30185a1cd02d5e3059f2f03010a00006d98a2f690f58103d3d1cf8c9fc902d091d292814beb8cc335ca9b4f8f01f71b084a00230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block69 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],61,3⟩ : Box) :=
  MK (.cons z2Block0 (.cons z2Block1 (.cons z2Block4 (.cons z2Block6 (.cons z2Block7 (.cons z2Block9 (.cons z2Block10 (.cons z2Block12 (.cons z2Block13 (.cons z2Block17 (.cons z2Block18 (.cons z2Block19 (.cons z2Block29 (.cons z2Block31 (.cons z2Block39 (.cons z2Block50 (.cons z2Block52 (.cons z2Block54 (.cons z2Block64 (.cons z2Block66 (.cons z2Block67 (.cons z2Block68 (.nil))))))))))))))))))))))) 38 627 0xe04900112e70200051f0112e60409bd0500051f0109b302000801a90105048b01bd0100063101bc0401a3020106000506c4010a01a70157040103001004800102c3df03000603da01c3de040b8de196add4b515a4e188b9d31898d888ed2be3a4af4692eb3fd7130d080322000503bd01a1ef040404001004d20117df040bf30500051d010bef02000a01ae0106a50200051f0106a40403990201070004380192040403000a01910101fb0203000501e001fa01000701e0017d04040300080f015101000601e0010c05cd010435010a01cc013cc302000502a6013cc2041ea505000536011ea1040404000c02c20113a70401000006000804010306008004000a1c011da9040ed50500051c010ed402001052010b810405c5050005510105c0040304000c019d0104e70401909bc9cfe5f1149ed889c1a332decad4f548bdd6f319ad8b1ddf390308032200041b0102b302000a0181010701a401e5047f030005660172040303000823014f0100082c011a26016704010300061d015f040103001401010e5b0109eb0404f70500051d0104f504030400083b01029b020300041a01029a040195020107000418018d040403000a0188010b028601e701d603001220010b01d601f501b103000a18010c0180017d71008204000b7c01ac01af0300041e010e48010801d80101c3019e0400045e0102b801b5008206001202ac011001b6010c50010830011201800108120102c8019b00820600144301104801092b01b301810300080f01051b01aa7f0200041b010a1d010a6101019e7c03000830010c14011032010a4e01776e008204000a2a010c2e010818010a1401080c010812010608010a060103060200330101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block70 : CB (⟨[⟨3,3,true⟩,⟨11,2,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 18 404 0x30606e101e30082080004180105f301df008206000c03b5010632010701c201c401b5008205000d03ce018701b6030004080102b701b2040008200108019401049a01b300820600060e0105a901b104000a5001029001a604000c50010b5401fa01900300050801d5018f0300051801e8018d008205000b019b01ba010006160101e1018c00820600091e01d9018a0082030607000c01e9010406010720019701001f20019301000620010c73010d01c3018d010008019f010525018b01000625018a01000640010b78018304010300091b01810100061b018001000a019c010901a6019101000601a6019001000601b3010448010a56010c94e2a9d6e3acf101ccaa82dee78f8701f6e586cba3832fc3a6b6e72295a38b12deeb3b0b03010a28000408010914018b01000824010b1001870401030008010105380181040103001145010e5001062601083e0101890200060d01880100040d01018502000508010184040300050c010626017f0100050b017e0100040b017d0202000411017c040203000601010e080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block71 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 19 718 0x612010801c00106cb02000803ec010a03e80105e7020005080105e6040204000c05ae0104b7020005080104b60402040009018001990100063101980401d302010600041f01cc040403000a0385010b01a801f901000601a801f8040203000818010d1a01ef01000e44010b1201e701000412010d02ba01d90100061801070a01bd040103000702a201a101000602a2010a028c0127c687b4b98ab9ff2ad9a8a2c6c0e50398af9fd897049af0bef703b2f5ff02c0c702a9210825000f01ab019701000601ab0196040200005f8d86f988d19f0ae4b9c3eac5f51bfcc4bdb3ad0feef38da525f7bed511eedb04930908000045d99ffca2ec8904e2989b9aeb8105aee2a1a4b902f293fca362bed30f9b01f70b034d000a028e0116b8ffaf8ac09de301d48cebb684defd159a90ccdbdd108ae5c9851cf7eff10eb0c30cb90b0826000a0a011803c3010565018b01000652018a040203000a039c017f01000507017e040203000618010628010914019d0401030005270180010006230105130193040103000801c901019102000613019004020300085d01018902000501c1010188040200005190dee195ecb10292c286c3eb9701abb8b4d49960b1e3832782df0f9b130d08000002bdf3dcaab3f1e505dccae39ce5fd0a9ec0c8e0f10dbaeb87f705b1c9d10187bf3b0b09010a4e0008490124dce3c99ae08172d3ccdb98990cef85fb9906b2f5b10299d102a9131c00046d01019cf59295f2a5ed028cbbd59c999502b6a3f0f1996afaf9c51b81f32de763090800002300080a01060801041601100192016b0202000424016a0402000001dba0fca588bf01c4a18bf2d11ce3a3a94caabf0299d17b0d1e0008210143b8ebbdf3b101c9f0f9a5db06eca5a6d50285bac90ac92f03190008270130ebcddbfbd6d703c9dd91cddef10bb4a7d9dedd02ceebf4e11dad8d1e95290108000023000a0a01080401030602001401010609016502010300050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block72 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],85,2⟩ : Box) :=
  MK (.cons z2Block70 (.cons z2Block71 (.nil))) 21 361 0x10380109990200050801099802000a01de01058d0200052501058c0402cb02010700041b01c604040300062c010a019c01028f0200050801028e02000411010501d301e50100062301e401000623010a21010b2501af0100062501ae01000a019d010e01e10111780119d1bacb8a9fff01a3dcaab0a2df0495d2fceed102d99ef2d102a596f702fa9b02a91b03010a2600040401126f01052b019f0202000601ed01062b010b01db018f0100093c0180010006260101ab0200061301aa0402030008230101a7020300051001a6010006390109019f019b04010300042201082701145e017d01000507017c04020300163d01770100053f01760100043f017ad6df968fe174d1e1ed8d01a9b18e8101e4ffbd01eea704931301081c00180194016f020200055e01040202000e0101071c019e7c020004070101987a00820500101d0101857503000a2a011008010406010a10016e6a00820400080a010e040103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block73 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 20 510 0x6080107018601a3de0451f70500051d0151ef040404000835010ad902000568010ad80405b3020100030605ac04040e0006018f0108019101070e01d9040103000a04cd010297040100002ad191eef1dadf8303d38794adc78c8301ce8ccf84a0ed06a7d1d8b10598b78f018f0d0b082b00072401df0100060d01de0100052401d70100061701d6040203000d02d301cb0100060d01ca0100040d0101d102000602c601d00402000005000e01c1010e01830169c5e995d28691029dd0ff89d79104c2f8bbbb039dc4cd01ca9b049f210d1e000d01e6011e02ac010d6601b501000612010b5401a101000916018001000b2001c50100082001071001bf0100061001091e01b104010300060801106001056901890401000002e6bac99bd9d2f903a2a6a5dc97dd02bce8df9c9501baf3b1c93cab8713b93b1b032700086e0112eeefd2a6b3c36ecdf7e5a8a12cece4b31ebcb915d53b0918000601ad011401bf01018302000501c8010182040204000835013d91a0d7bfd4eb0184d0e9cf97910184e0d9ceb72fe8e4ff199fd127f501f90b09010a23000404010a71010c6b010a11017f040103000e4401790401000001a69ca2f9f79d8f0294ecbff88a9908b1ead58bf910aed3f29504ba86ef01a09501ab01082a00061601080601080c01042001030602001001010811015b02000003065a04020900070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block74 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨41,2,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 28 436 0x306018073008207000a01dd010ef7bbf283fbf8d320f1e6b9da8a8d3cb6e0af9cf708e6e4a18343b5870184a17b092200073d0101df02000601c201de01000801c20122aabe8cd997cfc901a2e18ed8d1bbeb018990b78f88db0ec5a5fac9018fcfeb01b9bb03010826000b3f01c10100097701a9020ff6c9fadeacf3f920b48cd086f0df08b59f9a90fb02bbc08ab946f0d11aa339090803022600080101075f01b101a20300245f010614010601b601051101d704010300071101bd010006018801bc010009029a01ab0100040c0107019101ac01000430011c0101083b010701ba01ff01a00082030602db0900060d01da0100050d01c50100060d01c40100057a01a30100066d01a2010006260105610195010005018501ff0100060d01fe010005018501cd0100067801cc010006018501061001056601b304010300080184012201820102c90200060d01c80100050d01b50100060d01b40100040d010297020300050a01960402030006590102890401000001f50800060d01f40100040d0101c70200061101c6010008110101af020005080101ae04020400042601030602001c010106080103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block75 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],97,2⟩ : Box) :=
  MK (.cons z2Block74 (.nil)) 30 601 0x8039401055f01cd0402b30400065f01a6040303000804e60119df040cf90500052e010cef040304000c02ec010dbf040104001003e00108eb0404b902010700041101b504030300061b0104ad0200051f0104ac040299020107000504b501040402000b4301e10100060f01e00100074b01cb0100061301ca04020300095801bf0100062901be01000b5801ab01000410010b028a01fd0100051701930100062f01920100095d01f9040103000f6e01d5040103000901a101a501000604e901a4040203000901b601930100092c01eb0100061101ea04020300071b01b90100061b01b8010009048d01e7010008230102c702000603f201c601000825010973019d0401030008130101e302000603ec01e201000c0484010502da018b01000802da01147a010f6c0181029e030004220121920393008206000a0182010b01d801e4028b03000414011efb0389008206000701c401a401ee030004520119b802fd00820600060c010c029c011070010e6e010e4c010752018c01f403000412010a140109fb02930400085001080e010c02c8010e02c001124a010802a00109b001c6040004080107bc01c3040006100107019f019601a8008205000a700106c201c0008206001001de01060201090e01d10401030006018701050801b704010300056a01a9019f0082030601a8019e00820d001c0101100401050d01b90100051701a90100061701a80100041701050d018b04010000028107000508010280040300060701c10100061101c00100061101030601ab040005080101aa040204000422011a0101080c010608010a060103060200090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block76 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.nil) 18 508 0x3060200051701f704010300052a01800100072601e10100061301e001000a330101d90200061301d80402030009038f01c70100060d01c60100040d0101a10200061d01a001000a1d01151b010653010b65019701000665019601000a65010555018d040100006e99a9afdaa5ad07ccbee3fbadab0bb4a7d9dedd1992cbf19505849abf40ff3b0b260007018b010a02aa011002ba010715018b01000615018a04020300065a010501d00183020200044d0101820402000006ddffd1fcb6cf23e0c7c8d39101839adcabbb42ddc4c72584f901b7a702f125000602be01049b91828a9da122b4eaac9d8d1df0c8d7a70baaa7ad24bbf54c93211c000a4f0102f18ba8b29dc6d911cefcefd8f0b30dde9df590951edaaabf01c8eb01f7131f00044b010283cbefacc0bcef02ab979886d6d9058df2f0dfb50bfca7d2bd04f8b4bb02979b3b030824000829015194a89a8f86a108badeea9aef0d000501c90102eaafbf51cb03c32f01080000030e000901c20101aeb6e2ff85a3f104ce99b2bdcfd7209ff5e2b7b320a9d9f3f71094dcf303ad0600002300040201080601060c010c32012e0101044b015f0401000002dca5e0adcfaf910bc4ed99aac6ab03b7e8c88dbb01e7cbc3cb2cb3e901e3df01d10b03010a00000baffab59edf850ebefae2a2f908a1edfcf503b4b7c505ff0b06000003064b00190101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block77 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box) :=
  MK (.cons z2Block76 (.nil)) 21 530 0x80e010417010a770119d5040cf9020600073d010416010c0286010ce9040104000e23011101000904a10108eb020005080108ea02001001bf010abb02000c01bf0106c9020005080106c80200060198010901ac01db0401ef02010600041501ed040303000b03e101cf01000601e301ce0432d2c8bca8fd06b29887cebf069ec0c18526c5e98b32c3a325e96303081f000503e10167040403000808010855013ceb041ec302010003061eb504030e000a1201051501c7040103000a1501049d0200050801049c040204000512018003060300071201f101000c02a701055e01b301000802950102d10200063801d0010004380144a5bbb089d7e5f15ac2a6d8da9cb97b929896c5eb26efad89c50e85eea30e80fd0ac91b082500062e0102810200050d0102800200040d0101f70200062b01f60100066b01160197010701d301e70100064001e601000440014cb6d4d68fb6e4b90383bad8ee8885eb02d1fbd0ef92f52abaf4e18f04d3e5c505caf508e17909010a290006410105019301ef0100060801ee04020006018b01e4cae5d9849b81018cb8e8cdfdb701c6f795edf30199b4dcf90386eeb30285892f030823000a0601061801081c01111801df01000c18010b1201d701000c1201051501cb04010300040d0106350101b3020000030601b20401bdd0f4b798cd1396c896ebbd5dbd8a9e95019c8186fd268aeb44eb0603010003065904042f00050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block78 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],83,1⟩ : Box) :=
  MK (.nil) 18 510 0x51601800100062301051301a301000658010502d8010601c101029602000f6c01f9010004350101c10200064f01c0040203001628010f5901b101000c37010c3b01075501b30100065501b2040200054d01092201a5040103000a06010e028a01070e01ad0100080e01051501a1040103000a5f01019702000566010196020004650102f1a3b8cdb4c5c90dd2dce9bedbdd02fbddb2d6fd65c8c7e706e6a502a91e000701840101f09ca8bac8dba309a9a8b6c4b5f301a6d3a1c1e30180bf8d9f52b1d351cb01db090823001201870171020200042801700402000005febd96ceb895409fed86ed8548c1c9f8ed01f3d9f3a328b1d117b1492123000747010284a2aaafafb12eaa8bcaa94eeab7f55fdeeb0191cf01f70d0903010a1d000624013ba6a5b4e3c39f23b6d2ee9fb55cb6d3aeef3bf3988320aae101ab031c000658010a01c6010c01b40169040100002fc2ab87eab50491d2a488fd04bee4b08709a2cedf018e817506000025db88fad88702b48e9895fb11c09189950693c2f101c8eb04953901083e0008720102fa90a3d7fbe12882ec9fc8c90383e2f9eb01f9d5a164f904952f03080000038bd3d5c6c1aea309d39b87fbaceb16db89eab8d5069cbda9d303fac8c502b9cb0cbf5908000001aea5c0b9c685db2b80f1f7ee8303e2a9a5a35297b109f51303010862000a0c0103060200130101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block79 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩],73,2⟩ : Box) :=
  MK (.cons z2Block72 (.cons z2Block73 (.cons z2Block75 (.cons z2Block77 (.cons z2Block78 (.nil)))))) 25 766 0xa01010e51012ff50417fb050005510117fa02000835010704f3019f04018ff7d6a6c98d0fb9d7aee7a707ecc7d1f501ac96fb64f907b513010803012100044101cf040303000f039101850401830400054f0101820403000006000802d9010bab04010400050701bb010006058f01ba01000e01ad0106950203000503ee019401000804b601048102000604a50180040281020106000440010503a2015e878ac9f2beaf8f01b8a1908cafb5b1019ad7b4ca879305f888e69903d5d1af04809701f721082700066201073b01dd0100063b01dc0100043b0163a4cb96e1f4aac9028685cbb5a8eeed02eeaea79ccb8d0196aca684991eeefc850de1b30c8f1b270007570102cb020300051a01ca01000a04b3010f5401ad0100043c0161f7beb4fbecefb9029fd7e9d6e892bd03bfa0b09b96c10581b29bf0ff0485aad0e301d7cb9f0cbf27082a000d1801bb0100061801113d01a104010300053501aabd92cbb78d8f05998a9d85b59b06eff1d6e0a703ffe9c14cdf290d0b081e000404010816010b12019501000812010901f3018101000d03c801db01000603c801da0401b5cbcd88acd10bcbd196a8fd5480d5e0d152cd9de71eddb902a90d0108032100042f016d04040300060f015301000516015201000438010a01c50162810200052101628004318505000501a7013180040404000c01df0108cf0203000501be01ce0100083b010437010c6d0106b9040104000c01db0107bd020008230105a1020300051201a0040203000e01d80105e502000c01d80104af020300057a01ae040203000d01d501f10401bf020206000a01b0010501d501b704610300051e015b0100043901081d0109ff020005510109fe0405810500061a01ff0404000005000a550108ed0404b902010700041401b6040303000a1401072901c904010300061901095701f10100060801f0040200055f01080e01040100054201091201b501000712018003060300071201d10100081201081001038102000a1001040801029d04010400040d0106110101a1020000030601a004020b00150101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block80 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 19 495 0x802d6010c700108e50200085e0104fd02000501da0104fc0402cb02010700044301be01000801ed017ceedfcbf5ccadad01b29ed0a9bbcdc165bb9c9a9bcf01e1aeb5b7a306ccc0a49114ccbfa906f89d11af3b010a2d000d5601ed01000612010b4401d501000801ae01018dc9ff9dbd83e6f70583eda4d9bea5a502af9af38df6ff01e4a0c0e6cf279aa6d71b84817b0d0800002a00081401091001db01000f7a01c50401030006019101095801b501000c5801029d0203000533019c040203000b01ad01ef0100065501ee047f02010003067704040b00040e01044b010b2001c70100082001071001b7010006100108019101029304010400063c01072501bf0100062501be0100075801800100092301bf0100062301053301b10100063301b00100063301090e01b90100080e01051501ab040103000a150101a1020005080101a0040300054d01160101042501750401000003d2afdae7edf15dd4c3b1a901a390bc955eac8d0184c701f70301082100040e010875016f020200043a016e0402000061fef2aa970296f69fef04dd8fdd02d5c702f11b06000009facee9aa88990cb0aef5d7e504bee9c6bb01c3e9a908d30935000704010306020004290110c6d3f5d8ebf7977acef2e3e7dae95fbafb86df9f5acfd1b0f9519dfbe10abde527b301082500170101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block81 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],93,1⟩ : Box) :=
  MK (.nil) 16 562 0x6cc09885c8e5869f0197dcc2bff6bb9f0ccbf7a2c6a90199d3c1fb49dfa527b37b0122000501b80106fce6eaf4cee48d51cec5abd1a7a53d8bd18cb9ef0984b7f7974a8cdb03c30d030822001550018b01000650018a010004500101f2f7d89ce288ef1aff89e6e09db767809bffc58935b0a7b0ff08afb9fb0880d503ad0b03010a27001278010b03ab0183020200042b0101820402000003d5fc9f9487f5f90380c091b58ee73dc2d59e8d0197a4c6af499d9912f34325000c2e0143cfa1f2be94dd01de83b198a29701b1bed4cdab02b5e5c3c503bca1fb02daf305e10323000779012002ef0104530179040100000fa7fed39a938101dea293ff80eb0fbab7e1c1c312e2e7d9dd2beac5ad19abe701c8eb049539090a00000bb4b6eba1a68f44e5b0b0c18b02e8dfdaf3ed17f1c7df24bbf576990ac90d084f0008290104a0a6cfd0d3e909dbbc83f4cf06a0f7f39f0f80e9b911a38f51cb068b1d000601cf010801d1010594bde5eadfffa9268d99bc9b8eb36fa29ab9fef90de0cbf1b903f0c3b90484db0495290d2500044d01048e92eda9d2fda53abafdf6b3f1bd79fceeb2bbaf01a58a91c946d0a515bb1f00054e010288b0fab7f9f7d106e3dbe0cecec705f5c8859d8b12acffd0dd06d1fea703b1b105e50b09010a270008250142b1d08ae6a7f50984ed8cbda708a9c1fdaf0297e5972ec702a90301081d000a32010191f5939fbc84a760bae0c4f7857b81aae0c370ecb19d48fdcf42f904952709010a0000030603062800210101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block82 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],93,1⟩ : Box) :=
  MK (.cons z2Block81 (.nil)) 21 477 0x40c010502950181ef02000603c20181ee0402a3e9d585c88cdb1eafd8d6808901b3edfbeef30286c3f7a3139ae9c10383ef02f11b0803280004180140f7040404000a0395010ac10405a105000502ad0105a00403040006750100000200050d01d90401000004a5070005080104a402000a02a90125eedfa0ec9fcd1ffefce4ebd103c3a598950197afb10181a502df0d01081e00066d01155701db0100060d01da0100050d01ff010006018701fe040203000a4501148294d9c29cc70ae5c9efecd70496c7d6870498acbf01c8eb290d01081d00160101054201bd01000d01e101efdca2bbe8d0af01d8f7d99ad79f56ef80efd518da8beb43bb9374a308e121082000040101092c01a10100064a01a00100081501055b01f50100065b01f4040203000a7a01054901a9040195020106000450019404030300041101046c01074a01c10100060801c0010006130104110103a3020005080103a202000a240102e5020005080102e40200041101053301fb0100063301fa01000d4601f10100084601073601e1010007360180010004110101e30200061301e20100061301053f01cf0100063f01ce040203000b0e01e901000d0e01db0100080e01051501c704010300040d0106110101b9020000030601b804020b00050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block83 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],107,1⟩ : Box) :=
  MK (.nil) 19 480 0x815010901000601970109fa040204000a5f0108a3020005080108a202000a3c0105dd020005290105dc0402ef02010700040c01ee0100066d01051301f10401030008130102cf0200063101ce0100043101091201a504010300064001040e01051101bf0401030006110102990200050801029802000601ff01073101fb0100063101fa047f02010003067d04040b00050c018001000a4c010f5c01ad0100065c01ac0100045c0101e0baca98c7fcc907e7c68894e2ff29e8e7d2d72ec9a7c954ad05e50b01081f00125d010a6301155d01a10100065d01a00100055d01b196c6a6ed91e506a28bb5bcb2fb0486fce0d5dd0181d29b9107bbbf02e91e00071201040201070a010701b4011477010513019d01000613019c0402030008540101930200055f0101920200045e011192ed9ae6e1950184d8acadddc360abe4e7f923acf5b9319cd10ac93d1309010a00000cd2aac6b9dcb103868dd0eeab01e99baca502ebf7af7e9f3d09013e00157a0171020200042101700402000027cb9cb487db79b4aac8e901919ea6fb01a2febf38d963061d000621010ee7a5f4bca759e484baf701c9ced6af01a8b1f325bd018f09011a0007220104c1a6b18aee87069fc3fab38f08f0fccaf901d7e9ed1e953d290308000003062000110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block84 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 18 451 0x2000833010de902000535010de80406f7020100030606f404040e00040e010801a30107049b01a301000c7d0102ef020300050e01ee040203000a3b0102a502000a03d80101e30200063501e20100063501093701d104010300070e01db0100040e01095a01cb010005018501c90100063d01c8040203000f1201bb01000612010b5401a501000902ec01800100072301cd0100062301cc040203000602d301072b01c501000602c30105029f01b7010006029f01b6010006029f011174018d010004740101bbdcc7f8b59ee31489d4a6c9b59f399597b785ad14d7ddae9709fdcf9d09a0eb039b09240007290158a1dfaa9bc58302f6bcb2d0d2a10bb9e7ddb9fb05d6bfdfc1038491b701d689130308000025001a01e2010501930185040100007893df98a8c7c701fe89efabddd557b09a84b511dc8bd90cbed9159d018f23000a520108a0cfe99f8fd50f95adcdcecf2dc0c6cb833ebde4970aed8910933927081e00062e012894c68396adee9530ceabb2f0959101b1f7dff591913b98add88b03e8998907d2ad02df0b03010a00002a0010300101830200050801018204020400040a010a1f017b040103000818011214010306030604001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block85 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box) :=
  MK (.nil) 19 607 0x413010834010503c801a7010005080104a6040204000702b50191020200051201900401d302010600042701c8040403000614010a018d01028302000640010502a101fb0100061b01fa0100061b010d01c801f501000601c801f4010011028601e1040103000f01f401c30401d194cb92cead03dfb0c0b7ff0280909db505a6928f0c9eb311fb130108030100030661040328000716018001000b2001fb0100082001071001f1040103000d5901db01000626011424010b7301a101000633010a31010b2d01a30100062d01a20100062d010940019704010300040401082a010702ac019f01000611019e01000811010195020300051201940402000005000c02dc01018b04010000098af497f9faa30e9eefd7969307c6b0fac703d3869504e99f03ad210005630106cee787f5d0c715a5c089d29f23e4bfbbc319ab97f118cab712a1031c000a430104c59ea7fc9bb719f796a2c781229eb4f2c30683a5ab02eaf502b50d011d00044701cacba8e097d5039888bfa8a1028192cdad1aaf8332f7391b18000a4c0102c48585abd3898b07818e91a1afa905dea3efd3e50bd8a7ddf70f86d109f521200004720101f6c2a6fcbaf4c50191a6ddfecddf058a83edd9038c91e501c3db018d131e000a250148bde1d6d7d8a734fafd969cab0ace8c82a502e8ada93b9b01ab0b010800001f00085601018284ecf3a4a7c901ca9581f5c7bd01cdae8cbfb946eec8c724cadf08d31b0308000013cbd98cf3cb8565a3a7c0f9c70282f8d4b2f708bda9ad0fc68d25bd391b03010a44000406010e0c01042001030602001001010811016502000003066404020900070101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block86 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨83,1,false⟩],85,1⟩ : Box) :=
  MK (.nil) 19 428 0x413010c01ee0107db020005080107da040204000a4a0104cd0402b302010700041201a60100060181010b1001f101000f1001c70100061001093501df0100040e01096a010501910108430102b10200064501b001000a01a501074301930100084301095801e7047f020105000501d801030100071901800100072301bb0100062301ba01000a7301051301ab01000a7301028b0200050801028a0200063d01061201074c01b904010300083c011001bb01074601bb0100061301ba0100061301053301ad0100063301ac040200052b01090e01b50100080e01051501a7040103000a6b01019d0200056e01019c04020400120101042701730401000008efe7caa2c0c11ee783c88ba514a0da98e904e98ff903f0e703a720000972011ff7dcf8c48901ecbcb7f4ed01bf97a8c9798bcd7b0316000f78016d0202000445016c040200000fd19edacfeaa70ccb87e8acf903dbe1aed5028ba88d0292a502a91b030800000ccae0c2d99daf039db2fcdcfb01b7a292af01bedbdd0985530b0108410008230105d9d499eb93ef11e5fab1b8d706eee29f8103e09ebf0bd2b51b06000003061f001b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block87 : CB (⟨[⟨3,6,false⟩,⟨11,1,true⟩,⟨13,1,true⟩,⟨19,1,true⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],101,2⟩ : Box) :=
  MK (.nil) 34 393 0x306019f0180008203060a00061d010c02950102f30200061101f201000902dd01a901000601dd01a804020300073101f10211b7839eee8cddb92a8c91beba99f51c8a95f2afa304f9c8becd24ffe134c101d109080301ef020300002c000502ae01dc01000e1601077b018301be03002602a6010701b801df01be00820500043501078d0200050d01078c0200040d01068702030005028c01860100040d0104df020300050a01de010009028c01a501000616010512010502c401051101c10401030007018001890100066f018801000d028901d9010040029b01087401061b010a01d10102e10200061101e00100081101029d0200060189019c040203000801970101e801bc0400040e0107018f01fa01bb008205002601af01085b0106a7020004170105bd020005210105bc04020400060a0104af0200040a01050d01062801b70100061501b60100040d0102b5020005080102b404020400060e01051201ff01000a120106460101d30401000006000602010306020034010106040103060200050101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block88 : CB (⟨[⟨3,4,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],89,2⟩ : Box) :=
  MK (.cons z2Block87 (.nil)) 22 555 0xa028b010a04bd013c970200053c013c960401a7b3c697d59bb133b0d2b3f4f528f1af81a72283d7a502d1a50b97390b03010a2400054d011e8b0404040008038b0113a30203000501c601a2040203000803ea011d9f0200053c011d9e0401bfb092d5dda8ef7aa0dabbf8e311afbed0fb01f38e8504cb9105e5090121000657010ecf02000c1f010b8102000557010b800405040006028d0105c0040404000408010c01e30198e1fbe7a9d915c3a5f2e1a520ffe6a3ff158aa1b339b2a901a5cd01ab2108032000041e0102b302000c01d50101e50203000501d201e4047f03000501b70172040403000a3701042301062d0113f502000a74010ac502000508010ac40200084f010416010c590107bb0401040006350100000ee104000508010ee0020008110108f30203000502d701f20402030006230105f5020005080105f4040204000512018001000902e201cd040103000e2c0104e7040104000d018c01890401c502010600041201c4040303000e01d20101bd040104000c140111980bbb0082060010019c0106c3049b040004080105fa03fb04000c600115d904ef040004080113ce04dd04000c5a011001e6010c2e010e46010e340102cd028104000412010a1401088902f404000e5e010e6401106a010a1c01053201e201d5030004080102ba01c80400041001081a0108a701f3040004080107ae01f0008206000c2c01029201bb04000614010a220106b601ec008206000c1401060a01080601030602000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block89 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],83,2⟩ : Box) :=
  MK (.cons z2Block84 (.cons z2Block85 (.cons z2Block86 (.cons z2Block88 (.nil))))) 28 406 0x1202bd0109bf0401a1e8e8dbbfab018390acf8a102a4c4b69d01b1dca302d9cf0791510108032200041f0104df040304000a0181010299020300056601980401950201060005048a0104040200081c0105db02a100820600041a0104fd029b04000a22010d03c2018501d20300054801e601c603000814010803880108fe01d50400061001071c01be01b90300041c011002c201052201aa01a70300040801028801a404000b3001e601990300080c0102f901a004000802c0010c02ff016a680082040009029c01cf01000f3a019301890300053a0192018803000e3a011101c401c9040103000c01f0010190018704000501b4018f018700820500140182010d4001b901000640010c01f10101b30200060d01b20100040d0101a9020300051801a8040203000a6c010b1201a304010300061a010934019b040100000189020100000b000c019d010c58010a5001071e01d5018c030004080101bd018b00820600080801093001a501820300062f010c2b011029010a1101018c76008205000a20010602010a14010a0401030602001f0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block90 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨79,1,false⟩],89,1⟩ : Box) :=
  MK (.nil) 17 470 0x30602000653010902840183040103000801ea01051301ed01000a1f0102bd020005080102bc0200063101051001e10100061001096601d10100074301800100053f01d30100061301d201000a200101c10200060d01c00100040d0101db0200061f01da0100061f01072301cb0401030006110101bb020300051201ba0402000005000c5f0101ad040100000299bff9ffeeccef07b8ccb4a0bd0592c1f3b301d7cb9f01d8d103c3290308000001b6e286eac4e0cf02a6e6a7d184f37c91c9c56bbfdb32f727094100066101081201060c010a028101030602001602a8017d01000507017c0402000544011f8cddf2bc91dadb4983c4c5e49ba91fbcd2d5af0489abc703d1fb018f0d1e000665010601b2011401db0175020200044501740402000038e494b39ec103ff91f3adcf07a5f3a2db0f95f7f91ebcb904951f000560013080e28bb6b901f4ff9ff6fb018ab5ea8101d7cb9f02a6b3028b031b000a41014180d2cef6c927e09aead337cab2ff20e19b19a702a92f170004200102cdb6ef84c283c954f4bdf2819b0cfbbeeea301daeca566a301f72701081e00041201103b01030670ddab98adc8eebd01f680eff7afc48704bbeaffc58adf24a5accdb10f9ba6cb0bf0c304c70b09010a2b00230101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block91 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨73,1,false⟩],99,1⟩ : Box) :=
  MK (.nil) 18 656 0x30602000464010a72010583040104000c2d0104c70200042d01071f01d5020200051201d40401ef02010600044501ea04040300040801092501a501000625010556018b01000656018a0100075601800100040e010544011002e101ef0401000019d2e2ed94dbb68f4084d4c9b0bc971b9690a6aeaf0fc6ab91068aed0dd5490d082600063701029b02000611019a0100081101028102000508010280020008110101e70200061501e6040200050d01074e01d30100064e01d2046b020100030669040400003f88febd8a93fe9532e381989bbfcb10f280fdacff07daf2f09902b5fa9d20c135032f00054101134b01990100064b01980100044b0105e5daece6efb9039dc3dc95a107b0b0c78107aee5a304ecb901ab130d1d000501fd011c03b801018f020300054d018e04020000049788d3f7a48bef1eafc7b994aeaf54c68288afc91fffb1d8fb07e1a2a70494f30bf913092a000601d1011402e4010910018b040103000408010801fe0101830401000018cdb1fad28732d9b6bddb2e9bd5cf3eb6eb02df1a00041c0107d8cfbd86891a83db82a91ec4baa912fbd307ef35150009710115e4c1faa79ca907d5d9f9bd870192e5a7bf38fcf113bb7b06000011f985c2ead0f901b695ee849bcb0592dfebb39103c6fbbead5ff58f56c501db21083d00082c010d9fac98b2b1e91ddf8bd3fcb12ce9e2ac8111bfb093388d8b068b0d0903010a20000c018901049a919c8c87db068ac6b99fb101a1aa81e30ec2a50ac92106000005dacfd1e2ebe6db04deeac8c488d90484d7aa969971e7f0d30194bedb02908b02f1130d030a41000c4a010c340105ceb5aaccf09fb507f8d9d891fde10cdde8cc94cb0badc5d1ed07aee5a33fd701d1010824000604010a0c010306030604001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block92 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],73,2⟩ : Box) :=
  MK (.cons z2Block89 (.cons z2Block90 (.cons z2Block91 (.nil)))) 24 502 0xe01e4010483020300056c01820429a99cc9be97069d80e6a0950bf59189af03b0eda50895b10ed90d0b08032000041c010281040404000401010a028501738d043904000602850139c602000477010c01c80105bb020005080105ba040204000803aa01071e01fd010008039801051001f1040103000c550104d902000612010b02da01f1010011039d01f30401bf0400064d01b9010008039d01630100055c0162040203000801010c01e20123bd0411e10500051c0111de040304000f02be01d10401ad04000602d001a804030300062d010501ff018001000801a20112ff020005018d0112fe0409c1050005180109bf040404000a01c80107910403c902010700046b01c8040303000463016be9c8b2d5ad94bf02d0cfe8a1a6c8a703bab6a8b4df9772d28ef4890d9e83ef038fef01f72f26000529010adbf5bdeae0b6b91ecde8a08fe9b51996b7adae9102d6c6f2c702f9fff702a6b302a9210825000d4a01db020200051001da01000676010935019704010300055e01cf9eabc5b0e9a136f6a9f2f2ed04c7b4a7ad0398d0e50494f30b971b000b3001070e01bd0100060e0106350103810200073501800306030605000411010a500102f5020300051201f4040203000f1201c904010300040a010a1801028d0401890201000306018604030e00080d0103065904010500090101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block93 : CB (⟨[⟨3,3,true⟩,⟨11,1,true⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨71,1,false⟩],101,1⟩ : Box) :=
  MK (.nil) 18 626 0x30602000458010a690106d302000610010801ac0105ed02000a03940104bb020005210104ba0402a5020107000417019d0100067d010801d70102a90200061501a804020300066601052301ab0100062301aa01000a34010513018701000602bb010501e9019d0100050801029c020008110101fd0200061501fc040200050d0107018d01e5010006018d01e4047f02010003067204040b0005380180030603000701e801a101000501e801af90ee99b4acdf0fb582fc8780ad06d5f1beccc50bb5f99dab01e1bbeb4fa901d109220007720145b9bf8defc28144bea68387e33bbca1eb95089f9ea517cd63061a001e7a0105018801970100060188019604020000039cd3a5effdc7dd08c791c39ee3a31af9c7c398bf32ae9db9a108f98acd02f1132600082801028a86bbb5cae58d08a7bcf2e5a8fb03b79ac1b9c704b2b68eb915def54cdf2920000a02ab011802c7010513019304010300085601018b020005018f01018a040200000ec3a087849ec531cd8085a2ff65ead29ba502908ffaef46d8c1449d01f7010800000ad8e3c9e791855fec9e8198a14b95a8aec5018de1faad75e9b324ad471b08470008320106e8fbcae583dfbf17b3d7cad0e0b311f1a4eae4d704c9f68cfd03c68e93769901f70b092400053f0111019d016d0202000429016c0402000039f4f0ecfe9505cecab2e5930dbebad9c12dd1f3e11eb0f54fa902af290d010a2500061e0124a1918bd0f10b9b91b58719e0f5a507d7d90b97290316000822010eeafbd8bcfc9f12a6dbbc93d101b2f182b77fdcb75ad901f70b01080000031f00071e01048b83dad289d101b5c79181a54c81c7d30e8fc307ef1b06000003061c001d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block94 : CB (⟨[⟨3,3,true⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩,⟨67,1,false⟩],111,1⟩ : Box) :=
  MK (.nil) 17 484 0x62b01085001238b0200053d01238a0411cb02010700044301c5040403000e018f0115d9040af705000555010aec0200087301046f01000013f9040005080113f80402000006000a4201119b020010120109dd040104000f039a01a10402d1020106000601940103010008028f010801b50116cd040ba70500052f010ba6040304000e51010fb902000a510108b9020005190108b804049d050005018601049c04040400050701c70100061301c601000b4d018901000601a8018801000825010901a0018b01000a360102d10200061501d0040203000a3f0102f5020300050e01f40100066601071201bf040103000e01c7010299040195020107000415018c04030300052901800100056101bb0100062701ba040203000c0101051301b704010300094d01ad0100062901ac0100062901040801066f010c01c301052401b30100061101b2010008110101a90200061301a804020300083501019d0200056801019c0200046701049af6b984cceef101b1a9b3e2b8d5298ab7efa534f9b69b0887b704f339011f000b600104340105aef7d0b4cbe4d17887e5f1e9df04b08b9fb13d98cd03890b0301081c000401010e36017702020004220176040200002199e092e9a978e8e7abeb2ab5b9c50fe4ff1fdb01ab0d03080000030622000d0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block95 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨53,1,false⟩],61,2⟩ : Box) :=
  MK (.cons z2Block92 (.cons z2Block93 (.cons z2Block94 (.nil)))) 21 536 0xa03b9010701c901bdfb02000601a901bdfa04019289ab85cce71d9d9bc4f12c80f3cb718eb904c1cb059f0b0108031f000470015efd0404040012049a01078702030005049701860100083401058f0200050801058e040204000f048601a3010008019c0104d10203000503bd01d0040203000b049c01db010006049c01da0401ef040006049c01ed040403000a470101ff0200061f01fe01000a32010d028201f90100061301f804020300093801e50100061701e4040203000602e501072101f10100062101f001000601d8010701ab01dd01000601ab01055001cb0100065001ca01000501b701afc7aaabe7f4830ec2e4daf790a32cdbb797fa971c9df3cfa9089cc4b306b78301d10b0924000649010c45010d01820199010006670198010004670102858784f3f7d9028984dce1b3028e83ad9504808ac10fc2a101d10d0903010a2000040401041a01160101051f018f0100046f010801b1010b1b018d0100061b010701b5010c01ef010185020005019a010184044304000521014204040300142d010ad10405ab0500052d0105a802000a2d016f01000801a3010f5f01ff0402cb040005740102bf0403040004010106180106140108390107b702000c1201051501c90100072701800100041101068d0200050801068c040300051f010a2d0104e504010400040d01071d01b102020004180103b00401df020100030601d804040e00080d01030665040105000b0101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block96 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],53,3⟩ : Box) :=
  MK (.cons z2Block69 (.cons z2Block79 (.cons z2Block80 (.cons z2Block82 (.cons z2Block83 (.cons z2Block95 (.nil))))))) 25 658 0xa049f010a30010504aa01f5040103000802f3010ec102000e760107fb02000a54010705f60197010008540106ed0203000503ba01ec01000c79010581020005530105800402cb05000604d201c0040403000f1201a701000a22010710019f01000a04800105150185040103000a03ce01029502000604b301940100093801fd0100062701fc010006270109018c01e301000603ba01030602000701bd01b10100061101b001000801bd0101a702000601ac01a6040200000fe3e9858fe7b33dfea0feedb1029ec5a384ab02dee3c9d702b2879701f9c302f12600085e0127c8bdb79cf934baf0f6a12ed381b37381f122b101d10d010819000616011201010548019b0401000007cb8fafc3b1d522f8a6bdf8c121d1b49f952bf9dbc519ffe92103010822000404010406010a6a010d1b01990100061b0198010006018e010c3d01018f0200057301018e04099cfedec7830389d4f4ed8135e783a79d01889ff7c746b6c70187bf350b21000602a10147040403000a01010f019b01d30403af04000501ad0103a902000601ad01063a011236010d8302000508010d82040204000c58010be70203000501e301e60100081f01061b0108190109e3020005080109e2040204000522018003060300090e01d9040103000a12010891020010120106a504010400040a010a2701048704028702010700042a018304030300060f016b0100051a016a0100084d010b6901ff0100066901fe042eaeb9ecd88d0280adca82a9188d84e2d74581d8b55681bb0f9b7b0308032000054e01bf0100064e015d01000536015c040203000401010808010835010b990405cf0500051f0105cc04030400040d01061b0102a302030004160102a20401950201000306019104040e00060b0103065504010500110101000100 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
lemma z2Block97 : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box) :=
  MK (.cons z2Block96 (.nil)) 4 4 0x00000200 (by decide +kernel)

theorem target_z2_closed : CB (⟨[⟨3,3,false⟩,⟨11,1,false⟩,⟨13,1,false⟩,⟨19,1,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],49,3⟩ : Box) := z2Block97


end OddWeirdSubproblems
open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  change rawFangClosedBelow [(3, 3, false), (11, 1, false), (13, 1, false), (19, 1, false), (41, 1, false), (47, 1, false)] 49 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp target_z2_closed
