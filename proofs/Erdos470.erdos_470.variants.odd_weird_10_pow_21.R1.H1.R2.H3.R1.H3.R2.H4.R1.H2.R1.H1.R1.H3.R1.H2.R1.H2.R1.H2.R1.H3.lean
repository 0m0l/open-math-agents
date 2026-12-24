import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Composed from the merged reduction and its child proofs.

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 2, true), (7, 1, true), (11, 1, false), (19, 1, false)] 53 4 (10 ^ 21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 2, true), (7, 2, false), (11, 1, false), (19, 1, false), (61, 1, false)] 63 3 (10 ^ 21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1


-- Adapted from proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.lean
namespace Child0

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

theorem chk9C {B : ℕ} {b : Box} {cuts : List Box}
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
  private theorem r49b0 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨73,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 125 0x6420104a2e2f101358d06bc0303008907dca0caf5013299f9479a030300891c0006060106040103010007040106000200060101030100051f010a3c016b01fc2f3c3301ed0190145819020a0c000000030308160005170100006b020100000000010600810d00060e0101070081030306000303030b00120101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b1 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,2,false⟩,⟨73,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      13 247 0x67301019d02010400056f015e491b12192709260a028878010c0501970227019d652201981a141b184818010c05040000030327000c019f010b01ab01096b0113e6a685830103fdf114870b000e01ba01010600810400094e0199020195018c373d2c1406050197021d0f5d1b650713581c050a05040000310c27292d142201d114010a00000001c7281026090701826e480305010c3c00050101061001080100052c0101950201000500060a01071401080e010185020100050005040103030703000a0101052c0102bcaed50102ccf3109a0303008911dbe7cf9fad0102bad8ff01b2a4030300890303030003030300000000002c00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b2 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      11 260 0x10600816f0226018c1808110c482f223713150f14000601ad011202e347019101280e35370b000d2d014f1251300c0811163e01b30b020c05021000065301560a2927030101b04824010b000c550101cd1313296409132b6112060c000601b701010198141d72016c2720020b000e0183010b5a0108019c0149135c3e2106234301b4070a00000e000761016d023a140b400206040d3404631404010e0502000027317f0c0c061c291f06010101901e06011027000727010106008104000a29010101000749015318182c1a32271b070a0a00053b010801000f21016b021e082f4f1e13040b020e01010c050200000303030308000303081c000c010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b3 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 227 0x3030200062601231f26018d05431914311b0b000501a901f65c0a54611a2237443818010c00000f00094701373001f0370a7f01bd50180a02010c0000001a0d2e3d01804c4701815418400816030e0000004934440a019e550191028d365702020c000000003a000504010303030004000a6f01010700810005000e4f01bf020100000303000001a9023d13051006029f0101080501a702031b000626014813196c0b0801a02820010a000000011a0193014018090901b409382a01010e000022000b1a0101050081000000070005040103030803000a010100750201000000000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b4 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b2 (.cons r49b1 (.nil)))
      18 179 0x801a401062d011001ca01074c0101040081040006018c0101a3020100000000730201000c00070a010701930105040108580106018301062842018c029003f5470c06010a0e0005570108000000019d020100000107008101990201920578572f01f928081d1101020c0501970201c15a280101862e227103050a05040034000d060103030303070500080101091f011f88b7b8c50104a7e514ee0303008903030300031400090901030302000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b5 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨73,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b0 (.nil))
      18 164 0x4f8adbefd0981e4d1df068dd0d8d1030f84a924ca15000a27010801920102ad94efdd01bec3f28708d8b9a385030ab7c11fe8030300890303061c00051301080100055c01650201000400070a010604010301000704010700030311cfc4f1013cc406f40d000627010d9de6e501f692f305c59b990301e8cb0dc60303008907a597d7810122c3943b86030300892500060e010b01010504010303060300080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b6 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      17 211 0x48c82bc9b07b1c4f9d902bb96fdf3030df295239415000a26010877013b9ad19701ffdcf4c104e1dafad70309d28a1eca030300891800065701000100070a01076401070401070003030ee9a6c305eee2ad07a0a2cf0301d6f60d8203030089029e9f8997011ff3c338e1030300892900060e010b01010927010103008105b0f7cdab012eb1f344b90303008913000a04010301000504010303060000000007000931010783fa9fad06d185f49f08b58af6ed030ba89921900991030300891b00060601030305000303050700080101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem r49b7 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      16 209 0x5140180030300007b0201000900070a010604010301000504010601b3010a8cfbdd01519c08800900062301049ed9ed04e5d28f0202d1db10a90304008901caa28197013290c1479303030089210008018b017502010000730231773d332c162b440824241200082301030302000c5d017302110a0f0237091045160202010c057102030000019a01c1787d011a0a192e2d09010c0000001742545a3c06064d018c473c0d0c3500060101050401030308000000710201000003030303070003030714000b0d01030302000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b8 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨71,2,true⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 171 0x288e7abe296e502beb9ad86958f6a938f828785031bee04b31900065c01084301010300810303008003030a000604010301000504010303070005c5a0c6830694d6e0cd04d9b7ebe30368befa66dd030300891d00070101091b01029590b1dd0157fbe05ea10b00071f0107040106000303716b00820486ddf50117c604ad11000a140108f5cfbb0103bfb312fc03030089030f0005050103030200060a01010700810400170101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b9 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      14 303 0x3030defa5b1015f8f08d40b0006260106deacd506cdcf9308bab8e10302edbb10fd030300894ecebc8101369ff24a820303008924000802990101850217711422011708018e0622024823020e05018302030000637102019213317101d3362c3d02012900085a010a600101a318480d4064063a2d030a057f020310000a01a8010e01b001029d6b250901aa260507365e120d00055e014805523b165c060601fc41071e06010e001100056d01000002000504010303080000000183020d720d240c09018007160101190c057f020300000c01921b042418061c03067124600d0e000000333d019647026e5638450324010c000000018d170110041939591904142f11090e51000d25017f0201000400070a01060601030307000303070700050101080a0103030200070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem r49b10 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      18 254 0x30302000654010801c85671019c0a1a184801171701010e110007480101da01f7650602b5452b05160277020c10000801010a2501c3020200052001c2040200000500060401008003030300030700057f0109019501a704010300066c0102c9020000030302c804020000667501f101dc1b18055512010a00000001070081000000002500054501c90201da440b0128081905040411651a1701170101120501c70227292903040f0718451b181818190e0501c5024d19111139041b20251802010c05060000033f0005190101b10245051f0a1f28062c341503190c0501ad02031500050101121a010504010606010303080003030807000e0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b11 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b10 (.cons r49b9 (.nil)))
      20 229 0x30303030400084a010701bb010532012a170c2527010198014401cf01840d0c0000001625241930733c700d01a106010c21000706010801aa010801010673010293040100000600057901e7020182571f2301ff3b08020a1406010c0501e50201d6470c1062391d2202010a0501e302050000471901d54e01ae52018030040101010c0000003b00071d019f02500248380f2e06067d2f082446030e05019d020316000648010191020100000007000933010522018003030000018d0207183143205402e22325010a0502001700070a010604010301000504010303070300100101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem r49b12 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b11 (.cons r49b8 (.cons r49b7 (.nil))))
      25 147 0x30302000501b001052b010701900106210103008101d70201d723018f720247241d481112020c0501d302031a00060c0101bb0200085b010000000300092a0101f701d966033d080b0e020b01010c0000001046146b0b19090e02880701930a0c00000024000a0e0101050081030308000009000f1d017d0201000000060005040103030703000e0101050401030305000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem r49b13 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      12 121 0x3030200082e010e46012f84cad50103da9f13f40a000b5d01081201070c010a5501070003030700010700810303070000001000083b010ab9b7def2f7010286cc0ee80c000815010dc3aff4ef0101f89ea301a2fc03030089030303000303031800070801060f010303030306000303060900060101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem r49b14 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 195 0x888d2a7bf0ca1d2d48d0897d7c59b030baf8e219a030300890303061c000511010801b301070a01060401030100080401000303079fbed50147ee07c30c000627010895c3ff03fba29105e9b3ab0301fdb50e92030300890aa5fc9d830125cef43dd1030300892500085a017e0201b1240c1f39163a36362d6f070e000012000734016d02010000028a3801da144e086c1e17020a000014000519010107008104000d1501030308000303080000006b02010d00080e010b0101050401030306000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b15 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨67,1,true⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      9 141 0x1d524060c0c2a0b1553241d242424120c04010101140000002f01a92b063f276b683b36350136012800051a010740014349241207051648037d240e5d020e00000000130005040103030303000522017f020100007b02010009000b0a01163a0103037b040100007908000507017804020004000b0e01060a0100800303030307000303070b000c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b16 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,2,false⟩,⟨67,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      16 230 0x29c37561801c34543226d070a0d000601ad010701990105019101bb020100003601de0301f12508470c0902110005750108018d01b50257018407010823123873210a0501b30203001400060a01072301081d01019f02075d1323111801bf253c4812070c0502001400050401030307004f4701c55202022e01cd018f30171801010e00000001b93d01b211076d01d279161101010c29000725010107008104000a14010303030308000303080000000189020110001501010009c3d5ff0102eadb10f5030300890ed0f4dff7870102d6f0a001ba8b03030089030303000303030000002b00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b17 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,2,false⟩,⟨67,2,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      14 166 0x6010103010005019e010801000a4901c3022e01d1580183111a62181e1218190c0501c102671208501a7e01ad50081848190c0501bf020500001a595801c82403be72040a030a003800083f010106020006390101bd02010005000f0601030307000303018d022a367d01a7691401800704790a05018b020300000107008121000f0101051d0103030ab9c6b2ad01058f8616de030300890303030003030300000000001d00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b18 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨67,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b15 (.nil))
      11 157 0x303080300053f010181021701d40b1905019115076d020a0502000001e738632e018a1a4536353105020c000000393501e21b32240c0602a65103018c040f0301103a000601010646010c4b010e53012f5e240c0c06060190150f143301220102100000003a110b056c60481848010a0021000512010522017f020100007d0201000900070a010606010303070003030707000e010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b19 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b18 (.cons r49b17 (.cons r49b16 (.nil))))
      21 200 0x2796a5c6b281202e87b4602010c0000001b01be70101d30300f02b5018414050c000023000501b001062101000001c1024c1501d00197254c4c1818180c0804010e0501bf020300000106008101bb02018f54190401206f7f0b2529080c05020035000f0601030307000303772401901e2903b06206041806070c150005350108000000018b0201b345030c0c1a01bb0f2516144805010e05018902031d000f0101091f010ebff983d90104abc614f7030300890303030003140009090103030200070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem r49b20 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      17 155 0x303030304000501840101010016019501030100064e01055001293702c10e1402a00a1f171860010c001000053401080101083a01f9010005080101f80402040006440101d5024c524f221702060501d30d00062f010303080003030800010400810303080000001200051d019702172a730221090e01160101010c05019502030000030300000000018902010000002300050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b21 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b14 (.cons r49b13 (.nil)))
      20 183 0x5b0fdfdf704e98ec6ad04daded4eb0310b0d32697030300891900060601073e010748010199dad6d9970139ee060a0009750106d28cfb8f0136d9b44aa90b000862010614010a7701060100050a01084c010a63017b02010004000706010303030307050009570102daa3bbcf010ed203b70303008901f2f9e9b7010debd625e019000a1f01030100052501786f008214b391ebd10102cda410b0030300890303030003030600031c0007070103030200150101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b22 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨67,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 228 0x10700810400066701019102010000018d0202a204164403090184220a050a05018b020e062a0d53010244150202010c0504002a000b0a010a01b801434450266b18250401bb48300117010e0000002801be1d1435361f01e3782a030a0c22000915017f02010000050011018e010a5a018d040100002209504a130301a10f0d0f00051a011842136b22090702080000002e271f183e40270318010a00001900091f0110010d1c7a01ba421305190a0c000512010301000504010303080300072a010303018904010007000b0e01060a0100800303030307000303070b000c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b23 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,3,false⟩,⟨67,1,true⟩,⟨73,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 143 0x52f0105040103030800355b1a585926028e5348061210000539010d6301df01000635010a78010829012e01d7033e1860062f01f101d206010c0000000303031600062e01bd0100071401061001a1020103000c31010193020104000c3601019f0201dd080107381d0e019904010a05019d02030000019b0201001c000704010700030303030707001a0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b24 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,2,false⟩,⟨67,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b23 (.nil))
      18 267 0x106008101f30600060801f20402000601fa010600810300057a01e70201a960310d102b5d01c1540a02010c0501e502132e30550701301802b833151602010e0501e302052a000d530108470182bce3011b9d05990303008904c935544d01ce02e401cb0310016c250c0000000101900c02dc2e7901a002831d062e00066701077101a30201000400060601053d010701001a0101051b0111b98de2a901058acf16d40b000b61010618010308000c53575f4602b1018f08120501010c0000140007430101070081000500053b0101e9020000030301e804020000000009adc289010388c311cc0303008908f2edd8f0c10102f387c001c1cb030300890303030003030300000000003b00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b25 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨67,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b22 (.nil))
      14 151 0x30303030800000001970201cf44018518600301160c020a05019502031d00062a01063001030302000c58010c7401070a010700810300066101019302010000018f020801aa09730b22031701010a05018b026a0420010b0f0609663018010c0504002900060a01072401081e0101810202690196061f07019d01381806070c0502001500050401030307030012010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b26 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b25 (.cons r49b24 (.nil)))
      23 164 0x303030304000601b7010106008101f50600060801f404020000030301060081000001e9023c01ab224608018e723b151814050c0501e502015f019113313301ad016f610a0501e3020535000d2d0109210101a5026b019947017d01911217015309050c0501a30203001800070601030303030700010700810a00150101091f0113cfe7cd9b0105c4f117d3030300890303030003140009090103030200070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem r49b27 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      17 171 0x3030003000b01a9010101000701ba010563010636013b47515c6e2b01ca54482608030c000010000c2301dd0100062301dc0402000005000604010080020006330103010007420102cd020300050e01cc04020000030600075b01028f0403000534010a0c01030100070401080100081e0105008103000a0101050c01b102010000030600051901019f0259020b06061b1e0f301701010c05019d02030000001800050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b28 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨67,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],199,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      14 216 0x501010301040081000005db0900064f01da0100064f013901e21c061f336701ca372018490c0f000c1801b30401000005000e01bc01085d01073a0180000005c90500062501c801000b3c01a301000b3c01061701890100061701880100051701052601053301bb0100063301ba010006330105270197040100000500074701082701fd01000a4d01058f0200050801058e0402000003030809000c2601f504010004000b08010080030303000303030900070101060e0104c3040100000303000000000303039f0401d3020100030301cf040300001e00
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem r49b29 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b28 (.nil))
      17 196 0x5a01fc230c02019c6511350104085e030e00000001021600050c010654010700810300080101053001fd04010000038b366c360a04320e3446070801010e0000000019000504010b2901f30100062901f2040200000006000d4d01010600810303080700084d01f10100064d01f00100064d0108280129190a40315e0c02080101010c0d000a010107040103010005040103030803000b0101051301e70100061301e6040200050b010000000001c7020000030301c60465020100030363040400001900
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b30 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b27 (.cons r49b26 (.nil)))
      20 164 0x30301d104000644010501aa01b702010300050101050401030308000107008108000901010a0a010701940106018e010d7201067101083a01830201b4457954041f113108050281020300003d604b13173c066a01986a011f0005110105018d610c1f113f784063250c0009160102b3395f033301e5095c4a7c11020c0000000013000d2801019b0201000500070a0106040103010005040103030703000c0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b31 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b30 (.cons r49b29 (.nil)))
      15 180 0xf010111019e010801a0010548180c03100b2f2167030b00051001071d0711030b124b550900072601153e023e205a062709310a0b000568010622014b102026202f352e022202010c000000019c2017071d5806010c011b0008330101a51a3512021a2e221701543f09010e000000243462325a06781701010a0000001f085732631f4e601e030a0000000030000d370112210165020000030364040200000106008103030303080003030818000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b32 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨67,1,false⟩,⟨71,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      13 227 0x1070081019f024a780d1a2a040202018c246c010c05019d180006200109520124203d0c0d057601850708040c00065101030000030305000c01ad011201b9016301b2360c1e01e402083d0124010c0f000601010669019b023c6b08033b08530f140301010c05019702400e34020b28233818190a050400001501a257150e5b04680e0238010c00000016210c076f3c2c0201020a00000001a6131706266a241f05083e030c00005100070e0106140108000303080500052c0101950201000500060a01071401080e0101870201000500050401030307030010010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b33 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩,⟨71,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b32 (.nil))
      18 256 0x30302000501c301056b0105019c01a902490662402702822e1a031a050101010e0502001500070a01060401030100050401070182019cbca90170f509b808000601a5010303344a4659125b6f5801da019f10030c00000045571b5901a902e8183a25020a2100072e01000100092c0106019201028b040100006d0a32183301f802d2221304312e02010e00180005190100010600810000000001ff0b0005080101fe04020005000906010303070003030080030307000288de9d03e5c1c30491d5b1031ce405ac030300890ff9e691e10102bcd611dc0303008930000601010c210107bcc6a4a3013b8dde4da10303008900000000030315000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b34 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨67,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],225,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      14 244 0x50101030080680192018302c43507184630030a11000b01940107db020005080107da0402000006000604010080030303000303030900076d0106e5020005080106e40402000003030800064c0104a1040100001d019d1401c8081101f5353d0133010116000513017c5419061a1d05082031018a256c0e00051401791a522c2d07280101a8019a086903010e11000608010c2d010e6401990401000000002b4c130301ac3a4108081100060101050401030308001e4a370c0a2e01b447010141070c12000512011c029f060c60690c018112010a0d00070b010106008104001501010003030289040100000303000000000f00
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem r49b35 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩,⟨71,2,true⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b33 (.nil))
      15 171 0x701010301000701010901a00107019e01051c010604010080030303050007018201039b040100000303080006740102c1040104000519018e3047023605072c019d1c0189010c0f00050101052a01c702402109245a142a4a2c130a0501c50226133920107e0301920c3730190c0504000003030000000001af02380b250413210c0645442b1e06010e0501ad020300000104008103030849000601010504010303070300080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b36 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 252 0x400052601800303030003030308000b43013eb7041fa102010003031f9b0403000003031200061b0109d502000601a501019045320c027054365f320a00000e000643011054018b0401000013241104317f1112080702015401cc241e06011200000001c731330e1b1b3604028a3617041b010e2d0005210108000000018343113338597f532b0c06010c12000f260103850401000001310b0b18020a277529122401010e1500090101091001eb0401000003030700062101030302a30401000014242336367d350104207c387d255a100102121b000701010609017902010300050101005b02021c3a04070f091812070a050200001200
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem r49b37 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨67,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b31 (.cons r49b21 (.cons r49b20 (.cons r49b19 (.nil)))))
      21 84 0x30302000509010601010a3b010a0a01074701064101000000030008280101050081000001cd0201000b00050401030308030009240101850201000500070a010604010301000504010303070300120101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem r49b38 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b12 (.cons r49b6 (.cons r49b5 (.cons r49b4 (.cons r49b3 (.nil))))))
      20 44 0x303018f0201000003030a000f25010a1f01060a010102008104000a01010904010303070300120101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem r49b39 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 132 0x30302000e38011271011491a5ed0104bc8f15ef0a000b018801051c010c20010d3901060a01072101081b0101810216541401e345796030250c0a05020012000504010303070300080101073301019385e7bab10102a0b60fc30c00081501079bf9e4f1010290d3cf01aae6030300890303030003160007070103030200050101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b40 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      12 173 0x30303030400080197010a01af0102d34425470b0714702301f710144824120c05021200000023327201971e3b0c1d028201a9160101010e2a00050601067e01080100051c01019502010005000d0601030303030705000801010552010280d7dbf28101108a03cc0b0008130102eec895c9010f99f827c90b000a2001030100052601019279008211fecfe4cf0102ee8811940303008903030300030306000303030000000000030300002800
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem r49b41 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨89,2,true⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      13 211 0x30314ff81f10156d908a20b0006270105d1c7810ae38edf0be6d0a5030296ab0ee80303008904be96d7fd0129a8c040cc03030089250006018401063e0108000000018302010000496e0601c10c0601d901a136010a00000001840417653701031102b314040d29000736010653010c58010e600114018301841a01f1030d3a011212010c1000074f0101e5372c040614153208670e6c24010e0000000014000504010301000731017f020100007b0201000900070a01060601030307000303070700050101080a0103030200070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem r49b42 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b39 (.cons r49b40 (.nil)))
      14 164 0x601b90102d9aa82affd013fc6078a0b0008130108f596a3d9013c8a894df20b000a5201084c010a0185010648016d02170d052443351e065b010a05020000000001bc84aaa7ad015f9608e01e0008120151c6b6a50159fc9160a10a00063b010300030303000000010600810303080f0011410113e6c1cbcd02ccc1eb9f09b4ba9ed10305a8e418890303008919000a0a01060601030306000303060700100101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b43 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      13 114 0x30303030805000869019701000626019604020000271801d6603d68203a12010a11000d5d0101930200050801019204020005000d0c0105010103070200072801120146018d120603090190061a0463080101100000000303080000000183020100210005040103030703000e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b44 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      12 163 0x303000300062101a10201a30c2a450199263222040301010c05019d020300000303081b00051c01019b020006018b010c710112018101054b01050401030308000000019d0264312916191a090c0a24010215000517010300000199022405030f2a2b181a130b10010c0501970217116b1c0731453b08010a0501950205002800060a0107180108120101070081018902010009000504010303070300100101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b45 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,2,false⟩,⟨61,1,true⟩,⟨79,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      19 181 0x1ae675d036b66514e07050b000611013c6d0a0101a9215d06180101010c000010000501c0010518010548010a72010281020006120108010009600101f50401000500060a01071401090e01cf010007180106140107008101ab0201000001a70201000e0005160101060081019d020108000518018001000648010701000d0f0103030200110101000a9f8c8101038eb111dd0303008905cfcff4a6f90102f8cd9001c38303030089030303000303030000002b00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b46 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,2,false⟩,⟨61,2,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      12 153 0x30303030400062f013801fb0c06431602d266294725250c0000002f315a3a715808403d01db10440418100701011200002800067d010577010106008104000d5001930401000003030106008100000287021000053b018604020004000d060103030303070001afcaff01218905dd0f000625010d0101051d01030302fbaac6ad0106969f18fc030300890303030003030300000000001d00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b47 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b44 (.cons r49b43 (.nil)))
      14 110 0x106008104000942019b0214023d2c415e250108050197020300003b2a0d3335141202a108000000767c0730411c411504010a2a00074e0106140108000303080500052c0101950201000500060a01071401080e0101870201000500050401030307030012010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b48 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b47 (.cons r49b46 (.cons r49b45 (.nil))))
      17 154 0x3032301dd556c125e6901964520521925010e00000002b801a81d187a6f273b480216010c0000270006018301052b010a5c01028b040100000191043f1d1c01c4038f0c0c4602010c00001800055601010600810000000001ff0a0005080101fe040200050011060107000303030306000b0101091f010faa8195970104e29815f8030300890303030003140009090103030200070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem r49b49 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      13 251 0x3030200063701028e4d01471804623401c75518060c010e11000601a3010300810000039907000623019804020000050006040100800303030003030309000847018302020005420182040200000303070006340102b10401000000007162420d01a5080c1824010617040101011000000001ad1e120a3569042c16030a29000701010c7b015e1d060c48130181130c0940250c0000004b6721035b2777030123241014010e20000a120105008103000a0101051b01c1022a0612352122012e18020a0501bf10000621010000000001a90202160c06014409180114030c06040102100501a7020300000303030308000303082800060101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b50 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b48 (.cons r49b49 (.nil)))
      17 113 0x30301c1040006310108520107008100040009040108060107010005140109300101010007420105410108150102a102010005000504010303080000050009360101a50212024d450c4301891810140c010c0501a30203001700070a010604010301000504010303070300080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem r49b51 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      13 163 0x30302000912010862010504010303080300070101053a01b1040100000641292442363c0a02010a0000002f31132e270e110601d81701010c002200056f010b6e0101ad020005080101ac04020005000d0c01050101030702000724016b44083f2a1c4a131024252301010e0f00052a010800000001970201000900050401030307000185023c1e08220605741f010c04010c05020000000003031c00110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b52 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 154 0x1d6414820028222140d01030a00000f000a018501bb0100061d01ba040200000500051b0105040103030800000001b5080005080101b40402000500060a01072201081c01019f021602b22b3a1a3e020d0805019d0203001300050401030307004e13030c3e5302d6342c0501010c00000001a00f01a5060652473f241f410606010e2600091301018902010000000003030a00110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b53 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b51 (.nil))
      15 137 0x1b702291f78200d390e0d0c010a0501b502260d0b610809301b28490a0501b302052200062d01080003030800010600810303080d00083f01b1026f182a0e0833182404090a0501ad0203001300060a01072a0108240133360e01953a018b051f24250a0d00092101019d020100050005040103030700018702010000000003030e00130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b54 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,3,false⟩,⟨61,1,true⟩,⟨73,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      20 224 0x25403c01a7201801db1b78130a00000028018e45053301e3102f09090a1d00071d011357122978093f1802a201a1011a02010e11000510011001bb0102c704010005000d0a0107260107019f01028502355d2e3b7c01907447011701010c0502811400072b0106270107008101d10201000001c90220377801d41e0c01fb6d3c2416030c0501c7020300210005120101bb02010400054c0180030303000303070031260b01a319480c0c3401ca0b14034818301812030201011622000524010800000001a70201000003030303070000001200101201030302000f0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem r49b55 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,2,false⟩,⟨61,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b54 (.nil))
      12 251 0x3030303040007018c01f50100063201f40100083201794e571c04180c040c01ad7f48482c0302100000000316000836010f01b2010d060103030303070054f2fd011df405b90e000625010e0101060182010888dde5870105cacf17df030300890f000b5801c21b5c180c019f01d24914070a0000000011000501850102e90200064101e8040200053901008002e5021c2e41592401a421012a501f220c0502e102018508010a2375018d4038090a0504000028000a420102dd020000030302dc04020000000003030d9fc6809db8e70103af9112b81e0008160106c2d0f2c28f010397c79801caf1030300890303030003030300000000001e00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b56 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b55 (.nil))
      14 107 0x80a0106170106740103810200060801800100081901010400810000000002e70a0005080102e604020005000d060103030303070001a1dd990123e505fa0f000625010b0101091f010583f89b8b0106d79919fd0303008903030300030303160006010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b57 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b56 (.cons r49b53 (.cons r49b52 (.nil))))
      18 158 0x2b3f01d474019748437110030a000000066e1515620c0c01a57b2424010c001f000546010501870108010005650106690101c102190192073804691e753c0d0a0501bf020300000106008101bb020b4848150708040d02028f02010c0501b502030031000d0601030303030700018d02018a18019813081101b978022301010c05020000010700810000030325000e0101080a0103030200070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem r49b58 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 192 0x303020007250103030200051301000005bf0400062301be04020000050006040100800200057a010941010581020005080105800402000003030800075901bd010006390166286b4a0b35542d018f250a0c00091c01080100073c010c010108200101ff0401000000004241633c0e78280101010a1300050801061901030303030005040103030800010500810303080b00070101052101ef020c0606030f06023016051318240a0102100501e90203000003030000000001cd020100002600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b59 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b58 (.nil))
      14 83 0x63d01092c01070801137801010500810400126c01124a010a3a013d09122c0c22341202241e070c000000407030032118303118000b1e01070a01060601030308000303080700120101050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b60 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,false⟩,⟨79,1,false⟩],345,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      9 144 0x37130b01ef603b2d10131110126c030e1000073b0119371d11247301963b351201010d00067901010700810000000700084301850401000025580c2b3c332a63130518010c1200051401152701ef040100006712292b01ac1a3519080f00071001092e01071a0102eb040100001847080a431f04100b050e030c1300050e0103030303080003030809000a0101000100
      (by decide) ⟨172, rfl⟩ (by decide +kernel)

  private theorem r49b61 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b60 (.nil))
      15 358 0x20005019701a8fb02000601f701a8fa040d01ae0a2f1344541977010a0f000602f001d4bd0404000006000e230150810200053f01508004289b0500051e0128800404000006000601da010301000758013edd041fb305000558011fae040304000628010635015ed502000508015ed402000801ed0136830200050801368204020005000b080100800303030003030309000701010618011bd1040df105000518010de8020006180105330103088b0404890201000303048504030000030351018821240248666d2e1f242020000c530107200197010006200196040200003802976a4a4a223d0c080f00093601039302000608019201000646010303080001b603070e09070a018e16241e0404010e1500050901010700810400060101050f01fb0100060f01fa04020300051301d90100061301d8040200050b010000000002970200000303029604300c030c0d03011b191b03020c0501000303018b040400002600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b62 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b59 (.cons r49b57 (.nil)))
      19 135 0x303000004000535010000020006740109520105008100000000570201000b000a0a01077601067001000001c70400095401065301800100061101039b020300053d019a040203000b2701d102010000011928057001810f01ab01cf040a00000003030819000d280101c50201000500070a0106040103010005040103030703000c0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b63 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b42 (.cons r49b41 (.cons r49b50 (.nil))))
      20 157 0x9018e01e5010006018e0100010008170108000107008106000609016502010300050101077c010c760105a6d2f7f901f89e82bb06ece8a6a10311fef0288115000a270108570106b8d8c9d1069bbc8fa30695d083cd030cbe9e22e603030089030306001d0005080180030200051501062d0101890201000500070a0106040103010005040103030700000000070005040103030603000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b64 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨71,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 191 0x37023b151d1a3c029f25010b00050f01018b21305559043604050a000c00057001065a01c7020000030301c604020000322a3f483d018e0d0c3c1e06010c0000005970081f03018a090f2d0101020c2b0007250106480f43045701820b3d481e0501010e000000265b424106018502aa04081e000501010508010700810000000001bf0201000c000d0a0103030703000710010800000001a70600071401051001018f02010000018b020100000303070f0007090103030200110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b65 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨71,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      25 220 0x3030d958ba90101889d0aaf030300891000064801008002000573010501c90103b50200062b01b40100062b015a324501c0180e02963b5704240101010e11000c0199019301000608019204020004000d060103030303070001ed0256442001c301c557044c74010a0501e902030000030301d121000b0c01b90201000003030300030301af02750b73250448183e019b018f52270c0501ad0203000006f2a2dfb302f9e59ac2fd029290d5f9bf0318d105cc030300893e001201010627011101010007e4a1c4d50140f5f450fc0303008900000000030300001800
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b66 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨71,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b65 (.cons r49b64 (.nil)))
      21 163 0x3030200057b010523010d01a801083a01df020200064b0105470103000200075101054d017e623501a0053c01cf5418010a00000001040081031500056701054a01d1020200050a01d004020300064f0101c904010005000906010303070300072d0103000303070001c54002012f0182653231360192110c0000000107008100000000019502012500050e018003030704001116010c0e01030302000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b67 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨71,2,true⟩,⟨79,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 134 0x3030400063501148502000a64015948233c041a6660018f020a0c00050901010400810400050101102f01e3040103000617014b5647410c01d30f115e0e04010c0000000012000e2e01061001054501030302000e0a01051b01000303080400090101071501ad010005080103ac040200000303080005010100030302cb040100000900
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem r49b68 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨71,2,true⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b66 (.nil))
      18 194 0x303030304000926010701db010501a501082a010e01010920010601ad01f50100060e0106360104d702000736018003030300330101e81c180e7d2d0c0401b4010c1400051401054b0107010108690102950401000003030000000001e9020f1332360c0619341f3036041b00051401e5023913140f0c0603018d0c0b240b01020e0501e30205000003030303080003030800010400810303082a000724016d0201cf021a72101e101547260a050210000501010504010303070300080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b69 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      13 150 0x30304000c190107bf020005080107be04020400052e0180030303000500070a01fb0401030006100106a304010400060101050e010305fd040400054e010000000003f70600060801f604020300163b011e4751327f3535031e018230070c0e000801010b240101910201000500070a010606010303080003030807000a01010069020b031f2f131e110116030a050200001200
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem r49b70 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 140 0x30007040103010005040103030803000901890101d904010005000d0c0105010103070200070c0101b9020104000a490102a2483f376f09012e1405180c0c010e0000005e1651120667091f4c0f06010c2000092d01019d020100000199021f247127114652094d070a0502001700050401030307000191020108000c0e01030302000f0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem r49b71 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,2,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      18 252 0xd07514c14325a01a101490b000801f201246209041e2416028901010a000000272d3f4804019d0b1701042b020c001e000701890106008103030806000d01d00101e30401000500060a01074401083e012237140e2f3d01cd019b24060b022310021100073d01053f01c102283502380d25420601b42f191212010e0501bf1500074201053e014d4c1c3906063e0a0f4f019e2424121201101200066101064901a302010000019f0214303001bb2c6901db2301010a05019d020300000303070001836147131148193d56086c010c00000077324b4801d3290e3924020a3d000518010801000509010195020104000c0e01030302000f0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b72 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨67,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      16 173 0x51b01000303080400074c0101f10200062501f00100082501080003030805000a018f01062901e7010005080101e604020005000d0a01030307030007210108010005610101c3023816402a39586b240b1a0a0501c102031300052401062001a50201fa1a3c07018901af2919080501a311000525019f020100000303070800051b010197022b42021404461c0f37182f020c05019502030000010700811b000a0c0103030200110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b73 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b72 (.nil))
      18 116 0x1601840205065001b602f82e0601020c0000004e0f20446b2501b14f482004010c00220005300105600108010009500101ff0200061101fe040200000106008101f30b0005080101f204020005000c0601080c01ab01000a0c01019b0201000003030303070b000d0f0103030200130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b74 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,3,false⟩,⟨61,1,true⟩,⟨67,1,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      19 270 0x185022202a0262109019f028008480f00054c013d1201e90c4501f1470f302a0302010f000501bf0143223b1117584f2002ef030a00000001ad0c2f79592f0f310c050a1b000b01d10124396f2f2d01a701a02232144c190c00001100070185010601ae010295020100000289021101b81c6e5d01bd662a2e030a0502870203001c0005460168018a6756552501880187570a020e000513012e2201ba4261140c02dc01810201010c1000080601054201052e01ef01000a46010300030307003201f9550314322101a67f08481602010e000000010700810000000001d324000618010303070003030800000001c50201000001bb020114000526018003030704001e0101000303000000000700
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem r49b75 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,2,false⟩,⟨61,1,true⟩,⟨67,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b74 (.nil))
      17 199 0x6370100000200050e01ff04010300062501051701f10401000005000a01c60104db0200062901da040203000516018003030300010700810900051301af01000664010574019d0100050801049c0402000500060a01074b01084501224a126b0f5d650281018648180d0009150127225f183d1a2402de283e01010c0e00050e010301000b1a01030302fd040100070005040103030703000e01010004cf86850103d5df13a0030300896094a2b2fd0103bc86f001d3e303030089030303000303030000002a00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b76 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b75 (.nil))
      14 158 0x3030200050801097b0105cd020300057801cc0402030007780180010006310104f7020300056f01f604020300146f01449b8b012780069c030300890c001665010899e6a3d10107a3e41b8e0b000e650106100103010005100105b5020008100106300104e5040100050011060107000303030306000b0101091f010f8090f8d70106d0ab19ef0303008903030300030303160006010100030300000500
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b77 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b76 (.cons r49b73 (.cons r49b70 (.cons r49b71 (.nil)))))
      14 176 0x192901084b251d24120a020601902424360c0401021400000025202c4c4e11791817020a24000a3c018f2b01c03002110d064f2601ea0a0c0f00062301082501066a01ef0100066a01ee0100096a01073f0108410113170612010b063b1b1016023c0a0102100000130009150106370d693d01921e240b020a00000000100005040103030303000525010303080003030800080008130101e3020000030301e204020b00070101000303000000000700
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b78 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 145 0x303030307000600051201000285020105000701860106018501800100061b0106af020005080106ae04020400080601030302000b400197021d01ed0e543101a76c0501010a050295020300150005040103030800740d1b102606640101d83d50040c1200120101000283020a551c162002453148010a0502810203001500070a01060401030100050401030307000400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem r49b79 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨89,1,false⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      14 172 0x3030303000b31010a01bf010501010300800300061c0124990200071c01800303030003030308000b72011689020008720107c502030005018201c40402000511010303080300082401f10100062401f00402000044520e4c2a3a3901d12401351312000a230102eb020300052401ea040200006b25141a0661126b110502010c1200090101091001cf04010000030307000811010291040100007502010900050101050401030307000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b80 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],101,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      14 218 0x3030400085a01051101b5040103000601ca01068f0200053701068e0402000048415a1e41791359150f21040c1300050c01080100053301072301d70100066401056001b90100062101b80402030005018a01030100071f01f3040100000107008105c10b00063f01c00402030010220103d50f2a05200d4b018b440402010c0f00090101050f01a304010000000005890900050d0105880402000004e30800061501e2040200000000070006150104cd020005080104cc040200000303080005010100030303a30401d3020100030301d1040300001300
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b81 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b79 (.cons r49b78 (.cons r49b77 (.nil))))
      17 102 0x3030303040006570102e102010400070f01050100060f010529010800010700810600065b016102010004000a0a010715010a130169020103001225016902020a0821242460482708370c06010e050200140005040103030700000003030800170101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b82 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨61,1,true⟩,⟨67,1,false⟩,⟨73,1,false⟩],159,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      12 63 0x2017250c022e1b090309181601020e00000043160c251726091a0800000049093437030d491c06010a290012010118100105040103030803000c0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem r49b83 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,false⟩,⟨73,1,false⟩],1483,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 246 0x301000569011cf902000508011cf802000c01e101149504010400051501800000000013f1070005080113f002000601be01086d011195040100004c1c401e0110051f0b017b01a55e030e000000373e25191404081b0902960e010c000000032b00056e013201c502021e1e02205301d71620200f00054201057c0100275f063f350208028040201f020c0f00110101054101c30100054f01020a330804040801e82020110f010e0f00051101216c220d1101e008581f020a0000000f00081b0108350112a5020005080112a404020000030308000614010ffb0401000003030303080b00070d0103030ce104010600070101000100
      (by decide) ⟨741, rfl⟩ (by decide +kernel)

  private theorem r49b84 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],113,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b82 (.nil))
      13 82 0x147b01021501b55601d21737370a000c2601110a0107390110350101a70237590c0f0d05191b0d0404010c0501a302031500081a01019f0401000003030303080b000c010105040103030800000000000800
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem r49b85 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b81 (.cons r49b80 (.nil)))
      14 164 0x5e0a0c2f372606010800000b00082201150a0109018e010f019001018904010000730d2c14141a181b0800001100056a013e0d012e0811171c081b29050c0000002f2202050b08061317240225080d0607100000000132170d0308062a4c140b020c3100092001301e03470e09080c1a020a0000000e5201111b01512416000c1801010600810303030308000303080d00090101060b0103036504010500050101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem r49b86 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨71,1,false⟩],73,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 248 0x5010103070000000006000701f00101d7a10300051e0101d7a0046bd50600051d016bd0040404000850014fb502000003034fb40427df020100030327da040400000303190008240109ff04010400081c01137f3806070737019b053d0196010c00000000130005018a010545010a4301b90205691925521b1d0e02010a0501b5020d131a761819019d0a180604030c0501b30205002500070a0106060103030800030308070009420101af0213151e0d010b3c2a2a0d0a0501ad02030000342c3452420f09370401d9240201010e000000042221491716152b01a6560a000000030339000f010100790201000500050401030307000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem r49b87 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b63 (.cons r49b62 (.cons r49b61 (.cons r49b69 (.cons r49b68 (.cons r49b67 (.nil)))))))
      20 165 0x50101030600304b533924182e100c0602030c000000371c102b4e2c042424250a000000021e0a1954163e183e081a2c000520010f7201cd7b7b32363502fa0f090d11010c0e000925010e15017f020100000303030308000303080e000930015f02010300070101050401030306003b31640701b30a019f4d2f3d6c010c1300051001000002000c200103037504010500060f015b02000003035a040209000b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b88 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b38 (.cons r49b37 (.cons r49b36 (.cons r49b35 (.cons r49b34 (.nil))))))
      21 104 0x5010103060001e1020000030301e00402000001800453047525070108001b00081401080e0101060081040006230103030803000938016b0201000043311b1e0e181f0420060a1000051501080100070a0153020103000701010504010303060300080101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem r49b89 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      14 177 0x3030200050601097d01008002000b790107630101967d00821590d1d90104e3c916ce030300891300073601064401c6dcabaf0102aa9a0fe4030300890e00061b0102dfbcc3ad010eeb8b27eb030300890f00050e010504010303030300050e01000003030400070e0105350107000303070500060101093d011484e982bf06cca0ce9513a4d3babf0305bfee18bd03030089030306001d000a0e01010300810303030306000303060d00080101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem r49b90 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b89 (.nil))
      14 200 0x3030200062b017c6f008203a5aca3bd010186e10aa70f000a56010608010500020007480107440101a90180008202cab8dd01228c059e0f00072701064401a77f008204000c1e0102f7bee90102fabd11b90a0016730175020100000303030307000000000e00055e0101adee96dedd0165de09860b000a3f013abd87a7b9d50160969063c30c000629010500030303050007290130c2a1a3013bb706f50303008957d7be8b013897884c88030300890303030003030600032400050501030302000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b91 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨79,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      11 119 0x167a0f113d482412340101010c0000003201c101ab44390c3b111219010803010e21000920010301000b100101ab0401040009010105040103030800000001a7020a0e2420130f0199161a010a0501a30203001b00060a01071801081201010700810193020100090005040103030703000e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b92 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b91 (.nil))
      15 131 0x3030800010600810800052601b1021b17018d0804603d0a31241e0204010e0501ad1500062301065d01055301ab02530514236f162a250c0301010c0501a702030015000d060103030303070001d225018f3501240c06221e085b01a13601900c03020101140000000303080000000183020100000000010700813400130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b93 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 275 0x30303030400062b0120028b2e4a580d1d0d03b01b2d490c0000000198018001a50810018901e61148192100082c010a460102c7020300054701c604020000030331523b4918103e3302f7010a13000701d7014803ac2a123a12020701b4019b1801840a030e0000000102008100000106008120000d5601b304010004000606010501800107000303008003030700059cf2c103af808f05e787850323ad05f61b00050f01aeb1cda5010384f713d20a00062d010501000e010107230102be0199008207f2b2de9d0106ccdd19e8030300891500083c01073001caa6f5b701039bf21283030300890e00051f01051e0102f5aa80f50114bf8e2dbf030300890f00050b01050401030303000000030300000a00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b94 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      13 197 0x6040100800200062d0104b9020005080104b8040200000600050101030080000400081401f90402000d018201057601e9040200056e01061f0102ef04010000000021690d1e654e01d8032d4b090d0c1600050101063b0103030200070101063101e50201ae018a0c1d581b021f284304010c0501e3025a1a6f18019d121a1b48010a0501df02050000030308002c00052b01d90201000400050401030100051a0101d7020566573c1e10150910020a0501d30203000003030000000001bb020100002100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b95 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b93 (.cons r49b92 (.nil)))
      20 163 0x8780100800303030306000801b30101bf02010005000b0e01060801050100050189010c480103000f9786b7e5013d91fe4eca030300890303030001ad020100001b00092b0107008101a5020183393127341d13330e0d0a0502001500070a010606010303070300050a010193020100000303070000000c000c2b0163bfcce3fd0139e680e606e0b403030089001200050401030100050501030302000b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b96 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b95 (.cons r49b94 (.nil)))
      19 106 0x152f010531010f2d0107010009230100800303030003030800093c0100000003000d540106440108240100006602800f3a410101ca222522012d08020e1300080101050401030308000107008108000d0101050401030305000005000504010303070300080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b97 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 198 0x301d808031e019a6518080301010c000000162c30019c3d451901910601910a20000701950105010005040103030300000500065901d10100060d01d00402000001c9020800057101c804020000030307000a43010839014113613b2318060301ff24064001020e0000002924070186019e0369015a130a200005320108000200051401ad0100071a010516010303000000000195020100000191020100000303071500071e01030301e6d7b8c4cb0109a389a40384a3030300890303051700120101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b98 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      17 128 0x3030303030016d185ee930142959c51df110006130103000184b5bee3016dd683699f030300890303008015000c49010f6a2413220201db1306010a0c00074e0101c102018b0d540b080d2c0202010a0501bf02030015000d0a01070c010d1201018f0201000003030080030307000303071100180101050401030303000400
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b99 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 228 0x30303030400051201076001008002000b01f301eb0100060801ea010008350104f140624b620b2c02a76f140a0d00076d010103008104000d5b01c10100060801c00402000400090601030307000303008003030700058185ef04d3dfb905f182830326a106940303008907f4e5c4930103a4f314b72c00062d01050100110101055901d801a6008208b3b0cda3010792941aed03030089140009420105400106add8a8b10103bddf12e00b0005120103030004ef87810105e2eb18920303008903db91acb90103a5afc901cea603030089002300050401030303000000030300000a00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b100 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b99 (.cons r49b98 (.cons r49b97 (.nil))))
      22 165 0x303080300062701d90100062701d8040200007b1519018f305502b92206010a000000010700811900065c0101d1020005080101d00402000500090601030307030007210103000200051d0199021401930d01a61d028e211a02010a050212000551018003030700018d02152f018f4401815b480b011502020c050219000c1e01029f8cb1f30110a1b82db80303008903030512000f0101080a0103030200070101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem r49b101 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      16 238 0x741010501ca01008002000901df019704010300066d010a250107d70401040006700104cd020005080104cc04020400061401064801054b01a904010300054b0180030303040008080107019201000100070180010297022e4903304d01930a1719190a05029502030015000504010301000512010293020005080102920402000003030000000001e70252010b060204100b15100818181204010101120501e5022b242116170301230b020a0501e30205000003033a000634014c3d38304515123a125601ca32040b03011012000601010504010303080000007102010000000c000504010303050000000600
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b102 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩,⟨79,1,false⟩],95,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      14 237 0x601eb0112d10200053b0112d00409a905000501ed0109a804040005000677018003030504000901b6010515018f01000601b401010400810000048908000540010488040200000b045f07110a176b042b05310c1300062101019e1527010206783729160101010e0f000b0101074b01e10100060801e00100064b01074901030100053001b502010300050d0105470103d90200061101d8040200000107008103d30b00061101d20402000400061901b30100060801b20402000400050401030100060f0100030303a70401000003030000000002c9020000030302c80401a7020100030301a4040400002600
      (by decide) ⟨47, rfl⟩ (by decide +kernel)

  private theorem r49b103 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b100 (.cons r49b101 (.nil)))
      19 103 0xd3101052801052e01072a015b02010300082501081f010a2d01050a01063e01000100080401074601064001008003030005290108390101ed026d07573b01825c01963c0c010a05020013000b0e010608010500030303050005040103030703000c0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b104 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b96 (.cons r49b90 (.nil)))
      23 282 0x4be8dcab06ca8de3c90298d9f6c30312ccf828d814000a26010802980106d4d2f3974bddf3c504a5dba583030cf4b523b11400064901060002000507018003030300060801050003030305000504010601a60101e5018c008214a187cd015cd608c603030089130005018901898197faf10103f18913e60b0008019b010a019701018d0224496401a51201240b190c16030c05018b020300007101a06e15531c183a2e08018f011102280005270101cc01ab30019f18240c140301010c0000005b018001d5212634233a1e4f6b3501010e230006080107460108010005160101890201000500070601030303030705000b21014cb9ff830149e4ab56a9030300890303031100050e010b010105040103030603000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem r49b105 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨59,1,false⟩,⟨71,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      18 296 0x1c7230801b401a969023602580c050f000658010e5201a7019f06019a010301010a000f00057901065a01085c01ed0100065c01ec04020300064301134c6629423601a864227012010c0000001b01b62d01860e167201b23a4a080301010e00000001c00282270101fb2056055e030a34000801010501c9010800000300083401e3010005080101e2040200050007060103030303070007019916018c15514f01c56c36130805161126101a00073c0101c1022c01852912029b0a350d2a010a0501bf020300001700091201a302010300056401800303070001060081019502010d000c1b0104f88eead3011198ad2edc030300890f00110101000a82dfdb017ad209eb0303008928c482ea96c30173f8856c9b0303008903030300030303000000030300002c00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b106 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨71,2,true⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b105 (.nil))
      15 200 0x303030300082901086b0107710105280106fb020005080106fa0200062901072b01e704010300051b018001000a01850102c7020300051001c604020300067801060f01028b0401000077020100000b000b7d01091c010507018003030303030600075f010301000704010700030305a901b00082029ad49d010191cf0adc140008370104b2f7a69101068d8718e90303008903030300031400050501030300000000010700810489b2a9d9010189d48875f403030089001b000504010303050300100101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b107 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],75,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      13 193 0x3030005410112e1020005080112e0040300064d0109590110a9040104000530018003030304000528010b9702000508010b9604020005000504010301000512010aa302000508010aa2020005130105460105b5020300055401b40402000003030303050a0009140103030800010600810303080b000801010001a502052205352b19177f0a030a0501a3020300000000730244091016084c071c25010a05710203002a000504010303050000006f02142406021110133108050200001500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem r49b108 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b107 (.cons r49b106 (.nil)))
      17 202 0x5010103060200052b01051101b50402000701b801059902000601a0019804020300052a01800100061201071401c30401000400050401030303030007100104af02000610010000000004000508019504010000030303030500018d022a1d4217691004010805018b02180b57097805290317170b030c05040000533f444d1d363205080000007d02032b061d130265121d0f02020e0000004a0008260167021d244f052122360d04020a05020010000504010303050000006502010900070101050401030306000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem r49b109 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨67,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      19 184 0x30302000a1c01030307030006490107008101db02010700053b0105370103030800000001b50219371b0d18072d5c481701010c0501b30203000001af025347491718066b077a16600605020e050200320005490101860b401e3c3301d04b081f0a0d00073b01167536293a5901ae26012423020c0e00050c01071601051a0101a30201000003030080030305000303030003030715000d2301030319f59984e1010a8db0a90395a40303008903030516000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem r49b110 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨67,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      19 169 0x3030803000a5e01a90100065e01a80402000040283d02e4432f670755180a00000065020702e61f071d481d2c0a00000001072500062b016d1001ea157418371f446102130c0000000f024601a0412302ba03081c00074a01010600810000000002990a00050801029804020005000c0601080c01bd01000b0c01ab02010000030303030700019b02010f0012240104d7be8e8b0113a6f731c1030300890303051200120101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b111 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨59,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b110 (.cons r49b109 (.nil)))
      14 254 0x301923d1c5d580d4601020a00000001a70c090f181a5213112f31010c00001f00073a010185231e2a0f09018b161f2424010c0f000b1a015701c118221f01aa7129070d0c000965010801be010a5f01970100065f01960100065f010a6e51211c1e430d01d61533490c0e00080101050401030308003945019f6f1601af0e021d080a00000016255d018301906f4e540181040a220007210105000000040008130102890200000303028804020b00060101053c0103030067c58bb9f901488bd455aa030300890303030001909fa0fb01018298f072d50303008936a4f3d1f101449382ec07aad003030089003800050401030303000000030300000a00
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b112 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b111 (.nil))
      16 196 0x303030300051d010612010801cf0109b10401000500072a0103030200085e01050100087901d10401000400060601050180010700030300800303070001c0f1c502d2b8db02efc6f90329d806b703030089019abbbeb90103cacb15aa2a00062d010501000e0101072301089d01b9008203888480910107e4831c84030300891500093a010538010784fdd0830103e5d513c9030300890f00051d01051c0104999dffeb0103cb8dcf01d7ab030300890012000504010301000505010303000000000600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b113 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      16 169 0x662010ff702000508010ff60403000a019801084a01086801d10100067d01d004020300052e0180030303040005360100800200071401a50401000400050401030100050f010518019b010006100108250102c1040300054a01064c01291f75311402028e2115267c370c0e000601010920010181020d19351132124c0c3a030a0502000003030303080003030800000000006102010024000504010303050000005f020100000b00
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b114 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b112 (.nil))
      16 133 0x3030200062c010080030304000601830102cb0201000500080e01051601030002000712010d3501050100052f0107006f022952193224010701b56c2004010c050214000a350171020100040007040107000303030308000303080000006d0220290613440301a71903020a056b021f000908010501010504010303050300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b115 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],107,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      17 230 0x6190101050081000000000bfd0a000508010bfc02000c62010af90200054d010af80402000004381f6218018c1c790800000001fc1e232b034b0f411820180602010e230007140101836e4602284826018006030a0d00070101085f0109d3020005080109d2020008190105010007450108fb0200063301fa01000658010612010610010799020300062d01054001050d01f90401000008af070005250108ae040204000701010003030793040100080005040103010005120106e3020005080106e2040300050b010000000004a1020000030304a004029502010003030290040400001b00
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem r49b116 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b115 (.nil))
      18 218 0x3030080030306000601db01085d01185f290d5f33370254374b030c0000000422019801c44c3101bb1b035a0f040c0000003541455b018b750c3102010a000000039c49018f074b0501f4015e630a000042000e1a0106008103000f4d01074701019b02180d1c0f090c1221140202010c050197021b0c3f180a5e1114030404010c050195020500003d0d40061d1d0712019f040a000000003800050401030308000005000529016f021505300f044b160308056d0204250d1c0121150202010a0504001c00050401030305000000000003036b040100000f00
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r49b117 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],121,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 188 0x30303030505000b4901556109352a260732323601a1030c000000433b4432242246620801031c00090192012f0181110b0d0e2401ed0106040101010e1100060101051e010303080003030800256c0f420207018f2649335e01d412010e000000030300000021000f4e0101b9020000030301b8040200000d0b0732374802018f1d170219000524012c032b12111e030c6d2633040c000814010b4b713112160e36121b09010c0d000e0101007d0201000500050401030305000400
      (by decide) ⟨60, rfl⟩ (by decide +kernel)

  private theorem r49b118 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨67,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b116 (.cons r49b114 (.cons r49b113 (.cons r49b117 (.nil)))))
      16 194 0x4000a1a010182e703000509010182e603000719010901c70176cb020005080176ca04020005000504010650013d870200053b013d86040c24193c0233291706010a05010003031ec30404000003031b0008600109d10404e9020100030304e8040d000515017902000003037804020000000c00052801050d01b5020100000500052801053301072f016701000a2f0108290105010103010007260103030000610500060b01050000005f020100080009040103030703000e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem r49b119 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b108 (.cons r49b104 (.cons r49b103 (.cons r49b102 (.nil)))))
      19 99 0x3030303050006000c6e010e0a01060601030308000303080700094701018302311d1b1d1d44350508057f020300000809410c64321102080000000303082100051d016102010004000504010303050000005f02000003035e04020f000b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b120 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,4,true⟩,⟨19,1,true⟩,⟨59,1,true⟩,⟨61,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      23 125 0x52a01f10402000a440109040103030803000d0101050801b30401000400060a01071401080e0102c50200083401054801f3026024032b08716b0f050202010c0501f102071e344e0a26018257181602010c0504000001e9020100002b001606010303030307000106008101b30201000001ab020114002b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b121 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨61,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      22 207 0x50a01071801071201057a0102c104010400053601063201f50257322c4d410a300127090a0501f10203000001eb02019c2722220601c53724252101020c0501e90203002c0005240101d702440c1c2d1e100404433851250c05021200057d01800303050003030300030307004c441101930183302f272722022424010e001f0006100108010005380101bf0201000003030303070041560b403e483d01bb0127210324010e1c000530010800000001b3020100000107008101ad020112000e01010e1001030302000d0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem r49b122 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨61,2,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      24 201 0x3030303080001a50d1808063369163e230b4404010e160006710107008103000a0101050801e1040200085f010659010728010300030307050007018a01028502342c47241f22651b2f292b2424010e05021400056e018003030700030301c001dc240c029508764d3804040101010e190009540101e302010400092201c902313a1521583c080401d82401230c3a0102100501c717000621010303070001bd0201000001b50236452c186d1340323a490a0501b302031d00122001101201030302000f0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem r49b123 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨59,2,false⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b121 (.nil))
      13 156 0x30308002844033f061954472f11082424250e130005110128194a1538162402c3190d0a0c000509010102008104000b4801e70100062901e6040200000500060a01030100054001008003030500030303090007170103d10200061f01d00402000400082b010c3701bd0100060801bc0402000003030700051601080c0107040103000303080500090101060c01030303ab04010600050101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b124 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b120 (.cons r49b123 (.cons r49b122 (.nil))))
      14 245 0x303030304000752010606010501d601070004a3f4bb04ab9df503a1abcf032de506de13000965010b01890108c401d6008209eca9cf97010888d31db00303008915000746010a6401f19cfa8d0103f7c314c20a0008018c0107effbd90107e6e51cf20303008902ac98b3b7011986d333e31900066b01000002000b7c01077a0103030b0186024d09030401f05901363030010e000000001700081801a3040100000303050800084401070c0104910401000000000800052c0103030009e181da87014f97a659b6030300890303030048f6bcc88f014aed839007d7da030300890028000504010301000505010303000000000600
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem r49b125 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨89,2,true⟩],91,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      18 225 0x51a01c67d2d01a7202901a9480c2301840804010e0000001500066b010601a3010a0e010c8d04010000060008018e010b850401040005300180030303040005280108b7020300057501b6040200040005040103010005120107f3020005080107f20200051301054e0104d7020005080104d6040200000303030305006a3b355f74103c7b0e070a17000610010500810300062d01061d01019f0238106e05301303212523022002010e05019d020317000501010504010303080000000000710201000c000504010303050000006d021b390213030d0b2a05020a050200001700
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b126 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b124 (.nil))
      17 162 0x85d0100800000000004f9080005080104f80402000500080e01051601030002000712010001000a7a0106019401054e0185027706180804021f01951e0646010c05018313000c4c0112540101850231651e11164c231d27400c010c0502000014000820010181020e02154b2d0436302e2808010c057f0203001500070a010606010303070003030707000501010808010501010504010303050300080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r49b127 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨79,1,false⟩],81,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      16 254 0x1000901830113f3020005520113f20409fd020100030309f904040e000566018003030303050025731e3559037d170b12025834030e0000004d67230f018d3e0541060401020c000000002b0006018a0108019601d3020200056301d2040200003c3f0d1e1d17532501010a000000075f2003042c4419580602011f00065501056501d8363b102001de0536076c2d0801010e000000049601ba0c0805245901a10d250a210012010105180101c7040100004705010506010512362421040c0000001600060601030308000303080700080101000183023b0407020f2b051204030a05020012000504010303050000007f02000003037e040200001100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r49b128 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨59,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],145,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      13 241 0x30300800303030305000303018a393c2b261203405f365f254e071b000a6b01053c019904010300083c01073b5656491f5805080900061b0101d701a204250180040d0800000d000e36018d01000636018c040200052e010a3c0101820e08195d781a0a2127242103010e10000d770102870200052d01028604020000000700073a010606010303080003030807000c4e01fb020000030301fa0402000001960a340448051920092524010c000000030308003606171d08221f1a093537370c0000001b0f313936182f2767040a3c00100101000197022a022a0602101b1b160101010c05019502030000030305001c00
      (by decide) ⟨72, rfl⟩ (by decide +kernel)

  private theorem r49b129 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b127 (.cons r49b126 (.cons r49b125 (.cons r49b128 (.nil)))))
      16 84 0x52301071b0101910401000500072e0109990200082e01000100053001072c01000100082e010a28010303030004d706000609010000710300060b01050000006d020100080009040103030703000e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem r49b130 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      17 190 0x5450180030303000601df01093901b10401000400075b0103a30200066f01a204020000000600083c018b04010300070e019b0100060e0107240185040103000c1c011021037353360f1c100202010c0d000e3f010f4b0102e7020005080102e6040204000c1a01081b091a0624274302010a0b0007430103030800030308001e210419295e363631060a130010010105190101b9020300051401b804020004000504010303050000000000030301af0459020100030357040300001800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem r49b131 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b130 (.cons r49b129 (.nil)))
      20 154 0x5010103070200051b01067e01000002bd0400061901bc0100071901093c0102a5020000030302a40402000c000d1f0156015136040e09510a131c1801870c0e02100000000016000504010303080000050009460101a502141712120e0a06061e06240d2f060403100501a30203001a00050401030305000000019f020d1301111f050605019d02030016000504010303070300080101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem r49b132 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b131 (.cons r49b119 (.cons r49b118 (.nil))))
      21 183 0x5010103070200075d0100000000219f0600050801219e0402040006520105000d0e12381f055d1201d50b07010c0000003601a03d422401805e1a160d713303010e00000011063a700a0901a40c30730a030c35000601010b6101030301cd040100000303030308000303081100074501018502192d0f0313011e2208025e0d0c050183020300160005040103030500000001810220230c06061602181a0d08020c057f0203001b0005040103030703000a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem r49b133 : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r49b132 (.cons r49b88 (.cons r49b87 (.cons r49b86 (.cons r49b85 (.cons r49b84 (.cons r49b83 (.nil))))))))
      25 243 0x48e93e0ca86950380b4b3eba7ab02e487de8bc7c90307b801f00196030300892000050601050c0105000303050000000800050101030100084e0128fb040e0212522d211f3d0183243b250c010e050100030314bd0403000003030303000022db260005080122da0402040006230116e9020300051201e804020300051201800100061001030316b90401000003030a00065e0113870200050f0113860200064d010bcb02000527010bca0405e702183f090a1419220d010c04010c0505e30205000003030000000005e1220005180105e00402f5020100030302f00404000000007102000003037004021b00130101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
end

theorem r49closed : (⟨[⟨3,2,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨19,1,false⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  r49b133

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem result : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  change rawFangClosedBelow [(3, 2, true), (7, 1, true), (11, 1, false), (19, 1, false)] 53 4 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp r49closed


namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b0 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨193,1,false⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      14 204 0x30303030400054e018902390194160290017a060a3620100808010e05028716000501a301f7020100000306000d4c01054e0187a2eb810110928b38b1030300890e00083501050701810200000303028004020a00054e0141795d0a0290400d0110090b00064d011064010501010307000d0a465b2d01b501861833032a18181816010101121800054001080001070081000001ef025664210e123f70040c010a0501e90203000001e1023950130e6e46106f01110a0501df022f000510010a0c0103030200090101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem r48b1 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b0 (.nil))
      19 108 0x200a01060401060003030303000001ef02010c0008530101f194e3f7010eceeb37c4030300890f000a3e0101e7020347690601bf400702080501e502246003694b4c7817191817020c0501e30201cc7b0701fb5827380501a3190a05063200060801030302001b0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem r48b2 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      11 66 0x806010c4d01125501123c7f60521214019c3c23240d05010e100007360101d302000c0e0101cb0201000006000e0a01060601030307000303070700100101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem r48b3 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      11 45 0x806010c3601123e0101db02000c0e0101d10201000006000e0a01060601030307000303070700100101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem r48b4 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      13 63 0x30302000806012a4e01030301e502016a01bd76017c0c37103f0a010c0501e302031800060a0101db02010000060010060103030303070500160101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem r48b5 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b4 (.cons r48b3 (.nil)))
      13 37 0x806010c3201113a010f0c01008002000e0a01060601030307000303070700140101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem r48b6 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨61,1,true⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      28 153 0x30303bf020e0b6101844211600187211206010c0503bb0203190006200101ee01860d3133203962200f01010c0f000801a801990201000005000906010c5a01062701c5040103000a4401080001070081000002b70a00062701b6040200000500051d019d040200050c01050a0185020100000303070002830b00050801028204020005000706010303030307050032010100030300000500
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem r48b7 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      32 156 0x303030300053901170601081f01f70201a4018a019c0181100a5115060b0a0502f502031600064501070002e302038f020101ba471b10030b3004010c0502e102533003c13e06270f0240010a0502dd0205000002c30201873472620187020e740c0808010c05023f00060a0102a102010000060007010103010034010106150101dfaeaffb0116c5e73dae03030089000000000303000000001900
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b8 : (⟨[⟨3,2,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b7 (.cons r48b6 (.nil)))
      30 122 0x3030200170601055701070002e50400064401e401000644014b2604134127395d3f1008010c00000001ed0401917101bd0628131c64402018090e2200090101050d01d10401000002b50700061101b401000811010295020005080102940402000006000501010301002e010106080103030200050101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem r48b9 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b8 (.cons r48b5 (.cons r48b2 (.nil))))
      14 57 0x1c902000c0e0101c10201000006000a22010f32010510010e0c01008003030700060006060103030700030307070014010100030300000500
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem r48b10 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      13 113 0x1e7024801c93107701b1624200301010c0501e502030017000906010c6501166d012e5c5e5d0a48240c18010a0b00074f0101e5020005280101e40402000001df02010a000a1a0101d5024a200d79530c3c780f160a0502000012000e0a01060601030307000303070700140101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem r48b11 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      15 143 0x3030800000001ef0201000b000f06010c0191011101a3010a4301eb02252801962408103f02100e02010c05020000019b43750501930a470449018f2301121224243f060202140000003f4e2a01da462f030108390009520101e5021f1a1c7929223c32180c3c2e02010e050214000a0e0101db020100000600180a01060601030307000303070700180101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem r48b12 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      18 172 0x3031001d87d01a73c6e104f242103010c11000554010800000001fb020100090009060117018001cb02010004000668011d0101050701f90100051d0101f80402000001f1027b741909325e01840d334f010d0c050200001b00052e01e7023d400c2402940c2f3e170a02010c0501e502030000170010060103030303070001c9020c201001dd560a341418010a0501c702100d4343361a2d0d3b200f4a0c0501c502052b001d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem r48b13 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b12 (.cons r48b11 (.nil)))
      17 90 0x1eb025b0a1178020a24018f01010a05020012000f06010c5a011a6c0101832c0f153e0f0184180c0d0a0d00050801080100054201030301e904010007000f0c0100800200180a010606010303070003030707001c0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem r48b14 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,3,false⟩,⟨61,1,true⟩,⟨157,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      27 153 0x3f50200064c01f404020300071b01c5021701cb0d2101871845461d190a0503c10203140005730112018001072e0102e10200061b01e001000c5b0106160102cf0200064001ce0100064001080100050101052e01b10401000003030700051b0197021124714e681e4c6001900a0d0117020e051300050901070002930400050801029204020005000d060103030303070500320101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem r48b15 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨61,1,true⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      35 136 0x8018c0105a3020005080105a204020005001806010c10019b04010300062e010700020005260183040100000103008102dd0201cb05661a01a301bc2311080701010c0502db1f00081b0102b5021201d13002d33f49020b05010a0502b30203000017000901010301003c01010614017799daad0117fdcf3ec20303008900000000030300001600
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b16 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b14 (.nil))
      33 126 0x303010404000701b501e7040100040018060105370107000104008103850800062801840402030005760104008102ef0500060d01ee0402000002cd020800050e01cc040200000303070006500102a70401000006000701010301003401010c1a0103030106008100000303049104010e00070101000303000000000700
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem r48b17 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b13 (.cons r48b10 (.cons r48b16 (.cons r48b15 (.nil)))))
      17 101 0x3030303040006450101d90201000001d5025101902b113011133b42080b010c0501d302031c000a0e0101cb0201000006000a380109420117560101d70401000500111001060401008002000e0a010606010303070003030707001a010100030300000500
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem r48b18 : (⟨[⟨3,2,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨131,2,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      30 209 0x2d5aaa50101c5de0ec6030300890e001a51010801000501950102f30201a601a45f091a012a1005200d010c0502ef0203000002d50254160872190181480c1818240d0c0502d1020300300018060107230102f10a019a1601a23a1247543d0a00000003030800000002810201000003030303070001f9020100000107008101e7020192019602140f481a1519150f0d0c050241003301010007c0a4b5dff1015e9df471cf0d0008250106d2c29dd3010ae89326be0303008901b1c3f3bbc7010593d1af02acce03030089000000002500
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem r48b19 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨61,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b17 (.cons r48b9 (.cons r48b1 (.nil))))
      22 274 0x30302000a19010fb1ff95bcc90118fd05b20b000f3401ab98acc4a9e90112d504d80b000e1a0102c7edd7b897f901118304c80c00061a01097401c6898885b4e9010aa903de0b000610011c80d9a9d10110a404d8030300890303000000004f9d8ad50110f5b7368c1e00061d010386e1f50160ad0bb4030300895fe4b4b9012df5cd5990170006130115c5c793ef0102c1b79b01ebe80d000f7301076f0116d1d993010296cc13de0a000610011ccbce9d010f9e99349c0a00062e0107b8d79d0156e30b8203030089028ab29af70105f49920c2030300892f80a08ec8810129adb2568428000815010dc9bfb4a70102a1bdde01e3d10303008900000000030300180005040103030603001c0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem r48b20 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨127,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      23 96 0x140e010c41010a4f01051901d50100086301080003030800000002bd0a0005080102bc0402000500111001060401008002000a0c01130a010b1401051701f3040100000303030307000303070001eb020000030301ea04021a002b0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem r48b21 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨127,2,false⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      24 143 0xa6501150f0196124a2f07019047020a0d000701930103030803000601010501830102dd0401000002c3020724416007133030061e06070c0502bd0203000002b71f000c0e0102a50201000006001b0a010c1001f702010000030303030700030307000107008101ef020100002868273722171d3b12126c250c00000003030800000001df02013300290101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem r48b22 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨127,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      21 185 0x50601056001080100070101057501d90401000002cd0202ab5e2a0b01a02a1d2c080502cb020318000a2d016a15523502820d36160e122d0936362409060201011416000901840102b70201000006001b0a010b1701028502000508010284040300052d01030307000303070001e502a02a1a0501a15f112601b40a0000190006270107230101fb020300052001fa040200003f07370b2f436c180c1f29490c1200050801080100050b01030301e904010600230101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem r48b23 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨127,2,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      29 156 0x506011b59010801000501a3010381020300053401800402000003030800000002e102713c3201c53f34240548010a0502dd02302f713301842e250137120a0502db0205003000180601071c01028902451c0101a00e7d244824010a0502870203000003030303070001ff021a042a2416201e3901180c01910c0501fb0203000001ed022c33521f1d01863123160e24010c05024700370101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b24 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b23 (.cons r48b22 (.nil)))
      16 62 0x16100188092f02841d240c30134d2e030e0000130009420105e3040100000600280a0106040107000303080500070d01030302f704010600170101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem r48b25 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨127,1,true⟩],157,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      23 127 0x11164210019024472401010a00000e0007160105080185040103000b01810105018f0102e50200064301e404020004000f0c01008002001b0a010b1701028b02000623018a01000623010604010701000d19010281020005080102800403000511010303080003030800000001ef020000030301ee04021500250101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem r48b26 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨127,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      20 200 0x2824e3812272101234004042202010e10000901bd0102dd022866391732253c0805170c010c0502db020300001700097501c50201000005001b0a010b490118270196141c180c241a2f0a00000044151a4f54019f4503510c0c010c1d000b7301028f0209195b0c121a0802360701010c05028d13000e4801028302261e01b1052a1e320108050281020300007c225c4101ba0f501c240d0a00000003030800000001f1021627662b1b2a035c01010a0501ef020300000303030307000303074700220101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem r48b27 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨127,1,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b26 (.nil))
      16 155 0x30301c02f0c40019c18111f18540c010c000000001500095b0106bb040100000600250a01052d010700030307001b02e6031437050c070f0812190c00000028636c0178380c0301010a2200080c01030303080400072701038d02221c013c1a663709100f01010c05020000092c01a2696301523218010a2000091f0102eb02019d095202042b0f31020606030c0502e702031600170101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem r48b28 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨127,2,false⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      27 199 0x144c01080100052101038f0200062d018e04020000352d1d46077703062d24113006020e14000a5401ed010005080102ec04020005001806010744010848514e3b055001ea0c181e070c0000003301d910018a3b073239660201010c2000096a01028f024c600d200923601747030a05028d02031300084701028502310d0b5316223e1c440d0a0502810203000001f302012a03770a5e14420c3018162400051301f1024b240913664208042419230a01020e0501ef0205000003030303071d00320101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem r48b29 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨127,2,false⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      29 154 0x185f017b480a6f7b60120507124e01b202010e100009019f010397020006600196040203000572010501860102f3025e6c2e1f1749010a4934340301010e0502ef0203001800180601081f010700810293020431433f1001aa531b013018190c05021600082c0101276201bc1e2601ab500112126b25010e00000003030800000002870201000001f50201000003030303072b00360101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem r48b30 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨127,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      28 193 0x4601800801d80b394c36362103010c0000110005040103030803000c2301b1040100000a4606132d075b0196281830221a0d0e1500090101055f01890401000002f90244019070622930180d1327311e06010e0502f5020300001f00052c01dd02038738140c3c31233413020a0502db0203000015000906010d3d01029f02000617019e01000a24010107008102930600050d0102920402000001ff080005080101fe04020005000906010303070003030800000001e902010e00310101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem r48b31 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨127,1,true⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      29 185 0xc5e016f22019801ac5f250c24230145040c0f00072c010303080300050101072801bb0401000001e004414c02a51e0c051f390f2301010e1600050c01080100052e01000002000508019104010004001206010e4c0106008102a30201000800083c0107008102970225323a77510f180d0a020a05029502030000028302382901c70e3f01910a2204010a0502810203002e0007060103030303070001eb023102390348050827180f69010c0501e902031b00370101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b32 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b30 (.cons r48b31 (.nil)))
      17 75 0x30302000b0601124801060a01bd04010300072a01930401030006220109010115630103030200183d0107ed0200060801ec040200000500180a010a060103030303070500140101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem r48b33 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b32 (.cons r48b27 (.cons r48b25 (.cons r48b28 (.cons r48b29 (.nil))))))
      14 36 0x70e010922010e3e01030300800400220a01060601030307000303070700180101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem r48b34 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,3,false⟩,⟨61,1,true⟩,⟨127,1,true⟩],223,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      28 163 0x72501dd01000749010a7201d10100060801d00402000572010c2e0105720193018701d101812d290718791716030c00001200063b018d0201000005000a060103030303070002e70800083a01174f1856031101ea25111f2a0302020e1000050801080000000400050d01e10100052501d9020200051801d80402000002d30700081801010700810000030302cf0401000002c3020100000303071700320101000100
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem r48b35 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,3,false⟩,⟨61,1,true⟩,⟨127,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b34 (.nil))
      24 162 0x30300000303148304010a0006590113d502000501890113d404020400064b010fb10200070e010533010af30401000006000f0601072d0103034b76357801a837360b093f0c0903010e12000b2d01053401e70401000003030303070001d611562b060625470d2315030c0d0e000000001f000d1d01059b0200050801059a0402000500050401030308030009140104b1020000030304b004020b00250101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem r48b36 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,3,false⟩,⟨61,2,false⟩,⟨127,1,true⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      36 137 0x6220106a90200061401010400810400086c01050100050e01086e01049104010000060009010106550187020200054b0186040200000104008102fb020c00053201fa04020000030319191f6b7d02ab310701c01817020c0000003b201b02dd235e01ba09082400090101051001ef040100000500050101030000030302c704010900450101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem r48b37 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨61,1,true⟩,⟨127,1,false⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b35 (.nil))
      15 104 0x3034bf30401080006240117a10401000006000701010301000a01010c51017e2b3f6668074f0a40210a0b0005140102d00296220a0e1749073920035e0c00000012000a230131db020000030331da04020b000a10012fc10401040009010100030300000500
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem r48b38 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,3,false⟩,⟨61,1,true⟩,⟨127,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      36 124 0x65301000005d7040005080105d602000815010700030304bd060005080104bc0402000006000801010634010511019d0401000005000513019101000613019001000613010103008103850600060801840402000005000501010302d70238424d6646122601802c4c301e02010e0502000003031a00450101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem r48b39 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨127,1,false⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b38 (.nil))
      25 105 0x30303030400063a01170601082801ba146b01e6260e4410700a0011280108ab0401000003030303070001d73f03380d01a8785a26110a190007430108390107930401040018010106150101f1eda99f011dd2dd45c1030300890f0006080103030200050101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b40 : (⟨[⟨3,2,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b39 (.cons r48b37 (.cons r48b36 (.nil))))
      23 60 0x634013adb041db102010003031dad0403000f001806010612010532010303079d0401000003030303070d001701010a0c0103030200090101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem r48b41 : (⟨[⟨3,2,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨61,1,false⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      25 138 0x52e01abe6cf013ac60ec20800062e01030313e4e699e5010399ec26b503030089000013000c2d0107c0d7b50139860eb603030089030317deada313e6c3e102038fab26950304008900000024000f0e0103030200062101030303030300000008f1a08d0131920df2030300891500061601070a01010081000003030600010400810d002d0101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem r48b42 : (⟨[⟨3,2,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨19,2,false⟩,⟨61,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b41 (.nil))
      21 143 0xc3b0108ddfa91014dbd0fca0900083a011289bcef0ff7fde10fc1a4ab03049eb0299c030300891600073701067601072d0109dd910147fd0fac08000a33010d87c5b8b50103f7ec28ce0b00103301073101c9910143fd0f9007000515010529011ee8ebe8c90103dbee2883030300890f00061e0103030003000b0401060003030303030003030a00250101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem r48b43 : (⟨[⟨3,2,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b42 (.nil))
      17 117 0x72901cfef87013df80d9703030089030303001000076c010968010c4c01089804f00082030303090005320109e2fadcc1df08fe9a96e1d10baa8689ab9b03219909ea030300890fd1b5d7830104f6e12aef030300892a00061e0103030003000b0601060003030303030003030a001d0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem r48b44 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b43 (.nil))
      12 213 0x3030585f7eb0169bd10f4030300890f000632010b87ac8beae106fbe9c2afef06938fb3d7a50326ee0aa10303008917bcf6b8fd0105e2b02cde030300892a000a5e0117edbeb50120ed09b803030089019f8ecadfcb31a5a4fffd7db2b7c0cf031a8308b30303008956a7b8d504c3d9f8eb0afe8d91e10301b699169c03030089003f00094d0102ee02e40082030308000e49010197c393e50140e80da50a00081d01081901030306b5c8bee90101aff715f3030300890303030003031700061001030100050d01080a0103030200070101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem r48b45 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b44 (.nil))
      15 264 0x2c3daf58b014ae70df40a00081d01061901051b01f7dcfdd70101cb8716f50a00072a01062c0105060103000303030302f702df008277f9d8dbdde9010b8db13cd0030300890303031f000908010a0194010501a401d499f5016bb21188030300890c0006320108afd597faf30188a2f5c0fd048ec9c1f6ff0328de0aad030300890dc09cd787010686892d92030300892a000a770113d99a8f0122b809c20303008962f9d582c10185fdc1ac9f2cd4c0b9b5031ba408bc0303008910c394b8a705fb84ee9914cd82ef930301bf8016b603030089000003034300062c01038202e70082030300000303010700810000030302df040118000801010a0c0103030200090101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem r48b46 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b45 (.nil))
      14 219 0x303030309b905a400820303030d0007370105af94a0aab904c2d18ec99708cf80d4a1dd032bee0ad30303008909c7b1addf014be20dff030300892900062a010a01a4010ee7ffa10126dc09e50303008903e10f00060801e004020300050601064901c30401000072f4d9b18360ccc5a7bd2099c1e2bf031ced08db190006210106580117878a84d50db98bf09b168b98d6990301d6dd178715000a3501050c01c002f30082030300000303039202e2008203d8d1b8c3019299f0ad02f2c6828f030bdf903d81030300892a000608010a06010303000000000600
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem r48b47 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨283,1,false⟩],285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      23 262 0x3030380a1b90167c412ba0b000601dd01055b01a1c7d0a6a301bfabd8bbcd06f6f9fbcbef032be00b9903030089069d8b99c5014bc90edc2400051f01050b010c01e60104e4ecaf012eaa0aa609000601a501030304d30400061501d20100073d01057c0104cb0200061b01ca040200000500051101bd04010300051e010004950300060d01940402000004870208000563018604020000030303f00398008203030f00180101065d010eda96c8c717cda4c9d90fea98c6a3030280f918a015000c3a013a9a849dcb011dbe089b03030089030300000303049202f900820387cc83f101bf8fc8df3fdac2f5030e86d240950303008932000608010806010000030300000600
      (by decide) ⟨142, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b48 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b47 (.cons r48b46 (.nil)))
      16 152 0x788c2d3d2012484080006350127eef8c902bae7a2f768f7e0fd033e9f0c9b03030089160009019101091b016cefb9ef0123cf09a60900092501070401060100094401028d9df2b1d9012c920ad70b000723010524010a3f01030330f2bcb0a50101daf0179103030089030303140009260103030300030377d4a3a3010bfc903d9a0303008914000608010a0601030302000f0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem r48b49 : (⟨[⟨3,2,true⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨277,1,false⟩],279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      24 209 0xfe8a5890131ae0ab40303008906970f00061101960100082201068702000508010686020008220104ef0200061101ee0402030006230104e7020300051201e604020000030600051101071801d70100061801030100060a01ab0401000005000508019b0401000003030484039f008203030f001e010106580112f3c584c112e08288cf0e85c996fd030291dc18c115000c350130e0ebeec5011fb408a60303008903030000030301b2a6d4ff0392e2edb10294dbd3bb030efc8940ed0303008900000303310005010100030300000500
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem r48b50 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b48 (.cons r48b49 (.nil)))
      12 157 0x30305e8fdc70165b712d3030300890f0006340104adf193eaad06e8c59b99e305b5deb5a9a1032ba40ba9030300890aa49fa0f90106b6bb31ac030300892a000601010e62016f9dbdc1014af20ee209000a21010301000b470125dfecc68301028bf618ab030300890303031200092c0103030300030304be02fb008272c6fbcd010ed3ba40b2030300891a000608010a060103030200090101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem r48b51 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b50 (.nil))
      14 256 0x3030200093d0193d2d6068ca2d706d7cca40330b70a90100005018201b8ad8db96afaf9b323d3d3910353d40da70303008915000901df010804010003030695e4c50163cc12ed03030089100006340107f7938d96bf04d691d0d8f107dbe2c392fb032b8d0bb90303008911acc184e30106b38831f226000649010c0186010d9b988b0133970ac3030300890183f1b50185aedb0185d4c90328c509af0303008916d0d293f303bb9bdebd08e3e399ff03029be918e437000c3b01409ba3e2870120c808b203030089030300000303058d0385008201a6c395e501a78bd1ab02cebbc0b9030fc2e441c90303008933000608010a0601030302000b0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem r48b52 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b51 (.nil))
      13 165 0x2bfe6890147ce0bec030300890d0005018b01093c010bcdedd908a4fcb902e1d493033ad40aed0303008940a08cb97f83c1bf2aabeb950365a90ea1030300892a000973010504010303060001b8dbf8810148c60f0d000b290103000003000b230102cd02a700821fc5b7d59b0102bb9c19b90303008903030318000926010303030003034cc99f8501119ec443aa0303008914000608010a0601030302000b0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem r48b53 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨229,1,false⟩],239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      35 197 0x48b95f10146990bb90303008903032b8311000508012b820200082901030100052401030314bb0401060006650110f7040100000f9f08000508010f9e0200071f01054a010ec304010400051101030993030005080109920200081e0108f70200060d01f60402000008c5070005080108c4040300050901030007bb020500050a01ba04020300066b01078b04010000030305bc03eb0082030310003b010100109980cef106dba781ef08d7e19d9d0302f2d61afa03030089000000000303000000002400
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem r48b54 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b52 (.cons r48b53 (.nil)))
      13 175 0x30307a3069600820303030b000701820105f4ade0890105b8fa36a30b00064301000002000c01b00123a585b5012cd60991030300890d000830010c9a03c0008202889ec78f5896d3a102898edf8b0315eb9547aa1a00186501030302000604010601000731010001000c23018702b200821dbeabd39d0102f1f31ab1030300890303031700092601030303000303598f9acb01149da745e90303008914000608010a0601030302000b0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem r48b55 : (⟨[⟨3,2,true⟩,⟨7,3,false⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨211,1,false⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      30 216 0x5ffc48f01459e0bf609000801b901065b0133ab040104000622012ee702000508012ee60200071101031093030005080110920200081e010fbf0200050d010fbe040200000ead08000508010eac04030005090103000bc502000003030bc404020d00065a010ad704010000030305f804800082030310002401010866017a8485af08b9be8da102e8bfaf8b0302f7b01c8b14001040011ee4a9b6d3012d8b09c103030089030310000624010dac03e9008244e2e889018d9cabc7019bdb85ed031680884aa7030300890000000003032400070101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b56 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,4,false⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨199,1,true⟩],319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      27 225 0x2bc1324732716101f018d150c00092101e10100062101e00402000054125f01c67801b30d060a010a12000701cb010993020005080109920402000500091b0108a9020005080108a804020005000f3101051301f30401030008130107910200050801079004020005000906010303070300072201030006bb0400060d01ba0402000006a1070005080106a00402000003030080030307000000030305f1040100003e99fdd701cbc890d901aaabeef30301a6ca17890303008901c787a2a7f2bd0296b5dfdfc3d302a6a5b8ead3f1030ea8b44cc2030300894f00330101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem r48b57 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,3,false⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨199,1,false⟩],259,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b56 (.nil))
      28 172 0x3030e80048e008203030a000b4b0105110139ff020005080139fe040204000a1c0124b904010400056701050e011db50200060e010641011af104010005000f08010701000958010cef0200064301ee0402000009019501c741125e583917041c010c1400076c013001c73b302c0181714808010a0d00055a010301000d2d010cb902000508010cb804020400053d0180030303000bd902000003030bd80402100029010100030300000500
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem r48b58 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨199,1,false⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b57 (.nil))
      27 186 0x30337bf11ba06000529010301ddefb3cb010498aa3a9c0303008910000a01bd0106480105cd03d80082030303000303030327931000050801279202000c1b0123bf040100001e8308000508011e82040200000303030900050a0113ef04010400064d0111bd04010000030306a5048f0082030310001401010a3f010eabaea79b03a7c5e1d5018d97a0c70302edb41cf50303008919000c220108c5a9accf012cad09e6030300890e00060c0108080105010100030300000500
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem r48b59 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨193,1,false⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      25 178 0x6010103f781eaed0103e6e83b8f030300890f000e01c30109bff3c50140ec0cbc090006018101060a010901a101030020ed020000030320ec04020d000649011ae704010000030306bf049800820303100012010108620108b9d199dd05dbc6eabb01f3ecf8e90302e7cb1daf1500103b0101abbd82a9012b9e09f90303008903031000061f0101e7debbab01d688ecc5028e97be970315e5dd4dd9030300891900080a0108080105010100030300000500
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem r48b60 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b59 (.cons r48b58 (.cons r48b54 (.cons r48b55 (.nil)))))
      17 144 0x3030303060500064f01d7e6910159c315af08000838010e97fac2df0104f2d638c50b00066201000002000806010c56010289eb9e015cbd0ce70900062301030303030009430107faefb203aefdd404b882b90350be0c8003030089030302d1c3f29102f6868b9f7cd7aeb503018b830fe2030300892f00060601000003030005000504010303060300140101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem r48b61 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b60 (.nil))
      17 120 0x3030200082101089fcff6880101a6eb0fe30b00073701060e0107040106000303040006230108250102fb02d60082078ad6a0ad0102ebad1dc21100072e01063201070801030100052201030316fb04aa008243cd98d4d6bb011682f84e8d030300890303031b00090a010e0801030302000b0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem r48b62 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b61 (.nil))
      16 133 0x303208410a60082030305a5c4e4e904fdfe8c8701d4d4d9ad0301a9c215b80303008923000f7701070401060003030400061b01061d010ebfb2d4af0102cfc91f820b000734010b420103030303000528010f8705920082030315c3058c00823488b6cfe5b90114acc05288030300890303032100090a010e080103030200090101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem r48b63 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b62 (.nil))
      17 112 0x3034eac40a906000a1a0104bc048a0082030303000303068904c700821200082d01030301c4dd06cf008209000e45011ad0829b830125b30ae90303008903031000061f0101a5a7899901adf3e8b701e286a1bd0313958354c6030300891900080a010e080103030200070101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b64 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b63 (.nil))
      16 142 0x50101030600030306060009480105f3eab50135c60de9030300894cb2cfab874cb3b3fbb94cb3c88bc30328bc0ca7030300890380c29de109f2a2e1d703a68bcb9d03029ba820c7030300893e000e4401228907850082030308000624010eb806b2008201a5bf8ca770f6e88901c7c9be83031292ce5692030300891e00080a010e080103030200090101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem r48b65 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b64 (.nil))
      16 106 0x303030301c0a9a7d30102ead214c50f00072b01060e01070401060100062501051d0113e3b98c87010285b421b60b00072c0108300105060103000303030311a207a8008240c6ace2dfb10110dfae58b7030300890303031f00090a010e080103030200090101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem r48b66 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b65 (.nil))
      18 188 0x30314aac0cc833de9f18ded14cdfb84cf0373f8249918000c6a0104f48883fd0101de9b28d6030300890f0005230182018acecc956bd5f8fb65bde8a9030987a35fe403030089180018018801082201308ec8f905fee7db1893aa8d0301b6e41baa0303008916000d60010504010303060300051d0109c4d6c7bb0101c39022ed0303008903030312000829010506010300030303030df308b0008203030d9d850a8300820303031800090a010e0801030302000d0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem r48b67 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b66 (.cons r48b19 (.cons r48b18 (.cons r48b40 (.cons r48b33 (.cons r48b24 (.cons r48b20 (.cons r48b21 (.nil)))))))))
      18 109 0x3030583040100000a001c0a01162801062e0100800200070c01072001070003030705000b01010a39010501010301abef8d9b81011c8a05fd030300891000061c010614014cd0c9fd011ff5fb44fb030300890e00061101030300030005040103030603000a0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem r48b68 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      24 115 0xa500132510a5d241e1a02031718010c0008250103990200062d01980401d3020300000b3401a71a0b01150f1803210d0c160007740102ef0200062301ee040200040017370102c3020005080102c204020005000d0a01141601008002000e0a010606010303070003030707002a0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem r48b69 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b68 (.nil))
      24 151 0x140e010c6e01097c01060c01a50401000005000621010783041b113c29061808010f101a0203020e050100030303c1040300001d00050f01fd04010000000005e9090005670105e80402f5050005670102f4040400050011100106040100800200160c010c0a0106040107000303030308000303080b00051a0103b5020000030303b40401df020100030301da04041500250101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem r48b70 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,2,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      29 158 0x52a010675019b3a180e1d0658019225240a0c00080101061401c70100093601054b01052a01a9040100000e283d53200c06150f12480a2c130e1400050801080000000400052c01fb0401000400083801d302567d0d50671e065218030a0502d1020300001400051f01cd010005080102cc0402000003030800111601a90201000005000a06010303030307000293020100000303070f00340101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem r48b71 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨103,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      23 128 0x222601981c3d362b060201ba06010c0f000b010105080195040103000e3101000002e70201000008000c1f010800000002e1020700055701e00402000400100a010b2301052501b9027956143b2d3c24790b0d0a0502b70203000014000a060103030303070002a1020100000303070000000303029d040118002b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b72 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨103,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b71 (.nil))
      22 133 0x51001bf040100000107008100000b000515019d0401000006c9070005080106c802000c1501050100067e01050100057e011b0a010b2e0102a5019265393c1932246030240d0c0f000b0101050801ed04010000030307000604010700030308006e1501e51a323d500162010a12000d180103cb020000030303ca04020b001f0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem r48b73 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨103,2,false⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      28 135 0x83701000003df0400064501de040200004602ea02440101ce2f5103190a00001400075701050801a5040103000d1d01056e0102ed020005080102ec04020005002706010303070003030800000002a502010000029f02029c10018c2f1b130a0408050a05029b023e01fa2148281d172d06020a05029902050000010700813b00330101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem r48b74 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨103,2,false⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b73 (.nil))
      24 94 0xe480130018233791361084c101c1030540a02011012000956010aaf02000508010aae0402040006120108430107f504010005001b06010303070003030b371658029e2439330f2724130c14000d13010303048504010600250101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem r48b75 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,1,false⟩],135,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b69 (.cons r48b70 (.nil)))
      21 90 0x160a0114540101070081000007d70800062301d60100061b01066501069f0401000005df080005080105de0402040009120105460104fd040100000600120a01092e011c01010712010501010307000303070600060101000100
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem r48b76 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],229,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      22 150 0x901ca450b01e779241014010a0d000b01c30102ed0200067601ec040200056e01202001140a01070c010d6201135f34034f01866f2123014812090a0e00000000140005040103030800000002a5020000030302a404020000029f024b4f261e5a0908070d031c0202010e05029b025b0d09331710081701151a020c0502990205000003030080030307000303074800260101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem r48b77 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],173,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b76 (.nil))
      19 124 0x303008004001b0a0117380101fd4405060c2d0331080a000b7201048502000508010484040300051d0109510106270107230103df020300052001de040200001f18364508043c19171205020c1200050801080000000400050801a5040100000303030307000b000608010080030307000303070900200101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem r48b78 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],225,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      24 120 0x303000002fb06000e4a0108010005018b0102f30201ed0a15011d02162802010a0502ef02030000030318001d2201c70201000005000e0a010606010303070300060a01ad010008270102a9023310140e6b1e1232060820210c0502a50203000002a302010000029f0201000003030726002a0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem r48b79 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b78 (.nil))
      20 107 0x50801bb040103000c19010000069d0400050801069c0402000006001b0a010b1b01010700810493060005080104920200113c0107190103eb0200060801ea0100081b0108000303080500051b0103af0200060801ae040200000303030307000303070e00220101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b80 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,1,true⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b79 (.nil))
      18 113 0xc0a01060401070003037232261a3f017110080602010c000000001500090e01030303030805000859010601010f43010b8d040100003603520a334b421c020f000b230108d9020300052201d804020000220a3601941f0701841010010a12000d1301030308ab04010600110101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem r48b81 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,2,false⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      28 117 0x303080300063a01f50100061701f404020300067c0101070081000003b70800060801b6040203000d1e01075901000100063401f90401000400240601062f01051b0102ad040100003107018d680c0601591f05091506010e00000003030800000002a50201000003030303072a00340101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem r48b82 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,2,false⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      31 150 0x303010604000601c00104af0200061701ae0402000a01a50106008104830500050801048202000613010800000003c10600060801c0040203000f3201810208407b583a54070c68100c010c0502ff021d60583b353962210f310a0502fb02050024002406010b250102b10201000002ab022e01cc1f733011241a2a0102020c05020000030303030700010700812500390101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem r48b83 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,2,false⟩],143,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b81 (.nil))
      22 85 0xb2e010511010be902000508010be80200061101000008df040005080108de0402000500180601072a01120b03018e284f210e018f13482412130e11000b18010303049f0401000003030303070d00260101000100
      (by decide) ⟨71, rfl⟩ (by decide +kernel)

  private theorem r48b84 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨103,2,false⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b83 (.cons r48b82 (.nil)))
      21 55 0xc3b010817010ce702000508010ce60402000006000501010301000c3101030309a1040100070019060103030303070500260101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem r48b85 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨103,1,true⟩],197,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      30 161 0x64b01491901bd2b018c040d23170d24250c0000003f1a783d6e4b32130d203c050c1f00050a01000000030007740104a3020005740106008103db0500060801da040203000e16010508019304010004002406010737010939580c6c52300e6c180c01840b020e1000050801080000000400050e01bd04010000010700810900051301b50401000003030303070002af020000030302ae04021600390101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem r48b86 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨103,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      30 145 0x3030800010600810000000b00061601e501001016010508019b040100040024060107480102c3026819241f413e39580810200c0c190e050200000107008102bb0201e337753001090e1003060a0502b9026501b4471a570f0227180e08030c0502b70205000003030303070001880722050c01bd6f180c790b0d0c00000003030800000002b302016400350101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem r48b87 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨103,1,true⟩],147,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b86 (.nil))
      26 167 0xb34010f140111e30401000006000501010301000870010bcf04010005001806010758011b01893601b457600c0e3a180c010c00001100065d01f9072801bd019e402c24091b220d000511017a01c107082e7c4c2d032806030c0e000510010000000300053301093501e9040100000303030307000283077909074824170130244203040e00001d0005040103030800010600810800080e01030304b304010600290101000100
      (by decide) ⟨73, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b88 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨103,1,true⟩],147,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b87 (.cons r48b85 (.nil)))
      25 111 0x50a010a5f0109550101995601f4191306360202010a0d000b0101061b010ff70200061b0100000ae70400054f010ae60402000500050e0109af0200080e01050801bf0401000005001206010303070300090401030308030009140104d7020000030304d604020b00270101000100
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem r48b89 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨103,1,false⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b88 (.nil))
      32 99 0x30302000c230113d7020005290113d6040204000635010cb304010005000b0601070002000501010304fb020400050c01fa04020000050006180104c1040100000600050801ef04010300050601030000030303a30401000003030d003b0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem r48b90 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,3,false⟩,⟨61,1,true⟩,⟨103,1,true⟩],285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      23 163 0x69102010000060010018501059902000508010598040204000a66010800010600810000000004d5020d00054701d404020000024302a8451e0c133f0e01b40c120005230142194542280e6a50032d100808010e0000003d040571620288161a2a0303010c20000d4c01030304c104010007001306010303030307001bfdeddb0105fdcf2eed0303008901ebdddda8c10171d2e301cc9c0303008925002b0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem r48b91 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,3,false⟩,⟨61,1,true⟩,⟨103,1,true⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b90 (.nil))
      26 216 0x30302000f1a0105018d010b8f02000a018d010617010303070008870207000501a90186040203000870015a5b5f0f5c102a27504408050c0d00070101053b01dd0100063b01dc0402000055070301b201b61a01ac3b0d0e0a010c0000003747172e7f0193306808010a240007500101060081000000000795020b0005120194040200000500054a01f5040100000303070800052d01377501e21a563002461a4612070c0000006e14413f210601980b018708040202010e2200070a01030308030009140106d9020000030306d804020b00270101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem r48b92 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,3,false⟩,⟨61,2,false⟩,⟨103,1,true⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      42 106 0x303030304000a60010abb02000508010aba04020400083d0109b9040104000a230108d302000c2f0106a7020005080106a60402000003030800070c01c30100060c010000030305a9040100000a000901010301bccaf0d50101eebc1a93030300891000510101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem r48b93 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,3,false⟩,⟨61,1,true⟩,⟨103,1,true⟩],239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      34 169 0x3030303070006000801010e29010cf90401000006000817010bb902000508010bb8040204000614010080030304000639010aa504010000060005010103010300810791070005080107900402000003032d01917702820f0120403e030a15000508010827010693040100007f3d02b5486907100f511309050c1400050e010000010300810600061d01030305f30401000023d4d2a7012ced0b8303030089030317003d0101000100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem r48b94 : (⟨[⟨3,2,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨103,1,false⟩],135,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b91 (.cons r48b92 (.cons r48b93 (.nil))))
      18 147 0x303020008500105018b01073901669ca1f70119c99f4d98030300890e000808010820010667016ad10435ab020100030335a804030e000c3501082f011fff02000508011ffe040200000600060101085701123f0103030703000537011bf3040100000303070003030c00051101d30401030006110117930200000303179204020b00080101080a0103030200070101000100
      (by decide) ⟨67, rfl⟩ (by decide +kernel)

  private theorem r48b95 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨19,1,false⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b94 (.cons r48b75 (.cons r48b74 (.cons r48b72 (.cons r48b89 (.cons r48b84 (.cons r48b80 (.cons r48b77 (.nil)))))))))
      20 98 0x167801070c01f704010300084e010aad0401000008070006680108010007680107f5020300053201f404020300057101800100072c011e0101110a01060401070003030303080700051001099d0200000303099c04020b0019010100030300000500
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b96 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨101,2,true⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      29 170 0x3036901e3333e01ac2409090123440412130e13000b01c00104bb020005080104ba04020000030300000a00050801eb0100091a0108740106008103000508019f0401000400240601073c0102c50201000003030800000002bd02141c0725283a1848542418310c0502b9021901b2392136540c161a1206050708040110050400000303030307000107008102b502712601a05d21180d0c480b01010c0502b302035600370101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem r48b97 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨101,2,true⟩],147,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b96 (.nil))
      22 172 0xc019801064901138d0200055701138c040200050007300112e10401000003030f0192600416444501e414050a15000514012748413e4f2c34045424300c0c010e0000001200067e01127f010c850200050d010c84040200000aa508000508010aa402000811010889020005080108880402000006000f0601072d013c0a576e613542050706121212246c01101100091b0104f3020005080104f20402000003030303070b00260101000100
      (by decide) ⟨73, rfl⟩ (by decide +kernel)

  private theorem r48b98 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b67 (.cons r48b95 (.nil)))
      19 267 0x668010501a301f4f3998805eec5a7bb03e8dff1c3048bcaebf00461a0098c1800062b01060002000a27010481ebf9ed0596859c8b0394c1d7b504838789ac04578e08e20303008903031f000701cb01050e010303030304000e01af01079597bb0104e3fd1e9c030300890e000601950109eaa4a8c50123db834ff90b000a510102a7889d01029ed610ee0a00083d0101e1e9020000030301e1e80470fd020100030370f40404000027a0ca9f0112f5f031e4030300891be4a3a1c4a9010184b9960183dc0303008939000a400104c2ad8acb010fd6dc2ccf03030089019beaa9c1df0107bca9f702dcc003030089000000002500060601000000030005040103030603000c0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem r48b99 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b98 (.cons r48b97 (.nil)))
      16 195 0x30302000901d601821bb7fdf60108caca1db8030300890f000606010604010301000b01ac01062a0109d6cb84fd010181d20a9b030300890f0006018d0103a3ab86d88901209c07e0030300890303110008170117a295b1ed0123f0e459b9030300890f0008550108dec5b2850102a2a212ef0b000816010ed2df9082f1010191e1ae0193af0e000a260101f7bf97e30111f78431f6030300892e8ca08b970108c5dda90385f4030300892000081301030300030005040103030603000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem r48b100 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      25 93 0x4a5020005080104a40200177201053701125c01050801ed040103000d3e01dd0100062701dc0100062701008002000b2f0105040103030800000003cd0800060801cc0402000400070a010606010303070003030707002c0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem r48b101 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b100 (.nil))
      23 106 0x303008004001c7801024205161808486d05070a0b00080101050401030308030007660105e3020300051e01e20402f5020100030302f10404000e000d3f010303058f0401000004f90a0005080104f804020005001b0a01060601030307000303070700280101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem r48b102 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],241,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b101 (.nil))
      21 186 0xe2001140a01070c010d0180010001000742011b043f03134d06010b0c5e030c00000f000f3e0109890404cb0500063e01c404030000281a4b430b010c1e201609041100084a01540b03023628085739010a000b4b01062e01a704049d02010003030493040300000303008003030700030307007e190338030d5709010b06070c2800051d01080001a52d131d1813100d14050a0e000d2601030307d70422040150031d011916310a050100030303eb040319001f0101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem r48b103 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,2,false⟩],351,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      34 92 0xc2d010c4702903612210320282103010c0e000508010800000300062201d901001c49010513019701000a270104830200050801048204020400081401010700810400050801f1040100040019060103030303070500400101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b104 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,2,false⟩],273,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b103 (.nil))
      23 187 0x3032b5769131d102d0211140b011e030e11000a3c01ff0100060d01fe0402000009c30700062f01c20100083c015915231321243e06022610150c0000001000051e01095e01098d0200050d01098c04020000088b0800050801088a04020000060009060109510108010005280106c5020005080106c4040204000836017a372b01a913031533240d050c06010e1000092b0105db020300050a01da040200000000030305bf0401000e00070601030303030705002a0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem r48b105 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,2,false⟩],221,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b104 (.nil))
      21 123 0x3030303008000000000028f9d0200000303028f9c040187cf02010003030187ce04040024000d0a010e1c01081e0113e90200071e01071a010614010303070300062d01e7040100000303070003031a290a019d26010f0c640e02010c1900050e010000010700810600060c0103030b8f04010600210101000100
      (by decide) ⟨110, rfl⟩ (by decide +kernel)

  private theorem r48b106 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,1,true⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      33 153 0x86c01055301d9020e551e2201da0d0b242547060402010e0504d7020317000535010814010600810300051701b704010300082e010107008104a10600061701a00402000004910201000003030700048d1100050801048c0402000500180601081901030800000003df0700060801de0402000003030303070003d7025c483b30040b0108180f050416030e0503d3020322003f0101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem r48b107 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,1,true⟩],279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b106 (.nil))
      30 159 0x50e01f70100071801050a010ab1040104000649010989040100000600090601083f01e62233160b3d2770106c24010c0000003e07194364092f200206202020010e1f00060101051801082901079502000a29010106008106990600050801069804020005000e3b01f70401000400130601030303030700226a4e680d1f22019408000012000504010303080300070d010303058104010600330101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem r48b108 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,2,false⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      38 94 0x5cb020005080105ca04020005001206010c1001ef010008330107000200050801d304010300050701bd020200051401bc0402030006140108200103030485040100000800061201050801fd040100000500050101030100490101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem r48b109 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,2,false⟩],271,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b108 (.nil))
      28 124 0x30302000801820111e90200084c0100000f8b04000508010f8a02000c1d0101050081000000000d930a000508010d920402040013520105280108b102000a3601711b19040b01cc0187392b6132030c0f00070101060e0107890200060e0100000000030306df0401000b0013060103030303070500340101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem r48b110 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,1,true⟩],235,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b107 (.nil))
      23 92 0x1429011b9102000508011b90040200000600110a01052c010701000511010e8902000508010e8802000615010700030300000d8d08000508010d8c040200000303080008040103030803000f150103030bc7040106001d0101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem r48b111 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],397,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      26 101 0x303080001070081000004d7020d00051401d60100066b010d1601bd0401030012570104a70401000500210a01070c01091901051501f5020200051601f4040200000303008003030700030307001100050801ed0401000003030303070a00300101000100
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b112 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b111 (.nil))
      22 77 0x3030800010700810800067201030306b104010600153b011727010800000005ab060005080105aa04020005000d0a010a0c010080030307000600060601030307000303070700280101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem r48b113 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],271,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b112 (.nil))
      23 165 0x50f01f70401000000000fc10900050d010fc0040200000dd9020900050c01d801000a25010db102001025010c890200050186010c88040204000843010b010007430100800200110a010b2d012c54018b173706060e0b540a0c00050901010700810400062d01030307eb0401000003030a0006040107000303080002421c322a102607096e3c18120402011017000b160106d7020000030306d604020b00230101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem r48b114 : (⟨[⟨3,2,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      32 170 0x7018801ed0201670c0f340c122e20210a0504eb02019b3a1c01cf07010d0516110a05042000084d016f492727056c0216230d032e0c00082701000004d10201000004bf0a00084301104b15787301931903661812070c0000000303080001060081000004b902010020000c0601083001030100050a018f010008100104830200050601ff0100081a010107008103fb0600060c010303070003eb020100000303070d003a0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem r48b115 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],315,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b114 (.nil))
      25 136 0x64701010700810400053301fd0401000003030700061401060c0103030107008100000303080b000d6d0106d5020005080106d4040204000d2d010e2101c70227443c1b132c182702010a0505c502030013000706010303030307000595020d141d207c1e54180c3c18010c0505930203000003030720000d0101101201030302000f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem r48b116 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],271,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b115 (.nil))
      20 172 0x30311c50400061101c40100086d0111a1020005080111a00200066d010b1001ef0100061001080194010ed5020006100100800200060184010dd7040104000554010750015e7835019b0a06061a10110a000d00071101ff0100061101fe040203000617010ceb02000508010cea0402000500051d010832010af302000508010af20402000006000e0601070003030400060601030303030805000b1101030308a1040106001b0101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem r48b117 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,2,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      31 78 0x82c010800000004f70600061301f604020300093b01dd0100063b01dc0100093b011935010513019f040103000813010497020005080104960402000500130601030303030705003a0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem r48b118 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,2,false⟩],315,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b117 (.nil))
      31 150 0x645013129247c01cb6b0e0c2a130b000501a1010a1901dd0100061901dc0100061901080100072d01000007ab040005080107aa040204001a2601010600810400055d01fd040100040013060103030303070046350197722d21103f651e06010c0000001a570101ce06372f121218084624070e000000200402cb0d3e12207010010a36000d13010303059504010600330101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem r48b119 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,2,false⟩],263,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b118 (.nil))
      22 142 0xb018901111d0116cd020005080116cc0402000006000501010301000c480112af02000c480101b35168180c03100b5a0b1a0204010e1000072301018b047903400d23211c3d050b06010e100011570103030fc904010007000f0601030307000303080001840187382701991630061c08241e06010e1a000b160109a9020000030309a804020b00210101000100
      (by decide) ⟨131, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b120 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,2,false⟩],283,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      31 145 0x30303030400063c0111ab04010005000c0601073001030301920d01ea571f046d160d010c010c000000001500051a010a360109f50200083601070001050081089102000003030890040200005025371966019a2437191d0a1f000d4c0107d9040104000a200106a1026001840f5f4b240401605408050c05069d0203000018000601011e1e01030302001f0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem r48b121 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨79,1,true⟩],239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b113 (.cons r48b116 (.nil)))
      15 72 0x303008004000653013693040100000600205d01000012fd040005080112fc0402000006001b4e01132001140a010303070004000608010080030307000303070900160101000100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem r48b122 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,1,true⟩],389,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      29 97 0x51001061801c70100171801a301000c18010801000769010303058504010007001806010b1b010000000004c10600061701c001000a17010107008104b7060005080104b604020000030303030700030304a103fd008203031600370101000100
      (by decide) ⟨194, rfl⟩ (by decide +kernel)

  private theorem r48b123 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,1,true⟩],295,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b122 (.nil))
      28 120 0x107401080100073a010ad502000508010ad402000a4f0107017209464a461e481e0c65071e0304101100061401091801060101050801cf04010300051101052d010000000008930600050801089202000929011323010106008106c1060005080106c004020005000d060103030303070500360101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem r48b124 : (⟨[⟨3,2,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,1,true⟩],349,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      43 122 0x60c0106eb02000c420105e5023a0196612e6e161a018808010a0505e31300071b01bf02701c10583d584d032808301818010e0505bd020300000303059f020100002000060101052101d5020192585e2c413c2127172906030c05020000030304cb0201000003030303048e03f5008203032800530101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem r48b125 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,1,true⟩],263,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b124 (.nil))
      28 142 0x124e0129b7020005080129b604020400087b011d9102000508011d90040204000c160106520116d704010005000c06010619010740010bbb02000508010bba04020400062d0107000f1e0601c00101d701b40804010a001100062f01010400810400061201030309910401000003030a000a1b0108cd020005080108cc04020400060401030302002f0101000100
      (by decide) ⟨131, rfl⟩ (by decide +kernel)

  private theorem r48b126 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,1,true⟩],255,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b123 (.cons r48b125 (.nil)))
      17 85 0x3000c06010d3b01065101030320cd0410a7020100030310a604030011000b1d0118bd020005080118bc0200091d0105170100800000000013e1080005080113e00402000003030303070b001e0101000100
      (by decide) ⟨127, rfl⟩ (by decide +kernel)

  private theorem r48b127 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨79,1,false⟩],239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b126 (.nil))
      27 97 0x30302000642015ffb042fff02010003032ffd04030e0006380130c104010400050701f7010005080120f6040200000600050101030dcd03000508010dcc0402040006160103030ab9040100000000030309df0401000003031400310101000100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b128 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],221,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b105 (.cons r48b102 (.cons r48b110 (.cons r48b109 (.nil)))))
      14 79 0x806010c6c01186a010b4001051c010a3401000002000610012ebf040100000303008000000000030329e30414f5020100030314f10403001f00070a01060601030307000303070700160101000100
      (by decide) ⟨110, rfl⟩ (by decide +kernel)

  private theorem r48b129 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,4,false⟩,⟨61,1,true⟩,⟨79,1,true⟩],985,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      41 138 0xaa10200060d01a00100050d01970100060d0196040200000a8307000508010a8202000a5001052001d50100060801d4040200060701c50100061101c40100082a0109ad0200061901ac040200000500050801970401030005070191010005080109900402000006000501010308f7020400050a01f6040200000000030308ef04010d004f0101000100
      (by decide) ⟨492, rfl⟩ (by decide +kernel)

  private theorem r48b130 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,4,false⟩,⟨61,1,true⟩,⟨79,1,true⟩],825,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b129 (.nil))
      44 82 0x610010de904010400064601071b01ef04010300050701b1020200050c01b004020300080c010c9d0200060c01050801d704010300050701b901000508010bb8040200000600110101030100550101000100
      (by decide) ⟨412, rfl⟩ (by decide +kernel)

  private theorem r48b131 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,4,false⟩,⟨61,1,true⟩,⟨79,1,true⟩],693,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b130 (.nil))
      36 133 0x303605602be4c3b0b0b510a0b0a0e000b300115cf02000830011397020005320113960402000067335e25019b5039072a0204010c1400050101061d0112d504010000060006210111e1020300050a01e0040200000000030311ab04010d000c17010fcd02000508010fcc04020000060007010103000003030e8504010900450101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)

  private theorem r48b132 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,4,false⟩,⟨61,1,true⟩,⟨79,1,true⟩],569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b131 (.nil))
      42 111 0x303030301c7a7070005090101c7a603000e260137bf020005080137be040300060701f3010005080131f202000a2c010626011e9502000508011e940402000006000617011ba902000508011ba80402000006000501010300000000188902000003031888040210004d0101000100
      (by decide) ⟨284, rfl⟩ (by decide +kernel)

  private theorem r48b133 : (⟨[⟨3,2,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨79,1,false⟩],221,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b128 (.cons r48b127 (.cons r48b121 (.cons r48b119 (.cons r48b120 (.nil))))))
      21 60 0x2000906010c4f010713011ac102000508011ac00402040006100106280114ef040104000720011a010107060103030303070500160101000100
      (by decide) ⟨110, rfl⟩ (by decide +kernel)

  private theorem r48b134 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b99 (.nil))
      17 223 0x60f9c7ff01cdcfacf979dc9de401a7e69eaa0402c8fd0f8f030300891c000606010801cd013dcfafa001e283949301fdf4e5f802d1c9dba70401e4a80d931900061d01060100050601061901028d81859791011c8c08e6030300890f000a01830107abe9bcb50120f68565c1030300890f0008640113df95bf850102b08c15b40b000824013ca6f8cf0114f5de3f9b0303008904ffa3c69bb9010192b89301a79e1c000a270101cc94b59b0112c6e238d30303008902f2b5ebf1ef0108ebdcf203babd03030089000023000808010501010504010303060300080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem r48b135 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],487,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      23 148 0x1601b1015315323a301d0b08180c060402010e0f00077d010595020005080105940402000500110c01146a0104ef020300052001ee040200005a0210601a461e040b1b0c0d0c1200062101082701d70401000002b41a04130507320e0d0a0a0000000015000504010303080300072401030304cf040100000303030307000e000608010080030307000303070900280101000100
      (by decide) ⟨243, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b136 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b135 (.nil))
      22 123 0x2639281b0312180c480a02010c0d000d6e0106e90403b7020100030303b40403000f001e0a01175c01190188240804050f04064002010c0000003f1701a90a0d181a0b0c010a1d00080101061601ef04010004000f2001030305df040100000303030307000e000608010080030307000303070900280101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem r48b137 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],349,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b136 (.nil))
      26 129 0x1641010c019e0103030803000501960109e9020005410109e80404f70500056f0104f40200064e011116010c5b010c2e01e70100062e01e604200718030e03240b1518130510210e051200052101f3010006210108230107a3020000030307a20403d3020100030303d104040000030300800303070003030722002e0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem r48b138 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,2,false⟩],487,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      33 116 0xc190105f10200065e01f00100155e01063501bf0401000002e2044a030412031d0f0d171f05010e0000000d426b3d0b120201401c04010c2500050a01060101050d01a10401000005990700050801059804020400072201151c01030304f104010007000d0601030303030705003e0101000100
      (by decide) ⟨243, rfl⟩ (by decide +kernel)

  private theorem r48b139 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,2,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b138 (.nil))
      27 147 0x75401ea1305060444011127571e0402010e00000004690f1d54260e0c2010101c03510c020201122500051d010000000047630197370c3b6113080e000b0101051701e304010004000b2f0108930200050801089204020005001206010d35010106008106e9020700051801e8040203000a1801080100071a01030306d3040100070007060103030303070500340101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem r48b140 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,2,false⟩],339,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b139 (.nil))
      25 81 0x1106010b1d01080100053e010ce502000508010ce404020000030308000914010526010af1040100000600060601030307030005040103030800010600810800080e01030309c904010600270101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem r48b141 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,2,false⟩],285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b140 (.nil))
      22 123 0x506010d240108260136e7041bb702010003031bb30403000f00050601070003030303008003030a0008530118df04010000030347500962372709701c050a1300053b010000030308001e019a1904131d0a06200b55010c14000510014b0c7a254407082820410a0b00151b010303159304010600190101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem r48b142 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,true⟩],467,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      43 102 0x3030303070500070c0106a3020100000600072601eb0100050601c90201000005bf0212101c750d490e2938090a050215000a0e0105930201000006000901010304eb02227a0b19530405085c010a0504e90203140048010106080103030200050101000100
      (by decide) ⟨233, rfl⟩ (by decide +kernel)

  private theorem r48b143 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,true⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b142 (.nil))
      24 167 0x65c0121412d321b0624300c0c241d4f010e0000000d10025360601808483402030c1f0007720101070081000000000800050d01d10401000009870700050801098604020400062f0108f1020300053c01f00402000400120601073a0107d102010400052601000c0103750b2101241014242445040e000012000504010303080300070101051401a90401000003030303070001060081000003030791040117002d0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b144 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,true⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b143 (.nil))
      28 114 0x30303030400060e011bab0401040008700103031af704010007001206010b1f010801000743010ed902000508010ed802000619010a17010c9f02000508010c9e0402000006000606010303070300050401030308000106008108000813010acd02000003030acc04020b002b0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem r48b145 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,2,false⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      32 111 0x5060106160109650103030e93040106000a23010621010862010cbf02000508010cbe0200081b01070003030105008100000b9f0c000508010b9e020008170106280108ef0200061501ee04020000050008170108cb020005080108ca0402000006000501010301003d0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem r48b146 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,false⟩],285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b144 (.cons r48b145 (.nil)))
      22 155 0x198850300051801019884044c8506000517014c82040400004ab302000003034ab20425af120005018201259904040005000f06010e4c01063a0116c304010000030308000930011f01010a4001070100062401051e0100800200082a017bb9043ddd0500052a013ddc040300050a010303070003030600050e01d304010300081801030321850410d1020100030310c204031000150101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem r48b147 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      31 162 0x10560c580c193b0d0809000e019001f9040100004d740f3504120616190118010b0d0e14000701ab0105ef0200062b01ee0100062b01182d010107008105bd020700054201bc04020300094201053a01100601030303030700231c76411812060903252f010c13000e2c018d0401000003030080030307005c24315719180c06062808180b070601101e00050801080100050b010303058704010600370101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem r48b148 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b147 (.nil))
      28 144 0x964010d1d010107008108830207000573018204020300067b01083b010b15513801930b0d0a0c2c06010c0000005d3a313b0d0e0a0c0c2b1a040c1e00060101073e0107e504010005000712010e3c010c2e01592d04250a0c031b2a790a0b00050801080000000400052501df0401000400110801030300800303070006a1020000030306a004021300350101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem r48b149 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b148 (.nil))
      21 89 0xb53010e2801052401010700810000000700093d010c8f0200063d011021010af102000508010af004020000030300800a000a1c01080100072c01030309f50401000700110a01060601030307000303070700240101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem r48b150 : (⟨[⟨3,2,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],543,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      31 134 0x10700810691060006019c01083301113901db0226054340404030100f11051c0c0505d712000b3701052f010f0601074f0105a7021b7332120930402010110a0505a5020300000303008019000c320105a1020100000f43041478180a020636181206010e000000030308000000059302010000030303030700010700812e00390101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem r48b151 : (⟨[⟨3,2,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],459,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b150 (.nil))
      26 192 0x8b30202ba2c0e550a11194804030a0f000c4701030308030006010106018601a30401000400081001dd02010300081f010303070007ad026f01b1556a160d1817330a12070c05021700062c010303080300057401078d02030301ce24601008080a06200e02010e05078b0203000007831c00090a01f10100080a0106cf0201000003030700090502ce22520141600c010a16000a1e01c70201000001bd2a5808019d322a131d1713070c000000030308000000069d020121002d0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b152 : (⟨[⟨3,2,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b151 (.nil))
      29 147 0x1083020005080110820402000006000c5a01061c010da902000626011424010beb04010400071a01fb040100000500061c010801000d5f010adb040100050013060103030303070008fb020100000303070068282d6b586a200b5b4818310c1d00062501001a2c291801b116022c64325e310c000000010700810000010600811c00060c01030308c304010600310101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem r48b153 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],317,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b152 (.nil))
      21 153 0x3035cc10400050f015cc00200060f015bb102000511015bb00200084d01549b0200050801549a0200064d0101842d0183033d2028101017091010010e1100097f01050f01cb0100060f01ca0100060f013895020005110138940402040006440135af020005080135ae0402000500120601091401062c0114c10401000500070601030303030705000b01010e1001030302000d0101000100
      (by decide) ⟨158, rfl⟩ (by decide +kernel)

  private theorem r48b154 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,2,false⟩],525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      30 111 0x6720106f70200060d01f60402000006e70700062501e601001c250106a5020005080106a40402000500180601072501332212019170241b517e130a0c000508010800000300061001e70100061001030307000400050801df04010000030305cf05a0008203030f00390101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem r48b155 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,2,false⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b154 (.nil))
      33 76 0x113e01054801051e01f301000e1e0105300109520109c70200092e01172801010600810400082401088304010005000f0601030307000303080700070d01030307ab04010600390101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem r48b156 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,2,false⟩],367,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b155 (.nil))
      24 132 0x30303030080000000001edf0c000508011ede0402000500120601092c0137080296150f0d444020010b000c2f01118102000508011180040204000c58010d01877901992e330e113e030a00000f000f2a010ed302000c2a01018a019b1d1c3d65770104050a0d000d200103030cfb0401000700070601030303030705002a0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem r48b157 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,2,false⟩],337,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      32 73 0x8010106210127f10200062101062b0113bd020005080113bc04020400080c0110b904010400064a0103030ead04010000080005010103010032010106080103030200050101000100
      (by decide) ⟨168, rfl⟩ (by decide +kernel)

  private theorem r48b158 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],317,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b153 (.cons r48b149 (.nil)))
      22 94 0xe5b010000030336ab041ba30900051b011b95040300050005430127cb020005430127ca0413eb020100030313e50404000f001e0a010d1b01000011e5040005080111e40402000500070a01060601030307000303070700260101000100
      (by decide) ⟨158, rfl⟩ (by decide +kernel)

  private theorem r48b159 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,true⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      26 102 0xb1a018001000618010303119b040106000a1d010873010ef702000508010ef604020005001806010f1b010b8102000508010b8002000c1d0101060081000000000acb0a000508010aca04020000030303030700030309d705b3008203031600310101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b160 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,true⟩],351,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      43 109 0x3030303420500064a0142fe040204000c330118a3020005080118a2040204000a0e0113df0200080e010000030310e5040100000a00060101051101ff0100061101fe01000811010bbf02000508010bbe040200000303030304b9048900820303120051010100030300000500
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem r48b161 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,2,false⟩,⟨73,1,false⟩],317,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b159 (.cons r48b160 (.nil)))
      26 68 0x9010103010010010120360106450103032cd50416ad020100030316aa040300110017060107000303030300800000000014c7020000030314c6040217002d0101000100
      (by decide) ⟨158, rfl⟩ (by decide +kernel)

  private theorem r48b162 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b146 (.cons r48b141 (.cons r48b137 (.nil))))
      20 140 0x30300800400110a010b300118cf0200050f0118ce020006570117ed020005210117ec040bfb05000531010bf6040404000c54010ff3020300051001f2040200051f01008002000623010fcd0407f10500062301e6040300000ea9020800050c01a80402030006210103030e8b04078b02010003030785040300000303030307000303071b00220101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem r48b163 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,4,false⟩,⟨61,1,true⟩,⟨73,1,true⟩],1435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      42 101 0x70d01939502000a0d01018bd50300060c010000030379b3040108000813016bd502000508016bd402000c2c0155f1020005170155f0040200000000030351ab040100004fa312000508014fa20402000006000b01010346bf14ff00820700510101000100
      (by decide) ⟨717, rfl⟩ (by decide +kernel)

  private theorem r48b164 : (⟨[⟨3,2,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨19,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b163 (.nil))
      28 93 0x62201559f85990103a7e95bd8030300890e000c7d010e3801060a010a24010303029f8b0401070006130101bcc5030005090101bcc4040200000700050101030100240101060d0103d3a414e500820000000003030d00090101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem r48b165 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b134 (.cons r48b133 (.cons r48b132 (.nil))))
      18 86 0x608010831011bba0bbb00820303080006170149e80b860082030305a4b40afe00820f001047010501010301000831010a1f0105e187b7dda90160cba701e9980303008911000a10010a0c0103030200090101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem r48b166 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],759,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      28 124 0x303008004000a0a01070c010b1601070100065d01c30100145d010a5101079302030005360192040203000a360132131504272819540c010a0000000b0b05411a0f0630030c06070c1b000b34010303078b0401000700050e0106060103030700030300800303070006eb020000030306ea04021700350101000100
      (by decide) ⟨379, rfl⟩ (by decide +kernel)

  private theorem r48b167 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b166 (.nil))
      30 122 0x303080300050101052701bf01001e3d010989020005080109880200104701052401d9040103000a3101060601082701010700810400050d01a3040100000897020800051e0196040200052101008003030700030307000a00051301ff0401000003030800000007f5020000030307f404021600350101000100
      (by decide) ⟨331, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b168 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],595,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b167 (.nil))
      24 135 0x16018301112401c30405e30400062401e10403000400117701000003030ba10405d70900062901d00403000002356b243917370606070a10000763010ae502000551010ae40405b3020100030305b204040000030312001616010a0a01030307000400060801008003030700030307000107008109e9020000030309e8040219002d0101000100
      (by decide) ⟨297, rfl⟩ (by decide +kernel)

  private theorem r48b169 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b168 (.nil))
      20 142 0x16052e112f14031a1e130a0b0009390110f9020300053a01f80408bf0400063a01bc040403000612015611440e1d520e070800050c010504010303080300080101094601109d04088f0500054601088e02000646010c4801140a010a280108010007300103030dc70406ed020100030306e30403001100090c010608010080030307000303070900220101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem r48b170 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b169 (.nil))
      26 129 0x824013ff5041f04000624011ffa04030400116b01057f0133f30419fb050005470119f904030005001916011733010019c5030005470119c4040ce505000547010ce20404000500150c01060801008003030700030307000a00050f01e904010000000013d3020000030313d20409eb020100030309e904041c002d0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem r48b171 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,3,false⟩],789,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      42 65 0x3030200071401fd0100071401f101000a2c0108bd0200070801a1010006080108990200070801f9010006080107eb020100000600070101030100510101000100
      (by decide) ⟨394, rfl⟩ (by decide +kernel)

  private theorem r48b172 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,3,false⟩],645,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b171 (.nil))
      43 208 0x601b201050a01cf04010000000003030d81040c000616010544010c9d0403000508010bc902010400060182010ae9023f4a01ae4925040f08201010010c050ae5020300000ad50215050185602160051d0e010f010c050ad10203000003030aad023d11230e6930300f092820010c050aa90201ae0b034957044e03026e0a050400000a9b02481a0105254422392344201010010e050a9702561d1e0804018e083c154f20010c050400007e000501010309cb024109092a44065a100309047010010e0509c702031800530101000100
      (by decide) ⟨322, rfl⟩ (by decide +kernel)

  private theorem r48b173 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,2,false⟩],525,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b172 (.nil))
      34 105 0x6140108019a0120a7020009560180000000001de907000508011de804020400081201062301168b0401000006000901010311950300050801119404020400065201030310cb040106000644010fc904010000030303030a002e01010a0c0103030200090101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem r48b174 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,3,false⟩,⟨67,1,true⟩],825,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      42 138 0x30309af022a17485c104c04023e410a05021200086e0108f702010400051a01d7022801a74b0e0c211c04580404010c0508d51300073001cf0211412d5e0a361e1e1c1d4b010c05021100051a01ab0212019f06431c4a1e360a1808010c0508a71300061801089b02018b3b5907626c4c2018090a0508990203000016000f0101030100510101000100
      (by decide) ⟨412, rfl⟩ (by decide +kernel)

  private theorem r48b175 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,3,false⟩,⟨67,1,true⟩],673,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b174 (.nil))
      43 117 0x3030e8b040108000620010d9702000508010d96040300060701b501000508010cb40200061b01071901c7040100000bb1020800050c01b00100061901000003030b83040100000aef0c00061301ee01000a13010a9502000508010a940402000006000701010309bd02010500530101000100
      (by decide) ⟨336, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b176 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,3,false⟩,⟨67,1,true⟩],523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b175 (.nil))
      42 109 0x3cc30200050d013cc20402000028c90800051f0128c8040200000000030324db04010e000a150119b3020005080119b20200123001138b04010400050701b10100050d0112b00402000011930800050801119204020000060009010103000003030ee704010900530101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem r48b177 : (⟨[⟨3,2,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b170 (.cons r48b173 (.nil)))
      20 101 0x2001a33015aa302000003035aa2042d9302010003032d9104040016000f0601084b0100800200083b012be7042a01256f1f050401134d0a050100030315f304031700210101110a010303070004000608010080030307000303070900100101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem r48b178 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],889,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      36 109 0x99b02000615019a01000c150109870200050801098604020005002a0e010e4d01093f01181c3b2c1157095a4e0c06070c0d00060801000100071701a504010000089f020800050a019e0402000000000303089104010000030300800303070003030303071c00440101000100
      (by decide) ⟨444, rfl⟩ (by decide +kernel)

  private theorem r48b179 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],771,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b178 (.nil))
      33 134 0x82b013c5b3b050a190206184701010c0d000901a0010bbd02000508010bbc02000e3c010c3601051501cf0100061501ce01000c15010abf02000508010abe04020400094701061b0109390109f7020300051001f604020300081001051401d1010006140103030700010700810000030309c5040100000303008003030719003e0101000100
      (by decide) ⟨385, rfl⟩ (by decide +kernel)

  private theorem r48b180 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],675,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b179 (.nil))
      30 118 0xa44010966010724010fbd02000c2401591e23067f3618190800000b00054001064d010eb70200124d010da70200060d01a6040200000d8707000508010d86040204000c2501080000000ccd020700050a01cc04020000000003030cb104010000030300800303070003030303071c00380101000100
      (by decide) ⟨337, rfl⟩ (by decide +kernel)

  private theorem r48b181 : (⟨[⟨3,2,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],601,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b180 (.nil))
      27 151 0x8060108230118ad020005230118ac040c9705000523010c960404000500055a0107520100179b0300053501179a040bcf02010003030bcd04040e000667010f160f05282d63240618061818190e0f000b410115a3020005080115a20402000003030800140e01060801008003030700030308090008160109120111e5040100000303080900070d01030310e1040106002d0101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)

  private theorem r48b182 : (⟨[⟨3,2,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],909,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.nil)
      44 108 0x30309dd020106000a44010b3c01ed0201000008e50207346901b1251e04043c100c050c0502000008d702019223241a1c0202100c04380404010e0502000031000901010308b502010000030308a702010d005301010005a294e4f1b3014a89e40283e30303008900001400
      (by decide) ⟨454, rfl⟩ (by decide +kernel)

  private theorem r48b183 : (⟨[⟨3,2,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],789,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b182 (.nil))
      31 115 0x103d010a31010bc3020300051601c201000c620101060081000003030baf04010c00094c01061e01093e010303000000000600051301db04010300091301b10100061301b00100061301030307000aa306000508010aa20402000003030080030307000000030309f1040116003b0101000100
      (by decide) ⟨394, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem r48b184 : (⟨[⟨3,2,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],693,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b183 (.nil))
      30 116 0x71a010d630110950200146301070a01e104010300062b010ebb02000c3d015801d819194930311d360d0a0c00050901061401071201f30100061201010600810000000003030dd30401000f000b0e0106080100800303070003030303000000000cc702000003030cc604021900350101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)

  private theorem r48b185 : (⟨[⟨3,2,true⟩,⟨7,6,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b184 (.nil))
      31 135 0x84d013202830e5c130e032010110a0c000901010818011ddf04010400065b01072601000100060a011c870401000500052c0119a30401000003030800090e010e2d01091f010000030314c10401000013950c000508011394040300051d0100800200060601030307000303010600810000000011c1020000030311c004021900370101000100
      (by decide) ⟨301, rfl⟩ (by decide +kernel)

  private theorem r48b186 : (⟨[⟨3,2,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b185 (.nil))
      25 117 0x30300000400051101ae83020006550101aa8b030005090101aa8a040205000601960177fb0200050f0177fa04020000000076890a0005080176880402000003030800173201060c01e904010300084e0130c104010005000b0801008002000a0601030303030705002a0101000303000000000700
      (by decide) ⟨256, rfl⟩ (by decide +kernel)

  private theorem r48b187 : (⟨[⟨3,2,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨19,1,true⟩,⟨61,1,true⟩,⟨67,1,false⟩],513,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b186 (.cons r48b181 (.nil)))
      26 147 0x303030300000600052301a0d0098400820600062d010601870108670101bfed020000030301bfec045ff90e000518015ff6040404000a18014afb0425bf050005180125bd04030005000932013ee3041fb305000532011fb102000632010834010c0601072001000000030323cf0411e9020100030311e704030014000b080100800303070003030303070b00300101000100
      (by decide) ⟨256, rfl⟩ (by decide +kernel)

  private theorem r48b188 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b165 (.cons r48b164 (.cons r48b162 (.cons r48b161 (.cons r48b158 (.cons r48b157 (.cons r48b156 (.nil))))))))
      24 189 0x3030303060500054c0101f28ce1b5010587887f9f030300890f000661010ef0c4f6dd0101d5fc1aeb0b0008230141808bbf011091f64f9e0303008909a187e6d3f90170fdbe01d1d21b000a250139f9cbdb010ec4b047820303008917d3e9f9af0106f6cb8a04aad4030300891f000f730105040103030600000004fac3020000030304fac204250a0b0e183f0903510c1b2d16030e050100030302bda10404002c00130601030303030705001701010c0e01030302000b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem r48b189 : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    chk9C (B := 10 ^ 21) (.cons r48b188 (.cons r48b177 (.cons r48b176 (.cons r48b187 (.nil)))))
      23 61 0x60a010b1f01bdf209a4008206000e2b01061b01060801b3010005090101d1b204020000030303030b000816011410010a0c0103030200090101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

theorem r48closed : (⟨[⟨3,2,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨19,1,false⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  r48b189

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem result2 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  change rawFangClosedBelow [(3, 2, true), (7, 2, false), (11, 1, false), (19, 1, false), (61, 1, false)] 63 3 (10 ^ 21)
  exact box_closedBelow_iff_raw.mp r48closed


end Child0

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.main Child0.result Child0.result2
