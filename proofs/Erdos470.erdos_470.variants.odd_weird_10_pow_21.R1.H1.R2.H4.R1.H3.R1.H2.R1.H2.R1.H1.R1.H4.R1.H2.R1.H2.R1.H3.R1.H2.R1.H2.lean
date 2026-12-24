import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

section
namespace OddWeirdSubproblems

open Finset

/-- Multiplication by a new prime gives an affine equation for the excess over twice the number. -/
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

/-- A core subset sum may be extended by one multiple of the new prime to
represent the excess of the squarefree extension. -/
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

/-- A certified interval of core subset sums excludes all supported prime extensions. -/
theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

/-- A fresh divisor extends a covered interval whenever its two translates touch. -/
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

/-- Complementing within the divisor set reflects an interval of covered sums. -/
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

/-- A proper-divisor interval may be shifted by the core before adjoining the prime. -/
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
end

section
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

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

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
end

section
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

theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r : ℚ) / (tailDen p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper, tailNum, tailDen]
  | succ r ih =>
    simp only [tailUpper, tailNum, tailDen, Nat.cast_mul, limitingIndex]
    rw [ih (by omega), div_mul_div_comm, Nat.cast_sub (show 1 ≤ p by omega)]
    simp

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

theorem tail_den_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem close_of_upper_le_two {b : Box} (hnext : 1 < b.next) (hbound : b.upper ≤ 2) :
    b.Closed := by
  intro xs ys ⟨hxs, hys, hylen⟩ hvalid hw _
  have hprod :
      ((xs ++ ys).map fun x => index x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, Box.upper, ← hylen]
    have h := slot_prod_upper hxs
    exact mul_le_mul h (tail_prod_upper hnext hys) (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans h)
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hprod
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hprod.trans hbound)

theorem close_of_upperNum_le {b : Box} (hnext : 1 < b.next)
    (hbound : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys hmatch hcoord hw hprim
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hfit⟩ := exists_fit_of_mem hmatch.1 hs
    rw [hfit.2.1]
    exact hfit.1.one_lt
  have hden : 0 < b.upperDen := Nat.mul_pos (slot_den_pos hslot) (tail_den_pos hnext _)
  have h : b.upper ≤ 2 := by
    rw [Box.upper, slot_upper_eq hslot, tailUpper_eq hnext, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  exact close_of_upper_le_two hnext h xs ys hmatch hcoord hw hprim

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

theorem close_split_slot {b : Box} {i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).Closed)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).Closed) :
    b.Closed := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hw hprim

theorem close_split_next {ss : List Slot} {p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).Closed)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by
        simp [List.append_assoc]
      rw [eq] at hcoord hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim
    · have hlt : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hlt, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim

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
end

section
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

/-- Verify that each next divisor touches the current interval, then extend. -/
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

theorem cover_of_verified_divisor_interval {n a b : ℕ} {ds ws : List ℕ}
    (hnodup : (ds ++ ws).Nodup)
    (hdiv : ∀ d ∈ ds ++ ws, d ∣ n ∧ d < n)
    (hbit : bitIntervalOk ds a b = true)
    (hgrow : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  have hnd := (List.nodup_append.mp hnodup).1
  have hc := cover_of_growIntervalOk hnodup (cover_of_bitIntervalOk hnd hbit) hgrow
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hc x hlo hhi
  exact ⟨t, fun d hd => Nat.mem_properDivisors.mpr (hdiv d (List.mem_toFinset.mp (ht hd))), hs⟩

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

theorem cover_of_validated_bits {n a b : ℕ} {ds : List ℕ}
    (hd : divisorListOk n ds = true) (hb : bitIntervalOk ds a b = true) :
    Covered n.properDivisors a b :=
  cover_mono (divisorListOk_sound hd).2 (cover_of_bitIntervalOk (divisorListOk_sound hd).1 hb)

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

theorem cover_reflected_bits {n a b : ℕ} {small ds : List ℕ}
    (hd : divisorListOk n ds = true) (hsmall : small.toFinset ⊆ ds.toFinset)
    (hs : small.Nodup) (hb : bitIntervalOk small a b = true)
    (hab : a ≤ b) (hb' : b ≤ ds.sum) :
    Covered n.properDivisors (ds.sum - b) (ds.sum - a) := by
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hd
  have hc := cover_mono hsmall (cover_of_bitIntervalOk hs hb)
  rw [← sum_toFinset_of_nodup hnd] at hb' ⊢
  exact cover_mono hsub (subsetSumIntervalReflect hc hab hb')

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

/-- Each weight is at most `G` plus the sum of the preceding weights. -/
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

/-- Append fresh weights in order to a covered central interval. The budget
allows each weight to exceed its preceding weights' sum by at most `G`. -/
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

/-- Raise the exponent of `p` by appending the scaled proper divisors of `u`,
then the old full number `m`. The two budget tests express the first interval
lift with additive inequalities over naturals. -/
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

/-- If the first interval lift succeeds with a positive lower endpoint, the
same ordered cofactor divisors and budget tests certify all higher exponents. -/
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
end

section
namespace OddWeirdSubproblems

open Finset

/-- Each proper divisor is at most `g` plus the sum of the smaller proper divisors. -/
def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

/-- Multiplying by any prime propagates the proper-divisor gap bound,
including when the prime already divides the core. -/
theorem GapUpTo.mul_prime {u q g : ℕ} (hg : GapUpTo u g) (hu : 0 < u) (hq : q.Prime) :
    GapUpTo (u * q) (max (q * g) (2 * u - ∑ d ∈ u.divisors, d)) := by
  let G := max (q * g) (2 * u - ∑ d ∈ u.divisors, d)
  have hle : q * g ≤ G := le_max_left _ _
  have hult : u < u * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hu
  have hsub : u.properDivisors ⊆ (u * q).properDivisors := by
    intro d hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdvd.trans (dvd_mul_right u q), hlt.trans hult⟩
  have hsum (d : ℕ) : (∑ x ∈ u.properDivisors.filter (· < d), x) ≤
      ∑ x ∈ (u * q).properDivisors.filter (· < d), x := by
    apply Finset.sum_le_sum_of_subset
    intro x hx
    obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hsub hx, hlt⟩
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  rcases (Nat.dvd_prime hq).mp hb with hb | hb
  · subst b
    simp only [mul_one]
    have hal := Nat.le_of_dvd hu ha
    by_cases h : a = u
    · subst a
      have hB : 2 * u - ∑ d ∈ u.divisors, d ≤ G := le_max_right _ _
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hB
      have hsumu : u.properDivisors.filter (· < u) = u.properDivisors :=
        Finset.filter_true_of_mem fun d hd => (Nat.mem_properDivisors.mp hd).2
      have hs := hsum u
      rw [hsumu] at hs
      omega
    · have hap : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨ha, lt_of_le_of_ne hal h⟩
      exact (hg a hap).trans (Nat.add_le_add ((Nat.le_mul_of_pos_left g hq.pos).trans hle) (hsum a))
  · subst b
    have hap : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr
      ⟨ha, (Nat.mul_lt_mul_right hq.pos).mp hdlt⟩
    rw [mul_comm a q]
    have hscaled : (u.properDivisors.filter (· < a)).image (q * ·) ⊆
        (u * q).properDivisors.filter (· < q * a) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy, hylt⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyu⟩ := Nat.mem_properDivisors.mp hy
      refine Finset.mem_filter.mpr ⟨?_, Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
      rw [mul_comm u q]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyu hq.pos⟩
    have hsumScaled := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hscaled
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hsumScaled
    exact (Nat.mul_le_mul_left q (hg a hap)).trans (by
      rw [Nat.mul_add]
      exact Nat.add_le_add hle hsumScaled)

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

/-- Sorting the proper divisors gives a duplicate-free increasing list
whose prefix gap is bounded by `g`. -/
theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

private theorem le_gap_add_sum_smaller_of_prefixGapBound {ds : List ℕ} {g d : ℕ}
    (hg : PrefixGapBound g ds) (hd : d ∈ ds) :
    d ≤ g + (ds.filter (fun x => decide (x < d))).sum := by
  induction ds generalizing g with
  | nil => simp at hd
  | cons w ds ih =>
    rcases hg with ⟨hw, htail⟩
    by_cases h : w < d
    · have hmem : d ∈ ds := (List.mem_cons.mp hd).resolve_left (by omega)
      simpa [List.filter_cons, h, Nat.add_assoc] using ih htail hmem
    · exact ((Nat.le_of_not_gt h).trans hw).trans (Nat.le_add_right _ _)

/-- A gap certificate in any order, including prime-power layers, bounds
the gap after sorting the same proper divisors. -/
theorem PrefixGapBound.gapUpTo {ds : List ℕ} {n g : ℕ} (hg : PrefixGapBound g ds)
    (hnd : ds.Nodup) (hds : ds.toFinset = n.properDivisors) : GapUpTo n g := by
  intro d hd
  rw [← hds, sum_filtered_toFinset_eq_listSum hnd]
  exact le_gap_add_sum_smaller_of_prefixGapBound hg (List.mem_toFinset.mp (hds.symm ▸ hd))

end OddWeirdSubproblems
end

section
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

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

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
end

section
namespace OddWeirdSubproblems

open Finset

/-- Append fresh weights in increasing order. The sum of the fresh weights
smaller than `d` is the extra budget available when inserting `d`. -/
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

/-- A gap bound for the old proper divisors gives a central interval lift
for a prime already present. The divisors of the prime-free cofactor supply
a disjoint budget for the new weights. -/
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
end

section
namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

/-- Increasing the exponents of primes already present preserves the
central interval if each prime passes the lift budget at the original core. -/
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
end

section
namespace OddWeirdSubproblems

/-- Saturating at most \(r\) fresh prime factors above \(t\) bounds the
deficiency of the current prefix. -/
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

/-- The bound on the next prime and the accompanying lower bound on the sum
of the proper divisors, written without rational denominators. -/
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

/-- The fresh-prime budget for a deficient prefix, given a saturated upper
bound from its smallest possible new prime. -/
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

/-- The divisor-sum ratio of a fresh cofactor with at most (r) prime
factors is at most the product obtained by saturating each at (t). -/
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

/-- Apply the budget to an actual abundant coprime extension whose fresh
primes are at least (t). -/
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
end

section
namespace OddWeirdSubproblems

open Finset

private def primeLayers (p : ℕ) (full : List ℕ) : ℕ → List ℕ
  | 0 => []
  | e + 1 => primeLayers p full e ++ full.map (p ^ e * ·)

/-- Read the full layers in exponent order, then the final proper-divisor layer. -/
def primePowerProperDivisorList (u p e : ℕ) (ds : List ℕ) : List ℕ :=
  primeLayers p (ds ++ [u]) e ++ ds.map (p ^ e * ·)

/-- The maximum of the first and last full layer bounds and the final proper
layer bound. Here `s` is the sum of all divisors of the cofactor `u`. -/
def layeredGapBound (u p s g : ℕ) : ℕ → ℕ
  | 0 => g
  | e + 1 =>
    let f := max g (2 * u - s)
    max (max f (p ^ e * f - s * ((p ^ e - 1) / (p - 1))))
      (p ^ (e + 1) * g - s * ((p ^ (e + 1) - 1) / (p - 1)))

private theorem mem_primeLayers {p e d : ℕ} {full : List ℕ} :
    d ∈ primeLayers p full e ↔ ∃ j < e, ∃ b ∈ full, d = p ^ j * b := by
  induction e with
  | zero => simp [primeLayers]
  | succ e ih =>
    simp only [primeLayers, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ⟨j, hj.trans (Nat.lt_succ_self _), b, hb, rfl⟩
      · exact ⟨e, Nat.lt_succ_self _, b, hb, rfl⟩
    · rintro ⟨j, hj, b, hb, rfl⟩
      by_cases h : j = e
      · subst j
        exact Or.inr ⟨b, hb, rfl⟩
      · exact Or.inl ⟨j, by omega, b, hb, rfl⟩

private theorem nodup_append_primeLayer {p e : ℕ} {full tail : List ℕ} (hp : 0 < p)
    (hfull : ∀ b ∈ full, ¬ p ∣ b) (hprev : (primeLayers p full e).Nodup) (htail : tail.Nodup) :
    (primeLayers p full e ++ tail.map (p ^ e * ·)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hprev, htail.map (mul_right_injective₀ (pow_ne_zero e hp.ne')), ?_⟩
  intro d hd d' hd' heq
  obtain ⟨j, hj, b, hb, rfl⟩ := mem_primeLayers.mp hd
  obtain ⟨b', _, rfl⟩ := List.mem_map.mp hd'
  have hpow : p ^ (j + 1) ∣ p ^ e * b' :=
    (pow_dvd_pow p (Nat.succ_le_of_lt hj)).trans (dvd_mul_right _ _)
  rw [← heq, pow_succ] at hpow
  exact hfull b hb ((Nat.mul_dvd_mul_iff_left (pow_pos hp j)).mp hpow)

/-- The layered list enumerates the proper divisors exactly once. -/
theorem primePowerProperDivisorList_spec {u p e : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors) :
    (primePowerProperDivisorList u p e ds).Nodup ∧
      (primePowerProperDivisorList u p e ds).toFinset = (u * p ^ e).properDivisors := by
  let full := ds ++ [u]
  have hu' : u ∉ ds := fun h => Nat.self_notMem_properDivisors (hds ▸ List.mem_toFinset.mpr h)
  have hfull : full.toFinset = u.divisors := by
    rw [← Nat.insert_self_properDivisors hu.ne', ← hds]
    ext d
    simp [full]
  have hfullNd : full.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd, by simp, ?_⟩
    intro b hb c hc hbc
    rw [List.mem_singleton.mp hc] at hbc
    exact hu' (hbc ▸ hb)
  have hfullDvd (b : ℕ) (hb : b ∈ full) : b ∣ u :=
    Nat.dvd_of_mem_divisors (hfull ▸ List.mem_toFinset.mpr hb)
  have hfresh (b : ℕ) (hb : b ∈ full) : ¬ p ∣ b := fun hd => hpu (hd.trans (hfullDvd b hb))
  have hprev (j : ℕ) : (primeLayers p full j).Nodup := by
    induction j with
    | zero => simp [primeLayers]
    | succ j ih => exact nodup_append_primeLayer hp.pos hfresh ih hfullNd
  refine ⟨nodup_append_primeLayer hp.pos hfresh (hprev e) hnd, ?_⟩
  ext d
  change d ∈ (primeLayers p full e ++ ds.map (p ^ e * ·)).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_append, mem_primeLayers, List.mem_map, Nat.mem_properDivisors]
  constructor
  · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · have hbu := hfullDvd b hb
      refine ⟨?_, ?_⟩
      · simpa only [mul_comm u (p ^ e)] using mul_dvd_mul (pow_dvd_pow p hj.le) hbu
      · calc
          _ ≤ p ^ j * u := Nat.mul_le_mul_left _ (Nat.le_of_dvd hu hbu)
          _ < p ^ e * u := Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp.one_lt hj) hu
          _ = _ := mul_comm _ _
    · obtain ⟨hbu, hlt⟩ := Nat.mem_properDivisors.mp (hds ▸ List.mem_toFinset.mpr hb)
      rw [mul_comm u (p ^ e)]
      exact ⟨mul_dvd_mul_left _ hbu, Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos e)⟩
  · rintro ⟨hdiv, hlt⟩
    obtain ⟨b, q, hbu, hq, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq
    by_cases hje : j = e
    · subst j
      have hbu' : b ∈ u.properDivisors := Nat.mem_properDivisors.mpr
        ⟨hbu, (Nat.mul_lt_mul_right (pow_pos hp.pos e)).mp hlt⟩
      exact Or.inr ⟨b, List.mem_toFinset.mp (hds.symm ▸ hbu'), mul_comm _ _⟩
    · have hbu' : b ∈ u.divisors := Nat.mem_divisors.mpr ⟨hbu, hu.ne'⟩
      exact Or.inl ⟨j, by omega, b, List.mem_toFinset.mp (hfull.symm ▸ hbu'), mul_comm _ _⟩

private theorem prefixGapBound_mono {G H : ℕ} {ds : List ℕ}
    (h : PrefixGapBound G ds) (hGH : G ≤ H) : PrefixGapBound H ds := by
  induction ds generalizing G H with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, htail⟩ := h
    exact ⟨hd.trans hGH, ih htail (Nat.add_le_add_right hGH d)⟩

private theorem prefixGapBound_append {G : ℕ} {xs ys : List ℕ}
    (hx : PrefixGapBound G xs) (hy : PrefixGapBound (G + xs.sum) ys) :
    PrefixGapBound G (xs ++ ys) := by
  induction xs generalizing G with
  | nil => simpa using hy
  | cons d ds ih =>
    obtain ⟨hd, htail⟩ := hx
    refine ⟨hd, ih htail ?_⟩
    simpa only [List.sum_cons, add_assoc] using hy

private theorem sum_scaledList (v : ℕ) (ds : List ℕ) : (ds.map (v * ·)).sum = v * ds.sum := by
  simpa only [List.map_id, id_eq] using List.sum_map_mul_left ds id v

private theorem sum_primeLayers (p : ℕ) (full : List ℕ) (e : ℕ) :
    (primeLayers p full e).sum = full.sum * ∑ j ∈ range e, p ^ j := by
  induction e with
  | zero => simp [primeLayers]
  | succ e ih =>
    rw [primeLayers, List.sum_append, ih, sum_scaledList, sum_range_succ, Nat.mul_add,
      mul_comm (p ^ e) full.sum]

private theorem prefixGapBound_primeLayers {p H f : ℕ} {full : List ℕ} {e : ℕ}
    (hfull : PrefixGapBound f full)
    (hbound : ∀ j < e, p ^ j * f - full.sum * (∑ i ∈ range j, p ^ i) ≤ H) :
    PrefixGapBound H (primeLayers p full e) := by
  induction e with
  | zero => trivial
  | succ e ih =>
    rw [primeLayers]
    refine prefixGapBound_append (ih (fun j hj => hbound j (hj.trans (Nat.lt_succ_self _)))) ?_
    have hb := hbound e (Nat.lt_succ_self _)
    exact prefixGapBound_mono (hfull.scale (p ^ e)) (by rw [sum_primeLayers]; omega)

/-- Within the full layers the difference is monotone in one direction,
according to which of `s` and `(p - 1) * f` is greater. -/
private theorem layerGap_le_endpoints {p s f e j : ℕ} (hp : 1 ≤ p) (hj : j ≤ e) :
    p ^ j * f - s * (∑ i ∈ range j, p ^ i) ≤
      max f (p ^ e * f - s * (∑ i ∈ range e, p ^ i)) := by
  let F (i : ℕ) := p ^ i * f - s * (∑ k ∈ range i, p ^ k)
  change F j ≤ max f (F e)
  have hF0 : F 0 = f := by simp [F]
  have hF (i : ℕ) : F (i + 1) =
      (p ^ i * f + p ^ i * ((p - 1) * f)) -
        (s * (∑ k ∈ range i, p ^ k) + p ^ i * s) := by
    have hpf : f + (p - 1) * f = p * f := by
      calc
        _ = (1 + (p - 1)) * f := by rw [Nat.add_mul, one_mul]
        _ = _ := by rw [show 1 + (p - 1) = p by omega]
    dsimp only [F]
    rw [sum_range_succ, Nat.mul_add, mul_comm s (p ^ i), ← Nat.mul_add, hpf,
      pow_succ, mul_assoc]
  by_cases h : s ≤ (p - 1) * f
  · have hm : Monotone F := monotone_nat_of_le_succ fun i => by
      have hi := Nat.mul_le_mul_left (p ^ i) h
      rw [hF i]
      unfold F
      omega
    exact (hm hj).trans (le_max_right _ _)
  · have hm : Antitone F := antitone_nat_of_succ_le fun i => by
      have hi := Nat.mul_le_mul_left (p ^ i) (Nat.le_of_not_ge h)
      rw [hF i]
      unfold F
      omega
    have hh := hm (Nat.zero_le j)
    rw [hF0] at hh
    exact hh.trans (le_max_left _ _)

/-- The layered enumeration is duplicate-free, contains exactly the proper
divisors of `u * p ^ e`, and has the endpoint bound computed by `layeredGapBound`. -/
theorem layeredGapBound_sound {u p e g : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup) (hds : ds.toFinset = u.properDivisors)
    (hgap : PrefixGapBound g ds) :
    let ws := primePowerProperDivisorList u p e ds
    ws.Nodup ∧ ws.toFinset = (u * p ^ e).properDivisors ∧
      PrefixGapBound (layeredGapBound u p (∑ d ∈ u.divisors, d) g e) ws := by
  obtain ⟨hn, hd⟩ := primePowerProperDivisorList_spec (e := e) hu hp hpu hnd hds
  refine ⟨hn, hd, ?_⟩
  cases e with
  | zero => simpa [layeredGapBound, primePowerProperDivisorList, primeLayers] using hgap
  | succ e =>
    let full := ds ++ [u]
    let s := ∑ d ∈ u.divisors, d
    let f := max g (2 * u - s)
    let H := layeredGapBound u p s g (e + 1)
    have hT : ds.sum = ∑ d ∈ u.properDivisors, d := by
      rw [← hds, sum_toFinset_of_nodup hnd]
    have hs : s = ds.sum + u := by
      rw [hT]
      exact Nat.sum_divisors_eq_sum_properDivisors_add_self
    have hfullsum : full.sum = s := by simp [full, hs]
    have hfull : PrefixGapBound f full := by
      apply prefixGapBound_append (prefixGapBound_mono hgap (le_max_left g (2 * u - s)))
      refine ⟨?_, trivial⟩
      have hf : 2 * u - s ≤ f := le_max_right _ _
      omega
    have hends : max f (p ^ e * f - s * (∑ i ∈ range e, p ^ i)) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_left _ _
    have hproperEnd : p ^ (e + 1) * g - s * (∑ i ∈ range (e + 1), p ^ i) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_right _ _
    have hb (j : ℕ) (hj : j < e + 1) : p ^ j * f - full.sum * (∑ i ∈ range j, p ^ i) ≤ H := by
      rw [hfullsum]
      exact (layerGap_le_endpoints hp.one_lt.le (Nat.le_of_lt_succ hj)).trans hends
    change PrefixGapBound H (primeLayers p full (e + 1) ++ ds.map (p ^ (e + 1) * ·))
    apply prefixGapBound_append (prefixGapBound_primeLayers hfull hb)
    exact prefixGapBound_mono (hgap.scale (p ^ (e + 1))) (by rw [sum_primeLayers, hfullsum]; omega)

end OddWeirdSubproblems
end

section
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

def chooseSlot (b : Box) : Option ℕ :=
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (b.remaining == 0 || key < b.next) && key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

def replay (witness : ℕ → List ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replay witness fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replay witness fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replay witness fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replay witness fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem replay_closes {witness : ℕ → List ℕ} {fuel : ℕ} {b : Box}
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replay witness fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [replay] at h
  | succ fuel ih =>
    rw [replay] at h
    split at h
    · exact minimumOk_closes ‹_› h
    split at h
    · exact close_of_upperNum_le hlo ‹_›
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        have hb := Option.bind_eq_some_iff.mp hs
        obtain ⟨j, _, hj⟩ := hb
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply close_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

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

def replayWithCuts (witness : ℕ → List ℕ) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replayWithCuts witness cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replayWithCuts witness cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replayWithCuts witness cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replayWithCuts witness cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem replayWithCuts_closes {witness : ℕ → List ℕ} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replayWithCuts witness cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [replayWithCuts] at h
  | succ fuel ih =>
    rw [replayWithCuts] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact minimumOk_closes ‹_› h
    split at h
    · exact close_of_upperNum_le hlo ‹_›
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply close_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def growPrefix (a : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | b, d :: ds =>
    if a + d ≤ b + 1 then d :: growPrefix a (b + d) ds else []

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

def bitWitness : List ℕ → ℕ → List ℕ
  | [], _ => []
  | w :: ws, x =>
    if (subsetBits ws).testBit x then bitWitness ws x
    else w :: bitWitness ws (x - w)

def peelGrowth (a : ℕ) : List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, x => ([], x)
  | w :: ws, b, x =>
    if b - w < x then
      let (ds, y) := peelGrowth a ws (b - w) (x - w)
      (w :: ds, y)
    else peelGrowth a ws (b - w) x

/-- Recover an actual subset from the bitset and translated central interval.
Every proposed subset is checked independently by `witnessOk`. -/
def intervalWitness (ds : List ℕ) (x : ℕ) : Option (List ℕ) :=
  let short := smallPrefix 1024 ds
  let bits := subsetBits short
  if bits.testBit x then some (bitWitness short x)
  else
    let a := effectiveLow bits short.sum
    let b := short.sum - a
    if b < a then none
    else
      let extra := growPrefix a b (ds.drop short.length)
      let high := b + extra.sum
      if a ≤ x && x ≤ high then
        let (ws, y) := peelGrowth a extra.reverse high x
        if bits.testBit y then some (ws ++ bitWitness short y) else none
      else none

def cofactorWitness (fs : Coordinates) (p i target : ℕ) : Option (List ℕ) :=
  let rest := fs.eraseIdx i
  let ds := sortedDivisors rest
  let shifts := [0, p] ++ rest.map (fun t => p * t.1)
  shifts.findSome? (fun w =>
    if w ≤ target then
      (intervalWitness ds (target - w)).map (fun chosen =>
        if w = 0 then chosen else w :: chosen)
    else none)

def hintedWitness (fs : Coordinates) (i h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[i]?
  let scaled := p * h
  if target < scaled then none
  else
    let ds := sortedDivisors (fs.eraseIdx i)
    let chosen ← intervalWitness ds (target - scaled)
    pure (if scaled = 0 then chosen else scaled :: chosen)

def hintedWitnessOk (fs : Coordinates) (i h : ℕ) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match hintedWitness fs i h (s - 2 * n) with
  | some ds => witnessOk n s (sortDivisors 30 ds)
  | none => false

theorem hintedWitnessOk_closes {b : Box} {i h : ℕ}
    (hok : hintedWitnessOk b.minimum i h = true) : b.Closed := by
  unfold hintedWitnessOk at hok
  dsimp only at hok
  split at hok
  · exact witnessOk_closes hok
  · contradiction

def suggestedWitness (fs : Coordinates) (target : ℕ) : Option (List ℕ) :=
  fs.zipIdx.reverse.findSome? (fun ((p, _), i) => cofactorWitness fs p i target)

def automaticWitnessOk (fs : Coordinates) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match suggestedWitness fs (s - 2 * n) with
  | none => false
  | some ds => witnessOk n s (sortDivisors 30 ds)

theorem automaticWitnessOk_closes {b : Box} (h : automaticWitnessOk b.minimum = true) :
    b.Closed := by
  change (match suggestedWitness b.minimum (divisorSum b.minimum - 2 * number b.minimum) with
    | none => false
    | some ds => witnessOk (number b.minimum) (divisorSum b.minimum) (sortDivisors 30 ds)) = true at h
  split at h
  · contradiction
  · exact witnessOk_closes h

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Compute only divisors that could take part in a small subset sum. -/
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

def largestDivisorSearch : Coordinates → ℕ → ℕ
  | [], B => if B = 0 then 0 else 1
  | (p, e) :: fs, B =>
    if B = 0 then 0
    else if p ^ e * number fs ≤ B then p ^ e * number fs
    else if fs.isEmpty then p ^ cappedExponent p B e
    else
      let lo := cappedExponent p (B / number fs) e
      let hi := cappedExponent p B e
      (List.range (hi + 1 - lo)).foldl (fun best j =>
        let w := p ^ (lo + j)
        max best (w * largestDivisorSearch fs (B / w))) 0

/-- Select a large divisor without forming and sorting the divisor list.
Higher primes lead the exponent search, and a whole feasible tail returns
its product immediately. The returned weights are verified by the caller. -/
def largestDivisorUpTo (fs : Coordinates) (B : ℕ) : ℕ :=
  largestDivisorSearch fs.reverse B

/-- Suggest a small witness by subtracting descending divisors until the
remainder can be represented in the short, computed bitset. -/
def greedyWitness (fs : Coordinates) (seed : List ℕ) (bits : ℕ) :
    ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, cap, target =>
    if target ≤ seed.sum && bits.testBit target then some (bitWitness seed target)
    else
      let d := largestDivisorUpTo fs (min cap target)
      if d ≤ seed.sum then none
      else
        (greedyWitness fs seed bits fuel (d - 1) (target - d)).map (d :: ·)

def sparseHintedWitness (fs : Coordinates) (slot h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[slot]?
  let rest := fs.eraseIdx slot
  let shift := h * p
  if target < shift then none else
    let ds := sortDivisors 20 (divisorsAtMost rest 1024)
    let seed := smallPrefix 1024 ds
    let target := target - shift
    let chosen ← greedyWitness rest seed (subsetBits seed) 64 (number rest) target
    pure (if shift = 0 then chosen else shift :: chosen)

def sparseHintedWitnessOk (fs : Coordinates) (slot h : ℕ) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match sparseHintedWitness fs slot h (s - 2 * n) with
  | some ds => witnessOk n s (sortDivisors 30 ds)
  | none => false

theorem sparseHintedWitnessOk_closes {b : Box} {slot h : ℕ}
    (hok : sparseHintedWitnessOk b.minimum slot h = true) : b.Closed := by
  unfold sparseHintedWitnessOk at hok
  dsimp only at hok
  split at hok
  · exact witnessOk_closes hok
  · contradiction

/-- Suggest only those adjoining weights needed by a specified interval
endpoint. The additional strict lower bound keeps them above the seed. -/
def sparseGrowth (fs : Coordinates) (low seedMax target : ℕ) :
    ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, hi, previous =>
    if target ≤ hi then some [] else
      let bound := hi + 1 - low
      let value := largestDivisorUpTo fs (min (number fs - 1) bound)
      if value ≤ seedMax || value ≤ previous then none
      else (sparseGrowth fs low seedMax target fuel (hi + value) value).map (value :: ·)

def sparseIntervalWitness (fs : Coordinates) (target : ℕ) : Option (List ℕ) :=
  let ds := sortDivisors 20 (divisorsAtMost fs 1024)
  let seed := smallPrefix 1024 ds
  let bits := subsetBits seed
  if target ≤ seed.sum && bits.testBit target then some (bitWitness seed target)
  else
    let low := effectiveLow bits seed.sum
    let high := seed.sum - low
    if target < low || high < low then none else do
      let growth ← sparseGrowth fs low (seed.getLast?.getD 0) target 64 high 0
      let (large, rest) := peelGrowth low growth.reverse (high + growth.sum) target
      if bits.testBit rest then some (large ++ bitWitness seed rest) else none

def sparseWitnessHint (fs : Coordinates) (slot h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[slot]?
  let shift := p * h
  if target < shift then none else
    let ds ← sparseIntervalWitness (fs.eraseIdx slot) (target - shift)
    pure (if shift = 0 then ds else shift :: ds)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Return the largest weight at most the cap and the unexamined tail. -/
def takeLargestWeight (cap : ℕ) : List ℕ → ℕ → ℕ × List ℕ
  | [], best => (best, [])
  | d :: ds, best =>
    if d ≤ cap then takeLargestWeight cap ds d else (best, d :: ds)

def scanGrowth (low target : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, high, ds =>
    if target ≤ high then some []
    else
      let (d, rest) := takeLargestWeight (high + 1 - low) ds 0
      if d = 0 then none
      else (scanGrowth low target fuel (high + d) rest).map (d :: ·)

/-- Reuse the sorted divisor list across all growth steps of one interval.
The caller checks the resulting weights and overlap inequalities. -/
def sortedGrowth (fs : Coordinates) (low seedMax target high : ℕ) : Option (List ℕ) :=
  if target ≤ high then some [] else
    let ds := (sortedDivisors fs).dropWhile (· ≤ seedMax)
    scanGrowth low target 96 high (ds.takeWhile (· < number fs))

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open Finset

def coordinateGap : Coordinates → ℕ
  | [] => 0
  | (p, e) :: xs => layeredGapBound (number xs) p (divisorSum xs) (coordinateGap xs) e

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem coordinateGap_sound {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∃ ds : List ℕ, ds.Nodup ∧ ds.toFinset = (number fs).properDivisors ∧
      PrefixGapBound (coordinateGap fs) ds := by
  induction fs with
  | nil => exact ⟨[], by simp [number, PrefixGapBound]⟩
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    have htail : PrimeCoordinates xs :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have hp := hv.1 (p, e) (by simp)
    have hf := hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp htail.1
      (fun x hx => Nat.ne_of_lt ((List.pairwise_cons.mp hv.2).1 x hx)))
    obtain ⟨ds, hn, hd, hg⟩ := ih htail
    refine ⟨primePowerProperDivisorList (number xs) p e ds, ?_⟩
    simpa only [coordinateGap, number_cons, mul_comm (p ^ e), ← divisorSum_eq htail] using
      layeredGapBound_sound (e := e) (number_pos htail.1) hp hf hn hd hg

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

/-- A covered interval reaching the midpoint of the full divisor total
extends to its reflection by taking complements. -/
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

private theorem properSum_coordinatePower {rest : Coordinates} {p : ℕ}
    (hv : PrimeCoordinates rest) (hp : p.Prime) (hf : ¬ p ∣ number rest) (e : ℕ) :
    ∑ d ∈ (number rest * p ^ e).properDivisors, d =
      divisorSum rest * powerSum p e - number rest * p ^ e := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number rest * p ^ e)
  rw [((hp.coprime_iff_not_dvd.mpr hf).symm.pow_right e).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp, ← powerSum_eq_sum, ← divisorSum_eq hv] at hs
  omega

def liftCoverOk (fs : Coordinates) (p e a : ℕ) (data : CentralCoverData) : Bool :=
  let rest := fs.erase (p, e)
  let u := number rest
  let s := divisorSum rest
  let m := u * p ^ a
  let T := s * powerSum p a - m
  let v := p ^ (a + 1)
  data.ok m T &&
    decide (a ≤ e ∧ 0 < data.low ∧
      v * coordinateGap rest + 2 * data.low ≤ T + 1 ∧
      m + 2 * data.low ≤ T + v * (s - u) + 1)

/-- A small central certificate at one exponent verifies the interval for
the original core. The cofactor gap bound is evaluated arithmetically. -/
theorem liftCoverOk_sound {fs : Coordinates} {p e a : ℕ} {data : CentralCoverData}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) (h : liftCoverOk fs p e a data = true) :
    Covered (number fs).properDivisors data.low (divisorSum fs - number fs - data.low) := by
  obtain ⟨hrest, hp, hf, hnum⟩ := erase_coordinate hv hm
  let rest := fs.erase (p, e)
  obtain ⟨ds, hd, hds, hgap⟩ := coordinateGap_sound hrest
  simp only [liftCoverOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have hsum := properSum_coordinatePower hrest hp hf a
  have hcover := CentralCoverData.sound hsum h.1
  have hcofactor : ∑ d ∈ (number rest).properDivisors, d = divisorSum rest - number rest := by
    have ht := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number rest)
    rw [← divisorSum_eq hrest] at ht
    dsimp [rest] at ht ⊢
    omega
  have hraised := cover_raise_coprime_prime_power_add (a := a)
    (number_pos hrest.1) hp hf h.2.2.1 hd hds hgap
    (by rw [hsum]; exact hcover) (by rw [hsum]; exact h.2.2.2.1)
    (by rw [hsum, hcofactor]; exact h.2.2.2.2) (e - a)
  rw [Nat.add_sub_of_le h.2.1, ← hnum] at hraised
  have hT := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hT
  rw [show divisorSum fs - number fs = ∑ d ∈ (number fs).properDivisors, d by omega]
  exact hraised

end OddWeirdSubproblems
end

section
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

/-- The two initial rational budget tests, cleared of denominators. -/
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

/-- Follow the actual prime-power tail of a primitive abundant completion.
Every unfinished prefix is deficient, which supplies the fresh-prime bound
at each step. The two division-free budget inequalities remain valid as the
prefix grows. -/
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
end

section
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

/-- Append the fresh prime first, then the old full number, then the
remaining scaled proper divisors. The three budgets persist at all powers. -/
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
end

section
/-! Integer budgets for switching between two orders of adjacent divisor layers. -/

namespace OddWeirdSubproblems

/-- Sufficient conditions at the box minimum for either of the two central
interval lifts to apply at every later deficient prefix. -/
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
end

section
namespace OddWeirdSubproblems

/-- A jump covers every possible head prime in the skipped interval. -/
theorem close_jump_next {ss : List Slot} {p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).Closed)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hw hprim

theorem forall₂_append_singleton {ss : List Slot} {s : Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits (ss ++ [s]) xs) :
    ∃ as x, xs = as ++ [x] ∧ List.Forall₂ Slot.Fits ss as ∧ s.Fits x := by
  induction ss generalizing xs with
  | nil =>
    simp only [List.nil_append, List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at h
    obtain ⟨x, _, hx, rfl, rfl⟩ := h
    exact ⟨[], x, rfl, .nil, hx⟩
  | cons t ss ih =>
    simp only [List.cons_append, List.forall₂_cons_left_iff] at h
    obtain ⟨x, xs, hx, hxs, rfl⟩ := h
    obtain ⟨as, y, rfl, ht, hy⟩ := ih hxs
    exact ⟨x :: as, y, rfl, .cons hx ht, hy⟩

/-- When the fresh prime is small, the minimum with exponent one is already
nondeficient. A pseudoperfect certificate for that minimum closes the entire
box, including all greater exponents of the fresh or old primes. -/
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

/-- If a fresh factor makes the minimum nondeficient while another distinct
prime is still required, every member of the branch has a nondeficient divisor. -/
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

theorem headRange_empty_of_composites {ss : List Slot} {r lo hi : ℕ}
    (h : ((List.range (hi - lo)).all (fun i => decide ((lo + i).minFac ≠ lo + i))) = true) :
    HeadRangeClosed ss r lo hi := by
  intro q hlo hhi hp _
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have hbad := h (q - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at hbad
  exact (hbad hp.minFac_eq).elim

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

theorem headRange_nondeficient_prefix {ss : List Slot} {r lo hi m s : ℕ}
    (hr : 0 < r) (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hcut : (2 * m - s) * (hi - 1) ≤ s) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi _ _
  apply close_nondeficient_squarefree_prefix hr
  rw [hm, hs, Nat.mul_add, Nat.mul_one]
  have hq : q ≤ hi - 1 := by omega
  have h₁ := (Nat.mul_le_mul_left (2 * m - s) hq).trans hcut
  have h₂ := Nat.mul_le_mul_right q (show 2 * m ≤ 2 * m - s + s by omega)
  rw [Nat.add_mul] at h₂
  omega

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

theorem sigma_after_head (ss : List Slot) (q : ℕ) :
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = divisorSum (ss.map Slot.minimum) * (1 + q) := by
  rw [List.map_append, divisorSum_append]
  simp [divisorSum, powerSum, Slot.minimum]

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
end

section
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

def zeroRun : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits &&& (2 ^ mid - 1) = 0 then zeroRun fuel bits mid
    else zeroRun fuel bits lo

def bitRunsAux : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, bits, offset =>
    if bits = 0 then []
    else
      let first := zeroRun 11 bits 0
      let start := bits >>> first
      let mask := 2 ^ (1025 - (offset + first)) - 1
      let missing := mask ^^^ (start &&& mask)
      let count := if missing = 0 then 1025 - (offset + first) else zeroRun 11 missing 0
      let low := offset + first
      let next := low + count
      if count = 0 then []
      else (low, next - 1) :: bitRunsAux fuel (start >>> count) next

def bitRuns (bits size : ℕ) : List (ℕ × ℕ) :=
  bitRunsAux size (bits &&& (2 ^ size - 1)) 0 |>.map (fun (a, b) => (a, min b (size - 1)))

def makeCoverage (fs : Coordinates) : CoreCoverage :=
  let proper := (sortedDivisors fs).dropLast
  let small := smallPrefix 1024 proper
  let bits := subsetBits small
  let a := effectiveLow bits small.sum
  let b := small.sum - a
  let growing := if a ≤ b then growPrefix a b (proper.drop small.length) else []
  ⟨proper, small, growing, a, b, if a ≤ b then [⟨0, a, b + growing.sum⟩] else []⟩

def IntervalSource.endpoints (c : CoreCoverage) (t : IntervalSource) : ℕ × ℕ :=
  if t.kind = 2 then (c.proper.sum - t.high, c.proper.sum - t.low)
  else (t.low, t.high)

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

theorem intervalSource_ok_covers {n : ℕ} {c : CoreCoverage} {t : IntervalSource}
    (h : t.ok n c = true) :
    Covered n.properDivisors (t.endpoints c).1 (t.endpoints c).2 := by
  unfold IntervalSource.ok at h
  by_cases h0 : t.kind = 0
  · simp only [if_pos h0, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [IntervalSource.endpoints, show t.kind ≠ 2 by omega, if_false]
    have hcv := cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2
    intro x hx hy
    exact hcv x (h.2.1.trans hx) (hy.trans h.2.2)
  by_cases h1 : t.kind = 1
  · simp only [if_neg h0, if_pos h1, Bool.and_eq_true] at h
    simpa only [IntervalSource.endpoints, show t.kind ≠ 2 by omega, if_false] using
      (cover_of_validated_bits h.1 h.2)
  by_cases h2 : t.kind = 2
  · simp only [if_neg h0, if_neg h1, if_pos h2, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [IntervalSource.endpoints, if_pos h2]
    apply cover_reflected_bits h.1.1.1.1 _ (tightlySorted_nodup h.1.1.1.2) h.1.2 h.2.1 h.2.2
    intro x hx
    apply List.mem_toFinset.mpr
    have hx' := List.mem_toFinset.mp hx
    rw [h.1.1.2] at hx'
    exact List.mem_of_mem_take hx'
  · simp [h0, h1, h2] at h

structure SweepInterval where
  source : IntervalSource
  multiple : ℕ
  shift : ℕ
  remainUntil : ℕ

def sweepIntervalOk (n s first stop : ℕ) (c : CoreCoverage) (a : SweepInterval) : Bool :=
  let (low, high) := a.source.endpoints c
  let slope := 2 * n - s + a.multiple
  a.source.ok n c &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ low + a.shift + slope * (stop - 1) ≤ s)

theorem sweepIntervalOk_closes {ss : List Slot} {first stop : ℕ}
    {c : CoreCoverage} {a : SweepInterval}
    (h : sweepIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop c a = true) : HeadRangeClosed ss 0 first stop := by
  dsimp [sweepIntervalOk] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (intervalSource_ok_covers h.1) h.2.2.2.2.1 h.2.2.2.2.2

def bestSweepFrom (n s first stop : ℕ) (ss : List Slot)
    (c : CoreCoverage) (sources : List IntervalSource) : Option SweepInterval :=
  ([0, 1] ++ ss.map Slot.prime).foldl (fun best h =>
    sources.foldl (fun best source =>
      let (lo, hi) := IntervalSource.endpoints c source
      let slope := 2 * n - s + h
      [0, n].foldl (fun best shift =>
        let endAt := min stop ((s - (lo + shift)) / slope + 1)
        if first < endAt && lo + shift ≤ s && s ≤ hi + shift + slope * first &&
          (best.map SweepInterval.remainUntil).getD first < endAt
        then some ⟨source, h, shift, endAt⟩
        else best) best) best) none

def bestSweepInterval (n s first stop : ℕ) (ss : List Slot)
    (c : CoreCoverage) : Option SweepInterval :=
  (bestSweepFrom n s first stop ss c c.central).orElse (fun _ =>
    let runs := bitRuns (subsetBits c.small) (c.small.sum + 1)
    let sources := runs.map (fun (l, h) => ⟨1, l, h⟩) ++
      runs.map (fun (l, h) => ⟨2, l, h⟩)
    bestSweepFrom n s first stop ss c sources)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

def minimumAutoOk (fallback : ℕ → List ℕ) (b : Box) : Bool :=
  minimumOk fallback b || automaticWitnessOk b.minimum

theorem minimumAutoOk_closes {fallback : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumAutoOk fallback b = true) : b.Closed := by
  rcases Bool.or_eq_true_iff.mp h with hm | hw
  · exact minimumOk_closes hnondef hm
  · exact automaticWitnessOk_closes hw

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

def sweepStep (fallback : ℕ → List ℕ) (ss : List Slot)
    (c : CoreCoverage) (first stop : ℕ) : Option ℕ :=
  let fs := ss.map Slot.minimum
  let n := number fs
  let s := divisorSum fs
  match bestSweepInterval n s first stop ss c with
  | some a =>
    if sweepIntervalOk n s first a.remainUntil c a then some a.remainUntil else none
  | none =>
    if first % 2 = 0 || first.minFac ≠ first then some (first + 1)
    else
      let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
      if 2 * number b.minimum ≤ divisorSum b.minimum && minimumAutoOk fallback b
      then some (first + 1)
      else none

theorem sweepStep_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {c : CoreCoverage} {first stop next : ℕ}
    (h : sweepStep fallback ss c first stop = some next) :
    HeadRangeClosed ss 0 first next := by
  unfold sweepStep at h
  dsimp only at h
  split at h
  · next a ha =>
    split at h
    · have eq := Option.some.inj h
      rw [← eq]
      exact sweepIntervalOk_closes ‹_›
    · contradiction
  · split at h
    · next hc =>
      have eq := Option.some.inj h
      rw [← eq]
      apply headRange_single
      intro hp ho
      have hc' : first % 2 = 0 ∨ first.minFac ≠ first := by simpa using hc
      rcases hc' with he | hn
      · obtain ⟨k, hk⟩ := ho
        omega
      · exact (hn hp.minFac_eq).elim
    · split at h
      · next hb =>
        have eq := Option.some.inj h
        rw [← eq]
        apply headRange_single
        intro _ _
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact minimumAutoOk_closes hb.1 hb.2
      · contradiction

def sweepReplay (fallback : ℕ → List ℕ) (ss : List Slot) (c : CoreCoverage)
    (stop : ℕ) : ℕ → ℕ → Bool
  | 0, first => decide (stop ≤ first)
  | fuel + 1, first =>
    if stop ≤ first then true
    else match sweepStep fallback ss c first stop with
    | none => false
    | some next => decide (first < next) && sweepReplay fallback ss c stop fuel next

theorem sweepReplay_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {c : CoreCoverage} {fuel first stop : ℕ}
    (h : sweepReplay fallback ss c stop fuel first = true) :
    HeadRangeClosed ss 0 first stop := by
  induction fuel generalizing first with
  | zero =>
    simp only [sweepReplay, decide_eq_true_eq] at h
    intro q hqlo hqhi
    omega
  | succ fuel ih =>
    rw [sweepReplay] at h
    split at h
    · intro q hqlo hqhi
      omega
    split at h
    · contradiction
    · next next hstep =>
      exact headRange_join (sweepStep_sound hstep) (ih (Bool.and_eq_true_iff.mp h).2)

def closeSweepOk (fallback : ℕ → List ℕ) (ss : List Slot) (fuel first stop : ℕ) : Bool :=
  let fs := ss.map Slot.minimum
  let c := makeCoverage fs
  match bestDeletionBound ss stop with
  | some (i, jump) =>
    if first < jump then
      let ds := decrement fs i
      let z := number ds
      let t := divisorSum ds
      decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (jump - 1) ≤ t) &&
        sweepReplay fallback ss c stop fuel jump
    else sweepReplay fallback ss c stop fuel first
  | none => sweepReplay fallback ss c stop fuel first

theorem closeSweepOk_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {fuel first stop : ℕ} (h : closeSweepOk fallback ss fuel first stop = true) :
    HeadRangeClosed ss 0 first stop := by
  unfold closeSweepOk at h
  dsimp only at h
  split at h
  · next i jump heq =>
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact headRange_join (headRange_decrement_nondeficient h.1.1 rfl rfl h.1.2.1 h.1.2.2)
        (sweepReplay_sound h.2)
    · exact sweepReplay_sound h
  · exact sweepReplay_sound h

end OddWeirdSubproblems
end

section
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

theorem sweep_threshold_closes {ss : List Slot} {p r : ℕ} {fallback : ℕ → List ℕ}
    (hdef : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (hcheck : r = 0 →
      let b : Box := ⟨ss, p, 1⟩
      closeSweepOk fallback ss 5000 p (nextThreshold b) = true)
    (hskip : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next hskip
  intro q hp hq hprime ho
  cases r with
  | zero => exact closeSweepOk_sound (hcheck rfl) q hp hq hprime ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq hdef
    have h := Nat.mul_le_mul_right q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact le_trans h (Nat.add_le_add_right hu _)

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

def wideReplay (fallback : ℕ → List ℕ) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumAutoOk fallback b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else if 0 < b.remaining && b.next < nextThreshold b then
      (if b.remaining = 1 then closeSweepOk fallback b.slots 5000 b.next (nextThreshold b) else true) &&
      wideReplay fallback cut fuel {b with next := nextThreshold b}
    else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      wideReplay fallback cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      wideReplay fallback cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        wideReplay fallback cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          wideReplay fallback cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem wideReplay_closes {fallback : ℕ → List ℕ} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : wideReplay fallback cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [wideReplay] at h
  | succ fuel ih =>
    rw [wideReplay] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact minimumAutoOk_closes ‹_› h
    next hnondef =>
      split at h
      · exact close_of_upperNum_le hlo ‹_›
      split at h
      next hguard =>
        obtain ⟨hr, hnext⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using hguard
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        rcases b with ⟨ss, p, r⟩
        cases r with
        | zero => exact (Nat.lt_irrefl 0 hr).elim
        | succ r =>
          have hnd : divisorSum (ss.map Slot.minimum) <
              2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
          apply sweep_threshold_closes (fallback := fallback) hnd _ (ih (hlo.trans hnext) (nextThreshold_odd _) h₂)
          intro heq
          subst r
          simpa using h₁
      next =>
        split at h
        next i s hs =>
          have hi : b.slots[i]? = some s := by
            obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
            cases hg : b.slots[j]? <;> simp_all
          split at h
          · contradiction
          · have hf : s.fixed = false := by simp_all
            obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
            exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
        next =>
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => contradiction
          | succ r =>
            obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
            have hodd' : Odd (p + 2) := by
              obtain ⟨k, hk⟩ := hodd
              exact ⟨k + 1, by dsimp at hk; omega⟩
            have hlo' : 1 < p + 2 := by dsimp at hlo; omega
            apply close_split_next hodd (ih hlo' hodd' hskip)
            intro hp
            exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A structurally recursive composite test for certificate replay. Finding
any proper factor is sufficient to omit a prime branch. -/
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
end

section
namespace OddWeirdSubproblems

/-- A supplied seed and its adjoining weights certify an interval without
recomputing or sorting every proper divisor of the core. -/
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

def literalSweepOk (ss : List Slot) (stop : ℕ) : ℕ → List SweepAction → Bool
  | first, [] => decide (stop ≤ first)
  | first, a :: acts =>
    sweepActionOk ss first a && literalSweepOk ss stop (a.stop first) acts

theorem literalSweepOk_closes {ss : List Slot} {first stop : ℕ} {acts : List SweepAction}
    (h : literalSweepOk ss stop first acts = true) : HeadRangeClosed ss 0 first stop := by
  induction acts generalizing first with
  | nil =>
    simp only [literalSweepOk, decide_eq_true_eq] at h
    intro q hlo hhi
    omega
  | cons a acts ih =>
    obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp h
    exact headRange_join (sweepActionOk_closes ha) (ih ht)

structure LiteralInputs where
  point : Box → List ℕ
  sweep : Box → List SweepAction

theorem literal_threshold_closes {ss : List Slot} {p r : ℕ} {acts : List SweepAction}
    (hdef : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (hcheck : r = 0 →
      let b : Box := ⟨ss, p, 1⟩
      literalSweepOk ss (nextThreshold b) p acts = true)
    (hskip : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next hskip
  intro q hp hq hprime ho
  cases r with
  | zero => exact literalSweepOk_closes (hcheck rfl) q hp hq hprime ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq hdef
    have h := Nat.mul_le_mul_right q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact le_trans h (Nat.add_le_add_right hu _)

def literalReplay (inputs : LiteralInputs) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk (fun _ => inputs.point b) b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else if 0 < b.remaining && b.next < nextThreshold b then
      (if b.remaining = 1 then literalSweepOk b.slots (nextThreshold b) b.next (inputs.sweep b) else true) &&
      literalReplay inputs cut fuel {b with next := nextThreshold b}
    else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      literalReplay inputs cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      literalReplay inputs cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        literalReplay inputs cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if mayBeOddPrime b.next then
          literalReplay inputs cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem literalReplay_closes {inputs : LiteralInputs} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : literalReplay inputs cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [literalReplay] at h
  | succ fuel ih =>
    rw [literalReplay] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact minimumOk_closes ‹_› h
    next hnondef =>
      split at h
      · exact close_of_upperNum_le hlo ‹_›
      split at h
      next hguard =>
        obtain ⟨hr, hnext⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using hguard
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        rcases b with ⟨ss, p, r⟩
        cases r with
        | zero => exact (Nat.lt_irrefl 0 hr).elim
        | succ r =>
          have hnd : divisorSum (ss.map Slot.minimum) <
              2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
          apply literal_threshold_closes (acts := inputs.sweep ⟨ss, p, r + 1⟩) hnd _ (ih (hlo.trans hnext) (nextThreshold_odd _) h₂)
          intro heq
          subst r
          simpa using h₁
      next =>
        split at h
        next i s hs =>
          have hi : b.slots[i]? = some s := by
            obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
            cases hg : b.slots[j]? <;> simp_all
          split at h
          · contradiction
          · have hf : s.fixed = false := by simp_all
            obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
            exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
        next =>
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => contradiction
          | succ r =>
            obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
            have hodd' : Odd (p + 2) := by
              obtain ⟨k, hk⟩ := hodd
              exact ⟨k + 1, by dsimp at hk; omega⟩
            have hlo' : 1 < p + 2 := by dsimp at hlo; omega
            apply close_split_next hodd (ih hlo' hodd' hskip)
            intro hp
            exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Recover a short interval proof using a selected shift and endpoint. The
arithmetic checker subsequently verifies every generated divisor and sum. -/
def recoverInterval (fs : Coordinates) (first h shift : ℕ) : Option LiteralInterval :=
  let n := number fs
  let s := divisorSum fs
  let d := 2 * n - s
  let candidates := sortDivisors 20 (divisorsAtMost fs (min 1024 (n - 1)))
  let seed := smallPrefix 1024 candidates
  let lo := effectiveLow (subsetBits seed) seed.sum
  let hi := seed.sum - lo
  let goal := s - (shift + (d + h) * first)
  (sparseGrowth fs lo (seed.getLast?.getD 0) goal 96 hi 0).map (fun ds =>
    ⟨seed, ds, lo, hi, h, shift⟩)

theorem recoverInterval_closes {ss : List Slot} {first stop h shift : ℕ}
    (hcheck : match recoverInterval (ss.map Slot.minimum) first h shift with
      | none => false
      | some cert => sweepActionOk ss first (.interval stop cert)) :
    HeadRangeClosed ss 0 first stop := by
  split at hcheck
  · contradiction
  · exact sweepActionOk_closes (by simpa using hcheck)

def packedIndexWitness (fs : Coordinates) (slot h : ℕ) : List ℕ :=
  let n := number fs
  let s := divisorSum fs
  (sparseHintedWitness fs slot h (s - 2 * n)).getD [] |> sortDivisors 30

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Read a bounded base-128 natural number from a byte list. -/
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

def bytesFromNat : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % 256 :: bytesFromNat n (v / 256)

/-- Read a backward copy with the overlap semantics used by LZ compressors. -/
def copyFromBuffer : ℕ → ℕ → Array ℕ → Option (Array ℕ)
  | 0, _, buf => some buf
  | n + 1, distance, buf => do
    if distance = 0 || buf.size < distance then none else
      let byte ← buf[buf.size - distance]?
      copyFromBuffer n distance (buf.push byte)

/-- Token 0 is followed by a run of literal bytes, token 1 by a backward
distance and copy length. The checker validates the resulting mathematical
certificates regardless of how this byte stream was produced. -/
def expandTokens : ℕ → List ℕ → Array ℕ → Option (Array ℕ)
  | 0, [], buf => some buf
  | 0, _, _ => none
  | _ + 1, [], buf => some buf
  | fuel + 1, token :: rest, buf =>
    if token = 0 then do
      let (n, bytes) ← readVarNat 64 rest
      if bytes.length < n then none else
        expandTokens fuel (bytes.drop n) (buf ++ (bytes.take n).toArray)
    else if token = 1 then do
      let (distance, rest) ← readVarNat 64 rest
      let (n, tail) ← readVarNat 64 rest
      let buf ← copyFromBuffer n distance buf
      expandTokens fuel tail buf
    else none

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

/-- Use one packed natural for the backward-copy window. The replay checks
the values obtained from the decoder before using them as certificates. -/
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

def decodeSweep : ℕ → List ℕ → Option (List SweepAction × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (action, rest) ← decodeSweepAction bs
    let (actions, rest) ← decodeSweep n rest
    pure (action :: actions, rest)

def decodeWitnessRows : ℕ → ℕ → List ℕ → Option (List (ℕ × List ℕ) × List ℕ)
  | 0, _, rest => some ([], rest)
  | count + 1, previous, bs => do
    let (delta, rest) ← readVarNat 64 bs
    let value := previous + delta
    let (ds, rest) ← readLengthPrefixed rest
    let (rows, rest) ← decodeWitnessRows count value rest
    pure ((value, ds) :: rows, rest)

def decodeSweepRows :
    ℕ → ℕ → List ℕ → Option (List ((ℕ × ℕ) × List SweepAction) × List ℕ)
  | 0, _, rest => some ([], rest)
  | count + 1, previous, bs => do
    let (delta, rest) ← readVarNat 64 bs
    let value := previous + delta
    let (first, rest) ← readVarNat 64 rest
    let (size, rest) ← readVarNat 64 rest
    let (acts, rest) ← decodeSweep size rest
    let (rows, rest) ← decodeSweepRows count value rest
    pure (((value, first), acts) :: rows, rest)

/-- The typed checker receives the decoded data and verifies every rule. A
missing row gives an empty payload and can pass only when that payload itself
justifies the requested closure. -/
def unpackedInputs (raw : List ℕ) : Option LiteralInputs := do
  let (pointCount, rest) ← readVarNat 64 raw
  let (points, rest) ← decodeWitnessRows pointCount 0 rest
  let (sweepCount, rest) ← readVarNat 64 rest
  let (sweeps, []) ← decodeSweepRows sweepCount 0 rest | none
  pure ⟨fun b => (points.lookup (number b.minimum)).getD [],
    fun b => (sweeps.lookup (number b.minimum, b.next)).getD []⟩

def packedInputs (count value : ℕ) : Option LiteralInputs := do
  let data ← expandTokens count (bytesFromNat count value) #[]
  unpackedInputs data.toList

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- Decode the factor and shift hint for a sparse point witness. -/
def decodePoint (b : Box) (data : List ℕ) : Option (List ℕ × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  pure (packedIndexWitness fs i h, rest)

/-- The old rules close a minimum without using a payload when the number
is perfect, an extension is required, or a deletion is nondeficient. -/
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

def decodeStreamAction (b : Box) (first top : ℕ) (bs : List ℕ) :
    Option (SweepAction × List ℕ) := do
  let (tag, rest) ← readVarNat 64 bs
  if tag = 0 then
    let (gap, rest) ← readVarNat 64 rest
    pure (.composite (first + gap), rest)
  else if tag = 1 then
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) rest
    pure (.point ds, rest)
  else
    let selector := (tag - 2) / 2
    let useCore := selector % 2
    let j := selector / 2
    let h := if j < 2 then j else (b.slots[j - 2]?.map Slot.prime).getD 0
    let n := number b.minimum
    let s := divisorSum b.minimum
    let shift := if useCore = 0 then 0 else n
    let candidates := sortDivisors 20 (divisorsAtMost b.minimum (min 1024 (n - 1)))
    let seed := smallPrefix 1024 candidates
    let lo := effectiveLow (subsetBits seed) seed.sum
    let hi := seed.sum - lo
    let slope := 2 * n - s + h
    let stop := min top ((s - shift - lo) / slope + 1)
    if (tag - 2) % 2 = 0 then
      let goal := s - (shift + slope * first)
      let ds ← sortedGrowth b.minimum lo (seed.getLast?.getD 0) goal hi
      pure (.interval stop ⟨seed, ds, lo, hi, h, shift⟩, rest)
    else
      let (ds, rest) ← decodeRankDivisors b.minimum rest
      pure (.interval stop ⟨seed, ds, lo, hi, h, shift⟩, rest)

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

def streamReplay (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BranchPruning) (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else do
      let (closed, data) ← prune.verify b data
      if closed then some data
      else if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
      else if b.upperNum ≤ 2 * b.upperDen then some data
      else if 0 < b.remaining && b.next < nextThreshold b then
        (if b.remaining = 1 then consumeWholeSweep readSweep b (nextThreshold b) data else some data).bind
          (streamReplay readPoint readSweep prune cut fuel {b with next := nextThreshold b})
      else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
      | some (i, s) => do
        if s.fixed then none else
          let data ← streamReplay readPoint readSweep prune cut fuel {b with slots := b.slots.set i {s with fixed := true}} data
          streamReplay readPoint readSweep prune cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
      | none =>
        match b.remaining with
        | 0 => none
        | r + 1 => do
          let data ← streamReplay readPoint readSweep prune cut fuel ⟨b.slots, b.next + 2, r + 1⟩ data
          if mayBeOddPrime b.next then
            streamReplay readPoint readSweep prune cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
          else some data

theorem stream_threshold_closes {readSweep : SweepVerifier} {ss : List Slot} {p r : ℕ} {data : List ℕ}
    (hdef : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (hcheck : r = 0 → ∃ tail,
      let b : Box := ⟨ss, p, 1⟩
      consumeWholeSweep readSweep b (nextThreshold b) data = some tail)
    (hskip : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next hskip
  intro q hp hq hprime ho
  cases r with
  | zero =>
    obtain ⟨tail, h⟩ := hcheck rfl
    exact consumeWholeSweep_closes h q hp hq hprime ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq hdef
    have h := Nat.mul_le_mul_right q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact le_trans h (Nat.add_le_add_right hu _)

theorem streamReplay_closes
    {readPoint : PointReplay} {readSweep : SweepVerifier} {prune : BranchPruning} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.Closed)
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : streamReplay readPoint readSweep prune cut fuel b data = some tail) :
    b.Closed := by
  induction fuel generalizing b data tail with
  | zero => simp [streamReplay] at h
  | succ fuel ih =>
    rw [streamReplay] at h
    split at h
    · exact hcut b ‹_›
    obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
    cases closed
    · simp only [Bool.false_eq_true, if_false] at h
      split at h
      · exact consumeMinimum_closes ‹_› h
      next hnondef =>
        split at h
        · exact close_of_upperNum_le hlo ‹_›
        split at h
        next hguard =>
          obtain ⟨hr, hnext⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using hguard
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => exact (Nat.lt_irrefl 0 hr).elim
          | succ r =>
            have hnd : divisorSum (ss.map Slot.minimum) <
                2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
            have hs : ∃ mid,
                (if r + 1 = 1 then consumeWholeSweep readSweep ⟨ss, p, r + 1⟩
                  (nextThreshold ⟨ss, p, r + 1⟩) input else some input) = some mid ∧
                streamReplay readPoint readSweep prune cut fuel ⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ mid = some tail :=
              Option.bind_eq_some_iff.mp h
            obtain ⟨mid, hmid, hend⟩ := hs
            apply stream_threshold_closes (readSweep := readSweep) (data := input) hnd _
              (ih (hlo.trans hnext) (nextThreshold_odd _) hend)
            intro heq
            subst r
            exact ⟨mid, by simpa using hmid⟩
        next =>
          split at h
          next i s hs =>
            have hi : b.slots[i]? = some s := by
              obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
              cases hg : b.slots[j]? <;> simp_all
            split at h
            · contradiction
            · have hf : s.fixed = false := by simp_all
              obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
              exact close_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
          next =>
            rcases b with ⟨ss, p, r⟩
            cases r with
            | zero => contradiction
            | succ r =>
              obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
              have hodd' : Odd (p + 2) := by
                obtain ⟨k, hk⟩ := hodd
                exact ⟨k + 1, by dsimp at hk; omega⟩
              have hlo' : 1 < p + 2 := by dsimp at hlo; omega
              apply close_split_next hodd (ih hlo' hodd' hskip)
              intro hp
              exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
    · exact prune.sound hprune

theorem checkUnpackedBlock
    {readPoint : PointReplay} {b : Box} {cut : Box → Bool} {fuel count value : ℕ}
    (readSweep : SweepVerifier := .ofActions decodeStreamAction)
    (prune : BranchPruning := .none)
    (hcut : ∀ box, cut box = true → box.Closed) (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : streamReplay readPoint readSweep prune cut fuel b (bytesFromNat count value) = some []) : b.Closed :=
  streamReplay_closes hcut hlo hodd h

def checkPacked (readPoint : PointReplay) (readSweep : SweepVerifier)
    (cut : Box → Bool) (fuel : ℕ) (b : Box) (count value : ℕ) (prune : BranchPruning := .none) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some raw => match streamReplay readPoint readSweep prune cut fuel b raw with
    | some [] => true
    | _ => false

theorem checkPackedBlock
    {readPoint : PointReplay} {b : Box} {cut : Box → Bool} {fuel count value : ℕ}
    (readSweep : SweepVerifier := .ofActions decodeStreamAction)
    (prune : BranchPruning := .none)
    (hcut : ∀ box, cut box = true → box.Closed) (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkPacked readPoint readSweep cut fuel b count value prune = true) : b.Closed := by
  unfold checkPacked at h
  split at h
  · contradiction
  · split at h
    · exact streamReplay_closes hcut hlo hodd ‹_›
    · contradiction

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

theorem checkPackedCuts {readPoint : PointReplay} {readSweep : SweepVerifier}
    {b : Box} {cuts : List Box} (prune : BranchPruning) (hcuts : ClosedCuts cuts)
    (fuel count value : ℕ) (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkPacked readPoint readSweep (fun q => cuts.any (boxEqual q)) fuel b count value prune = true) :
    b.Closed := by
  apply checkPackedBlock (readSweep := readSweep) (prune := prune) _ hlo hodd h
  intro q hq
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
  have hqc := (boxEqual_iff_eq q c).mp he
  subst c
  exact hcuts.closedOfMem hc

end OddWeirdSubproblems
end

section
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

def centralCoverFromGrowth (fs : Coordinates) (growth : List ℕ) : CentralCoverData :=
  let ds := divisorsAtMost fs (min 1024 (number fs - 1))
  let seed := smallPrefix 1024 (sortDivisors 20 ds)
  let low := effectiveLow (subsetBits seed) seed.sum
  ⟨seed, growth, low, seed.sum - low⟩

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

def liftedSweepStep (b : Box) (first stop h shift p e a : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  liftCoverOk fs p e a data &&
    decide (s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧
      (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem liftedSweepStep_closes {b : Box} {first stop h shift p e a : ℕ} {data : CentralCoverData}
    (hmem : (p, e) ∈ b.minimum) (hok : liftedSweepStep b first stop h shift p e a data = true) :
    HeadRangeClosed b.slots 0 first stop := by
  simp only [liftedSweepStep, Bool.and_eq_true, decide_eq_true_eq] at hok
  apply headRange_of_valid_core
  intro hv
  exact headRange_squarefree rfl rfl hok.2.1 hok.2.2.1 hok.2.2.2.1
    (liftCoverOk_sound hv hmem hok.1) hok.2.2.2.2.1 hok.2.2.2.2.2

def readCentralCover (guided : Bool) (fs : Coordinates) (input : List ℕ) :
    Option (CentralCoverData × List ℕ) :=
  if guided then do
    let (growth, tail) ← decodeRankDivisors fs input
    pure (centralCoverFromGrowth fs growth, tail)
  else some (buildCentralCover fs, input)

private def certifiedLiftedAction (b : Box) (first top selector : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (slot, rest) ← readVarNat 64 data
  let (gap, rest) ← readVarNat 64 rest
  let (p, e) ← b.minimum[slot / 8]?
  let base := (p, slot % 8) :: b.minimum.erase (p, e)
  let (cert, rest) ← readCentralCover (decide (32 ≤ selector)) base rest
  let j := (selector % 32) / 2
  let h := if j < 2 then j else (b.slots[j - 2]?.map Slot.prime).getD 0
  let shift := (selector % 2) * number b.minimum
  let stop := min top (first + gap)
  if liftedSweepStep b first stop h shift p e (slot % 8) cert then some (stop, rest) else none

private theorem certifiedLiftedAction_sound {b : Box} {first top selector stop : ℕ} {data tail : List ℕ}
    (hc : certifiedLiftedAction b first top selector data = some (stop, tail)) :
    HeadRangeClosed b.slots 0 first stop := by
  unfold certifiedLiftedAction at hc
  obtain ⟨⟨slot, rest⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  obtain ⟨⟨gap, rest'⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  obtain ⟨⟨p, e⟩, hslot, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  obtain ⟨⟨cert, rest''⟩, _, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  have hm := List.mem_of_getElem? hslot
  generalize hok : liftedSweepStep b first (min top (first + gap)) _ _ p e (slot % 8) cert = ok at hc
  cases ok
  · contradiction
  · have he : min top (first + gap) = stop := by simpa using congrArg (Option.map Prod.fst) hc
    exact he ▸ liftedSweepStep_closes hm hok

def liftedSweep : SweepVerifier where
  run b first top data := do
    let (tag, rest) ← readVarNat 64 data
    if tag < 32 then (SweepVerifier.ofActions decodeStreamAction).run b first top data
    else certifiedLiftedAction b first top (tag - 32) rest
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact (SweepVerifier.ofActions decodeStreamAction).sound h
    · exact certifiedLiftedAction_sound h

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- The modulus carried by the minimum prefix and the divisor sums at its
fixed exponents. -/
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

/-- The modulus survives all admissible exponent increases, and adjoining
any tail preserves both divisibilities. -/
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

theorem paletteModulus_dvd_of_matches {b : Box} {xs ys : Coordinates}
    (hmatch : b.Matches xs ys) :
    paletteModulus b ∣ 2 * number (xs ++ ys) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys) :=
  paletteModulus_dvd_append hmatch.1 ys

/-- In particular, the fixed modulus persists at each intermediate prefix
formed by adjoining the first \(j\) coordinates of the fresh tail. -/
theorem paletteModulus_dvd_take {b : Box} {xs ys : Coordinates}
    (hmatch : b.Matches xs ys) (j : ℕ) :
    paletteModulus b ∣ 2 * number (xs ++ ys.take j) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys.take j) :=
  paletteModulus_dvd_append hmatch.1 (ys.take j)

end OddWeirdSubproblems
end

section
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

/-- Central coverage, low subset sums, and the arithmetic budgets exclude
every weird completion of the box. -/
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

def paletteBudgetsOk : Box → ℕ → CentralCoverData → Bool :=
  paletteBudgetsOkWith false

theorem paletteBudgetsOk_closes {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOk b G data = true) : b.Closed :=
  paletteBudgetsOkWith_closes hdata hok

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

def paletteWithOk (b : Box) (G : ℕ) (data : CentralCoverData) : Bool :=
  data.ok (number b.minimum) (divisorSum b.minimum - number b.minimum) && paletteBudgetsOk b G data

theorem paletteWithOk_closes {b : Box} {G : ℕ} {data : CentralCoverData}
    (hok : paletteWithOk b G data = true) : b.Closed := by
  obtain ⟨hdata, hcheck⟩ := Bool.and_eq_true_iff.mp hok
  apply paletteBudgetsOk_closes _ hcheck
  intro hv
  exact ⟨CentralCoverData.sound (properSum_of_validCoordinates hv) hdata, CentralCoverData.seed_sound hdata⟩

def paletteLiftOk (b : Box) (G p e a : ℕ) (data : CentralCoverData) : Bool :=
  liftCoverOk b.minimum p e a data && paletteBudgetsOk b G data

theorem paletteLiftOk_closes {b : Box} {G p e a : ℕ} {data : CentralCoverData}
    (hmem : (p, e) ∈ b.minimum) (hok : paletteLiftOk b G p e a data = true) : b.Closed := by
  obtain ⟨hdata, hcheck⟩ := Bool.and_eq_true_iff.mp hok
  apply paletteBudgetsOk_closes _ hcheck
  intro hv
  have hc := liftCoverOk_sound hv hmem hdata
  simp only [liftCoverOk, Bool.and_eq_true, decide_eq_true_eq] at hdata
  obtain ⟨_, _, _, heq⟩ := erase_coordinate hv hmem
  obtain ⟨hsnd, hsub⟩ := CentralCoverData.seed_sound hdata.1
  have hdiv : number (b.minimum.erase (p, e)) * p ^ a ∣ number b.minimum := by
    rw [heq]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow p hdata.2.1)
  exact ⟨hc, hsnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdiv)⟩

def paletteOk (b : Box) (G : ℕ) : Bool := paletteWithOk b G (buildCentralCover b.minimum)

theorem paletteOk_closes {b : Box} {G : ℕ} (h : paletteOk b G = true) : b.Closed :=
  paletteWithOk_closes h

end OddWeirdSubproblems
end

section
/-! Build a central interval from a short prefix of a box's known factors. -/

namespace OddWeirdSubproblems

open Finset

/-- At each known prime, check the two inequalities for lifting the cover
to all powers of that prime. -/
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

def prefixPaletteOk : Box → ℕ → ℕ → Bool := prefixPaletteOkWith false

theorem prefixPaletteOk_closes {b : Box} {G k : ℕ} (hok : prefixPaletteOk b G k = true) :
    b.Closed := prefixPaletteOkWith_closes hok

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

open scoped BigOperators

/-- The prime factorization of `n` as an increasing list of prime and exponent pairs. -/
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

theorem primeCoordinates_sigma {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
      ArithmeticFunction.sigma 1 n := by
  rw [primeCoordinates_prod_map,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp

/-- A nonzero natural number has an exact increasing coordinate list for its
prime powers and divisor sum. When the number is odd, so is every row prime. -/
theorem exists_primeCoordinates {n : ℕ} (hn : n ≠ 0) :
    ∃ xs : List (ℕ × ℕ),
      xs.Pairwise (fun x y => x.1 < y.1) ∧
      (∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 ∧ (Odd n → Odd x.1)) ∧
      xs.length = n.primeFactors.card ∧
      (xs.map (fun x => x.1 ^ x.2)).prod = n ∧
      (xs.map (fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
        ArithmeticFunction.sigma 1 n := by
  refine ⟨primeCoordinates n, primeCoordinates_pairwise n, ?_,
    primeCoordinates_length n, primeCoordinates_prod hn, primeCoordinates_sigma hn⟩
  intro x hx
  exact ⟨(primeCoordinates_prime_pos hx).1, (primeCoordinates_prime_pos hx).2,
    fun ho => primeCoordinates_odd ho hx⟩

/-- The first two coordinates in the branch with exact valuation one at three
and a factor of five. All remaining coordinates start at seven. -/
theorem primeCoordinates_three_one_five {n : ℕ} (hodd : Odd n)
    (hthree : n.factorization 3 = 1) (hfive : 5 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, 1) :: (5, n.factorization 5) :: xs ∧
      0 < n.factorization 5 ∧ ∀ x ∈ xs, 7 ≤ x.1 := by
  have hn : n ≠ 0 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hthree]
    decide
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hfive, hn⟩
  have h5' : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5⟩
  let tail := (n.primeFactors.erase 3).erase 5
  have htail (p : ℕ) (hp : p ∈ tail) : 7 ≤ p := by
    have ⟨hp5, hp'⟩ := Finset.mem_erase.mp hp
    have ⟨hp3, hp''⟩ := Finset.mem_erase.mp hp'
    have hp1 := (Nat.prime_of_mem_primeFactors hp'').one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp'')
    omega
  have h3bound : ∀ p ∈ insert 5 tail, 3 ≤ p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · decide
    · exact (by decide : 3 ≤ 7).trans (htail p hp)
  have h5bound : ∀ p ∈ tail, 5 ≤ p := fun p hp => (by decide : 5 ≤ 7).trans (htail p hp)
  have hn3 : 3 ∉ insert 5 tail := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · contradiction
    · have := htail 3 h
      omega
  have hn5 : 5 ∉ tail := by
    intro h
    exact (Finset.mem_erase.mp h).1 rfl
  have hfac : n.primeFactors = insert 3 (insert 5 tail) := by
    rw [show insert 5 tail = n.primeFactors.erase 3 from Finset.insert_erase h5',
      Finset.insert_erase h3]
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_,
    Nat.Prime.factorization_pos_of_dvd (by decide) hn hfive, ?_⟩
  · rw [primeCoordinates, hfac, Finset.sort_insert (· ≤ ·) h3bound hn3,
      Finset.sort_insert (· ≤ ·) h5bound hn5]
    simp [hthree]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

/-- The ordered prime coordinates of an odd multiple of three begin with
the exact valuation at three. -/
theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- The product of the least possible distinct odd primes after the slots. -/
def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

theorem tailMinimum_mono {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closeBelow_of_minimum_ge {b : Box} {B : ℕ}
    (hB : B ≤ number b.minimum * tailMinimum b.next b.remaining) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt hw _
  have hxpos : 0 < number xs := number_pos (primeCoordinates_left hcoord).1
  have hx : number b.minimum ≤ number xs := Nat.le_of_dvd hxpos (minimum_dvd hf)
  have hy' := tailMinimum_le_number ht
  rw [hy] at hy'
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

/-- A root with no fixed coordinates covers every odd integer of the given
support, and the lower product bound rules out sufficiently long supports. -/
theorem noPrimitiveWeirdBelow_of_roots {B k : ℕ}
    (hsize : B ≤ tailMinimum 3 (k + 1))
    (hroots : ∀ r ≤ k, (⟨[], 3, r⟩ : Box).ClosedBelow B)
    {n : ℕ} (hn : n < B) (ho : Odd n) (hw : n.Weird)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  obtain ⟨ys, horder, hprime, _, hprod, _⟩ := exists_primeCoordinates ho.pos.ne'
  have hlocal (x : ℕ × ℕ) (hx : x ∈ ys) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 :=
    ⟨(hprime x hx).1, (hprime x hx).2.2 ho, (hprime x hx).2.1⟩
  have ht : TailFits 3 ys := by
    apply tailFits_of_sorted (by decide : 2 < 3) _ hlocal horder
    intro x hx
    have hp := ((hlocal x hx).1.one_lt)
    obtain ⟨a, ha⟩ := (hlocal x hx).2.1
    omega
  have heq : number ys = n := hprod
  have hlength : ys.length ≤ k := by
    by_contra! hl
    have hmono : ∀ s t : ℕ, s ≤ t → ∀ p : ℕ, 0 < p →
        tailMinimum p s ≤ tailMinimum p t := by
      intro s t h
      induction h with
      | refl => intros; rfl
      | @step t h ih =>
        intro p hp
        exact (ih p hp).trans (by
          rw [tailMinimum]
          exact (tailMinimum_mono (show p ≤ p + 2 by omega) t).trans
            (Nat.le_mul_of_pos_left _ hp))
    have hh := hsize.trans ((hmono _ _ (by omega) 3 (by decide)).trans
      (tailMinimum_le_number ht))
    omega
  exact hroots ys.length hlength [] ys ⟨.nil, ht, rfl⟩
    ⟨fun x hx => (hprime x hx).1, horder⟩ (heq.symm ▸ hn)
    (heq.symm ▸ hw) (heq.symm ▸ hproper)

def replayBelow (B : ℕ) (witness : ℕ → List ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if B ≤ number b.minimum * tailMinimum b.next b.remaining then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replayBelow B witness fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replayBelow B witness fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replayBelow B witness fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replayBelow B witness fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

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

theorem replayBelow_closes {B : ℕ} {witness : ℕ → List ℕ} {fuel : ℕ} {b : Box}
    (hlo : 1 < b.next) (hodd : Odd b.next) (h : replayBelow B witness fuel b = true) :
    b.ClosedBelow B := by
  induction fuel generalizing b with
  | zero => simp [replayBelow] at h
  | succ fuel ih =>
    rw [replayBelow] at h
    split at h
    · exact closeBelow_of_minimum_ge ‹_›
    split at h
    · exact closedBelow_of_closed (minimumOk_closes ‹_› h) B
    split at h
    · exact closedBelow_of_closed (close_of_upperNum_le hlo ‹_›) B
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
        exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp h
        have hodd' : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have hlo' : 1 < p + 2 := by dsimp at hlo; omega
        apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
        intro hp
        exact ih hlo' hodd' (by simpa only [if_pos hp.minFac_eq] using htake)

end OddWeirdSubproblems
end

section
namespace OddWeirdSubproblems

/-- A rank list specifies a lower bound for each initial prime coordinate.
When fewer coordinates occur, the unused lower bounds have no effect. -/
def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

def gapOk (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun j => decide ((lo + j).minFac ≠ lo + j))

def floorSteps : List ℕ → Bool
  | p :: q :: ps => gapOk (p + 2) q && floorSteps (q :: ps)
  | _ => true

theorem no_prime_of_gapOk {lo hi q : ℕ} (h : gapOk lo hi = true)
    (hlo : lo ≤ q) (hhi : q < hi) (hp : q.Prime) : False := by
  simp only [gapOk, List.all_eq_true, decide_eq_true_eq] at h
  have hn := h (q - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at hn
  exact hn hp.minFac_eq

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem tailFits_gap {p q : ℕ} {xs : Coordinates} (h : gapOk p q = true) (ht : TailFits p xs) :
    TailFits q xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, hx⟩ := ht
    have hq : q ≤ r := Nat.le_of_not_gt fun hlt => no_prime_of_gapOk h hlo hlt hprime
    exact ⟨hq, hpos, hprime, hodd, he, hx⟩

theorem rankFloor_of_steps {p : ℕ} {ps : List ℕ} {xs : Coordinates}
    (hsteps : floorSteps (p :: ps) = true) (ht : TailFits p xs) : RankFloor (p :: ps) xs := by
  induction ps generalizing p xs with
  | nil =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      exact ⟨ht.1, trivial⟩
  | cons r ps ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, _, _, _, _, ht⟩ := ht
      obtain ⟨hg, hnext⟩ := Bool.and_eq_true_iff.mp hsteps
      refine ⟨hpq, ih hnext ?_⟩
      exact tailFits_gap hg (tailFits_weaken (by omega : p + 2 ≤ q + 2) ht)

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

private def roughFloors : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

/-- Fang's two starting primes are sufficient below 10^21. The bound uses
the smallest possible ordered support and the limiting prime-power indices. -/
theorem smallOddAbundant_has_three_or_five {n : ℕ} (hn : n < 10 ^ 21)
    (ho : Odd n) (ha : n.Abundant) : 3 ∣ n ∨ 5 ∣ n := by
  by_contra! h
  obtain ⟨xs, horder, hcoord, _, hprod, _⟩ := exists_primeCoordinates ho.pos.ne'
  have hnumber : number xs = n := hprod
  have ht : TailFits 7 xs := by
    apply tailFits_of_sorted (by decide : 2 < 7) _ _ horder
    · intro x hx
      have hprime := (hcoord x hx).1
      have ho' := (hcoord x hx).2.2 ho
      have hd : x.1 ∣ n := by
        have hpow : x.1 ^ x.2 ∣ number xs := by
          apply List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)
        have he := (hcoord x hx).2.1
        exact (dvd_pow_self _ he.ne').trans (hnumber ▸ hpow)
      have h3 : x.1 ≠ 3 := fun eq => h.1 (eq ▸ hd)
      have h5 : x.1 ≠ 5 := fun eq => h.2 (eq ▸ hd)
      have hp := hprime.one_lt
      obtain ⟨k, hk⟩ := ho'
      omega
    · intro x hx
      obtain ⟨hp, he, hodd⟩ := hcoord x hx
      exact ⟨hp, hodd ho, he⟩
  have hlen : xs.length ≤ roughFloors.length := by
    by_contra! hl
    have hr : RankFloor (roughFloors ++ [61]) xs :=
      rankFloor_of_steps (by decide +kernel) ht
    have hb := number_ge_floor_product hr (by simp; omega) (fun x hx =>
      ⟨(hcoord x hx).1, (hcoord x hx).2.1⟩)
    have hh : 10 ^ 21 ≤ (roughFloors ++ [61]).prod := by decide +kernel
    rw [hnumber] at hb
    omega
  have hr : RankFloor roughFloors xs := rankFloor_of_steps (by decide +kernel) ht
  have hbound := floorIndex_upper hr hlen (by
    intro p hp
    simp only [roughFloors, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have hrat : (roughFloors.map limitingIndex).prod < 2 := by decide +kernel
  rw [coordinate_index_eq, divisorSum_eq ⟨fun x hx => (hcoord x hx).1, horder⟩,
    hnumber, ← Nat.abundancyIndex] at hbound
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge (hbound.trans hrat.le)

theorem support_lt_of_floor_product {p B n : ℕ} {ps : List ℕ}
    (hn : n < B) (ho : Odd n) (hp : 2 < p)
    (hfloor : ∀ q ∈ n.primeFactors, p ≤ q)
    (hsteps : floorSteps (p :: ps) = true)
    (hprod : B ≤ (p :: ps).prod) :
    n.primeFactors.card < (p :: ps).length := by
  let xs := primeCoordinates n
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits p xs := by
    apply tailFits_of_sorted hp _ hlocal (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨q, e⟩ := x
    exact hfloor q (mem_primeCoordinates.mp hx).1
  have hr := rankFloor_of_steps hsteps ht
  have hlen : xs.length = n.primeFactors.card := primeCoordinates_length n
  have heq : number xs = n := primeCoordinates_prod ho.pos.ne'
  by_contra! hc
  have h := number_ge_floor_product hr (by omega) (fun x hx =>
    ⟨(hlocal x hx).1, (hlocal x hx).2.2⟩)
  omega

private def floorTo61 : List ℕ := 5 :: roughFloors ++ [61]

theorem oddBelow10Pow21_primeFactors_card_le_sixteen {n : ℕ}
    (hn : n < 10 ^ 21) (ho : Odd n) : n.primeFactors.card ≤ 16 := by
  have hf (q : ℕ) (hq : q ∈ n.primeFactors) : 3 ≤ q := by
    have hprime := Nat.prime_of_mem_primeFactors hq
    obtain ⟨k, hk⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have hmin := hprime.one_lt
    omega
  have h := support_lt_of_floor_product (ps := floorTo61) hn ho (by decide) hf
    (by decide +kernel) (by decide +kernel)
  have h17 : n.primeFactors.card < 17 := by simpa [floorTo61, roughFloors] using h
  omega

theorem coprimeThreeOddBelow10Pow21_primeFactors_card_le_fifteen {n : ℕ}
    (hn : n < 10 ^ 21) (ho : Odd n) (h3 : ¬ 3 ∣ n) : n.primeFactors.card ≤ 15 := by
  have hf (q : ℕ) (hq : q ∈ n.primeFactors) : 5 ≤ q := by
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨k, hk⟩ := ho.of_dvd_nat hd
    have hmin := hprime.one_lt
    have hneq : q ≠ 3 := fun heq => h3 (heq ▸ hd)
    omega
  have h := support_lt_of_floor_product (ps := roughFloors ++ [61]) hn ho (by decide) hf
    (by decide +kernel) (by decide +kernel)
  have h16 : n.primeFactors.card < 16 := by simpa [roughFloors] using h
  omega

theorem coprimeThree_oddAbundant_primeFactors_card_ge_seven {n : ℕ} (ho : Odd n)
    (ha : n.Abundant) (h3 : ¬ 3 ∣ n) : 7 ≤ n.primeFactors.card := by
  by_contra! hc
  let xs := primeCoordinates n
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits 5 xs := by
    apply tailFits_of_sorted (by decide : 2 < 5) _ hlocal (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨p, e⟩ := x
    have hd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
    have hp : p ≠ 3 := fun heq => h3 (heq ▸ hd)
    have hlo := (hlocal (p, e) hx).1.one_lt
    obtain ⟨a, ha⟩ := (hlocal (p, e) hx).2.1
    omega
  have hf : RankFloor [5, 7, 11, 13, 17, 19] xs :=
    rankFloor_of_steps (by decide +kernel) ht
  have hlen : xs.length ≤ 6 := by
    have h := primeCoordinates_length n
    change xs.length = n.primeFactors.card at h
    omega
  have h := floorIndex_upper hf hlen (by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have he : number xs = n := primeCoordinates_prod ho.pos.ne'
  rw [coordinate_index_eq, divisorSum_eq ⟨fun x hx => (hlocal x hx).1,
    primeCoordinates_pairwise n⟩, he, ← Nat.abundancyIndex] at h
  have hlt : ([5, 7, 11, 13, 17, 19].map limitingIndex).prod < 2 := by decide +kernel
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge (h.trans hlt.le)

/-- Exact ranked bound using the five smallest permitted prime divisors. -/
theorem oddCoprimeThreeAtMostFive_abundancyIndex_le {n : ℕ} (ho : Odd n)
    (h3 : ¬ 3 ∣ n) (hc : n.primeFactors.card ≤ 5) :
    n.abundancyIndex ≤ (5 / 4) * (7 / 6) * (11 / 10) * (13 / 12) * (17 / 16) := by
  let xs := primeCoordinates n
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits 5 xs := by
    apply tailFits_of_sorted (by decide : 2 < 5) _ hlocal (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨p, e⟩ := x
    have hd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
    have hp : p ≠ 3 := fun heq => h3 (heq ▸ hd)
    have hlo := (hlocal (p, e) hx).1.one_lt
    obtain ⟨a, ha⟩ := (hlocal (p, e) hx).2.1
    omega
  have hf : RankFloor [5, 7, 11, 13, 17] xs :=
    rankFloor_of_steps (by decide +kernel) ht
  have hlen : xs.length ≤ 5 := (primeCoordinates_length n).symm ▸ hc
  have h := floorIndex_upper hf hlen (by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
  have he : number xs = n := primeCoordinates_prod ho.pos.ne'
  rw [coordinate_index_eq, divisorSum_eq ⟨fun x hx => (hlocal x hx).1,
    primeCoordinates_pairwise n⟩, he, ← Nat.abundancyIndex] at h
  exact h.trans (by decide +kernel)

end OddWeirdSubproblems
end

section
/-! Certified dynamic lower bounds for the distinct primes in a tail. -/

namespace OddWeirdSubproblems

/-- Advance past at most `fuel` odd composite numbers. A stopped scan is
still a lower bound, whether or not its returned endpoint is prime. -/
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
end

section
/-! Propagate a divisor interval using the size bound on each fresh prime. -/

namespace OddWeirdSubproblems

open Finset

/-- The next prime is at most the supplied ceiling, since its suffix
contains as many prime factors at least that large as there are floors. -/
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

/-- A checked table of suffix ceilings verifies the existing interval-lift
inequalities even when the new prime exponents are larger than one. -/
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

private theorem fixed_core_eq {ss : List Slot} {xs : Coordinates}
    (hfits : List.Forall₂ Slot.Fits ss xs)
    (hfixed : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction hfits with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have he : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hfixed s (by simp))).symm
    simp [he, ih (fun t ht => hfixed t (List.mem_cons_of_mem _ ht))]

def boundedTailPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  b.slots.all Slot.fixed && data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G && lowModulusOk data.seed data.low (paletteModulus b) &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T (tailPrimeFloor b.next b.remaining) ceilings

theorem boundedTailPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ} {ceilings : List ℕ}
    (hok : boundedTailPaletteOk B b G k ceilings = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  have hmod := paletteModulus_dvd_of_matches hmatch
  simp only [boundedTailPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfixed, hdata⟩, hliftlow⟩, hlowmod⟩, hP, hodd, hG, hC, hCm, hpre, hCT,
    hratio⟩, hknown⟩, hfresh⟩ := hok
  have he := fixed_core_eq hmatch.1 hfixed
  change xs = b.minimum at he
  subst xs
  let data := buildCentralCover (b.minimum.take k)
  have hvmin := primeCoordinates_left hv
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvmin hdata hpre hC hG hliftlow hknown
  have hT := properSum_of_validCoordinates hvmin
  have htail : knownTailLiftOk data.low G b.minimum ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize le_rfl le_rfl hCT hratio hfresh
  have hdense := (lowDensityOk_sound hnd hliftlow).mono hseed
  have hfull := knownTailLiftOk_sound hv hC hG (hT.symm ▸ hCT) hdense (hT.symm ▸ hcover) htail
  have hdiv : number b.minimum ∣ number (b.minimum ++ ys) := by
    rw [number_append]
    exact dvd_mul_right _ _
  have hsub := properDivisors_subset_of_dvd hw.1.pos hdiv
  apply hw.2
  rw [divisorSum_eq hv] at hmod
  apply pseudoperfect_of_central_and_modulus hw.1
    (hCm.trans (Nat.le_of_dvd hw.1.pos hdiv)) hfull _ hmod.1 hmod.2
  intro x hx hdx
  obtain ⟨s, hss, hsum⟩ := lowModulusOk_sound hnd hlowmod x hx hdx
  exact ⟨s, hss.trans (hseed.trans hsub), hsum⟩


end OddWeirdSubproblems
end

section
/-! Exclude a small abundance excess by restricting the cofactor to one residue class. -/

namespace OddWeirdSubproblems

/-- If a fixed divisor-sum factor divides both values of the abundance
equation, the two cofactors agree modulo that factor divided by its gcd
with the coefficient. The first member of this class at or above the
cofactor floor gives a lower bound. -/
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

/-- The bound rejects a hole when its first available residue exceeds
the cofactor ceiling. -/
theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)


end OddWeirdSubproblems
end

section
/-! Bounded divisor palettes with certified exclusion of missing low excesses. -/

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

/-- The interval hypotheses for the core and every tail position, together
with one certified cofactor residue for each missing low excess. -/
def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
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

theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCentralCover pre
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
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromData hvmin hdata hpreT hC hG hlow hknown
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
end

section
namespace Rank12ParentReplay
open OddWeirdSubproblems

inductive Tree where
  | size | ratio | primitive
  | palette (k gap : Nat) (ceilings residues : List Nat)
  | exponent (index : Nat) (fixed raised : Tree)
  | prime (taken skipped : Tree)
  | composite (skipped : Tree)
  | cut (index : Nat)

def check (cuts : List Box) : Tree → Box → Bool
  | .size, b => decide (10^21 ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod)
  | .ratio, b => decide (rankedUpperNum b ≤ 2 * rankedUpperDen b)
  | .primitive, b => decide (0 < b.remaining ∧ 2 * number b.minimum ≤ divisorSum b.minimum)
  | .palette k g cs rs, b => cofactorPaletteOk (10^21) b g k cs rs
  | .exponent i fixed raised, b =>
    match b.slots[i]? with
    | none => false
    | some s => !s.fixed &&
      check cuts fixed {b with slots := b.slots.set i {s with fixed := true}} &&
      check cuts raised {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
  | .prime taken skipped, ⟨ss,p,r+1⟩ =>
    check cuts taken ⟨ss ++ [⟨p,1,false⟩],p+2,r⟩ && check cuts skipped ⟨ss,p+2,r+1⟩
  | .composite skipped, ⟨ss,p,r+1⟩ =>
    decide (¬ Nat.Prime p) && check cuts skipped ⟨ss,p+2,r+1⟩
  | .prime .., ⟨_,_,0⟩ | .composite .., ⟨_,_,0⟩ => false
  | .cut i, b =>
    match cuts[i]? with
    | some c => boxEqual b c
    | none => false

theorem sound {cuts : List Box} (closed : ∀ c ∈ cuts, c.ClosedBelow (10^21))
    (t : Tree) (b : Box) (hp : 1 < b.next) (ho : Odd b.next)
    (ok : check cuts t b = true) : b.ClosedBelow (10^21) := by
  induction t generalizing b with
  | size => exact closeBelow_of_ranked_minimum_ge ho (of_decide_eq_true ok)
  | ratio => exact closedBelow_of_closed (close_of_ranked_upper hp ho (of_decide_eq_true ok)) _
  | primitive =>
    obtain ⟨hr,h⟩ := of_decide_eq_true ok
    exact closedBelow_of_closed (close_minimum_with_tail hr h) _
  | palette k g cs rs => exact cofactorPaletteOk_closes ok
  | exponent i fixed raised ihf ihr =>
    simp only [check] at ok
    split at ok
    next => contradiction
    next s hs =>
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨hf,h₁⟩,h₂⟩ := ok
      apply closeBelow_split_slot hs (by simpa using hf)
      · exact ihf _ hp ho h₁
      · exact ihr _ hp ho h₂
  | prime taken skipped iht ihs =>
    obtain ⟨ss,p,_|r⟩ := b
    · contradiction
    · have hp' : 1 < p+2 := by omega
      have ho' : Odd (p+2) := by rcases ho with ⟨j,hj⟩; exact ⟨j+1,by dsimp at hj; omega⟩
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
      exact closeBelow_split_next ho (ihs _ hp' ho' h₂) (fun _ => iht _ hp' ho' h₁)
  | composite skipped ih =>
    obtain ⟨ss,p,_|r⟩ := b
    · contradiction
    · have hp' : 1 < p+2 := by omega
      have ho' : Odd (p+2) := by rcases ho with ⟨j,hj⟩; exact ⟨j+1,by dsimp at hj; omega⟩
      obtain ⟨hn,h⟩ := Bool.and_eq_true_iff.mp ok
      exact closeBelow_split_next ho (ih _ hp' ho' h) (fun hprime => (of_decide_eq_true hn hprime).elim)
  | cut i =>
    simp only [check] at ok
    split at ok
    next c h =>
      have heq := (boxEqual_iff_eq b c).mp ok
      subst c
      exact closed b (List.mem_of_getElem? h)
    next => contradiction

end Rank12ParentReplay
end

namespace RankTwelveExport
open OddWeirdSubproblems
abbrev RawBox := List (ℕ × ℕ × Bool) × ℕ × ℕ
def decode (b : RawBox) : Box :=
  ⟨b.1.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), b.2.1, b.2.2⟩
def fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
def closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
theorem tail_iff (ys : Coordinates) (p : ℕ) :
    (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) p ↔ TailFits p ys := by
  induction ys generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    simp only [List.foldr_cons, TailFits, ih]
theorem fitsBox_iff (b : RawBox) (xs ys : Coordinates) :
    fitsBox b xs ys ↔ (decode b).Matches xs ys := by
  simp only [fitsBox, decode, Box.Matches, List.forall₂_map_left_iff, Slot.Fits, tail_iff]
theorem closed_iff (b : RawBox) :
    closed b ↔ (decode b).ClosedBelow (10^21) := by
  unfold closed Box.ClosedBelow
  simp only [fitsBox_iff, PrimeCoordinates, number]
end RankTwelveExport

open OddWeirdSubproblems Rank12ParentReplay RankTwelveExport

namespace RankTwelveCertificate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3475 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],87,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.palette 4 3 [383, 419, 490, 774] [7987586521])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3476 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],135,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [420, 537, 1098] [17653730069]) (.composite (.composite (.prime (.palette 4 3 [417, 525, 1025] [6846793367]) (.composite (.composite (.prime (.palette 4 3 [413, 513, 972] [3778734833]) (.composite (.composite (.prime (.palette 4 3 [410, 505, 923] [14088980531]) (.prime (.palette 4 3 [409, 498, 883] [17336650489]) (.composite (.composite (.prime (.palette 4 3 [406, 489, 846] [17282602747]) (.composite (.prime (.palette 4 3 [404, 484, 800] [10064804399]) (.prime (.palette 4 3 [403, 474, 732] [6721214773]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [399, 455, 666] [14332968203]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [393, 441, 623] [974682637]) (.composite (.prime (.palette 4 3 [391, 437, 604] [13331609249]) (.prime (.palette 4 3 [390, 433, 567] [16888030543]) (.composite (.prime (.palette 4 3 [388, 421, 527] [3078856547]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [383, 408, 481] [7952576869]) (.palette 4 3 [369, 381, 399, 456] [14271798679])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3477 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩],97,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime .primitive (.composite (.prime (.palette 4 3 [512, 1142, 12205] [22693301563]) (.prime (.palette 4 3 [509, 1110, 11309] [16122207521]) (.composite (.prime (.palette 4 3 [502, 1079, 10309] [11434012309]) (.prime (.palette 4 3 [499, 1050, 8685] [17017205507]) (.composite (.prime (.palette 4 3 [493, 972, 7226] [16414826551]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [474, 903, 5960] [14222861369]) (.composite (.prime (.palette 4 3 [469, 870, 5446] [18979476973]) (.composite (.composite (.prime (.palette 4 3 [462, 844, 4788] [3789381199]) (.prime (.palette 4 3 [460, 809, 4344] [18411291317]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [450, 777, 3846] [5929095787]) (.prime (.palette 4 3 [448, 757, 3515] [17430645713]) (.composite (.composite (.prime (.palette 4 3 [442, 728, 3179] [21559831859]) (.composite (.composite (.prime (.palette 4 3 [436, 706, 2885] [20915212301]) (.composite (.prime (.palette 4 3 [433, 685, 2627] [13142990689]) (.composite (.composite (.prime (.palette 4 3 [428, 662, 2423] [7493048131]) (.composite (.composite (.prime (.palette 4 3 [423, 647, 2195] [22708947997]) (.prime (.palette 4 3 [421, 626, 2036] [7564394123]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [414, 607, 1870] [23825244793]) (.prime (.palette 4 3 [412, 597, 1795] [17286640391]) (.composite (.prime (.palette 4 3 [410, 588, 1642] [21866810779]) (.prime (.palette 4 3 [408, 568, 1450] [2364689537]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [400, 537, 1272] [8675779133]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [393, 518, 1172] [4288310681]) (.composite (.prime (.palette 4 3 [391, 511, 1121] [20367752269]) (.prime (.palette 4 3 [390, 504, 1065] [22735125947]) (.composite (.prime (.palette 4 3 [387, 493, 1012] [13902049711]) (.composite (.composite (.prime (.palette 4 3 [384, 485, 939] [1460850217]) (.prime (.palette 4 3 [383, 473, 873] [19083791543]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [378, 458, 800] [11356978213]) (.composite (.composite (.prime (.palette 4 3 [375, 448, 747] [13359788359]) (.composite (.composite (.prime (.palette 4 3 [372, 438, 708] [6129336001]) (.composite (.composite (.prime (.palette 4 3 [369, 431, 672] [14027768227]) (.prime (.palette 4 3 [368, 425, 644] [5500314953]) (.composite (.composite (.prime (.palette 4 3 [366, 417, 616] [3539997419]) (.composite (.prime (.palette 4 3 [364, 413, 583] [12823728223]) (.prime (.palette 4 3 [363, 404, 533] [22516155461]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [359, 388, 485] [18349303291]) (.palette 4 3 [341, 353, 377, 454] [9139157063])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3478 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨71,1,true⟩],97,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.palette 4 3 [488, 1073, 11188] [406244891]) (.composite (.prime (.palette 4 3 [481, 1041, 10142] [25493707807]) (.prime (.palette 4 3 [478, 1012, 9398] [19622753549]) (.composite (.prime (.palette 4 3 [472, 983, 8566] [22157589361]) (.prime (.palette 4 3 [469, 957, 7217] [10788905543]) (.composite (.prime (.palette 4 3 [464, 886, 6005] [23560124779]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [446, 823, 4953] [28306115141]) (.composite (.prime (.palette 4 3 [441, 793, 4525] [17208314857]) (.composite (.composite (.prime (.palette 4 3 [435, 769, 3979] [23261837731]) (.prime (.palette 4 3 [433, 738, 3610] [11605314833]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [423, 708, 3196] [1438019983]) (.prime (.palette 4 3 [421, 690, 2921] [12227048957]) (.composite (.composite (.prime (.palette 4 3 [415, 664, 2641] [14358530231]) (.composite (.composite (.prime (.palette 4 3 [410, 644, 2397] [1850887049]) (.composite (.prime (.palette 4 3 [407, 625, 2183] [9485003341]) (.composite (.composite (.prime (.palette 4 3 [402, 603, 2014] [28528693639]) (.composite (.composite (.prime (.palette 4 3 [398, 590, 1824] [21059976793]) (.prime (.palette 4 3 [396, 571, 1692] [13742734127]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [389, 553, 1554] [28281441157]) (.prime (.palette 4 3 [388, 544, 1492] [12586261499]) (.composite (.prime (.palette 4 3 [385, 536, 1364] [22686156031]) (.prime (.palette 4 3 [384, 518, 1205] [2101846253]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [376, 489, 1057] [19523480057]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [369, 472, 973] [15467087909]) (.composite (.prime (.palette 4 3 [367, 466, 932] [19046064841]) (.prime (.palette 4 3 [366, 459, 885] [3226387103]) (.composite (.prime (.palette 4 3 [364, 450, 841] [2795764099]) (.composite (.composite (.prime (.palette 4 3 [361, 442, 780] [8944420213]) (.prime (.palette 4 3 [360, 432, 726] [15037426667]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [355, 418, 665] [10258424257]) (.composite (.composite (.prime (.palette 4 3 [352, 408, 620] [24647228731]) (.composite (.composite (.prime (.palette 4 3 [350, 399, 588] [18433590829]) (.composite (.composite (.prime (.palette 4 3 [347, 393, 559] [1121541223]) (.prime (.palette 4 3 [346, 387, 535] [23589019157]) (.composite (.composite (.prime (.palette 4 3 [344, 380, 512] [15187306511]) (.composite (.prime (.palette 4 3 [342, 376, 484] [20986440307]) (.prime (.palette 4 3 [341, 368, 443] [9201440609]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [337, 354, 403] [27288397279]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3479 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],77,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [496, 1172, 14160] [5182406081]) (.composite (.composite (.prime (.palette 4 3 [484, 1084, 11637] [11018229707]) (.composite (.composite (.composite (.prime (.palette 4 3 [471, 1017, 10055] [6103571059]) (.composite (.prime (.palette 4 3 [464, 987, 9115] [11312169623]) (.prime (.palette 4 3 [461, 959, 8446] [7634314741]) (.composite (.prime (.palette 4 3 [456, 932, 7699] [22783015289]) (.prime (.palette 4 3 [453, 907, 6486] [31871426047]) (.composite (.prime (.palette 4 3 [447, 840, 5397] [12976482371]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [430, 780, 4451] [1092186349]) (.composite (.prime (.palette 4 3 [426, 751, 4067] [29238016433]) (.composite (.composite (.prime (.palette 4 3 [419, 729, 3576] [23939397179]) (.prime (.palette 4 3 [417, 699, 3244] [30350764057]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [408, 671, 2872] [13753064327]) (.prime (.palette 4 3 [406, 654, 2625] [31155471973]) (.composite (.composite (.prime (.palette 4 3 [401, 629, 2374] [9133510639]) (.composite (.composite (.prime (.palette 4 3 [396, 610, 2154] [23100720721]) (.composite (.prime (.palette 4 3 [393, 592, 1962] [21190108469]) (.composite (.composite (.prime (.palette 4 3 [388, 572, 1810] [2112005951]) (.composite (.composite (.prime (.palette 4 3 [384, 559, 1639] [17779627937]) (.prime (.palette 4 3 [382, 541, 1520] [15794143783]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [375, 524, 1397] [16153975853]) (.prime (.palette 4 3 [374, 516, 1341] [12295440211]) (.composite (.prime (.palette 4 3 [372, 508, 1226] [4649034359]) (.prime (.palette 4 3 [370, 491, 1083] [21850661077]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [363, 464, 949] [12627734593]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [357, 447, 875] [7301565901]) (.composite (.prime (.palette 4 3 [354, 441, 837] [17158338449]) (.prime (.palette 4 3 [353, 436, 795] [23230225687]) (.composite (.prime (.palette 4 3 [351, 426, 756] [9767707931]) (.composite (.composite (.prime (.palette 4 3 [348, 419, 701] [16974265757]) (.prime (.palette 4 3 [347, 409, 652] [3800248003]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [343, 396, 598] [13195532873]) (.composite (.composite (.prime (.palette 4 3 [340, 387, 558] [6083605139]) (.composite (.composite (.prime (.palette 4 3 [337, 378, 529] [10623488021]) (.composite (.composite (.prime (.palette 4 3 [335, 373, 502] [30970951967]) (.prime (.palette 4 3 [334, 367, 481] [14969924413]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [106, 115, 131, 179] [198209917])) (.composite (.prime (.exponent 7 (.palette 4 3 [313, 476, 1057, 11076] []) (.palette 4 3 [103, 109, 116, 133] [168108373])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [308, 452, 958, 8925] [24477702053]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [301, 434, 891, 7424] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [298, 425, 848, 6606] []) .size) (.prime (.exponent 7 (.palette 4 3 [297, 417, 816, 5905] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [294, 409, 779, 4789] [43170643031]) .size) (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [402, 715, 3911] [16980424001]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [386, 664, 3226] [36143687119]) (.composite (.prime (.palette 4 3 [382, 640, 2947] [41837672123]) (.composite (.composite (.prime (.palette 4 3 [377, 621, 2591] [27005558249]) (.prime (.palette 4 3 [375, 595, 2351] [16687100467]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [366, 571, 2081] [4211960237]) (.prime (.palette 4 3 [365, 556, 1903] [13296931063]) (.composite (.composite (.prime (.palette 4 3 [360, 536, 1720] [39446652709]) (.composite (.composite (.prime (.palette 4 3 [355, 519, 1561] [10132772251]) (.composite (.prime (.palette 4 3 [353, 504, 1422] [35484900839]) (.composite (.composite (.prime (.palette 4 3 [349, 487, 1312] [16495948181]) (.composite (.composite (.prime (.palette 4 3 [345, 476, 1188] [18679143947]) (.prime (.palette 4 3 [343, 461, 1102] [42825836173]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [337, 446, 1012] [29161171343]) (.prime (.palette 4 3 [336, 439, 971] [14555827441]) (.composite (.prime (.palette 4 3 [334, 433, 889] [5671826429]) (.prime (.palette 4 3 [333, 418, 785] [34701074887]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [326, 395, 688] [3396354283]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [290, 382, 652, 3112] [43178044589]) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [281, 363, 593, 2530] [34472581411]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [279, 354, 566, 2156] [36633398687]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [276, 347, 531, 1870] []) .size) (.prime (.exponent 7 (.palette 4 3 [275, 338, 506, 1632] []) .size) (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [270, 329, 476, 1392] [46241611433]) .size) (.prime (.exponent 7 (.palette 4 3 [269, 323, 455, 1242] [42396367147]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [267, 315, 433, 1084] [22110448321]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [264, 308, 412, 950] [268563199]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [263, 302, 393, 856] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [260, 295, 378, 748] []) .size) .ratio))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3480 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],67,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime (.palette 4 3 [517, 1043, 8307] [13150565669]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [497, 968, 6852] [10868256811]) (.composite (.prime (.palette 4 3 [492, 932, 6260] [3110013767]) (.composite (.composite (.prime (.palette 4 3 [484, 905, 5504] [11927425901]) (.prime (.palette 4 3 [482, 868, 4994] [16928959903]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [471, 833, 4421] [20618748353]) (.prime (.palette 4 3 [469, 811, 4041] [1437551347]) (.composite (.composite (.prime (.palette 4 3 [463, 781, 3654] [3807346201]) (.composite (.composite (.prime (.palette 4 3 [457, 757, 3316] [19626305959]) (.composite (.prime (.palette 4 3 [453, 735, 3020] [18396368291]) (.composite (.composite (.prime (.palette 4 3 [448, 710, 2786] [17636095049]) (.composite (.composite (.prime (.palette 4 3 [443, 694, 2523] [9010660823]) (.prime (.palette 4 3 [441, 672, 2340] [20011431457]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [434, 650, 2150] [5897800427]) (.prime (.palette 4 3 [432, 640, 2064] [5617522069]) (.composite (.prime (.palette 4 3 [429, 631, 1888] [12803644241]) (.prime (.exponent 8 (.palette 4 3 [428, 609, 1668] [423009260803]) .size) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [419, 576, 1462] [16765274167]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [412, 555, 1347] [8275999819]) (.composite (.prime (.palette 4 3 [409, 548, 1289] [13720227431]) (.prime (.palette 4 3 [408, 541, 1224] [18125745073]) (.composite (.prime (.palette 4 3 [406, 529, 1163] [19357638029]) (.composite (.composite (.prime (.palette 4 3 [402, 520, 1080] [8252896763]) (.prime (.palette 4 3 [401, 508, 1004] [19768126117]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [396, 492, 920] [12324073967]) (.composite (.composite (.prime (.palette 4 3 [393, 480, 859] [14340530261]) (.composite (.composite (.prime (.palette 4 3 [390, 469, 814] [6776048579]) (.palette 4 3 [353, 387, 462, 773] [5579642197])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3481 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],67,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime .primitive (.composite (.prime (.palette 4 3 [557, 1540, 30029] [5437609537]) (.prime (.palette 4 3 [552, 1460, 25687] [6020540879]) (.composite (.composite (.prime (.palette 4 3 [537, 1369, 21069] [16384389833]) (.composite (.prime (.palette 4 3 [529, 1290, 17159] [4329586429]) (.composite (.composite (.prime (.palette 4 3 [516, 1193, 14101] [21747385183]) (.composite (.composite (.composite (.prime (.palette 4 3 [502, 1120, 12184] [21881644391]) (.composite (.prime (.palette 4 3 [495, 1087, 11046] [383964667]) (.prime (.palette 4 3 [492, 1056, 10235] [20088255329]) (.composite (.prime (.palette 4 3 [486, 1026, 9329] [14843247061]) (.prime (.palette 4 3 [483, 999, 7860] [23148977603]) (.composite (.prime (.palette 4 3 [477, 925, 6540] [18546946039]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [459, 859, 5394] [19236966521]) (.composite (.prime (.palette 4 3 [454, 827, 4928] [5598168877]) (.composite (.composite (.prime (.palette 4 3 [447, 803, 4333] [14907851791]) (.prime (.palette 4 3 [445, 770, 3931] [13540201973]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [435, 739, 3480] [8866318123]) (.prime (.palette 4 3 [433, 720, 3181] [610659857]) (.composite (.composite (.prime (.palette 4 3 [427, 693, 2877] [7733904371]) (.composite (.composite (.prime (.palette 4 3 [422, 672, 2610] [11874339149]) (.composite (.prime (.palette 4 3 [419, 652, 2377] [16069019041]) (.composite (.composite (.prime (.palette 4 3 [414, 630, 2193] [2231620099]) (.composite (.composite (.prime (.palette 4 3 [409, 616, 1986] [6335637853]) (.prime (.palette 4 3 [408, 596, 1842] [7298792267]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [400, 577, 1693] [26218307257]) (.prime (.palette 4 3 [399, 568, 1625] [25808197319]) (.composite (.prime (.palette 4 3 [396, 560, 1486] [16876531291]) (.prime (.palette 4 3 [395, 541, 1313] [3148249793]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [387, 511, 1151] [12085086077]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [380, 492, 1060] [16106828249]) (.composite (.prime (.palette 4 3 [378, 486, 1015] [19824313741]) (.prime (.palette 4 3 [377, 480, 964] [12185085563]) (.composite (.prime (.palette 4 3 [375, 469, 916] [6357806959]) (.composite (.composite (.prime (.palette 4 3 [371, 462, 850] [1168250473]) (.prime (.palette 4 3 [370, 450, 790] [5259967607]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [365, 436, 724] [24527588197]) (.composite (.composite (.prime (.palette 4 3 [363, 426, 676] [16262817031]) (.composite (.composite (.prime (.palette 4 3 [360, 416, 641] [13860273409]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3482 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],49,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [298, 506, 1394, 27385] [34815234901]) (.palette 4 3 [107, 130, 181, 464] [485895599])) (.prime (.palette 4 3 [296, 485, 1271, 22133] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [289, 461, 1161, 17090] []) (.palette 4 3 [101, 113, 141, 255] [264951071])) (.composite (.prime (.exponent 7 (.palette 4 3 [285, 448, 1070, 13796] [7342936369]) (.palette 4 3 [98, 108, 126, 194] [103421639])) (.prime (.exponent 7 (.palette 4 3 [283, 433, 989, 11005] [27240091103]) (.palette 4 3 [96, 103, 115, 150] [635141351])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [277, 415, 896, 8282] [21332344121]) (.palette 4 3 [93, 96, 100, 104] [434306039])) (.composite (.prime (.exponent 7 (.palette 4 3 [274, 398, 808, 6478] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [269, 378, 733, 5220] [52550418031]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [263, 363, 681, 4342] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [261, 355, 649, 3864] []) .size) (.prime (.exponent 7 (.palette 4 3 [259, 349, 624, 3453] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [257, 342, 596, 2801] [19580200837]) .size) (.prime (.exponent 7 (.palette 4 3 [256, 336, 547, 2288] [7941308051]) .size) .ratio)))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [97, 110, 134, 191, 516] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [288, 468, 1204, 19882] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [281, 445, 1101, 15352] []) (.palette 4 3 [98, 109, 134, 229] [196844177])) (.composite (.prime (.exponent 7 (.palette 4 3 [277, 433, 1014, 12393] [25026803743]) (.palette 4 3 [95, 104, 120, 174] [566275433])) (.prime (.exponent 7 (.palette 4 3 [275, 417, 938, 9886] [27896708561]) (.palette 4 3 [94, 100, 109, 135] [694038857])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [270, 400, 849, 7440] [55386144407]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [266, 384, 766, 5819] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [262, 365, 695, 4689] [34240051777]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [256, 350, 646, 3900] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [254, 343, 615, 3471] []) .size) (.prime (.exponent 7 (.palette 4 3 [252, 336, 592, 3102] []) .size) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [330, 565, 2516] [4533017431]) .ratio) .size) .ratio)))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [93, 104, 120, 156, 336] [40905920827]) .size)) (.prime (.palette 4 3 [209, 279, 440, 1083, 14849] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [205, 268, 415, 951, 10913] []) (.exponent 6 (.palette 4 3 [88, 93, 102, 116, 162] []) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [263, 392, 855, 8215] [58777014269]) (.palette 4 3 [90, 94, 100, 112] [717834773])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [257, 376, 774, 6182] [52353149003]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [254, 361, 698, 4836] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [250, 343, 633, 3897] [81364847533]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [245, 329, 588, 3241] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [242, 322, 560, 2884] []) .size) (.prime (.exponent 7 (.palette 4 3 [241, 316, 539, 2578] []) .size) .ratio)))))))))))))))) (.exponent 6 (.palette 4 3 [86, 90, 94, 101, 115] [33713825587]) .size)) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [256, 373, 763, 6013] [39080775781]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [253, 358, 689, 4703] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [248, 340, 624, 3790] [81911513891]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [243, 326, 580, 3152] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [240, 319, 553, 2805] []) .size) (.prime (.exponent 7 .ratio .size) .ratio))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [248, 349, 662, 4346] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [243, 331, 600, 3502] [29894746517]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [238, 317, 558, 2913] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [236, 311, 531, 2592] []) .size) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [197, 240, 326, 585, 3333] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [231, 305, 526, 2585] []) .size) .ratio)))) .size) .ratio))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3483 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],67,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3481,(by simp)⟩) (.exponent 6 (.composite (.prime (.exponent 7 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.cut 0)))))))))) (.palette 4 3 [127, 170, 289, 1371] [268561321])) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 3 [569, 1740, 45218] [22031669887]) (.prime (.palette 4 3 [563, 1633, 37576] []) (.composite (.composite (.prime (.palette 4 3 [545, 1513, 31399] [24335249879]) (.composite (.prime (.palette 4 3 [535, 1450, 26629] [28890376723]) (.prime (.palette 4 3 [530, 1375, 22779] [13277743901]) (.composite (.composite (.prime (.palette 4 3 [516, 1289, 18684] [21019185707]) (.composite (.prime (.palette 4 3 [508, 1214, 15217] [815149831]) (.composite (.composite (.prime (.palette 4 3 [496, 1123, 12505] [13929895117]) (.composite (.composite (.composite (.prime (.palette 4 3 [482, 1054, 10805] [27343250789]) (.composite (.prime (.palette 4 3 [476, 1023, 9795] [27748168033]) (.prime (.palette 4 3 [473, 994, 9076] [3574725491]) (.composite (.prime (.palette 4 3 [467, 966, 8273] [28158340879]) (.prime (.palette 4 3 [464, 940, 6970] [21851467577]) (.composite (.prime (.palette 4 3 [458, 871, 5799] [4854161941]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [441, 809, 4783] [22540730939]) (.composite (.prime (.palette 4 3 [436, 779, 4370] [7169628823]) (.composite (.composite (.prime (.palette 4 3 [430, 756, 3842] [18701704669]) (.prime (.palette 4 3 [428, 725, 3486] [19946122607]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [418, 696, 3086] [28087555057]) (.prime (.palette 4 3 [416, 678, 2821] [22341653123]) (.composite (.composite (.prime (.palette 4 3 [411, 652, 2551] [20530700489]) (.composite (.composite (.prime (.palette 4 3 [405, 632, 2315] [9080933111]) (.composite (.prime (.palette 4 3 [402, 614, 2108] [25780008499]) (.composite (.composite (.prime (.palette 4 3 [397, 593, 1945] [5255303161]) (.composite (.composite (.prime (.palette 4 3 [393, 580, 1762] [14817292327]) (.prime (.palette 4 3 [392, 561, 1634] [19136748113]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [385, 543, 1501] [6805594363]) (.prime (.palette 4 3 [383, 535, 1441] [15766820741]) (.composite (.prime (.palette 4 3 [381, 527, 1318] [16667146369]) (.prime (.palette 4 3 [379, 509, 1164] [24654974867]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [372, 481, 1020] [27098559623]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [365, 464, 940] [24427402331]) (.composite (.prime (.palette 4 3 [363, 457, 900] [29425206199]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [119, 151, 239, 853] [488978641])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [314, 543, 1548, 33754] [28968528971]) (.exponent 7 (.palette 4 3 [113, 139, 201, 572] [38449877809]) .size)) (.prime (.palette 4 3 [311, 520, 1411, 27281] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [304, 495, 1290, 21065] []) (.exponent 7 (.palette 4 3 [106, 121, 157, 314] []) .size)) (.composite (.prime (.exponent 7 (.palette 4 3 [300, 481, 1188, 17004] [28493518319]) (.palette 4 3 [103, 116, 140, 239] [511060249])) (.prime (.exponent 7 (.palette 4 3 [298, 464, 1098, 13565] [21384928513]) (.palette 4 3 [102, 111, 128, 185] [346312441])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [292, 445, 995, 10209] [22057423591]) (.palette 4 3 [98, 103, 111, 129] [194668009])) (.composite (.prime (.exponent 7 (.palette 4 3 [288, 427, 898, 7985] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [283, 406, 814, 6434] [37026098801]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [277, 389, 756, 5352] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [275, 381, 720, 4763] []) .size) (.prime (.exponent 7 (.palette 4 3 [273, 374, 693, 4257] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [271, 367, 662, 3452] [49803476507]) .size) (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [360, 607, 2820] [18454399517]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [346, 564, 2326] [31363756723]) (.composite (.prime (.palette 4 3 [343, 543, 2125] [26667399791]) (.composite (.composite (.prime (.palette 4 3 [338, 527, 1868] [35777456933]) (.prime (.palette 4 3 [336, 505, 1695] [51118463239]) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [267, 342, 554, 2243] [142523993]) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [259, 326, 503, 1824] [40365246007]) .size) .ratio)))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.composite (.prime (.palette 4 3 [130, 175, 302, 1499] [1049245589]) (.composite (.composite (.prime (.palette 4 3 [126, 162, 265, 1051] [12225029711]) (.composite (.composite (.prime (.palette 4 3 [122, 155, 236, 784] [17069386337]) (.palette 4 3 [106, 121, 148, 215, 634] [1425580123]))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3484 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,false⟩],39,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],67,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3480,(by simp)⟩) (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [357, 724, 2846, 152929] []) (.exponent 7 (.palette 4 3 [141, 210, 444, 3729] [288991082071]) (.palette 4 3 [55, 60, 69, 90] [307592831]))) (.prime (.exponent 7 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.cut 0)))))))))))) (.palette 4 3 [138, 197, 381, 2471] [420391039])) (.composite (.prime (.exponent 7 (.palette 4 3 [345, 646, 2137, 74913] [19831397993]) (.exponent 7 (.palette 4 3 [132, 179, 311, 1593] []) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [335, 598, 1876, 52551] [17967234827]) (.palette 4 3 [124, 159, 257, 991] [384349759])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [326, 571, 1668, 39228] [24107616869]) (.palette 4 3 [117, 146, 217, 664] [278255071])) (.prime (.palette 4 3 [323, 547, 1521, 31705] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [316, 520, 1390, 24481] []) (.palette 4 3 [110, 128, 169, 365] [196285519])) (.composite (.prime (.exponent 7 (.palette 4 3 [311, 506, 1280, 19762] [9878291201]) (.exponent 7 (.palette 4 3 [107, 122, 151, 278] [1206996357751]) .size)) (.prime (.exponent 7 (.palette 4 3 [309, 488, 1184, 15765] []) (.palette 4 3 [105, 116, 138, 215] [415462039])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [303, 467, 1072, 11864] [31268218249]) (.palette 4 3 [101, 109, 120, 150] [395800231])) (.composite (.prime (.exponent 7 (.palette 4 3 [299, 449, 968, 9280] []) (.palette 4 3 [99, 103, 106, 111] [47176879])) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.composite (.prime (.palette 4 3 [426, 877, 7478] [4034873087]) (.composite (.prime (.palette 4 3 [421, 851, 6779] [1733519539]) (.prime (.palette 4 3 [418, 827, 6281] [5479810313]) (.composite (.prime (.palette 4 3 [413, 804, 5725] [30745470877]) (.prime (.palette 4 3 [410, 782, 4824] [29784458171]) (.composite (.prime (.palette 4 3 [405, 725, 4013] [22987737103]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [390, 673, 3310] [39869311457]) (.composite (.prime (.palette 4 3 [386, 648, 3024] [28084735669]) (.composite (.composite (.prime (.palette 4 3 [380, 629, 2659] [40748291047]) (.prime (.palette 4 3 [378, 603, 2412] [40161984701]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [369, 579, 2136] [26433939811]) (.prime (.palette 4 3 [368, 564, 1952] [586533689]) (.composite (.composite (.prime (.palette 4 3 [363, 543, 1765] [2768421227]) (.composite (.composite (.prime (.palette 4 3 [359, 526, 1602] [40352656853]) (.composite (.prime (.palette 4 3 [356, 511, 1459] [32651123017]) (.composite (.composite (.prime (.palette 4 3 [352, 493, 1346] [16265384443]) (.composite (.composite (.prime (.palette 4 3 [348, 482, 1219] [3878205541]) (.prime (.palette 4 3 [346, 467, 1130] [7659391619]) .ratio)))))))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [288, 409, 815, 6220] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [285, 401, 776, 5535] []) .size) (.prime (.exponent 7 (.palette 4 3 [284, 393, 747, 4947] []) .size) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [386, 713, 4012] [3831566537]) (.composite (.prime (.palette 4 3 [381, 661, 3338] [17018313061]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [366, 614, 2753] [43754823659]) (.composite (.prime (.palette 4 3 [363, 591, 2516] [41229989383]) (.composite (.composite (.prime (.palette 4 3 [357, 574, 2212] [12142428589]) (.prime (.palette 4 3 [356, 550, 2007] [26532767327]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [347, 528, 1776] [36945981697]) (.prime (.palette 4 3 [346, 514, 1624] [18923664563]) (.composite (.composite (.prime (.palette 4 3 [341, 495, 1468] [30764993369]) (.composite (.composite (.prime (.palette 4 3 [337, 480, 1332] [47148633191]) (.composite (.prime (.palette 4 3 [334, 466, 1213] [24570930019]) .ratio)))))))))))))))))))))))))))))) .size) (.prime (.exponent 7 (.palette 4 3 [280, 379, 655, 3277] [21603951619]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [277, 360, 597, 2607] [12714771767]) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [269, 343, 542, 2119] [30895327033]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [267, 334, 518, 1806] [27985286381]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [264, 327, 486, 1567] []) .size) (.prime (.exponent 7 (.palette 4 3 [263, 318, 463, 1367] []) .size) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [112, 145, 217, 468, 4133] []) (.exponent 6 (.palette 4 3 [54, 58, 65, 76, 111] [66877868959]) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3485 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],87,4⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],135,4⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨59,1,true⟩],97,4⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨71,1,true⟩],97,4⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],77,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3475,(List.forall_mem_cons.mpr ⟨node3476,(List.forall_mem_cons.mpr ⟨node3477,(List.forall_mem_cons.mpr ⟨node3478,(List.forall_mem_cons.mpr ⟨node3479,(by simp)⟩)⟩)⟩)⟩)⟩) (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.cut 0))))))))))))))))))))))))) .primitive) (.composite (.prime (.exponent 7 (.palette 4 3 [373, 768, 3110, 182528] []) (.exponent 7 (.palette 4 3 [147, 223, 485, 4451] [163541201677]) (.palette 4 3 [58, 64, 75, 108] [345909317]))) (.prime (.exponent 7 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.cut 1)))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 3 [144, 209, 417, 2949] [102775535173]) (.palette 4 3 [56, 59, 63, 68] [243923791]))) (.composite (.prime (.exponent 7 (.palette 4 3 [361, 685, 2335, 89413] [17363206451]) (.exponent 7 (.palette 4 3 [138, 189, 340, 1902] [333053225533]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [350, 635, 2049, 62722] [19109194889]) (.exponent 7 (.palette 4 3 [129, 169, 281, 1183] []) .size)) (.composite (.composite (.prime (.exponent 7 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.cut 2))))))))))))))))))) (.exponent 7 (.palette 4 3 [123, 155, 237, 793] [769973179237]) .size)) (.prime (.palette 4 3 [338, 581, 1662, 37841] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [330, 552, 1519, 29219] []) (.palette 4 3 [115, 135, 185, 436] [330571573])) (.composite (.prime (.exponent 7 (.prime .primitive (.composite (.composite (.prime (.palette 4 3 [522, 1312, 19346] [16730464853]) (.composite (.prime (.palette 4 3 [514, 1236, 15756] [22595513209]) (.composite (.composite (.prime (.palette 4 3 [502, 1143, 12948] [27948706483]) (.composite (.composite (.composite (.cut 3))))))))))))) (.palette 4 3 [112, 129, 166, 332] [326973037])) (.prime (.exponent 7 (.palette 4 3 [323, 518, 1294, 18816] [22778666869]) (.palette 4 3 [110, 123, 151, 257] [34799053])) (.composite (.cut 4))))))))))))))))))))))) (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime (.palette 4 3 [158, 244, 558, 5888] [11641559627]) (.prime (.palette 4 3 [156, 233, 491, 4091] [2921215369]) (.composite (.prime (.palette 4 3 [153, 218, 419, 2884] [4543301741]) (.composite (.composite (.prime (.palette 4 3 [148, 202, 368, 2023] [3317998679]) (.composite (.composite (.prime (.palette 4 3 [144, 192, 327, 1510] [3193463513]) (.prime (.palette 4 3 [143, 184, 298, 1220] []) (.composite (.composite (.prime (.palette 4 3 [140, 175, 272, 942] [8248752961]) (.composite (.prime (.palette 4 3 [138, 170, 251, 760] [11322180197]) (.prime (.palette 4 3 [137, 164, 232, 606] [8431075819]) (.composite (.composite (.prime (.palette 4 3 [134, 157, 210, 456] [12242534413]) (.composite (.prime (.palette 4 3 [132, 151, 189, 357] [7717944209]) (.composite (.composite (.prime (.palette 4 3 [130, 144, 172, 287] [5786350523]) (.composite (.composite (.composite (.prime (.palette 4 3 [127, 138, 160, 239] [10747656931]) (.composite (.prime (.palette 4 3 [126, 135, 152, 213] [124440647]) (.prime (.palette 4 3 [125, 132, 146, 190] [5853476869]) (.composite (.prime (.palette 4 3 [124, 130, 140, 154] [8451945161]) .size)))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [60, 68, 81, 113, 272] []) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3486 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨47,1,true⟩],87,4⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.palette 4 3 [531, 1244, 15331] [20574097907]) (.composite (.composite (.composite (.prime (.palette 4 3 [516, 1168, 13247] [12534528859]) (.composite (.prime (.palette 4 3 [509, 1133, 12009] [12525434975]) (.prime (.palette 4 3 [506, 1101, 11127] [7503617485]) (.composite (.prime (.palette 4 3 [499, 1070, 10143] [2623142705]) (.prime (.palette 4 3 [496, 1041, 8545] [19959927943]) (.composite (.prime (.palette 4 3 [490, 965, 7110] [9888584363]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [472, 896, 5864] [8798504197]) (.composite (.prime (.palette 4 3 [467, 863, 5358] [16232156585]) (.composite (.composite (.prime (.palette 4 3 [460, 837, 4711] [21089903843]) (.prime (.palette 4 3 [458, 803, 4274] [14412686545]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [447, 770, 3784] [12619559375]) (.prime (.palette 4 3 [445, 750, 3459] [7889003197]) (.composite (.composite (.prime (.palette 4 3 [439, 722, 3127] [13857529591]) (.composite (.composite (.prime (.palette 4 3 [434, 700, 2838] [20745479497]) (.composite (.prime (.palette 4 3 [430, 680, 2584] [23490593549]) (.composite (.composite (.prime (.palette 4 3 [425, 657, 2384] [8877323207]) (.composite (.composite (.prime (.palette 4 3 [421, 642, 2160] [20265985049]) (.prime (.palette 4 3 [419, 621, 2003] [18002563951]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [412, 602, 1840] [5850314309]) (.prime (.palette 4 3 [410, 592, 1766] [24278929723]) (.composite (.prime (.palette 4 3 [407, 583, 1616] [24160725311]) (.prime (.palette 4 3 [406, 564, 1427] [12169499053]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [398, 533, 1251] [23490717625]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [391, 513, 1153] [13177293541]) (.composite (.prime (.palette 4 3 [389, 507, 1103] [21943397513]) (.prime (.palette 4 3 [387, 500, 1048] [10790174431]) (.composite (.prime (.palette 4 3 [385, 489, 996] [14618553539]) (.composite (.composite (.prime (.palette 4 3 [382, 481, 924] [8176333877]) (.prime (.palette 4 3 [381, 470, 859] [20770792747]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [376, 455, 787] [2883079553]) (.composite (.composite (.prime (.palette 4 3 [373, 444, 735] [11817026171]) (.composite (.composite (.prime (.palette 4 3 [370, 434, 697] [1160783597]) (.composite (.composite (.prime (.palette 4 3 [367, 428, 661] [1317865127]) (.prime (.palette 4 3 [366, 421, 633] [15383864533]) (.composite (.composite (.prime (.palette 4 3 [364, 414, 606] [569051215]) (.composite (.prime (.palette 4 3 [362, 409, 573] [16237666739]) (.prime (.palette 4 3 [361, 401, 525] [9253034785]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3487 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],47,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨47,1,true⟩],87,4⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3486,(by simp)⟩) (.prime (.exponent 7 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.palette 4 3 [553, 1427, 22906] [10717747477]) (.composite (.prime (.palette 4 3 [544, 1345, 18655] [14945290553]) (.composite (.cut 0)))))))))))))))))))) (.palette 4 3 [129, 175, 301, 1491] [419354741])) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.palette 4 3 [561, 1578, 34136] [24963526411]) (.composite (.prime (.palette 4 3 [550, 1512, 28951] [20437576343]) (.prime (.palette 4 3 [545, 1433, 24765] [18360599257]) (.composite (.composite (.prime (.palette 4 3 [531, 1344, 20313] [2597417167]) (.composite (.prime (.palette 4 3 [522, 1266, 16543] [2805807227]) (.composite (.composite (.prime (.palette 4 3 [510, 1171, 13595] [17548450505]) (.composite (.composite (.composite (.prime (.palette 4 3 [496, 1099, 11747] [22665887617]) (.composite (.prime (.palette 4 3 [489, 1067, 10649] [18478797773]) (.prime (.palette 4 3 [486, 1037, 9868] [27259068535]) (.composite (.prime (.palette 4 3 [480, 1008, 8994] [4763948003]) (.prime (.palette 4 3 [477, 981, 7578] [6962539717]) (.composite (.prime (.palette 4 3 [471, 908, 6305] [24846761585]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [453, 844, 5200] [23415750559]) (.composite (.prime (.palette 4 3 [448, 812, 4751] [18051201227]) (.composite (.composite (.prime (.palette 4 3 [442, 788, 4177] [7964593817]) (.prime (.palette 4 3 [440, 756, 3790] [5061472963]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [430, 725, 3355] [12525896477]) (.prime (.palette 4 3 [428, 707, 3067] [22260959815]) (.composite (.composite (.prime (.palette 4 3 [422, 680, 2773] [20704845589]) (.composite (.composite (.prime (.palette 4 3 [417, 659, 2517] [19093438891]) (.composite (.prime (.palette 4 3 [414, 640, 2292] [25764852791]) (.composite (.composite (.prime (.palette 4 3 [409, 618, 2114] [22150680197]) (.composite (.composite (.prime (.palette 4 3 [404, 604, 1915] [10890596123]) (.prime (.palette 4 3 [403, 585, 1776] [5110680061]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [395, 567, 1632] [8032073567]) (.prime (.palette 4 3 [394, 558, 1566] [25593313057]) (.composite (.prime (.palette 4 3 [391, 549, 1433] [19452120173]) (.prime (.palette 4 3 [390, 531, 1266] [21065257495]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [382, 501, 1109] [18161458171]) (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [376, 483, 1022] [4023977791]) (.composite (.prime (.palette 4 3 [373, 477, 978] [8953633643]) (.prime (.exponent 8 (.palette 4 3 [372, 471, 929] []) .size) (.composite (.prime (.palette 4 3 [370, 461, 883] [18941951033]) (.composite (.composite (.prime (.palette 4 3 [367, 453, 819] [24953527343]) (.prime (.palette 4 3 [366, 442, 762] [13717978609]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [122, 155, 249, 927] [292363901])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [321, 558, 1614, 36697] [28692336751]) (.exponent 7 (.palette 4 3 [115, 143, 210, 621] [482115715421]) .size)) (.prime (.palette 4 3 [318, 535, 1471, 29659] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [311, 509, 1345, 22901] []) (.palette 4 3 [108, 125, 164, 341] [165015725])) (.composite (.prime (.exponent 7 (.palette 4 3 [306, 494, 1238, 18487] [12664525123]) (.palette 4 3 [105, 119, 147, 260] [265027877])) (.prime (.exponent 7 (.palette 4 3 [304, 477, 1145, 14748] []) (.palette 4 3 [104, 114, 134, 202] [238774661])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [298, 457, 1037, 11099] [19741072091]) (.palette 4 3 [100, 106, 116, 140] [353725877])) (.composite (.prime (.exponent 7 (.palette 4 3 [294, 439, 936, 8681] []) (.palette 4 3 [97, 100, 102, 104] [148534733])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [289, 417, 848, 6995] [16428436381]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [283, 400, 789, 5818] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [280, 392, 751, 5178] []) .size) (.prime (.exponent 7 (.palette 4 3 [279, 384, 723, 4628] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [276, 377, 690, 3753] [31000894975]) .size) (.prime (.exponent 7 (.palette 4 3 [275, 370, 633, 3066] [51137807561]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [273, 352, 578, 2439] [52549037413]) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [265, 335, 525, 1983] [44382448619]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [263, 327, 501, 1690] [55379132935]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [260, 320, 470, 1466] []) .size) .ratio)))))))))))))))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3488 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨47,1,false⟩],49,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 3 [540, 1610, 38701] [20862301681]) (.prime (.palette 4 3 [534, 1511, 32160] []) (.composite (.composite (.prime (.palette 4 3 [518, 1400, 26873] [14195537945]) (.composite (.prime (.palette 4 3 [508, 1341, 22791] [18321401245]) (.prime (.palette 4 3 [503, 1272, 19496] [18298511411]) (.composite (.composite (.prime (.palette 4 3 [490, 1192, 15991] [25762382597]) (.composite (.prime (.palette 4 3 [482, 1123, 13023] [9773658601]) (.composite (.composite (.prime (.palette 4 3 [471, 1039, 10702] [22867732867]) (.composite (.composite (.composite (.prime (.palette 4 3 [458, 975, 9248] [23144941163]) (.composite (.prime (.palette 4 3 [452, 947, 8383] [4223003695]) (.prime (.palette 4 3 [449, 920, 7768] [13987445309]) (.composite (.prime (.palette 4 3 [443, 894, 7080] [18693984865]) (.prime (.palette 4 3 [440, 870, 5965] [9046540247]) (.composite (.prime (.palette 4 3 [435, 806, 4963] [989174971]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [418, 748, 4094] [33098288117]) (.composite (.prime (.palette 4 3 [414, 721, 3740] [1654139737]) (.composite (.composite (.prime (.palette 4 3 [408, 700, 3288] [21492672883]) (.prime (.palette 4 3 [406, 671, 2984] [30492477953]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [397, 644, 2641] [280758943]) (.prime (.palette 4 3 [395, 627, 2415] [25058413613]) (.composite (.composite (.prime (.palette 4 3 [390, 603, 2183] [4053212999]) (.composite (.composite (.prime (.palette 4 3 [385, 585, 1981] [17635291385]) (.composite (.prime (.palette 4 3 [382, 568, 1804] [29987036029]) (.composite (.composite (.prime (.palette 4 3 [377, 548, 1664] [6710590231]) (.composite (.composite (.prime (.palette 4 3 [373, 536, 1508] [22897022665]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [115, 143, 221, 730] [276089791])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [302, 516, 1432, 28889] [13803285221]) (.palette 4 3 [109, 132, 186, 489] [453488479])) (.prime (.palette 4 3 [300, 494, 1305, 23349] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [293, 470, 1193, 18029] []) (.palette 4 3 [102, 115, 145, 269] [296979919])) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [456, 1099, 14553] [6435221369]) (.composite (.composite (.prime (.palette 4 3 [445, 1030, 11937] [39590270255]) (.composite (.prime (.palette 4 3 [437, 971, 9722] [20266607707]) (.composite (.composite (.prime (.palette 4 3 [427, 898, 7989] [15756782953]) (.composite (.composite (.composite (.prime (.palette 4 3 [415, 843, 6903] [39935024417]) (.composite (.prime (.palette 4 3 [410, 818, 6258] [7421246701]) (.prime (.palette 4 3 [407, 795, 5798] [8635274711]) (.composite (.prime (.palette 4 3 [402, 772, 5285] [30537558211]) (.prime (.palette 4 3 [399, 752, 4453] [26127124709]) (.composite (.prime (.palette 4 3 [395, 696, 3705] [25202270737]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [379, 647, 3056] [31603029503]) (.composite (.prime (.palette 4 3 [376, 623, 2792] [7145514667]) (.composite (.composite (.prime (.palette 4 3 [370, 604, 2455] [44612375353]) (.prime (.palette 4 3 [368, 579, 2227] [42628625315]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [360, 556, 1972] [32882806333]) .ratio))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [99, 110, 130, 204] [532452343])) (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 3 [440, 1016, 11610] [37689418177]) (.composite (.prime (.palette 4 3 [433, 957, 9455] [44534093141]) (.composite (.composite (.prime (.palette 4 3 [423, 885, 7770] [41531794727]) (.composite (.composite (.composite (.prime (.palette 4 3 [411, 831, 6714] [33659900143]) (.composite (.prime (.palette 4 3 [406, 807, 6086] [8601894371]) (.prime (.palette 4 3 [403, 784, 5640] [39608978329]) (.composite (.prime (.palette 4 3 [398, 762, 5140] [19764721517]) (.prime (.palette 4 3 [396, 741, 4331] [22040105323]) (.composite (.prime (.palette 4 3 [391, 687, 3603] [33134992127]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [376, 638, 2972] [2312588785]) (.composite (.prime (.palette 4 3 [372, 614, 2715] [4802820101]) (.composite (.composite (.prime (.palette 4 3 [367, 596, 2387] [21033688151]) (.prime (.palette 4 3 [365, 571, 2166] [24178842253]) .ratio))))))))))))))))))))))))))))))))) (.palette 4 3 [98, 105, 118, 159] [527860759])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [281, 422, 920, 8737] [18342633481]) (.palette 4 3 [94, 98, 103, 110] [191196199])) (.composite (.prime (.exponent 7 (.palette 4 3 [277, 406, 830, 6834] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [273, 385, 753, 5507] [46261688351]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [267, 369, 700, 4580] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [264, 362, 666, 4076] []) .size) (.prime (.exponent 7 (.palette 4 3 [263, 355, 641, 3643] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [260, 348, 612, 2955] [46541393429]) .size) (.prime (.exponent 7 (.palette 4 3 [259, 342, 562, 2413] [58509244291]) .size) .ratio))))))))))))))))))))))))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [118, 149, 234, 823] [12739970149]) (.composite (.composite (.prime (.palette 4 3 [115, 142, 208, 614] [14541188395]) (.prime (.palette 4 3 [114, 137, 190, 496] []) (.composite (.composite (.prime (.palette 4 3 [111, 130, 174, 383] [29621675363]) (.composite (.prime (.palette 4 3 [110, 126, 160, 309] [24950543695]) (.prime (.palette 4 3 [109, 122, 148, 247] [22181217185]) (.palette 4 3 [101, 107, 117, 134, 185] [5275527401])))))))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3489 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],45,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨47,1,false⟩],49,5⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3488,(by simp)⟩) (.composite (.prime (.cut 0) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [293, 495, 1348, 25619] [27545413439]) (.exponent 7 (.palette 4 3 [105, 127, 175, 434] [1275864852685]) .size)) (.prime (.palette 4 3 [291, 475, 1229, 20705] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [284, 451, 1123, 15988] []) (.palette 4 3 [99, 111, 137, 238] [203790109])) (.composite (.prime (.exponent 7 (.palette 4 3 [280, 439, 1034, 12906] [21781587923]) (.palette 4 3 [96, 106, 122, 181] [296521237])) (.prime (.exponent 7 (.palette 4 3 [278, 423, 957, 10295] [6134163805]) (.palette 4 3 [95, 101, 112, 141] [652920949])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [272, 405, 866, 7748] [45103828459]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [269, 390, 782, 6060] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [264, 370, 709, 4883] [25628106509]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [259, 355, 659, 4062] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [256, 348, 627, 3615] []) .size) (.prime (.exponent 7 (.palette 4 3 [255, 341, 604, 3231] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [253, 335, 576, 2620] [21807095759]) .size) .ratio))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [96, 108, 131, 185, 483] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [283, 458, 1165, 18600] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [276, 435, 1065, 14362] []) (.palette 4 3 [96, 107, 130, 214] [711320563])) (.composite (.prime (.exponent 7 (.palette 4 3 [272, 423, 980, 11593] [20356835357]) (.palette 4 3 [94, 102, 116, 163] [366529147])) (.prime (.exponent 7 (.palette 4 3 [271, 408, 907, 9248] [7134905779]) (.palette 4 3 [92, 97, 106, 126] [264080923])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [265, 391, 821, 6960] [13294721413]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [262, 376, 741, 5444] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [257, 357, 672, 4387] [39816247043]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [252, 342, 624, 3649] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [249, 335, 594, 3247] []) .size) (.prime (.exponent 7 (.palette 4 3 [248, 329, 572, 2902] []) .size) .ratio)))))))))))))))))))))) (.exponent 6 (.palette 4 3 [92, 102, 117, 151, 315] [17846456945]) .size)) (.prime (.palette 4 3 [207, 274, 431, 1047, 13891] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [203, 264, 406, 920, 10209] []) (.exponent 6 (.palette 4 3 [87, 92, 99, 112, 152] []) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [258, 384, 827, 7685] [55709611831]) (.palette 4 3 [88, 91, 96, 105] [230849407])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [253, 368, 749, 5784] [57749824417]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [250, 353, 675, 4524] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [246, 335, 612, 3645] [81932392007]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [241, 322, 569, 3032] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [238, 315, 542, 2698] []) .size) .ratio))))))))))))))) (.exponent 6 (.palette 4 3 [85, 89, 92, 98, 108] [5947255385]) .size)) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [251, 364, 738, 5625] [14175400559]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [248, 350, 666, 4400] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [244, 332, 604, 3545] [5066428969]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [239, 319, 561, 2949] []) .size) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [244, 341, 640, 4065] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [239, 324, 580, 3276] [60477960703]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [234, 310, 540, 2725] []) .size) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [194, 236, 318, 566, 3118] []) .size) .ratio)))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3490 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨37,1,true⟩],45,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 3 [509, 1473, 32425] [5723487427]) (.prime (.palette 4 3 [504, 1383, 26945] []) (.composite (.composite (.prime (.palette 4 3 [488, 1282, 22515] [3800412347]) (.composite (.prime (.palette 4 3 [479, 1228, 19095] [20548880647]) (.prime (.palette 4 3 [474, 1164, 16334] [1212484457]) (.composite (.composite (.prime (.palette 4 3 [462, 1091, 13398] [35289881279]) (.composite (.prime (.palette 4 3 [455, 1028, 10911] [16577257771]) (.composite (.composite (.prime (.palette 4 3 [444, 951, 8967] [3327603289]) (.composite (.composite (.composite (.prime (.palette 4 3 [431, 893, 7748] [31738186385]) (.composite (.prime (.palette 4 3 [426, 866, 7024] [21024114589]) (.prime (.palette 4 3 [423, 842, 6508] [17390320871]) (.composite (.prime (.palette 4 3 [418, 818, 5932] [4320307987]) (.prime (.palette 4 3 [415, 796, 4998] [34340083733]) (.composite (.prime (.palette 4 3 [410, 738, 4158] [3723397249]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [394, 685, 3430] [15738963599]) (.composite (.prime (.palette 4 3 [390, 660, 3134] [13673305723]) (.composite (.composite (.prime (.palette 4 3 [385, 640, 2755] [7314969385]) (.prime (.palette 4 3 [383, 614, 2500] [4222015475]) .ratio))))))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [110, 135, 202, 611] [509185357])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [289, 486, 1310, 24204] [21870056543]) (.palette 4 3 [104, 124, 170, 410] [605306413])) (.prime (.palette 4 3 [287, 466, 1195, 19562] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [280, 443, 1092, 15105] []) (.palette 4 3 [98, 109, 133, 225] [125203069])) (.composite (.prime (.exponent 7 (.palette 4 3 [276, 430, 1006, 12193] [37021015667]) (.palette 4 3 [95, 104, 119, 171] [174805621])) (.prime (.exponent 7 (.palette 4 3 [274, 415, 930, 9727] []) (.palette 4 3 [93, 99, 108, 133] [37494997])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [269, 398, 842, 7320] [49237281163]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [265, 382, 760, 5726] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [261, 363, 689, 4614] [24089734253]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [255, 348, 640, 3837] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [253, 341, 610, 3415] []) .size) (.prime (.exponent 7 (.palette 4 3 [251, 335, 587, 3052] []) .size) .ratio)))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [97, 113, 141, 214, 689] []) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [280, 467, 1234, 21464] [19829516237]) (.exponent 7 (.palette 4 3 [101, 120, 160, 363] [1609352753047]) .size)) (.prime (.palette 4 3 [278, 448, 1125, 17348] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [272, 425, 1028, 13395] []) (.palette 4 3 [95, 104, 125, 199] [5827975])) (.composite (.prime (.exponent 7 (.palette 4 3 [268, 413, 947, 10813] [10628884553]) (.palette 4 3 [92, 99, 112, 152] [369046255])) (.prime (.exponent 7 (.palette 4 3 [266, 399, 876, 8626] []) (.palette 4 3 [91, 95, 102, 118] [69526543])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [261, 382, 793, 6491] [11304823057]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [257, 367, 716, 5077] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [253, 349, 649, 4091] [5854492247]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [248, 334, 603, 3403] []) .size) .ratio)))))))))))))))))))))) (.exponent 6 (.palette 4 3 [92, 104, 124, 169, 404] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [271, 432, 1066, 15583] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [264, 410, 974, 12033] []) (.palette 4 3 [92, 101, 119, 179] [813396649])) (.composite (.prime (.exponent 7 (.palette 4 3 [261, 399, 897, 9713] [6028568711]) (.palette 4 3 [89, 96, 106, 136] [843134401])) (.prime (.exponent 7 (.palette 4 3 [259, 385, 830, 7748] []) (.palette 4 3 [88, 92, 97, 106] [114595489])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [254, 369, 752, 5831] [56428934719]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [251, 354, 678, 4561] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [246, 336, 615, 3675] [37667042009]) .size) .ratio))))))))))))))) (.exponent 6 (.palette 4 3 [89, 97, 111, 138, 264] [24556051523]) .size)) (.prime (.palette 4 3 [199, 262, 406, 958, 11638] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [196, 252, 382, 842, 8553] []) (.exponent 6 (.palette 4 3 [84, 88, 94, 102, 127] []) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [247, 362, 757, 6439] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [242, 347, 685, 4846] [24361536211]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [239, 333, 618, 3790] []) .size) .ratio)))))) .size) (.prime (.exponent 6 (.palette 4 3 [192, 241, 343, 676, 4713] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 .ratio .size) .ratio)) .size) .ratio)))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3491 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨43,1,false⟩],45,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [286, 484, 1367, 27900] [10029590783]) (.palette 4 3 [106, 129, 187, 526] [810898147])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [278, 462, 1216, 20827] [37625953457]) (.palette 4 3 [100, 118, 158, 353] [562263043])) (.prime (.palette 4 3 [276, 443, 1108, 16833] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [270, 421, 1013, 12997] []) (.palette 4 3 [94, 103, 123, 193] [680995507])) (.composite (.prime (.exponent 7 (.palette 4 3 [266, 409, 933, 10492] [18774738269]) (.palette 4 3 [91, 98, 110, 147] [878994235])) (.prime (.exponent 7 (.palette 4 3 [264, 395, 863, 8370] [21431958643]) (.palette 4 3 [90, 94, 101, 114] [476565211])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [259, 378, 781, 6299] [47713648837]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [256, 364, 705, 4927] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [251, 345, 639, 3970] [16238289347]) .size) (.composite (.composite (.composite (.prime (.exponent 7 .ratio .size) .ratio))))))))))))))))))))))))) (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [109, 134, 199, 593] [34856331313]) (.composite (.composite (.prime (.palette 4 3 [106, 128, 177, 443] [19246970143]) (.prime (.palette 4 3 [105, 122, 161, 358] []) (.composite (.composite (.prime (.palette 4 3 [103, 116, 147, 276] [25073131895]) (.composite (.prime (.palette 4 3 [101, 113, 136, 223] [34275853363]) (.prime (.palette 4 3 [100, 109, 125, 178] [17850095357]) (.palette 4 3 [94, 98, 104, 114, 134] [5042610725])))))))))))))) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [270, 444, 1145, 18469] [7785918563]) (.exponent 7 (.palette 4 3 [97, 114, 149, 313] [162338283001]) .size)) (.prime (.palette 4 3 [268, 426, 1043, 14927] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [262, 405, 954, 11526] []) (.palette 4 3 [91, 99, 116, 172] [545095945])) (.composite (.prime (.exponent 7 (.palette 4 3 [258, 393, 878, 9304] [56418772007]) (.palette 4 3 [88, 95, 104, 131] [554763553])) (.prime (.exponent 7 (.palette 4 3 [256, 379, 812, 7422] [38432592457]) (.palette 4 3 [87, 90, 95, 101] [746045953])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [251, 363, 736, 5586] [78603640543]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [248, 349, 664, 4369] []) .size) .ratio))))))))))))))) (.exponent 6 (.palette 4 3 [90, 100, 118, 157, 348] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [261, 411, 989, 13409] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [255, 390, 904, 10354] []) (.palette 4 3 [89, 96, 110, 154] [976411591])) (.composite (.prime (.exponent 7 (.palette 4 3 [251, 379, 832, 8358] [10609364489]) (.palette 4 3 [86, 91, 98, 117] [854918959])) (.prime (.exponent 7 (.palette 4 3 [249, 366, 770, 6667] [25170308743]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [244, 351, 697, 5017] [39518477521]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [241, 337, 629, 3924] []) .size) .ratio)))))))))))) (.exponent 6 (.palette 4 3 [86, 94, 105, 128, 227] [63975222413]) .size)) (.prime (.palette 4 3 [193, 253, 386, 889, 10014] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [190, 243, 364, 781, 7360] []) (.exponent 6 (.palette 4 3 [82, 85, 89, 95, 109] []) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [238, 344, 702, 5540] [56880550267]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [233, 330, 635, 4169] [91787014909]) .size) .ratio)))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [232, 327, 627, 4055] [67803031763]) .size) .ratio))) .size) .ratio))))))))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [96, 111, 138, 208, 648] [16061433313]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [94, 105, 126, 174, 429] [33669812467]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [92, 102, 117, 150, 311] [40067059453]) .size) (.prime (.palette 4 3 [91, 98, 110, 135, 232] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [89, 95, 103, 119, 171] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [88, 93, 98, 107, 128] [33834756025]) .size) .size)))))))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3492 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩],39,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨43,1,false⟩],45,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3491,(by simp)⟩) (.composite (.prime (.exponent 5 (.palette 4 3 [161, 210, 305, 547, 1667, 45594] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [99, 120, 158, 260, 1112] [10883670389]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [98, 114, 142, 218, 713] [29865822985]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [95, 108, 130, 183, 472] [12668112619]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [93, 104, 121, 158, 343] [2540677]) .size) (.prime (.palette 4 3 [93, 101, 113, 142, 256] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [91, 97, 107, 125, 188] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [90, 95, 101, 112, 141] [10193182369]) .size) (.prime (.palette 4 3 [89, 92, 96, 100, 103] [201086831]) .size)))))))))))))))) .size)) (.prime (.cut 0) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [264, 431, 1095, 16897] [39095552047]) (.palette 4 3 [95, 110, 142, 286] [273648797])) (.prime (.palette 4 3 [262, 413, 998, 13657] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [256, 393, 912, 10545] []) (.palette 4 3 [89, 96, 111, 157] [157667309])) (.composite (.prime (.exponent 7 (.palette 4 3 [252, 382, 840, 8512] [69614652931]) (.palette 4 3 [87, 92, 99, 119] [180076133])) (.prime (.exponent 7 (.palette 4 3 [250, 368, 777, 6790] [12075820589]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [245, 353, 704, 5110] [11767356827]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [242, 339, 635, 3997] []) .size) .ratio))))))))))))))) (.exponent 6 (.palette 4 3 [88, 98, 114, 150, 318] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [255, 399, 946, 12268] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [249, 379, 865, 9472] []) (.palette 4 3 [87, 93, 105, 141] [1209805859])) (.composite (.prime (.exponent 7 (.palette 4 3 [245, 368, 796, 7646] [21487735021]) (.palette 4 3 [84, 89, 94, 107] [388158251])) (.prime (.exponent 7 (.palette 4 3 [244, 355, 736, 6100] [40394369507]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [239, 340, 667, 4590] [90755649749]) .size) .ratio)))))))))) (.exponent 6 (.palette 4 3 [84, 92, 102, 123, 207] [61071797377]) .size)) (.prime (.palette 4 3 [190, 247, 375, 850, 9162] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [187, 238, 353, 747, 6733] []) (.exponent 6 (.palette 4 3 [80, 83, 87, 91, 100] []) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [233, 334, 671, 5069] [88747687847]) .size) .ratio) .size) .ratio)))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [90, 101, 119, 159, 359] [16192951867]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [88, 97, 110, 138, 261] [43482014773]) .size) (.prime (.palette 4 3 [88, 94, 103, 124, 194] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [86, 91, 97, 109, 143] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [85, 89, 92, 97, 107] [35007077521]) .size) .size)))))))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [247, 383, 891, 10879] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [242, 364, 814, 8400] []) (.palette 4 3 [84, 89, 99, 125] [986929241])) (.composite (.prime (.exponent 7 (.palette 4 3 [238, 354, 750, 6781] [41118766039]) (.palette 4 3 [82, 85, 89, 95] [444452849])) (.prime (.exponent 7 (.palette 4 3 [237, 341, 693, 5409] [30523178393]) .size) .ratio))))))) (.exponent 6 (.palette 4 3 [82, 89, 98, 116, 184] [47059221715]) .size)) (.prime (.palette 4 3 [186, 240, 360, 801, 8125] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [182, 231, 339, 704, 5971] []) (.palette 4 3 [78, 80, 83, 86, 89] [10721923])) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [226, 321, 632, 4495] [100826245157]) .size) .ratio) .size) .ratio))))))))) (.exponent 5 (.palette 4 3 [79, 84, 91, 102, 122, 205] []) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 3 [182, 233, 347, 759, 7298] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [178, 225, 327, 667, 5364] []) .size) .ratio)))) (.exponent 5 (.prime (.palette 4 3 [80, 84, 89, 98, 123] []) (.composite (.composite (.prime (.palette 4 3 [79, 81, 84, 86, 90] [34680101]) .size)))) .size)) (.prime (.palette 4 3 [150, 177, 223, 324, 656, 5188] []) .ratio)))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3493 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],47,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,true⟩],45,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3487,(List.forall_mem_cons.mpr ⟨node3489,(by simp)⟩)⟩) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [351, 708, 2753, 143063] []) (.palette 4 3 [139, 205, 430, 3489] [416873669])) (.prime (.exponent 7 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.palette 4 3 [547, 1300, 16757] [7607613271]) (.composite (.composite (.composite (.prime (.palette 4 3 [532, 1221, 14479] [12794356127]) (.composite (.prime (.palette 4 3 [524, 1185, 13126] [13404431059]) (.prime (.palette 4 3 [521, 1151, 12162] [14020228457]) (.composite (.prime (.palette 4 3 [514, 1119, 11086] [21086051197]) (.prime (.palette 4 3 [511, 1089, 9340] [1451565275]) (.composite (.prime (.palette 4 3 [505, 1009, 7771] [14576234671]) (.palette 4 3 [347, 486, 937, 6410] [307625279])))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 3 [135, 193, 369, 2312] [76412049725]) .size)) (.composite (.cut 0))))) (.exponent 6 (.palette 4 3 [111, 142, 212, 452, 3866] []) (.exponent 6 (.palette 4 3 [53, 57, 63, 74, 104] [320300552861]) .size))) (.composite (.prime (.exponent 6 (.palette 4 3 [224, 338, 654, 2300, 89717] []) (.exponent 6 (.palette 4 3 [106, 133, 189, 359, 2188] [286050425]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [327, 600, 1917, 60301] [27373600213]) (.exponent 7 (.palette 4 3 [125, 166, 279, 1283] [510723980603]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [317, 557, 1683, 42301] [20376722191]) (.exponent 7 (.palette 4 3 [117, 148, 231, 798] []) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [309, 531, 1497, 31577] [13957730209]) (.palette 4 3 [111, 136, 194, 535] [498183635])) (.prime (.palette 4 3 [306, 509, 1364, 25521] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [299, 484, 1247, 19706] []) (.palette 4 3 [104, 119, 152, 294] [438819203])) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [470, 1149, 15907] [28721812261]) (.composite (.composite (.prime (.palette 4 3 [458, 1077, 13047] [19506690403]) (.composite (.prime (.palette 4 3 [451, 1015, 10626] [29381195423]) (.composite (.composite (.prime (.palette 4 3 [440, 939, 8732] [26439915605]) (.composite (.composite (.composite (.prime (.palette 4 3 [428, 881, 7545] [7955133613]) (.composite (.prime (.palette 4 3 [422, 855, 6840] [4677667337]) (.prime (.palette 4 3 [419, 831, 6338] [21186204139]) (.composite (.prime (.palette 4 3 [414, 807, 5777] [21992079335]) (.prime (.palette 4 3 [411, 786, 4867] [7863621025]) (.composite (.prime (.palette 4 3 [406, 728, 4050] [31793894621]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [391, 676, 3340] [25596560371]) (.composite (.prime (.palette 4 3 [387, 651, 3052] [31666975919]) (.composite (.composite (.prime (.palette 4 3 [381, 632, 2683] [33400054757]) (.prime (.palette 4 3 [379, 606, 2434] [3398880583]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [371, 581, 2155] [20669729561]) (.prime (.palette 4 3 [369, 566, 1970] [36530871163]) (.composite (.composite (.prime (.exponent 8 (.palette 4 3 [364, 545, 1781] [6026828996017]) .size) .ratio))))))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [101, 113, 136, 224] [174078347])) (.prime (.exponent 7 (.palette 4 3 [293, 454, 1062, 12690] [40996327235]) (.palette 4 3 [100, 108, 124, 173] [464005931])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [287, 435, 962, 9550] [40933632629]) (.palette 4 3 [96, 101, 108, 120] [119870459])) (.composite (.prime (.exponent 7 (.palette 4 3 [284, 418, 868, 7470] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [279, 397, 787, 6019] [39269285779]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [273, 380, 731, 5006] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [270, 373, 696, 4455] []) .size) (.prime (.exponent 7 (.palette 4 3 [269, 366, 670, 3982] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [266, 359, 640, 3229] [22676470033]) .size) (.prime (.exponent 7 (.palette 4 3 [265, 352, 587, 2638] [8589918119]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [262, 335, 536, 2099] [20463716683]) .size) .ratio))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [104, 127, 171, 292, 1402] [17760036305]) .size)) (.cut 1))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [149, 225, 494, 4614] [3421357267]) (.prime (.palette 4 3 [147, 215, 434, 3206] [11772150497]) (.composite (.prime (.palette 4 3 [144, 201, 371, 2260] [15170865445]) (.composite (.composite (.prime (.palette 4 3 [139, 186, 325, 1585] [7149501439]) (.composite (.composite (.prime (.palette 4 3 [136, 177, 289, 1183] [10197654961]) (.prime (.palette 4 3 [135, 170, 264, 956] []) (.composite (.composite (.prime (.palette 4 3 [131, 162, 241, 738] [12779394521]) (.composite (.prime (.palette 4 3 [129, 157, 222, 596] [4664704093]) (.prime (.palette 4 3 [129, 152, 205, 475] [5408677235]) (.composite (.composite (.prime (.palette 4 3 [126, 145, 186, 358] [12650736581]) (.composite (.prime (.palette 4 3 [125, 139, 168, 280] [10507581865]) (.composite (.composite (.prime (.palette 4 3 [122, 132, 152, 225] [9084155587]) (.composite (.composite (.composite (.prime (.palette 4 3 [120, 127, 141, 187] [12927484331]) (.palette 4 3 [115, 119, 124, 134, 167] [12996752843]))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [55, 60, 67, 81, 124] []) .size)) (.composite (.prime (.exponent 6 (.palette 4 3 [112, 143, 208, 413, 2894] []) (.exponent 6 (.palette 4 3 [53, 56, 60, 64, 70] [188001416807]) .size)) (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [138, 191, 344, 1945] [8127201163]) (.composite (.composite (.prime (.palette 4 3 [134, 177, 302, 1364] [3036134161]) (.composite (.composite (.prime (.palette 4 3 [131, 169, 268, 1018] [7723156543]) (.prime (.palette 4 3 [130, 162, 245, 823] []) (.composite (.composite (.prime (.palette 4 3 [127, 154, 224, 635] [10100441495]) (.composite (.prime (.palette 4 3 [125, 149, 206, 513] [450161875]) (.prime (.palette 4 3 [124, 144, 190, 409] [3466093661]) (.composite (.composite (.prime (.palette 4 3 [121, 138, 172, 308] [7633440491]) (.composite (.prime (.palette 4 3 [120, 133, 156, 240] [7931417287]) (.composite (.composite (.prime (.palette 4 3 [118, 126, 141, 194] [4291892749]) (.composite (.composite (.composite (.prime (.palette 4 3 [115, 121, 131, 161] [3937922213]) (.palette 4 3 [111, 114, 118, 125, 143] [13539547781])))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [109, 131, 172, 289, 1248] [16199911513]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [107, 124, 157, 242, 826] [762790363]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [104, 120, 145, 209, 600] [17247938197]) .size) (.prime (.palette 4 3 [104, 116, 137, 188, 448] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [102, 112, 129, 165, 329] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [101, 109, 122, 148, 247] [19356960625]) .size) (.prime (.exponent 6 (.palette 4 3 [100, 106, 116, 132, 181] [25949938079]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [98, 103, 108, 115, 131] [28462648697]) .size) .size)))))))))))))))))))))))) (.exponent 5 (.palette 4 3 [53, 57, 63, 71, 88, 148] []) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3494 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨37,1,false⟩],39,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩,⟨43,1,false⟩],45,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,true⟩],49,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3485,(List.forall_mem_cons.mpr ⟨node3484,(List.forall_mem_cons.mpr ⟨node3483,(List.forall_mem_cons.mpr ⟨node3482,(by simp)⟩)⟩)⟩)⟩) (.exponent 5 (.prime (.cut 0) (.composite (.composite (.prime (.cut 1) (.composite (.prime (.exponent 6 (.palette 4 3 [227, 344, 669, 2378, 95904] []) (.exponent 6 (.prime (.palette 4 3 [136, 194, 371, 2339] [9944687929]) (.composite (.prime (.palette 4 3 [133, 181, 317, 1648] [5388687581]) (.composite (.composite (.prime (.palette 4 3 [129, 167, 278, 1156] [1488963239]) (.composite (.composite (.prime (.palette 4 3 [125, 160, 247, 863] [13527496073]) (.prime (.palette 4 3 [124, 153, 225, 697] []) (.composite (.composite (.prime (.palette 4 3 [121, 145, 206, 538] [3129552241]) (.composite (.prime (.palette 4 3 [120, 141, 190, 434] [15231638357]) (.prime (.palette 4 3 [119, 136, 175, 347] [11530281979]) (.composite (.composite (.prime (.palette 4 3 [116, 131, 159, 261] [7895810173]) (.composite (.prime (.palette 4 3 [115, 126, 143, 204] [4101746369]) (.composite (.composite (.prime (.palette 4 3 [113, 119, 130, 164] [18762793163]) (.composite (.composite (.composite (.prime (.palette 4 3 [111, 114, 121, 136] [20136212851]) (.palette 4 3 [108, 109, 112, 115, 121] [13532577427]))))))))))))))))))))))))))))) .size)) (.prime (.cut 2) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [316, 552, 1664, 41370] [12836462617]) (.exponent 7 (.palette 4 3 [117, 147, 228, 780] []) .size)) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [527, 1480, 30882] []) (.composite (.composite (.prime (.palette 4 3 [511, 1372, 25805] [16864201597]) (.composite (.prime (.palette 4 3 [501, 1314, 21885] [35411319569]) (.prime (.palette 4 3 [496, 1246, 18721] [29949899263]) (.composite (.composite (.prime (.palette 4 3 [484, 1169, 15355] [20297197081]) (.composite (.prime (.palette 4 3 [476, 1101, 12506] [20196826253]) (.composite (.composite (.prime (.palette 4 3 [465, 1018, 10277] [825397391]) (.composite (.composite (.composite (.prime (.palette 4 3 [452, 956, 8880] [28172966167]) (.composite (.prime (.palette 4 3 [446, 928, 8050] [26335838699]) (.prime (.palette 4 3 [443, 901, 7459] [21226627633]) (.composite (.prime (.palette 4 3 [437, 876, 6799] [10900285157]) (.prime (.palette 4 3 [434, 852, 5728] [30084521011]) (.composite (.prime (.palette 4 3 [429, 790, 4766] [16769120423]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [413, 733, 3931] [13773185737]) (.composite (.prime (.palette 4 3 [408, 706, 3592] [12518378429]) (.composite (.composite (.prime (.palette 4 3 [402, 685, 3158] [24201764927]) (.prime (.palette 4 3 [400, 657, 2865] [36171259141]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [391, 631, 2536] [8561191451]) (.palette 4 3 [307, 390, 614, 2319] [602358199])))))))))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [111, 135, 192, 523] [10209461])) (.prime (.palette 4 3 [305, 505, 1349, 24959] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [298, 480, 1233, 19272] []) (.palette 4 3 [104, 118, 150, 287] [179282309])) (.composite (.prime (.exponent 7 (.palette 4 3 [293, 467, 1136, 15557] [34671983851]) (.exponent 7 (.palette 4 3 [101, 112, 134, 219] [2345498629181]) .size)) (.prime (.exponent 7 (.palette 4 3 [291, 450, 1050, 12410] [23309026757]) (.palette 4 3 [99, 107, 123, 170] [419107229])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [286, 432, 951, 9340] [43949475779]) (.palette 4 3 [95, 100, 107, 118] [371871821])) (.composite (.prime (.exponent 7 (.palette 4 3 [282, 415, 858, 7305] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [277, 394, 778, 5887] [30483943669]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [271, 377, 723, 4896] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [268, 370, 689, 4357] []) .size) (.prime (.exponent 7 (.palette 4 3 [267, 363, 663, 3894] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [265, 356, 633, 3158] [23823742663]) .size) (.prime (.exponent 7 (.palette 4 3 [263, 350, 581, 2580] [20323008449]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [261, 332, 530, 2052] [42223980157]) .size) .ratio))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [102, 120, 153, 242, 880] [18568309603]) .size)) (.cut 3)))))))))) (.exponent 5 (.palette 4 3 [97, 122, 165, 263, 650, 9015] []) (.exponent 5 (.prime (.palette 4 3 [62, 71, 85, 120, 310] [5890908277]) (.composite (.composite (.prime (.palette 4 3 [60, 66, 76, 98, 181] [8677666831]) (.composite (.prime (.palette 4 3 [59, 63, 70, 82, 114] [4713867827]) (.palette 4 3 [55, 58, 61, 65, 68, 76] [1560943147]))))))) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3495 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],45,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 3 [500, 1434, 30694] [23781517459]) (.prime (.palette 4 3 [495, 1345, 25506] []) (.composite (.composite (.prime (.palette 4 3 [479, 1247, 21313] [8545197323]) (.composite (.prime (.exponent 8 (.palette 4 3 [470, 1194, 18076] [2622948003991]) (.palette 4 3 [113, 141, 254] [11699168561])) (.prime (.palette 4 3 [466, 1132, 15462] [2453355737]) (.composite (.composite (.prime (.palette 4 3 [454, 1062, 12682] [24954455759]) (.composite (.prime (.palette 4 3 [446, 1000, 10329] [36392257147]) (.composite (.composite (.prime (.exponent 8 (.palette 4 3 [436, 925, 8488] [262336427209]) .size) (.composite (.composite (.composite (.prime (.palette 4 3 [424, 869, 7334] [22577072513]) (.composite (.prime (.palette 4 3 [418, 843, 6649] [6967055821]) (.prime (.palette 4 3 [415, 819, 6161] [36116448887]) (.composite (.prime (.palette 4 3 [410, 796, 5615] [19649966563]) (.prime (.palette 4 3 [407, 775, 4731] [43352612549]) (.composite (.prime (.palette 4 3 [403, 718, 3936] [14351181937]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [387, 666, 3247] [12080739743]) .ratio))))))))))))))))))))))))))))))))))))) (.palette 4 3 [108, 133, 196, 579] [721436797])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [285, 477, 1275, 22912] [26691462767]) (.palette 4 3 [103, 122, 166, 388] [164258653])) (.prime (.palette 4 3 [283, 457, 1162, 18518] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [276, 435, 1062, 14298] []) (.palette 4 3 [96, 107, 129, 213] [609596077])) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [422, 978, 11542] [23996631851]) (.composite (.composite (.prime (.palette 4 3 [412, 917, 9467] [4466839757]) (.composite (.prime (.palette 4 3 [405, 864, 7710] [25318946641]) (.composite (.composite (.prime (.exponent 8 (.palette 4 3 [395, 799, 6336] [4721234548987]) .size) (.composite (.composite (.composite (.prime (.palette 4 3 [384, 750, 5475] [33682481699]) (.composite (.prime (.palette 4 3 [379, 728, 4963] [57740620423]) (.prime (.palette 4 3 [377, 708, 4599] [55487668421]) (.composite (.prime (.palette 4 3 [372, 688, 4192] [29445120649]) .ratio)))))))))))))))))) (.palette 4 3 [93, 102, 116, 162] [762852133])) (.prime (.exponent 7 (.palette 4 3 [270, 408, 905, 9208] [8597838061]) (.palette 4 3 [92, 97, 105, 126] [206494597])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [265, 391, 819, 6929] [12761049307]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [262, 375, 739, 5420] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [257, 356, 670, 4367] [60808818077]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [252, 342, 623, 3633] []) .size) .ratio))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [96, 112, 138, 209, 653] [9171858299]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [277, 458, 1201, 20318] [13932475133]) (.palette 4 3 [99, 117, 156, 344] [529428007])) (.prime (.palette 4 3 [274, 439, 1094, 16421] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [268, 418, 1000, 12680] []) (.palette 4 3 [93, 102, 122, 189] [475669783])) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [406, 921, 10235] [53035126769]) (.composite (.composite (.prime (.palette 4 3 [395, 864, 8395] [34066639223]) (.composite (.prime (.palette 4 3 [389, 814, 6837] [43485246019]) (.composite (.composite (.prime (.exponent 8 (.palette 4 3 [380, 753, 5619] [1836053346913]) .size) (.composite (.composite (.composite (.prime (.palette 4 3 [369, 707, 4855] [56813087321]) (.composite (.prime (.palette 4 3 [364, 686, 4401] [64950740677]) (.prime (.palette 4 3 [362, 666, 4078] [52230340319]) .ratio)))))))))))))))) (.palette 4 3 [91, 98, 109, 144] [693675007])) (.prime (.exponent 7 (.palette 4 3 [262, 392, 852, 8165] [16949406679]) (.palette 4 3 [89, 93, 99, 111] [706259743])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [257, 375, 772, 6145] [21702868993]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [254, 361, 696, 4806] []) .size) .ratio))))))))))))))) (.exponent 6 (.palette 4 3 [91, 102, 122, 164, 383] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [267, 424, 1037, 14751] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [261, 403, 948, 11390] []) (.palette 4 3 [91, 99, 115, 170] [382703641])) (.composite (.prime (.exponent 7 (.palette 4 3 [257, 392, 873, 9194] [57347536919]) (.palette 4 3 [88, 94, 103, 129] [779207089])) (.prime (.exponent 7 (.palette 4 3 [255, 378, 807, 7335] [30963617113]) (.palette 4 3 [87, 90, 94, 100] [188507281])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [250, 362, 731, 5520] [69165476431]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [247, 348, 660, 4317] []) .size) .ratio)))))))))))) (.exponent 6 (.palette 4 3 [88, 96, 109, 135, 250] [32276004371]) .size)) (.prime (.palette 4 3 [197, 259, 399, 932, 11017] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [194, 249, 375, 819, 8097] []) (.exponent 6 (.palette 4 3 [83, 87, 92, 100, 120] []) .size)) (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 4 3 [244, 355, 736, 6095] [68971957477]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [239, 340, 667, 4587] [54511048099]) .size) .ratio)))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [237, 337, 657, 4461] [44293855373]) .size) .ratio))) .size) .ratio))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3496 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,5⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [332, 656, 2452, 113463] []) (.exponent 7 (.palette 4 3 [131, 190, 382, 2767] [935729067023]) (.palette 4 3 [51, 55, 59, 67] [610675063]))) (.prime (.exponent 7 (.composite (.prime .primitive (.composite (.composite (.prime (.palette 4 3 [602, 1925, 60751] [22372797097]) (.composite (.composite (.prime (.palette 4 3 [581, 1794, 48057] [11494589479]) (.prime (.palette 4 3 [574, 1683, 39934] []) (.composite (.composite (.prime (.palette 4 3 [557, 1560, 33370] [10122101183]) (.composite (.prime (.palette 4 3 [546, 1495, 28301] [5580187291]) (.prime (.palette 4 3 [541, 1417, 24209] [8131294997]) (.composite (.composite (.prime (.palette 4 3 [527, 1329, 19857] [2516481779]) (.composite (.prime (.palette 4 3 [518, 1252, 16172] [12247780207]) (.composite (.composite (.prime (.palette 4 3 [506, 1158, 13290] [14590485829]) (.composite (.composite (.composite (.prime (.palette 4 3 [492, 1087, 11483] [22399117853]) (.composite (.prime (.palette 4 3 [485, 1055, 10410] [23466392761]) (.prime (.palette 4 3 [482, 1025, 9646] [24927154427]) (.composite (.prime (.palette 4 3 [476, 996, 8792] [19251583543]) (.prime (.palette 4 3 [473, 969, 7408] [12430740689]) (.composite (.prime (.palette 4 3 [468, 898, 6163] [4753867597]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [450, 834, 5084] [5562043523]) (.composite (.prime (.palette 4 3 [445, 803, 4645] [15724575871]) (.composite (.composite (.prime (.palette 4 3 [438, 780, 4084] [6802697173]) (.prime (.palette 4 3 [436, 748, 3705] [25977342359]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [426, 717, 3280] [17799282889]) (.prime (.palette 4 3 [424, 699, 2998] [23352677771]) (.composite (.composite (.prime (.palette 4 3 [419, 672, 2711] [7372990433]) (.composite (.composite (.prime (.palette 4 3 [414, 652, 2460] [7966584287]) (.composite (.prime (.palette 4 3 [410, 633, 2240] [22972698043]) (.composite (.composite (.prime (.palette 4 3 [406, 611, 2067] [4898111377]) (.composite (.composite (.prime (.palette 4 3 [401, 598, 1872] [20329884559]) (.prime (.palette 4 3 [400, 578, 1736] [7797504041]) (.palette 4 3 [328, 392, 560, 1595] [1410823421])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 3 [128, 178, 328, 1833] [286506455927]) .size)) (.composite (.prime (.exponent 7 (.palette 4 3 [320, 584, 1841, 55581] [21908019889]) (.exponent 7 (.palette 4 3 [122, 162, 268, 1182] []) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [311, 542, 1616, 38989] [31471585891]) (.palette 4 3 [115, 144, 222, 735] [497066807])) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [517, 1437, 29105] []) (.composite (.composite (.prime (.palette 4 3 [501, 1332, 24320] [30448827631]) (.composite (.prime (.palette 4 3 [491, 1276, 20626] [1112347787]) (.prime (.palette 4 3 [487, 1210, 17644] [3188877349]) (.composite (.composite (.prime (.palette 4 3 [474, 1134, 14472] [1486449763]) (.composite (.prime (.palette 4 3 [466, 1069, 11786] [15313429919]) (.composite (.composite (.prime (.palette 4 3 [456, 989, 9686] [13849009493]) (.composite (.composite (.composite (.prime (.palette 4 3 [443, 928, 8369] [7156928941]) (.composite (.prime (.palette 4 3 [437, 901, 7587] [4589159177]) (.prime (.palette 4 3 [434, 875, 7030] [6740020459]) (.composite (.prime (.palette 4 3 [428, 850, 6408] [33800353511]) (.prime (.palette 4 3 [426, 828, 5399] [3194005153]) (.composite (.prime (.palette 4 3 [421, 767, 4492] [3421233629]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [405, 712, 3705] [19999672051]) (.composite (.prime (.palette 4 3 [400, 685, 3385] [33185051567]) (.composite (.composite (.prime (.palette 4 3 [395, 665, 2976] [1699182821]) (.prime (.palette 4 3 [393, 638, 2700] [33488233543]) .ratio)))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [109, 132, 187, 493] [371835863])) (.prime (.palette 4 3 [300, 495, 1310, 23523] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [293, 471, 1197, 18163] []) (.palette 4 3 [102, 116, 146, 271] [135294407])) (.composite (.prime (.exponent 7 (.palette 4 3 [289, 458, 1103, 14662] [34866248713]) (.palette 4 3 [99, 110, 130, 206] [373729583])) (.prime (.exponent 7 (.palette 4 3 [287, 442, 1020, 11696] []) (.palette 4 3 [98, 105, 119, 160] [189373007])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [281, 423, 924, 8802] [49247697617]) (.palette 4 3 [94, 98, 103, 111] [355678943])) (.composite (.prime (.exponent 7 (.palette 4 3 [278, 407, 833, 6885] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [273, 386, 755, 5548] [48034792087]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [267, 370, 702, 4614] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [265, 363, 669, 4106] []) .size) (.prime (.exponent 7 (.palette 4 3 [263, 356, 644, 3670] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [261, 349, 614, 2977] [40816666429]) .size) .ratio))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 4 3 [106, 134, 196, 403, 3066] []) (.exponent 6 (.palette 4 3 [51, 54, 59, 66, 82] [290362775447]) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3497 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨29,1,true⟩],39,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 5 (.palette 4 3 [155, 200, 288, 506, 1485, 36160] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [95, 113, 146, 231, 881] [14418601247]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [93, 108, 132, 194, 566] [14969023963]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [91, 102, 121, 163, 374] [7003456897]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [89, 98, 112, 140, 272] [16911275599]) .size) (.prime (.palette 4 3 [88, 95, 105, 126, 203] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [87, 91, 99, 111, 149] []) .size) .ratio))))))))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [270, 448, 1217, 22128] [22877833277]) (.palette 4 3 [100, 119, 167, 417] [1103722729])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [263, 428, 1082, 16518] [56095280339]) (.palette 4 3 [94, 110, 140, 279] [177251401])) (.prime (.palette 4 3 [260, 410, 987, 13350] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [254, 390, 902, 10308] []) (.palette 4 3 [89, 96, 110, 153] [693632089])) (.composite (.prime (.exponent 7 (.palette 4 3 [251, 379, 831, 8321] [18206605271]) (.palette 4 3 [86, 91, 98, 117] [36944881])) (.prime (.exponent 7 (.palette 4 3 [249, 366, 768, 6638] [51649978777]) .size) .ratio))))))))))))) (.exponent 6 (.palette 4 3 [90, 103, 124, 177, 470] [44787860783]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [255, 411, 1019, 14648] [10838579561]) (.palette 4 3 [92, 105, 132, 248] [1160032939])) (.prime (.palette 4 3 [253, 394, 929, 11839] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [247, 374, 849, 9141] []) (.palette 4 3 [86, 92, 103, 136] [242321371])) (.composite (.prime (.exponent 7 (.palette 4 3 [243, 364, 782, 7379] [63400085429]) (.palette 4 3 [83, 88, 92, 103] [1122243619])) (.prime (.exponent 7 (.palette 4 3 [242, 351, 723, 5886] [32398255003]) .size) .ratio)))))))))) (.exponent 6 (.palette 4 3 [86, 94, 109, 140, 276] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [246, 380, 881, 10635] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [240, 361, 805, 8211] []) (.palette 4 3 [84, 89, 98, 122] [208245397])) (.composite (.prime (.exponent 7 (.palette 4 3 [237, 351, 741, 6628] [7032533723]) (.palette 4 3 [81, 84, 88, 93] [255825613])) .ratio)))))) (.exponent 6 (.palette 4 3 [82, 88, 97, 114, 180] [63197788007]) .size)) (.prime (.palette 4 3 [185, 238, 357, 792, 7942] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [181, 229, 337, 696, 5837] []) .size) .ratio)))))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [91, 105, 128, 185, 514] [188167267]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [89, 99, 117, 155, 340] [17786389273]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [87, 96, 108, 134, 247] [57373147831]) .size) (.prime (.palette 4 3 [87, 93, 102, 120, 184] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [85, 89, 96, 106, 135] []) .size) .ratio)))))))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [249, 399, 975, 13401] [21397096909]) (.palette 4 3 [90, 102, 126, 227] [339508631])) (.prime (.palette 4 3 [247, 382, 889, 10831] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [241, 364, 812, 8363] []) (.palette 4 3 [84, 89, 99, 124] [304051079])) (.composite (.prime (.exponent 7 (.palette 4 3 [238, 353, 748, 6751] [67421618761]) (.palette 4 3 [82, 85, 88, 95] [660990191])) .ratio))))))))) (.exponent 6 (.palette 4 3 [84, 92, 106, 133, 252] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [241, 369, 842, 9729] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [235, 351, 770, 7513] []) (.palette 4 3 [82, 86, 94, 112] [80180393])) (.composite (.prime (.exponent 7 (.palette 4 3 [232, 341, 709, 6064] [49451249287]) .size) .ratio)))))) (.exponent 6 (.palette 4 3 [81, 86, 94, 109, 164] [20017791043]) .size)) (.prime (.palette 4 3 [181, 233, 347, 757, 7266] []) .ratio))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [95, 110, 142, 285] [5466062147]) (.palette 4 3 [86, 94, 106, 129, 230] [1324761073])))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [84, 92, 102, 122, 207] [39900144991]) .size) (.prime (.palette 4 3 [84, 89, 96, 110, 154] []) .ratio))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [233, 354, 793, 8628] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [228, 337, 725, 6662] []) (.palette 4 3 [79, 83, 88, 99] [994716107])) .ratio)))) (.exponent 6 (.palette 4 3 [79, 84, 91, 103, 146] [26202563257]) .size)) (.prime (.palette 4 3 [177, 226, 333, 713, 6444] []) .ratio)))) (.exponent 5 (.palette 4 3 [76, 80, 86, 94, 109, 162] []) .size)) (.composite (.composite (.prime (.exponent 5 .ratio (.exponent 5 (.prime (.palette 4 3 [76, 79, 82, 88, 98] []) .size) .size)) .ratio))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3498 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,5⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],45,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3496,(List.forall_mem_cons.mpr ⟨node3495,(by simp)⟩)⟩) (.exponent 5 (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 6 (.palette 4 3 [214, 319, 605, 2048, 71155] []) (.exponent 6 (.palette 4 3 [101, 126, 175, 319, 1735] [12852448811]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 3 [556, 1708, 47825] [10791877667]) (.composite (.composite (.prime (.palette 4 3 [536, 1592, 37832] [27805994189]) (.prime (.palette 4 3 [530, 1494, 31438] []) (.composite (.composite (.prime (.palette 4 3 [514, 1384, 26270] [8536858453]) (.composite (.prime (.palette 4 3 [504, 1326, 22279] [8055908681]) (.prime (.palette 4 3 [499, 1257, 19058] [17106020167]) (.composite (.composite (.prime (.palette 4 3 [486, 1179, 15632] [14454190609]) (.composite (.prime (.palette 4 3 [479, 1111, 12731] [28777862117]) (.composite (.composite (.prime (.palette 4 3 [467, 1027, 10462] [18433187159]) (.composite (.composite (.composite (.prime (.palette 4 3 [454, 964, 9040] [34906265503]) (.composite (.prime (.palette 4 3 [448, 936, 8195] [9189744851]) (.prime (.palette 4 3 [445, 909, 7594] [1403260777]) (.composite (.prime (.palette 4 3 [440, 884, 6921] [2682371453]) (.prime (.palette 4 3 [437, 860, 5831] [34984783579]) (.composite (.prime (.palette 4 3 [432, 797, 4852] [18931205807]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [415, 740, 4002] [16283364673]) (.composite (.prime (.palette 4 3 [411, 712, 3656] [23399484821]) (.composite (.composite (.prime (.palette 4 3 [405, 692, 3215] [17954755463]) (.prime (.palette 4 3 [403, 663, 2917] [2577357469]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [394, 636, 2582] [31569316739]) .ratio))))))))))))))))))))))))))))))))))))))))))))))))))) (.palette 4 3 [118, 154, 249, 1017] [612182513])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [299, 515, 1499, 33549] [30807820909]) (.palette 4 3 [111, 137, 205, 633] [189241433])) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [492, 1333, 25043] []) (.composite (.composite (.prime (.palette 4 3 [476, 1235, 20927] [41967229729]) (.composite (.prime (.palette 4 3 [467, 1184, 17748] [23925294533]) (.prime (.palette 4 3 [463, 1122, 15182] [39737713291]) (.composite (.composite (.prime (.palette 4 3 [451, 1052, 12452] [36719659117]) (.composite (.prime (.palette 4 3 [444, 991, 10142] [38168663921]) (.composite (.composite (.prime (.palette 4 3 [433, 917, 8334] [23588932187]) (.composite (.composite (.composite (.prime (.palette 4 3 [421, 861, 7201] [19807398019]) (.composite (.prime (.palette 4 3 [415, 835, 6528] [33129667943]) (.prime (.palette 4 3 [413, 812, 6049] [16059918181]) (.composite (.prime (.palette 4 3 [408, 789, 5514] [14211201449]) (.prime (.palette 4 3 [405, 768, 4645] [2513000527]) (.composite (.prime (.palette 4 3 [400, 711, 3865] [26853328211]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [385, 660, 3188] [13726143709]) .ratio)))))))))))))))))))))))))))))))))) (.palette 4 3 [105, 126, 173, 424] [328580537])) (.prime (.palette 4 3 [289, 471, 1215, 20240] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [282, 448, 1111, 15629] []) (.palette 4 3 [98, 110, 135, 233] [716506313])) (.composite (.prime (.exponent 7 (.palette 4 3 [278, 435, 1023, 12616] [22432994407]) (.palette 4 3 [96, 105, 121, 177] [127826657])) (.prime (.exponent 7 (.palette 4 3 [276, 420, 946, 10064] [36680168969]) (.palette 4 3 [94, 100, 110, 137] [705775553])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [271, 402, 857, 7574] [14450159903]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [268, 387, 773, 5924] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [263, 367, 701, 4774] [56016823033]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [257, 352, 651, 3971] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [255, 345, 620, 3533] []) .size) .ratio))))))))))))))))))))))))))))) (.exponent 6 (.composite (.prime (.palette 4 3 [120, 158, 260, 1112] [2065810237]) (.composite (.composite (.prime (.palette 4 3 [117, 147, 228, 780] [12674728903]) (.composite (.composite (.prime (.palette 4 3 [114, 140, 203, 582] [563409001]) (.palette 4 3 [99, 113, 134, 185, 470] [1315156019]))))))))) .size)) (.cut 1))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [109, 140, 208, 440, 3660] [17714084513]) (.palette 4 3 [53, 57, 62, 72, 98] [507048269])) (.composite (.prime (.exponent 6 (.palette 4 3 [107, 135, 192, 368, 2295] []) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [130, 177, 306, 1542] [829080856801]) .size) (.composite (.composite (.prime (.palette 4 3 [127, 164, 269, 1082] [18765385459]) (.composite (.composite (.prime (.palette 4 3 [123, 156, 239, 807] [12954086653]) (.prime (.palette 4 3 [122, 150, 218, 652] []) (.composite (.composite (.prime (.palette 4 3 [119, 142, 199, 504] [18968576261]) (.composite (.prime (.palette 4 3 [118, 138, 183, 406] [14332293817]) (.prime (.palette 4 3 [117, 133, 169, 324] [1637301719]) (.palette 4 3 [106, 115, 128, 153, 244] [4385867087])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [124, 159, 257, 990] [10977203711]) (.composite (.composite (.prime (.palette 4 3 [121, 152, 229, 739] [493787057]) (.prime (.palette 4 3 [120, 145, 208, 597] []) (.composite (.composite (.prime (.palette 4 3 [117, 138, 190, 461] [10183210969]) (.composite (.prime (.palette 4 3 [115, 134, 175, 372] [18101058653]) (.palette 4 3 [104, 114, 129, 162, 297] [4012601803]))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [117, 146, 215, 655] [24551517923]) (.prime (.palette 4 3 [116, 140, 196, 529] []) (.composite (.composite (.prime (.palette 4 3 [113, 133, 179, 409] [2216960731]) (.composite (.prime (.palette 4 3 [112, 129, 165, 330] [6868558247]) (.prime (.palette 4 3 [111, 124, 153, 263] [6680378569]) (.composite (.composite (.prime (.palette 4 3 [109, 119, 138, 198] [20124610783]) (.palette 4 3 [102, 107, 114, 125, 155] [7231674577])))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [100, 113, 135, 186, 475] [23207991679]) .size) (.prime (.palette 4 3 [99, 109, 127, 167, 355] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [97, 105, 119, 147, 261] []) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [96, 103, 113, 132, 196] [34322633491]) .size) (.prime (.exponent 6 (.palette 4 3 [95, 100, 107, 118, 143] [12835394717]) .size) .ratio))))))))))))))))))))) (.exponent 5 (.palette 4 3 [51, 55, 59, 66, 79, 118] []) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3499 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [203, 300, 558, 1813, 55770] []) (.exponent 6 (.palette 4 3 [97, 118, 162, 283, 1360] [8712224179]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 3 [512, 1512, 37485] [20524193515]) (.composite (.composite (.prime (.palette 4 3 [494, 1409, 29652] [33731223685]) (.prime (.palette 4 3 [489, 1322, 24640] []) (.composite (.composite (.prime (.palette 4 3 [474, 1226, 20590] [35764241357]) (.composite (.prime (.palette 4 3 [465, 1174, 17462] [43281325729]) (.prime (.palette 4 3 [460, 1113, 14937] [42095535983]) (.composite (.composite (.prime (.palette 4 3 [448, 1044, 12252] [25191673385]) (.composite (.prime (.palette 4 3 [441, 983, 9978] [8757087709]) (.composite (.composite (.prime (.palette 4 3 [431, 910, 8200] [23881979647]) (.composite (.composite (.composite (.prime (.palette 4 3 [419, 854, 7085] [981302279]) (.composite (.prime (.palette 4 3 [413, 829, 6423] [28638635035]) (.prime (.palette 4 3 [410, 805, 5952] [24140195777]) (.composite (.prime (.palette 4 3 [405, 782, 5425] [33357683125]) (.prime (.palette 4 3 [403, 761, 4570] [7910020835]) .ratio))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 3 [111, 142, 220, 797] []) .size)) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 3 [475, 1327, 26295] [1820256799]) (.prime (.palette 4 3 [470, 1245, 21851] []) (.composite (.composite (.prime (.palette 4 3 [455, 1154, 18259] [20542370423]) (.composite (.prime (.palette 4 3 [446, 1106, 15485] [35827704115]) (.prime (.palette 4 3 [442, 1048, 13246] [41799239165]) (.composite (.composite (.prime (.palette 4 3 [431, 983, 10865] [37982110283]) (.composite (.prime (.palette 4 3 [424, 926, 8849] [37986264487]) (.composite (.composite (.prime (.palette 4 3 [414, 857, 7272] [45120692653]) (.composite (.composite (.composite (.prime (.palette 4 3 [402, 804, 6283] [15235611461]) (.composite (.prime (.palette 4 3 [397, 780, 5696] [7093941697]) (.prime (.palette 4 3 [394, 758, 5278] [41944544915]) (.composite (.prime (.palette 4 3 [389, 737, 4811] [28517237935]) .ratio))))))))))))))))))))))))))) (.palette 4 3 [104, 126, 182, 496] [376962865])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [274, 453, 1180, 19629] [51355613291]) (.palette 4 3 [99, 116, 153, 332] [567735697])) (.prime (.palette 4 3 [272, 434, 1076, 15864] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [266, 413, 983, 12249] []) (.palette 4 3 [93, 101, 120, 182] [88264225])) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [401, 905, 9888] [27866059031]) (.composite (.composite (.prime (.palette 4 3 [391, 849, 8110] [38599711937]) (.composite (.prime (.palette 4 3 [384, 800, 6605] [7385607253]) (.composite (.composite (.prime (.palette 4 3 [376, 740, 5428] [20575183399]) .ratio))))))))) (.palette 4 3 [90, 97, 107, 139] [227209849])) (.prime (.exponent 7 (.palette 4 3 [260, 387, 837, 7888] []) (.palette 4 3 [89, 92, 98, 108] [242975833])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [255, 371, 758, 5936] [25980057991]) .size) .ratio)))))))))))))))))) (.exponent 6 (.palette 4 3 [95, 113, 146, 230, 871] [18575703163]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [275, 461, 1269, 24057] [23247559033]) (.palette 4 3 [102, 122, 174, 453] [361243829])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [268, 440, 1129, 17958] [10768348759]) (.palette 4 3 [96, 113, 147, 304] [564870293])) (.prime (.palette 4 3 [266, 422, 1029, 14514] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [260, 401, 940, 11207] []) (.palette 4 3 [90, 98, 114, 167] [746177381])) (.composite (.prime (.exponent 7 (.palette 4 3 [256, 390, 866, 9046] [39970579723]) (.palette 4 3 [88, 94, 102, 127] [129694493])) (.prime (.exponent 7 (.palette 4 3 [254, 376, 801, 7217] []) (.palette 4 3 [87, 90, 93, 98] [705911933])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [249, 360, 725, 5431] [33223114979]) .size) .ratio)))))))))))))))) (.exponent 6 (.palette 4 3 [91, 105, 127, 185, 511] []) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [260, 423, 1063, 15925] [45970658101]) (.exponent 7 (.palette 4 3 [94, 108, 138, 269] [1194035913551]) .size)) (.prime (.palette 4 3 [258, 405, 969, 12871] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [252, 385, 886, 9938] []) (.palette 4 3 [88, 94, 108, 148] [804391103])) (.composite (.prime (.exponent 7 (.palette 4 3 [248, 374, 816, 8022] [54773601169]) (.palette 4 3 [85, 90, 96, 112] [738963815])) (.prime (.exponent 7 (.palette 4 3 [247, 361, 754, 6400] []) .size) .ratio)))))))))) (.exponent 6 (.palette 4 3 [87, 96, 112, 146, 300] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [251, 391, 918, 11562] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [245, 372, 839, 8927] []) (.palette 4 3 [85, 91, 102, 133] [55638257])) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [361, 773, 7206] [46795998151]) (.composite (.composite (.prime (.palette 4 3 [352, 725, 5911] [89969371537]) .ratio)))) (.palette 4 3 [83, 87, 91, 101] [129385673])) (.prime (.exponent 7 (.palette 4 3 [240, 348, 715, 5749] []) .size) .ratio))))))) (.exponent 6 (.palette 4 3 [83, 90, 100, 119, 195] [44450836315]) .size)) (.prime (.palette 4 3 [188, 243, 367, 825, 8635] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [184, 234, 346, 725, 6346] []) (.exponent 6 (.palette 4 3 [79, 82, 85, 88, 94] []) .size)) .ratio))))))))))))))) (.exponent 5 (.palette 4 3 [85, 99, 121, 167, 298, 1507] []) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3500 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨31,1,true⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,6⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3499,(by simp)⟩) (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 5 (.palette 4 3 [153, 197, 283, 495, 1436, 33827] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [94, 112, 143, 224, 825] [513423901]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [92, 106, 129, 188, 529] [44655709265]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [90, 100, 118, 157, 350] [33020977475]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [88, 96, 109, 136, 254] [50151883181]) .size) (.prime (.palette 4 3 [87, 93, 103, 122, 190] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [86, 90, 97, 107, 139] []) .size) .ratio))))))))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [265, 438, 1177, 20700] [20884787191]) (.palette 4 3 [98, 116, 161, 390] [438856955])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [258, 418, 1047, 15452] [22745461561]) (.palette 4 3 [93, 107, 136, 261] [445888283])) (.prime (.palette 4 3 [256, 401, 954, 12489] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [250, 381, 872, 9643] []) (.palette 4 3 [87, 93, 106, 143] [505254731])) (.composite (.prime (.exponent 7 (.palette 4 3 [247, 370, 803, 7784] [5656735045]) (.palette 4 3 [85, 89, 95, 109] [1083037715])) (.prime (.exponent 7 (.palette 4 3 [245, 357, 743, 6210] [11649774347]) .size) .ratio))))))))))))) (.exponent 6 (.palette 4 3 [89, 101, 121, 171, 440] [22650970189]) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [251, 402, 986, 13703] [62006580859]) (.palette 4 3 [90, 103, 128, 232] [756645569])) (.prime (.palette 4 3 [249, 385, 899, 11075] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [243, 366, 821, 8551] []) (.palette 4 3 [85, 90, 100, 127] [1136923217])) (.composite (.prime (.exponent 7 (.palette 4 3 [239, 356, 756, 6903] [86067448927]) (.palette 4 3 [82, 86, 89, 97] [271562537])) .ratio))))))))) (.exponent 6 (.palette 4 3 [84, 93, 107, 135, 258] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [242, 372, 852, 9948] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [236, 353, 779, 7682] []) (.palette 4 3 [82, 87, 95, 114] [377336063])) (.composite (.prime (.exponent 7 (.palette 4 3 [233, 343, 717, 6201] [52683056977]) .size) .ratio)))))) (.exponent 6 (.palette 4 3 [81, 87, 95, 110, 168] [38989106677]) .size)) (.prime (.palette 4 3 [182, 234, 349, 766, 7430] []) .ratio))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [90, 103, 125, 179, 481] [15212131817]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [88, 98, 114, 150, 318] [29151802763]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [86, 94, 106, 129, 231] [48264836069]) .size) (.prime (.palette 4 3 [86, 91, 99, 116, 172] []) .ratio))))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [245, 390, 943, 12537] [77656725671]) (.palette 4 3 [88, 100, 122, 212] [896355973])) (.prime (.palette 4 3 [243, 374, 860, 10132] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [237, 356, 786, 7823] []) (.palette 4 3 [83, 87, 96, 116] [1045331029])) (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [345, 724, 6315] [87692844611]) .ratio) .size) .ratio))))))))) (.exponent 6 (.palette 4 3 [83, 91, 104, 129, 236] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [237, 361, 815, 9102] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [231, 343, 745, 7028] []) (.palette 4 3 [80, 84, 91, 104] [1054281787])) .ratio)))) (.exponent 6 (.palette 4 3 [79, 85, 92, 106, 154] [70740476297]) .size)) (.prime (.palette 4 3 [179, 229, 339, 732, 6797] []) .ratio))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [93, 108, 137, 266] [61612216585]) (.prime (.palette 4 3 [93, 103, 125, 215] []) (.composite (.composite (.prime (.palette 4 3 [90, 98, 114, 166] [26644251377]) (.composite (.prime (.palette 4 3 [89, 95, 105, 134] [37688512213]) .ratio))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [83, 90, 100, 118, 193] [45153812189]) .size) (.prime (.palette 4 3 [83, 87, 94, 106, 144] []) .ratio))))))) .size)) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [230, 347, 767, 8071] []) .ratio) (.exponent 6 (.palette 4 3 [78, 83, 89, 99, 136] [106000919147]) .size)) .ratio))) (.exponent 5 (.palette 4 3 [75, 79, 85, 92, 105, 152] []) .size)) .ratio))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3501 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨31,1,true⟩],33,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3500,(by simp)⟩) (.prime (.exponent 4 (.cut 0) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [102, 127, 177, 325, 1799] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [123, 163, 271, 1209] [16254578297]) (.composite (.composite (.prime (.palette 4 3 [119, 151, 238, 848] [27072283451]) (.composite (.composite (.prime (.palette 4 3 [116, 144, 212, 633] [26791041077]) (.prime (.palette 4 3 [115, 138, 193, 511] []) (.composite (.composite (.prime (.palette 4 3 [112, 131, 176, 395] [10967120893]) (.composite (.prime (.palette 4 3 [111, 127, 162, 318] [13224981137]) (.prime (.palette 4 3 [110, 123, 150, 254] [6469649023]) (.palette 4 3 [101, 108, 118, 136, 191] [5595096631])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [99, 116, 146, 228, 776] [14822805587]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [97, 110, 134, 190, 513] [21249776105]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [95, 106, 124, 165, 372] [35672790503]) .size) (.prime (.palette 4 3 [94, 103, 117, 148, 278] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [93, 99, 110, 130, 204] []) .size) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [86, 99, 120, 157, 258, 1091] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [96, 112, 139, 211, 667] [21128118653]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [94, 106, 128, 177, 442] [9959763335]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [92, 102, 118, 153, 320] [30257037737]) .size) (.prime (.palette 4 3 [91, 99, 111, 137, 239] []) .ratio))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [104, 124, 169, 404] [13825956473]) (.prime (.palette 4 3 [103, 119, 154, 326] []) (.palette 4 3 [92, 100, 113, 141, 252] [1816392163]))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [90, 100, 115, 146, 293] [14319824653]) .size) (.prime (.palette 4 3 [90, 97, 108, 131, 219] []) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [97, 110, 137, 260] []) (.composite (.composite (.prime (.palette 4 3 [95, 105, 126, 201] [45636596221]) .ratio)))) .size) (.prime (.palette 4 3 [88, 94, 103, 123, 194] []) .ratio)))) .size) .ratio))))))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [148, 190, 271, 467, 1314, 28342] []) (.exponent 5 (.prime (.exponent 6 (.palette 4 3 [90, 107, 135, 205, 691] [43409816455]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [89, 101, 121, 172, 443] [27282904547]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [87, 96, 111, 144, 293] [364623641]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [85, 92, 103, 124, 213] [65482225463]) .size) (.prime (.palette 4 3 [84, 89, 97, 112, 159] []) .ratio)))))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [254, 413, 1077, 17343] [13057664629]) (.palette 4 3 [94, 110, 148, 327] [698615105])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [247, 394, 958, 12946] [81270747163]) (.palette 4 3 [89, 101, 124, 219] [684450209])) (.prime (.palette 4 3 [245, 378, 873, 10463] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [239, 359, 798, 8079] []) (.palette 4 3 [83, 88, 97, 120] [28218161])) .ratio)))))))))) (.exponent 6 (.palette 4 3 [86, 97, 114, 157, 369] []) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [240, 379, 902, 11481] [12014932417]) (.palette 4 3 [86, 97, 117, 194] [929521715])) (.prime (.palette 4 3 [238, 363, 823, 9279] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [232, 345, 752, 7164] []) (.palette 4 3 [81, 85, 91, 106] [1029271523])) .ratio))))))) (.exponent 6 (.palette 4 3 [82, 89, 101, 124, 216] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [231, 350, 780, 8335] []) .ratio) (.exponent 6 (.palette 4 3 [78, 83, 90, 101, 141] [52936362895]) .size)) .ratio)))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [87, 99, 118, 164, 403] [20856223019]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [85, 93, 108, 137, 267] [56264172017]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [83, 90, 100, 118, 193] [48743173727]) .size) .ratio)))))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [234, 368, 863, 10503] [69346612613]) (.palette 4 3 [84, 94, 112, 178] [970067263])) (.prime (.palette 4 3 [233, 353, 787, 8489] []) .ratio)))) (.exponent 6 (.palette 4 3 [80, 87, 98, 118, 198] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [226, 340, 746, 7626] []) .ratio) (.exponent 6 (.palette 4 3 [77, 81, 87, 97, 129] [54265483787]) .size)) .ratio)))))) (.exponent 5 (.palette 4 3 [76, 82, 89, 102, 125, 223] []) .size)) .ratio))))) (.exponent 4 (.palette 4 3 [73, 81, 92, 109, 140, 216, 766] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 3 [122, 145, 182, 247, 399, 1024, 15651] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [86, 97, 115, 159, 381] [43411729133]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [84, 92, 106, 133, 252] [49654706135]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [82, 89, 98, 115, 183] [11827646297]) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [83, 90, 103, 128, 231] [74642219635]) .size) .ratio))) .size) .ratio))) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [226, 350, 801, 9038] [15320145707]) (.palette 4 3 [81, 89, 104, 153] [769052113])) .ratio))) (.exponent 6 (.palette 4 3 [78, 83, 93, 110, 170] []) .size)) .ratio))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [80, 86, 97, 116, 192] [37542010727]) .size) .ratio))) .size)) .ratio)) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [81, 88, 99, 122, 210] [70581055291]) .size) .ratio))) .size) .ratio)) .size)) .ratio))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3502 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨29,1,true⟩],39,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩],31,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3498,(List.forall_mem_cons.mpr ⟨node3497,(List.forall_mem_cons.mpr ⟨node3501,(by simp)⟩)⟩)⟩) (.composite (.composite (.prime (.exponent 4 (.prime (.cut 0) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [206, 305, 571, 1875, 59616] []) (.exponent 6 (.palette 4 3 [98, 120, 165, 292, 1454] [21370831313]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [295, 524, 1563, 40070] [18029784013]) (.palette 4 3 [112, 145, 228, 852] [758595779])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [286, 486, 1372, 28108] [32648550007]) (.palette 4 3 [106, 129, 188, 530] [682516859])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [279, 463, 1220, 20982] [49670887609]) (.palette 4 3 [100, 119, 158, 355] [841879451])) (.prime (.palette 4 3 [277, 444, 1112, 16958] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [270, 422, 1017, 13094] []) (.palette 4 3 [94, 104, 124, 195] [829706699])) (.composite (.prime (.exponent 7 (.palette 4 3 [266, 410, 936, 10570] [17892691141]) (.palette 4 3 [91, 99, 111, 148] [202364051])) (.prime (.exponent 7 (.palette 4 3 [264, 396, 866, 8432] []) (.palette 4 3 [90, 94, 101, 115] [24743219])) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [259, 379, 784, 6346] [49812186989]) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [256, 365, 708, 4963] []) .size) .ratio)))))))))))))))))))) (.exponent 6 (.palette 4 3 [96, 115, 149, 238, 931] [10269819497]) .size)) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [280, 471, 1312, 25716] [48002099603]) (.palette 4 3 [104, 125, 180, 485] [198312871])) (.composite (.composite (.prime (.exponent 7 (.prime (.palette 4 3 [450, 1167, 19196] []) (.composite (.composite (.prime (.palette 4 3 [436, 1082, 16041] [49127434463]) (.composite (.prime (.palette 4 3 [428, 1036, 13604] [19551022651]) (.prime (.palette 4 3 [424, 982, 11637] [22966012277]) (.composite (.composite (.prime (.palette 4 3 [413, 921, 9545] [5889297299]) (.composite (.prime (.palette 4 3 [406, 868, 7774] [12554783887]) (.composite (.composite (.prime (.palette 4 3 [397, 803, 6388] [40223981989]) (.composite (.composite (.composite (.prime (.palette 4 3 [385, 754, 5520] [7174964093]) (.composite (.prime (.palette 4 3 [380, 731, 5004] [42297876121]) (.prime (.palette 4 3 [378, 710, 4637] [43716529307]) .ratio)))))))))))))))))))))) (.palette 4 3 [98, 115, 151, 325] [586147399])) (.prime (.palette 4 3 [270, 431, 1064, 15515] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [264, 410, 972, 11980] []) (.palette 4 3 [92, 101, 118, 178] [934653751])) (.composite (.prime (.exponent 7 (.palette 4 3 [260, 398, 895, 9670] [46068590489]) (.palette 4 3 [89, 96, 106, 136] [662393119])) (.prime (.exponent 7 (.palette 4 3 [259, 384, 828, 7714] []) (.palette 4 3 [88, 92, 96, 105] [520342591])) (.composite (.composite (.prime (.exponent 7 (.composite (.prime (.palette 4 3 [368, 750, 5806] [7429378427]) (.composite (.composite (.prime (.palette 4 3 [360, 694, 4771] [31987674569]) .ratio))))) .size) .ratio)))))))))))))))) (.exponent 6 (.palette 4 3 [93, 107, 130, 191, 547] []) .size)) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [265, 432, 1099, 17023] [33179805479]) (.palette 4 3 [95, 111, 143, 288] [177433861])) (.prime (.palette 4 3 [262, 414, 1002, 13758] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [256, 394, 916, 10623] []) (.palette 4 3 [89, 97, 111, 158] [198543829])) (.composite (.prime (.exponent 7 (.palette 4 3 [253, 383, 843, 8575] [54075976091]) (.palette 4 3 [87, 92, 100, 120] [807330061])) (.prime (.exponent 7 (.palette 4 3 [251, 369, 780, 6841] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [246, 354, 706, 5148] [44766812659]) .size) .ratio))))))))))))) (.exponent 6 (.palette 4 3 [88, 98, 115, 151, 321] []) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [255, 400, 949, 12359] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [250, 380, 868, 9543] []) (.palette 4 3 [87, 93, 106, 142] [744554683])) (.composite (.prime (.exponent 7 (.palette 4 3 [246, 369, 799, 7703] [53709200597]) (.palette 4 3 [84, 89, 94, 108] [519522307])) (.prime (.exponent 7 (.palette 4 3 [244, 356, 739, 6145] []) .size) .ratio))))))) (.exponent 6 (.prime (.palette 4 3 [92, 102, 123, 209] []) (.composite (.composite (.prime (.palette 4 3 [90, 97, 113, 161] [6400602179]) (.composite (.prime (.palette 4 3 [88, 94, 104, 130] [40999310383]) (.palette 4 3 [85, 88, 91, 96, 104] [3335656073]))))))) .size)) (.prime (.palette 4 3 [190, 247, 376, 853, 9230] []) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [187, 238, 354, 750, 6783] []) (.exponent 6 (.palette 4 3 [80, 83, 87, 91, 101] []) .size)) .ratio))))))))))))))) (.exponent 5 (.palette 4 3 [86, 100, 124, 171, 308, 1611] []) .size)) (.cut 1))))) (.exponent 4 (.palette 4 3 [79, 92, 111, 143, 213, 455, 3912] []) (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 3 [56, 61, 69, 84, 134] [8843203463]) (.palette 4 3 [52, 55, 59, 64, 70, 84] [585515651])))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [51, 53, 56, 60, 64, 70] [3441022553]) .size) .size)))) .size))) (.cut 2)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node3503 : (⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨29,1,false⟩],31,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨31,1,false⟩],33,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩,⟨37,1,true⟩],45,6⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩,⟨23,1,true⟩],39,7⟩ : Box),(⟨[⟨3,1,true⟩,⟨7,1,true⟩,⟨13,2,true⟩,⟨17,1,true⟩],25,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node3494,(List.forall_mem_cons.mpr ⟨node3493,(List.forall_mem_cons.mpr ⟨node3490,(List.forall_mem_cons.mpr ⟨node3492,(List.forall_mem_cons.mpr ⟨node3502,(by simp)⟩)⟩)⟩)⟩)⟩) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.cut 0) (.prime (.cut 1) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [216, 324, 617, 2105, 75168] []) (.exponent 6 (.palette 4 3 [102, 128, 178, 328, 1833] [16143508955]) .size)) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 4 3 [313, 566, 1755, 50523] [29721591343]) (.palette 4 3 [119, 156, 256, 1074] [527378945])) (.composite (.composite (.prime (.exponent 7 (.composite (.composite (.prime (.palette 4 3 [525, 1540, 35441] [12935967719]) (.prime (.palette 4 3 [519, 1446, 29451] []) (.composite (.composite (.prime (.palette 4 3 [503, 1340, 24610] [21618681727]) (.composite (.prime (.palette 4 3 [493, 1284, 20871] [28979501915]) (.prime (.palette 4 3 [489, 1217, 17854] [8890646101]) (.composite (.composite (.prime (.palette 4 3 [476, 1141, 14644] [987247027]) (.composite (.prime (.palette 4 3 [468, 1075, 11927] [16992570671]) (.composite (.composite (.prime (.palette 4 3 [457, 994, 9801] [24401680517]) (.composite (.composite (.composite (.prime (.palette 4 3 [444, 933, 8469] [13362664285]) (.composite (.prime (.palette 4 3 [439, 906, 7677] [6802826489]) (.prime (.palette 4 3 [436, 880, 7114] [11845066171]) (.composite (.prime (.palette 4 3 [430, 856, 6484] [11402259959]) (.prime (.palette 4 3 [428, 832, 5463] [27957070609]) (.composite (.prime (.palette 4 3 [422, 771, 4545] [15176370317]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [406, 716, 3749] [16800639811]) (.composite (.prime (.palette 4 3 [402, 690, 3425] [25005576767]) (.composite (.composite (.prime (.palette 4 3 [396, 669, 3011] [13629219605]) (.prime (.palette 4 3 [394, 642, 2732] [16445715799]) (.composite (.composite (.composite (.composite (.prime (.palette 4 3 [385, 616, 2419] [1545407753]) (.prime (.palette 4 3 [383, 600, 2211] [4298126923]) (.composite (.composite (.prime (.palette 4 3 [378, 577, 1999] [6073653793]) .ratio)))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 7 (.palette 4 3 [112, 139, 211, 668] []) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [296, 501, 1370, 26456] [29985394387]) (.palette 4 3 [106, 128, 178, 448] [448483913])) (.prime (.palette 4 3 [293, 480, 1249, 21382] []) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [286, 456, 1142, 16510] []) (.palette 4 3 [100, 112, 139, 246] [118964825])) (.composite (.prime (.exponent 7 (.palette 4 3 [282, 443, 1051, 13327] [25870637527]) (.palette 4 3 [97, 107, 124, 187] [255154673])) (.prime (.exponent 7 (.palette 4 3 [280, 428, 972, 10632] []) (.exponent 7 (.palette 4 3 [96, 102, 113, 145] [3552399148241]) .size)) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [275, 410, 881, 8001] [48094280207]) (.palette 4 3 [92, 95, 99, 101] [162605633])) (.composite (.prime (.exponent 7 (.palette 4 3 [271, 394, 795, 6258] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [267, 374, 720, 5043] [62413710217]) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 4 3 [261, 358, 669, 4195] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [258, 351, 637, 3733] []) .size) (.prime (.exponent 7 (.palette 4 3 [257, 345, 614, 3336] []) .size) (.composite (.prime (.exponent 7 (.palette 4 3 [255, 338, 586, 2706] [33295127587]) .size) .ratio)))))))))))))))))))))))))))))))) (.exponent 6 (.composite (.prime (.palette 4 3 [122, 161, 267, 1174] [22005697549]) (.composite (.composite (.prime (.palette 4 3 [118, 149, 234, 824] [10358357815]) (.composite (.composite (.prime (.palette 4 3 [115, 143, 209, 615] [6734653945]) (.prime (.palette 4 3 [114, 137, 190, 497] []) (.composite (.composite (.prime (.palette 4 3 [111, 130, 174, 383] [15436832609]) (.composite (.prime (.palette 4 3 [110, 126, 160, 309] [29518400773]) (.palette 4 3 [101, 109, 122, 148, 247] [3058791011]))))))))))))))) .size)) (.cut 2)))) (.exponent 5 (.palette 4 3 [89, 105, 131, 185, 346, 2031] []) .size)) (.cut 3)))))))) (.exponent 4 (.palette 4 3 [84, 101, 128, 175, 284, 730, 11367] []) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 3 [68, 79, 99, 152, 494] [3682277773]) (.composite (.composite (.prime (.palette 4 3 [66, 74, 89, 123, 289] [1454461399]) (.composite (.prime (.palette 4 3 [64, 71, 82, 103, 181] [2784161243]) (.prime (.palette 4 3 [64, 69, 75, 86, 121] [1875136441]) (.palette 4 3 [60, 63, 65, 68, 72, 78] [183481363])))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 3 [65, 73, 87, 119, 270] [4734225221]) (.composite (.prime (.palette 4 3 [63, 70, 80, 100, 169] [3051467857]) (.prime (.palette 4 3 [63, 68, 74, 83, 113] [2244341099]) (.palette 4 3 [59, 62, 64, 66, 70, 73] [3545243897]))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 4 3 [61, 67, 76, 91, 142] [1868121571]) (.prime (.palette 4 3 [61, 65, 70, 76, 95] [201386897]) .size))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [56, 59, 63, 67, 72, 86] []) .size) .size))))))))) .size))) (.cut 4))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  apply (RankTwelveExport.closed_iff ([(3,1,true),(7,1,true),(13,2,true),(17,1,true)],21,8)).mpr
  exact RankTwelveCertificate.node3503
