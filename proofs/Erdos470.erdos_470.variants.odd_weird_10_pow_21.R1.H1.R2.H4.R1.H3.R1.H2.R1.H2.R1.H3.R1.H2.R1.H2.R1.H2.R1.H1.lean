import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
theorem node4237 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],61,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 6 (.palette 3 3 [163, 204, 291, 583, 4304] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [186, 231, 351, 1197] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [182, 222, 326, 995] [1565008169, 1631216507, 1763633183]) (.composite (.prime (.palette 3 3 [180, 217, 310, 886] [2473739093, 1293601279, 1997133651]) (.prime (.exponent 7 (.palette 3 3 [179, 213, 299, 792] [175724204431, 208536581293, 274161335017]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [178, 209, 285, 642] []) .size) (.prime (.exponent 7 (.palette 3 3 [177, 205, 262, 524] [89765304077, 269295912231, 291338248539]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [175, 195, 239, 417] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [170, 186, 217, 339] [1581312759, 1680130277, 1877765313]) (.composite (.prime (.palette 3 3 [169, 181, 207, 289] [2819360003, 2330464009, 1352672021]) (.composite (.composite (.prime (.palette 3 3 [167, 178, 194, 250] [2986610689, 2832216067, 2523426823]) (.prime (.palette 3 3 [166, 173, 185, 218] [1114169787, 278701361, 1671572509]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [163, 168, 174, 186] [1471205157, 1349807471, 1107012099]) .size))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [158, 193, 260, 460, 2381] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [187, 246, 411, 1743] [2797902093, 1725418279, 2914594651]) (.composite (.prime (.exponent 7 (.palette 3 3 [185, 237, 371, 1363] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [182, 225, 336, 1098] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [178, 215, 312, 913] [1694369251, 1748963753, 1858152757]) (.composite (.prime (.palette 3 3 [176, 211, 297, 813] [2650616647, 1283561941, 1883596529]) (.prime (.exponent 7 (.palette 3 3 [175, 207, 286, 726] [304808550149, 220923698447, 53153995043]) .size) (.composite (.prime (.palette 3 3 [174, 203, 273, 589] [3249829321, 3081199963, 2743941247]) (.prime (.exponent 7 (.palette 3 3 [173, 200, 251, 481] [184090452783, 185515518349, 188365649481]) .size) (.composite (.prime (.palette 3 3 [171, 190, 229, 383] [2841226419, 1855391257, 3217864933]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [166, 181, 208, 311] [349012861, 1047038583, 2443090027]) (.composite (.prime (.palette 3 3 [165, 176, 198, 265] [262001537, 786004611, 1834010759]) (.composite (.composite (.prime (.palette 3 3 [163, 173, 186, 230] [2075788331, 2893220993, 1193942317]) (.prime (.palette 3 3 [163, 168, 177, 200] [2045920873, 2803618619, 984870111]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [160, 163, 167, 171] [2557538103, 1004326309, 1232046721]) .size)))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [182, 231, 356, 1259] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [178, 219, 323, 1015] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [175, 210, 300, 844] [2828391637, 1276214911, 1776341459]) (.composite (.prime (.palette 3 3 [173, 206, 286, 751] [2823439889, 1261359667, 1741679223]) (.prime (.exponent 7 (.palette 3 3 [172, 202, 275, 671] [68839084163, 206517252489, 107007669141]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [170, 198, 263, 544] []) .size) (.prime (.exponent 7 (.palette 3 3 [170, 194, 241, 444] [346397628521, 246207285563, 45826599647]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [168, 185, 220, 354] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [163, 176, 200, 287] [31637707, 94913121, 221463949]) (.composite (.prime (.exponent 7 (.palette 3 3 [162, 171, 191, 245] [40209051957]) .size) (.composite (.composite (.prime (.palette 3 3 [160, 168, 179, 212] [1186971597, 3560914791, 1099841179]) (.prime (.palette 3 3 [160, 163, 170, 185] [3529660351, 3380021053, 3080742457]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [154, 176, 215, 315, 966] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [151, 169, 202, 283, 749] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [149, 164, 192, 258, 612] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [162, 186, 243, 525] [1481001531]) (.composite (.prime (.exponent 7 (.palette 3 3 [160, 182, 232, 426] []) .size) (.prime (.exponent 7 (.palette 3 3 [159, 179, 213, 348] [116910661777]) .size) (.composite (.prime (.palette 3 3 [158, 170, 194, 276] [306075661]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [153, 162, 176, 225] [1478558659]) (.composite (.prime (.palette 3 3 [152, 158, 169, 191] [135386303]) (.composite (.composite (.prime (.palette 3 3 [151, 155, 158, 166] [710909589]) .size)))))))))))))))))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [159, 181, 230, 417] [1207935111, 3623805333, 3769721777]) (.prime (.palette 3 3 [159, 178, 211, 341] [1142781953, 3428345859, 3313649671]) (.composite (.prime (.palette 3 3 [157, 169, 192, 271] [3465975229, 1026277687, 832706603]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [153, 161, 175, 220] [3674239251, 1651069753, 2290554757]) (.composite (.prime (.palette 3 3 [152, 157, 167, 188] [2703577167, 3424907501, 181744169]) (.composite (.composite (.prime (.palette 3 3 [150, 154, 156, 163] [4637358021, 4540426063, 4346562147]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [146, 157, 176, 207, 328] []) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [155, 166, 187, 256] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [151, 158, 170, 208] [1424213017, 4272639051, 57171119]) (.composite (.prime (.palette 3 3 [149, 154, 162, 177] [3121056589, 4407009767, 2022756123]) .size))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [144, 149, 156, 167, 201] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [141, 144, 146, 150, 152] [1057586853, 3172760559, 1635939971]) .size) .size)))))))))))))))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4238 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],61,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 5 (.palette 3 3 [131, 149, 180, 244, 430, 2230] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [145, 172, 224, 368, 1528] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [168, 212, 329, 1118] [403856338597, 387126135791, 353665730179]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [166, 204, 297, 875] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [163, 194, 269, 705] []) .size) (.composite (.composite (.composite (.prime (.palette 4 3 [159, 186, 250, 586] [3014629579, 3891120737]) (.composite (.prime (.palette 3 3 [158, 182, 238, 521] [3456430863, 63756589, 3583944041]) (.prime (.exponent 7 (.palette 3 3 [157, 179, 229, 466] [134459725021, 403379175063, 405330203147]) .size) (.composite (.prime (.palette 3 3 [155, 175, 219, 378] [1384500609, 4153501827, 4538736263]) (.prime (.exponent 7 (.palette 3 3 [155, 172, 201, 309] [536159687607, 474870102821, 352290933249]) .size) (.composite (.prime (.palette 3 3 [153, 164, 183, 245] [900589851, 2701769553, 1151360957]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [149, 156, 166, 199] [4168869269, 2201071807, 3418244883]) (.composite (.prime (.exponent 7 (.palette 3 3 [148, 152, 159, 170] [108689959019]) .size) .size))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [162, 199, 285, 808] [763679007, 2291037021, 5345753049]) (.composite (.composite (.prime (.palette 3 3 [160, 189, 259, 651] [712195029, 2136585087, 4985365203]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [156, 181, 240, 542] [30015006011]) .size) (.composite (.prime (.palette 4 3 [155, 177, 229, 482] [4047129481, 1000268443]) (.prime (.palette 3 3 [154, 174, 220, 431] [3049131627, 3576834881, 4632241389]) (.composite (.prime (.palette 3 3 [152, 171, 210, 349] [4080494183, 1100362549, 710659281]) (.prime (.palette 3 3 [152, 168, 193, 285] [2779077409, 2766672227, 2741861863]) (.composite (.prime (.palette 3 3 [150, 159, 176, 227] [3518751837, 4985695511, 2349022859]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [146, 152, 160, 184] [4534463603, 2462270809, 3888445221]) (.composite (.prime (.palette 3 3 [145, 148, 153, 157] [5374043951, 4981011853, 4194947657]) .size)))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [140, 158, 186, 252, 620] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [139, 152, 174, 226, 481] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [136, 147, 166, 206, 392] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [145, 160, 195, 337] [2255833699]) (.composite (.prime (.palette 3 3 [143, 157, 186, 273] [910318271]) (.prime (.palette 3 3 [143, 154, 171, 223] [1914458633]) (.composite (.prime (.palette 3 3 [141, 147, 156, 177] [547714469]) .size)))))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [143, 156, 184, 268] [4698109519, 6852600557, 3919854633]) (.prime (.palette 3 3 [142, 153, 169, 219] [27692537, 83077611, 193847759]) (.composite (.prime (.palette 3 3 [141, 146, 154, 174] [2974672341, 1682289023, 6339250387]) .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [134, 141, 151, 166, 210] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [139, 143, 150, 164] [6977350047, 5613010141, 2884330329]) .size)) .size) .size))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [127, 142, 165, 208, 320, 1055] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 4 3 [159, 193, 273, 742] [2669235253, 1945625759]) (.composite (.composite (.prime (.palette 3 3 [156, 183, 248, 598] [1535701191, 4607103573, 4687828337]) (.composite (.composite (.composite (.prime (.palette 3 3 [153, 176, 230, 497] [4033863567, 6039510701, 3988724969]) (.composite (.prime (.palette 3 3 [151, 172, 219, 442] [4834436099, 2379148297, 3530652693]) (.prime (.palette 3 3 [151, 169, 211, 395] [973834233, 2921502699, 754759631]) (.composite (.prime (.palette 3 3 [149, 166, 201, 320] [5129895757, 3265527271, 5598870299]) (.prime (.palette 3 3 [148, 163, 185, 262] [4090307211, 146761633, 4383830477]) (.composite (.prime (.palette 3 3 [147, 155, 169, 208] [1746001823, 5238005469, 97852761]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [143, 147, 153, 169] [3892441937, 5615245811, 2998773559]) .size)))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [138, 154, 180, 242, 569] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [136, 148, 169, 217, 441] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [134, 144, 161, 198, 360] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [142, 156, 187, 309] [2067561121]) (.composite (.prime (.palette 3 3 [140, 153, 178, 251] [2423679509]) (.prime (.palette 3 3 [140, 150, 163, 205] [1433746307]) (.composite (.prime (.palette 3 3 [138, 143, 149, 163] [1588192951]) .size)))))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [140, 152, 176, 246] [968280901, 2904842703, 6777966307]) (.prime (.palette 3 3 [139, 149, 162, 201] [2613415123, 7840245369, 2532497861]) (.composite (.prime (.palette 3 3 [138, 142, 148, 159] [568164039, 1704492117, 3977148273]) .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [131, 138, 147, 159, 193] []) .size) (.prime (.exponent 6 (.palette 3 3 [131, 136, 139, 143, 151] [5632829669, 227769007, 6088367683]) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [136, 151, 176, 232, 526] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [134, 145, 165, 208, 408] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [132, 141, 157, 190, 333] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [139, 152, 179, 285] [28704327]) (.composite (.prime (.palette 3 3 [138, 149, 171, 231] [1667562483]) (.prime (.palette 3 3 [137, 146, 157, 189] [1918048309]) (.composite (.prime (.palette 3 3 [136, 139, 143, 150] [494485537]) .size)))))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [137, 148, 169, 227] [910917187, 2732751561, 6376420309]) (.prime (.palette 3 3 [136, 145, 156, 185] [503392101, 1510176303, 3523744707]) (.composite (.prime (.palette 3 3 [135, 138, 142, 147] [5537064593, 8091513779, 4680732151]) .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [129, 135, 143, 153, 178] []) .size) (.prime (.exponent 6 (.palette 3 3 [129, 133, 135, 138, 139] [8595626403, 7764479209, 6102184821]) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [124, 133, 144, 162, 203, 388] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [123, 129, 137, 151, 179, 295] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [121, 125, 132, 142, 162, 232] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [129, 136, 150, 177] [638119419]) (.prime (.palette 3 3 [128, 134, 137, 145] [1955168237]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 127, 132, 135, 139] []) .size) .size))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [122, 126, 131, 134, 137] []) .size) .size)) .size) .size)))))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4239 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨47,1,false⟩],49,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [165, 214, 325, 718, 7263] []) (.exponent 6 (.palette 3 3 [74, 79, 86, 98, 137] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [162, 206, 301, 620, 5273] []) (.exponent 6 (.palette 3 3 [71, 74, 77, 80, 89] [53975243357]) .size)) (.prime (.exponent 6 (.palette 3 3 [160, 200, 283, 557, 3938] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime (.exponent 7 (.palette 3 3 [191, 257, 453, 2309] [31492150287]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [187, 246, 410, 1737] [75752018569]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [185, 237, 370, 1359] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [182, 225, 335, 1095] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [178, 215, 312, 911] [16783783]) (.composite (.prime (.exponent 7 (.palette 3 3 [176, 211, 297, 810] []) .size) (.prime (.exponent 7 (.palette 3 3 [175, 207, 286, 724] [17603632417]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [174, 203, 273, 587] []) .size) (.prime (.palette 3 3 [173, 199, 250, 480] [1047278339]) (.composite (.prime (.palette 3 3 [171, 189, 228, 381] [1079222327]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [166, 180, 207, 310] [26207609913]) .size) (.composite (.prime (.palette 3 3 [165, 176, 198, 264] [905418221]) (.composite (.composite (.prime (.palette 3 3 [163, 172, 186, 229] [410361423]) (.prime (.palette 3 3 [163, 168, 177, 200] [172016309]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [160, 163, 166, 170] [197857899]) .size))))))))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [156, 188, 252, 440, 2178] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [183, 239, 393, 1594] [40582254851]) .size) (.composite (.prime (.palette 3 3 [181, 230, 354, 1247] [1129232063]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [178, 218, 321, 1005] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [174, 209, 299, 836] []) .size) (.composite (.prime (.palette 3 3 [172, 205, 284, 744] [1084036329]) (.prime (.palette 3 3 [172, 201, 274, 665] [886421643]) (.composite (.prime (.exponent 7 (.palette 3 3 [170, 197, 261, 539] []) .size) (.prime (.palette 3 3 [169, 194, 240, 440] [14519681]) (.composite (.prime (.palette 3 3 [168, 184, 219, 350] [1065481533]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [163, 175, 199, 284] [203393427]) (.composite (.prime (.palette 3 3 [162, 171, 190, 242] [706212559]) (.composite (.composite (.prime (.palette 3 3 [160, 167, 178, 210] [312443717]) (.prime (.exponent 7 (.palette 3 3 [159, 163, 169, 183] []) .size) .size))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [178, 224, 341, 1152] [1014017881]) (.composite (.composite (.prime (.palette 3 3 [174, 212, 309, 928] [975111507]) (.composite (.composite (.composite (.prime (.palette 3 3 [171, 204, 287, 772] [1300067259]) (.composite (.prime (.palette 3 3 [169, 200, 273, 687] [833301823]) (.prime (.exponent 7 (.palette 3 3 [168, 196, 263, 614] [97581343341]) .size) (.composite (.prime (.palette 3 3 [167, 192, 251, 498] [1080567889]) (.prime (.palette 3 3 [166, 189, 230, 407] [1036691047]) (.composite (.prime (.palette 3 3 [164, 179, 210, 323] [1069589771]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [160, 171, 191, 263] [714307749]) (.composite (.prime (.palette 3 3 [158, 166, 182, 224] [672485833]) (.composite (.composite (.prime (.palette 3 3 [157, 163, 171, 194] [901350979]) (.prime (.palette 3 3 [156, 159, 163, 169] [784655857]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [151, 172, 209, 301, 884] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [149, 166, 196, 270, 685] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [146, 161, 186, 247, 559] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [145, 158, 180, 233, 480] []) .size) (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [156, 176, 220, 382] []) .size) (.prime (.exponent 7 (.palette 3 3 [155, 173, 202, 312] [164049761871]) .size) (.composite (.prime (.palette 3 3 [154, 164, 184, 248] [259173203]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [149, 156, 167, 201] [1102696157]) (.composite (.prime (.palette 3 3 [148, 152, 160, 172] [613775969]) .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [143, 154, 171, 198, 300] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [152, 161, 179, 234] [169450201]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [147, 153, 162, 190] [122388919]) (.composite (.prime (.palette 3 3 [146, 149, 155, 162] [1769558723]) .size))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [142, 146, 151, 159, 184] []) .size) .size))))))))))))))))))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [76, 81, 90, 104, 154] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [75, 79, 83, 90, 112] [20175016129]) .size) (.palette 3 3 [72, 74, 76, 78, 81, 83] [24810537, 74431611, 173673759]))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4240 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨47,1,false⟩],49,6⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],61,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4239,(List.forall_mem_cons.mpr ⟨node4238,(by simp)⟩)⟩) (.composite (.prime (.cut 0) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [134, 158, 200, 289, 584, 4676] []) (.exponent 5 (.palette 4 3 [69, 71, 74, 77, 80, 88] []) .size)) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [153, 189, 262, 497, 3137] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [182, 247, 437, 2305] []) .size) (.prime (.exponent 7 (.palette 3 3 [181, 238, 404, 1839] [44999358771]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [177, 228, 366, 1384] [89425039877]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [175, 219, 330, 1082] []) .size) (.composite (.composite (.prime (.palette 3 3 [172, 208, 299, 872] [1373794947]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [168, 199, 278, 725] []) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [166, 196, 265, 645] []) .size) (.prime (.exponent 7 (.palette 3 3 [166, 192, 255, 577] [7149728061]) .size) (.composite (.prime (.palette 3 3 [164, 188, 243, 468] [765244769]) (.prime (.palette 3 3 [163, 185, 223, 382] [942851287]) (.composite (.prime (.exponent 7 (.palette 3 3 [162, 176, 204, 304] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [157, 167, 185, 247] [842115829]) (.composite (.prime (.palette 3 3 [156, 163, 177, 210] [1358575193]) (.composite (.composite (.prime (.palette 3 3 [154, 160, 166, 182] [109740659]) .size))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [149, 178, 234, 393, 1735] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [173, 222, 351, 1270] [1427040983]) (.composite (.prime (.exponent 7 (.palette 3 3 [171, 213, 316, 993] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [168, 202, 287, 800] []) .size) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [165, 194, 266, 666] []) .size) (.composite (.prime (.palette 3 3 [163, 190, 254, 592] [771081957]) (.prime (.palette 3 3 [162, 186, 244, 529] [726681919]) (.composite (.prime (.palette 3 3 [161, 183, 233, 429] [1110264651]) (.prime (.exponent 7 (.palette 3 3 [160, 180, 214, 350] [9751993373]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [158, 171, 195, 279] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [154, 162, 177, 227] [1174084391]) (.composite (.prime (.palette 3 3 [153, 158, 169, 193] [814306547]) (.composite (.composite (.prime (.palette 3 3 [151, 155, 159, 167] [48538961]) .size)))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [168, 207, 304, 918] []) .size) (.composite (.composite (.prime (.palette 3 3 [165, 197, 276, 739] [1471021031]) (.composite (.composite (.composite (.prime (.palette 3 3 [161, 189, 256, 615] [1535497647]) (.composite (.prime (.palette 3 3 [160, 185, 244, 547] [1474685859]) (.prime (.palette 3 3 [159, 182, 235, 489] [746152153]) (.composite (.prime (.palette 3 3 [157, 178, 224, 397] [1621675437]) (.prime (.palette 3 3 [157, 175, 206, 324] [103831851]) (.composite (.prime (.exponent 7 (.palette 3 3 [155, 166, 188, 258] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [151, 158, 170, 209] [1224384817]) (.composite (.prime (.palette 3 3 [150, 154, 163, 178] [1074437189]) .size)))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [144, 163, 194, 269, 704] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [142, 157, 181, 241, 546] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [140, 152, 173, 220, 446] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [139, 149, 167, 208, 382] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [147, 163, 196, 304] [157375141]) (.prime (.palette 3 3 [147, 160, 180, 248] [975190643]) (.composite (.prime (.palette 3 3 [145, 152, 164, 197] [1845415399]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [141, 145, 149, 160] [719577481]) .size)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [137, 145, 158, 177, 239] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [143, 149, 160, 187] [119712533]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [139, 142, 145, 152] [975706427]) .size))))))))) .size) .size))))))))))))))))))))))))) .size) (.cut 1))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4241 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨43,1,true⟩],63,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [136, 159, 201, 313, 1101] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [155, 190, 279, 806] [4050196849, 5065534547, 11153943]) (.composite (.prime (.palette 3 3 [153, 183, 252, 630] [3428196037, 3199532111, 2742204259]) (.composite (.composite (.prime (.palette 3 3 [150, 174, 228, 508] [3356296439, 2983833317, 2238907073]) (.composite (.composite (.composite (.prime (.palette 3 3 [147, 167, 212, 422] [3371655743, 3029911229, 2346422201]) (.composite (.prime (.palette 3 3 [145, 163, 202, 376] [5412745971, 2068125913, 2463941797]) (.prime (.palette 3 3 [145, 160, 194, 336] [561344457, 1684033371, 3929411199]) (.composite (.prime (.palette 3 3 [143, 157, 186, 272] [2990332253, 1885940759, 6762213771]) (.prime (.palette 4 3 [143, 154, 170, 222] [4105473019, 5231363057]) (.composite (.prime (.palette 3 3 [141, 147, 155, 177] [574367567, 1723102701, 4020572969]) .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [150, 178, 242, 582] []) .size) (.composite (.composite (.prime (.palette 3 3 [147, 169, 219, 469] [4739943393, 6560310179, 2541523751]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [144, 162, 204, 390] [71741378287]) .size) (.composite (.prime (.palette 3 3 [142, 159, 194, 347] [5314334277, 623962831, 6562259939]) (.prime (.palette 3 3 [142, 156, 187, 310] [1939115359, 5817346077, 5914287513]) (.composite (.prime (.palette 3 3 [140, 153, 178, 252] [6018514411, 2736503233, 3832000877]) (.prime (.palette 3 3 [140, 150, 164, 205] [708041853, 2124125559, 4956292971]) (.composite (.prime (.palette 3 3 [139, 143, 149, 163] [4139929929, 4760269787, 6000949503]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [132, 145, 166, 214, 447] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [130, 140, 156, 192, 346] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [128, 135, 148, 175, 283] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [133, 144, 165, 243] [710961783]) (.composite (.prime (.palette 3 3 [132, 141, 158, 197] [2631476707]) (.prime (.palette 3 3 [131, 138, 145, 161] [313445061]) .size)))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [131, 140, 156, 193] [5218492723, 5698102169, 6657321061]) (.prime (.palette 3 3 [131, 137, 143, 157] [4209219829, 2670283487, 9549786803]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [125, 130, 136, 141, 152] []) .size) .size)))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [121, 133, 152, 187, 271, 761] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [146, 173, 232, 535] [4479569601, 5103348803, 6350907207]) (.composite (.composite (.prime (.palette 3 3 [144, 164, 210, 431] [2023494347, 6070483041, 5829100429]) (.composite (.composite (.composite (.prime (.palette 3 3 [141, 158, 195, 358] [4864212339, 6257277017, 708046373]) (.composite (.prime (.palette 3 3 [139, 154, 186, 319] [4754098583, 5926935749, 8272610081]) (.prime (.palette 4 3 [139, 152, 179, 285] [3609750261, 2493890783]) (.composite (.prime (.palette 3 3 [137, 149, 171, 231] [3786408569, 3023865707, 1498779983]) (.prime (.palette 3 3 [137, 146, 157, 188] [4711058687, 5797816061, 7971330809]) (.composite (.prime (.palette 3 3 [136, 139, 143, 150] [4765588291, 5961404873, 17678037]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [129, 142, 162, 205, 410] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [128, 137, 151, 184, 318] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [125, 132, 144, 168, 259] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [130, 140, 158, 223] [2239516157]) (.composite (.prime (.palette 3 3 [129, 137, 151, 180] [3215243553]) (.prime (.palette 3 3 [129, 134, 139, 147] [2733744919]) .size)))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [129, 136, 150, 177] [9014038417, 5370179251, 8918428919]) (.palette 3 3 [124, 128, 134, 137, 144] [100958619, 302875857, 706710333]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 127, 132, 135, 139] []) .size) .size))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [127, 139, 158, 197, 379] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [126, 134, 148, 177, 294] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [123, 130, 140, 161, 240] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [128, 136, 152, 206] [2190621259]) (.composite (.prime (.palette 3 3 [127, 133, 145, 167] [3218285511]) .size))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [126, 133, 144, 163] [3083825879, 9251477637, 9872221153]) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [117, 124, 132, 145, 173, 279] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [116, 120, 126, 135, 152, 213] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [114, 117, 121, 127, 137, 167] []) .size) .size)))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4242 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨43,1,true⟩,⟨59,1,false⟩],61,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [174, 235, 422, 2261] [1397475051]) (.composite (.prime (.palette 3 3 [171, 228, 389, 1825] [1171201527]) (.prime (.exponent 7 (.palette 3 3 [170, 220, 360, 1456] [16493643129]) .size) (.composite (.composite (.prime (.palette 3 3 [167, 211, 326, 1096] [1627205423]) (.composite (.prime (.exponent 7 (.palette 3 3 [165, 203, 294, 857] []) .size) (.composite (.composite (.prime (.palette 3 3 [162, 192, 266, 690] [1444373353]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [159, 185, 247, 574] []) .size) (.composite (.prime (.palette 3 3 [157, 181, 236, 511] [1687636717]) (.prime (.palette 3 3 [156, 177, 227, 457] [1349754839]) (.composite (.prime (.palette 3 3 [155, 174, 216, 370] [630299331]) (.prime (.palette 3 3 [154, 171, 199, 302] [1499703013]) (.composite (.prime (.palette 3 3 [153, 162, 181, 240] [40609809]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [148, 155, 164, 195] [1204662271]) (.composite (.prime (.palette 3 3 [147, 151, 157, 166] [301582507]) .size))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [167, 221, 371, 1662] []) .size) (.prime (.exponent 7 (.palette 3 3 [166, 213, 343, 1326] [127108531207]) .size) (.composite (.composite (.prime (.palette 3 3 [163, 205, 311, 997] [840950609]) (.composite (.prime (.palette 3 3 [161, 197, 280, 780] [1677114917]) (.composite (.composite (.prime (.palette 3 3 [158, 187, 254, 629] [832523799]) (.composite (.composite (.composite (.prime (.palette 3 3 [155, 179, 236, 523] [1415316063]) (.composite (.prime (.palette 3 3 [153, 175, 225, 465] [88997011]) (.prime (.exponent 7 (.palette 3 3 [153, 172, 216, 416] [109570068137]) .size) (.composite (.prime (.palette 3 3 [151, 169, 207, 337] [191382973]) (.prime (.palette 3 3 [150, 166, 190, 275] [1610855579]) (.composite (.prime (.palette 3 3 [149, 157, 173, 219] [1181025647]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [145, 150, 157, 178] [1849956993]) (.palette 3 3 [141, 144, 146, 150, 151] [1329178111]))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [139, 164, 209, 333, 1251] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [160, 199, 298, 915] [786490011]) (.composite (.prime (.palette 3 3 [158, 191, 268, 716] [1853273143]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [155, 181, 243, 577] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [152, 174, 226, 480] [855372277]) (.composite (.prime (.palette 3 3 [150, 170, 215, 427] [1296033969]) (.prime (.palette 3 3 [149, 167, 207, 381] [1149479523]) (.composite (.prime (.palette 3 3 [148, 164, 198, 309] [1223359167]) (.prime (.palette 3 3 [147, 161, 182, 253] [875909641]) (.composite (.prime (.palette 3 3 [146, 153, 166, 201] [494523813]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [142, 146, 150, 163] [1079928747]) .size))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [155, 186, 258, 662] [693767841]) (.composite (.composite (.prime (.palette 3 3 [152, 177, 234, 533] [2241675627]) (.composite (.composite (.composite (.prime (.palette 3 3 [149, 169, 217, 443] [1197479699]) (.composite (.prime (.palette 3 3 [147, 166, 207, 394] [815480503]) (.prime (.palette 3 3 [146, 163, 199, 352] [99746901]) (.composite (.prime (.exponent 7 (.palette 3 3 [145, 160, 190, 286] []) .size) (.prime (.palette 3 3 [144, 157, 175, 233] [2099041567]) (.composite (.prime (.palette 3 3 [143, 149, 159, 186] [1526332131]) (.palette 3 3 [136, 139, 142, 144, 151] [1262730803])))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [135, 150, 174, 228, 507] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [133, 144, 163, 205, 393] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [131, 140, 155, 187, 321] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [130, 138, 150, 176, 276] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [136, 146, 166, 219] [2509616497]) (.prime (.palette 3 3 [135, 143, 153, 179] [2436700231]) (.palette 3 3 [129, 134, 136, 139, 142] [2022725179])))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [128, 134, 142, 150, 172] []) .size) .size)))))))))))))))))))))))) .size) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4243 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩],49,6⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [155, 197, 292, 609, 5236] []) (.exponent 6 (.palette 3 3 [70, 73, 77, 83, 98] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [151, 190, 270, 526, 3801] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [184, 253, 473, 2839] [54235889447]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [181, 246, 436, 2291] []) .size) (.prime (.exponent 7 (.palette 3 3 [180, 238, 403, 1828] [54791088013]) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [177, 228, 365, 1376] [33692105531]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [175, 219, 329, 1076] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [171, 208, 298, 867] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [168, 199, 277, 721] [930776917]) (.composite (.prime (.palette 3 3 [166, 195, 264, 641] [810940049]) (.prime (.palette 3 3 [165, 191, 254, 573] [1025722883]) (.composite (.prime (.palette 3 3 [164, 188, 243, 465] [1170128607]) (.prime (.exponent 7 (.palette 3 3 [163, 184, 223, 380] [116296086761]) .size) (.composite (.prime (.palette 3 3 [162, 175, 203, 302] [860787973]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [157, 167, 184, 245] [1348787787]) (.composite (.prime (.palette 3 3 [156, 163, 176, 209] [1232968679]) (.composite (.composite (.prime (.palette 3 3 [154, 159, 165, 181] [1260531277]) .size)))))))))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [177, 239, 416, 2086] []) .size) (.prime (.palette 3 3 [176, 230, 384, 1664] [1188974579]) (.composite (.composite (.prime (.palette 3 3 [173, 221, 348, 1252] [982325573]) (.composite (.prime (.palette 3 3 [170, 212, 314, 979] [1396401449]) (.composite (.composite (.prime (.palette 3 3 [168, 201, 285, 789] [1216200003]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [164, 193, 265, 656] []) .size) (.composite (.prime (.palette 3 3 [162, 189, 252, 584] [722851567]) (.prime (.palette 3 3 [161, 185, 242, 522] [1303729789]) (.composite (.prime (.palette 3 3 [160, 182, 231, 423] [166910881]) (.prime (.palette 3 3 [159, 179, 212, 346] [1386560663]) (.composite (.prime (.palette 3 3 [158, 170, 194, 275] [700315259]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [153, 162, 176, 223] [912608821]) (.composite (.prime (.palette 3 3 [152, 158, 168, 190] [1504520857]) (.composite (.composite (.prime (.palette 3 3 [150, 155, 158, 165] [107997491]) .size))))))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [146, 174, 226, 373, 1570] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [169, 214, 333, 1149] [33486332567]) .size) (.composite (.prime (.palette 3 3 [167, 206, 301, 899] [881062371]) (.composite (.composite (.prime (.palette 3 3 [164, 196, 273, 724] [1158825537]) (.composite (.composite (.composite (.prime (.palette 3 3 [160, 187, 253, 602] [1011693369]) (.composite (.prime (.palette 3 3 [159, 184, 241, 536] [30803493]) (.prime (.palette 3 3 [158, 180, 232, 479] [1389759231]) (.composite (.prime (.palette 3 3 [157, 177, 222, 388] [932722699]) (.prime (.palette 3 3 [156, 174, 203, 317] [1374435677]) (.composite (.prime (.exponent 7 (.palette 3 3 [154, 165, 186, 252] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [150, 157, 168, 205] [1612809959]) (.composite (.prime (.palette 3 3 [149, 153, 161, 175] [163732403]) .size))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [164, 201, 289, 831] [746277077]) (.composite (.composite (.prime (.palette 3 3 [161, 190, 262, 669] [1586961319]) (.composite (.composite (.composite (.prime (.palette 3 3 [157, 183, 244, 557] [880104303]) (.composite (.prime (.palette 3 3 [156, 179, 232, 495] [1023688291]) (.prime (.palette 3 3 [155, 176, 223, 443] [968815897]) (.composite (.prime (.palette 3 3 [153, 172, 213, 359] [679948013]) (.prime (.palette 3 3 [153, 169, 196, 293] [1494187499]) (.composite (.prime (.exponent 7 (.palette 3 3 [151, 161, 178, 233] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [147, 153, 162, 189] [1097931633]) (.composite (.prime (.palette 3 3 [146, 149, 155, 161] [1174467461]) .size)))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [141, 159, 187, 256, 637] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [139, 153, 175, 230, 494] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [137, 148, 167, 209, 403] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [136, 146, 162, 197, 346] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [144, 158, 187, 275] [2190772709]) (.prime (.palette 3 3 [143, 155, 171, 225] [1613209907]) (.composite (.prime (.palette 3 3 [142, 147, 156, 179] [726755751]) .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [134, 142, 153, 168, 216] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [140, 144, 152, 169] [2055378517]) .size)) .size) .size))))))))))))))))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [71, 75, 80, 88, 111] []) .size) (.composite (.composite (.prime (.palette 3 3 [70, 72, 74, 76, 80] [134104031, 402312093, 938728217]) .size)))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4244 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],63,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [133, 155, 195, 299, 1008] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [151, 185, 267, 737] [715032543]) (.composite (.prime (.palette 3 3 [149, 178, 241, 577] [556410059]) (.composite (.composite (.prime (.palette 3 3 [147, 169, 218, 465] [605743673]) (.composite (.composite (.composite (.prime (.palette 3 3 [144, 162, 203, 386] [1963500401]) (.composite (.prime (.palette 3 3 [142, 158, 193, 344] [1248019197]) (.prime (.palette 3 3 [141, 155, 186, 307] [1348852999]) (.composite (.prime (.palette 3 3 [140, 153, 178, 249] [985409971]) (.prime (.palette 3 3 [139, 150, 163, 203] [2456431733]) (.composite (.prime (.palette 3 3 [138, 142, 149, 162] [1343484769]) .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [146, 173, 232, 533] [2755596333]) (.composite (.composite (.prime (.palette 3 3 [144, 164, 210, 429] [2475939951]) (.composite (.composite (.composite (.prime (.palette 3 3 [141, 157, 195, 357] [1381597687]) (.composite (.prime (.palette 3 3 [139, 154, 186, 318] [1133841739]) (.prime (.palette 3 3 [139, 151, 179, 284] [462828113]) (.composite (.prime (.palette 3 3 [137, 149, 171, 230] [133158277]) (.prime (.exponent 7 (.palette 3 3 [137, 146, 157, 188] [250959233171]) .size) (.composite (.prime (.palette 3 3 [135, 139, 143, 149] [1925428103]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [129, 142, 162, 205, 409] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [127, 137, 151, 184, 317] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [125, 132, 144, 168, 259] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [124, 130, 139, 158, 222] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [128, 136, 149, 176] [2054531261]) (.palette 3 3 [124, 128, 133, 137, 144] [2583004927]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 127, 132, 134, 139] []) .size) .size)))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [119, 131, 149, 181, 259, 696] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [143, 168, 222, 489] [2960030607]) (.composite (.composite (.prime (.palette 3 3 [141, 160, 201, 394] [717080229]) (.composite (.composite (.composite (.prime (.palette 3 3 [138, 153, 187, 328] [1532878973]) (.composite (.prime (.palette 3 3 [136, 150, 178, 291] [601872281]) (.prime (.palette 3 3 [136, 147, 171, 260] [2120419227]) (.composite (.prime (.palette 3 3 [134, 144, 163, 211] [993034583]) (.prime (.palette 3 3 [134, 142, 150, 172] [2031506609]) .size))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [127, 139, 157, 196, 375] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [125, 134, 147, 176, 291] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [123, 130, 140, 161, 237] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [122, 128, 135, 151, 204] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [126, 132, 143, 162] [3928054719]) .size)) .size) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [125, 136, 153, 189, 346] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [123, 131, 143, 169, 269] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 127, 136, 154, 219] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [120, 125, 132, 145, 188] []) .size) (.prime (.exponent 6 (.palette 3 3 [120, 123, 129, 138, 150] [535243571]) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [116, 122, 129, 141, 165, 256] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [114, 118, 123, 131, 145, 195] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [113, 115, 119, 123, 131, 153] []) .size) .size)))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4245 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩],61,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [127, 145, 179, 262, 776] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [142, 169, 234, 568] [5969947287, 7926353861, 1855679009]) (.composite (.prime (.palette 3 3 [140, 163, 211, 444] [8208181731, 4657569193, 7539832117]) (.composite (.composite (.prime (.palette 3 3 [137, 155, 192, 358] [9113083457, 7372274371, 3890656199]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [134, 148, 178, 298] [80761694863]) .size) (.composite (.prime (.palette 3 3 [133, 145, 170, 265] [7437262373, 2344811119, 2143396611]) (.prime (.palette 3 3 [132, 142, 163, 237] [8262120191, 4819384573, 7917401337]) (.composite (.prime (.palette 3 3 [131, 140, 156, 192] [302358539, 907075617, 2116509773]) (.palette 3 3 [126, 131, 137, 143, 157] [2401899673, 7205699019, 6829809711])))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [137, 159, 203, 410] [907485397, 2722456191, 6352397779]) (.composite (.composite (.prime (.palette 3 3 [135, 151, 184, 331] [5818344359, 6662073077, 8349530513]) (.composite (.composite (.composite (.prime (.palette 3 3 [132, 144, 171, 275] [1777916783, 5333750349, 1652457481]) (.composite (.prime (.palette 3 3 [130, 141, 163, 245] [5875082851, 6832288553, 8746699957]) (.prime (.palette 3 3 [130, 139, 157, 219] [4922715417, 3975186251, 2080127919]) (.palette 3 3 [124, 129, 136, 150, 177] [10563527951, 10104663853, 9186935657]))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 133, 148, 180, 315] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 128, 139, 161, 244] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [119, 124, 132, 147, 199] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [122, 128, 139, 171] [2497524929]) (.palette 3 3 [118, 121, 125, 132, 138] [372619687])) .size) (.prime (.exponent 6 (.palette 3 3 [117, 120, 125, 131, 136] [4665141943, 13995425829, 4594297601]) .size) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [114, 124, 140, 166, 228, 536] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [134, 154, 195, 377] [828549063, 2485647189, 5799843441]) (.composite (.composite (.prime (.palette 3 3 [132, 146, 176, 303] [904661261, 2713983783, 6332628827]) (.composite (.composite (.composite (.prime (.palette 3 3 [129, 140, 164, 252] [2888501157, 8665503471, 8474228099]) (.composite (.prime (.palette 3 3 [128, 137, 156, 224] [9518919329, 5066197987, 7906035303]) (.prime (.palette 3 3 [127, 135, 150, 201] [2948302643, 8844907929, 8892838501]) (.palette 4 3 [122, 126, 132, 143, 163] [10043172229, 6638956687]))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 130, 144, 172, 289] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [119, 125, 135, 154, 224] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [117, 121, 128, 141, 183] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [119, 124, 133, 157] [1961437291]) .size) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [119, 128, 140, 165, 267] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [117, 123, 131, 148, 207] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [115, 119, 125, 135, 169] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [114, 117, 121, 128, 145] [4459013051]) .size) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [111, 116, 121, 129, 145, 197] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [109, 112, 115, 120, 127, 150] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [112, 122, 136, 161, 217, 488] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [131, 149, 186, 343] [10068012729, 4440198187, 6066489103]) (.composite (.composite (.prime (.palette 3 3 [129, 142, 168, 276] [6783938163, 7469894489, 8841807141]) (.composite (.composite (.composite (.prime (.palette 3 3 [126, 136, 156, 230] [3302765531, 9908296593, 10237438717]) (.composite (.prime (.palette 3 3 [125, 133, 149, 204] [6998275807, 8112907421, 10342170649]) (.prime (.palette 3 3 [124, 131, 143, 183] [2735169869, 8205509607, 6264269083]) (.composite (.prime (.palette 3 3 [123, 128, 137, 148] [2271745201, 6815235603, 3020296407]) .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [118, 127, 139, 164, 263] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [117, 122, 131, 147, 204] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [115, 118, 124, 134, 166] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [114, 117, 120, 127, 143] [3264646259]) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [116, 125, 136, 158, 243] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [115, 120, 127, 142, 188] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [113, 116, 121, 129, 154] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [112, 114, 117, 122, 132] [3503681733]) .size) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [109, 114, 118, 125, 138, 179] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [108, 110, 113, 116, 122, 136] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [104, 110, 118, 129, 146, 180, 324] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [114, 122, 132, 151, 223] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [113, 117, 124, 136, 173] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [111, 114, 118, 124, 141] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [107, 112, 116, 122, 132, 164] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [106, 108, 110, 113, 116, 125] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [106, 110, 114, 118, 127, 152] []) .size) (.composite (.composite (.prime (.exponent 5 .ratio .size) .size))))) .size) .size)))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4246 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩],49,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩],61,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4245,(by simp)⟩) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [108, 120, 138, 165, 219, 380, 1835] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [153, 197, 311, 1171] [1083320383]) (.prime (.palette 3 3 [152, 190, 288, 934] [1645035441]) (.composite (.composite (.prime (.palette 3 3 [149, 182, 261, 703] [1451786167]) (.composite (.prime (.palette 3 3 [148, 175, 235, 550] [764151171]) (.composite (.composite (.prime (.palette 3 3 [145, 166, 213, 443] [2289135137]) (.composite (.composite (.composite (.prime (.palette 3 3 [142, 159, 198, 368] [876396569]) (.composite (.prime (.palette 3 3 [140, 156, 189, 328] [2471317893]) (.prime (.palette 3 3 [140, 153, 182, 293] [1847008031]) (.composite (.prime (.palette 3 3 [138, 150, 173, 237] [1122313899]) (.prime (.palette 3 3 [138, 147, 159, 194] [2215673277]) (.composite (.prime (.palette 3 3 [137, 140, 145, 154] [1182113161]) .size))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [130, 150, 186, 280, 882] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [146, 177, 250, 645] [1655336893]) (.composite (.prime (.palette 3 3 [144, 170, 225, 505] [2283108609]) (.composite (.composite (.prime (.palette 3 3 [142, 161, 204, 406] [50672523]) (.composite (.composite (.composite (.prime (.palette 3 3 [139, 155, 190, 338] [803276851]) (.composite (.prime (.palette 3 3 [137, 152, 181, 301] [2603029847]) (.prime (.palette 3 3 [137, 149, 174, 269] [1839786549]) (.composite (.prime (.palette 3 3 [135, 146, 166, 218] [1030068921]) (.prime (.palette 3 3 [135, 143, 152, 178] [1199739583]) (.palette 3 3 [129, 134, 136, 139, 141] [1573534547]))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [142, 165, 217, 466] [1875646183]) (.composite (.composite (.prime (.palette 3 3 [139, 157, 196, 376] [786177901]) (.composite (.composite (.composite (.prime (.palette 3 3 [136, 151, 182, 312] [2979416837]) (.composite (.prime (.palette 3 3 [135, 148, 174, 278] [2421404289]) (.prime (.palette 3 3 [134, 145, 167, 248] [1727178963]) (.composite (.prime (.palette 3 3 [133, 142, 160, 201] [2522962927]) (.prime (.palette 3 3 [132, 139, 146, 164] [1981580121]) .size))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [126, 137, 154, 192, 357] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [124, 132, 145, 172, 277] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [122, 128, 138, 157, 226] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 126, 133, 148, 194] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [124, 130, 140, 154] [2218626711]) .size)) .size) .size))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [127, 147, 181, 267, 803] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [143, 171, 238, 587] [2370887619]) (.composite (.prime (.palette 3 3 [141, 165, 215, 459] [2179026047]) (.composite (.composite (.prime (.palette 3 3 [139, 156, 195, 370] [1923569909]) (.composite (.composite (.composite (.prime (.palette 3 3 [136, 150, 181, 308] [3059757133]) (.composite (.prime (.exponent 7 (.palette 3 3 [134, 147, 172, 274] []) .size) (.prime (.palette 3 3 [134, 144, 166, 245] [1161845067]) (.composite (.prime (.palette 3 3 [132, 141, 158, 198] [937823943]) (.prime (.palette 3 3 [132, 139, 145, 162] [2841085889]) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [138, 160, 207, 424] [2065313689]) (.composite (.composite (.prime (.palette 3 3 [136, 152, 187, 342] [2786699283]) (.composite (.composite (.composite (.prime (.palette 3 3 [133, 146, 174, 284] [475086971]) (.composite (.prime (.palette 3 3 [132, 143, 166, 253] [77087487]) (.prime (.palette 3 3 [131, 140, 159, 226] [1360064429]) (.composite (.prime (.palette 3 3 [130, 138, 152, 183] [1569527441]) (.prime (.palette 3 3 [129, 135, 140, 150] [167253543]) .size))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 134, 150, 183, 325] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [122, 129, 140, 164, 252] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [120, 125, 134, 149, 206] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [119, 123, 129, 141, 177] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [121, 126, 133, 140] [41025513]) .size)) .size) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [114, 125, 141, 168, 231, 554] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [135, 156, 198, 389] [2550641331]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [133, 148, 179, 314] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [130, 142, 167, 261] [424816809]) (.composite (.prime (.palette 3 3 [129, 139, 159, 232] [2508713173]) (.prime (.palette 3 3 [128, 136, 153, 207] [841483791]) (.composite (.prime (.palette 3 3 [127, 134, 146, 168] [2190990939]) (.palette 3 3 [123, 126, 131, 134, 137] [3319230473]))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 131, 145, 175, 299] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [120, 126, 136, 157, 232] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [118, 122, 130, 143, 189] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [117, 120, 126, 135, 162] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [119, 129, 142, 168, 276] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [118, 124, 133, 151, 214] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [116, 120, 126, 138, 175] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [115, 118, 122, 130, 150] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [111, 117, 122, 131, 147, 204] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [110, 113, 116, 121, 130, 155] []) .size) .size))))))))))))))) .size) (.cut 0))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4247 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩],49,6⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨43,1,true⟩,⟨59,1,false⟩],61,6⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨43,1,true⟩],63,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4243,(List.forall_mem_cons.mpr ⟨node4242,(List.forall_mem_cons.mpr ⟨node4241,(by simp)⟩)⟩)⟩) (.exponent 4 (.composite (.prime (.cut 0) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [127, 148, 184, 259, 496, 3371] []) .size) (.composite (.composite (.prime (.cut 1) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [166, 219, 365, 1607] []) .size) (.prime (.palette 4 3 [165, 211, 337, 1282] [5107214411, 3449387233]) (.composite (.composite (.prime (.palette 3 3 [162, 202, 305, 965] [1563408557, 4690225671, 5007731899]) (.composite (.prime (.palette 3 3 [160, 194, 276, 755] [2846936241, 2604680723, 2120169687]) (.composite (.composite (.prime (.palette 3 3 [157, 184, 250, 608] [3121894427, 3429555281, 4044876989]) (.composite (.composite (.composite (.prime (.palette 3 3 [154, 177, 232, 506] [4333151299, 1127197897, 651419093]) (.composite (.prime (.palette 3 3 [152, 173, 221, 450] [4631729703, 2022933109, 2741467921]) (.prime (.palette 4 3 [151, 170, 213, 402] [3446779301, 4404209903]) (.composite (.prime (.palette 3 3 [150, 167, 203, 326] [3650794729, 5016256187, 1811051103]) (.prime (.palette 3 3 [149, 164, 186, 266] [5217604367, 3780557101, 906462569]) (.composite (.prime (.exponent 7 (.palette 3 3 [148, 156, 170, 212] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [144, 148, 154, 172] [5553148189, 4787188567, 3255269323]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [138, 163, 207, 328, 1210] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [158, 197, 293, 885] [1162258703, 3486776109, 1675906921]) (.composite (.prime (.palette 3 3 [156, 189, 264, 692] [3830302139, 5031002417, 972498973]) (.composite (.composite (.prime (.palette 3 3 [154, 179, 239, 558] [4297911433, 6433830299, 4245764031]) (.composite (.composite (.composite (.prime (.palette 3 3 [150, 172, 222, 464] [1346163521, 4038490563, 2963240647]) (.composite (.prime (.palette 3 3 [149, 168, 212, 413] [4554781837, 744537511, 6043856859]) (.prime (.palette 3 3 [148, 165, 204, 369] [6222429879, 5747481637, 4797585153]) (.composite (.prime (.palette 3 3 [147, 162, 195, 299] [3393779491, 3721434473, 4376744437]) (.prime (.palette 3 3 [146, 159, 179, 244] [2442530693, 867688079, 4177906851]) (.composite (.prime (.palette 3 3 [145, 151, 163, 194] [1498560049, 4495680147, 4030016343]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [140, 144, 148, 158] [4283556831, 6390766493, 4145281817]) .size))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [153, 184, 254, 640] [3554863293, 3680909879, 3933003051]) (.composite (.composite (.prime (.palette 3 3 [151, 175, 230, 515] [2687463071, 1078709213, 4844881497]) (.composite (.composite (.composite (.prime (.palette 3 3 [147, 167, 214, 429] [2105833127, 6317499381, 773471889]) (.composite (.prime (.palette 3 3 [146, 164, 204, 381] [3543631419, 3647214257, 3854379933]) (.prime (.palette 3 3 [145, 161, 196, 341] [2118768673, 6356306019, 864020711]) (.composite (.prime (.palette 3 3 [144, 158, 187, 276] [2300634517, 6901903551, 2137081619]) (.prime (.palette 3 3 [143, 155, 172, 226] [6679282691, 6070488073, 4852898837]) (.composite (.prime (.palette 3 3 [142, 147, 157, 179] [695217463, 2085652389, 4866522241]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [134, 149, 172, 224, 491] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [132, 143, 161, 201, 380] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [130, 139, 153, 184, 311] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [136, 148, 173, 267] [364955401]) (.composite (.prime (.exponent 7 (.palette 3 3 [135, 145, 165, 216] []) .size) (.prime (.palette 3 3 [135, 143, 152, 176] [862235067]) (.palette 3 3 [129, 133, 136, 138, 140] [1973638303]))))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [135, 144, 164, 212] [5486933581, 7382016743, 2093399067]) (.prime (.palette 3 3 [134, 142, 150, 173] [3970298763, 2832112289, 555739341]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [127, 133, 140, 147, 166] []) .size) .size))))))))))))))))))))))) .size) (.cut 2)))))))))) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [69, 73, 77, 83, 92, 121] []) .size) .size)) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4248 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],61,6⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],45,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4237,(List.forall_mem_cons.mpr ⟨node4240,(by simp)⟩)⟩) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [142, 182, 262, 465, 1380, 32310] []) (.exponent 5 (.palette 3 3 [78, 88, 106, 139, 226, 873] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [140, 177, 247, 413, 1093, 19598] []) (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [84, 97, 119, 170, 478] [76031156651, 72830493953, 66429168557]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [82, 92, 107, 143, 306] [9422101957]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 87, 98, 120, 203] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [79, 84, 91, 103, 147] [5591868881]) .size) (.prime (.exponent 6 (.palette 3 3 [78, 81, 85, 93, 110] []) .size) .size)))))))))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 3 3 [79, 88, 101, 130, 255] [11018936059, 33056808177, 77132552413]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [168, 219, 335, 750, 7938] []) (.exponent 6 (.palette 3 3 [76, 81, 89, 103, 149] [3088850213]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.exponent 7 (.palette 3 3 [185, 222, 318, 899] [49379767909]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [183, 218, 304, 729] []) .size) (.prime (.exponent 7 (.palette 3 3 [182, 214, 279, 595] [20537402703]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [181, 204, 254, 474] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [176, 194, 231, 385] [157633501]) (.composite (.prime (.exponent 7 (.palette 3 3 [174, 189, 221, 328] []) .size) (.composite (.composite (.prime (.palette 3 3 [172, 185, 207, 284] [277677771]) (.prime (.palette 3 3 [172, 180, 197, 248] [539480393]) (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [169, 175, 185, 212] [188788823]) (.prime (.palette 3 3 [168, 172, 177, 189] [96773077]) .size)))))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 3 3 [72, 76, 79, 84, 97] [82290920851, 87329466553, 97406557957]) .size)) (.cut 0))))))))) (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [81, 90, 104, 136, 278] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [79, 85, 95, 114, 184] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [77, 82, 88, 98, 134] []) .size) (.prime (.palette 3 3 [77, 80, 83, 88, 100] [317638191]) .size))))))))) .size)) (.cut 1))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [80, 91, 111, 148, 247, 1042] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [79, 89, 104, 131, 196, 632] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [86, 98, 116, 160, 386] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 92, 106, 134, 256] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [82, 89, 98, 116, 185] []) .size) (.prime (.exponent 6 (.palette 3 3 [82, 86, 92, 104, 138] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 83, 87, 92, 102] [29009243909]) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [77, 83, 90, 103, 128, 234] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [75, 79, 85, 92, 104, 150] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [74, 77, 80, 83, 89, 101] []) .size) .size)))))))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4249 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],69,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [150, 183, 262, 712] [2057189821]) (.composite (.prime (.palette 3 3 [148, 176, 237, 556] [833276673]) (.composite (.composite (.prime (.palette 3 3 [145, 167, 215, 448] [1856014731]) (.composite (.composite (.composite (.prime (.palette 3 3 [142, 160, 199, 373] [658013747]) (.composite (.prime (.palette 3 3 [141, 157, 190, 332] [1820361559]) (.prime (.palette 3 3 [140, 154, 183, 296] [1914496053]) (.composite (.prime (.palette 3 3 [139, 151, 174, 240] [2291633337]) (.prime (.palette 3 3 [138, 148, 160, 196] [1539932351]) (.composite (.prime (.palette 3 3 [137, 141, 146, 156] [2429603843]) .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [145, 171, 227, 514] [1917035751]) (.composite (.composite (.prime (.palette 3 3 [143, 162, 206, 414] [524204397]) (.composite (.composite (.composite (.prime (.palette 3 3 [139, 156, 192, 344] [1729533189]) (.composite (.prime (.palette 3 3 [138, 152, 182, 306] [576124033]) (.prime (.palette 3 3 [137, 150, 176, 274] [1824755411]) (.composite (.prime (.palette 3 3 [136, 147, 168, 222] [2295527919]) (.prime (.palette 3 3 [135, 144, 154, 181] [2359227737]) (.palette 3 3 [130, 134, 137, 140, 144] [516847333])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [128, 141, 160, 201, 394] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [127, 135, 149, 181, 306] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [124, 131, 142, 165, 250] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 129, 138, 155, 214] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [127, 134, 147, 170] [2813295767]) (.palette 3 3 [123, 127, 132, 135, 139] [1129911069]))) .size) .size)))))))))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [144, 169, 224, 500] [21455495553, 11020182659, 16822708871, 6387395977, 23794974613]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [142, 161, 203, 403] [107854219619]) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [139, 154, 189, 335] [22758521267, 14929259801, 25943888869, 18114627403, 24485362607]) (.composite (.prime (.palette 3 3 [137, 151, 180, 298] [8652662999, 25957988997, 7222336993, 24527662991, 21667010979]) (.prime (.palette 3 3 [136, 148, 173, 266] [11074276533, 6549677599, 24173631731, 19649032797, 19174591193]) (.composite (.prime (.palette 3 3 [135, 145, 165, 216] [20880838457, 9296211371, 12800109199, 1215482113, 11727175597]) (.prime (.palette 3 3 [135, 143, 152, 176] [13156469311, 12796255933, 12075829177, 11715615799, 9554335531]) (.composite (.prime (.palette 3 3 [133, 136, 138, 140] [1360565123, 4081695369, 9523955861, 12245086107, 1898715583]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [128, 140, 158, 198, 383] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.palette 3 3 [134, 148, 178, 297] [2630313133]) (.composite (.prime (.palette 3 3 [133, 145, 169, 265] [1766881801]) (.prime (.palette 3 3 [132, 142, 163, 236] [1894425067]) (.composite (.prime (.palette 3 3 [131, 140, 156, 192] [2727251943]) (.prime (.palette 3 3 [131, 137, 143, 156] [321897889]) .size)))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [130, 141, 162, 243] [994323151, 2982969453]) (.prime (.palette 3 3 [130, 138, 156, 217] [4192626717, 3242276951]) (.composite (.prime (.palette 3 3 [128, 136, 149, 176] [1811052993, 765357379]) (.palette 3 3 [124, 128, 133, 137, 143] [2402804651, 2540612353])))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [128, 136, 153, 208] [3776153021, 11328459063, 3760891947]) (.composite (.prime (.palette 3 3 [127, 134, 146, 169] [3105264609, 9315793827, 10400762663]) (.palette 3 3 [123, 126, 132, 134, 138] [3516714763, 10550144289, 1944824141])))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [126, 133, 145, 165] [2368069201, 7104207603, 16576484407, 21312622809, 15054355621]) .size)) .size) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [126, 137, 154, 191, 354] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.palette 3 3 [132, 144, 171, 275] [2278834971]) (.composite (.prime (.palette 3 3 [130, 141, 163, 244] [654003487]) (.prime (.palette 3 3 [130, 139, 157, 218] [2775996429]) (.composite (.prime (.palette 3 3 [129, 136, 150, 177] [3345955441]) (.palette 3 3 [124, 128, 134, 137, 144] [1173712187])))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [128, 137, 156, 224] [2306529737, 1873317211]) (.prime (.palette 3 3 [127, 135, 150, 200] [1232891179, 3698673537]) (.composite (.prime (.palette 3 3 [126, 132, 143, 162] [3026097191, 4032019573]) .size))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [126, 133, 147, 192] [123046027, 369138081, 861322189]) (.composite (.prime (.palette 3 3 [125, 130, 140, 156] [11801003783, 10892547349, 9075634481]) .size))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [124, 130, 139, 153] [26305380887, 3942958661, 34191298209, 11828875983, 27600710627]) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [116, 123, 130, 142, 167, 261] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [119, 124, 132, 147, 199] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [118, 122, 128, 139, 171] []) .size) (.prime (.exponent 6 (.palette 3 3 [117, 120, 125, 131, 136] [511781891]) .size) .size))))))) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [116, 119, 124, 133, 157] []) .size) .size)) .size) .size))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4250 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],49,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],69,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4249,(by simp)⟩) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [125, 146, 181, 253, 479, 3153] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [142, 171, 230, 408, 2115] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [165, 216, 359, 1555] [4371462473, 859155419, 6089773311]) (.prime (.palette 3 3 [164, 209, 332, 1240] [3496236871, 4361094613, 6090810097]) (.composite (.composite (.prime (.palette 4 3 [160, 200, 300, 933] [2687746577, 1935623731]) (.composite (.prime (.palette 3 3 [158, 192, 271, 730] [3813270501, 5312195503, 2182429507]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [156, 182, 246, 588] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [152, 175, 228, 489] [4715841439, 1892292317, 2372810073]) (.composite (.prime (.palette 3 3 [151, 171, 217, 435] [5681795283, 4790153849, 3006870981]) (.prime (.palette 3 3 [150, 168, 209, 389] [5571469161, 4459175483, 2234588127]) (.composite (.prime (.palette 3 3 [149, 165, 200, 315] [4675980669, 1772710007, 2093784683]) (.prime (.palette 3 3 [148, 162, 183, 257] [3409632987, 4101282961, 5484582909]) (.composite (.prime (.palette 3 3 [147, 154, 167, 205] [631830191, 1895490573, 4422811337]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [142, 147, 152, 166] [465681729, 1397045187, 3259772103]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [137, 161, 205, 322, 1170] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 3 [157, 194, 288, 856] [3861720283, 4916872849]) (.composite (.prime (.palette 3 3 [155, 187, 260, 670] [6166178679, 5161960037, 3153522753]) (.composite (.composite (.prime (.palette 3 3 [152, 177, 235, 540] [4926310813, 1442356439, 1142735691]) (.composite (.composite (.composite (.prime (.palette 3 3 [149, 170, 219, 449] [3488838581, 3798227743, 4417006067]) (.composite (.prime (.palette 3 3 [148, 167, 208, 399] [511692657, 1535077971, 3581848599]) (.prime (.palette 3 3 [147, 163, 200, 357] [1084422819, 3253268457, 922671733]) (.composite (.prime (.palette 3 3 [145, 160, 191, 289] [919242751, 2757728253, 6434699257]) (.prime (.palette 3 3 [145, 157, 176, 236] [2554153673, 994173019, 4542499711]) (.composite (.prime (.palette 3 3 [143, 150, 160, 188] [1283513189, 3850539567, 2316304323]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [139, 142, 145, 153] [4974976491, 1588353473, 1483395437]) .size))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [152, 182, 250, 619] [6829394273, 6070262819, 4551999911]) (.composite (.composite (.prime (.palette 3 3 [149, 173, 226, 499] [699017131, 2097051393, 4893119917]) (.composite (.composite (.composite (.prime (.palette 3 3 [146, 166, 210, 415] [4505963347, 6308930041, 2705903429]) (.composite (.prime (.palette 3 3 [145, 162, 200, 369] [6397408759, 4774306277, 1528101313]) (.prime (.palette 3 3 [144, 159, 193, 330] [6833106453, 6081399359, 4577985171]) (.composite (.prime (.palette 3 3 [143, 156, 184, 267] [6712410137, 5719310411, 3733110959]) (.prime (.palette 3 3 [142, 153, 169, 218] [5068089951, 786349853, 6640789657]) (.composite (.prime (.palette 3 3 [141, 146, 154, 174] [4952484643, 439533929, 5831552501]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [133, 147, 170, 221, 475] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [131, 142, 159, 198, 368] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [129, 137, 151, 181, 300] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [135, 147, 170, 258] [1896351261]) (.composite (.prime (.palette 3 3 [134, 144, 163, 209] [3056709569]) (.prime (.palette 3 3 [133, 141, 149, 171] [1173581687]) .size)))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [133, 143, 161, 205] [6709128241, 1384088723, 105657687]) (.prime (.palette 3 3 [133, 140, 148, 167] [8821463943, 7721095829, 5520359601]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [127, 131, 139, 145, 161] []) .size) .size)))))))))))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [122, 138, 163, 214, 353, 1504] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [156, 196, 302, 1030] [2087788977]) (.composite (.composite (.prime (.palette 3 3 [153, 188, 274, 775] [1712041399]) (.composite (.prime (.palette 3 3 [151, 181, 247, 606] [1186573187]) (.composite (.composite (.prime (.palette 3 3 [149, 171, 224, 488] [1106579489]) (.composite (.composite (.composite (.prime (.palette 3 3 [145, 164, 208, 406] [1520685593]) (.composite (.prime (.palette 3 3 [144, 161, 198, 361] [1460460421]) (.prime (.palette 3 3 [143, 158, 191, 323] [1979423007]) (.composite (.prime (.palette 3 3 [142, 155, 182, 262] [851705003]) (.prime (.palette 3 3 [141, 152, 167, 214] [94017469]) (.composite (.prime (.palette 3 3 [140, 145, 152, 170] [90689417]) .size))))))))))))))))))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [152, 186, 270, 754] [3807490097, 11422470291, 3980251479, 11595231673, 11940754437]) (.composite (.prime (.palette 3 3 [150, 179, 244, 590] [17555094661, 7320925583, 9524766627, 21962776749, 5902120681]) (.composite (.composite (.prime (.palette 3 3 [148, 170, 221, 475] [4398656567, 13195969701, 8118416769, 16915729903, 1683071107]) (.composite (.composite (.composite (.prime (.palette 3 3 [144, 163, 205, 395] [8243089279, 2057088637, 12357266553, 6171265911, 14399620459]) (.composite (.prime (.palette 3 3 [143, 160, 195, 352] [8590061363, 3098004889, 14786071141, 9294014667, 21686034223]) (.prime (.palette 3 3 [142, 157, 188, 314] [7762909321, 616548763, 8996006847, 1849646289, 4315841341]) (.composite (.prime (.palette 3 3 [141, 154, 180, 255] [12558055709, 15001987927, 19889852363, 22333784581, 14325198689]) (.prime (.palette 3 3 [140, 151, 165, 208] [4007566907, 12022700721, 5380789149, 13395922963, 16142367447]) (.composite (.prime (.palette 3 3 [139, 143, 150, 165] [9884868751, 6982427053, 1177543657, 20947281159, 3532630971]) .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [147, 174, 234, 545] [13359656707, 15568506121, 19986204949, 22195054363, 10937686847]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [145, 165, 212, 439] [174646504361]) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [142, 159, 197, 365] [8904606873, 2203356619, 13311320111, 6610069857, 15423496333]) (.composite (.prime (.palette 3 3 [140, 155, 188, 325] [23597976581, 21773001743, 18123052067, 16298077229, 5348228201]) (.prime (.palette 3 3 [139, 152, 181, 290] [14572999327, 19208533981, 3969139289, 8604673943, 11907417867]) (.composite (.prime (.palette 3 3 [138, 150, 173, 235] [3491005483, 10473016449, 24437038381, 6908585347, 24290187143]) (.prime (.palette 3 3 [137, 147, 158, 192] [12871349309, 14103583927, 16568053163, 17800287781, 683231489]) (.palette 3 3 [131, 136, 140, 144, 153] [5880626681, 17641880043, 16653922767, 3904712129, 940840301])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [130, 143, 163, 207, 418] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.palette 3 3 [137, 152, 186, 324] [1839662727]) (.composite (.prime (.palette 3 3 [136, 149, 177, 288] [765758619]) (.prime (.palette 3 3 [135, 147, 170, 258] [1613515073]) (.composite (.prime (.palette 3 3 [134, 144, 163, 209] [1209592117]) (.prime (.palette 3 3 [133, 141, 149, 170] [653339491]) .size)))))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [133, 145, 169, 264] [1171865069, 3515595207]) (.prime (.palette 3 3 [132, 142, 163, 236] [1065822423, 3197467269]) (.composite (.prime (.palette 3 3 [131, 140, 156, 192] [344496067, 1033488201]) (.prime (.palette 3 3 [131, 137, 143, 156] [3683066341, 2470536623]) .size)))))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [131, 140, 160, 227] [8769474999, 5474530597, 9301588993]) (.composite (.prime (.palette 3 3 [130, 138, 153, 184] [8052225571, 3322782313, 4280842997]) (.prime (.palette 3 3 [129, 135, 140, 150] [4655155333, 3548518799, 1335245731]) .size)))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [129, 137, 151, 180] [27687759219, 19336071257, 2632695333, 26144610571, 7898085999]) (.prime (.palette 3 3 [129, 134, 139, 147] [1162656437, 3487969311, 8138595059, 10463907933, 24415785177]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 127, 133, 136, 142] []) .size) .size)))))))))))))))))))) .size) (.cut 0))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4251 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨47,1,true⟩],61,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 5 (.palette 3 3 [120, 136, 160, 208, 337, 1376] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [132, 153, 190, 289, 943] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [149, 181, 258, 690] [7819144479, 6968575837, 5267438553]) (.composite (.prime (.palette 4 3 [147, 174, 233, 539] [5952361227, 1368226081]) (.composite (.composite (.prime (.palette 4 3 [144, 165, 211, 435] [1197278969, 3591836907]) (.composite (.composite (.composite (.prime (.palette 3 3 [141, 158, 196, 361] [8153045553, 7970279059, 7604746071]) (.composite (.prime (.palette 3 3 [140, 155, 187, 322] [6605732541, 3328340023, 5017983787]) (.prime (.palette 3 3 [139, 152, 180, 287] [8238411847, 8226377941, 8202310129]) (.composite (.prime (.palette 4 3 [138, 149, 172, 233] [1227019763, 3681059289]) (.prime (.palette 3 3 [137, 146, 158, 190] [6877277749, 4142975647, 6918800243]) (.palette 4 3 [131, 136, 139, 144, 151] [7624682641, 6385190323]))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [144, 169, 224, 498] [589728749, 1769186247, 4128101243]) (.composite (.composite (.prime (.palette 3 3 [141, 161, 203, 402] [5156637103, 6557015309, 444875721]) (.composite (.composite (.composite (.prime (.palette 3 3 [138, 154, 189, 334] [688384311, 2065152933, 4818690177]) (.composite (.prime (.palette 3 3 [137, 151, 180, 297] [2426051467, 7278154401, 8069464269]) (.prime (.palette 3 3 [136, 148, 173, 266] [4109603089, 3415913267, 2028533623]) (.composite (.prime (.palette 3 3 [135, 145, 165, 215] [8870560581, 8785889743, 8616548067]) (.prime (.palette 3 3 [134, 143, 151, 176] [1430295763, 4290887289, 1099174341]) (.palette 3 3 [129, 133, 136, 138, 140] [4383006167, 4236122501, 3942355169])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [128, 140, 158, 198, 382] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [126, 134, 148, 178, 296] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [124, 130, 141, 162, 242] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [128, 136, 153, 208] [1039292793]) (.composite (.prime (.palette 3 3 [127, 134, 146, 168] [2133294797]) (.palette 3 3 [123, 126, 131, 134, 137] [983695279])))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [126, 133, 144, 165] [2142333, 6426999, 14996331]) .size)) .size) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [117, 129, 146, 177, 251, 651] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [141, 164, 215, 457] [7141541071, 2025967213, 1494147497]) (.composite (.composite (.prime (.palette 3 3 [138, 156, 194, 369] [6442126437, 9627051311, 6297573059]) (.composite (.composite (.composite (.prime (.palette 3 3 [135, 150, 181, 306] [4010948669, 2333518007, 8677984683]) (.composite (.prime (.palette 3 3 [134, 147, 172, 273] [8941845593, 7426880779, 4396951151]) (.prime (.palette 3 3 [133, 144, 166, 244] [6508179931, 125883793, 6759947517]) (.composite (.prime (.palette 3 3 [132, 141, 158, 198] [2004430999, 6013292997, 4331688993]) (.prime (.exponent 7 (.palette 3 3 [132, 139, 145, 161] [1008829086577, 892635099731, 660247126039]) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [125, 137, 154, 190, 351] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [124, 131, 144, 170, 272] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [121, 127, 137, 155, 222] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [125, 132, 146, 190] [804305747]) (.composite (.prime (.palette 3 3 [124, 130, 140, 154] [2931658863]) .size))) .size) (.prime (.exponent 6 (.palette 3 3 [120, 124, 129, 138, 151] [2021696149, 6065088447, 1542746643]) .size) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [123, 134, 150, 182, 324] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [122, 129, 140, 164, 251] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [120, 125, 133, 149, 205] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [123, 129, 141, 176] [148085989]) (.palette 3 3 [119, 122, 127, 134, 143] [1883512867])) .size) (.prime (.exponent 6 (.palette 3 3 [118, 121, 126, 133, 140] [2713646963, 8140940889, 5364040741]) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [114, 120, 127, 138, 160, 239] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [113, 117, 121, 128, 141, 182] []) .size) (.composite (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [111, 114, 117, 120, 127, 143] []) .size) .size))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4252 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],61,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 4 (.palette 3 3 [105, 114, 125, 143, 175, 254, 726] []) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [134, 158, 210, 456] [3509873109]) (.composite (.prime (.palette 3 3 [132, 151, 190, 357] [1602439417]) (.composite (.composite (.prime (.palette 3 3 [130, 144, 172, 288] [1216507699]) (.composite (.composite (.composite (.prime (.palette 3 3 [127, 138, 160, 239] [3708497563]) (.composite (.prime (.palette 3 3 [126, 135, 152, 213] [867902111]) (.prime (.palette 3 3 [125, 132, 146, 190] [1091178637]) (.composite (.prime (.palette 3 3 [124, 130, 140, 154] [2552876273]) .size))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [130, 147, 182, 330] [1359452079]) (.composite (.composite (.prime (.palette 3 3 [128, 140, 165, 266] [2269252613]) (.composite (.composite (.composite (.prime (.palette 3 3 [125, 134, 153, 221] [1806441181]) (.composite (.prime (.palette 3 3 [124, 131, 146, 197] [3499828857]) (.prime (.palette 3 3 [123, 129, 141, 176] [2826140219]) (.composite (.prime (.palette 3 3 [122, 127, 134, 142] [2928735351]) .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [117, 126, 138, 161, 253] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [116, 121, 129, 145, 196] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [114, 117, 123, 132, 160] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [113, 116, 119, 124, 137] []) .size) .size))))))))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [129, 146, 180, 321] [29983746937, 7506952811, 3775508559, 22520858433, 11326525677]) (.composite (.composite (.prime (.palette 3 3 [127, 139, 163, 258] [27962370739, 1442824217, 30848019173, 4328472651, 10099769519]) (.composite (.composite (.composite (.prime (.palette 3 3 [124, 133, 151, 215] [29480930843, 5998504529, 255795901, 17995513587, 767387703]) (.composite (.prime (.palette 3 3 [123, 130, 144, 191] [22599408671, 26576082013, 34529428697, 38506102039, 21143998091]) (.palette 3 3 [118, 122, 128, 139, 171] [15322355771, 4744923313, 24812202397, 14234769939, 33214463191])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [117, 125, 136, 159, 246] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.palette 3 3 [120, 128, 143, 191] [4162706757]) (.composite (.prime (.palette 3 3 [119, 125, 136, 170] [3436654529]) (.prime (.palette 3 3 [118, 123, 131, 152] [1518929043]) .size))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [117, 122, 130, 156] [195283032837]) .size) (.palette 3 3 [113, 116, 119, 125, 139] [2688464979, 851519737]))) .size) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [115, 123, 133, 153, 227] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.palette 3 3 [118, 124, 137, 176] [2993339459]) (.composite (.prime (.palette 3 3 [117, 122, 130, 157] [889245223]) (.prime (.palette 3 3 [116, 120, 125, 140] [1791391141]) .size))))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [111, 114, 118, 125, 144] [4189644773, 4770150319]) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [108, 112, 116, 122, 134, 168] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.composite (.composite (.prime (.exponent 6 .ratio .size) .size)))) .size) .size))))))))))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [127, 143, 174, 303] [2912151141]) (.composite (.composite (.prime (.palette 3 3 [125, 136, 158, 244] [4187072727]) (.composite (.composite (.composite (.prime (.palette 3 3 [122, 130, 147, 203] [42010399]) (.composite (.prime (.palette 3 3 [121, 128, 140, 180] [1432824403]) (.prime (.palette 3 3 [120, 125, 135, 161] [2064180201]) .ratio)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [115, 123, 134, 154, 232] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [114, 119, 125, 138, 180] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [112, 115, 119, 126, 147] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [114, 121, 130, 148, 214] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [112, 116, 122, 133, 166] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [110, 113, 116, 121, 136] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [107, 111, 115, 120, 130, 158] []) .size) .ratio)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [113, 120, 129, 146, 208] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.composite (.composite (.prime (.palette 3 3 [115, 121, 131, 162] [1627364161]) (.palette 3 3 [111, 114, 118, 125, 144] [240243617]))))) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [109, 112, 115, 120, 132] [5014165367]) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [106, 110, 114, 119, 128, 154] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [105, 109, 112, 116, 123, 142] []) .size) .size)) .size) .size)))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4253 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],49,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],61,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4252,(by simp)⟩) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [107, 119, 136, 162, 214, 368, 1716] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [116, 130, 151, 192, 301, 1096] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [126, 144, 177, 258, 751] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [140, 168, 230, 549] [8115247107, 3734669321, 5279049749]) (.composite (.prime (.palette 3 3 [139, 161, 208, 430] [1143507391, 3430522173, 8004551737]) (.composite (.composite (.prime (.palette 3 3 [136, 153, 188, 346] [2455927477, 7367782431, 6885956339]) (.composite (.composite (.composite (.prime (.palette 3 3 [133, 147, 175, 288] [3315803149, 9947409447, 2599550043]) (.composite (.prime (.palette 3 3 [132, 144, 167, 256] [2572274153, 7716822459, 7700383071]) (.prime (.palette 3 3 [131, 141, 160, 229] [7925229451, 3164616353, 3948926157]) (.composite (.prime (.palette 3 3 [130, 138, 153, 185] [8977347079, 6320969237, 1008213553]) (.palette 3 3 [125, 129, 136, 141, 151] [2161289453, 6483868359, 4823490171])))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [136, 157, 200, 397] [6701257817, 8962653451, 2344324719]) (.composite (.composite (.prime (.palette 3 3 [134, 149, 181, 320] [8753110099, 3977090297, 5566170693]) (.composite (.composite (.composite (.prime (.palette 3 3 [131, 143, 168, 266] [10443199163, 9047357489, 6255674141]) (.composite (.prime (.palette 3 3 [129, 140, 160, 237] [10581147711, 9461203133, 7221313977]) (.prime (.palette 3 3 [129, 137, 154, 211] [9618525037, 6573335111, 482955259]) (.palette 4 3 [123, 128, 135, 147, 171] [10289518811, 8586316433]))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [122, 132, 146, 177, 304] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [120, 127, 137, 159, 236] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [118, 123, 131, 145, 193] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [121, 126, 136, 165] [988418869]) (.palette 3 3 [117, 120, 124, 130, 134] [2372647507])) .size) (.prime (.exponent 6 (.palette 3 3 [117, 119, 123, 129, 131] [11180213923, 4573729769, 5844217461]) .size) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [113, 124, 138, 164, 224, 518] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [133, 152, 191, 364] [3264192243, 9792576729, 10725185701]) (.composite (.composite (.prime (.palette 3 3 [131, 145, 174, 293] [2090548721, 6271646163, 2509681047]) (.composite (.composite (.composite (.prime (.palette 3 3 [128, 139, 161, 244] [5167907177, 3379561531, 11927030239]) (.composite (.prime (.exponent 7 (.palette 3 3 [127, 136, 154, 217] [145734607807]) .size) (.prime (.palette 3 3 [126, 133, 148, 194] [5102284623, 3182693869, 11467672361]) (.composite (.prime (.palette 3 3 [125, 131, 141, 157] [2418727067, 7256181201, 4806929469]) .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [120, 129, 142, 169, 279] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [118, 124, 133, 152, 217] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [116, 120, 127, 138, 177] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [115, 118, 123, 131, 152] [1750304753]) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [118, 127, 139, 163, 258] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [116, 122, 130, 146, 200] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [114, 118, 124, 133, 163] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [113, 116, 120, 126, 140] [4427329911]) .size) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [110, 115, 120, 128, 142, 190] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [109, 112, 114, 119, 125, 145] []) .size) .size))))))))))))))) .size) (.cut 0))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4254 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],49,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4250,(by simp)⟩) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [153, 194, 285, 589, 4898] []) (.exponent 6 (.palette 3 3 [69, 71, 76, 81, 92] [6140383391]) .size)) (.composite (.composite (.prime (.exponent 6 (.prime (.exponent 7 (.palette 3 3 [187, 264, 509, 3556] []) .size) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [183, 251, 465, 2746] [59314662867]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [180, 244, 428, 2216] []) .size) (.prime (.exponent 7 (.palette 3 3 [179, 235, 396, 1768] [91689070193]) .size) (.composite (.composite (.prime (.palette 3 3 [175, 225, 359, 1330] [1302163191]) (.composite (.prime (.palette 3 3 [173, 216, 324, 1040] [1030956483]) (.composite (.composite (.prime (.palette 3 3 [170, 205, 293, 838] [1285452001]) (.composite (.composite (.composite (.prime (.palette 3 3 [166, 197, 273, 697] [1432120537]) (.composite (.prime (.palette 3 3 [165, 193, 260, 620] [1061349189]) (.prime (.exponent 7 (.palette 3 3 [164, 189, 250, 554] [134553479263]) .size) (.composite (.prime (.exponent 7 (.palette 3 3 [162, 186, 239, 450] []) .size) (.prime (.exponent 7 (.palette 3 3 [162, 182, 219, 367] [86908964221]) .size) (.composite (.prime (.palette 3 3 [160, 173, 200, 292] [1076231753]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [156, 165, 181, 237] [196961607]) (.composite (.prime (.palette 3 3 [154, 161, 173, 202] [697225619]) (.composite (.composite (.prime (.palette 3 3 [153, 158, 162, 175] [56296497]) .size))))))))))))))))))))))))))))))))))))))) .size) (.prime (.exponent 6 (.palette 3 3 [148, 181, 248, 458, 2656] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [174, 233, 402, 1952] []) .size) (.prime (.palette 4 3 [173, 225, 372, 1557] [2146446387, 1537246361]) (.composite (.composite (.prime (.palette 3 3 [170, 216, 337, 1171] [4651652869, 4150773007, 3149013283]) (.composite (.prime (.palette 3 3 [168, 207, 304, 916] [2596574697, 2887631291, 3469744479]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [165, 197, 275, 738] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [161, 189, 256, 614] [3182015083, 4643952449, 2665734381]) (.composite (.prime (.palette 3 3 [160, 185, 244, 546] [3638421551, 1111079053, 958486857]) (.prime (.palette 3 3 [159, 181, 234, 488] [3187027517, 4658989751, 2700821419]) (.composite (.prime (.palette 3 3 [157, 178, 224, 396] [2793002593, 3476914979, 4844739751]) (.prime (.palette 3 3 [157, 175, 205, 323] [2741754839, 3323171717, 4486005473]) (.composite (.prime (.palette 3 3 [155, 166, 187, 257] [2774845627, 3422444081, 4717640989]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [151, 158, 170, 209] [3974324213, 2118787039, 3309805491]) (.composite (.prime (.palette 3 3 [150, 154, 163, 178] [709644121, 2128932363, 65416047]) .size)))))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [144, 171, 221, 361, 1469] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [166, 210, 323, 1075] [4705812951, 3448178053, 932908257]) (.composite (.prime (.palette 3 3 [164, 202, 291, 841] [4221936163, 1996547689, 2880401141]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [161, 191, 264, 677] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [158, 183, 245, 563] [917771257, 2753313771, 1089768399]) (.composite (.prime (.palette 3 3 [156, 180, 233, 501] [4473056229, 2749907887, 4638241603]) (.prime (.palette 3 3 [155, 176, 225, 448] [3971860543, 1246320829, 1129871801]) (.composite (.prime (.palette 3 3 [154, 173, 214, 363] [5069788747, 4540105441, 3480738829]) (.prime (.palette 3 3 [153, 170, 197, 297] [3802167581, 737241943, 5276651467]) (.composite (.prime (.exponent 7 (.palette 3 3 [152, 161, 179, 236] []) .size) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [147, 154, 163, 192] [4145381927, 1766884981, 2344521489]) (.composite (.prime (.palette 3 3 [146, 150, 156, 163] [1779075059, 2594777, 1784264613]) .size))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [161, 196, 280, 777] [1333432981, 4000298943, 3566862867]) (.composite (.composite (.prime (.palette 3 3 [158, 186, 254, 626] [4742719207, 2693821621, 4363194449]) (.composite (.composite (.composite (.prime (.palette 3 3 [155, 179, 236, 521] [1913898159, 5741694477, 1862951113]) (.composite (.prime (.exponent 7 (.palette 3 3 [153, 175, 224, 463] [92592827369]) .size) (.prime (.palette 3 3 [152, 172, 216, 414] [5049940441, 3615485323, 746575087]) (.composite (.prime (.palette 3 3 [151, 168, 206, 336] [4591663789, 2240655367, 3305806523]) (.prime (.palette 3 3 [150, 165, 189, 274] [2496840747, 1723354241, 176381229]) (.composite (.prime (.palette 3 3 [149, 157, 172, 218] [5572743871, 5183895613, 4406199097]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [145, 150, 157, 177] [4958425649, 3340940947, 105971543]) (.palette 3 3 [141, 143, 146, 150, 151] [1098745423, 3296236269, 1924049961]))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [139, 156, 183, 247, 596] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [137, 150, 172, 222, 462] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [135, 145, 163, 202, 377] []) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [143, 158, 191, 324] [1246265217]) (.composite (.prime (.palette 3 3 [142, 155, 182, 262] [1360024693]) (.prime (.palette 3 3 [141, 152, 167, 214] [1694856739]) (.composite (.prime (.palette 3 3 [140, 145, 152, 170] [984141527]) .size)))))) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [141, 154, 180, 257] [1842003877, 5526011631, 5396708739]) (.prime (.palette 3 3 [141, 151, 166, 210] [4972211571, 7419316313, 4816207397]) (.composite (.prime (.palette 3 3 [139, 144, 151, 167] [483587303, 1450761909, 3385111121]) .size))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [132, 139, 149, 162, 202] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [137, 141, 147, 158] [4131553301, 4464803903, 5131305107]) .size)) .size) .size))))))))))))))))))))))))))))))) (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [70, 74, 79, 86, 104] []) .size) .size))) .size)) (.cut 0))) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [72, 75, 81, 89, 113] []) .size) (.composite (.composite (.prime (.palette 3 3 [70, 73, 75, 77, 82] [414721323]) .size)))))) .size) .size)) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4255 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],61,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [147, 186, 286, 992] [6938322751, 1819358653, 1079235257]) (.prime (.palette 3 3 [146, 180, 265, 791] [7268659377, 2810368531, 3391591639]) (.composite (.composite (.prime (.palette 3 3 [143, 172, 240, 595] [4071650999, 2717148197, 8142593]) (.composite (.prime (.palette 3 3 [141, 165, 216, 465] [4333152387, 3501652361, 1838652309]) (.composite (.composite (.prime (.palette 3 3 [139, 157, 196, 375] [1799974689, 5399924067, 3102018023]) (.composite (.composite (.composite (.prime (.palette 3 3 [136, 150, 182, 312] [8407693593, 6227471179, 1867026351]) (.composite (.prime (.palette 3 3 [135, 147, 174, 277] [3843020421, 2031256463, 7905533347]) (.prime (.palette 3 3 [134, 145, 167, 248] [5612632607, 7340093021, 1297209049]) (.composite (.prime (.palette 3 3 [133, 142, 159, 201] [4071346603, 2716235009, 6011821]) (.prime (.palette 3 3 [132, 139, 146, 164] [7917755069, 4757655607, 7935261483]) .size))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [126, 144, 176, 257, 746] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [140, 167, 230, 546] [4785503421, 4020663863, 2490984747]) (.composite (.prime (.palette 3 3 [138, 161, 207, 427] [1566198273, 4698594819, 627541511]) (.composite (.composite (.prime (.palette 3 3 [136, 153, 188, 344] [6802734731, 10072357793, 6275757517]) (.composite (.composite (.composite (.prime (.palette 3 3 [133, 146, 175, 286] [8692452147, 5405663641, 9167933029]) (.composite (.prime (.palette 3 3 [132, 143, 166, 255] [6301494359, 8568636677, 2767074913]) (.prime (.palette 3 3 [131, 141, 160, 227] [2767302453, 8301907359, 9035270771]) (.composite (.prime (.palette 3 3 [130, 138, 153, 184] [7976670137, 3258317611, 4157458959]) .ratio))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [136, 157, 199, 395] [648101351, 1944304053, 4536709457]) (.composite (.composite (.prime (.palette 3 3 [133, 149, 181, 318] [7007423597, 9848382791, 4356413179]) (.composite (.composite (.composite (.prime (.palette 3 3 [131, 142, 168, 264] [6083907589, 7077834767, 9065689123]) (.composite (.prime (.palette 3 3 [129, 140, 160, 235] [9051304833, 4806138499, 7489693831]) (.prime (.palette 3 3 [129, 137, 154, 210] [4427693011, 2109191033, 8646075077]) (.composite (.prime (.palette 3 3 [127, 134, 147, 170] [3113454319, 9340362957, 10620292233]) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [122, 132, 146, 176, 303] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [120, 127, 137, 158, 235] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [123, 130, 144, 191] [118367817]) (.prime (.palette 3 3 [122, 128, 139, 171] [1520941739]) .ratio))) .size) (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [121, 126, 136, 164] [2612266507]) .ratio) .size) .ratio)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [123, 141, 171, 245, 679] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [137, 162, 219, 497] [3192488643, 9577465929, 11011330901]) (.composite (.prime (.palette 3 3 [135, 156, 198, 389] [6999436159, 9662218877, 3651694713]) (.composite (.composite (.prime (.palette 3 3 [133, 148, 179, 313] [4362243573, 1750641119, 7863525811]) (.composite (.composite (.composite (.prime (.palette 3 3 [130, 142, 167, 260] [3768737101, 11306211303, 3708980507]) (.composite (.prime (.palette 3 3 [129, 139, 159, 232] [3731718697, 11195156091, 3449851679]) (.prime (.palette 3 3 [128, 136, 153, 207] [7401268299, 10867715297, 6464519693]) (.composite (.prime (.palette 3 3 [127, 134, 146, 168] [6277027271, 7494992213, 9930922097]) .ratio))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [133, 152, 190, 359] [2446100633, 7338301899, 4867472431]) (.composite (.composite (.prime (.palette 3 3 [130, 144, 172, 289] [6412172051, 6981284153, 8119508357]) (.composite (.composite (.composite (.prime (.palette 3 3 [127, 138, 160, 241] [1714027387, 5142082161, 11998191709]) (.composite (.prime (.palette 3 3 [126, 135, 152, 214] [11231920639, 9185297917, 5092052473]) (.prime (.palette 3 3 [126, 133, 147, 191] [10061962413, 5675423239, 9157576891]) .ratio)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [119, 129, 142, 168, 275] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [118, 124, 133, 151, 214] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [120, 126, 138, 174] [1588697911]) .ratio)) .size) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [111, 121, 135, 159, 213, 469] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [130, 147, 182, 330] [6417360307, 5915504921, 4911794149]) (.composite (.composite (.prime (.palette 3 3 [128, 140, 165, 266] [7633070129, 9562634387, 85186903]) (.composite (.composite (.composite (.prime (.palette 3 3 [125, 134, 153, 221] [11265743273, 7124077819, 12177322911]) (.composite (.prime (.palette 3 3 [124, 131, 146, 196] [10027303381, 3408758143, 3508243667]) (.prime (.palette 3 3 [123, 129, 141, 176] [5171270927, 2177236781, 9525744489]) .ratio)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [117, 126, 138, 161, 253] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [116, 121, 129, 144, 196] []) .size) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [116, 123, 134, 155, 233] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [114, 119, 125, 139, 181] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [108, 113, 117, 123, 135, 172] []) .size) .ratio)))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4256 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨43,1,true⟩],61,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [132, 157, 215, 523] [455779867]) (.composite (.composite (.prime (.palette 3 3 [129, 150, 195, 394] [661614429]) (.composite (.prime (.palette 3 3 [128, 144, 176, 308] [2117337377]) (.composite (.composite (.prime (.palette 3 3 [125, 137, 159, 248] [3842141419]) (.composite (.composite (.composite (.prime (.palette 3 3 [123, 131, 148, 206] [3721094803]) .ratio))))))))))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [128, 149, 192, 383] [22330623387, 23064522961, 24532322109, 25266221683, 29669619127]) (.composite (.prime (.palette 3 3 [127, 143, 174, 299] [18608223031, 11897321893, 42402866817, 35691965679, 39353906051]) (.composite (.composite (.prime (.palette 3 3 [124, 135, 157, 241] [29692878557, 1223941271, 32140761099, 3671823813, 8567588897]) (.composite (.composite (.composite (.prime (.palette 3 3 [122, 130, 146, 201] [24979685109, 31011708127, 43075754163, 5180429981, 41372568089]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [124, 139, 167, 277] [5307656097, 15922968291, 37153592679, 279880873, 16482730037]) (.composite (.composite (.prime (.palette 3 3 [122, 132, 151, 223] [41233585259, 28722707777, 3700952813, 38679099331, 11102858439]) (.composite (.composite (.composite (.prime (.palette 3 3 [119, 126, 140, 185] [18739352083, 8729032249, 36197416581, 26187096747, 13614201743]) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [121, 130, 147, 212] [1184407507]) .ratio))) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [126, 146, 187, 361] [4917983391]) (.composite (.prime (.palette 3 3 [125, 140, 169, 283] [4930028683]) (.composite (.composite (.prime (.palette 3 3 [123, 133, 153, 228] [3610535801]) (.composite (.composite (.composite (.prime (.palette 3 3 [120, 127, 142, 189] [1394767537]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [122, 136, 162, 261] [3411687021]) (.composite (.composite (.prime (.palette 3 3 [120, 129, 147, 210] [2742263087]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [112, 119, 127, 143, 200] []) .size) .ratio)))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [122, 135, 160, 254] [43616484363, 27490989089, 46919230541, 30793735267, 37399227623]) (.composite (.composite (.prime (.palette 3 3 [119, 128, 145, 204] [2352122361, 7056367083, 16464856527, 21169101249, 49394569581]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [118, 126, 141, 195] [1405629553]) .ratio))) .size) .ratio))))) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [123, 141, 178, 329] [4903043553]) (.composite (.prime (.palette 3 3 [122, 136, 161, 257] [1047398389]) (.composite (.composite (.prime (.palette 3 3 [120, 129, 146, 207] [4352139783]) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [120, 132, 155, 238] [4685140243]) .ratio)) .size) .ratio)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [110, 119, 131, 152, 231] [27343476207, 25349980621, 21362989449, 19369493863, 7408520347]) .size) .ratio))) .size) .ratio))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [117, 128, 148, 218] [816552497]) .ratio)) .size) .ratio))) .size) .ratio) .size) .ratio)))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4257 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨43,1,false⟩],45,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],61,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨43,1,true⟩],61,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4255,(List.forall_mem_cons.mpr ⟨node4256,(by simp)⟩)⟩) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [117, 134, 163, 220, 389, 2080] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [154, 200, 332, 1395] [1753805457]) (.composite (.prime (.palette 3 3 [152, 194, 305, 1126] [2520582389]) (.prime (.palette 3 3 [151, 187, 282, 898] [1647923803]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [148, 180, 256, 676] [215417855261]) .size) (.composite (.prime (.palette 3 3 [146, 173, 231, 529] [1987879393]) (.composite (.composite (.prime (.palette 3 3 [144, 164, 209, 426] [1634153771]) (.composite (.composite (.composite (.prime (.palette 3 3 [140, 157, 194, 354] [433827027]) (.composite (.prime (.palette 3 3 [139, 154, 185, 315] [1605945719]) (.prime (.palette 3 3 [138, 151, 178, 282] [788250773]) (.composite (.prime (.palette 3 3 [137, 148, 170, 228] [2090251417]) (.prime (.palette 3 3 [136, 145, 156, 186] [1103655391]) (.composite (.prime (.palette 3 3 [135, 138, 142, 148] [2127590563]) .size)))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [148, 188, 291, 1025] [697051787]) (.prime (.palette 3 3 [147, 182, 269, 818] [1181594149]) (.composite (.composite (.prime (.palette 3 3 [144, 174, 244, 615] [820376163]) (.composite (.prime (.exponent 7 (.palette 3 3 [143, 167, 220, 481] []) .size) (.composite (.composite (.prime (.palette 3 3 [140, 159, 199, 388] [831473493]) (.composite (.composite (.composite (.prime (.palette 3 3 [137, 152, 185, 322] [1899981741]) (.composite (.prime (.palette 3 3 [136, 149, 176, 287] [95655177]) (.prime (.palette 3 3 [135, 146, 170, 256] [2354471659]) (.composite (.prime (.palette 3 3 [134, 144, 162, 208] [1951483111]) (.prime (.palette 3 3 [133, 141, 149, 170] [32417953]) .size))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [126, 145, 178, 262, 772] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [141, 169, 234, 565] [1540502177]) (.composite (.prime (.palette 3 3 [140, 163, 211, 442] [2269669301]) (.composite (.composite (.prime (.palette 3 3 [137, 154, 191, 356] [880402247]) (.composite (.composite (.composite (.prime (.palette 3 3 [134, 148, 178, 296] [2079578639]) (.composite (.prime (.palette 3 3 [133, 145, 169, 263] [2360343683]) (.prime (.palette 3 3 [132, 142, 163, 235] [372291961]) (.composite (.prime (.palette 3 3 [131, 139, 155, 191] [825777869]) (.prime (.palette 3 3 [130, 137, 143, 156] [2003576587]) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [137, 158, 203, 408] [3543643987]) (.composite (.composite (.prime (.palette 3 3 [135, 150, 184, 329] [3223747089]) (.composite (.composite (.composite (.prime (.palette 3 3 [132, 144, 171, 273] [96582793]) (.composite (.prime (.palette 3 3 [130, 141, 162, 243] [2305408821]) (.prime (.palette 3 3 [130, 138, 156, 217] [2400623407]) (.composite (.prime (.palette 3 3 [128, 136, 149, 176] [3388855803]) .ratio)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [122, 133, 148, 179, 313] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 128, 138, 161, 243] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [119, 124, 132, 147, 198] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [118, 122, 128, 138, 170] []) .size) .ratio))))))))))))))))))))) .size) (.cut 0))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [102, 112, 127, 150, 192, 312, 1237] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [139, 173, 256, 790] [3514891683, 10544675049, 859729781]) (.prime (.palette 3 3 [138, 166, 236, 630] [11062374541, 9442611623, 6203085787]) (.composite (.composite (.prime (.palette 3 3 [135, 159, 214, 474] [9320503867, 4216999601, 5882247069]) (.composite (.prime (.palette 3 3 [134, 153, 193, 371] [8442205271, 1582103813, 11606412897]) (.composite (.composite (.prime (.palette 3 3 [131, 145, 175, 299] [7873067837, 11746947511, 7622450859]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [128, 139, 163, 248] [123268467283]) .size) (.composite (.prime (.palette 3 3 [127, 137, 155, 221] [7407842193, 10351270579, 4365871351]) (.prime (.palette 3 3 [127, 134, 149, 197] [10145616131, 6692336393, 11658032917]) .ratio)))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [120, 136, 163, 230, 594] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [132, 155, 205, 435] [7578633193, 9816091579, 1371200351]) (.composite (.prime (.palette 3 3 [131, 149, 185, 340] [6590756509, 6852461527, 7375871563]) (.composite (.composite (.prime (.palette 3 3 [129, 141, 168, 274] [3097941823, 9293825469, 8765784761]) (.composite (.composite (.composite (.prime (.palette 3 3 [126, 136, 156, 228] [3508410951, 10525232853, 11639068657]) (.composite (.prime (.palette 3 3 [124, 133, 148, 203] [3881139547, 11643418641, 1328360829]) .ratio)))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [128, 145, 178, 314] [7902413483, 9739880449, 13414814381]) (.composite (.composite (.prime (.palette 3 3 [126, 138, 161, 253] [2504631001, 7513893003, 3565057007]) (.composite (.composite (.composite (.prime (.palette 3 3 [123, 132, 150, 210] [5177931537, 1566434611, 8310800759]) (.palette 3 3 [117, 122, 129, 143, 187] [13401759089, 12270557267, 10008153623])))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [116, 124, 135, 157, 241] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [115, 120, 127, 141, 187] []) .size) .ratio)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [118, 133, 158, 219, 541] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [129, 150, 196, 396] [13879258519, 13297551557, 12134137633]) (.composite (.prime (.palette 3 3 [128, 144, 176, 310] [5527787747, 2413251241, 10354290229]) (.composite (.composite (.prime (.palette 3 3 [126, 137, 160, 249] [2130047809, 6390143427, 740222663]) (.composite (.composite (.composite (.prime (.palette 3 3 [123, 131, 149, 207] [8382053433, 10976048299, 1993926031]) (.composite (.prime (.palette 3 3 [122, 129, 141, 184] [3981444901, 11944334703, 13700002307]) .ratio)))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [125, 141, 170, 286] [14255749589, 12129168767, 7876007123]) (.composite (.composite (.prime (.palette 3 3 [123, 133, 154, 230] [901756583, 2705269749, 6312296081]) (.composite (.composite (.composite (.prime (.palette 3 3 [120, 128, 143, 192] [6039017071, 2798011213, 11635039497]) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [114, 122, 131, 150, 219] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [107, 116, 127, 147, 190, 374] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [123, 137, 162, 262] [7146527431, 4768862293, 13532017]) (.composite (.composite (.prime (.palette 3 3 [120, 130, 147, 211] [10036345357, 13438316071, 3571537499]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [112, 119, 128, 144, 201] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 5 .ratio .size) .ratio)))))))))) .size) (.cut 1))))))))) .size) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4258 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩],33,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨43,1,false⟩],45,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4257,(by simp)⟩) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [96, 109, 127, 155, 203, 307, 690, 7107] []) (.exponent 3 (.composite (.prime (.palette 5 3 [65, 69, 75, 82, 92, 113, 192] []) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [68, 71, 75, 80, 88, 110] []) .size) .size)) .size) .size))) .size)) (.composite (.prime (.exponent 3 (.palette 4 3 [95, 106, 122, 144, 181, 260, 512, 3703] []) (.exponent 3 (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [68, 71, 75, 80, 90] [2920689139, 998918617, 1036951973]) .size))) .size) .size)) .size) .size) .size)) (.prime (.cut 0) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [101, 111, 125, 146, 186, 299, 1132] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [136, 167, 244, 723] [2804059981]) (.prime (.palette 3 3 [135, 162, 226, 576] [716493187]) (.composite (.composite (.prime (.palette 3 3 [132, 155, 205, 434] [1263202869]) (.composite (.prime (.palette 3 3 [131, 149, 185, 339] [942254297]) (.composite (.composite (.prime (.palette 3 3 [128, 141, 167, 273] [3789192659]) (.composite (.composite (.composite (.prime (.palette 3 3 [126, 135, 156, 227] [850765883]) (.composite (.prime (.palette 3 3 [124, 133, 148, 202] [3338991551]) .ratio))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [118, 133, 159, 220, 544] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [129, 150, 196, 398] [183385592551]) .size) (.composite (.prime (.palette 3 3 [128, 145, 177, 311] [2245890163]) (.composite (.composite (.prime (.palette 3 3 [126, 137, 160, 251] [1830542961]) (.composite (.composite (.composite (.prime (.palette 3 3 [123, 132, 149, 208] [1582702057]) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [125, 141, 170, 287] [3534736581]) (.composite (.composite (.prime (.palette 3 3 [123, 134, 154, 232] [3011100407]) (.composite (.composite (.composite (.prime (.palette 3 3 [121, 128, 143, 193] [406506559]) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [114, 122, 131, 150, 220] []) .size) .ratio))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [116, 130, 154, 210, 495] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [126, 146, 187, 362] [3888526233]) (.composite (.prime (.palette 3 3 [125, 140, 169, 283] [1714518029]) (.composite (.composite (.prime (.palette 3 3 [123, 133, 153, 228] [35733263]) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [122, 136, 162, 262] [5555969723]) (.composite (.composite (.prime (.palette 3 3 [120, 130, 147, 211] [4993638281]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [112, 119, 127, 143, 201] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [105, 114, 125, 143, 182, 342] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [120, 133, 155, 240] [1557677417]) .ratio)) .size) .ratio))) .size) .ratio))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [115, 129, 152, 206, 479] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [125, 144, 184, 350] [7082218709, 5273075327, 1654788563]) (.composite (.prime (.palette 3 3 [124, 139, 166, 274] [10205057017, 14641590251, 7541075919]) (.composite (.composite (.prime (.palette 3 3 [122, 132, 150, 221] [1799502899, 5398508697, 12596520293]) .ratio)))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [121, 135, 160, 253] [17047906479, 16606247437, 15722929353]) (.composite (.composite (.prime (.palette 3 3 [119, 128, 145, 204] [15898609413, 13158356239, 7677849891]) .ratio))))) .size) .ratio)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [105, 113, 124, 141, 179, 331] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [119, 131, 153, 232] [12056592741, 17377330223, 9226357187]) .ratio)) .size) .ratio))) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [103, 111, 121, 137, 170, 301] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [116, 127, 146, 211] [12406463003, 16608317009, 4400953021]) .ratio)) .size) .ratio))) .size) .ratio))) .size) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [92, 98, 106, 116, 132, 161, 230, 641] []) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [110, 122, 141, 184, 381] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [118, 134, 164, 279] [14102350497, 2373099491, 18848549479]) .ratio))) .size) .ratio))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [101, 108, 117, 131, 159, 263] []) .size) .ratio))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [99, 106, 114, 127, 152, 240] []) .size) .ratio)) .size) .ratio)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 .ratio .size) .ratio) .size) .ratio)) .size) .ratio))) .size) .ratio))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4259 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩,⟨47,1,true⟩],63,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,true⟩],49,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node4248,(List.forall_mem_cons.mpr ⟨node4247,(List.forall_mem_cons.mpr ⟨node4244,(List.forall_mem_cons.mpr ⟨node4246,(by simp)⟩)⟩)⟩)⟩) (.exponent 3 (.prime (.cut 0) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [114, 136, 171, 236, 389, 1000, 16420] []) (.exponent 4 (.palette 3 3 [68, 74, 83, 95, 116, 164, 443] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [112, 132, 163, 216, 333, 779, 9067] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [77, 85, 96, 121, 221] [27390461969]) .size) (.composite (.composite (.prime (.palette 4 3 [75, 80, 88, 101, 146] [299835777, 899507331]) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [74, 77, 81, 88, 106] [11622164077]) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [74, 78, 86, 97, 133] []) .size) (.composite (.composite (.prime (.palette 3 3 [72, 76, 79, 84, 97] [778950113]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [68, 71, 73, 76, 79, 86] []) .size) .size)))))) .size)) (.prime (.cut 1) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [125, 145, 180, 251, 474, 3084] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [123, 141, 170, 228, 404, 2069] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [162, 212, 349, 1470] [1015456651]) (.prime (.palette 3 3 [161, 205, 323, 1173] [1904298277]) (.composite (.composite (.prime (.palette 3 3 [158, 196, 292, 883] [857977699]) (.composite (.prime (.palette 3 3 [156, 189, 264, 690] [1544829087]) (.composite (.composite (.prime (.palette 3 3 [153, 179, 239, 556] [1828744789]) (.composite (.composite (.composite (.prime (.palette 3 3 [150, 172, 222, 462] [1433131693]) (.composite (.prime (.palette 3 3 [149, 168, 211, 412] [94042121]) (.prime (.exponent 7 (.palette 3 3 [148, 165, 203, 368] [17612438507]) .size) (.composite (.prime (.palette 3 3 [147, 162, 194, 298] [8073703]) (.prime (.palette 3 3 [146, 159, 178, 243] [2126910369]) (.composite (.prime (.palette 3 3 [145, 151, 163, 194] [599825117]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [140, 144, 148, 157] [992615923]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [136, 159, 201, 313, 1107] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [155, 191, 280, 810] [890953121]) (.composite (.prime (.palette 3 3 [153, 183, 253, 633] [1329147573]) (.composite (.composite (.prime (.palette 3 3 [150, 174, 229, 510] [1213148231]) (.composite (.composite (.composite (.prime (.palette 3 3 [147, 167, 213, 424] [870924047]) (.composite (.prime (.palette 3 3 [145, 163, 203, 378] [68918659]) (.prime (.exponent 7 (.palette 3 3 [145, 160, 195, 337] [105980357753]) .size) (.composite (.prime (.palette 3 3 [143, 157, 186, 274] [943205837]) (.prime (.exponent 7 (.palette 3 3 [143, 155, 171, 223] [214108119051]) .size) (.composite (.prime (.palette 3 3 [141, 147, 156, 178] [664454943]) .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [150, 179, 243, 585] [2462599251]) (.composite (.composite (.prime (.palette 3 3 [147, 169, 220, 472] [784282897]) (.composite (.composite (.composite (.prime (.palette 3 3 [144, 162, 204, 392] [38903689]) (.composite (.prime (.palette 3 3 [143, 159, 195, 349] [716244533]) (.prime (.palette 3 3 [142, 156, 187, 312] [2181668911]) (.composite (.prime (.palette 3 3 [141, 153, 179, 253] [1221959419]) (.prime (.palette 3 3 [140, 150, 164, 206] [1339328237]) (.composite (.prime (.palette 3 3 [139, 143, 150, 164] [1651496441]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [132, 145, 167, 215, 449] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [130, 140, 156, 193, 348] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [128, 135, 149, 176, 284] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [127, 133, 144, 166, 244] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [132, 140, 157, 194] [2574358467]) (.prime (.palette 3 3 [131, 138, 144, 158] [255533541]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [125, 130, 136, 141, 152] []) .size) .size))))))))))))))))))))))) .size) (.cut 2)))))))) .size) (.cut 3)))))))))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [81, 93, 113, 151, 256, 1114] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [79, 90, 106, 134, 203, 675] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [88, 99, 119, 166, 413] [8244878937, 24734636811, 57714152559]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [85, 94, 109, 139, 273] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 91, 100, 120, 198] [4439478421, 13318435263, 31076348947]) .size) (.prime (.exponent 6 (.palette 3 3 [83, 88, 94, 108, 148] []) .size) (.composite (.composite (.prime (.palette 3 3 [82, 85, 89, 95, 109] []) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 92, 106, 133, 250] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [82, 89, 98, 115, 181] [15221220347]) .size) (.prime (.exponent 6 (.palette 3 3 [82, 86, 92, 103, 135] []) .size) (.composite (.composite (.prime (.palette 3 3 [80, 83, 86, 91, 99] []) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [76, 80, 86, 94, 108, 161] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.palette 4 3 [78, 81, 85, 92, 108] [117464723, 352394169]) .size) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [70, 77, 87, 101, 126, 185, 566] []) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [69, 75, 83, 93, 108, 144, 312] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [79, 85, 95, 113, 180] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [77, 82, 87, 97, 131] [13794343599]) .size) (.prime (.exponent 6 (.palette 3 3 [76, 79, 82, 87, 97] [14419135827, 43257407481, 100933950789]) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 75, 79, 84, 92, 116] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [71, 74, 77, 81, 88, 106] []) .size) .size))) .size) .size))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node4262 (cut4260 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,8⟩ : Box).ClosedBelow (10^21)) : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨23,1,false⟩],25,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨29,1,false⟩],31,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨43,1,false⟩],45,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩,⟨47,1,true⟩],61,7⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩,⟨31,1,true⟩],49,8⟩ : Box),(⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨19,1,true⟩],33,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨cut4260,(List.forall_mem_cons.mpr ⟨node4259,(List.forall_mem_cons.mpr ⟨node4254,(List.forall_mem_cons.mpr ⟨node4251,(List.forall_mem_cons.mpr ⟨node4253,(List.forall_mem_cons.mpr ⟨node4258,(by simp)⟩)⟩)⟩)⟩)⟩)⟩) (.composite (.prime (.cut 0) (.composite (.composite (.prime (.cut 1) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [113, 134, 168, 232, 380, 967, 15360] []) (.exponent 4 (.palette 4 3 [67, 73, 82, 94, 114, 159, 415] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 3 [111, 131, 161, 212, 326, 753, 8482] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [76, 84, 94, 117, 206] [67724687057, 78963680371, 101441666999]) .size) (.composite (.composite (.prime (.palette 4 3 [74, 79, 86, 98, 136] [5274146881, 296143043, 5866432967, 888429129]) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [73, 76, 80, 85, 99] [86055399981, 102903223943, 136598871867]) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [73, 77, 84, 94, 125] []) .size) (.composite (.composite (.prime (.palette 3 3 [71, 74, 77, 81, 90] [889827489, 2669482467, 582866023]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [68, 70, 72, 74, 76, 80] []) .size) .size)))))) .size)) (.prime (.cut 2) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [123, 143, 177, 246, 458, 2885] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [139, 167, 223, 391, 1935] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 3 [161, 210, 343, 1422] []) .size) (.prime (.palette 3 3 [160, 203, 317, 1134] [2034315497]) (.composite (.composite (.prime (.palette 3 3 [157, 194, 287, 854] [751595839]) (.composite (.prime (.exponent 7 (.palette 3 3 [155, 187, 259, 668] []) .size) (.composite (.composite (.prime (.palette 3 3 [152, 177, 235, 538] [1943994329]) (.composite (.composite (.composite (.prime (.palette 3 3 [149, 170, 218, 447] [83782673]) (.composite (.prime (.palette 3 3 [147, 166, 208, 398] [2154257181]) (.prime (.exponent 7 (.palette 3 3 [147, 163, 200, 356] [20435783527]) .size) (.composite (.prime (.palette 3 3 [145, 160, 191, 288] [2095931283]) (.prime (.palette 3 3 [145, 157, 175, 235] [646946709]) (.composite (.prime (.palette 3 3 [143, 149, 160, 187] [643764737]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 3 [139, 142, 145, 152] [116626703]) .size)))))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [135, 158, 199, 308, 1071] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [153, 189, 275, 783] [1041740181]) (.composite (.prime (.palette 3 3 [152, 181, 248, 613] [2014055353]) (.composite (.composite (.prime (.palette 3 3 [149, 172, 225, 494] [2286955891]) (.composite (.composite (.composite (.prime (.palette 3 3 [146, 165, 209, 410] [1398389467]) (.composite (.prime (.palette 3 3 [144, 162, 199, 365] [2423378399]) (.prime (.palette 3 3 [144, 159, 192, 326] [2305696333]) (.composite (.prime (.palette 3 3 [142, 156, 183, 265] [1516980657]) (.prime (.palette 3 3 [142, 153, 168, 216] [109883911]) (.composite (.prime (.palette 3 3 [140, 145, 153, 172] [749754923]) .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [149, 177, 239, 566] [1342608111]) (.composite (.composite (.prime (.palette 3 3 [146, 168, 216, 456] [1723365317]) (.composite (.composite (.composite (.prime (.palette 3 3 [143, 161, 201, 379] [905603229]) (.composite (.prime (.exponent 7 (.palette 3 3 [141, 157, 191, 337] []) .size) (.prime (.palette 3 3 [141, 154, 184, 302] [1310965371]) (.composite (.prime (.palette 3 3 [139, 152, 176, 244] [1286456759]) (.prime (.palette 3 3 [139, 149, 161, 200] [998303057]) (.composite (.prime (.palette 3 3 [138, 141, 147, 159] [81418701]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [131, 144, 165, 211, 434] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [129, 139, 154, 189, 337] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [127, 134, 147, 173, 275] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [126, 132, 142, 163, 236] []) .size) (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [130, 139, 154, 187] [1139405087]) (.prime (.palette 3 3 [130, 136, 141, 153] [2369093801]) .size))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [124, 129, 134, 139, 147] []) .size) .size)))))))))))))))))))))))) .size) (.cut 3))))))) .size) (.cut 4))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [69, 75, 85, 98, 121, 173, 495] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [68, 74, 81, 90, 103, 135, 273] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [76, 82, 90, 105, 158] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [75, 79, 84, 91, 114] []) .size) (.prime (.palette 3 3 [74, 76, 79, 82, 85] [321469761]) .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [70, 73, 77, 80, 86, 101] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [69, 72, 75, 78, 82, 93] []) .size) .size))) .size) .size)))))))) .size)) (.cut 5))))))) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro cut4260
  apply (RankTwelveExport.closed_iff ([(3,3,true),(7,1,true),(19,1,true)],21,9)).mpr
  exact RankTwelveCertificate.node4262 ((RankTwelveExport.closed_iff ([(3,3,true),(7,1,true),(19,1,true),(23,1,false)],25,8)).mp cut4260)
