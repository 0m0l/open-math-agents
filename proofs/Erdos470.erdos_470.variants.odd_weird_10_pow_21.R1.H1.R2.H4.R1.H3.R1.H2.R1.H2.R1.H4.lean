import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1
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

def fastTwoPow (n : ℕ) : ℕ := (2 ^ 16) ^ (n / 16) * 2 ^ (n % 16)

theorem fastTwoPow_eq (n : ℕ) : fastTwoPow n = 2 ^ n := by
  change (2 ^ 16) ^ (n / 16) * 2 ^ (n % 16) = 2 ^ n
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := fastTwoPow (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, fastTwoPow_eq, decide_eq_true_eq] at h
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
  let mask := fastTwoPow (total / 2 + 1) - 1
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
theorem node_1 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨17,2,true⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [71, 81, 95, 118, 165, 310, 1816] []) (.exponent 4 (.prime .primitive .size) .size)) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [75, 80, 87, 98, 119, 200] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [73, 77, 81, 87, 97, 129] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 75, 77, 79, 82, 86] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [74, 83, 96, 117, 166, 453] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [73, 77, 83, 92, 109, 168] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [71, 74, 78, 82, 88, 108] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [67, 72, 79, 88, 100, 129, 250] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [71, 75, 80, 88, 101, 144] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [69, 72, 75, 78, 82, 93] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [66, 68, 71, 73, 76, 78, 85] []) .size) .size)))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [45, 48, 51, 53, 58, 64, 78] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [74, 82, 95, 115, 161, 429] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [72, 77, 82, 91, 106, 159] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [70, 73, 77, 80, 86, 102] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [71, 79, 91, 109, 148, 359] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [70, 74, 78, 85, 97, 133] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [68, 71, 73, 76, 79, 85] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [65, 70, 76, 83, 93, 115, 198] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [68, 72, 75, 81, 90, 114] []) .size) .size)) .size) .size))))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [71, 78, 89, 106, 143, 336] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.palette 3 3 [71, 74, 77, 81, 90] [87266413]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [68, 70, 72, 74, 76, 80] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [64, 69, 75, 81, 91, 111, 185] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [71, 74, 79, 87, 107] [2300674125]) .size))) .size) .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [63, 67, 72, 78, 86, 102, 155] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [68, 71, 75, 79, 89] [3273333271]) .size))) .size) .size)) .size) .size))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [59, 61, 64, 67, 69, 72, 75, 81] []) .size) .size))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_2 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨23,1,true⟩, ⟨43,1,true⟩],49,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [109, 124, 148, 194, 321, 1416] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.palette 3 3 [123, 129, 140, 174] [1808024417]) (.palette 3 3 [118, 122, 126, 134, 141] [866130951]))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [117, 132, 157, 216, 525] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime (.palette 3 3 [122, 130, 146, 201] [915194957]) (.composite (.prime (.palette 3 3 [121, 127, 139, 179] [1378245929]) (.prime (.palette 3 3 [120, 125, 134, 160] [3309888843]) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [124, 139, 167, 278] [3684496281]) (.composite (.composite (.prime (.palette 3 3 [122, 132, 151, 224] [5772307]) (.composite (.composite (.composite (.prime (.palette 3 3 [120, 127, 141, 186] [5176052859]) (.composite (.prime (.palette 3 3 [118, 124, 134, 165] [3999457023]) (.palette 3 3 [115, 118, 122, 129, 148] [513735323])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [113, 121, 130, 148, 213] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [112, 116, 122, 133, 165] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [110, 112, 116, 121, 135] []) .size) .size))))))))))))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime (.palette 3 3 [124, 132, 150, 212] [10419101739, 2526445697, 1106563373]) (.composite (.prime (.palette 3 3 [122, 130, 143, 189] [6308432623, 4559868109, 1062739081]) (.prime (.palette 3 3 [122, 127, 138, 169] [10370044541, 2379274103, 763162987]) (.palette 3 3 [118, 121, 125, 132, 137] [5072785483, 852926689, 6778638861]))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [116, 131, 155, 212, 508] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.palette 3 3 [124, 134, 155, 234] [652948033, 1958844099, 4570636231]) (.composite (.composite (.composite (.prime (.palette 3 3 [121, 129, 144, 195] [14459253561, 12111825323, 7416968847]) (.composite (.prime (.palette 3 3 [120, 126, 137, 173] [12029227557, 4821747311, 6039754499]) (.prime (.palette 3 3 [119, 124, 132, 155] [9367228159, 12468716797, 3038726393]) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [123, 138, 164, 269] [3583104213, 10749312639, 8181223891]) (.composite (.composite (.prime (.palette 3 3 [121, 131, 149, 216] [4101119911, 12303359733, 11807333777]) (.composite (.composite (.composite (.prime (.palette 3 3 [119, 125, 138, 180] [14216804207, 8849401421, 15015101449]) (.palette 3 3 [114, 117, 123, 132, 160] [10089054479, 13366657837, 3021358953])))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [113, 120, 129, 145, 206] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [111, 115, 120, 130, 160] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [109, 111, 115, 119, 130] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [114, 128, 150, 203, 463] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [124, 143, 181, 339] [5519972329, 16559916987, 4348135263]) (.palette 4 3 [113, 123, 137, 163, 265] [7431925991, 5149942453])))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [120, 133, 157, 245] [6077623979, 18232871937, 5471291053]) (.composite (.composite (.prime (.palette 3 3 [118, 127, 142, 197] [9625028313, 10339046539, 11767082991]) (.composite (.composite (.composite (.prime (.palette 3 3 [116, 121, 132, 164] [3862788881, 11588366643, 8503483767]) (.palette 3 3 [112, 115, 119, 126, 146] [3969753457, 11909260371, 9252235799])))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [111, 117, 125, 139, 187] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [109, 112, 117, 124, 145] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 109, 111, 113, 119] [307226553]) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [104, 112, 123, 140, 176, 319] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [118, 130, 150, 224] [11029869241, 12918036523, 16694371087]) (.palette 4 3 [110, 116, 123, 136, 181] [7758443003, 3103757809]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [109, 114, 121, 133, 172] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 110, 113, 119, 133] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [107, 112, 118, 128, 159] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [105, 108, 110, 115, 123] []) .size) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [102, 104, 106, 109, 112, 117] []) .size) .size)))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_3 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨23,1,true⟩],45,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [108, 122, 145, 188, 307, 1296] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [106, 118, 137, 171, 262, 869] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.palette 3 3 [126, 141, 171, 290] [2670844327]) (.composite (.composite (.prime (.palette 3 3 [123, 134, 155, 233] [495181229]) (.composite (.composite (.composite (.prime (.palette 3 3 [121, 128, 144, 194] [2339215173]) (.composite (.prime (.palette 3 3 [120, 126, 137, 173] [4005077441]) (.prime (.palette 3 3 [119, 123, 132, 154] [3927308947]) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [114, 128, 150, 203, 465] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [124, 143, 181, 340] [2183572121]) (.composite (.prime (.palette 3 3 [123, 137, 164, 266] [3242679053]) (.composite (.composite (.prime (.palette 3 3 [121, 130, 148, 214] [4876394511]) (.composite (.composite (.composite (.prime (.palette 3 3 [118, 125, 138, 178] [4005375127]) (.composite (.prime (.palette 3 3 [117, 122, 131, 158] [5197569899]) (.prime (.palette 3 3 [116, 120, 126, 142] [1398821553]) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [121, 134, 157, 246] [1988981691]) (.composite (.composite (.prime (.palette 3 3 [118, 127, 142, 198] [4064560777]) (.composite (.composite (.composite (.prime (.palette 3 3 [116, 122, 132, 165] [54627649]) (.composite (.prime (.palette 3 3 [115, 119, 126, 146] [5893863053]) (.prime (.palette 3 3 [114, 117, 121, 131] [3929760951]) .size)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [111, 117, 125, 139, 188] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [109, 113, 117, 125, 146] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 109, 111, 114, 119] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [112, 125, 146, 194, 423] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [122, 138, 173, 310] [3775278823]) (.composite (.prime (.palette 3 3 [120, 133, 156, 242] [3893812339]) (.composite (.composite (.prime (.palette 3 3 [118, 126, 141, 195] [4261798513]) (.palette 3 3 [111, 115, 121, 131, 162] [5209110857]))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [118, 129, 150, 224] [869933253]) (.composite (.composite (.prime (.palette 3 3 [116, 123, 136, 180] [6339910391]) (.palette 3 3 [110, 113, 118, 126, 150] [4800683999])))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [109, 114, 121, 133, 171] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 110, 113, 119, 133] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [103, 110, 120, 136, 168, 292] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [115, 126, 144, 205] [6083192087]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [113, 119, 130, 165] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [111, 114, 121, 137] [2709753493]) (.palette 3 3 [108, 110, 112, 115, 122] [6117000821])))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [107, 112, 117, 127, 157] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [105, 108, 110, 114, 122] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [105, 110, 114, 122, 145] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [104, 105, 107, 110, 113] []) .size) .size))))) .size) .size)))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [96, 104, 116, 133, 164, 246, 771] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [123, 147, 202, 492] [4429151303]) (.prime (.palette 3 3 [123, 142, 186, 392] [1892695081]) (.composite (.composite (.prime (.palette 3 3 [120, 136, 169, 295] [1500981247]) (.composite (.prime (.exponent 7 (.palette 3 3 [119, 131, 152, 231] []) .size) (.composite (.composite (.prime (.palette 3 3 [117, 124, 138, 186] [1479067417]) (.composite (.composite (.composite (.prime (.palette 3 3 [114, 119, 128, 155] [1155131729]) (.composite (.prime (.palette 3 3 [113, 117, 122, 137] [2725656413]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [109, 121, 139, 181, 370] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [118, 132, 162, 271] [7062854613]) (.composite (.prime (.palette 3 3 [116, 127, 146, 212] [3811627769]) (.composite (.composite (.prime (.palette 3 3 [114, 121, 132, 171] [6269275443]) (.palette 3 3 [108, 112, 116, 123, 142] [3705751227]))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [114, 124, 140, 196] [7000937903]) (.composite (.composite (.prime (.palette 3 3 [112, 118, 127, 158] [3680564741]) (.composite (.composite (.composite (.prime (.palette 3 3 [109, 113, 118, 131] [5277725917]) (.palette 3 3 [107, 108, 110, 112, 116] [4924245949])))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [106, 110, 116, 124, 150] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [104, 106, 108, 111, 116] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [107, 118, 135, 173, 337] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [115, 128, 154, 247] [3245195179]) (.palette 3 3 [106, 113, 123, 139, 193] [6976447941])))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [111, 120, 134, 178] [4805770449]) (.composite (.composite (.prime (.palette 3 3 [109, 114, 121, 143] [3251099003]) (.palette 3 3 [105, 107, 109, 113, 119] [2881763267])))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [104, 108, 112, 118, 136] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [99, 105, 113, 126, 150, 233] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [109, 117, 128, 163] [2017561371]) (.composite (.composite (.prime (.palette 3 3 [107, 111, 116, 132] [27162537]) (.palette 3 3 [103, 105, 106, 108, 109] [2417465793])))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [102, 106, 109, 113, 125] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [100, 104, 106, 109, 116] []) .size) .size)) .size) .size)))))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [106, 117, 134, 170, 326] []) .size) (.prime (.exponent 6 (.palette 3 3 [106, 114, 127, 152, 238] [16763148753, 1969364339, 20701877431]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [104, 110, 119, 132, 172] [1223754391, 3671263173]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [103, 107, 111, 116, 132] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [98, 105, 112, 124, 147, 225] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [102, 108, 115, 126, 158] [3890813789, 11672441367, 27235696523]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [101, 105, 108, 111, 121] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [100, 103, 105, 107, 112] []) .size) .size)) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [97, 103, 110, 121, 141, 205] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [100, 105, 112, 120, 144] [30050071587, 27801721961, 23305022709]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [99, 102, 104, 106, 110] []) .size) .size))))) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [92, 95, 99, 104, 110, 117, 136] []) .size) .size)))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_4 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨23,1,true⟩, ⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [123, 153, 211, 348, 895, 13579] []) (.exponent 5 (.palette 3 3 [67, 74, 85, 104, 147, 367] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [121, 149, 199, 309, 708, 8236] []) (.exponent 5 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))) .size)) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.exponent 6 (.composite (.prime .primitive (.palette 3 3 [124, 128, 133, 137, 143] [10707232517, 9442309391, 6912463139]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 126, 131, 134, 138] []) .size) .size)))))))))))))))))))))))))))))))) (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))) .size)) (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [125, 133, 147, 175, 288] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [123, 129, 140, 160, 235] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [122, 127, 135, 151, 202] []) .size) (.prime (.exponent 6 (.composite (.prime .primitive .size)) .size) .size)))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [116, 133, 161, 216, 378, 1965] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime .primitive (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [125, 143, 175, 254, 729] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 131, 145, 174, 296] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [119, 126, 136, 156, 229] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [117, 122, 129, 142, 187] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [116, 120, 125, 134, 160] []) .size) .size))))))))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [113, 126, 145, 183, 278, 937] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [122, 139, 168, 239, 642] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.palette 3 3 [119, 123, 128, 136, 146] [2788538021, 8365614063, 6039010947]))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [118, 127, 139, 163, 260] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [116, 122, 130, 147, 202] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [114, 118, 124, 134, 165] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [113, 116, 120, 126, 141] [2826182957]) .size) .size))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [110, 120, 133, 156, 207, 443] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.palette 3 3 [117, 120, 124, 130, 134] [3249131959, 9747395877, 8073690113]))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [116, 124, 135, 156, 239] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [114, 119, 126, 140, 185] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [112, 116, 120, 128, 151] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [112, 114, 117, 121, 130] [684889743]) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [114, 122, 131, 150, 221] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [113, 117, 123, 135, 171] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [111, 113, 117, 123, 140] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [107, 112, 116, 121, 132, 163] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [106, 108, 110, 113, 116, 124] []) .size) .size))))))))))))))))))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [69, 77, 89, 111, 160, 438] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [68, 75, 84, 98, 127, 265] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [66, 70, 73, 77, 83, 98] []) .size) .size)))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_5 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨23,1,true⟩, ⟨29,1,false⟩],31,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [124, 155, 214, 356, 925, 14516] []) (.exponent 5 (.palette 3 3 [68, 75, 87, 107, 152, 392] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [122, 151, 202, 316, 732, 8805] []) (.exponent 5 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))) .size)) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size)))))))))))))))))))))))))))))))) (.exponent 5 (.palette 3 3 [64, 69, 74, 80, 91, 125] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [119, 141, 175, 249, 481, 3263] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [117, 134, 164, 221, 391, 2100] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [115, 131, 154, 201, 333, 1409] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.prime (.exponent 6 (.palette 3 3 [126, 144, 177, 259, 754] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.palette 3 3 [123, 127, 132, 135, 140] [2203796379]))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [122, 132, 147, 177, 306] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [120, 127, 137, 159, 237] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [118, 123, 131, 145, 193] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [117, 121, 127, 137, 166] []) .size) (.prime (.exponent 6 (.palette 3 3 [117, 119, 123, 129, 132] [3454178147]) .size) .size))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [123, 141, 171, 247, 686] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.palette 3 3 [123, 127, 132, 134, 138] [3174979411])))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [120, 129, 142, 169, 278] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [118, 124, 133, 152, 216] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [116, 120, 127, 138, 176] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [115, 118, 123, 130, 151] []) .size) .size))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [111, 121, 135, 159, 214, 474] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [118, 126, 138, 162, 255] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [116, 121, 129, 145, 198] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [114, 118, 123, 132, 161] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [113, 116, 119, 125, 139] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [116, 124, 134, 156, 236] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [114, 119, 126, 140, 183] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [112, 115, 120, 127, 149] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [111, 114, 116, 120, 128] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [108, 113, 118, 124, 136, 174] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [107, 110, 112, 115, 120, 132] []) .size) .size)))))))))))))))))))))))))))))) (.exponent 4 (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [71, 79, 92, 116, 171, 500] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [69, 77, 87, 103, 136, 303] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))) .size) .size))))))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_6 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨29,1,true⟩, ⟨31,1,true⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [132, 162, 225, 414, 2421] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [130, 157, 208, 358, 1757] []) .size) (.prime (.exponent 6 (.palette 3 3 [129, 152, 196, 322, 1312] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [125, 143, 175, 254, 726] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [121, 131, 145, 174, 294] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [119, 126, 136, 156, 228] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [117, 122, 129, 142, 186] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [116, 120, 125, 134, 160] []) .size) .size))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [111, 126, 152, 200, 337, 1558] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [123, 143, 182, 287, 1045] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime (.palette 3 3 [126, 133, 147, 192] [363914687]) (.composite (.prime (.palette 3 3 [124, 130, 140, 156] [3539390923]) .size)))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [119, 135, 162, 226, 578] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime (.palette 3 3 [125, 134, 154, 222] [4540767827]) (.composite (.prime (.palette 3 3 [124, 132, 146, 197] [2454531319]) (.prime (.palette 3 3 [123, 129, 141, 176] [760029973]) (.composite (.prime (.palette 3 3 [122, 127, 134, 143] [3173800217]) .size))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [125, 136, 159, 246] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [122, 131, 148, 205] [839512549]) (.composite (.prime (.palette 3 3 [121, 128, 141, 182] [2867241953]) (.prime (.palette 3 3 [121, 126, 135, 163] [3388984051]) (.composite (.prime (.palette 3 3 [119, 123, 129, 132] [1687438479]) .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [116, 124, 134, 155, 234] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [114, 119, 126, 139, 182] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [112, 115, 120, 127, 148] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [111, 113, 116, 120, 127] []) .size) .size))))))))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [109, 120, 137, 169, 248, 743] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [116, 131, 155, 212, 509] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [127, 147, 190, 372] [9750034999, 13662981797, 5901752193]) (.composite (.prime (.palette 3 3 [126, 141, 171, 291] [2331677187, 6995031561, 734617109]) (.composite (.composite (.prime (.palette 3 3 [124, 134, 155, 235] [13558339489, 9500772067, 1385637223]) (.composite (.composite (.composite (.prime (.palette 3 3 [121, 129, 144, 195] [3280682393, 9842047179, 7377653551]) (.composite (.prime (.palette 3 3 [120, 126, 137, 173] [12101775621, 5131080463, 6776813347]) (.prime (.palette 3 3 [119, 124, 132, 155] [11412795807, 3064141021, 1953954649]) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [123, 138, 164, 269] [16269919669, 15107871007, 12783773683]) (.composite (.composite (.prime (.palette 3 3 [121, 131, 149, 217] [1351510343, 4054531029, 9460572401]) (.composite (.composite (.composite (.prime (.palette 3 3 [119, 125, 139, 180] [12358194191, 3372694573, 2252639337]) (.composite (.prime (.palette 3 3 [117, 123, 132, 160] [1024093827, 3072281481, 7168656789]) (.prime (.palette 3 3 [117, 120, 127, 143] [9511481209, 11683499627, 16027536463]) .size)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [113, 120, 129, 145, 206] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [111, 115, 120, 130, 160] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [109, 111, 115, 119, 130] []) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [106, 114, 126, 144, 184, 351] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [121, 134, 158, 247] [16752187751, 13580979253, 7238562257]) (.composite (.composite (.prime (.palette 3 3 [119, 127, 143, 199] [10059676397, 11841237191, 15404358779]) (.composite (.composite (.composite (.prime (.palette 3 3 [116, 122, 133, 165] [11498605189, 16158023567, 7139068323]) (.composite (.prime (.palette 3 3 [115, 119, 126, 147] [1965100033, 5895300099, 13755700231]) (.palette 3 3 [112, 114, 117, 122, 131] [15097183333, 8615965999, 13991323331])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [111, 117, 125, 139, 189] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [109, 113, 117, 125, 147] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 109, 111, 114, 120] [1933072717]) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [109, 115, 122, 134, 175] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 110, 114, 120, 136] []) .size) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [103, 106, 109, 112, 117, 129] []) .size) .size)))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_7 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨29,1,true⟩, ⟨43,1,false⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [124, 150, 202, 352, 1745] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 144, 187, 304, 1267] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.palette 3 3 [134, 158, 210, 458] [2314870377]) (.composite (.prime (.palette 3 3 [132, 152, 190, 358] [625251101]) (.composite (.composite (.prime (.palette 3 3 [130, 144, 172, 289] [4191072447]) (.composite (.composite (.composite (.prime (.palette 3 3 [127, 138, 160, 240] [2277328839]) (.composite (.prime (.palette 3 3 [126, 135, 152, 213] [2772798683]) (.prime (.palette 3 3 [126, 133, 147, 191] [4031618561]) (.composite (.prime (.palette 3 3 [124, 130, 140, 155] [2380391669]) .size))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [135, 165, 240, 695] [1636608159]) (.prime (.palette 3 3 [134, 160, 222, 554] [766534993]) (.composite (.composite (.prime (.palette 3 3 [131, 153, 201, 417] [1118925591]) (.composite (.prime (.palette 3 3 [129, 147, 181, 326] [4359056483]) (.composite (.composite (.prime (.palette 3 3 [127, 139, 164, 263] [4273457601]) (.composite (.composite (.composite (.prime (.palette 3 3 [124, 134, 153, 218] [1627889337]) (.composite (.prime (.palette 3 3 [123, 131, 145, 194] [1517537189]) (.prime (.palette 3 3 [123, 128, 140, 174] [1443080063]) (.composite (.prime (.palette 3 3 [121, 126, 133, 141] [566271627]) .size)))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [117, 132, 156, 215, 523] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [128, 149, 192, 383] [1062432989]) (.composite (.prime (.palette 3 3 [127, 143, 174, 299] [2044113057]) (.composite (.composite (.prime (.palette 3 3 [124, 135, 157, 241] [886396779]) (.composite (.composite (.composite (.prime (.palette 3 3 [122, 130, 146, 200] [4296527123]) (.composite (.prime (.palette 3 3 [121, 127, 139, 178] [3177704631]) (.prime (.palette 3 3 [120, 125, 134, 159] [3213921877]) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [124, 139, 167, 277] [1540364359]) (.composite (.composite (.prime (.palette 3 3 [122, 132, 151, 223] [2661637773]) (.composite (.composite (.composite (.prime (.palette 3 3 [119, 126, 140, 185] [1149432101]) (.composite (.prime (.palette 3 3 [118, 124, 134, 165] [941976097]) (.prime (.palette 3 3 [118, 122, 129, 147] [923685299]) .size)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [113, 121, 130, 147, 212] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [112, 116, 122, 132, 164] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [110, 112, 116, 121, 134] []) .size) .size))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [105, 118, 140, 179, 286, 1123] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [132, 163, 244, 753] [4219553017]) (.composite (.prime (.palette 3 3 [130, 158, 224, 608] [783232509]) (.prime (.palette 3 3 [129, 153, 207, 485] [4668569043]) (.composite (.composite (.prime (.palette 3 3 [127, 146, 188, 365] [2040983141]) (.composite (.prime (.palette 3 3 [125, 140, 169, 285] [2897093833]) (.composite (.composite (.prime (.palette 3 3 [123, 133, 154, 230] [2998492451]) (.composite (.composite (.composite (.prime (.palette 3 3 [120, 128, 143, 191] [3622354187]) (.composite (.prime (.palette 3 3 [119, 125, 136, 170] [2119324239]) (.prime (.palette 3 3 [119, 123, 131, 152] [1206483613]) .size))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [127, 153, 214, 554] [1676815747]) (.prime (.palette 3 3 [126, 148, 198, 442] [1710225069]) (.composite (.composite (.prime (.palette 3 3 [124, 142, 179, 332] [5466450203]) (.composite (.prime (.palette 3 3 [122, 136, 162, 260] [527123639]) (.composite (.composite (.prime (.palette 3 3 [120, 129, 146, 209] [5112579933]) (.composite (.composite (.composite (.prime (.palette 3 3 [118, 124, 136, 174] [2003676021]) (.composite (.prime (.palette 3 3 [116, 121, 130, 155] [5136012337]) (.palette 3 3 [113, 116, 119, 125, 138] [3203678037])))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [112, 124, 145, 192, 417] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [121, 138, 172, 305] [2919059337]) (.composite (.prime (.palette 3 3 [120, 132, 155, 238] [5132744381]) (.composite (.composite (.prime (.palette 3 3 [118, 126, 140, 192] [5919951007]) (.composite (.composite (.composite (.prime (.palette 3 3 [115, 120, 130, 160] [2247406759]) (.composite (.prime (.palette 3 3 [114, 118, 124, 142] [223627323]) (.palette 3 3 [111, 113, 116, 119, 127] [3675511623]))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [117, 129, 149, 220] [5131095947]) (.composite (.composite (.prime (.palette 3 3 [115, 122, 135, 177] [803545209]) (.palette 3 3 [109, 113, 117, 125, 147] [3368323601])))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [108, 114, 120, 132, 169] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 109, 113, 118, 131] []) .size) .size))))))))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [126, 152, 210, 535] [2547417431, 7642252293, 17831922017]) (.palette 4 3 [112, 125, 146, 195, 427] [1298765601, 3896296803]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [111, 123, 143, 189, 403] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [120, 136, 169, 295] [279754501, 839263503, 1958281507]) (.composite (.prime (.palette 3 3 [119, 131, 152, 230] [16511374313, 10451703739, 17873572191]) (.palette 3 3 [110, 117, 124, 138, 186] [2559395979, 7678187937, 17915771853])))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [109, 116, 127, 146, 213] [6690417773, 20071253319, 4581660411]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [108, 113, 119, 129, 163] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [106, 109, 111, 116, 126] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [109, 120, 139, 180, 367] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [117, 132, 161, 268] [13689871483, 19637320049, 10099922781]) (.composite (.prime (.palette 3 3 [116, 127, 145, 210] [6574608279, 19723824837, 3157669153]) (.composite (.composite (.prime (.palette 3 3 [114, 120, 132, 169] [9502748413, 7075950839, 2222355691]) (.palette 3 3 [108, 111, 115, 122, 140] [9885127157, 8223087071, 4899006899]))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [114, 123, 140, 194] [5459358273, 16378074819, 15045459911]) (.composite (.composite (.prime (.palette 3 3 [112, 117, 127, 156] [14984141131, 21782375393, 12208795917]) (.composite (.composite (.composite (.prime (.palette 3 3 [109, 112, 118, 130] [7537807347, 22613422041, 6424555429]) (.palette 3 3 [107, 108, 110, 112, 115] [12895824659, 15517425977, 20760628613])))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [106, 110, 115, 123, 149] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [104, 106, 108, 111, 115] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [100, 107, 116, 129, 156, 253] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [105, 111, 120, 134, 178] [13282854961, 14634100883, 17336592727]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [104, 108, 112, 118, 136] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [102, 106, 109, 114, 126] []) .size) .size)) .size) .size)))))))))))))))))) .size) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_8 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨29,1,true⟩],33,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨29,1,true⟩, ⟨43,1,false⟩],45,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_7,(by simp)⟩) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [97, 113, 137, 179, 270, 577, 5473] []) (.exponent 4 (.palette 3 3 [58, 62, 66, 72, 81, 94, 147] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [96, 110, 131, 164, 231, 450, 3022] []) (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [59, 62, 64, 67, 70, 73] [263181927, 789545781, 1842273489]) .size) .size) .size)) (.prime (.cut 0) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [104, 116, 137, 174, 273, 1028] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [102, 113, 129, 158, 233, 689] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [123, 147, 201, 490] [2407136217]) (.prime (.palette 3 3 [122, 142, 186, 391] [1893944759]) (.composite (.composite (.prime (.palette 3 3 [120, 136, 168, 294] [4890988833]) (.composite (.prime (.palette 3 3 [119, 131, 152, 230] [407013429]) (.composite (.composite (.prime (.palette 3 3 [116, 124, 138, 185] [1113253063]) (.composite (.composite (.composite (.prime (.palette 3 3 [114, 119, 128, 154] [819487631]) (.composite (.prime (.palette 3 3 [113, 117, 122, 137] [5247944707]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [109, 121, 139, 181, 369] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [117, 132, 161, 270] [4623162507]) (.composite (.prime (.palette 3 3 [116, 127, 146, 211] [6198236391]) (.composite (.composite (.prime (.palette 3 3 [114, 120, 132, 170] [5141645677]) (.palette 3 3 [108, 112, 116, 123, 141] [2829223653]))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [114, 124, 140, 195] [5392002417]) (.composite (.composite (.prime (.palette 3 3 [112, 117, 127, 157] [3647454299]) (.palette 3 3 [107, 109, 112, 118, 130] [1977416611])))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [106, 110, 115, 124, 149] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [104, 106, 108, 111, 116] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [107, 118, 135, 172, 336] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [115, 128, 154, 245] [5197883381]) (.composite (.prime (.palette 3 3 [113, 123, 139, 192] [7764332953]) (.composite (.composite (.prime (.palette 3 3 [111, 117, 126, 155] [2950057491]) (.composite (.composite (.composite (.prime (.palette 3 3 [109, 112, 117, 128] [1019487867]) (.palette 3 3 [106, 108, 110, 111, 114] [5367583899]))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [105, 111, 120, 134, 177] [5143893213]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [104, 108, 112, 118, 136] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [99, 105, 113, 126, 150, 232] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [109, 116, 128, 163] [5836340869]) (.palette 3 3 [103, 107, 111, 116, 131] [7633700127]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [102, 106, 109, 113, 125] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [100, 103, 106, 109, 115] []) .size) .size)) .size) .size)))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [93, 100, 110, 125, 152, 219, 611] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [116, 136, 180, 390] [810813461]) (.prime (.palette 3 3 [116, 132, 166, 311] [3583865147]) (.composite (.composite (.prime (.palette 3 3 [113, 126, 150, 234] [2485123389]) (.composite (.prime (.palette 3 3 [112, 121, 136, 183] [1873661057]) (.palette 3 3 [105, 110, 115, 123, 147] [432523731]))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [104, 114, 129, 161, 294] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [111, 122, 144, 215] [7868109631]) (.composite (.prime (.palette 3 3 [110, 118, 130, 168] [4064396203]) (.palette 3 3 [104, 108, 112, 118, 135] [8697268849])))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [102, 107, 115, 125, 155] [4700131063]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [101, 104, 107, 110, 119] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [102, 111, 125, 154, 267] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [108, 119, 137, 195] [3447191873]) (.composite (.prime (.palette 3 3 [107, 114, 124, 153] [8562843349]) (.palette 3 3 [102, 105, 108, 112, 123] [9295453967])))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [100, 105, 111, 119, 141] [5989838729]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [99, 102, 104, 105, 108] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [95, 100, 107, 116, 133, 184] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [103, 108, 114, 129] [7291173777]) .size)) .size) .size))) .size) .size))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [101, 110, 124, 151, 258] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [107, 117, 135, 189] [4236267229, 12708801687, 29653870603]) (.palette 3 3 [101, 106, 113, 122, 148] [2464547891, 7393643673, 17251835237])))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [104, 110, 117, 136] [7767625799, 23302877397, 21724676593]) (.palette 3 3 [99, 102, 104, 106, 110] [24387565317, 7865287951, 7469437219]))) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [95, 100, 106, 115, 131, 178] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [98, 102, 107, 112, 125] [15582390743, 11217700229, 2488319201]) .size) .size))) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [93, 98, 103, 112, 125, 162] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [96, 99, 103, 107, 114] [6095744169, 18287232507, 3702401183]) .size) .size))) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [89, 92, 95, 98, 101, 104, 108] []) .size) .size)))))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_9 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨31,1,true⟩, ⟨43,1,false⟩],45,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [122, 147, 198, 340, 1632] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.palette 3 3 [137, 169, 247, 738] [3447773653]) (.prime (.palette 3 3 [136, 163, 229, 589] [1919422331]) (.composite (.composite (.prime (.palette 3 3 [133, 156, 207, 443] [614278397]) (.composite (.prime (.palette 3 3 [131, 150, 187, 346] [2686564161]) (.composite (.composite (.prime (.palette 3 3 [129, 142, 169, 279] [1966395467]) (.composite (.composite (.composite (.prime (.palette 3 3 [126, 136, 157, 232] [4322152179]) (.composite (.prime (.palette 3 3 [125, 134, 150, 206] [2985053463]) (.prime (.palette 3 3 [124, 131, 144, 184] [2630684021]) (.composite (.prime (.palette 3 3 [123, 129, 138, 150] [2450818809]) .size)))))))))))))))))))))))) .size) (.prime (.exponent 6 (.palette 3 3 [119, 137, 172, 264, 885] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [132, 162, 232, 650] [7087644127, 6434101661, 5127016729]) (.prime (.palette 3 3 [131, 156, 214, 519] [1205691409, 3617074227, 8439839863]) (.composite (.composite (.prime (.palette 3 3 [129, 149, 194, 390] [5431374423, 1465292549, 8361959521]) (.composite (.prime (.palette 3 3 [127, 144, 175, 305] [3561675939, 10685027817, 10102900853]) (.composite (.composite (.prime (.palette 3 3 [125, 136, 159, 246] [7820196993, 8631760259, 10254886791]) (.composite (.composite (.composite (.prime (.palette 3 3 [122, 131, 148, 204] [5799361401, 2569253483, 10937868367]) (.composite (.prime (.palette 3 3 [121, 128, 140, 182] [6891064677, 5844363311, 3750960579]) (.palette 3 3 [117, 121, 126, 135, 162] [13871319257, 11956296331, 8126250479])))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [115, 130, 153, 208, 489] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [126, 145, 186, 358] [11837767837, 3238789591, 2178090059]) (.composite (.prime (.palette 3 3 [125, 140, 168, 280] [962759521, 2888278563, 6739316647]) (.composite (.composite (.prime (.palette 3 3 [122, 132, 152, 225] [5612109227, 699070721, 7010250669]) (.composite (.composite (.composite (.prime (.palette 3 3 [120, 127, 141, 187] [14798336339, 12120495097, 6764812613]) (.composite (.prime (.palette 3 3 [119, 124, 135, 167] [13093839863, 7007005669, 10970594241]) (.palette 3 3 [115, 118, 122, 129, 149] [15360012403, 13805523289, 10696545061]))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [113, 122, 136, 161, 259] [1904159941, 5712479823]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [112, 119, 127, 143, 198] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [110, 114, 119, 128, 154] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [108, 110, 113, 117, 125] []) .size) .size))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [104, 117, 138, 175, 277, 1051] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [114, 130, 159, 236, 705] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [125, 150, 207, 518] [13814513091, 4371462473, 4021399637]) (.prime (.palette 3 3 [124, 145, 191, 413] [16229134957, 11615328071, 2387714299]) (.composite (.composite (.prime (.palette 3 3 [122, 139, 173, 311] [12180941659, 18006786577, 11122438013]) (.composite (.prime (.palette 3 3 [120, 133, 156, 243] [16283749367, 11779171301, 2770015169]) (.composite (.composite (.prime (.palette 3 3 [118, 126, 142, 196] [17476939549, 15358741847, 11122346443]) (.composite (.composite (.composite (.prime (.palette 3 3 [116, 121, 132, 163] [3614485813, 10843457439, 6765362291]) (.composite (.prime (.palette 3 3 [114, 119, 125, 145] [12464069361, 320131283, 13104331927]) (.palette 3 3 [111, 114, 116, 121, 129] [16956432661, 13797221183, 7478798227])))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [110, 122, 142, 186, 390] []) .size) (.prime (.exponent 6 (.palette 3 3 [110, 119, 135, 166, 285] [19894301319, 19339761557, 18230682033]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [108, 115, 126, 144, 206] [16892729553, 7063980659]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [107, 112, 118, 127, 158] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [105, 108, 110, 114, 122] []) .size) .size))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [102, 111, 124, 148, 203, 501] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [118, 136, 174, 343] [6884821819]) (.composite (.composite (.prime (.palette 3 3 [116, 130, 158, 258] [1387695933]) (.composite (.prime (.palette 3 3 [115, 125, 142, 202] [4358049409]) (.composite (.composite (.prime (.palette 3 3 [113, 119, 129, 162] [4147556363]) (.composite (.composite (.composite (.prime (.palette 3 3 [110, 114, 120, 135] [1283059891]) (.palette 3 3 [107, 109, 112, 114, 120] [5826163667])))))))))))))) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [115, 129, 156, 251] [50959022779, 15710384177, 13796449053, 47131152531, 41389347159]) (.palette 3 3 [107, 114, 124, 140, 196] [47928958901, 6620192543, 61169343987, 19860577629, 46341347801])))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [112, 121, 135, 181] [55516685569, 18261749507, 17896030983, 54785248521, 53688092949]) (.composite (.composite (.prime (.palette 3 3 [110, 115, 122, 146] [52607068043, 9532896929, 71672861901, 28598690787, 66730278503]) (.palette 3 3 [105, 107, 110, 114, 121] [10947379027, 32842137081, 2487499589, 24382257643, 7462498767])))))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [104, 108, 113, 119, 139] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [114, 127, 151, 237] [6576051007]) (.composite (.prime (.palette 3 3 [112, 122, 136, 185] [4412097451]) (.composite (.composite (.prime (.palette 3 3 [110, 115, 124, 149] [1485549017]) (.palette 3 3 [106, 108, 111, 115, 124] [3115806833]))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [104, 110, 118, 131, 171] [5747211511]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [103, 107, 111, 116, 131] []) .size) .size)))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [109, 117, 129, 166] [30490839851, 10786234753, 52063309357, 32358704259, 75503643271]) (.palette 3 3 [103, 107, 111, 117, 134] [29464878833, 7708351699, 44881582231, 23125055097, 53958461893]))) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [102, 106, 110, 114, 127] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [101, 104, 107, 110, 118] [3291488383]) .size) .size)) .size) .size)))))))))))))))))) .size) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_10 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩],33,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [84, 93, 106, 124, 154, 213, 398, 2369] []) .size) (.composite (.prime (.exponent 3 (.palette 4 3 [83, 91, 101, 116, 137, 180, 296, 1234] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [97, 107, 124, 153, 224, 693] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [117, 138, 191, 465] [3727257819]) (.composite (.prime (.palette 3 3 [115, 135, 176, 375] [3517271463]) (.prime (.palette 3 3 [114, 130, 163, 299] [4925747401]) (.palette 3 3 [104, 112, 124, 147, 225] [4668942673]))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [113, 130, 168, 341] [3474880729]) (.prime (.palette 3 3 [112, 126, 155, 272] [3125760183]) (.composite (.composite (.prime (.palette 3 3 [110, 121, 141, 205] [7932978721]) (.palette 3 3 [103, 108, 116, 127, 160] [5748032559]))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [101, 110, 123, 151, 257] []) .size) (.prime (.exponent 6 (.palette 3 3 [101, 107, 117, 135, 188] [1168089061]) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [104, 110, 117, 136] [5746889329]) (.palette 3 3 [99, 102, 104, 106, 109] [8139078307]))) .size) .size)))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [112, 129, 165, 330] [16242887957, 19997804351, 27507637139]) (.palette 3 3 [102, 111, 124, 153, 263] [4010664147, 12031992441, 28074649029]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [101, 109, 122, 148, 248] []) .size) (.prime (.exponent 6 (.palette 3 3 [100, 106, 116, 132, 182] [11807154033, 4155526739, 20118207511]) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [103, 108, 115, 131] [29081911117, 19643710951, 767310619]) .size)) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [99, 107, 118, 142, 226] []) .size) (.prime (.exponent 6 (.palette 3 3 [98, 104, 112, 126, 165] [26254810639, 10181089837, 12325319273]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [97, 101, 105, 110, 119] [20084299913, 23180822939, 29373868991]) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [92, 97, 102, 110, 123, 156] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [95, 98, 102, 105, 110] [11951149827, 35853449481, 2971763989]) .size) .size))) .size) .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [87, 94, 102, 114, 133, 180, 412] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [105, 119, 147, 263] [21948078561, 29930661283, 9982252327]) (.prime (.palette 3 3 [105, 115, 136, 210] [30202163247, 18779340941, 31847270729]) (.composite (.composite (.prime (.palette 3 3 [103, 110, 123, 158] [17452477289, 16443857467, 14426617823]) (.palette 3 3 [97, 101, 106, 111, 123] [14029878631, 6176061493, 26382001617]))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [96, 103, 113, 132, 198] []) .size) (.prime (.exponent 6 (.palette 3 3 [96, 100, 107, 118, 145] [31397839949, 16028681447, 24372783643]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [94, 97, 100, 102, 104] [17969034363, 11655839089, 41280712541]) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [94, 101, 110, 126, 180] []) .size) (.prime (.exponent 6 (.palette 3 3 [94, 98, 104, 113, 132] [9581161267, 28743483801, 24203540069]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [89, 93, 97, 102, 109, 124] []) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [100, 108, 124, 174] [9333137929]) (.composite (.composite (.prime (.palette 3 3 [98, 104, 112, 131] [6987724063]) .size)))) .size) (.prime (.exponent 6 (.palette 3 3 [93, 97, 103, 111, 127] [123508052551, 104763707093, 67275016177, 48530670719, 68944823251]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [92, 96, 101, 108, 120] [13099425883]) .size) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [90, 94, 98, 103, 109] [12776860709]) .size) .size) .size) .size)) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [86, 92, 100, 111, 129, 172, 377] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [103, 116, 141, 241] [11475810927]) (.prime (.palette 3 3 [102, 112, 130, 192] [2037657729]) (.palette 3 3 [96, 100, 107, 118, 144] [5094716617])))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [94, 101, 110, 127, 181] []) .size) (.prime (.exponent 6 (.palette 3 3 [94, 98, 104, 113, 132] [8616968643]) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [93, 99, 106, 121, 165] []) .size) (.prime (.exponent 6 (.palette 3 3 [92, 96, 101, 108, 120] [15187259069]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [88, 91, 95, 99, 105, 114] []) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [92, 98, 105, 119, 159] []) .size) (.prime (.exponent 6 (.palette 3 3 [92, 95, 100, 106, 116] [40073935337, 23581642171, 38917137759]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [87, 91, 94, 98, 103, 110] []) .size) .size))))) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [80, 84, 88, 93, 100, 111, 133, 213] []) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [88, 92, 97, 106, 127] []) .size) .size)) .size) .size))) .size) .size) .size) .size)))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_11 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨29,1,false⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨29,1,true⟩, ⟨31,1,true⟩],45,7⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨29,1,true⟩],33,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_6,(List.forall_mem_cons.mpr ⟨node_8,(by simp)⟩)⟩) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [118, 146, 199, 322, 797, 10770] []) (.exponent 5 (.palette 3 3 [65, 71, 80, 96, 131, 291] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [116, 142, 187, 286, 631, 6532] []) (.exponent 5 (.prime .primitive (.composite (.prime .primitive .size))) .size)) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))))))))))))))))))))))))) .size) (.prime (.exponent 6 (.palette 3 3 [131, 155, 202, 336, 1434] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.palette 3 3 [129, 133, 135, 138, 139] [2219296131, 6657888393, 6267053717])))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [127, 146, 180, 265, 793] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.palette 3 3 [124, 129, 137, 151, 181] [10680940263, 10235716789, 9345269841]))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [123, 134, 149, 182, 322] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 129, 140, 163, 249] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 4 3 [119, 125, 133, 149, 204] []) .size) (.composite (.prime (.exponent 6 (.prime .primitive (.composite (.prime .primitive .size))) .size) (.prime (.exponent 6 (.palette 3 3 [118, 121, 125, 133, 139] [4190679759, 12572039277, 985523113]) .size) .size)))))))))))))))))))))))))))))) (.exponent 5 (.composite (.prime .primitive .size)) .size)) (.cut 0))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [66, 73, 84, 102, 143, 347] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [65, 71, 79, 91, 113, 210] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [64, 66, 68, 71, 74, 78] []) .size) .size)))))))) .size)) (.cut 1)) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [67, 74, 85, 105, 148, 371] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [66, 72, 80, 93, 117, 225] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [67, 70, 73, 76, 83] [1659601709, 661989767, 2983581243]) .size))) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [60, 64, 70, 77, 87, 107, 188] []) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [59, 63, 66, 70, 75, 83, 104] []) .size) .size)))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_12 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩],25,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨31,1,true⟩, ⟨43,1,false⟩],45,7⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩],33,9⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨29,1,false⟩],31,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_9,(List.forall_mem_cons.mpr ⟨node_10,(List.forall_mem_cons.mpr ⟨node_11,(by simp)⟩)⟩)⟩) (.composite (.composite (.prime (.cut 2) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [97, 112, 135, 176, 264, 558, 5120] []) (.exponent 4 (.palette 4 3 [57, 61, 65, 71, 79, 91, 138] []) .size)) (.composite (.prime (.exponent 4 (.palette 4 3 [95, 109, 129, 161, 226, 435, 2827] []) .size) (.prime (.cut 0) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [103, 115, 135, 170, 264, 961] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [112, 127, 154, 225, 645] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [122, 145, 198, 474] [987765037]) (.prime (.palette 3 3 [121, 140, 183, 378] [1699374499]) (.composite (.composite (.prime (.palette 3 3 [119, 134, 166, 284] [2850126613]) (.composite (.prime (.palette 3 3 [118, 129, 149, 222] [3606074169]) (.palette 3 3 [110, 116, 123, 135, 179] [2727541627]))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [108, 120, 138, 178, 357] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [116, 131, 159, 261] [3802632327]) (.composite (.prime (.palette 3 3 [115, 126, 143, 204] [4591496851]) (.composite (.composite (.prime (.palette 3 3 [113, 119, 130, 164] [3045702097]) (.composite (.composite (.composite (.prime (.palette 3 3 [111, 114, 121, 136] [2567650889]) (.composite (.prime (.palette 3 3 [110, 112, 115, 121] [3192210933]) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [113, 122, 138, 188] [7459888037]) (.palette 3 3 [106, 111, 116, 125, 152] [641939071]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [105, 109, 114, 122, 144] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [103, 105, 107, 109, 112] []) .size) .size))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [100, 109, 121, 144, 195, 458] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [106, 116, 132, 167, 314] []) .size) (.prime (.exponent 6 (.palette 3 3 [105, 113, 125, 149, 230] [617860827, 1853582481, 4325025789]) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [109, 117, 129, 166] [6955522383, 20866567149, 21727146281]) (.composite (.composite (.prime (.palette 3 3 [107, 111, 117, 134] [13454192101, 13401065903, 13294813507]) (.palette 3 3 [103, 105, 107, 109, 111] [11116639389, 6388407767, 23893454923])))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [102, 106, 109, 114, 127] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [98, 104, 111, 123, 145, 217] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [107, 114, 124, 152] [24850623557, 15870936271, 27252028899]) (.palette 3 3 [102, 105, 108, 112, 123] [8769051231, 26307153693, 2702424217]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [101, 104, 106, 109, 117] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [99, 102, 104, 105, 108] []) .size) .size)) .size) .size)))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [92, 99, 109, 123, 148, 212, 572] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [96, 104, 114, 133, 174, 365] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [101, 109, 122, 149, 250] []) .size) (.prime (.exponent 6 (.palette 4 3 [100, 107, 116, 133, 183] [14547023951, 12466825453]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [99, 103, 109, 115, 132] [33418020937, 32850286811, 31714818559]) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [94, 99, 105, 114, 129, 172] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [97, 101, 106, 110, 121] [893638723, 2680916169, 6255471061]) .size) .size))) .size) .size))))))) .size) (.prime (.exponent 4 (.palette 3 3 [90, 94, 100, 109, 121, 146, 242] []) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [97, 102, 109, 121, 152] [11940422377]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [95, 98, 102, 105, 110] [5747904319]) .size) .size)))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [95, 98, 101, 103, 107] [115033169257, 95705536571, 57050271199, 37722638513, 46453827997]) .size) .size))) .size) .size))) .size) .size)))))))))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [59, 63, 68, 74, 84, 100, 165] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [58, 61, 65, 68, 71, 78, 91] []) .size) .size))))) .size)) (.cut 1))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_13 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨23,1,true⟩, ⟨29,1,true⟩, ⟨37,1,false⟩],39,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [109, 132, 171, 253, 525, 4521] []) (.exponent 5 (.prime (.palette 3 3 [62, 67, 73, 82, 110] [1337023989]) .size) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [128, 160, 224, 430, 2766] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [125, 151, 205, 360, 1831] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [123, 146, 190, 311, 1329] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [142, 178, 280, 993] [803425827]) (.composite (.prime (.palette 3 3 [139, 173, 257, 801] [3924031759]) (.prime (.palette 3 3 [138, 167, 238, 639] [3596585953]) (.composite (.composite (.prime (.palette 3 3 [136, 160, 216, 481] [935428871]) (.composite (.prime (.palette 3 3 [134, 154, 194, 376] [1035427603]) (.composite (.composite (.prime (.palette 3 3 [132, 146, 176, 303] [2453912401]) (.composite (.composite (.composite (.prime (.palette 3 3 [129, 140, 164, 252] [2292907977]) (.composite (.prime (.palette 3 3 [128, 137, 156, 224] [1844428149]) (.prime (.palette 3 3 [127, 135, 150, 200] [2977702383]) (.composite (.prime (.palette 3 3 [126, 132, 143, 162] [1703489467]) .size))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [136, 168, 246, 729] [2130956657]) (.prime (.palette 3 3 [135, 162, 227, 582] [1469518239]) (.composite (.composite (.prime (.palette 3 3 [133, 155, 206, 438] [2360967033]) (.composite (.prime (.palette 3 3 [131, 149, 186, 342] [1769826669]) (.composite (.composite (.prime (.palette 3 3 [129, 142, 168, 276] [3728006703]) (.composite (.composite (.composite (.prime (.palette 3 3 [126, 136, 156, 229] [2694388151]) (.composite (.prime (.palette 3 3 [125, 133, 149, 204] [931365387]) (.prime (.palette 3 3 [124, 131, 143, 182] [2110024849]) (.composite (.prime (.palette 3 3 [123, 128, 137, 148] [4376300741]) .size)))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [118, 133, 159, 221, 549] []) .size) (.prime (.exponent 6 (.palette 3 3 [117, 130, 151, 197, 402] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [126, 141, 171, 290] [255364937]) (.composite (.composite (.prime (.palette 3 3 [123, 134, 155, 234] [3089611939]) (.composite (.composite (.composite (.prime (.palette 3 3 [121, 129, 144, 194] [3261948043]) (.composite (.prime (.palette 3 3 [120, 126, 137, 173] [1799505871]) (.palette 3 3 [116, 119, 124, 132, 154] [478540971])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [114, 122, 132, 151, 222] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [113, 117, 123, 136, 172] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [111, 114, 118, 124, 141] []) .size) .size))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [107, 123, 148, 199, 344, 1675] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [105, 117, 139, 177, 280, 1078] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [103, 114, 131, 161, 239, 723] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [125, 149, 206, 514] [4037906071]) (.prime (.palette 3 3 [124, 144, 191, 410] [1632924377]) (.composite (.composite (.prime (.palette 3 3 [121, 138, 173, 308] [2294126799]) (.composite (.prime (.palette 3 3 [120, 133, 156, 241] [5397300347]) (.composite (.composite (.prime (.palette 3 3 [118, 126, 141, 194] [6078929609]) (.composite (.composite (.composite (.prime (.palette 3 3 [115, 121, 131, 161] [2827678593]) (.composite (.prime (.palette 3 3 [114, 118, 125, 144] [3759803341]) (.palette 3 3 [111, 114, 116, 120, 128] [1341658081])))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [110, 122, 141, 185, 387] []) .size) (.prime (.exponent 6 (.palette 3 3 [109, 119, 134, 165, 283] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [115, 126, 143, 204] [6679080831]) (.composite (.composite (.prime (.palette 3 3 [113, 119, 130, 165] [3030829557]) (.composite (.composite (.composite (.prime (.palette 3 3 [111, 114, 121, 137] [6467455309]) (.composite (.prime (.palette 3 3 [110, 112, 115, 122] [2237189673]) .size))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [107, 112, 117, 127, 157] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [105, 107, 110, 114, 121] []) .size) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [108, 119, 137, 177, 352] []) .size) (.prime (.exponent 6 (.palette 3 3 [107, 116, 130, 158, 258] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [112, 122, 137, 186] [51452673]) (.composite (.composite (.prime (.palette 3 3 [110, 116, 124, 150] [2566158731]) (.composite (.composite (.composite (.prime (.palette 3 3 [108, 111, 115, 125] [6562909747]) .size))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [105, 109, 114, 121, 143] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [103, 105, 106, 108, 110] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [100, 106, 114, 128, 153, 243] []) .size) (.prime (.exponent 5 (.palette 3 3 [99, 104, 110, 118, 131, 171] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [101, 105, 108, 111, 121] []) .size) .size)) .size) .size))))))))))))))))))))) (.exponent 4 (.palette 3 3 [56, 60, 64, 69, 76, 86, 122] []) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_14 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨23,1,true⟩, ⟨29,1,true⟩, ⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.composite (.composite (.composite (.composite (.prime .primitive .size)))))))))))))))))))))))))))))))))))))))))) .primitive) (.composite (.prime (.exponent 6 (.palette 3 3 [137, 174, 250, 507, 3837] []) (.exponent 6 (.palette 3 3 [63, 66, 69, 73, 81] []) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [134, 164, 229, 424, 2540] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [131, 159, 212, 366, 1844] []) .size) (.prime (.exponent 6 (.palette 3 3 [130, 154, 199, 329, 1377] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [126, 145, 177, 260, 762] []) .size) (.prime (.exponent 6 (.palette 3 3 [125, 141, 168, 232, 557] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime (.palette 3 3 [131, 143, 170, 270] [1638873479]) (.composite (.prime (.palette 3 3 [130, 141, 161, 240] [977265563]) (.prime (.palette 3 3 [129, 138, 155, 214] [1543405121]) (.composite (.prime (.palette 3 3 [128, 135, 148, 174] [2788205109]) (.palette 3 3 [123, 127, 133, 136, 142] [770100263]))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [122, 132, 147, 178, 309] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [120, 127, 138, 160, 239] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [118, 123, 131, 146, 195] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [117, 122, 127, 137, 168] []) .size) (.prime (.exponent 6 (.palette 3 3 [117, 120, 124, 130, 133] [265188879]) .size) .size))))))))))))))))))))))))))))))))) (.exponent 5 (.palette 3 3 [62, 68, 77, 90, 119, 240] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [112, 137, 179, 268, 573, 5396] []) (.exponent 5 (.prime (.palette 3 3 [65, 70, 77, 89, 131] [1260077943]) (.composite (.prime (.palette 3 3 [64, 67, 70, 75, 84] [1152837267]) .size))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [133, 167, 238, 470, 3302] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [130, 158, 218, 393, 2186] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [127, 153, 201, 340, 1587] []) .size) (.prime (.exponent 6 (.palette 3 3 [126, 148, 189, 306, 1185] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime (.palette 3 3 [137, 158, 203, 409] [438150943]) (.composite (.composite (.prime (.palette 3 3 [135, 150, 184, 329] [2491313621]) (.composite (.composite (.composite (.prime (.palette 3 3 [132, 144, 171, 274] [2094751277]) (.composite (.prime (.palette 3 3 [130, 141, 163, 244] [543589769]) (.prime (.palette 3 3 [130, 139, 156, 218] [605019243]) (.composite (.prime (.palette 3 3 [128, 136, 149, 176] [3631320167]) (.prime (.palette 3 3 [128, 133, 137, 144] [3394635041]) .size))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [122, 139, 169, 241, 655] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [136, 160, 215, 480] [137474608929]) .size) (.composite (.prime (.palette 3 3 [134, 154, 194, 375] [1459633717]) (.composite (.composite (.prime (.palette 3 3 [132, 146, 176, 302] [3899676359]) (.composite (.composite (.composite (.prime (.palette 3 3 [129, 140, 164, 251] [1789646223]) (.composite (.prime (.palette 3 3 [128, 137, 156, 223] [121020931]) (.prime (.palette 3 3 [127, 135, 150, 200] [3682968057]) (.composite (.prime (.palette 3 3 [126, 132, 143, 162] [717496653]) .size))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [131, 150, 187, 346] [788415699]) (.composite (.composite (.prime (.palette 3 3 [129, 142, 169, 279] [1911377553]) (.composite (.composite (.composite (.prime (.palette 3 3 [126, 136, 157, 232] [1483959561]) (.composite (.prime (.palette 3 3 [125, 134, 150, 206] [1338824117]) (.prime (.palette 3 3 [124, 131, 144, 184] [3218302639]) (.palette 3 3 [120, 123, 129, 138, 150] [17191017]))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [119, 128, 140, 165, 266] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [117, 123, 131, 148, 206] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [115, 119, 125, 135, 168] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [114, 117, 121, 127, 144] []) .size) .size))))))))))))))))))))))))))))) (.exponent 5 (.palette 3 3 [59, 62, 65, 67, 71, 76] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 3 [110, 127, 155, 211, 376, 2000] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [108, 122, 145, 188, 306, 1287] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [106, 118, 137, 170, 261, 863] []) .size) (.prime (.exponent 5 (.palette 3 3 [105, 115, 130, 159, 225, 614] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [112, 125, 145, 193, 420] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [121, 138, 172, 308] [4374260761]) (.composite (.prime (.palette 3 3 [120, 133, 156, 240] [2661079693]) (.composite (.composite (.prime (.palette 3 3 [118, 126, 141, 194] [800373391]) (.composite (.composite (.composite (.prime (.palette 3 3 [115, 121, 131, 161] [5555122967]) (.composite (.prime (.palette 3 3 [114, 118, 125, 143] [5458580459]) (.palette 3 3 [111, 114, 116, 120, 128] [2649889719]))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [118, 129, 149, 222] [2955968571]) (.palette 3 3 [110, 116, 123, 135, 179] [2691797793]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [108, 114, 121, 132, 170] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 110, 113, 119, 132] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [103, 110, 120, 135, 167, 290] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [115, 126, 143, 204] [2289362409]) (.composite (.composite (.prime (.palette 3 3 [113, 119, 130, 164] [4360283523]) (.composite (.composite (.composite (.prime (.palette 3 3 [111, 114, 121, 136] [2185798251]) (.composite (.prime (.palette 3 3 [110, 112, 115, 121] [3115980847]) .size))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [107, 112, 117, 127, 156] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [105, 107, 110, 114, 121] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [105, 109, 114, 122, 144] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [103, 105, 107, 109, 112] []) .size) .size))))) .size) .size)))))))))))))))))))))))) (.exponent 4 (.palette 3 3 [59, 64, 71, 80, 96, 130, 287] []) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_15 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨23,1,true⟩, ⟨31,1,true⟩, ⟨37,1,false⟩],39,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [108, 130, 168, 247, 507, 4229] []) (.exponent 5 (.prime (.palette 3 3 [62, 66, 71, 79, 103] [6076037813, 2003132447]) .size) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.palette 3 3 [143, 171, 238, 584] [502489615]) (.composite (.prime (.palette 3 3 [141, 164, 214, 457] [78914235]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [138, 156, 194, 368] []) .size) (.composite (.composite (.composite (.prime (.palette 3 3 [135, 150, 181, 306] [477588033]) (.composite (.prime (.palette 3 3 [134, 147, 172, 272] [2493427597]) (.prime (.palette 3 3 [133, 144, 165, 243] [2251923383]) (.composite (.prime (.palette 3 3 [132, 141, 158, 197] [2415565859]) (.prime (.palette 3 3 [131, 139, 145, 161] [120910469]) .size))))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [124, 149, 201, 348, 1713] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [144, 186, 301, 1243] [3888806529]) (.composite (.composite (.prime (.palette 3 3 [140, 176, 275, 960] [1932688127]) (.composite (.prime (.palette 3 3 [138, 171, 253, 775] [1298590939]) (.prime (.palette 3 3 [137, 165, 234, 618] [3363067093]) (.composite (.composite (.prime (.palette 3 3 [135, 158, 212, 465] [1481772851]) (.composite (.prime (.palette 3 3 [133, 152, 191, 364] [3307317423]) (.composite (.composite (.prime (.palette 3 3 [131, 145, 173, 293] [1082509061]) (.composite (.composite (.composite (.prime (.palette 3 3 [128, 139, 161, 244] [1377664477]) (.composite (.prime (.exponent 7 (.palette 3 3 [127, 136, 153, 217] []) .size) (.prime (.palette 3 3 [126, 133, 148, 194] [10157883]) (.composite (.prime (.palette 3 3 [125, 131, 141, 157] [1713585527]) .size)))))))))))))))))))))))) .size) (.prime (.exponent 6 (.palette 3 3 [120, 139, 174, 270, 929] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [134, 164, 238, 682] [12716404785, 9974435987]) (.prime (.palette 3 3 [133, 159, 220, 544] [9859296991, 1403112605]) (.composite (.composite (.prime (.palette 3 3 [130, 152, 199, 409] [5365740601, 2009832619]) (.composite (.prime (.palette 3 3 [129, 146, 179, 320] [7822791981, 9380986759]) (.composite (.composite (.prime (.palette 3 3 [127, 139, 163, 258] [13943394159, 13655404109]) (.composite (.composite (.composite (.prime (.palette 3 3 [124, 133, 151, 214] [594034935, 1782104805]) (.composite (.prime (.palette 3 3 [123, 130, 144, 191] [11310399563, 5756420321]) (.prime (.palette 3 3 [122, 128, 138, 170] [12321717073, 8790372851]) (.palette 3 3 [118, 121, 125, 132, 138] [1271831959, 3815495877]))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [116, 131, 156, 213, 514] []) .size) (.prime (.exponent 6 (.palette 3 3 [116, 128, 148, 191, 376] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [124, 138, 165, 271] [11050596361, 4991003]) (.composite (.composite (.prime (.palette 3 3 [121, 131, 150, 219] [2856893667, 8570681001]) (.composite (.composite (.composite (.prime (.palette 3 3 [119, 126, 139, 182] [2108694219, 6326082657]) (.composite (.prime (.palette 3 3 [118, 123, 132, 162] [13347602703, 6896010029]) (.palette 3 3 [114, 117, 121, 127, 144] [5662550763, 414253249])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [113, 120, 129, 146, 208] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [111, 115, 121, 131, 161] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [109, 112, 115, 119, 132] []) .size) .size))))))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [121, 146, 195, 333, 1567] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [119, 140, 180, 288, 1138] []) .size) (.prime (.exponent 6 (.palette 3 3 [118, 136, 169, 259, 849] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [131, 160, 227, 624] [1305275679]) (.prime (.palette 3 3 [130, 154, 210, 498] [357255377]) (.composite (.composite (.prime (.palette 3 3 [128, 147, 190, 375] [3637173143]) (.composite (.prime (.palette 3 3 [126, 142, 172, 293] [1116561123]) (.composite (.composite (.prime (.palette 3 3 [124, 134, 156, 236] [3746526529]) (.composite (.composite (.composite (.prime (.palette 3 3 [121, 129, 145, 196] [2856611385]) (.composite (.prime (.palette 3 3 [120, 126, 138, 174] [4721545509]) (.prime (.palette 3 3 [119, 124, 132, 156] [1148427263]) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [114, 128, 151, 204, 470] []) .size) (.prime (.exponent 6 (.palette 3 3 [114, 125, 143, 182, 344] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [121, 134, 158, 248] [5005437127]) (.composite (.composite (.prime (.palette 3 3 [119, 127, 143, 200] [4058551309]) (.composite (.composite (.composite (.prime (.palette 3 3 [116, 122, 133, 166] [4345133733]) (.composite (.prime (.palette 3 3 [115, 120, 127, 148] [3039315361]) (.prime (.palette 3 3 [114, 117, 122, 132] [54721587]) .size)))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [111, 117, 125, 140, 190] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [109, 113, 117, 125, 148] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 109, 112, 114, 120] []) .size) .size))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [103, 116, 136, 173, 271, 1009] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [113, 129, 157, 231, 677] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [124, 148, 203, 497] [4274034691]) (.prime (.palette 3 3 [123, 143, 187, 396] [1174551597]) (.composite (.composite (.prime (.palette 3 3 [120, 137, 170, 298] [2463283099]) (.composite (.prime (.palette 3 3 [119, 131, 153, 233] [4427590967]) (.composite (.composite (.prime (.palette 3 3 [117, 125, 139, 188] [531709149]) (.composite (.composite (.composite (.prime (.palette 3 3 [114, 119, 129, 156] [2666319093]) (.composite (.prime (.palette 3 3 [113, 117, 123, 139] [4716308401]) .size))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [109, 121, 140, 182, 374] []) .size) (.prime (.exponent 6 (.palette 3 3 [109, 118, 133, 163, 274] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [114, 124, 141, 198] [7307169291]) (.composite (.composite (.prime (.palette 3 3 [112, 118, 128, 159] [1905168377]) (.palette 3 3 [107, 110, 113, 119, 132] [3825995153])))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [106, 111, 116, 125, 152] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [104, 107, 109, 112, 117] []) .size) .size))))))))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [101, 110, 123, 146, 199, 481] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [107, 117, 134, 171, 329] []) .size) (.prime (.exponent 6 (.palette 3 3 [106, 114, 127, 153, 241] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [104, 111, 119, 132, 174] [14293321107, 17266528441]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [103, 107, 111, 117, 133] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [99, 105, 113, 125, 148, 227] []) .size) (.prime (.exponent 5 (.palette 3 3 [98, 102, 108, 116, 127, 160] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [100, 103, 105, 108, 113] []) .size) .size)) .size) .size))))))))))))))))))))) (.exponent 4 (.palette 3 3 [56, 59, 63, 68, 74, 83, 114] []) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_16 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨23,1,true⟩, ⟨37,1,false⟩],39,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [90, 102, 120, 147, 199, 362, 1957] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [114, 134, 175, 283, 1130] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [111, 129, 162, 244, 820] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [125, 152, 220, 612] [2067118265]) (.composite (.prime (.palette 3 3 [124, 148, 202, 494] [3036101821]) (.prime (.palette 3 3 [123, 142, 187, 394] [1809242899]) (.composite (.composite (.prime (.palette 3 3 [120, 136, 169, 296] [3053822757]) (.composite (.prime (.palette 3 3 [119, 131, 153, 232] [2210268297]) (.composite (.composite (.prime (.palette 3 3 [117, 124, 138, 187] [4298204771]) (.composite (.composite (.composite (.prime (.palette 3 3 [114, 119, 129, 155] [765721675]) (.composite (.prime (.palette 3 3 [113, 117, 122, 138] [2897322127]) .size)))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [121, 143, 193, 450] [2832237251]) (.prime (.palette 3 3 [120, 138, 178, 359] [3623042413]) (.composite (.composite (.prime (.palette 3 3 [117, 132, 161, 270] [1475500123]) (.composite (.prime (.palette 3 3 [116, 127, 146, 211] [5138398455]) (.composite (.composite (.prime (.palette 3 3 [114, 121, 132, 170] [914000413]) (.palette 3 3 [108, 112, 116, 123, 141] [3865396245])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [107, 118, 135, 173, 339] []) .size) (.prime (.exponent 6 (.palette 3 3 [107, 115, 128, 155, 248] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [111, 120, 134, 179] [4940049099]) (.composite (.composite (.prime (.palette 3 3 [109, 114, 122, 144] [1068870713]) (.composite (.composite (.composite (.prime (.palette 3 3 [107, 109, 113, 120] [5935650161]) .size))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [104, 108, 112, 119, 137] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [98, 109, 126, 155, 230, 727] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [118, 141, 196, 488] [6653820277]) (.composite (.prime (.palette 3 3 [117, 137, 180, 394] [4922156009]) (.prime (.palette 3 3 [116, 132, 167, 314] [4897271463]) (.composite (.composite (.prime (.palette 3 3 [114, 126, 151, 236] [663882161]) (.composite (.prime (.palette 3 3 [112, 121, 136, 185] [5951474693]) (.composite (.composite (.prime (.palette 3 3 [110, 115, 123, 149] [7805234871]) (.composite (.composite (.composite (.prime (.palette 3 3 [108, 110, 115, 124] [7658065407]) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [114, 132, 172, 358] [3360497047]) (.prime (.palette 3 3 [113, 128, 159, 286] [6766153689]) (.composite (.composite (.prime (.palette 3 3 [111, 122, 144, 215] [1682783183]) (.composite (.prime (.palette 3 3 [110, 118, 130, 168] [7436070779]) (.composite (.composite (.prime (.palette 3 3 [108, 112, 118, 135] [3175487433]) (.palette 3 3 [104, 105, 107, 109, 112] [870597857])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [102, 112, 125, 155, 270] []) .size) (.prime (.exponent 6 (.palette 3 3 [102, 109, 119, 138, 197] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [100, 105, 111, 120, 142] [2429785901]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [99, 102, 104, 106, 109] []) .size) .size)))))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [113, 131, 169, 346] [14401025435, 15908759761]) (.prime (.palette 3 3 [112, 126, 156, 276] [26718898197, 25568061503]) (.composite (.composite (.prime (.palette 3 3 [110, 121, 142, 208] [22616628723, 13261253081]) (.composite (.prime (.palette 3 3 [109, 116, 128, 162] [9359324783, 783657805]) (.composite (.composite (.prime (.palette 3 3 [107, 110, 116, 131] [12715169349, 10851191503]) (.palette 3 3 [103, 105, 106, 108, 109] [12583093757, 10454964727])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [102, 111, 124, 152, 261] []) .size) (.prime (.exponent 6 (.palette 3 3 [101, 108, 118, 136, 191] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [100, 104, 110, 118, 138] [15732262553, 15085827019]) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [100, 108, 120, 145, 237] []) .size) (.prime (.exponent 6 (.palette 3 3 [99, 105, 114, 129, 174] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [98, 102, 107, 112, 125] [18420372199, 20042643637]) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [93, 98, 104, 112, 126, 164] []) .size) (.prime (.exponent 5 (.palette 3 3 [93, 96, 100, 104, 107, 115] []) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [96, 107, 123, 151, 220, 665] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [95, 104, 116, 137, 187, 446] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [111, 127, 162, 317] [9433838805]) (.prime (.palette 3 3 [110, 123, 150, 253] [4280755323]) (.palette 3 3 [101, 108, 118, 135, 190] [4813752083])))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [100, 108, 120, 145, 238] []) .size) (.prime (.exponent 6 (.palette 3 3 [99, 105, 114, 130, 174] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [98, 102, 107, 113, 126] [2870535991]) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [98, 106, 117, 139, 217] []) .size) (.prime (.exponent 6 (.palette 3 3 [97, 103, 111, 124, 159] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [96, 100, 104, 107, 115] [10298627913]) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [92, 96, 101, 109, 120, 150] []) .size) (.prime (.exponent 5 (.palette 3 3 [91, 94, 97, 101, 103, 105] []) .size) .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [87, 93, 101, 112, 131, 176, 396] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [97, 104, 118, 144, 252] [764598951]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [95, 102, 112, 130, 190] []) .size) (.prime (.exponent 6 (.palette 3 3 [95, 99, 106, 116, 139] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [94, 100, 108, 124, 173] []) .size) (.prime (.exponent 6 (.palette 3 3 [93, 97, 103, 110, 126] []) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [88, 92, 96, 101, 107, 119] []) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [93, 99, 107, 122, 167] []) .size) (.prime (.exponent 6 (.palette 3 3 [92, 96, 101, 109, 122] []) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [88, 91, 95, 99, 105, 115] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [87, 90, 93, 96, 101, 105] []) .size) .size)) .size) .size))))))))))))))) .size) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_17 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨23,1,true⟩, ⟨31,1,false⟩],33,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨23,1,true⟩, ⟨31,1,true⟩, ⟨37,1,false⟩],39,7⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_15,(by simp)⟩) (.exponent 3 (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 4 (.palette 3 3 [93, 105, 124, 154, 212, 395, 2335] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [118, 140, 185, 309, 1348] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [115, 135, 171, 267, 979] []) .size) (.prime (.exponent 6 (.palette 3 3 [114, 131, 161, 240, 731] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [126, 152, 211, 537] [5186181105]) (.prime (.palette 3 3 [125, 146, 195, 428] [1956447007]) (.composite (.composite (.prime (.palette 3 3 [123, 140, 176, 322] [5336742393]) (.composite (.prime (.palette 3 3 [121, 135, 159, 252] [1863658989]) (.composite (.composite (.prime (.palette 3 3 [119, 128, 144, 203] [3004301231]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [117, 123, 134, 169] []) .size) (.composite (.prime (.palette 3 3 [115, 120, 128, 150] [2764810635]) (.prime (.palette 3 3 [115, 118, 123, 134] [3402177297]) .size)))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [111, 123, 144, 189, 404] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [120, 136, 169, 296] [3657789651]) (.composite (.prime (.palette 3 3 [119, 131, 152, 231] [5192448719]) (.composite (.composite (.prime (.palette 3 3 [117, 124, 138, 186] [998465125]) (.palette 3 3 [110, 114, 119, 128, 155] [4949659933]))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [116, 128, 147, 214] [1562905033]) (.composite (.composite (.prime (.palette 3 3 [114, 121, 133, 172] [5299511331]) (.palette 3 3 [109, 112, 116, 123, 143] [4112198699])))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [108, 113, 119, 130, 164] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [106, 109, 111, 116, 127] []) .size) .size))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [101, 112, 131, 165, 251, 868] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [109, 124, 149, 214, 582] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [119, 141, 188, 428] [2321744589]) (.prime (.palette 3 3 [118, 136, 174, 341] [2664404483]) (.composite (.composite (.prime (.palette 3 3 [116, 130, 157, 257] [1335804341]) (.composite (.prime (.palette 3 3 [115, 125, 142, 201] [6184595033]) (.palette 3 3 [107, 113, 119, 129, 162] [1726727899]))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [106, 117, 133, 169, 322] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [114, 126, 151, 235] [5895122279]) (.palette 3 3 [105, 112, 121, 136, 184] [5802836681])))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [110, 118, 131, 170] [8518988869]) (.palette 3 3 [104, 108, 112, 118, 137] [525906527]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [103, 107, 110, 116, 130] []) .size) .size)))))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [99, 107, 118, 139, 185, 414] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [103, 113, 127, 158, 283] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [110, 121, 141, 207] [8803505237, 26410515711]) (.composite (.prime (.palette 3 3 [109, 116, 128, 162] [15320204665, 18527277163]) (.composite (.composite (.prime (.palette 3 3 [107, 110, 116, 130] [9972025523, 2482739737]) .size)))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [101, 106, 113, 123, 150] [6499044413, 19497133239]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [100, 103, 106, 108, 115] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [96, 102, 108, 119, 137, 196] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [99, 104, 110, 117, 137] [5666148927, 16998446781]) .size) .size))) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [99, 110, 128, 160, 240, 794] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [98, 107, 121, 145, 205, 533] []) .size) (.prime (.exponent 5 (.palette 3 3 [97, 105, 116, 135, 177, 378] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [102, 110, 124, 152, 259] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [108, 117, 135, 190] [9835924539]) (.composite (.prime (.palette 3 3 [106, 113, 122, 148] [3472600663]) (.palette 3 3 [101, 104, 107, 111, 119] [8904607285])))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [104, 110, 117, 137] [9969713537]) (.palette 3 3 [99, 102, 104, 106, 110] [7856307411]))) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [95, 100, 106, 115, 131, 179] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [98, 102, 107, 112, 126] [9995809649]) .size) .size))) .size) .size))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [89, 96, 105, 117, 139, 193, 472] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [93, 100, 109, 125, 158, 301] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [97, 104, 115, 135, 206] []) .size) (.prime (.exponent 6 (.palette 3 3 [96, 102, 109, 121, 151] [9756521089]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [95, 98, 102, 105, 109] [11605018983]) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [91, 95, 100, 107, 117, 142] []) .size) .size)))))) .size) (.prime (.exponent 4 (.palette 3 3 [87, 91, 96, 103, 113, 133, 200] []) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [89, 93, 97, 102, 110, 125] []) .size) .size)) .size) .size)))))))))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [61, 65, 71, 78, 91, 136] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [63, 66, 69, 74, 83] []) .size) .size)) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [56, 59, 62, 65, 67, 71, 75] []) .size) .size))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_18 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨23,1,true⟩],25,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨23,1,true⟩, ⟨29,1,true⟩, ⟨37,1,false⟩],39,7⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨23,1,true⟩, ⟨29,1,true⟩, ⟨31,1,false⟩],33,7⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨23,1,true⟩, ⟨37,1,false⟩],39,8⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨23,1,true⟩, ⟨31,1,false⟩],33,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_13,(List.forall_mem_cons.mpr ⟨node_14,(List.forall_mem_cons.mpr ⟨node_16,(List.forall_mem_cons.mpr ⟨node_17,(by simp)⟩)⟩)⟩)⟩) (.composite (.composite (.prime (.exponent 3 (.prime (.cut 1) (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 4 (.palette 3 3 [93, 106, 126, 156, 216, 409, 2496] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [104, 119, 143, 190, 319, 1441] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [102, 114, 133, 168, 260, 928] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [100, 111, 126, 153, 221, 622] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [120, 142, 191, 442] [6625456889]) (.prime (.palette 3 3 [119, 137, 177, 353] [3196956823]) (.composite (.composite (.prime (.palette 3 3 [117, 131, 160, 265] [6863728961]) (.composite (.prime (.palette 3 3 [116, 126, 144, 207] [5061788373]) (.composite (.composite (.prime (.palette 3 3 [114, 120, 131, 167] [3590678951]) (.palette 3 3 [108, 111, 115, 122, 139] [3530971919])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [107, 118, 135, 172, 333] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [114, 128, 153, 243] [7150399979]) (.composite (.prime (.palette 3 3 [113, 123, 138, 190] [307761607]) (.composite (.composite (.prime (.palette 3 3 [111, 116, 125, 153] [7752194829]) (.palette 3 3 [106, 109, 112, 116, 127] [2094761861]))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [111, 119, 133, 176] [923504529]) (.palette 3 3 [104, 109, 113, 120, 142] [598600707]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [103, 108, 112, 118, 135] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [105, 115, 130, 164, 303] []) .size) (.prime (.exponent 6 (.palette 3 3 [104, 112, 124, 146, 222] [4556571643]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [103, 108, 116, 127, 160] [5565510781]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [102, 105, 108, 112, 123] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [97, 103, 110, 121, 142, 209] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [101, 106, 113, 121, 147] [5511353599]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [100, 103, 105, 107, 113] []) .size) .size))))) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [92, 100, 112, 131, 163, 249, 849] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [90, 97, 106, 119, 142, 199, 505] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [89, 94, 101, 111, 128, 163, 322] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [98, 105, 116, 137, 213] []) .size) (.prime (.exponent 6 (.palette 3 3 [97, 102, 110, 123, 156] [2956482909]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [96, 99, 103, 106, 113] [1954983403]) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [92, 96, 101, 108, 119, 147] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [94, 97, 100, 102, 103] [137266297]) .size))) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [90, 94, 99, 105, 114, 134] []) .size) .size)) .size) .size))))))))))))))))))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime (.exponent 6 (.palette 3 3 [70, 75, 81, 94, 132] [42567679411]) .size) (.composite (.composite (.prime (.palette 3 3 [68, 71, 74, 78, 87] [2420735491, 3161231881]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [64, 69, 77, 87, 106, 186] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 3 [68, 72, 77, 87, 113] [3321379679, 467145245]) (.palette 3 3 [63, 66, 68, 71, 73, 75] [4152944241, 2961838931]))) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [62, 67, 73, 82, 97, 155] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 3 [65, 69, 73, 79, 95] [151853613, 455560839]) .size)) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [58, 61, 64, 67, 70, 75, 86] []) .size) .size)))))) .size)) (.prime (.cut 3) (.composite (.composite (.prime (.cut 2) (.composite (.prime (.exponent 3 (.palette 3 3 [81, 88, 98, 111, 131, 169, 269, 1019] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [94, 103, 118, 143, 204, 572] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [92, 101, 111, 130, 174, 384] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [98, 106, 121, 150, 273] [1445130941]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [97, 104, 114, 135, 205] []) .size) (.prime (.exponent 6 (.palette 3 3 [96, 101, 109, 120, 150] [9142258111]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [95, 98, 102, 104, 108] [4828206169]) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [95, 102, 111, 129, 187] []) .size) (.prime (.exponent 6 (.palette 3 3 [95, 99, 105, 115, 137] [2446696641]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [90, 93, 98, 103, 112, 129] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [85, 91, 98, 108, 125, 164, 340] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [94, 101, 112, 134, 217] [1979044329]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [93, 98, 106, 120, 163] []) .size) (.prime (.exponent 6 (.palette 3 3 [92, 96, 101, 107, 119] [7123836451]) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [91, 96, 103, 115, 149] []) .size) (.prime (.exponent 6 (.palette 3 3 [90, 94, 98, 102, 109] [6598781533]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [86, 89, 92, 96, 99, 103] []) .size) .size)))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [90, 95, 102, 113, 144] []) .size) (.prime (.exponent 6 (.palette 3 3 [90, 93, 96, 101, 105] [16059638537, 48178915611]) .size) .size))) .size) .size))) .size) .size))))))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [84, 89, 96, 106, 121, 156, 311] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [83, 87, 92, 98, 109, 128, 199] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [89, 93, 99, 108, 131] []) .size) .size)) .size) .size))) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [78, 81, 85, 90, 95, 105, 121, 176] []) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [85, 88, 91, 96, 105] []) .size) .size)) .size) .size))) .size) .size) .size) .size)))))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_19 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨29,1,true⟩, ⟨31,1,true⟩, ⟨37,1,false⟩],39,7⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [104, 124, 159, 229, 452, 3354] []) (.exponent 5 (.prime (.palette 3 3 [59, 62, 66, 70, 81] [5728084959, 7043641757]) .size) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [149, 203, 370, 2052] [3056317047]) (.composite (.composite (.prime (.exponent 7 (.palette 3 3 [145, 193, 329, 1532] []) .size) (.prime (.palette 3 3 [144, 185, 300, 1238] [1093241951]) (.composite (.composite (.prime (.palette 3 3 [140, 176, 274, 956] [2355842593]) (.composite (.prime (.palette 3 3 [138, 171, 253, 771] [2514904261]) (.prime (.exponent 7 (.palette 3 3 [137, 165, 234, 615] []) .size) (.composite (.composite (.prime (.palette 3 3 [134, 158, 212, 463] [2627362669]) (.composite (.prime (.palette 3 3 [133, 152, 191, 362] [3748739697]) (.composite (.composite (.prime (.palette 3 3 [131, 144, 173, 292] [3123579739]) (.composite (.composite (.composite (.prime (.palette 3 3 [128, 138, 161, 242] [3207684483]) (.composite (.prime (.palette 3 3 [126, 136, 153, 216] [1234600551]) (.prime (.palette 3 3 [126, 133, 147, 193] [3986269797]) (.composite (.prime (.palette 3 3 [125, 131, 141, 156] [1630045353]) .size)))))))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [118, 140, 186, 310, 1358] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 3 [136, 172, 268, 986] [3012788803]) (.composite (.composite (.prime (.palette 3 3 [132, 163, 245, 761] [4211711549]) (.composite (.prime (.palette 3 3 [130, 159, 225, 614] [1494257873]) (.prime (.palette 3 3 [130, 153, 208, 490] [1524267071]) (.composite (.composite (.prime (.palette 3 3 [127, 147, 189, 369] [425109977]) (.composite (.prime (.palette 3 3 [125, 141, 170, 288] [3337415501]) (.composite (.composite (.prime (.palette 3 3 [123, 134, 154, 232] [1715786447]) (.composite (.composite (.composite (.prime (.palette 3 3 [121, 128, 143, 193] [1414097239]) (.composite (.prime (.palette 3 3 [119, 126, 137, 172] [281232683]) (.prime (.palette 3 3 [119, 123, 131, 153] [3544190961]) .size)))))))))))))))))))))) .size) (.prime (.exponent 6 (.palette 3 3 [115, 131, 161, 241, 736] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [126, 152, 212, 541] [5592033107, 16776099321]) (.prime (.palette 3 3 [126, 147, 196, 432] [12434276829, 2084357527]) (.composite (.composite (.prime (.palette 3 3 [123, 141, 177, 325] [4134144363, 12402433089]) (.composite (.prime (.palette 3 3 [122, 135, 160, 254] [8390257479, 7561535957]) (.composite (.composite (.prime (.palette 3 3 [119, 128, 145, 204] [8022478733, 6458199719]) (.palette 3 3 [112, 117, 123, 135, 170] [9631148037, 11284207631])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [111, 124, 144, 190, 407] []) .size) (.prime (.exponent 6 (.palette 3 3 [111, 120, 137, 170, 298] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [109, 117, 128, 147, 215] [6634100481, 19902301443]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [108, 113, 119, 130, 165] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [106, 109, 112, 117, 128] []) .size) .size))))))))))))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [116, 137, 180, 297, 1243] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [113, 133, 167, 256, 902] []) .size) (.prime (.exponent 6 (.palette 3 3 [113, 128, 157, 230, 674] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [124, 148, 202, 495] [1962601629]) (.prime (.palette 3 3 [123, 142, 187, 395] [680790323]) (.composite (.composite (.prime (.palette 3 3 [120, 136, 169, 297] [3547070981]) (.composite (.prime (.palette 3 3 [119, 131, 153, 232] [753065193]) (.composite (.composite (.prime (.palette 3 3 [117, 124, 138, 187] [5091115651]) (.palette 3 3 [110, 114, 119, 129, 155] [4874182539])))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [109, 121, 140, 182, 372] []) .size) (.prime (.exponent 6 (.palette 3 3 [109, 118, 133, 162, 273] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [114, 124, 141, 197] [6307769749]) (.composite (.composite (.prime (.palette 3 3 [112, 118, 127, 159] [465276903]) (.palette 3 3 [107, 110, 113, 118, 132] [3742828367])))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [106, 111, 116, 124, 151] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [104, 106, 108, 112, 117] []) .size) .size))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [100, 111, 129, 160, 241, 800] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [108, 121, 145, 205, 537] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [117, 137, 180, 394] [4493779017]) (.prime (.palette 3 3 [116, 132, 167, 314] [6782885959]) (.composite (.composite (.prime (.palette 3 3 [114, 126, 151, 236] [6976962833]) (.palette 3 3 [106, 112, 121, 136, 185] [6894572607]))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [104, 114, 129, 162, 297] []) .size) (.prime (.exponent 6 (.palette 3 3 [104, 111, 123, 145, 217] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [108, 115, 125, 157] [9302251617]) (.palette 3 3 [102, 106, 109, 114, 126] [9333860211]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [101, 105, 107, 111, 120] []) .size) .size)))))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [97, 105, 116, 135, 178, 381] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [102, 111, 124, 152, 261] []) .size) (.prime (.exponent 6 (.palette 3 3 [101, 108, 118, 136, 191] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [100, 104, 110, 118, 138] [6478361849, 19435085547]) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [95, 100, 106, 115, 132, 180] []) .size) (.prime (.exponent 5 (.palette 3 3 [94, 98, 102, 107, 113, 127] []) .size) .size)))))))))))))))))) (.exponent 4 (.palette 3 3 [54, 57, 60, 64, 68, 74, 90] []) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_20 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨29,1,true⟩],33,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [87, 98, 114, 139, 185, 322, 1552] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [108, 126, 162, 252, 896] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [106, 122, 149, 217, 650] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [118, 140, 195, 486] [1417983723]) (.composite (.prime (.palette 3 3 [117, 137, 180, 392] [7556769271]) (.prime (.palette 3 3 [116, 132, 166, 312] [6030105977]) (.composite (.composite (.prime (.palette 3 3 [113, 126, 151, 235] [2421997359]) (.palette 3 3 [105, 112, 121, 136, 184] [6699767681])))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [114, 132, 172, 357] [3946459273]) (.prime (.palette 3 3 [113, 128, 159, 284] [2873447431]) (.composite (.composite (.prime (.palette 3 3 [111, 122, 144, 214] [4995679057]) (.palette 3 3 [103, 109, 118, 130, 167] [7255442943]))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [102, 111, 125, 154, 268] []) .size) (.prime (.exponent 6 (.palette 3 3 [102, 108, 119, 138, 196] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [105, 111, 119, 142] [6846889633]) (.palette 3 3 [100, 103, 106, 108, 114] [8939621939]))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [99, 102, 104, 106, 109] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [94, 104, 118, 144, 205, 577] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [112, 130, 174, 387] [3408642079]) (.composite (.prime (.palette 3 3 [110, 127, 161, 312] [6325941883]) (.prime (.palette 3 3 [109, 122, 148, 249] [3953247541]) (.composite (.composite (.prime (.palette 3 3 [107, 117, 134, 187] [3017894867]) (.composite (.prime (.palette 3 3 [106, 112, 121, 146] [4927749071]) (.palette 3 3 [101, 104, 107, 110, 118] [7616164893])))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [108, 123, 153, 284] [2285712389]) (.prime (.palette 3 3 [107, 118, 142, 226] [8705942603]) (.composite (.composite (.prime (.palette 3 3 [105, 113, 128, 170] [3308070061]) (.composite (.prime (.palette 3 3 [103, 109, 116, 133] [4607241393]) (.palette 3 3 [99, 102, 103, 105, 107] [8204760419]))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [98, 105, 116, 138, 214] []) .size) (.prime (.exponent 6 (.palette 3 3 [97, 102, 110, 123, 156] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [96, 99, 103, 106, 113] [10588815687]) .size) .size)))))))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [98, 107, 121, 151, 275] [22215078327, 32527339301]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [97, 104, 115, 135, 207] []) .size) (.prime (.exponent 6 (.palette 3 3 [96, 102, 109, 121, 151] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [95, 98, 102, 105, 109] [5833664651, 17500993953]) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [95, 102, 111, 129, 188] []) .size) (.prime (.exponent 6 (.palette 3 3 [95, 99, 106, 115, 138] []) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [90, 94, 98, 103, 112, 130] []) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [93, 102, 116, 139, 196, 527] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [91, 99, 109, 126, 167, 354] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [96, 104, 118, 144, 251] [11347270009]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [95, 102, 111, 129, 189] []) .size) (.prime (.exponent 6 (.palette 3 3 [95, 99, 106, 116, 138] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [94, 100, 108, 123, 172] []) .size) (.prime (.exponent 6 (.palette 3 3 [93, 97, 102, 110, 126] []) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [88, 92, 96, 100, 107, 119] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [84, 89, 97, 106, 121, 157, 314] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [92, 98, 109, 129, 200] [14296345397]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [91, 96, 103, 115, 150] []) .size) (.prime (.exponent 6 (.palette 3 3 [91, 94, 98, 103, 110] []) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [89, 94, 100, 110, 137] []) .size) .size)) .size) .size)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [89, 93, 99, 108, 132] []) .size) .size)) .size) .size))) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [78, 85, 94, 106, 123, 156, 239, 808] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [90, 99, 112, 133, 182, 454] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [89, 96, 105, 120, 155, 304] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [94, 100, 112, 134, 216] [9369108471]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [92, 98, 106, 120, 163] []) .size) (.prime (.exponent 6 (.palette 3 3 [92, 96, 101, 107, 119] [27247229]) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [91, 96, 103, 114, 148] []) .size) (.prime (.exponent 6 (.palette 3 3 [90, 93, 97, 102, 108] [13173961987]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [86, 89, 92, 96, 99, 102] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [82, 87, 94, 102, 115, 146, 270] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [89, 95, 104, 119, 172] [950387323]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [88, 93, 98, 107, 129] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [87, 91, 95, 102, 118] []) .size) .size)) .size) .size)))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [86, 90, 94, 100, 114] []) .size) .size)) .size) .size))) .size) .size))))))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [81, 86, 92, 100, 112, 139, 247] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [80, 84, 88, 93, 101, 114, 157] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [85, 88, 91, 96, 104] []) .size) .size)) .size) .size))) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [76, 79, 82, 86, 90, 97, 107, 140] []) .size) .size))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_21 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨31,1,false⟩],33,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [86, 97, 113, 136, 181, 311, 1452] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [107, 124, 158, 243, 838] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 4 3 [120, 146, 210, 608] [2784596761]) (.composite (.composite (.prime (.palette 3 3 [117, 139, 192, 470] [1298409063, 3895227189]) (.composite (.prime (.palette 3 3 [116, 135, 177, 379] [5660394211, 407783593]) (.prime (.palette 3 3 [115, 130, 164, 302] [1645756237, 4937268711]) (.composite (.composite (.prime (.palette 3 3 [113, 125, 148, 227] [5926349179, 1205648497]) (.composite (.prime (.palette 3 3 [111, 120, 134, 178] [648754327, 1946262981]) (.composite (.composite (.prime (.palette 3 3 [109, 114, 121, 143] [5819121149, 883964407]) (.composite (.composite (.composite (.prime (.palette 3 3 [107, 109, 113, 119] [2349147413, 7047442239]) .size))))))))))))))))))) .size) (.prime (.exponent 6 (.palette 3 3 [104, 116, 137, 189, 454] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [102, 112, 129, 166, 334] [18906018623, 368499133, 1105497399]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [101, 110, 122, 149, 251] []) .size) (.prime (.exponent 6 (.palette 3 3 [100, 107, 116, 133, 184] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [99, 103, 109, 115, 133] [11586673267, 1613221721, 4839665163]) .size) .size)))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 3 [93, 102, 117, 140, 198, 539] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [99, 110, 127, 169, 362] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [98, 106, 120, 148, 266] [30700116387, 21663403241, 29771736763]) .size) (.composite (.prime (.exponent 6 (.palette 4 3 [96, 103, 113, 133, 200] []) .size) (.prime (.exponent 6 (.palette 3 3 [96, 101, 108, 119, 146] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [94, 98, 101, 103, 106] [12741375111, 38224125333, 31805380799]) .size) .size)))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [91, 97, 105, 119, 146, 257] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [94, 100, 109, 125, 176] [4013800757, 12041402271]) .size) (.prime (.exponent 6 (.palette 3 3 [93, 98, 103, 111, 129] []) .size) .size))) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [92, 96, 101, 108, 121] []) .size) .size) .size) .size)))))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [92, 100, 114, 136, 189, 493] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [98, 107, 124, 161, 331] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [96, 103, 116, 142, 243] [9124737869, 1760778727]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [95, 101, 110, 127, 183] []) .size) (.prime (.exponent 6 (.palette 3 3 [94, 99, 105, 114, 134] []) .size) .size))))))) .size) (.prime (.exponent 5 (.palette 3 3 [90, 95, 103, 115, 139, 235] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [92, 98, 106, 119, 161] [2978343259]) .size) (.prime (.exponent 6 (.palette 3 3 [92, 95, 100, 107, 118] []) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [87, 91, 94, 98, 104, 111] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [83, 88, 95, 104, 119, 152, 293] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [86, 91, 97, 107, 124, 187] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [88, 93, 98, 106, 128] [353892559]) .size) .size)) .size) .size)))) .size) (.prime (.exponent 4 (.palette 3 3 [82, 84, 88, 92, 97, 105, 124] []) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [78, 85, 93, 105, 121, 153, 231, 756] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [89, 97, 110, 130, 176, 424] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [95, 103, 118, 150, 285] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [93, 100, 111, 131, 209] [13149768931, 9791645353]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [92, 97, 105, 118, 157] []) .size) (.prime (.exponent 6 (.palette 3 3 [91, 95, 99, 105, 115] [10736641569, 16072667747]) .size) .size))))))) .size) (.prime (.exponent 5 (.palette 3 3 [87, 92, 99, 109, 129, 202] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [90, 94, 100, 111, 138] [1954558965]) .size) (.prime (.palette 3 3 [89, 92, 95, 99, 101] [664890691, 511789001, 52483931]) .size))) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [82, 86, 92, 100, 113, 141, 252] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [84, 88, 93, 101, 115, 161] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 3 [86, 89, 93, 99, 110] []) .size) .size)) .size) .size)))) .size) (.prime (.exponent 4 (.palette 3 3 [80, 82, 85, 88, 92, 97, 107] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [80, 85, 91, 98, 110, 135, 231] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [83, 87, 91, 98, 110, 147] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [84, 87, 90, 94, 101] []) .size) .size)) .size) .size)))) .size) (.prime (.exponent 4 (.palette 3 3 [79, 81, 83, 86, 89, 93, 97] []) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 4 3 [75, 78, 81, 85, 88, 95, 104, 130] []) .size) .size))))))))))) .size) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_22 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩],25,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨29,1,true⟩, ⟨31,1,true⟩, ⟨37,1,false⟩],39,7⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨29,1,true⟩],33,9⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨31,1,false⟩],33,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_19,(List.forall_mem_cons.mpr ⟨node_20,(List.forall_mem_cons.mpr ⟨node_21,(by simp)⟩)⟩)⟩) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.cut 0) (.composite (.prime (.exponent 4 (.palette 3 3 [90, 101, 118, 145, 196, 352, 1852] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [112, 132, 172, 275, 1069] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [110, 128, 159, 238, 776] []) .size) (.prime (.exponent 6 (.palette 3 3 [109, 124, 149, 214, 580] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [119, 140, 188, 426] [4471115411]) (.prime (.palette 3 3 [118, 135, 173, 340] [2114137757]) (.composite (.composite (.prime (.palette 3 3 [116, 130, 157, 255] [5050731179]) (.composite (.prime (.palette 3 3 [114, 125, 142, 200] [608798087]) (.composite (.composite (.prime (.palette 3 3 [112, 118, 128, 161] [5399621709]) (.composite (.composite (.composite (.prime (.palette 3 3 [110, 113, 119, 134] [4495668453]) (.palette 3 3 [107, 109, 111, 114, 119] [6043749061])))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [106, 116, 133, 169, 320] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [113, 126, 150, 234] [1009051321]) (.palette 3 3 [105, 112, 121, 136, 183] [7097398039])))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [110, 118, 130, 169] [2984113691]) (.composite (.composite (.prime (.palette 3 3 [108, 112, 118, 136] [8173457577]) (.composite (.composite (.composite (.prime (.palette 3 3 [106, 107, 110, 113] [1654154849]) .size))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [103, 107, 110, 115, 130] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [97, 107, 124, 152, 224, 688] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 3 [104, 117, 138, 191, 462] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [112, 130, 167, 339] [5101169703]) (.prime (.palette 3 3 [112, 126, 155, 270] [898718281]) (.composite (.composite (.prime (.palette 3 3 [109, 120, 140, 203] [5405812447]) (.composite (.prime (.palette 3 3 [108, 116, 126, 159] [5480280011]) (.composite (.composite (.prime (.palette 3 3 [106, 110, 115, 128] [7505929017]) .size))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [101, 110, 123, 150, 255] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [107, 117, 134, 187] [4188541813]) (.composite (.prime (.palette 3 3 [106, 112, 121, 146] [705766169]) (.palette 3 3 [101, 104, 107, 110, 117] [8149664027])))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [99, 104, 109, 116, 135] [2372217949]) .size) .size)))))))))) .size) (.prime (.exponent 5 (.palette 3 3 [95, 102, 111, 129, 165, 328] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [99, 107, 118, 141, 225] []) .size) (.prime (.exponent 6 (.palette 3 3 [98, 104, 112, 126, 164] [3154896113, 9464688339]) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 3 [100, 105, 109, 119] [8129552077, 24388656231]) .size)) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [92, 97, 102, 110, 122, 155] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [95, 98, 102, 105, 109] [5050299389, 15150898167]) .size) .size))) .size) .size))))))))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [96, 105, 121, 148, 214, 630] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [94, 103, 114, 134, 182, 422] []) .size) (.prime (.exponent 5 (.palette 3 3 [93, 100, 109, 125, 157, 300] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [97, 104, 115, 135, 205] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [101, 109, 120, 150] [6252943089]) (.composite (.prime (.palette 3 3 [100, 104, 109, 117] [2496137797]) .size))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [95, 98, 102, 104, 108] [4185508537]) .size) .size)))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [91, 95, 100, 107, 117, 142] []) .size) .size)))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [86, 92, 100, 111, 129, 172, 374] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.palette 3 3 [90, 95, 103, 116, 140, 239] []) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [93, 98, 106, 120, 164] []) .size) (.prime (.exponent 6 (.palette 3 3 [92, 96, 101, 107, 120] [4942998083]) .size) .size))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [88, 91, 94, 99, 104, 113] []) .size) .size)))))) .size) (.prime (.exponent 4 (.palette 3 3 [85, 88, 92, 98, 105, 118, 158] []) .size) .size))))))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [58, 62, 67, 73, 81, 108] []) .size) .size)) .size) .size))) .size)) (.cut 1)) (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [59, 63, 68, 74, 84, 115] []) .size) .size)) .size) .size))) .size) .size) .size)) (.prime (.cut 2) (.composite (.composite (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 3 [76, 82, 91, 101, 116, 144, 212, 633] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [87, 94, 105, 122, 161, 356] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 3 [99, 111, 137, 238] [9405032173]) (.composite (.prime (.palette 3 3 [98, 108, 126, 192] [5483168321]) (.palette 3 3 [91, 97, 104, 117, 153] [3973423111])))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [90, 95, 104, 120, 175] [1924695673]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [89, 93, 99, 108, 132] []) .size) .size)))))) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [89, 94, 103, 118, 169] [13707175989, 41121527967, 41361598835]) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [88, 92, 98, 106, 127] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [86, 90, 95, 101, 116] []) .size) .size)) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [79, 84, 89, 96, 106, 129, 211] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [85, 89, 96, 105, 135] [28267358337, 16566283651, 61399925639]) .size) .ratio))) .size) .size) .size) .size)))))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [78, 82, 88, 94, 103, 123, 193] []) .size) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [84, 87, 93, 101, 123] [110197199]) .size) .size))) .size) .size) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 3 .ratio .size) .size)))))))) .size) (.composite (.prime (.exponent 2 (.palette 3 3 [70, 74, 80, 85, 92, 102, 118, 153, 321] []) .size) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [77, 80, 85, 90, 98, 114, 166] []) .size) .ratio))) .size) .ratio)) .size) .size)))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_23 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,false⟩],21,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨23,1,true⟩, ⟨43,1,true⟩],49,7⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨23,1,true⟩],45,8⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨23,1,true⟩, ⟨31,1,false⟩],33,7⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩, ⟨23,1,true⟩, ⟨29,1,false⟩],31,7⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,true⟩],25,9⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_2,(List.forall_mem_cons.mpr ⟨node_3,(List.forall_mem_cons.mpr ⟨node_4,(List.forall_mem_cons.mpr ⟨node_5,(List.forall_mem_cons.mpr ⟨node_12,(by simp)⟩)⟩)⟩)⟩)⟩) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.cut 3) (.prime (.cut 2) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [101, 117, 143, 190, 291, 648, 6901] []) (.exponent 4 (.palette 3 3 [60, 64, 69, 77, 87, 106, 186] []) .size)) (.composite (.prime (.exponent 4 (.palette 3 3 [99, 114, 137, 174, 249, 505, 3811] []) (.exponent 4 (.prime (.exponent 5 (.composite (.prime .primitive .size)) .size) .size) .size)) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [130, 158, 218, 395, 2200] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [127, 153, 202, 341, 1597] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [122, 140, 169, 242, 660] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [119, 128, 140, 166, 267] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [117, 123, 131, 149, 207] []) .size) (.composite (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [115, 119, 125, 135, 169] []) .size) (.composite (.prime (.exponent 6 (.palette 3 3 [114, 117, 121, 128, 145] []) .size) .size))))))))))))))))))))))))))) .size) (.cut 0))) .size) (.cut 1))))))))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 3 [66, 76, 87, 106, 144, 252, 1201] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [73, 82, 96, 122, 186, 590] []) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [71, 79, 90, 108, 147, 358] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 3 [70, 74, 78, 85, 97, 132] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [68, 71, 73, 76, 78, 85] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [64, 69, 76, 86, 102, 135, 300] []) .size) (.composite (.prime (.exponent 4 (.palette 4 3 [63, 68, 73, 79, 87, 105, 165] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 3 [66, 69, 72, 76, 82, 95] []) .size) .size)) .size) .size)))))))))) .size)) (.cut 4))) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [68, 78, 91, 111, 153, 277, 1454] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [75, 85, 101, 130, 205, 714] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [74, 82, 95, 115, 162, 433] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [72, 77, 82, 91, 106, 160] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [71, 73, 77, 81, 86, 103] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [66, 72, 79, 91, 109, 148, 363] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [65, 70, 76, 83, 93, 115, 200] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [68, 72, 76, 81, 90, 115] []) .size) .size)) .size) .size)))))))))) (.exponent 3 (.palette 4 3 [41, 43, 46, 48, 51, 54, 57, 63] []) .size)) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 81, 95, 121, 182, 566] []) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [71, 79, 89, 107, 144, 343] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [69, 73, 77, 84, 95, 127] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [68, 70, 73, 75, 77, 82] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [64, 69, 76, 86, 101, 132, 288] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [63, 67, 72, 78, 86, 103, 159] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [66, 69, 71, 75, 80, 91] []) .size) .size)) .size) .size))))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [63, 68, 75, 84, 98, 128, 269] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [62, 66, 71, 77, 84, 99, 148] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 3 [68, 70, 74, 78, 85] [840720047]) .size))) .size) .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [58, 61, 64, 69, 74, 79, 91, 124] []) .size) .size))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime .primitive .size) .size) .size))) .size) .size)) .size))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_24 : (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨13,1,false⟩],15,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 2 (.palette 3 3 [80, 97, 122, 162, 228, 377, 818, 3659, 311407] []) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 3 [70, 85, 105, 137, 198, 348, 1014, 23954] []) (.exponent 3 (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))) (.exponent 3 (.palette 3 3 [34, 37, 41, 44, 48, 52, 59, 82] []) .size))) (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [76, 84, 96, 115, 150, 239, 939] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [75, 82, 92, 105, 128, 186, 518] []) .size) (.prime (.exponent 4 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [72, 74, 77, 80, 84, 91, 104] []) .size) .size))))))))))))))))) (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size)))))) .size)) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [76, 89, 106, 135, 197, 405, 3106] []) (.exponent 4 (.palette 3 3 [47, 50, 54, 58, 64, 75, 107] []) .size)) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [73, 79, 88, 100, 120, 169, 428] []) .size) (.prime (.exponent 4 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [71, 75, 79, 84, 91, 103, 145] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [70, 72, 75, 77, 79, 82, 86] []) .size) .size))))))))))))))) (.exponent 3 (.palette 3 3 [45, 49, 52, 56, 61, 69, 84, 135] []) .size)) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [74, 76, 79, 82, 88, 98] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [70, 76, 84, 95, 111, 150, 339] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [75, 80, 86, 97, 118, 196] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [73, 76, 81, 86, 96, 126] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 74, 76, 78, 81, 84] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [69, 72, 75, 79, 84, 91, 115] []) .size) .size))))))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [74, 78, 83, 89, 100, 137] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime .primitive .size) .size) .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [69, 75, 83, 93, 109, 145, 317] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 75, 80, 84, 92, 118] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [71, 74, 78, 82, 88, 108] []) .size) .size))) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [68, 73, 80, 89, 102, 133, 266] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [70, 73, 76, 80, 85, 99] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [69, 71, 74, 77, 81, 90] []) .size) .size))) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [63, 66, 70, 75, 79, 87, 99, 138] []) .size) .size)))))))))))))) (.exponent 2 (.palette 3 3 [45, 51, 58, 69, 82, 104, 148, 281, 1842] []) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 3 [37, 40, 45, 49, 55, 62, 78, 141] []) .size) .size)) .size)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_25 : (⟨[⟨3,4,true⟩, ⟨7,2,true⟩],9,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.palette 3 3 [65, 80, 100, 132, 188, 300, 641, 2670, 173903] []) (.prime (.exponent 2 (.palette 3 3 [64, 76, 92, 117, 155, 232, 428, 1383, 44486] []) (.exponent 2 (.composite (.prime (.palette 4 3 [55, 64, 76, 92, 122, 182, 383, 3422] []) (.prime (.palette 3 3 [54, 61, 69, 82, 100, 135, 241, 1237] []) (.composite (.prime (.exponent 3 (.palette 3 3 [53, 58, 64, 72, 83, 103, 153, 443] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [51, 55, 59, 64, 71, 81, 101, 172] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime .primitive .size)) .size) .size))) .size) .size))))))))) (.exponent 2 (.palette 3 3 [36, 40, 44, 49, 55, 64, 77, 106, 263] []) .size))) (.composite (.prime (.exponent 2 (.palette 3 3 [62, 72, 85, 102, 130, 178, 291, 760, 12304] []) (.exponent 2 (.prime (.palette 3 3 [51, 57, 64, 74, 88, 113, 184, 723] []) (.composite (.prime (.exponent 3 (.palette 3 3 [49, 53, 58, 64, 72, 86, 117, 259] []) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [48, 51, 54, 57, 62, 68, 77, 101] []) .size) .size)))))) .size)) (.prime (.palette 3 3 [61, 70, 79, 92, 111, 143, 214, 457, 3946] []) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [66, 74, 83, 95, 116, 158, 273, 1271] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [78, 88, 103, 129, 191, 604] []) .size) (.prime (.exponent 5 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime (.exponent 6 (.palette 3 3 [81, 85, 91, 102, 132] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 82, 86, 89, 97] [13626217939]) .size) .size)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [76, 82, 89, 102, 126, 223] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [75, 78, 84, 90, 102, 144] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [73, 76, 79, 82, 87, 96] []) .size) .size))))))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [70, 76, 84, 94, 110, 149, 333] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [74, 80, 86, 97, 116, 192] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [73, 76, 81, 86, 95, 124] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [71, 74, 76, 78, 81, 83] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [69, 72, 75, 79, 83, 91, 113] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [68, 74, 81, 90, 104, 136, 279] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [72, 77, 82, 91, 107, 161] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [71, 73, 77, 81, 87, 103] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [67, 70, 72, 75, 78, 83, 95] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [63, 67, 71, 75, 80, 88, 101, 145] []) .size) (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [65, 68, 70, 73, 75, 77, 81] []) .size) .size)) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [75, 84, 97, 119, 170, 479] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 3 [82, 91, 106, 140, 293] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [80, 86, 97, 117, 194] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [78, 83, 90, 101, 140] []) .size) (.prime (.exponent 6 (.palette 3 3 [78, 81, 84, 91, 105] []) .size) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 3 [73, 78, 84, 94, 112, 177] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 75, 79, 83, 91, 114] []) .size) .size)))))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [68, 73, 80, 89, 102, 133, 264] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [71, 76, 81, 89, 104, 152] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [70, 73, 76, 79, 84, 98] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [66, 69, 71, 74, 77, 81, 90] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [66, 71, 77, 85, 96, 121, 221] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [69, 73, 78, 84, 95, 128] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [68, 70, 73, 75, 77, 82] []) .size) .size))))) .size) .size))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [61, 65, 68, 72, 76, 81, 90, 115] []) .size) .size)))))) .size) (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [65, 70, 76, 84, 94, 117, 207] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [72, 76, 82, 92, 119] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 3 [71, 74, 76, 79, 86] [4136090729]) .size) .size)))))) .size) .size)) .size) .size))) .size) (.composite (.prime (.exponent 3 (.palette 3 3 [61, 64, 67, 71, 74, 80, 87, 108] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 3 [59, 62, 65, 68, 71, 75, 80, 90] []) .size) .size)) .size) .size))))))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_26 : (⟨[⟨3,4,true⟩, ⟨7,2,false⟩],9,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩, ⟨7,2,true⟩],9,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_25,(by simp)⟩) (.exponent 1 (.cut 0) (.composite (.prime (.palette 2 3 [52, 63, 76, 95, 127, 184, 335, 1009, 24843] []) (.prime (.exponent 1 (.exponent 2 (.palette 3 3 [51, 59, 70, 84, 105, 142, 223, 522, 6355] []) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 3 [43, 48, 55, 62, 75, 95, 144, 488] []) .size) (.prime (.exponent 3 (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 3 (.composite (.composite (.prime .primitive .size))) .size) .size))))) .size)) (.exponent 1 (.exponent 2 (.palette 3 3 [41, 46, 53, 61, 71, 87, 116, 197, 907] []) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 3 3 [34, 36, 39, 42, 46, 49, 54, 69] []) .size) .size)) .size)) (.exponent 1 (.exponent 2 (.palette 3 3 [33, 36, 40, 44, 48, 53, 61, 74, 129] []) .size) .size))) (.composite (.prime (.exponent 1 (.exponent 2 (.palette 3 3 [50, 57, 64, 74, 88, 109, 152, 287, 1757] []) (.exponent 2 (.prime (.exponent 3 (.composite (.prime .primitive .size)) .size) .size) .size)) (.exponent 1 (.exponent 2 (.palette 3 3 [40, 44, 49, 53, 59, 67, 79, 108, 251] []) .size) .size)) (.prime (.exponent 1 (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 2 3 [58, 61, 66, 71, 79, 92, 140] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [57, 60, 63, 65, 68, 72, 77] []) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 2 3 [56, 59, 63, 67, 73, 82, 111] []) .size) .size)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 2 3 [55, 58, 62, 66, 72, 79, 104] []) .size) .size))) .size) .size)))))) .size) (.exponent 1 (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime .primitive .size) .size) .size))) .size) .size)) .size) .size)) (.composite (.prime (.exponent 1 (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive .size))))) .size) (.composite (.prime (.exponent 5 (.palette 2 3 [59, 62, 67, 73, 81, 110] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 2 3 [57, 60, 64, 69, 75, 92] []) .size) .size)) .size) .size)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [56, 59, 63, 67, 72, 86] []) .size) .size)) .size) .size))) .size) .size)))) .size) .size) (.composite (.composite (.prime (.exponent 1 (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [54, 57, 60, 62, 64, 68] []) .size) .size)) .size) .size))) .size) .size) .size) .size) .size)))))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_27 : (⟨[⟨3,4,true⟩, ⟨13,1,true⟩, ⟨17,2,true⟩, ⟨19,1,false⟩],21,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [79, 96, 122, 176, 358, 2728] []) (.exponent 5 (.palette 3 5 [45, 49, 52, 57, 66, 94] []) .size)) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [91, 112, 154, 281, 1492] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [90, 108, 143, 235, 936] []) .size) (.prime (.exponent 6 (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.palette 3 5 [89, 93, 99, 108, 132] [3423999241]))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [87, 99, 118, 164, 403] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [85, 93, 108, 137, 267] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [83, 90, 100, 119, 194] []) .size) (.prime (.exponent 6 (.palette 3 5 [83, 87, 94, 107, 144] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [81, 84, 88, 94, 106] []) .size) .size)))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [76, 86, 103, 134, 215, 784] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [75, 84, 97, 119, 170, 475] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [82, 91, 105, 139, 291] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [80, 86, 97, 116, 192] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [78, 83, 89, 101, 139] []) .size) (.prime (.palette 3 5 [77, 80, 84, 90, 104] [1620025571]) .size))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [73, 78, 84, 94, 111, 176] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [72, 75, 79, 83, 91, 113] []) .size) .size))))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [47, 51, 55, 62, 74, 118] [17213055479]) .size) (.prime (.exponent 5 (.palette 3 5 [46, 49, 51, 54, 58, 64] [58185497127, 82527027701, 1170881253, 49853942401]) .size) .size)))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [87, 106, 143, 250, 1183] []) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [85, 102, 132, 209, 742] []) .size) (.prime (.exponent 6 (.palette 3 5 [85, 98, 121, 174, 499] [62304907227]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [83, 93, 109, 146, 320] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [81, 88, 100, 122, 212] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [79, 85, 92, 106, 153] []) .size) (.prime (.palette 3 5 [79, 82, 87, 95, 114] [1496760701]) .size))))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [73, 82, 97, 124, 191, 622] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [72, 80, 92, 110, 151, 377] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [78, 86, 98, 124, 230] []) .size) (.composite (.composite (.prime (.palette 3 5 [76, 81, 89, 104, 152] [521203729]) (.composite (.composite (.prime (.palette 3 5 [74, 78, 83, 90, 110] [1088743743]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [70, 75, 79, 87, 99, 139] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [69, 71, 74, 77, 81, 90] []) .size) .size)))))))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 6 5 [72, 81, 96, 122, 185, 581] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [79, 90, 108, 146, 352] [66929552183]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [78, 85, 97, 123, 226] []) .size) (.composite (.composite (.prime (.palette 3 5 [76, 81, 89, 103, 149] [362881513]) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [74, 78, 82, 89, 108] []) .size) .size))))))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [77, 84, 95, 120, 216] [105124183649]) .size) (.composite (.composite (.prime (.palette 3 5 [75, 80, 87, 100, 142] [3626895057, 3558268531, 3009256323, 2872003271]) (.composite (.composite (.prime (.palette 3 5 [73, 77, 81, 87, 103] [1520535679, 4561607037, 6922927981, 5682654057]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [74, 78, 85, 96, 130] []) .size) (.composite (.composite (.prime (.palette 3 5 [72, 75, 78, 83, 94] [2105546033]) .size)))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [68, 70, 73, 75, 78, 84] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 5 5 [64, 69, 76, 86, 102, 134, 295] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [73, 79, 87, 104, 163] [3112226279]) (.composite (.composite (.prime (.palette 3 5 [71, 74, 80, 87, 108] [1853231621]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [66, 70, 73, 77, 83, 98] []) .size) .size))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [69, 72, 76, 81, 94] [2424841123]) .size))) .size) .size)) .size) .size)))))))))))) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [45, 48, 53, 58, 66, 82, 143] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [43, 46, 48, 50, 53, 57, 62] []) .size) .size))))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_28 : (⟨[⟨3,4,true⟩, ⟨13,1,true⟩, ⟨19,1,true⟩, ⟨23,1,true⟩],31,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [111, 135, 181, 283, 656, 7312] []) (.exponent 5 (.composite (.prime (.palette 3 5 [65, 73, 85, 107, 197] [1838851689, 1448786747]) (.prime (.palette 4 5 [65, 70, 78, 90, 132] [287035123]) (.composite (.prime (.palette 4 5 [64, 67, 70, 75, 85] [1690652927]) .size))))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 5 [170, 251, 520, 4435] [26328735303]) (.palette 3 5 [65, 69, 75, 94] [2176046883, 1185400169])) (.composite (.composite (.prime (.palette 4 5 [165, 233, 456, 3111] [1935935319]) (.composite (.composite (.prime (.palette 3 5 [161, 222, 406, 2322] [2599332313, 2455256459]) (.prime (.palette 3 5 [159, 213, 370, 1877] [2645487167, 2593721021]) (.composite (.composite (.prime (.palette 3 5 [156, 202, 338, 1449] [1531411521, 1922864323]) (.composite (.prime (.palette 3 5 [153, 197, 311, 1170] [1971883877, 572911151]) (.prime (.exponent 7 (.palette 3 5 [152, 190, 288, 933] [35218502379, 105655507137]) .size) (.composite (.composite (.prime (.palette 3 5 [149, 182, 261, 702] [588680973, 1766042919]) (.composite (.prime (.palette 4 5 [147, 175, 235, 549] [946533009]) (.composite (.composite (.prime (.palette 3 5 [145, 166, 213, 442] [822691003, 2468073009]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [142, 159, 198, 368] [99044741091, 35339939753]) .size) (.composite (.prime (.palette 3 5 [140, 156, 189, 327] [698496327, 2095488981]) (.prime (.palette 3 5 [140, 153, 181, 292] [2344813829, 1691701007]) .ratio)))))))))))))))))))))))))))))) (.exponent 6 (.palette 3 5 [62, 66, 71, 79, 103] [5070215067]) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [129, 161, 226, 436, 2846] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [126, 152, 207, 365, 1884] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [123, 147, 192, 316, 1368] []) .size) (.prime (.exponent 6 (.palette 3 5 [122, 143, 180, 284, 1021] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [137, 170, 249, 750] [2671903293, 3887228599]) (.prime (.palette 3 5 [136, 164, 230, 599] [1184837011, 3554511033]) (.composite (.composite (.prime (.palette 3 5 [134, 157, 209, 450] [1617441957, 723844591]) (.composite (.prime (.palette 3 5 [132, 151, 188, 352] [4076270601, 3971849243]) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [119, 134, 161, 224, 565] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [131, 152, 200, 413] [3871435703, 2628789029]) .ratio))) .size) .ratio)))))))))))))))) (.exponent 5 (.prime (.palette 3 5 [62, 67, 73, 81, 108] [1226808089, 3680424267, 3569242081]) .size) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [159, 223, 426, 2714] [1201614657]) (.composite (.composite (.prime (.palette 3 5 [155, 212, 379, 2026] [2373058319, 1013185837]) (.prime (.palette 3 5 [154, 203, 345, 1637] [1544516761, 1580555723]) (.composite (.composite (.prime (.palette 3 5 [150, 193, 316, 1264] [1953006823, 2806025909]) (.composite (.prime (.exponent 7 (.palette 3 5 [148, 188, 291, 1020] []) .size) (.prime (.palette 3 5 [147, 181, 269, 814] [2336169677, 902519911]) (.composite (.composite (.prime (.palette 3 5 [144, 174, 243, 612] [651564539, 1954693617]) (.composite (.prime (.palette 3 5 [142, 167, 220, 479] [1613306647, 1786925381]) (.composite (.composite (.prime (.palette 3 5 [140, 158, 199, 386] [2739463549, 2112401527]) (.composite (.composite (.composite (.prime (.palette 3 5 [137, 152, 185, 321] [2167312533, 395948479]) .ratio))))))))))))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [125, 151, 204, 357, 1796] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 5 [145, 189, 308, 1304] [1916007893, 1931780479]) (.composite (.composite (.prime (.palette 3 5 [142, 179, 282, 1007] [2086178219, 2442291457]) (.composite (.prime (.palette 3 5 [140, 174, 259, 813] [839899063, 2519697189]) (.prime (.palette 3 5 [139, 168, 240, 648] [450947001, 1352841003]) (.composite (.composite (.prime (.palette 3 5 [136, 161, 217, 488] [2976962287, 1298400461]) (.composite (.prime (.palette 3 5 [135, 155, 196, 381] [3523176731, 2937043793]) .ratio)))))))))))) .size) (.prime (.exponent 6 (.palette 3 5 [121, 141, 177, 277, 974] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [136, 167, 243, 715] [5046270277, 2163583951, 6490751853]) (.prime (.palette 3 5 [135, 161, 225, 571] [3663816459, 10991449377, 7023894371]) (.composite (.composite (.prime (.palette 3 5 [132, 154, 204, 429] [5684959213, 4079650759, 12238952277]) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [118, 133, 158, 219, 538] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [129, 150, 195, 394] [1981737167, 5945211501, 3715534663]) .ratio))) .size) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [122, 147, 198, 341, 1643] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [120, 142, 183, 295, 1193] []) .size) (.prime (.exponent 6 (.palette 3 5 [119, 138, 172, 265, 891] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [133, 162, 233, 655] [498717259, 1496151777]) (.prime (.palette 4 5 [132, 156, 215, 522] [1648461413]) (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [129, 150, 195, 393] [373011920931, 364113471593]) .size) .ratio)))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [116, 130, 153, 209, 493] []) .size) .ratio)))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [104, 117, 138, 176, 277, 1058] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [114, 130, 159, 236, 710] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [125, 150, 208, 521] [3076297727, 3331062781]) .ratio)) .size) .ratio)))) .size) (.prime (.exponent 5 (.palette 3 5 [102, 111, 124, 149, 204, 504] []) .size) .ratio))))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [62, 68, 76, 90, 117, 235] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [61, 66, 72, 80, 93, 143] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [64, 67, 70, 76, 87] [461322731, 1383968193]) .size)) .size) .size)))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [92, 106, 127, 163, 237, 476, 3716] []) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [58, 61, 66, 71, 78, 100] []) .size) .size)) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [121, 149, 203, 370, 2052] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [118, 140, 186, 310, 1358] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [115, 136, 172, 268, 986] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [131, 161, 241, 736] [4642986571, 3577400033]) (.composite (.prime (.palette 3 5 [129, 157, 222, 594] [2121562327, 1188907141]) .ratio))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [126, 152, 211, 541] [4266528681, 1446262523]) .ratio)) .size) .ratio)))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [102, 116, 137, 180, 297, 1242] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [100, 111, 129, 160, 241, 800] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [98, 108, 121, 145, 205, 536] []) .size) .ratio))))))))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [115, 136, 177, 290, 1185] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [112, 131, 164, 250, 860] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [127, 154, 225, 642] [3232208493, 3781448519]) (.composite (.prime (.palette 3 5 [125, 150, 207, 518] [5799419841, 5567905603]) .ratio))))) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [99, 110, 127, 158, 236, 762] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [120, 143, 201, 511] [3652575449, 3563755147]) .ratio))) .size) .ratio) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [97, 108, 124, 153, 225, 698] []) .size) .ratio))) .size) .ratio))))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_29 : (⟨[⟨3,4,true⟩, ⟨13,1,true⟩, ⟨19,1,true⟩, ⟨23,1,true⟩],25,8⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩, ⟨13,1,true⟩, ⟨19,1,true⟩, ⟨23,1,true⟩],31,8⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_28,(by simp)⟩) (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [145, 199, 333, 887, 14876] []) (.exponent 6 (.palette 3 5 [70, 81, 100, 145, 402] [19301233103]) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [142, 192, 307, 741, 9329] []) (.exponent 6 (.palette 3 5 [67, 76, 89, 115, 227] [47197490349, 66872163847]) .size)) (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [185, 282, 618, 6270] [1511762489]) (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [180, 261, 542, 4398] []) (.palette 3 5 [66, 69, 74, 82] [739906287, 311597261])) (.composite (.composite (.prime (.palette 4 5 [175, 249, 482, 3283] [1398331637]) (.prime (.exponent 7 (.palette 3 5 [174, 239, 440, 2653] []) .size) (.composite (.composite (.prime (.palette 3 5 [170, 227, 402, 2049] [1743996349, 1415745847]) (.composite (.prime (.palette 4 5 [167, 221, 370, 1654] [1511368273]) (.prime (.palette 4 5 [166, 213, 342, 1319] [1443822271]) (.composite (.composite (.prime (.palette 3 5 [163, 204, 310, 993] [1648159577, 1128235531]) (.composite (.prime (.palette 3 5 [161, 196, 280, 776] [1706666701, 1303756903]) (.composite (.composite (.prime (.palette 3 5 [158, 186, 253, 625] [5082447, 15247341]) (.composite (.composite (.composite (.prime (.palette 3 5 [155, 179, 236, 520] [1657057239, 1154928517]) (.composite (.prime (.palette 3 5 [153, 175, 224, 463] [1119123883, 1449250049]) (.prime (.palette 4 5 [152, 172, 216, 414] [1393800561]) (.composite (.prime (.palette 3 5 [151, 168, 206, 335] [610546469, 1831639407]) (.prime (.palette 3 5 [150, 165, 189, 274] [634355187, 1903065561]) (.composite (.prime (.palette 4 5 [149, 157, 172, 218] [746988391]) (.composite (.composite (.composite (.composite (.composite (.composite (.prime (.palette 3 5 [145, 150, 157, 177] [1460945929, 566594587]) (.palette 3 5 [141, 143, 146, 150, 151] [452337783, 1357013349]))))))))))))))))))))))))))))))))))))))))))) (.exponent 6 (.palette 3 5 [66, 72, 80, 94, 145] [8111828143]) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [138, 176, 254, 519, 4024] []) (.exponent 6 (.palette 3 5 [64, 67, 70, 75, 85] [91629502941, 79132579223]) .size)) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [135, 166, 233, 434, 2664] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [132, 160, 215, 375, 1934] []) .size) (.prime (.exponent 6 (.palette 3 5 [131, 155, 202, 337, 1444] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.exponent 7 (.palette 3 5 [150, 190, 296, 1061] []) .size) (.prime (.palette 3 5 [149, 184, 274, 846] [2671644359, 2117102677]) (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [146, 176, 248, 637] [168503858833, 33685144499]) .size) (.composite (.prime (.palette 3 5 [144, 169, 224, 498] [1390473829, 1222506287]) (.composite (.composite (.prime (.palette 3 5 [141, 161, 203, 401] [1230466263, 742483589]) (.composite (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [138, 154, 189, 334] [3287468831, 9862406493]) .size) (.composite (.prime (.palette 3 5 [137, 151, 180, 297] [412737107, 1238211321]) (.prime (.palette 3 5 [136, 148, 173, 265] [3899369, 11698107]) .ratio)))))))))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [127, 146, 180, 266, 799] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [143, 171, 238, 584] [3016777307, 2632104721]) (.composite (.prime (.palette 3 5 [141, 164, 214, 457] [2755398391, 1847967973]) (.composite (.composite (.prime (.palette 3 5 [138, 156, 194, 368] [2749928477, 1831558231]) (.composite (.composite (.composite (.prime (.palette 3 5 [135, 150, 181, 306] [405776949, 1217330847]) (.composite (.prime (.palette 3 5 [134, 147, 172, 272] [40199153, 120597459]) (.prime (.palette 3 5 [133, 144, 166, 243] [1690710051, 1863016553]) .ratio))))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [138, 160, 206, 422] [3100558817, 2363052451]) (.composite (.composite (.prime (.palette 3 5 [136, 152, 187, 340] [1410253099, 761447297]) (.composite (.composite (.composite (.prime (.palette 3 5 [133, 146, 174, 283] [113662163, 340986489]) (.composite (.prime (.palette 3 5 [131, 143, 165, 252] [3028878711, 2148012133]) .ratio))))))))))) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [123, 134, 149, 182, 324] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [122, 129, 140, 164, 251] []) .size) .ratio))))))))))))))))))))))))))))) (.exponent 5 (.palette 4 5 [65, 73, 84, 106, 159, 479] []) .size)) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [112, 137, 184, 290, 679, 7816] []) (.exponent 5 (.palette 4 5 [61, 66, 74, 87, 111, 211] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 5 [110, 133, 173, 257, 537, 4741] []) (.exponent 5 (.prime (.palette 4 5 [63, 68, 74, 83, 115] [1824686233]) (.composite (.prime (.palette 3 5 [62, 65, 67, 70, 74] [1570031677, 40075831]) .size))) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [129, 162, 228, 440, 2901] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [126, 153, 209, 369, 1920] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [124, 148, 193, 319, 1394] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [143, 181, 286, 1041] [2714258079, 748803037]) (.composite (.prime (.exponent 7 (.palette 3 5 [141, 176, 264, 840] []) .size) (.prime (.palette 3 5 [140, 170, 244, 670] [3504041141, 3118152223]) (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [137, 163, 221, 504] [207133686867, 29883364601]) .size) (.composite (.prime (.palette 3 5 [136, 156, 199, 394] [3438203471, 2920639213]) (.composite (.composite (.prime (.palette 3 5 [133, 149, 181, 318] [3247953637, 2349889711]) .ratio)))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [138, 171, 252, 765] [3710989189, 3023450767]) (.prime (.palette 3 5 [137, 165, 233, 610] [3220505803, 1552000609]) (.composite (.composite (.prime (.palette 3 5 [134, 158, 211, 459] [3745801261, 3127886983]) (.composite (.prime (.palette 3 5 [133, 152, 190, 359] [2099705393, 2244357779]) .ratio)))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [119, 135, 162, 226, 576] []) .size) (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [131, 153, 202, 421] [3555551119, 1841590957]) (.composite (.prime (.palette 3 5 [130, 147, 182, 329] [353906747, 1061720241]) .ratio))))) .size) .ratio))))))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [108, 124, 150, 202, 353, 1757] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [105, 119, 140, 180, 287, 1131] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 4 5 [104, 115, 132, 163, 244, 758] []) .size) (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [126, 152, 211, 539] [1766921507, 5300764521]) (.prime (.palette 3 5 [125, 147, 195, 430] [5318814989, 4529398567]) .ratio))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [111, 124, 144, 190, 406] []) .size) .ratio))))) .size) .ratio)))))))))))))))) (.exponent 4 (.palette 3 5 [59, 66, 74, 86, 108, 164, 512] []) .size)) (.cut 0)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_30 : (⟨[⟨3,4,true⟩, ⟨13,1,true⟩, ⟨19,1,true⟩],25,9⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [107, 129, 170, 262, 584, 5799] []) (.exponent 5 (.composite (.prime (.palette 4 5 [62, 69, 78, 96, 156] [1914270203]) (.prime (.palette 3 5 [62, 66, 72, 80, 105] [1647860761, 2401227083]) .size))) .size)) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [160, 233, 463, 3517] [673538567, 2020615701]) (.composite (.composite (.prime (.palette 3 5 [156, 216, 406, 2467] [660292933, 1980878799]) (.composite (.composite (.prime (.palette 3 5 [152, 206, 361, 1842] [2913614411, 2062417633]) (.prime (.palette 3 5 [150, 197, 329, 1488] [2489638909, 790491127]) (.composite (.composite (.prime (.palette 3 5 [147, 187, 301, 1149] [2665398147, 1317768841]) (.composite (.prime (.palette 3 5 [145, 182, 277, 927] [1057268719, 3171806157]) (.prime (.exponent 7 (.palette 3 5 [144, 176, 256, 740] [60310765313, 180932295939]) .size) (.composite (.composite (.prime (.palette 4 5 [141, 168, 232, 557] [1203814631]) .ratio)))))))))))))))))) (.exponent 6 (.palette 3 5 [59, 62, 66, 70, 81] [17231507729]) .size)) (.composite (.prime (.exponent 6 (.palette 4 5 [123, 152, 209, 388, 2257] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [120, 144, 192, 325, 1494] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [118, 139, 177, 281, 1085] []) .size) (.prime (.exponent 6 (.palette 3 5 [117, 134, 167, 253, 810] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [129, 157, 222, 595] [1122565751, 3367697253]) .ratio)) .size) .ratio))))))))))))) (.exponent 5 (.prime (.palette 3 5 [59, 63, 67, 72, 85] [1681540363, 5044621089, 5793824867]) .size) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [150, 206, 379, 2152] [3032199299, 1464111497]) (.composite (.composite (.prime (.palette 3 5 [146, 196, 337, 1606] [1171469933, 3514409799]) (.prime (.palette 3 5 [145, 188, 307, 1298] [882815627, 2648446881]) (.composite (.composite (.prime (.palette 3 5 [142, 179, 281, 1002] [1259428341, 3778285023]) (.composite (.prime (.palette 3 5 [140, 174, 259, 809] [1510974057, 716678971]) (.prime (.palette 3 5 [139, 168, 239, 645] [3142451239, 1794867317]) .ratio))))))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [119, 142, 189, 318, 1424] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 5 [137, 175, 274, 1034] [2013072191, 1268912573]) (.composite (.composite (.prime (.palette 3 5 [134, 166, 251, 798] [4253548353, 3220037059]) (.composite (.prime (.palette 3 5 [132, 161, 231, 644] [2804538981, 3643312943]) .ratio)))))) .size) (.prime (.exponent 6 (.palette 3 5 [116, 133, 164, 247, 772] []) .size) (.composite (.composite (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [128, 154, 217, 567] [1876961679, 5630885037, 673621511]) .ratio)) .size) .ratio)))))))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [117, 139, 183, 304, 1303] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [114, 134, 169, 262, 946] []) .size) (.prime (.exponent 6 (.palette 3 5 [114, 130, 159, 236, 706] []) .size) .ratio))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [100, 112, 130, 163, 247, 839] []) .size) (.composite (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [109, 123, 148, 210, 563] []) .size) .ratio) .size) .ratio)))))))))))))) (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [60, 65, 72, 83, 105, 187] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [59, 63, 68, 74, 83, 113] []) .size) .size))))) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [89, 102, 121, 153, 219, 424, 2947] []) (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [55, 58, 62, 65, 69, 79] []) .size) .size)) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 4 5 [115, 140, 188, 330, 1627] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [113, 132, 172, 276, 1077] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [110, 128, 159, 238, 782] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [98, 111, 130, 167, 264, 985] []) .size) (.composite (.composite (.prime (.exponent 5 .ratio .size) .ratio)))))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [109, 128, 164, 258, 939] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 4 5 [107, 124, 152, 223, 682] []) .size) .ratio)))))) .size) .ratio)) .size) .ratio))))))) (.exponent 3 (.palette 3 5 [52, 56, 61, 66, 73, 85, 108, 199] []) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 5 5 [88, 101, 119, 151, 214, 410, 2757] []) (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [58, 61, 64, 67, 74] [3100230349, 2182096487]) .size) .size) .size)) .size)) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [138, 183, 319, 1522] [1288398591, 3865195773]) (.composite (.composite (.prime (.palette 4 5 [134, 175, 284, 1136] [3602357937]) (.prime (.palette 3 5 [133, 168, 258, 918] [1294600103, 3883800309]) (.composite (.composite (.prime (.palette 3 5 [130, 159, 236, 709] [2454544089, 2020891787]) .ratio)))))))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [111, 130, 168, 267, 1007] []) .size) (.composite (.composite (.prime (.exponent 6 (.prime (.palette 3 5 [126, 155, 231, 731] [6147644779, 5086083137]) .ratio) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [109, 127, 163, 255, 922] []) .size) .ratio))) .size) .ratio))) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [108, 126, 161, 249, 879] []) .size) .ratio))) .size) .ratio)) .size) .ratio)))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [54, 56, 60, 64, 68, 73, 88] []) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 3 (.palette 4 5 [77, 85, 95, 110, 132, 173, 292, 1275] []) .size) .ratio))))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_31 : (⟨[⟨3,4,true⟩, ⟨13,1,true⟩],21,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [124, 162, 246, 531, 4790] []) (.exponent 6 (.palette 3 5 [59, 64, 71, 83, 116] [39988397643]) .size)) (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [157, 226, 443, 3220] [1420946143]) (.composite (.composite (.prime (.palette 3 5 [152, 209, 389, 2258] [1123275597]) (.composite (.composite (.prime (.palette 3 5 [148, 200, 346, 1686] [1316284099]) (.prime (.palette 3 5 [147, 191, 315, 1362] [2699526341]) (.composite (.composite (.prime (.palette 3 5 [144, 182, 288, 1052] [1916668603]) (.composite (.prime (.palette 3 5 [142, 177, 265, 849] [889563911]) (.prime (.palette 3 5 [141, 171, 245, 677] [865192297]) .ratio))))))))))))))) (.exponent 6 (.palette 3 5 [58, 61, 64, 67, 74] []) .size)) (.composite (.prime (.exponent 6 (.palette 3 5 [121, 149, 203, 372, 2066] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [118, 141, 186, 311, 1368] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [116, 136, 172, 269, 993] []) .size) (.prime (.exponent 6 (.palette 3 5 [115, 132, 162, 242, 741] []) .size) .ratio)))))))))))) (.exponent 5 (.palette 3 5 [56, 60, 66, 73, 87, 129] []) .size)) (.composite (.prime (.exponent 5 (.palette 3 5 [101, 121, 153, 218, 421, 2905] []) (.exponent 5 (.prime (.palette 3 5 [57, 60, 63, 65, 70] [350062597]) .size) .size)) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [117, 143, 193, 345, 1778] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [115, 135, 177, 289, 1177] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [112, 131, 164, 249, 854] []) .size) .ratio)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [99, 113, 132, 172, 276, 1076] []) .size) .ratio)))))))) (.exponent 4 (.palette 3 5 [54, 58, 62, 69, 78, 95, 154] []) .size)) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [98, 116, 146, 206, 385, 2434] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [113, 137, 182, 315, 1489] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [111, 130, 167, 264, 986] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [96, 109, 127, 162, 253, 902] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [85, 96, 111, 134, 176, 300, 1344] []) .size) .ratio)))))) (.exponent 3 (.palette 3 5 [51, 55, 59, 63, 70, 80, 98, 165] []) .size)) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 3 5 [144, 201, 372, 2277] [1005059467]) (.composite (.composite (.prime (.palette 3 5 [140, 186, 327, 1597] [4243092753]) (.composite (.composite (.prime (.palette 3 5 [136, 178, 290, 1192] [1832966719]) (.prime (.palette 3 5 [135, 170, 265, 963] [441563625]) .ratio))))))))) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [113, 137, 181, 312, 1461] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [110, 129, 166, 262, 967] []) .size) .ratio)))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 3 5 [135, 178, 305, 1393] [955350167]) (.composite (.composite (.prime (.exponent 7 (.palette 3 5 [131, 170, 271, 1040] []) .size) .ratio)))))) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [109, 127, 163, 255, 922] []) .size) .ratio))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.exponent 6 .ratio .size) .ratio))) .size) .ratio))))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [109, 131, 172, 290, 1257] []) .size) .ratio)) .size) .ratio) .size) .ratio))))) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [55, 58, 61, 64, 66, 73] []) .size) .size)) .size) .size))) .size)) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [106, 126, 162, 265, 1053] []) .size) .ratio)) .size) .ratio) .size) .ratio)) .size) .ratio))))))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [66, 74, 86, 110, 208] [1656660647, 4969981941]) (.prime (.palette 3 5 [66, 71, 79, 92, 140] [122583869, 367751607]) (.composite (.prime (.palette 3 5 [64, 68, 71, 77, 89] [4959499761, 3487230163]) .size))))) .size) (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [64, 70, 76, 87, 126] [1955019579]) (.composite (.prime (.palette 3 5 [63, 66, 69, 73, 81] [1699341671]) .size))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [62, 65, 68, 71, 77] [66921415037]) .size) .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [62, 67, 72, 80, 105] [35736854177]) .size) .size) .size) .size)) .size) .size)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [61, 65, 70, 77, 99] [3448519233, 2371669315]) .size) .size) .size)) .size) .size))) .size) .size)))) .size)) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.composite (.prime (.palette 4 5 [136, 186, 331, 1806] [797116129]) (.composite (.composite (.prime (.palette 4 5 [132, 173, 291, 1267] [4896643571]) .ratio))))) .size) (.composite (.prime (.exponent 6 (.palette 4 5 [108, 129, 167, 278, 1159] []) .size) .ratio))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.composite (.composite (.prime (.palette 4 5 [127, 165, 272, 1105] [3558024453]) .ratio))) .size) .ratio)) .size) .ratio))) .size) .ratio))) .size) .ratio) .size) .ratio))))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_32 : (⟨[⟨3,4,true⟩, ⟨13,1,true⟩],19,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩, ⟨13,1,true⟩, ⟨19,1,true⟩, ⟨23,1,true⟩],25,8⟩ : Box), (⟨[⟨3,4,true⟩, ⟨13,1,true⟩, ⟨19,1,true⟩],25,9⟩ : Box), (⟨[⟨3,4,true⟩, ⟨13,1,true⟩],21,10⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_29,(List.forall_mem_cons.mpr ⟨node_30,(List.forall_mem_cons.mpr ⟨node_31,(by simp)⟩)⟩)⟩) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.cut 0) (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 3 5 [77, 91, 117, 185, 646] [9211173, 27633519, 82900557]) (.composite (.prime (.exponent 6 (.palette 4 5 [76, 87, 108, 154, 405] [28832126483]) .size) (.prime (.exponent 6 (.palette 3 5 [75, 84, 99, 128, 272] [100535527307, 37808770721, 113426312163]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [74, 80, 89, 108, 174] [9078642149, 27235926447]) .size) (.composite (.composite (.prime (.palette 4 5 [72, 76, 81, 90, 115] [1194199317, 584895551]) (.composite (.composite (.prime (.palette 3 5 [70, 73, 75, 78, 84] [2139734139, 423797617, 1271392851]) .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [66, 73, 84, 102, 141, 339] []) .size) (.composite (.prime (.exponent 5 (.prime (.exponent 6 (.palette 3 5 [71, 79, 90, 112, 206] [27983923111, 26245998133]) .size) (.composite (.prime (.exponent 6 (.palette 3 5 [70, 75, 81, 94, 132] [12404171977]) .size) (.composite (.composite (.prime (.palette 3 5 [68, 71, 74, 78, 87] [1027155641, 458477323]) .size)))))) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [69, 74, 80, 91, 126] [48791757233, 14476366099]) .size) (.composite (.composite (.prime (.palette 3 5 [67, 70, 73, 76, 83] [2342357089, 2905230467, 472009801]) .size))))) .size) (.composite (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [66, 68, 71, 73, 76] [417672623]) .size))) .size) .size))))))))) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 6 5 [65, 72, 82, 99, 136, 317] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [70, 77, 88, 108, 192] [3976584103, 3536185589, 2214990047]) (.composite (.prime (.exponent 6 (.palette 3 5 [69, 73, 79, 91, 123] [3145940361, 9437821083]) .size) (.composite (.composite (.prime (.palette 3 5 [67, 69, 73, 76, 81] [771562873, 2314688619, 2747282497]) .size)))))) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [68, 73, 78, 88, 118] [12351986043, 10676177009, 5648749907, 12135404331, 10459595297, 3756359161]) (.composite (.composite (.prime (.palette 3 5 [66, 69, 71, 74, 78] [3550177, 10650531, 31951593, 60353009, 67453363, 95854779]) .size))))) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 5 5 [59, 62, 67, 74, 83, 99, 161] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [64, 68, 71, 77, 89] [4855184919, 3024400517, 3302624431]) .size)) .size) .size) .size) .size))))))))) .size)) (.cut 1))) (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [63, 70, 80, 95, 124, 203, 782] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [68, 75, 86, 106, 150, 384] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [66, 73, 81, 94, 119, 233] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [71, 76, 83, 97, 142] [18764686085]) .size) (.composite (.composite (.prime (.palette 3 5 [69, 72, 76, 81, 94] [1096430389, 865976735]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [65, 68, 70, 74, 78, 86] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [60, 64, 70, 78, 88, 109, 195] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [59, 63, 67, 71, 76, 85, 108] []) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [65, 71, 81, 98, 134, 305] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [64, 69, 77, 87, 106, 185] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [67, 72, 77, 87, 113] [16386463439]) .size) (.composite (.composite (.prime (.palette 4 5 [66, 68, 70, 72, 74] [1433630047]) .size))))) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [58, 62, 67, 73, 82, 97, 155] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [58, 60, 64, 67, 70, 75, 85] []) .size) .size)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [58, 61, 66, 72, 80, 94, 145] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [63, 66, 68, 73, 80] [1826807401, 1239621947]) .size)) .size) .size) .size) .size))))) .size) .size)))))) .size)) (.cut 2)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_33 : (⟨[⟨3,4,true⟩, ⟨13,2,false⟩],15,10⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.exponent 1 (.composite (.prime (.exponent 2 (.palette 3 5 [54, 62, 71, 83, 101, 131, 193, 409, 3567] []) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [47, 52, 57, 64, 75, 99, 209] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [46, 49, 52, 55, 60, 69, 91] []) .size) .size))))) .size) (.composite (.prime (.exponent 3 (.palette 3 5 [42, 45, 47, 50, 53, 57, 63, 75] []) .size) .size))) .size)) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 5 [66, 75, 87, 105, 141, 246, 1144] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [72, 81, 95, 120, 182, 562] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [71, 78, 89, 107, 144, 341] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [76, 84, 94, 118, 208] [7802271771]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [74, 79, 86, 99, 138] []) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [73, 76, 80, 85, 100] [12021048463]) .size) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [69, 73, 77, 84, 94, 126] []) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [68, 70, 72, 75, 77, 81] []) .size) .size))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [64, 69, 76, 85, 100, 132, 285] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [63, 67, 72, 78, 86, 102, 157] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [66, 68, 71, 75, 80, 91] []) .size) .size)) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [69, 77, 89, 111, 162, 446] []) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [68, 75, 84, 99, 128, 270] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [73, 79, 87, 105, 165] [4123853457]) .size) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [71, 75, 80, 88, 109] []) .size) (.composite (.composite (.prime (.palette 3 5 [70, 72, 74, 76, 79] [143861327, 431583981]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 4 5 [67, 70, 73, 78, 84, 100] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [62, 66, 72, 81, 93, 117, 226] []) .size) (.composite (.prime (.exponent 4 (.palette 4 5 [61, 64, 69, 74, 79, 91, 125] []) .size) .size)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [61, 65, 71, 79, 91, 113, 212] []) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [68, 72, 78, 88, 117] [95269431, 285808293]) (.composite (.composite (.prime (.palette 3 5 [66, 68, 71, 74, 77] [249194709, 747584127]) .size))))) .size) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 3 (.palette 3 5 [56, 59, 62, 66, 69, 73, 81, 98] []) .size) .size))))))))) (.exponent 2 (.composite (.prime (.exponent 3 (.palette 4 5 [41, 43, 46, 48, 50, 53, 56, 60] []) .size) .size)) .size)) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 3 5 [56, 62, 67, 74, 85, 104, 147, 368] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [63, 69, 76, 85, 103, 175] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [67, 71, 75, 84, 107] [647937167]) .size)) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [59, 62, 65, 69, 73, 80, 96] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [57, 60, 63, 66, 69, 73, 81] []) .size) .size)) .size) .size))))))) .size) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [61, 65, 71, 79, 92, 138] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [64, 67, 70, 75, 85] [840705773]) .size)) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [57, 59, 62, 65, 67, 71, 76] []) .size) .size))))) .size) .size) .size) .size)))))))) (.exponent 1 (.composite (.prime (.palette 3 5 [41, 45, 49, 54, 60, 69, 82, 113, 274] []) (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.composite (.prime (.palette 4 5 [52, 55, 60, 68, 88] [88248273]) .size))) .size) .size) .size) .size))) .size) .size)) .size) .size))) .size)) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_34 : (⟨[⟨3,4,true⟩],15,11⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := []) (by simp) (.composite (.prime (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.palette 4 5 [79, 92, 110, 137, 186, 304, 776, 11376] []) (.composite (.composite (.prime (.palette 4 5 [77, 88, 102, 122, 159, 240, 511, 4434] []) (.prime (.palette 4 5 [76, 85, 96, 113, 141, 196, 358, 2108] []) .ratio)))))) (.palette 3 5 [50, 55, 60, 67, 76, 89, 114, 178, 598] [])) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.palette 4 5 [75, 86, 99, 118, 152, 225, 464, 3663] []) (.prime (.palette 4 5 [75, 83, 93, 109, 135, 184, 325, 1741] []) .ratio)))) (.exponent 2 (.composite (.composite (.prime (.palette 4 5 [51, 55, 58, 63, 69, 79, 96, 159] []) (.prime (.palette 4 5 [50, 53, 55, 58, 61, 64, 67, 75] []) .size)))) .size)) .ratio))) (.exponent 1 (.prime (.exponent 2 (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [61, 69, 78, 92, 118, 188, 669] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [66, 73, 83, 100, 139, 328] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [65, 70, 78, 89, 110, 199] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [68, 73, 79, 90, 122] [1748300699, 3869628733]) (.composite (.composite (.prime (.palette 3 5 [67, 69, 72, 75, 80] [3603024961, 115746247]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [63, 66, 68, 70, 72, 73] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [59, 63, 68, 75, 84, 100, 167] []) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [58, 61, 65, 68, 72, 78, 92] []) .size) .size))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 5 [63, 69, 78, 93, 124, 260] []) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [62, 67, 74, 82, 98, 158] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [65, 69, 73, 80, 96] [2432642833, 1337607031]) .size)) .size) .size)))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [57, 60, 65, 70, 78, 89, 132] []) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [56, 59, 62, 64, 66, 70, 73] []) .size) .size)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 5 5 [57, 60, 64, 69, 76, 86, 124] []) .size) .size))) .size) .size)))))) .size) (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 4 5 [53, 57, 61, 67, 75, 87, 112, 215] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 4 5 [58, 62, 66, 71, 79, 102] []) .size) .size)) .size) .size))) .size) .size)))) .size) (.composite (.composite (.prime (.exponent 2 (.prime (.exponent 3 .ratio .size) .size) .size) .size)))))) .size)) (.prime (.exponent 1 (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [97, 115, 148, 217, 439, 3277] []) (.exponent 5 (.palette 4 6 [53, 56, 60, 65, 72, 88] []) .size)) (.composite (.prime (.exponent 5 (.palette 4 6 [95, 112, 139, 192, 348, 1988] []) .size) .ratio))))) (.exponent 4 (.palette 4 6 [51, 54, 58, 62, 69, 78, 105] []) .size)) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [82, 92, 108, 133, 181, 318, 1665] []) .size) .ratio)))) (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [55, 58, 63, 70, 81, 113] []) .size) (.composite (.prime (.exponent 5 (.palette 4 6 [54, 57, 60, 62, 64, 68] [2655041573]) .size) .size))))) .size) .size) .size)) .ratio))) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 4 6 [57, 61, 67, 76, 91, 142] []) .size) (.composite (.prime (.exponent 5 (.prime (.palette 4 6 [59, 63, 67, 72, 86] [1605860453]) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [52, 55, 57, 60, 63, 66, 72] []) .size) .size)))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 .ratio .size) .size))) .size) .size)))) .size)) .ratio)) (.exponent 1 (.composite (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 4 6 [51, 55, 59, 64, 70, 81, 100, 172] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 4 6 [53, 56, 59, 62, 66, 70, 82] []) .size) .size))) .size) .size)))) .size) .size)) .size)) .ratio))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_35 : (⟨[⟨3,4,true⟩],9,11⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩, ⟨13,1,true⟩, ⟨17,2,true⟩, ⟨19,1,false⟩],21,8⟩ : Box), (⟨[⟨3,4,true⟩, ⟨13,1,true⟩],19,10⟩ : Box), (⟨[⟨3,4,true⟩, ⟨13,2,false⟩],15,10⟩ : Box), (⟨[⟨3,4,true⟩],15,11⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_27,(List.forall_mem_cons.mpr ⟨node_32,(List.forall_mem_cons.mpr ⟨node_33,(List.forall_mem_cons.mpr ⟨node_34,(by simp)⟩)⟩)⟩)⟩) (.composite (.prime (.exponent 1 (.prime (.palette 3 5 [76, 91, 115, 150, 209, 337, 704, 2919, 198168] []) (.composite (.prime (.palette 3 5 [73, 87, 106, 131, 175, 259, 480, 1605, 54812] []) (.prime (.palette 3 5 [73, 84, 98, 119, 150, 208, 352, 965, 17581] []) (.composite (.prime (.palette 3 5 [71, 80, 91, 106, 129, 169, 260, 577, 5661] []) (.composite (.composite (.prime (.palette 3 5 [69, 77, 85, 96, 113, 142, 197, 360, 2134] []) (.prime (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 5 [81, 90, 103, 122, 155, 248, 924] []) .size) .ratio)) .size) .ratio))) .size) .ratio)))))))))) (.exponent 1 (.prime (.palette 3 5 [58, 68, 81, 100, 129, 185, 316, 880, 18015] []) (.composite (.prime (.palette 3 5 [56, 64, 75, 88, 108, 142, 215, 483, 4982] []) (.prime (.palette 3 5 [55, 62, 69, 79, 93, 114, 158, 291, 1598] []) (.composite (.prime (.palette 3 5 [54, 59, 65, 71, 79, 93, 117, 174, 514] []) (.composite (.composite (.prime (.palette 3 5 [53, 57, 60, 64, 70, 78, 88, 108, 194] []) (.prime (.palette 3 5 [52, 55, 57, 60, 63, 67, 70, 75, 84] []) .size)))))))))) (.exponent 1 (.prime (.palette 3 5 [44, 50, 58, 67, 80, 101, 142, 265, 1637] []) (.composite (.prime (.palette 3 5 [43, 48, 53, 59, 67, 78, 97, 145, 452] []) (.prime (.palette 3 5 [42, 46, 49, 53, 57, 62, 71, 87, 145] []) .size)))) (.exponent 1 (.prime (.palette 3 5 [34, 37, 41, 45, 49, 55, 64, 80, 148] []) .size) .size)))) (.prime (.exponent 1 (.composite (.prime (.exponent 2 (.palette 3 5 [72, 85, 103, 128, 170, 248, 454, 1476, 46379] []) (.exponent 2 (.prime (.cut 0) (.composite (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.palette 3 5 [65, 73, 84, 101, 134, 227, 978] []) .size) (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [78, 91, 114, 168, 480] []) .size) (.prime (.exponent 6 (.palette 3 5 [78, 88, 105, 140, 323] [6191300495]) .size) (.composite (.prime (.palette 3 5 [76, 84, 94, 117, 207] [497616139]) (.composite (.composite (.prime (.exponent 6 (.palette 3 5 [74, 79, 86, 98, 137] []) .size) (.composite (.composite (.prime (.palette 3 5 [73, 76, 80, 85, 99] [2154237375]) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [69, 76, 86, 101, 133, 291] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [74, 80, 90, 109, 178] []) .size) (.composite (.composite (.prime (.palette 3 5 [72, 76, 82, 91, 118] [2111687775]) (.composite (.composite (.prime (.palette 3 5 [71, 73, 76, 79, 85] [457278289]) .size)))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [67, 71, 74, 80, 87, 108] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [67, 73, 82, 95, 122, 244] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [71, 77, 84, 100, 149] []) .size) (.composite (.composite (.prime (.palette 3 5 [70, 73, 77, 83, 98] [2046316333]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [65, 68, 71, 75, 80, 90] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [61, 65, 70, 75, 82, 95, 134] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [64, 66, 68, 71, 74, 77] []) .size) .size)) .size) .size)))))))))) .size) (.composite (.composite (.prime (.exponent 3 (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [75, 86, 106, 149, 381] [3025591607]) (.prime (.palette 3 5 [74, 83, 97, 125, 256] [2664265069]) (.composite (.prime (.exponent 6 (.palette 3 5 [73, 79, 87, 104, 164] []) .size) (.composite (.composite (.prime (.palette 3 5 [71, 74, 80, 87, 108] [2042254579]) (.composite (.composite (.prime (.palette 3 5 [69, 72, 74, 75, 79] [923496573]) .size))))))))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [66, 73, 81, 94, 118, 231] []) .size) (.prime (.exponent 5 (.composite (.prime (.exponent 6 (.palette 3 5 [71, 76, 83, 97, 141] []) .size) (.composite (.composite (.prime (.palette 3 5 [69, 72, 76, 81, 93] [437550941]) .size))))) .size) (.composite (.prime (.exponent 5 (.palette 3 5 [65, 68, 70, 74, 78, 85] []) .size) .size)))))))) .size) (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 5 [64, 70, 77, 88, 108, 193] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [68, 73, 78, 89, 118] [1580682797]) (.composite (.composite (.prime (.palette 3 5 [66, 69, 72, 74, 78] [663451463]) .size))))) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 5 [59, 63, 67, 71, 75, 84, 107] []) .size) .size)))))) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.prime (.palette 3 5 [69, 76, 86, 105, 181] [2393477425]) (.composite (.prime (.palette 3 5 [68, 72, 78, 88, 116] [4073493685]) (.composite (.composite (.prime (.palette 3 5 [66, 68, 71, 73, 77] [1691308079]) .size)))))) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [67, 71, 76, 86, 110] [8804926589, 12502188151, 342505799, 7737028923]) (.palette 3 5 [63, 66, 67, 70, 72, 73] [10366392819, 3273995225, 2185180937, 1912977365]))) .size) .size))) .size) (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [66, 70, 74, 81, 100] [4263658235]) .size)) .size) .size) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.prime (.exponent 5 (.composite (.prime (.palette 3 5 [63, 67, 69, 74, 83] [3026783633]) .size)) .size) .size) .size) .size)) .size) .size)))))))))) (.exponent 2 (.palette 3 5 [38, 42, 46, 49, 54, 60, 68, 86, 160] []) .size))) (.cut 1))) (.cut 2)) (.cut 3)))) _ (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem node_root : (⟨[⟨3,4,true⟩],7,11⟩ : Box).ClosedBelow (10^21) :=
  sound (cuts := [(⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨17,2,true⟩],21,9⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨23,1,true⟩],25,9⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩],25,10⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨19,1,false⟩],21,9⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,1,true⟩, ⟨13,1,false⟩],15,9⟩ : Box), (⟨[⟨3,4,true⟩, ⟨7,2,false⟩],9,10⟩ : Box), (⟨[⟨3,4,true⟩],9,11⟩ : Box)]) (List.forall_mem_cons.mpr ⟨node_1,(List.forall_mem_cons.mpr ⟨node_18,(List.forall_mem_cons.mpr ⟨node_22,(List.forall_mem_cons.mpr ⟨node_23,(List.forall_mem_cons.mpr ⟨node_24,(List.forall_mem_cons.mpr ⟨node_26,(List.forall_mem_cons.mpr ⟨node_35,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (.prime (.exponent 1 (.composite (.prime (.palette 3 3 [81, 102, 132, 183, 277, 489, 1226, 7064, 1217321] []) (.prime (.cut 4) (.composite (.prime (.exponent 2 (.palette 3 3 [77, 92, 113, 141, 192, 290, 558, 2012, 86134] []) (.exponent 2 (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))))))))))))))) (.exponent 4 (.composite (.composite (.prime .primitive (.prime .primitive (.composite (.composite (.prime .primitive .size))))))) .size)) (.composite (.composite (.prime (.exponent 4 (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size))))))))))))))) (.exponent 4 (.prime .primitive .size) .size)) (.prime (.exponent 4 (.composite (.composite (.prime .primitive (.composite (.prime .primitive (.prime .primitive (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive .size)))))))))))))) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [70, 77, 86, 101, 125, 183, 549] []) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [69, 75, 82, 92, 107, 142, 303] []) .size) (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.composite (.composite (.prime .primitive (.composite (.composite (.prime .primitive (.prime .primitive .size))))))) .size) (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [72, 75, 79, 83, 90, 112] []) .size) .size))))) .size) (.composite (.prime (.exponent 4 (.composite (.composite (.prime (.exponent 5 (.palette 3 3 [71, 73, 77, 81, 86, 103] []) .size) .size))) .size) .size)))))))))))))) (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [49, 54, 60, 68, 81, 111, 266] []) .size) (.composite (.composite (.prime (.exponent 4 (.palette 3 3 [47, 51, 55, 59, 66, 78, 115] []) .size) .size))))) .size)) (.cut 0)) (.exponent 2 (.palette 3 3 [41, 45, 50, 55, 61, 70, 84, 118, 298] []) .size))) (.prime (.cut 3) (.composite (.prime (.exponent 2 (.cut 1) (.exponent 2 (.composite (.composite (.prime (.exponent 3 (.palette 3 3 [57, 62, 68, 75, 86, 106, 151, 386] []) .size) (.prime (.exponent 3 (.composite (.composite (.prime (.exponent 4 (.composite (.prime (.exponent 5 (.palette 3 3 [64, 69, 76, 87, 105, 183] []) .size) (.prime (.exponent 5 (.composite (.prime (.palette 3 3 [67, 72, 77, 86, 112] [1899850473]) (.composite (.composite (.prime (.palette 3 3 [66, 68, 70, 72, 74] [179388555]) .size))))) .size) .size))) .size) (.composite (.prime (.exponent 4 (.palette 3 3 [59, 62, 66, 70, 74, 82, 101] []) .size) .size))))) .size) (.composite (.composite (.prime (.exponent 3 (.composite (.prime (.exponent 4 (.palette 3 3 [57, 60, 64, 67, 70, 75, 85] []) .size) .size)) .size) .size))))))) .size)) (.cut 2))))))))) (.cut 5)) (.cut 6)) _ (by decide) (by decide) (by decide)
end RankTwelveCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1.H4 := by
  apply (RankTwelveExport.closed_iff ([(3,4,true)],7,11)).mpr
  exact RankTwelveCertificate.node_root
