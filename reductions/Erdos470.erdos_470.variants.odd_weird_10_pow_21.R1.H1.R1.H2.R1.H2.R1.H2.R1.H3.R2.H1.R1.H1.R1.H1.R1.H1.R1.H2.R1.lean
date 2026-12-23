import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-!
For valuations eight through thirteen and no factor five, the first two
primes after three form one of nineteen pairs. A finite seed gives a
centered proper-divisor interval for the initial prime powers. Appending
each remaining base prime preserves its margin by overlapping scaled
intervals. The inherited criterion bounds the positive excess by 147.
The three larger valuations have separate finite excess hypotheses.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic and central interval criteria of the direct ancestors.
-/

namespace OddWeirdNoFiveCoordinates

open Finset

private abbrev Coordinates := List (ℕ × ℕ)

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

private def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

private def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

private def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

private def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

private def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

private def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

private def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

private def tailUpper : ℕ → ℕ → ℚ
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

private def PrimeCoordinates (xs : Coordinates) : Prop :=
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


end OddWeirdNoFiveCoordinates

namespace OddWeirdNoFiveCoordinates

open Finset

private def LastRepeated : Coordinates → Prop
  | [] => True
  | [x] => 2 ≤ x.2
  | _ :: y :: ys => LastRepeated (y :: ys)

private def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p * p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact Nat.mul_le_mul h h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) (rep : LastRepeated xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      have hx : p^2 ≤ q^e :=
        (Nat.pow_le_pow_left hpq 2).trans (Nat.pow_le_pow_right (by omega) rep)
      simpa [tailMinimum, number, pow_two] using hx
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht rep)
      exact Nat.mul_le_mul first rest

theorem powerSum_ge_pow (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; omega

theorem index_one_le {p : ℕ} (hp : 0<p) (e : ℕ) : (1:ℚ) ≤ index p e := by
  have pos : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  rw [index,le_div_iff₀ pos,one_mul]
  exact_mod_cast powerSum_ge_pow p e

theorem coordinate_one_le {xs : Coordinates} (h : ∀ x ∈ xs, 0<x.1) :
    (1:ℚ) ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.prod_cons,one_mul] using
      mul_le_mul (index_one_le (h x (by simp)) x.2)
        (ih (fun y hy => h y (by simp [hy]))) (by norm_num : (0:ℚ)≤1)
        (index_nonneg x.1 x.2)

theorem tail_primes {p : ℕ} {xs : Coordinates} (h : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨_,_,hq,_,_,ht⟩ := h
    simpa using And.intro hq (ih ht)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

theorem index_mono_exponent {p : ℕ} (hp : 0<p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  have hpow : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  have hpq : (0:ℚ)<p := by exact_mod_cast hp
  rw [index,index,powerSum_succ_mul]
  push_cast
  rw [pow_succ,div_le_div_iff₀ hpow (mul_pos hpow hpq)]
  nlinarith

theorem index_antitone_base {p q e : ℕ} (hp : 0<p) (hpq : p≤q) :
    index q e ≤ index p e := by
  have hpq' : (p:ℚ)≤q := by exact_mod_cast hpq
  have pp : (0:ℚ)<p := by exact_mod_cast hp
  have qq : (0:ℚ)<q := lt_of_lt_of_le pp hpq'
  have asSum (p e : ℕ) (hp : (0:ℚ)<p) :
      index p e = ∑ j ∈ range (e+1), (1/(p:ℚ))^j := by
    induction e with
    | zero => simp [index,powerSum]
    | succ e ih =>
      rw [sum_range_succ,←ih]
      dsimp [index]
      rw [powerSum_succ_mul]
      push_cast
      have hp0 : (p:ℚ)≠0 := ne_of_gt hp
      rw [one_div_pow,pow_succ]
      field_simp
  rw [asSum p e pp,asSum q e qq]
  apply sum_le_sum
  intro j hj
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le pp hpq') _

private def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

private def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

end OddWeirdNoFiveCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdNoFiveCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdNoFiveCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdNoFiveCoordinates

namespace OddWeirdNoFiveCoordinates
open Finset
private def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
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

end OddWeirdNoFiveCoordinates

namespace OddWeirdNoFiveCoordinates
open Finset

theorem lastRepeated_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : 2≤e) : LastRepeated xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastRepeated,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega

end OddWeirdNoFiveCoordinates





namespace OddWeirdTinySearch

private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, p => decide (n%p ≠ 0) && trial n fuel (p+1)

private theorem trial_true (n fuel p : ℕ) : trial n fuel p = true ↔
    ∀ d, p ≤ d → d < p+fuel → ¬ d ∣ n := by
  induction fuel generalizing p with
  | zero =>
    simp only [trial,true_iff,Nat.add_zero]
    intro d lo hi
    omega
  | succ fuel ih =>
    have noFactor : n%p ≠ 0 ↔ ¬ p ∣ n := not_congr Nat.dvd_iff_mod_eq_zero.symm
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,noFactor,ih]
    constructor
    · rintro ⟨first,rest⟩ d lo hi
      by_cases same : d=p
      · exact same ▸ first
      · exact rest d (by omega) (by omega)
    · intro all
      exact ⟨all p (by omega) (by omega),fun d lo hi => all d (by omega) (by omega)⟩

private def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && trial n (Nat.sqrt n-1) 2

theorem primeTest_true (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_true,Nat.prime_def_le_sqrt]
  constructor
  · exact fun ⟨minimum,trialPass⟩ => ⟨minimum,fun d lo hi => trialPass d lo (by omega)⟩
  · exact fun ⟨minimum,noDivisor⟩ => ⟨minimum,fun d lo hi => noDivisor d lo (by omega)⟩

end OddWeirdTinySearch


namespace OddWeirdPrimeFloors

open OddWeirdNoFiveCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdTinySearch.primeTest p then p else advance fuel (p+1)

private theorem advance_ge (p fuel : ℕ) : p ≤ advance fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [advance]
    split
    · rfl
    · exact (Nat.le_succ p).trans (ih _)

private theorem advance_le {p q : ℕ} (bound : p ≤ q) (prime : Nat.Prime q) (fuel : ℕ) :
    advance fuel p ≤ q := by
  induction fuel generalizing p with
  | zero => exact bound
  | succ fuel ih =>
    rw [advance]
    split
    · exact bound
    · rename_i composite
      have different : p ≠ q := by
        rintro rfl
        exact composite ((OddWeirdTinySearch.primeTest_true p).mpr prime)
      exact ih (by omega)

private theorem weaken {p q : ℕ} {xs : Coordinates} (bound : p ≤ q) (fit : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    rcases x with ⟨r,e⟩
    exact ⟨bound.trans fit.1,fit.2⟩

private def minimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => (advance 32 p)^2
  | p, r+2 => let q := advance 32 p; q*minimum (q+1) (r+1)

private def ceiling : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; limitingIndex q*ceiling (q+1) r

theorem minimum_mono_length {p : ℕ} (positive : 1 ≤ p) : Monotone (minimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero =>
    have qpos := positive.trans (advance_ge p 32)
    simpa only [minimum,one_pow] using Nat.pow_le_pow_left qpos 2
  | one =>
    have near := advance_ge (advance 32 p+1) 32
    have after : advance 32 p ≤ (advance 32 (advance 32 p+1))^2 :=
      (Nat.le_succ _).trans (near.trans (Nat.le_self_pow (by decide) _))
    simpa only [minimum,pow_two] using Nat.mul_le_mul_left (advance 32 p) after
  | more r _ ih =>
    simpa only [minimum] using Nat.mul_le_mul_left (advance 32 p) (ih (p:=advance 32 p+1) (by omega))

theorem minimum_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) (rep : LastRepeated xs) :
    minimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [minimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime 32
    cases xs with
    | nil =>
      have product := (Nat.pow_le_pow_left lower 2).trans (Nat.pow_le_pow_right prime.pos rep)
      simpa [minimum,number] using product
    | cons y ys =>
      have base := lower.trans (Nat.le_self_pow positive.ne' q)
      have tail := ih (weaken (by omega : advance 32 p+1 ≤ q+2) rest) rep
      exact Nat.mul_le_mul base tail

theorem ceiling_nonneg {p : ℕ} (positive : 1 < p) (r : ℕ) : 0 ≤ ceiling p r := by
  induction r generalizing p with
  | zero => simp [ceiling]
  | succ r ih =>
    have qpos := positive.trans_le (advance_ge p 32)
    exact mul_nonneg (limitingIndex_nonneg qpos) (ih (by omega))

theorem prod_le_ceiling {p : ℕ} {xs : Coordinates} (positive : 1 < p) (fit : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ ceiling p xs.length := by
  induction xs generalizing p with
  | nil => simp [ceiling]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,_,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have qpos := positive.trans_le (advance_ge p 32)
    have first := (index_le_limitingIndex (e:=e) prime.one_lt).trans (limitingIndex_antitone qpos lower)
    have tail := ih (by omega : 1 < advance 32 p+1) (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact mul_le_mul first tail (coordinate_prod_nonneg xs) (limitingIndex_nonneg qpos)

theorem feasible {m s p : ℕ} {xs : Coordinates} {C : ℚ} (mPos : 0 < m) (pPos : 1 < p)
    (cover : (s:ℚ)/m ≤ C) (fit : TailFits p xs) (rep : LastRepeated xs)
    (size : m*number xs < 10^21) (abundant : 2*(m*number xs) < s*divisorSum xs) :
    m*minimum p xs.length < 10^21 ∧ 2 < C*ceiling p xs.length := by
  refine ⟨(Nat.mul_le_mul_left m (minimum_le fit rep)).trans_lt size,?_⟩
  have positive : 0 < m*number xs := Nat.mul_pos mPos (number_pos (tail_primes fit))
  have ratio : (2:ℚ) < ((s*divisorSum xs:ℕ):ℚ)/((m*number xs:ℕ):ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast positive)]
    exact_mod_cast abundant
  have rearranged : ((s*divisorSum xs:ℕ):ℚ)/((m*number xs:ℕ):ℚ) =
      (s:ℚ)/m * (xs.map fun x => index x.1 x.2).prod := by
    rw [coordinate_index_eq]
    push_cast
    rw [div_mul_div_comm]
  rw [rearranged] at ratio
  exact ratio.trans_le (mul_le_mul cover (prod_le_ceiling pPos fit)
    (coordinate_prod_nonneg xs) (le_trans (by positivity) cover))

private def possible (base p r : ℕ) (upper : ℚ) : Prop :=
  base*minimum p r < 10^21 ∧ 2 < upper*ceiling p r

private instance (base p r : ℕ) (upper : ℚ) : Decidable (possible base p r upper) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem firstPrimeBelowNineteen (r : ℕ) (rLo : 5 ≤ r) (rHi : r ≤ 12) :
    ¬ possible (3^8) 19 r (3/2) := by
  interval_cases r <;> decide +kernel

theorem afterFiveBelowOneHundredFive (r : ℕ) (rLo : 4 ≤ r) (rHi : r ≤ 13) :
    ¬ possible (3^5*5) 105 r (15/8) := by
  interval_cases r <;> decide +kernel

theorem boundSecondPrime (p r : ℕ) (pCases : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17)
    (rLo : 4 ≤ r) (rHi : r ≤ 11) :
    let cutoff := if p=7 then 47 else if p=11 then 31 else 29
    ¬ possible (3^8*p) cutoff r ((3/2)*(p:ℚ)/(p-1)) := by
  rcases pCases with rfl | rfl | rfl | rfl <;> interval_cases r <;> decide +kernel

theorem specialPairLength (r : ℕ) (rLo : 3 ≤ r) (rHi : r ≤ 11) :
    possible (3^8*17*23) 25 r ((3/2)*(17/16)*(23/22)) → r = 7 := by
  interval_cases r <;> decide +kernel

theorem specialPairThirdPrime : ¬ possible (3^8*17*23) 31 7 ((3/2)*(17/16)*(23/22)) := by
  decide +kernel

theorem specialPairImpossible (a b c : ℕ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (size : 3^8*17^a*23^b*29^c*minimum 31 6 < 10^21)
    (abundance : 2 < (3/2)*index 17 a*index 23 b*index 29 c*ceiling 31 6) : False := by
  have excludes (a0 b0 c0 : ℕ) (ha : a0 ≤ a) (hb : b0 ≤ b) (hc : c0 ≤ c)
      (large : 10^21 ≤ 3^8*17^a0*23^b0*29^c0*minimum 31 6) : False := by
    exact size.not_ge (large.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha))
        (Nat.pow_le_pow_right (by decide) hb)) (Nat.pow_le_pow_right (by decide) hc))))
  have aSmall : a ≤ 2 := by
    by_contra! h
    exact excludes 3 1 1 (by omega) bp cp (by decide +kernel)
  have bSmall : b ≤ 2 := by
    by_contra! h
    exact excludes 1 3 1 ap (by omega) cp (by decide +kernel)
  have cSmall : c ≤ 2 := by
    by_contra! h
    exact excludes 1 1 3 ap bp (by omega) (by decide +kernel)
  interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals
    first
    | exact abundance.not_ge (by decide +kernel)
    | exact size.not_ge (by decide +kernel)


end OddWeirdPrimeFloors

namespace OddWeirdTinySearch
open OddWeirdNoFiveCoordinates OddWeirdPrimeFloors ArithmeticFunction Finset
private theorem last_repeated (xs : Coordinates) {q e : ℕ} (rep : 2 ≤ e) :
    LastRepeated (xs ++ [(q,e)]) := by
  induction xs with
  | nil => simpa [LastRepeated] using rep
  | cons x xs ih =>
    cases xs with
    | nil => simpa [LastRepeated] using rep
    | cons y ys => simpa [LastRepeated] using ih

private theorem noFiveBase {b q e : ℕ} (three : 3 ∣ b) (noFive : ¬ 5 ∣ b)
    (prime : q.Prime) (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card) :
    ∃ ys : Coordinates, primeCoordinates b = (3,b.factorization 3)::ys ∧
      4 ≤ ys.length ∧ TailFits 7 (ys++[(q,e)]) ∧
      PrimeCoordinates ((3,b.factorization 3)::(ys++[(q,e)])) := by
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self _ (by omega)).trans (dvd_mul_left _ _))
  obtain ⟨ys,coords,minimum⟩ := primeCoordinates_three oddB three
  have cardinal : (b*q^e).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul oddB.pos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) prime, Finset.union_singleton]
    exact Finset.card_insert_of_notMem fun mem => (Nat.lt_irrefl _) (largest q mem)
  have baseCard := primeCoordinates_length b
  rw [coords,List.length_cons] at baseCard
  have slotsLo : 4 ≤ ys.length := by omega
  have inBase (x : ℕ×ℕ) (mem : x∈ys) : x∈primeCoordinates b := by rw [coords]; simp [mem]
  have lower x (mem : x∈ys) : 7≤x.1 := by
    have five := minimum x mem
    have xOdd := primeCoordinates_odd oddB (inBase x mem)
    have neq : x.1 ≠ 5 := by
      intro eq
      have divides := (Nat.mem_primeFactors.mp (mem_primeCoordinates.mp (inBase x mem)).1).2.1
      exact noFive (by simpa only [eq] using divides)
    obtain ⟨k,hk⟩ := xOdd
    omega
  have qLarge : 7≤q := by
    cases ys with
    | nil => simp at slotsLo
    | cons x ys =>
      have mem := inBase x (by simp)
      have below := largest x.1 (mem_primeCoordinates.mp mem).1
      exact (lower x (by simp)).trans below.le
  have sorted := primeCoordinates_pairwise b
  rw [coords] at sorted
  have suffixOrder : (ys++[(q,e)]).Pairwise (fun a z => a.1<z.1) := by
    refine List.pairwise_append.mpr ⟨(List.pairwise_cons.mp sorted).2,by simp,?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact largest x.1 (mem_primeCoordinates.mp (inBase x hx)).1
  have factors (x : ℕ×ℕ) (mem : x∈ys++[(q,e)]) : x.1.Prime ∧ Odd x.1 ∧ 0<x.2 := by
    rcases List.mem_append.mp mem with left | right
    · have h := inBase x left
      exact ⟨(primeCoordinates_prime_pos h).1,primeCoordinates_odd oddB h,(primeCoordinates_prime_pos h).2⟩
    · rw [List.mem_singleton.mp right]
      exact ⟨prime,oddQ,by omega⟩
  have fit : TailFits 7 (ys++[(q,e)]) := by
    refine tailFits_of_sorted (by decide) (fun x mem => ?_) factors suffixOrder
    rcases List.mem_append.mp mem with left | right
    · exact lower x left
    · simpa only [List.mem_singleton.mp right] using qLarge
  refine ⟨ys,coords,slotsLo,fit,fun x mem => ?_,List.pairwise_cons.mpr ⟨?_,suffixOrder⟩⟩
  · rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.prime_three
    · exact (factors x rest).1
  · intro x mem
    rcases List.mem_append.mp mem with left | right
    · have low := lower x left
      omega
    · rw [List.mem_singleton.mp right]
      omega


end OddWeirdTinySearch

namespace OddWeirdNoFiveCentralBase

open Finset

private def represented (D : Finset ℕ) (u : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = u

private def central (D : Finset ℕ) (L : ℕ) : Prop :=
  ∀ u, L ≤ u → u + L ≤ ∑ d ∈ D, d → represented D u

private def subsetBits : List ℕ → ℕ
  | [] => 1
  | d :: rest => let bits := subsetBits rest; bits ||| (bits <<< d)

theorem represented_of_testBit {D : List ℕ} (distinct : D.Nodup) {u : ℕ}
    (hit : (subsetBits D).testBit u = true) : represented D.toFinset u := by
  induction D generalizing u with
  | nil =>
    change (1 : ℕ).testBit u = true at hit
    have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    subst u
    exact ⟨∅,empty_subset _,sum_empty⟩
  | cons d rest ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
    simp only [subsetBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with without | ⟨le,withHead⟩
    · obtain ⟨S,sub,total⟩ := ih nodup without
      rw [List.toFinset_cons]
      exact ⟨S,sub.trans (subset_insert d rest.toFinset),total⟩
    · obtain ⟨S,sub,total⟩ := ih nodup withHead
      have freshS : d ∉ S := fun h => fresh (List.mem_toFinset.mp (sub h))
      rw [List.toFinset_cons]
      refine ⟨insert d S,insert_subset_insert d sub,?_⟩
      rw [sum_insert freshS,total]
      omega

private def centralBits (D : List ℕ) (L : ℕ) : Bool :=
  let total := ∑ d ∈ D.toFinset, d
  let bits := subsetBits D
  (List.range (total+1)).all fun u => !(decide (L ≤ u ∧ u+L ≤ total)) || bits.testBit u

theorem central_of_bits {D : List ℕ} {L : ℕ} (distinct : D.Nodup)
    (verified : centralBits D L = true) : central D.toFinset L := by
  intro u low high
  have listed : u ∈ List.range ((∑ d ∈ D.toFinset, d)+1) := List.mem_range.mpr (by omega)
  change ((List.range ((∑ d ∈ D.toFinset, d)+1)).all fun u =>
    !(decide (L ≤ u ∧ u+L ≤ ∑ d ∈ D.toFinset, d)) || (subsetBits D).testBit u) = true at verified
  have tested := List.all_eq_true.mp verified u listed
  exact represented_of_testBit distinct (by simpa only [low,high,and_self,decide_true,Bool.not_true,
    Bool.false_or] using tested)

private def dense (b lower upper : ℕ) : Prop :=
  ∀ x, lower ≤ x → x < upper → ∃ d, d ∣ b ∧ d ≤ x ∧ x < 2*d

theorem dense_mul {b lower upper p : ℕ} (covered : dense b lower upper)
    (positive : 0 < p) (overlap : lower*p ≤ upper) : dense (b*p) lower (upper*p) := by
  intro x low high
  by_cases first : x < upper
  · obtain ⟨d,dvd,le,lt⟩ := covered x low first
    exact ⟨d,dvd.trans (dvd_mul_right b p),le,lt⟩
  · have dividedLow : lower ≤ x/p :=
      (Nat.le_div_iff_mul_le positive).mpr (overlap.trans (Nat.le_of_not_gt first))
    have dividedHigh : x/p < upper := (Nat.div_lt_iff_lt_mul positive).mpr high
    obtain ⟨d,dvd,le,lt⟩ := covered (x/p) dividedLow dividedHigh
    refine ⟨d*p,mul_dvd_mul_right dvd p,?_,?_⟩
    · exact (Nat.mul_le_mul_right p le).trans (Nat.div_mul_le_self x p)
    · simpa only [Nat.mul_assoc] using (Nat.div_lt_iff_lt_mul positive).mp lt

theorem dense_pow {b lower upper p : ℕ} (covered : dense b lower upper)
    (positive : 0 < p) (overlap : lower*p ≤ upper) (e : ℕ) :
    dense (b*p^e) lower (upper*p^e) := by
  induction e with
  | zero => simpa using covered
  | succ e ih =>
    have wider : upper ≤ upper*p^e := Nat.le_mul_of_pos_right _ (pow_pos positive _)
    simpa only [pow_succ, Nat.mul_assoc] using dense_mul ih positive (overlap.trans wider)

theorem dense_three_five {v : ℕ} (hv : 2 ≤ v) : dense (3^v*5) 3 (3^(v-1)*5) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hv
  have base : dense 45 3 15 := by
    intro x low high
    by_cases small : x < 5
    · exact ⟨3,by decide,low,by omega⟩
    · by_cases middle : x < 9
      · exact ⟨5,by decide,by omega,by omega⟩
      · exact ⟨9,by decide,by omega,by omega⟩
  have full := dense_pow base (p := 3) (by decide) (by decide) e
  have next : 2+e-1 = 1+e := by omega
  rw [next,pow_add,pow_add]
  norm_num [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at full ⊢
  convert full using 1
  ring

theorem dense_thirds_pow {b p : ℕ} (multiple : 3 ∣ b) (covered : dense b 3 (b/3))
    (positive : 0 < p) (fits : 9*p ≤ b) (e : ℕ) : dense (b*p^e) 3 (b*p^e/3) := by
  have overlap : 3*p ≤ b/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    omega
  have factor : (b/3)*p^e = b*p^e/3 := by
    obtain ⟨k,rfl⟩ := multiple
    simp only [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  simpa only [factor] using dense_pow covered positive overlap e

theorem fit_of_cap {b p k N : ℕ} (positive : 0 < b) (power : k ≠ 0)
    (cap : b*p^k < N) (scale : 9^k*N ≤ b^(k+1)) : 9*p ≤ b := by
  by_contra! tooLarge
  have less : b^(k+1) < 9^k*(b*p^k) := by
    calc
      b^(k+1) = b*b^k := pow_succ' b k
      _ < b*(9*p)^k := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left tooLarge power) positive
      _ = 9^k*(b*p^k) := by rw [mul_pow]; ac_rfl
  have final := Nat.mul_lt_mul_of_pos_left cap (pow_pos (by decide : 0 < (9:ℕ)) k)
  exact (not_lt_of_ge scale) (less.trans final)

theorem dense_next {b lower upper previous next : ℕ} (covered : dense b lower upper)
    (low : lower ≤ previous) (order : previous < next) (high : next ≤ upper)
    (adjacent : ∀ d, d ∣ b → d < next → d ≤ previous) : next ≤ 2*previous := by
  obtain ⟨d,dvd,before,after⟩ := covered (next-1) (by omega) (by omega)
  have below := adjacent d dvd (by omega)
  omega

/-- The two translates of the central interval overlap or are adjacent. -/
theorem insert_central {D : Finset ℕ} {d L : ℕ} (fresh : d ∉ D)
    (overlap : d + 2*L ≤ (∑ e ∈ D, e) + 1) (cover : central D L) :
    central (insert d D) L := by
  intro u low high
  rw [sum_insert fresh] at high
  by_cases inside : u + L ≤ ∑ e ∈ D, e
  · obtain ⟨S, sub, total⟩ := cover u low inside
    exact ⟨S, sub.trans (subset_insert d D),total⟩
  · have lower : L ≤ u - d := by omega
    have upper : u - d + L ≤ ∑ e ∈ D, e := by omega
    obtain ⟨S, sub, total⟩ := cover (u-d) lower upper
    have freshS : d ∉ S := fun h => fresh (sub h)
    refine ⟨insert d S, insert_subset_insert d sub, ?_⟩
    rw [sum_insert freshS, total]
    omega

private def appendFits (L : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | S, d :: rest => d + 2*L ≤ S+1 ∧ appendFits L (S+d) rest

theorem append_central {D : Finset ℕ} {L : ℕ} {tail : List ℕ}
    (cover : central D L) (different : tail.Nodup) (new : ∀ d ∈ tail, d ∉ D)
    (fits : appendFits L (∑ e ∈ D,e) tail) : central (D ∪ tail.toFinset) L := by
  induction tail generalizing D with
  | nil => simpa using cover
  | cons d rest ih =>
    have fresh := new d (by simp)
    obtain ⟨notRest, nodupRest⟩ := List.nodup_cons.mp different
    have newRest : ∀ e ∈ rest, e ∉ insert d D := by
      intro e he inside
      rcases mem_insert.mp inside with eq | inside
      · exact notRest (eq ▸ he)
      · exact new e (by simp [he]) inside
    have expanded := insert_central fresh fits.1 cover
    have fitsRest : appendFits L (∑ e ∈ insert d D,e) rest := by
      simpa only [sum_insert fresh,add_comm] using fits.2
    have joined := ih expanded nodupRest newRest fitsRest
    simpa only [List.toFinset_cons, union_insert, insert_union] using joined

/-- Extend a seed by adding the least missing proper divisor at each step. -/
theorem central_of_dense {b lower upper L : ℕ} (covered : dense b lower upper)
    (properUpper : ∀ d ∈ b.properDivisors, d ≤ upper) (upperProper : upper ≤ b)
    {D : Finset ℕ} {top : ℕ} (sub : D ⊆ b.properDivisors) (low : lower ≤ top)
    (coversTop : ∀ d ∈ D, d ≤ top) (width : 2*top+2*L ≤ (∑ e ∈ D, e)+1)
    (cover : central D L) : central b.properDivisors L := by
  generalize sizeEq : (b.properDivisors \ D).card = size
  induction size using Nat.strong_induction_on generalizing D top with
  | h size ih =>
    let missing := b.properDivisors \ D
    by_cases nonempty : missing.Nonempty
    · let d := missing.min' nonempty
      have hd : d ∈ missing := min'_mem missing nonempty
      obtain ⟨proper,fresh⟩ := mem_sdiff.mp hd
      have nextFits : d ≤ 2*top := by
        by_cases small : d ≤ top
        · omega
        · obtain ⟨e,dvd,before,after⟩ := covered (d-1) (by omega)
            (by have := properUpper d proper; omega)
          have eProper : e ∈ b.properDivisors := Nat.mem_properDivisors.mpr
            ⟨dvd,by have := properUpper d proper; omega⟩
          have eIn : e ∈ D := by
            by_contra absent
            have eMissing : e ∈ missing := mem_sdiff.mpr ⟨eProper,absent⟩
            have le := min'_le missing e eMissing
            change d ≤ e at le
            omega
          have le := coversTop e eIn
          omega
      have extended := insert_central fresh (by omega) cover
      have remains : b.properDivisors \ insert d D = missing.erase d := by
        ext e
        simp only [missing,mem_sdiff,mem_insert,not_or,mem_erase]
        tauto
      have decreases : (b.properDivisors \ insert d D).card < size := by
        rw [remains, ← sizeEq]
        exact card_erase_lt_of_mem hd
      apply ih _ decreases (D:=insert d D) (top:=max d top)
      · exact insert_subset proper sub
      · exact low.trans (le_max_right _ _)
      · intro e he
        rcases mem_insert.mp he with rfl | existing
        · exact le_max_left _ _
        · exact (coversTop _ existing).trans (le_max_right _ _)
      · rw [sum_insert fresh]
        rcases le_total d top with smaller | larger
        · rw [max_eq_right smaller]
          omega
        · rw [max_eq_left larger]
          omega
      · exact extended
      · rfl
    · have eq : D = b.properDivisors := by
        refine Subset.antisymm sub ?_
        intro e he
        by_contra absent
        exact nonempty ⟨e,mem_sdiff.mpr ⟨he,absent⟩⟩
      simpa only [eq] using cover

/-- A central interval and zero give the required predecessor at every position below the total. -/
theorem central_gap {D : Finset ℕ} {L k : ℕ} (cover : central D L)
    (wide : 2*L ≤ ∑ d ∈ D, d) (hk : k < ∑ d ∈ D, d) :
    ∃ i, represented D i ∧ i ≤ k ∧ k < i + (L+1) := by
  by_cases low : k < L
  · exact ⟨0,⟨∅,empty_subset _,sum_empty⟩,by omega,by omega⟩
  · let P := ∑ d ∈ D, d
    change 2*L ≤ P at wide
    change k < P at hk
    let i := min k (P-L)
    have lower : L ≤ i := le_min (by omega) (by omega)
    have ile : i ≤ k := min_le_left _ _
    have cap : i ≤ P-L := min_le_right _ _
    refine ⟨i,cover i lower (by change i+L ≤ P; omega),ile,?_⟩
    by_cases inRange : k ≤ P-L
    · rw [show i = k from min_eq_left inRange]
      omega
    · rw [show i = P-L from min_eq_right (by omega)]
      omega

private def representedInt (D : Finset ℕ) (u : ℤ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, (d : ℤ) = u

private theorem cast_represented {D : Finset ℕ} {u : ℕ} (h : represented D u) :
    representedInt D u := by
  obtain ⟨S,sub,sumEq⟩ := h
  exact ⟨S,sub,by rw [← Nat.cast_sum,sumEq]⟩

theorem central_int {D : Finset ℕ} {L : ℕ} (cover : central D L) {y : ℤ}
    (low : (L : ℤ) ≤ y) (high : y ≤ (∑ e ∈ D, (e : ℤ)) - L) : representedInt D y := by
  have yNat : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
  have lowNat : L ≤ y.toNat := by exact_mod_cast (show (L : ℤ) ≤ y.toNat by rwa [yNat])
  have highNat : y.toNat + L ≤ ∑ e ∈ D, e := by
    rw [← Nat.cast_sum] at high
    exact_mod_cast (show (y.toNat : ℤ) + L ≤ ((∑ e ∈ D, e : ℕ) : ℤ) by
      rw [yNat]
      omega)
  simpa only [yNat] using cast_represented (cover y.toNat lowNat highNat)

theorem gap_int {D : Finset ℕ} {L : ℕ} (cover : central D L) (width : 2*L ≤ ∑ d ∈ D, d)
    {k : ℤ} (zero : 0 ≤ k) (high : k < ∑ d ∈ D, (d : ℤ)) :
    ∃ i : ℤ, representedInt D i ∧ k-(L+1 : ℤ) < i ∧ i ≤ k := by
  have kNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg zero
  have smaller : k.toNat < ∑ d ∈ D, d := by
    rw [← Nat.cast_sum] at high
    exact_mod_cast (show (k.toNat : ℤ) < ((∑ d ∈ D, d : ℕ) : ℤ) by rwa [kNat])
  obtain ⟨i,represented,below,above⟩ := central_gap cover width smaller
  refine ⟨i,cast_represented represented,?_,?_⟩
  · have translated : (k.toNat : ℤ) < (i : ℤ) + (L+1 : ℤ) := by exact_mod_cast above
    rw [kNat] at translated
    omega
  · rw [← kNat]
    exact_mod_cast below

theorem excess_small_of_center {D : Finset ℕ} {L : ℕ} {E G : ℤ}
    (size : 2004078 ≤ ∑ d ∈ D, d) (marginLow : 1 ≤ L) (marginHigh : L ≤ 315) (cover : central D L)
    (remaining : ∀ l g : ℤ, 1 ≤ l → 1 ≤ g →
      (2*g+1)*(2*l+8*g+8) ≤ ∑ d ∈ D, (d : ℤ) →
      (∀ y : ℤ, l ≤ y → y ≤ (∑ d ∈ D, (d : ℤ))-l → representedInt D y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ D, (d : ℤ) → ∃ i, representedInt D i ∧ k-g < i ∧ i ≤ k) →
      E < l ∧ G < l) : E < 315 ∧ G < 315 := by
  have left : 2*(L+1)+1 ≤ 633 := by omega
  have right : 2*L+8*(L+1)+8 ≤ 3166 := by omega
  have sizeNat : (2*(L+1)+1)*(2*L+8*(L+1)+8) ≤ ∑ d ∈ D, d :=
    (Nat.mul_le_mul left right).trans size
  have sizeInt : (2*((L:ℤ)+1)+1)*(2*(L:ℤ)+8*((L:ℤ)+1)+8) ≤ ∑ d ∈ D, (d : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast sizeNat
  have width : 2*L ≤ ∑ d ∈ D, d := by omega
  have bound := remaining L ((L:ℤ)+1) (by exact_mod_cast marginLow) (by omega) sizeInt
    (fun _ lo hi => central_int cover lo hi) (fun _ lo hi => gap_int cover width lo hi)
  have upper : (L:ℤ) ≤ 315 := by exact_mod_cast marginHigh
  exact ⟨bound.1.trans_le upper,bound.2.trans_le upper⟩

end OddWeirdNoFiveCentralBase

namespace OddWeirdNoFiveCentralBase

open Finset

private theorem liftSummands {A B : Finset ℕ} {p x y : ℕ} (positive : 0 < p)
    (separate : Disjoint A (B.image (p * ·))) (left : represented A x) (right : represented B y) :
    represented (A ∪ B.image (p * ·)) (x+p*y) := by
  obtain ⟨S,hs,totalS⟩ := left
  obtain ⟨T,ht,totalT⟩ := right
  have scaled := Finset.image_subset_image ht (f := (p * ·))
  have disjoint : Disjoint S (T.image (p * ·)) := separate.mono hs scaled
  refine ⟨S ∪ T.image (p * ·), Finset.union_subset_union hs scaled, ?_⟩
  rw [Finset.sum_union disjoint, totalS, Finset.sum_image, ← Finset.mul_sum, totalT]
  intro a _ b _ eq
  exact Nat.eq_of_mul_eq_mul_left positive eq

private theorem coveredDecomposition {p a b L u : ℕ} (positive : 0 < p) (Lpos : 0 < L)
    (firstWidth : p*L+2*L ≤ a+1) (secondWidth : 2*L ≤ b) (lo : L ≤ u) (hi : u+L ≤ a+p*b) :
    ∃ x y, L ≤ x ∧ x+L ≤ a ∧ (y=0 ∨ y=b ∨ L ≤ y ∧ y+L ≤ b) ∧ u=x+p*y := by
  by_cases first : u < p*L+L
  · exact ⟨u,0,lo,by omega,Or.inl rfl,by simp⟩
  have cut : p*(b-L)+p*L = p*b := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : L ≤ b)]
  by_cases top : a-L+p*(b-L) < u
  · have xlo : L+p*b ≤ u := by omega
    exact ⟨u-p*b,b,by omega,by omega,Or.inr (Or.inl rfl),by omega⟩
  let y := min (b-L) ((u-L)/p)
  have yLow : L ≤ y := le_min (by omega) ((Nat.le_div_iff_mul_le positive).mpr (by rw [Nat.mul_comm L p]; omega))
  have yHigh : y ≤ b-L := min_le_left _ _
  have py : p*y ≤ u-L := by
    exact (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le _ _)
  have residual : u - p*y + L ≤ a := by
    by_cases atCap : b-L ≤ (u-L)/p
    · have eq : y = b-L := min_eq_left atCap
      rw [eq]
      omega
    · have eq : y = (u-L)/p := min_eq_right (by omega)
      have remBound : (u-L)%p < p := Nat.mod_lt _ positive
      have divide := Nat.mod_add_div (u-L) p
      have pSmall : p ≤ p*L := by
        simpa using Nat.mul_le_mul_left p (show 1 ≤ L by omega)
      rw [eq]
      omega
  exact ⟨u-p*y,y,by omega,residual,Or.inr (Or.inr ⟨yLow,by omega⟩),by omega⟩

theorem addScaledCentral {A B : Finset ℕ} {p L : ℕ} (positive : 0 < p) (Lpos : 0 < L)
    (coverA : central A L) (coverB : central B L) (separate : Disjoint A (B.image (p * ·)))
    (firstWidth : p*L+2*L ≤ (∑ d ∈ A, d)+1) (secondWidth : 2*L ≤ ∑ d ∈ B, d) :
    central (A ∪ B.image (p * ·)) L := by
  intro u lo hi
  have total : ∑ d ∈ A ∪ B.image (p * ·), d = (∑ d ∈ A, d)+p*(∑ d ∈ B, d) := by
    rw [Finset.sum_union separate, Finset.sum_image, ← Finset.mul_sum]
    intro a _ b _ eq
    exact Nat.eq_of_mul_eq_mul_left positive eq
  rw [total] at hi
  obtain ⟨x,y,xLo,xHi,yCases,rfl⟩ := coveredDecomposition positive Lpos firstWidth secondWidth lo hi
  apply liftSummands positive separate (coverA x xLo xHi)
  rcases yCases with rfl | rfl | ⟨lo,hi⟩
  · exact ⟨∅,empty_subset _,sum_empty⟩
  · exact ⟨B,Subset.rfl,rfl⟩
  · exact coverB y lo hi

private theorem newPowerNotDivides {m p : ℕ} (prime : p.Prime) (coprime : m.Coprime p)
    (k : ℕ) : ¬ p^(k+1) ∣ m*p^k := by
  intro divides
  have onlyPower := ((coprime.pow_right (k+1)).symm.dvd_mul_left).mp divides
  have tooSmall : p^k < p^(k+1) := by
    rw [pow_succ]
    simpa using Nat.mul_lt_mul_of_pos_left prime.one_lt (pow_pos prime.pos k)
  exact tooSmall.not_ge (Nat.le_of_dvd (pow_pos prime.pos _) onlyPower)

private theorem smallerInOldLayer {m p k d : ℕ} (prime : p.Prime)
    (divides : d ∣ m*p^(k+1)) (notNew : ¬ p^(k+1) ∣ d) : d ∣ m*p^k := by
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  obtain ⟨e,he,rfl⟩ := (Nat.dvd_prime_pow prime).mp hy
  have lower : e ≤ k := by
    by_contra! h
    have eq : e = k+1 := by omega
    subst e
    exact notNew (dvd_mul_left _ _)
  exact mul_dvd_mul hx (pow_dvd_pow _ lower)

private theorem newProperDivisors {m p : ℕ} (mPos : 0 < m) (prime : p.Prime) (k : ℕ) :
    (m*p^(k+1)).properDivisors = insert (m*p^k)
      ((m*p^k).properDivisors ∪ m.properDivisors.image (p^(k+1) * ·)) := by
  have pK := pow_pos prime.pos k
  have pNext := pow_pos prime.pos (k+1)
  have oldSize : m*p^k < m*p^(k+1) := by
    rw [pow_succ,← Nat.mul_assoc]
    simpa using Nat.mul_lt_mul_of_pos_left prime.one_lt (Nat.mul_pos mPos pK)
  have oldDvd : m*p^k ∣ m*p^(k+1) := mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  ext d
  simp only [Nat.mem_properDivisors,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
  constructor
  · intro ⟨divides,small⟩
    by_cases new : p^(k+1) ∣ d
    · obtain ⟨z,rfl⟩ := new
      rw [Nat.mul_comm m] at divides small
      have divides' : z ∣ m := Nat.dvd_of_mul_dvd_mul_left pNext divides
      have small' : z < m := Nat.lt_of_mul_lt_mul_left small
      exact Or.inr (Or.inr ⟨z,⟨divides',small'⟩,rfl⟩)
    · have old := smallerInOldLayer prime divides new
      have le := Nat.le_of_dvd (Nat.mul_pos mPos pK) old
      by_cases equals : d = m*p^k
      · exact Or.inl equals
      · exact Or.inr (Or.inl ⟨old,lt_of_le_of_ne le equals⟩)
  · rintro (rfl | ⟨divides,small⟩ | ⟨z,⟨divides,small⟩,rfl⟩)
    · exact ⟨oldDvd,oldSize⟩
    · exact ⟨divides.trans oldDvd,small.trans oldSize⟩
    · rw [Nat.mul_comm m]
      exact ⟨mul_dvd_mul_left _ divides,Nat.mul_lt_mul_of_pos_left small pNext⟩

theorem centralPrimePowers {m p L : ℕ} (mPos : 0 < m) (prime : p.Prime) (coprime : m.Coprime p)
    (Lpos : 0 < L) (cover : central m.properDivisors L)
    (width : p*L+2*L ≤ ∑ d ∈ m.properDivisors, d)
    (lastFits : m+2*L ≤ p*(∑ d ∈ m.properDivisors, d)) (e : ℕ) :
    central (m*p^e).properDivisors L := by
  induction e with
  | zero => simpa using cover
  | succ k ih =>
    let A := (m*p^k).properDivisors
    let B := m.properDivisors
    let P := ∑ d ∈ B, d
    let t := p^k
    let s := p^(k+1)
    have tPos : 0 < t := pow_pos prime.pos _
    have sPos : 0 < s := pow_pos prime.pos _
    have sEq : s = p*t := by simp [s,t,pow_succ']
    have sums (scale : ℕ) (positive : 0 < scale) : ∑ d ∈ B.image (scale * ·), d = scale*P := by
      rw [Finset.sum_image,Finset.mul_sum]
      intro x _ y _ eq
      exact Nat.eq_of_mul_eq_mul_left positive eq
    have projected : B.image (t * ·) ⊆ A := by
      intro d mem
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨divides,small⟩ := Nat.mem_properDivisors.mp hx
      apply Nat.mem_properDivisors.mpr
      change t*x ∣ m*t ∧ t*x < m*t
      rw [Nat.mul_comm m]
      exact ⟨mul_dvd_mul_left _ divides,Nat.mul_lt_mul_of_pos_left small tPos⟩
    have oldEnough : t*P ≤ ∑ d ∈ A, d := sums t tPos ▸ Finset.sum_le_sum_of_subset projected
    have layerNeverOld : ∀ d ∈ B.image (s * ·), ¬ d ∣ m*p^k := by
      intro d mem dvd
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp mem
      exact newPowerNotDivides prime coprime k ((dvd_mul_right s x).trans dvd)
    have separate : Disjoint A (B.image (s * ·)) := by
      rw [Finset.disjoint_left]
      intro d old new
      exact layerNeverOld d new (Nat.mem_properDivisors.mp old).1
    have repeatWidth : s*L+2*L ≤ ∑ d ∈ A, d := by
      have longer := (Nat.mul_le_mul_left t width).trans oldEnough
      have second : 2*L ≤ t*(2*L) := Nat.le_mul_of_pos_left _ tPos
      rw [Nat.mul_add] at longer
      have scaled : t*(p*L) = s*L := by rw [sEq]; ac_rfl
      rw [scaled] at longer
      omega
    have firstWidth : s*L+2*L ≤ (∑ d ∈ A, d)+1 := by omega
    have secondWidth : 2*L ≤ ∑ d ∈ B, d := width.trans' (Nat.le_add_left _ _)
    have new := addScaledCentral sPos Lpos (show central A L from ih)
      (show central B L from cover) separate firstWidth secondWidth
    have fresh : m*p^k ∉ A ∪ B.image (s * ·) := by
      intro mem
      rcases Finset.mem_union.mp mem with old | new
      · exact (Nat.mem_properDivisors.mp old).2.false
      · exact layerNeverOld _ new (dvd_refl _)
    have endFits : m*p^k +2*L ≤ (∑ d ∈ A ∪ B.image (s * ·), d) + 1 := by
      have wide := Nat.mul_le_mul_right t lastFits
      rw [Nat.add_mul] at wide
      have right : (p*P)*t = s*P := by rw [sEq]; ac_rfl
      rw [right] at wide
      have scaled : 2*L ≤ (2*L)*t := Nat.le_mul_of_pos_right _ tPos
      have layers : (∑ d ∈ B.image (s * ·), d) ≤ ∑ d ∈ A ∪ B.image (s * ·), d :=
        Finset.sum_le_sum_of_subset Finset.subset_union_right
      rw [sums _ sPos] at layers
      change m*t+2*L ≤ _
      omega
    rw [newProperDivisors mPos prime k]
    exact insert_central fresh endFits new

end OddWeirdNoFiveCentralBase

namespace OddWeirdInitialIntervals

open Finset OddWeirdNoFiveCentralBase OddWeirdPrimeFloors

private def base (p r v a c : ℕ) : ℕ := 3^v*p^a*r^c

private def coordinateTuples (v a c : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (v+1)).product ((List.range (a+1)).product (List.range (c+1)))

private def coordinateValues (p r v a c : ℕ) : List ℕ :=
  (coordinateTuples v a c).map fun (i,j,k) => 3^i*p^j*r^k

private theorem coordinateValues_nodup {p r v a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime)
    (pLarge : 3 < p) (rLarge : p < r) : (coordinateValues p r v a c).Nodup := by
  have f (i j k : ℕ) : (3^i*p^j*r^k).factorization =
      Finsupp.single 3 i + Finsupp.single p j + Finsupp.single r k := by
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ pPrime.ne_zero))
      (pow_ne_zero _ rPrime.ne_zero),Nat.factorization_mul (pow_ne_zero _ (by decide))
      (pow_ne_zero _ pPrime.ne_zero),Nat.prime_three.factorization_pow,pPrime.factorization_pow,rPrime.factorization_pow]
  have injective : Function.Injective (fun t : ℕ × ℕ × ℕ => 3^t.1*p^t.2.1*r^t.2.2) := by
    rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ equal
    have h := congrArg Nat.factorization equal
    change (3^i*p^j*r^k).factorization = (3^i'*p^j'*r^k').factorization at h
    rw [f,f] at h
    have ip := congrArg (fun x : ℕ →₀ ℕ => x 3) h
    have jp := congrArg (fun x : ℕ →₀ ℕ => x p) h
    have kp := congrArg (fun x : ℕ →₀ ℕ => x r) h
    have p3 : p ≠ 3 := by omega
    have r3 : r ≠ 3 := by omega
    have rp : r ≠ p := by omega
    simp [p3,p3.symm,r3,r3.symm,rp,rp.symm] at ip jp kp
    exact Prod.ext ip (Prod.ext jp kp)
  exact ((List.nodup_range).product ((List.nodup_range).product List.nodup_range)).map injective

private def coordinateDivisors (p r v a c : ℕ) : Finset ℕ :=
  (coordinateValues p r v a c).toFinset.erase (base p r v a c)

private theorem coordinateDivisors_eq {p r v a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime) :
    coordinateDivisors p r v a c = (base p r v a c).properDivisors := by
  have pos : 0 < base p r v a c := Nat.mul_pos
    (Nat.mul_pos (pow_pos (by decide : 0 < 3) _) (pow_pos pPrime.pos _)) (pow_pos rPrime.pos _)
  ext d
  simp only [coordinateDivisors,coordinateValues,coordinateTuples,Finset.mem_erase,List.mem_toFinset,
    List.mem_map,Nat.mem_properDivisors]
  constructor
  · intro ⟨neq,⟨i,j,k⟩,present,equal⟩
    have outer := (List.mem_product (l₁:=List.range (v+1)) (l₂:=(List.range (a+1)).product (List.range (c+1)))).mp present
    have inner := (List.mem_product (l₁:=List.range (a+1)) (l₂:=List.range (c+1))).mp outer.2
    have hi := List.mem_range.mp outer.1
    have hj := List.mem_range.mp inner.1
    have hk := List.mem_range.mp inner.2
    rw [← equal] at neq ⊢
    have divides : 3^i*p^j*r^k ∣ base p r v a c :=
      mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ (by omega))
    exact ⟨divides,lt_of_le_of_ne (Nat.le_of_dvd pos divides) neq⟩
  · intro ⟨divides,small⟩
    obtain ⟨m,z,hm,hz,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hm
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hx
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow pPrime).mp hy
    obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow rPrime).mp hz
    exact ⟨small.ne,(i,j,k),by simp [show i<v+1 by omega,show j<a+1 by omega,show k<c+1 by omega],rfl⟩

private def rawRest (p r v a c : ℕ) (seed : List ℕ) : List ℕ :=
  (coordinateValues p r v a c).filter fun d => decide (d ≠ base p r v a c ∧ (243 < d ∨ d ∉ seed))

private def mergeFuel : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs++ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | fuel+1, x::xs, y::ys =>
      if x ≤ y then x::mergeFuel fuel xs (y::ys) else y::mergeFuel fuel (x::xs) ys

private theorem mergeFuel_perm (fuel : ℕ) (xs ys : List ℕ) : List.Perm (mergeFuel fuel xs ys) (xs++ys) := by
  induction fuel generalizing xs ys with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        simp only [mergeFuel]
        split
        · exact List.Perm.cons x (ih xs (y::ys))
        · exact (List.Perm.cons y (ih (x::xs) ys)).trans List.perm_middle.symm

private def sortFuel : ℕ → List ℕ → List ℕ
  | 0, values => values
  | fuel+1, values =>
      if values.length ≤ 1 then values
      else
        let half := values.length/2
        mergeFuel values.length (sortFuel fuel (values.take half)) (sortFuel fuel (values.drop half))

private theorem sortFuel_perm (fuel : ℕ) (values : List ℕ) : List.Perm (sortFuel fuel values) values := by
  induction fuel generalizing values with
  | zero => rfl
  | succ fuel ih =>
    rw [sortFuel]
    split
    · rfl
    · exact (mergeFuel_perm _ _ _).trans (by
        simpa only [List.take_append_drop] using
          (ih (values.take (values.length/2))).append (ih (values.drop (values.length/2))))

private def rest (p r v a c : ℕ) (seed : List ℕ) : List ℕ :=
  sortFuel 13 (rawRest p r v a c seed)

private def fits : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | L, total, d::ds => decide (d+2*L ≤ total+1) && fits L (total+d) ds

private theorem fits_sound {L total : ℕ} {ds : List ℕ} (checked : fits L total ds = true) :
    appendFits L total ds := by
  induction ds generalizing total with
  | nil => trivial
  | cons d ds ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at checked
    exact ⟨checked.1, ih checked.2⟩

private def checkGiven (p r v a c L : ℕ) (seed : List ℕ) : Bool :=
  let tail := rest p r v a c seed
  fits L seed.sum tail &&
    decide (2*base p r v a c ≤ 3*(seed.sum+tail.sum))

private theorem checkGiven_sound {p r v a c L : ℕ} {seed : List ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLarge : 3<p) (rLarge : p<r) (distinct : seed.Nodup)
    (located : ∀ d ∈ seed, d≤243 ∧ d∈(base p r v a c).properDivisors)
    (centralSeed : centralBits seed L = true) (verified : checkGiven p r v a c L seed = true) :
    central (base p r v a c).properDivisors L ∧ 2*base p r v a c ≤ 3*(∑ d ∈ (base p r v a c).properDivisors,d) := by
  simp only [checkGiven,Bool.and_eq_true,decide_eq_true_eq] at verified
  let ds := coordinateDivisors p r v a c
  let tail := rest p r v a c seed
  let extra := ds.filter fun d => d ∉ seed.toFinset
  have all : ds = (base p r v a c).properDivisors := coordinateDivisors_eq pPrime rPrime
  have tailSet : tail.toFinset = extra := by
    ext d
    change d ∈ (sortFuel 13 (rawRest p r v a c seed)).toFinset ↔ d∈extra
    rw [List.mem_toFinset,(sortFuel_perm _ _).mem_iff]
    simp only [rawRest,extra,ds,List.mem_toFinset,
      List.mem_filter,decide_eq_true_eq,Finset.mem_filter,coordinateDivisors,Finset.mem_erase]
    by_cases inSeed : d∈seed
    · have small : ¬ 243<d := by have := (located d inSeed).1; omega
      simp [inSeed,small]
    · simp [inSeed,and_comm]
  have seedInside : seed.toFinset ⊆ ds := by
    intro d mem
    rw [all]
    exact (located d (List.mem_toFinset.mp mem)).2
  have coverSet : seed.toFinset ∪ tail.toFinset = ds := by
    rw [tailSet]
    ext d
    constructor
    · intro h
      rcases Finset.mem_union.mp h with old | new
      · exact seedInside old
      · exact (Finset.mem_filter.mp new).1
    · intro mem
      by_cases existsAlready : d ∈ seed.toFinset
      · exact Finset.mem_union_left _ existsAlready
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,existsAlready⟩)
  have tailNodup : tail.Nodup := (sortFuel_perm _ _).nodup_iff.mpr
    ((coordinateValues_nodup pPrime rPrime pLarge rLarge).filter _)
  have fresh : ∀ d ∈ tail, d ∉ seed.toFinset := by
    intro d mem
    have inExtra : d ∈ extra := tailSet ▸ List.mem_toFinset.mpr mem
    exact (Finset.mem_filter.mp inExtra).2
  have disjoint : Disjoint seed.toFinset tail.toFinset := Finset.disjoint_left.mpr fun d s t =>
    fresh d (List.mem_toFinset.mp t) s
  have seedSum : (∑ d ∈ seed.toFinset,d) = seed.sum := by
    simpa using List.sum_toFinset id distinct
  have covers := append_central (central_of_bits distinct centralSeed) tailNodup fresh
    (fits_sound (by simpa only [seedSum] using verified.1))
  rw [coverSet,all] at covers
  have sumAll := Finset.sum_union (f:=id) disjoint
  rw [coverSet,all,List.sum_toFinset _ tailNodup] at sumAll
  simp only [id_eq,seedSum] at sumAll
  exact ⟨covers,by simpa [sumAll] using verified.2⟩

private def checkExponents (p r L a : ℕ) (seed : List ℕ) : Bool :=
  (List.range 17).all fun c =>
    decide (10^21 ≤ base p r 8 (a+1) (c+1)*minimum (r+2) 3) ||
      checkGiven p r 8 (a+1) (c+1) L seed

private def checkBounded (p r L : ℕ) (seed : List ℕ) : Bool :=
  (List.range 17).all fun a => checkExponents p r L a seed

private theorem checkBounded_sound {p r L a c : ℕ} {seed : List ℕ}
    (pPrime : p.Prime) (rPrime : r.Prime) (pLarge : 3<p) (rLarge : p<r)
    (distinct : seed.Nodup) (anchored : ∀ d∈seed, d≤243 ∧ d<base p r 8 1 1 ∧ d∣base p r 8 1 1)
    (centralSeed : centralBits seed L = true)
    (verified : checkBounded p r L seed = true)
    (aLo : 0 < a) (aHi : a ≤ 17) (cLo : 0 < c) (cHi : c ≤ 17)
    (size : base p r 8 a c*minimum (r+2) 3 < 10^21) :
    central (base p r 8 a c).properDivisors L ∧ 2*base p r 8 a c ≤ 3*(∑ d ∈ (base p r 8 a c).properDivisors,d) := by
  have seedDivides : base p r 8 1 1 ∣ base p r 8 a c :=
    mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ aLo)) (pow_dvd_pow _ cLo)
  have pos : 0<base p r 8 a c := Nat.mul_pos
    (Nat.mul_pos (pow_pos (by decide : 0<3) _) (pow_pos pPrime.pos _)) (pow_pos rPrime.pos _)
  have located (d : ℕ) (mem : d∈seed) : d≤243 ∧ d∈(base p r 8 a c).properDivisors := by
    obtain ⟨small,proper,divides⟩ := anchored d mem
    exact ⟨small,Nat.mem_properDivisors.mpr ⟨divides.trans seedDivides,
      proper.trans_le (Nat.le_of_dvd pos seedDivides)⟩⟩
  obtain ⟨a0,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a by omega)
  obtain ⟨c0,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c by omega)
  unfold checkBounded at verified
  have exp := List.all_eq_true.mp verified a0 (List.mem_range.mpr (by omega))
  unfold checkExponents at exp
  have case := List.all_eq_true.mp exp c0 (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at case
  have exactCase : checkGiven p r 8 (1+a0) (1+c0) L seed = true := by
    rcases case with tooLarge | good
    · have large : 10^21 ≤ base p r 8 (1+a0) (1+c0)*minimum (r+2) 3 := by
        simpa [Nat.add_comm] using tooLarge
      exact (size.not_ge large).elim
    · simpa [Nat.add_comm] using good
  exact checkGiven_sound pPrime rPrime pLarge rLarge distinct located centralSeed exactCase

private structure Seed where
  first : ℕ
  second : ℕ
  margin : ℕ
  divisors : List ℕ

private def Seed.anchor (seed : Seed) : Bool :=
  decide (seed.first.Prime ∧ seed.second.Prime ∧ 7 ≤ seed.first ∧ seed.first < seed.second ∧
    seed.divisors.Nodup ∧ 1 ≤ seed.margin ∧ seed.margin ≤ 147) &&
  (seed.divisors.all fun d => decide (d≤243 ∧ d<base seed.first seed.second 8 1 1 ∧ d∣base seed.first seed.second 8 1 1)) &&
  centralBits seed.divisors seed.margin

private def Seed.checkAt (seed : Seed) (a : ℕ) : Bool := checkExponents seed.first seed.second seed.margin a seed.divisors

private def Seed.check (seed : Seed) : Bool := seed.anchor && checkBounded seed.first seed.second seed.margin seed.divisors

theorem Seed.check_of_parts {seed : Seed} (anchor : seed.anchor = true)
    (remaining : ∀ a < 17, seed.checkAt a = true) : seed.check = true := by
  rw [Seed.check,Bool.and_eq_true]
  refine ⟨anchor,?_⟩
  unfold checkBounded
  apply List.all_eq_true.mpr
  intro a ha
  exact remaining a (List.mem_range.mp ha)

theorem Seed.centralAtEight {seed : Seed} {a c : ℕ} (check : seed.check = true)
    (aLo : 0 < a) (aHi : a ≤ 17) (cLo : 0 < c) (cHi : c ≤ 17)
    (size : base seed.first seed.second 8 a c*minimum (seed.second+2) 3 < 10^21) :
    central (base seed.first seed.second 8 a c).properDivisors seed.margin ∧
      2*base seed.first seed.second 8 a c ≤ 3*(∑ d ∈ (base seed.first seed.second 8 a c).properDivisors,d) := by
  simp only [Seed.check,Seed.anchor,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨pPrime,rPrime,pLarge,rLarge,distinct,_,_⟩,located⟩,bits⟩,closed⟩ := check
  have anchored d mem := decide_eq_true_eq.mp (List.all_eq_true.mp located d mem)
  exact checkBounded_sound pPrime rPrime (by omega) rLarge distinct anchored bits closed aLo aHi cLo cHi size

end OddWeirdInitialIntervals

namespace OddWeirdPrimeFloors

open OddWeirdNoFiveCoordinates Finset

private def seedPairs : Finset (ℕ × ℕ) :=
  {(7,11),(7,13),(7,17),(7,19),(7,23),(7,29),(7,31),(7,37),(7,41),(7,43),
   (11,13),(11,17),(11,19),(11,23),(11,29),(13,17),(13,19),(13,23),(17,19)}

private theorem splitFeasible {ys xs : Coordinates} {base p : ℕ} {upper : ℚ}
    (pos : 0 < number ys) (pPos : 1 < p) (baseLower : base ≤ number ys)
    (ratio : ((divisorSum ys):ℚ)/number ys ≤ upper) (fits : TailFits p xs) (rep : LastRepeated xs)
    (size : number (ys++xs)<10^21) (abundance : 2*number (ys++xs)<divisorSum (ys++xs)) :
    possible base p xs.length upper := by
  rw [number_append] at size abundance
  rw [divisorSum_append] at abundance
  obtain ⟨small,large⟩ := feasible pos pPos ratio fits rep size abundance
  exact ⟨(Nat.mul_le_mul_right _ baseLower).trans_lt small,large⟩

private theorem threeIndex (v : ℕ) : index 3 v ≤ (3/2:ℚ) := by
  have h := index_le_limitingIndex (p:=3) (e:=v) (by decide)
  norm_num [limitingIndex] at h
  exact h

private theorem casesFirst {p : ℕ} (ge : 7 ≤ p) (lt : p < 19) (prime : p.Prime) :
    p=7 ∨ p=11 ∨ p=13 ∨ p=17 := by
  interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) prime).elim

private theorem pairsUnderCut {p r : ℕ} (pc : p=7 ∨ p=11 ∨ p=13 ∨ p=17)
    (pr : r.Prime) (after : p<r) (stop : r < (if p=7 then 47 else if p=11 then 31 else 29)) :
    (p,r) ∈ seedPairs ∨ p=17 ∧ r=23 := by
  rcases pc with rfl | rfl | rfl | rfl
  all_goals
    norm_num at stop
    interval_cases r <;> first
    | decide
    | exact ((by decide : ¬ Nat.Prime _) pr).elim

theorem firstPairForAbundant {v p a r c : ℕ} {xs : Coordinates}
    (vlo : 8 ≤ v) (many : 5 ≤ ((p,a)::(r,c)::xs).length)
    (tail : TailFits 7 ((p,a)::(r,c)::xs)) (repeated : LastRepeated ((p,a)::(r,c)::xs))
    (size : number ((3,v)::(p,a)::(r,c)::xs) < 10^21)
    (abundance : 2*number ((3,v)::(p,a)::(r,c)::xs) < divisorSum ((3,v)::(p,a)::(r,c)::xs)) :
    (p,r) ∈ seedPairs := by
  have threeLower := Nat.pow_le_pow_right (by decide : 0 < 3) vlo
  have firstTail : TailFits (p+2) ((r,c)::xs) := tail.2.2.2.2.2
  have ap : 0<a := tail.2.2.2.2.1
  have cp : 0<c := firstTail.2.2.2.2.1
  have pPrime : p.Prime := tail.2.2.1
  have rPrime : r.Prime := firstTail.2.2.1
  have len : ((p,a)::(r,c)::xs).length ≤ 12 := by
    by_contra! beyond
    have small : 10^21 ≤ 3^8*minimum 7 13 := by decide +kernel
    have suffix := ((minimum_mono_length (p:=7) (by decide)) (show 13 ≤ ((p,a)::(r,c)::xs).length by omega)).trans
      (minimum_le tail repeated)
    exact size.not_ge (small.trans (Nat.mul_le_mul threeLower suffix))
  have pUpper : p<19 := by
    by_contra! after
    have primeFit : TailFits 19 ((p,a)::(r,c)::xs) := ⟨after,tail.2⟩
    have pos : 0 < number [(3,v)] := by simpa [number] using pow_pos (by decide : 0 < (3:ℕ)) v
    have floor : 3^8 ≤ number [(3,v)] := by simpa [number] using threeLower
    exact firstPrimeBelowNineteen _ many len (splitFeasible (ys:=[(3,v)]) pos
      (by decide) floor (by simpa [divisorSum,number,index] using threeIndex v) primeFit repeated size abundance)
  have pc := casesFirst tail.1 pUpper pPrime
  let cutoff := if p=7 then 47 else if p=11 then 31 else 29
  have boundSecond : r < cutoff := by
    by_contra! after
    have fit : TailFits cutoff ((r,c)::xs) := ⟨after,firstTail.2⟩
    have exponent : index p a ≤ limitingIndex p := index_le_limitingIndex pPrime.one_lt
    have ratio : ((divisorSum [(3,v),(p,a)]):ℚ)/number [(3,v),(p,a)] ≤ (3/2)*(p:ℚ)/(p-1) := by
      rw [← coordinate_index_eq]
      simpa [limitingIndex,mul_div_assoc] using mul_le_mul (threeIndex v) exponent (index_nonneg _ _) (by norm_num)
    have positive : 0 < number [(3,v),(p,a)] := by
      simp [number,pow_pos pPrime.pos a,pow_pos (by decide : 0 < 3) v]
    have floor : 3^8*p ≤ number [(3,v),(p,a)] := by
      simpa [number] using Nat.mul_le_mul threeLower (Nat.le_self_pow ap.ne' p)
    have lo : 4 ≤ ((r,c)::xs).length := by simp only [List.length_cons] at many ⊢; omega
    have hi : ((r,c)::xs).length ≤ 11 := by simp only [List.length_cons] at len ⊢; omega
    have positiveCutoff : 1 < cutoff := by dsimp [cutoff]; split_ifs <;> decide
    exact boundSecondPrime p _ pc lo hi (splitFeasible (ys:=[(3,v),(p,a)]) positive positiveCutoff
      floor ratio fit repeated size abundance)
  rcases pairsUnderCut pc rPrime (by have := firstTail.1; omega) boundSecond with allowed | ⟨rfl,rfl⟩
  · exact allowed
  have restFit : TailFits 25 xs := firstTail.2.2.2.2.2
  have lo : 3 ≤ xs.length := by simp only [List.length_cons] at many; omega
  have hi : xs.length ≤ 11 := by simp only [List.length_cons] at len; omega
  have pos : 0 < number [(3,v),(17,a),(23,c)] := by simp [number]
  have base : 3^8*17*23 ≤ number [(3,v),(17,a),(23,c)] := by
    simpa [number,Nat.mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul threeLower (Nat.le_self_pow ap.ne' 17))
      (Nat.le_self_pow cp.ne' 23)
  have rA : index 17 a ≤ 17/16 := by
    have h := index_le_limitingIndex (p:=17) (e:=a) (by decide)
    norm_num [limitingIndex] at h
    exact h
  have rC : index 23 c ≤ 23/22 := by
    have h := index_le_limitingIndex (p:=23) (e:=c) (by decide)
    norm_num [limitingIndex] at h
    exact h
  have ratio : ((divisorSum [(3,v),(17,a),(23,c)]):ℚ)/number [(3,v),(17,a),(23,c)] ≤ (3/2)*(17/16)*(23/22) := by
    rw [← coordinate_index_eq]
    simpa [mul_assoc] using mul_le_mul (mul_le_mul (threeIndex v) rA (index_nonneg _ _) (by norm_num))
      rC (index_nonneg _ _) (by norm_num)
  cases xs with
  | nil => simp at lo
  | cons x ys =>
    rcases x with ⟨t,d⟩
    have repeatXs : LastRepeated ((t,d)::ys) := repeated
    have lengthSeven := specialPairLength _ lo hi
      (splitFeasible pos (by decide) base ratio restFit repeatXs size abundance)
    have tSmall : t<31 := by
      by_contra! high
      have fit : TailFits 31 ((t,d)::ys) := ⟨high,restFit.2⟩
      have h := splitFeasible pos (by decide) base ratio fit repeatXs size abundance
      rw [lengthSeven] at h
      exact specialPairThirdPrime h
    have tEq : t=29 := by
      have least := restFit.1
      have prime := restFit.2.2.1
      interval_cases t <;> first | decide | exact ((by decide : ¬ Nat.Prime _) prime).elim
    subst t
    have pos' : 0 < number [(3,v),(17,a),(23,c),(29,d)] := by simp [number]
    have base' : 3^8*17^a*23^c*29^d ≤ number [(3,v),(17,a),(23,c),(29,d)] := by
      simpa [number,Nat.mul_assoc] using Nat.mul_le_mul_right (17^a*23^c*29^d) threeLower
    have cap : ((divisorSum [(3,v),(17,a),(23,c),(29,d)]):ℚ)/number [(3,v),(17,a),(23,c),(29,d)] ≤
        (3/2)*index 17 a*index 23 c*index 29 d := by
      rw [← coordinate_index_eq]
      simpa [mul_assoc] using mul_le_mul (threeIndex v) (le_refl (index 17 a*index 23 c*index 29 d))
        (mul_nonneg (mul_nonneg (index_nonneg _ _) (index_nonneg _ _)) (index_nonneg _ _)) (by norm_num)
    have tailRepeat : LastRepeated ys := by
      cases ys with
      | nil => simp at lengthSeven
      | cons y ys => exact repeatXs
    have check := splitFeasible pos' (by decide) base' cap restFit.2.2.2.2.2 tailRepeat size abundance
    have countSix : ys.length = 6 := by simp only [List.length_cons] at lengthSeven; omega
    exact (specialPairImpossible a c d ap cp restFit.2.2.2.2.1
      (by simpa [countSix] using check.1) (by simpa [countSix] using check.2)).elim

end OddWeirdPrimeFloors

namespace OddWeirdNoFiveInterval

open OddWeirdNoFiveCentralBase OddWeirdNoFiveCoordinates ArithmeticFunction Finset

private def sumProper (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors,d

private def Robust (m L : ℕ) : Prop :=
  central m.properDivisors L ∧ 2*m ≤ 3*sumProper m

private theorem deltaSum (m p e : ℕ) (mp : m.Coprime p) :
    p^e*sumProper m ≤ sumProper (m*p^e) := by
  have sigma (m : ℕ) : ArithmeticFunction.sigma 1 m = sumProper m+m := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    rfl
  have relativelyPrime := mp.pow_right e
  have equality := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime relativelyPrime
  rw [sigma (m*p^e),sigma m] at equality
  have bottom : p^e ≤ ArithmeticFunction.sigma 1 (p^e) := by
    by_cases zero : p^e=0
    · simp [zero]
    rw [sigma]
    omega
  have grows := Nat.mul_le_mul_left (sumProper m+m) bottom
  rw [← equality,Nat.add_mul] at grows
  rw [Nat.mul_comm (p^e)]
  omega

private theorem fitFromCap {m p k L : ℕ} (mPos : 0 < m) (kPos : k ≠ 0)
    (cap : m*p^k < 10^21) (fit : (9*L)^k*10^21 ≤ m*(5*m)^k) : 9*L*p ≤ 5*m := by
  by_contra! wide
  have powers := Nat.pow_lt_pow_left wide kPos
  have below := Nat.mul_lt_mul_of_pos_left powers mPos
  have bound : m*(9*L*p)^k ≤ (9*L)^k*10^21 := by
    rw [mul_pow,show m*((9*L)^k*p^k) = (9*L)^k*(m*p^k) by ac_rfl]
    exact Nat.mul_le_mul_left _ cap.le
  exact below.not_ge (bound.trans fit)

private theorem robustExtend {m p e L : ℕ} (mPos : 0 < m) (prime : p.Prime) (pLo : 13 ≤ p)
    (coprime : m.Coprime p) (Lpos : 0 < L) (cover : Robust m L) (fits : 9*L*p ≤ 5*m) :
    Robust (m*p^e) L := by
  have enough : 3*(p*L+2*L) ≤ 2*m := by
    apply Nat.le_of_mul_le_mul_left (c:=5) _ (by decide)
    calc
      5*(3*(p*L+2*L)) = (15*p+30)*L := by ring
      _ ≤ (18*p)*L := Nat.mul_le_mul_right L (by omega)
      _ = 2*(9*L*p) := by ring
      _ ≤ 5*(2*m) := by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left 2 fits
  have width : p*L+2*L ≤ sumProper m := Nat.le_of_mul_le_mul_left (enough.trans cover.2) (by decide)
  have last : m+2*L ≤ p*sumProper m := by
    have edge : 4*sumProper m ≤ p*sumProper m := Nat.mul_le_mul_right _ (by omega)
    have abundantMargin := cover.2
    omega
  refine ⟨centralPrimePowers mPos prime coprime Lpos cover.1 width last e,?_⟩
  have lower := Nat.mul_le_mul_right (p^e) cover.2
  have bigger := Nat.mul_le_mul_left 3 (deltaSum m p e coprime)
  calc
    2*(m*p^e) ≤ (3*sumProper m)*p^e := by simpa only [Nat.mul_assoc] using lower
    _ = 3*(p^e*sumProper m) := by ac_rfl
    _ ≤ 3*sumProper (m*p^e) := bigger

private def Scale (k m L : ℕ) : Prop := (9*L)^k*10^21 ≤ m*(5*m)^k

private theorem scale_mono {k m larger L : ℕ} (h : m ≤ larger) (scale : Scale k m L) :
    Scale k larger L := by
  exact scale.trans (Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 h) _))

private def Valid (m q : ℕ) (xs : Coordinates) : Prop := PrimeCoordinates xs ∧
  ∀ x ∈ xs, 13 ≤ x.1 ∧ x.1 ≤ q ∧ 0 < x.2 ∧ m.Coprime x.1

private theorem validAfter {m q p a : ℕ} {xs : Coordinates} (valid : Valid m q ((p,a)::xs)) :
    Valid (m*p^a) q xs := by
  have primes : ∀ x ∈ xs, x.1.Prime := fun x hx => valid.1.1 x (by simp [hx])
  have ⟨prior,ordered⟩ := List.pairwise_cons.mp valid.1.2
  refine ⟨⟨primes,ordered⟩,?_⟩
  intro x mem
  obtain ⟨minimum,upper,pos,coprime⟩ := valid.2 x (by simp [mem])
  have separate := Nat.coprime_pow_primes a 1 (valid.1.1 (p,a) (by simp))
    (primes x mem) (prior x mem).ne
  exact ⟨minimum,upper,pos,coprime.mul_left (by simpa only [pow_one] using separate)⟩

private theorem robustLater {m q e L : ℕ} {xs : Coordinates} (mPos : 0 < m) (Lpos : 0 < L) (qRepeat : 2 ≤ e)
    (valid : Valid m q xs) (cover : Robust m L) (scale : Scale 3 m L)
    (cap : m*number xs*q^e < 10^21) : Robust (m*number xs) L := by
  induction xs generalizing m with
  | nil => simpa [number] using cover
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    have prime := valid.1.1 (p,a) (by simp)
    obtain ⟨min,upper,pos,coprime⟩ := valid.2 (p,a) (by simp)
    have restPos := number_pos (validAfter valid).1.1
    have last : p^2 ≤ q^e := (Nat.pow_le_pow_left upper 2).trans (Nat.pow_le_pow_right (by omega) qRepeat)
    have size : p^3 ≤ number ((p,a)::xs)*q^e := by
      rw [number_cons,show p^3=p*p^2 by ring]
      exact Nat.mul_le_mul ((Nat.le_self_pow pos.ne' _).trans (Nat.le_mul_of_pos_right _ restPos)) last
    have small : m*p^3 < 10^21 := (Nat.mul_le_mul_left m size).trans_lt (by simpa [Nat.mul_assoc] using cap)
    have fits := fitFromCap mPos (by decide : 3 ≠ 0) small scale
    have new := robustExtend mPos prime min coprime Lpos cover fits (e:=a)
    have pa := pow_pos prime.pos a
    have middle := ih (Nat.mul_pos mPos pa) (validAfter valid) new
      (scale_mono (Nat.le_mul_of_pos_right m pa) scale) (by simpa [number_cons,Nat.mul_assoc] using cap)
    simpa [number_cons,Nat.mul_assoc] using middle

theorem robustInitial {m q e L r : ℕ} {xs : Coordinates} (mPos : 0 < m) (Lpos : 0 < L) (qRepeat : 2 ≤ e)
    (enough : 2 ≤ xs.length) (lower : ∀ x∈xs, r ≤ x.1) (valid : Valid m q xs) (cover : Robust m L)
    (startScale : Scale 4 m L) (afterScale : Scale 3 (m*r) L)
    (cap : m*number xs*q^e < 10^21) : Robust (m*number xs) L := by
  cases xs with
  | nil => simp at enough
  | cons x xs =>
    cases xs with
    | nil => simp at enough
    | cons y ys =>
      rcases x with ⟨p,a⟩
      rcases y with ⟨t,c⟩
      have prime := valid.1.1 (p,a) (by simp)
      obtain ⟨min,upper,pos,coprime⟩ := valid.2 (p,a) (by simp)
      obtain ⟨_,_,posT,_⟩ := valid.2 (t,c) (by simp)
      have order : p ≤ t := ((List.pairwise_cons.mp valid.1.2).1 (t,c) (by simp)).le
      have restPos : 0 < number ys := number_pos fun x hx => valid.1.1 x (by simp [hx])
      have last : p^2 ≤ q^e := (Nat.pow_le_pow_left upper 2).trans (Nat.pow_le_pow_right (by omega) qRepeat)
      have size : p^4 ≤ number ((p,a)::(t,c)::ys)*q^e := by
        rw [number_cons,number_cons,show p^4=p*(p*p^2) by ring]
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.le_self_pow pos.ne' p)
            ((order.trans (Nat.le_self_pow posT.ne' t)).trans (Nat.le_mul_of_pos_right _ restPos))) last
      have small : m*p^4 < 10^21 := (Nat.mul_le_mul_left m size).trans_lt (by simpa [Nat.mul_assoc] using cap)
      have fits := fitFromCap mPos (by decide : 4 ≠ 0) small startScale
      have new := robustExtend mPos prime min coprime Lpos cover fits (e:=a)
      have nextBound := Nat.mul_le_mul_left m ((lower (p,a) (by simp)).trans (Nat.le_self_pow pos.ne' p))
      have middle := robustLater (Nat.mul_pos mPos (pow_pos prime.pos a)) Lpos qRepeat (validAfter valid) new
        (scale_mono nextBound afterScale) (by simpa [number_cons,Nat.mul_assoc] using cap)
      simpa [number_cons,Nat.mul_assoc] using middle

theorem excessAtMargin {D : Finset ℕ} {L : ℕ} {E G : ℤ}
    (margin : 1 ≤ L) (cover : central D L)
    (size : (2*L+3)*(10*L+16) ≤ ∑ d∈D,d)
    (remaining : ∀ l g : ℤ, 1 ≤ l → 1 ≤ g →
      (2*g+1)*(2*l+8*g+8) ≤ ∑ d ∈ D, (d : ℤ) →
      (∀ y : ℤ, l ≤ y → y ≤ (∑ d ∈ D, (d : ℤ))-l → representedInt D y) →
      (∀ k : ℤ, 0 ≤ k → k < ∑ d ∈ D, (d : ℤ) → ∃ i, representedInt D i ∧ k-g < i ∧ i ≤ k) →
      E < l ∧ G < l) : E<L ∧ G<L := by
  have sizeInt : (2*((L:ℤ)+1)+1)*(2*(L:ℤ)+8*((L:ℤ)+1)+8) ≤ ∑ d∈D,(d:ℤ) := by
    rw [← Nat.cast_sum]
    have converted : (2*(L:ℤ)+3)*(10*(L:ℤ)+16) ≤ ((∑ d∈D,d : ℕ):ℤ) := by exact_mod_cast size
    convert converted using 1
    ring
  have width : 2*L ≤ ∑ d∈D,d := (show 2*L ≤ 10*L+16 by omega).trans
    ((Nat.le_mul_of_pos_left _ (by omega : 0<2*L+3)).trans size)
  exact remaining L ((L:ℤ)+1) (by exact_mod_cast margin) (by omega) sizeInt
    (fun _ lo hi => central_int cover lo hi) (fun _ lo hi => gap_int cover width lo hi)

end OddWeirdNoFiveInterval

namespace OddWeirdNoFiveInterval

open OddWeirdNoFiveCentralBase Finset

private theorem unionSmall {D T : Finset ℕ} {L : ℕ} (cover : central D L)
    (separate : Disjoint D T) (fits : ∀ d ∈ T, d+2*L ≤ (∑ e∈D,e)+1) : central (D∪T) L := by
  induction T using Finset.induction_on with
  | empty => simpa using cover
  | @insert d T unseen ih =>
    have tail : Disjoint D T := separate.mono_right (subset_insert _ _)
    have fresh : d ∉ D∪T := by
      intro old
      rcases mem_union.mp old with earlier | later
      · exact disjoint_left.mp separate earlier (mem_insert_self _ _)
      · exact unseen later
    have previous := ih tail (fun e mem => fits e (mem_insert_of_mem mem))
    have sumGrows : (∑ e∈D,e) ≤ ∑ e∈D∪T,e := sum_le_sum_of_subset subset_union_left
    rw [union_insert]
    exact insert_central fresh (by have bound := fits d (mem_insert_self _ _); omega) previous

private theorem largeDivisorOfTwoPowers {p r a c d : ℕ} (pPrime : p.Prime) (rPrime : r.Prime)
    (pLarge : 7 ≤ p) (rLarge : 7 ≤ r) (factor : d ∣ p^a*r^c) (nontrivial : d ≠ 1) : 7 ≤ d := by
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul factor
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow pPrime).mp hx
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow rPrime).mp hy
  by_cases iZero : i=0
  · subst i
    have jPos : j≠0 := by intro eq; subst j; simp at nontrivial
    simpa using rLarge.trans (Nat.le_self_pow jPos r)
  · exact pLarge.trans ((Nat.le_self_pow iZero p).trans (Nat.le_mul_of_pos_right _ (pow_pos rPrime.pos _)))

private theorem layerWidth {p r a c : ℕ} (pPrime : p.Prime) (rPrime : r.Prime) (ordered : p<r)
    (apos : 0<a) (cpos : 0<c) (ratio : p*r+1 ≤ 9*(p+r)) :
    p^a*r^c+1 ≤ 9*sumProper (p^a*r^c) := by
  obtain ⟨a0,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤a by omega)
  obtain ⟨c0,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤c by omega)
  let u := p^a0*r^c0
  let m := p^(1+a0)*r^(1+c0)
  have uPos : 0<u := Nat.mul_pos (pow_pos pPrime.pos _) (pow_pos rPrime.pos _)
  have mEq : m = (p*r)*u := by
    dsimp [m,u]
    rw [pow_add,pow_add,pow_one,pow_one]
    ac_rfl
  have timesR : r*u∈m.properDivisors := by
    rw [mEq,Nat.mul_assoc]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,lt_mul_of_one_lt_left (Nat.mul_pos rPrime.pos uPos) pPrime.one_lt⟩
  have timesP : p*u∈m.properDivisors := by
    rw [mEq,Nat.mul_comm p r,Nat.mul_assoc]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,lt_mul_of_one_lt_left (Nat.mul_pos pPrime.pos uPos) rPrime.one_lt⟩
  have distinct := (Nat.mul_lt_mul_of_pos_right ordered uPos).ne
  have inSet : ({p*u,r*u} : Finset ℕ) ⊆ m.properDivisors := by
    intro d mem
    rcases mem_insert.mp mem with rfl | other
    · exact timesP
    · rw [mem_singleton.mp other]
      exact timesR
  have sumBound := sum_le_sum_of_subset inSet (f:=id)
  rw [sum_insert (by simpa only [mem_singleton] using distinct),sum_singleton] at sumBound
  simp only [id_eq] at sumBound
  have fit : 9*((p+r)*u) ≤ 9*sumProper m := Nat.mul_le_mul_left 9 (by simpa only [sumProper,Nat.add_mul] using sumBound)
  have width : m+u ≤ 9*((p+r)*u) := by
    calc
      m+u = (p*r+1)*u := by rw [mEq,Nat.add_mul,one_mul]
      _ ≤ (9*(p+r))*u := Nat.mul_le_mul_right u ratio
      _ = 9*((p+r)*u) := by rw [Nat.mul_assoc]
  exact (Nat.add_le_add_left (show 1≤u by omega) m).trans (width.trans fit)

theorem extendThree {p r v a c L : ℕ} (pPrime : p.Prime) (rPrime : r.Prime) (pLarge : 7≤p) (ordered : p<r)
    (apos : 0<a) (cpos : 0<c) (vlo : 8≤v) (smallMargin : L≤147) (ratio : p*r+1 ≤ 9*(p+r))
    (cover : Robust (3^v*p^a*r^c) L) : Robust (3^(v+1)*p^a*r^c) L := by
  let m := p^a*r^c
  let t := 3^v
  let s := 3^(v+1)
  let n := m*t
  let A := n.properDivisors
  let B := m.properDivisors.image (s * ·)
  let P := ∑ d∈A,d
  let T := ∑ d∈B,d
  have mPos : 0 < m := Nat.mul_pos (pow_pos pPrime.pos _) (pow_pos rPrime.pos _)
  have sPos : 0 < s := pow_pos (by decide : 0<3) _
  have sEq : s = 3*t := by simp [s,t,pow_succ']
  have tn : t ≤ n := Nat.le_mul_of_pos_left t mPos
  have tFloor : 3^8 ≤ t := Nat.pow_le_pow_right (by decide) vlo
  have p3 : (p^a).Coprime 3 := by
    simpa only [pow_one] using Nat.coprime_pow_primes a 1 pPrime Nat.prime_three (by omega)
  have r3 : (r^c).Coprime 3 := by
    simpa only [pow_one] using Nat.coprime_pow_primes c 1 rPrime Nat.prime_three (by omega)
  have centralOld : central A L := by simpa [A,n,t,m,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using cover.1
  have largeOld : 2*n ≤ 3*P := by simpa [P,A,sumProper,n,t,m,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using cover.2
  have separate : Disjoint A B := disjoint_left.mpr (by
    intro d old new
    obtain ⟨z,_,rfl⟩ := mem_image.mp new
    exact newPowerNotDivides Nat.prime_three (p3.mul_left r3) v
      ((dvd_mul_right s z).trans (Nat.mem_properDivisors.mp old).1))
  have sumLayer : T = s*sumProper m := by
    unfold T B sumProper
    rw [sum_image,mul_sum]
    intro x _ y _ eq
    exact Nat.eq_of_mul_eq_mul_left sPos eq
  have extraWidth : n+6*L ≤ 3*T := by
    have bound := Nat.mul_le_mul_right t (layerWidth pPrime rPrime ordered apos cpos ratio)
    change (m+1)*t ≤ (9*sumProper m)*t at bound
    rw [Nat.add_mul,one_mul] at bound
    have rearrange : (9*sumProper m)*t = 3*T := by rw [sumLayer,sEq]; ring
    rw [rearrange] at bound
    change n+t ≤ 3*T at bound
    have easy : 6*L ≤ t := by omega
    exact (Nat.add_le_add_left easy _).trans bound
  have everySmall (d : ℕ) (mem : d∈B) : d+2*L ≤ P+1 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
    obtain ⟨divides,small⟩ := Nat.mem_properDivisors.mp hz
    obtain ⟨k,eq⟩ := divides
    have kNotOne : k≠1 := by intro one; rw [one,mul_one] at eq; omega
    have kd : k∣p^a*r^c := by change k∣m; rw [eq]; exact dvd_mul_left _ _
    have kLarge := largeDivisorOfTwoPowers pPrime rPrime pLarge (by omega) kd kNotOne
    have product := Nat.mul_le_mul_left z kLarge
    rw [←eq] at product
    have smallTail : 7*(s*z) ≤ 3*n := by
      rw [sEq]
      simpa only [n,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left (3*t) product
    have ample : 42*L ≤ n := by omega
    omega
  have merged := unionSmall centralOld separate everySmall
  have expanded : (m*s).properDivisors = insert n (A∪B) := newProperDivisors mPos Nat.prime_three v
  have fresh : n ∉ A∪B := by
    intro mem
    rcases mem_union.mp mem with old | next
    · exact (Nat.lt_irrefl _) (Nat.mem_properDivisors.mp old).2
    · obtain ⟨z,_,eq⟩ := mem_image.mp next
      exact newPowerNotDivides Nat.prime_three (p3.mul_left r3) v ⟨z,eq.symm⟩
  have finalCentral : central (m*s).properDivisors L := by
    rw [expanded]
    exact insert_central fresh (by rw [sum_union separate]; change n+2*L ≤ P+T+1; omega) merged
  have finalSize : 2*(m*s) ≤ 3*sumProper (m*s) := by
    rw [sumProper,expanded,sum_insert fresh,sum_union separate]
    have size : m*s = 3*n := by rw [sEq]; dsimp [n]; ring
    rw [size]
    change 2*(3*n) ≤ 3*(n+(P+T))
    omega
  exact ⟨by simpa [m,s,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using finalCentral,
    by simpa [m,s,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using finalSize⟩

end OddWeirdNoFiveInterval

namespace OddWeirdInitialIntervals

open OddWeirdPrimeFloors OddWeirdNoFiveInterval Finset

private def Seed.safeWidths (s : Seed) : Prop :=
  let m := 3^8*s.first*s.second
  let size := minimum (s.second+2) 3
  10^21 ≤ (3^8*s.first^18*s.second)*size ∧
  10^21 ≤ (3^8*s.first*s.second^18)*size ∧
  Scale 4 m s.margin ∧ Scale 3 (m*(s.second+2)) s.margin ∧
  3*((2*s.margin+3)*(10*s.margin+16)) ≤ 2*m ∧ s.first*s.second+1 ≤ 9*(s.first+s.second)

theorem Seed.initialWithScales {seed : Seed} {v a c : ℕ} (check : seed.check = true) (widths : seed.safeWidths)
    (vlo : 8 ≤ v) (apos : 0 < a) (cpos : 0 < c)
    (size : base seed.first seed.second v a c * minimum (seed.second+2) 3 < 10^21) :
    let m := base seed.first seed.second v a c
    let L := seed.margin
    1 ≤ L ∧ L ≤ 147 ∧ Robust m L ∧ Scale 4 m L ∧ Scale 3 (m*(seed.second+2)) L ∧
      3*((2*L+3)*(10*L+16)) ≤ 2*m := by
  let m := base seed.first seed.second v a c
  let m0 := 3^8*seed.first*seed.second
  have anchor := check
  simp only [Seed.check,Seed.anchor,Bool.and_eq_true,decide_eq_true_eq] at anchor
  obtain ⟨⟨⟨⟨pPrime,rPrime,pLarge,ordered,_,lo,hi⟩,_⟩,_⟩,_⟩ := anchor
  have vPow := Nat.pow_le_pow_right (by decide : 0 < 3) vlo
  have aPow := Nat.le_self_pow apos.ne' seed.first
  have cPow := Nat.le_self_pow cpos.ne' seed.second
  have lower : m0 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul vPow aPow) cPow
  obtain ⟨maxA,maxC,scaleA,scaleC,marginSize,layerRatio⟩ := widths
  have aSmall : a≤17 := by
    by_contra! h
    have lowerA : 3^8*seed.first^18*seed.second ≤ m :=
      Nat.mul_le_mul (Nat.mul_le_mul vPow (Nat.pow_le_pow_right pPrime.pos h)) cPow
    exact size.not_ge (maxA.trans (Nat.mul_le_mul_right _ lowerA))
  have cSmall : c≤17 := by
    by_contra! h
    have lowerC : 3^8*seed.first*seed.second^18 ≤ m :=
      Nat.mul_le_mul (Nat.mul_le_mul vPow aPow) (Nat.pow_le_pow_right rPrime.pos h)
    exact size.not_ge (maxC.trans (Nat.mul_le_mul_right _ lowerC))
  have sizeEight : base seed.first seed.second 8 a c*minimum (seed.second+2) 3 < 10^21 := by
    have lowerEight : base seed.first seed.second 8 a c ≤ m :=
      Nat.mul_le_mul (Nat.mul_le_mul vPow le_rfl) le_rfl
    exact (Nat.mul_le_mul_right _ lowerEight).trans_lt size
  have first : Robust (base seed.first seed.second 8 a c) seed.margin :=
    seed.centralAtEight check apos aSmall cpos cSmall sizeEight
  have lifts (k : ℕ) : Robust (base seed.first seed.second (8+k) a c) seed.margin := by
    induction k with
    | zero => exact first
    | succ k ih =>
      exact extendThree (v:=8+k) pPrime rPrime pLarge ordered apos cpos (by omega) hi layerRatio ih
  have centre : Robust m seed.margin := by
    have fromEight : 8+(v-8) = v := by omega
    simpa only [m,fromEight] using lifts (v-8)
  exact ⟨lo,hi,centre,scale_mono lower scaleA,scale_mono (Nat.mul_le_mul_right _ lower) scaleC,
    marginSize.trans (Nat.mul_le_mul_left 2 lower)⟩

end OddWeirdInitialIntervals

namespace OddWeirdNoFiveInterval

open OddWeirdInitialIntervals OddWeirdPrimeFloors OddWeirdNoFiveCentralBase OddWeirdNoFiveCoordinates Finset

private theorem lowerForTail {p : ℕ} {xs : Coordinates} (fits : TailFits p xs) :
    ∀ x∈xs,p≤x.1 := by
  induction xs generalizing p with
  | nil => simp
  | cons y ys ih =>
    rcases y with ⟨q,e⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact fits.1
    · exact (fits.1.trans (by omega : q≤q+2)).trans (ih fits.2.2.2.2.2 x later)

theorem factorizedNoFiveCenter {v p a r c q j : ℕ} {xs : Coordinates}
    (seedFor : ∀ {p r}, (p,r) ∈ seedPairs →
      ∃ s : Seed, s.first=p ∧ s.second=r ∧ s.check=true ∧ s.safeWidths)
    (vlo : 8 ≤ v) (count : 2 ≤ xs.length)
    (positive : ∀ x∈xs,0<x.2)
    (fits : TailFits 7 ((p,a)::(r,c)::(xs++[(q,j+2)])))
    (valid : PrimeCoordinates ((3,v)::(p,a)::(r,c)::(xs++[(q,j+2)])))
    (cap : 3^v*p^a*r^c*number xs*q^(j+2)<10^21)
    (abundant : (3^v*p^a*r^c*number xs*q^(j+2)).Abundant) :
    ∃ L, 1 ≤ L ∧ L ≤ 147 ∧
      (2*L+3)*(10*L+16) ≤ (∑ d∈(3^v*p^a*r^c*number xs).properDivisors,d) ∧
      central (3^v*p^a*r^c*number xs).properDivisors L := by
  let suffix : Coordinates := xs++[(q,j+2)]
  let whole : Coordinates := (3,v)::(p,a)::(r,c)::suffix
  let m := 3^v*p^a*r^c
  have pPrime : p.Prime := fits.2.2.1
  have nextFit : TailFits (p+2) ((r,c)::suffix) := fits.2.2.2.2.2
  have rPrime : r.Prime := nextFit.2.2.1
  have ap : 0 < a := fits.2.2.2.2.1
  have cp : 0 < c := nextFit.2.2.2.2.1
  have suffixFit : TailFits (r+2) suffix := nextFit.2.2.2.2.2
  have sizeEq : number whole = m*number xs*q^(j+2) := by simp [whole,suffix,m,number,Nat.mul_assoc]
  have bounded : number whole < 10^21 := by simpa [sizeEq,m] using cap
  have excess : 2*number whole < divisorSum whole := by
    rw [divisorSum_eq valid,sizeEq]
    exact Nat.abundant_iff_sum_divisors.mp abundant
  have repeatTail : LastRepeated ((p,a)::(r,c)::suffix) := by
    simpa [suffix] using (OddWeirdTinySearch.last_repeated ([(p,a),(r,c)]++xs) (q:=q) (e:=j+2) (by omega))
  have repeatSuffix : LastRepeated suffix := by
    exact OddWeirdTinySearch.last_repeated xs (show 2 ≤ j+2 by omega)
  have lengthTail : 5 ≤ ((p,a)::(r,c)::suffix).length := by simp [suffix]; omega
  have allowed := firstPairForAbundant vlo lengthTail fits repeatTail bounded excess
  obtain ⟨seed,seedP,seedR,seedCheck,seedWidths⟩ := seedFor allowed
  have size : m*minimum (r+2) 3 < 10^21 := by
    have length : 3 ≤ suffix.length := by simp [suffix]; omega
    have mpos : 1 ≤ r+2 := by omega
    have minimumBound := (minimum_mono_length mpos length).trans (minimum_le suffixFit repeatSuffix)
    exact (Nat.mul_le_mul_left m minimumBound).trans_lt (by
      simpa [suffix,number_append,number,Nat.mul_assoc,m] using cap)
  have initial := seed.initialWithScales seedCheck seedWidths vlo ap cp (by simpa [base,seedP,seedR,m] using size)
  have initial' : 1 ≤ seed.margin ∧ seed.margin ≤ 147 ∧ Robust m seed.margin ∧ Scale 4 m seed.margin ∧
      Scale 3 (m*(r+2)) seed.margin ∧ 3*((2*seed.margin+3)*(10*seed.margin+16)) ≤ 2*m := by
    simpa [base,seedP,seedR,m] using initial
  obtain ⟨lo,hi,centre,scaleFirst,scaleAfter,marginSize⟩ := initial'
  have lower (x : ℕ×ℕ) (mem : x∈xs) : r+2≤x.1 := lowerForTail suffixFit x (by simp [suffix,mem])
  have validXs : Valid m q xs := by
    have chain := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp valid.2).2).2).2
    have sorted := (List.pairwise_append.mp chain).1
    have prime (x : ℕ×ℕ) (mem : x∈xs) : x.1.Prime := valid.1 x (by simp [suffix,whole,mem])
    refine ⟨⟨prime,sorted⟩,?_⟩
    intro x mem
    have up := (List.pairwise_append.mp chain).2.2 x mem (q,j+2) (by simp)
    have rLower : 11 ≤ r := by
      have lowerNine : 9 ≤ r := by have hp := fits.1; have hr := nextFit.1; omega
      by_contra! small
      interval_cases r <;> norm_num at rPrime
    have xrfit := lower x mem
    have xPrime := prime x mem
    have c3 : (3^v).Coprime x.1 := by
      simpa only [pow_one] using Nat.coprime_pow_primes v 1 Nat.prime_three xPrime (by omega)
    have cp : (p^a).Coprime x.1 := by
      have hp := nextFit.1
      simpa only [pow_one] using Nat.coprime_pow_primes a 1 pPrime xPrime (by omega)
    have cr : (r^c).Coprime x.1 := by
      simpa only [pow_one] using Nat.coprime_pow_primes c 1 rPrime xPrime (by omega)
    exact ⟨by omega,up.le,positive x mem,(c3.mul_left cp).mul_left cr⟩
  have pos : 0 < m := by simp [m,pow_pos pPrime.pos a,pow_pos rPrime.pos c]
  have final := robustInitial pos (show 0 < seed.margin by omega) (by omega : 2 ≤ j+2) count lower validXs centre
    scaleFirst scaleAfter cap
  have grows : m ≤ m*number xs := Nat.le_mul_of_pos_right _ (number_pos validXs.1.1)
  have sizeActual : (2*seed.margin+3)*(10*seed.margin+16) ≤ sumProper (m*number xs) := by
    exact Nat.le_of_mul_le_mul_left ((marginSize.trans (Nat.mul_le_mul_left 2 grows)).trans final.2) (by decide)
  exact ⟨seed.margin,lo,hi,sizeActual,final.1⟩

theorem canonicalNoFiveCenter {b q j : ℕ}
    (seedFor : ∀ {p r}, (p,r) ∈ seedPairs →
      ∃ s : Seed, s.first=p ∧ s.second=r ∧ s.check=true ∧ s.safeWidths)
    (vlo : 8 ≤ b.factorization 3) (noFive : ¬ 5 ∣ b)
    (prime : q.Prime) (largest : ∀ p ∈ b.primeFactors,p<q)
    (cap : b*q^(j+2)<10^21) (odd : Odd (b*q^(j+2))) (abundant : (b*q^(j+2)).Abundant)
    (count : 5 < (b*q^(j+2)).primeFactors.card) :
    ∃ L, 1 ≤ L ∧ L ≤ 147 ∧ (2*L+3)*(10*L+16) ≤ (∑ d∈b.properDivisors,d) ∧
      central b.properDivisors L := by
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization oddB.pos.ne').mpr (by omega)
  obtain ⟨ys,coords,enough,fits,valid⟩ := OddWeirdTinySearch.noFiveBase three noFive prime largest
    (show 2≤j+2 by omega) odd count
  cases ys with
  | nil => simp at enough
  | cons x ys =>
    cases ys with
    | nil => simp at enough
    | cons y zs =>
      rcases x with ⟨p,a⟩
      rcases y with ⟨r,c⟩
      have enough' : 2≤zs.length := by simp at enough; omega
      have baseEq : 3^b.factorization 3*p^a*r^c*number zs = b := by
        simpa [coords,number_cons,number,Nat.mul_assoc] using primeCoordinates_prod oddB.pos.ne'
      have positive (x : ℕ×ℕ) (mem : x∈zs) : 0<x.2 :=
        (primeCoordinates_prime_pos (show x∈primeCoordinates b by simp [coords,mem])).2
      have result := factorizedNoFiveCenter seedFor vlo enough' positive
        (by simpa only [List.cons_append] using fits)
        (by simpa only [List.cons_append] using valid)
        (by simpa only [baseEq] using cap) (by simpa only [baseEq] using abundant)
      simpa only [baseEq] using result

end OddWeirdNoFiveInterval


namespace OddWeirdInitialIntervals

open OddWeirdPrimeFloors OddWeirdNoFiveInterval Finset

private def s7_11 : Seed := ⟨7,11,27,[1, 3, 7, 9, 11, 21, 27, 33, 63]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s7_11_valid : s7_11.check = true ∧ s7_11.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s7_13 : Seed := ⟨7,13,19,[1, 3, 7, 9, 13, 21, 27]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s7_13_valid : s7_13.check = true ∧ s7_13.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s7_17 : Seed := ⟨7,17,24,[1, 3, 7, 9, 17, 21, 27, 51]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s7_17_valid : s7_17.check = true ∧ s7_17.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s7_19 : Seed := ⟨7,19,46,[1, 3, 7, 9, 19, 21, 27, 57, 63]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s7_19_valid : s7_19.check = true ∧ s7_19.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s7_23 : Seed := ⟨7,23,19,[1, 3, 7, 9, 21, 23, 27, 63, 69]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s7_23_valid : s7_23.check = true ∧ s7_23.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s7_29 : Seed := ⟨7,29,27,[1, 3, 7, 9, 21, 27, 29, 63]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s7_29_valid : s7_29.check = true ∧ s7_29.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s7_31 : Seed := ⟨7,31,55,[1, 3, 7, 9, 21, 27, 31, 63, 81]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s7_31_valid : s7_31.check = true ∧ s7_31.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s7_37 : Seed := ⟨7,37,43,[1, 3, 7, 9, 21, 27, 37, 63]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s7_37_valid : s7_37.check = true ∧ s7_37.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s7_41 : Seed := ⟨7,41,87,[1, 3, 7, 9, 21, 27, 41, 63, 81, 123]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s7_41_valid : s7_41.check = true ∧ s7_41.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s7_43 : Seed := ⟨7,43,70,[1, 3, 7, 9, 21, 27, 43, 63, 81, 129]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s7_43_valid : s7_43.check = true ∧ s7_43.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s11_13 : Seed := ⟨11,13,69,[1, 3, 9, 11, 13, 27, 33, 39, 81, 99]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s11_13_valid : s11_13.check = true ∧ s11_13.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s11_17 : Seed := ⟨11,17,77,[1, 3, 9, 11, 17, 27, 33, 51, 81, 99]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s11_17_valid : s11_17.check = true ∧ s11_17.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s11_19 : Seed := ⟨11,19,36,[1, 3, 9, 11, 19, 27, 33, 57]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s11_19_valid : s11_19.check = true ∧ s11_19.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s11_23 : Seed := ⟨11,23,89,[1, 3, 9, 11, 23, 27, 33, 69, 81, 99, 207]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s11_23_valid : s11_23.check = true ∧ s11_23.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s11_29 : Seed := ⟨11,29,107,[1, 3, 9, 11, 27, 29, 33, 81, 87, 99, 243]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s11_29_valid : s11_29.check = true ∧ s11_29.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s13_17 : Seed := ⟨13,17,47,[1, 3, 9, 13, 17, 27, 39, 51, 81]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s13_17_valid : s13_17.check = true ∧ s13_17.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s13_19 : Seed := ⟨13,19,55,[1, 3, 9, 13, 19, 27, 39, 57, 81]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s13_19_valid : s13_19.check = true ∧ s13_19.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s13_23 : Seed := ⟨13,23,78,[1, 3, 9, 13, 23, 27, 39, 69, 81, 117]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s13_23_valid : s13_23.check = true ∧ s13_23.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def s17_19 : Seed := ⟨17,19,147,[1, 3, 9, 17, 19, 27, 51, 57, 81, 153, 171]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem s17_19_valid : s17_19.check = true ∧ s17_19.safeWidths := by
  refine ⟨Seed.check_of_parts (by decide +kernel) ?_,?_⟩
  · intro a ha
    interval_cases a <;> decide +kernel
  · unfold Seed.safeWidths Scale
    dsimp only
    decide +kernel

private def seeds : List Seed := [s7_11,s7_13,s7_17,s7_19,s7_23,s7_29,s7_31,s7_37,s7_41,s7_43,s11_13,s11_17,s11_19,s11_23,s11_29,s13_17,s13_19,s13_23,s17_19]

private theorem coversAllPairs : (seeds.map fun s => (s.first,s.second)).toFinset = seedPairs := by
  decide +kernel

theorem verifiedSeed {p r : ℕ} (allowed : (p,r) ∈ seedPairs) :
    ∃ seed : Seed, seed.first=p ∧ seed.second=r ∧ seed.check=true ∧ seed.safeWidths := by
  rw [← coversAllPairs] at allowed
  obtain ⟨seed,mem,matchPair⟩ := List.mem_map.mp (List.mem_toFinset.mp allowed)
  have val : seed.check = true ∧ seed.safeWidths := by
    simp only [seeds,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact s7_11_valid
    · exact s7_13_valid
    · exact s7_17_valid
    · exact s7_19_valid
    · exact s7_23_valid
    · exact s7_29_valid
    · exact s7_31_valid
    · exact s7_37_valid
    · exact s7_41_valid
    · exact s7_43_valid
    · exact s11_13_valid
    · exact s11_17_valid
    · exact s11_19_valid
    · exact s11_23_valid
    · exact s11_29_valid
    · exact s13_17_valid
    · exact s13_19_valid
    · exact s13_23_valid
    · exact s17_19_valid
  exact ⟨seed,congrArg Prod.fst matchPair,congrArg Prod.snd matchPair,val⟩

end OddWeirdInitialIntervals


namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset ArithmeticFunction

private def Tiny (range : ℕ → Prop) : Prop :=
  ∀ b q j : ℕ, range (b.factorization 3) → ¬ 5 ∣ b →
    1 < b → q.Prime → b.Coprime q → (∀ p∈b.primeFactors,p<q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → 5 < n.primeFactors.card →
    let P := ∑ d∈b.properDivisors,(d:ℤ)
    let D := (b:ℤ)-P
    let E := (sigma 1 n : ℤ)-2*(n:ℤ)
    0 < D → (q:ℤ) = 2*P/D+2 → 0 < E → E < 147 → False

def H1 : Prop := Tiny (fun v => 8 ≤ v ∧ v ≤ 10)

def H2 : Prop := Tiny (fun v => v = 11)

def H3 : Prop := Tiny (fun v => v = 12)

def H4 : Prop := Tiny (fun v => v = 13)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro low val11 val12 val13 b q j lo hi noFive base prime qLower coprime largest
  dsimp only
  intro bound odd abundant primitive three count deficiency rem primeEq stepLo stepHi
  intro noSubset gcdDivides excessPositive interval
  obtain ⟨L,positive,width,size,cover⟩ :=
    OddWeirdNoFiveInterval.canonicalNoFiveCenter (j:=j) OddWeirdInitialIntervals.verifiedSeed
      lo noFive prime largest bound odd abundant count
  have limit := (OddWeirdNoFiveInterval.excessAtMargin positive cover size interval).1
  have small : (sigma 1 (b*q^(j+2)) : ℤ)-2*((b*q^(j+2):ℕ):ℤ) < 147 := by
    exact limit.trans_le (by exact_mod_cast width)
  by_cases earlier : b.factorization 3 ≤ 10
  · exact (low b q j ⟨lo,earlier⟩ noFive base prime coprime largest bound odd count
      deficiency primeEq excessPositive small).elim
  by_cases eleven : b.factorization 3 = 11
  · exact (val11 b q j eleven noFive base prime coprime largest bound odd count
      deficiency primeEq excessPositive small).elim
  by_cases twelve : b.factorization 3 = 12
  · exact (val12 b q j twelve noFive base prime coprime largest bound odd count
      deficiency primeEq excessPositive small).elim
  exact (val13 b q j (by omega) noFive base prime coprime largest bound odd count
    deficiency primeEq excessPositive small).elim

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
