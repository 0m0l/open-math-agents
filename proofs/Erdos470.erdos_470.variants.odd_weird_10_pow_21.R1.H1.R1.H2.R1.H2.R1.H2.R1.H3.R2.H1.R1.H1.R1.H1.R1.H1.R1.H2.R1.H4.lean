import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
For three-adic valuation 13 without a factor five, successive
prime floors bound the remaining size and abundancy. A large common
divisor of a prefix and its divisor sum excludes a small positive excess.
The final prime is unique and the remaining prime powers are checked by
the excess recurrence. Lean checks the supplied finite certificate.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic criterion of the direct ancestors.
-/

namespace OddWeirdNoFiveCertificateCoordinates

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


end OddWeirdNoFiveCertificateCoordinates

namespace OddWeirdNoFiveCertificateCoordinates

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

end OddWeirdNoFiveCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdNoFiveCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdNoFiveCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdNoFiveCertificateCoordinates

namespace OddWeirdNoFiveCertificateCoordinates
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

end OddWeirdNoFiveCertificateCoordinates

namespace OddWeirdNoFiveCertificateCoordinates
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

end OddWeirdNoFiveCertificateCoordinates




namespace OddWeirdNoFiveCertificateTerminal

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => powerSum p e + p^(e+1)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1) = p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1) = powerSum p (e+1)+p^(e+1+1) := rfl
      _ = p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _ = p*(powerSum p e+p^(e+1))+1 := by ring
      _ = p*powerSum p (e+1)+1 := rfl

private def Tiny (cap b s q e : ℕ) : Prop :=
  b*q^e < cap ∧ 2*(b*q^e) < s*powerSum q e ∧ s*powerSum q e < 2*(b*q^e)+147

private theorem large_excess_mono {b s q e d : ℕ} (positive : 0 < q) (order : e ≤ d)
    (large : 2*(b*q^e)+147 ≤ s*powerSum q e) : 2*(b*q^d)+147 ≤ s*powerSum q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using large
  | succ k ih =>
    have exp : e+(k+1) = e+k+1 := by omega
    rw [exp,pow_succ,powerSum_succ_mul]
    have scaled := Nat.mul_le_mul_right q ih
    have bound : 147 ≤ 147*q := Nat.le_mul_of_pos_right _ positive
    calc
      2*(b*(q^(e+k)*q))+147 ≤ (2*(b*q^(e+k))+147)*q := by
        simp only [add_mul,Nat.mul_assoc]
        exact Nat.add_le_add_left bound _
      _ ≤ s*powerSum q (e+k)*q := scaled
      _ ≤ s*(q*powerSum q (e+k)+1) := by
        rw [mul_add,mul_one]
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          (Nat.le_add_right (s*powerSum q (e+k)*q) s)

/-- Start at exponent two. Stop as soon as the size cap fails or the excess is positive. -/
private def checkPowers (cap b s q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, e =>
      if cap ≤ b*q^e then true
      else if 2*(b*q^e) < s*powerSum q e then decide (2*(b*q^e)+147 ≤ s*powerSum q e)
      else checkPowers cap b s q fuel (e+1)

theorem checkPowers_sound {cap b s q fuel e : ℕ} (positive : 0 < q)
    (check : checkPowers cap b s q fuel e = true) : ∀ d ≥ e, ¬ Tiny cap b s q d := by
  induction fuel generalizing e with
  | zero => simp [checkPowers] at check
  | succ fuel ih =>
    intro d later tiny
    by_cases capEx : cap ≤ b*q^e
    · have large := capEx.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right positive later))
      exact (not_lt_of_ge large) tiny.1
    · by_cases goes : 2*(b*q^e) < s*powerSum q e
      · have large : 2*(b*q^e)+147 ≤ s*powerSum q e := by simpa [checkPowers,capEx,goes] using check
        exact (not_lt_of_ge (large_excess_mono positive later large)) tiny.2.2
      · have step : checkPowers cap b s q fuel (e+1) = true := by simpa [checkPowers,capEx,goes] using check
        by_cases same : d=e
        · subst d
          exact goes tiny.2.1
        · exact ih step d (by omega) tiny

private def lastPrime (b s : ℕ) : ℕ := 2*(s-b)/(2*b-s)+2

theorem lastPrime_eq {b s q : ℕ} (low : b ≤ s) (high : s ≤ 2*b)
    (given : (q:ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2) : q = lastPrime b s := by
  have converted : (lastPrime b s : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 := by
    unfold lastPrime
    push_cast [Nat.cast_sub low,Nat.cast_sub high]
    rfl
  exact_mod_cast given.trans converted.symm

/-- Advance the current number and its divisor sum by one exponent. -/
private def checkPowersRec (cap q s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, n, t =>
      if cap ≤ n then true
      else if 2*n < t then decide (2*n+147 ≤ t)
      else checkPowersRec cap q s fuel (n*q) (t*q+s)

private theorem checkPowersRec_eq (cap b s q fuel e : ℕ) :
    checkPowersRec cap q s fuel (b*q^e) (s*powerSum q e) = checkPowers cap b s q fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    have nextN : b*q^e*q = b*q^(e+1) := by rw [pow_succ,Nat.mul_assoc]
    have nextSum : s*powerSum q e*q+s = s*powerSum q (e+1) := by
      rw [powerSum_succ_mul]
      ring
    simp only [checkPowersRec,checkPowers,nextN,nextSum,ih]

private def checkTerminal (cap b s p : ℕ) : Bool :=
  let q := lastPrime b s
  decide (q < p) || checkPowersRec cap q s 44 (b*q^2) (s*powerSum q 2)

theorem checkTerminal_sound {cap b s p q e : ℕ} (check : checkTerminal cap b s p = true)
    (low : b ≤ s) (high : s ≤ 2*b) (qEq : (q:ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2)
    (lowerPrime : p ≤ q) (exponent : 2 ≤ e) : ¬ Tiny cap b s q e := by
  have eq := lastPrime_eq low high qEq
  unfold checkTerminal at check
  rw [← eq] at check
  simp only [checkPowersRec_eq,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with tooSmall | powers
  · exact (not_lt_of_ge lowerPrime tooSmall).elim
  · have positive : 0 < q := by
      rw [eq,lastPrime]
      exact Nat.zero_lt_succ _
    exact checkPowers_sound positive powers e exponent

end OddWeirdNoFiveCertificateTerminal

namespace OddWeirdNoFiveCertificateArithmetic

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

end OddWeirdNoFiveCertificateArithmetic

namespace OddWeirdNoFiveCertificateFloors

open OddWeirdNoFiveCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdNoFiveCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdNoFiveCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdNoFiveCertificateFloors

namespace OddWeirdNoFiveCertificateFloors

open OddWeirdNoFiveCertificateCoordinates

private def numerator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q * numerator (q+1) r

private def denominator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; (q-1) * denominator (q+1) r

theorem denominator_pos {p : ℕ} (pPos : 1<p) (r : ℕ) : 0<denominator p r := by
  induction r generalizing p with
  | zero => simp [denominator]
  | succ r ih =>
    have lower := advance_ge p 32
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem ceiling_eq {p : ℕ} (pPos : 1<p) (r : ℕ) :
    ceiling p r = (numerator p r : ℚ) / denominator p r := by
  induction r generalizing p with
  | zero => simp [ceiling,numerator,denominator]
  | succ r ih =>
    have lower := advance_ge p 32
    simp only [ceiling,numerator,denominator]
    rw [ih (by omega), limitingIndex, div_mul_div_comm]
    push_cast [Nat.cast_sub (show 1 ≤ advance 32 p by omega)] <;> rfl

end OddWeirdNoFiveCertificateFloors

namespace OddWeirdNoFiveCertificateArithmetic

open OddWeirdNoFiveCertificateCoordinates OddWeirdNoFiveCertificateFloors

private def Candidate (b s q e : ℕ) : Prop :=
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdNoFiveCertificateTerminal.Tiny (10^21) b s q e

/-- The first `r` remaining factors belong to the base. The last factor is repeated. -/
private def Search (n s p r : ℕ) : Prop :=
  ∀ xs : Coordinates, xs.length = r → ∀ q e : ℕ, 2 ≤ e →
    TailFits p (xs ++ [(q,e)]) → ¬ Candidate (n*number xs) (s*divisorSum xs) q e

private def Power (n s p e r : ℕ) : Prop :=
  ∀ a, e ≤ a → Search (n*p^a) (s*powerSum p a) (p+2) r

private theorem last_repeated (xs : Coordinates) {q e : ℕ} (rep : 2 ≤ e) :
    LastRepeated (xs ++ [(q,e)]) := by
  induction xs with
  | nil => simpa [LastRepeated] using rep
  | cons x xs ih =>
    cases xs with
    | nil => simpa [LastRepeated] using rep
    | cons y ys => simpa [LastRepeated] using ih

private theorem samePowerSum (q e : ℕ) : OddWeirdNoFiveCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdNoFiveCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdNoFiveCertificateTerminal.powerSum q e := by
  rw [divisorSum_append,samePowerSum]
  simp [divisorSum]

theorem close_size {n s p r : ℕ} (bound : 10^21 ≤ n*minimum p (r+1)) :
    Search n s p r := by
  intro xs count q e repeated fits candidate
  have size := minimum_le fits (last_repeated xs repeated)
  simp only [List.length_append,List.length_singleton,count,totalNumber] at size
  have total := bound.trans (Nat.mul_le_mul_left n size)
  have actual := candidate.2.2.2.1
  simp only [Nat.mul_assoc] at actual
  exact (not_lt_of_ge total) actual

private theorem number_le_sigma (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [number_cons,divisorSum,List.map_cons,List.prod_cons] at ⊢ ih
    exact Nat.mul_le_mul (powerSum_ge_pow x.1 x.2) ih

theorem close_high {n s p r : ℕ} (bound : 2*n ≤ s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  have le := Nat.mul_le_mul bound (number_le_sigma xs)
  simp only [Nat.mul_assoc] at le
  exact (not_le_of_gt candidate.2.1) le

private theorem close_common {n s p r g : ℕ} (tooLarge : 147 ≤ g) (base : g ∣ n) (sigma : g ∣ s) :
    Search n s p r := by
  intro xs _ q e _ _ candidate
  let twice := 2*((n*number xs)*q^e)
  let total := (s*divisorSum xs)*OddWeirdNoFiveCertificateTerminal.powerSum q e
  have lt : twice<total := candidate.2.2.2.2.1
  have small : total<twice+147 := candidate.2.2.2.2.2
  have dividesBase : g ∣ twice := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left base _) _) _
  have dividesSigma : g ∣ total := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left sigma _) _
  have diffPos : 0<total-twice := by omega
  have min := Nat.le_of_dvd diffPos (Nat.dvd_sub dividesSigma dividesBase)
  omega

private theorem close_gcd {n s p r : ℕ} (tooLarge : 147 ≤ n.gcd s) : Search n s p r :=
  close_common tooLarge (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem close_power_gcd {n s p e r : ℕ} (tooLarge : 147 ≤ n.gcd s) : Power n s p e r := by
  intro a _
  exact close_common tooLarge (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)

private theorem prefix_index (n s : ℕ) (xs : Coordinates) :
    ((s*divisorSum xs:ℕ):ℚ)/((n*number xs:ℕ):ℚ) =
      (s:ℚ)/n * (xs.map fun x => index x.1 x.2).prod := by
  rw [coordinate_index_eq]
  push_cast
  rw [div_mul_div_comm]

theorem close_low {n s p r : ℕ} (positive : 1 < p)
    (bound : s*numerator p (r+1) ≤ 2*n*denominator p (r+1)) : Search n s p r := by
  intro xs count q e repeated fits candidate
  let tail := xs ++ [(q,e)]
  have length : tail.length = r+1 := by simp [tail,count]
  have hn : 0<n := by
    by_contra! h
    have zero : n=0 := by omega
    have absurd := candidate.2.1
    simp [zero] at absurd
  have denom : 0<n*denominator p (r+1) := Nat.mul_pos hn (denominator_pos positive _)
  have upper : (s:ℚ)/n * ceiling p (r+1) ≤ 2 := by
    rw [ceiling_eq positive _, div_mul_div_comm]
    have pos : (0:ℚ) < n*denominator p (r+1) := by exact_mod_cast denom
    rw [div_le_iff₀ pos]
    exact_mod_cast (show s*numerator p (r+1) ≤ 2*(n*denominator p (r+1)) by
      simpa only [Nat.mul_assoc] using bound)
  have ratio := prod_le_ceiling positive fits
  change (tail.map fun x => index x.1 x.2).prod ≤ ceiling p tail.length at ratio
  rw [length] at ratio
  have limit := (mul_le_mul_of_nonneg_left ratio (show 0≤(s:ℚ)/n by positivity)).trans upper
  have actual := candidate.2.2.2.2.1
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdNoFiveCertificateTerminal.powerSum q e at actual
  have full : 2*(n*number tail) < s*divisorSum tail := by
    simpa only [tail,totalNumber,totalSigma,Nat.mul_assoc] using actual
  have nTail : 0<n*number tail := Nat.mul_pos hn (number_pos (tail_primes fits))
  have excessive : (2:ℚ) < ((s*divisorSum tail:ℕ):ℚ)/((n*number tail:ℕ):ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast nTail)]
    exact_mod_cast full
  rw [prefix_index] at excessive
  exact (not_lt_of_ge limit) excessive

private theorem prefix_high_mono (n s p : ℕ) {e a : ℕ} (order : e≤a)
    (bound : 2*(n*p^e) ≤ s*powerSum p e) : 2*(n*p^a) ≤ s*powerSum p a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using bound
  | succ k ih =>
    have exp : e+(k+1)=e+k+1 := by omega
    rw [exp,pow_succ,powerSum_succ_mul]
    calc
      2*(n*(p^(e+k)*p)) = (2*(n*p^(e+k)))*p := by ac_rfl
      _ ≤ (s*powerSum p (e+k))*p := Nat.mul_le_mul_right p ih
      _ = s*(p*powerSum p (e+k)) := by ac_rfl
      _ ≤ s*(p*powerSum p (e+k)+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem close_power_high {n s p e r : ℕ} (bound : 2*(n*p^e) ≤ s*powerSum p e) :
    Power n s p e r := by
  intro a order
  exact close_high (prefix_high_mono n s p order bound)

theorem close_power_size {n s p e r : ℕ} (positive : 0 < p)
    (bound : 10^21 ≤ (n*p^e)*minimum (p+2) (r+1)) : Power n s p e r := by
  intro a order
  have advanced := Nat.mul_le_mul_left n (Nat.pow_le_pow_right positive order)
  exact close_size (bound.trans (Nat.mul_le_mul_right _ advanced))

theorem close_power_low {n s p e r : ℕ} (positive : 1 < p)
    (bound : s*p*numerator (p+2) (r+1) ≤ 2*n*(p-1)*denominator (p+2) (r+1)) :
    Power n s p e r := by
  intro a _
  apply close_low (by omega : 1 < p+2)
  have hp : (1:ℚ) < p := by exact_mod_cast positive
  have hp0 : 0<p := by omega
  have h := index_le_limitingIndex (p:=p) (e:=a) positive
  unfold index limitingIndex at h
  rw [div_le_div_iff₀ (pow_pos (by exact_mod_cast hp0) _) (sub_pos.mpr hp)] at h
  have geom : powerSum p a*(p-1) ≤ p*p^a := by
    exact_mod_cast (show (powerSum p a : ℚ)*((p-1:ℕ):ℚ) ≤ (p:ℚ)*(p:ℚ)^a by
      rwa [Nat.cast_sub (by omega : 1≤p),Nat.cast_one])
  have le : (s*powerSum p a*numerator (p+2) (r+1))*(p-1) ≤
      (2*(n*p^a)*denominator (p+2) (r+1))*(p-1) := by
    calc
      _ = (s*numerator (p+2) (r+1))*(powerSum p a*(p-1)) := by ac_rfl
      _ ≤ (s*numerator (p+2) (r+1))*(p*p^a) := Nat.mul_le_mul_left _ geom
      _ = (s*p*numerator (p+2) (r+1))*p^a := by ac_rfl
      _ ≤ (2*n*(p-1)*denominator (p+2) (r+1))*p^a := Nat.mul_le_mul_right _ bound
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right le (by omega : 0 < p-1)

theorem close_terminal {n s p : ℕ} (check : OddWeirdNoFiveCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdNoFiveCertificateTerminal.checkTerminal_sound check current.1 current.2.1.le
    current.2.2.1 lower repeated current.2.2.2

theorem split_power {n s p e r : ℕ}
    (fixed : Search (n*p^e) (s*powerSum p e) (p+2) r)
    (higher : Power n s p (e+1) r) : Power n s p e r := by
  intro a order
  by_cases equal : a=e
  · subst a
    exact fixed
  · exact higher a (by omega)

theorem split_prime {n s p r : ℕ} (odd : Odd p)
    (skip : Search n s (p+2) (r+1)) (take : p.Prime → Power n s p 1 r) :
    Search n s p (r+1) := by
  intro xs length q e repeated fits candidate
  cases xs with
  | nil => simp at length
  | cons x xs =>
    rcases x with ⟨p',a⟩
    obtain ⟨ordered,primeBound,prime,odd',positive,rest⟩ := fits
    by_cases same : p'=p
    · subst p'
      have size : xs.length = r := by simpa using length
      apply take prime a positive xs size q e repeated rest
      simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,Nat.mul_assoc] using candidate
    · have separated : p+2 ≤ p' := by
        obtain ⟨u,hu⟩ := odd
        obtain ⟨v,hv⟩ := odd'
        omega
      exact skip ((p',a)::xs) length q e repeated ⟨separated,primeBound,prime,odd',positive,rest⟩ candidate

theorem split_jump {n s p r B : ℕ} (oddB : Odd B) (bound : 2*n*B ≤ s*(1+B))
    (after : Search n s (B+2) (r+1)) : Search n s p (r+1) := by
  by_cases high : 2*n ≤ s
  · exact close_high high
  · intro xs length q e repeated fits candidate
    cases xs with
    | nil => simp at length
    | cons x xs =>
      rcases x with ⟨p',a⟩
      obtain ⟨ordered,primeBound,prime,odd',positive,rest⟩ := fits
      by_cases inside : p' ≤ B
      · let k := 2*n-s
        have eq : 2*n = s+k := by dsimp [k]; omega
        have boundary := bound
        rw [eq,Nat.add_mul,Nat.mul_add,Nat.mul_one] at boundary
        have gap : k*B ≤ s := by omega
        have step := (Nat.mul_le_mul_left k inside).trans gap
        have initial : 2*(n*p'^1) ≤ s*powerSum p' 1 := by
          calc
            2*(n*p'^1) = s*p' + k*p' := by rw [pow_one,← Nat.mul_assoc,eq,Nat.add_mul]
            _ ≤ s*p'+s := Nat.add_le_add_left step _
            _ = s*powerSum p' 1 := by simp [powerSum,Nat.mul_add,Nat.add_comm]
        have size : xs.length = r := by simpa using length
        apply close_power_high initial a positive xs size q e repeated rest
        simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,Nat.mul_assoc] using candidate
      · have separated : B+2 ≤ p' := by
          obtain ⟨u,hu⟩ := oddB
          obtain ⟨v,hv⟩ := odd'
          omega
        exact after ((p',a)::xs) length q e repeated ⟨separated,primeBound,prime,odd',positive,rest⟩ candidate

private def terminal (n s p : ℕ) : Bool :=
  decide (147 ≤ n.gcd s) || OddWeirdNoFiveCertificateTerminal.checkTerminal (10^21) n s p || !(primeTest (OddWeirdNoFiveCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdNoFiveCertificateTerminal.lastPrime_eq current.1 current.2.1.le current.2.2.1
    have prime : q.Prime := fits.2.2.1
    have result := (primeTest_true q).mpr prime
    simp [←eq,result] at composite

private inductive State where
  | scan (n s p r : ℕ)
  | power (n s p e r : ℕ)
  deriving DecidableEq

private def State.Closed : State → Prop
  | .scan n s p r => Search n s p r
  | .power n s p e r => Power n s p e r

private def simpleBounds : State → Bool
  | .scan n s p r =>
      decide (147 ≤ n.gcd s) || decide (10^21 ≤ n*minimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*numerator p (r+1) ≤ 2*n*denominator p (r+1))
  | .power n s p e r =>
      decide (147 ≤ n.gcd s) || decide (0<p ∧ 10^21 ≤ (n*p^e)*minimum (p+2) (r+1)) ||
      decide (2*(n*p^e) ≤ s*powerSum p e) ||
      decide (1<p ∧ s*p*numerator (p+2) (r+1) ≤ 2*n*(p-1)*denominator (p+2) (r+1))

theorem simpleBounds_sound {st : State} (verified : simpleBounds st = true) : st.Closed := by
  cases st with
  | scan n s p r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq] at verified
    rcases verified with (((common | size) | high) | ⟨positive,low⟩)
    · exact close_gcd common
    · exact close_size size
    · exact close_high high
    · exact close_low positive low
  | power n s p e r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq] at verified
    rcases verified with (((common | ⟨positive,size⟩) | high) | ⟨positive,low⟩)
    · exact close_power_gcd common
    · exact close_power_size positive size
    · exact close_power_high high
    · exact close_power_low positive low

private def bisectOdd (test : ℕ → Bool) (start : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => start+2*lo
  | fuel+1, lo, hi =>
      if lo+1 < hi then
        let mid := (lo+hi)/2
        if test (start+2*mid) then bisectOdd test start fuel mid hi
        else bisectOdd test start fuel lo mid
      else start+2*lo

private def prefixHigh (n s p : ℕ) : Bool := decide (2*n*p ≤ s*(1+p))

private def automatic : ℕ → State → Bool
  | _, .scan n s p 0 => terminal n s p
  | 0, st => simpleBounds st
  | fuel+1, .power n s p e r => simpleBounds (.power n s p e r) ||
      (automatic fuel (.scan (n*p^e) (s*powerSum p e) (p+2) r) &&
        automatic fuel (.power n s p (e+1) r))
  | fuel+1, .scan n s p (r+1) => simpleBounds (.scan n s p (r+1)) ||
      if prefixHigh n s p then
        let high := bisectOdd (prefixHigh n s) p 64 0 ((Nat.sqrt ((10^21)/n)+2-p)/2+1)
        decide (Odd high) && prefixHigh n s high && automatic fuel (.scan n s (high+2) (r+1))
      else
        decide (Odd p) && automatic fuel (.scan n s (p+2) (r+1)) &&
          (if primeTest p then automatic fuel (.power n s p 1 r) else true)

theorem automatic_sound {fuel : ℕ} {st : State} (verified : automatic fuel st = true) :
    st.Closed := by
  induction fuel generalizing st with
  | zero =>
    cases st with
    | power n s p e r => exact simpleBounds_sound verified
    | scan n s p r =>
      cases r with
      | zero => exact terminal_sound verified
      | succ r => exact simpleBounds_sound verified
  | succ fuel ih =>
    cases st with
    | power n s p e r =>
      simp only [automatic,Bool.or_eq_true,Bool.and_eq_true] at verified
      rcases verified with simple | branch
      · exact simpleBounds_sound simple
      · exact split_power (ih branch.1) (ih branch.2)
    | scan n s p r =>
      cases r with
      | zero => exact terminal_sound verified
      | succ r =>
        simp only [automatic,Bool.or_eq_true] at verified
        rcases verified with simple | branch
        · exact simpleBounds_sound simple
        · by_cases upper : prefixHigh n s p = true
          · rw [if_pos upper] at branch
            simp only [Bool.and_eq_true,prefixHigh,decide_eq_true_eq] at branch
            exact split_jump branch.1.1 branch.1.2 (ih branch.2)
          · simp only [if_neg upper,Bool.and_eq_true,decide_eq_true_eq] at branch
            apply split_prime branch.1.1 (ih branch.1.2)
            intro prime
            exact ih (by simpa only [if_pos ((primeTest_true p).mpr prime)] using branch.2)

private inductive Certificate where
  | done
  | prime (skip take : Certificate)
  | exponent (fixed higher : Certificate)
  | jump (bound : ℕ) (rest : Certificate)
  | automatic
  | solved (index : ℕ)

private def KnownClosed : List State → Prop
  | [] => True
  | head :: tail => head.Closed ∧ KnownClosed tail

private theorem closed_at {states : List State} (known : KnownClosed states)
    {index : ℕ} {st : State} (matchState : states[index]? = some st) : st.Closed := by
  induction states generalizing index with
  | nil => simp at matchState
  | cons head tail ih =>
    cases index with
    | zero =>
      have equal : head = st := by simpa using matchState
      exact equal ▸ known.1
    | succ next => exact ih (index:=next) known.2 (by simpa using matchState)

private def checkCertificate (available : List State) : State → Certificate → Bool
  | st, .done => automatic 0 st
  | st, .automatic => automatic 16 st
  | st, .solved index => decide (available[index]? = some st)
  | .power n s p e r, .exponent fixed higher =>
      checkCertificate available (.scan (n*p^e) (s*powerSum p e) (p+2) r) fixed &&
      checkCertificate available (.power n s p (e+1) r) higher
  | .scan n s p (r+1), .prime skip take =>
      decide (Odd p) && checkCertificate available (.scan n s (p+2) (r+1)) skip &&
      (if primeTest p then checkCertificate available (.power n s p 1 r) take else true)
  | .scan n s _ (r+1), .jump B rest =>
      decide (Odd B) && prefixHigh n s B && checkCertificate available (.scan n s (B+2) (r+1)) rest
  | _, _ => false

theorem checkCertificate_sound (cert : Certificate) (st : State) (available : List State)
    (known : KnownClosed available) (verified : checkCertificate available st cert = true) : st.Closed := by
  induction cert generalizing st with
  | done => exact automatic_sound verified
  | automatic => exact automatic_sound verified
  | solved index =>
    simp only [checkCertificate,decide_eq_true_eq] at verified
    exact closed_at known verified
  | exponent fixed higher ihFirst ihSecond =>
    cases st with
    | scan n s p r => simp [checkCertificate] at verified
    | power n s p e r =>
      simp only [checkCertificate,Bool.and_eq_true] at verified
      exact split_power (ihFirst _ verified.1) (ihSecond _ verified.2)
  | prime skip take ihFirst ihSecond =>
    cases st with
    | power n s p e r => simp [checkCertificate] at verified
    | scan n s p r =>
      cases r with
      | zero => simp [checkCertificate] at verified
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,decide_eq_true_eq] at verified
        apply split_prime verified.1.1 (ihFirst _ verified.1.2)
        intro prime
        exact ihSecond _ (by simpa only [if_pos ((primeTest_true p).mpr prime)] using verified.2)
  | jump B rest ih =>
    cases st with
    | power n s p e r => simp [checkCertificate] at verified
    | scan n s p r =>
      cases r with
      | zero => simp [checkCertificate] at verified
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,prefixHigh,decide_eq_true_eq] at verified
        exact split_jump verified.1.1 verified.1.2 (ih _ verified.2)

end OddWeirdNoFiveCertificateArithmetic



namespace OddWeirdNoFiveCertificateArithmetic

open OddWeirdNoFiveCertificateCoordinates OddWeirdNoFiveCertificateFloors ArithmeticFunction Finset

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

theorem noFiveTinyImpossible {b q e : ℕ}
    (branches : ∀ r : ℕ, 4 ≤ r → r ≤ 11 → Search (3^b.factorization 3) (powerSum 3 (b.factorization 3)) 7 r)
    (vLo : 8 ≤ b.factorization 3) (noFive : ¬ 5 ∣ b)
    (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card)
    (smallDeficiency : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (primeEq : (q : ℤ) = 2*(∑ d ∈ b.properDivisors, (d : ℤ))/
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))+2)
    (bound : b*q^e < 10^21)
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessSmall : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) < 147) : False := by
  have bPos : 0 < b := by omega
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  obtain ⟨ys,coords,slotsLo,fits,_⟩ := noFiveBase three noFive prime largest repeatPower odd many
  have numCoordinates : number (primeCoordinates b) = b := primeCoordinates_prod bPos.ne'
  have num : 3^b.factorization 3*number ys = b := by
    simpa only [coords,number_cons] using numCoordinates
  have slotsHi : ys.length ≤ 11 := by
    by_contra! above
    have right := minimum_le fits (last_repeated ys repeatPower)
    simp only [List.length_append,List.length_singleton,totalNumber] at right
    have minTail := (minimum_mono_length (p:=7) (by decide)) (show 13≤ys.length+1 by omega)
    have minThree := Nat.pow_le_pow_right (by decide : 0<3) vLo
    have huge : 10^21 ≤ 3^8*minimum 7 13 := by decide +kernel
    have final : 3^8*minimum 7 13 ≤ b*q^e := by
      simpa only [← Nat.mul_assoc,num] using Nat.mul_le_mul minThree (minTail.trans right)
    exact bound.not_ge (huge.trans final)
  have isCoordinates : PrimeCoordinates (primeCoordinates b) :=
    ⟨fun _ mem => (primeCoordinates_prime_pos mem).1, primeCoordinates_pairwise b⟩
  have sumB : divisorSum (primeCoordinates b) = sigma 1 b := by
    rw [divisorSum_eq isCoordinates,numCoordinates,sigma_one_apply]
  rw [coords,divisorSum,List.map_cons,List.prod_cons] at sumB
  change powerSum 3 (b.factorization 3)*divisorSum ys = _ at sumB
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdNoFiveCertificateTerminal.powerSum q e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _),sigma_one_apply_prime_pow prime,
      samePowerSum,powerSum_eq_sum]
  have partNat : sigma 1 b = (∑ d ∈ b.properDivisors,d)+b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have part := congrArg (fun x : ℕ => (x:ℤ)) partNat
  push_cast at part
  have candidate : Candidate b (sigma 1 b) q e := by
    refine ⟨?_,?_,?_,bound,?_,?_⟩
    · omega
    · exact_mod_cast (show (sigma 1 b : ℤ) < 2*(b:ℤ) by linarith)
    · convert primeEq using 2 <;> congr 1 <;> linarith
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdNoFiveCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdNoFiveCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdNoFiveCertificateArithmetic

namespace OddWeirdNoFiveCertificateArithmetic
open OddWeirdNoFiveCertificateCoordinates
private def readPositive : ℕ → ℕ → ℕ × ℕ
  | 0, code => (1, code)
  | fuel+1, code =>
      if code % 2 = 0 then (1, code / 2)
      else
        let result := readPositive fuel (code / 2)
        (2 * result.1 + result.2 % 2, result.2 / 2)

/-- Prefix decoding is untrusted data preparation: the existing logical
certificate checker verifies the resulting tree independently. -/
private def decodeAux : ℕ → ℕ → Certificate × ℕ
  | 0, code => (.done, code)
  | fuel+1, code =>
      if code % 2 = 0 then (.done, code / 2)
      else if code / 2 % 2 = 0 then
        let left := decodeAux fuel (code / 4)
        let right := decodeAux fuel left.2
        (.prime left.1 right.1, right.2)
      else if code / 4 % 2 = 0 then
        let left := decodeAux fuel (code / 8)
        let right := decodeAux fuel left.2
        (.exponent left.1 right.1, right.2)
      else if code / 8 % 2 = 0 then
        let bound := readPositive fuel (code / 16)
        let rest := decodeAux fuel bound.2
        (.jump bound.1 rest.1, rest.2)
      else if code / 16 % 2 = 0 then (.automatic, code / 32)
      else
        let index := readPositive fuel (code / 32)
        (.solved (index.1 - 1), index.2)

private def decode (fuel code : ℕ) : Certificate × ℕ :=
  decodeAux fuel code

private def dictionary : Array (Array (ℕ × ℕ)) := #[
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0x555555,3), (0xc60,2), (0x630,2), (0xaaaaaa,3), (0x1863,2), (0x618c,2), (0x618,2), (0x8630,2)],
  #[(0x6183,2), (0x1860,2), (0x1bd5,2), (0x3060,2), (0xc618,2), (0x3180,2), (0x5555555555,5), (0xc183,2), (0xaaaaaaaaaa,5), (0xc18c,2), (0x30c,2), (0xc306,2), (0xdea,2), (0xc603,2), (0x18c,2), (0xc31,2)],
  #[(0x55555555555555555555555555555555,16), (0xc063,2), (0xfdd8,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0xfbb0,2), (0xf55555,3), (0xf555,2), (0xc186,2), (0x618c3,3), (0x55555555555555,7), (0x7aaaaa,3), (0x3183,2), (0x618c30,3), (0x18630c,3), (0x60c,2), (0x7aaa,2)],
  #[(0xaaaaaaaaaaaaaa,7), (0xbd5555,3), (0xc3,2), (0x30c618,3), (0x63018,3), (0x6f55,2), (0x6f5555,3), (0xc0c3,2), (0x180c,2), (0xaaab,2), (0xf760,2), (0x183,2), (0xbd55,2), (0xc181,2), (0x7eec,2), (0x3063,2)],
  #[(0xdeaaaa,3), (0xc060,2), (0xd555,2), (0x60c18,3), (0x61830,3), (0xc3186,3), (0x3f76,2), (0x186,2), (0x3186,2), (0xf3de,2), (0xc18c0630,4), (0xc60c,2), (0x6180,2), (0xaaac,2), (0xc18c063,4), (0x1860c603,4)],
  #[(0x180,2), (0xaaaaaaaaaaaa,6), (0x7dd8,2), (0xd55555,3), (0x18630,3), (0x618318,3), (0xf5555555,4), (0x79ef,2), (0xc030,2), (0xc79e,2), (0x19ea,2), (0xc318,2), (0xf763,2), (0x555555555555555555555555,12), (0xfeec,2), (0xfbb3,2)],
  #[(0x8dea,2), (0x306,2), (0xc6031,3), (0x7f76,2), (0xaaaaaaaaab,5), (0xf767,2), (0xf55555555555,6), (0xcf1e,2), (0xaaaaaaaaaaaaaaaaab,9), (0xc300,2), (0xbeec,2), (0xbf76,2), (0xbd555555,4), (0xfbb1,2), (0xdd9e,2), (0xaaaaab,3)],
  #[(0xe7bc,2), (0x60c306,3), (0xdd80,2), (0xf78f,2), (0x7aaaaaaa,4), (0xc60c18,3), (0xdeaa,2), (0x7bd5,2), (0x37aa,2), (0x1fbb,2), (0x7aaaaaaaaaaa,6), (0x7bcf,2), (0xc603183,4), (0xc183180,4), (0xeec0,2), (0x33d5,2)],
  #[(0x79e3,2), (0xc60318630,5), (0x1bd55555,4), (0x7aaaaaaaaa,5), (0xc60c186,4), (0x3030,2), (0xc0c,2), (0x30c618c30,5), (0x3d55,2), (0xc1831830,4), (0x60c3060,4), (0xdd83,2), (0x618c03,3), (0xeecf,2), (0xc18630,3), (0xfdd9,2)],
  #[(0xc60c3,3), (0xc180,2), (0x18630c18,4), (0x318060,3), (0xeede,2), (0x3d5555,3), (0x3de3,2), (0x3fbb,2), (0xc6031863,4), (0x1bd555,3), (0x18600c,3), (0x1bd,2), (0x6183063,4), (0x78f7,2), (0xf555555555,5), (0xeaaaaa,3)],
  #[(0x18306183,4), (0xc183180c,4), (0x6f555555,4), (0x618c30630,5), (0x3eec,2), (0x60,2), (0x3063018c,4), (0xc030c,3), (0x618030,3), (0x6f55555555,5), (0xc18c0630c6,5), (0xc6018,3), (0x9fbb,2), (0xc1818630,4), (0x6f5,2), (0xc6030,3)],
  #[(0xf76f,2), (0x30c6183180,5), (0xc318630,4), (0xc183180c618,6), (0x183060,3), (0xeaaa,2), (0x55555555555555555555555555,13), (0xc0,2), (0x63018c318,5), (0x7aab,2), (0xdeab,2), (0x618c3186,4), (0xde3c,2), (0xeec7,2), (0xddbc,2), (0xfbb7,2)],
  #[(0xbd55555555,5), (0x6183063018c,6), (0xe78f,2), (0x618c3063,4), (0x6018630,4), (0xdeaaaaaa,4), (0x31806018630c18,7), (0x860c,2), (0x618303,3), (0xdeaaaaaaaa,5), (0x30c61,3), (0xc31860c603,6), (0x37aaaa,3), (0xf1ef,2), (0xc31860c60,5), (0x18306,3)],
  #[(0xc60300618c3,6), (0x60c183183,5), (0xc60c1860,4), (0x9f76,2), (0xf79e,2), (0xc0c318630c,5), (0xc060c1831830,6), (0x63018c183,5), (0x78f0,2), (0x1830c183180c,6), (0xc018630c,4), (0xc60180618c30630,8), (0xbd56,2), (0x6183180,4), (0x180618c3063,6), (0xc18c1863,4)],
  #[(0xdd8f,2), (0xc030c6183180,7), (0x1860c603183,6), (0x60c3,2), (0x555555555555555556,9), (0xc7bc,2), (0x1f76,2), (0x3c78,2), (0xf556,2), (0xf555555555555555,8), (0xc01860c603,5), (0xaaaaaaaaaaab,6), (0x6018630c18c,6), (0x37aaaaaa,4), (0x6f5556,3), (0x619e,2)],
  #[(0x60c3060c60318630,8), (0x79ea,2), (0x181,2), (0xdf76,2), (0xc1830630,4), (0x5f76,2), (0x7aac,2), (0x1860c0,3), (0xc60300,3), (0x7aaaaaaaaaaaaaaa,8), (0x603,2), (0x3de7,2), (0xf1e1,2), (0x6183180c60c186,7), (0x619ea,3), (0x618c0300c31860c603,9)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 122762871 229582464 17 2
private def z0 : Certificate := (decode 4096 (inflate 122 0x3d06306abbdcfb3410bc8fdea3c799d41b78f158e744dbd18b434645bcc07943d4903a06e1cd03a3f6c5c47e529278078f0f6c17787878f175415716b7846e511284176f23c78183761e8c2ea8d8061b3eae3c0f4615c8fb7762937b03fad475c679e1e6c785adcfad9e16e54f6e1e499a6eeb3e20bba4378f0f3b55e548f67b0db5afebc3d2b5df36)).1
private def s1 : State := .scan 1350391581 2544538976 19 2
private def z1 : Certificate := (decode 4096 (inflate 98 0x1e2808a5639d13efd42672f91ab8cef73307b3a83de603ca1ea481ed9043dcf9e30fe45d1580fdf5cc781889420c07e76dc300c367c08c13e37878f75992958debb01860ceaa5e549bdf157f986e9ec41e2bedebb96b48306f2bbcc336f2bbcc336f3d4b83e76dc1ea5707aec3d25)).1
private def s2 : State := .scan 14854307391 28009060608 17 2
private def z2 : Certificate := (decode 4096 (inflate 132 0x305063307635418d073180237fa01fc9070e83cdf4a30c0862354c99800c28140302360ca3c1a0e0cd3062f80096c9a412090480ac707faecf1ece8f434b218344a05203c2fd76187ba0f7980f287a920740b9d7b5d40579e14b89c346f187063dde1eec5262502384f8c6cf3c3cd9f083b5b5c60c7a9647cede1154c9bf5e3d4f1bf430dd5647b73cdaa68b6a79e6d52e690f753)).1
private def s3 : State := .power 11160261 19131872 11 4 2
private def z3 : Certificate := (decode 4096 (inflate 105 0x1e7baf5babd73a321806c11dadae30db5d1ebb060dd56876ecf0aebb58af06ee0c7a050df6e998c32ef2b83d772f579de2107c647a26c603c060af90fec3e4ea9c8964515e96aaa061b6410ae03afb0e0fad6f591075c0f1eeb32a55adfc07973aa993b0f8bc7603d779591ebb0cbbcf4aef3654f6bb)).1
private def s4 : State := .power 11160261 19131872 13 3 2
private def z4 : Certificate := (decode 4096 (inflate 94 0x301076f537e6f060cf1a78d3faf5b6d52b1ed867a62d951fb953f80def75dcbd9f07d6b1b3c789f1bc3c7bacdbc6fbe9f81a4c5617aec79f155a9edcf63dbbced264f0c7840ffdd8206f0c7af27e06931585ebb0f6599f002bb3d763cf8aad4f6e7b3e348f76f3b5d4ab)).1
private def s5 : State := .power 11160261 19131872 13 1 2
private def z5 : Certificate := (decode 4096 (inflate 121 0xf971d1267c95783f7d8061b0e19835e5186e8ff3d5c7aef8b286bfbcb98f5d56f6bef8317857f4c787bbb2bfa63c3ddd95fd319b1d1f0049bb9867f5eb65debd6cbbd7ad86796cf6b3a1278f1731ee7d8b65479e293252c5ab9a1ebdc20c55f63a3e5eaee9bc18cf53457dbc7a56f9af65551e36ae553457d9f772c691eeb775b757e5e76bb5d4ab)).1
private def s6 : State := .scan 11160261 19131872 17 3
private def z6 : Certificate := (decode 4096 (inflate 17 0x7b6f3796ebd5eaf4de7b3d9e9bcf67b3d9eabd)).1
private def s7 : State := .scan 859340097 1635775056 23 2
private def z7 : Certificate := (decode 4096 (inflate 127 0x3fc3f48681a651183033918391abc2f5c3c7b3a3d0d2c84191284480ae0bb6bbc3c3c78b8dbc0fab80d8149cea0d8f5182be2c63c31eb8ac87ca7f107cae016af396b387af77781172f23cb9f9eaf022bbbd770631cbd767d6dd65e0619895cdebb3c52478f3a9976d573cb33ee8f59d5fda6eeb3bd4ae4f5d8cd8e8f2a95c9ebb0f33784552caf5d8f54f3d4cf6c)).1
private def s8 : State := .power 78121827 136314588 11 3 2
private def z8 : Certificate := (decode 4096 (inflate 126 0x2e38ee8371c460d8207055907f7c630678bfd30595ac792b8343239035c518f0de8fa0e54b33eb6fcb0c0f5bcaf6ecea0e5eab0bf80f7745e5718d0731ca985638af4b55dec1da182fd6db03fb2a81b59fadb6f1e01f4e975fe52659f55c3dd8a4dde04709f4af212a577ccc0c68fa0e54affae599f9d85ad6a41895cbd5617b76599f002c5a87a9b6ac21cebb)).1
private def s9 : State := .power 78121827 136314588 13 2 2
private def z9 : Certificate := (decode 4096 (inflate 130 0xebc78436fe5ed2498b07b5bc3f4f558e5455817b2a3223378660d79460f59dea5727aec1aece98dd3db963f820061ca1eeb23c1e751ef6461d72cf2f74d70f0675532761806a95d1ebb0f40587be786b62803bd2bd1f6e1e0f3a8306044a2c7c3f3b5de1eec524f6deb210eb8c68e2d8fadbacaa9b36547e20e9bf465fcc96d5e3c5d4ab63b757ae75e95d1ebb0f4950ebb)).1
private def s10 : State := .scan 78121827 136314588 17 3
private def z10 : Certificate := (decode 4096 (inflate 47 0x79e2bc79b54bda43faf5b6edca2aeae7b379d9ea5b6f4716c7d6caf784552f691eeb77def9eab75d9e95ae75ea6db6d5378cdacf5)).1
private def s11 : State := .scan 78121827 136314588 11 3
private def z11 : Certificate := (decode 4096 (inflate 191 0x1ff88cecffc7bb63165c79cd03af0f0f363a3cf03db803e5505573bdba8c187a1aeee8a00e9d8a633d608572be36ae3c03a787ae0b9878f5056148b212f5703dba9b679e1e6c743a7a06c0911bcf1491ee7d9af7330c5de1e3db1e16d57b99ac32631b1e7858e6cbd59778439d765f5c595de18604ba8791c4e323d136351f0c06fd00e5d8530a050c00a086243d0004b26403f921a0c0383614c2ea85c16472391aad807f6ea6d8709adfb5eb655e55c3d252f5aacef173cc4b16a0c30cf4b8a933eee70af8f1eeaa60d95663d41ef5572f579dcced5)).1
private def s12 : State := .scan 6015380679 11479123200 23 2
private def z12 : Certificate := (decode 4096 (inflate 150 0x2e030a05011d83eb6b0306046e3da5a0c64310695c3ab0186f4c20b235682dfadbb3bc0f0f171ef1ee80ed4ee3d133049f0d85894a640715faec3c0cd93003067a8ae68c3c1e751e0c00c19ea2b9a360186cfab8f03d185723f7c63a20c18d1281286dabcc030d9f57811590f943dd64783cab1580fbd4364254b13eb65c7bc7bcc4ac2f5d87b2ccf8015d9ebbb0bd4ae4f5d8f3e2ab53db8792669bba2f2fb3cbd66c79e19d7b6c)).1
private def s13 : State := .power 546852789 956593600 11 2 2
private def z13 : Certificate := (decode 4096 (inflate 170 0x1f96d6b1a4a5713dfa971330f018324868626c5fb5426b7ed7ace830c19e15ae8b2b2a1aa919e8f401f00ae97c5f94c253bb75a8c415f1631e183ab479540d898fb84466f7455a0f603c78a0e39397bdb8f75918689d7bd47e7602cf84158bcec3db6019ffa1e38311aa649640ac7f3b5c78acc001bd305691eb81e780622fb3ac0306f0382ac03fe00cb8d86cfab8f03d185b51a194418725c18f5e4300d825dbb98c3cb98f24a5737aec07076347202bda95cf2dc56acea24661ec09cebb)).1
private def s14 : State := .scan 7109086257 13392310400 17 2
private def z14 : Certificate := (decode 4096 (inflate 117 0x1079ea1bf41884c6e50009b80e0d0a9dcee146089dd4c60090df791f298c124120671fd7678d5542586f821749eeed0ffe878e0c0f6405e27df9e7e50f3c5c7671eb83a8f3a9c119b5f61c263606ab15ddebb1e5cfcf778417d7ced77878f759b78dfc07b61e21c79479b1d54aff35ef7247df19d7a5cd219d7aea5c1f5b6cf3d2e2a525)).1
private def s15 : State := .power 546852789 956593600 13 2 2
private def z15 : Certificate := (decode 4096 (inflate 134 0x3cf7586c0786086f315e4ff0419833145e5031785d54a3940586c07860dd8023631755457b4603425bd394bdbb2d4062bde2006931b2bec79e34ddcc14f3d66c583dadd07fafbc5e0d113045697139661b0b91318020f073181ac384cf48240a23faec7863066a295e33d415c52278526f601e14aa06b9a30f5c14be62bbea3c3ddd95fd3b981a4c6cafd6554baa952558f7ee4950ebb)).1
private def s16 : State := .power 546852789 956593600 17 1 2
private def z16 : Certificate := (decode 4096 (inflate 83 0x19e0c19e34f1a7f5eb6daa6f0c4ae5eaefae7554ba3eb65c2bd306fdf6ddee3c1833c45bbacef030cc4b16a78b9d54aee9eb9078d3d306cabe7bcd518309a9d2bec79e34ddd6797ba6cabc7baa969527d9ed6edb6ea35dabd6dbd728ab)).1
private def s17 : State := .power 3827969523 6698546684 11 2 2
private def z17 : Certificate := (decode 4096 (inflate 104 0x1e5ccaa65c69edb0f0ead1e39eb29d9519719460d69468fa0e0d128417ed418c74d8ac6f5d80297cc560f780975d8f38dd6fc4b25d0ae2c8d56057eb6d8c300c45f6758a2830dfb63c65c0c78184ced336813c648630f2ac86f733032f0fdae33fb14056fcf5cebc69e2923dcfaf6a47bbfc212ebb)).1
private def s18 : State := .scan 49763603799 93779653576 17 2
private def z18 : Certificate := (decode 4096 (inflate 117 0x11e88cde221888c4000c60044e274ba1c5e133888428191330614310730a050786187e8011d0c4d6412090159aafe76b8e3dc6eb7e25926901719eeeac8f5c1730f1e1e2e38f0c5039f82aced678ad8de7203d80f5c11b03558b1790dd65e2e785b367463063d4ae8f5d86d9f8871e37e2b4a91857a5cd219d7a5c1f3b5cebd752e2a525)).1
private def s19 : State := .scan 3827969523 6698546684 17 3
private def z19 : Certificate := (decode 4096 (inflate 59 0x1d7860dd19edcff3dadd54de9f81b325717aef3aaa6cd950cf541e34fb94559e0c17674d951fb953b757ae755b1edcfb3dac57ab75d9ecf4ad7799d7abd2cbbcacf5)).1
private def s20 : State := .scan 3827969523 6698546684 11 3
private def z20 : Certificate := (decode 4096 (inflate 174 0x17e3c89f7ea133b080fef1783444c115a5c4cc33182480bcefdea1a519a184da045ad6065c6c367d5c780f8b1598f9418443956081bc244cf3c3cd8e874f3dec803ae3787ae061ca9cb65479e1e7422b0bd7796dd19edc3c9334f299da6bc5d4ac7bc2d5c3d6db7b3b3c2c1ed6e9e94668613681266dae141c1e80acfabc5067a56f4c18f755ca987be83cf50d562bb66bcf06f2f2d61896ea18331811aa7c78efca9727d6cb8dbc3d75537eb07f733d763cbb97749ae33af5d4b780ab07ad97f9dcced5)).1
private def s21 : State := .scan 26795786661 46892218272 13 3
private def z21 : Certificate := (decode 4096 (inflate 88 0x3a31e0f8b50cdaccf5de6cb7422b079dae7466c9811163656045753ef50d09a0317603c8917748197795a4a875d86d9e1bacf36005637aec3d7b2aa8ddcc6183795de6a4bd4b9a49315d76b36f0fdbced752c579123657dbeef3b3d4b6cf3d2b5de55)).1
private def s22 : State := .scan 187570506627 328247919388 11 3
private def z22 : Certificate := (decode 4096 (inflate 101 0x3cb983238dd9d1bcbd6aad42d976e1eb8519119bdd15683ae59c61363157ecef52b93d767973aa99f0838e51e717d715c9ebbcd96e84560f3b5dfdde96a8036c82276bec678437049bdea1a24c3ca5dd87949cb75b2ef0c5e1b3655fb79daea5ba1a38aee9bdd7a78b6bdb61355ebb1eb3c)).1
private def s23 : State := .power 1594323 2391484 7 5 3
private def z23 : Certificate := (decode 4096 (inflate 180 0x1b3c78f538e506e868e2a9ee76bb95b00c683f315a8fdf4ae0d1284306481895cbd56176ea0507b953e2c7a56952ad1e767badd78f1464300d25335b5c36068bdcc2867a9c37f017b9d8f6c61babfcc7a5baf678587e99d3dfc464952ebbcb47a0ecf81242bd11eae6e2c5763e34f018c7689d6ee60a7a16ac5eb65c189fc4b25d0a9ea0e8830604863d119b860cf0b82c8d76dff003364c17542d5653ae79f000c88356045663e506110e558206f0c7bbc3dd8a4c0dc12219f94f7422c5a831786cbdccd4985ae360ab)).1
private def s24 : State := .power 1594323 2391484 11 2 3
private def z24 : Certificate := (decode 4096 (inflate 12 0xbbcf67b3d379ecf67aaf5daeb)).1
private def s25 : State := .scan 1594323 2391484 7 4
private def z25 : Certificate := (decode 4096 (inflate 89 0x3b7e37dd6577c2fdb87b5e3fc9efe77345fc3759b79bcac7badd6eab1ebb5d4dea687dd66f75bfcee603db05de1eec4cc0d0efbc560d0695cee1460adfea231901c1a700c0350cc1e38d0051f2982482405632bf9dc7f3daec1eed3b9ddc7e83ebbcca95)).1
private def s26 : State := .scan 1594323 2391484 7 4
private def z26 : Certificate := (decode 4096 (inflate 1 0x1f)).1
private def s27 : State := .scan 2086968807 4132484352 191 2
private def z27 : Certificate := (decode 4096 (inflate 98 0x1bd548cf47a1a590c1b412a81c8d8b6319b0363f48681a65118303221618e40e46ab72e3dde03606c7e90d034ca2306067230723558023555834fe1d41a280322c69348101e3856d29715ed0f6ba83856d29715ed0f611e40c0620d3f875063905fc77c3d0b5581a1237558f61104)).1
private def s28 : State := .scan 2086968807 4132484352 149 2
private def z28 : Certificate := (decode 4096 (inflate 125 0x18964ba153d41d1060c090c7a233788862231000318011389b1a4d20903d0febb0c4a34b2183682340c9a49c1945f921a8909b080cf52391af11f5c61f434b2183682340c9a49c1945f921a1d7fdb481107f5dd0f1c188d532274806418613d437e831098dca001c582c8d5803c7b8eb7069fc3a8345006458d0789c6e1c18b123cab04901d57ebb0f3c0fb16)).1
private def s29 : State := .scan 2086968807 4132484352 113 2
private def z29 : Certificate := (decode 4096 (inflate 142 0xf0fed00060c0a0c400c008d8320ddda5cd32345836d0011d01f3c0d4783644c0308f4fe5000a58034b3d400300d3288cde0e0c8531a0e0c0180c0127c36178b0591c8e472391b54bf3a1e00e340c89861812ea1e47138c8f44d8d47c301bf40397614c28143002821890f40012c0f462472391aad2cff3b1e2271b87062f9069680e340c89861812ea1e47138c8f44d8d47c301a5f0591c8d5eb37eb6d839e)).1
private def s30 : State := .scan 35478469719 70481816448 283 2
private def z30 : Certificate := (decode 4096 (inflate 109 0x14c89d201906184f50dfa0c472a3055ea3e7528d2c860da08d0300d25ae9b43f7e83b020e188dd0cc1370187a07680300322c683c4e370e0c3d6ba60b080fef178344745e4004e3918af7aaa0ac00672315ef82ac019133049f0c379845c072e1819e30ac0350cc0cf8b202271bba2ac01719296060181bd35eb5d)).1
private def s31 : State := .scan 35478469719 70481816448 211 2
private def z31 : Certificate := (decode 4096 (inflate 138 0x1e00c2b1ab5015babe754b89986d8566ad7a15c88e40de4bfb945697139b409327f5dcc8071e85723f2ab613fcec18889822b4b181be525702d780d2e830c27a86fd4e0c753823e8febb0031a0f138dc38316247d75547f5d8024306d04681934e4c155c939144e900c830c27a86fd4e0dfb63c27efd2e854f50744183024201b04620aaf71c88612e854f5074418302420198d74ee1f7737cab04)).1
private def s32 : State := .scan 2332494549 4591649280 131 2
private def z32 : Certificate := (decode 4096 (inflate 81 0x11e857c311e41eb82e61e3c7340ebc7ba076b05580c03117d9b7a60ab3c65ab23c3db05dffb82ac3094e061be5256079e1e3c20f3c2f77794a00c127837277980f2e790283830c6d8561e602a680f7d3701423059d54c759b587b16)).1
private def s33 : State := .scan 2332494549 4591649280 103 2
private def z33 : Certificate := (decode 4096 (inflate 113 0x1b3ac73a27df0f4c20ab84fef9e2e36f03eae03605273a83fa437f3055827dba8141eceb1ce89c67055d2b18edae3b38f5c1d4780f01e3de11e20c37a8c15e963d06e3d92e896d8b48f77319e2e3b38f5c1d4780f01e3de11e018f5ae95c47240c45f6758e75ff6cf0af3000d7ce0c566de4cea0f7980f287a920798c10b356)).1
private def s34 : State := .scan 2332494549 4591649280 83 2
private def z34 : Certificate := (decode 4096 (inflate 118 0x257d0d2c8419828215c835e3c4afa1a590c1b411a064d24e0ca2806d904901600f24c975bf12c970f653043b2fd76074f3cfca1e1e06257d0d2c860da0cac0a40aaaf000c7dbda52e2bdac4480b4cf77319e17b3c0780e9e79f943d0695f401f009018f2e03dc7b3a3af3d48d956318b8dbc0fab80d8149cea0fe90d0303cab20523f9db25)).1
private def s35 : State := .scan 2332494549 4591649280 71 2
private def z35 : Certificate := (decode 4096 (inflate 122 0x1f06834ae770a3056ff5118c80e0d380601a8660f1c6aa0c08ac528345994468ffa01c18614430182b119030dea30591c8e46cc0fec01945f921a8909b0d8613418cc1d8d506341cc6008dfe807f241c3a0f37d28c3021801caa472391ab5d7227841c311b0365604823faee5b3b8f44cc127c36143121a24cc0d0efbc560d0695cbe47235618f1f26)).1
private def s36 : State := .scan 44317396431 87470918784 109 2
private def z36 : Certificate := (decode 4096 (inflate 97 0x6030627f12c9742a7a83a20c181218f7de810591ab8eef7d43034dc6eb4740f2355b264513cc787e90dfcc15c563007c34f55830dea3057a58c600c89e63c2cfae9822798f0f160b69cc002b0c6894a502808a5601837a8ac0198c01b560458873006f6f85472720c03d347b5d)).1
private def s37 : State := .power 122762871 229582464 19 2 2
private def z37 : Certificate := (decode 4096 (inflate 123 0xd9fe7ab8f5c28079b1d3ec9914baf0ae63cea4f263365c01ba0f496085dbc8f3f881e380c3000c8e26b50382bcd7edd43a018d0789c6e1c18be41a5a038d0322618604ba86c15eeda405614d79e145006458d0789c6e1c18be41a5a038d0322618604bb5d20901e43f948af6a771e899824f86c286243449981a1df718a3e5304903a0febb1ed58bb79)).1
private def s38 : State := .scan 2823546033 5509979136 61 2
private def z38 : Certificate := (decode 4096 (inflate 114 0x7830a57c2390182aeed61ecea0f7980f287a9207b6410f73ebd9e5c03ce681d787879b1ed04bb2a30630ff506062ea982bd9f6ebd9e5c03ce681d79e95cefd060c967758de96cc92937b00f08f03d77ca4ac67dea30f157fda01e6c7a8aac273a184ced26f8b158c1b261b561061b8752de0063448ad7b3dd091e6f3d379ed66)).1
private def s39 : State := .scan 2823546033 5509979136 43 2
private def z39 : Certificate := (decode 4096 (inflate 140 0x78486fbc8f9201811706418c1a80c4d18738aa76800306050620060046c1906eed2e6991a2c1b68008e80f9e06a3cbe0b2391c8e46ae38bfcec78838623743304dc071e85442354c307be3123708fee5da9dc7a266093e1b0a1890d126606877dc6281755460b235730e45158a5639d13efd42672f91ab8cef7330f22bd2d55421a3781c155a07b2a3cf196ac8f0f6c1778f5c0780f55a085f6faecfb00)).1
private def s40 : State := .power 122762871 229582464 23 2 2
private def z40 : Certificate := (decode 4096 (inflate 150 0x1e6c740306c0ab14c8ae20cd11db2e03a74baff022b3defdddba99e60c6910c3bb7533cc15aafb9452d3fd7ac10c33e184a334309b408c01861c46390b584b254b0318303d015833ccf055774cf113ba98c01210644a086847db5c7a1ffd0f1c181ec80bc4fca767fe068e4620accb18f3fb4e84e0a08bdafb3cc63cf1670f56855d7180de5bd1879d4787aa556459d7186cfab830036c2b5ecf060929bc786143c0560c6f495c9ebb)).1
private def s41 : State := .scan 3560123259 6887473920 43 2
private def z41 : Certificate := (decode 4096 (inflate 99 0x56cc3b5568bdba8c7ba1a65d7063d608a5afb7af601e11e32d5982ac2d603e54c4ae27dea1d3cf08a46b050264efd1e0f1edc1e01ebd2b09f8b3dd64783ca4678d13eac31b105677aec3c7bacc94dd6d47e599e3d84180c36055565e2e7989587973ca962923ddab3cf6d67bab5dfa9)).1
private def s42 : State := .scan 103243574511 199966326144 37 2
private def z42 : Certificate := (decode 4096 (inflate 111 0x1d028ce375bf12c0f40646f6b1c303caa6858e9fa0dc01a4b042eb7d7600884a9736b3c00e9d8a633d6085b2faef0e06ab159ceee61b3eae3ca3c246f305633ee51b94060c2eab228eb9670f5eeef082b11ddd3783cf6d85603e372d670f558aeef5dc3a4e0c8e42d5ff31e5cc7b9f58b81833c5e5dcb07a58ba99f16)).1
private def s43 : State := .power 122762871 229582464 29 1 2
private def z43 : Certificate := (decode 4096 (inflate 126 0x1e78a4860074e03472a2da914a3353fcdca4cd3e0c432883781b02450c03608c12b97ac0c17661b557b162db0dea5b61c1a700c0350cc1e38d54181158a5068b3288d1ff403830c288603056294608ad2c010d89b022e009a0620d850644e9603a8032ab6682482412090159c8ff5d8787980f287a920740dc39a074787acd042f23f1b32ebece81055cdacdf39)).1
private def s44 : State := .scan 3805649001 7346638848 41 2
private def z44 : Certificate := (decode 4096 (inflate 117 0x1b260baa16ec91524f769884e0df292eeb03157fda01e7e51eca5d324184cf8ae4913c29278b4fbea2e4c7b8d86cfab8f00e9ea8be24430e447216f07eb6eb23c1e3c50c37b230f607879b1d0e9ea4e78b57901c3983313b5b51f9667ca95df378dc0f2e785aeea50763654de1e3db1e02ad71b3f3b6f01c71561e3db7a9b57c41587b08)).1
private def s45 : State := .power 122762871 229582464 31 2 2
private def z45 : Certificate := (decode 4096 (inflate 128 0x1c643121030f6105601d7d872da3d8a63022c17d7678ead1c1863a9c08f53ea24cd860f8b1588f7e868626c5fb5418c606929821b992b00cf4b7b207b4dd9c600ea7e401c9229698860da58f40c3e291acf15ccf940f5ecf060064fc3d5155b4e751b94446ccb1b6f081e3db80c2cc649f43a4e0c8e42d5ff330182b637b79e2923dcfcdc31cc563053cf75533cf564)).1
private def s46 : State := .power 122762871 229582464 37 1 2
private def z46 : Certificate := (decode 4096 (inflate 92 0x1e3c18707a02fea5e383d0156b7b931a3f313549238b3a115a3e838344a10609f378f1ae2ca3e005601e4254b7a952478f7b79ddba8cab878f39f577cc62bcab87a4a66afef2e63d843addd8963494e56d479e29325396fd1e78a4c94e5248e2c5dfb91e98e80ab)).1
private def s47 : State := .scan 122762871 229582464 41 3
private def z47 : Certificate := (decode 4096 (inflate 54 0x19e560c4ac19362b8bd763c3dd65ef0b62ce861ee1e1edbd39079bfdcf063a3cf742330f1bd4d019e95aea604d51f8847cbd813547e211f885e965df35)).1
private def s48 : State := .scan 122762871 229582464 17 3
private def z48 : Certificate := (decode 4096 (inflate 155 0x1e1e2e79cb45fadbde603ca1e7837818ff9495c47bf5e3dd26fd2a9c4fcee1fb1d190789d3e0e18908180030636d0c19101ce019430c6700d506042a332d01c1c01cf0300060188d72213580c30e2358c300e88309b8022111a58180107630021d410c504c1170041d8d5061d0a092090482412090191df243faa9baf736bf0d6fb63b7526f87f0f060c19e175bebb0669bb38c954155cefb93cfca1e78b8ece3d70751ef01b406dee6bf407d3f08)).1
private def s49 : State := .scan 25657440039 50890779520 211 2
private def z49 : Certificate := (decode 4096 (inflate 124 0xfc4b25d0a9ea0e8830604863d119bc443111880018d95aec80aea1af003bf5099d8407f78bc1a22608ad2e272cc30de310591b807edd4341a57d0d2c860da08d0326927065143d0b82c8d6edf6ea1a1313d6862354c89d201906184f50cf590203f12c9742a7a83875ff6c560c01a65118303221618e42e0aac030023600c8b1a25022c18002879c83cdf20)).1
private def s50 : State := .scan 31059006363 61068935424 79 2
private def z50 : Certificate := (decode 4096 (inflate 97 0x361d3e878e0c46a9913a40320c309ea180c3d94c80beafc6863d9d1e8696420c89422405a17ef50e8c3049e9ddbad40e0aae23d95190af869eab7a82ac83fbe31c7bb38c99447936860e3ddfe73047741b80f406d03b9d00faf0618cc6045683e12ac600c0c76ac063d364d04)).1
private def s51 : State := .power 1350391581 2544538976 23 1 2
private def z51 : Certificate := (decode 4096 (inflate 127 0xdbc7b60a7878007a95d17240c56e4c5639c92420c31d4ce7978369863c038e5f151d0c1be2c76cb8022bd260d8230f0b1c1f09745600e5c33a9a05060c92a03df4dd718db2ea81c156146b9c6a986030a078e030c00323898398e5d93a441ab13d40302826093e7a41203037f1a78ed4ee3d133049f0d850c48689330343bef150644a5304901c43fbda1158debb)).1
private def s52 : State := .scan 39161355849 76336169280 59 2
private def z52 : Certificate := (decode 4096 (inflate 114 0x1873460a3e2c571bbba3b67780622f7d6349a08576bbb9860ca3d897b163a9f9daef1e01d3c3c304affd30595af0f0e18a3e0102374faaffb403cd8e8c03496045733dfbab478e7aca6f73301a519abfc58b9ac0c3c2937b00b9d3d5158d1ac32888d993c3c1e751e6c36ac08b00ca2fb55878ab8f5df082c72a6266079bcdf16)).1
private def s53 : State := .power 1350391581 2544538976 29 1 2
private def z53 : Certificate := (decode 4096 (inflate 110 0xef1d8602831dd06e03d0182bfa440cd37661a0f84410f73e0c4b75119030de60b7a361fbade982ce8df287c5235662b89ddd41dd83e2c8099b0c1f024018e38ab0f37bd25ed23c2437de47c900c08b8320c60d40600d2581480e68fdfa7b47b4a5c57b53b8f44cc1270659a405e57dfa2e0c92aa2bcc7a11591ebb)).1
private def s54 : State := .scan 41862139011 81425247232 47 2
private def z54 : Certificate := (decode 4096 (inflate 93 0x393c1a80ab38e3dc78acc7859fb62c23efc03a74b86f515586dee66aa450074efcbb24557fda01e6c7466ba5299927568e0c31d4e047a9f3053dd8a4dec0feb51cea4e0ca28de31bcfe5c1efc02b51060c689420ac3cfe5c1ef03564ba3939f39e73ec759b587b16)).1
private def s55 : State := .power 1350391581 2544538976 37 1 2
private def z55 : Certificate := (decode 4096 (inflate 128 0x79c9ef9c118cf208596faecf060dd802363175545992218432883781afea50c0360bc7128127bbbd2a55da0aaf37b7518074f0f5c12bce006c0aa82abd5edd4618c19e2ff4c1656b1ba79e6c0c0378070730af608719f7f2e1d401b3f2b0264c906110e558206f0c7a021a189b159debb0f1eeb32a56fce1d2792962923c79d4cb1096f536e72f581bcb6cf2b1ec6f64)).1
private def s56 : State := .scan 1350391581 2544538976 41 3
private def z56 : Certificate := (decode 4096 (inflate 126 0x7ae0ead1ef4ab49d9519119bc3306bca30320c630f405603063498c2ed755bc31ad8a46a4b0244d7e1510e5700b579cb59c3d7bbbc08b97901c3a4f252eda9812718baa7278a4cbd571af70f1ef3c2ce7d6e8384c6c0d562c5e40d2e1bce4067a56baa730e93832390b58518c12b84d0156d76ea620edea6b19ed254030db7424018c0d992b185daeddab1d3742)).1
private def s57 : State := .scan 1350391581 2544538976 19 3
private def z57 : Certificate := (decode 4096 (inflate 214 0x3c1e0c0dd00c75d11e451ed2d06333893410fedf7748418038d0322618604ba87916f48d92bf6ea1a0c603049f0d850c48689330343bef1583033330490298febba841c311ba19826e038f42a211aa6180c281e380c300060af6bb202db1e498e6041c311ba19826e038f42a211aa6180c281e380c30006f4620b2357a8e441792c10aeb77734df03f5edc1e2839c63306ae53d718114b4ff5eb0462db50283c3ffbd6137bc420d2d30a1e30ae47dcb5bc5560180d992b5e95687df3c29715ed4ee3d133049f0d850c4868933037fa170591aac40ff3b3c0c192eb7e2592e854f51f029015996fb5abe956876ea1dcf53)).1
private def s58 : State := .scan 341649069993 672217454592 79 2
private def z58 : Certificate := (decode 4096 (inflate 92 0x6347d1f08701fd7786e37598d56823f2bd61c0e9eab069f81acd042b84e4830886e3d92e896d9315e89c6f03a7884e1eb5d2d23ddcc30642be1a78844aba64cbc7a15f00600e390b82ae03f72a762b307ab441a1571061be2c58a199edf61ad4e6652f61b6ea704)).1
private def s59 : State := .scan 14854307391 28009060608 37 3
private def z59 : Certificate := (decode 4096 (inflate 85 0x63fb3c3fb4e84e0a08596faecf169fefe5756b3c7568e0c31d4e047a9f1e061ad63679236d73a7861c8ba2adefbec001a4c6063aa99fa92b0f1e2e780b78f1cd07e88b0f1752b1e29e78722390b5580eb9e53c18e5ead77c00b03d2c737dd26)).1
private def s60 : State := .scan 14854307391 28009060608 29 3
private def z60 : Certificate := (decode 4096 (inflate 153 0x7bb38f0cf6f13b757ae74181b2138aa3025f055db7fc01e0669bb30d07c22089ddfa0c192ceed2e25292c17d763cd97abf2cc9118376008dd98aea777507aa0198c090d32864a9611c67ca4bda40db3c0c3cd128f2878184d4b427dfa33a3d000e7e0aaf5bd950d4eeded18d1f47ca6085c27ef500c3ebecd8f01b416eb91461e6b4c18f495dcf940644f76006f7adc73a8861eccd1920c35ac6cf182266198958060397ab2cc5707aec3e55)).1
private def s61 : State := .scan 163397381301 308118798560 37 3
private def z61 : Certificate := (decode 4096 (inflate 85 0x149618303caa572bee5bb0f42d58cfb9443956085aac473a1852e27a93f490614bf6c840d263031d54c36af00b1138dca2250270c90c060ad8dedf1a31d08b07bba4868830e4b82458530d8154b0185d96f01560018d1f98960f67ba1181eb31)).1
private def s62 : State := .power 11160261 19131872 11 3 3
private def z62 : Certificate := (decode 4096 (inflate 129 0x746b85072f5eb757b70ab878f39f577cc7aeff39ec0eab0dcea9037a68bee50de62ce8c188647272d39d44e1bed55fc90d25405e16f515e1f5b6debd80dacb7774de192f5fd1a51992eeb277cab61f27c0c89c346f037448a23370c6a4b1060c68900c06f4e72b0261bb99725773b5df9d41ef301e50f3c1bc1e55415601fb706dbcae07b75195707d08bb6a3e954f6bb)).1
private def s63 : State := .scan 2466417681 4821231744 53 2
private def z63 : Certificate := (decode 4096 (inflate 120 0x874afa1a590c1b411a064d24e0ca2806d904901c03eee6606355dee7e42719b9015ca75f3c31d1e3ccea0dbc7b603c079d41eb81e2e3a040e0ad4b18f061dde952a810558dacde79700f39a075e1e1e6c782baa44f14f524f00f1e1ed82ef0f0f5d53055bce7533b4c42706f949775830946686136811980d7b3cb82e98e60e7d9ae7463d57b29)).1
private def s64 : State := .scan 41929100577 82228785856 71 2
private def z64 : Certificate := (decode 4096 (inflate 93 0x361ce3ff43c7063949e5548d56e97eb6d8d4eeded18d1f47ca60869cb87a15f0d3d56391882b62c678a57c018038e42e0aac03d7181fda7030c753822b648f15e3c3bb7533c15958f77fed0030a578ff2abfda006119030de30ac0055639036001a38ab0796dab29)).1
private def s65 : State := .power 145083393 267846208 17 2 2
private def z65 : Certificate := (decode 4096 (inflate 128 0xff316ca8f3c0c187b8e237a60ae53cea57c1c9cbe0ac4b1c1f35a683c5e25042e97d760c88002ab0963d45560cd2dd967428218abec74180f146140a023b07d6d6060c08dc7b4b418c8620d2b87560311b84fe647235833eb9546041c311ba19826e038f42a211aa6180c281e380c3000c8b7a47235923eb8c3e5d0f1c188d5322748064186f1891abd2f65a11585ebb)).1
private def s66 : State := .scan 2756584467 5356924160 53 2
private def z66 : Certificate := (decode 4096 (inflate 90 0x72df17fa60ab25bdccc3c783c22969884aa06d4913c2937b00f0a01022e6b07a9971b0d9f571e01d3d517c48836debc861e6c740c3d8d9e3c1f9dae3b387af7f181af28c7bace186f03de7f1cebd7542d5ae3678180d128423fcff1b787aee9efb1ec7ba9)).1
private def s67 : State := .scan 2756584467 5356924160 37 2
private def z67 : Certificate := (decode 4096 (inflate 148 0x1cdc0706854ee770a3044eea6300486fbc8f9201811706418c1a80c4d18738aa76800306031e612391c8d5edbc7b83e90d034ca230606723146140a023b079ecc6092035afd76074f3cfca1ef3dcc7ae0784a34b21836832b02902a9fced71c33c3f48681a65118303353205e578f6c1778f5c0780f1eecef03c3c5c7bc7ba0d8112902d2bd15e96abbd8382ab10fb00f3c0f6c7478f33a836f1ed80f01e3dd7b5d3065c3f00)).1
private def s68 : State := .scan 52375104873 102049405248 43 2
private def z68 : Certificate := (decode 4096 (inflate 137 0x36041c311ba19826e038f42a211aa6180c281e380c3000c8e260e63ba48e46de1fdbb8dd6fc4b25d0a60f0240705faec00319e1d32e300c46b04566bbb98cf3601e5c11d83fbe60ab15d7036cf3cb8079a683b7a0ab8b5cca5b9b811675878abfed00f08ccaa06af27dcbaa1e81ab89edd4c44f761eb238eca8f078f6e0f003598bf799df2ad85971b0d9f57ba2b062e1b83de16b0d715a6d02)).1
private def s69 : State := .scan 3336918039 6428308992 37 2
private def z69 : Certificate := (decode 4096 (inflate 98 0x1e114b4d5639eb05d9579d49975e39056148a937b00f08f03d77ca4bbac1e4430f7a6c3f5b7670f5ecf060b32c6dbc2078f6e19e324f86110e558206f07eb6eb23c1e7533ce1afef3f9707baf62cc192565e2e79896ed463679e1e6cf841da4863de5ce10660f379eabd759e57b6c)).1
private def s70 : State := .scan 76749114897 148118953024 31 2
private def z70 : Certificate := (decode 4096 (inflate 109 0x783077ea133b080fef1783444c115a5c4e5956824817d5e3c53e0fefa8bdb1ee01e3c0c71e83c5e250436cf9e133b4d563951558ceca874f524f00f0644a2c5653e5227bb9965604629f19d1e0f1edc1e17a6c48a57068647206d0c7bbc3dd8a4c0dc12283d2fdaed7b9980d1f47c00b75979d08b1597bce47b02)).1
private def s71 : State := .power 145083393 267846208 23 1 2
private def z71 : Certificate := (decode 4096 (inflate 135 0x3cf14993174f6b75e1e3d5a0030ded0ebb2a1a519a184da045ad61e2372888d99635f61c1f5adeb220e74c093f326f2fe4baf7c18c8e27191e89b1a8f86037e8078391b983f65772f5b3700f00d9e783041819c8c518502808ec1f5b5818302360f8057640a83faecf1a3da52e2bda9dc7a266093c7231235715eb8de07d5c06c0a4e7506c747879e3700f00d9e189b481695e3e9552ebb)).1
private def s72 : State := .power 145083393 267846208 29 1 2
private def z72 : Certificate := (decode 4096 (inflate 118 0xebd3783227bb0f46175461e0624e31cfad4fad970306787cdfaf2246c923d6626f1e7f2e1d40f46175461e1eeb3cd841aa491797be5ee6619d669a3d33495798061b3eaf836463dde1eec524f6de8c38244f141c1d8d25395b51e78a4ca95df53c5cc7aef8422ddd5be6cbd5bd33c3c76ae99d306786747e20b2e363c05861e56bb5d539)).1
private def s73 : State := .scan 145083393 267846208 31 3
private def z73 : Certificate := (decode 4096 (inflate 73 0xf0f1e2ffee1e4fc0d262b0bd761e1ebbcaa5767aec78309a9d2da9e1e498b17f33a3caa6798a3c0d1c55b9fc01e7bce5cfbececf0accf5dff95bc22a96ecf263033caa9ec4279ea6798a0dad774f3d9eb35)).1
private def s74 : State := .power 1886084109 3501132576 17 1 2
private def z74 : Certificate := (decode 4096 (inflate 177 0xf75e60186c3060dd5675910301f005957be59f78d8e14c600cc4ae73920023781cac08dd979decd81258115d47240c45f66c7982c43f72e96aa4b022b30e490618684c33181205077d6344a2c6088c640c37b273f98ac974d90063dce0e0aad07db9e3703052e2bda9dc7a266093e1b0a1890d1266060344abb20501fd772e8d5560d3f875068a00c8b1a0f136f46246ad4bd951e0ffda3079a6ecc341f08821ee7c300669bb261b02aad09b9d00fae0cb32023b0730f00b01884b06d863003796f6c8215d5ebb)).1
private def s75 : State := .scan 35835598071 70022651520 67 2
private def z75 : Certificate := (decode 4096 (inflate 122 0x70660688aeb7773078418c25381863a9c115b241843bdaad57ef9e01e3c3c5017533cc156ab9d452351284178bebb0cbbc78074f0f0c12bff4c1564b9d4ced3a9374fa937b00b9d073837ca4dd3ec3dd158cf6ea3079d479b00f2e063656045753dfa5a6143c0d86cfab8f00e86bd2c018619e19d79d407c23c67a56b9d7aea56b9d7aea58379bd66)).1
private def s76 : State := .power 1886084109 3501132576 19 1 2
private def z76 : Certificate := (decode 4096 (inflate 156 0x7878f4afe98f0f6c0d57781e55821749eee8bf07272dc1410b48f774871598dbccc6f0382ad83f7261f5f66c0f6c15dd223018c19e2ff4c1656b8f522653460a3e09e3cd4fc03318120f353fcdc58ad07877b5560c0f2aa0af9d80f28bf2435121361b0c26831983b1aa0c68398c011bfd00fe4838741e6fa5bfc2209209020cfebb0f73a27dfa84cec203fbc5e0c1833cc246b32fb7502867a9872f06306abbdcf84b7a61055987f7c7d801589ebb)).1
private def s77 : State := .power 1886084109 3501132576 23 1 2
private def z77 : Certificate := (decode 4096 (inflate 161 0x1e7378f254fbf00f22798f0b3e110438e5cf121c56636f3318af6ba5621d7e2803a76298cf58215cafbd47d1267c959518601893832390b584de5ec15ec58aede76b8e33c6eb7e258068e40646b34fb750d15e96a87b043c65c6e8061f5f674082b5b1ee01e7340e8c83c5e250436cf860c396d1ec4bd94ae64949bd80784788e54556339d0c35b141ec58bb79c2d2e2661e0180fcedb860186cf81180fced7033cf0f3a1181833c5e7c5560f2b0f5d4b36ac596ebb)).1
private def s78 : State := .power 1886084109 3501132576 29 1 2
private def z78 : Certificate := (decode 4096 (inflate 103 0x1d1f1c553783115e96abe4ea85c15fd22a403364c175590c7655e78e0f4055adedc3c3056e4a5ab57c6de7861f5f66c0e65a0f7b000f08f03d7049e0cde82abd5fe00dd64783cea3de30d09178e0f4056fccde18c74d8ac6f5de599e7879d4cbd6a0c4ae39394bdbb2ccf3dd4cc5248e2ce54ab)).1
private def s79 : State := .scan 1886084109 3501132576 31 3
private def z79 : Certificate := (decode 4096 (inflate 95 0xc1aef2a958190dfbf155603b2af0c0c68fcc4b96a78b82ecad75534f10dfbf25fb5c679e1e6cf842ef1b0a86ca95bf518bbc3d7b8432f293f03664ae2f5d8f0f75980ac6a40ccca3f108f952b3003c7a96daa67463c3dcf363aa95ae74f2ac7a679e19d7aeb3db6dad26)).1
private def s80 : State := .scan 24519093417 45533855360 31 3
private def z80 : Certificate := (decode 4096 (inflate 72 0xdb5c0eee8cc48b36a8e3567430f7654b0f3679e061405fd49ed96678624a5ab50dd727d6df96af002e5a87a6363cf0b7422c585ea5727aec0df6f4018f4baa959e4c60679553df6f4079bcb36db6dad26)).1
private def s81 : State := .scan 24519093417 45533855360 23 3
private def z81 : Certificate := (decode 4096 (inflate 129 0xf3679e5c0c17723dba9f11ce86eab0f72559e61e7b3a3d007ca608645faec7915e96aaa10d1bc0e0aad03ec265d7d9d020ab9b59e377329a37a60dc913c5ce8c88cdee8ab41d7078f141c1a25082fda8f06303664b0609aa7a30be7b985c2ecc2dd9baf7880f6106ff1704628f807916fbd41c1a5ba92cde47957036097794b98f0c140567cc7abc3dd664acbdec2dbe55)).1
private def s82 : State := .scan 318748214421 591959251552 23 3
private def z82 : Certificate := (decode 4096 (inflate 104 0xb8d9e788647154dc914466f2a56a3ee54b89e88ae077763b917455bdee54be62c0c176606e87b163eef578f65bef507068647216ac47dc98707a02b7e618c74d8ac6f5d81b212a72cea246785ab5c030a5f315ff301c1d8d952b2bd770693c9596eea0b7a9b2a5803061ee063d4b2ea561edad25)).1
private def s83 : State := .power 11160261 19131872 13 3 3
private def z83 : Certificate := (decode 4096 (inflate 125 0x1b87a0f6de065ce00595f3b7841e78dc0f2e78c2eaa4fd2aa79eebca31bc0d96619eea65fd23c5c71bc0e9eab069fc398f3082ab84f5cc5663c317bd4155e47ae30e9d8acc00281685dcebd5a09a5020afa916a29571064d608759f6cbd50737c10bfacaa4500706601be52769f552291a89458b10a8a0f6108306442a6830c185d54d19b6dab292ee91f4ab)).1
private def s84 : State := .scan 3604764303 6887473920 23 2
private def z84 : Certificate := (decode 4096 (inflate 109 0xf874bd5eb97f9d801916341e271b87062f9069680e340c89861812ea1e462f8290480acf1af1e377329a37a60dcc7dc3a80367cd1bd306e489e149bd807847ba9c08e47e76b878fb260baa30e8c7f081e3db83c2f4baa33c7840f1edc33c5ebc878f1cd97af8fad94181a4c9e1e498ce8f0f4e4187a58bbcab6c)).1
private def s85 : State := .power 189724437 344373696 19 2 2
private def z85 : Certificate := (decode 4096 (inflate 115 0xf3a83835e163528e2de16b4d80783003a76298cf58216cbebb3c7568e0c31d4e047a9f55c787b60cc516eeb3bd4b7532d1ed6e8f0669bb38c954155cef6ea31e01ecea03a4c1b04155cafdf6ee653460a3e087e3f3b5c370ea00ecef1755457b461e4fe1cc785b55ee667846431362b0bd763c3dd6602b1a9033328fc45b14ebb)).1
private def s86 : State := .power 189724437 344373696 23 1 2
private def z86 : Certificate := (decode 4096 (inflate 85 0x1cde980e2536478786061b04e4afbeceaa95fd3063dfb9262c0c18d1f41ca95ff5378787aef2a95d9ebb0f5ecaa615ea6e84561e18297cc577d79a1e3dd015df51e5ee00f3ca3c0c17656f4de2e7552d8fad971b1e72a7f00f5d4ccea2a9bd39)).1
private def s87 : State := .power 3225315429 5873484704 19 1 2
private def z87 : Certificate := (decode 4096 (inflate 163 0xf0f6c36c0626afb7746dea5db56b8d5248e2cdab083cef507b8f64ba2508821e72e78fed3a1382821de7c788861eccd1afb0f212a7eec0378e9b158debb1e18dbd1f98972d59d5533e04e75d8783121c566001586344a11e441c9079cd03af3b261b02aad09bd84b7c5fe982ac97654f524f00f1e1ed82e395590e75c8a49c191c85ac28c3cb98f24a5bb53c18d1f41ca95ff5cb33f3b0b5a9f5b6c6c860996eeb3bc5cebdcfac6a40ccca3c3cf780b0db6db6ac21cebb)).1
private def s88 : State := .power 3225315429 5873484704 23 1 2
private def z88 : Certificate := (decode 4096 (inflate 81 0x173ac031785d5486eac7b494c6c384c6c0d562bbbd775787306625757aec1e6747ee54f6e7bab5df362b0f21806c12ef28f1b81e73eb33eb6d8e8c8607ade57b76599e7ba998adaef1e3d4b3a4378f25ef1b2af5d67b6b3dd6f6f)).1
private def s89 : State := .power 11160261 19131872 17 3 3
private def z89 : Certificate := (decode 4096 (inflate 130 0x1ae36f00e12de9cbdee4c68fa3e10ab7730e1461989ca48181bce43d0b5e5951e18c74d8ac6f5dc1a4f2565df98d5a57f987abdcfb00c2bd2e0f9daeb97add1e781846e245737aee3c189b1aa486781bcfc078ddcca68de983724549e681b325717aec799d9cca95e3d6cb8232189b3addd41bb3a5efefa02b0f2f53eb6fca789b172d4186f7c55fe606bac6ebd98961ef39)).1
private def s90 : State := .power 11160261 19131872 17 1 3
private def z90 : Certificate := (decode 4096 (inflate 61 0x177cbf07e80619e9707d6db581aeb23b7518f755a1edcac1bae2a4cf3d2e0fadb6797348f5378f4df366fa7da6dd4f83cf4de7b3d578f756798f4de5baf53cb1753796f39)).1
private def s91 : State := .power 212044959 382637440 23 1 2
private def z91 : Certificate := (decode 4096 (inflate 77 0x11ebf97b481b6b23d77b9019ec4edd46b9d3caa78ce9bcb43eb65de5ad24bd62e31e3d4b3a4378f25ef1d80f5de5647aec32ef3d2bbcd882c3dd7aeb63b757ae755b1edd495534761572b83d77573d2bbcd572aa0f7b39)).1
private def s92 : State := .power 11160261 19131872 19 2 3
private def z92 : Certificate := (decode 4096 (inflate 113 0x367c69ea59d2061bcadf34bd8eaa58032246c9230c7a5627aec1f364030678d3ca7c5655231831ea5747aec7aef2b23d761ea68f5d67b6db5a4c80306e8cedd43569647d6db54b03d79e507aea5b548de64b6af1e6d52f6907a9ba1185d9cd2a9d37e9ec424f1a6f3db5d1ebbfdaa9a365a68f5d67b6db59eeb75bab5d4ab)).1
private def s93 : State := .scan 11160261 19131872 13 4
private def z93 : Certificate := (decode 4096 (inflate 137 0x7f6ebf9beea7f82dfe3fa11647ecf11bf4ae4f5dd5c795a552b7cd7bef60d5897ae31d1830eef49836082ab95edd43062d3fd3d415a522c3c38628f80408ac677745f0ffef584e75ad8a00ef4af47dcb5ac6ab16019459295a652f5bd455be63c0c322630041e0e6303586138e0642a2e18a20c03138830dea30591aacdcff3b07dd6476eaddec0f5d8bdc8fe1fc056af97cf34df352cbbcca55)).1
private def s94 : State := .scan 19764822231 39258601344 313 2
private def z94 : Certificate := (decode 4096 (inflate 120 0x1e964306d04681934938328bf2434aa0723584ee3d133049f0d850c4868933037fa31235600060188dd0cc13701c7a15108d5326d202b000c706d04681934938328a1e5548eb13d41d1060c090c7a23379540e0b1d01e28c281404760f3d5eed90761b0c38316298c08ac038d032694081ac21c18848de30ac0180c03312b54280b00f2b1eb5d)).1
private def s95 : State := .scan 19764822231 39258601344 257 2
private def z95 : Certificate := (decode 4096 (inflate 140 0x90c1b411a064d24e0ca2fc90d448480e5f0591ab52722181850c00c8b1a0f138dc38317c834b4071a0644c30c00f40e0b235ea3e7533b080fef1783444c115a5c4e5986c2e44c6036ad7640f43faee651183033918a30a05011d83eb6b0306046e3d8382c8dd43fb94b25d0a9ea0e8830604863d119bc443111880018c3daec80b24792060070eb080fef1783444c115a5c4e5986c2b053caa82c8dbf29)).1
private def s96 : State := .scan 24920862813 49073251680 79 2
private def z96 : Certificate := (decode 4096 (inflate 109 0x60a40320c309ea1bf41884c6e50009b80e0d0a9dcee146089dd4c60090dea472355851fe76ec3cd8738ffd0f1c18e5279552355ba5fadb61ee3d9d1d79ea46cab1dec3117d9d639d7fae9711f7e3c52be00c01c7217055601dee6140a03a5aa03aaa0ab1401824f4ebd2c06110030de07588be08b00c7a96ea704)).1
private def s97 : State := .scan 26639543007 52344801792 73 2
private def z97 : Certificate := (decode 4096 (inflate 115 0x1d02830364271546041c311ba19826e038f42b912a82c8d72dfc5862b1ce89f7ea133b080c31a29015c175f63a0f83c6a0b057bb62ba8e48f3b38c03117d9d607b088217dbebb3cf083184a742705043bcf9e28173a0c3184a70326d042e37d763c03a7af99c00d815505566963b0730af62c86fd060639f5600f328176bbe0104)).1
private def s98 : State := .scan 31795583589 62159452128 59 2
private def z98 : Certificate := (decode 4096 (inflate 111 0x1e34dc6eb4740f2355b264430dd3c645f0d3d560c378c5a063221ba787ae095f062b36f23defc0c9fe6e04cd9207b3a80e952a810558dac1947848de30dac7a0c7b7078078f0f14052e25292c17d7787ff40d6f46306c982ea85ab079d479b00f2e0a040d81481bce46061ee524f1952c0dd57fb43c0562ec633da4b02)).1
private def s99 : State := .power 859340097 1635775056 43 1 2
private def z99 : Certificate := (decode 4096 (inflate 110 0x2e75f92edae018777a4c1b04156d6b066a295e31ec11cb249466a7f9b9499a7d13eae6e2c5763bba83d51ec590d7a678c5c063067880d2581158aeee6619d79d401d9de0188bfe5560b9d33c1e3db83c03d9da8ab49f8b034a2231c8c3131e8de103c7b70785e9b12219b1d0e9ea4d58b00ca2c94ac608e2b1bdeb)).1
private def s100 : State := .scan 859340097 1635775056 53 3
private def z100 : Certificate := (decode 4096 (inflate 69 0x384c6e51835a5180707a030c071c5583f4459400c297ed9081a4c6063aa99f3640c3cc3312b0f2e63c929581973c415819f66799d5bb558425bd4d1bcf0b0336f0f76ac15e9bcf4de7b498c742)).1
private def s101 : State := .scan 859340097 1635775056 45 3
private def z101 : Certificate := (decode 4096 (inflate 103 0x76b5119d74a5336d4046e501830baac8a39d49c1945cf18221cae018227362c19e30c740a061f1401c198f307a63dc370ea00ecf25812a6483099da7df51723f5b6c743a7a9278078f24b0244c90c7670f5eeef082b11ddd17834323903660322661b6161e6c743a79ef0360a7bec7b1bd903e55)).1
private def s102 : State := .scan 859340097 1635775056 31 3
private def z102 : Certificate := (decode 4096 (inflate 199 0xf0c6c3ec4f5028cec98663023165e3dd99b408b60f7730e0f4ab8830df295ec927618c25e986038f41f8aab0c50e6c5883d0180f537d74ed5f6f033918a30a05011d83eb6b0306046e3da5a0c64310695c3ab0188dd9a41202b9a6bcf141f434b2183682340c9a49c1945f921ae90591ab507227f4e5afe01e41cc72ec9d220d589ea0181413049e5d85604e0073886fe60b236887eb8cb931d248deec0c29571b12f6086f9f00e9d8a637a4b4df5d80e5be20344a52570bdfb77329a37a60bba361e1c3147c02045633dfb5b1401de963460c72ac1016031d6f30558cdef42)).1
private def s103 : State := .scan 859340097 1635775056 23 3
private def z103 : Certificate := (decode 4096 (inflate 180 0x7879e2e36187a127c68bfced0618cc5c43f7730e773b851806753811a81f24018026e038342a773b851806f3082abd3722035423b07d6d6060c08dc7b4b4160d8207235612e44c39dc1a22608ad2e272cc361722630041f050290158735e300c9fbb62bb0edb703c18d80cf3c434633c5e57831218e4e43322005c419a22ba8e48c0c25d1741fb918e5d7f841820fef80ab20c6780ab0071c55e6cb2ea85c155c0fb71ee33a5a0c64310695c3ab0188dc27ef41300c226c301c3a22f590480ae007faec1f427dbb9be55)).1
private def s104 : State := .scan 9452741067 18129840204 47 3
private def z104 : Certificate := (decode 4096 (inflate 126 0x1e2e36373a27df0f41558d79d31a9ddbda31a3f31ae9689eee6183215f0d3c42255d3265c01fda742655686dbdf9106b4d573c560c30c07428223c3d151852ae36298c11eb243183259dda5c4a525773bba3728cd0c26d022d6b2778703598ad07bfc08b717064b3bade983b24510c3ffbd6139d44f761e8c30c7b084030237288940901ade2ab24c583044bb956)).1
private def s105 : State := .scan 9452741067 18129840204 31 3
private def z105 : Certificate := (decode 4096 (inflate 116 0x78f5c28c7807830f141ef0f06030af4b86f774640030067b5645fb90c32a5e17bbad260952b00eb7a8c15616b06b9d18783030243db83cd7c87392487b7079b410b8cf7730f41b8f601ae96858c88011dd06e388c15eed9415ec28622fb3605e20aac3068268c389458ad8acc5e956008dd8b8058830c6626147ed8c13e79b653f00)).1
private def s106 : State := .power 1015583751 1908404232 29 1 2
private def z106 : Certificate := (decode 4096 (inflate 114 0x6c33c18e8470af8f03191c4e323d136351f0c06fd00e5d8530a050c00a086243d0004b26403f94c6bb2090171875e7ba022958e744fbf509983e01202d33ddcc3857c2393055b871e8f01e1e1c3147ca5d35f0db1d0e9ea49e01f7a58d181863b387af7f181af28d06304dc31a92b18c3dd8a4d58b033679551e66b31581ebb)).1
private def s107 : State := .scan 31483096281 61068935424 37 2
private def z107 : Certificate := (decode 4096 (inflate 106 0x3d0731c3a8345006458d0789c6e1c18be41a5a3d84412406f5faef6758060de60af13bdcccf00c45f6758cac11a15e31b781fd8886e00d47ab7900724b4ff60cdeb41aecabc7807b3a83de060cf055e5ac7803834b75259bc861e6c743a7a93835783f7c197787be339970de7230bc56554c14f2cdab16)).1
private def s108 : State := .scan 1015583751 1908404232 37 3
private def z108 : Certificate := (decode 4096 (inflate 98 0x2e140c3e280383300df292ceb0628c0c4b750cf80408b1ac0cb8d86cfab8f01f162b31f1b96b3878f7c95c51879063187a02b747fee02b1478f5de552b5d1867831d1061c97063dc70e93c94bb6a0c1ecf7534db3c0d2f5830e0ec68e4057b52b9e5b8ad5ae31e02c17531fb926)).1
private def s109 : State := .scan 1015583751 1908404232 23 3
private def z109 : Certificate := (decode 4096 (inflate 134 0x6de663c5c75099d8407f78bc1a22608ad2e272cc3617226301d4ebb202ea1e48600c68f694b8af6a771e899be2d2071579e28c89e63c3f486fe60ab04fe2c303c3049e9dab8746c6f1882b22c706604d8b00f77330011b92ab6be0f9400344595e3c53c03b38c030de8c2cd801973aaaed05567d4be8c79f4b55decdd74f597f3bc5014b89987806140a1a4c875bfac0edd43ba98f42)).1
private def s110 : State := .scan 13202588763 24945569604 35 3
private def z110 : Certificate := (decode 4096 (inflate 82 0x7968f767193288b19eb5d2c83ddcc3cd69a0f1789410ba5f5d87879119bc3306c87eb6d829e18722e8ac83b7a9a6176baac81e3c0ce84661e56954cf88f543d185b518787bac8c26c5678186c0b3a99581e561e1eeb3cc6f498b742)).1
private def s111 : State := .scan 13202588763 24945569604 29 3
private def z111 : Certificate := (decode 4096 (inflate 120 0x7c1fdccf5df9de286a776f68c68fa3e53e409efd07dde96a8036c82276bec3cd69a0ecf822564933b4d5612c782afe8d07184b24a8c19b6dab292ee906e9e061e18f0b5e1f5b6de3c44fbf5099d86ad045757bb030a57c07b08823b77e8396ea294636aca4bfac1e6cbd5f9664886133b4c4255036a48a0d2da60dea2b0ed4d8ac06fcbc6cad5)).1
private def s112 : State := .power 78121827 136314588 13 3 3
private def z112 : Certificate := (decode 4096 (inflate 99 0x75310875d9e0de1e8915d0eee9383036c7433c06eb8b5d6a06aee9bdd78f031b1a15ba45bde98c397b324507e63124467f5b1f160d73a0e8e0ca2d58bb7901c1831a22cde63df7e2aac186176baac80c97516acf192183c707e2cdc31cc5601af0cf841620d0c97ade02c147c590ebb)).1
private def s113 : State := .scan 1328071059 2453662584 29 3
private def z113 : Certificate := (decode 4096 (inflate 105 0x361b62207a56f4e4c5b8dca2231c8c2fa8c0cb9c2680ab6bdb9e28f0f498d95f63f724abc31d9c3d7bf8c0d79461e18f79d4b7a5dba861e5dcaecf5d8dd3c3c937bd672a6046fed262c0cfcb992c5a8f6314f1e95bb563a3c3cf79cb9dba86ceaa9747d6caf1e6d533a3caa6798a0dac615ea6dab3c)).1
private def s114 : State := .scan 22577208003 41848578516 29 3
private def z114 : Certificate := (decode 4096 (inflate 122 0x1e030c5e1694684d6e4a9b7777e5eab6bb7502830c73163523dca9567861cb7c41e82bf24433679e0613de03eefcde5e9f5b29f2bef8f7597bdbd2f72dd0787bb5a02c20ec6931da48c08ce64aecf5de6cad262b42a6a66afef1ee83952bfea068e2b3ea78b9cbd56176ea057a5fd218d8f3c2de907a63dd4bd56014f6ebfcad77965daecf41edb742)).1
private def s115 : State := .power 78121827 136314588 17 2 3
private def z115 : Certificate := (decode 4096 (inflate 138 0x6db61f61871c7e488c1ad9b16060deb32dd761e8f4300d252f5a8611797adaa51c5bc05601976ba96f6f3db78f0f171f8b823147c03c8b7775670fdd6f4c16746976c9801833d45584f6ea1b0de971bbace1b6781a1cc19e162f30e63ce5ef8b06bbe2c7dca47d07c1e3300cf1882ab08f655e4ced3109c1be526e9f3c35b1401de95e8ff0079e2e746063446f0f1e1833131b1d6f185b571d4ab)).1
private def s116 : State := .scan 78121827 136314588 23 4
private def z116 : Certificate := (decode 4096 (inflate 56 0x30dd5647b72b1ede80186dae8f5d8f4b0cfbba8f7aaa679be6a60183795de67aa0e24a37731aeec3c6958306f2b83d76197795c1ebb1e3d4c16d752de78bd)).1
private def s117 : State := .scan 78121827 136314588 17 4
private def z117 : Certificate := (decode 4096 (inflate 114 0x2eef1e1bc3c1b8d83238b781ae9ee663dd639d13efd42676101fdf932355b164549bd8078478cb565eb0430cfa5787ff7ac26f7333c51fe7abfee30f09118e131b03558b17918b83c72f5986db6d584158bcec1f954b7670306eecaddab31e0630f7f1192a56fd418674f2ac4f8b3d335df004c3d5311c663dfb9772b498ced5)).1
private def s118 : State := .scan 78121827 136314588 11 4
private def z118 : Certificate := (decode 4096 (inflate 192 0x1e5ecaa79deaf032e30f56954ae07db80c3170af0f7532d5a8187863a1bf89e81ac6a43018b8502bd2eeb01ec9afd4cc6003797ef20c1baacc6f730bb24c5803448ac1ebb305d9e80f502c8cf3b0f1e119033c5c71b848dd0cf0cac10badf5d97daae75d93ddc3d6c3fa93fc4180c074fa1c9c6f3057b5eb80c1831bbdcf84d020aaf73ce819ff0347155055699e7403e0f19806781c1558c79d74b55de00a7a31057258e13a0dc01a8f2682163b38c994be0ab00644f3000a059277b80f7ac18039c186c16f035ff6c5abc8bdaa583dadd787e579dcced5)).1
private def s119 : State := .scan 174446039691 344373696000 137 2
private def z119 : Certificate := (decode 4096 (inflate 81 0x1158a5639d13efd406f23559a645a6e375a3a0791ab14f3ae0f1bacc6f4c10dd97c5663c3f437ca6085947bbab1a1ff8f6ba80d0ffc7b08827223d9386472a2b00663264189b408ad540603e04830c0180f0b55830033c2c07a4d04)).1
private def s120 : State := .scan 186476801049 367331942400 107 2
private def z120 : Certificate := (decode 4096 (inflate 90 0x355dee7e42701e91ac93f8b036074f55834fe1cc7984155c279d49e9ddbda52c6f30b42c6451e857c34f10c1c155e079d457a5aaa81857b5d40a03a5aa00cf208600c45f66c0bc415610618684c360f580f823198c0901109a7255943a02c030319e1587b04)).1
private def s121 : State := .scan 222569085123 436206681600 67 2
private def z121 : Certificate := (decode 4096 (inflate 95 0xc0315bf6747a001dac8d5659c7b823781d3d560d3f8737a610556b1f61a0dc7b25d12db1691eee8c862438acc002b1c982b02c7e2e08c5039f82abcdf72f56800d7882b6a45078a00e9c061eca4b148994d2810393cca1512811581947848de30b0a3c7202ac01b6dab29)).1
private def s122 : State := .scan 6015380679 11479123200 47 3
private def z122 : Certificate := (decode 4096 (inflate 129 0x363d8154b171da7fb066f5a0d7b0066a295e31ec11cb24306ee650ac1408ac67c681a519abfc58b9ac3c183ab9b8b15d8eeea0f547b16434ca5eb78c2b03cb171c1e6769f7d456346061e0c1378660d918f71d1061c5566bb44587baf0f0609bc3306bca3031ee838344a10675e063dc06891583d4056b819e78185019e781837a9b1c583da4a83cb354c2eadd079eb6c)).1
private def s123 : State := .scan 6015380679 11479123200 41 3
private def z123 : Certificate := (decode 4096 (inflate 122 0x3cf731ebbe105727aefcef141f078d4160af76c5751c90c286be7062ba282376bec6187ab4006bc415756b9466b4c181bc155ecf6ea1b0d3f066557b293a5b5c1e5f8dbc786383680071ca8acc9f5c63a03a5aaef03f6c5d07e534dd9c64cae96800c8861ead001af1056d63ddf2dd4528c6d59497f5803c3c38628f94ba6493d41c71606f2b7a4ced5)).1
private def s124 : State := .scan 6015380679 11479123200 29 3
private def z124 : Certificate := (decode 4096 (inflate 161 0x3c7831d02814044c63c03387efd2d9d806c151790fdba868398e1d41a28018331823fabd0989f7ea13307c2208572dc9007dbda52e2bdaf4c10becf7730c0fe968efd7ae36a9a0fcedb81e29000c8b1a0e37982d51f3a89f7ea133b080c306fdb1ed7ebb01c7b8dd6fc4b00d1c80c8d669f6ea18070cf0fd21a0699060c3b591ae53edd57b5604609f0181ae061ca9635278b83b53b8f44cc1278e40e0afc1fefa27dfa84cec203fbc5cf5237bd8c3f015f1f5b326)).1
private def s125 : State := .scan 66169187469 127226948800 59 3
private def z125 : Certificate := (decode 4096 (inflate 89 0x1fc4183caa6d9f030c360570bdba86c31eeef1641bee7c1830ba956ab9d319ea799f4a3326e9f0c2512a6033e2c8099b7a72739d4ce80b3a34ba8b252b09ddd6930cf0b15a85ab007ca9895c4eeea0cdc31a22b56954b0830634486005da80c033aa99f08)).1
private def s126 : State := .scan 7109086257 13392310400 37 3
private def z126 : Certificate := (decode 4096 (inflate 108 0x19b7830c3cd698303782ac2d61863a061f148d4960489920c51e5550d7e65b93bb7519570f1eea658acf36005819b7b10675ef00c06f314f830c19e28648603056e4a81430de732a59d526cfb774f5071c55303752a9b86398fdae33cf0f3a02b7e60383b7a72d76ea60f79d552de6260183da4c6363d34f331)).1
private def s127 : State := .scan 7109086257 13392310400 29 3
private def z127 : Certificate := (decode 4096 (inflate 175 0x1edbd0737c38c1353d4f81aec27dba30f1b2af2153d41d1060c090c7b0705628feddece8f434b21830633d202e8bf7a8f0678b387a82ab55edd464b3bb7533c155a2fc5e1fbade982ce8d7b034a2231c8c2fa8c0c78183761e8c30c7b162b23d767b619e5c1373d2fe8c3089cd913249bcbd806f2b5e9707d6db3cf0c6ef73f2138aa3020e1861dd246b82fdba15f0d3d56391882b62c7e7ead1c1863a9c08f47e76b82b20cd930dab1648d7f78f0304346f643c3cf5bc95819d06039533e2c5707aec3e55)).1
private def s128 : State := .scan 7109086257 13392310400 19 3
private def z128 : Certificate := (decode 4096 (inflate 164 0x780ecef03db1d1e0c3c3c500f728d783caf11c88f6707f9d830f53307efc1895830c7532d01e49cfc844a04aeaf0c23b43938dfd66d91180c1138c860df162c74639035601b36560f50246b9b59e5c2bc0c4d8bebe76bbe1cf52d25ebede06457b53b8f44cc127c35fe53042bb06bc18d1ed29715ed4ee3d133049e391891ab8af654180c0618c253b5728c1c15a163184dfafb3607b60ab3b5ccbafb363c06d05b9d00fae0cb32023b07f7d92140d758f6d9042cda8fa55)).1
private def s129 : State := .scan 92418121341 175056628800 37 3
private def z129 : Certificate := (decode 4096 (inflate 110 0x1f967565ea03060db0db3ec3ffa06ae67b75180c89eec1f162dde7150d18f00ad441831a25082b5840d254799ea2b363456ecaf03bde213493832390b584de5ec36db560460dd802379e2bb9efd1b94446ccb1920624f861bc0d7146180624f262b03224588919e06b00c41e97ed58a018d8831b6f8ab0064d4c753)).1
private def s130 : State := .scan 9296497413 17218684800 29 3
private def z130 : Certificate := (decode 4096 (inflate 125 0x1778618711929c67c1861c1e7b6c2b01ddcc38349c6f6f4bdc9833c2dd08acf08a30c0f0b6148b000cd44675d294cc90c6cf3c3ce80adf980e0ec6ca9595ebb1846431362e5ab9a1e931585ebb9dcbd62e7552de02ad70318610dc126ddcc3b0c99e77e9acc5061e78dc254adfad864cf377332277656f4cf0f3a121d587a5bc0560606f2ccf6db6a99d3742)).1
private def s131 : State := .scan 9296497413 17218684800 19 3
private def z131 : Certificate := (decode 4096 (inflate 203 0xd9e061eb81860c184bd756b944464a5773bba370e1baac1aef821d2bede0c062f90696e22086c2fe341955834fe1d41a280322c683c4e370e0c7a6407e5faec3c3cf17079905561bf7da8a55c41935821d67c7973a061f148d44a2c5653e5079b260060cf515cd1818f0306ec1f162c1828b2598c08d15fde3c2291aab256491701e4254ac0c19d6f1856af5b6defd062131b940026f2ab4049fe761e062438acc002b1c5b4206441b6ba5ddccc065e17746183ce2969aac96045ed601a24b1afd9c3c18ad985d56451d71812718baa7278a48f73f37cca3f2d4059b5610572f3b0fa55)).1
private def s132 : State := .scan 158040456021 293674235200 23 3
private def z132 : Certificate := (decode 4096 (inflate 133 0x1e1e3c18cf53165cf1558e4055cefc5cb68e0c31b5604570bbba83d5cdc58aec7bf52e270d1bd90873aa5c4cc3c060c9031279315819122c448c6def5bbced96a74a9567bae30e0d2d883562cd1afb0e131b03558aeef5dc18c606c11da4818938c73eb5a96b8b2eab79e1e30fe45d1580fb70631da275bb9870a30d8202e59d0c3dc1ea02ac3c78305d9d33a679553caa61b6dad25)).1
private def s133 : State := .power 10390202991 19131872000 23 1 2
private def z133 : Certificate := (decode 4096 (inflate 108 0xf1edbd279466aff16354f9e10dfbf25fb3a6347d072a59d4860f6ab158bcec3c44371ece8830df298217d1f94eef4b540785c157b6b1e443956c2dde43dd879c5392b2a343a4e0c8e42d5ff31e5cc7b9f6ebde2190952bbe773cb50159f301c1d8d952b2bd7678b98f5df002b8bd7600dd079eeaa58baa16ab)).1
private def s134 : State := .scan 10390202991 19131872000 29 3
private def z134 : Certificate := (decode 4096 (inflate 82 0xf78e30cc4b76a3c0c26a5fd2060ceaa5819d54de9c9e0614b1bdbceedd46b8d9f9db78ddba814181a4c6cafd6554baa90c19e55378f25ecf33ab24c56780c1833c32490de5b6f534197f325b578f1752ad8f8b3d379eabd76ed58f3c)).1
private def s135 : State := .scan 546852789 956593600 19 4
private def z135 : Certificate := (decode 4096 (inflate 94 0x6c36db54ad570f1e257068647206b8a3418c606c11da486176bbe04593dac5de18938328b9e344f8f2e060cf0cf015ba3e0fee67aec79ef5533fdd9547b1daa5971b7860cf2aa4ddcc15ecf178f59e23cf0c6ad2bfcc7a5ba33deaa78d9578f52d693ecf63d5d99e55)).1
private def s136 : State := .scan 546852789 956593600 13 4
private def z136 : Certificate := (decode 4096 (inflate 165 0x3de11e24c560f3b784031eb86625713ef5061e18dc0197f37cfb0ac0cc95caf7ec730e8456061850f01583050f4df497c7cede10786018bc2fed600f7c05cd22187fa02b6b5c2a2803ba38a452da60de06b7a34ca5a1e81b031cc3a11581935419e99e6782abba64f755347adb63bdd76b36f0fdbcec0cbb24c5679b1d1e783e81e741833ce5b73a060ce845c6faee3c3003494bc5f5dca223252bb9efd2d8835610588545254ac866e40d7860af4dff955a9dbaaf6aa7d6ed5)).1
private def s137 : State := .scan 42107664753 80382560208 47 3
private def z137 : Certificate := (decode 4096 (inflate 119 0x6001fd92c08c73e187aa0e615eca4eb3ec3f758de96cc906133b4c4255036a488312dd433e0102394fa5db260baac80caa5016f1856586519a184da045ad651c19b261b56045723bb9860383432390b55cec072ae2ac28933e4aca8c0383cf50d9e4181b3281434990eb7b78029713d4a0c0d9940a1a4c875bc055961f40795aea583d9eb6c)).1
private def s138 : State := .scan 42107664753 80382560208 37 3
private def z138 : Certificate := (decode 4096 (inflate 160 0xc06f07ae4af032f0b70fb75028c8578ee8af03ce987d7c1aded600a786062ea8c2c6d606a2cca15128b16291328544a2c60b4d563964034ca151281160011b18baa16b000a795788f20bd763c781824fb978c883115baea4ac03925a7fb258117cbebb01cb7c41e982b85edd4361a7e0c0f4056f305774de791ba99e16c4b1862432ebfc20bc0fbf00e9d2e1bd45561b7b9861f1401d380d1c982e2d73296d1e1237982b19edde3c18c7b9035e1877794958fa55)).1
private def s139 : State := .scan 49763603799 93779653576 31 3
private def z139 : Certificate := (decode 4096 (inflate 100 0xfdaf5e25fb744e3709a40c5d5516a58c7987eeb7a60ec913022187bd2ea8d06304de198356032270d1bc0d592e8e4e419662b83d76063dc52d3fdf49592eee8dca334309b408ae27776461a189b159debb01e4254ac857b81aebc1b3cf2e187f22e8ab7be2ec39940f724a8061b6e8531)).1
private def s140 : State := .power 3827969523 6698546684 13 1 3
private def z140 : Certificate := (decode 4096 (inflate 118 0x2f60758d49ee4f5d81d78f1daac5c28f2a961ea836adb0b07b5baf300de0f5bc77655eb8d87d89ea025606c115c876d4353a5c378c3fa440cd30606f1859dac013f00d8202ac9a501581861d4e0866b6dc1e2e0f1670036055415636b0c5a7fbf9562bee5bb994d1bd305dd18301896ea19f00811ca7d2ed9305d56406598b43e76c98f6bb)).1
private def s141 : State := .scan 65075481891 120573840312 23 3
private def z141 : Certificate := (decode 4096 (inflate 95 0x1d787837e20acde76b823ba0dc01a8f25f210ebeded97aa556459d951913dd83e2c5bbc8780d1f41ca96030634727206c1ab57ad8ec37a4c5bc7450074efcbb24430868626c5677aeff68383d0159f5ec7ba4a874f2a9829e18437047aafb7b9a5559e347b363033eef36)).1
private def s142 : State := .power 3827969523 6698546684 17 1 3
private def z142 : Certificate := (decode 4096 (inflate 86 0x7aef59bbace7bb3c057cf730b8d9e787d5aa54ac1e3cdd5247aa3e00560033cae4f5d81bede80f3796f0b5ba79d3b0c07ab41b892c11db24f5682694082bea4430d930222c6cac08b3ac034a334309b408b5ac9de1ef56986f31580cf4b8f1aab)).1
private def s143 : State := .scan 72731420937 133970933680 23 3
private def z143 : Certificate := (decode 4096 (inflate 86 0x2ef0f06e80cbf053b570e8dbd60865cb9e3fb4e84e0a08779f1e22187b3346bec3c84a9fbb083d2fdaedb2a0e0ec692aaefd7867c08c2e363ade785678a0f212a577cf2dba33db9e6cf2a9bcf72f560799e5531b7be2b23eb65de7a6f498c742)).1
private def s144 : State := .scan 3827969523 6698546684 19 4
private def z144 : Certificate := (decode 4096 (inflate 56 0x79b3cf0306f4a996dd43a0c195a59d08b00c7aacddd27dc8f6785893158fa60065fcc9247b7a07b35300dd787d6cba9867b63db9eeab23db958f63d5d99e55)).1
private def s145 : State := .scan 26795786661 46892218272 13 4
private def z145 : Certificate := (decode 4096 (inflate 117 0x1e7b0dd0c3747c7154cd9d30e22c15e1e0de3d811687ced77830ce830f0c1f779063db3c70920619e06a38c76ab7a94303d01601bcad562c18c029e5571556dd6cbbc1ae361c475b362c5fe046ddea3224d99247d071c80b75ef0d9315a3d0c03494bd6a18a1d5aeaa68796f6f0cb8d81ef5589dbbdc9319d1e061baac8f6e563dbd126)).1
private def s146 : State := .power 1594323 2391484 7 4 4
private def z146 : Certificate := (decode 4096 (inflate 105 0xf1e3cdaac75d9edbd773daeff6831ecf0ad9b752b07aeb1ecf0b03d2dd08b3c23dbc27c061ebbcaa58b54558ebddaac0c2ef2db5604717739dea674f7f179254baec787b618780c7b619e5c03c18bbff2b6a3751e3c2018f6e0f0004d5615e0c3d4c99701879577782162f20793170f6bb78bedd4ab)).1
private def s147 : State := .power 227988189 401769312 17 1 2
private def z147 : Certificate := (decode 4096 (inflate 135 0x35c28c88cdee8ab41d9518309a967487b6dd0978609bca9898f7787a0e30e4b831ee30347154d9ae0f2ee5627aec3cf75bc05bd139b226da83c381acc629f19d798061b3eef0240d7d8d1c5b1f5b6c7ee33d77806a967483f6f3b1eede761bcb6de6f37a7278868626c5fb55241913d49fabecf3c3cd8e874f40d7f52b9e5b8ad57bc34de5e1f3b5de7a78ec3e2f1ae7ed54b8a93dd6f39)).1
private def s148 : State := .scan 227988189 401769312 19 3
private def z148 : Certificate := (decode 4096 (inflate 40 0xf1edfb94563c57ac3c69f728ac78379607d6cb9d5607b73edbabd2c1bdeebb1ebdd763d7baec32eb379dbecf5)).1
private def s149 : State := .scan 2963846457 5251698864 17 3
private def z149 : Certificate := (decode 4096 (inflate 124 0x3a30c287552b95f6e1e1857a60dfc05bd489975c19e92c97d763cf1c1e80ab5bf80f1491ee7d5bf51e0c57a5ad219d7aea5c548c2bd2e691e6d541e36006f0c30cf4ae17b7531670f5ecf2e0bd2da8d80de3dede176ea61eebd9e159e6c61833caa78b6bbe6a5970a0f72a76ea35ce9e553c674de7acf0ce861baac8f6e79b54d16d4f3dd54e1ae5d966d5)).1
private def s150 : State := .power 17537553 28697808 13 3 3
private def z150 : Certificate := (decode 4096 (inflate 81 0x1570606dbd39019ed0f6e55fdba83d77c017860eae6e2c58d60f0317857f4c1aed77c011e3d2b1e19e7a5c1f5b2ea5baaab6c00c19edeebb2a3c32ef2c0f9dbb559e003067552f2a4f75bd35e28d75b1dba8c7baf4ae0f5d87955ba)).1
private def s151 : State := .power 2507870079 4452943208 17 1 2
private def z151 : Certificate := (decode 4096 (inflate 105 0xf3cb818707a02b7e63d70af4d1bf80b7a2bd2d577b076860e3dc7079ea1aac5abc878f759929badae3063d4b23e76bbc792f78ce98cf5345b53cf755386b9422b3cd87076347202bd3eb65de1e3db1e625757aecf1731ebbe005717aec071c70d707aef2ab0f287bdd21f167a60d953cacf31e9bd39)).1
private def s152 : State := .scan 32602311027 58206329076 17 3
private def z152 : Certificate := (decode 4096 (inflate 77 0xde5ba7a5ba867c59736d71c28c331396fd18181bce4cfe0064d53d6fc001a501830baa06c47eb6eb23ca28dec8c3ae59e5ee97b9850df6e98dd3d883c491ecf6929bc60c383b1a39015e9f5b28f0cbae5eb367961eb35)).1
private def s153 : State := .power 192913083 318067372 13 1 3
private def z153 : Certificate := (decode 4096 (inflate 76 0x1b3f00cf33c0562e367fbb720c33a3cf742334719e1895c727297c5d5cae0f5d9edb7424f4991ed63eb9d0d1c5774c1afed84bd611797be5ee661e1bfdc788dc9926ee636769bd3ea2bfcc1e66bb5d4ab1ebb5d4ab)).1
private def s154 : State := .scan 27586570869 49015856064 17 3
private def z154 : Certificate := (decode 4096 (inflate 90 0x1f806a959eed4b19e21bf7e4bf6b8dead2c8fadb67c49478d801bc311c558864514b4ff5eb0462d7d8d1f41ca9db5cde3de626ab6b8c7aef2ab0ddcc60db581ebb3e79a4c59763c5067a56f4c7afed84bd671b7a95c9ebb0dd9d54bca93dd6ebd9a965de55)).1
private def s155 : State := .scan 2122043913 3501132576 13 4
private def z155 : Certificate := (decode 4096 (inflate 62 0x1e6c740a19ea70afb6e848756ba9563de11ee846ff3b7ab4b2a90dd6f6f0f0f5d4ab1e1818d1f98972d57b3d2e0fadb6f37a9af7a6be986db6b0f5d4de6f2cdb2eb1e9bcb6d5)).1
private def s156 : State := .power 23342483043 38514849820 13 1 3
private def z156 : Certificate := (decode 4096 (inflate 70 0x2ae3c1ea19ec4f5d83e6c5678bb0183755a1edcdea6fa2f60f49e35478d801be5be20344a525a2faec7818938c73eb5a93c53cf5386fd7b3c2b0f07ede76bbcaa563c37be2aff30f5daea558f5d4ab)).1
private def s157 : State := .power 1594323 2391484 11 1 4
private def z157 : Certificate := (decode 4096 (inflate 45 0xfab8f032eddaadd567a7bbc1ecf54f33cb6d67a969fce7783d9eabd5e3d57a6f9aa3dd6f547b7cac7b6db2cf6d9379ec58ab)).1
private def s158 : State := .scan 1594323 2391484 7 5
private def z158 : Certificate := (decode 4096 (inflate 85 0x47f8f2e63ddaacab8de06b851e031ee7d6d46c030fb13d433c18d662b9bd76075e1e0de1e838cdbc18a0590af8b11bf604e75d8f0ce8f3c0324a570dc907ed538bb9eef532bf4d2fc1e998bfbd7baed6afb2eb65f4b3778f158f7592cdac55)).1
private def s159 : State := .scan 1594323 2391484 7 5
private def z159 : Certificate := (decode 4096 (inflate 1 0x1f)).1
private def s160 : State := .scan 2332494549 4591649280 131 3
private def z160 : Certificate := (decode 4096 (inflate 116 0x8f01862e38dc246e8678baa0aac1e07862e3618787ae07ba19e6d5949603c3171d9c1ae07ba19e0f582200c6c7430f0f6c177835cf515583c3d0731805783798c0903c20f3c0f6c3f8c6182e3f2879e0dec1ab00c0d700dd0cf781ac07ae079b60ceb785ab018033d916446f382fd760d72c00c00d7705e74de56498b00f3796dab29)).1
private def s161 : State := .scan 206118860409 407738456064 139 2
private def z161 : Certificate := (decode 4096 (inflate 100 0x9dc1d8c3d84280febb00467a20c9b408bc6f7730e0dd663496045c37dfb25d66f415eb63ef73e12deb41964460ff81a39055fa7ee43187e9e21387ac10f79700452b1cebfc10b10eac73aff293031bbc014f4c15830f601a5503560039c378c2c007116349507066f4e6713530bb5dfb6)).1
private def s162 : State := .scan 223060136607 440798330880 129 2
private def z162 : Certificate := (decode 4096 (inflate 85 0x606030363f430d8155056cd8c0114ac73a2719c1410bacf77487b7079b411d95e0c53bb75a555a053223006243dbad2aa0aac064298dde00a79550558033ff8882203fff95818fc2de982c18018d1e0a0480aa306c10b5800c31352c3d9eb5d)).1
private def s163 : State := .scan 2823546033 5509979136 103 3
private def z163 : Certificate := (decode 4096 (inflate 144 0x884e3ff43938dea3057558e8721eded18d1c8c4155c279d000c78acc785bd18b42864460604af83939541581138de047b292c7661a0f9496382315ec58c1138ec4a114c31ee4f5055644e3d0af8030071c85c15701f6ea1a1385884d1bd185803226c692958063d2b49604580069bb38c95415611901e298d562b6298d562c7f954c033aa9863d94a020d0af18f61056e7e64ac068e2a980f5d4f1c067ba120dab16)).1
private def s164 : State := .scan 2823546033 5509979136 97 3
private def z164 : Certificate := (decode 4096 (inflate 116 0xd3d560d3f8731d55055a97dbb0f6062b31e18bdea0ab30fb778e03d06e3d83ddb1601906306abe4ea82ac01913cc00281649dee03deb830c019ee92c10c063f0fd0c36080c15705f6ec3c31158a5639d138c8626d5d3ce5c0184a776eb51882be2c618c9c9e9d09894a4c1f08e4c2b1a186de959439083352560c01af0b7554156ed5)).1
private def s165 : State := .scan 2823546033 5509979136 71 3
private def z165 : Certificate := (decode 4096 (inflate 138 0x1e0c33c18c1807436bfe861b042d58f79d457e861b046174df6ea061f19e8c72a2ab3ac88c1190376eb530b498324c033cc181cb3d592647a91ade8cf0a486d9e0170a0d7f0081266483170dc06e9ed2c4fbe1ef5bb71efa8c2c68c1801c1b1c181ec08c81f7730e23fa86787e8615ed74b8cf7730e69d9ff8f6ba56a3d3bb71284410c113cc6de66319e7920e639d8603d016183cad6682160fb08)).1
private def s166 : State := .scan 2823546033 5509979136 61 3
private def z166 : Certificate := (decode 4096 (inflate 117 0x361c6de07b63a3c199d41b7836c0780f0faf7ae00c7a5e77df981ee00cf0c17f903b6486f06b9d00f060af03cf1700c18de810d7861138c863529eaf42627c56dd8e1507d1158b724d1c1cdf162eabddd37a78f604665faec1830e75fe045615c9001b167c58b11e9f806d858184640d252b0c030c09b16031b903aaaed235a5acfa55)).1
private def s167 : State := .scan 167325793173 330598748160 127 2
private def z167 : Certificate := (decode 4096 (inflate 95 0x622bf48681a641830baa170569d8c3003e5d0f1c18e527aa3055d17dba8c000c61fa7aac1a7f0ea0c96ba5a67bb98738ffd0f1c181eca60863cbcee71ffa1e38303d901972f3bdc7b3a20c31b5653044341ab0c6ef66e5258e3300df292c1834f55bd2ac01ca9895b375d)).1
private def s168 : State := .scan 217167518799 427023383040 79 2
private def z168 : Certificate := (decode 4096 (inflate 101 0x31464ff9f909c55181070c30ff305560ddee6140a0e71ffa1e3830033d48d5ca79d4af83c66019e31055c87ee52be0f1986d5ae95c87248ee8371c460af6ba5741c91874ec56636f568216dbebbf17046281cfc15676b0069a0f17c1408c281405d4cf0358612ac600c0c76ac063d364d04)).1
private def s169 : State := .scan 238528258353 468348226560 71 2
private def z169 : Certificate := (decode 4096 (inflate 97 0xf065560d3f875068a00c8b1a25298217d5f940c68f694b8af6a7601b02aa46f9b18334dc6eb7e26b2032e5f0d0af869e2112ae9932e00fed3a132a82ab1df72a7e8268c3ccc10ae37bf0334dd930cc608639f44c19a683b3e5256000c295e31eca5014e952af0df61e96dab04)).1
private def s170 : State := .scan 3560123259 6887473920 73 3
private def z170 : Certificate := (decode 4096 (inflate 118 0x1e10af869eab1c8c415b1630c78b823147c03c8b77748419e2ff4c1656ba2ccbae0c7ac10c11401d3a5c3782ac322308c8186f1856002ab1c81b000d1c558f6528090833c5fe982bc5f7231833514a31b5652589980e0cc09b408c11401c1981368171e8f1c85b03fd016059b51191801a4a560c50158038530e845b6a98063dc7aa0eefa9)).1
private def s171 : State := .scan 3560123259 6887473920 59 3
private def z171 : Certificate := (decode 4096 (inflate 141 0x1e78dc03199431fd770e95f434b218e42e0ae01fb750d86c5663c317bd4155e477bc37b3ff1eed9915e95f5f6758060de07055807ee54ec5660f568c342ae20c37c58ac30830c19f002b4bb98b0060de9b77ae96eb338e45d156647f9d9e14500646283782bc87edd4bbaa9a187e99d19158a5639d13efd4060c6ad2aa46be4fb750283e0f1a82c198d75515e89c4335a683b3e0858318334b765bcc16f42)).1
private def s172 : State := .power 122762871 229582464 29 1 3
private def z172 : Certificate := (decode 4096 (inflate 138 0xf75979b01ea9192065de1e552bfe6063db1e6260acab0f4c7a8add1e1e1e4fdbc0f3c1bc06c0a4e7500cfae95d475f6f06d8678300f27f3be85e9883f6ea05070a86818014081afdbf72da52e2ac175545561d91182330eac73a27df954155c177bea39d13efcaa0ab0006c7e8615ef928f06a0b0781100033caa56018f6112030cf9ee83018f5c28c9966a25022f11e480f6ac08ac27dea3e16ab)).1
private def s173 : State := .scan 163642907043 323252109312 131 2
private def z173 : Certificate := (decode 4096 (inflate 101 0x1dee7e42715461b576c5765c903158e744fbf501831ab53082b06c63001ce3ff43c7060067a91ad93edd436074f55834fe1d41f4c10ae539241cc71ee37598c3d94c10e3979dee3d9d1061be5304a618e3dc6a0b06d9043031aa9a7aacaac90ad3c4225162c1834f103d59000038e5364b04)).1
private def s174 : State := .scan 178865503047 352638664704 109 2
private def z174 : Certificate := (decode 4096 (inflate 89 0x306377b9f909c5518018e648d7e9fc5c7b8dd6fc4b24d202e33efd8acc7862f7a82acc3edd43003a5aaef66f6c5b07dfa57c1e330dabb6401824f4ed581b3304307c0180f2ac110110dc01a4b022c6cd81662c180312106688b13830cc4c0186f5364d04)).1
private def s175 : State := .scan 224533291059 440798330880 71 2
private def z175 : Certificate := (decode 4096 (inflate 101 0x741832ab069fc3a834500646297891aac6afd6dd639d13efd4267610186345203c2fd770a30663c3f486caa076824c88c115e96aaa12c37ed8d197000c295f01ec2208ed9278b83cc82ab0dedd434cbaf0618af6085f2faee0c03a74baff29400334d0767ca4c0039a71586030f2aeef04)).1
private def s176 : State := .scan 3805649001 7346638848 73 3
private def z176 : Certificate := (decode 4096 (inflate 101 0x19ad341e2f1282174bebb94003fbe92b25efdbb994d1bd306e48a15148d44a045899c6aac56066a19f024183003312c0c25eb00f2a9bd18606cbd52ab22ce75b2604468103600c61ec1cfab25a1e80ab030c307c00c0de59b6dab08300c0192c92960c0c67a96ea68018187b8f780b01eb6c)).1
private def s177 : State := .scan 3805649001 7346638848 67 3
private def z177 : Certificate := (decode 4096 (inflate 117 0x31e767fe068e4620abd0fefb094eedc4b6cb0af777a5aa00cc608573bdf819a6ec986c0aab426e74630678bfd30595ae3d48994d1828f8278f353f00d83d70af55e9599a9f87a06ac0c46a25084003061a2304aac83d70a0c3184a76ac3d0b82abddedd40a00614ab8d8a63047ac927a83066a183c02c520011bcf43c3caa6f4616ed5)).1
private def s178 : State := .scan 3805649001 7346638848 53 3
private def z178 : Certificate := (decode 4096 (inflate 123 0xdedbf478f0c113a461af4ab023fcec0ce8f434b210660aba8eaf44e99d2d577b37b62d83ddcc38880faf7d633d6088684e14c33140bab930576d71bd06c7062354c89d20191c81c15780fae49978188cf47a1a590c1a25203cafd763c31c7b8dd6fc4b24d202e33ddd17e0f1a82c15eed8aea3924f50c18b4ff7f2ac57b761ec09718e8459754158f42)).1
private def s179 : State := .scan 3805649001 7346638848 41 3
private def z179 : Certificate := (decode 4096 (inflate 189 0x17183c1ae1460c2a13307c59087f5dc1ba3d007c0208635faeea1b1fa4340d320c1bf6c725faec0030e744fbf501bc620ab22fe2e0c30067fe872718baa07689d863d9d10668a08583069eab069fc3a8105560039d13a040d58008a4559f0243419806785add552355b4f603c0c065de0c99d84071281158635ee869586d5949690f24e5d0f1c18e521e31055997dbaaf6ac58bf790f37bf8814044e911cb22e1fe76d2e27f12c970186f1882ae5bf8b065560d3f875068a0060a1e61055b97ee5c3e7e4271546041fd3e455c919ed581286db26)).1
private def s180 : State := .scan 213484632669 418758414336 61 2
private def z180 : Certificate := (decode 4096 (inflate 97 0x786041c311ba1982ed05770ff171aaac1a7f0ea0d1401916341c639f91aadab8f7018fb7b4a5c57b40780c8d7a9fdf4331598f0b3f6c5847bbad3fda742655686dce861ead001af1055d5ae15ea83fbe0af29152265d7063d609c7f107aa2ac00442706f8b20019122b0624d04)).1
private def s181 : State := .scan 4542226227 8724133632 61 3
private def z181 : Certificate := (decode 4096 (inflate 101 0xf171e6b4d0767c112b5f61cb7c5ae949582f9496ea232061bcc16f4601e1e1c37a8ab49f72eae6e2c58c3d58b10a6349bc67a56bbe2c5879b0f0f0e1bd455a4fdf183ab479540d8922834b4c2878c2c0312dd11639531303daac5977cef956085ac19f00401826e18d115b72036cba96753)).1
private def s182 : State := .scan 4542226227 8724133632 53 3
private def z182 : Certificate := (decode 4096 (inflate 97 0x3d31b186018adfb3a3d007c0240ccaf06257c1e3300dfb62f83f1a78a44cbaf0618cf208d5924f78fa867c090c33a9c08ac3d70a3215f0d3c43076820c8a2a30a55c6c531823d6bf14b4ff4f505693f5b7dad44675d294cc93b54c1bc6181481bce61d7660af4b06f9540dbe55)).1
private def s183 : State := .scan 4542226227 8724133632 41 3
private def z183 : Certificate := (decode 4096 (inflate 164 0xa4cbd6e7d6dd65e060a5c57b53b8f44cc6d5ae95d035e898c343ffa1c9c62ea9841585638662b31e167ed8e597065329d8acc1ead106855c4186f8b160190633c0558038e2aee9685bdb9e2e7a6fccf71706664d69fc69e30bce89f7ea133b080fefc991ae8bedde3df7a5aaa81857b5d405783115e96abe4ea85c15fd22300c295f01ec2208ed9278b823198f9001a683b3e2c58be01a250240a0297822b0c07abd7542e0abda90c26acbca0f0c0cf2a9bd3f8d6a9cadb26)).1
private def s184 : State := .scan 5278803453 10101628416 47 3
private def z184 : Certificate := (decode 4096 (inflate 104 0x187954b171c522fb3ac73aff5d2b08e4860fed3a132ab436eca8ca44cbae0cf495d2f7eddcca68de9837244606046ef0c3bbca4c6c7466cbd5f96648861ad8a00ef4af47db862e141f2ac103a0cde54ac9296d829e83ccd860f8b176f23d7046e5183a0b0280b3a9a0c780c1bd375dee0c0f7b956)).1
private def s185 : State := .scan 122762871 229582464 47 4
private def z185 : Certificate := (decode 4096 (inflate 83 0xc678815efbb36ea56795e1ad8a0f62c5dbc818f6c7e3d173c563dc9e4c806f2b73ede063dd070689420cebc0c7b80d122b07a80b033af224588919d54b01e96dad252b01d561e1819d79994f0795bb560a796f01f2865de56dc8f4b742)).1
private def s186 : State := .scan 122762871 229582464 41 4
private def z186 : Certificate := (decode 4096 (inflate 86 0xc6de1ebaa9bf50187b9b002b005787ba1185c6cf2a962ae552c0f7445ba0b7a9ac1758c5c72ed93003067a8ae68c7867c1a5a6143c615c8fb96b78aac19d4cb033a5c4cc36c2c4719f004303e6bc04018dbd4d0c1e1e6d52b07b73952c3f4ced5)).1
private def s187 : State := .scan 122762871 229582464 31 4
private def z187 : Certificate := (decode 4096 (inflate 102 0xe8f06b81ea9192180c6c3f8d34c1d45531d62eb1ec58b0f00f67507bcc07940eb707bde1a7a5790e45100618e845b03c93a20cd499d7ebb00063acc6b3158b7249ff3f212a81b4ec706eb50206ac856d29637a8ac061b46347206b0837b683129b4811afb5abe9571e89b0dab6c47b58fa55)).1
private def s188 : State := .scan 1350391581 2544538976 59 4
private def z188 : Certificate := (decode 4096 (inflate 79 0x1a512a5713dbbc789c346f037448a0c18d12026f2a67c20c1859ea1aac6089cd8b0f69315831ae33aa960f6929820c609bdd1580c89986d8588e31d6f01580306f4dd74d4c0f6dc87a02c0d7161eeaa583dd55ba079bcb742)).1
private def s189 : State := .scan 1350391581 2544538976 43 4
private def z189 : Certificate := (decode 4096 (inflate 122 0x226c361f6322638e2ac19125ec58c0336c06dba5f5dc1a15765837b3d4cadcd4bfac830f53d0b5841cf72a619eac80143a3c18f6033dcaeee8dc786f4d1baf62c583c181ea639f47fb897776398d263f4f8310abb2c5daef8b1620cc3891582f7e864729acfb94dc31a230305d9562b0625d45ab1830b4058181ed252b6966c9e5583cb6d58120c3f00)).1
private def s190 : State := .scan 1350391581 2544538976 37 4
private def z190 : Certificate := (decode 4096 (inflate 153 0x3679fd5fbe37c71716b0183c7ae1b04055c4fc580eb6f360a1d3cf063598b76a1e3c51fe7abde982e30f762921b6f46160638d87832fab5d58ac303c1f95f72379587abdcfab00d9b2cbaa9a036cba9572a81acdbc06fe20c1f1c85ab81f8b0787836c7e38f066db6ac590e8678b9d0607581bccb3e892f62c601ba1d679131c715606891bf06b0909e99522a43d4b85f5d81b3659755bc010c8e5359f8b03acea68060bb76ab1754616ed5)).1
private def s191 : State := .power 11160261 19131872 11 1 4
private def z191 : Certificate := (decode 4096 (inflate 233 0xf75e3c1fda479b5c1ebb03ab1ef6c3daeef67b63a1b9b002b1bd761ebd8187ae0ab954ed3e19b050e9e92a264878183cea68f31b562c5a1f3b5dffb41805cf3c334f8c0f363a1d3d252b91f7a8f837c616c3b387ae8c173aa986d61e0f652707dac8ff002f63436c30cb8078317181d79d863cf208c5dfa79d122a48f1e00f2aaaabc06781e186780f558ac339218fca1e783780e9ef59271fc20f3c0f6c33c07a55036158c1e1e8398c02bc1ba05df292f23f1a18fe23e147b619e03de92e23ddd69cea0f7980f2879e0de0f2aad00f754c15677b71e062ef0f06d83c03a5b578f171b0e147b63a3c187895b7836c078031e2861e182ff29823f5f6bb92b8ddcc37bd08d6bb)).1
private def s192 : State := .scan 2466417681 4821231744 109 3
private def z192 : Certificate := (decode 4096 (inflate 103 0xc014eedc1cdf5d7257a27f0d3c4270f5ae9eb2ff241eceb14506185d50b82ab007b3ac51638aab44ef7006a3fa4ad0731cee24615e42e0ab0604b807a0dc0180f0182ab00d8acc07aa2ac01df58d12811620c3198fbe30b0c8982e20cd4a03df4d031e95b9f5601a652f61b6e8481779566302)).1
private def s193 : State := .scan 2466417681 4821231744 79 3
private def z193 : Certificate := (decode 4096 (inflate 123 0x5c28c1ba18071b784458799581fd7606856d18d1f5ec58b66f7746e133ff0b3e52560c00f97958115801a3ad590014884fb5570618a1e02ac1819d6f0191afe8d070653183b55b83def4cd3d560d3f875da0abe2fb778e0386787e86faeab2bdc1e350582bdaea92bc03d9d639d7f84410b1b3ac7386753f241cc71e1801a8f56300f6635d868ddab08)).1
private def s194 : State := .scan 162638483553 321415449600 139 2
private def z194 : Certificate := (decode 4096 (inflate 90 0x3d9d1e80f76c5765c9019ffa1e3830039540e0ab74fb751981d3d560d3f87507d3044657a9ddbda52e2ac1754c20aae53ceb4dc6eb3187b2982200c71ee37598d95ae9818d54d3c4271e92c7198067982ac19de00a7aa2ab0046a21128418215765837aad04)).1
private def s195 : State := .scan 168151652487 332129297920 151 2
private def z195 : Certificate := (decode 4096 (inflate 80 0x1ee3d9d1d79ea46cab1f078dd6630f653042c13ddd41d577b9f909540e0aac036074f55830de0705586074f109c49bc9fa867859e558216214c6ef66fc954d3c4225162b6ae1d1bb316061a730f00b003990635258004bd9f04)).1
private def s196 : State := .scan 184691159289 364270842880 127 2
private def z196 : Certificate := (decode 4096 (inflate 95 0x6ceb1ce89f7c3d3082ae13f728de074f55834fe1cde984155ac79d1824f4eedc1e6d5d3565f094eedd6a07055711e75a0dc711836085c158127a76ae1d1b92f928f4ed581a25043044f31b7f4a03559b8b163701e81ab0190a630f6108031830c753300626a833d2cdab04)).1
private def s197 : State := .scan 201230666091 396412387840 101 2
private def z197 : Certificate := (decode 4096 (inflate 86 0x315bf6747a001dac8ddd638f71badf89649a406bcb8322798f0fd21b2a81da093223075f6758a2830dfb63c65e3d0af8030071c85c15580c857c0180f807923dd9c61ead0008becd8f306049e9c0c9b408c1118c8186f64e7f31592e9b23cab04)).1
private def s198 : State := .scan 217770172893 428553932800 89 2
private def z198 : Certificate := (decode 4096 (inflate 87 0xf9743c706235a89ac80f0bf5de9731e1fa4340c0f9015d272488eabbdcfc844a53045c57bb3ff0347231056658c3184a776e25b658578613b0c6129d0995416431eec986c10560487151dc1408b10ab8830df162c50ccf6fb0d6a73fa3d2ce8504)).1
private def s199 : State := .scan 2756584467 5356924160 97 3
private def z199 : Certificate := (decode 4096 (inflate 83 0xe9d8acc4aa0ae69118019a6eccda087d9f44c19a683b3e52560c0023206f6ac030c09b16030f52c1e96f1856447d507f7cc158309d8623901580618f39079bf06ac83f76ea6f94960c16118baa9a317542d5913b0c990eadcfac18156)).1
private def s200 : State := .scan 2756584467 5356924160 83 3
private def z200 : Certificate := (decode 4096 (inflate 97 0xc9deceb1ce89b7a316868c8b094eedd6a31057c58c60c3ebeceb00c1bc0e0ab00fb750c00d341e2f82811822bd260d83d6038f41d9f02300622e0cab16287362c301eb35821623d0af869e218382abc0ef7960334dd986caa0ab5b5860014af18f62d100052e54ac1eca50f42)).1
private def s201 : State := .scan 2756584467 5356924160 71 3
private def z201 : Certificate := (decode 4096 (inflate 104 0xb9c1b9d13efd42676192d75755ea406243dbda52e2bda93480c7970600257c1e3300cf18b43864460604af83930c68a08608ac4371662c6cf92ac18baa0705de062c2030c6a4ae71af5872138aa3020e18e4c15df63d2e4badf89601a392374d8d7f082c42b694b8af6a760fdb1b57ebb07b54b326)).1
private def s202 : State := .scan 2756584467 5356924160 61 3
private def z202 : Certificate := (decode 4096 (inflate 122 0xce8f078f5c280964b87b162c91e48c0e5d0f1c18e521e31682ac8bd9d1e8656ba745faec07dbda52e2ac08647261057f58c19ffa1e3831ca5ec81b95e01ee3d9d1d7fe6d0a97eb75f5055f51b2d67994e2a8c083862ed0557a0e45d1e869586d584410ae3b92457e90d034cb3512ae9957ebb8368f694b8af680f3082af8bedd43005f5515e518fa55)).1
private def s203 : State := .power 145083393 267846208 19 1 3
private def z203 : Certificate := (decode 4096 (inflate 135 0x55c781879b61e0c75e9f27c1e59b7a30adf31e5c0f06f061ee8063a3f2b02352fd779d41b78f6c0780f06e861eb81e3b582ab54f655e1ed82e30f0f1e2e06303cf06f01b01e0de0c1f98722319e9e83fb930233993407ddcc36cbaa46b00ff803c0c1e3c50cf06073f2138aa30255055cb7dba81418620d3f875068a1e85c155a379d68f694b8af69eb5d2b2aebf25811c8fced929581ebb)).1
private def s204 : State := .scan 123465967443 244275741696 163 2
private def z204 : Certificate := (decode 4096 (inflate 91 0x6c7e90d034ca2395ae9715eeea0e4badf89607a61055b17dba814018325d6fc4b3d304342fd770a0671badf8868de471901f2e878e0c00e550382da4c192eb7e0dfb62b00347b46347d1e55f2000c706eb31bd3e3856d29637984503106f6ac20ded90b561104)).1
private def s205 : State := .scan 143487475677 282845595648 109 2
private def z205 : Certificate := (decode 4096 (inflate 82 0x214c6ef73f2138aa30031ed91b3ac7b8f6747a1889015da72401e2b31e18bdead051916129ddbad4620af8b183007a0dc71182bdae9628660d57c9d50556418c1aacdca4b1c18a9be5280d0c34f5649dce0c36085ab0073830db17b04)).1
private def s206 : State := .scan 3336918039 6428308992 61 3
private def z206 : Certificate := (decode 4096 (inflate 141 0x61e7c34f55834fc0d1294c11b15e7ba303121c56600158e4c1581631e00e9d8acc4aa0ae6910c3d507f7cc15cafc58022969aac72a38e604458c3d8b18e0d1a9295801cca040d59570678b387a82ab55fe0064b3bb7537f902eeeead1ec4bd94ae648600c30e231c85ac2592a58a18f63d8b165de1e184ced35592c08bdacf943e291a92c0906008a37a9a189ad8216b001e1f06ac0c6b8cf6f9db6e85a2)).1
private def s207 : State := .scan 3336918039 6428308992 47 3
private def z207 : Certificate := (decode 4096 (inflate 156 0x1b0eee5677aecf0f3a5c18613d4301a4b022c19e491083fe2592e854f5070ebfca6085700d79e06018687ff43938c5d53082b0ac61861df383c66f4620af0b1860014ab8c26917882ac32263975fe1060c2986628030cf0c7c9b42ddba817787a5eab18b8c30c3856d29715ed4ee3d133049f0c37a8c8d87630669b8dd68e81e46ac53d95190af869eab1c8c415741fc5f77a5aa00db2089d92644c60cd4528c6d594960c7068d44a108603c156f42)).1
private def s208 : State := .scan 3336918039 6428308992 41 3
private def z208 : Certificate := (decode 4096 (inflate 129 0x76c489e7919742a7a83870ded0f87f9d830c3018620d3f875068a00c8b1a0e3791aac5b22307ea19e1fa4340d320c1876b235ca7dba868318355dee7e43055d2bb8e4818ecffc7b5d2b51e9ddb89422097184cfc07422c185d4cf90246bec755b0ecabcc0031ea5d0bc90c018eb7e2592e854f5060693480ba6fbf64badf8964ba153d47c22405655db50c7eb220ecad5)).1
private def s209 : State := .power 145083393 267846208 23 1 3
private def z209 : Certificate := (decode 4096 (inflate 149 0x36f3c5ce860f4bd6b460cb9d54d89106d829e97aad073a61b1d0cf033a0c3d035852418f173c0d82ef0367616c7418324c580cb9e72063dd4e0475c6835d6507f9d9e06303af06e8170600187b90b1d067879b56ba5b27ef51e3c30af1e0038f0c344f23faee14c08386237662b2c6bd07fc4b25d0abb5a020ff3b003694b8af6a760fae958772431f3f2138aa3020f668235abd0a8cf47a1a5a040e0afdb187ed0b3b2d092ebb)).1
private def s210 : State := .scan 130429970307 257132359680 109 2
private def z210 : Certificate := (decode 4096 (inflate 92 0x31f6f694b8af6a760f84480df97dc7b3a3d007c024063cb8020c60d577b9f66821791f7ee96abbc014f4620ab10fdc83117d9d628a0c30baa076850c8a15f0d3c42255d306837006a3c9a0858ece3006d58218223aa00cc60456b0e047b162b00f719e304664d04)).1
private def s211 : State := .power 4207418397 8035386240 37 1 2
private def z211 : Certificate := (decode 4096 (inflate 111 0x1d181b938c73eaefaf62211a064d18f056b8fdba8c31832771e899824f86c286243f982b587fe0aa467a3d0d2c860da0cac0a40aaaf5ce15f0d3c427166821f32e3c0c4871598005618d12aeb02bd3818777a4c1b04155caf6ea051830eedd4cf055e5ac619118528c75381200193f00d8206b09dcbd86d6937905ebb)).1
private def s212 : State := .scan 4207418397 8035386240 47 3
private def z212 : Certificate := (decode 4096 (inflate 98 0x187863a1b9b0231b1d18600669bb336821f67c1861cb7c5ae823e6bf1496ea18331811aa7c197075403318171c067a5bd45580fec37a4a660f07aecc63cb83aa3d8b1d27c1977878f1856344a04597187aee56019e96f6f0c52478f0306a53dfc9e185d92531b3f3aaa67954cf6c)).1
private def s213 : State := .scan 4207418397 8035386240 41 3
private def z213 : Certificate := (decode 4096 (inflate 148 0x781b2cc33c3cdab082b33d77e778a303121eded297156044a4075cbf5f6758a2830dfb648579e28061f5f66c780da0b73a630c3d507f7cc1562bb2a0c0114b4c40f564064400f39fcaad4f8b03035c6c3ced9079d8886e3d9d1061be53e471db507a0dc7b00d7a82af83fe001d3b159801d4e085e6faec7ae1460c3bb7533c15796b064ced3109c1be526e9f0625ba88ccaa06af27e2c01146181e16b09649518375ec10ced5)).1
private def s214 : State := .scan 4497585183 8571078656 47 3
private def z214 : Certificate := (decode 4096 (inflate 74 0x18e8c1ea0cf663ae376f21eab15bcec396f883d057e3f5b6c14f03364c089458f93eb98f0312dd495878f03018662560180e5ead7540d807b9c4d51e6f952cc067a6f032e63d75536e7f693159e0675eaf4b753)).1
private def s215 : State := .scan 4497585183 8571078656 41 3
private def z215 : Certificate := (decode 4096 (inflate 158 0x1e3c0c3c51f9667c58de3c9dc7a266093e1b0a1890c386f2356b8e45fc4642be1a78860ed0417eb6e33a8a578c7b292b15f1a78ddcca68de9837244f0ead1e39eb29ce86133b49be2c560600e192f58187b9e931b051e18783783ccf8b27a1313efd42676101fde2f06889822ac67ac12405937ef51fe2e08c6630456efd07b2f560a045bd60f0c1bb0046c62eaa8af68cf0306ec011b92c08e53e0cb83aa1e8c2c0312d30a1ec80086f31581e67ca4ced5)).1
private def s216 : State := .power 145083393 267846208 31 1 3
private def z216 : Certificate := (decode 4096 (inflate 170 0xe8f030f0c75b79b3e045767aec3d073187836c03796f583d8b23c0c3c30bb0606f2deb01ec9b6bb5d5035601a12609a9ea7c30619e96d46019e966d58415b0d0af7062246176e7e3a3dee678c6c147c1d8c3cab15d9ebb3c7f101c3e7e4271546041c311b9744a05202bb2f7e83c253bb75a81da0238f71f5f6758060de07055807f7c78300334d078bc4a086d9f3c22803a74baff292f17d7787eeb1a4b022feb00114b4d56cc5899c6a250241e6aff08880026c5807954df042de91f4ab)).1
private def s217 : State := .scan 5368085541 10178155904 43 3
private def z217 : Certificate := (decode 4096 (inflate 101 0xf0300dd5c8f6ea057a59bcc7b328618bbe04560c450074e975fe52659f1e0f88ff00f0312dd4966f218de3c0c10d1bd90875c679e1e740679e292aa56b81bdc9560c238c8c7a050cf5304fa923c78183527eb6a3f2ccf952b2ae1e9319e16c083b7a9a0c1bd347b3c2b185de5863f71eb31)).1
private def s218 : State := .power 145083393 267846208 37 1 3
private def z218 : Certificate := (decode 4096 (inflate 109 0x1eda3797d468fa1d6f1863a0c071c6c4883135324fa180f33c62838e9b3eddd27bfc21060030cf0de5ba998d9e060fa4ecaf891062f0f0910c26a63079be2cbc88eabbdcfc844a53045c57861fda74265505563bfc01eec4ced336813c6da9e3c0c266c303fad46f730bb2e63c0c4323903565cc7aea67c58deab)).1
private def s219 : State := .scan 5948419113 11249540736 43 3
private def z219 : Certificate := (decode 4096 (inflate 82 0x3690dcc958061893218f774563c5c1bb9965604c9920c5d4f0c7a00c33c5dbbab2f173cc4b76a31b3cf0f3a02ac3c7b63d35ef6c2b00c070e63c0558601baae54b08fa3e00bb7733019122ca32af2f581be6c560030678bd752b18f31)).1
private def s220 : State := .scan 145083393 267846208 41 4
private def z220 : Certificate := (decode 4096 (inflate 75 0x1e0610c03498bf6a8fa0e552103498c0c75533f52806063a6c568730662601baae54b031d08b6ecb081a2456931606f4d0301a3f3c2b73180c68fcf0ac6f5d8c1ecf173cf0b0c7ee498b00f9aa676acf03ab37588)).1
private def s221 : State := .scan 145083393 267846208 17 4
private def z221 : Certificate := (decode 4096 (inflate 176 0x7830f75978b9f808b7759c786f0f0f2271d3c1bc06c078378303741b5611e451db5ce8d70a01e0c15e019e2e38debe0c37b7876446031f3eac655faec01b167c08ecbf5d8029109bfc22210ac144001765bc8d56ab7b990ff035d548feb778b8c797874488606f8731d0d7456fd768de060dd1e0cb321a0d1130cf0c2ed754e61cf55ec58b0c7437a08f8d3c3cdbe727f9d819a5c4fe2592e854f5070e19d4e408eaf73a27dfa84cec203fbc5c191281480baaf7731834feb220dee647f07daa573f07d3f08)).1
private def s222 : State := .scan 54696439161 105033977280 47 3
private def z222 : Certificate := (decode 4096 (inflate 95 0x30f0c7437f106039401edf1161b54ac075537a60ab0be2c07501833e10b5924669000e2ab05edd40a061f141ec09d3249ea0e38b15ec58b0c0066c982ea81b924460ea87ac8139d44f761e8c5a4c33c2dd4cc030d6c52f4e89141a191c85dd9811386fb5560c93181ebc0)).1
private def s223 : State := .scan 58468607379 112036242432 53 3
private def z223 : Certificate := (decode 4096 (inflate 83 0xc3018b4fbe16b2b5c1e2969d49ba7c06944473ca9924f53deb0180f0e06cf17b592ed9305d50358d1a0d2d88356045fbccef956085ac18018f7558b1588872b805888cdc31a92c41b32561ecc501c8952af365b6a9635c67552c1ed56)).1
private def s224 : State := .scan 58468607379 112036242432 37 3
private def z224 : Certificate := (decode 4096 (inflate 111 0x1d1f96b387af679707a5778d0c0c51e0d71c6c01785adac311b07954adf972ec3cf59783e41eee939e95aefb9471569b9d061860780af2d74507c00ac0c88508ac0c1849bc6d52b01d54de982ac2f7263a30f018bc2fed7fe558ee75a867c20eb3e184b621532b39efc3187b073eac96e54c11497aac18f6fcaac3f00)).1
private def s225 : State := .scan 69785112033 133043037888 43 3
private def z225 : Certificate := (decode 4096 (inflate 109 0x1e1e00e0cc7b78eeb91ea44c87b0230cfa519abfc08bbac066c9801833fada73a89eec014081d07760f8b20267405600cf4b3a9c08b186964386f6445d72c328cd5fe2c5613bba4e0cd9305d56431d7277cab6160cf18600c5028c88cdc31a92b21ddd5b8e71560300c49e4c5606448b0c798961803756bbcab6c)).1
private def s226 : State := .scan 1886084109 3501132576 37 4
private def z226 : Certificate := (decode 4096 (inflate 85 0x74f3c343478e5bcd6f78683364c089408f53e898618799430de0adf2b5861310c3de9b12230443956081d066f2a56678b06063c05600c831826f0cc1af28c300c49e4c56837bb5c583ddd156008e8606f3906bbe00560307aed4090b54ad26)).1
private def s227 : State := .scan 1886084109 3501132576 23 4
private def z227 : Certificate := (decode 4096 (inflate 115 0x5cff6b6b58053c306f495332430b857878303019e1837de9812260bbc3c187852436de8c2c5c71b945de046170a3c1e3d70af5d50390b05f56bd7396486f2b06f8aab060053caa580f4df042d9ed62ef3c621eb2437861e0c743a79e0de3c598b579fda32ae1e0c3c1e2ffb59ec181e571bee5e892c08aeaf5d97e02b743ba98f42)).1
private def s228 : State := .scan 104538164787 206624217600 131 2
private def z228 : Certificate := (decode 4096 (inflate 105 0x10ada52e2bda9dc7a266060cf2405b37dfb87cfc84e2a8c0838623606cac80ae6bb6a00c7e1fa4340d3288c181861b6480b82f773180114ac73a27dfa84cc1f00901ef2f1e8531bbdcfc84e2a8cf80481e95e89b1aa9a7aac1af1055818fc3173d4155830f601a5503560039c378c2c0183037959eb5d)).1
private def s229 : State := .scan 111747693393 220399165440 109 2
private def z229 : Certificate := (decode 4096 (inflate 100 0xef73f2138aa3020e188dcba25029015d97246050e43dbda31a3e8f94c10b84fbf44371ece8830df29f238e49138de074f55830dea3055a87f17a0dc7b00d7a82b12c73be0f1b8b055618223aaa81857be4b0e04180f94960c01890c2706b018062b7252b478628f84200c3dc8e33e1104)).1
private def s230 : State := .scan 3604764303 6887473920 47 3
private def z230 : Certificate := (decode 4096 (inflate 105 0xc746065de1ec1b1d1f4ec56636f56821fcfced700c2957184d20639f82b5a45499466a7f9b9499a7c1863a061f148d4960489afcf50cf7982c01ae061879d18fcfacc0eb031b6dbd393c59e5111b32c6db703cb8181c560a79eb362b01b721e3dd64191cb79e292aa581be6c5879b187a5975379ed56)).1
private def s231 : State := .scan 3604764303 6887473920 31 3
private def z231 : Certificate := (decode 4096 (inflate 149 0xf1e5e1d0fd6dd647906184f50dfa0c4720abc67ce8610d034ca230606723146140a3e0120581fd760c9ff3f2138aa3020e188dd0cc13701dea46ab66c88ceea85aad875c90b7819731ec09e6ee661e062ef0306eb3641e760c198f0fd21a0607c80ae93dff1e2798f0fd0df29821651eeeacccbaf7d63667c837ca060074ec5319eb042d97d7728cd698303782ac2d678c3c386f51580325806ab160c11497aac18f67ac113f00)).1
private def s232 : State := .power 189724437 344373696 19 1 3
private def z232 : Certificate := (decode 4096 (inflate 141 0xfcea7954b4d8079eebab5bc502867837a4a7a9f1e5c1e50c1bc3d0718306c0b0679be5258b50181ae0b4dd9ad220c30c0f0165488c0c08dbd4c2bd754c1606018c3d839f7148860c3834b752b19241e67c555832ac81e3c4e1a31e034649071831a25084f40559117b3d4b6d58b1593ced71b3c7a5bd60780c1b6180e0d11d4969cf24605872138aa3020e188dd0cc17691bbec63f8b15c4eee6f9554ebb)).1
private def s233 : State := .scan 4363662051 8264968704 41 3
private def z233 : Certificate := (decode 4096 (inflate 103 0x78f030fbd015c8f6ea078f1c80aca8c0cc2dd960f6cf165074393c98b97987448c7c9561ef000cd4528c6d59497f581e854d4d13eb9f9c31a9384f860c68e2a980fd6db3cf0f363a06d85603bbab3cd2aa7a07418601a4c5677aee0edeab23c070e60cc4b28cab87a4a8fca958783d759edad25)).1
private def s234 : State := .scan 4363662051 8264968704 31 3
private def z234 : Certificate := (decode 4096 (inflate 124 0x3a30312b06b85d91333d455667b779cc198f0fd21a0607c80b24fca0f1ee869975e0c315ef91aeeec7450074e970ded00bb2a0c07066181e02ac19b65d53055a9fc03d70a0387cfc84e2a8c083862372e8940a405765c918d138de074f109c3d6ba5711db5c6c361cb68f091bcc158cfdf3c1e114b4c4255036a489e2f2a31bc60674780e54cf8b158fa55)).1
private def s235 : State := .power 189724437 344373696 23 1 3
private def z235 : Certificate := (decode 4096 (inflate 116 0x1e98eeb277844001146f5367ff61baf6525fd2065df061830e231c80ab45f8bc8656049e836175b14bd2ca8c0cc2dd96f038d8f60463630f5c0c3ec4f50cf7a8abbebe78cf47a1a590c1b411a064d1bd0591aac5b2279b1b094eedd6a31057c58c19fda742705045ed7d8e81e3ea23206b3160c0c088b187b0230a05d56873b757cab)).1
private def s236 : State := .scan 5502008673 10331210880 31 3
private def z236 : Certificate := (decode 4096 (inflate 159 0x7878f74341a4e06891583d4081b1d00c3a7d0f1c188d53227480641860c14f54646d5b19ee6fd7d9b1e0305579bf171c694899e7831833c41e82bf244f095ee487655e601875b37c598324ad8de72037b998787b1ba3fed66305061bed7263d07068647216baa30f3f8e7460c780649f0cd9e7879b1d0fc07def502838e2ab78f79c80fed77d1180614b89ea4fd2431c3983312cda8307b953303033a12018d1f47c215794cb33cf75365ef51f0041b557b31)).1
private def s237 : State := .power 189724437 344373696 31 1 3
private def z237 : Certificate := (decode 4096 (inflate 95 0x3c221079ea1aac5703bba2f90952bbe60c1ecc4ac1883306628bdeaa96f39a19826e18d497af23061c1e7b6c2b01f1b9667ca9faf7f7bc6e07ba99ea4990953307abd9895807076347202bda9062571c80b16b8d52b18030379c9e960181bce43c3d77c010eb397b3e5eab)).1
private def s238 : State := .scan 61280993151 117469694080 59 3
private def z238 : Certificate := (decode 4096 (inflate 103 0x329837b78ae752d8835610d9920c266c303c0d5a4f6ef1f64c17540d6346b0ca030617540d580694608ad320c4d8b03de01580787ba2ada73ad6c507b022b09ddd17c3e78bf799df2ac10b58062191c80ab0033cb61630d13868de06ac9747273882b51f0ded55e6cb2ea55801bcacf403cb753)).1
private def s239 : State := .scan 61280993151 117469694080 41 3
private def z239 : Certificate := (decode 4096 (inflate 120 0x1f94306f0f1e0607b0603caa8d923050f4d92c08acaf5de0379730f90644033d2bcdf726181e72ab9d18c181e80bca45480f4064e1ea68625ecf949585ebb03a3cf0f17a07f163d2fb7d76008e2a98d22a400280ac57dca28c303c2d85228545254ac9ffd836d63dfe5580fd7282bd118a5a744560bdfa5b106ac20cd3e89c40f4b7a8ab0fb00)).1
private def s240 : State := .scan 74182254867 140963632896 43 3
private def z240 : Certificate := (decode 4096 (inflate 88 0x31cbdd16301e6a7f9b8b178bebb01e1e1c37a8af68c069466aff162e6b0011b94060c2ea8c32244308872b805888cdee8b08923cdf16300c01913dd87a30ac47b778f13868c7805ebcd0fdc06891583dc9ac0c297ed939ee54b087306626f2c0f7b925)).1
private def s241 : State := .scan 74182254867 140963632896 31 3
private def z241 : Certificate := (decode 4096 (inflate 124 0x3a7b2ccfec0dd5a079d030674276c92231c9caadef1088c7202ac88c98b03097ac03caa60baa0ab1a93dd78f1701823b2a6058c070660688aeb7774df3430d4968bebbc3c386f1856b3dba8187c52359e2b99ddd5899da7df517248819b26044a2c8099b0c1f024018e38ab06bbe08e3c69e0c1ad8a46a25166cc90c281e3d146f649df2ad8597540d5b26)).1
private def s242 : State := .scan 93534147441 176204541120 31 3
private def z242 : Certificate := (decode 4096 (inflate 139 0xdbc7b604ac3d015b07dba81460c3bade8c2cad6069466a7e1ea8aada73a306ee659581326480c89eec3d185623f17441831a250240f1e8b9e404f662636db562c70b6b9d0d329a37a30da7eb6d872da3d8a63022c17d772ed93003067a8ab09f72a5c4e1a378c3824507a5fb5603063472731e97b1d6fc02cb8e23d50f4616d46da18679362b550c3312dda80707630f6108141ee4f7422b00f1131)).1
private def s243 : State := .scan 3225315429 5873484704 31 4
private def z243 : Certificate := (decode 4096 (inflate 91 0x3c5ce8cd930222c6cac08aea7ca41e67699b409e32431d1060c68940943241843431a26ddfa4e31754e635ee92958f10d88cdf06c0914ae1340567cc183d989825709a02adaf723181a4c59dab01ecf52dd08b13b0c73163528e2dd54c0bc37959e80796dad26)).1
private def s244 : State := .power 11160261 19131872 17 1 4
private def z244 : Certificate := (decode 4096 (inflate 164 0x3af036cf2a9e6fc6f0f53436c780ab5c6de7a978f6b170ba9ccfd6db3c7b7093159cfbd41830c71b0f06d8679707a576ee60bfa72cf3b07962ef3c0cf783170b853cc3019e9676b07969bebb03c159af73dbe9587a7f39e4c637d3f0f7597853398ae57e2c011b9444a105623bbaea306f5341837a68f66302418f20f336181e30bea34263728c1ad28c0c8318c3d01580c18d26d15318d1f41ca95ff506498c0f59b165f67c9c448ac1e5baa9987a679e96eaa63ace54ab)).1
private def s245 : State := .power 4877034057 9183298560 29 1 2
private def z245 : Certificate := (decode 4096 (inflate 141 0x3d77f9c3cb5b58303caa5b5ae0d2d30a1e06f4910c267405594e7513868c6d85601f2ad8801831b32560799e60aff31efb53b8f44cc127c36143121a24cc0d0e88b3e1104901a43f8d8531bbdcfc84e2a8c00c7b646ceb1f9cc60cf17fa60af17ef9e30ff541cdf0430cf832e170a3290008dc9604a9b6bb3f8e14652000def5b8ecad87eb6ece1e0c30e236658c90ce8fe558216b360448b6d58b1591ebb)).1
private def s246 : State := .scan 151188055767 293865553920 41 2
private def z246 : Certificate := (decode 4096 (inflate 101 0x7831c1badf8964ba153d41d1060c063cc246ab7abf5b798f0fd21a0699060c3b591ae53f6ebe707270c8e40e0ae0b18f0de0cd452bc67a82b8a447b0f078f0c3cd0c26d022b89f1a674783c792c03598bf79030c7840f06186c1037848862ea5ba3fce18d4a7ab23c067b5561ebba79ed66)).1
private def s247 : State := .scan 4877034057 9183298560 41 3
private def z247 : Certificate := (decode 4096 (inflate 113 0x30d6f155a8f6ea0519119bdd156839d18e1cc198966d50631cbd580cbc2b73ec6c030d9f2d1ec58e93e84c6c0d56384f980c68fa0e54b33eb650283064d930c7ee4a9590e93c95f6ee9ea0f727ba11580790952dea5491e3dede77b918e1cc785ac5de1e3dd01580c8916dbcb75ecc4c10a9b27954c095cbd58c7a69edb742)).1
private def s248 : State := .scan 112171783311 211598504320 31 3
private def z248 : Certificate := (decode 4096 (inflate 105 0x75e7530d2cff42d5c2f6ea3007870359993248861ef4d8910c35b14bd3a244300c0626c5801ee655035c549e769aad58be5f5dc18610dfbf25fb3a95cbd6f03607568f1c8c2bc9f728dca03061754619122c2c370481430c5d54dd7688b1098dca306ae07e2c070e6f4e4071c55ca9806176bbe0131)).1
private def s249 : State := .power 212044959 382637440 23 1 3
private def z249 : Certificate := (decode 4096 (inflate 126 0x33abc7818061353fcfa1dcc5edae5000f7c2d564b7bd31872dcdc08b3acfd61f3c60605224c8f37fe55fe61faa996f75e7501987ab366da81e3d146f036c4881913868de06b2a351060c689420ad610360bdf5170d951ed541ef50c18ad985d53945bde20068749e4a5ba9961ec631e3de1feac1408b7acf3c1d8d1c80b30c6cfcec05581977fd8f63781ab1f539)).1
private def s250 : State := .scan 6149303811 11479123200 31 3
private def z250 : Certificate := (decode 4096 (inflate 144 0x78b9d0706969850f185723f17098d81aac58bc81a5c379cc4a10638a30c0f01568bedd7bcd4fc0360a8ab59edd40a0f956085be31fc2078f5c28c18599a324938328b9e70efd798061b3cf1a92b21ddd3783d017f52a48f1ef6f3bdc8c70e63c2d62ef0f1ed8f0b580c26a6f3d379ed562c032135b9296ad5e885437047aaf86fcb5780172d4f7a6c186f3933dcb75f63787b7267b96eaf0c1759e960f55eaf4b742)).1
private def s251 : State := .scan 212044959 382637440 31 4
private def z251 : Certificate := (decode 4096 (inflate 69 0x1e01d864cf3ca2ae772f6f2c5d72f5801b212a58d48317857f4c067a56ba95603854d8c55fb0c99e6ee630f0f6de9c99dba861e7a24c80679553cacad2cd8eaa59ee87a9e5bce40ebd2cb99eb35)).1
private def s252 : State := .scan 92663647083 174941837568 29 3
private def z252 : Certificate := (decode 4096 (inflate 113 0x1fb41801bcaf43ce8c60198b02bc0ca3830c6d5841f67d3f066a183c02b05efdd5a3de97b46838c0c360564497b292c8f9db707818061dd6f590d75c006ec011bb316759f287c5235662b89ddd17c381acc5fbccef0f9e2b060071c5550206b4a93cd8127065146f6461ce9818e9b15a1cc780ac1ed252b00ec3e87bc05836c)).1
private def s253 : State := .power 11160261 19131872 19 1 4
private def z253 : Certificate := (decode 4096 (inflate 144 0x7baa986cf2b0f7dc781faac3cf1b80c26769884aa06d491032270d18f00c93e0c41d8d1c80b183dc9561e0c1123795a4c5bac862560c9b15c5ebbfb4186f3933b757a607aaf4b7429e169f87b63a3350cf84164bebb1e0625b4c1bc615c4fc5c1a5a6143c615c8fc5c263606ab162f20383b1a390166cebc72f585e38aab0f060312718e7d6b520c4ae5eab0bf820080305d97d528e2dd54c1759e96f0167b6dd4ab)).1
private def s254 : State := .scan 256686003 459164928 29 4
private def z254 : Certificate := (decode 4096 (inflate 80 0x7f60c70e63c2dab3a184d4bfa4184d566ee61b5a4c56cd9bcf4ad752b5c1df0f5bcaedd43062f0d97b985d72f5587b9a1e3dd015df5830de72676ea6061352cb8d9e552b0796eb780ac0c0de599edb6d59a980f5ba0f5dfb8f5)).1
private def s255 : State := .scan 11160261 19131872 13 5
private def z255 : Certificate := (decode 4096 (inflate 95 0x6e0f173cf1eebb0787a5ec367cbd82ef2b494ad800306eb30b7aec300c7461e5cebd52c92afb939ce986cf2a97b580033aa95aea8c2c8fada3f954c2fd35bcde17731ef25709a02adaf6e0c4ae5eab0bb778f9959dfa6b3147eb93dba1eed7787b3d2dd557663b551f00)).1
private def s256 : State := .scan 859340097 1635775056 61 4
private def z256 : Certificate := (decode 4096 (inflate 74 0x32cc30f018f7c9567627a867bc0d60f063a051e6fba2b00c067b15efccf80158315640b8e3606ba2c1e1373d2d2d606ba50431353b1f9daea5583254b00faadefc81ec20c17f9a9803003dccbd872f601bcad25)).1
private def s257 : State := .scan 859340097 1635775056 37 4
private def z257 : Certificate := (decode 4096 (inflate 115 0x18f03177878f0c177960bebb0651e4c6f8b15c9ebbfda0c0c0d70cf10b240c0626ca99233e0c18d12c6490719d4d0d7aa0e15bd3929bdf903d754e4273a3c18180cfba322446170a0c063d8418226675ee7d583030baa30ac0c03c1ae38d818f6de8c2c036c743619efc02c185c2830187d57b0ba2b25c0c3dca958317542dbf08)).1
private def s258 : State := .scan 1015583751 1908404232 43 4
private def z258 : Certificate := (decode 4096 (inflate 174 0x36c7437f1071a880026c58301ea0ab5a90c1e01818a3e00fd925a6212a55bae7463066a19f0238cfa270d19b6dab162b002ab252f37d7706b4c42e8ab65cea6769f7d90e6f7e44a01f002c30eef162c032519abfc08ac6777562676937c58b9ac83061ed9e434ef0f9e2b56954c175e0d6107064b21c378c30a446140c3e291ab31ea7d2ed930225162c19e16b00c4430f7a6c48a0d2dd4cf0b06083f315aea5bc2d58180052e270d1bc61613797b00de5692a0181ba0f49bdede9cedf7588434991f08)).1
private def s259 : State := .scan 1015583751 1908404232 31 4
private def z259 : Certificate := (decode 4096 (inflate 151 0xf2ae7c03d950cf060495cb2430b8e3728bbc09c36d406f22667460dd3c07982c1871b031e186787cb7d7607a8ac20e3179dac60c307955eb241e95b3dc7831bf735ab4018f6de838cd8c1b6781e30ad47b750c1863f1e8af061b562c5703bb9828747830c71b8746c1e552b0607b292b07830c7e3e1a99ed7948a360f2a95806d52c0f652588483061363dcfa27e388c94c70697b01ea5b6ac5a1b2e8318f721837dd15831757ac7b26)).1
private def s260 : State := .scan 1328071059 2453662584 31 4
private def z260 : Certificate := (decode 4096 (inflate 147 0x5d81878b8e1dea839857b162badddd1b87520011b18baa06ac8983061a22b00060cf801580eaa82abfa77bfd75c199e2bbdddd4b184b75119d74a53324066c9801833d457346838c1bde9304fe1d10c3de9b122834b7529e81ac0c1e301fd8f75346558ac0c7ba1bc5fea8b9a4585d6c507b16364f81913dd87a30ac47e2c186176baa0741c7722e8ab7be2c186785aac0d3297b796f0b678027a861bce65eac0c498b742)).1
private def s261 : State := .scan 1328071059 2453662584 23 4
private def z261 : Certificate := (decode 4096 (inflate 185 0x74f3c0c2bc1ba1806c30f40d582fb70dd1f060c1bc1ae1403c18360982ad87654181a1d2b0f4e42322a7e08b6df5dc1a23148d44a105683ffa02ac180f65256060c364c088b1b2b025cc927bc79aa19ef649dc6a256c98c08b27b583c5d4b15e1e0c1373c1bc1807e3985d5055783f16181ba0e13ef5582644606046e65346f461b522307a8f56406696ecb063c060aaefa9e19f2e1833caa84af447bb759b408ac37774df35a60c0de60ab25bdf91066181e02ac18185d4ab3d4159f2e066167b6c403795aea9c81832ed75461be55)).1
private def s262 : State := .power 1796802021 3271550112 29 1 3
private def z262 : Certificate := (decode 4096 (inflate 94 0xe9e56b9d3cf1460c502ea9c9e71ee38f764c36098322c63c034a334309b408b5ac0c51267c95951831119bdd161125ec58b1a40cbbe5ba8a518dab292feb213d5cdc58b1ac0301a3e838e405591f41caa421e552de06cf3cb818707a02b7e7868916e80b0ad2b5d539)).1
private def s263 : State := .scan 78121827 136314588 23 5
private def z263 : Certificate := (decode 4096 (inflate 83 0x79a2f730bb5d4ac0796daa636f4e43e7819b7a0f33b4cda04f19230e0fad6f591073a6049f98c69295af70a86e08b56aad2a982eaa03053d9b2b3d66b3c2b00daa8f2aa3cb0336f44eecade980cf4ad752ac78f69318daa6f0f3d4b255)).1
private def s264 : State := .scan 78121827 136314588 17 5
private def z264 : Certificate := (decode 4096 (inflate 79 0x3c57a9efe2f76adb6ea1d1e0d77c010e9e3dcbd61774f3de16ad71bd4de3c1e3d4cc3033af1e060637ca1f148d598ae277756e0d0c8e42d9f162b1e19e06be4729a30bc30db6d58127a72063c33e5c0cbc2b5d539c44c4ced5)).1
private def s265 : State := .scan 10390202991 19131872000 31 4
private def z265 : Certificate := (decode 4096 (inflate 73 0x15e3c0c6c61ec21c6eeac830f15985ab0f1cd0f5d182e367cd9001b6bbbd77122c1edad56300c5c0c01baaceedd40f724a8060af76ab031d4d00375703f160f37ca98067552dd54c0d7165d4acbb958f300)).1
private def s266 : State := .scan 12577614147 22958246400 29 4
private def z266 : Certificate := (decode 4096 (inflate 109 0x75e0dd3c0c3c565ef0356f980679703018cf550c90c67a5c518067a59b561058301e99122c29867858894d8b00c1eaf76ab0d1182f6030c3d4b579996e4eedd40a1a4c875bc0d86fc9f44d8d25300c18cf52bbbd771e0c4d9d77e60cf17aea9c8053caaa030321992f5a862ea55801833c2c1ee5ecf2a98db742)).1
private def s267 : State := .scan 546852789 956593600 19 5
private def z267 : Certificate := (decode 4096 (inflate 96 0x3a7b2cc759b79ea9b773051f772e5a87a8f81161eebd71dd99b3a89b7a72a7f04186e8f1ec20b0f171b7a54b00c5cf2a56cdba9583d75dd158fd2a99d1eab0042a1b2a5ed483127e62b7eb6193185daeaa6c186f3933b757a607aaf4b742403d9eabd2db54b01e7acd52a55)).1
private def s268 : State := .scan 546852789 956593600 13 5
private def z268 : Certificate := (decode 4096 (inflate 98 0x7aed77f9cde3d2b23d767b619e5c14070ce86e9e8e53462e0bb2c5d9562baed66de0db3c0d2f5591edd7306b9d063d841d77abc1ea181aeb0bdcb74061ebaa16b00f5e1aaf730a3c0d264033caa6063c2d58061e061ef31305fcb031cfb0e64db6f4e40d882b00cf4ad7542d6ed5)).1
private def s269 : State := .power 1594323 2391484 7 2 5
private def z269 : Certificate := (decode 4096 (inflate 124 0x1e3cdb87b5baf5de5ec6d5caa8f1e9587a9e80acecef07b079d35c6b7c616e3f03aacffc98b9d763c3cb85787833dbdefbe78a3f2cc30f01aef1675bb997262e1ed6ebc78b9de35c619eea6583dadd78f060af0f06f0f41c60c692c08c52433a79e717834301ae143d9026f730b8e3728bbc09c32461c6e5177812035adeba2ac19258120f1b42773b1f4ab)).1
private def s270 : State := .scan 3875799213 7231847616 31 3
private def z270 : Certificate := (decode 4096 (inflate 113 0x12e31833514a31b5652c5afb783033a9961e30f8a00e0cc09b408aee77730d9f571e51e1237982b19f6e88f543d185723fc1e7ab8f5df022cde6131b9460d6946300c29637b79df7d570f1eea6769264304983d9edad5631b3eb4ac7818e1cc1b62af7abcabe54b56a9f81b325717aec61595531e62830796daa6f07967b926)).1
private def s271 : State := .scan 3875799213 7231847616 23 3
private def z271 : Certificate := (decode 4096 (inflate 147 0x1d7ae741ccbaf1c8c33a45e20360a048d924430f0e1bd455a4fc5fca1f14c1ac0c1125eca5c7943dd9e1dba25bdccc3367d5c1947b12f652b9b6b82360692ac6be19e103c7b7018599a32433a3c1ffbb6165cf515c549ef0f8681a651183033918a30a05011d83eb6b03067d76405903db5c600fed3a5f6875bde200c964386feb59bdcccf031d1060c689409435f01c3a4f252eda9812718baa7231478f5de552b60dbe55)).1
private def s272 : State := .scan 65888586621 123343178784 31 3
private def z272 : Certificate := (decode 4096 (inflate 90 0x2e361f5f66deb43eeca8c18c3fd41818baa60af67ef8c1bb0046ecc5753e3689336183e2c5623dfa1a189b17ed5063181a4a6086cbd579b2db56048f1e0c29713d49fb7e8c8601b0476aff7c3d6f2bdca6a9e80acdbd3f875015df5b0c9a6a809aaf4b742)).1
private def s273 : State := .scan 65888586621 123343178784 23 3
private def z273 : Certificate := (decode 4096 (inflate 124 0x3dd9e1571066a4e597be672f4bc0fe2c079ad341d9f043ccf8630ff541cc2bd821c67d548a00e0cc037ca4b3ac01e1e1c37a8ab49f7299da4df164018c186143c2e377861dde525627aec1ef75d9e1e28c853180f036358cf030a55c61348bc5a077b0cd69a0ecf9495caf8d0c4b751199540d5e4fc5d53917455bddba81879866256833d4b2ed75461be55)).1
private def s274 : State := .power 227988189 401769312 17 1 3
private def z274 : Certificate := (decode 4096 (inflate 135 0x3eae93773050e9e19d08c0f1ee1eea65b6f1eeb23c1e0dd3cf06066cacc3921806f4d43ce8c6d530baaed0560489fa5b61835c71b0f061879a181be5f057ed718d1389b1aac5d41d7aaf92eb7e2592e854f5074418301bd3091adcbfe09c7fe878e0c7290f0191b9ac6188de074f55834fe1cc7985a01322783c50d7ce0e4ee90556bbedcf08a0029460e4ab30b99404d4b753822af1aab)).1
private def s275 : State := .power 4331775591 8035386240 23 1 2
private def z275 : Certificate := (decode 4096 (inflate 145 0x17f5719f8483725621fdf7f6f4dec7b8c19a8a578ff2ab25ce8c1d5cdc58b1ac01c1f5bc95683f17079ea1aac5703bba4206cc9606135304d53d185f6c03c78aac7202ae77dcbfb4e064da085c6faec1830877b556abae7ed0030a578c7b0434cf8312da60de30f4c7b86e1d40046e4b0254c906110e558206f0c7a018707a02fea5491e3dede776ea32ae1e3dd4cc12b97acdbc3ddab051e555e3d4ceb36b5996ebb)).1
private def s276 : State := .scan 4331775591 8035386240 31 3
private def z276 : Certificate := (decode 4096 (inflate 75 0xf0f2e06347d1f0855bbb1340567d6c3269b18f1c619896ed46f0f1eeb36f1bdba7f0ea02bbea78b98f5df0845bba2e18e62c6a5cd97afaa51c58b9d54b177c211e3d70a7954cf9aa0c19e8379587aeb3db6dad26)).1
private def s277 : State := .scan 82303736229 153074107872 23 3
private def z277 : Certificate := (decode 4096 (inflate 101 0x178549e6c6a70335269cb9e5c2801852ae20c9ac116b2430447aa3d8b166f306304de19835e51807079edb0ac180c4d4b07bbd2bd7ad87ba0519d986fe56c1ff00f257060c6a4e07e76b9e1f0dc11ea486785ab5c6cf83b1a39395befa5709a02adaedd40a0c31cc58d4a4a63679edad25)).1
private def s278 : State := .power 227988189 401769312 19 1 3
private def z278 : Certificate := (decode 4096 (inflate 105 0x1e018f5de552f9ed60f033d3478f79e161e7405597d587e1eb80614af1de9565bae33e1d27929bb7e838518662729219e16ad7053e0e6198c08e73eea4cbae0cf495d2eee8cdc651835a51a1b0c03608edbf5e55c3d2a567ce135bf6bd6b9bcb9ca956576ea050618e62c6a5cd97ab07a9ba996dd4ab)).1
private def s279 : State := .power 227988189 401769312 23 1 3
private def z279 : Certificate := (decode 4096 (inflate 102 0x78f531b5a5ec36f2dd190c03608ed6d7781a38aa6cd9578f36a96dbcde9ce753df6e99edbcb79e1624c63634ae1340567cc18309a9d37eaa58a30c15b1bdbc6fe03c5247b9f56fd478309a9d2da9ec424ddcc30db59e6d55e37a727878af2fe5ed23dd6f4d3db79eae3c6fc5587b3dcbd8f39)).1
private def s280 : State := .scan 56313082683 105033977280 23 3
private def z280 : Certificate := (decode 4096 (inflate 108 0xb9d7aea68d73f68c89e60014081b0ac63cd97a83031754c15ecf6ea325db26044a2c7c9f6175ac6cf182266198958060397ab5d5185c548f6d678b9d0787870dea2ab49ec0790d88cdf06c091614c360552c7808f2c3ce9713868c7805ebc9e187079edb0ac07c68631d362b1bd76060f71559571e3d7b925)).1
private def s281 : State := .scan 2963846457 5251698864 23 4
private def z281 : Certificate := (decode 4096 (inflate 63 0x7878f14f40586cf1ecf0b01e6f3d4b7423031861ad8a0f62c6c9f065c70e60cc4aeaf5dee47a8f1e061833145e3479772e8f9dae780d65ecf59b200f67a56bac3cb177cd57b35)).1
private def s282 : State := .scan 38530003941 68300783040 19 4
private def z282 : Certificate := (decode 4096 (inflate 79 0x1d3c336f1e067422b83d760f031ed8ee0910cea6560f0f53e83ae3da48f6952ae3de8b0c990ead752c5d72a5580e4206933aefcc19e22ddd1d3d2b5d53900306788bbf30678d37745e5ecf80205daea6f4e400f67a96dad26)).1
private def s283 : State := .power 17537553 28697808 13 1 4
private def z283 : Certificate := (decode 4096 (inflate 97 0x7b1e9fcad7b078f0ce8f8030ddd5979b54ac0f5d81d79e8063d4de3d8416dbd0778451860170a0cf00c33aaa0aad47db8786090eac3d642ce3ddfe7958307a5b6ac08ac0c7bf724a6f1e18c7a5ed20f2199540a78674233c05a6fa61be9565f4fa7c3cf75bab5de6756bae5eab)).1
private def s284 : State := .power 298138401 516560544 19 1 3
private def z284 : Certificate := (decode 4096 (inflate 67 0x6eb3693ca2cdb742406e860f69a961ec3cb8ca2250270efd0790952dea549f8ab5df002b47d07060c6a4e13e6f1eeb2f173c2d7b5278379ea9ba115bf6bd75347605b67ddd47945ba796f39)).1
private def s285 : State := .power 5068352817 8810227056 19 1 3
private def z285 : Certificate := (decode 4096 (inflate 62 0x3c0f3c0c5e35267c2102efe98324c8f2dd0907bc79b6ea68f834b69837a8be1fadb61c1e7a86ab15c0eeeace7554ba3eb6ecf264f5bc0eb36aaf0ce8f97b26caab1ea796f39)).1
private def s286 : State := .scan 17537553 28697808 17 5
private def z286 : Certificate := (decode 4096 (inflate 41 0xf7406e80c7b97acf743f00bb5d7f60f37966db6db59ea5b6a9bd3c1e7aaf5d7f6bb994b0f259b7994cf3d8f4ca65)).1
private def s287 : State := .scan 42633791343 80152977744 31 3
private def z287 : Certificate := (decode 4096 (inflate 100 0xbb30006c0830071c9834ac6f00c45f6758cac11a15e787ab4006bc415b5227803227bb0f461588f6ea320e619e16031352c1eef4ab0f1e25ba88ceba5299dfa30312da60dfd6137bc36e328c1ad28c3c8318c3d01580c18d26d119d78f141e4254aef98307abdcfb78f033a120dab31)).1
private def s288 : State := .power 2507870079 4452943208 17 1 3
private def z288 : Certificate := (decode 4096 (inflate 119 0x79e6c36f1e9787d6cdc1e3b55c5487bc28023c792f63ab03cad7542d6e9ee6f7628c0ab15da72495f046331811cb2fd7beb1a25297057830069975e0c315ef91aeee61c30014f89408c1619321b2b0439491eeb83eb6d9e797074b55f2dac15f1631e55228038331ea2ab19cebab478e7aca73a6180e0d0c8e42d573b01ca98eb7a8b876139)).1
private def s289 : State := .scan 47649531501 89058864160 23 3
private def z289 : Certificate := (decode 4096 (inflate 115 0x3cf9d3ea0f335a6eccda087d9f6cbd41818baa60af67b778fb26044681035ad1ac32888d9b8e033d2de60bca90dd071eece326418d1410ae43afb7bb06086e64ac038919e30b36c3c51830eedd4cf056563dc1d5a3de95693d80f21b119be0d8122780c0c33c2c715561e3c31a3e83952ccfadb618f030c198a2f7b01679edad25)).1
private def s290 : State := .scan 57681011817 106870636992 29 3
private def z290 : Certificate := (decode 4096 (inflate 63 0xeb3cc6f6cbd52ab22ceb98e30cc4b76a78b8e1cc785b5761e793c94c55f63a0e5eb780ab078f79e161e2e387306d8ab7759c7aea55b9dbabd71ee8cf6e3d502b2f756bbcab3c)).1
private def s291 : State := .scan 2507870079 4452943208 23 4
private def z291 : Certificate := (decode 4096 (inflate 41 0x3cab87c2edd98985c6d9789f5b3b558035d63dee0f5d72a63b55011c67954ceab0037959e81e3dd567a56bacf255)).1
private def s292 : State := .scan 32602311027 58206329076 17 4
private def z292 : Certificate := (decode 4096 (inflate 88 0xf3ce4e3d2b93d763c33a0f105747aec0f60581851e552c715629e060f2900c92958070ca14d8b2e171b3c30f6065590e833d80e746f2b3bd779b2d5aab50156001833c3e4922f2f5b54a38b7a6d6a80b0b0c7154d99d30f109e6f5343cb7552c1eb36)).1
private def s293 : State := .scan 192913083 318067372 17 5
private def z293 : Certificate := (decode 4096 (inflate 73 0x36f55c3c188ddd1653a8e3767418bc2bfa7e88d448ac4f5deba7863a1160061833aa9787d6cba99f359aaf000c67a9a2bed54f5d9803756f99ea8d73af4b83e76bacf4ad752dd02ef2db54c2ef2cf71ea65)).1
private def s294 : State := .scan 27586570869 49015856064 19 4
private def z294 : Certificate := (decode 4096 (inflate 108 0x78f5de3c0c3c51e3d8417b487b60a79e2ec0c41dbd4dd4985ce9f71ce98c3d2b21efd279336efcc19e58216b00c33caa609f81a4c5617aef36567a9635c5b6adb13c1e873067858bc80e0ec6ca97ad460187ba4a806347d1f002cdaa0cc198a2efcc19e1f249129b18036d63d9e95bb558006c0b36a96dad26)).1
private def s295 : State := .power 1594323 2391484 11 3 5
private def z295 : Certificate := (decode 4096 (inflate 72 0xcb36f741e7aa7994ad73af4b2ef1e44956ee60af2910660a7a06e1ae33c32e063d82de07c5b187c47773050eb785c9f1063ba37cac7bb3bc26c8095830c753356fd580cf4498c0f59aaf01e7add1e964ab)).1
private def s296 : State := .scan 352345383 602653968 19 4
private def z296 : Certificate := (decode 4096 (inflate 59 0x186eab23b750cf707aef727a58030de5ed2061bcadf37a078675e9837eaa5baae647a5c5486eacf37a078675e9707ced73af4c1bf552c5ce9e567986eb36b7a3ecf5)).1
private def s297 : State := .power 1594323 2391484 13 1 5
private def z297 : Certificate := (decode 4096 (inflate 109 0x7563dd2a675e3c0312b97aac2f8bd715c9ebbc4181ecf59e19d2a6f00307b8cf5d832fe64afb54ac3c33af5d4d1b2d36ee563d2dd7a9533a00c2867a9c37eaa5baacf4c006448bba418af4f1bf552c1eead752ae643d2b13d76061baac8f6e552c06ebc3eb65de7a5a5486eadf35255de697b1e7867559f578ab)).1
private def s298 : State := .scan 1594323 2391484 7 6
private def z298 : Certificate := (decode 4096 (inflate 31 0xbdec7f53be9687f419e9607f56afd78f0304364c5ba125deaa7f407daadf47b557c55)).1
private def s299 : State := .scan 145083393 267846208 23 5
private def z299 : Certificate := (decode 4096 (inflate 59 0x78f75979d0158bd6c3dd06d8b5030f4aee98f3723cad5bc0e8f2b33d761e3d2c5d79b2b0324a5603a7a38aa63a0e5ec09acf0c0f09a96238b36a9635c59752c1eb6c)).1
private def s300 : State := .scan 189724437 344373696 29 5
private def z300 : Certificate := (decode 4096 (inflate 77 0x7b63a19e6c14f42d806f019e9fb3a67c00b060306e92f8b0f4e4028f2a96062ef81200c0cf2bbbd760f3d3d674c7b783007f60c06dad262b00c067abb2b5d54d030051e7ba11818f0160185de5ba14f298636a959eb36)).1
private def s301 : State := .scan 6149303811 11479123200 31 4
private def z301 : Certificate := (decode 4096 (inflate 58 0x3c3ca4bd54324f8adea5ae2c06dacf36ac20b00c184d596ee8d831ed252b4bb32b37746c18f6929803173ca95b36ea560f5d63d9898060f7563da4c580f2b2ef08)).1
private def s302 : State := .scan 6573393729 12244398080 37 4
private def z302 : Certificate := (decode 4096 (inflate 55 0x65c0c79e16f492e33c0560603796ea6607818d8c3cab2023279cfac0c06f2dd08ac07479e1e753301e186dba1185de5976baa720018cf11e552c0795925)).1
private def s303 : State := .scan 212044959 382637440 23 5
private def z303 : Certificate := (decode 4096 (inflate 75 0x1d1e0d73a0c3cf3a99687ced73a79e6c747fc616c19d0df8e1be2b1f8f262c1f7e79b2b620ac030f2a9603d2c3dec81e3f30dd54183de1bd3903620ac033d2b5d4ab000c0df2f560624c597795502ef2aaf4b753)).1
private def s304 : State := .scan 7443894087 13774947840 31 4
private def z304 : Certificate := (decode 4096 (inflate 74 0x61e18b9e02b9a918d828f0c526ac58061e18e867bc2d58180c06db579c418c7b024031d061e783d81aebba2c0303d68c91bcf09147280ac0c00cf4ad758f6d886f920e38aa9bcbd86dba9a0c1e7aa03026b31)).1
private def s305 : State := .scan 256686003 459164928 31 5
private def z305 : Certificate := (decode 4096 (inflate 73 0x170a0e14315e9a27d5631b1d02eb11bdcc28f2ba1efc6f2b0f57aea85ac0311f9e3eddd1d3d2cea6600c5d980de5bc2e83191edb17a600c062f0b19e1581e5b6a958f7422c73def0156bac06d55e96dab35)).1
private def s306 : State := .scan 11160261 19131872 17 6
private def z306 : Certificate := (decode 4096 (inflate 93 0xf6b99e060c747954c17f2c5fe105a3dacd8e833d2f8fadb67eb8ae4f5d80578f033c0558317033caa5601e21063d8120df4aa6f2fcb2e367b6dd4b0004ae5ee0911819f004031a3e8f8015d5ebb0031a38aa59d0906d59e185daeb0f2de721e55801ecf55e964ad00)).1
private def s307 : State := .power 1594323 2391484 7 1 6
private def z307 : Certificate := (decode 4096 (inflate 57 0x173af5de7b5dfefb83d31b624a675faed66de3c379eae3deaf0f06f1ebaa720ffdcc506dedceb91e7a583d53d035aef9ea9e3da9f7d493dd0907bd752b1f4ab)).1
private def s308 : State := .scan 3875799213 7231847616 29 4
private def z308 : Certificate := (decode 4096 (inflate 83 0x6f291060c1be5eb030a3cb2ea8c2dd1e075e966f30730af25eab5be2ec21bacdbe0ec3dd07bd6001ba0c1863a99aada8060af2181ec1b050e8306185db9f9b860f72a93e790706c2b03741e92a0c18f6ab15861071833fdd262c0c5df02)).1
private def s309 : State := .scan 134285043321 257132359680 41 3
private def z309 : Certificate := (decode 4096 (inflate 71 0x18d8c3cb98f6105617aec061e18b8579f185abfa6030f0c6e1f185aac00c61e0dd0eb36ac210287724886eb6a3035d6a37b985d9252c0fd8eee6180fec3d989803178585e186dba12026a8fdc83fed9e)).1
private def s310 : State := .scan 4331775591 8035386240 41 4
private def z310 : Certificate := (decode 4096 (inflate 73 0x6060a7d273a0c4d4c93e185e186db6ac090158bb32245e397bc245096f534617861b6dab082c0c21cc1989806eabdc81d6eaaa02b2c30c03664b1798f6650dae2cbaa1791185d96eac7b49500c36f2de7388)).1
private def s311 : State := .scan 4331775591 8035386240 29 4
private def z311 : Certificate := (decode 4096 (inflate 76 0x79e39a1e0db1e02acf981bf8bc952b7ea030f7f179f185aac0c1e1e0dd0eb3a9986e03d4f405580f78c90de5dbc83ccf01605e186db6a962ee636ac58b6c74618eb6f7b78dfc0d52c03220068f6653caa67c20b326)).1
private def s312 : State := .scan 5243728347 9642463488 31 4
private def z312 : Certificate := (decode 4096 (inflate 114 0x3c3cea030f158bb3b24418891594eee8e9e962ecb315818f030180c33c2f6b03144f6b22446030cf0c037558f62c83035f2394dc2dd960f6cf180601893832390b7048a4206cc960c1354f42d58180db5aac60da437dab1a30320c6303608b10c0349500c6c4688b1139b86398acd7688c18530cf0b1129b20e5eabfd623b926)).1
private def s313 : State := .scan 227988189 401769312 23 5
private def z313 : Certificate := (decode 4096 (inflate 153 0x3f29e18e86e6c20d56d718f0317384c49b36d7659926ee9383032f4b581b5c5753bba360c8e2a95e8fb9379599e2b0c20f1b03495632495c7154d091180c33c30bb5d50b560600709a02c030c7a68de785600d8166d52db56105b752c5de00318326a582faec194592ba64830d6f1556a39d3031d362b0c2249e81e458707a02b7e7868916e84560656954c033aa96f01580300d1c556e87bdcf4695833c2de935c5b6a981eabd2db566b3c)).1
private def s314 : State := .scan 17537553 28697808 17 6
private def z314 : Certificate := (decode 4096 (inflate 86 0x2ee8f33aa96e9e1e434306f0f56a16f5ae30e233d4f2a9bd640f0cd8d0731d135bc555a8e751330cc4ad5a8c2d2a4f36a959e2e08dcbd59ee9319d1e183d9e95aea561ee849eb3bc5c0c68fa0e54b3a930233992c5aa54b7560f4b6d52db553c55)).1
private def s315 : State := .power 1594323 2391484 11 1 6
private def z315 : Certificate := (decode 4096 (inflate 88 0xbdfc58e8f2a981ea6176baa9a181e960f72f58bbcac1e592a96e9e7bab0f4cfc4165de6f0f3c0c33155e3701061ba0c187b51d9630e19d3f954b74f3c6e0f0301e0de1e9c9ddba874f3c5d54d0f3c5d4ab0f3d50fdc0f50206db6ea5dd4ac3f2a99eab)).1
private def s316 : State := .scan 6694562277 12053079360 23 4
private def z316 : Certificate := (decode 4096 (inflate 101 0x3c0cdc22717c3e78bf79877df8ac03795acc60dfa3c795a7f48a6603952ac973a6052e270d1bd90875c87448c74081b1d00c383cf780fb7746e5eac01c1d8d952b2bd760697acf8be53cb861fc8ba2adeedd4347d071c80aeea509adc94b56aad40559387a96dac7b97ab5c0c36db5a4d3c)).1
private def s317 : State := .power 1594323 2391484 13 1 6
private def z317 : Certificate := (decode 4096 (inflate 55 0x7b1080dd621007b3d6e8f4b755300f4de56079ea5b6a98dbcac7d31d606385182ecade9865dbb563aa986d59e27954c36db551e636f1e9bcb75537958ab)).1
private def s318 : State := .scan 1594323 2391484 7 7
private def z318 : Certificate := (decode 4096 (inflate 10 0xaf87ebc0f4cb3db64ca55)).1
private def s319 : State := .scan 1594323 2391484 7 8
private def z319 : Certificate := (decode 4096 (inflate 8 0xbbcc2ec7a98dac55)).1
private def s320 : State := .scan 1594323 2391484 7 9
private def z320 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s321 : State := .scan 1594323 2391484 7 10
private def z321 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s322 : State := .scan 1594323 2391484 7 11
private def z322 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s26.Closed ∧ s159.Closed ∧ s298.Closed ∧ s318.Closed ∧ s319.Closed ∧ s320.Closed ∧ s321.Closed ∧ s322.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [s4] ⟨h4,True.intro⟩ (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [s10,s9,s7,s8] ⟨h10,⟨h9,⟨h7,⟨h8,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 : s14.Closed :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 : s15.Closed :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 : s16.Closed :=
    checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)
  have h17 : s17.Closed :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 : s18.Closed :=
    checkCertificate_sound z18 s18 [] True.intro (by decide +kernel)
  have h19 : s19.Closed :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 : s20.Closed :=
    checkCertificate_sound z20 s20 [s19,s18,s17] ⟨h19,⟨h18,⟨h17,True.intro⟩⟩⟩ (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [s21,s22] ⟨h21,⟨h22,True.intro⟩⟩ (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [s24,s6,s5,s0,s1,s2,s3,s11,s16,s14,s15,s12,s13,s20,s23] ⟨h24,⟨h6,⟨h5,⟨h0,⟨h1,⟨h2,⟨h3,⟨h11,⟨h16,⟨h14,⟨h15,⟨h12,⟨h13,⟨h20,⟨h23,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [s25] ⟨h25,True.intro⟩ (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [s27] ⟨h27,True.intro⟩ (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [s28] ⟨h28,True.intro⟩ (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [s30] ⟨h30,True.intro⟩ (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [s32] ⟨h32,True.intro⟩ (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [s33] ⟨h33,True.intro⟩ (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [s34] ⟨h34,True.intro⟩ (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [] True.intro (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [s36] ⟨h36,True.intro⟩ (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [s41,s42] ⟨h41,⟨h42,True.intro⟩⟩ (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [] True.intro (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [s47,s46,s44,s45,s43,s39,s40,s35,s37,s29,s31] ⟨h47,⟨h46,⟨h44,⟨h45,⟨h43,⟨h39,⟨h40,⟨h35,⟨h37,⟨h29,⟨h31,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [s50] ⟨h50,True.intro⟩ (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [s52] ⟨h52,True.intro⟩ (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [] True.intro (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [s56,s55,s54,s53,s51,s49] ⟨h56,⟨h55,⟨h54,⟨h53,⟨h51,⟨h49,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [s59] ⟨h59,True.intro⟩ (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [s60,s58,s61] ⟨h60,⟨h58,⟨h61,True.intro⟩⟩⟩ (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  have h65 : s65.Closed :=
    checkCertificate_sound z65 s65 [s64] ⟨h64,True.intro⟩ (by decide +kernel)
  have h66 : s66.Closed :=
    checkCertificate_sound z66 s66 [] True.intro (by decide +kernel)
  have h67 : s67.Closed :=
    checkCertificate_sound z67 s67 [s66] ⟨h66,True.intro⟩ (by decide +kernel)
  have h68 : s68.Closed :=
    checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)
  have h69 : s69.Closed :=
    checkCertificate_sound z69 s69 [] True.intro (by decide +kernel)
  have h70 : s70.Closed :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 : s71.Closed :=
    checkCertificate_sound z71 s71 [s69,s70] ⟨h69,⟨h70,True.intro⟩⟩ (by decide +kernel)
  have h72 : s72.Closed :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 : s73.Closed :=
    checkCertificate_sound z73 s73 [] True.intro (by decide +kernel)
  have h74 : s74.Closed :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 : s75.Closed :=
    checkCertificate_sound z75 s75 [] True.intro (by decide +kernel)
  have h76 : s76.Closed :=
    checkCertificate_sound z76 s76 [s75] ⟨h75,True.intro⟩ (by decide +kernel)
  have h77 : s77.Closed :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 : s78.Closed :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 : s79.Closed :=
    checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)
  have h80 : s80.Closed :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 : s81.Closed :=
    checkCertificate_sound z81 s81 [s80] ⟨h80,True.intro⟩ (by decide +kernel)
  have h82 : s82.Closed :=
    checkCertificate_sound z82 s82 [] True.intro (by decide +kernel)
  have h83 : s83.Closed :=
    checkCertificate_sound z83 s83 [s81,s82] ⟨h81,⟨h82,True.intro⟩⟩ (by decide +kernel)
  have h84 : s84.Closed :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 : s85.Closed :=
    checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)
  have h86 : s86.Closed :=
    checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)
  have h87 : s87.Closed :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 : s88.Closed :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 : s89.Closed :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 : s90.Closed :=
    checkCertificate_sound z90 s90 [s86,s84,s85,s88,s87,s89] ⟨h86,⟨h84,⟨h85,⟨h88,⟨h87,⟨h89,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h91 : s91.Closed :=
    checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)
  have h92 : s92.Closed :=
    checkCertificate_sound z92 s92 [] True.intro (by decide +kernel)
  have h93 : s93.Closed :=
    checkCertificate_sound z93 s93 [s91,s92,s90,s73,s72,s71,s67,s68,s63,s65,s79,s78,s77,s76,s74,s83] ⟨h91,⟨h92,⟨h90,⟨h73,⟨h72,⟨h71,⟨h67,⟨h68,⟨h63,⟨h65,⟨h79,⟨h78,⟨h77,⟨h76,⟨h74,⟨h83,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h94 : s94.Closed :=
    checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)
  have h95 : s95.Closed :=
    checkCertificate_sound z95 s95 [s94] ⟨h94,True.intro⟩ (by decide +kernel)
  have h96 : s96.Closed :=
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
  have h97 : s97.Closed :=
    checkCertificate_sound z97 s97 [] True.intro (by decide +kernel)
  have h98 : s98.Closed :=
    checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)
  have h99 : s99.Closed :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 : s100.Closed :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 : s101.Closed :=
    checkCertificate_sound z101 s101 [s100] ⟨h100,True.intro⟩ (by decide +kernel)
  have h102 : s102.Closed :=
    checkCertificate_sound z102 s102 [s101,s99,s98,s97] ⟨h101,⟨h99,⟨h98,⟨h97,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h103 : s103.Closed :=
    checkCertificate_sound z103 s103 [s102,s96,s95] ⟨h102,⟨h96,⟨h95,True.intro⟩⟩⟩ (by decide +kernel)
  have h104 : s104.Closed :=
    checkCertificate_sound z104 s104 [] True.intro (by decide +kernel)
  have h105 : s105.Closed :=
    checkCertificate_sound z105 s105 [s104] ⟨h104,True.intro⟩ (by decide +kernel)
  have h106 : s106.Closed :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 : s107.Closed :=
    checkCertificate_sound z107 s107 [] True.intro (by decide +kernel)
  have h108 : s108.Closed :=
    checkCertificate_sound z108 s108 [] True.intro (by decide +kernel)
  have h109 : s109.Closed :=
    checkCertificate_sound z109 s109 [s108,s107,s106] ⟨h108,⟨h107,⟨h106,True.intro⟩⟩⟩ (by decide +kernel)
  have h110 : s110.Closed :=
    checkCertificate_sound z110 s110 [] True.intro (by decide +kernel)
  have h111 : s111.Closed :=
    checkCertificate_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)
  have h112 : s112.Closed :=
    checkCertificate_sound z112 s112 [] True.intro (by decide +kernel)
  have h113 : s113.Closed :=
    checkCertificate_sound z113 s113 [] True.intro (by decide +kernel)
  have h114 : s114.Closed :=
    checkCertificate_sound z114 s114 [] True.intro (by decide +kernel)
  have h115 : s115.Closed :=
    checkCertificate_sound z115 s115 [s114] ⟨h114,True.intro⟩ (by decide +kernel)
  have h116 : s116.Closed :=
    checkCertificate_sound z116 s116 [] True.intro (by decide +kernel)
  have h117 : s117.Closed :=
    checkCertificate_sound z117 s117 [s116,s113,s115] ⟨h116,⟨h113,⟨h115,True.intro⟩⟩⟩ (by decide +kernel)
  have h118 : s118.Closed :=
    checkCertificate_sound z118 s118 [s117,s109,s111,s112,s103,s105] ⟨h117,⟨h109,⟨h111,⟨h112,⟨h103,⟨h105,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h119 : s119.Closed :=
    checkCertificate_sound z119 s119 [] True.intro (by decide +kernel)
  have h120 : s120.Closed :=
    checkCertificate_sound z120 s120 [] True.intro (by decide +kernel)
  have h121 : s121.Closed :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 : s122.Closed :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 : s123.Closed :=
    checkCertificate_sound z123 s123 [s122] ⟨h122,True.intro⟩ (by decide +kernel)
  have h124 : s124.Closed :=
    checkCertificate_sound z124 s124 [s123,s121,s120,s119] ⟨h123,⟨h121,⟨h120,⟨h119,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h125 : s125.Closed :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 : s126.Closed :=
    checkCertificate_sound z126 s126 [] True.intro (by decide +kernel)
  have h127 : s127.Closed :=
    checkCertificate_sound z127 s127 [s126] ⟨h126,True.intro⟩ (by decide +kernel)
  have h128 : s128.Closed :=
    checkCertificate_sound z128 s128 [s127] ⟨h127,True.intro⟩ (by decide +kernel)
  have h129 : s129.Closed :=
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 : s130.Closed :=
    checkCertificate_sound z130 s130 [] True.intro (by decide +kernel)
  have h131 : s131.Closed :=
    checkCertificate_sound z131 s131 [s130] ⟨h130,True.intro⟩ (by decide +kernel)
  have h132 : s132.Closed :=
    checkCertificate_sound z132 s132 [] True.intro (by decide +kernel)
  have h133 : s133.Closed :=
    checkCertificate_sound z133 s133 [] True.intro (by decide +kernel)
  have h134 : s134.Closed :=
    checkCertificate_sound z134 s134 [] True.intro (by decide +kernel)
  have h135 : s135.Closed :=
    checkCertificate_sound z135 s135 [s134,s133] ⟨h134,⟨h133,True.intro⟩⟩ (by decide +kernel)
  have h136 : s136.Closed :=
    checkCertificate_sound z136 s136 [s135,s131,s132,s128,s129] ⟨h135,⟨h131,⟨h132,⟨h128,⟨h129,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h137 : s137.Closed :=
    checkCertificate_sound z137 s137 [] True.intro (by decide +kernel)
  have h138 : s138.Closed :=
    checkCertificate_sound z138 s138 [s137] ⟨h137,True.intro⟩ (by decide +kernel)
  have h139 : s139.Closed :=
    checkCertificate_sound z139 s139 [] True.intro (by decide +kernel)
  have h140 : s140.Closed :=
    checkCertificate_sound z140 s140 [s139] ⟨h139,True.intro⟩ (by decide +kernel)
  have h141 : s141.Closed :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 : s142.Closed :=
    checkCertificate_sound z142 s142 [s141] ⟨h141,True.intro⟩ (by decide +kernel)
  have h143 : s143.Closed :=
    checkCertificate_sound z143 s143 [] True.intro (by decide +kernel)
  have h144 : s144.Closed :=
    checkCertificate_sound z144 s144 [s143] ⟨h143,True.intro⟩ (by decide +kernel)
  have h145 : s145.Closed :=
    checkCertificate_sound z145 s145 [] True.intro (by decide +kernel)
  have h146 : s146.Closed :=
    checkCertificate_sound z146 s146 [s144,s142,s140,s138,s145] ⟨h144,⟨h142,⟨h140,⟨h138,⟨h145,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h147 : s147.Closed :=
    checkCertificate_sound z147 s147 [] True.intro (by decide +kernel)
  have h148 : s148.Closed :=
    checkCertificate_sound z148 s148 [] True.intro (by decide +kernel)
  have h149 : s149.Closed :=
    checkCertificate_sound z149 s149 [] True.intro (by decide +kernel)
  have h150 : s150.Closed :=
    checkCertificate_sound z150 s150 [] True.intro (by decide +kernel)
  have h151 : s151.Closed :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 : s152.Closed :=
    checkCertificate_sound z152 s152 [] True.intro (by decide +kernel)
  have h153 : s153.Closed :=
    checkCertificate_sound z153 s153 [s151,s152] ⟨h151,⟨h152,True.intro⟩⟩ (by decide +kernel)
  have h154 : s154.Closed :=
    checkCertificate_sound z154 s154 [] True.intro (by decide +kernel)
  have h155 : s155.Closed :=
    checkCertificate_sound z155 s155 [s154] ⟨h154,True.intro⟩ (by decide +kernel)
  have h156 : s156.Closed :=
    checkCertificate_sound z156 s156 [] True.intro (by decide +kernel)
  have h157 : s157.Closed :=
    checkCertificate_sound z157 s157 [s148,s147,s149,s150,s153,s155,s156] ⟨h148,⟨h147,⟨h149,⟨h150,⟨h153,⟨h155,⟨h156,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h158 : s158.Closed :=
    checkCertificate_sound z158 s158 [s157,s93,s48,s57,s62,s118,s136,s124,s125,s146] ⟨h157,⟨h93,⟨h48,⟨h57,⟨h62,⟨h118,⟨h136,⟨h124,⟨h125,⟨h146,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h159 : s159.Closed :=
    checkCertificate_sound z159 s159 [s158] ⟨h158,True.intro⟩ (by decide +kernel)
  have h160 : s160.Closed :=
    checkCertificate_sound z160 s160 [] True.intro (by decide +kernel)
  have h161 : s161.Closed :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 : s162.Closed :=
    checkCertificate_sound z162 s162 [] True.intro (by decide +kernel)
  have h163 : s163.Closed :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 : s164.Closed :=
    checkCertificate_sound z164 s164 [s163] ⟨h163,True.intro⟩ (by decide +kernel)
  have h165 : s165.Closed :=
    checkCertificate_sound z165 s165 [s164,s162,s161] ⟨h164,⟨h162,⟨h161,True.intro⟩⟩⟩ (by decide +kernel)
  have h166 : s166.Closed :=
    checkCertificate_sound z166 s166 [s165] ⟨h165,True.intro⟩ (by decide +kernel)
  have h167 : s167.Closed :=
    checkCertificate_sound z167 s167 [] True.intro (by decide +kernel)
  have h168 : s168.Closed :=
    checkCertificate_sound z168 s168 [] True.intro (by decide +kernel)
  have h169 : s169.Closed :=
    checkCertificate_sound z169 s169 [] True.intro (by decide +kernel)
  have h170 : s170.Closed :=
    checkCertificate_sound z170 s170 [] True.intro (by decide +kernel)
  have h171 : s171.Closed :=
    checkCertificate_sound z171 s171 [s170,s169,s168] ⟨h170,⟨h169,⟨h168,True.intro⟩⟩⟩ (by decide +kernel)
  have h172 : s172.Closed :=
    checkCertificate_sound z172 s172 [s171,s167] ⟨h171,⟨h167,True.intro⟩⟩ (by decide +kernel)
  have h173 : s173.Closed :=
    checkCertificate_sound z173 s173 [] True.intro (by decide +kernel)
  have h174 : s174.Closed :=
    checkCertificate_sound z174 s174 [] True.intro (by decide +kernel)
  have h175 : s175.Closed :=
    checkCertificate_sound z175 s175 [] True.intro (by decide +kernel)
  have h176 : s176.Closed :=
    checkCertificate_sound z176 s176 [] True.intro (by decide +kernel)
  have h177 : s177.Closed :=
    checkCertificate_sound z177 s177 [s176] ⟨h176,True.intro⟩ (by decide +kernel)
  have h178 : s178.Closed :=
    checkCertificate_sound z178 s178 [s177,s175] ⟨h177,⟨h175,True.intro⟩⟩ (by decide +kernel)
  have h179 : s179.Closed :=
    checkCertificate_sound z179 s179 [s178,s174,s173] ⟨h178,⟨h174,⟨h173,True.intro⟩⟩⟩ (by decide +kernel)
  have h180 : s180.Closed :=
    checkCertificate_sound z180 s180 [] True.intro (by decide +kernel)
  have h181 : s181.Closed :=
    checkCertificate_sound z181 s181 [] True.intro (by decide +kernel)
  have h182 : s182.Closed :=
    checkCertificate_sound z182 s182 [s181] ⟨h181,True.intro⟩ (by decide +kernel)
  have h183 : s183.Closed :=
    checkCertificate_sound z183 s183 [s182,s180] ⟨h182,⟨h180,True.intro⟩⟩ (by decide +kernel)
  have h184 : s184.Closed :=
    checkCertificate_sound z184 s184 [] True.intro (by decide +kernel)
  have h185 : s185.Closed :=
    checkCertificate_sound z185 s185 [] True.intro (by decide +kernel)
  have h186 : s186.Closed :=
    checkCertificate_sound z186 s186 [s185,s184] ⟨h185,⟨h184,True.intro⟩⟩ (by decide +kernel)
  have h187 : s187.Closed :=
    checkCertificate_sound z187 s187 [s186,s183,s179] ⟨h186,⟨h183,⟨h179,True.intro⟩⟩⟩ (by decide +kernel)
  have h188 : s188.Closed :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  have h189 : s189.Closed :=
    checkCertificate_sound z189 s189 [s188] ⟨h188,True.intro⟩ (by decide +kernel)
  have h190 : s190.Closed :=
    checkCertificate_sound z190 s190 [s189] ⟨h189,True.intro⟩ (by decide +kernel)
  have h191 : s191.Closed :=
    checkCertificate_sound z191 s191 [s187,s172,s166,s160,s190] ⟨h187,⟨h172,⟨h166,⟨h160,⟨h190,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h192 : s192.Closed :=
    checkCertificate_sound z192 s192 [] True.intro (by decide +kernel)
  have h193 : s193.Closed :=
    checkCertificate_sound z193 s193 [s192] ⟨h192,True.intro⟩ (by decide +kernel)
  have h194 : s194.Closed :=
    checkCertificate_sound z194 s194 [] True.intro (by decide +kernel)
  have h195 : s195.Closed :=
    checkCertificate_sound z195 s195 [] True.intro (by decide +kernel)
  have h196 : s196.Closed :=
    checkCertificate_sound z196 s196 [] True.intro (by decide +kernel)
  have h197 : s197.Closed :=
    checkCertificate_sound z197 s197 [] True.intro (by decide +kernel)
  have h198 : s198.Closed :=
    checkCertificate_sound z198 s198 [] True.intro (by decide +kernel)
  have h199 : s199.Closed :=
    checkCertificate_sound z199 s199 [] True.intro (by decide +kernel)
  have h200 : s200.Closed :=
    checkCertificate_sound z200 s200 [s199] ⟨h199,True.intro⟩ (by decide +kernel)
  have h201 : s201.Closed :=
    checkCertificate_sound z201 s201 [s200,s198,s197] ⟨h200,⟨h198,⟨h197,True.intro⟩⟩⟩ (by decide +kernel)
  have h202 : s202.Closed :=
    checkCertificate_sound z202 s202 [s201,s196,s195] ⟨h201,⟨h196,⟨h195,True.intro⟩⟩⟩ (by decide +kernel)
  have h203 : s203.Closed :=
    checkCertificate_sound z203 s203 [s202,s194] ⟨h202,⟨h194,True.intro⟩⟩ (by decide +kernel)
  have h204 : s204.Closed :=
    checkCertificate_sound z204 s204 [] True.intro (by decide +kernel)
  have h205 : s205.Closed :=
    checkCertificate_sound z205 s205 [] True.intro (by decide +kernel)
  have h206 : s206.Closed :=
    checkCertificate_sound z206 s206 [] True.intro (by decide +kernel)
  have h207 : s207.Closed :=
    checkCertificate_sound z207 s207 [s206] ⟨h206,True.intro⟩ (by decide +kernel)
  have h208 : s208.Closed :=
    checkCertificate_sound z208 s208 [s207,s205] ⟨h207,⟨h205,True.intro⟩⟩ (by decide +kernel)
  have h209 : s209.Closed :=
    checkCertificate_sound z209 s209 [s208,s204] ⟨h208,⟨h204,True.intro⟩⟩ (by decide +kernel)
  have h210 : s210.Closed :=
    checkCertificate_sound z210 s210 [] True.intro (by decide +kernel)
  have h211 : s211.Closed :=
    checkCertificate_sound z211 s211 [] True.intro (by decide +kernel)
  have h212 : s212.Closed :=
    checkCertificate_sound z212 s212 [] True.intro (by decide +kernel)
  have h213 : s213.Closed :=
    checkCertificate_sound z213 s213 [s212] ⟨h212,True.intro⟩ (by decide +kernel)
  have h214 : s214.Closed :=
    checkCertificate_sound z214 s214 [] True.intro (by decide +kernel)
  have h215 : s215.Closed :=
    checkCertificate_sound z215 s215 [s214] ⟨h214,True.intro⟩ (by decide +kernel)
  have h216 : s216.Closed :=
    checkCertificate_sound z216 s216 [s215] ⟨h215,True.intro⟩ (by decide +kernel)
  have h217 : s217.Closed :=
    checkCertificate_sound z217 s217 [] True.intro (by decide +kernel)
  have h218 : s218.Closed :=
    checkCertificate_sound z218 s218 [s217] ⟨h217,True.intro⟩ (by decide +kernel)
  have h219 : s219.Closed :=
    checkCertificate_sound z219 s219 [] True.intro (by decide +kernel)
  have h220 : s220.Closed :=
    checkCertificate_sound z220 s220 [s219] ⟨h219,True.intro⟩ (by decide +kernel)
  have h221 : s221.Closed :=
    checkCertificate_sound z221 s221 [s220,s218,s216,s213,s211,s210,s209,s203,s193] ⟨h220,⟨h218,⟨h216,⟨h213,⟨h211,⟨h210,⟨h209,⟨h203,⟨h193,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h222 : s222.Closed :=
    checkCertificate_sound z222 s222 [] True.intro (by decide +kernel)
  have h223 : s223.Closed :=
    checkCertificate_sound z223 s223 [] True.intro (by decide +kernel)
  have h224 : s224.Closed :=
    checkCertificate_sound z224 s224 [s223] ⟨h223,True.intro⟩ (by decide +kernel)
  have h225 : s225.Closed :=
    checkCertificate_sound z225 s225 [] True.intro (by decide +kernel)
  have h226 : s226.Closed :=
    checkCertificate_sound z226 s226 [s225] ⟨h225,True.intro⟩ (by decide +kernel)
  have h227 : s227.Closed :=
    checkCertificate_sound z227 s227 [s226,s224,s222] ⟨h226,⟨h224,⟨h222,True.intro⟩⟩⟩ (by decide +kernel)
  have h228 : s228.Closed :=
    checkCertificate_sound z228 s228 [] True.intro (by decide +kernel)
  have h229 : s229.Closed :=
    checkCertificate_sound z229 s229 [] True.intro (by decide +kernel)
  have h230 : s230.Closed :=
    checkCertificate_sound z230 s230 [] True.intro (by decide +kernel)
  have h231 : s231.Closed :=
    checkCertificate_sound z231 s231 [s230,s229] ⟨h230,⟨h229,True.intro⟩⟩ (by decide +kernel)
  have h232 : s232.Closed :=
    checkCertificate_sound z232 s232 [s231,s228] ⟨h231,⟨h228,True.intro⟩⟩ (by decide +kernel)
  have h233 : s233.Closed :=
    checkCertificate_sound z233 s233 [] True.intro (by decide +kernel)
  have h234 : s234.Closed :=
    checkCertificate_sound z234 s234 [s233] ⟨h233,True.intro⟩ (by decide +kernel)
  have h235 : s235.Closed :=
    checkCertificate_sound z235 s235 [s234] ⟨h234,True.intro⟩ (by decide +kernel)
  have h236 : s236.Closed :=
    checkCertificate_sound z236 s236 [] True.intro (by decide +kernel)
  have h237 : s237.Closed :=
    checkCertificate_sound z237 s237 [] True.intro (by decide +kernel)
  have h238 : s238.Closed :=
    checkCertificate_sound z238 s238 [] True.intro (by decide +kernel)
  have h239 : s239.Closed :=
    checkCertificate_sound z239 s239 [s238] ⟨h238,True.intro⟩ (by decide +kernel)
  have h240 : s240.Closed :=
    checkCertificate_sound z240 s240 [] True.intro (by decide +kernel)
  have h241 : s241.Closed :=
    checkCertificate_sound z241 s241 [s240] ⟨h240,True.intro⟩ (by decide +kernel)
  have h242 : s242.Closed :=
    checkCertificate_sound z242 s242 [] True.intro (by decide +kernel)
  have h243 : s243.Closed :=
    checkCertificate_sound z243 s243 [] True.intro (by decide +kernel)
  have h244 : s244.Closed :=
    checkCertificate_sound z244 s244 [s237,s236,s235,s232,s243,s242,s241,s239] ⟨h237,⟨h236,⟨h235,⟨h232,⟨h243,⟨h242,⟨h241,⟨h239,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h245 : s245.Closed :=
    checkCertificate_sound z245 s245 [] True.intro (by decide +kernel)
  have h246 : s246.Closed :=
    checkCertificate_sound z246 s246 [] True.intro (by decide +kernel)
  have h247 : s247.Closed :=
    checkCertificate_sound z247 s247 [] True.intro (by decide +kernel)
  have h248 : s248.Closed :=
    checkCertificate_sound z248 s248 [] True.intro (by decide +kernel)
  have h249 : s249.Closed :=
    checkCertificate_sound z249 s249 [s247,s246,s245,s248] ⟨h247,⟨h246,⟨h245,⟨h248,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h250 : s250.Closed :=
    checkCertificate_sound z250 s250 [] True.intro (by decide +kernel)
  have h251 : s251.Closed :=
    checkCertificate_sound z251 s251 [] True.intro (by decide +kernel)
  have h252 : s252.Closed :=
    checkCertificate_sound z252 s252 [] True.intro (by decide +kernel)
  have h253 : s253.Closed :=
    checkCertificate_sound z253 s253 [s251,s250,s249,s252] ⟨h251,⟨h250,⟨h249,⟨h252,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h254 : s254.Closed :=
    checkCertificate_sound z254 s254 [] True.intro (by decide +kernel)
  have h255 : s255.Closed :=
    checkCertificate_sound z255 s255 [s254,s253,s244,s221,s227] ⟨h254,⟨h253,⟨h244,⟨h221,⟨h227,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h256 : s256.Closed :=
    checkCertificate_sound z256 s256 [] True.intro (by decide +kernel)
  have h257 : s257.Closed :=
    checkCertificate_sound z257 s257 [s256] ⟨h256,True.intro⟩ (by decide +kernel)
  have h258 : s258.Closed :=
    checkCertificate_sound z258 s258 [] True.intro (by decide +kernel)
  have h259 : s259.Closed :=
    checkCertificate_sound z259 s259 [s258] ⟨h258,True.intro⟩ (by decide +kernel)
  have h260 : s260.Closed :=
    checkCertificate_sound z260 s260 [] True.intro (by decide +kernel)
  have h261 : s261.Closed :=
    checkCertificate_sound z261 s261 [s260] ⟨h260,True.intro⟩ (by decide +kernel)
  have h262 : s262.Closed :=
    checkCertificate_sound z262 s262 [] True.intro (by decide +kernel)
  have h263 : s263.Closed :=
    checkCertificate_sound z263 s263 [s262] ⟨h262,True.intro⟩ (by decide +kernel)
  have h264 : s264.Closed :=
    checkCertificate_sound z264 s264 [s263,s261] ⟨h263,⟨h261,True.intro⟩⟩ (by decide +kernel)
  have h265 : s265.Closed :=
    checkCertificate_sound z265 s265 [] True.intro (by decide +kernel)
  have h266 : s266.Closed :=
    checkCertificate_sound z266 s266 [] True.intro (by decide +kernel)
  have h267 : s267.Closed :=
    checkCertificate_sound z267 s267 [s266,s265] ⟨h266,⟨h265,True.intro⟩⟩ (by decide +kernel)
  have h268 : s268.Closed :=
    checkCertificate_sound z268 s268 [s267] ⟨h267,True.intro⟩ (by decide +kernel)
  have h269 : s269.Closed :=
    checkCertificate_sound z269 s269 [s264,s259,s257,s268] ⟨h264,⟨h259,⟨h257,⟨h268,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h270 : s270.Closed :=
    checkCertificate_sound z270 s270 [] True.intro (by decide +kernel)
  have h271 : s271.Closed :=
    checkCertificate_sound z271 s271 [s270] ⟨h270,True.intro⟩ (by decide +kernel)
  have h272 : s272.Closed :=
    checkCertificate_sound z272 s272 [] True.intro (by decide +kernel)
  have h273 : s273.Closed :=
    checkCertificate_sound z273 s273 [s272] ⟨h272,True.intro⟩ (by decide +kernel)
  have h274 : s274.Closed :=
    checkCertificate_sound z274 s274 [s271,s273] ⟨h271,⟨h273,True.intro⟩⟩ (by decide +kernel)
  have h275 : s275.Closed :=
    checkCertificate_sound z275 s275 [] True.intro (by decide +kernel)
  have h276 : s276.Closed :=
    checkCertificate_sound z276 s276 [] True.intro (by decide +kernel)
  have h277 : s277.Closed :=
    checkCertificate_sound z277 s277 [] True.intro (by decide +kernel)
  have h278 : s278.Closed :=
    checkCertificate_sound z278 s278 [s276,s275,s277] ⟨h276,⟨h275,⟨h277,True.intro⟩⟩⟩ (by decide +kernel)
  have h279 : s279.Closed :=
    checkCertificate_sound z279 s279 [] True.intro (by decide +kernel)
  have h280 : s280.Closed :=
    checkCertificate_sound z280 s280 [] True.intro (by decide +kernel)
  have h281 : s281.Closed :=
    checkCertificate_sound z281 s281 [] True.intro (by decide +kernel)
  have h282 : s282.Closed :=
    checkCertificate_sound z282 s282 [] True.intro (by decide +kernel)
  have h283 : s283.Closed :=
    checkCertificate_sound z283 s283 [s279,s278,s274,s281,s280,s282] ⟨h279,⟨h278,⟨h274,⟨h281,⟨h280,⟨h282,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h284 : s284.Closed :=
    checkCertificate_sound z284 s284 [] True.intro (by decide +kernel)
  have h285 : s285.Closed :=
    checkCertificate_sound z285 s285 [] True.intro (by decide +kernel)
  have h286 : s286.Closed :=
    checkCertificate_sound z286 s286 [s284,s285] ⟨h284,⟨h285,True.intro⟩⟩ (by decide +kernel)
  have h287 : s287.Closed :=
    checkCertificate_sound z287 s287 [] True.intro (by decide +kernel)
  have h288 : s288.Closed :=
    checkCertificate_sound z288 s288 [s287] ⟨h287,True.intro⟩ (by decide +kernel)
  have h289 : s289.Closed :=
    checkCertificate_sound z289 s289 [] True.intro (by decide +kernel)
  have h290 : s290.Closed :=
    checkCertificate_sound z290 s290 [] True.intro (by decide +kernel)
  have h291 : s291.Closed :=
    checkCertificate_sound z291 s291 [s290] ⟨h290,True.intro⟩ (by decide +kernel)
  have h292 : s292.Closed :=
    checkCertificate_sound z292 s292 [] True.intro (by decide +kernel)
  have h293 : s293.Closed :=
    checkCertificate_sound z293 s293 [] True.intro (by decide +kernel)
  have h294 : s294.Closed :=
    checkCertificate_sound z294 s294 [] True.intro (by decide +kernel)
  have h295 : s295.Closed :=
    checkCertificate_sound z295 s295 [s294] ⟨h294,True.intro⟩ (by decide +kernel)
  have h296 : s296.Closed :=
    checkCertificate_sound z296 s296 [] True.intro (by decide +kernel)
  have h297 : s297.Closed :=
    checkCertificate_sound z297 s297 [s296] ⟨h296,True.intro⟩ (by decide +kernel)
  have h298 : s298.Closed :=
    checkCertificate_sound z298 s298 [s297,s286,s283,s293,s291,s289,s288,s292,s295,s255,s191,s269] ⟨h297,⟨h286,⟨h283,⟨h293,⟨h291,⟨h289,⟨h288,⟨h292,⟨h295,⟨h255,⟨h191,⟨h269,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h299 : s299.Closed :=
    checkCertificate_sound z299 s299 [] True.intro (by decide +kernel)
  have h300 : s300.Closed :=
    checkCertificate_sound z300 s300 [] True.intro (by decide +kernel)
  have h301 : s301.Closed :=
    checkCertificate_sound z301 s301 [] True.intro (by decide +kernel)
  have h302 : s302.Closed :=
    checkCertificate_sound z302 s302 [] True.intro (by decide +kernel)
  have h303 : s303.Closed :=
    checkCertificate_sound z303 s303 [s302,s301] ⟨h302,⟨h301,True.intro⟩⟩ (by decide +kernel)
  have h304 : s304.Closed :=
    checkCertificate_sound z304 s304 [] True.intro (by decide +kernel)
  have h305 : s305.Closed :=
    checkCertificate_sound z305 s305 [] True.intro (by decide +kernel)
  have h306 : s306.Closed :=
    checkCertificate_sound z306 s306 [s305,s304,s303,s300] ⟨h305,⟨h304,⟨h303,⟨h300,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h307 : s307.Closed :=
    checkCertificate_sound z307 s307 [s306,s299] ⟨h306,⟨h299,True.intro⟩⟩ (by decide +kernel)
  have h308 : s308.Closed :=
    checkCertificate_sound z308 s308 [] True.intro (by decide +kernel)
  have h309 : s309.Closed :=
    checkCertificate_sound z309 s309 [] True.intro (by decide +kernel)
  have h310 : s310.Closed :=
    checkCertificate_sound z310 s310 [] True.intro (by decide +kernel)
  have h311 : s311.Closed :=
    checkCertificate_sound z311 s311 [s310,s309] ⟨h310,⟨h309,True.intro⟩⟩ (by decide +kernel)
  have h312 : s312.Closed :=
    checkCertificate_sound z312 s312 [] True.intro (by decide +kernel)
  have h313 : s313.Closed :=
    checkCertificate_sound z313 s313 [s312] ⟨h312,True.intro⟩ (by decide +kernel)
  have h314 : s314.Closed :=
    checkCertificate_sound z314 s314 [] True.intro (by decide +kernel)
  have h315 : s315.Closed :=
    checkCertificate_sound z315 s315 [s314,s313,s311,s308] ⟨h314,⟨h313,⟨h311,⟨h308,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h316 : s316.Closed :=
    checkCertificate_sound z316 s316 [] True.intro (by decide +kernel)
  have h317 : s317.Closed :=
    checkCertificate_sound z317 s317 [s316] ⟨h316,True.intro⟩ (by decide +kernel)
  have h318 : s318.Closed :=
    checkCertificate_sound z318 s318 [s317,s315,s307] ⟨h317,⟨h315,⟨h307,True.intro⟩⟩⟩ (by decide +kernel)
  have h319 : s319.Closed :=
    checkCertificate_sound z319 s319 [] True.intro (by decide +kernel)
  have h320 : s320.Closed :=
    checkCertificate_sound z320 s320 [] True.intro (by decide +kernel)
  have h321 : s321.Closed :=
    checkCertificate_sound z321 s321 [] True.intro (by decide +kernel)
  have h322 : s322.Closed :=
    checkCertificate_sound z322 s322 [] True.intro (by decide +kernel)
  exact ⟨h26, h159, h298, h318, h319, h320, h321, h322⟩

private theorem close0 : (State.scan 1594323 2391484 7 4).Closed := allRoots.1
private theorem close1 : (State.scan 1594323 2391484 7 5).Closed := allRoots.2.1
private theorem close2 : (State.scan 1594323 2391484 7 6).Closed := allRoots.2.2.1
private theorem close3 : (State.scan 1594323 2391484 7 7).Closed := allRoots.2.2.2.1
private theorem close4 : (State.scan 1594323 2391484 7 8).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.scan 1594323 2391484 7 9).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.scan 1594323 2391484 7 10).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.scan 1594323 2391484 7 11).Closed := allRoots.2.2.2.2.2.2.2


private theorem allBranches (r : ℕ) (lo : 4 ≤ r) (hi : r ≤ 11) :
    Search (3^13) (powerSum 3 13) 7 r := by
  interval_cases r <;> first | exact close0 | exact close1 | exact close2 | exact close3 | exact close4 | exact close5 | exact close6 | exact close7

end OddWeirdNoFiveCertificateArithmetic

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd count deficiency primeEq excessPositive small
  have branches (r : ℕ) (lo : 4 ≤ r) (hi : r ≤ 11) :
      OddWeirdNoFiveCertificateArithmetic.Search (3^b.factorization 3) (OddWeirdNoFiveCertificateCoordinates.powerSum 3 (b.factorization 3)) 7 r := by
    rw [value]
    exact OddWeirdNoFiveCertificateArithmetic.allBranches r lo hi
  exact OddWeirdNoFiveCertificateArithmetic.noFiveTinyImpossible branches (by omega) noFive base prime coprime largest
    (by omega) odd count deficiency primeEq bound excessPositive small
