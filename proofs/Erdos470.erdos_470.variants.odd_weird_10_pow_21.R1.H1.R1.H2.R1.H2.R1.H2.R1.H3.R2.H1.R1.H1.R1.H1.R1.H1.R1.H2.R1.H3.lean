import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
For three-adic valuation 12 without a factor five, successive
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

namespace OddWeirdNoFiveCertificateFloors

private def encodedAdvances : ℕ := 3191625899939981136322454631748419334970917974506736574612983370178193977180316812787976688361892203146826282547449566601237215519168548374386683986351410594246259041121277553776543614676147861983572849396882957225696403213078033900601724017588416118087027517633111768191950734066320479457603099103851293676033297127083704932050177099802495045704163485761763530689597527492571039449919010766292961213442506238901305382749968191918150216368681407441160353745903501121333304440922561516675446816816340987786730079781180766964051102891873232044308343197117818737724411904283879287784282348372704147310924898002130280660216044620948028370320944927170764284921758026975504426010964334919836093549803816800716531037651880919521199481947762079018442382984163559382449317971546686795680806606428611315329915833458761406074432668596550864685543662426377033924760229771272852677240689761123636706199990503145825684750324642252531871762161692943033346688180245916746927623476475798360689874775086762598150635357794252980780728464747741668622827104147474666806212222535700624144631309950898997052824903437944370757470172802943932193612781031804565991559021350898103088121474206549514838227124359365079418430352575673032762014869985921921435158173540578157847318414599326319831566840541138818358987531435208764160557243893568432748560648733536231330542902921304017647770750550935048655787982039293862675053401083272952212467721132966399142165839252874688241656038780232145835483835555884030312328496915496788277591286968855450297186788870957225188263908663855268119592359019536436894758291327802631678557987586903350854065089027466882006639617364450450038471548389601535327409089085956217628639482327957473119021120226339051702972138093564257192972813700722784176915414096961320971856797608432835468445089428283676195502871178353955178391364100130591232549176684680747986529006278912770429618405340817970907196346367770820679272711332359516871679731404343398543020420372881850172609919125705991267982040246152488447235809729234441984568282197709326325245057792603681629111078023457221366579960091297371520731497362572140565008431817190879448281923218454861994318379920707062658787611324717625453955606795881526006623170764896070833153499092386555780282576003788358354130478817295290077791903899733564144501186777822775874311737682711752467251979011724055525121318046672217823458788119585782085484285733663049957682401471491878177901719302236821414108704703136061888870929746091154493018935504335702359275662892903556217272445469456011320285679791990695068251062492956821815628917585976830916156630569826988996034376833897290139013583779254605085550299226133625675010192011094047968016689340279763218129277334974264078249733827801751985163962075761622913979256079766459183446695020730676708174822123921655997166937905205707997100022919895533306833391941382717557095952686906663386539523901990743705227517833372735952518943312076177625014010432364590603918333941628919719170855935655385045358218291038988959118784896024102902242133346570130982742449637442067858455281772728083564501966378679617505148086494935408403269004230805247236301980564419246719060268749797349868210980116197477524876738336554782402778529049099351234365311139526068582580985116312358916565990947915065959096133117532227666375531650156660741940002698049355997566684093244777297777735898213442696576979619575130536800323461138970841090

private def tableAdvance (p : ℕ) : ℕ := (encodedAdvances >>> (11*p)) % 2048

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tableChecked :
    (List.range 1024).all (fun p => decide (tableAdvance p = advance 32 p)) = true := by decide +kernel

private def cachedAdvance (p : ℕ) : ℕ :=
  if p < 1024 then tableAdvance p else advance 32 p

private theorem cachedAdvance_eq (p : ℕ) : cachedAdvance p = advance 32 p := by
  unfold cachedAdvance
  split
  · rename_i small
    exact decide_eq_true_eq.mp (List.all_eq_true.mp tableChecked p (List.mem_range.mpr small))
  · rfl

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdNoFiveCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdNoFiveCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdNoFiveCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdNoFiveCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdNoFiveCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdNoFiveCertificateArithmetic.primeTest_true]
  · exact OddWeirdNoFiveCertificateArithmetic.primeTest_true p

private def cachedMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => (cachedAdvance p)^2
  | p, r+2 => let q := cachedAdvance p; q*cachedMinimum (q+1) (r+1)

private def cachedNumerator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := cachedAdvance p; q*cachedNumerator (q+1) r

private def cachedDenominator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := cachedAdvance p; (q-1)*cachedDenominator (q+1) r

theorem cachedMinimum_eq (p r : ℕ) : cachedMinimum p r = minimum p r := by
  induction r using Nat.twoStepInduction generalizing p with
  | zero => rfl
  | one => simp [cachedMinimum,minimum,cachedAdvance_eq]
  | more r _ ih => simp only [cachedMinimum,minimum,cachedAdvance_eq,ih]

theorem cachedNumerator_eq (p r : ℕ) : cachedNumerator p r = numerator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [cachedNumerator,numerator,cachedAdvance_eq,ih]

theorem cachedDenominator_eq (p r : ℕ) : cachedDenominator p r = denominator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [cachedDenominator,denominator,cachedAdvance_eq,ih]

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
  decide (147 ≤ n.gcd s) || OddWeirdNoFiveCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdNoFiveCertificateTerminal.lastPrime n s))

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
    have result := (primeFast_true q).mpr prime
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
      decide (147 ≤ n.gcd s) || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      decide (147 ≤ n.gcd s) || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
      decide (2*(n*p^e) ≤ s*powerSum p e) ||
      decide (1<p ∧ s*p*cachedNumerator (p+2) (r+1) ≤ 2*n*(p-1)*cachedDenominator (p+2) (r+1))

theorem simpleBounds_sound {st : State} (verified : simpleBounds st = true) : st.Closed := by
  cases st with
  | scan n s p r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq,cachedMinimum_eq,cachedNumerator_eq,cachedDenominator_eq] at verified
    rcases verified with (((common | size) | high) | ⟨positive,low⟩)
    · exact close_gcd common
    · exact close_size size
    · exact close_high high
    · exact close_low positive low
  | power n s p e r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq,cachedMinimum_eq,cachedNumerator_eq,cachedDenominator_eq] at verified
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
          (if primeFast p then automatic fuel (.power n s p 1 r) else true)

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
            exact ih (by simpa only [if_pos ((primeFast_true p).mpr prime)] using branch.2)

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
      (if primeFast p then checkCertificate available (.power n s p 1 r) take else true)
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
        exact ihSecond _ (by simpa only [if_pos ((primeFast_true p).mpr prime)] using verified.2)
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0x630,2), (0x555555,3), (0xc60,2), (0xaaaaaa,3), (0x1863,2), (0x618,2), (0x1860,2), (0x8630,2)],
  #[(0x3060,2), (0x618c,2), (0x6183,2), (0x1bd5,2), (0x3180,2), (0xc18c,2), (0xc183,2), (0xc618,2), (0x55555555555555555555555555555555,16), (0x5555555555,5), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0xdea,2), (0x3186,2), (0x18c,2), (0xc603,2), (0xc306,2)],
  #[(0xc063,2), (0xaaaaaaaaaa,5), (0x30c,2), (0x3183,2), (0x555555555555,6), (0x60c,2), (0xfdd8,2), (0xc186,2), (0xf555,2), (0xfbb0,2), (0x7aaaaa,3), (0xc318,2), (0x3063,2), (0x7eec,2), (0x18630c,3), (0x7aaa,2)],
  #[(0xaaaaaaaaaaaaaa,7), (0xf55555,3), (0x63018,3), (0x618c3,3), (0x55555555555555,7), (0x61830,3), (0xc181,2), (0xc3,2), (0x183,2), (0x30c618,3), (0xf760,2), (0xc0c,2), (0x60c18,3), (0xc060,2), (0xaaaaaaaaaaaa,6), (0xeaaa,2)],
  #[(0xc0c3,2), (0xc60c,2), (0x6f55,2), (0xdeaa,2), (0xbd55,2), (0x6180,2), (0xc18c0630,4), (0x186,2), (0x318630,3), (0xd555,2), (0x180c,2), (0x618c30,3), (0x180,2), (0xbd5555,3), (0x18630,3), (0x6f5,2)],
  #[(0x79ef,2), (0xfeec,2), (0x603,2), (0xc3186,3), (0xc18c063,4), (0x180c60,3), (0x37aa,2), (0x3f76,2), (0x1860c603,4), (0xdeaaaa,3), (0xeaaaaa,3), (0x6f5555,3), (0xf3de,2), (0xc030,2), (0xd55555,3), (0xfbb3,2)],
  #[(0xaaaaaaaaab,5), (0xc60c18,3), (0xc180,2), (0xe7bc,2), (0xaaaaaaaaaaaaaaaaab,9), (0xc79e,2), (0xf763,2), (0xf5555555,4), (0xc300,2), (0x7f76,2), (0xcf1e,2), (0xfbb1,2), (0x60c60,3), (0xbd555555,4), (0x7aaaaaaa,4), (0x3030,2)],
  #[(0xeec0,2), (0x79e3,2), (0xc1830c18,4), (0x7dd8,2), (0x1860c0,3), (0xf555555555,5), (0x18306183,4), (0xbd55555555,5), (0xdeaaaaaa,4), (0x3c78,2), (0xf767,2), (0x3fbb,2), (0x7aaaaaaaaa,5), (0x618030,3), (0xf79e,2), (0xf78f,2)],
  #[(0xc18c0630c6,5), (0xbf76,2), (0x60c3060,4), (0x60,2), (0xdd83,2), (0x6183180,4), (0xdd9e,2), (0xc18630,3), (0x60c3,2), (0xde3c,2), (0x3180c618,4), (0x1860c60,4), (0x6f55555555,5), (0xc1831830,4), (0xdd80,2), (0x1bd55555,4)],
  #[(0xc6031863,4), (0x3d55,2), (0x30c18,3), (0x37aaaaaa,4), (0xc3063,3), (0x6183030,4), (0xaaab,2), (0xc183180c,4), (0xf76f,2), (0x6183063,4), (0x37aaaa,3), (0x3d5555,3), (0x78f0,2), (0x55555555555555555555555555,13), (0x63018c318,5), (0x18c1830,4)],
  #[(0x33d5,2), (0xeaaaaaaa,4), (0x6f555555,4), (0x7bcf,2), (0xc1818630,4), (0xc1860c0c,4), (0x60c183183,5), (0x618c03,3), (0xc3060c60,4), (0x618318,3), (0x619e,2), (0xfdd9,2), (0x1bd555,3), (0x3eec,2), (0x7aaaaaaaaaaa,6), (0xc6030,3)],
  #[(0xdeab,2), (0xf55555555555,6), (0xdeaaaaaaaa,5), (0xbeec,2), (0x180c60c186,5), (0x618c3063,4), (0x18630c18,4), (0x9fbb,2), (0x1fbb,2), (0xc18c1863,4), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0x618c3186,4), (0x618303,3), (0x618d,2), (0xeecf,2), (0x318060,3)],
  #[(0xbd56,2), (0x60c18c0630c6,6), (0x3de3,2), (0x7aaaaaaaaaaaaaaa,8), (0x183060,3), (0xc0,2), (0xc7bc,2), (0xdeaaaaa,4), (0xd555555555,5), (0x1bd5555555,5), (0xc78f,2), (0xe78f,2), (0x6018630,4), (0xeec3,2), (0x555555555555555556,9), (0xc3063018,5)],
  #[(0x183060c60c,5), (0x8186,2), (0xaaaaaaaaaaaaaaaaac,9), (0xdd86,2), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0xc018630c,4), (0x180618c3063,6), (0x1bd,2), (0x30c18c063,5), (0xc18c060c183183,7), (0x3de7,2), (0x3060c18c1863,6), (0xc3060,3), (0x618c30,4), (0x19ea,2), (0x6183180c60c18,7)],
  #[(0xc18183,3), (0xc030c,3), (0x1860c603183,6), (0x7aab,2), (0x6f555555555555,7), (0x183060c60,5), (0x5fbb,2), (0x5603,2), (0xfbb7,2), (0xc60300618c3,6), (0x30603,3), (0xc31860c60,5), (0x30c6180,4), (0xeede,2), (0x18c3060,4), (0x618c30630,5)],
  #[(0xc030c618,5), (0x18c063,3), (0x60c0630,4), (0xc0c318630c,5), (0x318630c0,4), (0xc6018,3), (0xf1ef,2), (0x78f7,2), (0xdeaaa,3), (0x6183063018c,6), (0xc1818630c,5), (0xc3060618c3,5), (0x1bd555555555,6), (0x7aac,2), (0x555555555555555555555555555555555555555555555555,24), (0xf5555555555555,7)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 40920957 76527456 19 2
private def z0 : Certificate := (decode 4096 (inflate 72 0x1e0c34917d73a357cb078f6c630d8b46bf6a0f68cf2e0d89d25af363a1d3d5c3c0f6325ddc078f7651ec2577be1e1e5d4ab53e18792869bbad5912eeb4de3c3ccfd79733d86dada0463d4de1e559edb749)).1
private def s1 : State := .scan 450130527 848179304 19 2
private def z1 : Certificate := (decode 4096 (inflate 110 0xf120fa87a42e6b48c0312be6767d20f80461995161da9e07be55e5ee836f1ed80f785c155e6fc30c28310c6207d09e78f2c1f6e5603dbabcbfde4f3a15603dba8d71b3cf15c85b36ccc61833caa78b5af1e2ea55b1dba8de5954bdadbf3d4ac8f5d9e1867a5c5cd9e7b6a9c2d69e79b54b83e76d8dea5707aec3d31)).1
private def s2 : State := .scan 4951435797 9336349632 19 2
private def z2 : Certificate := (decode 4096 (inflate 96 0x7f322b2589c90b62f77577d7dba64e7d574d946956c5937183cf171da87ae0bf3c0780f1ebbe05042c03f7d0afddf15c0fc33c7960fed2f5d5035703dba8ca8078f35a5737cedda4f2ac4edd5e3c5d4ac4f9dafcf52f0f9dae75eba9a37a5e3d4b5ad33af1ea5707aec3d31)).1
private def s3 : State := .scan 54465793767 102706223240 17 2
private def z3 : Certificate := (decode 4096 (inflate 114 0x2d987064222c18ca8629506183024f0d01d30c71d8a7569cc0910300d353077187498c751e43ff680e6f589e61c31ec7acd2085917bbb8c1e78b8ed50aa4030071b85c15701fc30618344384b5ee838343237035c55c63633cb9e16bbb9860ceaa64e6078f52c8f9daef1e97b5a186f2b43e763db795a1f3b0cdbcf52e6b4f75e)).1
private def s4 : State := .power 3720087 6377288 11 2 2
private def z4 : Certificate := (decode 4096 (inflate 165 0xf75e3c062bd3c4a5867a5c1f5b7493daecf746c45f1c1693c61cc34d2b9bd761e7baf4f1e8463dd56876ed10aebb58af06141884446f21706ad061833aa992f7330c53cf755385ef5b773b9febb5858b1ba7f731a8f3b035480725b7987a2009efc7d3dd9b80c03d1836486110ac41fe206000c18c199fc6a351a8d2b1c2ff3b1f9ee7603af03cf1e583fb48170b9d0e9e1e03cf00363a0f959c3c3c5c725dfc720d5d9b201813d3049e4b6f60061eb3482750cc5f7737cf6bb)).1
private def s5 : State := .power 3720087 6377288 13 4 2
private def z5 : Certificate := (decode 4096 (inflate 83 0x571ea5971c1d8dc766e6019132eeb5eefb6ed12230ea05b9795737c19834d45bbad4f52b93d763d763ddbced752ac7818a11925a60fdff1c36b5e5403d2a5637cecf08aeb0b1b3fb07a505617aec7879752ad4f867b3e35af76f3b5d4ab)).1
private def s6 : State := .power 3720087 6377288 13 2 2
private def z6 : Certificate := (decode 4096 (inflate 123 0xdc2833d2caae630f672b87bd92bc1edd4dc7dea5617aec787b60d3516eee51e1e75e79bbad5912eeb4f67b3e07cec7b779da5eb3a0c422231bb97b707879b1d0e9eae5d4f12d3787b395c3db7ac043bd2f2a01e3dd78aeaf5dd413e761e44caecf5d8787aef2a95d9ebb0f0f5de552bb3d761971b1e02c97b9857ede763ddbcec3d3edba8c3d2daf596)).1
private def s7 : State := .scan 3720087 6377288 17 3
private def z7 : Certificate := (decode 4096 (inflate 18 0xf6de6f2dd7abd5e9bcf67b3d9e9bcf67b3d9eabd)).1
private def s8 : State := .scan 3720087 6377288 11 3
private def z8 : Certificate := (decode 4096 (inflate 140 0x7f1e06112cf7322b2589e74f57b0f0f1e2e36f03ea00360573ee8363a0f5d055791ecc7878f2c3cf0d19e03c074f3cf8c1e1ee74e57bd19e5c03cfb01d787879b1d5505713f5bafa6b9d8fc783050d8af7331e2fe3d77c2516eeb53c5cebdad2c4fad971e26fd0b62de91e1e941747ced70af4d15f6f3d4d15f6f1e95a1f3b68fc647c33ce86d1bd279eeaa581f5b2ef37b5d767b6e9ed6ecb6ed10ced5)).1
private def s9 : State := .scan 286446699 545258124 29 2
private def z9 : Certificate := (decode 4096 (inflate 91 0x7a47068646e06d07eb6f12f170d8def6021de9797161b3ea07ab020ef49e78f2c1e3d7540dfb6683d0726edcc078f765989757ced71b3cf0f367c24ed5fc4dfc7b5a55b5f1cc1a234ddd6a97ba5ee663c3c67ee99d30f229bb52a9663d4f2cdac7b6aa79ed31)).1
private def s10 : State := .scan 3150913689 6043277541 29 2
private def z10 : Certificate := (decode 4096 (inflate 104 0x7c2a4f5406790ac2394d8783d600a7a43055887f0df741e26e3c60f5700e9e85c15dd26b444b69066f590d7661e01d3d0a91e64f56455de9797e01da9e07be50f6086196c332ac6fe1c25ade3dd94783cb39580fbe3dd95e2e785b35ee6618bbc3c7b63db556ee6601bf1ca3dd24c7c6941587967)).1
private def s11 : State := .power 26040609 45438177 11 3 2
private def z11 : Certificate := (decode 4096 (inflate 179 0x7b84cf0cd69e6dd4c3c50161e0f5af9d243e603168896d386ac57b7502838daad877a5e1e5c0c0959be32c194982579a5737cec3747f0ab2ac6f9da152bc9bd6cd89bfc2557708a862b65617aec787b63d3517cd6db6dab0973aec3c30cbe9e6f589e49c6f3082ac13edd46b82fe1ece18e3bbfdb37a4305785a5e158bb67a6304359f9daef1e01d3c3d705fc3c79754c165811e5fef3501ebbe3270968dd070a61ca95cdf3b1bc786095e4deb66c4dfe54ab2be18f0f141cbd5617c37099f002c6cc7a9b6ac25cebb)).1
private def s12 : State := .power 26040609 45438177 13 3 2
private def z12 : Certificate := (decode 4096 (inflate 103 0x79e6cf2aa1d777163473c6c7c36581e767831bade5958329cc083861876e8d2b02f7a46060315b2c6dcf0f3d231aea78969e22d2f5b1f5b2e3a1ba5ee61437f53e761ba7b227894bd9ed3143aeea06678f2c1e3db1dd4bdb801d3cb7adb54bdd3663cb9d54c9cc5c5aa5747aec1e667b4c50ebb)).1
private def s13 : State := .power 26040609 45438177 13 1 2
private def z13 : Certificate := (decode 4096 (inflate 151 0x3d78f0d245c07ae57a3f0c3c1e5f9e6c03db56327c3f3b5de1ece570f6deb010eccde8dad8fadbb2aa9b37a4787954ae4f9dafdfd4f9d86e9ec89e3d0bc7baa9e366acac33018604967962c6e9fdcc6a3cec0d5201c96de61e88027bf1f4f766e0300f460d92b798743ba8d46956c03fb7536c3854af26f5bd2f2a01e952adaedd4cb8f12f780aac2f840cbbcae0f5d865de7a5707cec674f3dd54b0b9b7998f607aec3cf52dd24f6bb)).1
private def s14 : State := .scan 26040609 45438177 17 3
private def z14 : Certificate := (decode 4096 (inflate 56 0xe11e5ceaa5e1f5b2ef7baecf6db3dadd54de3dbf5dccd779b5ddb00c30780cf5dfdd54d97b99afc3d9fbc6ccdb6dbf7da7a6db77815c66bb5d4b74cbbcacf5)).1
private def s15 : State := .scan 2005126893 3826372800 29 2
private def z15 : Certificate := (decode 4096 (inflate 95 0x3c0c1bb9b8f648c9b5b86c77e01b3c7b2464d7ed41ed19e5c1b13a1f9dae383e9364ad07b751ae3b507b467be41a0fcedb1dc586cf811825a797050734ab0be1b84cf3dd78c56b71e25ef0b7cde93d1b5727cec7879b54ae4f5dde65074f427a36ab1e1e67f6a94279ed31)).1
private def s16 : State := .scan 22056395823 42408965200 29 2
private def z16 : Certificate := (decode 4096 (inflate 100 0x1e4b3cb2b0653981077ae74ac9b94e8c31ccecfa4033f8d2acb2fd6dd8783d69c53f3a5651dad1e78e1594787b60bbfea06e4c10b00f7731d18f170d8efc0790aacc6f7d50c3791b85ab81edd4db1e1e61a696f6663679e1e6cf849dabecf3c0c18dc75edceffc2bc35674c7e018dab09)).1
private def s17 : State := .power 182284263 318864400 11 3 2
private def z17 : Certificate := (decode 4096 (inflate 146 0x2e15e4ba54ab179d8f71583e5cc2bd9217c1eee63a30312ebeb3e4858db8f247060c630e07e76b861e61a69fa53238556556d7c718c0d282ce8597860c7bfa114eace3dc6060af633183e2fd767891fe77fb66019e436470c99e28187d657b5718b85ce8c8e4dc7b24314b431270671d5643bd2f2e2c361db956837b9861fbcb72b01f863dd9662fb776e40d313357f137f952bcbe768e862b658bfcbd583d5eddd2ebb)).1
private def s18 : State := .scan 2369695419 4464101600 19 2
private def z18 : Certificate := (decode 4096 (inflate 109 0x171e7b99d9d7d3e305d27bbb954ad3cdeb13cc38607b182f13ee0f3e3079e2e3b50f5c17e79d7a08cd94b0e154355bdf0c7b93832370b57b7ced500f671e6d58495ddebb3dd95e2e7b6a6ee0c6ef2bc3e76bf78d8edd5ef2caa5ed6df9ea5647aec183755a1dba8c7baad0edd463dd7a5707aeea05707aec3d31)).1
private def s19 : State := .power 182284263 318864400 13 2 2
private def z19 : Certificate := (decode 4096 (inflate 196 0x7dc59ed3b81bcad3143aeee322a5c34628f9a3a6d6e14186334b13eb6e3ef52b93d761e3db569a61f68c26c86a9557f60f814113c7f5d8f239371ec24bde63c5c4197d8acaa06af27b751e1891832b65717aec787b63d3517ed8850d5a9f3b1e1e6d52b93d76063dec254c36eaf20e188fcf0c14001c761112f6180c3d10600c3000b16360e63928de071a8d2b427ab7186284c5b5a3239cf8b46e60ab45d9986cfa80f00e9e1ebbe68c9b5b8e1061a69cbd08f3c3ceb2b9b9fda5ebeb998183442d8f9dae363d10b7ad78b9d54ae4f9d8067a59b7958f7e04c50ebb)).1
private def s20 : State := .power 182284263 318864400 17 1 2
private def z20 : Certificate := (decode 4096 (inflate 90 0xcf060d11a7be3faf5b6d537862471bcb25f0c3c9434f7c0d7581f0cfb6ef01e1150c56cac2f5d8f0f7659898abf65552e8fad970af4c15f679581ebb1ebdd77fd8978d4f861eba95c9f3b1e1e6d52b93d77daa228f9a7d5eb61bcdb6ea35dabd6dbd5ddb0)).1
private def s21 : State := .scan 182284263 318864400 11 3
private def z21 : Certificate := (decode 4096 (inflate 123 0x4fe277ab9d763c3018502808f41f495d183023f1dc1cf62a188348e1b5d0c6a2e93d300c22178dd46956827f9d9e7c60f5e6fe3d703c03da300b8d82efbc9e1e2e141c88194f9a460b86f77305fa570f3b9f831e5c881932d2c7003d19ac2bd56c9ec560ec6a631a0e630047ea40397eea34ab4e3fcec7e7b9d8f86f33af57a59779bcde563db6dab44)).1
private def s22 : State := .scan 14035888251 26794175532 23 2
private def z22 : Certificate := (decode 4096 (inflate 112 0x7852e62706fbba3f06c3863d9108e0320c309b21aa5558f81b1ffe77544f06088e695653bd2061f179144e325653bb98d9cae68c06d58cac7d08cba5e1e0fd6dd96771c1bd818766e15a83c7bd92b01edd40a0e0f595c9f5b7c6a8400b9b3fb07a54c59d30780cf5dfdd54d9bd23f22749498286b363d10ce8f2a99d7b6d)).1
private def s23 : State := .power 1275989841 2232847961 11 2 2
private def z23 : Certificate := (decode 4096 (inflate 159 0x5403c0c31b54d12d8678def8483d0d58df3b477586176e8558bd6cb851830adbe9fced71e0b2000aed0e0aad23d998722a5c346f3e5693f0d23834323703683f5b6c38547e9f092bbbd763c31c35834d2cecc0707acac1ed672b179d8f06375bcb2b0653981070c30edd1a5605f31f1c1643e0315ee75c151b8b0d9f500675e325763bba2b7495e30ac877733219351bc0d7f73ae0f1ef01559ddba81464300d312f6ceffc2acaadaf8e3181a505947c092ebb)).1
private def s24 : State := .scan 16587867933 31259871454 17 2
private def z24 : Certificate := (decode 4096 (inflate 114 0x31a58e007a335857aad93d8ac1d8d4c6341cc6008fd48060140a0e1b07a060c610a8e4a231d43697fda300c4af99d9f483e011866546e2de079e1e3cb0f3c346780f406c83bbd2324706e4980fcedb1dc587785580ecc78ae0f26259d99e18dde5787cec374f644f15f6f1e95a1f3b3c50cf5385ad3cf75538731da552e2e731)).1
private def s25 : State := .power 1275989841 2232847961 13 2 2
private def z25 : Certificate := (decode 4096 (inflate 108 0xbf00e9e5617aec1913364a6274d30fb4f12ebec569f344cdadce8383d65585f3b5fcf4ad4f9d818f755ca986dd5e41e6c86a9557f600a064a11389c420c193dd2bd67ab70a3061df37c11cb5f61b3ea00ca3c6e42ab29d998d0a61e3d96eeb53c5cf015617cecf14181a506cafd9554bab9d7158f7e04c50ebb)).1
private def s26 : State := .scan 1275989841 2232847961 17 3
private def z26 : Certificate := (decode 4096 (inflate 66 0xcf758bf9ef425eb8360676ea3cdef75d9e95ae3841869a72f423f22b3df0f5d607c33edbbc079b0688d3775aa5ee9cc1e5d4f1bd2f9bcec379b7dbb01ea79ecf533af57a59779bcacf5)).1
private def s27 : State := .power 8931928887 15630732888 11 1 2
private def z27 : Certificate := (decode 4096 (inflate 135 0x1d3cf00c44caca7774ae470aacab1be76060f6ee975d8f0c7f08a45a11bdad415705f6eaf0c123fceff6db2b20864c30d245c07ae57a3f0cf3679e060c6e3af6e6f36ac252ebb1e41cc70d9ed4c01626341e211f86d5647fa98ff8ae7bb5b85030f8bc8a27192b29ddcc6ce573460790ab51edd5e183f7fc70d7f12f170b9d7ba155a0ecd6a78b9e02ac2f9d830c1e033d76374f59d8ebb)).1
private def s28 : State := .scan 8931928887 15630732888 13 3
private def z28 : Certificate := (decode 4096 (inflate 112 0x7bac50d4f2cede1b23e3b15ef123d2b53e76019e96f01560f5b6cf0c4bafb159540d5e4f6ea057acb775abed00314a583c067aec787b6a9775a197795a62875d86d9e1bb2bc5cf0b66bdcc2ec679e5d4b4b9b18f6d561fb4f7b043e1a02f73b1ed867f5eb6daa6ffbaa9b37a433d507be3ebbb60787d9ed667b3d2b5de55)).1
private def s29 : State := .scan 62523502209 109415927377 13 3
private def z29 : Certificate := (decode 4096 (inflate 83 0x7693cab079d9e6c699c3ace5753bbb8c30a11d25313a6987daf0896d2a90ac7c10b2df5d8f22374bc2ac07663c5707b5a66d99871b70e607aef2ab0f7d003daef854f2deb5eefb6ef01e0c1a234fdaf36ab8f7c7d5eb6db6d5379ec7b42)).1
private def s30 : State := .scan 437664515463 765912288800 11 3
private def z30 : Certificate := (decode 4096 (inflate 93 0x1e3db1e8865775a861a48b8f6326c3f3b5c28c87502dcab41d998708ad98abf1f7a95c9ebb037f662570f3b5de3c3cbb07b4d30fb5e112da6b958efc348e15595637cec3c7baf4b43e76bbc7aea70bdeb6ee765fdeebb3d2b5de7b6ba3d761f379d9ecf52cbb1eb44)).1
private def s31 : State := .power 531441 797161 7 6 3
private def z31 : Certificate := (decode 4096 (inflate 113 0x15c7f6fa5ecf1e1ee4e33af170f6b746b9d060c1baad0edda215d76b3a1ac5f4cf06bbcac5e763dd07fa30a1e42f8931822218ad959debb01c1d8dc75edcf41094baec790731c367b530058a2e3790c155cf7b347dea5edc70a3e06e497370038456d96eeb57da0062949836067c30f5d4ae4f9d819132b1e5d4b3bc2e330ab)).1
private def s32 : State := .power 531441 797161 11 3 3
private def z32 : Certificate := (decode 4096 (inflate 10 0x6de7b3d9eabd76bb5daeb)).1
private def s33 : State := .power 531441 797161 11 1 3
private def z33 : Certificate := (decode 4096 (inflate 7 0x1f5de6f2db79bccb)).1
private def s34 : State := .scan 531441 797161 7 4
private def z34 : Certificate := (decode 4096 (inflate 93 0x3f773fcdef5353fc2efb479dd3ee97fb75b43f6a9607ed66fb15fa79e69fc2f3a0c7bfa114eace3dc6f8cc61c5513780d815cfba0f941e78b9d18069bc3a0c0c895f234e1b4f0aca3c3db05de3d701e03c7bb53c0f0f5ce97c1eee64bf4ae1e761fcbeaa58be99e95)).1
private def s35 : State := .scan 695656269 1377494208 199 2
private def z35 : Certificate := (decode 4096 (inflate 124 0x187afb61e80f492f3a3c078f76a781e1e2e3c4bdd01d59c7b8df198c18001b5f2b0e27042c078f76a781e1e2e3c4bc501d59c0051aea8d2ac011c85441bd21665600d1b81b7bee83e5079e2e746018012b30e87a4188a33e1267479e2f3f60f0627b530f42ec83c0601a5ead703c5c7c6865306f640033caa56301ec62e363a32181e85aac3d0a1baaf3704)).1
private def s36 : State := .scan 695656269 1377494208 163 2
private def z36 : Certificate := (decode 4096 (inflate 137 0x61e1eecaf03c7b2211c0641861364354aabfb005e374ac01c9a0d23f4e0eb305573ddee668474229d5cdc10b66fdf1e2f3f60f1ed82e0a9802c4c683c423f0daa8c51e55ff1d57ebb0f0335306964367b53b74155ed77b99806780f1eed4f03c3c5c7897ba03ab38f71824f1b90c6956159333c06cfb8b781e1e1e1eecaf00c7b2211c064186f218d2bd2f3a0c7bfa03147c02085d17bb99b75)).1
private def s37 : State := .scan 695656269 1377494208 137 2
private def z37 : Certificate := (decode 4096 (inflate 126 0x20c309b21aa555fd8028192844e2710830442c263004820d14de0053caadd46956ec7f9da7860bc2c99ef73300c78f143002c4c683c423f0daac8ff4039177030c092cf2871a8d2f91f6601b3e1d06066f3046140a023d07d257460c08fc7706c037f50ae91a8ccbd9108e4a208a83faec78f741b00f063064e3dc60d2dbfe3359c81a1b0e67e76305610d44fb09)).1
private def s38 : State := .scan 11826156573 23493928992 347 2
private def z38 : Certificate := (decode 4096 (inflate 101 0x1358847e1b5591fe8067a8d2c0c0c0b9438c114a0c42971b98590028141e5581208edd25661754fba538cab02411dba4acc2ea90d93071f86d5647060c63208839c488193293833f105580621c608a504606f82162440c9931e7cb09dcc98f215803264c7b0003e32a55cddaa581e95a5104)).1
private def s39 : State := .scan 11826156573 23493928992 293 2
private def z39 : Certificate := (decode 4096 (inflate 113 0x14bf97832ac0904761d40870621d120031801108831a51d43687ee1076041c311f9e18280038ec2225ec30187a20c0186007c8ff20f0720835da440c996963801e8cd6156edd2c271ee30696dff19ace40d0dba0c51f00ff163071c0641861364354aabfb005007b028c18211e0cab02411d875021c180c19e171a5581dab24)).1
private def s40 : State := .scan 11826156573 23493928992 269 2
private def z40 : Certificate := (decode 4096 (inflate 139 0xc0311f9e18280038ec2225ec30187a20c018600162c6c1cc72518a05d5038d4695c9393442380c830c26c86a9557f600a064a11389c420c110b098c3d038d46956c47f9d801108e0320c309b21aa555fd8028192844e2710830442837c8d469fc3fc260e4106bb4881932d2c7003d19ac2bd56c6019e031a8d2ed1ef730a1801626341e211f86d5647fa01c8bb81860496796267c03a85758d443f09)).1
private def s41 : State := .scan 11826156573 23493928992 233 2
private def z41 : Certificate := (decode 4096 (inflate 132 0xf8cd6720686dd229068348e7108304aea50e8a83fa85632d46440c996963801e8cd615eab64f62b07635318d073180ebdd43c17f9b22064cb4b1c00f466b0af55b27b1583b1a98c68398e5f1a8d2ad04ff3b00c06069e18280038ec2225ec30187a20c018600162c6c1cc725dfc7237218d469fa3fc718e0d769103265a58e007a335857aad93d8ac1d8d4c6344e33d42d29ed775)).1
private def s42 : State := .scan 11826156573 23493928992 193 2
private def z42 : Certificate := (decode 4096 (inflate 120 0x8b0632a18a54a2087027ca75187064222c18ca86030f59a410b223a8ce000c60044221419e45a154a89423b860d07f8b4f79480fd86030f4418030c002c58d8398e4bbf8e41abacfcec60de5f774561d40870621d120031801108850679168552a25080668249fe2d95e530afd8028192844e2710830442c263004820d14d546a34d25fb753f19)).1
private def s43 : State := .power 40920957 76527456 17 1 2
private def z43 : Certificate := (decode 4096 (inflate 154 0x2e363a18781860bbc1ae03c018f74382abc8f983c3c7961e78648313b0353e68d91fefb905711fa1797e0c5a2973701807a306c90c2215883fc40c001831b8860b100c313b9e0633206a630211159700e0e009c0180c001806245bc8557430c3875767603cad000112875040c0083b1b63d4ea750b4aba881d006030f4418030c002c58d8398e4bbf8e41abb36403027a6093c96dec0a500e9511034de1d5301b563318ea1c9bfbe0fc08b9e6)).1
private def s44 : State := .scan 777498183 1530549120 131 2
private def z44 : Certificate := (decode 4096 (inflate 86 0x23d76cf07955640f3c0f7cabcbdd06de3db01ef0182ac06018b9629bd30559e385651e1ed82efed415610a93d50186f9a1581e7878f2c3cf0d19edab34401824f06d9626e3c6baa05070618db4ac3cb8d7901aa552b2e349305a954c759b587b19)).1
private def s45 : State := .scan 777498183 1530549120 103 2
private def z45 : Certificate := (decode 4096 (inflate 126 0x32fa79bd62792718baa7d6444bf5b76a1eb82fcf01e03c7bcb3c5e7ec1e3db0dab3482186f603fceff6d3d8b0606f30e931ecd651e1ed82ef1eb80f01e3dda9e07878b9e7d055e87fa706e0f5a714fce959476b5e1e1e7ca3c0f6c60f01b3ee2de0787a43055c87f1d61e0f58029e90c155e877b998012ccfe5f4f2a82acf8c1e78b8ed43d705f9e03c98c10b367)).1
private def s46 : State := .scan 777498183 1530549120 83 2
private def z46 : Certificate := (decode 4096 (inflate 158 0x1e18c3863d9108e0320c309b21aa555fd802803d817f9a07f5d87b84cf3c0f00e9e79b03387b8fcf0c14001c761112f668bfc5600d44f1b5f2cac194e6041c311f9e182803d92460ae6b94d40787b60b8f9478ae03c0363780787908f043741198c1695fcd907d7dfd08a7540f018d2b4cf663c0f6c60f01b3ee2de07878787bb2bc0f00fed21e031a58a7f0c18c5577d7db9c35669ce29dad1e1e7868cf01e03a79e7c60f5e6fe3d703c32318523f9db31)).1
private def s47 : State := .scan 777498183 1530549120 71 2
private def z47 : Certificate := (decode 4096 (inflate 149 0x3c88442833c8b42a951284770c16f0c41cc28141cec6152006429939f6434313b883021de0e7b7a43ba8d46956303fb757861e883006180058b1bfc8229cfebb9dc7003d19ac2bd56c9ec560ec6a631a0e630047ea40300a05070d83d0306308552030039546a351a56bae4cf0838623f3c30500071d8444bd86030f4418030c0018377ff208febba80f00e8f03af1e06030696dff19ace40d0dba4520d0691cbe351a5618f5728)).1
private def s48 : State := .scan 14772465477 29156960736 109 2
private def z48 : Certificate := (decode 4096 (inflate 102 0xc060c6c7bbbf2f065581208edd2b3ba571def48079b1d079ee67675e7a8d2f13edd5e44321f08a45a1111e1c15c569c1ea291e1d4c186f3e82bd2d230ee643e11467c0a086088643e114bc416d190005758d139a2050117ae8306f3e580334e03e41621ac0cd2ae111bcb0300eaa560f60504)).1
private def s49 : State := .scan 14772465477 29156960736 79 2
private def z49 : Certificate := (decode 4096 (inflate 110 0x2e2c3c942271388418221613180241068a6f00281403022c0c83182fa18cf0329cc089c63a8e73faec1fee30696dff19ace40d0dba4520d0691ce2106095d4a2719ea1614f5f604e7d574b9438c114a0c42973bb7d88c60083c4fa8e43faecf11eeefcbc195604823b0ea0438310e890018c3d927f8aea1a8bddab09)).1
private def s50 : State := .scan 280676844063 554058781440 131 2
private def z50 : Certificate := (decode 4096 (inflate 94 0x22f5df5e82086bbd80f3dcc8a81a5f6454c98318aaefac675e82392a203fceff6cc0c6411b15183e5f4f37ac5bac831937e77fb6606320880cbe9e6f0e634a20858aa7d61b1fab748074ad3cde1cde82ac0601895f31bd3e558621b5d1ec24ad0ad6158300397ac25104)).1
private def s51 : State := .scan 941182011 1836658944 67 2
private def z51 : Certificate := (decode 4096 (inflate 117 0xc30a1e02f2d5af2fc03b53c0f7ca1e1ea0ab4c0d4e50f9f427ab878ec0187b047cd7d9f501e01d3c3d705fa60b7abcce5eae67b751e3db18c30ade983b24d50ed201e7c60f3de60ab19bdcc2f9ab98c3c1ed19e5c03c78baa7cc49318d86cfa8033af192ca3c1e3d70a3061672c543b50b61b3c31422cbbc7aef2a9587abd759edb7c8)).1
private def s52 : State := .scan 941182011 1836658944 47 2
private def z52 : Certificate := (decode 4096 (inflate 126 0x1feaba5ca1c608a506214b9ddbec4630041e0e63a95b18377ea308febb03a02b878078781f7161f2878188718229418852e776fb118c06d5927f8ba879498e3bbfdb4f71b1eeeca2305c67bb9994f50547e382c8002bac6fe4118151fb01d787879f28f03db183c0778b23ee74c3c8b76bec3995cb14c0c9c15dd26b8b781e7878f2c3cf0d19e03d67823b6d731)).1
private def s53 : State := .scan 21647186253 42319683168 67 2
private def z53 : Certificate := (decode 4096 (inflate 102 0x2a925d0408bedf5ddc5bc0fce44b3c0698c10df2de7c5819ff39cb6c430a3622556035d9878074f0f5c0f741e64f56455d9be78b18af668b9b5d8efc03b53c0f6d5921776e00dd8023fb12b18030c38746e16b36f68c02ef8120c1912af2f2fc0f801581912a495b460f80181bcb31ea65df24)).1
private def s54 : State := .power 40920957 76527456 23 2 2
private def z54 : Certificate := (decode 4096 (inflate 162 0x29e1e68e005dd6bc5c6c3cf733b20cf2410cb7b3c1835148f0ea60d2ca7cd20898a88618732b962aba3d84f39ef70ef9828d5982ac7020cf1664f50556abf1d17b444b68f5821865a3099c381830f218030c38746e16b0a5ca960630607a02b06799e0aae4f9d8f110b098c012083453780140a01811606418c17d0c678194eea80060c09ec4a9f2482751443f7731d0190952bd4f3ac075bcb2b0607a34af13ceb511cba9faf779e0f5a714fce99af61f8015c9ebb)).1
private def s55 : State := .scan 1186707753 2295823680 43 2
private def z55 : Certificate := (decode 4096 (inflate 120 0x78c3d815883eaa0ab4c08cdbc78078f0f72092e8268564befaa03c03a787ae0bf878f5056149a77f48737a7cae27b751e0f1ed8de01efbcf95693cc0783da33cb8079b12c6dc0d7fbcd407aea81b43568088862b65677aec3c7bb2ca95adf3b0c6c67973c2d580c91f1d63633cb9e16b1b19e6b5200f2a967c2a1ab036d679b5578f5379ec7b8c)).1
private def s56 : State := .scan 34414524837 66655414176 41 2
private def z56 : Certificate := (decode 4096 (inflate 110 0x611ebb6780c0785c15a169b8b781f9c896780d3182175bebb3c77f833182336bec0b8b781f9c8901aad056d6adc30f8bf62556039bdcc363bf00ed4f03db56485633dc22522a5ec5a36be583c7b63ba9925a0c91c1b926096d7078f170b9e06af6f9d8192383724bfb3a8078f35a561e061423787a5ec36aa3ffb75)).1
private def s57 : State := .power 40920957 76527456 29 1 2
private def z57 : Certificate := (decode 4096 (inflate 167 0xecaf363c2dbd0695f322a063d4159d693dda225b48337ac86bbd2061f17c9300df342cedc3c3c88dd2f0ab01cea2218d12018df88b78c1e56d89bc3d4e60a3742e5b4c218dd6f2cac194e604be34ab6cc99fa5537f70c16f0c41cc28141cec6152006429939f6434313b883021de0e7d8a3d07a74580725000627a6088302bb8d06018011c061bf3bd4ea159c8ff5d878318aae8f64865bd8c5c76a1eb82fcf01e03c7bcb3c5e5e6d5ce9791fbe01da9e018b962ab3055ce04df96)).1
private def s58 : State := .scan 1268549667 2448878592 43 2
private def z58 : Certificate := (decode 4096 (inflate 96 0x1e0625d7d67c90e52d3c543b48079b3e487296bc5c363bf00d9f243e4b60fa4635d4f07e76b8ed41ed19ef90e1f42f2e2c367d42f8ad07b7502838530e54ae6f9d863633cb9e16bb3eb6ecaf173a7a16ed9d18257315e5403d3137878f6c7a6962192f58d8e5058ae66d1f09)).1
private def s59 : State := .power 40920957 76527456 31 2 2
private def z59 : Certificate := (decode 4096 (inflate 140 0x7837a50606342a47f9df8631904305ec79f4ac41cdf04309f9dae39152e1a3147cd1d35fd2d2186d58ca46d6e1879869a7e948c2238f40c3eb6588dec9587be3079e2e0d4520180f84c10b00fe6cbbc406ef4c1564b7b999e1bb9bc2227242eedcf150ed201e7c69540d5e4fc30c349171ec64d92db8b0d9f501e07a42ab11ce8614188630fd5f01c35834d2dd95e2e785b02579a563053cf75533cf560)).1
private def s60 : State := .power 40920957 76527456 37 1 2
private def z60 : Certificate := (decode 4096 (inflate 99 0x3cd870a61ca9fb9883d0726edbd20e0ec698aaee15667c00b0638547e9f092c6e06e9e00f00c75e4f03247c76ed999e7879b3e12bb77318797f1e4c4ae6f5d9e3137fcd958debbe133cf0f3af17b661891832b65717aec317fed42dcb7a479e2b92a5585f1d42479edaa587a98eb2ab)).1
private def s61 : State := .scan 40920957 76527456 41 3
private def z61 : Certificate := (decode 4096 (inflate 55 0x7695678dcca9727d6cb8f12f7a69585ebb9c4bd62e36f4a0b07b3dcbd6e861e1ee86ab18b9a5060899bfcffd3cba9587b6af9ffa79752b0f1285e965df42)).1
private def s62 : State := .scan 40920957 76527456 23 3
private def z62 : Certificate := (decode 4096 (inflate 138 0xcfe1ba18070e8ae48313b034f0c18891531818a9ed4e6f0ea3d4b24309a980c15da318229410044620c08b0026418835bc1833a4c13a9d439a3df6b27f2bc3e7627b8df0f061ccae58a6064e0aeed5f2cf03d7049ea90ac7c10ef2d03a787ae0bf878f1f603af1ef4d82161bebb1e4bafb15030de60ae67b751e3db1bc03df740319eb346cdad0e9eae1e01e3c3db0dab242f6dd7e552c1f8fb00)).1
private def s63 : State := .scan 8552480013 16963586080 211 2
private def z63 : Certificate := (decode 4096 (inflate 109 0x11eeefcbc195604823b0ea0438310e890018c3d927f8aea1a8803734c9cfaae9728718229418852e763790ee9c03fe9c1a47e9c1c820d769103265a58e07a17ba5bb7fa70a8869031ec884701906184d90cf58c2023dddf97821ba0ce95830069bc3a0c0cde01a370be9018011f005898dfc2c1800287cb03cdf18)).1
private def s64 : State := .scan 8552480013 16963586080 163 2
private def z64 : Certificate := (decode 4096 (inflate 124 0x1c38310e890018c0088442833c8b42a951284770c16f0c41cc28141cec61520064299568d46a34ac4dc98c1279e18280038ec2225ec30187a20c018600162c6c1cc725dfc720d5d67c13a8694fbba7bf2f065581208ec3a810e0c43a2400630022110a0cf2f11a8d2dd1ef7890328b108e0320c309b21aa555fd8028192844e27006ab46a34af51c983f24)).1
private def s65 : State := .scan 10353002121 20356303296 101 2
private def z65 : Certificate := (decode 4096 (inflate 104 0xb099e16ab50c9982ef0f0f1e060c87c0628790d90432631e7d9f023c5ecf6c17787878f030643e03790c15e169aa4946f6000ead07328b46e06bfc098061463037a42ce933cf8c1e78b8d9f6ca466f9c77b85b3276a781ef950618af649e70c4a0cc1e66b82fe06e4a0dbc0c97add061e552cdab24)).1
private def s66 : State := .scan 10353002121 20356303296 67 2
private def z66 : Certificate := (decode 4096 (inflate 128 0x1d021c188744800c60044221419e45a154a89423b860b78620e6140a0e7630a9003214c18566351a8d2ac0cff3b1ed8d378741819bcc118502808f41f495d183023f1dc1b7a61ba55a21fe761e47215dba64e7d574b9438c6d59a461f5510795c976b401836d3dc6c7bbbf260dde30a2a880e9461a6959a75f9c018333f55945fadbc4dc701d600a7a4305725a4fb02)).1
private def s67 : State := .scan 238119048783 469043155112 101 2
private def z67 : Certificate := (decode 4096 (inflate 87 0x18febefe8451811392410b2cfe6c777fb69ee363c0037c61995188603ade595bd66904625460f97d3cdeb13c93bd669043b5ec0114b0f06994b37e75c15188062e58a6055a0ab0830c32fbd754855603fc8c57b244044a65b2564f2b2b07aa3cab04)).1
private def s68 : State := .scan 13053785283 25445379120 59 2
private def z68 : Certificate := (decode 4096 (inflate 116 0xf78bf231a6c10e72d300f3ec075e1e1e7ca3c032b7043ecb460c0ac5d80d5682aeb037e01da9e07be50f1eb342cf9a9d17ec4aac073b333ea03c03a787ae07baf6687696cefe90e6f4f96b573018377371ec91936b4783c7b6378078f1ff314b64a0ca4305d560bcd43b483e479e45bdad2ac3c1ed19e742c08646f2c303d8f4df19)).1
private def s69 : State := .power 450130527 848179304 29 1 2
private def z69 : Certificate := (decode 4096 (inflate 172 0xbbc32e0e31e0df6e55b1dbabd73a050139f544e686e0fbbb9554c16438b67821fcfced7044b6954854aac8dbb333c19f4ac44e485bdbd3a2f92601be6859db803e747d72ad273a184e5860790f54c28781b023928479bf86af0f9d8f0608e41abb36403027a6093c96dec0a500e9511034de1d5300438c16f8b002240692f62a555604363e0c830c0006300a05011607cd3a9d42e38dfced73a30c1dbd72d9bedd40c3fb3e9c1c820d761ec66305755ca4c782c87c228cfceaa2a2c7a49591ebb)).1
private def s70 : State := .scan 13954046337 27141737728 47 2
private def z70 : Certificate := (decode 4096 (inflate 110 0x790ec075bcac389cd208b8a8dfc3c78fb01d79bfdb300cf21e911e74c0ac5da6543b206dee661e4bafb15030de60ae67b750e9eae1e01e3c3db05dfc359d5c312ebec5655035793dba9819da83da33cb835cae47e126b396f580f0f363a1d3d5c3d583250c8dc2d561ece570f7b2564963796bc9e6b4c759b587b19)).1
private def s71 : State := .power 450130527 848179304 31 1 2
private def z71 : Certificate := (decode 4096 (inflate 142 0xcebc7818d8c3cb395c1ebba80f0c190f84522d088881800de8d2ad532678b8e5de20344e68570bfb615f3a3caa06c4d5b823f0d95985d56051cea2111c9aac03d198a7a7ce1cc54e6f0ea3d4b24309a980c15da318229410044620c08b0026418835beeb04ea1895f5f633dce35191fa70720835da440c996963801e8df374c81fb75792cf2cac181eb21364c30f5f6e9939f55d18f038d2accbab7a95c1ebb)).1
private def s72 : State := .power 450130527 848179304 37 1 2
private def z72 : Certificate := (decode 4096 (inflate 141 0xf3cb819f002cb818732b9629819382acf02f0f9d1c18636ac91336b71b3c78608fd3e125777aef3941c9c9c6f601e6533f978883e13043dcb4c03cfb01d787879f28f03d77c02087d9698e1d94cfb3e0895b5af2fc03b53c0f7ca1ebaa60ab45de91e0f1ed8de01e3c7fd932931cd673b25783dba9878444315b2b3bd761e3dd9654ad6f9da1b2798962b83c79d78b10aa1ab2ff2f581bcb6cf2b1ec6f60)).1
private def s73 : State := .scan 450130527 848179304 41 3
private def z73 : Certificate := (decode 4096 (inflate 140 0xa7b226f034ce1c0cd0464b9b71e183f7fc70dadc6de060c51f002dc9eacab07e88b0c69dfd030679f2b09edd4cb8e0fa4d92b41f8678f2c1fda5ebaa06ae07e120f41c9bb5ee66928c51f002dd95e7492c4325eb173af67ecf84a3cb2e38547e9f092c6e03c3d7030e5eb0ab56560de0c49c191b85ac2ae60679e060c6e3af4fad940a0ff0cc37d6cb2e363af6885818bbc0dac2b185daed9fb1d3749)).1
private def s74 : State := .scan 450130527 848179304 17 3
private def z74 : Certificate := (decode 4096 (inflate 153 0x67806e4e0c1e0dd0c0143a183d0706b801e1e0181a63182b195fced70f2e1c01a695c74ff5d81d181891c36ba18d45d27a6018441860386c3818068ec223ddd037f3a8d21fbbac4c60044221419e45a154a89423b860b78620e6140a0e7630a9003214c185e3751a7fafdba9b7d581b77a5e0dd1e552c6e2a01e8430254b947ceba114eae46085a77dc00737ac4f30e18911857b24821785eee65bea16ab01e60f23f5533674ff3f07d3f09)).1
private def s75 : State := .scan 113883023331 224072391168 89 2
private def z75 : Certificate := (decode 4096 (inflate 89 0x171fd7dfd08a756711d1bc0e34bf4fe3b83d6f2cadeb3482312a306e0f5a714fce99af7061865f4f37ac0f605ce51ca5879fcbe9e6f0e635d6085907bba419fcbe9e6f6e82ab80f3a01ccae58aa1c163f9f8b7f0ad3803066b4c093caabb43583da5104)).1
private def s76 : State := .power 4951435797 9336349632 29 1 2
private def z76 : Certificate := (decode 4096 (inflate 115 0xdbc7878b8e4bbd752b85f84864bd85260c432379669ceadec6c79624461a6982269e983273078183053d016daff0d0691fa70720835da440c99696381e85ee95cf7b331d0754c1640075e8219cfced7030e5de2a7cd0ac17df03c194bc2b7a60b3abbdd030f8bc8a27192f6dc0d9c9cda3c867404e6b2ac019e966d59215d1ebb)).1
private def s77 : State := .scan 153494509707 298763188224 41 2
private def z77 : Certificate := (decode 4096 (inflate 102 0x2e0b131a0f108fc36ab23fd00e45758c1684fe84669bd3839041aed22064c98fba55bb756e141e7b99d90618dab248215c276b700c28c60d4470635a82b5a4cf14f4e7b0061ec11f3e841de4f063065146f3e7c498f6a3bd278780ca430f905723ef8c76a99ff11f790c6893c3cfc2cdab19)).1
private def s78 : State := .scan 4951435797 9336349632 41 3
private def z78 : Certificate := (decode 4096 (inflate 109 0x6088e695e4f6ef4677935d55c070a8fd3e125777aec070d60d34b0c03795adcb74047c0d312cee0600c91cbd56776ea620ec6e3b35c0debc2c24706c79590eeef0030c7492b669590a61cbd5c0f6ea32ff793c630b1b80f49463442b3c5cebd9fade9a60846f6b4c36dd25006386d6558c36db6e92836b0f4b749)).1
private def s79 : State := .scan 4951435797 9336349632 31 3
private def z79 : Certificate := (decode 4096 (inflate 123 0x3fb48301860c33f654998140864a97b57834338eac27e100d33b73e24d068646e1768a1790b43e76b8deac37731e1f8d635f158f0896d2a90ac7c10b2df5d9e2d112da70d758101c6d5ccf6ea3078f187b021cc61ec90aea7b81857a5723bbaca3c1e4706f035623dba8187d08ac07df70ad54f8495ddebb3c032849efb154ac3d5e1e95aefc6158fa55)).1
private def s80 : State := .scan 4951435797 9336349632 19 3
private def z80 : Certificate := (decode 4096 (inflate 137 0x36f0f5c17f0f1e3ec075e0dd02e003aacf0ff3b06297282b0c6a32230a1e16ea1fe3bab673087ddd1e01c1e3c0037c65a07f5d802831460baa06b0184440c0f81182220607c09011e03c2d6060184a960f530e8634b00fe1836c14f03078f781ae2ae3173a02831030ddcac957f3b5c283cab02411dba5e20aae59c9a590d9ed4c01626341e211f86d54628f8cc60ae81a8bc9fb093b4a5fb28)).1
private def s81 : State := .scan 54465793767 102706223240 37 3
private def z81 : Certificate := (decode 4096 (inflate 97 0x7970a1a1523fcd5a0abbc0bc50dcfb90c689046ad7fe78b1bcc158cfc744a45bdd0aac473a18506218c3f4a46141c9c800d283031d54c36addcb2ef1e183f7fc70ca4c06095e69572231d24b07bb7378f063caec9c126b7ef67eb01850d6f01560028231a6960f67ba4981eb4d)).1
private def s82 : State := .scan 54465793767 102706223240 29 3
private def z82 : Certificate := (decode 4096 (inflate 128 0x7baf1e2e14355237037e5a7c599e1b3a4de20377a7cb1c080e5de2a7cd0ac17b84e6d1a98dcf956337b985030f8be498f307a49bf5451bcf960189744b9060a9e6956006f2b1eb3471fb6b878e0dd58951e7dc862bd9a1596eeef9f883d057e49a5d7d8ad3e485733bba7bf3ebc64aec7b847e1b2b30baac0a39d44a45bd7540e7ac095e8bce0397ab3625707aec3e55)).1
private def s83 : State := .power 3720087 6377288 11 1 3
private def z83 : Certificate := (decode 4096 (inflate 212 0x7bbdcec374f0f27233a495c1ebb86b3e12575dadd787bd820756ef0f1eeca3c033d9272918186885947bba3ff86a5a63a1898ac2a2030c0c6b4e8b4ccab2d0b48025801a6f9c311bcb0183cad9fc1577730fba956dd6dbddeebb5abfd76b47f5717557b8b0d9e788530f585740d460d2306631bd511800e19f08a458f5643cc98ff242b91ddcd77723dba8f830c2215883fc40c001831b8860b100c313b9e0633206a630211159700e0e009c0180c001806245bc8557430c3875767603cad000112875040c0083b18010d9e8627a608b0020ec6a65746003c1b0e194cc6463a9d4ea15d1cff5d87d54ddbd354d6bb)).1
private def s84 : State := .scan 822139227 1607076576 53 2
private def z84 : Certificate := (decode 4096 (inflate 121 0x10ea0c53ab38f71834b6ff8cd6734f84ff9807f5dcb33dccecebe9f182e93ddccd7187878f171b781f5001b02b9f741f287b24821aaf61e0c763051e0c56e08586faec6ebc7807bee83c4dc5ab343acb69e85af865dfda403cf8c1e78b8dbd055fd5c315c3dda2254a37cd0bbb718186c6f7430023fb12b186c77e03c2d594860d699ae7463d57b34)).1
private def s85 : State := .scan 13976366859 27409583824 83 2
private def z85 : Certificate := (decode 4096 (inflate 119 0x452c267b02064dc60f3c5c6cfb652018038dc2fa4079d6533ecf921ee5a1efba0dbd79e0e6e085a6faee8fcf8b4aa06ae57b751ae7403cf8c1e78b81863d9a158aeeec3b02b1138c958c117ec6b957da403cf8c1e78b8187c355c3724c037c64b283006a63703563c03df741b7b6280ca07a16ab00f2cf03d7540d803d4f0f5d4ab1e3d57b24)).1
private def s86 : State := .scan 13976366859 27409583824 59 2
private def z86 : Certificate := (decode 4096 (inflate 122 0xf0308847e1b5591fe80722ee06181259e58b1ba7f73180f308d469560c7f9d86153005898d078847e1b5591fe80722ee0618125a7f50f21f7731d0d4eecfa707208341cdf198c17c5f70a40f612eca8e2abbebedd3060c60ccfe34be4fe133d672b14fd08fcf733b20c31b5649042d13ee123ccdf17c1f6ea1d787879e5f4f37ac6ba0ab60fb753f09)).1
private def s87 : State := .scan 918861489 1785640640 59 2
private def z87 : Certificate := (decode 4096 (inflate 109 0x60dd8023fff54d7d86cfa80f00e868dc855653b330d9f501e01d3c3d921ca5b10dd801bd215613dba9971b0d9f501e01d3d3e7c49a0fa4635d4f12d31da83da33df21c3e847de6a1da90bc24c30de46e16b747de6a1025e5c586cf3db56125887502dcb1e583c7ba1b28f079674037958f7558f1ea583799d5967)).1
private def s88 : State := .scan 918861489 1785640640 41 2
private def z88 : Certificate := (decode 4096 (inflate 127 0x7a0d2c86cf6a600b131a0f108fc36ab23836b3fc565dca6a03c3db05c7ca3c5701e01b1bc03c3c0f3cd8e8747878f0f36ac66305a57fb460c6c89fef61895f33b3e9c1c82dd1a56b9eccde07d4006c0ae7dd07ca0f3c6c61e01b3cab185a545ee80b0f07ad7ce921f301e781ef95797ba0dbc7b603c078f7bbc10c17b030cdbc7807de64125d04d0ac9777330fb00)).1
private def s89 : State := .scan 17458368291 34016454192 53 2
private def z89 : Certificate := (decode 4096 (inflate 107 0x321060d4523c312be415d16931da225b48337ac86bb31e5c03cfb01d787879b3e0895b5a36c6f00f7dd0789a8410b9e6006ee6f0889c90ac67f687b4679700f3ec1e9f2ada73a184e6d1aa9f3935683034ce1d1b90afaaf9cae68c02e79f2faae03034cf92674783c7b63b395830f0ae1eef0b0036b137c8)).1
private def s90 : State := .power 48361131 89282032 19 3 2
private def z90 : Certificate := (decode 4096 (inflate 111 0x570f0307ef987c97b844ccd2d83e6989261babd1f8e6f2b0f7ae5a1f5b2ef064226c8f81159935178063dfd08a75671eec6460ac4bb5b8e2fd8c1319eb042b95ddcc69cf624ba09a1592eee63a061f17c931e7cab19de91818975f59f242c6dcf060f9f5e325763bba7b40865b9580699ca9560030d10b6d58c9591ebb)).1
private def s91 : State := .power 48361131 89282032 19 1 2
private def z91 : Certificate := (decode 4096 (inflate 151 0x2fc79748a41a0d239c420c12ba943a2b920c4ec0d3c30622454c6062a7b539bc3a8f52c955b751a8d2b576fd6db020e188fcf0c14001c761112f6180c3d10600c3000b16360e63b746a34de1ff4fdfde81bd6d3bfdb4f71b1eeefc983778c1c17ebb07d2547be92dbcc3d1004f7e3e90044741098c1796751065bec4630041e0e63a95b30e0c8445831950c52a0c306049e1a03a618e3b14ead3981220670e351a8d3f57edd4f9581ebb)).1
private def s92 : State := .scan 1112306013 2142768768 37 2
private def z92 : Certificate := (decode 4096 (inflate 109 0x3cfa5620e615ec10b1e61ed8de01efba0f121837f382eeeb2d70f00f1e1ed82efe1bb356e3fd44b905663fb7395cd181e42ad47b751f79a876ac023cc41f48c6ba9e0fced71da83da33df21c35fc4bc5c3637baf632c194d95e2e74f40556776ea32a01e3cd695cdf3b030f765fb424b2875baf4de3d2db31eb6d)).1
private def s93 : State := .scan 25583038299 49372963696 31 2
private def z93 : Certificate := (decode 4096 (inflate 114 0x1e18d8f777e5e0cab02411dba4acc35add2acfb26780c28c60d45207b09823b6bec0b8b781e7878f2c3d5682b6b56e0ddcde111392158cfbe078f6c6f00f7dd7b242d6dcf1a48bc8bfe89b5a78783cbf3cd81b1364b4628cba4af185643ef8f0f363a1d3cf781ab81f8483d0726ed7b99a4a3147c00b76579d24b1657be587b02)).1
private def s94 : State := .power 48361131 89282032 23 2 2
private def z94 : Certificate := (decode 4096 (inflate 132 0xde25e0de6c49830c1a21c25a1883b1a50580c508b6d584974f6b75e4b21b3da9801828780c155c03933c50030a31823e0c37c10aed7df4efe90e6f4f96b5778a1a774860baac063bd279e11291186ee5703bbb947879b1a5058b2ca2eed75d9e247388418257528745724189d81a7860c448a98c0c54f6a7378751ea592184d4c060aed18c114630f649feea15c60ff5d9f5aebb)).1
private def s95 : State := .power 48361131 89282032 29 1 2
private def z95 : Certificate := (decode 4096 (inflate 141 0x1e0f95f1cde57a7cec18ab365ee6175ca9bd0ef98f63274969e2fe0c31d78d55fe54bdf37a5ba3cf4ad4f9d8f2eb9537ae2c367d40781e90ab91edd47879e3633dd78b5b318b8e86be3eb6578f173e5818f54dd24acf1e583c7b63ba9925b7fbcd407aef8c9c25a7863a32192a5cdcf8d50cd95c5ebb1e1eecaf3af16366f147879ef016cde91e1e552b93e7679b06886747e44b2e363c05861e56bb67eab)).1
private def s96 : State := .power 48361131 89282032 31 1 2
private def z96 : Certificate := (decode 4096 (inflate 85 0x36feb43067552cdb33f58b8db28c79b5684561e3c5c606941585ebb0f0f5de552bb3d763cfb154e96b4f0f2505b678f4ac787a958f7492c3c5c7435f5cfed2f5f1f5b7ca3ccfd5a9f3b68f22bc78ba95771a1ab5ce9e558f3c63d7533e5eab)).1
private def s97 : State := .scan 48361131 89282032 23 3
private def z97 : Certificate := (decode 4096 (inflate 84 0x1be6c61e01b3cf2e0bc8f7960f0f0f1e2e173a1d011e83e92ba306047c1f24ff2a0febb3c7bfa114eace3dc6093c6e431a5715eccde07d4006c0ae7dd07ca0f3c6c61e01b3cf2e780c696c9f6ea5dd4ac5eb60fcf879b58f6d54f3d9eb5b)).1
private def s98 : State := .scan 10687809951 21006786672 73 2
private def z98 : Certificate := (decode 4096 (inflate 131 0xd8d0a958329cc0838623f3c30500071d8444bd86030ddffc5a03ca4c0c09cc522d088881a6f0e8303378068dc8634d9b4c218d912b9cebf38995e15c277b9980063928cebc5661d7c07b4be342d312da5d4c17b19b183df741e24f2e0c001e17055ee04301efba0dbd79e0cc608cd94ce031282b7dd07890c19e42aca7961ee83c4863185606b82ff4f84af00cf756bbe0104)).1
private def s99 : State := .scan 181692769167 358282417128 113 2
private def z99 : Certificate := (decode 4096 (inflate 101 0x3867c22916844440d3787646305d67dc3258aaefafb7c382adc3f8e93d53ebef83f9208e8a8c20c1a8a4786254a7ae751151841835148f0ea6372182b62d338fcefe19c782b024f54fa81b59044044b3c0603c15610731c7629e4304b23a3140baac000c807a16ab01c74634d2c33cab04)).1
private def s100 : State := .scan 11945199357 23340874080 71 2
private def z100 : Certificate := (decode 4096 (inflate 119 0x1b9f7218af79cd7f69e01e3c3db05de1e1e3cdab346aca4c60cf101bbd30578bdba8cbf00ed4f03df2878f582296532ebec540c37982deaf50ed201e7c60f3de60b7abd3a2f9263cf95633b303c7b637807bee87982f6af379751f5cb0ae68c03cb92200c60c89578b2efed206b4ab9983e005b679e5d4ab035599e79752b06ebd379ec7b19)).1
private def s101 : State := .power 628694703 1167043704 19 2 2
private def z101 : Certificate := (decode 4096 (inflate 111 0x5c6c7465403d9c3d8f6487cb5b8d87088881a6f0e830337925181be30700ffb61590f84522d088881800de8d2ad53ab71e0b21f08a45b5d6428bf5b6c0b0f07add7ce96c1eee938622961e08069b042b9df9a03876533ecf82256520ca5e1683c355ccc01a98dc855818b46a637215858860c1b6960c0f58215d9ebb)).1
private def s102 : State := .scan 14459978169 28009048896 37 2
private def z102 : Certificate := (decode 4096 (inflate 115 0x1e2fcf0f0ea60d2c86cf6a60060d36305639ca58c300c5cb155da9c6e07055e07dba9b6044b69540618ebd0456d7d81716f03cf0f1e5879eeaa82b6a4c6187c5fb12ab01cdee61b1df8076a781edbd305633f09dcdd83e325723bb9987861c1e6c86baa07d09e78f2c1e3d81207d083e133e0083a7959e2e7552b07a587baa99f19)).1
private def s103 : State := .power 628694703 1167043704 29 1 2
private def z103 : Certificate := (decode 4096 (inflate 139 0x3cf01b6dee0183088eb0ae6f5dc76181e80aacaf841ec24df54c16438b67821fe5a1bfdc3b62b1949857a58dc0c06eab3bb7519500f63ced291babcbe76e133cf1312d6ccf35a559e18732b9629819ab21ef3001e59e385651e1edbd0557abdba875986eca3c1e5f9ef2168498c6cf83d655adf3b1bcf7651856cac6f5df099e7879d78bdb31ba3f39595c9f5b2e3c4bde9a5617aec0c3d752ce54ab)).1
private def s104 : State := .power 628694703 1167043704 31 1 2
private def z104 : Certificate := (decode 4096 (inflate 98 0x1870693e695697c7306885ba49606e9e78b850603b72b01f843d8ddba9889aaddcc6e133cf75e65dc2848f0f4a0c75955f5cfd5f679e06136bbbeddd6578b9d3d01559ddba8f55bbb8d710f40556576ea30f76579d78e55f6df1aa1002e6cfec1e95316f48f0f4a0c6cf2a98eb2ab)).1
private def s105 : State := .scan 628694703 1167043704 23 3
private def z105 : Certificate := (decode 4096 (inflate 141 0x1793787ac5bc952b11edd46420c34d4181b5881e0079bd2155bbcec3c034de1d06066f304615ec92085d43d7f5148f0ea60d2c86b1e61055709f31b4aa7d61b1f1bc860ac8b49e2d112da41a870575499e2e3fdf24ac4777626ff06e499d7818a11606f3e7db7578bf2b379d83f3e48b58831e95bc603a795c9ebb18a78f4ad752c354aa637df2d716a958f63c7a965d63d752ac3cf54f379bcb74db6dad31)).1
private def s106 : State := .scan 628694703 1167043704 17 3
private def z106 : Certificate := (decode 4096 (inflate 188 0xbfc18335a55b0f307879b02400cc79f13eee9eee69939f572608fea88c187589e61c3122bef92085b57bba7bb69ee363ddd0346e616432c980737ac4f30e18f63d669042ba2df6b47f485a1ab77878f0fecb35dbadf5e3c2720686dd229068348e7108304aea50e8ae48313b034f0c18891531818a9e833271a8d46982bf6ea3e15108aff0ba6f7761fb3e9c1c820d76917fe305635dadc706c5577d79382ac13f861e3c5c6de07c33e1148b420df34821651fede7dcb14c098c10aeb7773079678e1594787b90030c75e822b6d6fa85b26f4d5)).1
private def s107 : State := .power 8173031139 15177945440 19 1 2
private def z107 : Certificate := (decode 4096 (inflate 120 0x3a0c3cf170af07a875ee0419088bca9c52618319ea561833cdf342bb3d77797865f4f37ac4f24e31754fac889935cb155df5c41bd21b23464cf061ccae58a6064e0aeed5b8c0112da5525f6475e621d94cfc5a27042ef983d39b444aaac15ec10fd2d786ee6f0889c90bbb7006ec011fd895a3b1c07c27110e989822f2f55831ecf59a15c9ebb)).1
private def s108 : State := .power 8173031139 15177945440 23 1 2
private def z108 : Certificate := (decode 4096 (inflate 120 0x3cd8c01aa80ac7020c9ace5860790aad473a8948b7ba15588e75238306318581818688580c508b1a08c982d6e0187afb74c9cfaae8c790c69645fc37c70590005758dc9e720fd080896d2a80cadc10b8df5d87c177a4f4e7b12ab01ce743757a3dba988550d71573dd94780c1bc0d715719b3cf0f363a06eefb77483fb7f1ecfd597ffeec5eebb)).1
private def s109 : State := .scan 8173031139 15177945440 31 3
private def z109 : Certificate := (decode 4096 (inflate 99 0x5e4c795d93824d238556558df3b422232a5697cec03034a0c75e47c326a3781b035763a8400bfb3854af26f5b3626ff0955f3611bdad397301e78b9e9a7294862acab0f0f5df0043ace54ac9c78d4f841e95bc603a795c9ebb0cb8d9f00418f4ac787a958f6d52b079bcb36db6dad28)).1
private def s110 : State := .scan 106249404807 197319668008 23 3
private def z110 : Certificate := (decode 4096 (inflate 131 0x1d62e7878622c0cbaa81fced705620faa9f2b8df86975f62a061bcc16f579ace5860790ab51f8ea0c40c37760ca62374d93f67523fc2b03156585599f192f9ed62eff101bbd215596ecda58e0de06ac47e181923e3b773018c3d6cac6f5ddb1872a72cea266785ab5c6c38530e54fdbd20e0ec6cd9595ebb3c454315b2e6cc0df863c05561e3c47e506f063d4b2ea561edad31)).1
private def s111 : State := .power 3720087 6377288 13 4 3
private def z111 : Certificate := (decode 4096 (inflate 126 0x2e75ebb1e2e15e4a0fbcdb2aa9615c97ab0067a6f3d4b0f756e859e7b60a79e2e14783c18375e07fa60c8997dbebba3cbd9d2603acdab04337a13c3c06bb44f3ac44bd5e479d0c28c63e43765260ca0051aea81afb030eca0051aeab02ae75f4ac4aa06c293033e95895581673a067d21cde9f30290c1ad2b25c1e80ab030c307c00c0de59b6dab342eeb5f4ab)).1
private def s112 : State := .power 3720087 6377288 13 1 3
private def z112 : Certificate := (decode 4096 (inflate 194 0x8ef97787a0ef063724ae87773307edb7c3c57a83fd44b905fdc4ee47c76ebde243d849bfc5f918a3e01ce5bbb98e8c8844726ab31d9ad41e3c30f925623bba81079b5ddf6eeb2bc5cf4d2decc61110c689b7ed78d8cf75e4dbbb1ac6989cbd08f3c3ceb2b9b9d3cb28f849597f015a3f966c30f3c6c77161b3e4862afb1d1830f94d91f343387ddd6591d2b4f37ac4f30e18019ea34ae53ce98776cf7322a06d7415896983c3b299f8b44e085df30322400895558f3e55833074359d260862afb05fa5617aec7906183024f0d1ecd0be33a8b2dea5dd6bf1f4ab)).1
private def s113 : State := .scan 1201588101 2295823680 23 2
private def z113 : Certificate := (decode 4096 (inflate 143 0x78196f60528074a8881a6f0ea98021c60b7c58011203497b152aab021b1f9dc4f3bd42bb71febb00b8d82efbc9e1e3cb078f0781e781ef4b1c00f466b0af55b27ac146d6a351a559e1fe761e4e6d112a51be686e96d734601e59e07aef9a1ba5a78a876900f363af5d53e5cd5de1fb876c4e92d79b1d0e9eae1e03d2155a8f301ece573471970daf961e7be59cedd4ddaa509e1e4a0ce8f0f658187a58bbcab6d)).1
private def s114 : State := .power 63241479 114791184 19 2 2
private def z114 : Certificate := (decode 4096 (inflate 149 0xd71da2b66d3f3b5c722a5db956d3b36a2b2c59d55af0d36eaf0f060ca67e2d13821b4fced77a16d68187c5f24c7983d24cf00c49c635a5a9f5b2868530e54e5bd23fef0158dcc19ac47ff4f6d5849a5dd8918518c1a8a471e0abbc08cd81716f03cf0f1e5879eeaa82aeb02f187c5fb0061ec11f3e843a7ab878078f0f6c36ac90bdb70f062fe0c31d78d55f1f0bd763c3db1d0d313157f8c799faac2fd31e1ee928fc8db54ebb)).1
private def s115 : State := .power 63241479 114791184 23 1 2
private def z115 : Certificate := (decode 4096 (inflate 126 0xc3c0c49f34ad2f9d80d1b55b9f1cc67a96e926361c1d8dc75edcefe3d77c00b5b30c48e5eab0bb751e1e943cddcc14f3cdaa587b56cb033c4bdd072a5797cec608aeb0b1b3e51ee92f3b8319eae377332fcaa619ec6f4d2c062ace5cc079e2e7a69cbd08f3c5726272b5b8dbd2f57a7cec18ab367301e1ecfdb3980f78ccf861e4bd75733d8f5d4ccbf2aa86ab)).1
private def s116 : State := .scan 20426997717 39156548320 29 2
private def z116 : Certificate := (decode 4096 (inflate 101 0x170a321060d4523c312be59083260f7dd0789b8f183cf3634c608cdf423239cf8b031eb0452d7d9f501e01d3c3d705fa60b7ab8f6c774bc2ac0766679e1e6cf84aeddcc759e25e283952bcbe76e133fef0b5a9f5b2ec31e24634d2e6cfec1e3dd655617c30f0f74947879ef0163af57b6d)).1
private def s117 : State := .power 1075105143 1957827416 19 2 2
private def z117 : Certificate := (decode 4096 (inflate 110 0x3dc23d9eeccc3fd1850f215723dba81879869a7e94e1cc34d2b9bd771d864a9ab3a8999e06f36ea3ed948f0ea60d2c86cf5eb183cdecf112da552158f821de5b4f78d7d9e0686cacc2eab028e752bab2ac077a4f3c5cf4d3f4a70f5b2eeccde1e3db1e9a59d9c20c34d55bb98dc2679eebccbb85598fc01ec09cebb)).1
private def s118 : State := .power 1075105143 1957827416 23 1 2
private def z118 : Certificate := (decode 4096 (inflate 135 0x3c3d0c9a8de06bf3eb6d87076371d7b730644cbbad0db58f72a58b8e0f435683f0c7bb2832370b57b7ced07a0e4ddb7a5e5403d312f6cc0d1b5727cedf7552eae63067954de3d2cbb1ea9e80aac3c0c91cbd56776ea3f84c3952dcfadbc4dff365637aec07076366cacaf5d879e363952b4be763c5fc7aef84a2ddd401e9589ebb3cb9d54c9b35c5aa5747aee9ebd759edacf75bade02ab)).1
private def s119 : State := .scan 18276787431 33289443360 19 3
private def z119 : Certificate := (decode 4096 (inflate 114 0x1e1e78a18f4ad77b751e0c1844431a26dbba410d63c2dab3a67c09cebb0f3c1bcbcc0cbafb15030de60b7ab8f2152bc9bd5ee660c48c195b2b8bd7678bf8f67eab4be3983442c7d8aa560f33742f3c30f2230c034c4bdb30346d5c9f3b065db5ae30624e31ad2d4fadbe3542005cd9861bc789438ddcc15e999eeb780aac3d28)).1
private def s120 : State := .power 3720087 6377288 17 2 3
private def z120 : Certificate := (decode 4096 (inflate 116 0x33c5c1a998979bebb3c6ec011fd8ae6d6e187ef2dcab7be1a152b9896b672c036b0ae2f5dce25eb1ad2ad9e763c3c5190c034c4cde8460624f3165bb98e8cd52a9e3666dd24ac3d778f5d4e1cc16e928f773f07e5e3dacdc0306f2b83e767aa0e26a377318f7b043b751e554344d86ee631ef60876eaf1eac37731d54de3d37a86ab)).1
private def s121 : State := .power 70681653 127545760 23 1 2
private def z121 : Certificate := (decode 4096 (inflate 105 0xf171860ceaa5e5cc6ead0f9d9ea561e44a5ec9b31e5ceaa5e5cc62bd2d6b5eebd2d6b65eb0183068864b5a7bfa9f3b0dd3d913c4a4c67a5a1f5b2ef3d2d2e6cf3db54e16b77c01028d75b1dbabd779787ced778f4bdadbf3d4ac8f5d8306eab43b7578f755a1dbabc7baf4ae0f5d8f1eeaa60d9a86ab)).1
private def s122 : State := .scan 1342951407 2429746728 23 3
private def z122 : Certificate := (decode 4096 (inflate 75 0x5e583c067aecf0c31e9589ebbf187819132bb3d77f755365ee614346d56276ea3796552f6b47a9ba498e3ef52b93d763c3db54ba3e76f2caa6494b19eae3f6bcdaae3df1e5d4b4b9ca0c2ef2db79bcb75eaf57b42)).1
private def s123 : State := .power 3720087 6377288 19 1 3
private def z123 : Certificate := (decode 4096 (inflate 64 0xb8b1bbcb23eb6d871351ef8aa587a958f0f1419e95a9f3b3c50dfd4f9d83d435587831565d1f5b76a55325ef11d017b5b7e5591dba8f2a9583cf55ebb5d72f63bac7c3d76bb5d4ab)).1
private def s124 : State := .scan 3720087 6377288 17 4
private def z124 : Certificate := (decode 4096 (inflate 36 0x11fc3eef74bb98ee07b3d5067a60de95aeba7a0f7c7a60de95aeb1ea7966d61e96dad2837a79ec55)).1
private def s125 : State := .scan 6588274077 13086194976 313 2
private def z125 : Certificate := (decode 4096 (inflate 111 0xf0720835da440c996963801e8caa071a584e3dc60d2dbfe3359c8180dde90c695800180623f3c30500071d8444bd95b8c1580063835da440c99696381e5546abbe0cab02411d87502550382c78078230a05011e83cd97b9d41fa80d0daa8c57b24f3c8819326f4f9610daa8de42ac0180c034d2b532b2b00f2b2eb04)).1
private def s126 : State := .scan 6588274077 13086194976 271 2
private def z126 : Certificate := (decode 4096 (inflate 117 0x10e83033798230a05011e83e92ba306047e3b839ec569531ea1ec3f70a5fcbc195604823b0ea0438310e890018c00884418df88d4695ea3934cf0720835da440c996963801e8cd615ea037e2351a750ff1d4bf97832ac0904761d40870621d120031801101850ba8650fbba7b063041819bcc118502808f41f495d183023e7add2acfb19)).1
private def s127 : State := .scan 6588274077 13086194976 211 2
private def z127 : Certificate := (decode 4096 (inflate 123 0x600d0dba4520d0691ce2106095d4a1d15c906276069e1831122a6303153d8dc6a351a7caff1c60aac8ff4039177030c092cf2c58dd3fb98d479d81aa40392dbcc28790eea34ab093fcec309ec7e1b5591fe80722ee06181259e58b1ba7f731a8f3b034bf751a58b3ecd4c9041aed22064cb4b1c00f466b0af55b27b1583b1baf19ea2c8febb03035eb34)).1
private def s128 : State := .scan 8306954271 16357743720 101 2
private def z128 : Certificate := (decode 4096 (inflate 119 0x18c028d9fac53f861806257ccecfa723182bb4e52c146ba95ca7bd23e95a79bd6279870c0f63065bd8f5c116064c551513787878f171e43e11467e74e57b004b23a18b39601fed1eb82fe1e3c4b23bbf0c6320860bdc740d9a558c0de075e1e1e7978883cab043044cac601ba3c3d07318051aea90b1af26060a3742b171c7c19a230680df04)).1
private def s129 : State := .scan 240901673859 474919826004 103 2
private def z129 : Certificate := (decode 4096 (inflate 92 0x61d6279870c0f6130465546735df5f6e70d5ce9bef79ee676418636ae751951000c2259ee64564b13ce9eaf60c0058783d607e74ba0fb848ff3bfdb6cac800b962aba0ccd4158127aa7d43d64006a2911b9f2c20e638e8c502ea90ac26c80634a0b006ab2af3704)).1
private def s130 : State := .scan 8879847669 17448259968 101 2
private def z130 : Certificate := (decode 4096 (inflate 108 0x9c6d20cde9f2bddf861eb82fe1e3c3c5c71ddfdba0abfc0d62ec061bcc1bdabe59e38565bcc82158f821de5bd892e82325e6faec6281e59e385651e7c4195b82171bebb005620e615ec93cf6a781ef95798a31a51ce004b0028dad2b3ec075e1e2b921900069a66a94bd6e83c4ca9560f2b03cf74940379bdff)).1
private def s131 : State := .scan 8879847669 17448259968 67 2
private def z131 : Certificate := (decode 4096 (inflate 122 0x18d078847e1b5591fe80722ee06181259e58b1ba78e8c3c9d43b27f7d078f777e5e0cab02411d875021c180c19e07ba6c0fdbabc834b21b3da9802c4c683c423f0daac8e0d8fff33aa2186375bcb2b0653981070c30edd1a5c17f094ad3db95619d5a050706c5303fe76bd87878f171b78070cf84522dae82abc8f3a8a584c1466f4c15e077b998fb02)).1
private def s132 : State := .scan 10598527863 20719808712 67 2
private def z132 : Certificate := (decode 4096 (inflate 107 0xdd3c3d705fc3c78fb01d1914adf39ef70ca67f2fbd9fd91373a1e7d80ebc3c3cf9478061869b0431cb431d8c1319eb042df9860675e5f8076a781ef95c35582e75bbe7b7a60dcd5a027368896b9560f1ed8de01efbaf648600c30e1d1b85ace660780aaea03c07c25070e98a79e6c19faae9e9867965df24)).1
private def s133 : State := .power 286446699 545258124 43 1 2
private def z133 : Certificate := (decode 4096 (inflate 132 0x1b58f018f7f4228c1d0c155c97b331d0dcfb90c57bce6bfb673d892e8268564bbbb4917c9300df342cede0c309cda3c8f194c1e72c307c675521584f76d3dc6b1b37042c8bddccc3c0c51830ef99e0acad5af2fcf3605c5bc0f3c7da086196865c363bf00ed4f79f2aca73ad245c07ae58d5cc77161b3ea03c07c64acc7773053c3c1e5f9e6d584962771c98958c11b5637a42ab)).1
private def s134 : State := .power 286446699 545258124 47 1 2
private def z134 : Certificate := (decode 4096 (inflate 96 0xbcbc27368d4c6e7cab19e628f3ba430f905723bbae50c8dc0d81fbbe4f581595833e328f0f0c27368d4ffcbdb71e0f2fcf3605c5bdff354b677f40c19e7cb9abbc5c363bf00ed53e5613f081ece57347022b11ddd728646e06ccee186da5879b1d0e9e7bc0d829efe9ec6f60)).1
private def s135 : State := .scan 286446699 545258124 53 3
private def z135 : Certificate := (decode 4096 (inflate 69 0x147c2bf77c5a55c0707acb0c071b5583f4459400c283939001a506063aa99f5b40c3cc34d2b0f2fe3c98958197fc895819fd6799d5b3f5842a86ac1bd10b0336f0f67ec15e9bcf4de7b4a0c749)).1
private def s136 : State := .scan 286446699 545258124 37 3
private def z136 : Certificate := (decode 4096 (inflate 193 0x3c3d2b93e7633a0ed987064222c18ca8629506183024f0d01d30c71d8a7569cc0910300d3530771816289556411d0c4de1de0b746a351a8d2d08f2618a32192f5720f568f85523c312a54a2087dbd8787ae0bf0c3c3a9834b21b3d7ac60f37b3c44b3dcc8a81add055f87f0c3c78b8dbc0fb8fc22916d7415661fc23ea02bab99bc7860958329ccf921b03eeee5562ed9e034c6086f3f3b5c030a3183511ccd4156b810618c197da3620f5057149819f4ac44e485733dc376008f8c5d53e6649a0f39b41be325613bbad11118d34b0187b3d668673f0fc3f00)).1
private def s137 : State := .scan 286446699 545258124 29 3
private def z137 : Certificate := (decode 4096 (inflate 211 0xf0de3d2d6e384c301860c33f6b0fdba8140c3fb3af034c6085d57bb98f672b81f7c3d7031801108850679168552a2508ee182de188398502839d8c2a400c853273ec8686277106043bc01e81eea351a57005fe7606423c195604823b0ea0438310e890018c0088442833c8b42a95e4ea1893eeeb548a84fca8b5f42ab7bb757863d82ddbabca803cae09a8f96560ca730e930439afd77060c062e58aaefaf4102e708e5218b962abbeb1bc86c8619318fbfc100a0743055be04012ccfe5cdf042c180c1230306742ac3041cc34d306225eab01b56ef046def801320c418615682b2c1efd6db0dea5757aec3e55)).1
private def s138 : State := .scan 97678324359 193384881312 173 2
private def z138 : Certificate := (decode 4096 (inflate 87 0xc3b3e9c1c82373082b8ed30aeb796560ca73020f288c1917ebbc1eda7b8d8f7740d1b8d2bc2ef7befafb74c9c80c0d288c2029dd9f4805d53e82ac20c608f4f30e1891186db04307675e0694410b0603076e70d59a18e9860a08c6da609b702eb04)).1
private def s139 : State := .scan 3150913689 6043277541 59 3
private def z139 : Certificate := (decode 4096 (inflate 94 0x338de941618dcfb94518d288215daeee8afd2b10737c10bfb71e185030f8bc8a27192b29ddcc14f4efe9138c960c0c067c64c2e15ecfe2c0ca5e15bd30766addf079cda3553e58d5c18f0306ec3d21618f61283e133c0d33fe20c78188646e16cf80279e0675e96dab5b)).1
private def s140 : State := .scan 3150913689 6043277541 37 3
private def z140 : Certificate := (decode 4096 (inflate 182 0x2fcf031c1a1c608a3187b3433a7ddd6aa9433e1148b42222069bc38198f8c19ef60c8431bade5958329cc3a4c60e77b8549ea9f5f7f406f30b22c64c008f5db3dcc60af73aa0a8dbc3172c5302add2305da64c389c64ad82c86b95600d40c6ee58830c69a6147e74c12d3db1d0cf19faac6edd4c06d8e8678d696a7d6ca018e8c3c1bc3d7ce541e2f148b42222069bc3a0c0cde60b55308d336d30ac075bcb2bfff39275f630c03172c5576a60c37e7521510c562ed9e0f42e0af6d5b828108604398c3d8cc3d81288218d8f5e)).1
private def s141 : State := .scan 34660050579 66521491128 47 3
private def z141 : Certificate := (decode 4096 (inflate 110 0x1e0c7461e0c18897abc8f3af881a370b5c07fa60c8318c198b1bcf960630662c6f3e958023f312b005db3f82b1674c090033c41e983ca4c60ddcde1113921776e00f9d1f5cab49bdf781e6f6c4c783f9f5e325763f37f512e41598eee9ed02196e560c29e56989626b39d92b24a0cc9b3caa5892c6f2c0c94181eb77)).1
private def s142 : State := .power 26040609 45438177 11 2 3
private def z142 : Certificate := (decode 4096 (inflate 198 0x7c63cb9d60f617aee54af1eb61eebd703f9dae33cb80783177c092b2933a30f0636033cf06f1e001bce4b486030f52c1e96eaa82b8356ef030c5c2bc3c1828000d4c6e16ae37b761ec00346d5791821a9f6b57d405796667c19806f0f0f2211e3c1850eaa7c8ff1d3901d3e125863ca4183088818012b30baa42ac21c98c11e9e43270d58498228c1ad2b0600c0f40561758c1dcfcedb18c53c0361e4aec7ab02d1fe761800fbbf29b23e01042fa1e533da9802c4c6838c6b5d261c983123f4e0e4106fe410b40794f4229d59c47461e4823baa2307e9560885b5ca1cebb)).1
private def s143 : State := .scan 7786142091 15267227472 61 2
private def z143 : Certificate := (decode 4096 (inflate 120 0x7d3273eaba5ca1c608a506214b9ddbec46301b5649fe2ea1ed6e00c7bfa114eace3dc6f8cc61c551f8fd7dfdeb2067568de5879e1a30c733b20c31b5669044254430c17787878f171b781f71f80c6efce21ca4c11ebb6780d47b3f38075f000c28c60d4470635a82b5b568741832fb46c41ea0acd73a31e01efba0dbdb14f002d4aa61b5a8504)).1
private def s144 : State := .scan 9817309593 19084034340 37 2
private def z144 : Certificate := (decode 4096 (inflate 136 0x3c48e7108304aea50e8ae48313b034f0c18891531818a9ed4e6f0ea3d4b24309a980c15da31822941006f67f1a8d46a34ae30bfced0c86cf6a600b131b1f043207ddccd705f9e03c916a60d2c86cf6a603a4c60acb394c560f97d3cdeb03dce97c1eee661e0628187c5f24c7983d356bd71b0d9f501e01d3d215584e74c61e3c5c363bf581873ad2c72ea6618f2c1e3d77c09063c7a961ede4)).1
private def s145 : State := .scan 10494365427 20356303296 37 2
private def z145 : Certificate := (decode 4096 (inflate 115 0x3c31b1eeefcbc195604823b7495986b5ba559f64dc1eb796560c0f4695e277b999e018b962abbeb1bcfa0ae8b48c5de075e1e1e7ca3c0f6c60f9bdbac801935f68c608f83285045ad7dbc78078f0f6c17787878f1754c156cbb331d07fac6167701879b1d0e9eae5f15e0f6eaf032ef0f1e67eab92d595630ab59554c14f2cdab19)).1
private def s146 : State := .scan 338527917 636134478 37 3
private def z146 : Certificate := (decode 4096 (inflate 115 0x5781b6f6e00c1e6f4c4ac6140c3e2f92601be6859db8c51818975f59f242c6dc32e361b3ea03c07c64acc7df70ad41e3dec971571e1ed8e8618cfd5678ae4bd5678ae4a0cf0b560dd3cf0de46e16ae07e19e3630c689b6eee51ecf75e4c1ec3caa678c5cf96065fc7860acaadaedd479e2b83dad2b4be761e4bd58317531f8128)).1
private def s147 : State := .scan 101219847183 199564473384 101 2
private def z147 : Certificate := (decode 4096 (inflate 101 0xcd4c1a590d9ed4c01626341e211f86861eb348c1f97ebb0c1861fe1d4c1a590d9ed4c016263726305f67dc0312be6767d2019fc695659930024f54fafbf88c68dcfac8319348ff3bfdb300cf2182ae43f840c4f3834c30d139d82c8002bb43e964b14c01bcc27b8003cfad190b74566304)).1
private def s148 : State := .power 4400862921 8315186391 31 1 2
private def z148 : Certificate := (decode 4096 (inflate 113 0x3633cd828f0c060c2ea55aadef12066f67eb7ab80e4461a696b6f06ef4f956c76eaf5c16f6047c1f24559fd763ce8453ab38f71834b6ff8cd735ba569deccc7e8c2a47f918a06b505579bdbabc0c33e5de20f415f9ab70b85191c9bc2227242b19fda783c18c197d60af6486a96865c7f3ebc913d37864a961a09215d1ebb)).1
private def s149 : State := .scan 4400862921 8315186391 41 3
private def z149 : Certificate := (decode 4096 (inflate 102 0xde7596c88c34d4cca4c030a0c43187eb5a018df860a3caa8755db95630838c2b2af47e10070d93cc4ac300c31d54acb3a05060397aadc798bcdc41912e41598eeea041eb2c0d5a05070aacab5c6cffbc05567819b79ea5977c27ce0386b1e02acada3c070da1aacf15c9416d9f00303d53749)).1
private def s150 : State := .scan 4400862921 8315186391 29 3
private def z150 : Certificate := (decode 4096 (inflate 128 0x78a0e11aaa003caa5df341a192ab019f0d79d4523c3a9834b21ac79859012fd6dc5aa982c8002f105676adde18b444b69c3562bf087831832fb4631b56685fdb8f031078bca98c1976baa60ae4f9d8fc3c7ba321060d4523c312fe410c97b065f68c608f83285043acb403c033bb9994f68daf960f066f742ab11e600c7bb28f2370b581bcb765941bc606f37c64b328)).1
private def s151 : State := .scan 57211217973 108142861260 31 3
private def z151 : Certificate := (decode 4096 (inflate 114 0x6de79cd90d0a9181bbd603dd98072ef101a27342b85f9b4e8be49806f9a1676e03034ce1c0cd0464ac277747c0c3d5ecd0bdad0cbbe1527836c9621fe9f3e2c0cff961bebba97ea24d58cb465230d231aea91948634a3781ab062875bc8558f740a0e454ba7c64bfb80349647c756032472a907f6ce809b21aacab97ab03167)).1
private def s152 : State := .power 26040609 45438177 13 1 3
private def z152 : Certificate := (decode 4096 (inflate 181 0xf3cb81ee4f5df6956c7c237bc61e3d2c5d63dd0b0dbabcbfc1a180d70a01e0c146baa60ab61ce99f2506680ace394862296133c857f81876533ede9f2add73a31832fb463037a60ab45bde2522d537a0ae97b9edf4aa61b7578f0d25e17d57bfde4327f849590eee64bf4aa875de8c1ae361e726cbd8cbaddccc78b8df4ab0bb751e7837c186e877c498c14243ade42ae0f9d8d6f607aecf0606341e211f0344e485654d45e283fceff6d3d60af73a5751d7f947819e262061bb99d1818a1160f7ae585ccfcac3ec00f6bb)).1
private def s153 : State := .power 442690353 817887186 29 1 2
private def z153 : Certificate := (decode 4096 (inflate 113 0x36341c60c6c795d8eee90435834d2babd77dca1ab53e769416d872230d34b5b7bccba8a379f3e24c33c4dfe54af2f9dad8c3952c4fad940a0e5ef9b30787b3f6cceaad65555656e8c881869a5663bb99863b507b46797540d795701c1d8dc75e9f5b28c3dd95e75e394a7952f7cbdccc18ab365ee663c3ce92863d3367eab)).1
private def s154 : State := .scan 442690353 817887186 23 3
private def z154 : Certificate := (decode 4096 (inflate 147 0xf0df251856d3b5f607cfaf19394b620c095ca0ad672b979d8cf3c0780e9e79f67d3839041bf9183c2fd761ed19e5c03cfb01d787879b3cab0442ca58d3bfa060cf3e5613dba997631878f170d8efd6061bdcc2bcbfc1b926096b1d067879d0d58de7b5d52ebb0fc8bbcb3a4982d5f68018a5260d819dba98b52a99f2f55ce0319a589f5b28f0f3df2ce7e9fdd54ba3eb65063d2b1e5d4b363aa9675960bac60de7aa6f619b)).1
private def s155 : State := .power 7525736001 13949520339 23 1 2
private def z155 : Certificate := (decode 4096 (inflate 108 0x3c570011f18e858d26975f582bd8c9ba5a188665764b0ab8324706e497f670ea12f632f75de72c3c1eb0053d2182ac43edd40ba98dab87b19ea570bef87ae1460c30ac6ff959ceee9e9869ac9afb1d0e9e7845c07ae57a3f1d41cd383568141c2ab2ad71b3cf15c85b02579a565403d3147879bcde7b6c56ebb)).1
private def s156 : State := .scan 7525736001 13949520339 31 3
private def z156 : Certificate := (decode 4096 (inflate 73 0x3dc81b1e7694b022bac2bb3d7601e04a0ac3c31c35834d2ceceffc2acaadaedd40a0e0f595617cec78bfe6cc52918508bfad31b1d7b3f5b5ce36b173aa96f0158065daea586a954de3d2cdb2ebc8a79ed28)).1
private def s157 : State := .scan 7525736001 13949520339 19 3
private def z157 : Certificate := (decode 4096 (inflate 126 0x1e7bb50f0c030a3183511c18d6a0ad6933cd8d3387653af34334b436c740c3e2f22ffa26bf364f4c179737e1ee2f22e4b56d6e383e9364ad07e120ec6e3b36754191ca95e5f3b5b2b2c57b985db5a56b8e1c0c19d78ac57f6e8e1d948e861eb342bb9ddd653dd94783dd0abdbe76844471e7aaf80e0ec698aafdbc2679eebccb774f686acfbd10ac1e66d695b28)).1
private def s158 : State := .power 26040609 45438177 23 1 3
private def z158 : Certificate := (decode 4096 (inflate 71 0x3c3cf3633d4d15f6aaf5daea561ed8c375787cec7a5ba79e6d5345add4b36db6daa587ba306eab43b757a6f061bcac8f5d865de7a5707cec7a5ba306eab43b7518f75e95c1ebb1e3dd54c1b3354dfe3)).1
private def s159 : State := .scan 26040609 45438177 17 4
private def z159 : Certificate := (decode 4096 (inflate 117 0x6f0f0f1ea566f3b078f530b9d54b19faacf06f84623366abd8f0c60ca5e1683c355bcdef1203435834dc41ef90566f3b0f78788e3cf55f6f44286ad4f9d8067a56cfd581973add5559573f5787e5606066dba4a787863679ee93442ca7b8589bfc2556ee8abc5d4ac4f9d81aeb18af6885631b58c031e019d7aea59b35d4ab97acdde55)).1
private def s160 : State := .scan 58148679897 114791184000 137 2
private def z160 : Certificate := (decode 4096 (inflate 91 0x62abbebedd306f1a559a64d2c8eeff6d3dc6c780f1a5629e75f9dfeda7b8d633d66904375ef0590f84522d0837cd2085947bbabb97d3cdeb03d814110197d3cdeb03d84c13791ddfc32373e580334e0095f90ad4e0603e04830c0180f0b5583003442c07a5104)).1
private def s161 : State := .scan 62158933683 122443929600 107 2
private def z161 : Certificate := (decode 4096 (inflate 94 0x1e180eb796560c0f469649fc25b291e1d4c1a590d63cc20aae13cea4f54fafbfa0379859163268ec20c1a8a4786257c82abc0f3a8a587834c30dde0881405878201a2410c018b9629815682ac20c30cbef5d5215580ff2315ec910112996c9593cacac03031a21587b04)).1
private def s162 : State := .scan 74189695041 145402166400 67 2
private def z162 : Certificate := (decode 4096 (inflate 100 0x1c777fb69ee363ddd0f40634b54fe1bb990f84522d08debaa61056e5a5e283fceff6d3d60af64904545443146306a2900c01c6e17d203deba30a91fe46281ad4155e6f6ea3c19e2cc9ea0aad57b750e9e7845fb0061ecd0b11ce7b7a7d279bc23f8560662c6f215851f8eac01b6dab34)).1
private def s163 : State := .power 2005126893 3826372800 43 1 2
private def z163 : Certificate := (decode 4096 (inflate 125 0x360a3cf00f2b8dddd15184bd58afe9861860f801a65b22a5d9db3296043237960181a266fe1acd8c30f065581208ec3a810e0c43a2400630022110a081a5503dd3347edd478780776cf7322a3dce9d2f678a318351480600e370be901e7517ec6098cf58215cafbe1ba32fcf0605603031754c15ecfc21e2a03cbec5655035793f0c3c1e06284833d2de60ab)).1
private def s164 : State := .power 2005126893 3826372800 47 1 2
private def z164 : Certificate := (decode 4096 (inflate 104 0x3a01ea73969827343559ce7460888c69a5653dc2810c952ad273a8844726ab00a061f78600628456d8a3c3c18ec6098cf58216fcc0d762bf0cf0605620faa82bca4c30ae1eed1a98dcf95633b33ca5a78a80f2facf921ca5a3758d5f395c3c5a3c8f19499d1e0f1eb851830ba95b38f3a1ab5d560)).1
private def s165 : State := .scan 2005126893 3826372800 59 3
private def z165 : Certificate := (decode 4096 (inflate 98 0x3792a5623f1d41cd2c3112f580c286b07b4a959dcd1247d08fbcd40798c2ba1ddcc14f3c7960fb72b031565ba3c7b3f606c03c7b6a9581aedad30247f85641e86ac8dac1ed3141f099f2f5581a36ad71b3e5eb0ab31f800d76cfd57258996d8eaa61b551e567a961eead779bcb749)).1
private def s166 : State := .scan 2005126893 3826372800 41 3
private def z166 : Certificate := (decode 4096 (inflate 167 0xf1e2e3c480cf4af37e11aacd94ce7366996cb8c28785bf24d22ded6981277a9606eab0f379eb342b93d777978a0ff3bfdb4f582bdce95d472930a1a1523fcc5345046ed7d8cf060562ec06ab41575810619d78f74373e2c7a82bf356e361b3e10c3a496dab242b93d76bf0fa02672f558ce74c095d6caca7b844a4461b695c8fcdc963cb106d615adcb099cbd56337b998628f078f6c6300377a42ab09ceaca3c1e5f86f035623f0806d6262ca3c1e3de16ab031edaa9e85ab0fb00)).1
private def s167 : State := .scan 2005126893 3826372800 31 3
private def z167 : Certificate := (decode 4096 (inflate 168 0x3de2462e033af06e9e03cf95643cc0f5c0c69ddbfe3359c81a1b748a033f9185f1fd763c3183271ee30696dff19ace40d0dba4523703dd2d51f668fc1b0e18f6442380c830c26c86a95563e06c7ff9dd511e3c0c7f5f7f4229d59c4aa34ac73e6295a79bd6279870c488c28780c69cd695fc65036b70a0cf030630f221a930cfd58315ecd0c56b71d8a73eaba5ca1c608a506214b9ddbec4630044e69fe7c1fd7678306363dddf97832ac0904761d40956e97adf6ea1e7eaf4f9d8fa55)).1
private def s168 : State := .scan 2005126893 3826372800 23 3
private def z168 : Certificate := (decode 4096 (inflate 130 0x3c33e301878181ba3c7ae01801b460171b05d53e82b8ed3790cbbfb483e4326bf6a8dbd03ef730b9d0c00b131a0f108fc36ab23fd00e45dc947f9387f5d9e267839041aed22064cb4b1c00f461a33af7f8f21fdf41a47e9c1c820d769103265a58e07a17ba7fda611d08a75671ee30696dff10f2ab74ebb48034f37ac4f30e18f6440636d8c17d9fcd07b56485723bb9be55)).1
private def s169 : State := .scan 22056395823 42408965200 61 3
private def z169 : Certificate := (decode 4096 (inflate 103 0x78b33c35ee041830ef99e60ab55cea2fd892e82685ef353a2fd895580e6f7a2ce6d1aa90ab20c630666cc0c67a960dfae5580377cf6f4c1b926067d2b1c36649a0f39b46aa7cb1ab86245bdad3018eb7bb9600d338703061e42b89ddd3df987a42b067c010060f98f632869bcbd6f0158779675e)).1
private def s170 : State := .scan 22056395823 42408965200 43 3
private def z170 : Certificate := (decode 4096 (inflate 124 0xbbc3c1b63a1a7630b099e02ab48c98c60cc1c7a0e615ec650d0a19b67430576de91f9c6f4761159559a64c6060302b107d54f96b810044b692a81ab0dedd87f880d13921800732bc30c0601a2162b3055697cec0ca3d50186f8c9baf738da419bd3e57bbfa60cf1664f50556abdba81464739f168dcc1568b7bef2660780aae10c19faac18679f2acfb00)).1
private def s171 : State := .scan 45024212961 89282032000 239 2
private def z171 : Certificate := (decode 4096 (inflate 103 0x334de9c1c820d76910335d1a5600e79870c7b2211c064186136430187b198c1601803844440d378741819bc928c0ceaa8d30247e9c1c820d76e1f48310ca64e7d57463c0ec91d034de1d06066f03d0bb254bbbf29b5379d4c9cfaa1d43e9018011c003050f608300c0d312b000615b2b03e1304)).1
private def s172 : State := .scan 45024212961 89282032000 191 2
private def z172 : Certificate := (decode 4096 (inflate 118 0x273eaba5ca1c608a504615b8c15ca351a73020e188fcf0c14001c7611129546956c87f9da9939f55d2e50e304518d9b8c159c35118063d9108e0320c309b21aa54a31d7a305630d4671078f777e5e0cab02400146baa071a55901fe760076e9939f55d2e50e30451bd308d35ed30cf2cac194e6041c311f9e1828003ebc92305b37f343f24)).1
private def s173 : State := .scan 54502994637 107138438400 67 2
private def z173 : Certificate := (decode 4096 (inflate 106 0x28e03aafec0140c94227138841822141d67f8d45fdf1e0611eeefcbc195604823b0ea0438310e890f73b182bb06a218f7f4229d59c7b8c1278dc8634ae2bde91e0f1e452c3c1a64446f0382ab40f981e6533f97d3caac83b9d6533f9788caa0ab5c0802599f67c64b10a9181bbd035818c00de59b6ebd04)).1
private def s174 : State := .scan 68721167151 133923048000 43 2
private def z174 : Certificate := (decode 4096 (inflate 109 0x3c847832ac0904761d40870621d120031801108850679168552bc9d43127f7c039bd6279870c7b2211c9ddf234ae4bd9980c0d61f65af0ef981828d754156d8118a79e6c0ac41f55055a604183cbf3cd8158e1b324d3b8e4c4b9b718692f0c4d5b8d86cfa8033af192bb1ddcc14f0f0797e7830f90587b18dab19)).1
private def s175 : State := .power 2369695419 4464101600 31 1 2
private def z175 : Certificate := (decode 4096 (inflate 128 0x3af2fc336b24e5260ddf3d828f821fa5a60307cfaf192c6de7710888c6ee5883432370b67c64ae0f5dd40315df5f6e9939f506345182b82ed6ec8549ea9f5f7c4f3ab0a881a6f9b2b35ddccca745c7b092b19ddcc60f68cf2e0ca07a7cab69e600c3c78b86c6f74307a42ac47e132ac6fe2f2e2c367d420456cade1597161b3ea1022c0cd8e87a698db2bd8c95c1ebb)).1
private def s176 : State := .scan 2369695419 4464101600 41 3
private def z176 : Certificate := (decode 4096 (inflate 74 0x36c69dfd2271944ca4c795637f14329301825731e8d59572a59d3b796e55bdf0803036b103c098a061fbcb72adeedd47f099f9b2b3bd771d8601a625ed9b0183445e1e5d4ab0db6e93e707d08ac3c97b1d3749)).1
private def s177 : State := .scan 2369695419 4464101600 23 3
private def z177 : Certificate := (decode 4096 (inflate 134 0x1e3c1ba0ff43d375ec18008a81a6280a8cb25f057ee60f03f55336ccde79c580112da7fd9b2930a1a670eca07a7cab69ce8c1f3ebc64b1b78377a7cab63b753e7e5a1f5b2f878302254ac61ae5b17b46a63721796addfda400c28c606f4158526318783da33cb8019a08c9584f70a0c422237b010dee66a71869a5bd998d9e78ae42d8c3cbfe6cb0336f0f67ec15e9bcf4dec6158fb00)).1
private def s178 : State := .scan 30806040447 58352185200 37 3
private def z178 : Certificate := (decode 4096 (inflate 134 0x3c7b604e726ae2bde91907cbe9e6f2f82ad43edd47833c5993d4155aafc76ee6f0889c90bbb70c43be61e90adaaf0630502197c56772223781ab24b1bcb0799f2433a30c79fcbe9e6f6e82bc2d39c31c76e97855ceeacac1eddcacf38bb0e1d948e861eb342bb9ddcc746443760f8c96f711d87502dcab41d9a3a18ad981834440f02dcabbcc1e839358a018d9131b6ef0b006508c75e)).1
private def s179 : State := .scan 30806040447 58352185200 29 3
private def z179 : Certificate := (decode 4096 (inflate 151 0xf9555a40301f192bb4e52308967a9f242b18e5263c164000de82b12d3dfe081e030556bbfa70dec49741346aca4614bc2b1bfe8387653af192b41e1a3147c08b0008fcc4ac07554155e9f3b1eef2f141d2b4e036ac64ba4f7747a6572c5303350557bbf1d58bb4c987ac8215c6eeeb10c28c608f83285045aca7e958839857b0438cb419f4ac44e485bdb80376008fec4ad258e03e00560644a9256060c2506759b56685727aec3e55)).1
private def s180 : State := .power 182284263 318864400 13 1 3
private def z180 : Certificate := (decode 4096 (inflate 124 0xf3d9e6c7433d516ee63a0fc6a7c7378f03177ca9560c3c0c5df2a60185daef8020c3d60079d9e6c740a79e0de3c03c781b60bbc3c3c19d7a08c97dac9fa5543aecf6c079f183cf09700e54ab233fcec0031c76e92b30baa60b317bdcc28140a0f2ac090476e92b33cfa0ad31fb7502806341e211f86d5647060c1be69042bb26a2603f2aa0ae6d5bd4f6bb)).1
private def s181 : State := .scan 58877816949 114791184000 43 2
private def z181 : Certificate := (decode 4096 (inflate 119 0x1e0c0608a506214b9ddbec4630041e0e63a95b30e0c844583195d8f51627f5d8f2390aedd3273eaba5ca1c636acd230faa89e5001833c05ad2607d53051e0c56e08586faec0d37cd959afed3c03ea982633d608572bbb98e83916f6b4f4d5b86c77e0047ffea9948c2737872499e15cd1803553e7249866c743a7ab8781ec64ce8f07f6a9be4)).1
private def s182 : State := .scan 71273146833 137749420800 31 2
private def z182 : Certificate := (decode 4096 (inflate 104 0xb80c114a0c42973bb7d88c60083c1cc752b661c19088b0632a180c4ecf5ba8d2ac24ff3b5e64182c8002bb78b22064d4bef9be08e5af9e2736889528df342eedc3150ed201e7159540d5e4fc27ea25c82b31f7d79a87690f215723dba8f01c35834d2dd95e2e785b02579a565403d2a58b9d7b19)).1
private def s183 : State := .scan 3098832471 5739559200 29 3
private def z183 : Certificate := (decode 4096 (inflate 131 0x1e5d4defa5620e615ec10e32d0c30e0f36b69580fbe3c6e654b9b9833594d378329785a0c4e6858f303c7b6378078f1146f4c167571e5403c79ad2dee660a08c51f0955bb99ae3841869a72aff18f33f5585f1cc1a2161e6d52dd24ac7b0348e15595637cec7b8b4bdf33aab5679478ae0f6b4ad2f9da0f422feb63ff86cde91f912c1e98eab97aac3c1b6f2ccf6db6a99d3749)).1
private def s184 : State := .scan 52680152007 97891370800 29 3
private def z184 : Certificate := (decode 4096 (inflate 94 0xf15c9416e2f14b0f040281d0c156f811e0c349171ec64bbb81e0c28310c61fbd08c8601b1e76afb1d190c0f40556576ea3e9e59ad2ac1e3d77954ac3c88dd2f0ab01de93c3088e3cf5e8461e24f9a55a5f0c3c3dd250eb785d97eeaa5d1f5b6cf1e95bc63d779bcb749)).1
private def s185 : State := .scan 52680152007 97891370800 19 3
private def z185 : Certificate := (decode 4096 (inflate 172 0xb9d627d6cb8d8e81466fef8bd4ff4ea90a89c654951995cb14c0944114151ec60b2003af410bcdf5d80225b4aa032b7042e37d771d1877ccf055e60419f4ac41cdf042fedc01bb9bc2227344018c197d67c08ad53005e160630607a02b08952710d52b1ea0ae9bd27836cf2a9635a788ae44ae9bafb0eed9ee6306db042c23fdb58bb6780d3182175bebb1e18c197da3620f50571499e1a48b80f5caf47b75028cba4af185643bba2b0ea05b956839d48ff0ac0c559615663af632576f3b0fa55)).1
private def s186 : State := .power 182284263 318864400 17 1 3
private def z186 : Certificate := (decode 4096 (inflate 122 0x1f716a9d2bec7433cd829e80aadde76060f060375595f1db00f40559257a965d4adad31decf36eeb5e2e08864006d58cb12a310d45207b34355ee1b7da36207b342ef9a454bc2d0786ab79bde25926183e01aa6f415d37a6fab43e76bc9be5eb6cc5b2911b81b6ad278630c1815883eaa60ab15de9060686c9e62581833cdf192d9ed6e9f5d599d4ab)).1
private def s187 : State := .power 3463400997 6377288000 23 1 2
private def z187 : Certificate := (decode 4096 (inflate 155 0xf12f7a6a5d763d7c37dbabc83e5f4e036ac11d151876ec011fffaa6bede864d46f035f9f5b2e383b1b8ecd9d30db6d584964f6b17180daa5645ca75148f0ea60d2c86b7a61055f87dbabc31e7f2fbd754c1781f6ea1d3c3c3048ff23140d6a0aaf37b751f0ef987a42b6ab8f1e2e1b1bdeee6496bc187079b5ddf6eeb2bc5ce9e80aaceedd5e6220f5955addbabd71b3cf0f3af19a5218938c6b4b53eb6f8d50cd95c5ebb006c03cf7552c742ab)).1
private def s188 : State := .scan 3463400997 6377288000 29 3
private def z188 : Certificate := (decode 4096 (inflate 91 0x1d3cad7030e0f5956b7cec3c0c5595e9f3b1e19f915e3cdab5b5e4300d8f5dbb98cf1b19e6b4b3b9bc50606941b2bf65552eae66f063d4acf363aa958f63d33e006758b8c79132b13d763d7796e86acd18f4ac4f5d86ed4aa5e1f5b2ef3d379eabd76cfd8f44)).1
private def s189 : State := .scan 65804618943 121487336400 23 3
private def z189 : Certificate := (decode 4096 (inflate 72 0xbbcf0306f4bd56af3b1ef01d63d415b5691e3de1f1291186ee5703efa0f41c9bb6ccc36dec964f730b8d9e7ba49bc31a58e5d4d12da80f0f6d52b4bd5603c8a3cf1f62a9599ebbed27954de7b4a0c749)).1
private def s190 : State := .power 182284263 318864400 23 1 3
private def z190 : Certificate := (decode 4096 (inflate 51 0x75d27cd6db54b0f5a220db2ea6f3cd9e5549bb982bda223cb2ebf183cf4de1ba7bc6c7c32b5de7973aa9787d6cbbc7a5647aec3cab3db65d7e3)).1
private def s191 : State := .scan 182284263 318864400 11 4
private def z191 : Certificate := (decode 4096 (inflate 104 0xd8ea01e61b62ce593dac5de187ba0f127b6ac24b00f7730578317019d78374f00d861e78035da277b9850cf530dee6f2f61b6ebd0458d7d86fd8039d766f770f5b4fe4fb7aa01e3ddaa16cb6ea1d02bd65bba2c7a56a7cec0c7a9667eac0346d6d731833caa675be583d0161be9aee17d2ac7d9b)).1
private def s192 : State := .scan 435112535781 857413617024 103 2
private def z192 : Certificate := (decode 4096 (inflate 92 0x867c06287983fad20c8431badc35ca7dba81464218dd63d415b5698362abb538dc155a279d002c3c1a61869b042d83ddd62b0f0402819fd904326da553ea1e80f480776cf53f9d38fcc50df0440a0e0d8a603d668808967b6258834518dc9f3ccaf0b00650a8504)).1
private def s193 : State := .scan 519327865287 1018178670216 61 2
private def z193 : Certificate := (decode 4096 (inflate 94 0x6c306508c41f77454c018f7c1cdf042e0bddd3dc87c228cf80410ae93948c32fa79bd607b09e738e5314b0f06994b37e75c151ac5db3c0698c10df2d000c28c60d4472630446ca4614bef9be08588e73e2dc3585f62a061bc855606e7b7a42b0c58dec000ef2cdab04)).1
private def s194 : State := .scan 14035888251 26794175532 47 3
private def z194 : Certificate := (decode 4096 (inflate 123 0x5e5e1df3051ab30558e05e286e7c5818f59a1d65b22a5e158cf59a36652309cda2252a81b524c18975f59f24394b64a0ca4305d5600653ab2b790ab0f0f1434ce1c0c18790b5b7a3cee90c3e415c8fcdc9432370b55ce0072abc2c26b39d92caae0383cd90d754181b59d19421d6f01558028310c620c0dace8ca10eb780ab0074f2b0795aea583d9eb6d)).1
private def s195 : State := .scan 14035888251 26794175532 41 3
private def z195 : Certificate := (decode 4096 (inflate 111 0x7ccf86bcb0e0d8aaefae21b2b23c64d23da553ea06e4c10b00fe6833c59900a367f0557abdba81464739f168dcc1568b7bc4b24c303c055aea9f2ad4f86b50f247f9dfed9806790f488f98f8e0b21f01bc860af0b4802b1769930e55056349b77cf8b46e60ab45ce819f4ac70d9926303024f565818ffa375ec10ced5)).1
private def s196 : State := .power 1275989841 2232847961 11 1 3
private def z196 : Certificate := (decode 4096 (inflate 140 0x78f5c0de6183c1ae3a49ba537f06b9e02af2f9d8183c3db54b150c89581e7b6a98dbcb36db563265775a9e0c740a79e0de3c60e19c7559964c600669e6fae7b5a695a701f20b8cfb844320006f4855a279d65f4fae5709e750ec075e49e7b65207b192b41c601895cc4ad1d18a3e1280deba95818d8035df34821b0fced77f0ad406c1ed981e42f0bddcef6ac24ac07e6bcabec74faa9627d6ccc58ebb)).1
private def s197 : State := .scan 16587867933 31259871454 31 3
private def z197 : Certificate := (decode 4096 (inflate 133 0x1e0db3c0c3cd11c3d09e78a036be5958329ccfce958575fb0f07ad38a7e74aca3b5b8f0f17c9300df343b1f9dae061fea24d58cb465260fdff0c11291186ee608856cb0679f2e2e6336f4e7b1251bc15698183ce6d1129540d7357bcbce839a559ddba8c3c18c0d8f3048e5eb03796dab092b0f1e2ea558c5c6d52cb9d3c30de5b956f76ea3c3cf170d10b0c7e04c53c3c3db6e934d)).1
private def s198 : State := .scan 16587867933 31259871454 23 3
private def z198 : Certificate := (decode 4096 (inflate 137 0x1779ec07983c5700708e80c57b242d1bddd1f03002c3c1eb75f3a5721dad0d54c16438b67821fe5bdfe0806db044eca671b48337a7cab8ec23103d8115a1507ada051e552ce860ab3b9bc57910acaf0fad9778f273148b4222206004accf0382ab9af6663a006146306a2393182236d68cbed1b103d9a158aeee8b0329785633d668d994fee1c0cd0464ac27774f7e61e90ac19f2451bb9be55)).1
private def s199 : State := .scan 215642283129 408611176863 31 3
private def z199 : Certificate := (decode 4096 (inflate 76 0x3a7af36578b9ec0a7c2378f0f171f5cf92da79925b1b583db5cb170a0e64c1a2160c14243ade42c36c035d6e39d18c0dac50dad00c6fc45bc603fe9ef9080aeb1bf0ad6f9d8601863aa9581b6b3de16ac01c4cb167)).1
private def s200 : State := .scan 21691827297 40191263298 29 3
private def z200 : Certificate := (decode 4096 (inflate 101 0xf00c3068870968c2460c31d78d5290c559561e80aacf139b444a946f9a1776e061e3dd07c76ece8de5ed9c7dea5cd9fd83c7baf22ee1424787a515b2c42a57314df340606943cee142a6a0f84cf3c64deb3a3050d8af733062acd9cc079ea5bd6d3cb2eb97aac0c0d758cdb6db6a99d3749)).1
private def s201 : State := .scan 21691827297 40191263298 19 3
private def z201 : Certificate := (decode 4096 (inflate 128 0x3cb838c18d11747ced778f20d2c86cf6a60060db6085c77bbb95d8c1640075e82179bebb3c302b176995660afa933cfe7470618dab244cca4c1bb0047ffea994c1e72c303c85583099ca980cf9a17b5b7f06b85060686b069b881eaf6326df6c2a47f9dfedb656410eaddf3387653af346cd7d8d079cb0c0f2156a3dba8f0f3c6c78f5e5c40d31478f604566f3b0fa55)).1
private def s202 : State := .scan 368761064049 685484324027 23 3
private def z202 : Certificate := (decode 4096 (inflate 98 0xe8fe13600c06941ca5b06a117b710a61cbd695701862acab0346d591b583db625f3dac5df920c689632988dd2f0ab01bde250a61ca95cdf3b00e0ec6cd9595ebb006c07b0937c76e9785703f09076371d9b3a31c358f0b6ace861422b07ab2abc1d0dd33a679553caa61b6dad31)).1
private def s203 : State := .scan 24243806979 44656959220 29 3
private def z203 : Certificate := (decode 4096 (inflate 74 0x70aa1aadef8e3050d7d73183068858d019e02b088eb0fde847f09872a5737ced3897be7301e7a96f5a1833aa96e9ef18f57a9e80d768474949bcb7435603061422c8f9dae74f2ac4f843d379eabd76cfd8f44)).1
private def s204 : State := .power 1275989841 2232847961 19 1 3
private def z204 : Certificate := (decode 4096 (inflate 134 0x795c060c28310d116b714e30d34b7b30c062acb7bb995ddc631cd726ad07e120d56560f6b658835595667c2031ea563dcbd633f56570783095d5956039d506472a59dcc60f6b3958bcec3c18321f08a45a111103002871a655a5e0c3995cb14c0c9c15dd263d8f221bb0f485755706bb01f863db1d0d317def8de1e3dc9e625dd99f4be76e133cf7492b2bd761e1eba966d584961f4ab)).1
private def s205 : State := .scan 1275989841 2232847961 13 4
private def z205 : Certificate := (decode 4096 (inflate 88 0xed2b07adbb5061e28fe133e048b7739e50875d9eeca3d705fc3c1878b8c0ebcbf2aac83b7b985fa5edf1ef9478ae0f2eab37735dd4cf6db9d00c31e9589ebb07d08c6d67af9c3067552f0fad9754acceaa5e1f5b2ef1e9591ebb0f2ac7a9e5baa96749)).1
private def s206 : State := .scan 98251217757 187568794656 31 3
private def z206 : Certificate := (decode 4096 (inflate 96 0x3a79e2e14780c7b092b81ddd27e133c30f063a05071b581bcadff3157e3c017531a4c6143aa95cafc730e192f56b3fa60699ca95c4fc7692f0acd0408c0c0ba4af186496c23791b85aae7756560f69a58846f2dcac83d0d580cab2b07b4d30062acb07a99d54b07b3d57b19)).1
private def s207 : State := .scan 116115075531 218830260432 23 3
private def z207 : Certificate := (decode 4096 (inflate 101 0xc3787836c7434ee38f79f2b1be76063dd0d06beb3e127596c8a974f8136652c0f987a06ae27e3b49171ec6755215591dbabdb19f48f3a604e6d1aa90bb24cc0fdc3b62b194b03f77c9eb02b2b36ac6586ee60a786018975f59f24394b4310d93cc4dd29185072720034a0cf035847b236d)).1
private def s208 : State := .scan 8931928887 15630732888 17 4
private def z208 : Certificate := (decode 4096 (inflate 80 0x79e1fe7b583d8f79b5e0dd071d0c64dd1693dc7e7723953053d60379d879889762c62bd9a1da5b07a0e695677c30ce925bc3c471e7aafb183cb780ac0ceadad318f0f1419e0ceaa64bde85442c0f4b17e7baac8f8656bbe8542)).1
private def s209 : State := .scan 62523502209 109415927377 13 4
private def z209 : Certificate := (decode 4096 (inflate 80 0x1b79e6c14f06ed59643e39bc7894160c6d6b72f70cf15e3d4f15fc48dd3c0c98959bcec0c0f50c18ab365ee6175cbd57d7752de02abb8e25e6f6b5bd6e67bb72b03eb7c2031ed282c0334064949bcb743564a0b00c7b3d4ad28)).1
private def s210 : State := .power 531441 797161 7 2 4
private def z210 : Certificate := (decode 4096 (inflate 180 0xb9d7aec7bd10b2e7419e1e2ed77c258ebb17bd4cebe2f3b3ed060cbbe12b17daf1fe5538fb5e7c694160f6b15e27dd4f73b23dea5607bf5fa593f968fe3c3780d813991b5648c2a89ef940c000c1875e37abe5263000c34fee6351e7606a900e4b6f30f44013df8fa40111d0427a86647ca4c11583b1a98c68398c011fa900c028141c360f40c18c215480c48afade90c6a34f10fbde8b62c6c1cc725dfc720d5d9b201813d3049e4b6f60528074a8881a6f0ee3eea34b503c980ef59a15d86fb593f4ae1e763f1f4ab)).1
private def s211 : State := .power 75996063 133923048 17 2 2
private def z211 : Certificate := (decode 4096 (inflate 100 0xf3c2831030ddd835f631e2acac4f9d87aed9fb7a21bb9b8f6486296dfef350811c25af14181a506cb5a787928325adde7b97ab5c60699c3819a08c9584eeec48f1ef0f6044e3289b5a79e3cb078f5df022b01f7c18ab367301ef199dbabc78ba9589f3b0f5fd7a5f5987a5b6f37a86ab)).1
private def s212 : State := .scan 75996063 133923048 19 3
private def z212 : Certificate := (decode 4096 (inflate 45 0x36db553cff3dadd563d779c2bedf3dadd563c7bab03e763cba983666bb79daea619fd7ad977af5b0f57baec32eb379dbfaf5)).1
private def s213 : State := .power 987948819 1750565556 17 1 2
private def z213 : Certificate := (decode 4096 (inflate 106 0xcf3601bcb5ad0db581ebb97ab5c60cf1664f56455de91e19779607ced9fadd186093ca9721f6ea35c2801851b103d9a158afbe83d0726edb3626fe3d849aad6e75eba9a3661ebbcaac3f6d715c1f3b1e5d4c1bd4056e8ca5f7cdf042e798629e1e0f2fcf3606c4d92d79f1aa12a5617cec636f1ea86ab)).1
private def s214 : State := .scan 987948819 1750565556 19 3
private def z214 : Certificate := (decode 4096 (inflate 50 0x1e0fa1165c67973aa979737badd54ac7830688d377319e6c7552bc3e761ebbcb6d52b540f4b43eb65de3d2b23d761977e4586ee63d10ce95)).1
private def s215 : State := .power 5845851 9565932 13 4 3
private def z215 : Certificate := (decode 4096 (inflate 71 0x5c4f63c0dd0d57718db86f4aad87690cf575bba407a5a5cc6eac0f9da505b634efe9138ca26bec67b8bd761e1eba956e7c21ec7abda2159e6c61833caa7894bda50830db5d1ebb0cbbcae0f5d87955b0)).1
private def s216 : State := .power 5845851 9565932 13 1 3
private def z216 : Certificate := (decode 4096 (inflate 108 0x27d8cc194cfc5a27047ad7d8e8c7bab03e769416502bd49f35b6d52b0f51ae74f2a9e2f730bb5daea558f5de7a78d987aef2ab0ddcc7552cdaa583fafcac3f3c446e9b27ede93cf1e583edcab7be18f7651e0f2eafb7771aa01eb7355ef11379787ced778f4bc3e76bbc7a5ed699d78f52b83d761e7b4a0deab)).1
private def s217 : State := .power 835956693 1484313782 17 1 2
private def z217 : Certificate := (decode 4096 (inflate 118 0x1bc780c37979731bab43e769416d9f0d93cc4dd6b778f5d6476ed10acf146420c1a8a478625fc821781fbe0c6963975344b6a01e3dd7976eee3680c9e85e3c5d4ab63b7578f75e96b5a675eba9717398af1e14191ca95e5f3b1eecbf684bafdbc2679eebccb7731d183755a1dba8c7baf4ae0f5dd4322c3f69edac0f5d8f1ea60b5baa86ab)).1
private def s218 : State := .scan 835956693 1484313782 19 3
private def z218 : Certificate := (decode 4096 (inflate 49 0xf30bfb312f59b3e9e5727aec0cff3dade885830306887caf879eeb7cb0f2252f64d9878799fb2731502ab8ddcc75ea6db6d52b1edb6d5)).1
private def s219 : State := .scan 10867437009 19402101579 17 3
private def z219 : Certificate := (decode 4096 (inflate 99 0x1d18f0d52dae60ca127a02ab3cb861f17ec4aac073b337a14c395397301878508accf5d878f7b0cd959e6c69dfd030679f2b09edd5e5c586cfa85f179571e3c5ceaa5727cec37437f53e761ba7b2278b5bbcdf5b2b3c24f1361bba86ac61c2a57937abdccdda56cfd86d61e961eb42)).1
private def s220 : State := .power 64304361 106022413 13 3 3
private def z220 : Certificate := (decode 4096 (inflate 81 0x15c3c0dd56239d0c2847494b1bbcaf0f9da5eabb8c20c34d394a460de5707cec7b97acdaa58318f01913394a46eab73e398cf52cd6966797030e36e17bd08ac7b6db1d1818ad973661b679e971731bab03e767b4a0c2eb0f2b5d4ab)).1
private def s221 : State := .power 9195523623 16338611856 17 1 2
private def z221 : Certificate := (decode 4096 (inflate 86 0x2ef1e06062bd2d6b6505678a0ff3bf9763e085a47ef8192383724bfb31eaf1e6d5324a5bcf1bd2f5d4d1b3524acf140587820140cfec8219337b460173a0f68f582316bf4191ca9db66c4dfa02ad2f9d878675eba97173679e9839841bba86ab)).1
private def s222 : State := .power 707347971 1167043704 13 2 3
private def z222 : Certificate := (decode 4096 (inflate 98 0x1e59778f0312718d696b730c1bcae0f5d8f688583d50d66de3c422845657aec0606943cddd20fecc4b6c6184540d6e61da4f0f15e3cdaa64949beb65679b1a36bbb9861bcbcb99857a5c1f3b67ecf0c3dd060cad95c5ebb00a35d4d1cc0f5d4e19d379607d6db6e928756bb5d4ab)).1
private def s223 : State := .scan 707347971 1167043704 13 4
private def z223 : Certificate := (decode 4096 (inflate 63 0x7d3f71a796f5a3f6f3b5de552b0f85ebbfbaa9b2f730bb5fd983dcbd62fa3eb65c74374d9ae2d52ba3d760f379bcf54359b7a86b36f3d9eabc7baac7a6f2cbb1ea9e7a9bcb6d5)).1
private def s224 : State := .scan 101150759853 179735890670 17 3
private def z224 : Certificate := (decode 4096 (inflate 77 0x75e3c2579a7eceb54ab13e1226a3df400df2ef101a27342d798798897bb6cd8918a3e12ab77480f4b4b9b3cf4b8b98dd581f3b3e07ced9fadd3c30a12cf9afdf6ca0ce868dab93e761ba7bc6c76ea1d6ebda1165de55)).1
private def s225 : State := .power 531441 797161 11 4 4
private def z225 : Certificate := (decode 4096 (inflate 66 0x2fe7a67d091f42419e966de3c3cdb74937959ea833d2cdbc7830af4ae4777456266c94b0c7a5627aec1f5b2b3cd8d0a61e3d96ee63a306eab43e1a86ac7a958fa675ebb5d67b6cbacf5b0)).1
private def s226 : State := .power 531441 797161 11 1 4
private def z226 : Certificate := (decode 4096 (inflate 39 0xddeafd67b85fa6b79bd4c2ed759ec3cf533a6daa9e7a9bcb6db6a9bd3cf26f3d8b6de67964de7b3d9ec58ab)).1
private def s227 : State := .scan 531441 797161 7 5
private def z227 : Certificate := (decode 4096 (inflate 15 0x4df07f5f87d54b3778f158f7592cdac55)).1
private def s228 : State := .scan 115847229267 229582368000 173 2
private def z228 : Certificate := (decode 4096 (inflate 113 0x1ecbaa90febb8e818012b30baa42d41fe13d20f921883f708398e1b3da9f0d567d931831b1e0044741044f544613dc6c780111ab591db2601d6279870c00e5f6406c9a3b2cf2cac181e555920d148b42222060795608608a45a11119540d580cd3030c6d58c9634c0c31b5632601841a4f935641c60c6941806eab0f37a4904)).1
private def s229 : State := .scan 122067214731 241826760960 179 2
private def z229 : Certificate := (decode 4096 (inflate 101 0x18d8f775eb0437afd7706964367b533d41566dfc70627b8d8f002239ae92de75d9f4caa0aad1bbdcc2860c30e11d08a3031f045d54401ebedce2bdce0018e0d3dc6b187b044341a7b8d630f668608a45a11119540d580cd3030df192b79587fcf3803736e6048e379601d3cad4f2db561304)).1
private def s230 : State := .scan 126732203829 251010055680 179 2
private def z230 : Certificate := (decode 4096 (inflate 96 0xa645a111103002566780c15f7698576e9830630667f6456c9bdfd08a3031f045d547d7dba664e0ab32ff4e6f589e61c303d84c119551007afb61e5574801178a45a1111e1aae0d148b4237aea9f2c0313dc6b1bfe814045a11bd7548581dbd74f43123e3ab00618cd33e1304)).1
private def s231 : State := .scan 777498183 1530549120 193 3
private def z231 : Certificate := (decode 4096 (inflate 120 0x675bcac3c7c11014eec832850430423b32a81ab2211e0346e16ab8ec97926030442f0c088565560147c110c00916a60d2c0344e0860844564bfc2c1822b25e4f9c31061bc0d80c033c058033a4a018f30580001912a559cb0608a81a54ab8e81a54b0180667eb08daac7b024041cc601a6958301b6b4a0ac180355960f67be5806db6a98dab19)).1
private def s232 : State := .scan 777498183 1530549120 181 3
private def z232 : Certificate := (decode 4096 (inflate 113 0x1bfdb4f71ac61ec2608705faee11e1d4c1a590d63c0e0b68306da7b8d630f613044053bb20ca1410c108ec830df342b41cc7e561caa06b0604f62c181bc863c00d84be0ab00186399d90618dab09825f7d7db9541560009cc522d08debaba4008bc522d0837cd10d069eb06ee608a45adcac064971e5892e3cc031754c15b28)).1
private def s233 : State := .scan 777498183 1530549120 173 3
private def z233 : Certificate := (decode 4096 (inflate 146 0x3d7dba666ac875936da7b8d8f0034504332fd7600187afb7386ac26086c5faefe1148b422220607c0a085917bbad060db4f71ac61ec260880a77641863a4c11001861c23a0315ecd0b060ec830df344047a79271bcf9580cd346ec0008b420c2bd8ca018156acf481803f84522d08888181f9d515477fb69ee358c3d84c10e0bf5d833ade595cc79c00f7f406344822022508e80de7cab9de9af8ac300c236b780c15be55)).1
private def s234 : State := .scan 777498183 1530549120 151 3
private def z234 : Certificate := (decode 4096 (inflate 166 0x6fa4fdc00df857b8e4c608ad4a79870c48b54aa82ae5bfd38576e9830636b2085d37dc3d7db9c526085d57bbabb160c41a590d63cc1592c9c49419565653ccf1a58002720f811e43f700c7b362760fdc28314ea8f6485720d457f002b0028314ea8f668903faec018d8f775eb042ebbf9b282c41b5306964367b5398c10ae1b9486245a9834b21b3d98c10ae2b94b0181398a45a11110303e05045954401ebed87955d20045e2916846f5d530d476e5503564b27006be4158f5e)).1
private def s235 : State := .scan 777498183 1530549120 137 3
private def z235 : Certificate := (decode 4096 (inflate 199 0xd82e30f0f062e089b48febb0181a50a23faec015301b5612650fdc2a6036ac24ac91a88c23dddd8ba0febb004b21b3da9f0dc03fc769b5f4f9a171dfcd8474228c089c10eabf5dc774daf3d4156030e845182ea982c20d2c86cf5eb34300c20d2718e856060a06b100c67a9606eac7b4c630817187878f1705a0c1595738e4d4c9c83e327e0fbbabb3307c65b07f5dcee29d51ec90f81fb84f30e18916aa0abb6fe3a2916844440c006f4155ab77bc4a11d08a305d5d2b7f4228c1754c16280604b21ac781c5a45422b03036d63de6e30600c3c031565e13dee6143d696f49)).1
private def s236 : State := .scan 777498183 1530549120 127 3
private def z236 : Certificate := (decode 4096 (inflate 143 0x7dd0789b8f183cf06f77662f43faef0630998f6045943ca70e18916aa42ac21c9a47e9d72ad40ff3b00e111103002566f9a1c03f70dcd306f3e5803e74308361c303d8c96211110303e328141ebedcab9118e92580618daa56067f47a59d0c6961f10f0f2211e03aad08ff3b4b80f015698e4c00184cc1f196c1fd77378348fd3c35fb7fa60cd36be9f342e3bddd3d8b488c7492c030c6d52b065db5a8d2b0fa55)).1
private def s237 : State := .scan 777498183 1530549120 79 3
private def z237 : Certificate := (decode 4096 (inflate 157 0xf0cbbc792f5618f56e060af0f06fa60c1bd139215803513c0306e861e18062e060af2a14cd0426086a5faec1e1b60b8c1ae03c07836c30f0c030f030625ee879f4158d69067dd06de0db01e03c1ba787ae018b8182bca803e69042d13f7d797ba0dbc1b603c078374f0f5c03171f1aa0074f46958279d3c5c2838406d86780f51de1159e0dd1e0d700c337182ba8ebec6bc98e2a1e783780e8030af062ef00a3c3c0d70bb1ee806059e30c8a88c03f24)).1
private def s238 : State := .scan 55529738649 110199536640 211 2
private def z238 : Certificate := (decode 4096 (inflate 105 0x1eaba5c83067554155e139301bbbf2f04374109821e43eee8bfa70720835db5d055690e4d3d0c48fd3839041831ff8220c0d0d9ed4c01626341c6f0382ac0313da9802c4c683e4fa54aa73020e188f81a63042c01a6f0e83032252f82ac0300386fabf8606041c31b25660e416e5580019912c1ec7b18)).1
private def s239 : State := .scan 57412102671 113872854528 233 2
private def z239 : Certificate := (decode 4096 (inflate 104 0x8b42222069bc3a0c0cde49461428c15d77291874229d59c7b8c0c1a2460b1a6f4e0e410683d0a30580600e1111034de1d06066f03d3e82ac0c0c0958329cc0838623f4f84f38074aa73020e188fcc60883a64e7d50ea1d938b2e9c4746142e700f076830482f8ac0c7abf880835b98003fe8f57b9d)).1
private def s240 : State := .scan 63059194737 124892808192 199 2
private def z240 : Certificate := (decode 4096 (inflate 88 0x306da7b8d8f777e5e0868de7d1a5615e7400daf96560ca73020e188fcc6306084767d38361b5649042c0c3b3e9c1b7a4364aaf6e993907c0a08603076e9939954156106964367b530f4060ab00c5b2560c0f48559071831b368063644c0de59b6ebd04)).1
private def s241 : State := .scan 63059194737 124892808192 157 2
private def z241 : Certificate := (decode 4096 (inflate 118 0xd378741819bcc118502808f6b230c43faee9c18f6442380c830c26c86a9062551a55841fe760c74229d59c7b8c1a5180c7431a558f64c189ee363dddf97832ac06f48634b66fb75028cd37a70720835da451b90c6964dfc74e62916844440d378741819bcc11857b248c1755eeea056279870c7b2211c064186136437fe305957f34fb19)).1
private def s242 : State := .scan 66823922781 132239443968 127 2
private def z242 : Certificate := (decode 4096 (inflate 102 0x20c309b21aa5558fd3e13043aa7f9b08876363dddf97832ac09075e49182cbbddd20f2cac194e6041c311f9e1828003ebc9230572dca673148b42222069bc3a0c0cde608c28147ff975518847a11e1d4c1a590d9ed4c06d58c160c1e1d4c1a590d9ed4c3d30e9003d7db9c57b9d4e8a8187b18)).1
private def s243 : State := .scan 68706286803 135912761856 173 2
private def z243 : Certificate := (decode 4096 (inflate 105 0xcdfeda7b8d8f7764a06c9c6956f99300e19f08a45a1111034de1c0cc7c60bccfb8523c3a9834b21b3da980ebd184069e6f589e61c312230af669cefafbfa1146044f3a560c00e6f589e61c303d8173801efe80c68904400618708839be33888441f185618061806780aac06014f65800cf2af9f3704)).1
private def s244 : State := .scan 68706286803 135912761856 101 2
private def z244 : Certificate := (decode 4096 (inflate 100 0x1eb85781833aa9b2bfc760e4106bb488193293c6e61643c3fced07dcd3273eaba5ca1c608a31b6318501fd7600ecfa70720835da440c843d7fce6a88c3b3e9c1c820d76910329f348c170df70db4f71b1eeefcbc1956f4c234f5b4f5bcb2b0653981070c47c0c3d81460b62fe687cab04)).1
private def s245 : State := .scan 74353378869 146932715520 149 2
private def z245 : Certificate := (decode 4096 (inflate 95 0x45ebbebedd3272030307a171a5da7f1d17aefafb74c9c80c0d318c15d6729304b23bbfdb4f71b1e03c6958a77bd14c71ddfeda7b8d633d73a58a569e6f589e306ef043006257cc8ac9759cea7786254a7acd0b1bfdb300cf3055833add79216001b6bc2ac011c9423eb704)).1
private def s246 : State := .scan 941182011 1836658944 103 3
private def z246 : Certificate := (decode 4096 (inflate 149 0x18ba47875306964367b1b8d2e93edd40a0f3dccec830c6d592410ae139480247f9dfed981e482342a3100c5cb155dcdc10c176cf07a60ac837040f305664b14de90ac20e6300a3742b0600c688bde741c0732b962aba0c1bc0e0ab00ff4e156f894c9bd21587718d31f38f4adff2c002599fcbe9e55055845407826359cad826359cb0060ccfd80675530c7b344041a11881ec24ad38036b0ac06fc301eb8c43030067ba4a0dab19)).1
private def s247 : State := .scan 941182011 1836658944 97 3
private def z247 : Certificate := (decode 4096 (inflate 136 0xc7bfa114eace3dc609383363182b2ae53170049ea9f5f7f118d1b9f59063263030247f9dfed986d5cea018127aa7d43d64006a2911b9f2c20e638e8c502ea90ac22c00634a2b7ce847875306964367b530058a2e3781c695c177bc46d948f0ea60d2c86cf5eb183cdec010a93d53ebefef4860af8b48637f27aa42a27343018351488dcc2bb9788eb9593c9003318560c01aacb7554156ed5)).1
private def s248 : State := .scan 941182011 1836658944 79 3
private def z248 : Certificate := (decode 4096 (inflate 153 0x314783c78307a95d9b51857ec1f244a9fd760c187832ac0904761d40d759168ff3b03061f2f065581208edd2b31a7b0ff1c18834b21b3da9802c4c683c423f0daa8c57bfe7b5462060db4f71b1eeefcbc14f8cc60d8bf5d80deb342b09ddd6a0f06247e9c1c820d769103265278dcfa34b207bde96038eeff6d3dc6c7bbb288c1719fcd9941f2fa79bd607b02e751ea9f5f7f26086088643e031a273a0e639c0603d016183cacf5ce960fb00)).1
private def s249 : State := .scan 941182011 1836658944 61 3
private def z249 : Certificate := (decode 4096 (inflate 188 0x1b0e3ef03df281947a906237035682e4d06184d90d520c70d5cb3930c2211f8686237305c33e7538f71834a3018d6ac8047f9d831eaba5ca1c636ac26085d63ca6810e83033798230a057b9d3687ee1e9c1c820d7601c6e7d64283fced83a0c53ab38f71824f1b984155c039341cc70d9ed4c01626341e211f7ac60b6ef773193ed5ce9ee5a1b619e5c03c88180c2814047a0ec15ec11fc7f5d8020e188fcf0c14001c740c3790d9108ff3b063d574b9438c114637fe08770fbb982fd9216bcc3cae06186027ec24ace7f68787e55334b4fb00)).1
private def s250 : State := .scan 43908186861 87241299840 181 2
private def z250 : Certificate := (decode 4096 (inflate 110 0xe836f06d80f01e5f80cf60ad469e5d4bca431079b21a9f0239a7ddd16066f305aa983347edd40a018d078847c0d139a17c4f29304820d7601c6e0ab227ceac4c683c423fc35784e4c0c9c03271ee303057b042c0c3e5e0a7c110106066f00d1b982c0012083062ea560018e0c18baa022c03954f6b68759b564918)).1
private def s251 : State := .scan 51028433379 101016241920 151 2
private def z251 : Certificate := (decode 4096 (inflate 109 0x111034de1d06066f3046140a023d07d233ffc5843ca621418a75671ee30696dff1cad0f74af7bceb4de9c1c820d76910326527fc6e962dfe9c1981a79bd6279870c7b2211c8dc2e34ab42c98c1e1d4c1a590d9ed4c0162634c63058006da7b8d8f775eb9d2b51e0d3dc6c780eaa82ac2c460c6b187b19f3c97ff04)).1
private def s252 : State := .scan 55775264391 110199536640 137 2
private def z252 : Certificate := (decode 4096 (inflate 86 0x737ac4f30e18f6442393bbe4695c97b300019a79bd6279870c7b2631856547155df5f6e993997c69561993553ebefe845181138c1649eee9ee03ade595bd669048942019bfdb300df342b7d7df139215830039bc398c1e9f300012bd12034504)).1
private def s253 : State := .scan 70015757427 137749420800 73 2
private def z253 : Certificate := (decode 4096 (inflate 102 0x7818bb4881932d2c7003d19ac2807c38d30c7f848361c31ec884701906184d90d52aafec0178dd2e01f7a4783c7907cbe9e6f580346e43055e87dbabc31e0b21f08a33f3a72bdc2a8c60d452018038dc2fa4079d00e6572c550e0ac301e7e2d138ca30072519d790283fc2b0071b5587acf04)).1
private def s254 : State := .scan 72389172933 142341068160 79 2
private def z254 : Certificate := (decode 4096 (inflate 108 0x8eea60d2c86cf6a600b131a0f108fc34311b984695837bd23c318aaefafb74cab469d5690f48ff3bfdb300cf2182ae43f8601ddb3dcc8a8f73a74bd9e23d76cf73183778215d072961d530590e2d9e085b6faefc5f918a06b50559e04012ccfc5a272430a05016133c0d610a93d9cc01818cfd80c7552b25104)).1
private def s255 : State := .scan 79509419451 156116010240 71 2
private def z255 : Certificate := (decode 4096 (inflate 105 0x7831c1a7b8d8f777e5e0cab018f308d2adeafd6db0e6f589e61c31ec8847019061bc8634af4bce9879ee67675f4f8c158a75f63a321060d4523c312fe410c97b07f7f820785c159dab70562ed3261eb208571bdc3299fcb9869b0431cb62194cfb3e6856000c28d881ecd10154952ae77fd1e96dab04)).1
private def s256 : State := .scan 1186707753 2295823680 73 3
private def z256 : Certificate := (decode 4096 (inflate 128 0xf78c0d08306a291e1d4c6e43056c5a73958bb67a630435cb47863067880dde982cb0353e7c5818f5821822fd8928de0ab0b10c22a061bc855800d4c6e06c00346d563d9a20ef263067880dde982bc5edd43a7a73d8030f60883065f62b4f8c958197d8ad3e3258303021d785600355015603e3256ce0c22a30034c4ac18acab0070861d24b6d5300c780f5419edab8c)).1
private def s257 : State := .scan 1186707753 2295823680 59 3
private def z257 : Certificate := (decode 4096 (inflate 123 0x5403d2a6ee603c787f2a9583c1ba3e5515184eedf6231800319ab2199fe763c182380c830c26c86a9557f600a064a1001a27f8acc97f3b5c12e9c7b8c1a5b7fc66b3903436e9141ec93fc790fbb997282b030fcb171b3caa58958334f37ac4f30e18916a9551a55ba64d23fceff6d3d60af6490454545e2e170a0e1d94cfb3e08583183307435bcc16f49)).1
private def s258 : State := .scan 34414524837 66655414176 73 3
private def z258 : Certificate := (decode 4096 (inflate 85 0x3b503d3b291e971bebb0607954fa930c187494183caa580f2acf56003a0dbcdf5dd1c1e552b95ee11797abc5f840c1867eac0c1867ecf33c0d614aa5cc58b298a8c250560c5e1612518d110713ded698018a120cf4b0634a0c037559e99f8c)).1
private def s259 : State := .power 40920957 76527456 29 1 3
private def z259 : Certificate := (decode 4096 (inflate 195 0x1eecafd6faecf2e097adb0278a8035ce836ac24cd2d07c18306f06630b3b800a79e2e14783c7ae15e3c255607bb75029e78f2c1e3db1bc07b342b033393643af7021e5ae0430c07a96f90571fc855ae3e5419e2fd849eaf63c6f3c18cf52d7987b63184761112f618354aa82abd9726304797f242c7980e874f4a0ae277762478f0a0c42973bb7d88c61e81c1574afcc438c114a0c42973bb7c59ab24821742f5f63777e5e0cab02411d875021c180c19f74ab643fcec0096796560ca73020e188fcf0c14001c747bfe2d1bf9a0f6ac9113291ba3ff0d0d5a3e16ab)).1
private def s260 : State := .scan 46936337679 93057386496 239 2
private def z260 : Certificate := (decode 4096 (inflate 96 0x669bd3839041aed22bac60c1d08a75671ee3069741098c79c01b9a64e7d57463cfba40383c7bbbf29b23f3a5692c53ab38f763208588653273ea875e20b20a64e7d418a173818069bc3a0c0c30d1208803054c0162633d60880a73020fff400c28b314183caa580f2af3704)).1
private def s261 : State := .scan 46936337679 93057386496 193 2
private def z261 : Certificate := (decode 4096 (inflate 114 0x23dddf97832ac090476dd1a5e83dee614303229d59c7b8c1a5b7fc6f91a6c0ff1ddba64e7d574b9438c1146f4fa34ac7bce80618834b21b3da9802c4c683c423f0d0c46e7d1a562de74608f4f30e18f6442380c830c26c86a970e34b46fe1211d08a75671ee306946031754fa34ac8474229d59c7b8c1a5180c5d53e8d31dab19)).1
private def s262 : State := .scan 52010536347 102852900864 139 2
private def z262 : Certificate := (decode 4096 (inflate 96 0x8b42222069bc3a0c0cde608c2814047a0ec1a27f8ac3b9486245a9834b21b3da9802c4c683c423f2a81c69cb69c1eda7b8d8f777e53647c6630645faee6a600c4af99d9d7d3e69042c41abbebed87a17640675bcac3c7c11014e8ac9627244006187080ce8561979895acf04)).1
private def s263 : State := .scan 54547635681 107750658048 137 2
private def z263 : Certificate := (decode 4096 (inflate 90 0x37fb69ee363dddf95e234ab02c99810aa47875306964367b5394460b64fe6e7b99d9d7d3e305d27bba7b80eb79656f59a41189519e483ebefe80c57b348221a3b086375a714f84c11061886d76a60c30baa7cac0c576a60cf25f6a71b81ab0000ccd2ce9304)).1
private def s264 : State := .power 1268549667 2448878592 43 1 2
private def z264 : Certificate := (decode 4096 (inflate 118 0x3395c0dde1c9ab71b0d9f0daac8ff4039177030c755469e0bf6eaf2211f86d5647fa01c8bb81863c0e34ae59eadc30f6041c311f9e18280038ec2225ec30187a20c947f8c61fb847bbbf2f065581208ec3a810e0c43a243dcec61507f5d803d7dba64e7d574b9060cf308d2ccbedd40a036be5958329cc0838623f25fe460aecbb5ffcbfb8)).1
private def s265 : State := .scan 59621834349 117546172416 109 2
private def z265 : Certificate := (decode 4096 (inflate 90 0x257ccecfa70720b74697e9fc24777fb69ee363ddd94460b8cfb860b21f08a45b5d055987fa600b0f07add7ce96c1f7091fe77fb661b573a803049ea9f5036b20860306a2900c0795608808967a9f242c41b14c0d8960c1f106688b14a30d34c018a1ab25104)).1
private def s266 : State := .scan 74844430353 146932715520 71 2
private def z266 : Certificate := (decode 4096 (inflate 102 0x740ac4f30e18f6442380c830c26c86ffc60aeabf4200c1b69ee363dddf94daef182ba2e5263b6523c3a9834b21ac798415689fc30f22961e0d32966fce9a2f60fec60b2003af410bcdf5d8f3c5f9cd748dfd3e7dc862bd8217fcd06ec4974134406533ecf9a1800732bc30c061e559edab04)).1
private def s267 : State := .scan 1268549667 2448878592 73 3
private def z267 : Certificate := (decode 4096 (inflate 110 0x1f9147c3b299f8b44e085df30f5c28c1877cdf0434cb4f2e7464739ede983724d71065f582bd8ca0c197d67c08c1179159cb0306063d0607cb005d4ad7540d583d4f0f1e30f60562556059d9986cf9751e37215600e5c1e85e1d835a8a8c2505606bac7b6d2b670194b98960c0c67a96ebc801818780f780b01eb6d)).1
private def s268 : State := .scan 1268549667 2448878592 67 3
private def z268 : Certificate := (decode 4096 (inflate 125 0x14f41b83d69c53f3a5e47fb61060d4523c3a98dc860ad8b48f06146306a291c782aef0278eff06630466dadc70eca67d9f044aca5e717b444aaac782ac29785637fd070eca75e3256060c21a3147c08ac0ca3c6e16c086e4d603d9a23c3d2f6f0622961e080503a182bfa4d1418518c1a818d3608f5afb1d0e83065f583772c470011fbac3c3caa6f4856ed5)).1
private def s269 : State := .scan 1268549667 2448878592 53 3
private def z269 : Certificate := (decode 4096 (inflate 190 0xc3c1ba3c79312b9bd76781841a0c315ec65103fdf0620c0cde608c2814047a0fa4ae8c1811f8ee0f65ba608ff09e5958329cc0838623f3c30500071d8444a5fba561def48f078f0c063c1643e1146f4860aad43bde9738da550f50561cca0f59603d719043b4a5e363b8de15678964367b53005898d078847e1b5591fe806038dc2f74ab603fcec3f2a962a01e0cd695818ecfa70720835da440c8444ffc795faec78638eeff6d3dc6c7bbb288c1719eee8b7e77fb69eb057b9d2ba8ebec743a783168896d386ac57b761ec09298e9259754158f49)).1
private def s270 : State := .scan 1268549667 2448878592 41 3
private def z270 : Certificate := (decode 4096 (inflate 122 0xf15c3dd65d92661b3ee20cc1d4c01626341e211f86d5647fa0180e37ba5608e4c6063ec4aea7773bf9579a85b95e0f6eaf5c76a187cbc195604823b0ea0438310e890018c00b3ff8bac794bc3b74c9cfaae9728718229418856ffc571dd7e2ec38474229d59c7b8c1a5180c5d5308d2dcbedd5e7bfa114eace3dc609383363182b2aebecfe4286d728)).1
private def s271 : State := .scan 39325039677 75991763808 67 3
private def z271 : Certificate := (decode 4096 (inflate 95 0x1ed8e8600508d72d843067eb2c0d4c1f002b030c28780ac18287552b3626361bfe5b10d49867eac18ddcac006f2b1dfd301c3a50574bdc290c3af18256619faac0d56618f6ee58064365661ad2b59f8e318328456060c68883899857ba1583021cde56cfd600d779553d75)).1
private def s272 : State := .power 40920957 76527456 31 1 3
private def z272 : Certificate := (decode 4096 (inflate 157 0x1e1e3dd180c1ba19e0c36ac24f52d0f41c66de0c6c965579d9e0de1e838c5ff810db6dbebb856457b242b0c9fb0231b02e2de03bad7f8ea11a9bf70904d6732a81ae15f3a0c438c114a0c4297318215df3519e18280038ec222522d54860ab267cea11e0cab02411d875038705628fdba8140442380c830c26c86a95563e0694460ee1fe6c3a0c0cde608c2814047a0f36a6c60d61fb801a6f0e83033798230a05011e0c4c6305b43d7e510431cb5f4ab)).1
private def s273 : State := .scan 65105242587 127953906432 67 2
private def z273 : Certificate := (decode 4096 (inflate 91 0xc22522064cb4b1c00f466b0af55b287ba5ab3ef4bc0c063dfd08a75671ee31f2230745faeef371995cb155d060de07055807dbabc9667f2fa701b5613047eca58112da552152ab236e75d8c164255d2c1c7a0faa90ac3e3251bd80071d0c64d58603d9eebd04)).1
private def s274 : State := .scan 71161544223 139586079744 61 2
private def z274 : Certificate := (decode 4096 (inflate 121 0x363002c4c683c423f0daac8ff4039177030c092cf182bdea1758f29306d7cb2b0653981070c47e7860a04aa071a55b5756e031fd7dfd08a7540f018d2f53edd5e4330590f84519f9d2c23ddd6aeff040f0b82af7021e18302b1760355a0abac0dc419e20377a60af17b7578f14373e2c0c7ac110c0cf107a7cac0044a946f8ca0019132b0625104)).1
private def s275 : State := .scan 1514075409 2908043328 67 3
private def z275 : Certificate := (decode 4096 (inflate 89 0x11da799e02c759b0d9f710651e37215594ef4e49331d0e9e7845e45ff44ca5ed9cae061860f8c99d1e0f1e6f6b4ab0f078f0c395305dba1580dd6d570f33caa58379b25ac14f0f078f1430de06cfc89581e67552c0ce8f078f0c36d2cba9595033aa99f00)).1
private def s276 : State := .scan 1514075409 2908043328 59 3
private def z276 : Certificate := (decode 4096 (inflate 157 0xf0f035d8af6ea7c973a89b665260a11ea5b675e452c3c1a652cdf9d345ee11df304540d9a82afb0278679e0c194cfb3e085af31e0615c3c5a3531b9f2ac677a4783c7ae1460c29f022c5c419422b0306344419e960deffa0db0375c606df565ed5c335a561edbc18ec497413432cb6b87bb444aaac15ec110be84f68e1d9400a35d53e56b3dba8f1e0f2fc3060439bd3e5ad5f395c0c5a0df192b0f078f787b0dab0930b9d19565606284bd755803e55)).1
private def s277 : State := .scan 1514075409 2908043328 43 3
private def z277 : Certificate := (decode 4096 (inflate 120 0x3dd9462e14783c7ae15ebaa42ab1be19e4fd2abaddd160c3c3131030a19ec57f6cf9727d6cb8d8d3bb7fc66b3903436e9148341a4601a27f8b6e7afbd4ac2f5d80f123147819ec5777459b2ea90ac5c74ad3cdeb13cc3862446143c0634e6b4c1ae58aaefac6f2182abd0f7a5e062d112da41a8705756adc6c367c21801833c0d87de9f2ac3f00)).1
private def s278 : State := .power 40920957 76527456 37 1 3
private def z278 : Certificate := (decode 4096 (inflate 107 0x6c710604ae1b2b30d6956b37bc4800c689958303755ebb0e7a6f485676578f2c1e3db1ec4acef5d9e2b90aa0c53ab38f71834b6ff8cd67206037f3fca03faeef218d4523c3a9834b21ac79859013ab71862e58aaefaf4102821711fbe8700e6572c550e0b1fcfc5bf9e701818333f55cde5fb282bb730ab)).1
private def s279 : State := .scan 1677759237 3214153152 53 3
private def z279 : Certificate := (decode 4096 (inflate 100 0x6b80de75968c257422fedc072230d34f52d883db626601c6da52601c6d56337bc480c069415d8f703795a54aca09e2a03cbeb3e487296860de5663bb998674f0f078f787b0f905723bb9829e1e0f1ee86b399d3d0b8b53cac630f672b90b56065de5697ab007fd1ed1130c15ef007b09)).1
private def s280 : State := .scan 68788128717 131856806688 59 3
private def z280 : Certificate := (decode 4096 (inflate 95 0x4701f004aca4194861d78ae67b87cc7b0254ca748c6b3a2653079cde1560ca7565607bbe2b00d0d9598742bdabfeb4458dbf722231b69598eee9eb0257a2f3c88c36d405596f0b558034b1cba982252230ddcc110ad961ed2aaecd90d67300dd57e30037958f52b03cb75e)).1
private def s281 : State := .scan 1759601151 3367208064 59 3
private def z281 : Certificate := (decode 4096 (inflate 119 0xc18dac3b4b60dac314b6df36b6a01bcac9896186cfa80331637982b19f84bcd4079451bcf9f1260c509a35f0c3cd8e874f3c18d75305a83c7baf19eda808f81a62b194d025ec03795a54b033a78783cbf0c187c82b91ddd16fc33236b1e583c7ae1bb982d41e98a7a02ac83d08cd4f2c3ce86b033af4b749405090eb7552cc1ffd0db6dab5b)).1
private def s282 : State := .scan 75662849493 144866474208 47 3
private def z282 : Certificate := (decode 4096 (inflate 93 0x1479e0feefe986322f594d2187492b85ddd1f92d5982bd2db5648581803290c3af16f6e03034cf1e5613bba3f071831b927496c96a76733c2d8110888c6da5fdc51e771cb39588f70fddf27b40952b0675e2c608c36d2b4d726b089a7b2d3797b0db6d52c0f78167)).1
private def s283 : State := .scan 1923284979 3673317888 59 3
private def z283 : Certificate := (decode 4096 (inflate 105 0x192d61598f70a0c43445adc496acab01c6d57d72cd69611f034c5635fb507b470ed89d25a197787b395cfe16061423353cb0f3a1ac0cebd2cd69610a61cbd573bab2b07b4d3033cf0f363a1eda560644cb76594182848f1eba956067b4c506068dab5c743606c03cf52cba9580f2b3d5187a5bab5df00)).1
private def s284 : State := .scan 40920957 76527456 53 4
private def z284 : Certificate := (decode 4096 (inflate 77 0x38547e9f092c6e23a18ad98503c097aac00c6fc30c1e56941806fc0941601923fc2b01f8ea0e6960c0d866d30c14f7d8aa560644cb28c3d2df2c061ea6dab442b00063c0f18f4b006ab33caa60679e9674358ba96f44)).1
private def s285 : State := .scan 40920957 76527456 43 4
private def z285 : Certificate := (decode 4096 (inflate 152 0x1fab00c3c31c7c3caa6d49819bd752ac16f7de079bdff2b5e58776cf7322a06d741589699dcb33f978883e13043dcb5e29e78302b107d5415e52619b3ea00cc58c57b345cd7d8e874f03284867bc158e979fac0061883ce6f0b1ab862e92bc61620c18d127a16ac0642bf77c5a55e0c60a05b959dcd11806eabcd958600c899622663a1ab007fd7a99d6f0b5600e4461a215ccf70d25e18926306f2370b9eb02b2b067c08cc1f552b0fa55)).1
private def s286 : State := .scan 40920957 76527456 23 4
private def z286 : Certificate := (decode 4096 (inflate 199 0x3ef2f743ac1863c07c01ab29303c1bc186183e125ddb8180ebc18a7b2c1e89981bcad754f956a76ea35ce8060065de3c03a3c0e8c7ac11b07f5d878792c03af338c7418628f52b73c17edd40f440c3d8497dcf29605ca1c636ac64ac59a8805fd0182bf9fade7f40579735fb3dc0fe01879e2e15e1e0c0c060319ea7996863600c7b3d6688b7748312f37fcb4181e553ea4c60a430ebc85948337b3f93bd4b03755835df04401bc0607552fb0218a4306b4b0c081a1b2b30e857b57838c182bd2db5632562fc056e808a9e0de0307955eb29b118e36ab06bbe68660faa95b31)).1
private def s287 : State := .scan 13053785283 25445379120 79 3
private def z287 : Certificate := (decode 4096 (inflate 84 0x3a0c1e3d70a31e01e0c3dd06de7af38060f06b8518300f06066fabdf5dd5059b3be14de6a5a400186056ce17b9dff47a5be41583e099318c19838f4a9583037df15818b150d641fc74198f015830db7b25645006069421b3656003d57b24)).1
private def s288 : State := .scan 13954046337 27141737728 97 3
private def z288 : Certificate := (decode 4096 (inflate 83 0xe64c147c08ff2d18518c6d584959efcde7ec9ad269bc23f8808331e02b061b6dbd21586158d672f37d770ac93031856004b03d016183cdf7c5641f0ade90b030bb25660e86b061b6f64ac8800c0d28430f612600033caa86cdf9dab09)).1
private def s289 : State := .scan 13954046337 27141737728 73 3
private def z289 : Certificate := (decode 4096 (inflate 114 0x2e2c3679e0de3c003057a5731ca581230f405f16900a367ec07b3de030560b8d86cf3c1850cf530dec0606d6262a20031c74316750546de18a1aac0143580f57aeae90183c0d7689e74c33d2bd8ef7d3c1eb65661ca6714ad11850280a1ab0072f61b56686092d595cc77bd16c3a2365ec1945833034486060f4b6d58c9583f09)).1
private def s290 : State := .scan 16654829499 32230813552 79 3
private def z290 : Certificate := (decode 4096 (inflate 105 0x1e20377a42ab2dceafb46c470dd5268445fb125ab4170ec0ac44e3256065f62a061bcf9616218456f8c086e4d600ff2180600ca5e158dff2c4e724c0f21822f9263c8560c6000c19f002b03e32800652e1a3790ac22a300306742b0634a9594e60d6a2a309530c7a9ecb0051aea58319ea5606bbcab6d)).1
private def s291 : State := .scan 16654829499 32230813552 61 3
private def z291 : Certificate := (decode 4096 (inflate 149 0x1e3c5943e5993418cf9658c983116064c4b08f774824a33af15987296047a0faa81ab80f3a61cca2d1b81ab5df8eaa01a37036180e3a1898958028d9fb006ead77c2608581e180de73bde6654c2b4e7d9f093e5efc406ef580f73aac41f553e7b49bbfe435cb62194cfb7a60b0f101a27243000e65786180c03442c01a51448220c0799952ad632630303c40689c911b2961833c40689c90ae57e6c380708c7c48f6d582230fb00)).1
private def s292 : State := .scan 18455351607 35623530768 67 3
private def z292 : Certificate := (decode 4096 (inflate 130 0x600b0981828d7540d5c879d5620faa90aac773aec497412431cb431088bf600c3d8220c197d8ad3e3256065f62b4f8c960c6000c19e02ab01b564858304739f16063d66859f34222fd8928de0aae17e100117b4448f5609980355038a8c00d312b06180f52df20b1379762c6f305633f08008bb0c0f0b5852e62830c1867eac18db7ce008bb0c1f0943032854d2c0c07b8c)).1
private def s293 : State := .scan 18455351607 35623530768 47 3
private def z293 : Certificate := (decode 4096 (inflate 125 0xf0c48c0c2e15e470010767c00f57b83423116e5806031565580dab6d82306d6e171b0c186f2e0bddd3d8a81b26ab44c98c0c0ef99e7cad37f4c19e20377a7cab35bde97380c71d60c15ecffa43c18478315b2c33ee17218db4aca3949824799d7322d20c0180225b4e1b6a4d1ce7c5a37306549a39cf8b46e60ac8a6523a18d8958012c0f405861e554156331)).1
private def s294 : State := .scan 19355612661 37319889376 61 3
private def z294 : Certificate := (decode 4096 (inflate 104 0x64218d31665446161304540c3790aad2326aa6098dff3fcb6201861c3b299f6f5920d688952bc94b079be08589dcb33f1689c90ac77775000112da70d758183832970d1bc8561151801833a15831b5cb0606ef9ec147c10fd2d88061870e98958311c0f406f0ab9c0022f43560c0de56989583167)).1
private def s295 : State := .scan 21156134769 40712606592 61 3
private def z295 : Certificate := (decode 4096 (inflate 111 0x42a479900a35d53e559064c60ef981828d754c1561b9d52fbe6782ab45f840652f0b41e1aade73a607d03067b04cc01a22c4701f002c18c7b24304b0197da3620f505586066f2ea3830c6d5922665218975f582bd921581803864bd61bd752b227772c1820f39b4790c0309cb0c0f21b11bcad6e604ee39312b7f47ba2)).1
private def s296 : State := .scan 450130527 848179304 59 4
private def z296 : Certificate := (decode 4096 (inflate 83 0x1a670e060c3c85713bba3f079cb0c0f2155a8e7510888c6dbe701c6f2c3d84a0181fbbe4f5815958bb67eac1846d9e5530bb6b4c083e9364acee186da588db1d6f0158032acaca7d08c0f6f187a02c0a7961eeaa583dd55b0079bcb749)).1
private def s297 : State := .scan 450130527 848179304 37 4
private def z297 : Certificate := (decode 4096 (inflate 152 0x3d33cf00f061ed82ef0f46e42ab75e6036c3870f0606f00af3fe71968c0c36318a7806c30f3c0f7cacdc11936b701e0c61e3c0c0f8a79d6a954fcb4c18cf01665a43146c40f604e0a8e0e3d0730af63286a9060635a5600c3031ad2c01aeb1edb608bb7739e62597783dd4dece1de7eac78b80070c97aacb32684183511cff9f2f73b9667e2d1392158eeeea000225b4e1aeb03070652e1a3790ac22a300306742b0634aa06b3941818f5e)).1
private def s298 : State := .scan 450130527 848179304 23 4
private def z298 : Certificate := (decode 4096 (inflate 156 0x3af5c6c33c3cd828747a42a2375e9e2f70a7831f2c3b9d03cb6d58226ddcc75ea79e7ca0c03c181b601bc7b197aca58c7807830f6c177c64b3e601b3cf0631e01d0dc26ac64ae67e68f031500619d00f0e3079ef6409bdccafa81ab43e763cbad0edd5e5f8f7cacd98af61e01b3cf0631e01d0c3d703de60ac67b75181ece57036cf00b851e7803ab58f98c8c10bbb80f0f0606170af23800379a6f7063181b225c47dc0ceb780c15677561bb98f49)).1
private def s299 : State := .power 3720087 6377288 11 1 4
private def z299 : Certificate := (decode 4096 (inflate 147 0x3cf6de5eb757bcb0db3c0c3c33c2de398a85e5e29e85ae2e63de583f4483060667eb17033cabe7c8a05d4c75ec64f6bb3db1d5e6f6eabdaaee763dd78314f00d861e181ed8e80379580351187c692572dca4c603aeb7831146f4858b691e00c7ae147d2b627c5faec18074019d7831718053d3e55800063d70a3c303d81158028f83306b4b031b181f002b06036d6944618be84f061e15c0dec9d126ae07e02ddbd354d6bb)).1
private def s300 : State := .scan 60016163571 118923666624 193 2
private def z300 : Certificate := (decode 4096 (inflate 94 0x34de9c1c820d769146e071a58b7fa708e8453ab38f71834ba081460b26fb87afb74c9cfaae9160677a071a55ad64d1d96796560ca73020e188fc9793184341a7b8d8f777e53647c0230860600e79870c7b2211c7ae77cf3c9053060c6ef5801803004446f03560f60504)).1
private def s301 : State := .scan 64948998933 128566126080 151 2
private def z301 : Certificate := (decode 4096 (inflate 95 0xe1b3da9802c4c683c423f0daa8c6ef183607ddd364669bd3839041aed220653e491836afd77068a4540737ac4f30e18f644239678c15830039bd6279870c48afa619fc695800f5f6e9939d7590011c8576e999ab241a2916844440c0f2ac1224008b42223ae560187b9d)).1
private def s302 : State := .scan 822139227 1607076576 109 3
private def z302 : Certificate := (decode 4096 (inflate 108 0x1802a9f5f7f4228c175469e569838c2259ee64564b13ce9eaf60140a0e0d8aaed4c1861d0f4b258aaed4ff1649c6780d477acd0ad0731ce226615e42e0ab0604940776cf0180f01e901b05900f4f959928a31bf858830c69baa90ac2c4603047c198c406a954ac031e95b5a5601a6f2f61b6e9281779557b24)).1
private def s303 : State := .scan 822139227 1607076576 83 3
private def z303 : Certificate := (decode 4096 (inflate 94 0xe8f018f28bd59c7b8c1a5b7fc61a3781c695ac3931800737ac4f30e18f6442380c830de431a57a5def120045ebbebedd32720f80460b4cfb844b3dccec830c6d592410b44f775772fa79bd6279271bc6a7b80eb4e29f028244a65683006345e76db573a560c30cfb09)).1
private def s304 : State := .scan 822139227 1607076576 61 3
private def z304 : Certificate := (decode 4096 (inflate 152 0x33c5c7a81ba19e03c07835c2831f096a33c18a0507ee303057b24491fd760cf55d18f3e5813e74308e8c3e5365ecd0b0606041c311fd8960c14c6363cc0c033add55ba6a5a478f15e0c03c181ba023f0718302411de1aad38ff3b0018d078847e1b5518db6085c53ca461f2f0655812000a35d53e82bb87fd383300ef3fb22ae74de3db0cf06001c7611bc9540da8bfe983001626341e211f86d54628f9a411787f5d8053f3e55bcef55e)).1
private def s305 : State := .scan 43186489983 85710750720 263 2
private def z305 : Certificate := (decode 4096 (inflate 98 0x28314eace3dc60d28c3351a56062194c9cfaae9720c19e34ab8e81a6f0e830337982d54c2c80c01f77e5e0cab7a7d64007b2211c0641860c14f40e0ab08e8c3e5e086e6ba5108303378068dcc15600838623f2589cd0c14c6341c62ea81ab03135cd2ae4b1bcb00503442b032eb04)).1
private def s306 : State := .scan 43186489983 85710750720 181 2
private def z306 : Certificate := (decode 4096 (inflate 123 0xc0030f8cd46f3e55a49fe76065bfe3351bc1590bfe9c1e6c86a95563f28821cd3f70a56f3046140a023c18bac10f89fb8062d0609041aed22064c9bd3082ad51ef7a2d2fe5e0cab02400146baa34b247bde8a18f6442380c830c26c86a91ea34ae61c98c74c9cfaae97287182ad1a5790e4c0c8361c31ec884701906184d90c06cdc60ac81a89f60104)).1
private def s307 : State := .scan 54212827851 107138438400 149 2
private def z307 : Certificate := (decode 4096 (inflate 87 0x334f37ac4f30e18f6440636d8c159e76b40a3210c6eb796560ca730e93182c33ee180eb796560cebc60ae5394863155df5f6e70d58c183e3f5f7f40628f92410b114d3cdeb03d9a15bebefef4c2d060db300cf30604de1cc6b39623b56560de9b04)).1
private def s308 : State := .scan 56050550829 110709719680 151 2
private def z308 : Certificate := (decode 4096 (inflate 83 0xf3dccecebcf51a655a7f3bfdb4f71ac61ecd2085827bba7b80eb795872a81f4ad948f0ea60c3781c15610aa4786254a9473aa50cf84519e558216210c6eb75f9d4ef0c4a27192b7d61b1fd896061e130ddcb003004af1858004bd9f04)).1
private def s309 : State := .scan 56050550829 110709719680 103 2
private def z309 : Certificate := (decode 4096 (inflate 111 0x1e061108fc36ab23fd00e45dcbac610c7f5d8f3d9108e0320c309b21aa555fd80281220cd6b74ca1ff4c01efe8453ab38f71824e0cd8c60acab94f875306964367b53005898d0718baa071a5d17dba8187f875306964367b53005898d678c1fef7086375bcb2b065398107b3c61b95101e7b99d9d7d3e305d27bb9bf24)).1
private def s310 : State := .scan 61563719763 121423563520 127 2
private def z310 : Certificate := (decode 4096 (inflate 99 0x41b155df5f6c3d3082ae13f8ed4523c3a9834b21ade984155ac79d1824f54fafbe0fe4821aaf70a93d53ebefef40e0aae23ceaed9ee63051ba182b024f54fac363f31e751ea9f50344e0860886438af59a20301d78c9633c1e81ab01908630f6128031830c75e3006284833d2cdab04)).1
private def s311 : State := .scan 67076888697 132137407360 101 2
private def z311 : Certificate := (decode 4096 (inflate 100 0x3c18febefe8453ab3807c26305d67fb4070cf84522d088881a6f0ecdc60d77bee643e1148b422232a81d909326304cae58aaed4c186fce9e2f71d8418351480600e370be90321060d4520180f8073b3f97d39eac800b96298f306049ea80cf21821d15030dec138036695925ada3cab04)).1
private def s312 : State := .scan 72590057631 142851251200 89 2
private def z312 : Certificate := (decode 4096 (inflate 101 0x7401836d3dc6c7bbbf29b5de305745ca5e060c87c22916844440c0f8c15d275f93d53ebefe80c57b348216d1fed83e5f4f37ac01a372182b32d3b4aa7d7df13ceac2a2309c6d2a90a95416419fcbef5d50560483051e89c90b1083047c186f8c962786780aac06060ccfd57523d2ce9304)).1
private def s313 : State := .scan 918861489 1785640640 97 3
private def z313 : Certificate := (decode 4096 (inflate 80 0xec60b212a82b9a4c60ca67f2f5b821f65b10ca67d9f342b06001150364d60186056cb0187a960f4b790ab2e95883eaa60ac184e031c7580618f96079bef8ac83f7cdf342c180060618cfd5831d0ab22003034a10eadad2c18167)).1
private def s314 : State := .scan 918861489 1785640640 83 3
private def z314 : Certificate := (decode 4096 (inflate 110 0x3c3c1e41f2fa79bd600d1b90c157a1fc342a4f54fafbfbd2182be2d23061ccae58aae8306f0382ac03fd3004b33f1689c90c114b0981828d754855603cfb3e04600c45819672c4f2b658603d685042c3c0628c841835148f0c4af9055781ef48c186533f9788caa0ab5c08600146c40f633120050654ac1ecd10f49)).1
private def s315 : State := .scan 918861489 1785640640 71 3
private def z315 : Certificate := (decode 4096 (inflate 190 0x1e1e97b7aa601e8cd614039541592bfc30f019b5f2cac194e6041c311f9e1828003e1c69bb693db0e1548f0ea60d2c86cf6a72f8d2c53fd300062e58aaefaf419d785462018b962aba0cc9c156018aee5e23ae564f2400cc6158317582185ceaa58b80c2814047a0fa4ae8c1811f8e806b51a682ff0c30f97832ac0904761d40870621d120031b37fe3b87ddcc741db2560ca73020e188fcf0c14001c761112916aa17ba77da43dccecfa7072083062eb182e8bddcd7ad2ac3c788f4f30e18f6442380c830c26c86a9528c6d5ff1b57ebb07b54b328)).1
private def s316 : State := .scan 918861489 1785640640 61 3
private def z316 : Certificate := (decode 4096 (inflate 155 0x53c3c1e182973bb7d88c603af411fa7f5d8f22522064cb4b1c00f466a0c31d7a309e3faed7f002bb1f9b65553c1fadbb2c74018c5f9fd761e830c26c86a9557f600a064a103d8cc60ca9fe6e1c31ec884701906184d90d52aafec01409177a43ba5f03ef48141db2560ca73020e188fcf0c14001c7611bc956e972df6eaf0313dc6c7bbbf2f0655812000a35d5ba5937f0de1d4c1a590d9ed4c01626341e20de90c697c5fe9805f53e5e55cfa55)).1
private def s317 : State := .scan 918861489 1785640640 47 3
private def z317 : Certificate := (decode 4096 (inflate 122 0x2fe781e18eca3c0ebea42ab00c98f6daf30c0f0799fb524cf079b1a1b7418a05d53e5b9bf303c0c5da440c996963801e8c34675e8c15c33511860f1b1eeefcbc195604823b0ea1ee95c779d1823d3cc3863d9108e0320c309b21aa4183d6e968dfc76da7b8d8f777e5e086e8233182d2bddd62daf96560ca73020e188fc97f9182bb2e523f82327d149)).1
private def s318 : State := .power 48361131 89282032 19 1 3
private def z318 : Certificate := (decode 4096 (inflate 196 0x78f5de5647aec7bcb019e0c00c186312b5f6306ed067479ef90719683078f1433c1801971b56327a968c5c0c367860de0c00a7a55035f55c1e060f1e1867830031e2ea9f2b00c1e0c30cf060060c5d53e9b38c1ae14068212581833cc281ad2c50c0c07c017bce47aec78f03c1bc187b9031d0678ae03c02e15e3c03c0c0f3cd834d8c2a9fced71b781f5001b01e0de0c3dd06c147819e3630f0006ead45c98c3d1941c0beee8b6457c7f5d802ed2a55ab1fe760180e4a30c61c53eeeaef829f092b41a0f8c403018f01560051e55f3b551e7add2b54f7a6a9581ebb)).1
private def s319 : State := .scan 41155322481 81425213184 167 2
private def z319 : Certificate := (decode 4096 (inflate 91 0x733b3e9c1c820c18bac60d8bf5d80fe1148b42222069bc3a0c0c895ba34ab22c9a29a79bd6279870c488c2878d2ae11e1d4c1a590d9ed4f87d218733b3afa7e74c000daf9657288218211d9061be6856ca795872a81ab0c2814045a54ab0045a54ac030f61304)).1
private def s320 : State := .scan 41155322481 81425213184 131 2
private def z320 : Certificate := (decode 4096 (inflate 105 0x11d187cbc195604823b0ea0438310e890018c0781ee9ac3fc24367b53005898d078847e1b5591fe80722060c0cf21dd2ac20ff3b003a114eace3dc60d2dbfe30dcd6e98f698576e9939f55d2e50e304518d91ff35aa308ecfa70720835da440ce1c697e5fc77afb74c9cfaae9160677a431a55a575775)).1
private def s321 : State := .scan 45604546533 89996288256 83 2
private def z321 : Certificate := (decode 4096 (inflate 95 0xd8e81401824106bb4881932d2c7003d19ac2bd52537cd3fc5f63d7dbc78ecfa70720835da440c9937b74ab16c98c152867c22916844440c00959867f1a5ca7fa706e0f5bcac389c92085771ca43107cbe9e6f581ec0b9d47aa7d7dfc982183512c01d24b0617533e6904)).1
private def s322 : State := .scan 47829158559 94281825792 109 2
private def z322 : Certificate := (decode 4096 (inflate 82 0x210c6eb796560ca730031938d33ad39ee6767d3918c15da72901e0b21f08a45b5d6428c9a1527aa7d7dfde90c15f1690600eed9ee6306ef042c4f3820140baba506e0f5e6858fcc50df344065e227ab04e295bdd0ab0074a30db57b04)).1
private def s323 : State := .power 1112306013 2142768768 47 1 2
private def z323 : Certificate := (decode 4096 (inflate 114 0x1e0d71b3c0c1e3c30cf2ea90ab5be767818c3cac58bfcec78f065581208ec3a810e0c43a2400630022110a0cf1bd3edd2ac18ff3b6521b3da9802c4c683c423f0daac8ff403b76e9c03fc30f01912cf733b20c31b56690442546fdf1c1643e0315ee75c151184e369540650a091200584cf039ee225eab9bcbd8f778215cdebb)).1
private def s324 : State := .scan 1112306013 2142768768 67 3
private def z324 : Certificate := (decode 4096 (inflate 114 0x6780db73cc0c98a79e0c0ac5d80d5682b6a4d5c3dda225b47ac10c32d79b3ea00cc58c57b345cdadc36378a180178558f5c28c184a962863d8f632587846dd9ab73c05983c7a9587ae1b1bdd0c008f8c5d53e5ed5f395c3c5a3553e58b86c631a2165df1b58db4ac0f2cb8d86cfb88303d600f078f6d54f40558f1701beb74d)).1
private def s325 : State := .scan 1112306013 2142768768 59 3
private def z325 : Certificate := (decode 4096 (inflate 153 0x1e1e0dd1e3c0c42286b176baac0188bc522d088881a6f0e83033798230a0500dedd30ed3948eeff6d3dc6c780f1a5629ef48c841835148f0ea6372182ae83f84eff04036d82276bec740a7ab818ec0187b044f3c2c43060db4b060e1aac30f141c1b155df5c422a1837cd2085731d7dbd2ccfe5f4f37b75900326786533f97decfec89bbd2f061df33cc156abb330d9f500662c6f3e55f691830868c51f192dc7e6e3d84a03f0b79f2ac3e55)).1
private def s326 : State := .scan 1112306013 2142768768 37 3
private def z326 : Certificate := (decode 4096 (inflate 159 0x1e0c60d70a06b4ac17b751e3db1dd229060644e68587bca407ee30696dff19ace40d0dba453f1ba7c8fdbaa7ba9da5b7e060f1e28679b56125bdc0783ed5321f9daef0f41de0c60db0c3d215783f0cf0318020f0731d4a4b5b822407fbe8718229418852e776fb118c01078398ea43dff344febb0f078313dc6c7bbbf2f0655812000a35d5ba75da4f1ebedd3273eaba45819de90c695a57cc0f9fb022b81ddcc7701ed8e8678b9d060f1e1857aea9f2b18f5e)).1
private def s327 : State := .scan 25583038299 49372963696 67 3
private def z327 : Certificate := (decode 4096 (inflate 127 0x586b65611ca64125c9aac432688650028d7540d7d8199803531b90ad3031d8e4de11139220c197d8aeba2a30868c51f1989002256e5851e54b01ecd100c39945af8ae77e120d088bc8bf85831c1b22597540d593ba5e15bd3e586069d17c9300df343b4b4072ea3df1614ba7c25070ee3ab22128301e95aea81ab29403864bd61bd752b2b65600472509e552c07b8c)).1
private def s328 : State := .scan 25583038299 49372963696 47 3
private def z328 : Certificate := (decode 4096 (inflate 127 0x5c2bc0cb8186cf0c1bc78006f392d201e030e5260899583caa82ab81f84078783762b0e89e1510c002254ac6171bebb01803531b81adb0230b10c22b4f8115800308adb95983a1ac22663a4c110e9e78180c71d0c64d5641937600c3d8cbb6530eca0051aeab02ae74630662c6f2155b2e7517c9303c8860662c6f215851c18636ac24c003034a10ead754156331)).1
private def s329 : State := .power 48361131 89282032 23 1 3
private def z329 : Certificate := (decode 4096 (inflate 158 0x6de78b9e885d3dadd7879700f1e06f07c08b7e61e0c1e6c60db3c02e7419edab2454fa118f170d8c6e9e01b3c0cf07ac11636b7d6595e763c1be98f06f0601f523c18181ca1ec0b9ca17f3b5c0c6079e0de03603ce2ef7407280cf1b180cf66a7f9d8000c034a0ac25a8dbd80c780aad84ff3b01a1a18b3a04febb00418c140019eac0ec7f9d8193801e0b553e56b4e4d10306946f3e558050283cab7a7d364044a5eab9c4bd8142a6ff969513e9552ebb)).1
private def s330 : State := .scan 43476656769 85710750720 109 2
private def z330 : Certificate := (decode 4096 (inflate 93 0x3c31fd7dfd08a756700f84c60df7bcf733b3e907c023063bd8020dc1eb4e29f9d2f23ee161e0f58029e90c15621fc7062e58aaed4c18617540ec8a193420c1a8a478625fc82182ed9e0351e51042c41f2fa701b56086087603af24f3db2903d8cf9f3d75304565104)).1
private def s331 : State := .scan 51891493563 101781516480 61 2
private def z331 : Certificate := (decode 4096 (inflate 101 0x68e002c4c683c423f0daac8ff4039177030c092cf2c5598d4695a63933c36d3dc6c7bbbf2f043741198c1695fbece18f0590f84519f9d2bb0ebf46306a291e130dde085c07bb98e875e0c3be6060a35d505572bf0c7bb444b69c355b2f303c0c7600c3d921639edeb00003156560f68504)).1
private def s332 : State := .power 1402472799 2678460960 41 1 2
private def z332 : Certificate := (decode 4096 (inflate 113 0x6f030f5c2f50ff4e1cc6cdaf6523086e4d7d81843021db279498600ca5d3e12589c80edcc683cbd601e5537a0ab63eb65c6c74618321f08a45a111103001bd1a55aa64d14b0f07ad7ce921ef48ceff0737042d37d7606bf73e2c0c7acd0b3e6033dc2eee6600cf4bbab980cebc7ba18011fba95b460607954acf59a15c9ebb)).1
private def s333 : State := .scan 60306330357 117852282240 47 2
private def z333 : Certificate := (decode 4096 (inflate 111 0x3c28192844e2710830442c263004820c3140baa611a55ad9fe76bc8c32fa79bd6279271bcc2c871934560f97d3cdeb03dce97c1fcd6c562ed9e0f42e0af6933efcc30633d52b5f6f1e3b125d04d0bde603543b480184540c37982deae01e019ddcc60f68cf060ca07a7cab69d9986cfa80303d0b67d40199b378f5df04)).1
private def s334 : State := .scan 1402472799 2678460960 59 3
private def z334 : Certificate := (decode 4096 (inflate 102 0x61a46359cb7b801c1f49b25683fa735c9ac2269e80aac33cb078f6c630d8b4652675e5c586cfa8464c1270671d5631478f5d4ab031edaa9e989586018d28de06acbfde4f6d5849824f283301a26561e3dd54ac1eaf53d312c03236b177954ac0c8996503c01eba962efa11580eab3d335df00)).1
private def s335 : State := .scan 1402472799 2678460960 47 3
private def z335 : Certificate := (decode 4096 (inflate 137 0xc0346d5eef6ea32a7371ec24ac97e6d3a2e03be2ceaf250652182ea81ac6ae039152ef8ac0c42286b176baa7cb1700dd5cef6ea618dcfb94518d288215daeee8adf9e6c0ac41cdf042fede9d4355acdee6619b0d9f501e51e37215594e756a0f68cf0608dc855806034a0b28f018f5d4de9f2c2670e8dc2d7f5799c3ace7696c94194860baa06af47f4e6b39d92b24b53b3980619abc2ac6328)).1
private def s336 : State := .scan 1402472799 2678460960 31 3
private def z336 : Certificate := (decode 4096 (inflate 185 0x147c18f06306b8500f063cc15623bd2f0f10731d4ad987c8f3920ff5d8f3e3359c81a1b748a41a0d239c423112fdd3717edd4783fcb2b0653981070c47e7860a000e3b08894bf74ac3bde90c1861c23a114eace3dc60d2e8249183b2fd767979bea06ae07b751e181ba0c18638f80060c1a69ae5b1c0651e54ab0603cab0465bbad5dc30a05011e83e92ba306047e3b839ec54310691c36ba188fcc7a85a73dadfa5545bb9aeef830dd011597abddfd30651f8eab35ce8c60cbeb3e047196c4030c3874c4ac18618f57b0431bd53f00)).1
private def s337 : State := .power 48361131 89282032 29 2 3
private def z337 : Certificate := (decode 4096 (inflate 100 0xb9d561970a0c1e0d70af0601e0c0dd7b342b91ddd163c0c18c3c885631e573bbbad0308ad3e048d94d886115a7c08ac1800306886147c02086aafb18f03037c37bfe435cb4197da318dab2432cb6201861c38183037c66250ee3ab2212837c10b0609b21a6b935844e9b880f2de42ab)).1
private def s338 : State := .scan 55470217257 108566950912 59 2
private def z338 : Certificate := (decode 4096 (inflate 102 0x2e1406d7cb2b0653981070c47e4bfc8c15d97e841c2a4f54fafbfbd03b204756e3995cb155d060de07055807dbabc3cb83299f8b44e086d969efb4801851b103d8239652375fd5eb87bb444a946f9a3e6535c3dda353b12cbbc7ae1400c183772db3cf06006682126741802b65807954df34)).1
private def s339 : State := .power 1499195061 2857025024 41 1 2
private def z339 : Certificate := (decode 4096 (inflate 165 0x1a3a944d11513062c6f03561bdba81460c21a3147c65cb298bda2257c5c6066f2ea3c6e42b3ab81a670e06682326a96d3a2e03be2b0072ecd9581831a220cf4b06f3d6086f1e4e3dc60d2dbfe3359c81a1b748a41a0d239c01b271a8d2b5c72678b851908306a291e1895f2c8417eb6d828d73a006146c40f668562bbba2a31a2316bf53943e6becfa80f316315ecd173290c062b6a9afb0d9f500651e37215594e7430cd31d0e9eae06007ae58b86c6f7a2165de3d752de60ab)).1
private def s340 : State := .power 1499195061 2857025024 43 1 2
private def z340 : Certificate := (decode 4096 (inflate 134 0xf030ac4a956bbb300e5d478dc0dc526304e6d1aa90aceaf25067d2271944ca4312e89720c0c08e4a11e6f9a165c11e9e61c31ec884701906184d90d52a550bfc96a89e29e6796f7f8328e72dfda0cae68c0112a51be686e96c88c34d4cfa10e9eae1e324c7983d24d6f6363d536b70d8efc008fffce52d0cb8d86cfa80303d2158063586361b3ea00c1ec08b0f0ae1ee92560f3da5560)).1
private def s341 : State := .power 1499195061 2857025024 47 1 2
private def z341 : Certificate := (decode 4096 (inflate 107 0x180c60cbeb06ee5cf30620f39b41be325613bbb4b4860baac0639d47e1b2b30baac0a39d442239355807a3314f580011f94165bebb18061870e98963cd50ed200614631b56685fdb9e066c743a7ab87801eb95e8f6ef46771cb3977716fd26c963cb07f697aea81cf5815959b1d0e9e98961ec3c1ecfd6f60)).1
private def s342 : State := .scan 1499195061 2857025024 37 3
private def z342 : Certificate := (decode 4096 (inflate 106 0x781878a0e159400db4bcdf5d81a6f08fe3d652600c30e1c0c181be33888703341092c47c015958006885607956087cf423c0f2859bb9aee773b03f512e417f7155fd9eac182d116031422c46d9f092b180c123fc2b03156585599f0037818f7659415819132ca07803c7a95b366f030f57aeb3db6dab8c)).1
private def s343 : State := .scan 46475046891 88657057776 41 3
private def z343 : Certificate := (decode 4096 (inflate 121 0x36f1e258001851b11ae5596def12876523a18ff95d2f70ddf3dbd306e498c0c0a4306b4ac8e3dec879704833fb2685a46018b444aaac7982f303078bda2254a37cd0dd2d01c8a970d1bcf956939d0c2736837c64ac0c018628458186c3873d6301a670e060c3c87a968c3f70ed8ac653079cde1560cba962de1893ca0ac1889985db5a8f0f78167)).1
private def s344 : State := .power 1789361847 3392717216 41 1 2
private def z344 : Certificate := (decode 4096 (inflate 123 0x5df6c18d34b00f77588c1bb9b8f648c994983e7d78c95d8f70d2c706f6061ceb4a3781c78f4b176baac0781865f4f37ac4f24e3798590e32631b0e6572c530263042cb7d771d8e4dc7b0230cb581a48b8f6045613bbad41ed19e5c11b90afaae33b507b4679706c4e92d857eef8b4ab9eeca3c1e5faea5683181817859e4b1e594037958f7558f5d560)).1
private def s345 : State := .scan 1789361847 3392717216 43 3
private def z345 : Certificate := (decode 4096 (inflate 149 0x158be31a4c30877cc7b193a4b7b91118ddcc92d846f2dcac18a1d67c8deb9d0030a36207b342b15ee1f3a3eb97b573043be63d8c967701ece570f7b25955c62bcb8b0d9f50811590eee904d46f03679e1e7598b7e312f7cb00e36ab1819d59752c1821df31ec64b3b8b7d06218c40d7d9e7879b1d0f777dbb98c3cbf8f6b4b00c30688597787a5eac0c3d4b28755e821280184471e8187d6cb11ba1aac614f2db5862e7552cdab4d)).1
private def s346 : State := .scan 1982806371 3749845344 43 3
private def z346 : Certificate := (decode 4096 (inflate 101 0x13c8601b1e6091cbd60cfc6205030f8bc8a27192b29ddcc743a7ab878916c4ae27b86963837b030dee66a71869a5bd9d403c7baf2eddcc61e5fc7b5a5806183442cbbc3d2830379667b6db561260b7c471e8ca7d6cad4e30d34b7b36061eb6563187b4700418f6b6560030688bd752b18f4d)).1
private def s347 : State := .scan 48361131 89282032 41 4
private def z347 : Certificate := (decode 4096 (inflate 85 0x13bfa4398c3d9215d4eeeb130e0f595fdce1806c7982472f5818daa675bc0e7a6095e695603855656113a6960633f56bda70038daae5eac89f9c070da1aaf586031c35834d2cecd8127cd625ef442b0c5ceaa59d24b00fa12667ecf03ab36191)).1
private def s348 : State := .scan 48361131 89282032 31 4
private def z348 : Certificate := (decode 4096 (inflate 115 0x670c6c61e451873260a3e04573bdc3280146e85569b9d303e9589540d614b868c51f192c47c011fb39824531304be0af97b9a5fa5541be963638845a454ba7c64bfb886b00de56ba9639ec147c64ae37774d90d3ba4305d56031cea2522dee8556239d4acf63d8179e4b2383724bfb3860f612581801a26567ad34acbf1f958fa55)).1
private def s349 : State := .scan 11945199357 23340874080 73 3
private def z349 : Certificate := (decode 4096 (inflate 88 0xae0601e3c3db0f90564bbb983637ba18076a787fd732930b8518374300e3fb12ba9ee01971835c28079b1d183d9a205c60d70a01e6c75ebaac01e0db0c03cb3c6b9606f0601d3c3cc615878300f062ce60601e5c2ed77c090c00a7961ea5607959eb34)).1
private def s350 : State := .scan 14459978169 28009048896 73 3
private def z350 : Certificate := (decode 4096 (inflate 136 0xc4518d8f2e93f9a03cfc5bf85621ca7be679f33a4de20377a7ce6937880dde9f2c70307ef9be6858e7c5a373e584e295a230452b2b030ba9bd0558063b125d0464bcdf5dd1f9f16063d6687596832fb46c470d5e2fc243b299f6f4163fcf60a3e4856000c22a061bc8580068daac1e5b6ac910d37ba43af0ac180f604600c47c1e552b4bd590e60cfd80f52dd2506060f2a96eaa618f52b02)).1
private def s351 : State := .scan 14459978169 28009048896 59 3
private def z351 : Certificate := (decode 4096 (inflate 135 0x3c1ae38fd4a2667bdc3a2dac2e13ddd16064a0ed7b00452c26781af03f8e8f41f5560844186159580c2845603aac3d67e701ddcc607e718197d11689f700c5c863772f83ddd46c40f604e0a8c2a4606ef40dc16983d1b103d8c975bebb0044b692a81b5a4c00a3620f5608ec23117c5818030c147c25006f2cbb6b50563a0239283ddeff430ef99e60bec08600146306c9592c3d4156f49)).1
private def s352 : State := .scan 18232146387 35011311120 47 3
private def z352 : Certificate := (decode 4096 (inflate 133 0x1e3c3c500c0941f17ebbee64000de90ab44f3a8549ea90a3d415b169838c297df33d92e958fe15800308ad3e04600181a508756cffa45f3b0f01806e7dc862bde735f9b088bf600d1b982b05edd40a061f17c931e60f49318181277a961bd21561800d338703341192e6dff5451bc8556139d443761e90da0c3442dd78c030d245f5ce89341a191b85d0d811088e4d560c94181eb77)).1
private def s353 : State := .scan 18232146387 35011311120 37 3
private def z353 : Certificate := (decode 4096 (inflate 141 0xd7187830f0ae065d90c3d2bdcf3acc8051ba15827f0999952ad63260c5c8637764544317218ddcc57b0045819313062336600c19f2c014f2ac197582286bede3dd95e114adb0aa23083e5e220f9a262a203da550186f821a2f603995cb14deb23ee74c3995ca28c689c10badf5d833c59900a367f057349b9f7218af608580051b107ab04761188be2c0601860a3e12600c50d580f37dba0aaf2f9d8fa55)).1
private def s354 : State := .scan 19489535793 37345398528 53 3
private def z354 : Certificate := (decode 4096 (inflate 99 0x3c3c308e73e2c0c7acd0b3e68318c197d8a8186f305bd5c0722a5c346f3e5693fa73bd89603018975f62b2a81abc9f84034ce1c0cd0464ac277745a454ba7c64bfb89c48b7ba15830031422b59cb15d89488c3772c5d2578c2c41b58561ed3501bc952afae5b6a9629e67552c1ed67)).1
private def s355 : State := .scan 19489535793 37345398528 43 3
private def z355 : Certificate := (decode 4096 (inflate 163 0x78f0f14003007c755b164c18c55747b2432deff314f217d1f709060b20036ac10c97beff040f0182ab5df8eca67f2fbd9fd91373a0c5a225b4e1aad973a61c3b299f6f41560630678a9f34305a2254a37c64ac0cc58c57b1930649818c2b003406780c158b7a478780737952ac4b266048ff31437c10be0fb8518c1a8a47e2c8fb9d44b6954854aba4ef6ef479f7218d1208d594b0377cf6f4c1b9268445e45fc2c4e645672b032facf81218181e552b00eaa5bf48fa55)).1
private def s356 : State := .scan 19489535793 37345398528 37 3
private def z356 : Certificate := (decode 4096 (inflate 147 0xecaf173a0236ab62c9ad9481ec08ac5394c3b003d8c96d1eeeb96298f3e5987dba814641f2fbd754f9896901dda64c389c90b60f77518c1a88e3d66878bd8003114b0981828d754f961f1c131bfe8140584cf035842a4f6e5600e4a33af205060c98a00c344300dd563d81739debb1e18d8c3c183180281ad2b82f3a8967a9f192b04e5362ca67f2fbd9fc155a6f6ec3ec430a36207b342c1800708c7c48f75e821cbd0d5)).1
private def s357 : State := .scan 23261704011 44347660752 43 3
private def z357 : Certificate := (decode 4096 (inflate 127 0x7b39a8a4030071b982ade3267844b69548563e08596faee954bef9bf9c17b86ee6f0889c90bbb79dfd21cc61ec90aea7774f7e7d792203e61eb00022231a69629e67982cd8e81464739f168dcc1568bb300c0d338703341192b09ddda5a4305d56031d9a712230db4b06790b006281465d2578c2b21ddd2b8dde160300c49e50560644cb0c7a6961803756bbcab6d)).1
private def s358 : State := .scan 628694703 1167043704 37 4
private def z358 : Certificate := (decode 4096 (inflate 98 0x6d63dda878601877cc0c146baa0ab6c086181f3a3830c6d5921ea5b100c30f58861bc15be563c5aa15129152f5cd8931822522debaa073da04a959752cb818f015ba78790630502197c5e55c601893ca0ad06a115a9e583ddb956008f062acab06bbe00560307a875990354ad28)).1
private def s359 : State := .scan 8173031139 15177945440 31 4
private def z359 : Certificate := (decode 4096 (inflate 64 0xb9d56f7c23795a5f3b061e34465dc0ceaa58180de5b6ac2502e74187a628f030f5df002c030f743558187b5a581e062ef954f5bd282c0c67eac01879ef0160a3e008063aa95931)).1
private def s360 : State := .power 3720087 6377288 13 2 4
private def z360 : Certificate := (decode 4096 (inflate 157 0x3679edaa675e3c5d4ba3eb65c6cf3cb818f0b5f59b127b1ebb1be760644ce52931b5612af9fab1e7411ba3ff41e3c4a0bcdf5d801e0c780ab8df8e1e99e89043d7a17abc78b8dbcc600f2cf03d77c08d72d3c18078f17183e04572bbb9cf673257ecaf3a1aadde7678d8de01e3c0dd07893cbaa7cb6c09e032e306b9d00f38a879e2e3679560859db8781f5a559bcec1e1e0de88567ba01e7c60f3c5c6c31ecd1eafb593f4ac1e0dd0d583f2b0fa02ab)).1
private def s361 : State := .scan 34846054929 68874710400 131 2
private def z361 : Certificate := (decode 4096 (inflate 106 0x211d08a75671ee30696dff10f6e9566d937afb74c9cfaae972871be69182b9aed68031fc22916844440d37874181861b6c60b82f773180117aefafb74c9c83e01183ddee3b086375bcb2b065399f008c3d2a3106353bc3a98355a0ab031fc229163d74861cc8a81a550356003d63790ac018303795aeb04)).1
private def s362 : State := .scan 37249231131 73466357760 109 2
private def z362 : Certificate := (decode 4096 (inflate 101 0x145daf96560ca73020e188fc97f9182bb2e52c09e483ebefe80c51f34821709f708967b99d9061be69ce71ca621a8a478753061bcfa0ab50fe12ed9ee64540dae82b12d338fceff6d78e91821d80a61857bce01db2900c07cd0b060f8c2af8b01806257312b474628f84a00c3c08db3e1304)).1
private def s363 : State := .power 1201588101 2295823680 43 1 2
private def z363 : Certificate := (decode 4096 (inflate 136 0xb9d061e785f62b4f8495c6eee900328e0c31f20f32d8844a1dc7560c0c2ea559ea0acf8318c012083453780140af73ada1fbbb956ca47875306964367af58c1e6f678306a291e1d4c1a594f9a41131513c0795c6fc70c28c60d4472630446ca586d53ecb5e1df303051aea82adb020cbf3cd8158839be086196bc29e560f68cf2e0060c3c861b1bdd0c00bc2ac7b63184a0ac7976baa60ab)).1
private def s364 : State := .power 1201588101 2295823680 47 1 2
private def z364 : Certificate := (decode 4096 (inflate 111 0x55734d0b4c40c60cbeb06ee560bbbb0f17917f0ace7774f777371ec64aca7775a3760f8118030c3d621a36de9831d006f2b80e5346306a2900c07c2608577bbba819133cb43c188a587839b82169bebb0f03290c3af1fa5b40864bd56b37b986c77e9bc2227242b19ddd153c543b4801833e4858db8f003444c5425560)).1
private def s365 : State := .scan 1201588101 2295823680 59 3
private def z365 : Certificate := (decode 4096 (inflate 92 0x886ec1f193e4b6ec038dc2d60309b5b500de564c4b110dd83e327c9699d1e0f1ed8de1ae6c499e0608f81b92669ae4d63cb07ca956063db553d312b43431422c46eb2b17049c19c7559e1e6c743db4c061a218d9f2f60a79675e47803603d2c31f803d2b1ec7b5b)).1
private def s366 : State := .scan 1201588101 2295823680 31 3
private def z366 : Certificate := (decode 4096 (inflate 161 0xf1e440c2bc1ba18076a1bc15d0fd6dd947906184d90d52aafec0140c9422713884182216131802871a8d2ad98ff3b0786111034de1d06066f3046140a023d07d257460cf817f9607f5df0a11d08a75671ee30696dff13d6e956cdd5b8df50378499e0c1479e0600ca11b2f732acb42d200d4c6e16b5c08625d470618f905af30022f68891eac106b46aa16ab8300e54c303aaa0abe3eb65be8faeb0e5d47be2feae0c1844a454bd8b4653071831b9286b72ac6367)).1
private def s367 : State := .scan 22830173919 43735441104 43 3
private def z367 : Certificate := (decode 4096 (inflate 120 0x78f0f727837040f30665a63b08306a2383782ab80ef78964ad112aab1e60ac88653af19430019f008222ddd6a0642a911b81b6ad20c186533f97decfe0aad37b75028c1877ccf0565498c140843031e58303067ede982aea52ef101a27342b85ddd27877cc3d215b55c060699f27550b580c34b4861f20ae47774f5812bd115a54b08936dab8c)).1
private def s368 : State := .power 63241479 114791184 19 1 3
private def z368 : Certificate := (decode 4096 (inflate 140 0xbf9e060c7589f5b2ef849a7da3d70a006115030c5c6cf9a1d4fced7180c1ae15e0c00c7878a0d8c3c3ccfe0af4933cddf492b279dae0bc8f0ce8301c95e2e173d36086f0fbbaca1b619e0c03cfb464b7b70f078f75d183023f1dc1cf62a188348c0d8f8c32cfebb1e1823f0daac8ff4039177030c092cf2c516e4ff8acb9a8bc0018d8f777e5e0cab02411dba4acc3a1dd3bed23f8c95c4eee6f9554ebb)).1
private def s369 : State := .power 1454554017 2754988416 29 1 2
private def z369 : Certificate := (decode 4096 (inflate 116 0xf7da1a60633d4ae53948622c0c989611eee8fc3639cf8b46e60ac886523a181bcc18185635d4b00060d10c156a1d912edd4787a59e5958329cc0838623f3c30500071d0355b74cbb48f1e283bb67b9915036ba0abe0fe10f0608f5db3c0698c10df2d1eab6be0f6ad7c1e3c33af1e1856f485563c33a006115be30c06d58215d9ebb)).1
private def s370 : State := .power 1454554017 2754988416 31 1 2
private def z370 : Certificate := (decode 4096 (inflate 115 0x5de1e8530fbe6790aad773a1877ccf3056abfa73b960328f6e56442506782ad8fad971c2a951284770c16f0c41cdf18630fdddcaaa7d7dfd08a305d530b20a5fadb63a02acb5c0c49aa5ff30f00e868548f327a82ab55f841ed8de01e0c452c26fe705ddd40864bd5acf6ea624461a69981e66d19e5c1314f0dd66d59a15c9ebb)).1
private def s371 : State := .scan 1454554017 2754988416 43 3
private def z371 : Certificate := (decode 4096 (inflate 99 0x7963e06e4973710d8998f64ac0c30e1d948e861eb34389f9db63bf00d9f3260a3e087e969e031a58e5d4d12dbfde6a102384b4614188186ee603f3b6c77161de15603b345bc630ab59554c781ab39861a696f67883dd78ac3c8318c0d8f2ca32a01e952c5c6d9b6a3c1e7a633d9eb4d)).1
private def s372 : State := .scan 1454554017 2754988416 37 3
private def z372 : Certificate := (decode 4096 (inflate 127 0x1d3cf0604e62916844440d378741819bc0346e071a55b964c63bb67b9915035f2c891933c25d7d60af6326e968f2fcf3601e0c11ee1b324c60ddcdc7b192f6dc783cbf3cd80783037a7cb5ab8f26b39d92caae6089488c37733031e2e177c00b0f631b5632560db1a20c3cd9711fbe0044b69ff31cb69510dd83e325723dc3f7c92b11ddd270344cac1e6f5806ed5)).1
private def s373 : State := .power 1834002891 3443735520 31 1 2
private def z373 : Certificate := (decode 4096 (inflate 116 0x3d878f0c618062e58a6f4c156c1d5b822b0e30d10c2ed754855878f5f6e9939f55d22c0cef48634ad2bbde230767c00b48f77335c283da1eac0fb7b98797b4aa030c7498215d6eeec3b02b10730af608a5b5a7ab87807de640061ec11f36b7018f2ac6fe286bf8978b86c6f790b824d1187502f8c0d5a3c0d1b56303601ef187a42ab)).1
private def s374 : State := .power 63241479 114791184 29 1 3
private def z374 : Certificate := (decode 4096 (inflate 165 0xf61e958f61e3dc7aed9e0f59043ab71833c5993d591573aaee918d7548dad0725ab2ac071b5583fc860679e0c1f3ebc64aec7774af4b1cba9a25a1883b1b3660decfef0cf3cb85190c034c4bdb30ccfd82eaacadd8e869dfd21cde9f2b89edd4c30ff5126ac65a36be583fb4bdd0aac46f7d51eeca3c1e5d5f6ee63a0507f8c4bde8856a7961e6d52dd78b06f0648e0dc92fecc3187ad958debb0307ab2b392ca0c1230618ebc6af423cf15c952b8be761e4bd581e56bb67eab)).1
private def s375 : State := .power 63241479 114791184 31 1 3
private def z375 : Certificate := (decode 4096 (inflate 100 0x1e9819e7831e5764e09318e1b279897766183dca958f740a0c319a58dcdea569418d8707d231aea7896b18614188631035f679e1e6cf8015ddebb065ff84cf849ea530a61ca9983d5ed34ac1b61c1d8dc75edcc3123e3b16ccd52b1803156559e96018ab2ac3c3d77c010eb397b3e5eab)).1
private def s376 : State := .scan 63241479 114791184 23 4
private def z376 : Certificate := (decode 4096 (inflate 105 0x3c3cbb29e615ed698e8c3c3c5060c18062e58a6f4c158879d47e3b1ce7b7a7cab835a353752b41e1b93558301e558217f5a1977de460c3876533ecf8216bcd0d93eb9563c33a3c0d359cb0c1f192b11ddd270344cad672cb818f035627d8ef27e954b07e7c3c1bc18ab2b07b424c3d53cf5a123ccd31)).1
private def s377 : State := .scan 20426997717 39156548320 59 3
private def z377 : Certificate := (decode 4096 (inflate 105 0x117ec497413432cb6454bc2b7a60ec930625d7d60af6486a96c4377371ec90c52d9283290c3e4162771cc9ab29d59581eef8ac034ce1d940f4f956d39d6922e03d72c6affa89720bfb89c48b7ba15806219c756006896d2c4ee21111bc0d59258de5b2256a3cef26abeb965d4ab0037958f52b03cb75e)).1
private def s378 : State := .scan 20426997717 39156548320 47 3
private def z378 : Certificate := (decode 4096 (inflate 127 0x5c7ca2cabddd150180ebc5605ca60dc1ebcd0f57b01ed2a90a97c15a169aa60b2003a4c10bedf5d803299fcbd6e088d9498c19e20377a60b2c080e5de2a7cd0ac17b87d2b12a81ac22a30868de06ac87030675e2b030034d33c1562e00c5cb14c01bc155e879d47aed9e0f2aa0ab40fe120cc3876523a181bc1561819bcba8e0c31b56489994cd90d1b6f4f96328)).1
private def s379 : State := .scan 20426997717 39156548320 41 3
private def z379 : Certificate := (decode 4096 (inflate 153 0xf0f3c0c2867b0ae530aa40f6046dbde0b20036ac91b1510c77cc146a1c15dd263077cc1150366a0ac6931818158bb01aad0558302d831b6a023d8f40a0286ac1e96ebd0455fb7ee807a9e97ebb0018e15c956544318a600de42b24fe3ac3c103c158969995cb14c7b21064dd8c16425f05579bf1d68896d20d4382baa4c18b444b69c355b2e7517ec49741342b0306185a0c4e485818616832a81ac31631bb9580030a1160f55982b16f4d5)).1
private def s380 : State := .power 1075105143 1957827416 19 1 3
private def z380 : Certificate := (decode 4096 (inflate 106 0x3dc2679e1f8be76d697966603cf8c1e78b8d9f24399f9dae74f570f00f1e1ed82ef0f0f1e6d5e739ddcc741830c71f01c74628f84b32a310c05d58951185ca28c689c64d57bcfe5fc87cbd8003114b099e42ac9945819752c6d2dcab00584cf0360441879b2c41eb35da1ac2269e81d90eedd4fc01cebb)).1
private def s381 : State := .scan 24727418289 46987857984 43 3
private def z381 : Certificate := (decode 4096 (inflate 92 0x3cb8247f9dfcbb93042b90ed6e1460c3be6782af3020699c3b281e9f2ada73a306ee6e3d9232653dcdd87a42ac47e132ac6fe746779355f5cb0f6ba95b39dcdd87a42ac47f4fb91118ddcbdb89e508ac06899583db2ae8c28393939ee54b086b069a6f2c0f78131)).1
private def s382 : State := .scan 24727418289 46987857984 37 3
private def z382 : Certificate := (decode 4096 (inflate 103 0x3dd78f171e7b98c15ec10eb7b0f4b33f97d3cdedd6400c9b299fcbc441f09821ee5b53e7c5818f5822965339b444a946f9a1ba5a0cfa562556059ce8312ebeb3e48729681a670e8dc87aa6143c0d811c94219ef0578de9191b5cb7f0d79975f62b4f9215cceee93cd673b256496a76733c856ed5)).1
private def s383 : State := .scan 24727418289 46987857984 29 3
private def z383 : Certificate := (decode 4096 (inflate 169 0x1e7ba0c7ae007954e4bf5d83279208544e3271bd80247f918a05d530559864d12da55018636ac10b00fe6f63059097c156781e7dca28c6d6410d72dc1c7a0faa90ac3e325d0408c0c09181b928037965dba182b37303c3db0219f85795e74189581a8fb176546591ddf860df346a5461060d452237305611e7463cfe5f4f2f82ad03f8e18518c1a8a40f6130476ca61d94cfc5a27042ef9a0d68896d0f50593f3e2d1b98588614631b564880ca0051aea81ac2712f61b5a51ce17aec3e55)).1
private def s384 : State := .scan 31178049147 58734822480 37 3
private def z384 : Certificate := (decode 4096 (inflate 86 0xcf75533c19e2cc9ea0aad57b7579f4ac41cdf0430cb5e2839152c0dde90aac276661c1f48deb020e758883de1812bcd2b00c31752ac3cdeba99d19129152f5cd8d5b8e6c8694534b6cf86c9e626eb5b8e823147c24c060a1b7a629e1e3d4ad28)).1
private def s385 : State := .power 1075105143 1957827416 29 1 3
private def z385 : Certificate := (decode 4096 (inflate 93 0x1e3dec10f846f78c3c7a59b667eac78379ea5c1f3b5ce8c7aa79fced718639915a7c90b82fdf00eed9ee64547b9d58544f117ec497413432cb4f1f3a3830c6d5921ea5b3bfa060cf3e5cd5e8f3ba430dab1948ca4c1fbbe2c061a4d92c20f9a561ef5cae0f9d87cab)).1
private def s386 : State := .power 1075105143 1957827416 31 1 3
private def z386 : Certificate := (decode 4096 (inflate 89 0x3d779553c7b97ac0f4cf0c4bafb159540d5e4f6eaf221bb0037a42ab71de91860fddf169571e6220f5955addba8141830c7492b43686adad2b1ee8c91c18318c2c6e0786386b069a59d99e0f72a6f5c61ac1a695d5ebb0f0f0c14355e44b2e36f6c25eab)).1
private def s387 : State := .power 3720087 6377288 17 2 4
private def z387 : Certificate := (decode 4096 (inflate 94 0x3df603065f3731e96326ab679db38de72ce8de3c97bc5ee614781a5eb0ef2b0317541801bc3d41e6e8ade5edcc674941b569a8060559bcad752de02ab0fda9e0fdd69e5d565558f6b4ac5f9583ebe07965df7960d3517cd0f3d4b6d5378f0f6d53795bc7da56bae54ab)).1
private def s388 : State := .scan 47144662551 91832947200 47 2
private def z388 : Certificate := (decode 4096 (inflate 117 0x17045ebbebedd327203034c6305967dc23d07d11781eee66032fb15a7c652b5f6f1e01e3cf8c9741342f798194b868c51f192e7987b6378078f114a0c4e6858f3018f150ed201e0c15ec90d52d83ce6d06f8c9584eeeb507b4679700f5d5215f55e1df30f4856d5779b1d0e9eae1e07b19364b432e361b3ea16e563c29e560f3d4adb1)).1
private def s389 : State := .scan 50396018589 97955143680 47 2
private def z389 : Certificate := (decode 4096 (inflate 109 0x3c8549edcd8b48f0c123fcefe191b81c15c16901c3b280146baa42bcc08dd3cf3605c63d0730af608719681a670e060c3c85adb8783da33cb8078f0f215c4eeefdc3819a08c9584eeeb507b4679700f5d5215f55c1863b507b467be43865260fddf16e8fbcd4205d19de4d561ece57216aca799d3cab0f33cb7c8)).1
private def s390 : State := .power 1625678019 3061098240 31 1 2
private def z390 : Certificate := (decode 4096 (inflate 104 0x3add3cf38fc1cc71d18a3e4866bd87a9d17ec70dd926607ee1db158ca61d40865f1912687502197c5841c615955833625707aec79259e58b1ba7f731a8f3b035480725b7987a21e9f6e956903fe1830c38474229d59c7b8c1a5180c5d5308d3f6d2f14045ebbebedd32732f8d2b8cf7a6a9581ebb)).1
private def s391 : State := .scan 1625678019 3061098240 41 3
private def z391 : Certificate := (decode 4096 (inflate 115 0xdbc30d245c7b19364b6151f03724b9b801c1d8dc766ceb11ac30186895b2b3ced41ed19e5c2eab028e7463caec9c1ab40a3218069899abe0386d0d563147e453d0155d38c34d3f4a4c060a1b7a628061c1eb2ad6f9d8797f1e4c4b7b301c1d8c3d84a3cf15c952b019132db796ebda6982115b4f2a9812397ab18eaa561edb749)).1
private def s392 : State := .scan 1625678019 3061098240 29 3
private def z392 : Certificate := (decode 4096 (inflate 150 0x6de79b1d07f918a3e485e47dc3299fcb98689ce5bbbac430a31823e0ca14116b29307ce8e0c31b56487a968625d7d60af6486a96c94194860baac00140c3e2f7c584ce54c1763d668e3df1e3ab38f71834b6ff8cd6720686dd2280c89cd3fc710fbb9aeea5a1f5b2f879b1be958839857b0438cb5e060a041eb2ab952ae1594cfb3e687d96b7aa1da403cd8e8c030de60b7abe7061110c688cc31b19e6b4c14f3cdaa587b630b328)).1
private def s393 : State := .scan 37390594437 70532805280 31 3
private def z393 : Certificate := (decode 4096 (inflate 127 0x1ec8edd5e5fbe3f50344e325769dadc063065f68d883d415c526aece6d1aa9f3924c30d245c7b19364b61df31ec64e92d0c4ef34ac00d117b242e6b6e218ec60a3dac8217fcd7918446e9b27ecea472f5bc0d9e78f9d1e37215793f0ddcdd87a42ac47b751e0386b069a588607a02c03795acebc7850621111bc85c126780c37b3f580c286b780ab1e06176bbe014d)).1
private def s394 : State := .power 2049767937 3826372800 31 1 2
private def z394 : Certificate := (decode 4096 (inflate 106 0x7a63679e22522a5ec5a35f8bc9c191b85ac2ae0c83508ac3781b1d191ce7c5a3730568bf0da33cb8078f1718051aea9f2b59fd383ce6d1e478d7ed41ed19e5c2eab028f3107d231aea783f3b5de1ece570f6deb010e75110c56cbfb3a8078f35a5bdce1111952ac3cf1b19eebc560346d5aef2db7af0ab)).1
private def s395 : State := .power 70681653 127545760 29 2 3
private def z395 : Certificate := (decode 4096 (inflate 80 0xf3d4b0f52c3d51e18b444b69c3562bf0d3bfa060cf3e5cd5de11f86cacc2eab028ef48c91c1b926096c2a579a558ddba8141fe181b0b72b2a10888ca95a5f3b4398df85617ced912b1ee2d2f7cde9067a56ba96e8756baa86ab)).1
private def s396 : State := .power 70681653 127545760 31 1 3
private def z396 : Certificate := (decode 4096 (inflate 70 0x6d61e3c50606943cdddb01e19d072f6f2c5d72f58b9d0d0a61ca9627d6dc5a5ef99d55a86b061c22b662afc1e845fd698d8ebd9fadae663679568459778f1ea597537bbcb363aa967b01ea796f96)).1
private def s397 : State := .scan 70681653 127545760 23 4
private def z397 : Certificate := (decode 4096 (inflate 140 0x1ba795e1f3b0f5de5647aec02bc7a95878f531b5a54ac3db7b38188a5878201a6c10ff2deff040f0b82af703330044b687a82b4a4c609cda3531b9f2ac673a9eeec1f19418018d132b0f57aea982f0fadc7f2ac0ef532be5f0f36342a57312d6cdea5686435834d2babd76375e1eecaf780aad2f8694219e283034a0d92989d097ae367954d92989999ea581e9bcac1e5badd572f56bc5cebd2cb99eb5b)).1
private def s398 : State := .scan 30887882361 58313921472 29 3
private def z398 : Certificate := (decode 4096 (inflate 138 0x6f4f427af323fcefc315b8217c1f708f5db3c06a3d9e085c07dc18158bb0186f6475bde252ef153e68560bdc3e7470618dab243d4b62188899606eabe1acae66f3c57dbc780c7bf62d2a8e718158bb01aad056d49bab7d8ad3e6899948625d7d67c90e52d83ce6d1e478ca60f396183e337da1ab5d5215591dba8fed2321d40865f179571e418c60698982232f5583f44674780e9e567bc05836d)).1
private def s399 : State := .scan 1342951407 2429746728 29 4
private def z399 : Certificate := (decode 4096 (inflate 76 0xa8647ce7b6a99d3d435580c1aef2a95878f7434ce1c0c18790b5b71e43a810cbe3224cf0184471e8c1eddcb15cfbaa9bcad9fac060cfa115878f1461e24f9a55a5dbbc03c318787ba4acfdab74f1e9bcad9fb1d7b44)).1
private def s400 : State := .scan 25516076733 46171565120 23 4
private def z400 : Certificate := (decode 4096 (inflate 69 0x78bf64526eee33c5cf015a5cc1ae141e6cc71f97ab0f0f3a4a0dab6d40570f0f3af16018fdd98c67eb01bae4fad975302acc7552de02c019baa5313a116031566cbdcc2ebfe8796eab97ac5df00)).1
private def s401 : State := .power 85562001 153054912 29 1 3
private def z401 : Certificate := (decode 4096 (inflate 82 0x78f52b0f4ac3d31ee43d015595f0c3c8995d9ebb3db1f80cf5d8f1eb4d478f5de5bd878c3cb030504628f84aaf7c7b60f019ebb1e3d69a8f3c5fc7aef8015c5ebb85306885bd6b78f156563c5cf960796db7492c3c1bcf54db7b61e3)).1
private def s402 : State := .scan 1967926023 3526640264 29 4
private def z402 : Certificate := (decode 4096 (inflate 49 0x3c7bd10b01e6f3d4b2ef2a9583de30f1e30fa275efaf2c1a6a2fda3171d0d5a9f3b7dd5559b2bdd5aefa127a50603d6c03c7b6db5780f5)).1
private def s403 : State := .scan 3720087 6377288 23 5
private def z403 : Certificate := (decode 4096 (inflate 34 0x6c3063d567be802019f42a2201ecf5a15110eea63b1d581975ff6a0567a96daa587ba59ec55)).1
private def s404 : State := .scan 13462994853 26172389952 73 3
private def z404 : Certificate := (decode 4096 (inflate 96 0x1c7c0c7b958cdac9394802c3a278546de1860a3e12630037966dba4c10c11030bbc4ef730a1bfa277be9e0e61b6ac2a3838f06063a155cec0d9a6301d6f4482218193bf107a7cfa9318c19836366d0c3d811818c00184569f023000c0c319fab060f6bac3f07435bc0581ff)).1
private def s405 : State := .scan 16900355241 32715487440 67 3
private def z405 : Certificate := (decode 4096 (inflate 108 0x33c5c28301f7cdf1937cb7299f6f48558ef6ec3fc40689c90c003995e1860300d10b0c07b4c608869c032505947bba3f251877cdf342ef98197da362386b2c08618185a0eb956000c0c51f0030a1d6f055841c614bc2d0786b031833c41e982c18c0018456dcac01b6dab192c18181200666d7a60633d4b7c8)).1
private def s406 : State := .scan 17473248639 33806003688 73 3
private def z406 : Certificate := (decode 4096 (inflate 95 0x423103d849b2f60ce7c5a3721569bdba8141832fb463037a60ab84302b10737cd0ad07c2d0655035862c63772b00061422cbaa7cac034218158839857b342cf9807330044a95e42c4726f0889c662400895b96147e3ab01f192b0632568d16f6b4c0907f46344419edab8c)).1
private def s407 : State := .scan 286446699 545258124 67 4
private def z407 : Certificate := (decode 4096 (inflate 143 0x48c0c19ad2acc326ca67d9f192b9dddd1f86c726f0889c66963d921639f16067fd5b29a043b299f6f415a52683c5f24c790ab03168d4dd4ad0703066b4ac0056d06d58c963c34bc2b7a60ec9341e2e03b745460069895a0f2f580f4ad75430023f56a1aac063dd0aac017da362386ea9318281086063cb063be2c20e308a8c250569895a5f5d99c3819a08ca05060ca11818cf52c1bedcac1801a5f5990354b749)).1
private def s408 : State := .scan 286446699 545258124 59 4
private def z408 : Certificate := (decode 4096 (inflate 117 0x361e726c8093cbd56d19318e4a33af322a3148f41cc377385ec00188a507f886a96b0c6036dde20ab27e9580ebc8350dd5690c6d2dcac43ce8c1dff2171bebb000c28d889540d638183f7cdf342c73e2d2a81b02d831b6a1aa52f583d685043018cf4c6b4cf0cf015691def12c95a225b47acd0ac18b4060628f801be6867752ac3e55)).1
private def s409 : State := .scan 286446699 545258124 43 4
private def z409 : Certificate := (decode 4096 (inflate 148 0x1e3c5c6c15e0dd0c0361c2036de9f2b05f8ea01e0de0c03a1a143782b524c67434ec6e8678300f0608f079f96997c15b12683060de0d70a0036da27f36101976baba510895500c3d84f9e52c0b664e3e37b04180115034c4b063af15830036b4c60867478783018378328af08ad3e685adbc1832ef0619d00f063a303cf171d660ac49307a0e336f0619e0170a00c3445c544c01818cfd80c7552b251042cee018fd84a3c3f00)).1
private def s410 : State := .scan 286446699 545258124 37 4
private def z410 : Certificate := (decode 4096 (inflate 101 0x63c7d8de3c3cba95631931e0c6de079e6b4ab3dce81f06601bef8b1c08c0f6c33cb8078317781d7aea9f30a4c60060de1ec03c1818c3d921580c3c18a7806c30f0c0f6de9f2c0de3c03a187ae07baf648860601d0c0c30baa06c00f060fa47b303e04600183cdf2f5831edb042eeb5eed5)).1
private def s411 : State := .scan 9817309593 19084034340 61 3
private def z411 : Certificate := (decode 4096 (inflate 119 0x6348de0c03e0cc0debac33268350d649fc733caa86957489edd43a3e0d0c06b8500188a31b1e5d27f36650767c00b0060ccfd80675530c7b028238652c3fd80e95bdad2b54ef7a280eec061bc85b1690c4518127955759e55f39e96f0be9496a618b94518db1395ec19838f41f5521584540d25cd2c0c03755caa0ab0d258819132b4c57b24)).1
private def s412 : State := .scan 10494365427 20356303296 73 3
private def z412 : Certificate := (decode 4096 (inflate 111 0x1e0c0c060062e58a6f4c1741f6ea3060c3995ca28c689c10df2def9822a06ab4159d260051b103d8c982296133c85812092e821258604b2928147954b33fe949419df3051a870559e046168896d20cde82abd5f8eca67e2d1382202a8068dc0e411d0c59cb14aada307b04de4d61b93558301f09460c01e5537958f319)).1
private def s413 : State := .scan 10494365427 20356303296 43 3
private def z413 : Certificate := (decode 4096 (inflate 120 0x79e1e2836f5e4c7c82c03f7c0d70a01e115033c5c6c3e1abc5edd47879e2e141c88c2bc1800301672f13f9b3283c5b92600c19f2c014f2ac19678215d0fed01e726c80c001e42bc4fb751830b9629bd3e6a5a73f97debaa7cad43ce80732b90c57b24f3ed20cde9f2c060188b032ce561841860cf8015a4a33a495a8f2f5844d0d7ce90ddab09)).1
private def s414 : State := .scan 12525532929 24173110164 59 3
private def z414 : Certificate := (decode 4096 (inflate 115 0x1ed8f0fee6438af59a16d1eee8fc363fcf8b031eb34a2c1981a24f5900030636b0bcaf774ae1527aa42a27342c23ddd1f03421815883eaa0af29347f9f169540d580089528df194003226560f2c5d5648ef8bf23140d6a0aaf37f4c19063183316379f2c50c0ca3c6e16c003066b4c0ff958313d6061d87492b0c1bd672c18dab09)).1
private def s415 : State := .scan 14556700431 27989917032 59 3
private def z415 : Certificate := (decode 4096 (inflate 109 0x1dcc8002bac689f39c7290c452c3c100a0743057f49afb463047c186f8215daf708bda225b47ac118b29d233fc858f17e46281ad4155e6fe9832fb46c40f608e594cbafb15030de60b7abc1c614b98a306ebd9220181bb9bc2227242b19ddd5d9cda3553e72498c0c063ade06ac187e8c28790ac19e552b03cb75e)).1
private def s416 : State := .scan 338527917 636134478 43 4
private def z416 : Certificate := (decode 4096 (inflate 113 0xf3e31e0c153e3aad2b26cf01a8fff36dee0db6ec6098cf5e706001150364d60c146d6a0ad5b331e92674781a3b1ce7c5b86ab05bdcc28699c381830f21ea5b25067d227192c19e16b00c44a454bd73624dfac6510b06083e695aea5bc2d58180050621111bc85614097b00de5698a0181b00f4a3554355f176191434a11f09)).1
private def s417 : State := .scan 338527917 636134478 23 4
private def z417 : Certificate := (decode 4096 (inflate 150 0x1e7c63c19d0cf530dec06015e061e75e2b10e53a4b13c22b7cb4060628780ab2583d84c10c56b73a79e7ca0fd78b1ad3c1bff0c1b333d7e552c0cdbcf09b27860de3c005d665930c5033f70da4011763c055e67b30032fbdd0ab44f3acb986eec4a8e4a28c6ba98220c698a18028d752b743055b55e181e83ce610c600db4b4cf775a247f918a3e68c8a8cb0028141c18636d2b51e0d786019d54c31ec0a085cdc0783f01558799b31)).1
private def s418 : State := .scan 10181878119 19629292464 43 3
private def z418 : Certificate := (decode 4096 (inflate 112 0xdb1d0d3b183d59d51186daf0f5b4863079000575bd305e27fa70ab7c4b3c1e982c3b99001b564880cbc441f244341980675bcc20abcab9e1e2e386c8ff3bfdb30f910444547299fcbe9e55055be060e308a8c30ade90aae0d9263c0d58301ecd0ac0c18033e95889c90b7b7834398cf52c1bef8b0838c182bd2dd78b7c8)).1
private def s419 : State := .scan 12838020237 24536615580 31 3
private def z419 : Certificate := (decode 4096 (inflate 157 0xd71c7e1a67563ddee61430618708e4aeaa23001e7b98c15ec10eb7b834f4c1a8a40301e5582202259ea7c90b106c53006f3e584583106d8031ecf59a410bdb8030c5de1e0c3035148f0c4a956782212a3108900225b48337ac86b7bc480112da70d60c0b664d861e80c1573737b18ef2f14644321f08a45a11e4821609eee63a180112da5525fd237b75030f605620e615ec114b299b2181912a495a0f285ec10ce8f0f436e978601bcad3141831edb1)).1
private def s420 : State := .scan 13723400943 26172389952 37 3
private def z420 : Certificate := (decode 4096 (inflate 107 0x18d8e839e49c6f602ebf5b6c787f7f820785c157b81838c22a30868c51f1989002256e5851e54b0c8c10f9297b93d76374f1ece0ff3b5e4c11ebb6780c0785d91f79886833e958e1b324d079cda3553e58d5e0e306f3d6686747879e0614341e72c303c855a8fc76918d672ce85561e1e62007fd3dd791967)).1
private def s421 : State := .scan 442690353 817887186 29 4
private def z421 : Certificate := (decode 4096 (inflate 94 0x3cf07b065c6d559bb982ea60db53eb01ea2ddd1fc8d10b0fa5818db2bc186533f97decfec89bb331d1910dd83e325bdc1e061a48beb96557060c50eb7b0030f0f1430624e0c8dc2d5edf3b030629e85ab0f0038daacf5595581d58f755337961e86d0d5b3f58b8e935b)).1
private def s422 : State := .scan 7525736001 13949520339 37 4
private def z422 : Certificate := (decode 4096 (inflate 59 0x1e0c0c15e432dcab0f0f0f765b398062ef030f6da803037971577a95801b03d33f4460883781967430325eab00500f4b0ab832acfd7bd6d006ff183cf55990354ad28)).1
private def s423 : State := .power 26040609 45438177 17 1 4
private def z423 : Certificate := (decode 4096 (inflate 112 0x7861bd0737ca9787d6cbbc3c1b678183ccfc62dd761e78065de557df34187b60d10ae2f5d8051f2f58185de587aa7a06b0e150d7b730c48e5eab0be18787b63d34b7ad030f0c0cf84a00c60697aac060697b3ccf03593f6006f1e3dd7e8b9498578374300d87080df2a0d1467b4aa2307a99e4305616adcf3f59599d4ab)).1
private def s424 : State := .scan 17369086203 32715487440 31 3
private def z424 : Certificate := (decode 4096 (inflate 112 0xf06e3f2a70de93cf1466ff6d3dc6c7801111bc69bd693c4830590f80c6efce21dadc6c39152e1a379f2b49edd5e41f48c6baa4652c08f81b92806f2b5d52160ce99e7861cbbc41e82bf24c63034ce1d1b90b124cf171878312798959e2e1466b3ce18945b4ac3c78ba95631758f2e206c7aedddcafbaa96f4d33a3f234d)).1
private def s425 : State := .scan 598934007 1090516248 31 4
private def z425 : Certificate := (decode 4096 (inflate 78 0x1ae741e6cc2815ea6ddcc14f2a958f780ac0cebc886ec00de90aadc6f7d50c2252230ddcae077772b38c69416ef1655631d59f60f061836d55bbacaaa563c5d55960a1d8af730baffac7560c5de555e96daa607aaf4cd28)).1
private def s426 : State := .power 26040609 45438177 23 1 4
private def z426 : Certificate := (decode 4096 (inflate 87 0x3c00de8398c3dc92d6b40cf08b0306eab01bdcc2edd0ac22c067bc0559282b005787d47e100606d6236b4acb7986887694985db3f560795b3f5601a712f5baacf4ad9fac0f06f1e061e36d61dc0de3c0c3deda861e0667ec033aa96f01563f57cab)).1
private def s427 : State := .scan 26040609 45438177 29 5
private def z427 : Certificate := (decode 4096 (inflate 73 0x3a79736618ab2c6e71b58cfd6018ab2b5d61e5be5806de5baafc6008b78c2f8ed84bd861e5be580d4f45bb9987b73b7519f7cb19fa63d752dd54ac037f5ea661e99d5b3f60a78de567a9583cac3db6daa65)).1
private def s428 : State := .scan 26040609 45438177 13 5
private def z428 : Certificate := (decode 4096 (inflate 122 0xf6e1f69e1e6c1a234fda374f030f0cf84b8ee06f1e061e29e85ac18e8307d6cc1a02c0c5df1930fb5e0fe579dcd77e07aaf9ac30f2a992f78901a5eb780b30c0cf864367b1b81ab107ab71f1a0f39b46aa7ce49318e712230db4b2ea90b1d0de318a78787b9001b5858305090eb7b00f67eac0c3cdaa98b50f3112facacdaa581e9bcb34d2b0fc3f00)).1
private def s429 : State := .scan 2369695419 4464101600 43 4
private def z429 : Certificate := (decode 4096 (inflate 93 0x170af0f33f559df080f0f06ecb015583f84cf801581e7879d24c6de583cdaa581ee33ce0f0f06d8f01560f06e8fcd9601ae3a1ab0607b3d2b6b4aba947dead194bda6280606c03d2830a3cb7493003226588998e86ac07958f4b175cbd601e6f2cdb6d531b6dab09)).1
private def s430 : State := .scan 3098832471 5739559200 31 4
private def z430 : Certificate := (decode 4096 (inflate 148 0xb818e8c0cb8c3c18780c1bdb12b2bd777918b8c0c7b60379952630433f0bbab81a556000a3e0ec306186887e96cee393174ca59f194180e1b74bc300de569898c0c01e00f5d4ac3d37a42b030a3c0d0d95986b4bfabccf585ddb81b2ac6e49d25a60881869a56ef580028141c8b7b5a5584dee61434ee3967364b619d72db56125818435834d37963bcadad2b0600c01c29872a5bdce1806c7e207b6dc43796f0158062514d)).1
private def s431 : State := .scan 3098832471 5739559200 23 4
private def z431 : Certificate := (decode 4096 (inflate 121 0x1ebf8f061a02ba9f9ac33d2b91f840781836c743032ce560306d8e86952ae1a7833e580ead7548556af3b0f5c0615ecfd992618444f06067c24acef5d8f030f741835c71f0306dbd3e5617cec03033c0c2bc1f95ddd1f034aa06b0300c18cf52d79a6a6030d34bfb89c00e54c31ec24c11283063447496c963796cd96060c01baacf4ad75485be55)).1
private def s432 : State := .scan 79658222931 153054912000 59 3
private def z432 : Certificate := (decode 4096 (inflate 81 0x74787d56f730a19ea6996c88c3442b99ddd68a163106d8183795a2fc2062846196ceeacab69ceadf595853cad673006031422ba9ddd36434a0b5b79c00e553dada7a02b083e697d57018180d314f2a9611b63ace928176ba99f09)).1
private def s433 : State := .scan 100438628913 191318640000 43 3
private def z433 : Certificate := (decode 4096 (inflate 124 0x78780c0f2a9f65a186181e02bcc0cde5c3d849676e0140c3d8d312b89dddfbc79584eee9eb0257a2f3c88c36d400c286ad75485601886cacc35a55ace75f31ec095329186918d672dee305111bd83250c8dc2d573801ca9863d8115a8fdc888de06af07e3a8310c62180d132b07af0b00648e37967be398df88b78c1e569416211422b033faf694181eb6d)).1
private def s434 : State := .scan 107365430907 204073216000 43 3
private def z434 : Certificate := (decode 4096 (inflate 96 0x3c43a507596d3a2f6e59d5e774861b56125adbd1e771c1bc0d755783181812bc615b2ac6e4f9c0c0698a3ccf2156003760f81266530ea0432dcab51cea2522dee8556239d48e0dc93049e506030d10c2ecbaa0219351bc0d7f739001a51aaacab29d5b2c46d9e552c0f78131)).1
private def s435 : State := .scan 3463400997 6377288000 31 4
private def z435 : Certificate := (decode 4096 (inflate 119 0xd8e8d73a0c3c308e03e009594c7a45bdad2d6af0718bb5d53078d999e068445f365cf30620f39bc2c6af07d231ace5723bba7ac095e88ac7ab01f4aa60184ee90c17540dc9261803247c76ecea2218d12018d91d118221bd9fb0db75e4187a02ac8edd2566f8cb065260c46b0c061a256cb00c0dd0d57fd0018c0d282cba9587b6a958f300)).1
private def s436 : State := .power 182284263 318864400 19 1 4
private def z436 : Certificate := (decode 4096 (inflate 117 0x171b54b2e36f5e4c0c067c24c92d78b857878ad959debbe133cf0f363a06ee5637aec0dc267e718e814f3de7cae2f9d802bc3c1bc3d07d0464cafa81b1d7aef0f1eeca3c063dd7b192ceccf06060af0f0638e8c2505ef3418306fe1ba6f4bc8830dacb7b84acc33f568bfa722decfd56339d181812bd118a5b1033cc158fd2a96dd4ab)).1
private def s437 : State := .scan 121583603421 229582368000 31 3
private def z437 : Certificate := (decode 4096 (inflate 104 0x7f6906030056deb6b406ec1f092b99ddd3ddd83e045713bba3f0d95985d5036249bf58c434de5eb79f2b43e76063c0c1437f49a7322b396bcc068444a4461bb96b7108de46e16ae07e3a839a5818286c61ebaac00cc94bb1859dc01a4b23952c060c6cda01bcadad2b00d25ab2ac067a56cfd61a2)).1
private def s438 : State := .scan 4192538049 7652745600 31 4
private def z438 : Certificate := (decode 4096 (inflate 96 0x7878f0c0875e1f52631832facf811c65a0699c3a376049ce8c795637f143290648f8edd9d44431a24031b22606f2deee58fd44b905fdc418634d2c032471bcb3df1d4191ca95e5f3b01a36ad77c00b00c7a95a50560018e1ac1a695d5ebb064bebb422b07a86b36a961ed28)).1
private def s439 : State := .scan 182284263 318864400 13 5
private def z439 : Certificate := (decode 4096 (inflate 143 0x1d78f1752b07adb6f1ef1237a2158debb0f68c0dc261879f1267bc85687d6db7b46061e180f2ea5955c79fd1e961ef215707cec0cbfa26526171cae62874f0c67eac0f0c5d4ab030f4ac303d37a42b073cc4aebb59b7bef96a80f030f7418f1ec0f2df20b5ad1faad7e1e63a7d6ed531e25e14191ca95e5f3b4237b3f5595f1cc1a2160f72f5580c0df86ce60b03d3795a50601eaf4de567a9580ebd2db54cb00)).1
private def s440 : State := .scan 1275989841 2232847961 19 5
private def z440 : Certificate := (decode 4096 (inflate 79 0x78f17f1ebbe00560f0f0f63d4f40582f2b9bd9e749300cdb2ea560f57a636b4c4ac00379e9697306b9d54b063ab2505603af1ea561ebac3cb3a4981e2eb3d2b67eb003af1ea561ebac7b442c079eabd2db54b01e7ad092a55)).1
private def s441 : State := .power 531441 797161 7 3 5
private def z441 : Certificate := (decode 4096 (inflate 109 0x3679edb2ef2a967967894170f6b75ef2cf11bacabcee675ebb2fe0d77954acde765e4df2f560f066dba4a01bcac19b6ebc563f2a9676a7eee34679752b01edd4787b84cf3c59cf929883787b5a5d5cde063c4e4d5601479e2b83d8495802bc0f3224c6f952c0f2eb61ce9efc097b01efc0f181d5aea90ae330ab)).1
private def s442 : State := .power 531441 797161 7 1 5
private def z442 : Certificate := (decode 4096 (inflate 176 0x187de7c63c18c0eab035b95e3d6cb8d9e0d71c7c0c7b61865c0061eba9601fe98f5d50557b7ced5c1e5fc183d40a051e1897aadf76661879e1313bcb4601e0c0c51f092e37d76003c18ef0c0036450c3d9fc155e5f3b08dfd96479dc1efa580fdfafeb8e26fe1e1e9601f701e4a15b290db3c02e785b2a4c606f0603d01560c5c12f5600daa5603aaa0ab13eb65c6c75bbe954ae4f9dcbee27f8cdfa3f6e1fe02b03fbbdcafd2db4df4cf07acf7c79753c674c743644c6c7552cef0c17e964fcaa63bac7d96)).1
private def s443 : State := .scan 24546728349 48212297280 61 2
private def z443 : Certificate := (decode 4096 (inflate 116 0xc58b1b0731c977f1c835766c80604f4c12792dbd814a01d2a237c8d46976079357273148b42222069bc3a0c0cde608c2815ecd2306e5faec3c300c4af99d9f483e0118665463954fafbfa03147cd39c13b5b81fedf5d865c71ebb6780c0781c15bd267cb7d7631779bdba9970a1d54fad5a7806c39945af8b060302845600d12b704)).1
private def s444 : State := .power 1291933071 2410614864 23 1 2
private def z444 : Certificate := (decode 4096 (inflate 121 0xf1460c0cf0178e62e33c93d9cb2ef7772bbfc103c2e0ace93302b1769930e55056349861a48bc8a27192b29ddd62f98f604581846dbd3078e607ae141c300178675a71132b94518d13823f6bf22bed1b103d821a65ac6a876900f3e30786f305bd5c790ef987a42b6ab98c78f170d8efc1e90aeaae0c78b86c6f7b6f9c071bcb0c29e56f215c1ebb)).1
private def s445 : State := .scan 1291933071 2410614864 31 3
private def z445 : Certificate := (decode 4096 (inflate 117 0x60634e7b1251bc155c2fc33cecb0b63a33e958839be085fdb83c7b637807bee836f4c167573c44a454bd72eaae3c78b86c77e81ab11edd4618f2ac6fe286bf063181b1ebb77626fe3c9895cdebb00504634d2ca1d6ebdd1158797e5533e1111c796b667bb2bcebcab77319e063036b0ae2f5d8cecaaa63d353cf36796daa6f079678128)).1
private def s446 : State := .scan 1291933071 2410614864 19 3
private def z446 : Certificate := (decode 4096 (inflate 136 0x1b0c7a5fd9bc31310a4787532ab01e64c63065f6c463c164006d58218229120364d61de5bc0e0aaf6f9d8783060528074a88d4abd045f8fddcef6aaaddcc770b8d86199fab1bc18c3863d9108e0320c309b21aa555fd802803d817f8c81f7731d18074f0f5c17fcc8051b3f82abd5fd3067d2b12ab02cdee6678318611291186ee5adc5be2218d136ddccc8318c3d0159862b92833c0d5b28)).1
private def s447 : State := .scan 417294381933 822287514720 103 2
private def z447 : Certificate := (decode 4096 (inflate 94 0x60c6eb75e687fbdd4a19f018a1e0aae33ce8c71ddfed986d58216c9eeeb4420c1a8a403007c782b62d20c8418351480600f8fd243ce8c123fcefe55055842a4f54fa87a03055841861978883e6856c164006d59215a8f54061be3258834518dc9f3ccaf0b00650a8504)).1
private def s448 : State := .scan 21962862207 41114375736 37 3
private def z448 : Certificate := (decode 4096 (inflate 54 0x6de1ea3e009eb8cd46f035f9f5b6c61e3c507c75d9f5b2e3c48c51f0955bbb95fd98a3c1e5b6a9bcf17f0656cae2f5dde5ef96fe9ead4f52db553d28)).1
private def s449 : State := .scan 21962862207 41114375736 29 3
private def z449 : Certificate := (decode 4096 (inflate 127 0xf1e29e061eebc576f3b5c6c61806257ccecfa65f1a635a4f030a31835148e3f49dedd5e5f68d881ecd0bbe61e18376008f8c5d53e5ed5c787970a32e9b27ed983c1893cc4b12c6a99d6f215583fb4831ec251f54c16438b67821fe5af187c5fb0061ec11f3e846033e90e6f4f9e9ab7047e1b2b30baa42c8933cd9f07acafee77f855655ae395ca3ce7a5bd803e55)).1
private def s450 : State := .power 75996063 133923048 17 2 3
private def z450 : Certificate := (decode 4096 (inflate 144 0xbbc1aef2b81f7d0e60af0306f1ec0926ee63a1d3d6fd828e74c0c3d6cac3781d758df86049a410d63c2dab3a67c00b1a0b6af6c771606d9806781ab1aef730a7e06ac07e19e2e7552d8fadbb50f0c782c87c228cfce9caf6188f5db3dcc60dde085741dadc063067880dde982bc5edd87c5fb1251bc155c2fc74e6d1a98dcf956339d18376008fffd532999c3a37035803297312c1818cf52c1bcf50564d99d4ab)).1
private def s451 : State := .scan 33210279531 64283063040 37 2
private def z451 : Certificate := (decode 4096 (inflate 117 0x122d3cde1cc60f4c1769f6ea65c2868548ff314d1411bb291e7d80ebc3c0c32fbd9fd913798876533f1689c10bbe60cbbc78074f0f5c17f0377a60ab25bde220cfa4398c3d9215d4fbe078f6c6f00f7de7cad27b750283fd630ae87773321b2798beddd6578b9d3d01559ddba8ca8078f35a5642284563dd972c061e959e6d54f33cb7c8)).1
private def s452 : State := .power 1443925197 2678460960 29 1 2
private def z452 : Certificate := (decode 4096 (inflate 104 0x3a0f84dba4959e158bb67a630435cb4f2e061c1eb2ad6f9dab83d7030e54e5b333e125baed18c1a88e66a0aae37e19e6c0b8b781e7878b853d0579498628cba4af185643bb999238530e54ae6f9daffc267c2537ed0c61f44eb7771aa01e989595ebb063c0c606941585ebb0f0f5df0043ace54ab)).1
private def s453 : State := .scan 1443925197 2678460960 31 3
private def z453 : Certificate := (decode 4096 (inflate 90 0x63c33c06ca3d704ae625a5f3b7967818565585f3b1e3ec552b4a0ac3c8601b1ebb77319e3633cd69667d6cb8c3c30ded69cb7a479e2b9312c2f9dae74186334b1b9fda5ebe3eb65c7b00f78c3d312c570f2ea56bbe848679b3caa667a99d7aeb3db6dad28)).1
private def s454 : State := .scan 27434578743 51024681288 29 3
private def z454 : Certificate := (decode 4096 (inflate 81 0xf0a599e16ad7018f0590f8451bd2182ab50f66678f0c11f03724b9b83cd8cf063034c4bdb33cd6956030f3181aee2f9db3658ae0f1e283953b731c26786326f5bd27b855962d9abc8033ab53e76183d688660f37966d94f2b5df00)).1
private def s455 : State := .power 75996063 133923048 19 2 3
private def z455 : Certificate := (decode 4096 (inflate 131 0x3cd829e79d89bcbaab861ea789681aacc75baf632f75d879e0603181a50c194c47587e94c8e155955b5f083d8498247e321ceb0f5b2eecc3187d13aee1150c56cac2f5d83f448f079bcb75e33a1b4606e13561260b5b9d1818c5577d7db9c3563069bd9e5c28018518c11f0650a08b5b5b8f4b4861b563291b5a321d40865f1795701c1e6d6d2b06031422c1ef5caf5eb61f4ab)).1
private def s456 : State := .scan 1747909449 3214153152 29 3
private def z456 : Certificate := (decode 4096 (inflate 83 0x1d00cf2b93d7606ef2b2b68d77c35834d2cecc32e3a1ba6ccd9a2161bcf088e3d36eee35403d312b2bd760f33a3fc6a76ea31e2ea5627cec1b6f2dd3cad734a0b6c3725ad78f36a97b5af75baa9583d5ebbcbdadbf2a99e7b3dcbd8f44)).1
private def s457 : State := .scan 40201917327 74059445544 29 3
private def z457 : Certificate := (decode 4096 (inflate 61 0x1eeb97f5b0ea1ab0cf015baf2e206c79da527b73b7579f7cb19f087a6f1e5d4ac7b3da5eab0030688d3773057a675be5a44f52c8f9dae74f2ac4f843d379eabd76cfd8f44)).1
private def s458 : State := .scan 75996063 133923048 19 4
private def z458 : Certificate := (decode 4096 (inflate 136 0x2fb3c0da3030f5df092bb79d87831f9657ff6b545e161e0f58029e90c15621f6eaf225b4aa42b1f045ed7e2f68896d1eb342b25ddcc7460625d451bc855613b3318611291186ee5adc1e0c795d93824d0a61cbd56068dab236b3e415dbced723f95abd6c0fdbeaa564e019422b9bd7603037e1b33a61e451b3f58060ceaa64ce9bcb7a216250617d2c5ea607b3d53ccf2db59e6d61e96dad28)).1
private def s459 : State := .power 987948819 1750565556 17 1 3
private def z459 : Certificate := (decode 4096 (inflate 161 0xfb8d046e8f84aadddc678a78187893835d6a37b985d9b1387a13da303019ec2777586acb0ab30db6d58ca0ee0f601ff59edde8bd4bbb803496472a58a0c7b024180e154355bdf0803a795a62830f2a98067552de06de783050f0f8bfc228cf8c95d9729b118febef89c1159518477321f0cd74a7920facccf5d28847a111bcb03003442c079eb18364b461150ccfd56176ea61e2838eeff6d3dc6c7bba1e80c696a9fc33cf959c61b557b193033ee35963ace54ab)).1
private def s460 : State := .scan 18771027561 35011311120 29 3
private def z460 : Certificate := (decode 4096 (inflate 105 0x7bc3c5b925b9ee363dddf937a43640ec99e7a48bc8a272464fa13c336f770c377304b4f17f1e56d7ba1560307ad1b5a0187132b3bd76060f5e159509ace764af07b757b63ba5e15603bd235c6cf3c66956376ea3c3cf6b39829e6ab5a03612f6601a36ab0796daa6060d10cc1e59b59ea587aa79eb5b)).1
private def s461 : State := .power 987948819 1750565556 19 1 3
private def z461 : Certificate := (decode 4096 (inflate 106 0xe9e8e4198e86783daea5ed686f0f9731b54ac1b6f4855ae09b511d36b41c1e86ad07e10070da1aaf926780b3fb4830f0c6c775345ad3c00b131ace5b63fa13c30cbe9e6f589e49c62ea984158569bcb0e5de20f415f8fd6db1d0d3bfa44e327c96bc061a4635d4c11030d37ce0397ab5d5215c5cdf4ab)).1
private def s462 : State := .power 987948819 1750565556 23 1 3
private def z462 : Certificate := (decode 4096 (inflate 106 0x1e1e78032472f559df0908ded69cb6600f02628091830c75e354a4315657a7cec18ab365ee6175cbd56006f2df81282c0c57910dd83e325bdc018f76578689d77060d1116ee66b82accd9faae7107634c4e5e8553022bac3957f8c7ba4963660c899775bf62a9d25260a1acc7b3f561e1ecf756baa86ab)).1
private def s463 : State := .scan 244023358293 455338363200 23 3
private def z463 : Certificate := (decode 4096 (inflate 113 0x171f6906030c5098b2988d5956739d181812bd118a5b0ea04a95a8fc241b1ed194c1f34ac3d8f648c377718f0309cb0c1f0274ca4c140865b97d578444a4461bb95c0eeef0032b7d1945dd7878971850f0b558ce7430d231aea919498f2bb27049861110c689b77091832b6560f37ace580619d54b00c559583da123cb75e)).1
private def s464 : State := .power 5845851 9565932 13 3 4
private def z464 : Certificate := (decode 4096 (inflate 72 0x1b3ea055479607a5b6a95836de599e5ea9e1eb850722a59eac0e3b330e0ec6e3af6e61891cbd56176ea329e5ba4959e2e141c1eb2ac2f9d80d1b5727cec0c8995a5eac079bcad282c3c0f67a56bae5eab)).1
private def s465 : State := .scan 1888209873 3443735520 23 3
private def z465 : Certificate := (decode 4096 (inflate 91 0x3c3d0d60d3576eea1f1a1d40865f179570db63701e3c49e626e94c6df2f733033405b67e453ccc98960674188186eec1af9e53cf1b19e6b4af2f9d878375e99a6280319e9687d6db5830c3c8b8f7c7b6aa8ddcc7553051aea68bdccc7b6f2b43e767aaf1eb44)).1
private def s466 : State := .scan 32099567841 58734822480 23 3
private def z466 : Certificate := (decode 4096 (inflate 89 0x7478306eab31cea470aacaadaf8e60d10f9298b4bd6d733d5e18e869dfd227193e4b4614270d7f131030ddd83291850996ee66062acd9bd23fc6a7c201a509e1eba9563dad2b0074f2b93d77d72db54b030a11d2d69e1eba95627c737959436798dab44)).1
private def s467 : State := .power 5845851 9565932 17 2 4
private def z467 : Certificate := (decode 4096 (inflate 63 0x3cf4de3c3c61fbc8dc2d5c0f6ed111e3da2165de555e7d8df07cd3124c309601b1e8b77478f4adad2b0f018ab2bd3e76064a11e5ba4a7cb00f3796daa607b3d53cde6f2dd55b0)).1
private def s468 : State := .scan 5845851 9565932 17 5
private def z468 : Certificate := (decode 4096 (inflate 59 0xefc3c31c29872f5580def42300c19e5549fb566dba4a18791b6449867492ca00c14374e60b28c7ad10b2f54f079ea8d76baffa79e015578f259b7994cf3d8f4ca65)).1
private def s469 : State := .scan 14211263781 26717648076 37 3
private def z469 : Certificate := (decode 4096 (inflate 66 0x78636c0c1ecf785acfe78b1bcc158cf6eaf0c1f3ebc64b1b7061bf2ac6fe286d6e3c4bc51f002c596acab952ac3c3d41e44ad5c1e3dd07c75ddcfec6f952c5c6d52cb98792833a3cad28)).1
private def s470 : State := .scan 14211263781 26717648076 29 3
private def z470 : Certificate := (decode 4096 (inflate 141 0x36f0623e0d7030cf7c861fb4f12c86cf6a600b131b93043007fda7891fe77fb66019e436470c99e2e0dd8023e31754f9992661c8a970d1bcf95a4f6ea3c79dc888de06ac92c6f2c1e6f48556876ea3c786741878606781ab03e761e0c26783900322704421fd763ce0f5bcb2bfff3927e84058783d607e74ba0fdf033c5993d4155aaf6ea3c3ddcdd87a42ac47b7578781818688580c508b07bd72ac3e55)).1
private def s471 : State := .scan 241591484277 455684331074 31 3
private def z471 : Certificate := (decode 4096 (inflate 102 0x2fcf363a1d606f2dedc067b09ce9867a5b55c195674498f63d8c9735a1e7844db3290c509a3291850734b0ab832471bcb3df1cc6fc45bc60f2b5d4c030ab2b49f8e61f8c473a8601b1ebbb861eb65686b1e02b089db4c123fc2e2ae0c8318e5eac065595b3f55802460cad9583cde941607ba2)).1
private def s472 : State := .scan 15883177167 29686275640 31 3
private def z472 : Certificate := (decode 4096 (inflate 80 0x783224061bc0d8e8cbed1b103d9a158afbe034ce1c0cd0464b9b7b8f0a3e06e49580eee63a62fe3d9fb7ace58061851f0041d3cbbb337878f6c1a6967661b6babd7630b57da0062b5bbe00606050b80f0899987b3f67998f300)).1
private def s473 : State := .scan 19227003939 35623530768 31 3
private def z473 : Certificate := (decode 4096 (inflate 68 0x31c35834d2cece0d279898a5230a117f5b4f2dd24b01893e699b66c4dfe54ab2bb7502830c6696373fb154bfad8850d5a9f3b7d8aab3b85093cb780ac01aeb1ef001aeb3cba99e6fa1279ed28)).1
private def s474 : State := .power 835956693 1484313782 23 1 3
private def z474 : Certificate := (decode 4096 (inflate 122 0x3c3d7018c0dac50ca71107acaad6f8483b1b8ebdb986247c762bdcc2edad2b29c61a696f661891832b65717aeed95962ceaacc780aae6f914f6c03cf5a698dbc030c5595c0fc241d8dc766d9a712f58d696e830652f0ade983b24d0c0f2a961571e5ff8edd9d18c0d2875bbb8d500f4055657e9c6d727d6cb8f12f780aac2f8ed80787b3f63db57cab)).1
private def s475 : State := .scan 835956693 1484313782 19 4
private def z475 : Certificate := (decode 4096 (inflate 119 0x78f0f147832253263aa959752dd253c3360a3f38de8dc0d9398b8b1d1860ca67f2f5b821f65a1861cbbc41e82bf356e0f9d1e37215594e7510dd83e3258303006eab955818edd479e06018b962abb5306185d503b228756efbcbc51e3d70565606746ba967c82cbe954cf40032849e5533cac0146ba966d52c032849e7baa99f2f6f2dd2a55)).1
private def s476 : State := .scan 10867437009 19402101579 23 4
private def z476 : Certificate := (decode 4096 (inflate 89 0x3e31e1872e0f42df92687502196e55a8ecd4e30d34b7b30c062acb781e2621bb0f581c73a61c1e6d6d2b01ddd4083d655adf3b00e0ec6cd9595ebb034a956009601a62f37747ff0d99d55a86b033aae55c6835595667c2031ea563dcbd607aa1b0dab44)).1
private def s477 : State := .power 64304361 106022413 13 2 4
private def z477 : Certificate := (decode 4096 (inflate 91 0x5c59e5543ab0f7492cbbcdfc2d830e75a8619e0f60cba95c9ebb3db18f03171c3636b3abc97f0b1ab8f57b193c5adce8c7818379c75b55c61111ea7a42ac8745430675bc0d628067957188c78b8c3c18d448ff0ac1855986db6ac64b00c8901b26b780ab1f4ab)).1
private def s478 : State := .power 64304361 106022413 17 1 4
private def z478 : Certificate := (decode 4096 (inflate 83 0x1bcb6cf1eb818d3b8e64d584f6ec3d829e85ab17ad878a0e14c3952dee6068daadcedda22f01830a11675a1b6b4a11f0033a3cf0c6ef2bc3e763d2cdb6d52db54df7918af4b5ad7a99d6eaa58035d6476eaf4c7503d2b83e763d2dd55b0)).1
private def s479 : State := .scan 64304361 106022413 13 5
private def z479 : Certificate := (decode 4096 (inflate 105 0x9f679eee2cffbc056f737baf1e2e3c4bdd0eb3e417b5a7f2a959e6cf3c0cdbd2a7ae603c336f09ed763c5577d7dba60de34af53ce8c782c87c228cfce9caf732b962abb538dc0e0abc0fe138b58bb01aad056d498c70aec5f15983a1ac18f0182ab8be762faa958fd2cdf83cf5e0079ea9b6a9bcac55)).1
private def s480 : State := .scan 174714948837 326772237120 23 3
private def z480 : Certificate := (decode 4096 (inflate 128 0x1ebbc78183d8625d9b52ca672c307c24dd2d06521875e2b99ddd5d9cde1c9269dc726256004aeb658a798db6d59a38dddc63cb85003067c256b2931832facf81163cd25067d2271944ca4c18883de23c189423cdfae5ba3e6f9b66d7d8d338746e06bdabfea8a379f3e24d238343237036849a0f41c9bb6746095cc51ba158b8518f5f3c22b66294c4e8480a12f4b75e)).1
private def s481 : State := .scan 9195523623 16338611856 17 4
private def z481 : Certificate := (decode 4096 (inflate 147 0x5de3d752dd7e17df420c2bc3c18364b5b98dd3c30c6b03f77c9ed0254acd89c3d09e3c302265a6faec0d359cb0c1f19364b710038daac1e679f306cccf975146f037e4998112916f742ab11ce98187ad95a62581831d54acd1161ea9f2cb8dbc1861c38183037c650b6b71c2a3f4f84963703c91c2ab2ab6bb751806fc5656e8f0c61eb65637aec0708ad98a5230a117f5b4f2dd24b14f4f6c25eac3dd96accf2a9bcb749)).1
private def s482 : State := .scan 707347971 1167043704 13 5
private def z482 : Certificate := (decode 4096 (inflate 62 0x2a00c7a95878f52c0f4b03d5ed6cced603ac5de552c0f4b6d537de62f68d4c6e42b4c08f67eb171c22232a5697cecf55e1e5d4ad9fda95aea580f4b6d54f0f5de5b6a9bcac55)).1
private def s483 : State := .scan 7780827681 12838277905 13 5
private def z483 : Certificate := (decode 4096 (inflate 47 0x540787976cfd62e173aac3cb3a4980f2ea63ab25eb01e99d572f55801ee83cda1d3cac3d50d59d761fb56eaad8005de5b6a9bcac55)).1
private def s484 : State := .power 117448461 200884572 19 1 3
private def z484 : Certificate := (decode 4096 (inflate 76 0x79c9c6eab23f4dee0f5df8cf4b38aea954f19d319ea68f42a962e31e3d4c1e8552dd563c0c30cf4b8b98dd581f3b3d7cf1351bb98c7bd821fa6f707aec78f53057daa560344d86ee663cdaa8377319f1ad7ad113cab)).1
private def s485 : State := .power 6908733 11160254 17 2 4
private def z485 : Certificate := (decode 4096 (inflate 66 0xebd378f0f6c689b0ddd436f2b5d7718fbd4ae4f5d9e18cf571bba86c36f2dd54ac78b8c18f52ceb430de5687ced2f63a3354aa78de978f52d6b436d647aeea07a5707ced2f63d10ceab)).1
private def s486 : State := .power 531441 797161 13 2 5
private def z486 : Certificate := (decode 4096 (inflate 67 0x1d560f3d50d6ead729607a6f2caf5d8ab0f37b3915d61617ced70a0fc6a7c32a962ef3d9ea86b3652dd7a9e85306885b1f3b5c60c7a9675b2847865de3d2b23d779131d0d66d55ebb5d8ab)).1
private def s487 : State := .scan 531441 797161 7 6
private def z487 : Certificate := (decode 4096 (inflate 45 0x73fa79beee5fb64febc7f89df87f41bf0006f2b3d4b6d6eb96daa61763d780f5a6addeafd67ba986fa5dbc5f6e7559e4ac55)).1
private def s488 : State := .scan 40920957 76527456 43 5
private def z488 : Certificate := (decode 4096 (inflate 54 0x606fb400ac0cbc98dad282c0fc8fcd1ed10b03dd1180607e47e39bde3063da50580f3dd54c75baa9581e7ad6cad386db54ceaa5603cb6d60f2b0f309)).1
private def s489 : State := .scan 40920957 76527456 31 5
private def z489 : Certificate := (decode 4096 (inflate 75 0x1e2b9da5590e746361cbddb3a31b3cf74930bbcaa836f78c78f6d8a3f84c30ccfd7773bf830cf015797cec06e133f1e6294835c7435583c3c78a1aac1fda80b05df914f5d50706183c19ed1f465baeea5bc2d5b28)).1
private def s490 : State := .scan 1499195061 2857025024 37 4
private def z490 : Certificate := (decode 4096 (inflate 67 0xf5c0c7465c43d672b33d77da4187862e15e1ef906360a3c30f36798f64ac030f0c0f763f341e561ee8558180c035c6d52b060f4b3a496180f7560f5d4b07b4a0c07b6a98daa607b3d4b7c8)).1
private def s491 : State := .scan 1789361847 3392717216 43 4
private def z491 : Certificate := (decode 4096 (inflate 79 0x78180f1e9588fbe0c3cdaa5643bb982e30f2a960636a98c3d7c560181e0c31b3e007e94bc18d9b4031b23110f2cf64ac0c03c186367c03ce1879d26221e5bc055603630f2505818bbcaa6303ab67eab9bb6daa5861b6e936d)).1
private def s492 : State := .scan 1982806371 3749845344 43 4
private def z492 : Certificate := (decode 4096 (inflate 79 0xfc4eee9b38578799faaceedd43a19e33f56019e2ea5583078f52b03cb2ef8c980606170af25eab00af0f7494307bc60756e85581807835c6cf8079fef960607b619b401bc1e6780b0c0eb75531e02b00c1edaa67552c1bd02)).1
private def s493 : State := .scan 2079528633 3928409408 47 4
private def z493 : Certificate := (decode 4096 (inflate 68 0x30b8d867898a1d0cf173c0556015e1e67eb061b3caa607addd060170af0f35a601bc1e6780b0c0eb75531e02ac03acdf92d1ea7b2dd73a4b47b4443f0336801e961eeaa58baf22875bab5cb09)).1
private def s494 : State := .scan 48361131 89282032 29 5
private def z494 : Certificate := (decode 4096 (inflate 144 0x3af06e8f2a9c25a7831e24628fb72c4fad970a0c0cf170af0f6d58495c9ebb0f030f6c7433c5cf219ee246e8fb72ac0c075d55c0678942183cac3dd79006f0f2a960c36aa3e006019b65d4ac183dd54c79f2dd06fa580f1e0607bb1ddd655723f1cc61e4a0b0630f5d4bafa583f51eaca930c7ec7e6b6e93e701ff47b442c185de55a21580281e00f67ec30f2ce926019b6dab5b2b030006f3d2b5d4b7560f4b302)).1
private def s495 : State := .scan 1454554017 2754988416 29 4
private def z495 : Certificate := (decode 4096 (inflate 105 0x3c0c0dd060d71b0ef8f9cc0f030f141835c6c3be2b93e76065f818014f2a999ab7ad5c19236b6c53c063d3f24c300db1d0d282e6e01837478326281949850e9e55300ceaad92b24a0c1ba3c196e93878333f60baedcab034df38cf84e200eb36a9607b5b2b4341aec27e1954c36dd24ac0c19b6dab19)).1
private def s496 : State := .scan 1834002891 3443735520 37 4
private def z496 : Certificate := (decode 4096 (inflate 119 0x53c1e838cebc59dc488c71f035f1fb3a61c9c62e14180c7b19e88c5c283018f604560648dadb1430181ae061e726c867bcf95c5f3b030781830a19ea6996c88c3442b99f9a3d84983534230cb6775655b4defaa85c9e70039533caa607addcb1060c6f2379609cea215b2c19e16b0a29bcacf52dd78ac0ca381a26560f5656061a2161eb6d)).1
private def s497 : State := .scan 1960485849 3673317888 37 4
private def z497 : Certificate := (decode 4096 (inflate 103 0x33c0c7863a18783c1bddcaeef5d83e0ec61e440c2bd754857b73b7c447e577747c0c7ab0710c0c0a1aac26f7d565a94f52c7910c0147c1f131033cf95606928c2dec6c79ca5b250664d863d8498c0d470671d594fa1182269e5530db7c8403024f95bc2b24b1bcb66cac308936daba22c0c5df09)).1
private def s498 : State := .scan 63241479 114791184 23 5
private def z498 : Certificate := (decode 4096 (inflate 89 0x793f2b0f765781857a5fdbd4b394355a0ecd0d3c622bc60d0790c2fa56b8dd53d0c061860f2a958afcd9766ce32d864e24461b6960cf21b150621111bd80873a959ee54b08850d8c3d9faaf365806538c34d2b032509ea1aae5f686044cde5ba4af4b75e)).1
private def s499 : State := .scan 69904154817 134688322560 59 3
private def z499 : Certificate := (decode 4096 (inflate 68 0xb8d9f9c603799526a799e42b0ae0f0f6033da2e74f6be2b03cf08e3d4b9e601c6d6f570050d82edd0ac060de568bf1c61a236652cf8020031422cedc0281a21580143acb0019f859b54cf6d)).1
private def s500 : State := .scan 1625678019 3061098240 59 4
private def z500 : Certificate := (decode 4096 (inflate 67 0x440c34d2fee3258f68ca46136b6a01bcac19d78b182d116031422c46d9f0040186886176ba9581ed84bd5938fc5025ec03795a5eac01c6d560fa1181ecf52ccfd6001e01e966db6a98db749)).1
private def s501 : State := .scan 1625678019 3061098240 47 4
private def z501 : Certificate := (decode 4096 (inflate 102 0x319c6f423608b7bef07b1943a3cc2bd4aca460c68995dceeeb4508c0f6ba982191b55bce7511cd3b24c06036b0b9b706006894df380ff0b5ab80c0c0698a7954b0836b0ac199fb00ceaa67c08b1cca1ab59fd30301b585cdbce0072a618f61280938338ee89341b585697ab0611bd84a96328)).1
private def s502 : State := .scan 1625678019 3061098240 31 4
private def z502 : Certificate := (decode 4096 (inflate 123 0x1d3da3019ed173a3c1e67eb9abc18333f55b8dee6171b3e5ef0933c5c3442c540aa581ebaad53e5607cec3c78a1a266e96c41872b783050f035601862e14180c7b0287f796f215607a0ef0bc3a24c6060a1d0cf170a0c0ed2d5baa06b00db1d0c0c0f5e1560c033dc2fcdc896018f52c1be32580f1ed8e86989ba520d71b0f3936433de7cac1fc013f00)).1
private def s503 : State := .scan 63542806047 122443929600 59 3
private def z503 : Certificate := (decode 4096 (inflate 76 0x31b3f38c37acb40618a1161ecf790aac1e0d71c7c0c1b6f485607ba01e96981a9ca1f329036b106d9d0ab29ee594c33f0dc9318180cf849580111cd2ceae06036b0d52d00d1106dbaf1600281a21580143a1ac1eb6d)).1
private def s504 : State := .scan 88140021291 168360403200 47 3
private def z504 : Certificate := (decode 4096 (inflate 109 0x307cb7d760755a6e754861d790b29971850f0b5733fa733c7ba653071831b9286004aeb658a799e7cabe2eec3d0b5633f1da46359cf92db7e9364b0838c2b2ab1ec24b1dc888c6da5663dc28310888dec0439d49c19c755e4b1e588db3e128031e5764b0c44bd6030a1ac1ed2a5803226588998e86ac07959eb6d)).1
private def s505 : State := .scan 2049767937 3826372800 41 4
private def z505 : Certificate := (decode 4096 (inflate 87 0x45b38c75ee061b2f75498c0c08e4a10d1b6f4c1b2f78954b2ac6e495d0fcdc963cb11bacac03018a1160f72f5831d5ba1561f4c0308665764b0ab80e0f596180ffa7baf200c60694181834440f025eac019e9bcf52cbbe12600c53e854441b6dad31)).1
private def s506 : State := .scan 94218643449 179584430080 47 3
private def z506 : Certificate := (decode 4096 (inflate 85 0x1565ae06670e9895dceeef98f6127696feb4458dbe4a5d8c3a4b7b91118ddcb1068646e173dada7ac0008948b7ba15b55c6018d28de06acb7d0d60f6b3a0187079b5b4ac07774800dac2c0c28460a127a02c091cbd60c36ad10b01e6f3d4b75e)).1
private def s507 : State := .scan 2191131243 4081464320 41 4
private def z507 : Certificate := (decode 4096 (inflate 102 0x3c0c3c5000f9655bdcc2860c4acc35a5fd5c0722ded696b5701c8b7b5a5581a3b56561ecf6d59a2022b4e8bdb96757e2444636d2fee2712230db4b06790cd90141886310c06899583d595618060f5a15b4c6eb00452839a58303619b2b5483128479be5eac01c4cceaa59d24b0033d6c03d31)).1
private def s508 : State := .scan 70681653 127545760 31 5
private def z508 : Certificate := (decode 4096 (inflate 106 0x787973a0c3c3170a30183d2bb5ddd1f8ed595818a120cf4b7982dae706601e973810c302735976498c1403db564858185bf48c6b396f710a8856cb35a58a018c1ea1ab742b3752b00d3801c29872a5642284560c5e160608dadd5b3f5653cb6d52b60d812b941583d595606250597795502ef2aaf4b749)).1
private def s509 : State := .scan 70681653 127545760 23 5
private def z509 : Certificate := (decode 4096 (inflate 123 0x3d8797e060fd2eee63af5d4c2930f07928354b41aeb71de90cf5364b69e615ec64b5ad3f9551f9c619e2845673ef8783030b86dad1afe25e2e173af742ad07e119f9c63a1d3cf790adee60618b85787830500f06f955805f5e2b0f1e0c15e1e0c61e838c182bd2c1be55604bf4e0d3b8e66956d37bc464b53b3eaa17209c00f8eb3a499e06b17d2a9be55)).1
private def s510 : State := .scan 76920238899 146932715520 43 3
private def z510 : Certificate := (decode 4096 (inflate 95 0xf030f1401bcac777758b34fa9318c181ecb0ae75bb07c24fd2d184cf1e803183284560655982bd2c1bcf5059e8c19e553bcb4c14860d696181876ec1f023d4b64a0ca430f9058303019f242b4ee15fbbe2d2ae18ba5e1806f2b4c4c60060d1103c01ecfd80f53796dab09)).1
private def s511 : State := .scan 2481298029 4591647360 37 4
private def z511 : Certificate := (decode 4096 (inflate 89 0x67478180d338746e06bdab81a670eba9ca5b359cb0c1f192eee305111bd803106d615af8aca97e8c28790ab91fd3ee44463772f6e23b74bc2ac186176e85581801c2ab2b089d1106db6ae8a8a60304af34ab01c2ab2b00c6c33656060f5d72f558078128)).1
private def s512 : State := .scan 2652422031 4897757184 37 4
private def z512 : Certificate := (decode 4096 (inflate 102 0x2a10618a05197495e30ac87774ae36deb053060c1b69b65a0699c3a37035693f1d129152f6264968c22522debaa06f09342a3f4f849606061a216031422c1eef8b0a548e0dc92feccc12397ac0c6d531db981146f2b67eb01bab6b4b08398e3bac433de06de580320c6397ab2b6836b4a13d28)).1
private def s513 : State := .scan 3720087 6377288 23 6
private def z513 : Certificate := (decode 4096 (inflate 94 0x2ef2aa3cf03147861e6c61e0c1f2df5dcddaa5bf342187494aca4c60ccda18f63d9a1cabeef6a9583eaa6f0f958008b1ee92567aa05d4de56ba96f01e3002831030ddd832960a7b2d1d8601a625ed980c319a67954ac0f2b4a10eb7561ea86acfe80db6d67a994b255)).1
private def s514 : State := .scan 3720087 6377288 17 6
private def z514 : Certificate := (decode 4096 (inflate 81 0x36f0f4f2ee60ba98ebd9fadd78f553aefeeb75e1e5d4af07b751f7918bbc0c7b63a1aebe70f3c0c2bc1f09dddb28b33cb7b8869e962ef801580c3cfe8f4b0f3af20c06d541b59ea5603ab5d4b79f2b47ada7e963ec552c3f4ced5)).1
private def s515 : State := .scan 3720087 6377288 11 6
private def z515 : Certificate := (decode 4096 (inflate 107 0x3dd78f7553dcec7bb2aacef861ba78187bb2bcdab092ba3d761e78d8de06171b0cf74930b9d7b3f60bac7b196fc05ae76ae7de02b38f835df003a7a13da3030f5c2e75783dba8f33acf9058d6d7078f17588e74de7a9c25b9c6f4a0ed2930b8d87f780aac1e0d71d65601b67954c28f2c7fd2ebb07d24ced5)).1
private def s516 : State := .power 531441 797161 7 2 6
private def z516 : Certificate := (decode 4096 (inflate 56 0x3a79e74359da9ea570f3b5df7167d6ddcec7ba18f6d62f3b079fd3d31e02ac33a0c3cb3a49807a806f2b5d4ac1e3d4ac1ea1aac0113e00f5d4ac0f6c254ab)).1
private def s517 : State := .scan 1291933071 2410614864 37 4
private def z517 : Certificate := (decode 4096 (inflate 99 0x5ce833c0c18c3c8848b58565bf365c0fe72bd76780606f0e18c931e06b6c0c1c194b0377a06c3860f60883a73021cc61ec654b2988c94194861f20b06785ab01914d231ace589dc726256952ae66dbe4158f71f9ddbe6d6d403795b3f55c35eb774649418307ad08ad282c0c5df09)).1
private def s518 : State := .scan 1291933071 2410614864 29 4
private def z518 : Certificate := (decode 4096 (inflate 143 0xcf11479d24bfe6ed20c0c060db1d0c0c01802b66d96d2182ea9849c070e060cebc562bbba3f1d8e03e131118ddcb1068445e54ad9faac7b242db1d0f0f631e03d03666adc71f0f06256617548590fd6dc581ae38f87830c387079bd055ddcede61430f4b20fb843ab2f69318181f4e4c44629e9f2b0c168f9f5e32a9948625d12e4181811cab2ac7b093001a1b2b30baa07623795a628060bb67eb79f2ac3e55)).1
private def s519 : State := .scan 33210279531 64283063040 67 3
private def z519 : Certificate := (decode 4096 (inflate 118 0xebcb8b00ceac03ce8de5d6faefae575bf3406d531cb4612a81ab339628dab4dedd87b18f560078f019a037cb40c00a1aadd73a6181f2cab7bd2e5eac57f4c181e552b2ea58a3cbd9d260c00e5eaf57e3a2ec303c05568b9d30e1d313045e5eab834bef0aba618c1912af162732a8bde1611d8e07a02ab066f6b4c00c509067a5837a518c)).1
private def s520 : State := .scan 41873830713 80353828800 61 3
private def z520 : Certificate := (decode 4096 (inflate 85 0x122a5c34628f923e6520cfa439bd21558ce75f3a3c6e42ab29cea21bb0037a7d3ddd87a06aca731a626089a7ac183f987a42f8930c349171ec64bbb89c488c36d2c4ef34ac00d129a56a3cee3837b04e007c759b54ad3801ca98eb3a4a0dad31)).1
private def s521 : State := .scan 41873830713 80353828800 41 3
private def z521 : Certificate := (decode 4096 (inflate 129 0x177e7312f03053cb60fb831b22a0a8d2c029e558f79c6f5d9e06e8f06b8e3e008f8c6b4ce9318e0d22e4a1802ed754155a5f3b00c3cf170a186eae23cea5801a697dbebb9bc2392ed9498030c387030606f8ce221c0c18630ad390f2aba418c58c6da575bbba810eca75e32564bf369d17c931e7cab19ce8c1f3a3caa06c4934ee90c17540d60600c30e5ec75bc855b31)).1
private def s522 : State := .scan 44761681107 85710750720 53 3
private def z522 : Certificate := (decode 4096 (inflate 103 0x31a1117c9303c871968c3e7470618dab243d4b7f5451bc8556137bc4800de56baa42c0aece6d1aa9f3924c30d245c7b19364b61df31ec64e92d92d4ece60b7d65614f2b59cb125067d227193e4b6dfa4635d4c11030d34ad2a58418c140b72b3b9a2300dd561eacd7686b07b4bd82ec7a9587b09)).1
private def s523 : State := .scan 44761681107 85710750720 41 3
private def z523 : Certificate := (decode 4096 (inflate 155 0xd861e18d8c0c37558464c186056d4151c5e4d56db9d0c1810e630f6047596832fac1bbb9652630651e370b55c1a45c943005db3f82b1730061e18d86030c0c67eaf43ceb53c75be0401a98dc2d5c6fc20022f68891eac1330044af8b1430328f2a558301e558217f5a061e180c11ec7a02a38b18ddd5b2960562f8bec0c222f9260790e32d067d21cc61ec91732999c381830f218030c38746e16b0a5ca960630607a02b060a1d54ad754c16328)).1
private def s524 : State := .scan 1443925197 2678460960 41 4
private def z524 : Certificate := (decode 4096 (inflate 96 0x1eb850606034ce1c0cd0464b9b70047e1b2b30baa42c893183791b85b00de56be2b00d479dd2186d58ca4653a58e0dec0c39d48e0dc930f4650875bc0d60600648e54c037959ea5607d0a9a58928c2831030ddcc12d841869a86a796743621850d6eac7b4c500c36f2df2d91)).1
private def s525 : State := .power 75996063 133923048 19 1 4
private def z525 : Certificate := (decode 4096 (inflate 112 0x79b3cfbcd63aa98eac94165def75d9e1e6c079d259be8460dd0c0f8016bcc3c183ce2ec303c0d5a4fc200d867879b050e9e9c87a60ad6f9d83c7bb28f078f7433c180f59a1607f0356af5b07b3c1bc18074f42de5267abe955893187830c7430303cc397000ceaa67956089b7731dd4aca8418610aa1ab1ea56b733e02ab)).1
private def s526 : State := .scan 50689374021 96424594560 37 3
private def z526 : Certificate := (decode 4096 (inflate 120 0x3a31e0603049e54d4b4ed2ce64bd802b10730af6487396c5377378444e485ddb80e454b868de7cad27e1001176183e128306508c7c3591f5b2ef1e41d870eca67dbd0569498312ebec5655035793fa7faa28de7cf8937eb1886d72dd012783ce5860790ab51edd40a32e92bc61590fcdc963cb11bd958860c68de5a3b2f619ee92600c6c3236d)).1
private def s527 : State := .scan 54185192919 102852900864 37 3
private def z527 : Certificate := (decode 4096 (inflate 106 0xe9e79d8bbfe42b0dddcc6a745fb1c376498312ebeb057b24354b4c110dd83e32589dc7326aca7565607be1acdbc788549edcba0fe100722a5c34628f9a3a6d6808948a97b1324b6df364359cc03755879bd215ba7aa995637f0b06030d10c03755df16155fddf15c0f6ea321061a6a1a9e59d0cd97ba2)).1
private def s528 : State := .scan 1747909449 3214153152 29 4
private def z528 : Certificate := (decode 4096 (inflate 89 0x75e1e18e8678b8182bd2b98e5260ac4a956bb9d650036d2b2dddd1760434628f8120019132b06251ce57aec1ed53787cac3c7ba0c0d338746e42c4935be2218d118223acf3862516d30458070aacac2276d403024f283050a8856fc2b294f52b3d4b749)).1
private def s529 : State := .scan 75996063 133923048 29 5
private def z529 : Certificate := (decode 4096 (inflate 77 0x17f1e7d2b10737c10c27e76b8e454b868c51f3474ca461a48beb9d126b7c471e8ca799e06b36f00e14c3952dee76fa156cb03033e58029e55566caf00c55957fd7b3d4b6d52dd95e283034a0d92989d0906d67ad0b80f5)).1
private def s530 : State := .power 5845851 9565932 13 1 5
private def z530 : Certificate := (decode 4096 (inflate 111 0xd9e797033ccf015ba7866d707aec1e063dd25029e9420c3d595580db0787b4a106de56cfd60075606dad284795502ef2b3d4b7492b68c1e1e97b1d587baf2f0f72778b9eda5ad9df9e7160f06186199fab59f84061e3112bc634653077831b92860600e192f5bcc15687c23e954ef603c5d4b17587954ac1f9587d96)).1
private def s531 : State := .scan 99379467 172186776 19 5
private def z531 : Certificate := (decode 4096 (inflate 100 0xb853cab03af25eb171c29879cb1518c1b2605a6952c8e862ea575bf361c03030c67eac181be55057ad999e78304d93caa6f5801e63ed20e1112fd449ab1968ca60e30637250dae5687cec3c942f2a03c0ccfd6f442dd2500f67aa05d67a56ba9583d75c8cf67a56ba9580f2db59ed28)).1
private def s532 : State := .scan 5845851 9565932 17 6
private def z532 : Certificate := (decode 4096 (inflate 105 0x7bb53c0c6dba49581e7b13e1078f697aac0eb177965db3f63d34c00f1eba9560746ba967435603cf6d5303796eaa56079eb5b40079bcf52db54de5b652a96ed803add58f67a959ea6001e451e5543aafc60759b55797183b1b8ecdcc0f25806941585ebb0f4055aeb3c3d6846176bb154b07aa3cac55)).1
private def s533 : State := .scan 835956693 1484313782 23 5
private def z533 : Certificate := (decode 4096 (inflate 54 0xf15c94160f0f679d24c07b6b3cdaa583d8f4b0f5a696006de7a961e6d5479667eb01e3d4ceb36a960f67aa1ab00e9e563dbc60f3796dabe76db59eb5b)).1
private def s534 : State := .scan 64304361 106022413 13 6
private def z534 : Certificate := (decode 4096 (inflate 81 0xf6d183cf6876ea1f800f2cbbe126f1ebf2e79c634a0b17197ac0f1b09533d54b36f00d870ca49c252186187b2de301b18f1282cba958033d3795b3f58000de58d9985d72fd81e986d54a954c01803680b6d5a118e86b01ea54ca55)).1
private def s535 : State := .power 2231520759 4017691440 23 1 3
private def z535 : Certificate := (decode 4096 (inflate 105 0x1b6e6b436d607aec0c7ba495818f38bc8215c92bb4ebec741c9419f489c64f92d876f254abeb96dab1941bbb12f14641f2fa7e1ab88f98aa60b2003a4c10bedf5d8f297df33c155a2f6ea3c0707d26c95a0f6ea321d4247eb9561e3c30e151fa7c24aeef5d8f0333f5ba7a152b9896b66199fb3e54ab)).1
private def s536 : State := .scan 117448461 200884572 19 5
private def z536 : Certificate := (decode 4096 (inflate 94 0x24ef52c6b430675bc055600a12f4c0636f2dd54ad9fb3d0ebd37878f111ba6c9fb9883d0726edbd20e0ec6cd9595ebb034a9561e3c33c7a567aa7a86ab0f2c5cebd76bae5f4356005c6dba1ab03cb7552c1eb42303181ae360d10b7ad78af688587a961ea8f2b3d4ad91)).1
private def s537 : State := .scan 1996623837 3426197978 19 5
private def z537 : Certificate := (decode 4096 (inflate 73 0x1700f5de5647aec78f75e95c1ebb00af1ea561e3d4c6d6952b00e9e79b1e02abebba962e7558f689e76db3caa6176bac7b442c0f5d5595801d0ebeb999d5a9f3b4bd58033d379ea5b6a9603cb75550d9e55)).1
private def s538 : State := .power 531441 797161 13 1 6
private def z538 : Certificate := (decode 4096 (inflate 84 0x3a79e7163cba969731837a62600655959de5580c0ebe3eb6dac0f2db56885ba4a018037e03d4b6d52c1ec54ab00418ceaa59b6e929e56ba96eabfebcdecfb00030f72f6f2dd54de56002269e553796eaa603d57a636b1e9bcb75537958ab)).1
private def s539 : State := .scan 531441 797161 7 7
private def z539 : Certificate := (decode 4096 (inflate 19 0x2df47f2cb9d66d547bb9f87e56bc0f4cb3db64ca55)).1
private def s540 : State := .scan 531441 797161 7 8
private def z540 : Certificate := (decode 4096 (inflate 26 0xe9e7b57250675e5f954c75e99d64ab01b79587bfe87964b2561e4ca55)).1
private def s541 : State := .scan 531441 797161 7 9
private def z541 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s542 : State := .scan 531441 797161 7 10
private def z542 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s543 : State := .scan 531441 797161 7 11
private def z543 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s34.Closed ∧ s227.Closed ∧ s487.Closed ∧ s539.Closed ∧ s540.Closed ∧ s541.Closed ∧ s542.Closed ∧ s543.Closed := by
  have h0 : s0.Closed :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 : s1.Closed :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 : s2.Closed :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 : s3.Closed :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 : s4.Closed :=
    checkCertificate_sound z4 s4 [s1,s2,s3] ⟨h1,⟨h2,⟨h3,True.intro⟩⟩⟩ (by decide +kernel)
  have h5 : s5.Closed :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 : s6.Closed :=
    checkCertificate_sound z6 s6 [s5] ⟨h5,True.intro⟩ (by decide +kernel)
  have h7 : s7.Closed :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 : s8.Closed :=
    checkCertificate_sound z8 s8 [s7,s6,s0,s4] ⟨h7,⟨h6,⟨h0,⟨h4,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h9 : s9.Closed :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 : s10.Closed :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 : s11.Closed :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 : s12.Closed :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 : s13.Closed :=
    checkCertificate_sound z13 s13 [s12] ⟨h12,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)
  have h21 : s21.Closed :=
    checkCertificate_sound z21 s21 [s20,s18,s19,s15,s16,s17] ⟨h20,⟨h18,⟨h19,⟨h15,⟨h16,⟨h17,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h22 : s22.Closed :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 : s23.Closed :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 : s24.Closed :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 : s25.Closed :=
    checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)
  have h26 : s26.Closed :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 : s27.Closed :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 : s28.Closed :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 : s29.Closed :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 : s30.Closed :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 : s31.Closed :=
    checkCertificate_sound z31 s31 [s29,s30] ⟨h29,⟨h30,True.intro⟩⟩ (by decide +kernel)
  have h32 : s32.Closed :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 : s33.Closed :=
    checkCertificate_sound z33 s33 [s32] ⟨h32,True.intro⟩ (by decide +kernel)
  have h34 : s34.Closed :=
    checkCertificate_sound z34 s34 [s33,s8,s14,s13,s9,s10,s11,s21,s26,s24,s25,s22,s23,s28,s27,s31] ⟨h33,⟨h8,⟨h14,⟨h13,⟨h9,⟨h10,⟨h11,⟨h21,⟨h26,⟨h24,⟨h25,⟨h22,⟨h23,⟨h28,⟨h27,⟨h31,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h35 : s35.Closed :=
    checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)
  have h36 : s36.Closed :=
    checkCertificate_sound z36 s36 [s35] ⟨h35,True.intro⟩ (by decide +kernel)
  have h37 : s37.Closed :=
    checkCertificate_sound z37 s37 [s36] ⟨h36,True.intro⟩ (by decide +kernel)
  have h38 : s38.Closed :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 : s39.Closed :=
    checkCertificate_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)
  have h40 : s40.Closed :=
    checkCertificate_sound z40 s40 [s39] ⟨h39,True.intro⟩ (by decide +kernel)
  have h41 : s41.Closed :=
    checkCertificate_sound z41 s41 [s40] ⟨h40,True.intro⟩ (by decide +kernel)
  have h42 : s42.Closed :=
    checkCertificate_sound z42 s42 [s41] ⟨h41,True.intro⟩ (by decide +kernel)
  have h43 : s43.Closed :=
    checkCertificate_sound z43 s43 [s37,s42] ⟨h37,⟨h42,True.intro⟩⟩ (by decide +kernel)
  have h44 : s44.Closed :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 : s45.Closed :=
    checkCertificate_sound z45 s45 [s44] ⟨h44,True.intro⟩ (by decide +kernel)
  have h46 : s46.Closed :=
    checkCertificate_sound z46 s46 [s45] ⟨h45,True.intro⟩ (by decide +kernel)
  have h47 : s47.Closed :=
    checkCertificate_sound z47 s47 [s46] ⟨h46,True.intro⟩ (by decide +kernel)
  have h48 : s48.Closed :=
    checkCertificate_sound z48 s48 [] True.intro (by decide +kernel)
  have h49 : s49.Closed :=
    checkCertificate_sound z49 s49 [s48] ⟨h48,True.intro⟩ (by decide +kernel)
  have h50 : s50.Closed :=
    checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)
  have h51 : s51.Closed :=
    checkCertificate_sound z51 s51 [] True.intro (by decide +kernel)
  have h52 : s52.Closed :=
    checkCertificate_sound z52 s52 [s51] ⟨h51,True.intro⟩ (by decide +kernel)
  have h53 : s53.Closed :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 : s54.Closed :=
    checkCertificate_sound z54 s54 [s53] ⟨h53,True.intro⟩ (by decide +kernel)
  have h55 : s55.Closed :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 : s56.Closed :=
    checkCertificate_sound z56 s56 [] True.intro (by decide +kernel)
  have h57 : s57.Closed :=
    checkCertificate_sound z57 s57 [s55,s56] ⟨h55,⟨h56,True.intro⟩⟩ (by decide +kernel)
  have h58 : s58.Closed :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 : s59.Closed :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 : s60.Closed :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 : s61.Closed :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 : s62.Closed :=
    checkCertificate_sound z62 s62 [s61,s60,s58,s59,s57,s52,s54] ⟨h61,⟨h60,⟨h58,⟨h59,⟨h57,⟨h52,⟨h54,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h63 : s63.Closed :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 : s64.Closed :=
    checkCertificate_sound z64 s64 [s63] ⟨h63,True.intro⟩ (by decide +kernel)
  have h65 : s65.Closed :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 : s66.Closed :=
    checkCertificate_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)
  have h67 : s67.Closed :=
    checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)
  have h68 : s68.Closed :=
    checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)
  have h69 : s69.Closed :=
    checkCertificate_sound z69 s69 [s68] ⟨h68,True.intro⟩ (by decide +kernel)
  have h70 : s70.Closed :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 : s71.Closed :=
    checkCertificate_sound z71 s71 [s70] ⟨h70,True.intro⟩ (by decide +kernel)
  have h72 : s72.Closed :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 : s73.Closed :=
    checkCertificate_sound z73 s73 [] True.intro (by decide +kernel)
  have h74 : s74.Closed :=
    checkCertificate_sound z74 s74 [s73,s72,s71,s69,s66,s67,s64] ⟨h73,⟨h72,⟨h71,⟨h69,⟨h66,⟨h67,⟨h64,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h75 : s75.Closed :=
    checkCertificate_sound z75 s75 [] True.intro (by decide +kernel)
  have h76 : s76.Closed :=
    checkCertificate_sound z76 s76 [] True.intro (by decide +kernel)
  have h77 : s77.Closed :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 : s78.Closed :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 : s79.Closed :=
    checkCertificate_sound z79 s79 [s78,s77] ⟨h78,⟨h77,True.intro⟩⟩ (by decide +kernel)
  have h80 : s80.Closed :=
    checkCertificate_sound z80 s80 [s79,s76,s75] ⟨h79,⟨h76,⟨h75,True.intro⟩⟩⟩ (by decide +kernel)
  have h81 : s81.Closed :=
    checkCertificate_sound z81 s81 [] True.intro (by decide +kernel)
  have h82 : s82.Closed :=
    checkCertificate_sound z82 s82 [s81] ⟨h81,True.intro⟩ (by decide +kernel)
  have h83 : s83.Closed :=
    checkCertificate_sound z83 s83 [s62,s47,s49,s50,s43,s74,s80,s82] ⟨h62,⟨h47,⟨h49,⟨h50,⟨h43,⟨h74,⟨h80,⟨h82,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h84 : s84.Closed :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 : s85.Closed :=
    checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)
  have h86 : s86.Closed :=
    checkCertificate_sound z86 s86 [s85] ⟨h85,True.intro⟩ (by decide +kernel)
  have h87 : s87.Closed :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 : s88.Closed :=
    checkCertificate_sound z88 s88 [s87] ⟨h87,True.intro⟩ (by decide +kernel)
  have h89 : s89.Closed :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 : s90.Closed :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 : s91.Closed :=
    checkCertificate_sound z91 s91 [s88,s89,s90] ⟨h88,⟨h89,⟨h90,True.intro⟩⟩⟩ (by decide +kernel)
  have h92 : s92.Closed :=
    checkCertificate_sound z92 s92 [] True.intro (by decide +kernel)
  have h93 : s93.Closed :=
    checkCertificate_sound z93 s93 [] True.intro (by decide +kernel)
  have h94 : s94.Closed :=
    checkCertificate_sound z94 s94 [s93] ⟨h93,True.intro⟩ (by decide +kernel)
  have h95 : s95.Closed :=
    checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)
  have h96 : s96.Closed :=
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
  have h97 : s97.Closed :=
    checkCertificate_sound z97 s97 [s96,s95,s92,s94] ⟨h96,⟨h95,⟨h92,⟨h94,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h98 : s98.Closed :=
    checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)
  have h99 : s99.Closed :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 : s100.Closed :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 : s101.Closed :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 : s102.Closed :=
    checkCertificate_sound z102 s102 [] True.intro (by decide +kernel)
  have h103 : s103.Closed :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 : s104.Closed :=
    checkCertificate_sound z104 s104 [] True.intro (by decide +kernel)
  have h105 : s105.Closed :=
    checkCertificate_sound z105 s105 [s104,s103,s102] ⟨h104,⟨h103,⟨h102,True.intro⟩⟩⟩ (by decide +kernel)
  have h106 : s106.Closed :=
    checkCertificate_sound z106 s106 [s105,s100,s101,s98,s99] ⟨h105,⟨h100,⟨h101,⟨h98,⟨h99,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h107 : s107.Closed :=
    checkCertificate_sound z107 s107 [] True.intro (by decide +kernel)
  have h108 : s108.Closed :=
    checkCertificate_sound z108 s108 [] True.intro (by decide +kernel)
  have h109 : s109.Closed :=
    checkCertificate_sound z109 s109 [] True.intro (by decide +kernel)
  have h110 : s110.Closed :=
    checkCertificate_sound z110 s110 [] True.intro (by decide +kernel)
  have h111 : s111.Closed :=
    checkCertificate_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)
  have h112 : s112.Closed :=
    checkCertificate_sound z112 s112 [s97,s91,s84,s86,s106,s109,s108,s107,s111] ⟨h97,⟨h91,⟨h84,⟨h86,⟨h106,⟨h109,⟨h108,⟨h107,⟨h111,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h113 : s113.Closed :=
    checkCertificate_sound z113 s113 [] True.intro (by decide +kernel)
  have h114 : s114.Closed :=
    checkCertificate_sound z114 s114 [] True.intro (by decide +kernel)
  have h115 : s115.Closed :=
    checkCertificate_sound z115 s115 [] True.intro (by decide +kernel)
  have h116 : s116.Closed :=
    checkCertificate_sound z116 s116 [] True.intro (by decide +kernel)
  have h117 : s117.Closed :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 : s118.Closed :=
    checkCertificate_sound z118 s118 [] True.intro (by decide +kernel)
  have h119 : s119.Closed :=
    checkCertificate_sound z119 s119 [] True.intro (by decide +kernel)
  have h120 : s120.Closed :=
    checkCertificate_sound z120 s120 [s118,s116,s117,s119] ⟨h118,⟨h116,⟨h117,⟨h119,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h121 : s121.Closed :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 : s122.Closed :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 : s123.Closed :=
    checkCertificate_sound z123 s123 [s121,s122] ⟨h121,⟨h122,True.intro⟩⟩ (by decide +kernel)
  have h124 : s124.Closed :=
    checkCertificate_sound z124 s124 [s123,s115,s113,s114,s120] ⟨h123,⟨h115,⟨h113,⟨h114,⟨h120,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h125 : s125.Closed :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 : s126.Closed :=
    checkCertificate_sound z126 s126 [s125] ⟨h125,True.intro⟩ (by decide +kernel)
  have h127 : s127.Closed :=
    checkCertificate_sound z127 s127 [s126] ⟨h126,True.intro⟩ (by decide +kernel)
  have h128 : s128.Closed :=
    checkCertificate_sound z128 s128 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z135 s135 [] True.intro (by decide +kernel)
  have h136 : s136.Closed :=
    checkCertificate_sound z136 s136 [s135,s134,s133,s132] ⟨h135,⟨h134,⟨h133,⟨h132,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h137 : s137.Closed :=
    checkCertificate_sound z137 s137 [s136,s131,s128,s129] ⟨h136,⟨h131,⟨h128,⟨h129,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h138 : s138.Closed :=
    checkCertificate_sound z138 s138 [] True.intro (by decide +kernel)
  have h139 : s139.Closed :=
    checkCertificate_sound z139 s139 [] True.intro (by decide +kernel)
  have h140 : s140.Closed :=
    checkCertificate_sound z140 s140 [s139] ⟨h139,True.intro⟩ (by decide +kernel)
  have h141 : s141.Closed :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 : s142.Closed :=
    checkCertificate_sound z142 s142 [s140,s138,s141] ⟨h140,⟨h138,⟨h141,True.intro⟩⟩⟩ (by decide +kernel)
  have h143 : s143.Closed :=
    checkCertificate_sound z143 s143 [] True.intro (by decide +kernel)
  have h144 : s144.Closed :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 : s145.Closed :=
    checkCertificate_sound z145 s145 [] True.intro (by decide +kernel)
  have h146 : s146.Closed :=
    checkCertificate_sound z146 s146 [] True.intro (by decide +kernel)
  have h147 : s147.Closed :=
    checkCertificate_sound z147 s147 [] True.intro (by decide +kernel)
  have h148 : s148.Closed :=
    checkCertificate_sound z148 s148 [] True.intro (by decide +kernel)
  have h149 : s149.Closed :=
    checkCertificate_sound z149 s149 [] True.intro (by decide +kernel)
  have h150 : s150.Closed :=
    checkCertificate_sound z150 s150 [s149,s148] ⟨h149,⟨h148,True.intro⟩⟩ (by decide +kernel)
  have h151 : s151.Closed :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 : s152.Closed :=
    checkCertificate_sound z152 s152 [s146,s145,s144,s143,s150,s147,s151] ⟨h146,⟨h145,⟨h144,⟨h143,⟨h150,⟨h147,⟨h151,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h153 : s153.Closed :=
    checkCertificate_sound z153 s153 [] True.intro (by decide +kernel)
  have h154 : s154.Closed :=
    checkCertificate_sound z154 s154 [s153] ⟨h153,True.intro⟩ (by decide +kernel)
  have h155 : s155.Closed :=
    checkCertificate_sound z155 s155 [] True.intro (by decide +kernel)
  have h156 : s156.Closed :=
    checkCertificate_sound z156 s156 [] True.intro (by decide +kernel)
  have h157 : s157.Closed :=
    checkCertificate_sound z157 s157 [s156,s155] ⟨h156,⟨h155,True.intro⟩⟩ (by decide +kernel)
  have h158 : s158.Closed :=
    checkCertificate_sound z158 s158 [] True.intro (by decide +kernel)
  have h159 : s159.Closed :=
    checkCertificate_sound z159 s159 [s158,s154,s157] ⟨h158,⟨h154,⟨h157,True.intro⟩⟩⟩ (by decide +kernel)
  have h160 : s160.Closed :=
    checkCertificate_sound z160 s160 [] True.intro (by decide +kernel)
  have h161 : s161.Closed :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 : s162.Closed :=
    checkCertificate_sound z162 s162 [] True.intro (by decide +kernel)
  have h163 : s163.Closed :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 : s164.Closed :=
    checkCertificate_sound z164 s164 [] True.intro (by decide +kernel)
  have h165 : s165.Closed :=
    checkCertificate_sound z165 s165 [] True.intro (by decide +kernel)
  have h166 : s166.Closed :=
    checkCertificate_sound z166 s166 [s165,s164,s163] ⟨h165,⟨h164,⟨h163,True.intro⟩⟩⟩ (by decide +kernel)
  have h167 : s167.Closed :=
    checkCertificate_sound z167 s167 [s166,s162,s161] ⟨h166,⟨h162,⟨h161,True.intro⟩⟩⟩ (by decide +kernel)
  have h168 : s168.Closed :=
    checkCertificate_sound z168 s168 [s167,s160] ⟨h167,⟨h160,True.intro⟩⟩ (by decide +kernel)
  have h169 : s169.Closed :=
    checkCertificate_sound z169 s169 [] True.intro (by decide +kernel)
  have h170 : s170.Closed :=
    checkCertificate_sound z170 s170 [s169] ⟨h169,True.intro⟩ (by decide +kernel)
  have h171 : s171.Closed :=
    checkCertificate_sound z171 s171 [] True.intro (by decide +kernel)
  have h172 : s172.Closed :=
    checkCertificate_sound z172 s172 [s171] ⟨h171,True.intro⟩ (by decide +kernel)
  have h173 : s173.Closed :=
    checkCertificate_sound z173 s173 [] True.intro (by decide +kernel)
  have h174 : s174.Closed :=
    checkCertificate_sound z174 s174 [] True.intro (by decide +kernel)
  have h175 : s175.Closed :=
    checkCertificate_sound z175 s175 [] True.intro (by decide +kernel)
  have h176 : s176.Closed :=
    checkCertificate_sound z176 s176 [] True.intro (by decide +kernel)
  have h177 : s177.Closed :=
    checkCertificate_sound z177 s177 [s176,s175,s174,s173] ⟨h176,⟨h175,⟨h174,⟨h173,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h178 : s178.Closed :=
    checkCertificate_sound z178 s178 [] True.intro (by decide +kernel)
  have h179 : s179.Closed :=
    checkCertificate_sound z179 s179 [s178] ⟨h178,True.intro⟩ (by decide +kernel)
  have h180 : s180.Closed :=
    checkCertificate_sound z180 s180 [s177,s172,s179] ⟨h177,⟨h172,⟨h179,True.intro⟩⟩⟩ (by decide +kernel)
  have h181 : s181.Closed :=
    checkCertificate_sound z181 s181 [] True.intro (by decide +kernel)
  have h182 : s182.Closed :=
    checkCertificate_sound z182 s182 [] True.intro (by decide +kernel)
  have h183 : s183.Closed :=
    checkCertificate_sound z183 s183 [] True.intro (by decide +kernel)
  have h184 : s184.Closed :=
    checkCertificate_sound z184 s184 [] True.intro (by decide +kernel)
  have h185 : s185.Closed :=
    checkCertificate_sound z185 s185 [s184] ⟨h184,True.intro⟩ (by decide +kernel)
  have h186 : s186.Closed :=
    checkCertificate_sound z186 s186 [s183,s182,s181,s185] ⟨h183,⟨h182,⟨h181,⟨h185,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h187 : s187.Closed :=
    checkCertificate_sound z187 s187 [] True.intro (by decide +kernel)
  have h188 : s188.Closed :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  have h189 : s189.Closed :=
    checkCertificate_sound z189 s189 [] True.intro (by decide +kernel)
  have h190 : s190.Closed :=
    checkCertificate_sound z190 s190 [] True.intro (by decide +kernel)
  have h191 : s191.Closed :=
    checkCertificate_sound z191 s191 [s190,s188,s187,s189,s186,s180,s168,s170] ⟨h190,⟨h188,⟨h187,⟨h189,⟨h186,⟨h180,⟨h168,⟨h170,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h192 : s192.Closed :=
    checkCertificate_sound z192 s192 [] True.intro (by decide +kernel)
  have h193 : s193.Closed :=
    checkCertificate_sound z193 s193 [] True.intro (by decide +kernel)
  have h194 : s194.Closed :=
    checkCertificate_sound z194 s194 [] True.intro (by decide +kernel)
  have h195 : s195.Closed :=
    checkCertificate_sound z195 s195 [s194] ⟨h194,True.intro⟩ (by decide +kernel)
  have h196 : s196.Closed :=
    checkCertificate_sound z196 s196 [s195,s193,s192] ⟨h195,⟨h193,⟨h192,True.intro⟩⟩⟩ (by decide +kernel)
  have h197 : s197.Closed :=
    checkCertificate_sound z197 s197 [] True.intro (by decide +kernel)
  have h198 : s198.Closed :=
    checkCertificate_sound z198 s198 [s197] ⟨h197,True.intro⟩ (by decide +kernel)
  have h199 : s199.Closed :=
    checkCertificate_sound z199 s199 [] True.intro (by decide +kernel)
  have h200 : s200.Closed :=
    checkCertificate_sound z200 s200 [] True.intro (by decide +kernel)
  have h201 : s201.Closed :=
    checkCertificate_sound z201 s201 [s200] ⟨h200,True.intro⟩ (by decide +kernel)
  have h202 : s202.Closed :=
    checkCertificate_sound z202 s202 [] True.intro (by decide +kernel)
  have h203 : s203.Closed :=
    checkCertificate_sound z203 s203 [] True.intro (by decide +kernel)
  have h204 : s204.Closed :=
    checkCertificate_sound z204 s204 [s203] ⟨h203,True.intro⟩ (by decide +kernel)
  have h205 : s205.Closed :=
    checkCertificate_sound z205 s205 [s204,s201,s202,s198,s199] ⟨h204,⟨h201,⟨h202,⟨h198,⟨h199,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h206 : s206.Closed :=
    checkCertificate_sound z206 s206 [] True.intro (by decide +kernel)
  have h207 : s207.Closed :=
    checkCertificate_sound z207 s207 [] True.intro (by decide +kernel)
  have h208 : s208.Closed :=
    checkCertificate_sound z208 s208 [] True.intro (by decide +kernel)
  have h209 : s209.Closed :=
    checkCertificate_sound z209 s209 [] True.intro (by decide +kernel)
  have h210 : s210.Closed :=
    checkCertificate_sound z210 s210 [s159,s152,s137,s127,s142,s191,s205,s196,s208,s207,s206,s209] ⟨h159,⟨h152,⟨h137,⟨h127,⟨h142,⟨h191,⟨h205,⟨h196,⟨h208,⟨h207,⟨h206,⟨h209,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h211 : s211.Closed :=
    checkCertificate_sound z211 s211 [] True.intro (by decide +kernel)
  have h212 : s212.Closed :=
    checkCertificate_sound z212 s212 [] True.intro (by decide +kernel)
  have h213 : s213.Closed :=
    checkCertificate_sound z213 s213 [] True.intro (by decide +kernel)
  have h214 : s214.Closed :=
    checkCertificate_sound z214 s214 [] True.intro (by decide +kernel)
  have h215 : s215.Closed :=
    checkCertificate_sound z215 s215 [] True.intro (by decide +kernel)
  have h216 : s216.Closed :=
    checkCertificate_sound z216 s216 [s212,s211,s214,s213,s215] ⟨h212,⟨h211,⟨h214,⟨h213,⟨h215,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h217 : s217.Closed :=
    checkCertificate_sound z217 s217 [] True.intro (by decide +kernel)
  have h218 : s218.Closed :=
    checkCertificate_sound z218 s218 [] True.intro (by decide +kernel)
  have h219 : s219.Closed :=
    checkCertificate_sound z219 s219 [] True.intro (by decide +kernel)
  have h220 : s220.Closed :=
    checkCertificate_sound z220 s220 [] True.intro (by decide +kernel)
  have h221 : s221.Closed :=
    checkCertificate_sound z221 s221 [] True.intro (by decide +kernel)
  have h222 : s222.Closed :=
    checkCertificate_sound z222 s222 [] True.intro (by decide +kernel)
  have h223 : s223.Closed :=
    checkCertificate_sound z223 s223 [s221,s222] ⟨h221,⟨h222,True.intro⟩⟩ (by decide +kernel)
  have h224 : s224.Closed :=
    checkCertificate_sound z224 s224 [] True.intro (by decide +kernel)
  have h225 : s225.Closed :=
    checkCertificate_sound z225 s225 [s224] ⟨h224,True.intro⟩ (by decide +kernel)
  have h226 : s226.Closed :=
    checkCertificate_sound z226 s226 [s216,s218,s217,s219,s220,s223,s225] ⟨h216,⟨h218,⟨h217,⟨h219,⟨h220,⟨h223,⟨h225,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h227 : s227.Closed :=
    checkCertificate_sound z227 s227 [s226,s124,s112,s83,s210] ⟨h226,⟨h124,⟨h112,⟨h83,⟨h210,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h228 : s228.Closed :=
    checkCertificate_sound z228 s228 [] True.intro (by decide +kernel)
  have h229 : s229.Closed :=
    checkCertificate_sound z229 s229 [] True.intro (by decide +kernel)
  have h230 : s230.Closed :=
    checkCertificate_sound z230 s230 [] True.intro (by decide +kernel)
  have h231 : s231.Closed :=
    checkCertificate_sound z231 s231 [] True.intro (by decide +kernel)
  have h232 : s232.Closed :=
    checkCertificate_sound z232 s232 [s231] ⟨h231,True.intro⟩ (by decide +kernel)
  have h233 : s233.Closed :=
    checkCertificate_sound z233 s233 [s232] ⟨h232,True.intro⟩ (by decide +kernel)
  have h234 : s234.Closed :=
    checkCertificate_sound z234 s234 [s233,s230,s229] ⟨h233,⟨h230,⟨h229,True.intro⟩⟩⟩ (by decide +kernel)
  have h235 : s235.Closed :=
    checkCertificate_sound z235 s235 [s234,s228] ⟨h234,⟨h228,True.intro⟩⟩ (by decide +kernel)
  have h236 : s236.Closed :=
    checkCertificate_sound z236 s236 [s235] ⟨h235,True.intro⟩ (by decide +kernel)
  have h237 : s237.Closed :=
    checkCertificate_sound z237 s237 [s236] ⟨h236,True.intro⟩ (by decide +kernel)
  have h238 : s238.Closed :=
    checkCertificate_sound z238 s238 [] True.intro (by decide +kernel)
  have h239 : s239.Closed :=
    checkCertificate_sound z239 s239 [] True.intro (by decide +kernel)
  have h240 : s240.Closed :=
    checkCertificate_sound z240 s240 [] True.intro (by decide +kernel)
  have h241 : s241.Closed :=
    checkCertificate_sound z241 s241 [s240] ⟨h240,True.intro⟩ (by decide +kernel)
  have h242 : s242.Closed :=
    checkCertificate_sound z242 s242 [] True.intro (by decide +kernel)
  have h243 : s243.Closed :=
    checkCertificate_sound z243 s243 [] True.intro (by decide +kernel)
  have h244 : s244.Closed :=
    checkCertificate_sound z244 s244 [s243] ⟨h243,True.intro⟩ (by decide +kernel)
  have h245 : s245.Closed :=
    checkCertificate_sound z245 s245 [] True.intro (by decide +kernel)
  have h246 : s246.Closed :=
    checkCertificate_sound z246 s246 [] True.intro (by decide +kernel)
  have h247 : s247.Closed :=
    checkCertificate_sound z247 s247 [s246] ⟨h246,True.intro⟩ (by decide +kernel)
  have h248 : s248.Closed :=
    checkCertificate_sound z248 s248 [s247,s245] ⟨h247,⟨h245,True.intro⟩⟩ (by decide +kernel)
  have h249 : s249.Closed :=
    checkCertificate_sound z249 s249 [s248,s244,s242,s241,s239] ⟨h248,⟨h244,⟨h242,⟨h241,⟨h239,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h250 : s250.Closed :=
    checkCertificate_sound z250 s250 [] True.intro (by decide +kernel)
  have h251 : s251.Closed :=
    checkCertificate_sound z251 s251 [] True.intro (by decide +kernel)
  have h252 : s252.Closed :=
    checkCertificate_sound z252 s252 [] True.intro (by decide +kernel)
  have h253 : s253.Closed :=
    checkCertificate_sound z253 s253 [] True.intro (by decide +kernel)
  have h254 : s254.Closed :=
    checkCertificate_sound z254 s254 [] True.intro (by decide +kernel)
  have h255 : s255.Closed :=
    checkCertificate_sound z255 s255 [] True.intro (by decide +kernel)
  have h256 : s256.Closed :=
    checkCertificate_sound z256 s256 [] True.intro (by decide +kernel)
  have h257 : s257.Closed :=
    checkCertificate_sound z257 s257 [s256,s255,s254,s253] ⟨h256,⟨h255,⟨h254,⟨h253,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h258 : s258.Closed :=
    checkCertificate_sound z258 s258 [] True.intro (by decide +kernel)
  have h259 : s259.Closed :=
    checkCertificate_sound z259 s259 [s257,s252,s251,s250,s258] ⟨h257,⟨h252,⟨h251,⟨h250,⟨h258,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h260 : s260.Closed :=
    checkCertificate_sound z260 s260 [] True.intro (by decide +kernel)
  have h261 : s261.Closed :=
    checkCertificate_sound z261 s261 [s260] ⟨h260,True.intro⟩ (by decide +kernel)
  have h262 : s262.Closed :=
    checkCertificate_sound z262 s262 [] True.intro (by decide +kernel)
  have h263 : s263.Closed :=
    checkCertificate_sound z263 s263 [] True.intro (by decide +kernel)
  have h264 : s264.Closed :=
    checkCertificate_sound z264 s264 [s263] ⟨h263,True.intro⟩ (by decide +kernel)
  have h265 : s265.Closed :=
    checkCertificate_sound z265 s265 [] True.intro (by decide +kernel)
  have h266 : s266.Closed :=
    checkCertificate_sound z266 s266 [] True.intro (by decide +kernel)
  have h267 : s267.Closed :=
    checkCertificate_sound z267 s267 [] True.intro (by decide +kernel)
  have h268 : s268.Closed :=
    checkCertificate_sound z268 s268 [s267] ⟨h267,True.intro⟩ (by decide +kernel)
  have h269 : s269.Closed :=
    checkCertificate_sound z269 s269 [s268,s266] ⟨h268,⟨h266,True.intro⟩⟩ (by decide +kernel)
  have h270 : s270.Closed :=
    checkCertificate_sound z270 s270 [s269,s265,s264,s262] ⟨h269,⟨h265,⟨h264,⟨h262,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h271 : s271.Closed :=
    checkCertificate_sound z271 s271 [] True.intro (by decide +kernel)
  have h272 : s272.Closed :=
    checkCertificate_sound z272 s272 [s270,s261,s271] ⟨h270,⟨h261,⟨h271,True.intro⟩⟩⟩ (by decide +kernel)
  have h273 : s273.Closed :=
    checkCertificate_sound z273 s273 [] True.intro (by decide +kernel)
  have h274 : s274.Closed :=
    checkCertificate_sound z274 s274 [] True.intro (by decide +kernel)
  have h275 : s275.Closed :=
    checkCertificate_sound z275 s275 [] True.intro (by decide +kernel)
  have h276 : s276.Closed :=
    checkCertificate_sound z276 s276 [s275] ⟨h275,True.intro⟩ (by decide +kernel)
  have h277 : s277.Closed :=
    checkCertificate_sound z277 s277 [s276,s274,s273] ⟨h276,⟨h274,⟨h273,True.intro⟩⟩⟩ (by decide +kernel)
  have h278 : s278.Closed :=
    checkCertificate_sound z278 s278 [s277] ⟨h277,True.intro⟩ (by decide +kernel)
  have h279 : s279.Closed :=
    checkCertificate_sound z279 s279 [] True.intro (by decide +kernel)
  have h280 : s280.Closed :=
    checkCertificate_sound z280 s280 [] True.intro (by decide +kernel)
  have h281 : s281.Closed :=
    checkCertificate_sound z281 s281 [] True.intro (by decide +kernel)
  have h282 : s282.Closed :=
    checkCertificate_sound z282 s282 [] True.intro (by decide +kernel)
  have h283 : s283.Closed :=
    checkCertificate_sound z283 s283 [] True.intro (by decide +kernel)
  have h284 : s284.Closed :=
    checkCertificate_sound z284 s284 [] True.intro (by decide +kernel)
  have h285 : s285.Closed :=
    checkCertificate_sound z285 s285 [s284,s283,s281,s282] ⟨h284,⟨h283,⟨h281,⟨h282,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h286 : s286.Closed :=
    checkCertificate_sound z286 s286 [s285,s279,s280,s278,s272,s259,s249,s238] ⟨h285,⟨h279,⟨h280,⟨h278,⟨h272,⟨h259,⟨h249,⟨h238,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h287 : s287.Closed :=
    checkCertificate_sound z287 s287 [] True.intro (by decide +kernel)
  have h288 : s288.Closed :=
    checkCertificate_sound z288 s288 [] True.intro (by decide +kernel)
  have h289 : s289.Closed :=
    checkCertificate_sound z289 s289 [s288] ⟨h288,True.intro⟩ (by decide +kernel)
  have h290 : s290.Closed :=
    checkCertificate_sound z290 s290 [] True.intro (by decide +kernel)
  have h291 : s291.Closed :=
    checkCertificate_sound z291 s291 [s290] ⟨h290,True.intro⟩ (by decide +kernel)
  have h292 : s292.Closed :=
    checkCertificate_sound z292 s292 [] True.intro (by decide +kernel)
  have h293 : s293.Closed :=
    checkCertificate_sound z293 s293 [s292] ⟨h292,True.intro⟩ (by decide +kernel)
  have h294 : s294.Closed :=
    checkCertificate_sound z294 s294 [] True.intro (by decide +kernel)
  have h295 : s295.Closed :=
    checkCertificate_sound z295 s295 [] True.intro (by decide +kernel)
  have h296 : s296.Closed :=
    checkCertificate_sound z296 s296 [] True.intro (by decide +kernel)
  have h297 : s297.Closed :=
    checkCertificate_sound z297 s297 [s296,s295,s294,s293,s291] ⟨h296,⟨h295,⟨h294,⟨h293,⟨h291,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h298 : s298.Closed :=
    checkCertificate_sound z298 s298 [s297,s289,s287] ⟨h297,⟨h289,⟨h287,True.intro⟩⟩⟩ (by decide +kernel)
  have h299 : s299.Closed :=
    checkCertificate_sound z299 s299 [s286,s237,s298] ⟨h286,⟨h237,⟨h298,True.intro⟩⟩⟩ (by decide +kernel)
  have h300 : s300.Closed :=
    checkCertificate_sound z300 s300 [] True.intro (by decide +kernel)
  have h301 : s301.Closed :=
    checkCertificate_sound z301 s301 [] True.intro (by decide +kernel)
  have h302 : s302.Closed :=
    checkCertificate_sound z302 s302 [] True.intro (by decide +kernel)
  have h303 : s303.Closed :=
    checkCertificate_sound z303 s303 [s302] ⟨h302,True.intro⟩ (by decide +kernel)
  have h304 : s304.Closed :=
    checkCertificate_sound z304 s304 [s303,s301,s300] ⟨h303,⟨h301,⟨h300,True.intro⟩⟩⟩ (by decide +kernel)
  have h305 : s305.Closed :=
    checkCertificate_sound z305 s305 [] True.intro (by decide +kernel)
  have h306 : s306.Closed :=
    checkCertificate_sound z306 s306 [s305] ⟨h305,True.intro⟩ (by decide +kernel)
  have h307 : s307.Closed :=
    checkCertificate_sound z307 s307 [] True.intro (by decide +kernel)
  have h308 : s308.Closed :=
    checkCertificate_sound z308 s308 [] True.intro (by decide +kernel)
  have h309 : s309.Closed :=
    checkCertificate_sound z309 s309 [s308] ⟨h308,True.intro⟩ (by decide +kernel)
  have h310 : s310.Closed :=
    checkCertificate_sound z310 s310 [] True.intro (by decide +kernel)
  have h311 : s311.Closed :=
    checkCertificate_sound z311 s311 [] True.intro (by decide +kernel)
  have h312 : s312.Closed :=
    checkCertificate_sound z312 s312 [] True.intro (by decide +kernel)
  have h313 : s313.Closed :=
    checkCertificate_sound z313 s313 [] True.intro (by decide +kernel)
  have h314 : s314.Closed :=
    checkCertificate_sound z314 s314 [s313] ⟨h313,True.intro⟩ (by decide +kernel)
  have h315 : s315.Closed :=
    checkCertificate_sound z315 s315 [s314,s312,s311] ⟨h314,⟨h312,⟨h311,True.intro⟩⟩⟩ (by decide +kernel)
  have h316 : s316.Closed :=
    checkCertificate_sound z316 s316 [s315,s310,s309] ⟨h315,⟨h310,⟨h309,True.intro⟩⟩⟩ (by decide +kernel)
  have h317 : s317.Closed :=
    checkCertificate_sound z317 s317 [s316,s307,s306] ⟨h316,⟨h307,⟨h306,True.intro⟩⟩⟩ (by decide +kernel)
  have h318 : s318.Closed :=
    checkCertificate_sound z318 s318 [s317] ⟨h317,True.intro⟩ (by decide +kernel)
  have h319 : s319.Closed :=
    checkCertificate_sound z319 s319 [] True.intro (by decide +kernel)
  have h320 : s320.Closed :=
    checkCertificate_sound z320 s320 [s319] ⟨h319,True.intro⟩ (by decide +kernel)
  have h321 : s321.Closed :=
    checkCertificate_sound z321 s321 [] True.intro (by decide +kernel)
  have h322 : s322.Closed :=
    checkCertificate_sound z322 s322 [] True.intro (by decide +kernel)
  have h323 : s323.Closed :=
    checkCertificate_sound z323 s323 [] True.intro (by decide +kernel)
  have h324 : s324.Closed :=
    checkCertificate_sound z324 s324 [] True.intro (by decide +kernel)
  have h325 : s325.Closed :=
    checkCertificate_sound z325 s325 [s324] ⟨h324,True.intro⟩ (by decide +kernel)
  have h326 : s326.Closed :=
    checkCertificate_sound z326 s326 [s325,s323,s322,s321,s320] ⟨h325,⟨h323,⟨h322,⟨h321,⟨h320,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h327 : s327.Closed :=
    checkCertificate_sound z327 s327 [] True.intro (by decide +kernel)
  have h328 : s328.Closed :=
    checkCertificate_sound z328 s328 [s327] ⟨h327,True.intro⟩ (by decide +kernel)
  have h329 : s329.Closed :=
    checkCertificate_sound z329 s329 [s326,s328] ⟨h326,⟨h328,True.intro⟩⟩ (by decide +kernel)
  have h330 : s330.Closed :=
    checkCertificate_sound z330 s330 [] True.intro (by decide +kernel)
  have h331 : s331.Closed :=
    checkCertificate_sound z331 s331 [] True.intro (by decide +kernel)
  have h332 : s332.Closed :=
    checkCertificate_sound z332 s332 [] True.intro (by decide +kernel)
  have h333 : s333.Closed :=
    checkCertificate_sound z333 s333 [] True.intro (by decide +kernel)
  have h334 : s334.Closed :=
    checkCertificate_sound z334 s334 [] True.intro (by decide +kernel)
  have h335 : s335.Closed :=
    checkCertificate_sound z335 s335 [s334] ⟨h334,True.intro⟩ (by decide +kernel)
  have h336 : s336.Closed :=
    checkCertificate_sound z336 s336 [s335,s333,s332,s331,s330] ⟨h335,⟨h333,⟨h332,⟨h331,⟨h330,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h337 : s337.Closed :=
    checkCertificate_sound z337 s337 [] True.intro (by decide +kernel)
  have h338 : s338.Closed :=
    checkCertificate_sound z338 s338 [] True.intro (by decide +kernel)
  have h339 : s339.Closed :=
    checkCertificate_sound z339 s339 [] True.intro (by decide +kernel)
  have h340 : s340.Closed :=
    checkCertificate_sound z340 s340 [] True.intro (by decide +kernel)
  have h341 : s341.Closed :=
    checkCertificate_sound z341 s341 [] True.intro (by decide +kernel)
  have h342 : s342.Closed :=
    checkCertificate_sound z342 s342 [s341,s340,s339,s338] ⟨h341,⟨h340,⟨h339,⟨h338,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h343 : s343.Closed :=
    checkCertificate_sound z343 s343 [] True.intro (by decide +kernel)
  have h344 : s344.Closed :=
    checkCertificate_sound z344 s344 [] True.intro (by decide +kernel)
  have h345 : s345.Closed :=
    checkCertificate_sound z345 s345 [] True.intro (by decide +kernel)
  have h346 : s346.Closed :=
    checkCertificate_sound z346 s346 [] True.intro (by decide +kernel)
  have h347 : s347.Closed :=
    checkCertificate_sound z347 s347 [s346] ⟨h346,True.intro⟩ (by decide +kernel)
  have h348 : s348.Closed :=
    checkCertificate_sound z348 s348 [s347,s345,s344,s342,s343] ⟨h347,⟨h345,⟨h344,⟨h342,⟨h343,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h349 : s349.Closed :=
    checkCertificate_sound z349 s349 [] True.intro (by decide +kernel)
  have h350 : s350.Closed :=
    checkCertificate_sound z350 s350 [] True.intro (by decide +kernel)
  have h351 : s351.Closed :=
    checkCertificate_sound z351 s351 [s350] ⟨h350,True.intro⟩ (by decide +kernel)
  have h352 : s352.Closed :=
    checkCertificate_sound z352 s352 [] True.intro (by decide +kernel)
  have h353 : s353.Closed :=
    checkCertificate_sound z353 s353 [s352] ⟨h352,True.intro⟩ (by decide +kernel)
  have h354 : s354.Closed :=
    checkCertificate_sound z354 s354 [] True.intro (by decide +kernel)
  have h355 : s355.Closed :=
    checkCertificate_sound z355 s355 [s354] ⟨h354,True.intro⟩ (by decide +kernel)
  have h356 : s356.Closed :=
    checkCertificate_sound z356 s356 [s355] ⟨h355,True.intro⟩ (by decide +kernel)
  have h357 : s357.Closed :=
    checkCertificate_sound z357 s357 [] True.intro (by decide +kernel)
  have h358 : s358.Closed :=
    checkCertificate_sound z358 s358 [s357] ⟨h357,True.intro⟩ (by decide +kernel)
  have h359 : s359.Closed :=
    checkCertificate_sound z359 s359 [] True.intro (by decide +kernel)
  have h360 : s360.Closed :=
    checkCertificate_sound z360 s360 [s358,s356,s353,s351,s349,s359] ⟨h358,⟨h356,⟨h353,⟨h351,⟨h349,⟨h359,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h361 : s361.Closed :=
    checkCertificate_sound z361 s361 [] True.intro (by decide +kernel)
  have h362 : s362.Closed :=
    checkCertificate_sound z362 s362 [] True.intro (by decide +kernel)
  have h363 : s363.Closed :=
    checkCertificate_sound z363 s363 [] True.intro (by decide +kernel)
  have h364 : s364.Closed :=
    checkCertificate_sound z364 s364 [] True.intro (by decide +kernel)
  have h365 : s365.Closed :=
    checkCertificate_sound z365 s365 [] True.intro (by decide +kernel)
  have h366 : s366.Closed :=
    checkCertificate_sound z366 s366 [s365,s364,s363,s362] ⟨h365,⟨h364,⟨h363,⟨h362,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h367 : s367.Closed :=
    checkCertificate_sound z367 s367 [] True.intro (by decide +kernel)
  have h368 : s368.Closed :=
    checkCertificate_sound z368 s368 [s366,s361,s367] ⟨h366,⟨h361,⟨h367,True.intro⟩⟩⟩ (by decide +kernel)
  have h369 : s369.Closed :=
    checkCertificate_sound z369 s369 [] True.intro (by decide +kernel)
  have h370 : s370.Closed :=
    checkCertificate_sound z370 s370 [] True.intro (by decide +kernel)
  have h371 : s371.Closed :=
    checkCertificate_sound z371 s371 [] True.intro (by decide +kernel)
  have h372 : s372.Closed :=
    checkCertificate_sound z372 s372 [s371] ⟨h371,True.intro⟩ (by decide +kernel)
  have h373 : s373.Closed :=
    checkCertificate_sound z373 s373 [] True.intro (by decide +kernel)
  have h374 : s374.Closed :=
    checkCertificate_sound z374 s374 [s373] ⟨h373,True.intro⟩ (by decide +kernel)
  have h375 : s375.Closed :=
    checkCertificate_sound z375 s375 [] True.intro (by decide +kernel)
  have h376 : s376.Closed :=
    checkCertificate_sound z376 s376 [s375,s374,s372,s370,s369] ⟨h375,⟨h374,⟨h372,⟨h370,⟨h369,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h377 : s377.Closed :=
    checkCertificate_sound z377 s377 [] True.intro (by decide +kernel)
  have h378 : s378.Closed :=
    checkCertificate_sound z378 s378 [s377] ⟨h377,True.intro⟩ (by decide +kernel)
  have h379 : s379.Closed :=
    checkCertificate_sound z379 s379 [s378] ⟨h378,True.intro⟩ (by decide +kernel)
  have h380 : s380.Closed :=
    checkCertificate_sound z380 s380 [s379] ⟨h379,True.intro⟩ (by decide +kernel)
  have h381 : s381.Closed :=
    checkCertificate_sound z381 s381 [] True.intro (by decide +kernel)
  have h382 : s382.Closed :=
    checkCertificate_sound z382 s382 [s381] ⟨h381,True.intro⟩ (by decide +kernel)
  have h383 : s383.Closed :=
    checkCertificate_sound z383 s383 [s382] ⟨h382,True.intro⟩ (by decide +kernel)
  have h384 : s384.Closed :=
    checkCertificate_sound z384 s384 [] True.intro (by decide +kernel)
  have h385 : s385.Closed :=
    checkCertificate_sound z385 s385 [s384] ⟨h384,True.intro⟩ (by decide +kernel)
  have h386 : s386.Closed :=
    checkCertificate_sound z386 s386 [] True.intro (by decide +kernel)
  have h387 : s387.Closed :=
    checkCertificate_sound z387 s387 [s386,s385,s383,s380] ⟨h386,⟨h385,⟨h383,⟨h380,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h388 : s388.Closed :=
    checkCertificate_sound z388 s388 [] True.intro (by decide +kernel)
  have h389 : s389.Closed :=
    checkCertificate_sound z389 s389 [] True.intro (by decide +kernel)
  have h390 : s390.Closed :=
    checkCertificate_sound z390 s390 [s389] ⟨h389,True.intro⟩ (by decide +kernel)
  have h391 : s391.Closed :=
    checkCertificate_sound z391 s391 [] True.intro (by decide +kernel)
  have h392 : s392.Closed :=
    checkCertificate_sound z392 s392 [s391,s390,s388] ⟨h391,⟨h390,⟨h388,True.intro⟩⟩⟩ (by decide +kernel)
  have h393 : s393.Closed :=
    checkCertificate_sound z393 s393 [] True.intro (by decide +kernel)
  have h394 : s394.Closed :=
    checkCertificate_sound z394 s394 [] True.intro (by decide +kernel)
  have h395 : s395.Closed :=
    checkCertificate_sound z395 s395 [] True.intro (by decide +kernel)
  have h396 : s396.Closed :=
    checkCertificate_sound z396 s396 [] True.intro (by decide +kernel)
  have h397 : s397.Closed :=
    checkCertificate_sound z397 s397 [s396,s394,s395,s392,s393] ⟨h396,⟨h394,⟨h395,⟨h392,⟨h393,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h398 : s398.Closed :=
    checkCertificate_sound z398 s398 [] True.intro (by decide +kernel)
  have h399 : s399.Closed :=
    checkCertificate_sound z399 s399 [] True.intro (by decide +kernel)
  have h400 : s400.Closed :=
    checkCertificate_sound z400 s400 [] True.intro (by decide +kernel)
  have h401 : s401.Closed :=
    checkCertificate_sound z401 s401 [] True.intro (by decide +kernel)
  have h402 : s402.Closed :=
    checkCertificate_sound z402 s402 [] True.intro (by decide +kernel)
  have h403 : s403.Closed :=
    checkCertificate_sound z403 s403 [s401,s402] ⟨h401,⟨h402,True.intro⟩⟩ (by decide +kernel)
  have h404 : s404.Closed :=
    checkCertificate_sound z404 s404 [] True.intro (by decide +kernel)
  have h405 : s405.Closed :=
    checkCertificate_sound z405 s405 [] True.intro (by decide +kernel)
  have h406 : s406.Closed :=
    checkCertificate_sound z406 s406 [] True.intro (by decide +kernel)
  have h407 : s407.Closed :=
    checkCertificate_sound z407 s407 [] True.intro (by decide +kernel)
  have h408 : s408.Closed :=
    checkCertificate_sound z408 s408 [s407,s406,s405] ⟨h407,⟨h406,⟨h405,True.intro⟩⟩⟩ (by decide +kernel)
  have h409 : s409.Closed :=
    checkCertificate_sound z409 s409 [s408,s404] ⟨h408,⟨h404,True.intro⟩⟩ (by decide +kernel)
  have h410 : s410.Closed :=
    checkCertificate_sound z410 s410 [s409] ⟨h409,True.intro⟩ (by decide +kernel)
  have h411 : s411.Closed :=
    checkCertificate_sound z411 s411 [] True.intro (by decide +kernel)
  have h412 : s412.Closed :=
    checkCertificate_sound z412 s412 [] True.intro (by decide +kernel)
  have h413 : s413.Closed :=
    checkCertificate_sound z413 s413 [s412] ⟨h412,True.intro⟩ (by decide +kernel)
  have h414 : s414.Closed :=
    checkCertificate_sound z414 s414 [] True.intro (by decide +kernel)
  have h415 : s415.Closed :=
    checkCertificate_sound z415 s415 [] True.intro (by decide +kernel)
  have h416 : s416.Closed :=
    checkCertificate_sound z416 s416 [s415] ⟨h415,True.intro⟩ (by decide +kernel)
  have h417 : s417.Closed :=
    checkCertificate_sound z417 s417 [s416,s414,s413,s411] ⟨h416,⟨h414,⟨h413,⟨h411,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h418 : s418.Closed :=
    checkCertificate_sound z418 s418 [] True.intro (by decide +kernel)
  have h419 : s419.Closed :=
    checkCertificate_sound z419 s419 [] True.intro (by decide +kernel)
  have h420 : s420.Closed :=
    checkCertificate_sound z420 s420 [] True.intro (by decide +kernel)
  have h421 : s421.Closed :=
    checkCertificate_sound z421 s421 [s420,s419] ⟨h420,⟨h419,True.intro⟩⟩ (by decide +kernel)
  have h422 : s422.Closed :=
    checkCertificate_sound z422 s422 [] True.intro (by decide +kernel)
  have h423 : s423.Closed :=
    checkCertificate_sound z423 s423 [s421,s418,s422] ⟨h421,⟨h418,⟨h422,True.intro⟩⟩⟩ (by decide +kernel)
  have h424 : s424.Closed :=
    checkCertificate_sound z424 s424 [] True.intro (by decide +kernel)
  have h425 : s425.Closed :=
    checkCertificate_sound z425 s425 [] True.intro (by decide +kernel)
  have h426 : s426.Closed :=
    checkCertificate_sound z426 s426 [s425,s424] ⟨h425,⟨h424,True.intro⟩⟩ (by decide +kernel)
  have h427 : s427.Closed :=
    checkCertificate_sound z427 s427 [] True.intro (by decide +kernel)
  have h428 : s428.Closed :=
    checkCertificate_sound z428 s428 [s427,s426,s423,s417] ⟨h427,⟨h426,⟨h423,⟨h417,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h429 : s429.Closed :=
    checkCertificate_sound z429 s429 [] True.intro (by decide +kernel)
  have h430 : s430.Closed :=
    checkCertificate_sound z430 s430 [] True.intro (by decide +kernel)
  have h431 : s431.Closed :=
    checkCertificate_sound z431 s431 [s430] ⟨h430,True.intro⟩ (by decide +kernel)
  have h432 : s432.Closed :=
    checkCertificate_sound z432 s432 [] True.intro (by decide +kernel)
  have h433 : s433.Closed :=
    checkCertificate_sound z433 s433 [] True.intro (by decide +kernel)
  have h434 : s434.Closed :=
    checkCertificate_sound z434 s434 [] True.intro (by decide +kernel)
  have h435 : s435.Closed :=
    checkCertificate_sound z435 s435 [s434] ⟨h434,True.intro⟩ (by decide +kernel)
  have h436 : s436.Closed :=
    checkCertificate_sound z436 s436 [s435,s433,s432] ⟨h435,⟨h433,⟨h432,True.intro⟩⟩⟩ (by decide +kernel)
  have h437 : s437.Closed :=
    checkCertificate_sound z437 s437 [] True.intro (by decide +kernel)
  have h438 : s438.Closed :=
    checkCertificate_sound z438 s438 [] True.intro (by decide +kernel)
  have h439 : s439.Closed :=
    checkCertificate_sound z439 s439 [s438,s437,s436,s431,s429] ⟨h438,⟨h437,⟨h436,⟨h431,⟨h429,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h440 : s440.Closed :=
    checkCertificate_sound z440 s440 [] True.intro (by decide +kernel)
  have h441 : s441.Closed :=
    checkCertificate_sound z441 s441 [s439,s440] ⟨h439,⟨h440,True.intro⟩⟩ (by decide +kernel)
  have h442 : s442.Closed :=
    checkCertificate_sound z442 s442 [s403,s397,s399,s398,s400,s376,s368,s387,s348,s336,s337,s329,s318,s304,s360,s299,s428,s410,s441] ⟨h403,⟨h397,⟨h399,⟨h398,⟨h400,⟨h376,⟨h368,⟨h387,⟨h348,⟨h336,⟨h337,⟨h329,⟨h318,⟨h304,⟨h360,⟨h299,⟨h428,⟨h410,⟨h441,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h443 : s443.Closed :=
    checkCertificate_sound z443 s443 [] True.intro (by decide +kernel)
  have h444 : s444.Closed :=
    checkCertificate_sound z444 s444 [] True.intro (by decide +kernel)
  have h445 : s445.Closed :=
    checkCertificate_sound z445 s445 [] True.intro (by decide +kernel)
  have h446 : s446.Closed :=
    checkCertificate_sound z446 s446 [s445,s444,s443] ⟨h445,⟨h444,⟨h443,True.intro⟩⟩⟩ (by decide +kernel)
  have h447 : s447.Closed :=
    checkCertificate_sound z447 s447 [] True.intro (by decide +kernel)
  have h448 : s448.Closed :=
    checkCertificate_sound z448 s448 [] True.intro (by decide +kernel)
  have h449 : s449.Closed :=
    checkCertificate_sound z449 s449 [s448] ⟨h448,True.intro⟩ (by decide +kernel)
  have h450 : s450.Closed :=
    checkCertificate_sound z450 s450 [s449,s447] ⟨h449,⟨h447,True.intro⟩⟩ (by decide +kernel)
  have h451 : s451.Closed :=
    checkCertificate_sound z451 s451 [] True.intro (by decide +kernel)
  have h452 : s452.Closed :=
    checkCertificate_sound z452 s452 [] True.intro (by decide +kernel)
  have h453 : s453.Closed :=
    checkCertificate_sound z453 s453 [] True.intro (by decide +kernel)
  have h454 : s454.Closed :=
    checkCertificate_sound z454 s454 [] True.intro (by decide +kernel)
  have h455 : s455.Closed :=
    checkCertificate_sound z455 s455 [s454] ⟨h454,True.intro⟩ (by decide +kernel)
  have h456 : s456.Closed :=
    checkCertificate_sound z456 s456 [] True.intro (by decide +kernel)
  have h457 : s457.Closed :=
    checkCertificate_sound z457 s457 [] True.intro (by decide +kernel)
  have h458 : s458.Closed :=
    checkCertificate_sound z458 s458 [s456,s457,s453,s452,s451,s455] ⟨h456,⟨h457,⟨h453,⟨h452,⟨h451,⟨h455,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h459 : s459.Closed :=
    checkCertificate_sound z459 s459 [] True.intro (by decide +kernel)
  have h460 : s460.Closed :=
    checkCertificate_sound z460 s460 [] True.intro (by decide +kernel)
  have h461 : s461.Closed :=
    checkCertificate_sound z461 s461 [s460] ⟨h460,True.intro⟩ (by decide +kernel)
  have h462 : s462.Closed :=
    checkCertificate_sound z462 s462 [] True.intro (by decide +kernel)
  have h463 : s463.Closed :=
    checkCertificate_sound z463 s463 [] True.intro (by decide +kernel)
  have h464 : s464.Closed :=
    checkCertificate_sound z464 s464 [s463] ⟨h463,True.intro⟩ (by decide +kernel)
  have h465 : s465.Closed :=
    checkCertificate_sound z465 s465 [] True.intro (by decide +kernel)
  have h466 : s466.Closed :=
    checkCertificate_sound z466 s466 [] True.intro (by decide +kernel)
  have h467 : s467.Closed :=
    checkCertificate_sound z467 s467 [s466] ⟨h466,True.intro⟩ (by decide +kernel)
  have h468 : s468.Closed :=
    checkCertificate_sound z468 s468 [s465,s467] ⟨h465,⟨h467,True.intro⟩⟩ (by decide +kernel)
  have h469 : s469.Closed :=
    checkCertificate_sound z469 s469 [] True.intro (by decide +kernel)
  have h470 : s470.Closed :=
    checkCertificate_sound z470 s470 [s469] ⟨h469,True.intro⟩ (by decide +kernel)
  have h471 : s471.Closed :=
    checkCertificate_sound z471 s471 [] True.intro (by decide +kernel)
  have h472 : s472.Closed :=
    checkCertificate_sound z472 s472 [] True.intro (by decide +kernel)
  have h473 : s473.Closed :=
    checkCertificate_sound z473 s473 [] True.intro (by decide +kernel)
  have h474 : s474.Closed :=
    checkCertificate_sound z474 s474 [s473] ⟨h473,True.intro⟩ (by decide +kernel)
  have h475 : s475.Closed :=
    checkCertificate_sound z475 s475 [s474,s472] ⟨h474,⟨h472,True.intro⟩⟩ (by decide +kernel)
  have h476 : s476.Closed :=
    checkCertificate_sound z476 s476 [] True.intro (by decide +kernel)
  have h477 : s477.Closed :=
    checkCertificate_sound z477 s477 [s476] ⟨h476,True.intro⟩ (by decide +kernel)
  have h478 : s478.Closed :=
    checkCertificate_sound z478 s478 [] True.intro (by decide +kernel)
  have h479 : s479.Closed :=
    checkCertificate_sound z479 s479 [s478,s475,s470,s471,s477] ⟨h478,⟨h475,⟨h470,⟨h471,⟨h477,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h480 : s480.Closed :=
    checkCertificate_sound z480 s480 [] True.intro (by decide +kernel)
  have h481 : s481.Closed :=
    checkCertificate_sound z481 s481 [s480] ⟨h480,True.intro⟩ (by decide +kernel)
  have h482 : s482.Closed :=
    checkCertificate_sound z482 s482 [s481] ⟨h481,True.intro⟩ (by decide +kernel)
  have h483 : s483.Closed :=
    checkCertificate_sound z483 s483 [] True.intro (by decide +kernel)
  have h484 : s484.Closed :=
    checkCertificate_sound z484 s484 [] True.intro (by decide +kernel)
  have h485 : s485.Closed :=
    checkCertificate_sound z485 s485 [] True.intro (by decide +kernel)
  have h486 : s486.Closed :=
    checkCertificate_sound z486 s486 [] True.intro (by decide +kernel)
  have h487 : s487.Closed :=
    checkCertificate_sound z487 s487 [s484,s485,s486,s468,s458,s446,s450,s462,s461,s459,s464,s479,s482,s483,s442] ⟨h484,⟨h485,⟨h486,⟨h468,⟨h458,⟨h446,⟨h450,⟨h462,⟨h461,⟨h459,⟨h464,⟨h479,⟨h482,⟨h483,⟨h442,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h488 : s488.Closed :=
    checkCertificate_sound z488 s488 [] True.intro (by decide +kernel)
  have h489 : s489.Closed :=
    checkCertificate_sound z489 s489 [s488] ⟨h488,True.intro⟩ (by decide +kernel)
  have h490 : s490.Closed :=
    checkCertificate_sound z490 s490 [] True.intro (by decide +kernel)
  have h491 : s491.Closed :=
    checkCertificate_sound z491 s491 [] True.intro (by decide +kernel)
  have h492 : s492.Closed :=
    checkCertificate_sound z492 s492 [] True.intro (by decide +kernel)
  have h493 : s493.Closed :=
    checkCertificate_sound z493 s493 [] True.intro (by decide +kernel)
  have h494 : s494.Closed :=
    checkCertificate_sound z494 s494 [s493,s492,s491,s490] ⟨h493,⟨h492,⟨h491,⟨h490,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h495 : s495.Closed :=
    checkCertificate_sound z495 s495 [] True.intro (by decide +kernel)
  have h496 : s496.Closed :=
    checkCertificate_sound z496 s496 [] True.intro (by decide +kernel)
  have h497 : s497.Closed :=
    checkCertificate_sound z497 s497 [] True.intro (by decide +kernel)
  have h498 : s498.Closed :=
    checkCertificate_sound z498 s498 [s497,s496,s495] ⟨h497,⟨h496,⟨h495,True.intro⟩⟩⟩ (by decide +kernel)
  have h499 : s499.Closed :=
    checkCertificate_sound z499 s499 [] True.intro (by decide +kernel)
  have h500 : s500.Closed :=
    checkCertificate_sound z500 s500 [] True.intro (by decide +kernel)
  have h501 : s501.Closed :=
    checkCertificate_sound z501 s501 [s500] ⟨h500,True.intro⟩ (by decide +kernel)
  have h502 : s502.Closed :=
    checkCertificate_sound z502 s502 [s501,s499] ⟨h501,⟨h499,True.intro⟩⟩ (by decide +kernel)
  have h503 : s503.Closed :=
    checkCertificate_sound z503 s503 [] True.intro (by decide +kernel)
  have h504 : s504.Closed :=
    checkCertificate_sound z504 s504 [] True.intro (by decide +kernel)
  have h505 : s505.Closed :=
    checkCertificate_sound z505 s505 [s504] ⟨h504,True.intro⟩ (by decide +kernel)
  have h506 : s506.Closed :=
    checkCertificate_sound z506 s506 [] True.intro (by decide +kernel)
  have h507 : s507.Closed :=
    checkCertificate_sound z507 s507 [s506] ⟨h506,True.intro⟩ (by decide +kernel)
  have h508 : s508.Closed :=
    checkCertificate_sound z508 s508 [s507] ⟨h507,True.intro⟩ (by decide +kernel)
  have h509 : s509.Closed :=
    checkCertificate_sound z509 s509 [s508,s505,s503,s502] ⟨h508,⟨h505,⟨h503,⟨h502,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h510 : s510.Closed :=
    checkCertificate_sound z510 s510 [] True.intro (by decide +kernel)
  have h511 : s511.Closed :=
    checkCertificate_sound z511 s511 [] True.intro (by decide +kernel)
  have h512 : s512.Closed :=
    checkCertificate_sound z512 s512 [] True.intro (by decide +kernel)
  have h513 : s513.Closed :=
    checkCertificate_sound z513 s513 [s512,s511,s510] ⟨h512,⟨h511,⟨h510,True.intro⟩⟩⟩ (by decide +kernel)
  have h514 : s514.Closed :=
    checkCertificate_sound z514 s514 [s513,s509,s498] ⟨h513,⟨h509,⟨h498,True.intro⟩⟩⟩ (by decide +kernel)
  have h515 : s515.Closed :=
    checkCertificate_sound z515 s515 [s514,s494,s489] ⟨h514,⟨h494,⟨h489,True.intro⟩⟩⟩ (by decide +kernel)
  have h516 : s516.Closed :=
    checkCertificate_sound z516 s516 [] True.intro (by decide +kernel)
  have h517 : s517.Closed :=
    checkCertificate_sound z517 s517 [] True.intro (by decide +kernel)
  have h518 : s518.Closed :=
    checkCertificate_sound z518 s518 [s517] ⟨h517,True.intro⟩ (by decide +kernel)
  have h519 : s519.Closed :=
    checkCertificate_sound z519 s519 [] True.intro (by decide +kernel)
  have h520 : s520.Closed :=
    checkCertificate_sound z520 s520 [] True.intro (by decide +kernel)
  have h521 : s521.Closed :=
    checkCertificate_sound z521 s521 [s520] ⟨h520,True.intro⟩ (by decide +kernel)
  have h522 : s522.Closed :=
    checkCertificate_sound z522 s522 [] True.intro (by decide +kernel)
  have h523 : s523.Closed :=
    checkCertificate_sound z523 s523 [s522] ⟨h522,True.intro⟩ (by decide +kernel)
  have h524 : s524.Closed :=
    checkCertificate_sound z524 s524 [] True.intro (by decide +kernel)
  have h525 : s525.Closed :=
    checkCertificate_sound z525 s525 [s524,s523,s521,s519] ⟨h524,⟨h523,⟨h521,⟨h519,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h526 : s526.Closed :=
    checkCertificate_sound z526 s526 [] True.intro (by decide +kernel)
  have h527 : s527.Closed :=
    checkCertificate_sound z527 s527 [] True.intro (by decide +kernel)
  have h528 : s528.Closed :=
    checkCertificate_sound z528 s528 [s527,s526] ⟨h527,⟨h526,True.intro⟩⟩ (by decide +kernel)
  have h529 : s529.Closed :=
    checkCertificate_sound z529 s529 [] True.intro (by decide +kernel)
  have h530 : s530.Closed :=
    checkCertificate_sound z530 s530 [s529,s528,s525,s518] ⟨h529,⟨h528,⟨h525,⟨h518,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h531 : s531.Closed :=
    checkCertificate_sound z531 s531 [] True.intro (by decide +kernel)
  have h532 : s532.Closed :=
    checkCertificate_sound z532 s532 [s531] ⟨h531,True.intro⟩ (by decide +kernel)
  have h533 : s533.Closed :=
    checkCertificate_sound z533 s533 [] True.intro (by decide +kernel)
  have h534 : s534.Closed :=
    checkCertificate_sound z534 s534 [s533] ⟨h533,True.intro⟩ (by decide +kernel)
  have h535 : s535.Closed :=
    checkCertificate_sound z535 s535 [] True.intro (by decide +kernel)
  have h536 : s536.Closed :=
    checkCertificate_sound z536 s536 [s535] ⟨h535,True.intro⟩ (by decide +kernel)
  have h537 : s537.Closed :=
    checkCertificate_sound z537 s537 [] True.intro (by decide +kernel)
  have h538 : s538.Closed :=
    checkCertificate_sound z538 s538 [s536,s537] ⟨h536,⟨h537,True.intro⟩⟩ (by decide +kernel)
  have h539 : s539.Closed :=
    checkCertificate_sound z539 s539 [s538,s532,s530,s534,s515,s516] ⟨h538,⟨h532,⟨h530,⟨h534,⟨h515,⟨h516,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h540 : s540.Closed :=
    checkCertificate_sound z540 s540 [] True.intro (by decide +kernel)
  have h541 : s541.Closed :=
    checkCertificate_sound z541 s541 [] True.intro (by decide +kernel)
  have h542 : s542.Closed :=
    checkCertificate_sound z542 s542 [] True.intro (by decide +kernel)
  have h543 : s543.Closed :=
    checkCertificate_sound z543 s543 [] True.intro (by decide +kernel)
  exact ⟨h34, h227, h487, h539, h540, h541, h542, h543⟩

private theorem close0 : (State.scan 531441 797161 7 4).Closed := allRoots.1
private theorem close1 : (State.scan 531441 797161 7 5).Closed := allRoots.2.1
private theorem close2 : (State.scan 531441 797161 7 6).Closed := allRoots.2.2.1
private theorem close3 : (State.scan 531441 797161 7 7).Closed := allRoots.2.2.2.1
private theorem close4 : (State.scan 531441 797161 7 8).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.scan 531441 797161 7 9).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.scan 531441 797161 7 10).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.scan 531441 797161 7 11).Closed := allRoots.2.2.2.2.2.2.2


private theorem allBranches (r : ℕ) (lo : 4 ≤ r) (hi : r ≤ 11) :
    Search (3^12) (powerSum 3 12) 7 r := by
  interval_cases r <;> first | exact close0 | exact close1 | exact close2 | exact close3 | exact close4 | exact close5 | exact close6 | exact close7

end OddWeirdNoFiveCertificateArithmetic

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd count deficiency primeEq excessPositive small
  have branches (r : ℕ) (lo : 4 ≤ r) (hi : r ≤ 11) :
      OddWeirdNoFiveCertificateArithmetic.Search (3^b.factorization 3) (OddWeirdNoFiveCertificateCoordinates.powerSum 3 (b.factorization 3)) 7 r := by
    rw [value]
    exact OddWeirdNoFiveCertificateArithmetic.allBranches r lo hi
  exact OddWeirdNoFiveCertificateArithmetic.noFiveTinyImpossible branches (by omega) noFive base prime coprime largest
    (by omega) odd count deficiency primeEq bound excessPositive small
