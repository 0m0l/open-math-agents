import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
At valuation seven without a factor five, a proper-prefix common divisor
divides the full abundance excess. Subsets of the prefix divisors can
represent every admissible multiple and close the branch. The kernel
checks this rule and the remaining finite certificate using exact arithmetic.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic and central interval criteria of the direct ancestors.
-/

namespace OddWeirdSevenCertificateCoordinates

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


end OddWeirdSevenCertificateCoordinates

namespace OddWeirdSevenCertificateCoordinates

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

end OddWeirdSevenCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdSevenCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdSevenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdSevenCertificateCoordinates

namespace OddWeirdSevenCertificateCoordinates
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

end OddWeirdSevenCertificateCoordinates

namespace OddWeirdSevenCertificateCoordinates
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

end OddWeirdSevenCertificateCoordinates






namespace OddWeirdSevenCertificateIntervals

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


end OddWeirdSevenCertificateIntervals

namespace OddWeirdSevenCertificateResidues

open OddWeirdSevenCertificateIntervals Finset

private def prefixDivisors (n : ℕ) : List ℕ :=
  (List.range 147).filter (fun d => decide (0<d ∧ d∣n))

private def closed (n s : ℕ) : Bool :=
  let g := n.gcd s
  let bits := subsetBits (prefixDivisors n)
  decide (74≤g) || (decide (3<g) && (List.range (146/g+1)).all fun k => bits.testBit (g*k))

private theorem singleDivisor {b g E : ℕ} (bPos : 0<b) (hi : E<147) (pos : 0<E)
    (large : 74≤g) (base : g∣b) (excess : g∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  obtain ⟨k,eq⟩ := excess
  have one : k=1 := by
    by_contra! h
    have two : 2≤k := by
      by_contra! lt
      have zero : k=0 := by omega
      simp [zero] at eq
      omega
    have bigger := Nat.mul_le_mul large two
    omega
  refine ⟨{g},?_,by simpa [one] using eq.symm⟩
  exact Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨base,bPos.ne'⟩)

theorem closed_sound {n s b E : ℕ} (checked : closed n s=true) (prefixDivides : n∣b) (bPos : 0<b)
    (pos : 0<E) (small : E<147) (divides : n.gcd s∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  let g := n.gcd s
  have base : g∣b := (Nat.gcd_dvd_left _ _).trans prefixDivides
  simp only [closed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases checked with large | ⟨gPos,table⟩
  · exact singleDivisor bPos small pos large base divides
  · change (List.range (146/g+1)).all (fun k => (subsetBits (prefixDivisors n)).testBit (g*k)) = true at table
    obtain ⟨k,rfl⟩ := divides
    have kBound : k≤146/g := (Nat.le_div_iff_mul_le (by omega : 0<g)).mpr (by
      change g*k<147 at small
      rw [Nat.mul_comm]
      omega)
    have inRange : k ∈ List.range (146/g+1) := List.mem_range.mpr (Nat.lt_succ_of_le kBound)
    have hit := List.all_eq_true.mp table k inRange
    obtain ⟨S,sub,total⟩ := represented_of_testBit (List.nodup_range.filter _) hit
    refine ⟨S,?_,total⟩
    intro d mem
    have recorded : d∈prefixDivisors n := List.mem_toFinset.mp (sub mem)
    have dvd : d∣n := (decide_eq_true_eq.mp (List.mem_filter.mp recorded).2).2
    exact Nat.mem_divisors.mpr ⟨dvd.trans prefixDivides,bPos.ne'⟩

end OddWeirdSevenCertificateResidues


namespace OddWeirdSevenCertificateTerminal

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

end OddWeirdSevenCertificateTerminal

namespace OddWeirdSevenCertificateArithmetic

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

end OddWeirdSevenCertificateArithmetic

namespace OddWeirdSevenCertificateFloors

open OddWeirdSevenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdSevenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdSevenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdSevenCertificateFloors

namespace OddWeirdSevenCertificateFloors

open OddWeirdSevenCertificateCoordinates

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

end OddWeirdSevenCertificateFloors

namespace OddWeirdSevenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdSevenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdSevenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdSevenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdSevenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdSevenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdSevenCertificateArithmetic.primeTest_true]
  · exact OddWeirdSevenCertificateArithmetic.primeTest_true p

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

end OddWeirdSevenCertificateFloors

namespace OddWeirdSevenCertificateArithmetic

open OddWeirdSevenCertificateCoordinates OddWeirdSevenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdSevenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdSevenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdSevenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdSevenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdSevenCertificateTerminal.powerSum q e := by
  rw [divisorSum_append,samePowerSum]
  simp [divisorSum]

theorem close_size {n s p r : ℕ} (bound : 10^21 ≤ n*minimum p (r+1)) :
    Search n s p r := by
  intro xs count q e repeated fits candidate
  have size := minimum_le fits (last_repeated xs repeated)
  simp only [List.length_append,List.length_singleton,count,totalNumber] at size
  have total := bound.trans (Nat.mul_le_mul_left n size)
  have actual := candidate.2.2.2.2.1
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
  exact (not_le_of_gt candidate.2.2.1) le

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdSevenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdSevenCertificateTerminal.powerSum q e
  have lt : twice<total := candidate.2.2.2.2.2.1
  have cap : total<twice+147 := candidate.2.2.2.2.2.2
  have basePos : 0<base := by have := candidate.2.2.1; omega
  have intoBase : a∣base := first.trans (dvd_mul_right _ _)
  have gNum : g∣base := (Nat.gcd_dvd_left _ _).trans intoBase
  have gSum : g∣sigma := (Nat.gcd_dvd_right _ _).trans (second.trans (dvd_mul_right _ _))
  have gTwice : g∣twice := dvd_mul_of_dvd_right (gNum.trans (dvd_mul_right _ _)) _
  have gTotal : g∣total := gSum.trans (dvd_mul_right _ _)
  have positive : 0<total-twice := by omega
  have small : total-twice<147 := by omega
  exact candidate.1 (OddWeirdSevenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdSevenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdSevenCertificateResidues.closed n s=true) : Power n s p e r := by
  intro a _
  exact close_common check (dvd_mul_right _ _) (dvd_mul_right _ _)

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
    have absurd := candidate.2.2.1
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
  have actual := candidate.2.2.2.2.2.1
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdSevenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdSevenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdSevenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
    current.2.2.2.1 lower repeated current.2.2.2.2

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
  OddWeirdSevenCertificateResidues.closed n s || OddWeirdSevenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdSevenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdSevenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdSevenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdSevenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdSevenCertificateArithmetic


namespace OddWeirdSevenCertificateArithmetic

open OddWeirdSevenCertificateCoordinates OddWeirdSevenCertificateFloors ArithmeticFunction Finset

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

theorem prefixTinyImpossible {b q e v : ℕ} {allowed : ℕ → Prop}
    (branches : ∀ r : ℕ, 4≤r → r≤11 → allowed (r+2) → Search (3^v) (powerSum 3 v) 7 r)
    (value : b.factorization 3=v) (lower : 3≤v) (noFive : ¬ 5 ∣ b)
    (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card)
    (count : allowed (b*q^e).primeFactors.card)
    (smallDeficiency : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (primeEq : (q : ℤ) = 2*(∑ d ∈ b.properDivisors, (d : ℤ))/
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))+2)
    (bound : b*q^e < 10^21)
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (noSubset : ¬∃ S⊆b.divisors,∑ d∈S,(d:ℤ)=(sigma 1 (b*q^e):ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessSmall : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) < 147) : False := by
  have bPos : 0 < b := by omega
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  obtain ⟨ys,coords,slotsLo,fits,_⟩ := noFiveBase three noFive prime largest repeatPower odd many
  have numCoordinates : number (primeCoordinates b) = b := primeCoordinates_prod bPos.ne'
  have num : 3^v*number ys=b := by
    simpa only [coords,number_cons,value] using numCoordinates
  have cardinal : (b*q^e).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul bPos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e≠0) prime,Finset.union_singleton]
    exact Finset.card_insert_of_notMem fun mem => (Nat.lt_irrefl _) (largest q mem)
  have exactCount : (b*q^e).primeFactors.card=ys.length+2 := by
    have baseCard := primeCoordinates_length b
    rw [coords,List.length_cons] at baseCard
    omega
  have allowedHere : allowed (ys.length+2) := exactCount ▸ count
  have slotsHi : ys.length ≤ 11 := by
    by_contra! above
    have right := minimum_le fits (last_repeated ys repeatPower)
    simp only [List.length_append,List.length_singleton,totalNumber] at right
    have minTail := (minimum_mono_length (p:=7) (by decide)) (show 13≤ys.length+1 by omega)
    have huge : 10^21≤3^3*minimum 7 13 := by decide +kernel
    have scale := Nat.pow_le_pow_right (by decide : 0 < 3) lower
    have final : 3^3*minimum 7 13≤b*q^e := by
      calc
        _ ≤ 3^v*(number ys*q^e) := Nat.mul_le_mul scale (minTail.trans right)
        _ = _ := by rw [← Nat.mul_assoc, num]
    exact bound.not_ge (huge.trans final)
  have isCoordinates : PrimeCoordinates (primeCoordinates b) :=
    ⟨fun _ mem => (primeCoordinates_prime_pos mem).1, primeCoordinates_pairwise b⟩
  have sumB : divisorSum (primeCoordinates b) = sigma 1 b := by
    rw [divisorSum_eq isCoordinates,numCoordinates,sigma_one_apply]
  rw [coords,divisorSum,List.map_cons,List.prod_cons] at sumB
  change powerSum 3 (b.factorization 3)*divisorSum ys = _ at sumB
  rw [value] at sumB
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdSevenCertificateTerminal.powerSum q e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _),sigma_one_apply_prime_pow prime,
      samePowerSum,powerSum_eq_sum]
  have partNat : sigma 1 b = (∑ d ∈ b.properDivisors,d)+b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have part := congrArg (fun x : ℕ => (x:ℤ)) partNat
  push_cast at part
  have candidate : Candidate b (sigma 1 b) q e := by
    refine ⟨?_,?_,?_,?_,bound,?_,?_⟩
    · rintro ⟨S,sub,total⟩
      apply noSubset
      refine ⟨S,sub,?_⟩
      have order : 2*(b*q^e) ≤ sigma 1 (b*q^e) := by
        exact_mod_cast (show 2*((b*q^e:ℕ):ℤ)≤(sigma 1 (b*q^e):ℤ) by omega)
      rw [← Nat.cast_sum,total,← sumMul,Int.ofNat_sub order]
      push_cast <;> rfl
    · omega
    · exact_mod_cast (show (sigma 1 b : ℤ) < 2*(b:ℤ) by linarith)
    · convert primeEq using 2 <;> congr 1 <;> linarith
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdSevenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdSevenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdSevenCertificateArithmetic

namespace OddWeirdSevenCertificateArithmetic
open OddWeirdSevenCertificateCoordinates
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x555555,3), (0xaaaaaa,3), (0x1830,2), (0x630,2), (0xc60,2), (0x6183,2), (0x3060,2), (0x1860,2), (0x3180,2)],
  #[(0x18c3,2), (0x3186,2), (0x1863,2), (0xc18c,2), (0xc183,2), (0xc603,2), (0x1bd5,2), (0x5555555555,5), (0x618c,2), (0xc618,2), (0xc063,2), (0xc306,2), (0xaaaaaaaaaa,5), (0xaaaaaaaaaaaa,6), (0x55555555555555,7), (0xf55555,3)],
  #[(0x18c,2), (0x186,2), (0x55555555555555555555555555555555,16), (0x60c,2), (0xdea,2), (0x30c,2), (0xaaaaaaaaaaaaaa,7), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x618,2), (0xc186,2), (0xf555,2), (0x3063,2), (0xfbb0,2), (0xc030,2), (0xfdd8,2), (0xc060,2)],
  #[(0x3183,2), (0xaaab,2), (0x555555555555,6), (0x180c,2), (0x183,2), (0xc3,2), (0x7aaaaa,3), (0xd555,2), (0x6f55,2), (0x618c3,3), (0xc3186,3), (0x8186,2), (0xc18c063,4), (0xc0c3,2), (0x7aaa,2), (0x6180,2)],
  #[(0xfeec,2), (0xadea,2), (0x18630c,3), (0x5860,2), (0x306,2), (0xf5555555,4), (0x183063,3), (0x63018,3), (0xc18c0630,4), (0xdeaa,2), (0x183030,3), (0xf555555555,5), (0x7eec,2), (0x3180c6,3), (0xbd55,2), (0x60c18,3)],
  #[(0x7aaaaaaa,4), (0xc180,2), (0xf55555555555,6), (0x1806,2), (0x7f76,2), (0xd55555,3), (0x618c30,3), (0xbd5555,3), (0xdeaaaa,3), (0x3060c603,4), (0x860c,2), (0x180,2), (0x3030,2), (0xeaaa,2), (0xc18186,3), (0x18630,3)],
  #[(0xaaaaaaaaaaaaaaaaab,9), (0x318630,3), (0xbd555555,4), (0x180c60,3), (0x63018c3,4), (0xc183180,4), (0x6f55555555,5), (0xdeab,2), (0x186300,3), (0xbf76,2), (0xdeaaaaaa,4), (0x60,2), (0x1860c603,4), (0x6f555555,4), (0xf760,2), (0xc18c0630c6,5)],
  #[(0x555555555555555556,9), (0x619e,2), (0x7860,2), (0xd5555555,4), (0x7aaaaaaaaaaa,6), (0x3d55,2), (0x6f5555,3), (0xaaaaaaaaab,5), (0x30c618,3), (0x7aaaaaaaaaaaaa,7), (0x8dea,2), (0xc183180c,4), (0x618c03,3), (0xaaaaac,3), (0xfdd860,3), (0xeec3,2)],
  #[(0xc37,2), (0xc183180c618,6), (0x19ea,2), (0xaaaaaaaaac,5), (0xbd56,2), (0xaaaaab,3), (0x3fbb,2), (0xc3063,3), (0x3d5555,3), (0xc18c06,3), (0x37aa,2), (0xf76183,3), (0x60c3,2), (0xc3060,3), (0x5bd5,2), (0x18306183,4)],
  #[(0x30c18,3), (0x318060,3), (0xcf1e,2), (0xc1860,3), (0xf5555555555555,7), (0x5618,2), (0xc030c618,4), (0xaaaaaaaaaaaaaaaaac,9), (0xdd86,2), (0x180c18,3), (0xc3060c60,4), (0x183063018c,5), (0x60c60,3), (0x78f0,2), (0xc618c3,3), (0x6183,3)],
  #[(0x1bd,2), (0x63018c183,5), (0x1bc3,2), (0x6f55555555555555,8), (0x7aaaaaaaaaaaaaaa,8), (0x555555555555555555555555555555555555555555555555,24), (0x30c6183,4), (0x3f76,2), (0xe183,2), (0x318306,3), (0x63018c31806,6), (0x30c18c063,5), (0xc30,2), (0xc03,2), (0x618030,3), (0x1860c60,4)],
  #[(0x33d5,2), (0x630c,2), (0xc18c060,4), (0xc6030,3), (0xf555555555555555,8), (0x1bd555555555,6), (0xaaaaaaab,4), (0x1860c0,3), (0xc1860c,3), (0xaaaaaaaaaaaaaaaab0,9), (0x5bd555,3), (0xf79e,2), (0xf556,2), (0x6183180c6,5), (0xaaaab0,3), (0x1bd5555555,5)],
  #[(0xaaaaaaaaaaab,6), (0xc030c6183,5), (0x3060c6,3), (0xc030c6183180,6), (0xaaac,2), (0x3c78,2), (0xc181,2), (0x7aaaaaaaaa,5), (0x31ea,2), (0xc6018,3), (0xc1831830,4), (0x8f1e,2), (0xc1860c18c0630c6,8), (0x30c0,2), (0x6f5555555555,6), (0x3060c603186300,7)],
  #[(0x18,2), (0x3018,2), (0x618c0300c3,5), (0xaaaaaab0,4), (0xbd55555555,5), (0xbb0c18,3), (0xc0300c3186,5), (0xedea,2), (0x79e3,2), (0x3de7,2), (0x183060,3), (0x603,2), (0x3d555555,4), (0x618c30630,5), (0x3180601863,5), (0x7aaaaaab,4)],
  #[(0xf767,2), (0xfbb3,2), (0x318f,2), (0x7aadea,3), (0xcf55,2), (0x3d5,2), (0xf3c7,2), (0xdeaaac,3), (0x618c3186,4), (0x618303,3), (0xfdd9,2), (0x7aab,2), (0x63d5,2), (0x78f1,2), (0xdd80,2), (0xc06f,2)],
  #[(0x6181,2), (0x1bd555,3), (0x1bd55555,4), (0x79ef,2), (0xf3de,2), (0xaaaaaaaaaaaaab,7), (0x180c60c186,5), (0x7aac,2), (0xb7aa,2), (0xde3c,2), (0xbd55555555555555,8), (0x18630c18c,5), (0x3186300c030c6183,8), (0x18f0,2), (0x1eaa,2), (0x6f5556,3)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 3199581 6297600 157 4
private def z0 : Certificate := (decode 4096 (inflate 133 0x1e1e9650f2cbd8c1bc1887c500cf170fe8dcbf5d8300da28576bf23782af4bfee90bc2274f1ba3cf50596deea0c38560a1197a7cbf008685c3582bc3c1be085715cb182e00c1bf65143c3dd55055d17fdd217844e4716992021947a2a1a1633aadc28d3400b80306f9e3566458e81be0cc0e71821d898fd0dbdc0060000da2856d4b006a3006ae56df9580006a301f0b24df6029d04)).1
private def s1 : State := .scan 25532824779 50703237120 271 2
private def z1 : Certificate := (decode 4096 (inflate 112 0xc4967f0d888320c30af76ec71b9c8027a7a82c9d56087f9dad73a005458d0986c6e51639841a84033d4164eec1fe62b778a200f6f1483438c14dc6d5a490593cbf1b06067a6470df82022b09af47e453fedede2906871829bacd1c1101100353cc13d01c800dc881c163506a252981ef991581923d67236d06033d4df22)).1
private def s2 : State := .scan 27631413117 54814310400 199 2
private def z2 : Certificate := (decode 4096 (inflate 121 0x1098801a9e609e80e410a864967e6030cef5a1895694acf1a056ef14401ede2906871829b8dab030195c8a5cf4a5c23cb35930d9ce6d71a8363e4a0ca3ee274019dd2f4ae03faef651401ece736b8d41b1f25064fa4eaca3c967f0d888320c30af6932e300657d81098801a9e609ede72e060046c0151634246f2661800190aac2ac01119515a5522)).1
private def s3 : State := .scan 36025766469 71258603520 127 2
private def z3 : Certificate := (decode 4096 (inflate 109 0x111005458d0986c6e51639841a840392e3430c091c8e2d1ed2959634095cd2d94f94f464b3f86c441906185780c3d8f488beaf77303bbda630321ec0a14d2410d304a6491c93ab8af6e037ee9f30d9ce6d71a836d64492a056615c1cccae512fa94135d3a85c3627120f4220ac09adb29f29c56e41959ee21aa504)).1
private def s4 : State := .scan 349764723 685178880 79 3
private def z4 : Certificate := (decode 4096 (inflate 119 0x7f712f03063430c091d3e9360573fced469a4821a60dc032b8188d01a9519034a36f0fbae94b6279633dab703bbbb246173a31ee8601baa02b38c8031206cdf7b65ca636d2086ec300335fccc8de3997034f393ddc1406c1658980c077343001811f2c07a3f04864ce433ce487a0b2fb7e8264868333e0460034f217745670aa11a6a96eab04)).1
private def s5 : State := .scan 30105868023 59650867200 163 2
private def z5 : Certificate := (decode 4096 (inflate 116 0x885ae3506c7c941947dc4e8033b034261744a9694b8c7965ee1f14854600d358741819e991c37e0808a861eba52d9bddd9a86c4e255bbc51007b78a41a1c6018a1e0b27559365c008c4ae699c61ccebec084c400d4f304f6f32755b565c06a34d338c399d7d8109880180d2a9121a170daf7464b718ec6ab630636d6861801f7c1f22)).1
private def s6 : State := .scan 381086937 745635840 103 3
private def z6 : Certificate := (decode 4096 (inflate 117 0x675e0c0076ca7ca7a3259fc36220c830c2bc061ec7a44615faef6515b470e290a8c01a6a1833c064efaaa4d267d2b653e53d11ec88bc4f774bedf5b8c4ae699c6186369048651fbd0661b5665ae9d0339c58e85d8cf1d82b3e1c03a3c26f7d20c5da08580366f23a455cd355522b5187b1e436cc0d46efcd00c3780d0554c0063d71da3)).1
private def s7 : State := .scan 5220369 10076160 79 4
private def z7 : Certificate := (decode 4096 (inflate 86 0xc030a4bb3d48f078f0cebc18003f99995ca25f3a01cde445659cb31323e7f0d9f178220e69aaafb051b5ddcc5332c01bdf461fe59dcee07861f421ec094cf0186f991825ec1bd4c419524342eb8f6954e20861758c5c2e741c3a883798f7c1966)).1
private def s8 : State := .scan 5220369 10076160 47 4
private def z8 : Certificate := (decode 4096 (inflate 145 0xc678ea0060d70dea06b4d398d80c7433c7500306b86f5c01ba0c78601bf2e8d5b31f406f0357beefc6030cef5a180037a0ab337dba1730835080725c6861801e9341584bff77c10606a53023520874f61c18874300f0893ab1677e8ac8c38fe93ba2a80f752ac3c3c869857aea842b18c0c378f00e86d9c363728b1cc20d4201c971a186048e47f1d29953eee60a5dd51d595a47c97773300c7a5be9cc2e74fed83f02)).1
private def s9 : State := .scan 25465128381 50446295040 163 2
private def z9 : Certificate := (decode 4096 (inflate 107 0x56ef14401ede2906871829b8dab030195ca898fa03793c9d608fc5d1e199995ca25f3a005458d0986c6e50189249a4eb86fe62750b86c4e255bbc51007b78a41a1da39115cd72c005e21f14854600d3587418190ca249207275600ecb14854600d358741819a382433330d8c0181f02404540fd361b57f504)).1
private def s10 : State := .scan 380076543 741857280 79 3
private def z10 : Certificate := (decode 4096 (inflate 152 0xfebce2b25c68618123a7d47957c900de3b275a9bfc0bc784d21518034d61d06067a6470df82022b09af0c18755d2959f72cc4da38714854600d35874181861ea489f940b1ff3332b944be753e93abd4f8ba3f7b64c15edc030039adb07b322b003bbb52c4a06eab9f49d5693b7572b0b30019f88c367865de0c0018e47cfe1b3e2f042c23eff4784deef9a458032b3120f7026964daa187b042cb8c196b8ad13e258033d4b0f7bbc199f04)).1
private def s11 : State := .scan 417461121 813649920 79 3
private def z11 : Certificate := (decode 4096 (inflate 109 0x674783c786399d7d81098801a9e609e80e410a864967e6030cef5a18ca694bc87f0b78f00031f27bbda630321ec0a14d26d275639f1733e656e312b9a01aa5700601a79c9eec7e090ca3c3eed43ba99e4d970301be25631b0d9e1977832d715c7d90301e80ee7132319cdcad2195201bd419333e1c038547d7b32)).1
private def s12 : State := .scan 6230763 11965440 61 4
private def z12 : Certificate := (decode 4096 (inflate 121 0xc14f3cd8106984a25a186f499921fc5ccc07b78a41a1c60a6e36ac0c06572a263004268ddb91ce24522451fd77259a4821a60dc032b8188d01a9519034a36f0f8341a60014f4064f275798fd47e933ca5da28b1582eee66b85f531030180da2f91aa98de1f2a9606086986ae560cd75667818bb18e874f0ce3200c48dfa6c1bd40d8782842b1e7dc)).1
private def s13 : State := .scan 10272339 19522560 67 4
private def z13 : Certificate := (decode 4096 (inflate 93 0xc07969bebb01860c35d655f9811b7ad98cc3037fcc79afd4c5a3c570bbba7a18ffb9ddccc90ca8cc1e3c33ee51fb1158180c9d47cd54c60458b2874f0cdbd41be8f4cd36604e86f016e5fa7a7bb99821a67c2fae600140d38ac6361b3e00560f2ceea5819b31ebba)).1
private def s14 : State := .scan 168399 314880 59 5
private def z14 : Certificate := (decode 4096 (inflate 99 0x1bc3d4a61c3a54592faec1867e06b47a5f6ff561d193d4c419662b51251110f40587bfb8c225fcdf895caeee8dca063840c37b0723c3f8efb2aa1d2982bd2dd571d764c31daa83b5cf4316d315321a67842b00de3563181806034a8b28f2a99d335d60a79ebff00bacf4ad75f88ad00)).1
private def s15 : State := .scan 168399 314880 31 5
private def z15 : Certificate := (decode 4096 (inflate 197 0x1129f2cc3c300f0621ff907818791f4b1fd7765c906e5f804300d8e8063425e773b8306815c37878372fc021806c7404646f03b0001fe76004be299d6f00c00615e0c03c3c8537a3b057dd5243b28a675bc030018578300f0f00db0995c0310f8a0183c1b97e010de599158067806485e0c0bcac25a06d103e2e60184a3606143c060b2757abdba9e7abeb89f3e29e3ca586faee1780430c187734ccb2bd246f47158cfaa99d799c183c2bc18c5302a910003db2858834380d829886def561ec5e86c08de29bd831841a1d1901f7c190c6ac08ad4a67d9901e4ea261e345)).1
private def s16 : State := .power 15309 26240 11 1 5
private def z16 : Certificate := (decode 4096 (inflate 150 0xf0de3c6ee02f73b0dd3c3c378f7510a7b060f4b17540d5c1f3b031ee869e5d50c307b5493c30bdbd9eb8e8b95d76b31eb8d9e78f321d3c31d442b44780f485e113a78dd1f7982ab58fe0460c2693331b1d0d06f7835c0780343bf23780ab4077e8ac8e55224342c6287754220addf023cf1f4f6b80c2bcb94f4f1b1007b0b1388220c183c86c3003a8a836a5db100baef2ac91e1c1807430f60486e6dd1590d8660a83601bcdcd6bb)).1
private def s17 : State := .scan 59506083 115246080 73 4
private def z17 : Certificate := (decode 4096 (inflate 83 0x595bdbf34e1a0d128303e0def0f0f39126583033837e5862a50c998f07c539633e005800a7957e380c165f3ddbdca2a7818b851f044300256015e7f59f17a1c5407a0dd27955b9af0c2a3b2c61ea6200b387a970c99bdae8b0606723fa3)).1
private def s18 : State := .scan 5026970403 9795916800 73 3
private def z18 : Certificate := (decode 4096 (inflate 98 0x20d1206b85013a065d8ae6b9644e510f8ccb7012675552890bb08301f1e38e1a69aa03c995959856210c1e56652085763bba5f3d0c430312498b36fdaaafb07f45867dfe8f09bddf3cb04304bedfa09921b64c67a960ceb7936e6bc30a8cf247c2ca50e2b449519f800cb5b1a55a3)).1
private def s19 : State := .scan 75029409 144057600 43 4
private def z19 : Certificate := (decode 4096 (inflate 131 0x33cf1f4033c1bc0780ab5cf8b92cfee515f6ea215a29b4158d7e01c2836c747d95bc1ba4c1587473c061bcb82fe620ccf8118006189c1659f7f0f4c4028f2af3a085e5f3b0fc5f3b18d8ebc0c1bd560ca24e40119eb033465a67dffa114c0cb7010182ac43f9885d7219aada1825f6fa59851f07b85298d099a58d83d4a1b1a8b43a915a893903002561e80b3e0056a82ac1952)).1
private def s20 : State := .scan 3448765593 6761103360 131 3
private def z20 : Certificate := (decode 4096 (inflate 86 0x73395c8062817540dd554034f2177469552890b88f2307c2bcac061da8ac4bcb1762500078163c765f6fa5c300db08b98c0109bd986f51c566429bb52c41a9bbfcac7cb190a6ed4b106a6d168618a4d615600e147d0c01bd5078806baa187b17)).1
private def s21 : State := .scan 3448765593 6761103360 101 3
private def z21 : Certificate := (decode 4096 (inflate 124 0xc1bc18074342c6fcba300502ea5917f31e52b07a39058cbc03ded41b783e759706db0afbf80ea72a2e0bddd1301c2e6d139f30c1e56a86e40e86d9bd53540033d5e540d6cf9685fcc6c98cf52c19d6f0882b000ebb2ffb8c13e56a5dee6300442a7457650061100c07a10ae33db8c1158979604d4a0605815252500610b888de10ac0c4b6ce3d5ec10cf73)).1
private def s22 : State := .scan 3769580997 7375749120 79 3
private def z22 : Certificate := (decode 4096 (inflate 90 0x6e8601b0e141b60a3ecade0db01ef1c82acad34a6342400309d514b22fbfd1e19aaa9158272c0673dbdf59a590301ee0595837a5837a8b0443002560140a0f02c7fa80335111bc7158069e032cc56a30f63c86d981a8ddf9a0186f01a0aa9800c7ae3aed04)).1
private def s23 : State := .scan 4732027209 9219686400 73 3
private def z23 : Certificate := (decode 4096 (inflate 101 0x609e860de0c007776a725faef64608ada25ac68b478bc4f7730219aa90bd608f8a001a79c90f4996114ccb02559507954b1a482afb4f44eee26a0bf2fe63a11ae4ce40c3782ab54f8b99f300281756e4c1cf6f477352bff2c19fa3824334dd0a6e4d837a8eac31206ba99f800cb5b1a55a3)).1
private def s24 : State := .scan 5373658017 10448977920 79 3
private def z24 : Certificate := (decode 4096 (inflate 104 0x869821f19eb42f156034cba360ce7e586357b818e586391f3f2c31b1410b88f7730339a9cde46a197d0e05803780ee7a314c0b01eb7018418617be715a47c2a296061825833e0f04a1b0371afd4d18f560065ae2bf2a1b1a9658618030f200c0de3aacb5b1b1080b383eda56000322c56951601f32)).1
private def s25 : State := .scan 80203851 153661440 73 4
private def z25 : Certificate := (decode 4096 (inflate 101 0x14a0c45303d60659a087cc306219f69e42ea7bf821601eee9ee8702c01bc220aee9700290608d83346808ae3c0c378eab0190ac60f6048c01c8c6f7d067c53caadcf190706d58187b32a1d125562d880060c1b1200f736605d79c608698236008dd17e0ea80ac50c00f89bcac79811851f00)).1
private def s26 : State := .scan 80203851 153661440 59 4
private def z26 : Certificate := (decode 4096 (inflate 122 0xf7139d3c181728af077e625faefa1390352cbc2f7730233d6a92f2815985492620c00d38b01eda411d3e177cdd78060f52b4d33a595c56fb58a180768e1b7a0abd4ffba2b68e1d260aad53dba1460cd7f2a10572550078fd557ed5057c553b78fd54868b044600e47cf603d6e123e7b7a4cac01e05819430566241e8e30c01150c5b6cd700ff106f37)).1
private def s27 : State := .scan 80203851 153661440 37 4
private def z27 : Certificate := (decode 4096 (inflate 180 0x1b1878f747c18319d8a0601ae15e5d156319730c06dee298e261e7837b48ba0fb75028c033c5c79a1ba1b685a07bb9801e1e181efcbfe98c7b1e40457dba8036c26481407e6e513a916180f171b0c3d8507878311f301e0c713a2a018e83f8e55ef1d82aecfad971b617cec78bbc0c1b603ce6e5605f85bcf170a3e147b619e03d942ea3ddcc17181d79fd63a0c303d70af01f3e82ad03eddad034fd1d62db9ea6363af0300d71b1d0d06f7835c07a82ae83edd4f03e0def0f0f2b2783780eab042f37d760fb998d8f55)).1
private def s28 : State := .scan 4116268611 8028810240 109 3
private def z28 : Certificate := (decode 4096 (inflate 89 0x6391f3e5ac6dfc11a140b5c571faa8fc10c14de601e03056046a4759896915860c78186f03580c2e3be060ce6e806f2b32856004f24759897fb2f2b00a05060c8fa00c34e30f5f800001fd8f5830642b19505618036d63df7e40067be14060f2a98c7b02)).1
private def s29 : State := .scan 4116268611 8028810240 79 3
private def z29 : Certificate := (decode 4096 (inflate 116 0x83065c60d73a034c18926d9ab2e0357f13522e8bddd3da9fec7b322bbcdf6b1401822b68cb0de0aae53dbadf5bab1bee053961839f2d6f41586008ada181522b42ed158560618037be8c00d2a301edab22ad64ef7d2873183d0182ae13f980018e4109bdf4aa10578550310f604a6780c37cc8c10ec48deef34030defbb0822306f73)).1
private def s30 : State := .scan 4499177319 8758702080 67 3
private def z30 : Certificate := (decode 4096 (inflate 98 0x2173d0c1bc196b8ae20ac9b9644e511ae4f75eb0431e1807aaafb06f50575552890bfe4fb7314cccb7b9430603e0e807b6d2e0277733f33128330ea75fc4e9156b9bf4d303d606185d50882af43f9885d7219aa03aaa0b51bdc601f324377209439eedf39a9dad0d8c1ec18c07b1e)).1
private def s31 : State := .scan 95727177 182472960 59 4
private def z31 : Certificate := (decode 4096 (inflate 94 0x6de063c50113894d95c03bf4f431188518335fcdac10bc0fbff429bcc7adc0310f604a6545690ca91f50b042e1b1886e1e410967c7b2a00c4c7cb1ec9950e7a1833ade3aad7043f8c83066bb13522b0c2a23060d88b135c41603d1c56437187b6a96ee7958d354b755)).1
private def s32 : State := .scan 5228773641 10141655040 67 3
private def z32 : Certificate := (decode 4096 (inflate 97 0x33fcc36acc6e656e312b00a7a3905725503000a41833561924060ac3a3c259f002c018335d6019d54de81c1587fba7cc019a32b3ae595e1830e7923e7d620aad77e60012b9042629169943266f69f582692530a1a6ba1830c57b042f97d760cb5c561366ca8c7f5439ec49ad52)).1
private def s33 : State := .scan 111250503 211284480 59 4
private def z33 : Certificate := (decode 4096 (inflate 82 0x6dec6e6bf9991bc72c0319768703d6a5c10e1868344a0d906073a7e7bd22c181afd4e6c6f01cb9bdbb5a9d030035733c725f3d8730daa56a296eaabc034d685af18fe8ed4c86e322c58619edab024071907245bc23ce30063d71d76)).1
private def s34 : State := .scan 2587221 4801920 37 5
private def z34 : Certificate := (decode 4096 (inflate 117 0x14f033d63ccebc312f171e686e86780f007c782abcdedd5e065c60d73a03cc8c0f3c5c03d2c3beffa6f8959d72c318025b80db1165c63004b6d4ab42dfb5b2484303ca56bcc1585ea7189e96861e1ed82fd8018d971f33a798138e5bc1fb0031b1e6e61758787ae01841a850c6ac08ac19aeb1e9c5830bbcab6231b025ef67ae3a716d)).1
private def s35 : State := .scan 2587221 4801920 23 5
private def z35 : Certificate := (decode 4096 (inflate 119 0xf5c6cfd1007501806b8d8e9e933abd4e363af032ef0f52a33728afb5c28f9919e98309a0601ae363a1a979587b0d8e869b301e1e42b00c7a56a2dc030fe8e36dba8fb90f256015e675bd266d4b9e2bcb94f4306747959172c6003ecadeda9bb0d0660185c6c30f5f41e0c9f2b00d754371e0ad0f53debac61e0c182bd2b8bfab4543ba98f37)).1
private def s36 : State := .power 15309 26240 13 2 5
private def z36 : Certificate := (decode 4096 (inflate 109 0x1f40dbf6fecf2b0f4c755331edb2bc0c6295e9f3b7991e1878b9e02d4aa3c0c1d86303c30f177cc99be161835c280f32303c378ead2d2014f0c1bc1807f1582ef8f1da990dc65c8792b00deb81b70f0f5d4ac63db9bcd4aa0018dbc61bed62817673a860031806ae60f618c0f8500de9580d75efe08591f3b1f4ab)).1
private def s37 : State := .scan 3614653917 7088998400 127 3
private def z37 : Certificate := (decode 4096 (inflate 103 0x3c5de006301e62859730220188fbb281640c515e9401842e2237842b0310aac33e3c6087c566718a83eaa803b26fd2940e15e561d1605ecc37a842b44f6eac862cc5831dccad20034f019662e13ddd2fa437a06b08a0f57b173054e8c01bd40e5ec1bd4c41936561829f585831e031a6a963d917)).1
private def s38 : State := .scan 3950900793 7733452800 73 3
private def z38 : Certificate := (decode 4096 (inflate 101 0xf9e07879593c1bffd0556bbdba81403c29063cd0dd0cf01ebaa116075e2e4ba200ea2c660b0c9210b94ffb8c72018a05d5b634dfa27239c219ef03dcd440d162cabeff4797dbc0fc044cbb02c0a950f132467c1e0886004ae4003c0b7a38b0cd8df07c88e30e8ec0063d4b0679887a8b04)).1
private def s39 : State := .scan 4959641421 9666816000 73 3
private def z39 : Certificate := (decode 4096 (inflate 108 0x91e010cf06048e705a37dfe8ec0b780502ea8e2b94f6ee7b036886d93180fbe61b553d1db004edd0d30af0603755976fd20c8d0a2d324e50257200c60580378eac22999b3831ed94b852aa2c6e656cc3578216c1f7fe8537980780e5e572092ca8c03755e9161519e48eb3168f6569a0755dd1560cb5b1a55a3)).1
private def s40 : State := .scan 5127764859 9989043200 97 3
private def z40 : Certificate := (decode 4096 (inflate 122 0x2379bef49155057655030188a6065b8080c155e877bcfe7923acc480737b842617299e5e5590a060ce6e806f5064cab830623523e7b023f042b80e58c0ce6a68c01bd499572085182360c37cc8b1f6a82ac00c68319e06c086b0e6cc603aaef2ac8680f420ca92022b09b8ddc072084da956006341ada56d018ee8c30000c31249880c3cab0795a5566)).1
private def s41 : State := .scan 5127764859 9989043200 73 3
private def z41 : Certificate := (decode 4096 (inflate 157 0x17261b0cf06f0674272061bddd4b2e0c75a491c60d500063e4ce6f2d6aa4cfa41837cc8ae33966065b80932ac932e96deef9e58f16302c01bc7560c087c6580378e544c70ba82c0183140baa6206e42ac183d2cbaa3b6031db8606170a02ce9dbf5e21ede81af4bf98e843e33d6da15d272c866aa43b42b04e5909bdf48f56018cba137bbe79608e8a000e47cf6f4995709cd8c502ea8e2c1810f8cb0296606044791be060c69c838b185792682c6c3f07)).1
private def s42 : State := .scan 6136505487 11922406400 79 3
private def z42 : Certificate := (decode 4096 (inflate 107 0x4261d6fadc62573ecb89dee614343735fca8415c954876a737910c5b60864c3032d715c7d922d042c42f534600dea4cb0e8c520c315ec5cb10a3046c19ce2c53ccf850c0c5df00b84260dab91f09eb042d97fabab91ec23c86004ac0357ca8dd7b178601a6ba1bcab061349f302708f81430018259d550d4b)).1
private def s43 : State := .scan 84061719 161113600 43 4
private def z43 : Certificate := (decode 4096 (inflate 192 0x3f17cec787ba3c7831703781e783780dbd1c5689edc3c3031d0c3c0db05de0d71b563cb0a04346e8601c6de01863a3e0c374031836c781c1565690c0dd0c03c93c0f0c747830f03740bb1f0afbf8799354e3c163603c93c0f0c7478307a83f29917ebb9ac58b031c2067af01b003012fd2ac10c5e163a3c30de0db01e75537e183c787f4218e8f0c1bc18074342c63cba30057833772fd7601ebc0ec0cb7b98d9ebf2a959e2e14ff1030617a9821a1888cd74324932b21b8700deaee0c0019d556a55c186128f140a861eb546c0f01b52ae0d237b3d71da3)).1
private def s44 : State := .scan 3154526613 6186762240 81 3
private def z44 : Certificate := (decode 4096 (inflate 90 0x247ac378300e86858df974690bd8572c604e1a54007dd3735178625e2e176566158843794ac1e81c1587d087c4c067a988165d0a63006c49ca042ec324842b0cf8ba38c70819ebe5e575b185ee31745601a780cb315a8c3d812033637c18c6bab00c6f23f04)).1
private def s45 : State := .scan 3765080151 7346780160 79 3
private def z45 : Certificate := (decode 4096 (inflate 114 0x294ded1741806780ae9bf98d9833a50e6307a0ad6aa6b7555f60af6085749cb2299996f72860c07c1d00f6da5c04eee8d81bb515b470eb1056555031d08a607ad2484581437e8ad1337e29915a433c06738b106a6d14b067cbc3739a9cde443166821830db23046c1966404300c37e9e096f2661f421ec060d38b2eac2c199f04)).1
private def s46 : State := .scan 4375633689 8506798080 73 3
private def z46 : Certificate := (decode 4096 (inflate 116 0xb94f793dded31a48aa82ab82ef730a186110a9fee47f28223280300031b995b8c4ac029e8e4155e87c5ccf99a08f1600d9bf14c9017b30dea06c30f40f734a8a6abf723dfc10ae139646c19cfe1b3e2f04545006134fb4f217f28221a175c860186f03a8f92af04a1b02360cd7ea7052661f421f5855832a0ab83002267a98cd99f17)).1
private def s47 : State := .scan 101758923 193336320 43 4
private def z47 : Certificate := (decode 4096 (inflate 106 0x3243c318180da2b900f3237842b96f8b9980ed1c3f2411594001ccfa56c9f4156c9ff71822b68e1d620abc4fe6364c6adc606f1c58302a7bf4001d55419365c9edd478f68a60c5333da8f0601a6ba18353655042bb5ddd1b94444011ba5d68035733c725f3d85305d531834fad4ab06542533401e231d66)).1
private def s48 : State := .scan 3977446599 7733452800 73 3
private def z48 : Certificate := (decode 4096 (inflate 125 0x1ea530031dded3181831abc10f0bf5deb6d1c38a428c37a81c15ad540c0018dccadc6256014f4720ab10fe62175c866ab6860875bc0ff59a5936a861ec0a0860869850d3ce4f77b4c6c04760aad13bdfe083c0f5a170d6f472c0d1bf00f438196f72e01887b025306b52afb63d2b47e090cc80c37b0633c99560cb5c57e45831dce86c09198e6e59754059f17)).1
private def s49 : State := .scan 4747274973 9183475200 43 3
private def z49 : Certificate := (decode 4096 (inflate 127 0x30c2bc1ba1806c38544a50de98a81fe769a428c3622ebbddcc08ad3d83d42b36e5914ccf5a17b08f21801c367c79015fc4d2cad218379c606f9f49d56f3f072c62e75e42a274f986ce73dc8215dd72caf42f539bc8d0b6b042d03eff8790426f77c9b4156f690c00290608d8334686858cdb2ea844158e9e1852a26309443dbdc0834977e8603f020d0e6f3d71d1e)).1
private def s50 : State := .power 4424301 8055680 29 1 4
private def z50 : Certificate := (decode 4096 (inflate 136 0x3af5c2bc7818d8d8081ab83e76019e5c0c030af4aeef5d80eeb624300cf2ea5c69c183c8b16eb0b00c0dd073658180f4de5bc0dbdd8d11e03d21783057b325e501e2e3fcbce96609619d7cac78a7b8ac74f7462981eb030c2ea81d81432edef300f0882b3afd3d85302d97456437596dca87a4cab0f0624b569443dbd26765f9811bc530cf6d581202bcf7842deee3cce8c183d75bcc6a0ab)).1
private def s51 : State := .scan 218210949621 431011102720 137 2
private def z51 : Certificate := (decode 4096 (inflate 91 0x4a3ad0b86c4e255082bfaa80ce95b29f291bc0e0aeeaa4d267d2b653e5352821d70d9cfe6665606a941129400673f8714e3ee53feebdf4ad8069240e0ac300456d1c367c020860607f03124dc833bd066f47560630065862bd99218012d636fcac00ff2ce6f04)).1
private def s52 : State := .scan 5074673247 9795706880 47 3
private def z52 : Certificate := (decode 4096 (inflate 119 0x31ee8f830627f1895cd338c399e8205044550257c9eef698c0c87b05d51c82ab9cef79fc8f9fc38a5d20aaf23e2e67cc00a05d5b90673dbdf59a590301ee0418629e8ec1571a71e1ed8e9e7866fbdb2e53187b1e821c70d06dbdb31e06c5415b57e605b21371932b061340c4937cc7555833b1503482220f83c303061aeab066dbb9fa5ad94)).1
private def s53 : State := .scan 5897593233 11342397440 47 3
private def z53 : Certificate := (decode 4096 (inflate 109 0x758bbc3c78cf42bb4c60643d814203c720aad6bdb8c1fccccae512f9d7fa4eab4cdfa7b35d0e058f01b016dee61434d7430618af6085f2faec196b8ac26cd9518d5e085a5f3b0f28f3c3cd818790426f661abc10c74c9d4d7420c7ac114b2caf03219372b42654bd991bc3c1891ce860c1755de0c3db1203c9d4)).1
private def s54 : State := .scan 4424301 8055680 37 5
private def z54 : Certificate := (decode 4096 (inflate 80 0xa7a0d2a2c18d8e8c0c45303d685ec22f0478503e75f8ceaef2ab39e2f216706bbe09cbae67b3e18ca19a99d89a00e490159d54de1e3c4bd815859d56ae61e58c5c28c1ed5eedcb1bade830159b7807f7f6a3eeb4e2b0f25538)).1
private def s55 : State := .scan 4424301 8055680 23 5
private def z55 : Certificate := (decode 4096 (inflate 181 0xf0f0c18d8080bd6dd1b922a9747d6c18228781833da2fb5bc0e360c7b52cb037419e95cdf3b1bc787b63a7ab2783780d9f172ba4e58067818f3437433c078f58216c1f7f7ec1cb0be76061bded7181d0d0b1bf2e8c015e0dd02e0895d20aad37b751e3c333fa06af0f9d8f4fe80ac8fe006f06067372b7698d1fa716066de84bc1bd53de146812897d14f81f77303f74f98033d9043d2fd7600e1c5215189b415d35407baa3abed3afcaa674181aea561f96248b171fe461060c5b53caab52c5c6de060c5d73ea0c218f37)).1
private def s56 : State := .scan 11834668377 23427072000 127 2
private def z56 : Certificate := (decode 4096 (inflate 127 0x42e9b8dab030195ca898c0109a301a890b948c0190a8a54e941899c1b9b29940f665a5911792fe163af03c30a34a25f3a005458d0986c6e51639841a85dcd29bd7ebb01cd338c399d7d81098801a9e609e80e4006e44164efbaa51a6953fdd3e61b39cdae35248449d5830037ee9f30d9ce6d6c39bc88b000896cb95150055aa570afd44c1ca630f62e5601c8e5522)).1
private def s57 : State := .scan 12998734119 25694208000 109 2
private def z57 : Certificate := (decode 4096 (inflate 113 0x14a6046a410e9ec38310e860018c0086f08194f8a42e670c85634c15c0c0628ba5913f8febb1e4803130d9ce6d71a8363e4a0ca3ee2741e844164effaa1e1ee8063483bdb2e5454015603492032759a7dba81464298d5b8c4ae699c61ccebec39bc88b0cf7766a5600e1c50f5971801abf89bcab0013a858de38b0060c7f504)).1
private def s58 : State := .scan 194010957 377856000 79 3
private def z58 : Certificate := (decode 4096 (inflate 138 0x32e361b3c3113a7cc36739b5c6a0d8f928321516d29e57ebb1e1838714854600d3587418190ca249239276cd50f003875beb71895cd338c30c6d20861c37163406a242ec20c07c7a87893dde60acf001857837430006ead03bdf9c98ceb3d414018620ac631e19d1e7885ca679c90f4220aaf77b751e660064ba314830c57b322b1e29b79678607a73a630032e38ac26e31c59e246f1c563cfcb17)).1
private def s59 : State := .scan 194010957 377856000 71 3
private def z59 : Certificate := (decode 4096 (inflate 116 0x91e010cf0605ca2b16821f298c6ec30d9e18ab48e15c64181a94c08d4821d3d870621d0c00318010de1491552793abd47ea7186261b39cdae3506c7c941947dc4e8033ba5e94d01f7733c0063a9fee9f30d9ce6d71a924224ee1aa1e1ee806348679c9eec279d042c607ad0b19d56e1469a54c0fb6060069c580f3d6445d0faec3e55)).1
private def s60 : State := .scan 5626317753 10970419200 101 3
private def z60 : Certificate := (decode 4096 (inflate 106 0xc115b43032894a00c2533c85c5a6476c303001483066a23c8cb81f176387306f57d0378e4cb08601b370fd1959472c60673539bf1156e003fb4f0186fb842f1e061bc0d6280b8f100de39346c012b90426f661bd65f43816f65c30c086b0f105896d2560f6ca50c006390425bd830c301ed1f2c0327166)).1
private def s61 : State := .power 6690033 12595200 29 1 3
private def z61 : Certificate := (decode 4096 (inflate 242 0x1e0dd462146ee67f618e81d44ccc6c74341bdf24554155c6f6eaf5c28079c4c3c3171e69ee868fc10ae577731d0c06031ed87721e3c0c600630069c5705bed6280b0c930ad99742ec23d813d281c290e296063fb8dd7b32821ca9923063dd0cf0605ae6cbc2fb7507c90f4215ee7b731a433c85dd158277b98c0d4485c479183e1680ceb78ee5e1a617ec78b43e763dd1ae01801b440171c6a0dfd8603c183c033c030c7ad0f2220143a183d0906b801e1e01e2245222ba8680f170319e0c0b945430f175475656931865de3c3060202bf2bfa9c05fdb3cedcc743a7860619deb43000a8f2a8d23c8c460d2de3201812f304a6475c604cc07338c01a6b7982c9e4eac1dfa9ceea80ae74e7d839591ebb)).1
private def s62 : State := .scan 8917813989 17734041600 397 2
private def z62 : Certificate := (decode 4096 (inflate 125 0xc08d4821d3d870621d0c00318010de10300da493aac011a9043a7b0e0c43a1800630021bc20601b69224042e6106a100e4b8d0c302474f60af62f22403026106a100e4b8d0c3024606922aa4eb00c4be7b0e0c43a18006300061ceb800e4b3f3018677ad0c001bd03dc98220009ee4215758250e5bcd8dc8348ab060039b1b07c5d006086771010cc41629704)).1
private def s63 : State := .scan 8917813989 17734041600 347 2
private def z63 : Certificate := (decode 4096 (inflate 122 0x21a60dc032b8188d01a9519034a36f0f8341a613485632a6030c73a45227d1fd7733830c2bddbb1c6e72009ee4215349a428c1c28318c011a9240e4f2758180c10e9e80e410a864967e6030cef5a1800547954691f8a3da52c7461c60a6e36ac0c06572a263004268c06a242d8f0382c9d5600f82022b09af0c25bcd8dc82d72f89e646357d2960fb32)).1
private def s64 : State := .scan 8917813989 17734041600 311 2
private def z64 : Certificate := (decode 4096 (inflate 139 0x1bb7638dce4013dc842a693485183850631802350618a06bb2793af85ef730a1bb7638dce4013dc842a693485183850631802350618a06bb2793aad44ff3b487b7638dce4013dc842a693485183850631802350618a05d50193c9d5a0b97003700cae0623406a54640d28dbc3e0d06984d2158ca980e1d6a93c9d62cfb74363728b1cc20d4201c971a186048e9f51e55f24030b348a44754fbb9834b)).1
private def s65 : State := .scan 8917813989 17734041600 241 2
private def z65 : Certificate := (decode 4096 (inflate 138 0x2219cdbcbcc03086b7a07605e1ffddc64041a0d309a42b195301c3a279099833492756205fe760601a130ba2512172f89c258d5b63518011bed80e6d0593aad5cff3b006760684c2e894485cbe27096356d8d460046fb63d81694b2b7964fcc0619deb43000a8f2a8d23c8c460d2de321e390593ab5372e88806760684c2e894485cbe27096356d8d460046c0c1e8e4164eab133fcec030019dab04)).1
private def s66 : State := .scan 9747378081 19346227200 241 2
private def z66 : Certificate := (decode 4096 (inflate 109 0x609d002a2c684c363728b1cc20d4201c971a186007a4d0593aad60ff3b5120d12adde28803dbc520d0e305371b18d8694c10f6050a692086983700cae0623406a537a4d276180181429a4821a60dc032b8188d4a06f1c93cbf1b06067a6470df823e05700c5ae220c830c2bcf582162410d306e32858067a47b22)).1
private def s67 : State := .scan 9747378081 19346227200 163 2
private def z67 : Certificate := (decode 4096 (inflate 122 0x22790998300d4f306324b5b60536a522688fddd9a1858e6106a100e4b8d0c302474fa8f2af920e1484180c0376c0723ae1850f1c82c9e4eab093fcec18864941947dc4e8033b034261744a242e5f1384b1ab6c6a300237db018050362d2c88b2e7964821a60dc032b8188d01a9519034a36f0f8341a613485632a6030c1be6522911a93eeecb0de6f04)).1
private def s68 : State := .scan 12236070357 24182784000 105 2
private def z68 : Certificate := (decode 4096 (inflate 98 0x1fda8dca2c730835080725c68618123a7d47957c9070a420c1ee9644562cd01e14f95ca25f3a005458d0986c6e51639841be3a52b2efc2c75e4286110a9fee9f30d9ce41f0091332813ce4f77b4c60643d8116911d70d658980e6b6c1ec7a87c199e50b0008941986d5812034704)).1
private def s69 : State := .scan 13895198541 27407155200 103 2
private def z69 : Certificate := (decode 4096 (inflate 103 0xd879995ca25f3a005458d0986c6e5163f11574a755faec78639adb29f29e8c967f0d888320c3060af66522312fd763c03a1a79c9eef698c0cf147a085c27bb99e06cdf7b65ca636d2086ec3079e106185efa50e6351608630066ac3ad926e73791d230c0115b437aef0a060c69c833d2cee704)).1
private def s70 : State := .scan 15139544679 29825433600 79 2
private def z70 : Certificate := (decode 4096 (inflate 122 0x19f040456135e184b79b1b905ae5f13cccc2512d886736f2f300c21ac3a252f4b222b91680f170b9d19d2b653e53d192cfe1a31b1488acf37dadd028cef6cb9515005583d0193bdaa878bdf4ad94f94f447b222f13ddccf00bbc0e8c84defa50e6352e085907bbb24f00c45303d6a5c10b0f740182533c067b264630066a234b2b00e47762c18ee704)).1
private def s71 : State := .scan 207391023 403046400 97 3
private def z71 : Certificate := (decode 4096 (inflate 96 0x64d71063a64341833aad0ea0cc034d710566bbba3600ac2c182ea80b1866c0ec378078f0362a0abab49e19e0173a3cf10b94e9161fe660053c3c300de116a58181835d6181efaf14f00f24f00c45249f5f2998079218d7558f09c588b2e3f299806cf034a90f4180acd8145)).1
private def s72 : State := .scan 207391023 403046400 79 3
private def z72 : Certificate := (decode 4096 (inflate 99 0xcd8e874f0339fc38a428c37a93415b954784a679c9eef698d248ed8063ea7183f1faaafe26a5043661878c0ec378078fb20603d0182acd8ebc8518335111bd803c30830c19f002b4346eab9b41566c0b18de02b80fb75070af93f658c0860623e5e6faec180033aa986d6a9260fb00)).1
private def s73 : State := .scan 207391023 403046400 59 3
private def z73 : Certificate := (decode 4096 (inflate 164 0xf06032ef06b8500f38987862e361e22086aa61e3b018a100e4b8d0c302474fa8f2af920e1484180c0376c0723ae18676009786235b30347e4522911fcbeee63c7d932caf3c1bc1807cf03c033d2de030558e9cc0dec98300d208545401569c80359c88449d76e7f538d86cf834ae512f9d002a2c684c363728b1cc20c18bb694aebb7daee8a78a66778c9e783783134034a8d58690062545761cb0c6036c5620acc1e434c2bc1ba18010a31d55a1409583cab0430be9631f)).1
private def s74 : State := .scan 6429121713 12507033600 73 3
private def z74 : Certificate := (decode 4096 (inflate 99 0x3c2bd10034a8c2bf5deb66a18b324a803090cf3921e932bd8f8bb1c3ade3d8b95a890b888deef0618a7a39609a494076896b1a2d172b2ce599ab0eb6492669550315b63730034e82242812b906646357b8c23735ed66f727891bc060abeb486001483037b072be3ac2a33cefcd99f17)).1
private def s75 : State := .scan 13520556693 26601062400 67 2
private def z75 : Certificate := (decode 4096 (inflate 146 0x18720e1484180c0376c0723ae18676009786235b39c802ad35018067706c80c256d59969644ce1fbb99f0e306e0195c0c4680d4a8c81a51b787c1a0d309a42b195301c3a27257ae9644c63faee5130d9ce6d71a8363e4a0ca3ee274019dd2f4a5c03f858e8740a3caa98a0319ee8f0366fbd066019e39055c87dba9e18af03cf17066bf9b5821781eee8d7f9701f6ea60063c3db05df23acc48f5601e1ee35359f31fa904)).1
private def s76 : State := .power 287671419 554188800 59 1 2
private def z76 : Certificate := (decode 4096 (inflate 142 0x3ddb8900ee6cca00c18dcc1ecc8ae23960629bcc7ac10bedfeac2633abbcc4c61bda915a1328f140a861e6f65cc7b2e5454015691c2b8c830352981efd2b1a816cb470e290a8c018014993b2aa923aced4cd8618a1d799dbdf4ad97482ad83edd418f1e2ef03af33b7bbe4da0aae77b753d0a605b031c88eacad2617030e1d870f4716619778f00e9e1eb81ef1d67865c03c78bbe0e56000c19f002b18348ab)).1
private def s77 : State := .scan 17547956559 34359705600 65 2
private def z77 : Certificate := (decode 4096 (inflate 108 0x630f1e0608ada3871485187f5042ea3ddcc0d4d1b8ead43bdccd0bd4d1ae8ad03bdcc6de07fb751aa90d16085c07bbb8ce7479e07ae394cf0197682171bebb1e032adbd066917169304421d87d04c8b283066ba27746f1ed9e0173a3cf15241c3b59662cbbc78074f0f5d5b61e19d00f367c1cc0039f2b181b4)).1
private def s78 : State := .scan 287671419 554188800 71 3
private def z78 : Certificate := (decode 4096 (inflate 88 0xafb02d909b8c156969afc6757a4765f98129c52c0c7f71bf50ac609cc3b0fa08f19a990d861e960dea59818c1e3db3cf2e01e3c5de1efab4fc080186780f035980233e794e296e9e7baa9606f2b1eece3d8120c795f6347ccd20c52b18eb75bc23251f)).1
private def s79 : State := .scan 287671419 554188800 61 3
private def z79 : Certificate := (decode 4096 (inflate 112 0x185ee300f9921280308ae3ec9168f1e30d9ffb4f0f5606de2f20c3cf86296568481b057d1869162faa88c2918c1ecc8d74c61e7fed7955bafc080f32f03cf17046c1938822d658675e6ec0792781ed8e839241585ea704eb9b0e630f66456304421d24842ce7207c2fcc781ebec400f7ddd83e0059718f4cebd8b958fa55)).1
private def s80 : State := .scan 12369871017 23842713600 47 3
private def z80 : Certificate := (decode 4096 (inflate 87 0xf33b3ce4ce40cf5821970c0c851833561d6c9203056c5535723e7d62c0bbc5e41879f0c49238b0a88c18362a1e9158069ae87035882ae6d2038761e410967c10f34c86c321d24bec3655cea1ceb9b6c8b4c8ae677746e5031c206dbd8391e02c5d4)).1
private def s81 : State := .scan 314431551 604569600 61 3
private def z81 : Certificate := (decode 4096 (inflate 150 0x20dd86f03fdba8b20603d0882bda5c30dec18cf265f5a4c7d940799781e78b81863d8239658674f7d0f00f1e1ed82efbcaace7e0400c33c00b8c7158c3948c187372b18fb2aa59b19ed798a032adbd0669156f37b99861f43db3c02e7479e07aeafa8cedcc61e0f376f3601e5cf1d5613dba9e9ad0bb85630b8db28debc0e5fe80046f28a99652b3c078e2b21a67db4c38bf3eca0dab022b1e24a61ab99a5456063c00dbc9c165df07)).1
private def s82 : State := .power 6690033 12595200 47 1 3
private def z82 : Certificate := (decode 4096 (inflate 115 0x3c5c06031c82137bbe00eab047050061bde647e08cd964433ff6d22ad978bc830c016d8601e63798ace61d8700dea3aad67fba7b4290c938053c5d122c606f50606c30057af03d8bfa7b860d8598c6c0acc4bcb176250007f69e033d904386181935d0c1a9bf1b80dddd3d8761e410967c10b45feac3a33888603cab8e8b958df31)).1
private def s83 : State := .power 6690033 12595200 59 1 3
private def z83 : Certificate := (decode 4096 (inflate 91 0x437d0006f701c6f730cec193a1bdde692530d88b2ea80cbfd324847bcad2a8636dab7646065c6c367fcc780f8b97c3ebbc8508c2878e2b91edd4c31d3c3c1e6ede6d581183241e3ddab25d3306e301036618f241ea83053df77befb01c41ed3930c14f7e1bd31)).1
private def s84 : State := .scan 6690033 12595200 43 4
private def z84 : Certificate := (decode 4096 (inflate 125 0xf27f2cd8e8678ea0074485d86491c5c27dbb3b9e42e2d325c5025723acc4bcb1e31618196b8ae3ec87acbe860d4d8b478ad0b84dc6fa600c19e63a02cbaa07055b9f5b6c97e9757cec3c0fdbf0158be1e2f006636da601baae7cb060f5d6f31a7981816a5980e48ab0f1e6bac14f2ceb12da4ac1edbc303d9ea5819b59ebba41802ce3d2ca799f8e31b652b07)).1
private def s85 : State := .scan 4769993529 9286860800 73 3
private def z85 : Certificate := (decode 4096 (inflate 131 0xc18287433c186014f2a95eb77bcfc0768e1b7a0abd4fb76b430bdf4a1d49cb89edd0f866aa42f582163032d1ec7a18069043ecc808983e013f9527a4f29d6c82137be94398d4b822c28030a6f32b7181bc0ec081bf00f4306a6bd6095a01c26e3b69003cadb4866f79801abc10ae77bff429b0633c71590d0c45249088d5d1570600523187abbc180c3798d41583000a3caba3)).1
private def s86 : State := .scan 6616442637 12769433600 61 3
private def z86 : Certificate := (decode 4096 (inflate 103 0xe471185c3627120f65dafe04342ff99995ca1bd1cb02a65c30a8b0f3ff6835260aeabf4675723d8478ad09de8322d329f8322c563d6e4c28601e3f555f60dea07055907dba838342a33abbcab2560c90833d902a1b021d6a560c07b1e4301a120cab4a06f1c5844c60068f95a133e5bdde5145)).1
private def s87 : State := .power 290871 524800 23 2 4
private def z87 : Certificate := (decode 4096 (inflate 148 0xf6af21bf91bf51c6ee6f0c1bc7818b8c3c19ebc0dc36e6180578f52e07d76060f0f5d4ac1eba96f7d03035c7372b0300e9e5533cac3de720ee549591f5b2bc33af1e2e36f42d86c33c1bc1800318053d0175d521218eec5a2e745faee400399f4a1cde82b6aa93499f48306f821e70d0618032f9e5811620cc01bdf4600695180f6d58f410b09f5d8f1fb02383ed62e7463c5c6df8018db3cb00cec193aa5a0eeb958b7fcf577)).1
private def s88 : State := .scan 11244200247 22167552000 101 2
private def z88 : Certificate := (decode 4096 (inflate 110 0x797887c521518034d61d06067a6470df87ea445d57bb9bdfba7cc36739b5c6a0d8fba49d5695f538e2153fdd3e61b39cdae355093ab5cfe0403c5c19afe6646f1d82bd2a87bfcc3adf5b8c4ac029e8e415c95406079e060cd7f031248e415741f6eaf00cf03066ac3ad922aa0ab14043355942c6058152a1c4e3f04)).1
private def s89 : State := .scan 12290172363 24182784000 73 2
private def z89 : Certificate := (decode 4096 (inflate 117 0x121c6fc1011584d78612de6c6e416b97c4f3330944b6219cdbcbeeda591161cf2c31c262a00ab48e15c64181a94c08d4821d3d87060306781c164eba07f811e0f91e295cc77b99863cbcdf7b64c15ecca08a8a03c5181e78b8f35fc0c5d20ab20fb75028c034a8b40f77330029e1eb81ee830366fc455b8079661e780625b49583da8b04)).1
private def s90 : State := .power 261493029 503808000 59 1 2
private def z90 : Certificate := (decode 4096 (inflate 132 0x3000c70bdfab280308a60581b4545027923acc480737821830d0684c6756061ec78b1119ad1dbd1d8dcd615b5a1879bd0556b82df5b8c4ae699c61ccebf4993aacd32e18432c9b52b98fc2187bf2cf12b9077a0cc033c72c0e1970cf24f03db1d1f81600de1105777a9c1aea463348eaf521d060cd7626a45631f6501e65e07aa459718f00e9e1ebaa10c0940de10b300baa4cab)).1
private def s91 : State := .scan 261493029 503808000 71 3
private def z91 : Certificate := (decode 4096 (inflate 94 0x363afd4e0a4caf17fb98742d78c7f4b996719060c30a1efa18b3835df174c57e33906068cb29feac398cf52c1bf8eb03183fb2bc78078f0f747c79d3e16050a7e378e33007129f2ce51496f1efc8581baac7aef2aa7a06c14f4d62536598018d162b18db6de5bc23251f)).1
private def s92 : State := .scan 261493029 503808000 61 3
private def z92 : Certificate := (decode 4096 (inflate 124 0xe7b7a38ad13bdcc28601e3ec8180f580432ed5c8eb3129f4155e6f6ed6b0e0c90833d902a1b021d6a560c07b1e2b1825b483046c19a32badddccc9ae860c315ec10c67e76b8078f17781d799d8a45a08f5961bfe63c03a787ae07ba3c0d168f15c2eee67803d0008df223ab30067801664c5e3105b679e5c136564400f7ddd83e0059718f4cebd8b958fa55)).1
private def s93 : State := .scan 261493029 503808000 43 3
private def z93 : Certificate := (decode 4096 (inflate 194 0x3cf1d44946eb66fe626b3e5715def3fcdc3f9c5649cb2900cacc4ae92fb7d2e1806d845e08783f3b5df4fa8f2af920e1484180c0376c0723ae18676009786235b39c802ad35018067706c8570c2ea9349e4f276d07fc08f0783dd508687a9c6c3cef19079cb08301f1e525021d6f00a05d5267e5522523e7b7a4cab48df807a1c0b1d556090428c19a888dec00390426f661bd4996280304a60cde81b1a433e586096f03b01ddba8c0c7a4028140302280cc9eb8316499d7d8142007365f0c03002360c834a21ede8e4164f276e27fc0df552b9be761e0fcfb00)).1
private def s94 : State := .scan 8106283899 15633792000 43 3
private def z94 : Certificate := (decode 4096 (inflate 101 0x31d400c1ba899ca8ae5b96300190a6356e312bd0410ae339652019cf96b7ac134d501e4cacacc2b1086f295b499747b753c3c3db00c28685ea7370fbb5c1eeee60302d98f030dec0ebc5e418600b8eda0c039b33e2f9585467560692499582f6ed6b0e0cc4218f7c75852982bd2dd571d02)).1
private def s95 : State := .power 362716137 692736000 47 1 2
private def z95 : Certificate := (decode 4096 (inflate 114 0xfcb0c537980140baa11057f4ba7b0ec3c8212de82b4afc30cf67c3124fa8cedc609ed0a4379625f980c75bfe91e06b663f551f82175bebb87f99781e78b8f250b18d3ae037773053df43c03c787b60bbc3c3d75499582ff730e85af1bc9977a7318f079bb79b03b0de8ead74e0c78b85cebcdd80d9f322cb827437c28c3e9f5)).1
private def s96 : State := .scan 362716137 692736000 59 3
private def z96 : Certificate := (decode 4096 (inflate 101 0x30af5e07b1736532171b9cf1d69a70c6ded5ef2b47cc63c78b85cebcdd83e2e5723bb9829e78b9d1e0fecaf5d57791c36da59461e5cf31031e5d4b3b530261060c59a8661a7187af31031ed8e9e1e0f28a56837fcc061a718d9f752c0cdad3658181834e4c458c7e4f61580eab3d335df00)).1
private def s97 : State := .scan 8435259 15744000 43 4
private def z97 : Certificate := (decode 4096 (inflate 87 0x7b3a600c6e2754bca86270589256160188b18fce336ddccc6f171d7566c740a018d80df302ce1e8f98f40ea5be143d20874f6a0ab41dba6124e20c314c7ab96518197787a7cac0c62966187baa99f0041819ea986f59c796a63a0db6d619b59eb57)).1
private def s98 : State := .scan 326081807163 643597926400 89 2
private def z98 : Certificate := (decode 4096 (inflate 91 0x3c1e6cf9fc526ce7aa0600063e4f762d1e2cb3ddd6fadc625601a7411194001eabf7758215d272c305beb7189583e01042e13ddcc0e656ead6d823a28060875beb718c558269aa90ed0ad4a8854c0f1c5600ed0c0a595abf2480c4c0736e3575813e61b566504)).1
private def s99 : State := .scan 7583297841 14627225600 59 3
private def z99 : Certificate := (decode 4096 (inflate 133 0xfceb0f55fba7cc2491c82baaa803c7eaabf89ba4158954a54466ba1066d0ae977744c61bd8319f2f0dc3c8030379330fa18a56019ea5895410de06000c29060cd4446f0182ab8dfee8ceae47b08f178bfd587467110c079571d0230585816c849857b0438d306139876b0df32304421d24e9d5a6cb0d887b7ccfb31580600f4001bd77006781f074183270606f2b06f62ca80eeb66)).1
private def s100 : State := .scan 10518767973 20112435200 47 3
private def z100 : Certificate := (decode 4096 (inflate 84 0x78b8e3523e7e5862878e4155c877b9bc314de656cc3d482202807830a1af1ab030f608f9965733d9f0c650bc9feac26ce067ae8cc6c75e06285ae67cc8e54c877a64908f795a3e6fa79827b5056636da601baaf10581849162ef2a98dad45)).1
private def s101 : State := .scan 244622511 457100800 31 4
private def z101 : Certificate := (decode 4096 (inflate 127 0x1836cf0377c3c7b678317e552e87d77d95e5c980c08cf5a170da4c15769ff718f93ddc14156a9fcc66fbd066019e11056955031208518335fce3c155e07b7537995b30f5208814031b980140baa0305634d00d9bf14791990a6d2cc1c28fa1b8f9707b751e0faa95878f177958fa67e5cc20d42b315d0eee9481a2c560f56159acc530db7372b1ea621e079bcb773)).1
private def s102 : State := .power 387731043 738918400 47 1 2
private def z102 : Certificate := (decode 4096 (inflate 106 0x38af1464466ba192499568b7b98c013da1486e8ab49dba373987549632c86496ad5268cb294c6dfa18f5833c032adbd0645a3c582faefe7d940799781e78b8dab1e2fa7d77398761c037a8eab59edd4c0cd8e874f7d0f00f1ecc9e32c1857af174747aa760c9d0deee1ecefd0f6cf8ba0f8bf3ef8f0f577)).1
private def s103 : State := .power 9017001 16793600 43 1 3
private def z103 : Certificate := (decode 4096 (inflate 105 0xfe2bdd0060f44d47b3264cb3713a1830dab022b91ddd2f9e862da56e3b1d0280636037cc0b387a3e63d03a96f0859b82910c929857b174301a2c56019e96f08563023406f89606138304e11f365830e135ea5a07c2063db1d3d368a7ac618a63a7954c7be80c3037988307bba4c0c5daef2db7acfdf)).1
private def s104 : State := .power 290871 524800 31 1 4
private def z104 : Certificate := (decode 4096 (inflate 99 0x49407754187a6201c24a8ac3cdd8f0f7139d7361cc61ecc8aea7bfe37d00f8b96c3ebb9a494c37ae9b3e2fcb78062532acac58c3d780c547b848f95bdae3c455d1e3df320500c6ba9857b5d58a7a02c740a018d7530af6bab7418f5c7e73d8de6200633d4b2ea5631efa3d4c3dd6fb6)).1
private def s105 : State := .scan 290871 524800 23 5
private def z105 : Certificate := (decode 4096 (inflate 165 0xbf663fcf0c33cb82b0e17b9bfb3cb781be0c1837835c280a9c868a685faee7800cd5847b322c6058152a1e2648cf995c18f7f27d2d86ee678f5c0c6079e0de03cb41a5bc6403025e6060d8a08911fbb9c6fd822d280f141b1b8a63b99641eee630f5c0f740302660399986f5f5009fdba817f6d8032e799fe0e837731d3cbfbe9ee52f360a7a112900a7954c147c0100c7e260b0a9f6c060de3cf918d9e1f6a95878fb9523c78fd2a96dc0cf0cbafeecff9958f0f3fbbd4b755)).1
private def s106 : State := .scan 3940429437 7678033920 73 3
private def z106 : Certificate := (decode 4096 (inflate 93 0x15e7837831ab01e07ac0c30baa030561552890bfe7c6090ca3e443166a18301f07403d9eb2278cb295caac2b8072e30a1a170d6f40d70dfcc4d68f51bdf4831388221b64c603ef986d5fd412b5ac8c428c19afe6d6085e07dff3f630c4e0b0f7932ae0dab1ec5f1d02)).1
private def s107 : State := .scan 5465756961 10557296640 61 3
private def z107 : Certificate := (decode 4096 (inflate 116 0x18462255b1831b051d640fdba9e18707332b944be4903b03165d9bef6cb951503aaa4ed2aa529879ffb419bd0557abdbb5ad7ea705266181e4cab035cb35fccccac0d168f411b140d0e07ad4b82282810d8643b0f200c6d2b5af1bc716f1c560c26ba1c0d620ab9b4d2a2630940df070d060ceab8e81202bc0c864dcad099558b2b45)).1
private def s108 : State := .scan 4968367551 9597542400 43 3
private def z108 : Certificate := (decode 4096 (inflate 124 0x91e010cf0605b03003b470e290ab6c10aeb39643e33d685c36b19733e2e8fde833034743e0862491d604d61cc60f60f218aa0aaa4eae27b753c3c3db053c30866abf74f98033477071cb29bccadd5b9d04705021b0c8761e40181bc995706d5dd1bd1c59b035723acc4a6d05735fa7b0a60439bd035854460cf83d98ad4494444016a8d83caa56a2963d917)).1
private def s109 : State := .power 5526549 9997440 29 1 4
private def z109 : Certificate := (decode 4096 (inflate 81 0xfceb78f15c9c18ea0ac870606e839b2c0c2e0619ee6e6033aa96755407193caa6f4c40c3d754216e8f1eca91e3c303d4cdc5dc4eb9b168b9f298f01857860c6a59821a61ab95a6cb00c6ded5ef2b4aa18db6ad99016718b8ed4ab)).1
private def s110 : State := .scan 5526549 9997440 31 5
private def z110 : Certificate := (decode 4096 (inflate 89 0x19095e23748f1e06314ac0f2b0f0f741d0b5fa9c1499564bf02018742d78de4cac67b75028392d580d82e004f160306bbe3c6363af030dec6c606f7721f82760c925f40cf5bb159e0188b18fce336ddccc1c8558787ae01be123e6363d88b1f41eaf57bba)).1
private def s111 : State := .scan 2415101913 4559462400 29 4
private def z111 : Certificate := (decode 4096 (inflate 93 0x7b8d835c6c33ddccc8fb5ba79e6c147ff59e636f471a2f731b0c1e1ef5b0edcc363a19e2ea9883c1ae39b9601ae367c010c1e7a962968060a1d0cf173e1402bc3dcdd0cf7842b0300f06b87af3100a7dc6f731f9c62eb9f2b0061e744b9ef31063da546019b6dabce)).1
private def s112 : State := .scan 3045128499 5699328000 31 4
private def z112 : Certificate := (decode 4096 (inflate 97 0x171b3c7a83f2246586031b0cf11f46019e2e780b0c1f7543ade3ab170a00c1f91ba3c7b02c630de54c181bcba1f5d83eec56d01f29830c530db7372b00c07f71ed38b06177956c456a200c318a5a69c311630f5e620140e107b5d618796f085606000c6ba9857b5d679587b66)).1
private def s113 : State := .power 15309 26240 19 2 5
private def z113 : Certificate := (decode 4096 (inflate 163 0x1d7a59713f9587c7f37b580c3c31d0cf07e27d763d8118180c060af4ae87bf80fee3dab9625b38304e11f3e580f4b2ea67d9900c08d01a55f0c207ab0ac300cdb6d5bb158187bb9a0f5bfe5baafbe3c873069c5727aec6e9ef323cf0319dbc1bc18d5dae2506f7cc9a5408570431248eab02f8ba3f7a49831801abede81ac00030ac37a4d055ee9cf0fe81b45ee6367865c6c76fefa2c66e2c8e1be80f47175a7a24e6a0b39bcfcc0c0ac7e3ce0607ce3095230bedd4ab)).1
private def s114 : State := .scan 316544193 604569600 43 3
private def z114 : Certificate := (decode 4096 (inflate 161 0x1758cd8e83cdf7a0d4982ad13edd4db050e9e1eb81efcbf6b8e403140baa0305579bdba83cffda0cde82abd5edd4c33cf2e01e3c5de075e1e1e6cf821e6981973af37603c93c0f6de933725d398761f411e335318142d733e2e5630b81861830baa62314f3cdaa59719ec7b042c18d8ebc9d4d7420c7ac114b2c607a26b0a8b4c8ac6777302bd7892e51132caf3de4cb30f01a150c92987a85a0faec198db69806eab9b2ccf10da4b30c7e4f61580eab3d335df02)).1
private def s115 : State := .power 10211103 18892800 31 1 3
private def z115 : Certificate := (decode 4096 (inflate 117 0x1210645b2bc8c28c1f8be76649e0608c4ae699c61ccebec084c400d4f304f6f32755b565d610603e04bca037818f7e5fb5c720ef41980678e65c8f6e8ae3ec9a45e07dba98dee4d837afa8edee660f0335d48c6691656931f6501e65e079e2e3618f60867463c03c787ba0ff379586bc63d42b18018f177954b07a66d772e5f3b1edd4ab)).1
private def s116 : State := .scan 9179781597 17552670720 43 3
private def z116 : Certificate := (decode 4096 (inflate 100 0xa3caccf5dfb5c28c01cd6d94f94f464a61fd410c0bf5d9e1e6c0867da790b9b581b76ed8ebf5382932cad34aab01b050856440016d8601e63e537c10b63e763c5c7f97830e85af9807a0afc9706285ae89de55e4f6ed6b586f2b650ac3c3db1d0c06a531b7e56a201a3f572dca47b66)).1
private def s117 : State := .scan 296121987 548520960 37 4
private def z117 : Certificate := (decode 4096 (inflate 82 0xce9e61e6fbdb2e54540eaa93b4aa9c5d8eba90606f41584fd6dca6f1abd23b25cf08a81a735059b560461e5c44193a18305d57731bdcc6c30c491bd0363a3ffac6924c4f4cfb699d783d31b1d19d8037cb183db118d8ebd759ea6375)).1
private def s118 : State := .power 352107 629760 29 2 4
private def z118 : Certificate := (decode 4096 (inflate 95 0x459577f06458d92c60a3e0e58830c0df368de2286c147c029c56019ec6f98033d4f8fb5bcc40c3d71b3cf10bfe666572863c760afaaa52b7bccc4410b4df5de7fed3c065da085c6ff575723e13d6e00018523183d8f20278061ec08c14d8f9818d1f821abc2cf6a9587cab)).1
private def s119 : State := .power 10915317 20152320 37 1 3
private def z119 : Certificate := (decode 4096 (inflate 102 0x30f1752b03d41558cd8ded77c836f6a55830c3d781b3cf2e01e3c5de075e1e1e6cf8f15caeee63a3c0d4acf03e2e5623bb98e9e1e0f376f36ac09232cdc4e86f7761bdccc0c7ba3f8a79754215909f3cf67ccc0cbac7b022b67460c6c6d9903e13c0cff32a2c0c2706679dcd1e033d37ab0ab)).1
private def s120 : State := .scan 352107 629760 29 5
private def z120 : Certificate := (decode 4096 (inflate 151 0x2de6f00c0dd5724558cdbd9d307a26b0a8b4c8ac6777330c6c367fcc78074f0f66472a6063cc874f7d0f03d8b9588eee8a41a252481b35c0cf1e9587a9b6ac08b2e3604480d1f4037a82ac63031eb848f958f6c30f0f0c1e22a965d501598783cf54dcdf74609f99d54b09c6e9063c33f2de0674643a7a18e74600cf5b315bd63c33a6dab4e2c3e5dfc578a0c197646d7562e0c67c4ccf39b965d4b36f56234d67a9653de6c23d6714e)).1
private def s121 : State := .scan 186264603 333772800 29 5
private def z121 : Certificate := (decode 4096 (inflate 86 0x1f09630f3c5002babd778d630f06e8fa82accf9883300cff8619eaef3403035c6c30c1ef8eb08a0018cf5c75b61806ba95a5458030f0307b0c06314f09718c3d4b304ae41f1430cee6830183e716d434d03124ac2b22c5695180600cde3d6714e)).1
private def s122 : State := .power 15309 26240 29 1 5
private def z122 : Certificate := (decode 4096 (inflate 92 0x641a705d5f3b0307b3d4c47aea55fdfee039afaceedd4183eed38434a907c5de06d8e9e78186ae5737aec3c3d76d75583173aa96fc4ddbd7fe0c7ad390eab031e3253efc59c03cb55790cc78c92a99e3d71b3cf0f3aa9797cec3c4a8b2e3b3cf99ff32b4a8ceab)).1
private def s123 : State := .scan 15309 26240 17 6
private def z123 : Certificate := (decode 4096 (inflate 132 0xaf376ec1e99d54b33c3dd1f8041c9154cdc58183cac0c1be64e75de743c18a68f0f2eae006dee6f0f68ae43c78bbc0e8ccef92085733bb98e9f5fc055a3d6c9fcac737c1fcb2e57d2c0c7448b15cdfd598035df0745dfc3d7da78df7cc780c6c193ea0aa9661819b1bdaef854324a61bd40de1ea7181a9667478de02b36303cac675579c32e31ebaacf3e560fcac3e7bacdad00)).1
private def s124 : State := .scan 2827067103 5456240640 43 3
private def z124 : Certificate := (decode 4096 (inflate 125 0x6f34ee67e9918c0cf267c8ff315bbc51007b78a0336b042ea1e58c0037ee9f30d9ce6d71a836fe447c5ff55810cd57ee9f30067b265042d13ddd2dbdf4ad94f948de4f2fb7d6e312b9a01a97048651fbd24c18c00d21a29807abd9116c3ebbe29ec6e831eb827ba1c0b023f042badddd1b94444011be460e1bacb6e543d26679e20d0e633d4b0675bc0d9f17)).1
private def s125 : State := .scan 2464749 4487040 31 5
private def z125 : Certificate := (decode 4096 (inflate 104 0x3c3cdbe563c3018c3c1ba7a02bd3eb6796f033a3285aec4e50ae67774524b560360a38ae27b76b580ea165c606a56781f17b8f103cb7bbcd0300d779550d1f2b18d8e9b63e0c32e3e29e5d4cc3031d3c0c9d0c186d58ba47c2dec6ddb7456063dd0eb798f7f8af39b2b1e28089ca8ac6363a6e6fba)).1
private def s126 : State := .scan 3107727 5608800 31 5
private def z126 : Certificate := (decode 4096 (inflate 90 0x1e063c318787bdc73f87148568e085947bb99e78186f72748ac41563693c5722630940df070d924c47b0459bbb24061e4a936c14f3c0dfffa2965c734feb0cf6637b98dbd03661e0307bf58dd063d77956c48089ca8ad763033c32e361b79667a988f25538)).1
private def s127 : State := .scan 107163 186960 29 6
private def z127 : Certificate := (decode 4096 (inflate 108 0x3af032e063a32241e84ec22e585f3b338c30c1ec194b2c57230067a99e10c68f95aa70b61c1be262a648e49311ec08c0c09481a2c560f5615867c28051e55dd160194485c6c0d4538532241ea295819211bcc4f55867cf9867b9b9bd600c7b3d71c60678f50c3c837fcde063db56ae5878bbe01715bf1378f5)).1
private def s128 : State := .scan 107163 186960 17 6
private def z128 : Certificate := (decode 4096 (inflate 111 0x3fb0c6064c0186367c1cf5e16370b008f9240db38b851850f84a920c7909b8aff4e0c87b7a83038d83019306b47ec4868357187e4303d6af8c1ed88ad09e716578f3030dd3cf0e530fc8636f471707d6c0cdbdda8c1e5d501948c0f4de8e2c228060306d8e9ebe860c2e7552c1ed4b8601a507b6affe8a5633ba9632a)).1
private def s129 : State := .scan 327811617 629760000 61 4
private def z129 : Certificate := (decode 4096 (inflate 110 0x2e43c8f9d69830679e0de0c0f421f92e0c065de0dd45ccbc9feaff5bdbc06bbcab5af58f66460ae0cdbda203ddd276e8699d78374303e2f436031d0cf060baa02c15e0c26cc30f2cdab17434d0063d70af5d5d3e323c1ae7e206fc9716f60e460c1ea181e561bbba93290f2add6f79c218f75056434c037c23d57b17)).1
private def s130 : State := .scan 413327691 787200000 61 4
private def z130 : Certificate := (decode 4096 (inflate 142 0x1ae38d81a51e280175bebbc831f0a3b7bcfe1d585586def3f063d4b2ea932c182ec86e333f505d5a6219fa82b15eddad487bfad6db56646086e321c0c19dccb1119af70ad090360afa301ec5e86c08d03310863dfac0c7bf1ddeb6c3857c8df4c86e321c0c19dccb1119af70ad090347d0c078eab24706d8806c4608c80fbf0601cd99f02f4879ebd49f981812918305d501898c254560cf5fa6c780fbcad1f)).1
private def s131 : State := .scan 413327691 787200000 47 4
private def z131 : Certificate := (decode 4096 (inflate 136 0x3a3e4780433c18078f645cb49f5d81eb580433c18078f64c8ae47bf83e0c183783750d58b9620c1837835c28006bac82fd6db562f436046c1921ef8301f002b4267cb782d45e1f98698578306f392a818003069c6f821601ae38d81ad93660550310e63620b2df5d83000675537a4cac183c2bc1892fc8be5feac977e8600f5e3ab0a544c61281be0e1a0c19d5687745857a0d3eb3dd16f37)).1
private def s132 : State := .scan 18998821107 36945920000 67 3
private def z132 : Certificate := (decode 4096 (inflate 92 0x7831d029e78378300f1e1edbd05644b9e3a801835c2bc1807831b42b07bfa336f68802e743add7b04300c5c0675e0dd0d6bb38065d2458baa3aac1801a24d5485021b497f5f8063d2b52cb0180046e3e73a64341833aad0e6cac8481b057d1862286c095160df32)).1
private def s133 : State := .scan 20766153303 40304640000 59 3
private def z133 : Certificate := (decode 4096 (inflate 101 0x38d81b45721e4af48ae47b75180678ea0063d70af060030c3d4bc0f773027087fc415860f83061ec1b6e23efe0c034a92140184d27cc09c23e0880e32022a7a98a065d2b00d5cbedf5d83251e283bb658c0037dc7a6f9915a9510005c76d0601cd98603aa982a237be8c26d1b07954ad94)).1
private def s134 : State := .scan 441833049 839680000 67 4
private def z134 : Certificate := (decode 4096 (inflate 97 0x12887b7a06e69750b5e378eb4afd3d85305d531834f9bd770067b3e18a918698309cc3b586f99183190e8f9823388b8b7b06069ad0b41022b48c634e419e960dea2d0c192aab9580030cf67ee8bbd3d29837a5837a9660869857aea80d0558030046063572c60a02c30f4c741ba)).1
private def s135 : State := .scan 441833049 839680000 43 4
private def z135 : Certificate := (decode 4096 (inflate 101 0x1e3c3d561403c06032ef06b8501e68ebd25ccb8f965c6c39520c06015e428c7373161a0c188867c314b2f17d770a604398c3d8bd6a43248430c00f6d22b0618700deb0abbc580e739fe3ac36321926da0d258fe543d1d5852aac06c14215910005c76d0601cd99f02f4879eabd8b98c3f07)).1
private def s136 : State := .scan 28804664259 55418880000 59 3
private def z136 : Certificate := (decode 4096 (inflate 106 0xe800c452498550df86148c65d15e6f6ea051830de832f2ac57b76b58706006c55aff5078134fb52cc186d66f419168b95daeee6067b3f6363c99568bc580e7207c2c2982ea98c1a7cde8eb00c286bc6aef2af67b75033bbc6418f267a5f981297a9606eabe3ac1810df403e2f436033e0e58063d4b755)).1
private def s137 : State := .scan 14252679 26240000 43 5
private def z137 : Certificate := (decode 4096 (inflate 112 0xa3f8818b5fa26a3d9932659b89d0c186d58115c8eee97cf4316d2b4d96018874f6a0b08b53a86f67aee8c1939ed41598db69806eab0f5625b49583db780f33aa9635d56002708ff587bf0c36db5a8a601851295196f40d5e0fcc01a1237e9c5aae60ae52560f6951851fba300622c6176d75863da71623e8301b59eb57)).1
private def s138 : State := .scan 14252679 26240000 29 5
private def z138 : Certificate := (decode 4096 (inflate 104 0xf0f4acf7461e0de1e848cd9e61478f4badf5d8301f04333ed62e75e3c5c0300f0606f0856abdba83b90f1e2ea842f2d200679e0de0c03a787b172ca7faa3019b7b440173c757da7a2018f6c3b90f1e2ea8eab21a6361dc83d6a5819d60c01ed8ab40f80219eb042d3f6008f2c3cd9ed52b0f1ef37)).1
private def s139 : State := .scan 500344047 944640000 43 4
private def z139 : Certificate := (decode 4096 (inflate 114 0x3240c1e0dd0eb0af67ec6c78eb1afcc0b66d72a00c4c7e86c695410b10633aa97e1f6ea0500c6835b4ac439657819aec48de3ab0a88c3134bca803c9faa1eae46378ead6d34a898c251e28bc3001718430c0f1d5852a26300347cad099f2de06c30f47158f0304b61925ab5d175a7a24e6a0b39bcfcc0c0ac7e3ce06d063a7162)).1
private def s140 : State := .scan 500344047 944640000 31 4
private def z140 : Certificate := (decode 4096 (inflate 127 0x18f79285e010cf0605c9bdc019e2c0c06d15c8792bd23e25d060c1bc1ae1403c1837a9346c0d097ab42803000a7957df83003c95733aaa0ab43eb6066c6b9457bebbf023e46638d81b457201c59114095e82bb6041dbbc506874a65466c303214639b959872c606706f088de2b7315034a35e31ea161bfd5c83039d3f06458ad798d81bb52498dd50c7b3d5807b2a)).1
private def s141 : State := .scan 19789469721 38289408000 59 3
private def z141 : Certificate := (decode 4096 (inflate 98 0x18e8618ea24b0d619ea6251974fd8d06b6958872c606706362ad185d50182ac500c61e434c18790062a4ad966f419745cda613bda92030e01bd40d61340c4937c1863cc40d8adcc540d2388cd615168b96223358545a2f0ccfd416121925f41f172b528316706bbcaa606f3d71d17)).1
private def s142 : State := .scan 22998572919 44335104000 59 3
private def z142 : Certificate := (decode 4096 (inflate 87 0x18d870633cc5632e85ea705b620dfa7b0a605b031c8fac1b20c0e74fc18f5c74111806d7ea705c02ddbb63afd4c5a3c9596719060cd733e04608c80fbf06ba9603cabba2b0613ae6db22d322da7fab098ccd9837a5837a966086e30f4ad77c1cc362)).1
private def s143 : State := .scan 534850533 1007616000 37 4
private def z143 : Certificate := (decode 4096 (inflate 118 0x19ff306b9d00f3898f62e560bdfe94ded100750189249956137b98d871f33af1e2e15e5c9811b3d2e13f9884986aea8a00c2696363e0e57a0754060aad6f9d8187d2a9580747f44d68ec147c10fd4c064eb9b0e630f6645753bba37281baaf8eb060437d00f8bd0d80cf8396018f52ddccb15c0c43a7b505845a9d437b3d7746300a3f1d66)).1
private def s144 : State := .scan 638369991 1196544000 43 4
private def z144 : Certificate := (decode 4096 (inflate 114 0x2e147819e159f9159272c634d7420ca915d6eee8dca222008df23070dd65b72bfecbccf5fa9c14755eaf6eceef1ab034924cab79bde31239d7362d17a1b019f17304eb9b6cbcaad66f78c48e743061b56045833f4c312f9e862da569f2b28a80a8c6e730ea92c659150301be467c2c800cf5ffc7cc0c0854e32be77a98dad1f)).1
private def s145 : State := .scan 24951940083 47861760000 43 3
private def z145 : Certificate := (decode 4096 (inflate 106 0x1e28ffec560d4da295dc72ce320f3ff6bcaadd76e605b21371932dad309dec1b46589ae86491d584d03124df0618f3107dda085717aec1878c8c5625505789def7c9e48f85b44ecb2bc0cd7626a5436043ad4ac185d60858ae4421d87900606fb9b48625f3da1682655a0652cadd197cf4316d2b4f95945)).1
private def s146 : State := .scan 21754089 39360000 31 5
private def z146 : Certificate := (decode 4096 (inflate 110 0x3cb033af959bb1e062340cd7ea70526578bf31398761f411e6ccb0193ae6860cf1d5ce9e94deca158180cc9cf625c75e69c31b7b57bcad1f3180503840f79c66dbb998256014f59e6cb031da9581977c18610c92d5aa4d1960637180c18c50eb781ac0c00c984da35e35600cf5f8ac2c030336dcdccf311e0f57bba)).1
private def s147 : State := .scan 750141 1312000 23 6
private def z147 : Certificate := (decode 4096 (inflate 82 0x2a6f75559f40ea5bc0582ec3c7fc7eb1758bdaa831e3f4b2e084c2d867a9883248b39b98066db6add8ac0c0f3796f0159da9801efc30db6d52dbb07a5819b7a94c6c6987a860a6182613e5831aa0b0301bf7458064fa92b363af7754e)).1
private def s148 : State := .scan 750141 1312000 17 6
private def z148 : Certificate := (decode 4096 (inflate 127 0x1bf8b383ebb98ebc3cba9560f06bbcaa56019edaa615ebab0a37431ee532a2c9ed60f030af6bab0185256171b533c7ae061cf958bd6c3dd1e5a6faec3c7b6f3c5c2bcb93019e7833b3afda4558ddba9e781bc3c1b63d6b586f0607b7cc143f1368cb77451b003f215c6f7f1e0dd0c0f80168bebb9a9e0de0c0f4215ccf6ed6b586ffb8cdb6d58b95cfd831f954ced5)).1
private def s149 : State := .scan 99768753 183745600 29 5
private def z149 : Certificate := (decode 4096 (inflate 48 0x7bafcdebb0f7f4c6de8fa0182bdaeac0c2ef2ddccde1efe98d8c3ca2a018e8daeac0c7552b6b0187b67c0318de5bef8307b9f2c0c773)).1
private def s150 : State := .scan 120772701 220494720 31 5
private def z150 : Certificate := (decode 4096 (inflate 71 0x1d00de3c0c0798a5b9f5b0c36ddce18c33cba956f76ea0c061ede0defb2331d615818c15a958069a1e1ef85030787831a71583c18f3c7cc12b6b1ea6206079bcb7559f98183d759cdcb03177c00cf57)).1
private def s151 : State := .scan 5250987 9187280 29 6
private def z151 : Certificate := (decode 4096 (inflate 103 0x50e8c3c18f105a5f3b2466361f7c0c061e0c53d018ac5acc869a7f5bd5058180c2f2d386dbd310c0f6da6095e21061ea29806106379b2980cf61a29831b118180189c160f7eb03fe2b0b00c0cdb73733cc75be36f4c4012d0c3069c70a618063849b2b0301b6b4a8ac03ff2df88307b3d7fef5)).1
private def s152 : State := .power 2187 3280 7 4 6
private def z152 : Certificate := (decode 4096 (inflate 70 0x3e8acddbc0f4b780acf24f170a30677363aec36e177333763d71b0c7aec6f9d81916394b0c7732b17d54b363a306e868331d3db623fb9bd0930af5432c7b516871407f8e630618baea0ab1f9551f85)).1
private def s153 : State := .power 2187 3280 7 2 6
private def z153 : Certificate := (decode 4096 (inflate 96 0x9fbb0c63c1bc3d2a2faf9d9093787830c74f40df3e05e435803747cf960c3b387a3e8061b5506d6957c1d7e38eb8dbabd73a3cf03d33e141e7631ef0f6def6af7500618b85787b6ac08f12c33af2b2189521b610233a0f3837c2065d9452b518028fc71be646177331f4ab)).1
private def s154 : State := .scan 90382149 169169280 31 4
private def z154 : Certificate := (decode 4096 (inflate 128 0x3a3ee4de01fb7510ad11e002ea6f0ffdd350c5b5487f5deb4016d6c1fd77b2bdfb0ac19ebc224edef53bc1e74a6300c2bd2bbbd76307b1bc3c78af42f539bf1402085e6ff561519d5de5596160baa38ac9180e85219260e223781b0c7b322b03376015e44a6cb30f0c5cebc84e7b3f33d19753fd5854666d4181b1d3cf0c12de38ac7ba02272a2b18033d75631d3773)).1
private def s155 : State := .scan 8336736837 16398950400 73 2
private def z155 : Certificate := (decode 4096 (inflate 116 0x94033d32386fc1011584d78612de6c6e416b97c4f3330943006f1c93c9d6c4fb746e0d29e8c967f0d888320c30af76ec71b037cb4aeea03c220180f4055ce77b9980c3c78b8dbc03b470e290a30dea4d056e5520c30bdf38b48f77335cebc78018f0f741fe4f2e0a437ac120030df0b5cf8a6182ef0f0f1e773303dd061e7a96eab04)).1
private def s156 : State := .scan 136667817 264499200 73 3
private def z156 : Certificate := (decode 4096 (inflate 113 0x60fcf618ebc8531ab71895cd00d52b828fc33dd0e0693056f7a9029e01e49e07b63a3f8a315edc1aeee898c37b0633c1595ea5e6ec019295202cfc8932c0ce80605b31e06c5415b5ea40af5cebc78078f0f741fe7e7042e17d7739cfd8d8f26558dd3cf360065d774558f001b1d744ee8ac888ceaa6691c441f002b1beeb62)).1
private def s157 : State := .scan 136667817 264499200 67 3
private def z157 : Certificate := (decode 4096 (inflate 129 0x63c30ed94f94f464b3f86c441906185780c3d8f488beaf7745233d685c362712adde01f00911699eee6780f1f640c650b88f7733018f17781d7878f323e677c01dce08fd965b31e061bc9958ef6ea6d9e7970031e2ef03af0f0f7bbc800d1f4c061ea594607a554e8220518039ac39bd1c5c17fdd7be96915c27c5802d98fb20623f0435d32c2c0ce0de111b7bd806ed5)).1
private def s158 : State := .scan 136667817 264499200 53 3
private def z158 : Certificate := (decode 4096 (inflate 138 0x79d60a1d0d789a6aabec1a74114940184300d9bc8862717051cb0312dbddf3cb1e2c60580378eac22999b38f63d043c531828f06b8e36039077a0cde932b8cef7f4002572084deef936dcd44c723acc4b48b00c4b7c856018f4ad4b821bbc39d89e66612896c4339b797980610d6180e510e0601a410a8a802ad3900032b818875446114a26be612085180f52793c9e4eaf50bfcec797d2a98f37)).1
private def s159 : State := .scan 3143359791 6094502400 67 3
private def z159 : Certificate := (decode 4096 (inflate 155 0xf1ee8f9053e61b39cdae357982b2ea80c034f393dded318190f60baa4eb44fb750606cdf7b65ca6f49a0aae63bdf633f9e48eb312ff65e1a188a41862bd8b9821371be98031382c4919f0282165de1e00467ad0b86c4e255bbc03e01222d33ddd518d48f9f9618f52e043960623523e7cb6d56040cb9870e01e841952ad00e136d3006dac3780c16a32fc3c82137bbb410fb4cb0b0246639b963d93241802ad2887b7a3b9e01d54ad3a07c00ad4b)).1
private def s160 : State := .scan 3143359791 6094502400 59 3
private def z160 : Certificate := (decode 4096 (inflate 140 0x3dfe61b0d89c4ab778a207a11977bbdfd16bcd7f3332b0345a3d046c5021a188a607ad0b1bc77721896deef9795601a790b8b45e8713a95c10eee631ed8e806f2b0672e184ea170d89c4ab778a207a4d055d97fdc309d42e1b138956ef1447ac88b22f77678010b94cf393ddc14720af8aa42617299e42ea7f2821629e60b7e823c5618032b3120f7026964daa031237842b00716c740a085c0faec3e55)).1
private def s161 : State := .power 5942079 11020800 23 1 3
private def z161 : Certificate := (decode 4096 (inflate 145 0x3cec418606f0f4a9832c0db1e9c5830ba98ebd8b95dbcecf98f3633f78305790a8956c60c6da958434001c2a30060037a3ac01fe636460896cb94c6c441165401801bf74f98032ed7000777b4c6060c69d044044215da634923ab08cc3d8f0893ab85edd4783eaa5f3dadd1e3d70a307961605c98618922a9b75401862a75f60deaee4597442a75f60af664bca0566140c07c1f2a0301d54c03dfd410f54c63d556ebb)).1
private def s162 : State := .scan 5341929021 10579968000 163 2
private def z162 : Certificate := (decode 4096 (inflate 111 0x6230069ac3a0c0cf4c8e1bf040456135e184b79b1bba4164eb107f811f0a99c46170d89c4ab778a200f6f148306347223d2fd77ac9d42e1b138956ef14401ede280c8b45e445615cb0017887c521518034d61d06064326d275800ed94f94f464bae30baa3b97acd3e53d192cfe9704866661b183d4c6413e618f7f504)).1
private def s163 : State := .scan 172320291 330624000 61 3
private def z163 : Certificate := (decode 4096 (inflate 106 0xe83f9f6501e65e079e6d59917d3ebb9ad0b5e37932b19edd4c33c1fd95e3c03c787baf6645a4faec0d9dfa1ed9fe58ba7a6a18bb165029e59b7a39c641c96ac06a917c3ebb18a7b3bf43db3c0fc051dbb241e3db3cf77333a0314b39b2b32142b315a8806f919f88c6063c5c2e7c28f27cac0cbbcad1f)).1
private def s164 : State := .scan 172320291 330624000 47 3
private def z164 : Certificate := (decode 4096 (inflate 143 0x18f0f741da38714854600c0f8bc10aef3f0c6f37ded9729bd2682ab98f6ea6f32b7181bc0e0aad03e2ebec0b6426e3055a5a6210e0f5272e5f3b1818e8c185efa56ca7ca46f2682abd8f6e6342f539bc8862cd043061b59bdc9e246f0182afad30a8ceae463782ab85eddad00e8401b1655bd1d59c2a19f69e42e6d9777fba33ab91ec23c5e2faec193ae6db2f2ab59db83142d733e6472a6436213e6f5dc6f37)).1
private def s165 : State := .power 5942079 11020800 29 1 3
private def z165 : Certificate := (decode 4096 (inflate 137 0x3d71b0e1cc143a19e35d56019e2ef2ae55eabd8b9657ae75e3c250c091d3ea3cabe4838521060300ddb01c8eb8619d8025e188d6ce7200ab4d406019dc1b215c30baa070593c9e4ed00ff811f4a6046a410e9ec38310e860018c0086f08194f8a42e670c85634c15c0c0628ba5913f8febb03af030c0a14d2410d306e0195c0c4680d4a8c81a51b7878322d1ed29c43f7fda295f6b173af1f531)).1
private def s166 : State := .power 184204449 352665600 47 1 2
private def z166 : Certificate := (decode 4096 (inflate 165 0x6363a0ed1c38a42a30060037a4d0567551e063fb4f393390352e085e07bb99f9ffb4f0197682171bebb900c37b0633c15796985467560692499582f6ea0c019e005c7074200d8b626f8220f6606a29a83eee6606235c9eef698c0c18f52085719f84f1e65e079e2e3c90f5c1bb180301f078215deeee605b31f640c47e086ba6318f00f1e1ed82ef0f0f1e2e36f3d6085b2faec0dbb79b03b0de07fb5cebd821c698f09cc3b0e1efa8c066de3db3c02e781ac2ad36599e5d5f5)).1
private def s167 : State := .scan 184204449 352665600 59 3
private def z167 : Certificate := (decode 4096 (inflate 99 0x3dd0060f4002379439530610c92d5ae8bad3d1273505806031762cbab0a78f103fb2bc78078f194315321d3da107a38b6d398c3d9dfa1ed9e078eac0ce8f07f657aea842cd81162cd88acf0306e3010366636da63c907aa1ef2b1e5d4b3ac4b692b07b4f9981eb383cceac7bf10f755)).1
private def s168 : State := .scan 184204449 352665600 37 3
private def z168 : Certificate := (decode 4096 (inflate 154 0xc61e3db018c0c87b028407932ad40ff3b42737ded97298c3d8f4114940b0b0339a9cdf88ab7084c2e53066f471601896d2560f6a5c10babe7633c32e36f4198753fdd3e61b39c8f6445967bb99f8fd57ee47168bc10f586004571faa90d16085c07bba3603a16bf53168f15c2f7fa100db7378222ddccc3f032e515c7ea80f08b03edee6f8546757231bc15696999d85816cd23325d4acf002e31d58e9c0725ab1eb06188552563d78e2b18f55)).1
private def s169 : State := .scan 5942079 11020800 31 4
private def z169 : Certificate := (decode 4096 (inflate 62 0x1e1e3db02709879879e0679d832754b4071aae6780b0c00dea0ade38ac3e96066def6b8c3c18a4d06facf0c0f4b3cb3dcd9983171b54ac0c3c4a46f31f58c1eeacf383cad6d)).1
private def s170 : State := .scan 2145090519 3989529600 29 4
private def z170 : Certificate := (decode 4096 (inflate 127 0x35c6cfb93050e860c1e95eaf6ea051831a7316595131c9157c7580623031a717d3ebb01c94c3573d5321b16b1656473aa2c300eb7e9e096f1d56b8d9e180c7881ae38d806f4f29718ef2b13eb60615c60d75d57e61d0bb8b996062856d54cb2a26f2b52cb12faf0c2d4bed3d127350580622524bec7d0d3401c937c18f8ce0b01e6f50638ac3c18e683da71581945)).1
private def s171 : State := .power 312741 551040 19 2 4
private def z171 : Certificate := (decode 4096 (inflate 106 0x1e3c3cbb6bb923dc6c18f1d403fb878a6019e2e1aba183d162b00cf4b36ac5cbe7b58ef032e75e435867b09bdcc2e061cf9e17e9c20ee8b03eb651e78fa48cc6c39b2c4fad9404e1318266b819e186781a730ea92c6590c92986f5d367c00b2e39a00e490159b54b07bba2ac3c7b8d354ac603d2cc3d77)).1
private def s172 : State := .scan 222984333 423198720 37 3
private def z172 : Certificate := (decode 4096 (inflate 97 0x638378819663c787b2830c45303d685ec205042e23ddccc0c6f7991f82337c3ed73af37603c93c0f6de932ef4e069cc3b586f991693ebb1ba0f8bf3eca0dab022b00e4a61bd61461399b33018f5fd165de0c3c3dd063cc61ea620c922c5df0233030f71aff2ce6e59419edad6d)).1
private def s173 : State := .scan 4797759681 9141753600 31 3
private def z173 : Certificate := (decode 4096 (inflate 117 0xf7478f0c0608d41b1f25064dac0847f9d878f030426f7d2b653d83fa8219b0c0cab4d3ed3c3d416372084b3e0480604a6545603aaea1605bb751fed71ccfa56ca7ca7a3259fc7e4473c3672533ce4f776b042bb0fc3f986c421dace7460629e82b67c0bc91985d8307adb4b28033ac22c9e80b307aeb980f5c7e778a3cad2a3033f1d02)).1
private def s174 : State := .scan 5128639659 9751203840 37 3
private def z174 : Certificate := (decode 4096 (inflate 116 0x90c1a523033c7192f737833d32386fc101150c47e085734d033a188a607ac0c30baa076050bf5b7299ae860c315edc1aeee67e743142d733e645818030c28daeca5eb8e991589ebb1e5181ff0c2514b28061bf298603187956437bdc6d4b171b7818f7478f03018b3165c61e3db54ad454006dae07773183cde988c5de063dd9eeb6d)).1
private def s175 : State := .power 312741 551040 23 2 4
private def z175 : Certificate := (decode 4096 (inflate 93 0x363a32219c186f1af7f0c062252498b4f16075bc9992f78c4aeaa5601c3ab0de98878fcc6c6b1879301ec08ba3e764460ccf8118dd51afbbc0c15e185d8b00cf615a3e569fb0e2c5f5f3b180c1a72618e9e78d75581b6dd5500f67baa9661e8f965c6d633a796585)).1
private def s176 : State := .scan 312741 551040 23 5
private def z176 : Certificate := (decode 4096 (inflate 80 0x7e1ed8ed54031a2c5633af1e0675633e0059aeab0f10abdfb0ad45c71bcb2bc85450307ba82b19e797033c7ae08d81a8a5777aec606f0f1e183572caf032effbbdf06f7430f5d4b33d4c43c7aa4b187a5879b18f6d54db56714e)).1
private def s177 : State := .scan 4065633 7202880 19 5
private def z177 : Certificate := (decode 4096 (inflate 142 0x2e74f2ac60cfb944c1f245733f30060f4f95c4f6ea0c19522d0f9d8c75e7cc0c3c1ba3e0076f08018c3c1bd5cb28147835cf01599e066c6bc6ae47b08f1592eee8a032ad2887b7a4cecf5381816161d56cc9e9581a730e066c22e5613bba3720c5506fb230f5616f1d58b9d799c7ad5cb28175330f58318b8e466361c26a237558edef1818a7a4cd5f0232b203922afc70360a7860c780b7a623171879ebba)).1
private def s178 : State := .scan 31130551881 59953152000 53 3
private def z178 : Certificate := (decode 4096 (inflate 99 0x3027a7a5827f30188d01bb8e0a04d68ede81b5afcc0b0b021cc61ec5cad10876d0b0c0ab4a21ede8e2cad3398761f41322fa7d7735a148419ec9926658608843a3e569d07a02b7c18c0193ae6c39bd1d5ae9c0725ab01aa460604446f310345ada56b5fa03d83a9bd4cf859a36e6f66)).1
private def s179 : State := .scan 1004211351 1873536000 29 4
private def z179 : Certificate := (decode 4096 (inflate 116 0x6b8d9e79703050e8678061828f80222810d0c6418f035b5a6210e0f37b730e18d38b20f774b713454ecb2a3b1d73057b17435e03d2661c80612887b7a38b2b4c2419560360a06c38971d61090655bbf3667cc8acf173af1e28f06b8e360ff400061382c7b2085737aec3f002b0f1e280a898c0d2a30a1d573e581eab0ac0c0f57b66)).1
private def s180 : State := .scan 52853229 93676800 19 5
private def z180 : Certificate := (decode 4096 (inflate 129 0xf1e065db5d67865de3c84bc33c07db2cedd8c61d083d7709bdcc287ad0f2c2c36ac5cc03030b85191103f020d0a8cf73f45c1f3b0fa5540bb0f5e42c3c5063c0c31d0d5c0c45019452c83ddd1b900c37a0cbcaad96f7f40036138b80bd77d941d1e2c67552deee063dc6c18f68f95a545898765070a184324a61bd40de12e31e831d022b1ee92ad759e3e87b6a959ebba)).1
private def s181 : State := .power 24057 39360 13 1 5
private def z181 : Certificate := (decode 4096 (inflate 145 0x367f6248e1b737a751f9d8ceb12919da958f0301ec2eddc200f0541552c240339be11ea8031dd7091f4f07dd4cf6fb550cf360af6bab33c33f3b14603c1bc1818d88ac2b9667800030c3c7510ad11e03c0780c15741f6ed68061878ea215a23c079eb70018603d4600af06e8173c99614600af06e8173c755959030796c5f6ea05df00a1bd4b2ea93ac34e188a1e060de0652d66ee661e9fdc473bc1fc5f4ff11f4ab)).1
private def s182 : State := .power 24057 39360 19 1 5
private def z182 : Certificate := (decode 4096 (inflate 59 0x3c0f4b75baac7aea679ec3cf170a303129185d8ac6f5d8183d6a56bacf1f485463e47af0802cfc8c29e9bc3dc7161ee8f1eb82600cbb1697cec6062999506f2cfefeb)).1
private def s183 : State := .scan 994203639 1874959520 37 4
private def z183 : Certificate := (decode 4096 (inflate 131 0x1d3cf061b0e85dc2ca7d76069298e361e88449ab327dbba7a1879b050e8618318f03d8f16060c60781a4b753ad32223781cbc60c67a968bebb065d8adad8b68cac7897b02367a5fda40c006f4c5d78b006781f07430c18d522b6b0193a1830ee65a4ff5615495bf4e1324ac2de06b0306b2bd781ec08ac27774be7b421ec5eb41e6f60e1d164f2a98f7dd6493c8607ad5cc773)).1
private def s184 : State := .scan 71132002227 140713574400 139 2
private def z184 : Certificate := (decode 4096 (inflate 109 0xc60643d81429a4821a60dc032b8188d71e4eab603fced2595cd338c399d7d81098801a9e609e80c3d2693b8ea935b653e53d192cfe1b1106418615eca488aeab96707332b944be7400a8b1a13c881c9db354a34d2a7fba7cc36606ca4110c00e1c5215180303e2f04407ee9f30064e208608544e47b52c6c76b04)).1
private def s185 : State := .scan 2294580717 4397299200 37 3
private def z185 : Certificate := (decode 4096 (inflate 141 0xf173af21339b5c6a0d8f928328fb89d006772ad2be0febbe2862df5b8c4ae699c61ccf41222b94e599ee8537980780e5e1a188a41a9b942c0320c67bec9654601baaf8f055b9f5b2ef9a7f7f3b08119802bc3c1bc3d505983c3c19760f6ae5946065c2e146444011bca2a5f6b17631bcc87435e07b173653032e39ec4aa0ac79d54b12b6a99862e747c94c3d4306480d1f4f4c41e6f2ca3032ef2b3d71d02)).1
private def s186 : State := .scan 2452827663 4690452480 47 3
private def z186 : Certificate := (decode 4096 (inflate 114 0x28ffeb3d4b2c923b25c30c52f74e7ac19e1ee83066bf53463d4155aaf6ea78679ecfd8d82bd822165863078f2ad28f1479d3e163a0363ffca205c61e0c1bcc54c033d4cfb6ae06dae47bf80fee3d4f614f033c907a201830baaeea3b731d54cc31e4a73c760a78792498e20acf030379667879d2562ef33c058ebd333cdad45)).1
private def s187 : State := .scan 2452827663 4690452480 37 3
private def z187 : Certificate := (decode 4096 (inflate 113 0x3c98030c6c3a83d5ee636f0324b3f86c4419061857bb7638dce4013d92e0a030593af11fe05e1e22b68e1c521518034d43061aec9d5867f021b37ded97298db4823e280783c30f4381600de03603ddbad98fb20603d0882bda5cc30c4d7420cca158012b90062975a01cfab1055697ced72899e0de1e849eef2d97b998fa55)).1
private def s188 : State := .scan 2927568501 5569912320 43 3
private def z188 : Certificate := (decode 4096 (inflate 108 0xa241987eb05dbab8c6f92a659150301a3e86ba33060fa2faec60fc4faec628c78b85ce8c8883e2e5b0faec0c3747f17b12481b425c309c199e0675e96ee65801c2692ad07b7507096f4c5076e984f960c61ebab0a3094306ae60984f966d52b0c5cebc3dcdcac0c7ba3caa587b7ffa3671ebbcaa8f334a91f07)).1
private def s189 : State := .power 1819839879 3377370080 31 1 3
private def z189 : Certificate := (decode 4096 (inflate 89 0x747861e6c6063c5c2e7460c53c0782bb7c0bc030f0c1ec4850061acbb169bebb91d580d4562cb0c1108747cad3a07c00ac306369156060301a730e9240d7ba70c4324b56ba3625dd189492fb454651294c6dacec1980db0187b57407a7be3d2c60a8377)).1
private def s190 : State := .scan 1819839879 3377370080 29 4
private def z190 : Certificate := (decode 4096 (inflate 174 0x36c63c5d4ba5f5d87a603c0c760186741b562e5643bb99e780c0dd1e0d7046e40303d4c596f78c0c53d265617cec0ca23d4aef7774f40171843aafcc3a168204b9964300119a4d0606b0a1486a0ad17e624b560352ccd4c99ce860c17540d6060884f98eb78e2c3b5e807c5cf94c99cea3e569b30c060140d38ad2a47cc8de8f1e182b99ecf9eaeef3b77a0011ba91da9906a14fc6fc009bde3133922a96f77edc2e3606a29603ebb90062ec6146d75610bf386314b7e203cde56a2960c60143af7ff1f)).1
private def s191 : State := .scan 3092695749 5863065600 37 3
private def z191 : Certificate := (decode 4096 (inflate 140 0x1e3c50d06948c294c6dfa1ae8ab1eb8518188d727bbda630321ec08b488eb860f07c96f737f6019afd4c5a3c570bbb9bc0c31b0d9e78d8c86f2c4970dd6da73037975a730bb1e2e173a306fb6e29e2ec597547158f030523d3505657292b07b52ccc0301c2e3606a29603ebbb1f9c60f5b69600d091bc2191ea4030e13585f9f5b2bc0cbbc3d2a3031d54cc37db4b00394306ae58f795a545940af4df6d)).1
private def s192 : State := .scan 3440151 6107360 29 5
private def z192 : Certificate := (decode 4096 (inflate 84 0xb8c0c7bcd4eb9bb54ccb22a069c860c2eac1ec22e5971833e46375305d63ced1851b5d61b6eaa5943482241e843307a986f37a6207565619e79aeab0c1306ad3a7080633d4b2e08901be4bb773050eb780acf5bf763f1254675ed758f4e)).1
private def s193 : State := .scan 3440151 6107360 17 5
private def z193 : Certificate := (decode 4096 (inflate 167 0x765060d71b0e6cb73eb606ebc78631ae37774a43078d899e10f497425e0c6f91613fd5033d746787dadd79bb064298d3e585a4606143a78183c888deee074183e49be0c1e2ec581803271fa2e0f9d8df9b958de074f5258afd2c3dd0e9e784640106067a6470df82022a18ca410fe1fbf81c7f1d664b87eaa63030c61e0c31eb43c888de3aac6f9d8f19aae71ac4806f50554c303fe1bd1c593f4b0f063424ceb7842cd9ed54f41a54594059c00c0b3fac62ef2a9583ccd75421632a)).1
private def s194 : State := .scan 44721963 79831920 23 5
private def z194 : Certificate := (decode 4096 (inflate 118 0x3cc7564f962e3033c18287435e01e0c0db7a4cad47b753cf3bdce61d87d0478cd4c8350b5ccf991613fd5855256f0361802bd783d5de0c3db1203c8bd9920fb283b236e6f622b4a8b130fe98c01293d4c5a32e318030f2084b7a3aac37b76b403a16bc6ff506463685667aec7ba88506ecfc75819d79bcde3c5cebcce0dd5736585da714e)).1
private def s195 : State := .scan 264627 436240 13 6
private def z195 : Certificate := (decode 4096 (inflate 85 0x75ea79e6c15e1e0c7249883c1867aba018deb0619ec480783181e569515806181ee38adbc903dd55415bdf4629eecc0566787e9553e597780d8eaa63d05583d75cc3b28385186f503b3fac0eb7561819e7afc3796f311ba3cc6deb38f4ca55)).1
private def s196 : State := .scan 22288738329 43025203200 59 3
private def z196 : Certificate := (decode 4096 (inflate 118 0x62e15e018f4b84fb76b59ffb548acb7bfd0ad7159b2b0606f9f582670ac6770d986d7ea76a573bbb9818790425bd1d5cda75b42d78c57b322b4ea6b476f4756286e6e50ad33186f41916991d699108761e4018da1c69818854664bb52c5e24b452b0c18d4b304e61d87d0479b32c304421d1f2b4e81f002b47cb1ada1620ad2a2c0c07bce)).1
private def s197 : State := .scan 718991559 1344537600 29 4
private def z197 : Certificate := (decode 4096 (inflate 100 0xaf3e7c587b783e29bf302d818e440d67698843a8831aeab0606f3d580180031c8c6f085721f1720186f6a465a65858006fbe50ad44904466b0a8b4c90d780f47159b09916d8e9e79b0f3ac143a1af16ba4af43eddad00fe2806347e08c19618dd5850f1ee5f1501fdf79f22c0c5df02)).1
private def s198 : State := .scan 37841661 67226880 23 5
private def z198 : Certificate := (decode 4096 (inflate 99 0x1d7a6170a36bbef2b4a8b0f1418f0c6c30c1ee0c0c85633b85621cb33dd0a6c1b9d0c00318193656019ef0382bd7c0bc781822a03922af41ba4303e70bd8b9819e797031f0b3e56061829ef320c3018a16ba27795793f3030a5466d4ab06548ac7b6781a3e59757e5ee836ad3a714e)).1
private def s199 : State := .scan 2910897 4801920 13 6
private def z199 : Certificate := (decode 4096 (inflate 103 0x1e5d63c33a3e4a61abd38b2e063d06620d73a3c0cf551dfdb7554de4a5149a0aa99e1bc942eac1e0c514ac97bf81d0d7807832e8b3d3c8c7961601edab1744cb2a3b19fbcee658d8fc2bb6063b750eea563e9560c33a0c7b4e2cba99ae0929851f002b3d51f8e2c00cf4ad75e29bcac3d8f4ca55)).1
private def s200 : State := .scan 416258271 739541600 19 5
private def z200 : Certificate := (decode 4096 (inflate 81 0x3c78a31e0639b9787cec0dca466c147c1cad286781a3e5818457fcb3b999d079d8cf2210c07babcbe760c30270830f74c311a6a9581936583187b6240030ce830f0dfa715030de02c147c1cb10bd81606f01fc2c217b0c7159ebba)).1
private def s201 : State := .power 2187 3280 11 1 6
private def z201 : Certificate := (decode 4096 (inflate 110 0xf6cf2cbcdf4b176378f1a6a3d9c1aef8b96dac7bf59e966d52b619ec7e0c379bcb31ea60c6c68730d8678b3345f6b173a321b3dc8062da56924c4f58389f0b583d2b0dddd3d0c186baad17b76b4030c4e286dea0fd54edd4783219df1ba3c7ae0d81651e378479c62e3031e2cfe3563051aed758de6237679ec54ab)).1
private def s202 : State := .power 156114621 281948800 23 1 3
private def z202 : Certificate := (decode 4096 (inflate 156 0x3aac0cf38a51eb0d0aa61c19ae89dd16169c6c43e2861bc9956276eaf3760c034d68ede8e36a5d298350a7e378ebe25dd1a15b4b2ea8e2d0fad879cb6bc306352d232c306303037c2c94c737dd15a88f780b06c4561ebbc7860896cb95150055a470ae320e50378ec9d725f6ea7878c030e11ceee66b8fde5623bb99863c9078f6c3e3b053c3c1ebaa623d8b9707cecec4a37180c183dba9885b0c3037843d5ee66918de63e2bad5cc0f5330f2d4ab)).1
private def s203 : State := .scan 8216559 14097440 19 5
private def z203 : Certificate := (decode 4096 (inflate 103 0x1bfd60f3d30dab4e2c1e9987867ee93e1e78b9d19d861b3fe60c1ec5cb21f5dca37180c183dba980c4a461762b1bd775c30d38b3622c3cd8c1e599e96f01633db1ac692710be767a9653df4a0aabce067a96261096360210edf023031309b3e5efff063cdb6d59c1bc3c7bb3f8d587b63e137975)).1
private def s204 : State := .scan 28431 45920 17 6
private def z204 : Certificate := (decode 4096 (inflate 80 0xd6835dc1f3b602fa1e6f2c061495bcc4028175f8d59bc37acc007a6f7e1bcac03ade82b03187bd67ab39e96713f9cf96f415badd561e89bd57b3847861e6d52c0c51aeb63b7532ef2a96dacf25587866d67aa6d8f847ae11ea65)).1
private def s205 : State := .power 2187 3280 13 2 6
private def z205 : Certificate := (decode 4096 (inflate 71 0x3c78001833ffef5c23d6709e1eba980060cbb2545b6b3d4b1e21e1bffef55e1ebf0b17550566de019e5d4ab18b8c3deb9f2c0301efc5259aea59879ea674db553c0c31b3c32e7555255aeb3d2b7af67)).1
private def s206 : State := .scan 2187 3280 7 7
private def z206 : Certificate := (decode 4096 (inflate 17 0x67f17dcef307ba95a7e3f1f4cebc7aa58ca55)).1
private def s207 : State := .scan 287671419 554188800 59 4
private def z207 : Certificate := (decode 4096 (inflate 98 0x33ade079e9dd7e6046de0c39b960ceb78eab078336c00e92b9b4c2462e15e0c23e833db56e2de8ecbd82ea559aedcf7433c182eadf5a6123170af5d4ac0dd9c18f6a921806031eb857830a82ada78b0187a2c606f2b06e9ebbcd0061ed14f9606fbaa187b66ad0300cf75533cad52)).1
private def s208 : State := .scan 6690033 12595200 61 5
private def z208 : Certificate := (decode 4096 (inflate 120 0xa1eb40c7ba19e0c0ca2038c9e7833e18d58115a951007c02e34960a7ace3d81656460c033d4cf4c3db6dee614303caa7da6514ad4a0c59c1aef2a981bcf52ddccc10d300dd560d77954c0de7a96eab43b52b00d340180e1d2a2ba5ddd13184da37fe5bc0e37db3d2c1bdbc06bbcab622b513b67a5bab1ed1f2b4f9583083061ef4180acdabba)).1
private def s209 : State := .scan 6690033 12595200 47 5
private def z209 : Certificate := (decode 4096 (inflate 172 0x78181803c7a95d6eee8dbc18079754055e2ff730cf06f0607a10b7d3d2982bd752c19e6f99183a26f06ea2e666a6418306f06b850f7709e2e4a1bf24300f31ba30c015e7837a8b436046de6d52c18dad4b30436187b6adc6d4ab061eaee0600434c2bc1ba183d7771bdcc287ad6010cf061b562e60869857837b115a94c143ab8dedd4f2a9863d5ecc900c38d81b4478f645d015e78378301e8e2b21b0c1ee1033d7bb83288060cbfed2187badefe078e2b21b0c1ee12a0ab9a4943767efcd96f37)).1
private def s210 : State := .power 290871 524800 23 1 5
private def z210 : Certificate := (decode 4096 (inflate 117 0xf0f065d6876ea0c1aef8015879bb1e060c2bc1bd38be9f5d8027a78b6b2658c7ad6010d452e87d773401835c362a1cf47a9e82ad0fadb67f651e009e9e0dfdf49bdcc60f0f42466dedf95d0f7f07c1832ef06b9e392f6033cf06f1ec0ab40c1f95efe7b6a9606f848b410b03e767cc7ae361e76bcf06f0607b1e2eaf9d8783f4c47d85)).1
private def s211 : State := .scan 261493029 503808000 53 4
private def z211 : Certificate := (decode 4096 (inflate 100 0xf018783741b0ffcbbb4d2982bc184a8ad099527a3aac30734f35d57abdba875e0dd0c03b52e2d30918b8578308fa0cf6d5b8b0c3d1d584bccebc1ba181f023d5321a63619edaa581ba1a7cb08a4dd0d4b2b5100c3c1ba1a54606f063110c03cc47b02ad0300cf75530c7b4e418f70994)).1
private def s212 : State := .scan 362716137 692736000 67 4
private def z212 : Certificate := (decode 4096 (inflate 102 0x183c869823631aeab5dedd41833e2dd963021d58571bf300176650ad4491c86490157abdba83cfd41b57e60060cfd36054bd320184da360f2a95a7d1407954b2ea560cdb6d5816564706d8c86a0ab85300306781c6c015858302a5e9900c254560cf5d5819ebade072f607bcacf54f5a99f00)).1
private def s213 : State := .scan 362716137 692736000 59 4
private def z213 : Certificate := (decode 4096 (inflate 135 0xe3606d15c879c8faa8edc3747c18306f06ea1ab3230a1eb580431ec196ba4ade4d2f9e83cba0fbf80cf4b80fe6001b037cca1990184f960c1754c4187a6f475600d71c6c0c7b61dc83e219706dac837dac5d5056183e0c1973ac186d721cb18006fb8f746588306030c7552d03eddad18e6e80a0571834e2b1defe007b5e637db87492fb0d95432aa830303cab95c41851e59757003e55)).1
private def s214 : State := .scan 396457173 755712000 61 4
private def z214 : Certificate := (decode 4096 (inflate 106 0x3f30d30a1861f170500611b18d755aefcc00361a3cadca7b9f9b2e6d309940df6dad6db56646086c321dacb350d801833f4d815286640612ac25d1601800e11872caf0335cc1ea43001718430fcb172b51251119af70ad090347d0c07e041a1cde7ae3a04869a6418600b6c300f31a82b0635d58063791f)).1
private def s215 : State := .scan 8435259 15744000 59 5
private def z215 : Certificate := (decode 4096 (inflate 97 0x30c48df0a01974d615bf2e37fab0e8cc968b43607c4ad745846819ae89dd1c57e9ec2982ea98c1a7cdec1c8f0ff71bd88ad1f404bfd0008dd48aea77746e503755d4159230647fff53f1ade032d034e61c0cd845cb89fea861ecf781b00ceaa67c010c07a0ade63346db56714e)).1
private def s216 : State := .scan 25977979881 50246451200 71 3
private def z216 : Certificate := (decode 4096 (inflate 107 0x5c018b3b86fd3d853021cde81ac2a23067c1e7e7bbcaaeb6c6951930c0c000c3134b46cb019ae60f51cb2cab4a06f77853021cde81ac2a23067c1fe0eae000677cd8737a06b4b4c8222008dd2cad3a9a8f6048387030677386002ed43a921a6b0a60baa63069f5615944c530cf73740319ea5837fac7bd4)).1
private def s217 : State := .scan 387731043 738918400 59 4
private def z217 : Certificate := (decode 4096 (inflate 173 0x1ef0f5286eac23dbb14d8aa06030c0bb1c30c0cb5d2560f547dc03172604f615f22eb7d779063e1476f79fc3ab0ab0dbde7e0c7a960f4de932c29430940de10ad57e603125dfb56595118306c5430f33e6543604681801b15683dc49520c0c0f2a959ea5833ade3aac303e9812887da96769a544c6006c174ea23067c1fe0eae04d320c3005b61807988f6055ac040fadcd8737a38ae67fbb63ae67c08ad3a005a961b100d8ab5fea0f4d810e633d4b06f9b2c01aef2aa7a8a601801836de98cf99f07)).1
private def s218 : State := .scan 423799047 806092800 59 4
private def z218 : Certificate := (decode 4096 (inflate 109 0x15b6f07a36068761c3db675e2f3f50583000de39330eb6c6951930d06874664bbf2b4265037db6b5b6d5991821b0c87030677386002e30861f962f5a060cdb6d58ba300d25d78de38bab4d2aac06c14215910005c76d06ba965d5035852aad36586c710863dd4159c880b0c01c641c91606f2b47cad162b03cb755)).1
private def s219 : State := .scan 9017001 16793600 43 5
private def z219 : Certificate := (decode 4096 (inflate 105 0x1e69dbc1bc18078336a5f4faef321977835c280f35ebeae37b9850f5a063dd0cf0607618cf5822038c9e78378300f1e0f7f5e9a23d4b00fbfc867cbdb48600eb7842b2a619aead6d21803adfa7c6aeac1bdb930beb88061f2a96060300c20d42b321a7cb03d79c607bf1aa96280019ebf0de583d67162)).1
private def s220 : State := .scan 290871 524800 37 6
private def z220 : Certificate := (decode 4096 (inflate 78 0x6cf00302bf19c830346594ff56b99e001be64f19652b3c0f8bdc6112f86494c37a81cbe7b36564aa8716c24a8b006035298dbf2b5100d1f4f4c75a7afc79c0c0f9c6123e60600183d41fc37960f532c0100c07aaf7ff2a)).1
private def s221 : State := .power 15309 26240 19 1 6
private def z221 : Certificate := (decode 4096 (inflate 119 0x3c18e8f344b2e35856485ef310306dbd31929ea93415536df003baa0fd678fa0dd1f060cbbc1ae140baa3ad0f538c3c1b63d6b008678303685d5f3b0bf5547f651e0600ea26cac37fb9bda200b851f022b05ddd1b0368ae43ca92a6594a6f68802ef994324ba200bbe0f0c003da3ffa2b0313f37304adf4aa58195f5d37a98d9e3f2a961f531)).1
private def s222 : State := .scan 316544193 604569600 43 4
private def z222 : Certificate := (decode 4096 (inflate 124 0xcb8d8e8c03d68c7553dd30606f0601d0d24842bc5fee619e0de0c03a1a497739e2e4ba200b851f0286005cf85067fac03c0c43d871b03427131f2b9deff9f0c49210ae37e6000309c165d51d5648f1b870f40db57e6043ad4ac180053cabba2ae0d0ea88defbbc0cf5eee0ca24a222008dd2eb5219242186007b548ad4a60a7acf505648c18336dd571d02)).1
private def s223 : State := .scan 377810811 717926400 43 4
private def z223 : Certificate := (decode 4096 (inflate 104 0x63c5c0c09e9e0de0c03d68c2ea933925c1ea537b4401d40601aef2adc08f7fcc860df067a9651f7fe843eb0ab8337a4cac86c300c008dd167e0c7a96eab43600f6ae67b00f213c98d48c6f035701f179061e7c31248e2c2a230c4d2f2a075bc99570b86c321d1fad5d6cc86ee1821f5e925abcf45)).1
private def s224 : State := .power 352107 629760 29 1 5
private def z224 : Certificate := (decode 4096 (inflate 92 0x1f90c03755835df0046065c6c61e0c50eb0af035c2807831e06b0a8bceaa86f2dc05ebb1e3f4aa60679f4b2e31e4260cc38761e40181bee6d2069cc3b0e1efab4f17258b752874acf000df32f4f70c1b0bb16019449cefee3c40f2de620c7b51686c143aaea0ab)).1
private def s225 : State := .scan 17366269347 33694679040 67 3
private def z225 : Certificate := (decode 4096 (inflate 92 0x618e36063cbb061299536280188a4f95c47b767063572c03ddd1a00d5cc0c6ff582170dc651d828f8116dbebbded15bb2c605b37e571bbb9812887b7b076b6362100c6ba9632856a54433fc78d8023745f83ab7c606043ad4ac005c6fa0f80654017641cdd3d32)).1
private def s226 : State := .scan 403866729 765788160 43 4
private def z226 : Certificate := (decode 4096 (inflate 112 0x1b0ee43c95e822ed57dac5c1729e9e0de0c03a1a1637a7410b21f5d861f57d18b822bfdaf4f00d24db3edef3f61d1d828f8b9ee98309a06249be60deb2f0faf0335d89a950d816c3d5dc180033aa9bd1d8dca066db6ae8cc0c08d56c6148c65e5566bc5e418600b8eda0d752cbaa38c3ccc39bd4180d06031599bd77562)).1
private def s227 : State := .scan 469358631 886702080 47 4
private def z227 : Certificate := (decode 4096 (inflate 88 0xb8313a10652ce186005b212615ecc8e74c86c321dacb350d801833f4d82ea8eac18156dec18df0434d321b0c8747eb575b315a892818e10376a55d415606ed80e4b56940dfea93b7437d00f8b960cf7d1841a252484790c0f5ab9625f16c23d4b755)).1
private def s228 : State := .power 15309 26240 23 1 6
private def z228 : Certificate := (decode 4096 (inflate 94 0x6006f507f0b27e0f4b03367b553cf375cd2661eb3f8e02c143adf6c063dcbe340cd7523187a82b8a5c63a24e61d248e312fcc067c5d0115034e77f71df31a8a83004c20d129240da12e31e83745601860f73efc2c01863a4d056f7d919e9bd31bad0c3037989e96f85)).1
private def s229 : State := .scan 509223267 957235200 43 4
private def z229 : Certificate := (decode 4096 (inflate 103 0x3c19ffd6348314ac73e2e4bbd8319e3abdb48635fa9c147563690c00290606f60e560f83c10f4fb58b80c06390426f7a33c61a17119ae8419b42ba5ddd1b94444016a8dff96f1d561821f3da148649c029e2e89163037a830361ccdeb8e8121a793492986f5d367c00b063ee162b9106dcde9d57)).1
private def s230 : State := .scan 15309 26240 17 7
private def z230 : Certificate := (decode 4096 (inflate 89 0x6f3c3dd078853aec787b61b66baac3c3dd581f3b00cf6d5b8b7a62006f3d4b0675bcc4029eb3cd966bf0fa0249673d31d581977aac7803a386270583dcf960c3b3d438c9ea0f12545819b021a18b3f8d54b031d62cfeb3c0ce5a307b6f2546f2b3d71d76)).1
private def s231 : State := .scan 15309 26240 11 7
private def z231 : Certificate := (decode 4096 (inflate 83 0xf5d8cfceb7a7cb73eb65c6c61e6ee0def0f4f958307baa986db6ac5cb0336f1e0606170a30f7372b00c307b9f2c18d4b33af21b2d7baa986db9ba181f38a7160181eb3f8e3ad73b7d1ec1b6f36dba833cba986c39f7bf2af5b1158ced5)).1
private def s232 : State := .scan 172320291 330624000 67 4
private def z232 : Certificate := (decode 4096 (inflate 109 0xc7ad0f2c2c0b933dc9408549162ef83c11a32c84bc33c00c02a96e1f6ed6a17298f97c1eee8d5d6090c0067ba14d8f95a13245583e65e8007228326618018287435e0006390425bd035c07dbb5a0186391be0c5260b1b90444012b00d5cad09922aee8c3a101feb340067ba10fac2ac181b6f4716119b52ac191f)).1
private def s233 : State := .scan 12341698083 23981260800 73 3
private def z233 : Certificate := (decode 4096 (inflate 105 0x74f030787ba1000c72084b7a06d0aa063ed452c42b19505841a5463c441107518a7c4d386918ce6ed8a055a69f6a5e56c6c7e9c2d8f08600dd5938821806109b8c056a1fcc5e001483037b070d0c79c0c37b001801ab918dfea1b7bec67f06605b50c061e959ef1c5650ad6c6c42187b02d89857b17)).1
private def s234 : State := .scan 184204449 352665600 73 4
private def z234 : Certificate := (decode 4096 (inflate 111 0x681994099c2b19dc2b10e58608ac26e37700cb9870e01d1d828f8150cc031a7158028daeb01ecf5821635ba10652caef7bfd0ad715f950d818aa0c75581892eba90606f49957420019d54cf816321c1eb52df6c00e8eae4637933ea5db19fc198fbe63fd40d358761f4132464440f085644aeb6d4030222339bdd91f00)).1
private def s235 : State := .scan 184204449 352665600 47 4
private def z235 : Certificate := (decode 4096 (inflate 143 0x5c6c75e0181ae018f2f8ebfb4c243c181ba018c3c3cbaa3ab6b4c2a320f0606e34061ec78b85feac2a320f0606e340f31b7b739e0042648ab07c0286cfb6dc38ac060a1d0d7807830371a0f07d92fd6dcde08584faec183c18185c28c8880e360c7a9c70d2001c91560fb6c10b1063c6c67f0633c05995484c2e5345304c03d1f82430019ee853419c78d8051b5d8d5e559616001aeabd8216180677530cfb07)).1
private def s236 : State := .scan 5942079 11020800 47 5
private def z236 : Certificate := (decode 4096 (inflate 86 0x38a30065e35723d8478ac97774b73d9f99e8cba9feac2a3336a0f4d8018a16b99f32395321b109f5aa5ec1ebcc66d2fa56781f17b8f100de35530c06d67a96eaa56065ae192530dea072f9ecd9592aa1c5b093e560181f38c26f00287c23d71d76)).1
private def s237 : State := .scan 5942079 11020800 23 5
private def z237 : Certificate := (decode 4096 (inflate 170 0xe830619e9c576f3b5c6cfec31d0e8678ea01e0cab4d27d1b95410c03747c180c0d71cdcff4cb0b000d75436d32a3e51cb2a2601e0c0de1e81b6a5db19f8f4c3fa30436c2c0b937a06ae17e62f0075bc756151d8cfc7b664362a0ab67b98dbd78078337e564bbb98e9ef323c0e86bc03c181b8d5e55ecf6ed687961605c9bc030c3d6086aa648c7961605c9bc030c0c5df00b84241956006a63e5d07bba360146d76357956585800606bbcaa567ac112eea81b3cc6cf3c3f4aa561e3dd3f07)).1
private def s238 : State := .scan 222984333 423198720 37 4
private def z238 : Certificate := (decode 4096 (inflate 106 0x19fd863af01e0cab07830374037b8a639bc10ed4c87b050e86bc0018d162eb3ddd1ba34f95a27b7572e3be306c2e308dcd47633f0c5360c678e302a90985ca6a0ac0348c6fbec07107abd827a0010d0c79f110ce3c1566dece98eb73da1486491c5793dbb5a01c4a7cb7e9c2649585bcc75a3d2b3d71d02)).1
private def s239 : State := .scan 312741 551040 23 6
private def z239 : Certificate := (decode 4096 (inflate 116 0xb81bc063d365ef1819d5500de64bde301e5647d00c60795a554e2b0f0c6ea60a7bcc83004540d39dfdc77cc60f56167552b4a8b130ecf2de01860062298196e02036030dfa340cd7ea70526595a6210ea24a93d2655c2e1b10876b39d1818d88ad828e2b3763c0c7bcad4b3033cf2e060d5cadbc78b9d7831703181e5baad3a714e)).1
private def s240 : State := .scan 24057 39360 13 7
private def z240 : Certificate := (decode 4096 (inflate 81 0x1f31eba9563c33a3ffb19e46167cb363a00c7e35bdf7763c31b0e7d1abad5cb2bc78b8e72068fee91ed63e9550c3363a07092a33aac6e9e1e632255541830cfbe18457c6aaa0ab2432a5e99866d6de03cde5b6db54ac0ffb9e7092a)).1
private def s241 : State := .scan 3440151 6107360 23 6
private def z241 : Certificate := (decode 4096 (inflate 97 0xf033c0c7e45ddfe1cc14f33e045b63a3cf4b53eb60c7340c47d06033d5a959471ba1da0fd6dd55060f3d56157b3ff8307bd42c0dd1e0c33a0c3c3170f523123bb20c3d453043d82bdaeac0c0f63d2c5d7dfd9ffc1950586cdec303d56158187bc2187333dcdeae808add69d76)).1
private def s242 : State := .scan 8216559 14097440 19 6
private def z242 : Certificate := (decode 4096 (inflate 87 0x5ce8fd15ca261837f1d707d6c0c228060306e934198c186f77030c5c2875623f3106b52ac0dda9e9ee6e9e80d0554b0e6cae506f36530f7732c570c2bdaeadf7c189555d060d77c1cce8f0045215183db5605847a965d4ab00067aff86f2dd2a55)).1
private def s243 : State := .scan 540189 918400 23 6
private def z243 : Certificate := (decode 4096 (inflate 76 0xb80183170301bcd89746bfcb067d990189c530cf7552b0301aeba82c3e0ea6f50554b01831d7bbaa720c30f3637b5de063c4a655958b19e06b03d2cf106367865de569516d8067fc33376f67afff780d71b557b38)).1
private def s244 : State := .scan 2187 3280 11 8
private def z244 : Certificate := (decode 4096 (inflate 59 0x1d79bb59d2566dede7d158f33c1fcaa606f2ccf00756bafc6aa77b60603d752dd57f779f619f3837959ea5833bb1bc7879b6dab8e4f963ca962aa3cac552c1bccc55)).1
private def s245 : State := .scan 2187 3280 7 8
private def z245 : Certificate := (decode 4096 (inflate 56 0x79efb2bc7badd561e67c00b2ef19b7bfa0d73aa960c15eee900c147956714e2b00060c75599dba9e5530c7b4e2c0322d84de56e70bdc74e11f072b0fcb2f5)).1
private def s246 : State := .scan 2187 3280 7 9
private def z246 : Certificate := (decode 4096 (inflate 44 0x1e3cdb4ee6f1ed9e7a581edaa63aaa7be87879b6e6e8067ce0c0f67ad5d3c3d9c1bc7801759e98f41560f69c603df8d5775)).1
private def s247 : State := .scan 2187 3280 7 9
private def z247 : Certificate := (decode 4096 (inflate 1 0x1f)).1
private def s248 : State := .scan 2187 3280 7 10
private def z248 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s249 : State := .scan 2187 3280 7 11
private def z249 : Certificate := (decode 4096 (inflate 0 0x0)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s206.Closed ∧ s245.Closed ∧ s247.Closed ∧ s248.Closed ∧ s249.Closed := by
  have h0 :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 :=
    checkCertificate_sound z4 s4 [s3,s2] ⟨h3,⟨h2,True.intro⟩⟩ (by decide +kernel)
  have h5 :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 :=
    checkCertificate_sound z8 s8 [s7,s6,s5,s4,s1] ⟨h7,⟨h6,⟨h5,⟨h4,⟨h1,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h9 :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 :=
    checkCertificate_sound z12 s12 [s11,s10,s9] ⟨h11,⟨h10,⟨h9,True.intro⟩⟩⟩ (by decide +kernel)
  have h13 :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 :=
    checkCertificate_sound z14 s14 [s13] ⟨h13,True.intro⟩ (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [s14,s12,s8] ⟨h14,⟨h12,⟨h8,True.intro⟩⟩⟩ (by decide +kernel)
  have h16 :=
    checkCertificate_sound z16 s16 [s15,s0] ⟨h15,⟨h0,True.intro⟩⟩ (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [] True.intro (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [s18] ⟨h18,True.intro⟩ (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)
  have h26 :=
    checkCertificate_sound z26 s26 [s25,s24,s23] ⟨h25,⟨h24,⟨h23,True.intro⟩⟩⟩ (by decide +kernel)
  have h27 :=
    checkCertificate_sound z27 s27 [s26,s22,s21] ⟨h26,⟨h22,⟨h21,True.intro⟩⟩⟩ (by decide +kernel)
  have h28 :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 :=
    checkCertificate_sound z29 s29 [s28] ⟨h28,True.intro⟩ (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 :=
    checkCertificate_sound z34 s34 [s33,s32,s31,s30,s29] ⟨h33,⟨h32,⟨h31,⟨h30,⟨h29,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h35 :=
    checkCertificate_sound z35 s35 [s34,s27,s19,s17] ⟨h34,⟨h27,⟨h19,⟨h17,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h36 :=
    checkCertificate_sound z36 s36 [s35] ⟨h35,True.intro⟩ (by decide +kernel)
  have h37 :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
  have h40 :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 :=
    checkCertificate_sound z41 s41 [s40] ⟨h40,True.intro⟩ (by decide +kernel)
  have h42 :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 :=
    checkCertificate_sound z43 s43 [s42,s41,s39,s38,s37] ⟨h42,⟨h41,⟨h39,⟨h38,⟨h37,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h44 :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 :=
    checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)
  have h46 :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 :=
    checkCertificate_sound z47 s47 [s46] ⟨h46,True.intro⟩ (by decide +kernel)
  have h48 :=
    checkCertificate_sound z48 s48 [] True.intro (by decide +kernel)
  have h49 :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 :=
    checkCertificate_sound z50 s50 [s49,s48] ⟨h49,⟨h48,True.intro⟩⟩ (by decide +kernel)
  have h51 :=
    checkCertificate_sound z51 s51 [] True.intro (by decide +kernel)
  have h52 :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [s54,s53,s52,s51,s50,s47,s45,s44] ⟨h54,⟨h53,⟨h52,⟨h51,⟨h50,⟨h47,⟨h45,⟨h44,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [] True.intro (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [s58] ⟨h58,True.intro⟩ (by decide +kernel)
  have h60 :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 :=
    checkCertificate_sound z61 s61 [s59,s57,s56,s60] ⟨h59,⟨h57,⟨h56,⟨h60,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h62 :=
    checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)
  have h63 :=
    checkCertificate_sound z63 s63 [s62] ⟨h62,True.intro⟩ (by decide +kernel)
  have h64 :=
    checkCertificate_sound z64 s64 [s63] ⟨h63,True.intro⟩ (by decide +kernel)
  have h65 :=
    checkCertificate_sound z65 s65 [s64] ⟨h64,True.intro⟩ (by decide +kernel)
  have h66 :=
    checkCertificate_sound z66 s66 [] True.intro (by decide +kernel)
  have h67 :=
    checkCertificate_sound z67 s67 [s66] ⟨h66,True.intro⟩ (by decide +kernel)
  have h68 :=
    checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)
  have h69 :=
    checkCertificate_sound z69 s69 [] True.intro (by decide +kernel)
  have h70 :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 :=
    checkCertificate_sound z71 s71 [] True.intro (by decide +kernel)
  have h72 :=
    checkCertificate_sound z72 s72 [s71] ⟨h71,True.intro⟩ (by decide +kernel)
  have h73 :=
    checkCertificate_sound z73 s73 [s72,s70,s69,s68] ⟨h72,⟨h70,⟨h69,⟨h68,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h74 :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 :=
    checkCertificate_sound z75 s75 [] True.intro (by decide +kernel)
  have h76 :=
    checkCertificate_sound z76 s76 [] True.intro (by decide +kernel)
  have h77 :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 :=
    checkCertificate_sound z79 s79 [s78,s77] ⟨h78,⟨h77,True.intro⟩⟩ (by decide +kernel)
  have h80 :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 :=
    checkCertificate_sound z81 s81 [] True.intro (by decide +kernel)
  have h82 :=
    checkCertificate_sound z82 s82 [s81] ⟨h81,True.intro⟩ (by decide +kernel)
  have h83 :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 :=
    checkCertificate_sound z84 s84 [s83,s82,s79,s76,s75,s80] ⟨h83,⟨h82,⟨h79,⟨h76,⟨h75,⟨h80,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h85 :=
    checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)
  have h86 :=
    checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)
  have h87 :=
    checkCertificate_sound z87 s87 [s86,s85] ⟨h86,⟨h85,True.intro⟩⟩ (by decide +kernel)
  have h88 :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 :=
    checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)
  have h92 :=
    checkCertificate_sound z92 s92 [s91] ⟨h91,True.intro⟩ (by decide +kernel)
  have h93 :=
    checkCertificate_sound z93 s93 [s92,s90,s89,s88] ⟨h92,⟨h90,⟨h89,⟨h88,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h94 :=
    checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)
  have h95 :=
    checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)
  have h96 :=
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
  have h97 :=
    checkCertificate_sound z97 s97 [s96,s95] ⟨h96,⟨h95,True.intro⟩⟩ (by decide +kernel)
  have h98 :=
    checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)
  have h99 :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 :=
    checkCertificate_sound z101 s101 [s100,s99,s98] ⟨h100,⟨h99,⟨h98,True.intro⟩⟩⟩ (by decide +kernel)
  have h102 :=
    checkCertificate_sound z102 s102 [] True.intro (by decide +kernel)
  have h103 :=
    checkCertificate_sound z103 s103 [s102] ⟨h102,True.intro⟩ (by decide +kernel)
  have h104 :=
    checkCertificate_sound z104 s104 [s103] ⟨h103,True.intro⟩ (by decide +kernel)
  have h105 :=
    checkCertificate_sound z105 s105 [s104,s97,s93,s94,s101,s84,s73,s67,s65,s74,s61,s87] ⟨h104,⟨h97,⟨h93,⟨h94,⟨h101,⟨h84,⟨h73,⟨h67,⟨h65,⟨h74,⟨h61,⟨h87,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h106 :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 :=
    checkCertificate_sound z107 s107 [] True.intro (by decide +kernel)
  have h108 :=
    checkCertificate_sound z108 s108 [] True.intro (by decide +kernel)
  have h109 :=
    checkCertificate_sound z109 s109 [s108] ⟨h108,True.intro⟩ (by decide +kernel)
  have h110 :=
    checkCertificate_sound z110 s110 [] True.intro (by decide +kernel)
  have h111 :=
    checkCertificate_sound z111 s111 [] True.intro (by decide +kernel)
  have h112 :=
    checkCertificate_sound z112 s112 [] True.intro (by decide +kernel)
  have h113 :=
    checkCertificate_sound z113 s113 [s110,s109,s107,s106,s112,s111] ⟨h110,⟨h109,⟨h107,⟨h106,⟨h112,⟨h111,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h114 :=
    checkCertificate_sound z114 s114 [] True.intro (by decide +kernel)
  have h115 :=
    checkCertificate_sound z115 s115 [s114] ⟨h114,True.intro⟩ (by decide +kernel)
  have h116 :=
    checkCertificate_sound z116 s116 [] True.intro (by decide +kernel)
  have h117 :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 :=
    checkCertificate_sound z118 s118 [s117,s116] ⟨h117,⟨h116,True.intro⟩⟩ (by decide +kernel)
  have h119 :=
    checkCertificate_sound z119 s119 [] True.intro (by decide +kernel)
  have h120 :=
    checkCertificate_sound z120 s120 [s119,s115,s118] ⟨h119,⟨h115,⟨h118,True.intro⟩⟩⟩ (by decide +kernel)
  have h121 :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 :=
    checkCertificate_sound z123 s123 [s122,s120,s121,s105,s113,s55,s43] ⟨h122,⟨h120,⟨h121,⟨h105,⟨h113,⟨h55,⟨h43,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h124 :=
    checkCertificate_sound z124 s124 [] True.intro (by decide +kernel)
  have h125 :=
    checkCertificate_sound z125 s125 [s124] ⟨h124,True.intro⟩ (by decide +kernel)
  have h126 :=
    checkCertificate_sound z126 s126 [] True.intro (by decide +kernel)
  have h127 :=
    checkCertificate_sound z127 s127 [s126] ⟨h126,True.intro⟩ (by decide +kernel)
  have h128 :=
    checkCertificate_sound z128 s128 [s127,s125] ⟨h127,⟨h125,True.intro⟩⟩ (by decide +kernel)
  have h129 :=
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 :=
    checkCertificate_sound z130 s130 [] True.intro (by decide +kernel)
  have h131 :=
    checkCertificate_sound z131 s131 [s130] ⟨h130,True.intro⟩ (by decide +kernel)
  have h132 :=
    checkCertificate_sound z132 s132 [] True.intro (by decide +kernel)
  have h133 :=
    checkCertificate_sound z133 s133 [] True.intro (by decide +kernel)
  have h134 :=
    checkCertificate_sound z134 s134 [] True.intro (by decide +kernel)
  have h135 :=
    checkCertificate_sound z135 s135 [s134,s133,s132] ⟨h134,⟨h133,⟨h132,True.intro⟩⟩⟩ (by decide +kernel)
  have h136 :=
    checkCertificate_sound z136 s136 [] True.intro (by decide +kernel)
  have h137 :=
    checkCertificate_sound z137 s137 [s136] ⟨h136,True.intro⟩ (by decide +kernel)
  have h138 :=
    checkCertificate_sound z138 s138 [s137,s135,s131] ⟨h137,⟨h135,⟨h131,True.intro⟩⟩⟩ (by decide +kernel)
  have h139 :=
    checkCertificate_sound z139 s139 [] True.intro (by decide +kernel)
  have h140 :=
    checkCertificate_sound z140 s140 [s139] ⟨h139,True.intro⟩ (by decide +kernel)
  have h141 :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 :=
    checkCertificate_sound z142 s142 [] True.intro (by decide +kernel)
  have h143 :=
    checkCertificate_sound z143 s143 [s142,s141] ⟨h142,⟨h141,True.intro⟩⟩ (by decide +kernel)
  have h144 :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 :=
    checkCertificate_sound z145 s145 [] True.intro (by decide +kernel)
  have h146 :=
    checkCertificate_sound z146 s146 [s145] ⟨h145,True.intro⟩ (by decide +kernel)
  have h147 :=
    checkCertificate_sound z147 s147 [s146,s144,s143,s140] ⟨h146,⟨h144,⟨h143,⟨h140,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h148 :=
    checkCertificate_sound z148 s148 [s147,s138,s129] ⟨h147,⟨h138,⟨h129,True.intro⟩⟩⟩ (by decide +kernel)
  have h149 :=
    checkCertificate_sound z149 s149 [] True.intro (by decide +kernel)
  have h150 :=
    checkCertificate_sound z150 s150 [] True.intro (by decide +kernel)
  have h151 :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 :=
    checkCertificate_sound z152 s152 [s151,s150,s149] ⟨h151,⟨h150,⟨h149,True.intro⟩⟩⟩ (by decide +kernel)
  have h153 :=
    checkCertificate_sound z153 s153 [s128,s148,s152] ⟨h128,⟨h148,⟨h152,True.intro⟩⟩⟩ (by decide +kernel)
  have h154 :=
    checkCertificate_sound z154 s154 [] True.intro (by decide +kernel)
  have h155 :=
    checkCertificate_sound z155 s155 [] True.intro (by decide +kernel)
  have h156 :=
    checkCertificate_sound z156 s156 [] True.intro (by decide +kernel)
  have h157 :=
    checkCertificate_sound z157 s157 [s156] ⟨h156,True.intro⟩ (by decide +kernel)
  have h158 :=
    checkCertificate_sound z158 s158 [s157,s155] ⟨h157,⟨h155,True.intro⟩⟩ (by decide +kernel)
  have h159 :=
    checkCertificate_sound z159 s159 [] True.intro (by decide +kernel)
  have h160 :=
    checkCertificate_sound z160 s160 [s159] ⟨h159,True.intro⟩ (by decide +kernel)
  have h161 :=
    checkCertificate_sound z161 s161 [s158,s160] ⟨h158,⟨h160,True.intro⟩⟩ (by decide +kernel)
  have h162 :=
    checkCertificate_sound z162 s162 [] True.intro (by decide +kernel)
  have h163 :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 :=
    checkCertificate_sound z164 s164 [s163] ⟨h163,True.intro⟩ (by decide +kernel)
  have h165 :=
    checkCertificate_sound z165 s165 [s164,s162] ⟨h164,⟨h162,True.intro⟩⟩ (by decide +kernel)
  have h166 :=
    checkCertificate_sound z166 s166 [] True.intro (by decide +kernel)
  have h167 :=
    checkCertificate_sound z167 s167 [] True.intro (by decide +kernel)
  have h168 :=
    checkCertificate_sound z168 s168 [s167,s166] ⟨h167,⟨h166,True.intro⟩⟩ (by decide +kernel)
  have h169 :=
    checkCertificate_sound z169 s169 [s168] ⟨h168,True.intro⟩ (by decide +kernel)
  have h170 :=
    checkCertificate_sound z170 s170 [] True.intro (by decide +kernel)
  have h171 :=
    checkCertificate_sound z171 s171 [s170] ⟨h170,True.intro⟩ (by decide +kernel)
  have h172 :=
    checkCertificate_sound z172 s172 [] True.intro (by decide +kernel)
  have h173 :=
    checkCertificate_sound z173 s173 [] True.intro (by decide +kernel)
  have h174 :=
    checkCertificate_sound z174 s174 [] True.intro (by decide +kernel)
  have h175 :=
    checkCertificate_sound z175 s175 [s174,s173] ⟨h174,⟨h173,True.intro⟩⟩ (by decide +kernel)
  have h176 :=
    checkCertificate_sound z176 s176 [s172,s175] ⟨h172,⟨h175,True.intro⟩⟩ (by decide +kernel)
  have h177 :=
    checkCertificate_sound z177 s177 [] True.intro (by decide +kernel)
  have h178 :=
    checkCertificate_sound z178 s178 [] True.intro (by decide +kernel)
  have h179 :=
    checkCertificate_sound z179 s179 [s178] ⟨h178,True.intro⟩ (by decide +kernel)
  have h180 :=
    checkCertificate_sound z180 s180 [s179] ⟨h179,True.intro⟩ (by decide +kernel)
  have h181 :=
    checkCertificate_sound z181 s181 [s176,s169,s165,s161,s171,s154,s177,s180] ⟨h176,⟨h169,⟨h165,⟨h161,⟨h171,⟨h154,⟨h177,⟨h180,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h182 :=
    checkCertificate_sound z182 s182 [] True.intro (by decide +kernel)
  have h183 :=
    checkCertificate_sound z183 s183 [] True.intro (by decide +kernel)
  have h184 :=
    checkCertificate_sound z184 s184 [] True.intro (by decide +kernel)
  have h185 :=
    checkCertificate_sound z185 s185 [] True.intro (by decide +kernel)
  have h186 :=
    checkCertificate_sound z186 s186 [] True.intro (by decide +kernel)
  have h187 :=
    checkCertificate_sound z187 s187 [s186] ⟨h186,True.intro⟩ (by decide +kernel)
  have h188 :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  have h189 :=
    checkCertificate_sound z189 s189 [] True.intro (by decide +kernel)
  have h190 :=
    checkCertificate_sound z190 s190 [s189] ⟨h189,True.intro⟩ (by decide +kernel)
  have h191 :=
    checkCertificate_sound z191 s191 [] True.intro (by decide +kernel)
  have h192 :=
    checkCertificate_sound z192 s192 [s191] ⟨h191,True.intro⟩ (by decide +kernel)
  have h193 :=
    checkCertificate_sound z193 s193 [s192,s188,s187,s185,s184,s190,s183] ⟨h192,⟨h188,⟨h187,⟨h185,⟨h184,⟨h190,⟨h183,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h194 :=
    checkCertificate_sound z194 s194 [] True.intro (by decide +kernel)
  have h195 :=
    checkCertificate_sound z195 s195 [s193,s194] ⟨h193,⟨h194,True.intro⟩⟩ (by decide +kernel)
  have h196 :=
    checkCertificate_sound z196 s196 [] True.intro (by decide +kernel)
  have h197 :=
    checkCertificate_sound z197 s197 [s196] ⟨h196,True.intro⟩ (by decide +kernel)
  have h198 :=
    checkCertificate_sound z198 s198 [] True.intro (by decide +kernel)
  have h199 :=
    checkCertificate_sound z199 s199 [s198,s197] ⟨h198,⟨h197,True.intro⟩⟩ (by decide +kernel)
  have h200 :=
    checkCertificate_sound z200 s200 [] True.intro (by decide +kernel)
  have h201 :=
    checkCertificate_sound z201 s201 [s182,s181,s195,s199,s200] ⟨h182,⟨h181,⟨h195,⟨h199,⟨h200,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h202 :=
    checkCertificate_sound z202 s202 [] True.intro (by decide +kernel)
  have h203 :=
    checkCertificate_sound z203 s203 [s202] ⟨h202,True.intro⟩ (by decide +kernel)
  have h204 :=
    checkCertificate_sound z204 s204 [s203] ⟨h203,True.intro⟩ (by decide +kernel)
  have h205 :=
    checkCertificate_sound z205 s205 [] True.intro (by decide +kernel)
  have h206 :=
    checkCertificate_sound z206 s206 [s204,s205,s201,s123,s36,s16,s153] ⟨h204,⟨h205,⟨h201,⟨h123,⟨h36,⟨h16,⟨h153,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h207 :=
    checkCertificate_sound z207 s207 [] True.intro (by decide +kernel)
  have h208 :=
    checkCertificate_sound z208 s208 [] True.intro (by decide +kernel)
  have h209 :=
    checkCertificate_sound z209 s209 [s208] ⟨h208,True.intro⟩ (by decide +kernel)
  have h210 :=
    checkCertificate_sound z210 s210 [s209,s207] ⟨h209,⟨h207,True.intro⟩⟩ (by decide +kernel)
  have h211 :=
    checkCertificate_sound z211 s211 [] True.intro (by decide +kernel)
  have h212 :=
    checkCertificate_sound z212 s212 [] True.intro (by decide +kernel)
  have h213 :=
    checkCertificate_sound z213 s213 [s212] ⟨h212,True.intro⟩ (by decide +kernel)
  have h214 :=
    checkCertificate_sound z214 s214 [] True.intro (by decide +kernel)
  have h215 :=
    checkCertificate_sound z215 s215 [] True.intro (by decide +kernel)
  have h216 :=
    checkCertificate_sound z216 s216 [] True.intro (by decide +kernel)
  have h217 :=
    checkCertificate_sound z217 s217 [s216] ⟨h216,True.intro⟩ (by decide +kernel)
  have h218 :=
    checkCertificate_sound z218 s218 [] True.intro (by decide +kernel)
  have h219 :=
    checkCertificate_sound z219 s219 [s218,s217] ⟨h218,⟨h217,True.intro⟩⟩ (by decide +kernel)
  have h220 :=
    checkCertificate_sound z220 s220 [] True.intro (by decide +kernel)
  have h221 :=
    checkCertificate_sound z221 s221 [s220,s219,s215,s214,s213,s211,s210] ⟨h220,⟨h219,⟨h215,⟨h214,⟨h213,⟨h211,⟨h210,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h222 :=
    checkCertificate_sound z222 s222 [] True.intro (by decide +kernel)
  have h223 :=
    checkCertificate_sound z223 s223 [] True.intro (by decide +kernel)
  have h224 :=
    checkCertificate_sound z224 s224 [s223,s222] ⟨h223,⟨h222,True.intro⟩⟩ (by decide +kernel)
  have h225 :=
    checkCertificate_sound z225 s225 [] True.intro (by decide +kernel)
  have h226 :=
    checkCertificate_sound z226 s226 [s225] ⟨h225,True.intro⟩ (by decide +kernel)
  have h227 :=
    checkCertificate_sound z227 s227 [] True.intro (by decide +kernel)
  have h228 :=
    checkCertificate_sound z228 s228 [s227,s226,s224] ⟨h227,⟨h226,⟨h224,True.intro⟩⟩⟩ (by decide +kernel)
  have h229 :=
    checkCertificate_sound z229 s229 [] True.intro (by decide +kernel)
  have h230 :=
    checkCertificate_sound z230 s230 [s229,s228,s221] ⟨h229,⟨h228,⟨h221,True.intro⟩⟩⟩ (by decide +kernel)
  have h231 :=
    checkCertificate_sound z231 s231 [s230] ⟨h230,True.intro⟩ (by decide +kernel)
  have h232 :=
    checkCertificate_sound z232 s232 [] True.intro (by decide +kernel)
  have h233 :=
    checkCertificate_sound z233 s233 [] True.intro (by decide +kernel)
  have h234 :=
    checkCertificate_sound z234 s234 [] True.intro (by decide +kernel)
  have h235 :=
    checkCertificate_sound z235 s235 [s234,s233] ⟨h234,⟨h233,True.intro⟩⟩ (by decide +kernel)
  have h236 :=
    checkCertificate_sound z236 s236 [] True.intro (by decide +kernel)
  have h237 :=
    checkCertificate_sound z237 s237 [s236,s235,s232] ⟨h236,⟨h235,⟨h232,True.intro⟩⟩⟩ (by decide +kernel)
  have h238 :=
    checkCertificate_sound z238 s238 [] True.intro (by decide +kernel)
  have h239 :=
    checkCertificate_sound z239 s239 [s238] ⟨h238,True.intro⟩ (by decide +kernel)
  have h240 :=
    checkCertificate_sound z240 s240 [s239,s237] ⟨h239,⟨h237,True.intro⟩⟩ (by decide +kernel)
  have h241 :=
    checkCertificate_sound z241 s241 [] True.intro (by decide +kernel)
  have h242 :=
    checkCertificate_sound z242 s242 [] True.intro (by decide +kernel)
  have h243 :=
    checkCertificate_sound z243 s243 [] True.intro (by decide +kernel)
  have h244 :=
    checkCertificate_sound z244 s244 [s243,s242,s240,s241] ⟨h243,⟨h242,⟨h240,⟨h241,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h245 :=
    checkCertificate_sound z245 s245 [s244,s231] ⟨h244,⟨h231,True.intro⟩⟩ (by decide +kernel)
  have h246 :=
    checkCertificate_sound z246 s246 [] True.intro (by decide +kernel)
  have h247 :=
    checkCertificate_sound z247 s247 [s246] ⟨h246,True.intro⟩ (by decide +kernel)
  have h248 :=
    checkCertificate_sound z248 s248 [] True.intro (by decide +kernel)
  have h249 :=
    checkCertificate_sound z249 s249 [] True.intro (by decide +kernel)
  exact ⟨h206, h245, h247, h248, h249⟩

private theorem close0 : (State.scan 2187 3280 7 7).Closed := allRoots.1
private theorem close1 : (State.scan 2187 3280 7 8).Closed := allRoots.2.1
private theorem close2 : (State.scan 2187 3280 7 9).Closed := allRoots.2.2.1
private theorem close3 : (State.scan 2187 3280 7 10).Closed := allRoots.2.2.2.1
private theorem close4 : (State.scan 2187 3280 7 11).Closed := allRoots.2.2.2.2


private theorem allBranches (r : ℕ) (lo : 4≤r) (hi : r≤11) (count : (fun n => 9≤n) (r+2)) :
    Search (3^7) (powerSum 3 7) 7 r := by
  interval_cases r <;> first | exact close0 | exact close1 | exact close2 | exact close3 | exact close4 | omega

end OddWeirdSevenCertificateArithmetic

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small noSubset
  exact OddWeirdSevenCertificateArithmetic.prefixTinyImpossible (allowed:=fun n => 9≤n)
    OddWeirdSevenCertificateArithmetic.allBranches value (by decide) noFive base prime coprime largest (by omega) odd many count
    deficiency primeEq bound positive noSubset small
