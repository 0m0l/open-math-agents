import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0x55555555555555555555555555555555,16), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x630,2), (0xc60,2), (0x555555,3), (0x1860,2), (0x3060,2), (0xaaaaaa,3)],
  #[(0x618,2), (0x6183,2), (0x3186,2), (0x618c,2), (0xc183,2), (0x3180,2), (0x1863,2), (0x18c,2), (0xc306,2), (0xc18c,2), (0xc618,2), (0xc0c,2), (0x8630,2), (0xc603,2), (0x5555555555,5), (0x1bd5,2)],
  #[(0xc063,2), (0xaaaaaaaaaa,5), (0x3183,2), (0xc060,2), (0x306,2), (0xdea,2), (0x180c,2), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0x30c,2), (0xc186,2), (0xaaaaaaaaaaaa,6), (0x3063,2), (0x63018,3), (0xc030,2), (0x55555555555555,7), (0xc181,2)],
  #[(0x183,2), (0xc3,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0x618c3,3), (0x180,2), (0xc0c3,2), (0xaaaaaaaaaaaaaa,7), (0x555555555555,6), (0x60c,2), (0x61830,3), (0xc60c,2), (0x18630c,3), (0xc180,2), (0x6180,2), (0x60c18,3), (0xfdd8,2)],
  #[(0xf555,2), (0xfbb0,2), (0x3030,2), (0x618c30,3), (0xf3de,2), (0x7aaa,2), (0xf55555,3), (0x7aaaaa,3), (0x186,2), (0x30c18,3), (0x63060,3), (0x18630,3), (0xc3186,3), (0x603,2), (0x7eec,2), (0xfeec,2)],
  #[(0x180c60,3), (0x7bcf,2), (0x30c618,3), (0x6f55,2), (0x79ef,2), (0xbd55,2), (0xc79e,2), (0xaaab,2), (0xfbb3,2), (0x318630,3), (0x60,2), (0xe7bc,2), (0xd555,2), (0xf760,2), (0xc318,2), (0xcf1e,2)],
  #[(0xf79e,2), (0x3c78,2), (0xf555555555,5), (0xc31860,4), (0x79e3,2), (0xc3060c60,4), (0xfdd9,2), (0xbd5555,3), (0xdeaaaa,3), (0x6f5555,3), (0xaaaaaaaaaaaaaaaaab,9), (0xf5555555,4), (0x7aaaaaaa,4), (0xc3060,3), (0x3f76,2), (0x3de0,2)],
  #[(0xf1ef,2), (0x6181,2), (0xc6031830,4), (0x30c0,2), (0x181,2), (0x7f76,2), (0x1860c0,3), (0xeaaaaa,3), (0xeaaa,2), (0xc18630,3), (0xdeaa,2), (0xe78f,2), (0x55555555555555555555555555,13), (0xf78f,2), (0xc1830c18,4), (0x63018c,3)],
  #[(0xf3c7,2), (0x3de3,2), (0x78f0,2), (0xc1860c0c,4), (0xc0c18,3), (0x3d55,2), (0xbd55555555,5), (0xd55555,3), (0x3180c6,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0x630c6,3), (0x60c60,3), (0xf766,2), (0x183060,3), (0xde3c,2), (0xf767,2)],
  #[(0xeaaaaaaaaa,5), (0x180c618c,4), (0x6f55555555,5), (0xc300,2), (0x30c6180,4), (0x618303,3), (0x3fbb,2), (0x7aaaaaaaaa,5), (0xcf78,2), (0xc18c063,4), (0xc6031863,4), (0x180c18,3), (0x3180c0,3), (0x18600c,3), (0x6300,2), (0xbf76,2)],
  #[(0x37aaaa,3), (0xd555555555,5), (0xc1818630,4), (0x600,2), (0xc6030,3), (0xc18186,3), (0x3c7b,2), (0x6f5,2), (0x60c18c,3), (0xdd9e,2), (0x555555555555555555555555555555555555555555555555,24), (0x60c0c3,3), (0x7aaaaaaaaaaa,6), (0xf1e3,2), (0xc1831830,4), (0x37aa,2)],
  #[(0x3063018c,4), (0x1860c60,4), (0xdd86,2), (0xf1e1,2), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,64), (0x3180c618,4), (0xdd83,2), (0x30c6183,4), (0xc6183,3), (0x18630c0,4), (0xbd555555,4), (0x555555555555555556,9), (0xc18c063060,5), (0x18630c18,4), (0x3018,2), (0xdeaaaaaaaa,5)],
  #[(0x6183063018,5), (0xeaaaaaaa,4), (0x3180c60c,4), (0x37aaaaaaaa,5), (0x186060,3), (0x1e78,2), (0x318060,3), (0xf55555555555,6), (0x3de7,2), (0xc61830,3), (0xaaaaaaaaaaaaaaaaac,9), (0xc03,2), (0xf763,2), (0xc78f,2), (0xc3180c,3), (0xf783,2)],
  #[(0x61bd5,3), (0xff76,2), (0x618c30,4), (0xfbb1,2), (0xeecc,2), (0x3d5555,3), (0xc0630c18,4), (0x1800,2), (0x3eec,2), (0xd5555555,4), (0x1e7bcf,3), (0x7dd8,2), (0x630618c,4), (0xc183180c618c,6), (0xeecf,2), (0xeaaaaaaaaaaa,6)],
  #[(0x7dd9,2), (0x18030c618,5), (0x3180c60c18,5), (0x183063,3), (0x1860c0c3,4), (0xbd56,2), (0xc030,3), (0x183018,3), (0xdd98,2), (0x7aaaaaaaaaaaaaaa,8), (0x1fbb,2), (0x1e3c,2), (0xdd8f,2), (0x600c31860,5), (0xdeaaaaaa,4), (0x6f555555,4)],
  #[(0xc01860,3), (0x18c3060,4), (0xc19e,2), (0xc0c1830,4), (0x3180c183,4), (0xbc1e,2), (0x3186300c,4), (0x303018,3), (0x79e0,2), (0xc6018,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,64), (0x7aaaaaaaaaaaaa,7), (0xc18183,3), (0x60c3060,4), (0xc0600c3186,5), (0x1860c603183,6)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 7640767827 15273569280 2381 1
private def z0 : Certificate := (decode 4096 (inflate 106 0xc739830c273843000061349ad2800c08a8621a1801c5c610e61f93cf239eefbb800605da5200a1634c030065220cc0004566a00b8a00c12d9e534313498862703083710011a96802177e96b031000cf43a68188b42c00c06043a250b90002413418446480c00302240094d36480c00063391f8449f69b4)).1
private def s1 : State := .scan 48667311 96668160 313 2
private def z1 : Certificate := (decode 4096 (inflate 116 0x33a01e2e0b00f2c38043a783c0f3c606bfda01b0d9e3d9bc20b2e0061e07b7b07faf66e743a0dbc0f3c6010e9e79b01ef0184aac0c0fb230f9b613cb85c1cfc76ceb6f07ac20ac0f3c7cf4b4da8463a17c4c3c062e3aff14f16fbe9ead41e066cdce8741b781e79754a958068854062bd9b998780c783c0f6c1e0ab1e0307a9607b7c)).1
private def s2 : State := .scan 48667311 96668160 277 2
private def z2 : Certificate := (decode 4096 (inflate 125 0xdea8805c6c177d84f0f1bd83c783c0f3c0f7561e0f2c00743a783d8285c92490bbd4c95618e8e521d12f9e969b508c4cc0135a4c2a6130036be64ab34744c6074f3cd8182a887bd76461b3c1e07fabc6f60fe4205c2e743a787803ebcf1835593a50febb006521d12f9e969b508c4cc0135a4c2802bd976a9300f884900776bf713850ea1c6e85f2556259b62)).1
private def s3 : State := .scan 48667311 96668160 239 2
private def z3 : Certificate := (decode 4096 (inflate 106 0x20fa5a6d423133004d6930a984c2950e6341b3dd618a07213255a73a26f007261d188854245069d80c071b8706181389f4f35d1301c5c606f9bc9cb2a7ac00fe260c1fde4139a901a21768ac1a0d229852abc06b149cbe27ac07801e78c4fb56038bc2a2394305c50dcbebcf35de3b64c9bc3f6ea6d8fa1)).1
private def s4 : State := .scan 48667311 96668160 199 2
private def z4 : Certificate := (decode 4096 (inflate 149 0x3363a0d8e8383f8e71c68941a5b2f40302466094ce284c09300f23eda600389428a00222069c52641acc4cc958c1e8c5c1e0f1e0f1e2e03db03d73e9e6ba2603f8b1a911b03536480ca15c50c009186241a499f483d2a84cc98abf6ea05c060e143a871ba14f33d07f181a490bbc83215140c4e4616293aa4febb18a783c0f3c606bfda01b0d9e0fb0879e00741cc2950e6341b3dd68ae56e88060452371f814124e6c2ff783f1e)).1
private def s5 : State := .scan 48667311 96668160 163 2
private def z5 : Certificate := (decode 4096 (inflate 165 0x173004fbaffe8dc880120dc7986106d5ca291b8f3d6abc008b4d0c77441ce2b55ea680180c0064c01913034c347150c302600399c9007269a4f0c7a485f700da318000612f4006186030044a7c600c30261079e0c22776877c25a309e801814da4cf006006301e65fafd3a89f6671b1feb22a557a9b0d8cd24311b034f8c06061ca268c0daffac748a6d246139301825bbce1002270e604503d03fd2c88f3f0c48a614aaf5361b19a486236069f180c0c307c0354f41fbb99b62)).1
private def s6 : State := .scan 48667311 96668160 151 2
private def z6 : Certificate := (decode 4096 (inflate 149 0x39e3022800c58c27317034c64d48d18c2332b9880018000c42b5c003181ab4c09100181b80044eb55ad84b22b1d0368c0120ba20e69060345eb51806000c7341850c01c6607ce681861d2a472d06000c7100030181636352000c00066f473c6044b080c9ec39872c6072c060086b3ef927da6d0f69b7faec3c00630033d388318f09a4034922f9c8a862f218ebb000118d198e36008d41e7b9ec5c6000c147d7355275f37fa740)).1
private def s7 : State := .scan 14064852879 27942766080 283 2
private def z7 : Certificate := (decode 4096 (inflate 106 0x21d12f9e969b508c4cc0135a4c2a6130a50ceb9273787ddd23b6c1b7124b6dc50172d14b6e7188b80325aa2b062b512f9e969b508c4cc013594065d52a84b037124b6dc50172d14b460cf86420ac03bb41f4b4da8462660fbe1606107b9c822fe4a3c1631744047431622b75e3a18b5980600ca995a8108)).1
private def s8 : State := .scan 3199581 6297600 103 2
private def z8 : Certificate := (decode 4096 (inflate 102 0x6165fb6df372b8837a6d055f87fd180479e07b5b0780d9f646f03c3da6ab3cdab2e821bb2c3d70a0f1d6463fd6880740d6ee00790da9436640667fb9a005a3955f781ef9b61e7b78f6c079e1e0861479e30356d3305df6f3dd720859479e2de1833d5c637ba2aac02bd2ca7b0a863d331eb04)).1
private def s9 : State := .scan 3199581 6297600 73 2
private def z9 : Certificate := (decode 4096 (inflate 186 0x77996dce3117ad48e339b914425a18b2dda4660184398603886740d17854740061b3c224e5c1bd60f6c17787b05443c07b8b64603dd0161b0df40e8f0f6b7301e07d918ebc07d84f03c1e07bd67970b8d9e0f1e01d06c784cc984bff64ee61f13060fef209cd480d10bb4560d069151664ac31d9978074f3cd8182a887bd76461b3c1e07fabc6f60fe4205c2e743a78780f3c00ead32710ff523c078f6f678b0dc03c7b60b80796001b1d06dec16b6be3d9bc20b8afea0f3008f3c0f6b60f01b3ec8de0787b4d56783d65d0438e586fd9)).1
private def s10 : State := .scan 3199581 6297600 67 2
private def z10 : Certificate := (decode 4096 (inflate 127 0x1e0796001b3ff0074f0781e0fb0bc38bb371b0301f578b839f8e00d6f5ac3e68003cf03c1e2c2f0780f35b8e0781d003dbd9e288780f3c5c00007fac7801703c3b41e0f1ed8e803056678600c063fb71434c61519935ae4fb4692ffbd2485c8e3307634d3939e8c534077441c420f35ad0c217590c652a400b8a018118065220d07066c2a03147ed0ac907faec6ed5)).1
private def s11 : State := .scan 1155048741 2279731200 105 2
private def z11 : Certificate := (decode 4096 (inflate 106 0x6dec5c3a3316f0c90077663aaa12ab26d99003177dbcf1da0f3c0f1adc73c500c09dcc28f095639ebb20fccce158d9d67277858415c67580f3c0f6c147d879ede3db01e03cb05bde7d98216067cd3c0f6b60f01b3ec8de0f407958bfb6de3fbb3006241f999fa5661e781e3301ea3acd8c07aa962c504)).1
private def s12 : State := .power 168399 314880 19 3 2
private def z12 : Certificate := (decode 4096 (inflate 171 0x3cc79b373a30c7e19200eed7ee270a1d438dd0a78630f4ab12ab68746a35a8d4b6990b874662de19251a105967f7a592dee80ec71d1ec0a0880ee80ec6c60f407950e8ec2a4b570601d54ac7acba0874a73c500608c4433b2b834f1800388302632601c9a0d0e01c425a180301ab50631e920c308b8018c008341e35e79183270038b4d33d2285d08028f2ac2368563f1fddd5f0f4ceb5d683c465162823d0febb18af5c0f099d6bad07cac6e5983895d10d390618dab37d51e83eee6fc30bbea)).1
private def s13 : State := .scan 4390330329 8776335360 2613 1
private def z13 : Certificate := (decode 4096 (inflate 111 0x4f4c00c85302280ccac2e4174430024618bc80c019588001812397a025b39cf0023b28a401a60008c002a1a301c2e0ec0875c500038b0018000914e25731004743117004f00d5a89c540603004f235228b80e2fa394fcc06008d00e2126830c2b51d0044400189183339c4a4b0e140c18001813431c1862bd8449f69b4)).1
private def s14 : State := .scan 141623559 274260480 31 2
private def z14 : Certificate := (decode 4096 (inflate 132 0x1801a4917ce45431790c75d80008c68cc71b0046a0f3dcf62e3000bcc4401140044400c09480006000c46e57a3e5860029f826d0acdf3fbb98e83b1c767d790c6521d128de5e12b62ffa1bc0faa00d81443c73f9a1e78d6c3c0367fe28d084653ec03cb03cd81646f03cf2ea9b3b2cc8f0f51079b373c0d616e378f1e28392d5defe8a20f1e377558783756552cc1e5631b551f37)).1
private def s15 : State := .scan 168399 314880 31 3
private def z15 : Certificate := (decode 4096 (inflate 113 0x3ab3c19f619dc45ab1e68d603c0d71e61ef01558dd1e3d779570c5947f179f8eb231feb4403a7a1f0559e7cc601bd9e30356d3305de3dbbc15f56671c1ea59330a7a54b1b7198ce8d71d7fb479c82b41fe8b8078f75680aae84c6a0198cc3dc855b008f80158ce8d77878f6c7b39657cec6657faa5971807ca6f2b198cf67)).1
private def s16 : State := .scan 168399 314880 23 3
private def z16 : Certificate := (decode 4096 (inflate 125 0x63da9dba9971b1d1907ee80ec71d0349643055e87f6c3cd841fba03a3c155cef6ea024aaa635991ae7403c379180654e0875a70619f541e7ff4f047cd062d25552eedc60a65193164e421e02b79b2b93e763318f1c60fb6df372b887f83caa84aad336677d2e343d861753ebb18b822776f72ac078c18d6ea90c41e06f4ac0c6bd66187a9be3c5633bb1be55)).1
private def s17 : State := .scan 387149301 768307200 229 2
private def z17 : Certificate := (decode 4096 (inflate 125 0x10b1e580013ce4c3a3110a848a0d3b0180e370e0c3000d259b625708fc7a3cf1178b4d06f215780ecc80304ea2ac1efb30f10763754cc31ad87806cf86c1b7124b6dc5017297af65d083066078078e303cf189f6ac0717030c783095606dac6303a01e11a9200eed7ee26228d082c0f2900c987c4c18319e1f7618ad44be6c15ecb8c10afe69e3c808d0cdab08)).1
private def s18 : State := .scan 387149301 768307200 163 2
private def z18 : Certificate := (decode 4096 (inflate 137 0x11185c9a230ab6983ef07b8a0e3630a680335e1ca440311b877c3f931964f2e54b8a49018000c48cdf2eda3687eeeafdbde28301c6e5983895d10d3985c92490b91c660ec69a7273d18a680ee88f864124e5f73d618d06186969b508c4cc0135a4c2a6130a54398d06cf75a2b110795609274b1fd76008c00eed7ee270a1d438dd0a799e83f8c0d2485ca46390992f09f5d3c652d65923d60fb04)).1
private def s19 : State := .scan 23371592013 46713077760 1657 1
private def z19 : Certificate := (decode 4096 (inflate 102 0x20d9e01e93490e9e41b3d230c062683089e721cc08500faf0e3030f89209a0c20e0c8981a2e009d67181a39c8c007c48530229cbebcae73389141a7d49034e06000ebc8e2307ad061811b18032691a83c4e1d13a8509812601c1d8d5ab69832618cdfdf476500062473db9b01eb2e8249f69b4)).1
private def s20 : State := .power 20376279 38415360 31 1 2
private def z20 : Certificate := (decode 4096 (inflate 128 0x33af35ade01ca287101bca95a4fd9792761e90adadd2499c7e18614f4855647f46ae5148dc79c03628217c0aff5df211818907e6670ac6ceb391f841d72c317033ea83c03a7adf22d3cb8ac1777335c10e89c4800de90aadc78cc1512a20173ca97d6e0cdec1e3dadbc38ed1ac52677922b18ebfda3ce416107185a1563363a1d3cf787ac18e87aa958c6d58f15c1ebb)).1
private def s21 : State := .scan 20376279 38415360 29 3
private def z21 : Certificate := (decode 4096 (inflate 117 0x1b8c2967b0dec11818d06d462ae97882be2ea6f0f532632c8a4966cad17fa1bd51fc0f2e0075e1e1eb2e2bb9dddf2ed7e079709b9693ebbba47235287acdd3128a1db1563078187ca631ebbcaabd97167b0df03547d6609151560c6cbab19f64f91eeac3c1e589f6ee66b82454559e059f4555835c77a66b8f425977830f07b1bd5c6787)).1
private def s22 : State := .scan 4258642311 8451904000 277 2
private def z22 : Certificate := (decode 4096 (inflate 90 0x34933ad75a0f958dcb2532590c2678c09dcc3e260c1fde401e87c255803e94e215fc9cdce4117b642647063041b7124b6dc70d0430303cf189f6ac076cb5003cf189f6afabbb0049a2324060c0cf365580225f360af66e589cc3b7f1d0187a02b0303dad704)).1
private def s23 : State := .scan 4258642311 8451904000 211 2
private def z23 : Certificate := (decode 4096 (inflate 106 0x3ad07cac6e5983895d10d3985c92490b91c660ec600e1a4e5764d3e51948744be7a5a6d423133004d6930a984c0f532558a3a218936e7cf189f6ac0717854472860b8a1b96180f4db12b307f32e88383c77a538857f273739045fc90d0c06325aa2b2069f0718477a538857f273739045fc9e984ab0fb04)).1
private def s24 : State := .scan 4258642311 8451904000 173 2
private def z24 : Certificate := (decode 4096 (inflate 130 0x3d0a984c2950e6341b3dd68ae56e8806045308609eefa59cedccec017391c474718064961f89993003fcc6f0037d209cd480d10bb4560d06914c2955ea6c3633490c46c0d3e30181860fbe49cac25a7f13850ea1c6e853ccf41fc6069242ef20c854503139df49a0c30f741664ac45cfcc183fbc82735203442ed158341a4530a557a9b0d8cd264d255541664ab0e7440fa1)).1
private def s25 : State := .scan 5155198587 10142284800 73 2
private def z25 : Certificate := (decode 4096 (inflate 128 0xa518307f7904e6a406885da2b068348a614aaf5361b1907c124efa3faee7d790c6521d12f9e969b508c4cc01eec4ab0073f0c7d2d8ab26d9900c69a44e56014f4d9605ff41e20fdd01cc4f56a18d991aeff5eb5bc0faa79a351567df0e596b7f8b518a00d56085701d600067479e30356d3305de0ca9c10c1e2303051bdf558c5de07461e2890160a3c7aea5587ad704)).1
private def s26 : State := .power 224139069 422595200 29 1 2
private def z26 : Certificate := (decode 4096 (inflate 178 0xe8c873783cc3060dd56f3ae982a67aa7588b23e76b9e39fc9cdce4117b64157a4fe631d00c6836a3153489cac1f7c2e83ddcded841fba0398db2d4019fd12a59388d418f055fdba1713890023031754a97b6e838c0c3e592b7a6cac4f9d9ee860c7f8013ce48c783056a0ffd0f030a1a17229cdfe2bef82376b07860591bc0f3c3c6f61e781eed1057d4fde29ea21e01fa660bbfd6f5821fa9d33cecac02bd97366b01970d6ec003afbde54ab29d76bfdafc0f1eb37404d6761e81aac61338fc0131549715d1ebb)).1
private def s27 : State := .scan 6948311139 13523046400 43 2
private def z27 : Certificate := (decode 4096 (inflate 116 0x630c227ed836e2480c181be5d043a07fa8f0bff1b7b23d74740113d0425b575b231feb4403a06b72b9862d871f9bc10aee3e9b8d873bffe9e5c560bbb9bd51fc0f2e0075e1e1ef0557b3dba8c9dcf46119030de6cae67fa300874f510f00f1ecdde3411868a35ac7459902868dc4b86ab0f60a89518f20ec354a3aaee9552b18dab1e)).1
private def s28 : State := .scan 224139069 422595200 37 3
private def z28 : Certificate := (decode 4096 (inflate 107 0x30ce838bc7cae07775e6d2fb774803caa5831ac4663c31a632cbf62281042bb5fa8f143a7a887807e9986d59b9793ebb0f0f6b776f72ac078f4f3c6f60f1ec08fcfb5ba3c786061d1d59540f1e6eeacaa07a8aac0c3d4b28755f0d563c31be29dcd0c51154b780ab18067552c5c6debd2b0f03759d15675c)).1
private def s29 : State := .scan 224139069 422595200 19 3
private def z29 : Certificate := (decode 4096 (inflate 224 0xb8cf01ea43c2333e1ba3c1ae3c3c10ae0b7dadd1e78859825bbce1002270e60306ab082d2edfced71b0f08609eefa59cedccec017391c474718c2443852c9e03063868249cbeb3a7c36250696cbd00c0919825338a13024c03c8fb69800e250a28008881a714990536a0c0885a313327387f1e937d40d5601b33857878d5db15683c66b4314d86c6692188d81a7c603030e5134606d7fd63a453692309c980c12dde70801138730228009666c60f5826d0bc63a7bc5fa553b3ed64fc89bc0c6c60369caea77730c18375598eba37558f63c68ac378f1708554b2711d62ada78f4619d0728a1eb1b13f19e898d6b2c19e54d17b9bc78fd2e760fb00)).1
private def s30 : State := .scan 27120827349 51134334080 29 3
private def z30 : Certificate := (decode 4096 (inflate 132 0x31e992f737d918e8c3003361078a49ad3043ed3a997386dc8df042fa7d77069dcf460c15ecdcd54e0346eb2c08fc78b0606033e5c5eec06dac8f5dd5079c0af01a9719035b20ac2bad85873bff87a0afc9fc8e6b3b00af63c5763bb987499de48ad24e8400cf2155a1f6c3d70a32997386b187b372ba9dddcd0648a0d1f8617d7cec0648a4b015806183552cf0559601e3d4ad46)).1
private def s31 : State := .power 15309 26240 11 3 3
private def z31 : Certificate := (decode 4096 (inflate 161 0x3c37d85bc188c030c2feb70623e636f48571dbdc4b18eaa565acad463daec36c61e181e28f0f47e0480a7df41ae38c440c7fdcd001bd3655a467e630656ae5c061c7e085830476491f2a963a0561ee420abbed8fd54af3b99876f75dac5780f989e0c11dfdbc6ea67479e2df3c6045308609eefa59cedccec017391c474718c2443852c9e5320d8d0047407300301a91069e180611795ccc013a005699f0c846d0fe4fa0bf604fda0b0cf0f52b81fa8cc3e954f6bb)).1
private def s32 : State := .scan 747706869 1474189440 101 2
private def z32 : Certificate := (decode 4096 (inflate 119 0x443e9dcf6c1b7124b6dc500c60f6255a37c63cd8c7b603c07960b7eb58ebcaa01d01443c4900618c9421054f78018f180479e07b5b0780d9f646f03c3da6ab4db94c7aedfb6b2da642e1cde95415a97531b781e1878dec3cf0a89e03c074f3de030560a3ec3cf6f1ed80f36acdcb033e69e07b5b07eb15730c883e3c59405fc63ba336070f04)).1
private def s33 : State := .scan 747706869 1474189440 73 2
private def z33 : Certificate := (decode 4096 (inflate 166 0x2e3838331507e580c0183a17c235229a4e22b4b0c4b31ac09c718611b003020f1a91e3406188b8020e30a1c3b399b8547400c60018e21233000c01490c45e8403e24a62e000c48a0c03884a4192406523960388000195aa1467ae3092caa0bfafd3299f3f786a20ec69a7273d18a680ee8838841e6b5a1842eb218ca548017140302300ca441a0e0cd85424400ded0bdfb42b221febb0618f96038dc3830c003502085726d3e5203bb5fb89c28750e3742f94aa12d91ffa0f36b)).1
private def s34 : State := .scan 2113759557 4225689600 3159 1
private def z34 : Certificate := (decode 4096 (inflate 104 0xaf4e06106e2002352d0042efd2d60620019e874d031168580180c08744a172000482683088c901800604480129a6c9018000c672ed2c01e92201898c2a3328000c2b418b2b022e1898002740300448194b9a4d2332c91c7737d701c5c0d38d1c38310a984186117d1de58000634c01e558449f69b4)).1
private def s35 : State := .scan 49157199 96038400 67 2
private def z35 : Certificate := (decode 4096 (inflate 116 0x1b02235094e641863c3c115b5801d7de07be6d879edea8c0208571bf7bf03cb801d7878c023cf2eab52af19443c03f4cc177fade2ea9b2ad96f737f210180faeb59e3d821a69d33cecac028d754a95acff4512a201bd9e3913655acf1e83078f6b6f0e2f1cb2814f510f03d8626060c67a95a89456f5468ab14f3cdaa594f3cdadc7)).1
private def s36 : State := .scan 49157199 96038400 47 2
private def z36 : Certificate := (decode 4096 (inflate 146 0x1f0b9249217238cc1d8d34e4e7a314d01dd1071083cd6b43085d643194a9002e2806046019488341ec5aa939a01f413dd58783cb001d0e9e0f60ade0f0f03c3d8160b8d8ebc3c5100e836f1e2e003af8781e0f03a1d1fc53c3cd86cf00b81e6d59bc124e5a2bf4dc729ccfe6670ac6ce862bd97410b68f7755b4cc177dbcf1da0f3c0f1ad6f03062bd97410b68f77318796463fd6880740d6ee0074787bf7056a5d5e346)).1
private def s37 : State := .scan 933986781 1829531520 53 2
private def z37 : Certificate := (decode 4096 (inflate 117 0xfee7b60db8925b6e280b968a5a3067c0b54b03faec6e8f0c5c00ebc7ba05c154d3305c7cd3c5101e036ac20b44f7730e0fc0af01a97199c47ef85a47bb99ae303af0f180479e07b5b0780d9f646f65ed4219fbc6f678c0d5b4cc177dbcf78782165bebb1e4effe060cbaa6caf17fa0f152a4b00df37333cd8c7807e9bdcab1e03cab04)).1
private def s38 : State := .scan 17745748839 34765900800 59 2
private def z38 : Certificate := (decode 4096 (inflate 112 0x1e4ae21fe004f3930e8c442a122834ec076cc4b807edd5e43735e68d7d3b9a3bd4259575feb1ad698a7c660f148fc30ac23a0df43d07bff1b7ac037df0acc3a099d3d6fbece6ff15f7c11bb586046a9320d62cb3e600c30f3b2b00af66e59418327a3060e18b6cffc0f2e0075ecdd079d18648b29e19b02c9ee563c07b04)).1
private def s39 : State := .power 2587221 4801920 19 1 2
private def z39 : Certificate := (decode 4096 (inflate 143 0x1e3668383c77a41e82ab806fd6dca617f6dbe6e571091c9612ac53e3d790b94e67f3338547ef8b0a7c43c5a8c5006cf042b9dddd189c44a630a8fc78b11800462d771755a9cfec03bd4aecf5d8bdaecf5d830001891418071094832480ca472c071000032b5428cf5c610b034434720f9f24613a966740d178b0006139184f6373e9300c0111850021742607120f6d9a31ab4017d2aa0b32fd2b4087fc7b589ebb)).1
private def s40 : State := .scan 1844688573 3687874560 3451 1
private def z40 : Certificate := (decode 4096 (inflate 106 0x227150180c013c8d48a2e038be8e53f30180234038849a0c30ad474011100062460cce71292c3850306000604d0c70691002953801c1c1800e4c4181a3a6cb24130a8438c000064b20fd79e18030c0feb0258039980006189c0018114000622f2b9c4e006006042a7b1b00532179d004d19f008449f69b4)).1
private def s41 : State := .scan 59506083 115246080 37 2
private def z41 : Certificate := (decode 4096 (inflate 120 0x1e1837b23d7477a538857f22037954255857c603ea80360510f1cfe6879e35b0f00d9ff81edde12d6ba9e251402b8dddd2dde59625a082ab8dfe867806f678c0d5879512ac10ba5f5dca287462b39fa944a8806f678e44d95acff40335ee8b3265028618ba95603c651079b373c0d616e37878f6c7aa9653cf173d9d3cf173aa9598e7a9587b1e)).1
private def s42 : State := .power 2587221 4801920 23 3 2
private def z42 : Certificate := (decode 4096 (inflate 127 0xf22c1e553507fa978a329565fb6de3f02821781fdeceec20f148fc10ba5f5dfafc916cbb21fadb904e786c301c95560f37cddeebb0f063fc009e7261d188854245069d80c071b873d6f9082d21eb0de1ba0f1d0d8ce2a691395e5ed4c19f98019b083c524c61b3c10c74e63a0231330c18720ab51e31e0675e59186cf811825340330c5ce9e552b032eb1ecddeebb)).1
private def s43 : State := .power 2587221 4801920 29 1 2
private def z43 : Certificate := (decode 4096 (inflate 166 0xcf14342e4539bff1ad90556bbf6d6d89c481f1e2b91ddd98bc986ce5737aec7818948c6eeb5ed8cf0e5678a7adef141ce6ffc6b64155aeff60f3675bb003e3c5723f78f75678b9d3d0f76d76440c31e1cd5580f0f61859460c37965acf56085d6faec663c03a7adf7de2dc30b045ad04c11899c7e185623bbaac3c1e581ef035623fd18ed9d6ec12168599c28c8b01a8c667dadd79540f51d58df3b19d79540f1ef0e5757aef16c3a3b9719700f1eed0ae2f9d8c2ec6631e1eab)).1
private def s44 : State := .power 2587221 4801920 31 1 2
private def z44 : Certificate := (decode 4096 (inflate 113 0x12b85c600d6b2c7ab030a30a36eee5c7a0c0d40b49987922830632470a733f035f0f65dfb8f40a322c1e80aacafe863af2a9d52b8bd760c3c3deaa5633c05581889ddb7efdc7a79e2e74f4055edf3b18c3c7bab0f61876ac6bad0ac2f9d8f17d1ebbe188b7757de2e75eddd63e071e39ef015585f53a66f55c3d8531b32d0ab)).1
private def s45 : State := .scan 2587221 4801920 23 3
private def z45 : Certificate := (decode 4096 (inflate 115 0x27d99843000061349ad2800c08a8621a1801c5c610e61f93cf239eefbb800605da5200a1634c030065220cc0004566a00b8a00c12d9e534313498862703083710011a96802177e96b031000cf43a68187f40f1332fd2d462ff6ea5dd4db6ea1dde831e065d4b36a965c0cf2aa7b0a9ea0265c0cf2aa65c77a59b3caa9e7b5013d46)).1
private def s46 : State := .scan 126362460861 249250794880 113 2
private def z46 : Certificate := (decode 4096 (inflate 100 0x96d32170e8cc5bc32401c377f0968dd6b519c54d2272b9862ebcf59beed27411877407638ecfa52379b4155ec7aec1fba03b1c740d2590c157a1f6ea32496dcd79a343143c0f9506d462a691395db20b2dee80e6218a9eee490bfb03e5c5830062410b8fc08c0c6a46bd60633d2b28d04)).1
private def s47 : State := .scan 8307566631 16237836800 61 2
private def z47 : Certificate := (decode 4096 (inflate 122 0x1e1be6d879ede3dcb6990b19e86085c47bbb9ba660bbfd7ad6f03ea803c3c10cf4e00446a129ccc95556a0de3d0180faeb6be3d7795608b5a0e4e235094c1af505754fdbc7807e9982eff5bcdab2e32d3836cfaa0f00e9eb7df43cf5823e6b0c09dcf460c15ecdd0e9ea21e01fa66f4a9600ca1d1d5630a1d1d6e9e79b06ef1918500ac67463d57b37)).1
private def s48 : State := .power 437240349 811891840 19 2 2
private def z48 : Certificate := (decode 4096 (inflate 109 0xf03607307b060181e552d97d7603885e98c1b6f4d95e9f3b587fc009e7261d1888540628f86420b287e9a05078be76e7cf189f6ac0717030de6d0955a767fb596d32170e8cc5bc34584ab8cf8f5e18ffb9af346a2acfbe1cb2d10f16a31574e0c15fd6670302f3f08ec7e3c56184f06119cbb0c06d58215d9ebb)).1
private def s49 : State := .power 437240349 811891840 23 1 2
private def z49 : Certificate := (decode 4096 (inflate 133 0x173a79e01e5586ebac088ca0c28de0ab91edd40a1a3712b59588eee904e786c301c95560f37c78ac0f5d8c5c603603c235f4ee7b60db8b64255645b33be21e2d46280f0f82b3a7e0fd3305dfebd6b781f5480410b0df5dd32e70db91be0861a7512a201bd9e3913656b3fd9c5c1f0d716e19e3b66e75ee4180fd6db3f035f0f65dfb5dcc3ceb86060d55311f31b3caa636ac79eebb)).1
private def s50 : State := .scan 437240349 811891840 31 3
private def z50 : Certificate := (decode 4096 (inflate 88 0x83661e7a5b1206b1198b07a02af2f9db0398a31697cec83306ce8b777368ab177c31031ca99580fd4aa078f3775bf81c2833d2b8be7618bbc3c7bb42b8be763c5f47aef8622ddcc30f0f6f1cd3dd72d2601819d54cf2a998f0cf1e958f0f52b1e95785)).1
private def s51 : State := .scan 437240349 811891840 19 3
private def z51 : Certificate := (decode 4096 (inflate 170 0x1ee74656a4719cdc8a212d0c596ed23300c21cc301c433a068bc2a3bd29980019f786cf06114920070daa9395880ff5dfaf61c6dec8f5cc67adf0ac537dadd3da660bbede1899c2b1b3a18a3e5dbb09bed77402ef60fd6f87186ce5ff546e452580b76bb220618f0e6aa099e1eac6f6c20fdd01cc6d96a00cff8bcfc75918ff5a251a08cda086dae47ea18ebfda3ce41796e3c18f4e5637aec3756785a4ac6f5d9eeacf173c3d9af7899eeacf780aad2edd5e1eeacf780aad2fec0f43d5b40)).1
private def s52 : State := .scan 73893618981 137210088320 23 3
private def z52 : Certificate := (decode 4096 (inflate 112 0x95802f4ad0be3d79ff9cdff41ca37ea6773d184640c379b2dedd1b9141831922c7aa2129064961eaf6f9d806181bd5c192559e84aede7606e5bbcb2c4b4105571bf6d07d131ac478a73dd1860af6815637d4bc0c7d02a95c5ebb0f405561e581818707b42b5be76a8c28c3672c2f9d8f0305e95b7856065de3c7a96dab69)).1
private def s53 : State := .power 15309 26240 13 2 3
private def z53 : Certificate := (decode 4096 (inflate 159 0xd9f646059625624253e4539318051bdf725d7ff3931fa59d3f0c526413819b566e566bbb9879dd841d9f044ad06a59388d418f055fdb83128a1c406f2a580c28746460cdb6d597177b0bf552cf035f99802272b9862f9db9f3c62711f81420e4bf5d93f20bcb718df4b31e1bc3d07a901a97199f48b4933fdc159375ebd97edb7cdcae20de9b4157e1fd942e85c0af01a976882ac2db9a00301eb2e2b492175992c85590e636b2d443c63edec87ea3f1f4ab)).1
private def s54 : State := .scan 84061719 161113600 31 2
private def z54 : Certificate := (decode 4096 (inflate 91 0x42a3549904e06f055a67e887807d8641381bc15699fa21e01fa660bbfd6f36acb8ac977755a887807e9982ef1ecb8ba9f5dc2a750ec9206b0331e4ae21685717ced70ed43196ee6f6059e79bbae7c0e3c75821ec5ae8c2a65631b1d7b7858b8dbd4555879edef)).1
private def s55 : State := .power 4424301 8055680 19 3 2
private def z55 : Certificate := (decode 4096 (inflate 139 0x608c19af346be9dc0303e105749bed6e860c78b518a00d9e08573bbbaac7e6f9d86e8fb7da158df3b0f95ebb0c5f47aef8015c5ebb0f5b15e3d6c3c5011395cc317ce0f43e0ab12ffb03dbeaf01a97199f48b487a84af13edd5e42e5399fccce151fbe2c29f80faeb6be3c305664b0182aef3e3c7ba322dd0801dba6bcaa07a8eac6f9d830f141830c7873574d1e78a251d5c5f3b0323e661ec09cebb)).1
private def s56 : State := .power 4424301 8055680 19 1 2
private def z56 : Certificate := (decode 4096 (inflate 124 0x3b8d812d8d7d3b9ed830332a1e81c2556a5b32f0c1229cdff8dbddfda8436647e9982eff5eb5bc0faa00fdd05674fe883089863dedbea1bc3c7bab4055637d960730f787ad7c08f0f589cebb3c6c20fdd0180f0f042e03ddcc75e52acbf6941870d042e03ddcc7faeb6bf6fb03c0780f1ebbe050438658037b3c606ada660bbc7aef806ec6eee6f9554ebb)).1
private def s57 : State := .power 4424301 8055680 23 2 2
private def z57 : Certificate := (decode 4096 (inflate 94 0x1e1eb24e786bff03efc0ef0f06183672babd76063c3dd54baf03bcf7475818e0fa2dfab41edd4de62883ca315d5ebbe2bcdaa5727aef90aca3162883cd9d6deebd8f306b078bc986ce5737aec678ebe8f618eb7755a4aae4f9d8ce8f0f2a95c9f3b1e5d8cf3d2de02ab)).1
private def s58 : State := .scan 4424301 8055680 29 3
private def z58 : Certificate := (decode 4096 (inflate 50 0x678679e9707d6db59e29e7baa9c38f55d50f4b4f03bc7a5647aec32efc2b0ddcc7aaa30cebd2e760cebd752e3c09e3dde983ccbd379ecf5)).1
private def s59 : State := .power 1278622989 2328563840 19 1 2
private def z59 : Certificate := (decode 4096 (inflate 125 0x363af0f11185b0e8eae6f9d8070763754acaf5d81ad8af1eb61ee860c78b518a00d9e08573bbbaac3747e0587475737cec033d2d7c08fb62f398c6df5fb6b2da649607055e07f6d5f781ef9b61e7c698f01b516dee6f064f461bc618f608e5ac33ea83c03a7adf609b2dedc3c7ba30f729d02ad2edd5e1eeacf780aad2fb2d35711e1e7bc0582bd4df65cebb)).1
private def s60 : State := .scan 1278622989 2328563840 23 3
private def z60 : Certificate := (decode 4096 (inflate 103 0x7ae271603518bcbe7601a4aae4f9d832edbbc64c17a68599197dc0da156d7db699aa5dec3c53cb3c398eacf030d9cb6be7630275a05af81787bab3de02ab4bb7502863d2b13e7631d91aa5747aec7ae67b518c0306f2b83e767aa0e3ea377318f6de55a1f52ac183795c1f3b1bc7a70e9ba96f55)).1
private def s61 : State := .power 15309 26240 17 2 3
private def z61 : Certificate := (decode 4096 (inflate 120 0xc701833785ae7de0c39dd232ead67fb0192be8154ae2f5dcc28ab787bcf523c31c28c36739504c61833aa979e0bc2b0f0de7b83d767abd2b1cef07f2b1dec7705e4c3672daf9d8c61e5f479462b9bd772283b1baa5657aec3cf1ad9ef0e5a5f3b2bef1add18ac2f5d819e0cf2aa4ddcde3c3d4ac4f5d8c579702a95d1ebb1ebbcccf6a318dd4ab)).1
private def s62 : State := .power 290871 524800 23 2 2
private def z62 : Certificate := (decode 4096 (inflate 101 0x61433d4e0fb5baa966033d89dba8c79b54c9d35e3c5d4ab63ed8f4d1c7af5d4d1e60f5de5561bbaf4c37274d3c7a5627cec3363aa965db6f1e1ef5763b7578f75e96bb1605591dba8cb02a9c2f7a9981bc79752cbc0bcb8154b3d8631edbcad0f9daa25551f50cebc7baa95c1f3b0f1bd57)).1
private def s63 : State := .scan 290871 524800 23 3
private def z63 : Certificate := (decode 4096 (inflate 48 0xff68aaa3ef550aa68ac378f2ea5591f534455345ee6faa1e95c1f3b510f4ab43b757960a030fbc3d77954c1d373500b0f75baf4df53)).1
private def s64 : State := .scan 5526549 9997440 23 3
private def z64 : Certificate := (decode 4096 (inflate 83 0x4d0de5767aef4cd52ef6060c1aa993a6bc79b54bdd8a020c3c3d752adcfe837992b01bafaa979e0752ac6067479e956a76ea65c6c7aba9fd0de7babc3e76b02bc3e7633af1e6d52b23d761eb4a0cf6db6b3ccf67a6f3d9ec7a6f2dd7b53)).1
private def s65 : State := .scan 105004431 189977600 23 3
private def z65 : Certificate := (decode 4096 (inflate 111 0x30183e567aec18336a991f6b7552c0191f2bb3d76787baa9b2f730a1a4aab13b7578f36a992b0d52b030f0f7552bd3e7630a18f4ac4f9d8c7646a95d1ebb0f2a958063d2ebc0e3bd3a71e8fc29d1f6b74f0f5d4ab13ecafabb3db79787d6db78f4bcf03bc7aea5687cec3dbc2c1eead779bcb6de6f3796ebd5eaf57b53)).1
private def s66 : State := .scan 15309 26240 19 4
private def z66 : Certificate := (decode 4096 (inflate 95 0x3ec2c31e9589ebb3c18cf4b43eb6daa587a959ec7878a0cf4ad4f9d8306755325ef53300635eaf4f9d8c61b67e15c7de2a960191f2ef62e0553a3ed6e9ec2a4ddcc30db5d1ebb3db7979e0778f4ac8f5d9e9560f3d379ecf55ebb5daeba2b5dd61f563e99e7b1e98daa95)).1
private def s67 : State := .scan 48638177973 96351705600 157 2
private def z67 : Certificate := (decode 4096 (inflate 108 0xb9f9e313ed580e2f0a88ca0c28781c257a8fae8c2675aeb41f2b1b9660c6f2184ab0473fd401a1b1d9f5e431948744be7a5a6fa612ae1bbde23b8cdcae21fe004f3930e8c4423f2e8436a9e00a642e1d198b7864803bb4532f0955802cb0e8cc5bc32401c7e6f042c1823b3e8b4c3b2608ab06eeac183d4df08)).1
private def s68 : State := .scan 1568973483 3010990800 47 3
private def z68 : Certificate := (decode 4096 (inflate 102 0xc0c61e0dd1f0686b795aea95317183c1e035d8afd90335edc9f8324aab29e3e1ecc3033ea80cffe9e5c560bf7832e1adbc50c008c3d66ea9a099d1e0f1eb851830d3c78ad8279e84c0c06f2fadc63b230f30630607a42b6b703366e7460c77456a2ab0067a560f6aa98f90f07aeaabe151f02)).1
private def s69 : State := .power 107163 186960 11 4 3
private def z69 : Certificate := (decode 4096 (inflate 113 0x1708bbd4b9eadc0183c1bbd2b34e6f8f178f6b30f3ce340f8348c31189f6ac071785446506143aaa12c51fb750fdf55b2f9998894e6172492495556a2774704f3634d2272b9862f9db9f3c600d62841785fde8680e0fc0af01a9719036b20ac4ba8633929ccc2e3f2e40702bc1e952b27d2006648ac18b1410b9eae461dcebb)).1
private def s70 : State := .scan 561426957 1094837760 43 2
private def z70 : Certificate := (decode 4096 (inflate 146 0x1e29e8dc4ae8869cc2e492485c8e3307634d3939e8c534077441c420f35ad0c2171218baa13325596ba27891692675aeb41f2b1b9660e25744358b54e03faec62e0ab5bde2839cdfc6281bbc15679f37c5e25318547e3c560bbb99b5bb000ebef0a8cb8fd4e18512a20173a0c3125952ac678c79b0d9f541e01d3c3d77cdcaca77748e6b3b1ec7932e361b3ea83c07c78ac1878512a20f81158c0c367d52005943a79eb2e)).1
private def s71 : State := .scan 18110547 34213680 37 3
private def z71 : Certificate := (decode 4096 (inflate 132 0x379e958f14641fba03b1c747b02dda8eb1cda8463a10c2b06186dbd0958cebd7781d7878c023cf03dad83c06cfb237ac5042ba0eb0c74187b0544a883e3c5623bb99ae09141a3f0c331eeac3c1e5acac1bab51558de0f331eeab1ef7d66dec118c028d752cf0e5633a78783cb03cd807b6ac78f94e63a0cf1441e518b2bc036bd99605533c6f0f55830f10763754ccf3ae1651f00)).1
private def s72 : State := .scan 3060682443 5784729360 37 3
private def z72 : Certificate := (decode 4096 (inflate 135 0xf31229cdff8dbd6019e436a70cff3d11a84a73345b53af98c08c742006ca76010e9e79c6b58e89fb1879b3adbc70c5ef5018f7561e0f782b0305e9992559819edac59c500d1094d18b00c31b54ac1bf72ac0d1bacb0f4289ac31d0e9ea206007ac57a3fd803884a68c5678d6ea90c31878f6c7b39819e7b6a98db3ba2c610c61e80ac50eb780aac3d3818a3e0059465528ab3ae162e10c)).1
private def s73 : State := .scan 3060682443 5784729360 29 3
private def z73 : Certificate := (decode 4096 (inflate 168 0xb231d1860b2fdb6f9b95f425d046c53c30c3965fb6b2d1ec3376f7ef67761078a47e086da7065de3c9e8c378c33d415619fc13c18c1976baa6cae4f9d86e868348c1830f796cbebb8330f3a33ec9582eee604d67601c315d4eee8c441bd365627cecf7406ba3f023883eb0c383c77a538857f273739045fc90d0c060cf03c4ab1073fd9a1a17229cdfe2bef82375f6b741d44f060066c20ede82ae33e7b6376b3b2b0f4a956d3aee3878f78e3023f1e44d618e87479be5c5747aec3e55)).1
private def s74 : State := .power 107163 186960 13 4 3
private def z74 : Certificate := (decode 4096 (inflate 99 0x3ff0c30f2ad4fb279fcaaec76ea01bc7819d70ac187819eae014f2abdcac1eb6578f15e5918798300c2990b874662de19200eecc790c25d3750c52333f999c2b1b3a18a3e5dbb09d063206fee6bcd1a1bc3e0ab0b6e6bccdeb54c2595e0301e6cac874747abd97410d14e3e9550ebb)).1
private def s75 : State := .scan 30970107 57396720 29 3
private def z75 : Certificate := (decode 4096 (inflate 113 0x78061bcae077730c06181bd5cafb2ea958de1b67806f678c0d5bd2ac57fb3035fed1ef425cf56071d7da3aacafb23c73e4b0162e307b7756305f7db301bcaecf5dd1562e7461e1eeaa57a7cec7bae1651e1bbcda4ac6f5d8cf1d7d1eddd56d7d4eb6f4bef0230f16080b671e8fc2a6eb85806bbcaa9e1badd54ccb03d6a755)).1
private def s76 : State := .power 107163 186960 23 1 3
private def z76 : Certificate := (decode 4096 (inflate 57 0x3600c57a5aec3d4c7c8553471eab1eaf6aa830cbbcf4b4edbd4b2bc3d2dd54b3030c53cf538561aa9818af4b5d87baf4b5d863544aa70e9bbcaa66799ecf4ab)).1
private def s77 : State := .scan 107163 186960 13 4
private def z77 : Certificate := (decode 4096 (inflate 113 0x4f733c1bccc6606183e567aec66306f06280e3ea3787ebcf01fa02c3f41be0cf54f4059ae74186327692e97d76069141a2d2581b427e609d48a8eaf2f9d831462caf032ef0f1ed8f672babd763c318787aef802cddcc0a9a6eb85819b18f4de55d1d667831b0cf0608a42d87477ed75860f2b588aede7633187404db3d1f00)).1
private def s78 : State := .scan 6939554391 13713024000 103 2
private def z78 : Certificate := (decode 4096 (inflate 123 0x70a1d438dd0a799e83f8c0d2485de4190a8a06273be9341ae7298800c029e9b41664b857e3d78f0037d3b9ed836e2496db8a023a187aea8b66f7757de0786046a5b4c85c3a3316f083e01083de5a2120fccce158d9d67277408417c9eee8a4b2bc06a5c667d22d21ea12bc4feca0d23634d2272b00a7a6cac1801a9719d3cdcc00089caed8ac01835df08)).1
private def s79 : State := .scan 17138471427 34258944000 2357 1
private def z79 : Certificate := (decode 4096 (inflate 108 0x64c217189868e31744183001a3df43674000c428072801d6a253e31c1a2d4d0c46c614d004ea2a18a4c1d80060349236069a0c229d79667685069c8024000180022c0094cc0071b00062bda38bc1e2218884b1810b9c00060039444c00180c4e21519a854061fd304f0310a6041d8123304f248f58449f69b4)).1
private def s80 : State := .scan 255798081 503808000 89 2
private def z80 : Certificate := (decode 4096 (inflate 122 0x21dae8ef4a710afe4e6e7208bf928f89569df181e0c062bc06a5c667d22d24ceb5ee84bdaea6fb7d81e03c078f6f678b0dc03c7b60b807960eac21e94f7ba1a0fdd01d8e3b3e60af65d04336586006b7df78b7003af1ee81705507962821701eee9045e0fdd01cc6d96a18bbc0e8c3c6011e78e42f7beac0c6011e79bbaac0c78b8754b07a661ef0f04)).1
private def s81 : State := .scan 255798081 503808000 67 2
private def z81 : Certificate := (decode 4096 (inflate 149 0x3c8700c31170041c614387673370a8e8018c0031c4246600180292188bd0807c494c5c0018910307faa9397cdaff5dc2c19a056b57a26fcdc8a212d0c596ed23300c21cc301c433a068bc2a3bd29980019f786cf06114927fe2f4adb8180c3d816d1f83f77737d7b373a1d06de079e300874f3c25b738c45eb5238ce6e451096862cb0d61b56092732a7ddd5e61d6bad07cac6e5983895d10d3985c92490b605a64e5658d3d8f87)).1
private def s82 : State := .scan 305307387 598272000 61 2
private def z82 : Certificate := (decode 4096 (inflate 139 0x5bf5ac75e5500e80a21e01e1e07d9187cdb09e5c2e0e7b787aeac4af9bfec1bfd6880740d6ee0074787b03981e01d3cf360de212ab0ccfcc286ccfe6670ac6ce862bd97410fd961ba050726b49580758d3305dfebd6b781f5401b01ef0382bfa7e61bd9e21729ccc2e8f6a6de3018f0e2bc500c683181828d754156d9f30b85796001b0e58de952cf4e66a8806f678e44a958f74300231462b1807b04)).1
private def s83 : State := .scan 8251551 15744000 59 3
private def z83 : Certificate := (decode 4096 (inflate 81 0xc618dec1e3dadd88bdea031eeac3c1e5acad06a9958c61e3cde3e4b3f73300707b430c067a560f6ce6601c1ed0ccbe8f28eb0c73ceb866d39651e3d752ac1e663d5a160183d2dd54cc1ba3f0a660f2b18eab0f2a960c67b3d5375c)).1
private def s84 : State := .scan 8251551 15744000 37 3
private def z84 : Certificate := (decode 4096 (inflate 150 0x32e3630c0f4ab4474637b7cdcae20c780c155c97c7a3000c6836a3153489cac1f7c2e83ddd188844a632c8a4966cac8900066d5a9eec5ebb18b826b0d836e2496db8a02e5a296dce3117ad48d8355939748f581f954bfd87ba6532e36003361078a498c28dbc4155a6f6ea6d828f1ed6de1c5e7b79eb2e6cd04c1138900231c72ba9fa8630f76bf03c78baa54c49f8cd8e874f510f01e90ab00d338fc00ac60a651937a12b18d8f87)).1
private def s85 : State := .scan 30951567801 61464576000 229 2
private def z85 : Certificate := (decode 4096 (inflate 106 0x20f958dcb3071200af66f042c99e83199f5ce7730f898307f7904e7870955a23a35aa600279c9874622150910323f0284360febbe5f4a710afe4e6e7208bc377f0955cd0613c8744be7a5a6c98df2e824f69b76bf710628781c156003bb5fb89a0e542a783088ca24b035581a48060cddd590e8faf63d08)).1
private def s86 : State := .scan 36942193827 72989184000 103 2
private def z86 : Certificate := (decode 4096 (inflate 98 0x22ff7904e6a406885da2b068348a6006d7e2556a2e89ef2618fa773db06dc492db71403183d89568ddef11936d65b4c85c3a3316f0d1612ab0ccff33f999c2b1b3ace47e105927bba4719c54d2272b9862ebcf59741381c6deb00df2e2c18019b70c6b1560094186ce5600af65d04)).1
private def s87 : State := .scan 998437671 1920768000 37 3
private def z87 : Certificate := (decode 4096 (inflate 111 0x5de1e0f1edd55709e3d781863a1b6683943d830c303c159b8c1e030f067674fc3061752ad56f788ca23ebd8f1657818893d4b85f5d8c57960787c23a1818baa6caf67ed8783cb03c3e0de952d6dc3d4c3c1e6c63db570c5894186ce99a0c38c36731538675c330c0ce8f078f6b630d631d67852c0c5d8cf2aa78df37)).1
private def s88 : State := .scan 10982814381 21129760000 59 3
private def z88 : Certificate := (decode 4096 (inflate 134 0x1e283c880ec71dc2eeda741df5fb6b2da6030c3df82b22ea188878b518aeac10b4df5d80f3bb083b3e0895a0e94193d1bc3d60c67acdd01bcb2fd81f0c821601eee61833ff39319ea0abecfc2a3549904e06f05570bf6584318303d0156061860780ab0629e952c03113894c658c147c10fd4e8dd67e0de953d27e60604a5ea581baaf2eb06043a271207c78b0606033e1858063d4b787)).1
private def s89 : State := .scan 10982814381 21129760000 31 3
private def z89 : Certificate := (decode 4096 (inflate 122 0x6c36f584c7190f3c1bcf59b9598741318180c7b61865c0067ba6e832d0668156659fb031401dd1ef2c0cc5007745719d07611537c79a94f836d581c75253c610bac8f604588a9851aea56061bcab06bbe6fbb13f78f35b3c18032ea558767ff999c2832ea952ac0b3fd5c43c5a8c5006cf042b9dddcc38680e591492c0d592b00af783055ef6de36b)).1
private def s90 : State := .scan 2408702751 4801920000 659 2
private def z90 : Certificate := (decode 4096 (inflate 121 0x189cefa4d06b9ca620039a18c028dc8425817691980610e6180e219d0345c0dc384ab0012f40302466094ce284c09300cf50955dd100c0919825338a13024c033d42560600180ee8838841e6b5a19b56f8806001a7c603030e513467c3208588dca20c609e8c1eb2e3050ae2860031e54ab004a620030f4abe111ec98284c1bbab251d5301be6f04)).1
private def s91 : State := .scan 2408702751 4801920000 613 2
private def z91 : Certificate := (decode 4096 (inflate 118 0x24d11855b4c1f783dc5071b18534019a0f2ab12ae38f4669c9cf4629a03ba20e21079ad68610b890c6f18957ac7a334e4e7a314d01dd1071083cd6b43085c486378c4aacd87f6ea00070d8cd24311b034f8c06061ca268c0dab7b12ab00596ed23300c21cc301c433a068be29eb2e8418f96189cefa4d06b9ca620039a5fc6f2a84b1dab1e)).1
private def s92 : State := .scan 2408702751 4801920000 509 2
private def z92 : Certificate := (decode 4096 (inflate 119 0x1803120d24cfa41e81da9627f6ea00c13ddf4b39db99dbd65d043bb3e8200185c5071b18534019af080e8f095e99e7e1883dc5071b18534019af080ed90956a67a203007de0f7141c6c614d0066a6830dfc255c69e8c2f2b74403022984304f77d2ce70057b378417d274f9c4fa5b2f40302466094ce284c09300f234dae6a8e04fe9a0c3f7c)).1
private def s93 : State := .scan 2915798067 5762304000 109 2
private def z93 : Certificate := (decode 4096 (inflate 136 0x8341f2b1b9660e2574434e617249242e471983b1a69c93180dab2e93a18febb1e4d229dcf6c1b7124b6dc5017260d5754561dd04c0de55b36cc8f3c0f0c6de3db01e14c85c3a3316f0c928d082cb3ddcc15eb82c0f0066df372b887f83d0184b1aea0cb801d78f7401837b23d74740153841972d3093187745630062f4cc3db05c76f0c4ce1419754d9875adeb00cf366058d8d6b2c69e6f04)).1
private def s94 : State := .scan 3676441041 7202880000 59 2
private def z94 : Certificate := (decode 4096 (inflate 119 0x4d1813b987c4c12992c0e0aae61d99787863fd6880740d6ee130c5f3802bd8415ca7419d43b35e68d7d2146f97410ed961ba1d7878c023cf03dad83c06cfb237807ac82ad83fb61e5c00ebc3c6011e781ed6c1f4782ab9dedd400c37965890c6ef056b599028c18443c46782b2acc87418327a308c8186f2a56378f0cf00decf7d933a01eb04)).1
private def s95 : State := .scan 3929988699 7683072000 59 2
private def z95 : Certificate := (decode 4096 (inflate 128 0x7c2fedb7cdcae21fea2c255ea7e631feb4403a06b77003a0f17ce0f4255e277b9bc3d80faeb6bf6fb03c079468216dbebb0652641fdcd51e0ae6b32306110f1181828d754156d9f19b02c8de079e1e37b0f3cdab042b95dddf2a21e01fa660bbfd6f5822168352c9c464c6f971ba9cc09dcf460c15ecdd310a8d00ed8acbcb06eedea880f0e608d754cc7867965df2e)).1
private def s96 : State := .scan 4690631673 9123648000 43 2
private def z96 : Certificate := (decode 4096 (inflate 103 0xc2333e91692675aeb41f2b1b8547f545a37bb98e81addc00e8fc5f3b73e78c0187b028416c5fdec0d5b4cc177dbcf1da0f3c0f390b50467ef17030e77b118af65c76a70f2c0f360591bc0f3db565c997dadd1e3cd9d6ec007953a27e639cd4b7eab9141a2d2587aac60674783faa587b18dab1e)).1
private def s97 : State := .scan 126773829 240096000 43 3
private def z97 : Certificate := (decode 4096 (inflate 121 0xf03018f4e5643bba3a181bd5c183d2cf0558f1701bcf14e6f032fa3dbc2b1e28f3d2b0f7a143567e17230af608713f3b6b76001d7de151971fa9c78a20f21d131bc85c1667787b0544b1305f6b747e059fd530af23e5940f9478f52b0f6046147801bcad6f9d8797d1edddbaf737818f6c7552b1efba31c66a81e8fc00b2bcaa6150cf6f798d8f67)).1
private def s98 : State := .scan 126773829 240096000 31 3
private def z98 : Certificate := (decode 4096 (inflate 113 0x18163af031229cdff8dbd6019e436a70d99c710f16a3140787c159d3f894c6597e18d5608d5ac31d031c8a5713d056ce3d0d068a42e4d11855b4c1f783dc5071b18534019af0e5220188dc3be1fc98cb27972a5c52480ccbfe978479fbc9fa552ef60f06f1e060306f2bb9ddd1d0301a805763bbabd2567c78ac674faac7b40)).1
private def s99 : State := .scan 21424777101 40594592000 37 3
private def z99 : Certificate := (decode 4096 (inflate 117 0x336f44a170edfab06ef788c1b6b2da642c67d9821bb2deba964e232637cb8dd4e3044e25318547e6e5633bba47359d87a42f89fdb62631c31929c6087186ce560cf7d5960acfc2e4615ec10e34e3c3c519e40c648ac8777467c96c55a0ebb2292aa95818d7ac35ec7c3165c6c741c2d87475bf6e2dd080180628f2a960df6c63a1d7bef)).1
private def s100 : State := .scan 21424777101 40594592000 29 3
private def z100 : Certificate := (decode 4096 (inflate 136 0x31e1e2bd4018ff3338547e5c5967bb9872483dff8dbd61f66087acb002e5c0af01a916b821701eee8c4e22531963051f2e2b0c278308c81ac456000c2336c5600db75c8222fbcb37757c798a9a44e56014f5a8b2fd6db03c5a8c54d227c3b52067f10f16a3140787c157b9f00446a129ccc95556a0dd768710f119e0aad17eca633bd88de6cab01ccc01ef2c4603caa59b565c5727aec3e55)).1
private def s101 : State := .scan 4119024231 8055680000 61 2
private def z101 : Certificate := (decode 4096 (inflate 108 0x1e6c38dbd91eba3a0784ab14fccb0f3dbc7b603c07960b7c3a33160f4db9427e630e21e2d46280f0f82b3accbca4c83fb9aa3c15cd3f07e9982eff5eb5bc0faa51e0ab1cf836b6f0e2f3f1c7973c155a2fd4cc677b11bcd956300650c0c19c83327601dd19b715c2b5440787418303d5718a781e552b1edab37)).1
private def s102 : State := .power 216790749 402784000 19 2 2
private def z102 : Certificate := (decode 4096 (inflate 102 0x37b3c0c1863d34e5800639c0de1eb60feca372b066c46f2a8c4c6151f81160c124a021d5b78e517cec7878a0501529200eed7ee270a1d438dd0a799ef4e256e0fe633c3165fb6df372b8831e6d6a04cffc5a8c54d2272b07df0ac43ac31d0e9e064f461bc61fa55706a4c8358c307eec5ebb)).1
private def s103 : State := .power 216790749 402784000 23 1 2
private def z103 : Certificate := (decode 4096 (inflate 163 0x5d8f38d54df14f8760eb2c1efba27e309ad15806f2b71cc158e4dce4117f2434310d888018c008743a7585d5165cf589d43b35e68d7d2146146baa6d056e5d7050e30d9cc54e6359186cfb20307b1e3a538f030a999862e7aa98f425607aefb41e781e35b3ace4ee61f13060c6031754da12fdba9eead6fbef16e0075e3dd02e787f29dfb20c64e235094fa556cbc60f0318e7818227c35590f18f14f3c6f60f1ebbe045603bb98e867854ccc3173aa9606f37cddeebb)).1
private def s104 : State := .power 216790749 402784000 29 1 2
private def z104 : Certificate := (decode 4096 (inflate 133 0xf0c1bcb08f77452514303067beae27ea4192292d5defb2065ad7818bf6d65b4c858cdab7c7853f05443c64cc29e95392cce18e656d8ac07ea4f756a33eddd198b01a8c66ac63afb475797ced170c5a4b2875bade06de33a7adf7de2dc00ebc7ba05cf0f82aef3e3c8744c63ba2ffa8675fed7e38e74a73c0613ad02aceedd4dd59e2e74f43ddaf730a3cf144ea9595ebb18b8fdcab)).1
private def s105 : State := .scan 216790749 402784000 31 3
private def z105 : Certificate := (decode 4096 (inflate 109 0x171b0fb91f801ea832b03500ac2f5d87a02ac3de3b675be1aac878f465f7036855b5dba8141c1ed0ac2f9d8c76855878318389588b9ea1ba79e37b078f60481ac302743147c3156ee63af2a81e80aacaedd461eeacf3c39ca83cda2ac5c6dea01606eb31ec310114a2b3caa663c57d555f5533cf745679edb75c)).1
private def s106 : State := .scan 62652526461 116428192000 19 3
private def z106 : Certificate := (decode 4096 (inflate 134 0x3008031c2e8eac73d74c19a0f40d789fdb033ff39318051b7882b9a7e0c9e8c378c31ec11cb41d28327a3787ac18287552b5d5365727ced542c762c90db9702bc06a3410df4e78b8233e4b62ad075d6180cf4ac3db563c7d7730d8eaa8d78b518aba7060afe9f8c2313386f1ce94e78a322dd0801dab1f287ac5d70a9d43b2481ac37a5710b42b8be76c154cad402b032c07a563d4ad46)).1
private def s107 : State := .scan 327811617 629760000 31 2
private def z107 : Certificate := (decode 4096 (inflate 97 0x170a329565fb4a0c386821a32c1e781ef9b61e7b78f6c0780f2c162821c32c074f5befbc5b801d796080c156b9f033d98fd4663cdecfb5ba3edec3a3ab9be7678d6cf2e787aecfadbc75f47b775637cec3d461eeada055a5dba8c3dd59e787393ed6e8f3c5128eae2f9db4dd9)).1
private def s108 : State := .power 14252679 26240000 23 2 2
private def z108 : Certificate := (decode 4096 (inflate 160 0x33af0c129a015947d3ad8c2750ec91fa826388306ce595f3b0307bb62ac5e763c18e0d23d7477a538857f2737363cda12ab7abf5b6c6836a3153489cae61a7be15947d373a183183e1ab01fa93dd58783de0abdbe7685d7b40ab1bb757ae3cc3de02ab1bfb01e6f3d6fd97a9b1c1b7124b6dc50172d14b460cf2aea9487f5d8dd7878c023cf03dad83c06cfb23781e3d816ed47d373a1830c1aa963d433cc6010e9e81affb6633c5107b7766e30781b6ce192ebb)).1
private def s109 : State := .power 14252679 26240000 29 1 2
private def z109 : Certificate := (decode 4096 (inflate 112 0xf3c22618b4959debb880cdab695e44fc997604fe883c7bc055677f60f032ea59b1d54b3b42dd1922830632458f5065de1ec170d813fa20f1e7873774dce831e958f0f52b1e1ea563db6eb8561844c31692b3bd761e3dd5a8c6ee9d6cf2e787b75ee6f3c51078f787acfb707a99599ebb198cd9e6f33ab1eeab1ebb5d557)).1
private def s110 : State := .scan 14252679 26240000 23 3
private def z110 : Certificate := (decode 4096 (inflate 86 0x4fc3c67a5b1afa773db060618775082b02df6b74f3c0780f1edef372b887f8013c635ae107fcb716e0075e3dd02e0aa69982e3e69e289e982ab58f8f752c5e0306f500c6cf1eaf6aa5879b3cde6fa99580c19752cbc0994f3dd6eb75bd5c3d69)).1
private def s111 : State := .scan 270800901 499872000 29 3
private def z111 : Certificate := (decode 4096 (inflate 95 0xe750e89c483d215623fd906d7ab6f0b74346eb2c08fc78f94eb230d9f64cbb227ef38c49554d9c7a3f0a583d31d57476f5b62631c31929d98c021d3d44b115c0eeeab0323e5633a3f0a5831b55375c2b6cd063d2b51559641e1e9563dbc2b0f2e759b58f6d54f500acf5)).1
private def s112 : State := .scan 5145217119 9498880000 23 3
private def z112 : Certificate := (decode 4096 (inflate 151 0x7afa3c31c1a7711d09598eee8c46f5eade0ab97ad970a33db06dc492db71405cb452db9c601f37d52a0febb3c6d65b4c85c3a33169a0c18d1f2ac20db96e29823133cbbc2ccef0f60a887bd09c29d1094d18ddd347e059f475737cec3c1eaf5d67b6df64ac5e761ed87069d9850f215723fd83c0c6bd583db496f0712e1ab11fa978dec1fc8c315c0eeeab0323e563c3ceb88756bb5d5573c3cfe4abc295878f033aa99e59bc2c5df00)).1
private def s113 : State := .power 750141 1312000 19 2 3
private def z113 : Certificate := (decode 4096 (inflate 146 0x3c0d772f5b2ef965783d035b27fd83d70a33c81837c7983589d48a4b015df6c60f67bc0d58bd6c1e5d4de9141a2d2581b427f443c6bd59402b1ec3c7b6f5e95b7863bac7aefe2f26a4c303c855a8fd941831532df64ba7b598f0c171405cb452db9c622e00f7c20e05f77336f6781ed6c1e0367d91bc0ff5862f2181ec20cb96e298fa05550d63035f0f1ef7eb8b7062883c7bc055677f43c0de667bade06ac5eb61f4ab)).1
private def s114 : State := .scan 17253243 31488000 29 3
private def z114 : Certificate := (decode 4096 (inflate 63 0x1bc30c3c2b8fbc567baf1e2ea55b1fd8555e1853cab13b7578f1752b13e76b0614f1417b1bea6630c30f0ae37737b00aa5787cec675e3dd54b4edbdd6eaa59b6db0f75531fcaf5)).1
private def s115 : State := .scan 750141 1312000 23 4
private def z115 : Certificate := (decode 4096 (inflate 58 0x61e7ba18f4ac4f9d81aed752b5cead752b0f7187a95c9ebb031edab555edecaa64a099d5aea56b9d587a5baa962ef1e1e5d4ab53ed87b53335c0ab5547aac3c55)).1
private def s116 : State := .scan 750141 1312000 13 4
private def z116 : Certificate := (decode 4096 (inflate 272 0x19f07ad95e3c180cf0c1bc78074f42de6f45faec028d75306eb1718d54b2cf7764e3b1f8020c33c182ab49edd46bf954c36ea6d8cf3601e060786781bd6197030d9e0f00af00c3173a0c1e0d70a02e7281ec08c6afa0863274398fed5e55e8d8e98000c1be085d15d3e151de94cc012580c1572979f994ff8955963a27831835c281bbab05fe878510f27f87b927ef08c9e0de1e838c18c1b6f4d963e0478cdfa5579bb9a6fd2a987a8f87f9983ee7464367bbe9673b733b005ce4711d1c630910e14b2794c83634011d01cc00c06a441a78601845e5733004e8015a97a0019ed9a86062eac4fe95ab9e8832675aeb41e232892c860ab247e3079f6dbe6e5710ff001828787c255ce7e61e07b5b0780d9f646f4920d790c4a0c28780c25629f6ebbef0baf01fc4ef17e954b2df47b58fa55)).1
private def s117 : State := .scan 48576880737 96025450560 103 2
private def z117 : Certificate := (decode 4096 (inflate 103 0xc2220063000606f9b959bb4f78a18012b887f8013ce4c3a3110a848a0d3b01db312e01fecb48c69a44e5730c5f3b73e78c58a10c2a7e2a691395cc317cedc863410955ae67f9101d8e3b3ebc862506143c0612e6baf8e60180352e33388fc127a30a642e1cde82b02c71d1ec78c10d60d54df08)).1
private def s118 : State := .scan 1790586567 3527915520 99 2
private def z118 : Certificate := (decode 4096 (inflate 112 0x1f9a35f4ee7b60d4584aac8b6646581e03c078f6f678b0eb621fe003050f0f84ab9cf8f5e41b6b2da642e1d198b07a6d055c27fd00303af0f180479e07b5b0780d9f646f07a43055d07f6d5094e67f3108c58a085e07f50f6c171faf5ade07d501f2e41f16e0075e58242ac0cb8d8ff579f64b1066f55c600ca999a8104)).1
private def s119 : State := .scan 1790586567 3527915520 73 2
private def z119 : Certificate := (decode 4096 (inflate 112 0xf4398603886740d1785477a53300033ef0d9e0c22924ffc5e95b7034f8019c91cbd0111a54980063835e58122000031a6001cd1eb37846d0b4b3a79e2ffe4868621b1100318010e874ea7d1485c9a230ab6983ef07b8a0e3630a6fa60b325f8bdef13871830637952ad69d1301839db9f3c600c3d81410b607ac03cfb0c)).1
private def s120 : State := .scan 2137151709 4189399680 61 2
private def z120 : Certificate := (decode 4096 (inflate 121 0xf1479e28803e94e215fc9cdce4117f24343018c96a8ac81a79e1bc7b603c07960b7eb58ebcaa78648038fc32106fcb03361c6dec8f5d1d03c2558a7c63c6b61ed6d7edf60780f01fc84f40e0aad03d75872cbf6d581a0b51ef180086dcb80c3a3c158d6643a0c193d186f1867a82b30cebc787179f8e3db565c9e785201863ec99800cf2cbbcab04)).1
private def s121 : State := .scan 57760857 110247360 47 3
private def z121 : Certificate := (decode 4096 (inflate 90 0xc6c75e06d9f3bff87a0afcb338c783cacfc1bd2a5adb819b370a32240f8f165cf21661e0628fb0cef2459f5018f7568df0d58f1478f5d4ab033da8c6600af4b2ea56559e2e74f405618e7bd5c6e8fc2a0c7a6780aac3c1b63d5536c7f29e9560c379bcb3ba)).1
private def s122 : State := .scan 6989063697 13450177920 31 3
private def z122 : Certificate := (decode 4096 (inflate 118 0x1e2bcc1450300d70af01e036ac10b88f77450060d70a3061248330774675faee0cc089f1b7ac033c15bd750018ff33385065d5055aa7dba80bff1b7ac0a9eeda7418a66e5b4c92c8560c00c4cf2ec098d155600bd425736ea887adf2b064f461bc619ea0ab0cfcc677b11bcd958cfd946c606f2b58a7bab9d8057b374346ed680679557b37)).1
private def s123 : State := .scan 20410586469 40350533760 109 2
private def z123 : Certificate := (decode 4096 (inflate 116 0x86f0a1d438dd0a799e83f8c0d2485de4190a8a06273be934966d325692ecce00648b4933ad75a0f958dcb30712ba21b2f89640ff53a40352e333e91692675aeb47e05083c2fd76038b79a35f4ee7b60c0cc9421794f0046a5b4c85c3a3316f083e01082d33ddd6595f9a35f4855a7761801d8e3a0692cd95800a642c67a12b52d9f08)).1
private def s124 : State := .scan 27509920893 53800711680 47 2
private def z124 : Certificate := (decode 4096 (inflate 120 0x1e5c5071b18534019af080e4aaa84ac1cf3fd6e4407638ecfaf218941850f0184ac53edd5e0639ec6836a3153430eea085701d061b1d0c0c720b3cf980192b00a3782ab4dd7479708bc1e2926b4c111b4137f2101805e52987e95592ebac39dd224b0357b3fd128a181833df6600e761e87b3277d537f21078741860c3785633c32e1752ac7b04)).1
private def s125 : State := .scan 887416803 1681272240 43 3
private def z125 : Certificate := (decode 4096 (inflate 99 0x5ce83964a680560c47cc2edc830e77ff03065d5365592f1ebcb000ebef03c4524b05614fde1228345a4b03683f5b78ed9d6def862b21ddcde065f4794641e9cac60a9a3f0a833de5d6018884a68c6ee9a018d255530c7bba31cb675a0559ddba9bf95c0aa5606bac62bddd18d8f67)).1
private def s126 : State := .scan 887416803 1681272240 31 3
private def z126 : Certificate := (decode 4096 (inflate 134 0xc7eb3041fba0301b5608e8a7c3ae5c0af01a8d047ed046110f16a00da082afb3f07187240d464f415b3cc7b93d761e3dc69870ac6ceb393b987c4c183180de6d0956b5f1e86b6e6bcd1afa428df2e821651eee63a06391aa4c800c3d823e6b0cfaa0f00e9eb7bc57b2e5cbed6e830cb8d86cfaa0f03d215b5ba933b30a1e42ab11e327352dfab3e43c1e3df74806037aae31efaac7b40)).1
private def s127 : State := .scan 149973439707 284263630480 31 3
private def z127 : Certificate := (decode 4096 (inflate 97 0x16f63a32a8033d8adef3d3795cceee6f4856ddb19b78f1be619e9560baec4f40ec9fc1c60c68fc00b09f5dd2431ef3a538c10eb4960cf2a58480f4bccfe13576c5e5ba1718e8430b9ea8b862d26094d00c15347e5d6018884a68c6ea08c2743787c800d4030a7bdcb030bbcb7d9)).1
private def s128 : State := .power 1517535243 2820494960 19 1 2
private def z128 : Certificate := (decode 4096 (inflate 151 0x1d187b6a9c9f6b747e09872caf01a971903516d4a99fc2e5399fccce151f81410b08f77462211298cb2280c7ac110c0cffe9e6e5830baa6cab4bea6c35e0352e333e91692675a905b212bf4fb757860cd79a35f4ee68dbd0955aa67ef088c9bde6fa7302221892c3ded3f1e5c22f07eed1e0ab5cf835de3c03a7adf2203065d5365967cf13386c961eab59e322f120f4055630a1d193031f2d4402ef8618db28c7851566d59715c9ebb)).1
private def s129 : State := .scan 1517535243 2820494960 29 3
private def z129 : Certificate := (decode 4096 (inflate 154 0x3d637aa959e060b2fdb6f26b1410f596884ee7a3060af66e6aa73dd0c18948324b0f57b7cec7b9d48a8eb3edbc1ed6b2db7adf7d9cdff8c18c9410c1960f6010e9ea21e03d2156a3f52f147e059e3d8636ddcc385d786f0f7ae30796c580c1bd45560630712e1aad878f463c5070bb42adaeddaa961e29e78dec1e3d77c08ac0777662450bf7357998ebed1d5657d906245455585fd81e7bc0586d9b395878f14f495563c3d2ac7aea558f5df00)).1
private def s130 : State := .power 5250987 9187280 17 2 3
private def z130 : Certificate := (decode 4096 (inflate 170 0x36de061ee53462b33d776137c1860c692ab41fb6060f4b39055bbced6f1babd1fb2884a68c6ea0fca1eb085b0e8aae07ecbb9475697ced24a018f0e80f92af0a86a3158cee74f06e314758781ce8c0c6d65b4c85c3bdd6a64d99c6c74341ea4c303c855a8fdb46e1def37c7906ee63a05078be76e7cf189f6ac0717854468b895cb7f5380fabc5c165fb03e19042bbdddcc3ceec20ecf9715cafd43c41f44c6b11e29cc63dd58783cb03de42b8b70f20f7a5631878f52b035dbdf5f731d4ab)).1
private def s131 : State := .scan 2294681319 4409894400 29 2
private def z131 : Certificate := (decode 4096 (inflate 120 0x3a1a91467953c313385636759c9dcc3e263d0c21654f31b1feb4403a06b77003a3c3d81cc0f01e55841a72c7885ca7330b3d415741f6ea018d06d462a69139583ef85d07bbaad6fbef16e0075e3dd02e787f29dfec1e0c22618f7b6ddcc61e5f479462b9bd761bab3c5cf0f66d76440c31e1cd5d377878f6c7dd2addcc6c0b3cf3775cf6ee102)).1
private def s132 : State := .scan 99768753 183745600 29 3
private def z132 : Certificate := (decode 4096 (inflate 82 0x78f5378324525abbdfd9c84f2afaabc9141831923853a883c79e1df6eeab3cd9e554f6153d465e45ba1005dbbaacf173a7a02ab3bb7579540f51d77db79b3cceac7baac7aeaab8f51e3d77954ac3c79b6db75c478f5de6756de18f55)).1
private def s133 : State := .scan 1895606307 3500353680 23 3
private def z133 : Certificate := (decode 4096 (inflate 106 0x2ef3c0c1bc1819e1cae5e7666241f999c2b1b3ace4ec0f0184aad333fa25f6c3541ebbe3ca1a0de4c3672daf9d8c740a0cf4ab18af70c657730e527ba2ab5c2868dd6583df744fe89702aacfbc3db496d8cf1bd83f90bdc82d2dc3cb00f2806175e81580c1bd54b0f3631e5d4b7abf687a563d33e0155)).1
private def s134 : State := .scan 36016519833 66515907200 23 3
private def z134 : Certificate := (decode 4096 (inflate 83 0x5de781837a0e6fb62ad5e763db6e33c6dec8f5d1d03cab94e7e6662750e89f0d5643c7a3e16c3a3adfb77037e5d96dd43a0c1830a9acddcc36b51978639c8c18d1f81287a6e74f57e809e3d5a16030f92af0a561e3cdb6d9bc2c5df00)).1
private def s135 : State := .power 5250987 9187280 19 1 3
private def z135 : Certificate := (decode 4096 (inflate 133 0x31e73c19223d2ac875d1831b0a5677aec0c0692ab5df022c9ed601860d5543418881a808756baaaf287b502a6560fb597e5833af0306f1e51d562f3b1e20f692e3bddcde86c67153489cac029e87c155ec7e6661870797ee8ac07ef06ef3692b1bd761e0f6fd97a978702bc06a5c667d22061be5dbb71f4dcebdadd9186cf811829d079d0de1eedc60f07a9bec964f6b07e961f4ab)).1
private def s136 : State := .power 5250987 9187280 23 1 3
private def z136 : Certificate := (decode 4096 (inflate 98 0x60cf2aa4ddcc36db54b0f5aaa00ceab53b7500de56ba9586f1e3d4b3d80db6daa587aa796eaa5818f4cd52ef6032ef2b3d4ac67598795aea560799e5618af1e6d52f761ea6f0cb8ef4b2edb78f14071bb98eaa6f0dd3c7a55b1dba99778f5d4ad0f9d87aea563d9ec7a63aacf4ab)).1
private def s137 : State := .scan 5250987 9187280 13 4
private def z137 : Certificate := (decode 4096 (inflate 130 0x39083061ed8e86d9a0c063d9ba2ddcd7a021d7637463c0c2e3f903078f07806e41c519e8608764ff78783c7ba7c7f015594f99cd3c0c3edb7cdcae21fe01d72105e67bb98ee2ba98e0fc0af01a97199c47ef85a47bb982bc3dc83fb9af36fe0ac0bad258f01558ef180698f54be5f5d8c1e143a3acec83c03a7a163790acd803daac10aecf5d87daa560f3b1aee63f1f0f300)).1
private def s138 : State := .scan 36756909 64314240 13 4
private def z138 : Certificate := (decode 4096 (inflate 138 0xc3363fd56f01560f5b2bcb85879f2cbf6d65a0ce1c15c1753c7c2e5c061d1e0ac69fd67e17230a7a0ab4cfc1c61c9a02f608d3777cb008f3c0c53d1bacb0720ab31e3d7819704d68eadc82aedf2b00af4b377598787b90560f5b2867bab1bc781ba0e3712a31aa9d12065ad3719bed8431922c7aade606349554ac2f9d8c7685587a8c66c023cb6d52ca0c30de3c501c6ee63aa99ae36ad551f00)).1
private def s139 : State := .scan 2830281993 5402435520 37 3
private def z139 : Certificate := (decode 4096 (inflate 114 0x75f184eb393b987c4c183fbc8273520301833c1c4aac41d10644c07638ecfaf218ca43863ba8417d9eeecc0c2e5c0af01a97bf82ad03fa91e032560cff87a6cb08d01d6eaab505f52f00c0c502bd7cd065f553553b4e6781ab18e801baac475d9151560c36aa3e8eb30c0cf1cf780ac5d8c61eba9606fb496066c61e96dab92)).1
private def s140 : State := .scan 43483423347 82387141680 31 3
private def z140 : Certificate := (decode 4096 (inflate 115 0x3ec32630a35d5574ccfd81e2303051bdf5701def3d86dc8c29e952ac375da1c43c46782ab45fb2c218c1801dd18e0d4567c10bbd80cbbe1765890de42ae63f318113894c658de9b3727ec08c4ce1bc758d063a06e8400cf2155f22391aa4c827037b502ebac09d43a27c35590def7f0c5a6e3e51ee42471d0c5010cf787ab0316b)).1
private def s141 : State := .power 257298363 450202960 17 2 3
private def z141 : Certificate := (decode 4096 (inflate 103 0x7afa015e9817ebb01c9ad25b27bba5349904e066d58f179bebb01e77610767c112b41d28327a3787ac2295c5ecb8accf5d83cf4c1e633c31bcb2c4862eae501f1e83c5c6267975703f6c0c92ac5df377baec3cf031c2e31d0861580eeecc4881863c39aab114a2ac6eff279b3caa9e5533e8eab)).1
private def s142 : State := .power 257298363 450202960 19 1 3
private def z142 : Certificate := (decode 4096 (inflate 126 0x1e03741835df0032bbb4af7abd1560cfc883e185a67bbaac314679031922b21fbc0606bbe04593dac5ceb173af5db78bd2b01ae75532f5230e030e3f022da3ddd56ace56d8ac07ec8196b32bb98ebca530c7b0c2e83fbd99fee680168b52ef98cf8318fa1003b74d79540f51d58df3b00e0ec6ea9595ebb0c5f7910f72f318f03561eeacf7ab878f6debd2b28aab)).1
private def s143 : State := .scan 257298363 450202960 11 4
private def z143 : Certificate := (decode 4096 (inflate 109 0x1540f061874759630f0f75e73e1511ca180c2bd82254febbb09e227c6dec8f5d1de94e07b0c842f29f120052acbf6db8624b2182ae83fb285d0b815e0f4d9616dcd6b247190370d861e90c15813f1fc05c6dd5eb9d0d333c180783037cdcb49f5d87cfcaa586307e3790359ea561e19d5aea561edbccf2db54b75c)).1
private def s144 : State := .scan 34220682279 63028480000 23 3
private def z144 : Certificate := (decode 4096 (inflate 98 0xe9e781850c1863aa9580fd9032d6657731d072caf01a97199f48b487a84af13edd5e0c37965acc9603055de7c78f746b8d9e18d02ac6fa918bbf8b685717cec3cb595a90f52faf9d90d679553d0160af4fcfb5ba3c786061d1d5cdf3b0f1e6db6cde1580c1bd54b1447b500c75c)).1
private def s145 : State := .scan 1801088541 3151424000 17 4
private def z145 : Certificate := (decode 4096 (inflate 116 0xaf5c0c7aa96fb1b35e43a327a55a0ebac33de84be7b58bbc067b31bdcc2860648a8eed7bc447b0c300c18d25553027e6031c418f0f6ad7461532b754b00c0cba966d52c7bcccf0cc0c2bdaf5a5ba0e6fcbb2dba80634955a0fdb41b5eadbc2c060cfa995a80676b00c3cb7552c030c3c2b8fbc5619b79ea68e9ba966d9759e95785)).1
private def s146 : State := .scan 1801088541 3151424000 11 4
private def z146 : Certificate := (decode 4096 (inflate 147 0xebe37436cd0728acc9602deba863260383f01871f9b95c87418c81bfac6b59600c19bc300ceaa618f605bb03bbbe56f8980ec6de90aadf33fbfd2acbf607c3208a0a7c3a239dd8061eb2e8e3007b55821617cecb00f0310a30d9d0da72c1ee8ec030ba9bcabd62b87adb6f1e061193dd70b0be76b9d061e18bbe18d377300de3c0c3c50ed89f98f2eb063a0c06187a96bd41892b3e18588330db7874187a06ab079d8ced5)).1
private def s147 : State := .power 2187 3280 7 4 4
private def z147 : Certificate := (decode 4096 (inflate 179 0xf1efe5a89e2dec33c3da8c560f03066dbae180c2bdbc5e95800633d4d1586aa7af568679edaa687f9607ed6aa07a3e5532f519e7f2b5500d1b7bc05736e3c305787837878316b33504c2e3619e0f60cb5a1d0cf00db5d2eee618f61880af54d8b41d39653ebb065190d2403500b09f5de1506d67acdccbde2fb58bcecaf9e0f2f37d2a95a4ff463a1c615e4483d2155b0f19807a9829c1860af0f0630f41c60c146ba960c67acdcae2f5d8ce330afe4e6e7208bf903061754255e93b337d54b1f03bc3f0f5c3dcdeab)).1
private def s148 : State := .power 2187 3280 7 1 4
private def z148 : Certificate := (decode 4096 (inflate 251 0x30fecf1ebb43ef54baeede374787bc6014f462210d67c08bab7a0d360fa2968c19e55821c4beee96b85ff0c823429e077e9552ebb19b1d30c743a7dbeeaab84f18f75e1e3574b8ccfa45a4a3c157a5f6ec7181fdcd79a35f4851be5d042ca3ddcc39641fba0398d160ab0b6e6800de952ae612caf07a42ab830c53d2a82b42cc9b7ebeddcca7fc018ebb17bd4d8ff198d1fe5647bcf02c74341a463067954ac647faee0c30634d3926301b565c57343fd76000c302713e9e6ba26038b8c2a7083803e820c1860e2574434e617249242e471983b1a68c6a36a9ea7f5dc1a47140c4e215fc9cdce4117f2434310d888018c008743a74063d4c95a139f985fd095a87dba997dbe9897535be526fa6ebdcc2fd2b2ed76f30fa6dd4ab)).1
private def s149 : State := .power 312741 551040 19 1 2
private def z149 : Certificate := (decode 4096 (inflate 76 0x1b3cfebd6db550c7b6b03d7637558f06eac0f9d8f2ea60f31aede76ba9860d7581f527a58781ceab03fb0be7b59b54ce9e3d2c3c09e3db54c1580f2a99e7f5eb653cfbf617cf6b17795dbced71b79566f3b0f5d4ab)).1
private def s150 : State := .scan 312741 551040 17 3
private def z150 : Certificate := (decode 4096 (inflate 86 0xf0c383e96d65703f7b0a9b6346eb2c00c19e54ac27b7532ef0f60a896260d631cf52b33d763177954ac6fc154b266f8f1584eeec70f2c0f3601e7beb1b718f035f0f1efb25603bbb30f75536719ad6a9599ebb181bdeebb198deaa5637a79ec55)).1
private def s151 : State := .scan 52853229 93676800 19 3
private def z151 : Certificate := (decode 4096 (inflate 62 0x63d2b1e1bc79752bc3e7606bb5d4ab1e0c2a674e9af1e2ea55b1fd87b6b5013c7879b54ae4f5d8c5de552c1bc36d747aeea25747aeea25747aec32efc2b0ddcc75ed54ce95)).1
private def s152 : State := .scan 687091977 1217837760 17 3
private def z152 : Certificate := (decode 4096 (inflate 78 0xde3c0c0dd581f3b500b2bc78443c46060a35d5055b67e0f3ad02acefe8b01e9607d6dd70cc061babc3e760f5e962ec378f1ea5747aec0cf6a0218f1af5d7811e5533af5de5e1f3b5de3d2f760cebc7a95c1ebb0f5013c55)).1
private def s153 : State := .power 24057 39360 13 2 3
private def z153 : Certificate := (decode 4096 (inflate 87 0x1aa2183795c1ebb1e959ea58378f030375607ced402caf1e6d533a30de5eec19d7a5cec1e9567a56580f4ac619edbcbcf02f4b2ea561f966df2b1e5d8c30647cbbd863aa9675fa2ba7183d752ac66cf3cba969e04f51154d1c60f19aea558f194ab)).1
private def s154 : State := .power 3440151 6107360 17 2 2
private def z154 : Certificate := (decode 4096 (inflate 106 0x6e9e035f5760c1baad0eddaa958de3c31ce460c68fc0943d3add52005677aec3c374f614f1d34f0dd56476ea31eebd2b83d761e80accf06383e8b7ead07b757ae3afccf2eb4b75f6c3541ebbe3ca1e9d6ec9872daf9d818618f4ac4f5d9e5ceaa64e32c03dbc3c5ee6fe42a9a3cce42a971db7bade02ab)).1
private def s155 : State := .power 264627 436240 13 3 3
private def z155 : Certificate := (decode 4096 (inflate 71 0xdad512ac4de11103500d9410c3795747599e0f4debd2cd8c78318327a30de37a0ac29f8c51f0763518e4fb5ba30f0f7ab99fd83d77956ce595e0f4c6d5479e95aea558f5c2eb1e98daa8f3d2b5d4ab)).1
private def s156 : State := .power 264627 436240 13 1 3
private def z156 : Certificate := (decode 4096 (inflate 60 0x1bcd8c7878a303037ab99f6c3d77956ce59463c50030de5946367823d6b01ebe879ef016cd7463e533af1ea56a3199e0cf2db61eeaa63a6dab532cbcea86756bb5d4ab)).1
private def s157 : State := .scan 37841661 67226880 19 3
private def z157 : Certificate := (decode 4096 (inflate 78 0xc0d77954ac7b60f959ebb033fcf6b7aa965c2830c681627d6dd5954d9e633cfaee6f3da80674f6059f002c2f9d8c75e3d6aa58889e956a7d48f280d37757e8ae9e6592f4af0f9d81aec37965787a56bbcaa563db6db6d5)).1
private def s158 : State := .power 2910897 4801920 13 3 3
private def z158 : Certificate := (decode 4096 (inflate 117 0x11f4f0cead7a56ba960dec10c2a65fec01b5f6856378f030619e9707d6dd713d22065a536ee636059f1f8032ddd197baad0fb63d305ee6f41bbaf4ac1e9bea659778f23ebb773018c19752bc3e760c1bcae0f5dd1566c74619d7a5c1f3b6f0cf0c5e6d25637aec317de443dcbcc6f1edbcab43b7518f75607cecf81f3b6f15f56bb5d4ab)).1
private def s159 : State := .scan 2910897 4801920 13 4
private def z159 : Certificate := (decode 4096 (inflate 104 0x1bcd8c781830cf4b83eb6eb89e1e18c7aea70bdea65633af5c79879e1ccd580f3c5d57a563dd6745cc0c3815e0301ed4d1b338d8c7b6f2b43e76a2aac6ebd71d5b4cc177dbcf1da0f3c0f39082ab88f8f4659186cfaa65d796e31b7aa27a5591fd947599f4b2e33d9e99ae75e9653c6f2b3d536d5)).1
private def s160 : State := .scan 416258271 739541600 19 3
private def z160 : Certificate := (decode 4096 (inflate 75 0x5934e5bec0fdbced77954ac78379617ced71b795667db1fd7adb6f5e9587c2f9d8f122a2aac2edd5e1e5d4ad4f9d878cf3ebb9bcf6a018db2e3bd3a71e8fc29d3a6bcb8154ae8f5d879ec6f1e96daa563db6db6d5)).1
private def s161 : State := .power 32019867 52824400 13 2 3
private def z161 : Certificate := (decode 4096 (inflate 151 0x1d0c7b3d2b1e7f89d0c6ce6aa098e4ae1c7adeae3c7ad54cebc7844e3e552daf9d81863065d4af0f9d8306f2b83d774559b1861138fc0136ee63af2c9476ad758c7b6ab0ddcc15e981f6b760bdea6560f2c5d57a59b78f0f14787a80f3777c9eeaab42b1bc7894d01b6ee60319eae37730e4ae17bd4cac7878a31eeab43b76aa59779e060c692c059af737879e35ba31717cecd3a8ddccd73af5d4b8edb3cf4c1c7ab6f15f56bb5d4ab)).1
private def s162 : State := .scan 32019867 52824400 13 4
private def z162 : Certificate := (decode 4096 (inflate 83 0xfc1ae7460c7ca07774d47a5627aec0c375591f530166b82a6cea798ffb9af346a2acfbe1cb2c3c30462671f81386b198c021d3d035ff6de2bc78ba956c76ea35de7a78e3d78f52d7628ecd7a9857aed758dd3cf533af4b2ef2b3d536d5)).1
private def s163 : State := .power 3874403907 6391791760 13 1 3
private def z163 : Certificate := (decode 4096 (inflate 81 0x1bd8f4ac7a55879ea9b67862440cb495c5ebb033c1bcae0f9d9eeb7abe150cf361c2e3006b595ddebb8533caa937737830de5687ced45558dd3c30a9acddcc15fb79daef2a958f060bd3a799646a95d1ebb0f3dd5aea558f5d4ab)).1
private def s164 : State := .power 2187 3280 11 1 4
private def z164 : Certificate := (decode 4096 (inflate 64 0xf5115aebfc3057b786f2ac3c7a598f53c37431e956c7db1ee8ade558f4b4fe0db79bcb33d2b5cebd2ca79e6d52db5c7eb17eb7d3cf52cbe5ea8679335ccf62caf5d8cf3d2c998ab)).1
private def s165 : State := .scan 2187 3280 7 5
private def z165 : Certificate := (decode 4096 (inflate 15 0xfc7cf36533c64b759b35ca992cb98ac55)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s165.Closed := by
  have h0 :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 :=
    checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)
  have h3 :=
    checkCertificate_sound z3 s3 [s2] ⟨h2,True.intro⟩ (by decide +kernel)
  have h4 :=
    checkCertificate_sound z4 s4 [s3] ⟨h3,True.intro⟩ (by decide +kernel)
  have h5 :=
    checkCertificate_sound z5 s5 [s4] ⟨h4,True.intro⟩ (by decide +kernel)
  have h6 :=
    checkCertificate_sound z6 s6 [s5,s0] ⟨h5,⟨h0,True.intro⟩⟩ (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 :=
    checkCertificate_sound z9 s9 [s8] ⟨h8,True.intro⟩ (by decide +kernel)
  have h10 :=
    checkCertificate_sound z10 s10 [s9] ⟨h9,True.intro⟩ (by decide +kernel)
  have h11 :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 :=
    checkCertificate_sound z12 s12 [s11] ⟨h11,True.intro⟩ (by decide +kernel)
  have h13 :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 :=
    checkCertificate_sound z14 s14 [s13] ⟨h13,True.intro⟩ (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 :=
    checkCertificate_sound z16 s16 [s15,s14] ⟨h15,⟨h14,True.intro⟩⟩ (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [s19] ⟨h19,True.intro⟩ (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [s22] ⟨h22,True.intro⟩ (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [s23] ⟨h23,True.intro⟩ (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)
  have h26 :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 :=
    checkCertificate_sound z29 s29 [s28,s27,s26,s25,s24] ⟨h28,⟨h27,⟨h26,⟨h25,⟨h24,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [s21,s18,s29,s30] ⟨h21,⟨h18,⟨h29,⟨h30,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 :=
    checkCertificate_sound z33 s33 [s32] ⟨h32,True.intro⟩ (by decide +kernel)
  have h34 :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 :=
    checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)
  have h36 :=
    checkCertificate_sound z36 s36 [s35] ⟨h35,True.intro⟩ (by decide +kernel)
  have h37 :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 :=
    checkCertificate_sound z39 s39 [s36,s34,s37,s38] ⟨h36,⟨h34,⟨h37,⟨h38,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h40 :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
  have h42 :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 :=
    checkCertificate_sound z45 s45 [s44,s43,s41,s40,s42] ⟨h44,⟨h43,⟨h41,⟨h40,⟨h42,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h46 :=
    checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)
  have h47 :=
    checkCertificate_sound z47 s47 [] True.intro (by decide +kernel)
  have h48 :=
    checkCertificate_sound z48 s48 [] True.intro (by decide +kernel)
  have h49 :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 :=
    checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)
  have h51 :=
    checkCertificate_sound z51 s51 [s50,s49,s47,s48] ⟨h50,⟨h49,⟨h47,⟨h48,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h52 :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [s45,s39,s33,s51,s46,s52] ⟨h45,⟨h39,⟨h33,⟨h51,⟨h46,⟨h52,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [s54,s55] ⟨h54,⟨h55,True.intro⟩⟩ (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 :=
    checkCertificate_sound z61 s61 [s58,s57,s56,s60,s59] ⟨h58,⟨h57,⟨h56,⟨h60,⟨h59,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h62 :=
    checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)
  have h63 :=
    checkCertificate_sound z63 s63 [s62] ⟨h62,True.intro⟩ (by decide +kernel)
  have h64 :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  have h65 :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 :=
    checkCertificate_sound z66 s66 [s63,s64,s65] ⟨h63,⟨h64,⟨h65,True.intro⟩⟩⟩ (by decide +kernel)
  have h67 :=
    checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)
  have h68 :=
    checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)
  have h69 :=
    checkCertificate_sound z69 s69 [s68,s67] ⟨h68,⟨h67,True.intro⟩⟩ (by decide +kernel)
  have h70 :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 :=
    checkCertificate_sound z71 s71 [] True.intro (by decide +kernel)
  have h72 :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 :=
    checkCertificate_sound z73 s73 [s72] ⟨h72,True.intro⟩ (by decide +kernel)
  have h74 :=
    checkCertificate_sound z74 s74 [s73] ⟨h73,True.intro⟩ (by decide +kernel)
  have h75 :=
    checkCertificate_sound z75 s75 [] True.intro (by decide +kernel)
  have h76 :=
    checkCertificate_sound z76 s76 [] True.intro (by decide +kernel)
  have h77 :=
    checkCertificate_sound z77 s77 [s76,s75,s71,s70,s74] ⟨h76,⟨h75,⟨h71,⟨h70,⟨h74,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h78 :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 :=
    checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)
  have h80 :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 :=
    checkCertificate_sound z81 s81 [s80,s79] ⟨h80,⟨h79,True.intro⟩⟩ (by decide +kernel)
  have h82 :=
    checkCertificate_sound z82 s82 [] True.intro (by decide +kernel)
  have h83 :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 :=
    checkCertificate_sound z84 s84 [s83,s82] ⟨h83,⟨h82,True.intro⟩⟩ (by decide +kernel)
  have h85 :=
    checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)
  have h86 :=
    checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)
  have h87 :=
    checkCertificate_sound z87 s87 [s86] ⟨h86,True.intro⟩ (by decide +kernel)
  have h88 :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 :=
    checkCertificate_sound z89 s89 [s88] ⟨h88,True.intro⟩ (by decide +kernel)
  have h90 :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 :=
    checkCertificate_sound z91 s91 [s90] ⟨h90,True.intro⟩ (by decide +kernel)
  have h92 :=
    checkCertificate_sound z92 s92 [s91] ⟨h91,True.intro⟩ (by decide +kernel)
  have h93 :=
    checkCertificate_sound z93 s93 [] True.intro (by decide +kernel)
  have h94 :=
    checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)
  have h95 :=
    checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)
  have h96 :=
    checkCertificate_sound z96 s96 [] True.intro (by decide +kernel)
  have h97 :=
    checkCertificate_sound z97 s97 [] True.intro (by decide +kernel)
  have h98 :=
    checkCertificate_sound z98 s98 [s97,s96,s95] ⟨h97,⟨h96,⟨h95,True.intro⟩⟩⟩ (by decide +kernel)
  have h99 :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 :=
    checkCertificate_sound z100 s100 [s99] ⟨h99,True.intro⟩ (by decide +kernel)
  have h101 :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 :=
    checkCertificate_sound z102 s102 [] True.intro (by decide +kernel)
  have h103 :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 :=
    checkCertificate_sound z104 s104 [] True.intro (by decide +kernel)
  have h105 :=
    checkCertificate_sound z105 s105 [] True.intro (by decide +kernel)
  have h106 :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 :=
    checkCertificate_sound z107 s107 [] True.intro (by decide +kernel)
  have h108 :=
    checkCertificate_sound z108 s108 [] True.intro (by decide +kernel)
  have h109 :=
    checkCertificate_sound z109 s109 [] True.intro (by decide +kernel)
  have h110 :=
    checkCertificate_sound z110 s110 [s109,s107,s108] ⟨h109,⟨h107,⟨h108,True.intro⟩⟩⟩ (by decide +kernel)
  have h111 :=
    checkCertificate_sound z111 s111 [] True.intro (by decide +kernel)
  have h112 :=
    checkCertificate_sound z112 s112 [] True.intro (by decide +kernel)
  have h113 :=
    checkCertificate_sound z113 s113 [s111,s112] ⟨h111,⟨h112,True.intro⟩⟩ (by decide +kernel)
  have h114 :=
    checkCertificate_sound z114 s114 [] True.intro (by decide +kernel)
  have h115 :=
    checkCertificate_sound z115 s115 [s114] ⟨h114,True.intro⟩ (by decide +kernel)
  have h116 :=
    checkCertificate_sound z116 s116 [s115,s110,s113,s105,s104,s103,s101,s102,s106,s98,s94,s93,s92,s100] ⟨h115,⟨h110,⟨h113,⟨h105,⟨h104,⟨h103,⟨h101,⟨h102,⟨h106,⟨h98,⟨h94,⟨h93,⟨h92,⟨h100,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h117 :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 :=
    checkCertificate_sound z118 s118 [] True.intro (by decide +kernel)
  have h119 :=
    checkCertificate_sound z119 s119 [s118] ⟨h118,True.intro⟩ (by decide +kernel)
  have h120 :=
    checkCertificate_sound z120 s120 [] True.intro (by decide +kernel)
  have h121 :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 :=
    checkCertificate_sound z123 s123 [] True.intro (by decide +kernel)
  have h124 :=
    checkCertificate_sound z124 s124 [] True.intro (by decide +kernel)
  have h125 :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 :=
    checkCertificate_sound z126 s126 [s125,s124] ⟨h125,⟨h124,True.intro⟩⟩ (by decide +kernel)
  have h127 :=
    checkCertificate_sound z127 s127 [] True.intro (by decide +kernel)
  have h128 :=
    checkCertificate_sound z128 s128 [] True.intro (by decide +kernel)
  have h129 :=
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 :=
    checkCertificate_sound z130 s130 [s129,s128] ⟨h129,⟨h128,True.intro⟩⟩ (by decide +kernel)
  have h131 :=
    checkCertificate_sound z131 s131 [] True.intro (by decide +kernel)
  have h132 :=
    checkCertificate_sound z132 s132 [] True.intro (by decide +kernel)
  have h133 :=
    checkCertificate_sound z133 s133 [] True.intro (by decide +kernel)
  have h134 :=
    checkCertificate_sound z134 s134 [] True.intro (by decide +kernel)
  have h135 :=
    checkCertificate_sound z135 s135 [s132,s131,s133,s134] ⟨h132,⟨h131,⟨h133,⟨h134,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h136 :=
    checkCertificate_sound z136 s136 [] True.intro (by decide +kernel)
  have h137 :=
    checkCertificate_sound z137 s137 [s136,s135,s130,s126,s123,s127] ⟨h136,⟨h135,⟨h130,⟨h126,⟨h123,⟨h127,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h138 :=
    checkCertificate_sound z138 s138 [] True.intro (by decide +kernel)
  have h139 :=
    checkCertificate_sound z139 s139 [] True.intro (by decide +kernel)
  have h140 :=
    checkCertificate_sound z140 s140 [] True.intro (by decide +kernel)
  have h141 :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 :=
    checkCertificate_sound z142 s142 [] True.intro (by decide +kernel)
  have h143 :=
    checkCertificate_sound z143 s143 [s142,s141,s140,s139] ⟨h142,⟨h141,⟨h140,⟨h139,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h144 :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 :=
    checkCertificate_sound z145 s145 [s144] ⟨h144,True.intro⟩ (by decide +kernel)
  have h146 :=
    checkCertificate_sound z146 s146 [s145] ⟨h145,True.intro⟩ (by decide +kernel)
  have h147 :=
    checkCertificate_sound z147 s147 [s137,s121,s120,s119,s117,s122,s138,s143,s146] ⟨h137,⟨h121,⟨h120,⟨h119,⟨h117,⟨h122,⟨h138,⟨h143,⟨h146,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h148 :=
    checkCertificate_sound z148 s148 [s66,s61,s53,s16,s10,s12,s6,s7,s31,s77,s69,s116,s84,s81,s78,s87,s85,s89,s147] ⟨h66,⟨h61,⟨h53,⟨h16,⟨h10,⟨h12,⟨h6,⟨h7,⟨h31,⟨h77,⟨h69,⟨h116,⟨h84,⟨h81,⟨h78,⟨h87,⟨h85,⟨h89,⟨h147,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h149 :=
    checkCertificate_sound z149 s149 [] True.intro (by decide +kernel)
  have h150 :=
    checkCertificate_sound z150 s150 [s149] ⟨h149,True.intro⟩ (by decide +kernel)
  have h151 :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 :=
    checkCertificate_sound z152 s152 [] True.intro (by decide +kernel)
  have h153 :=
    checkCertificate_sound z153 s153 [s151,s152] ⟨h151,⟨h152,True.intro⟩⟩ (by decide +kernel)
  have h154 :=
    checkCertificate_sound z154 s154 [] True.intro (by decide +kernel)
  have h155 :=
    checkCertificate_sound z155 s155 [] True.intro (by decide +kernel)
  have h156 :=
    checkCertificate_sound z156 s156 [s154,s155] ⟨h154,⟨h155,True.intro⟩⟩ (by decide +kernel)
  have h157 :=
    checkCertificate_sound z157 s157 [] True.intro (by decide +kernel)
  have h158 :=
    checkCertificate_sound z158 s158 [] True.intro (by decide +kernel)
  have h159 :=
    checkCertificate_sound z159 s159 [s157,s158] ⟨h157,⟨h158,True.intro⟩⟩ (by decide +kernel)
  have h160 :=
    checkCertificate_sound z160 s160 [] True.intro (by decide +kernel)
  have h161 :=
    checkCertificate_sound z161 s161 [] True.intro (by decide +kernel)
  have h162 :=
    checkCertificate_sound z162 s162 [s160,s161] ⟨h160,⟨h161,True.intro⟩⟩ (by decide +kernel)
  have h163 :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 :=
    checkCertificate_sound z164 s164 [s150,s153,s156,s159,s162,s163] ⟨h150,⟨h153,⟨h156,⟨h159,⟨h162,⟨h163,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h165 :=
    checkCertificate_sound z165 s165 [s164,s148] ⟨h164,⟨h148,True.intro⟩⟩ (by decide +kernel)
  exact h165

private theorem close0 : (State.scan 2187 3280 7 5).Closed := allRoots
private theorem allBranches (r : ℕ) (lo : 4≤r) (hi : r≤11) (count : (fun n => n=7) (r+2)) :
    Search (3^7) (powerSum 3 7) 7 r := by
  interval_cases r <;> first | exact close0 | omega

end OddWeirdSevenCertificateArithmetic

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small noSubset
  exact OddWeirdSevenCertificateArithmetic.prefixTinyImpossible (allowed:=fun n => n=7)
    OddWeirdSevenCertificateArithmetic.allBranches value (by decide) noFive base prime coprime largest (by omega) odd many count
    deficiency primeEq bound positive noSubset small
