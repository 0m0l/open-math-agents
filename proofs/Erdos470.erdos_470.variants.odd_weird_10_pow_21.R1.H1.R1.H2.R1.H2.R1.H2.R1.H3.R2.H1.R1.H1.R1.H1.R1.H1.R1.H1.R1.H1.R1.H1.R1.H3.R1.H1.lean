import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-!
At valuation four a primitive candidate with at least two factors of five
has neither seven nor eleven in its base. Each surviving excess is
coprime to the odd base, so the base and its divisor sum are coprime.
Lean checks a finite certificate using that condition and successive prime floors.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic criterion of the direct ancestors.
-/

namespace OddWeirdFourCertificateCoordinates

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


end OddWeirdFourCertificateCoordinates

namespace OddWeirdFourCertificateCoordinates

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

end OddWeirdFourCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdFourCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdFourCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdFourCertificateCoordinates

namespace OddWeirdFourCertificateCoordinates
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

end OddWeirdFourCertificateCoordinates

namespace OddWeirdFourCertificateCoordinates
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

end OddWeirdFourCertificateCoordinates






namespace OddWeirdFourCertificateTerminal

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
  b*q^e < cap ∧ 2*(b*q^e) < s*powerSum q e ∧ s*powerSum q e < 2*(b*q^e)+315

private theorem large_excess_mono {b s q e d : ℕ} (positive : 0 < q) (order : e ≤ d)
    (large : 2*(b*q^e)+315 ≤ s*powerSum q e) : 2*(b*q^d)+315 ≤ s*powerSum q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using large
  | succ k ih =>
    have exp : e+(k+1) = e+k+1 := by omega
    rw [exp,pow_succ,powerSum_succ_mul]
    have scaled := Nat.mul_le_mul_right q ih
    have bound : 315 ≤ 315*q := Nat.le_mul_of_pos_right _ positive
    calc
      2*(b*(q^(e+k)*q))+315 ≤ (2*(b*q^(e+k))+315)*q := by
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
      else if 2*(b*q^e) < s*powerSum q e then decide (2*(b*q^e)+315 ≤ s*powerSum q e)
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
      · have large : 2*(b*q^e)+315 ≤ s*powerSum q e := by simpa [checkPowers,capEx,goes] using check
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
      else if 2*n < t then decide (2*n+315 ≤ t)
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

end OddWeirdFourCertificateTerminal

namespace OddWeirdFourCertificateArithmetic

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

end OddWeirdFourCertificateArithmetic

namespace OddWeirdFourCertificateFloors

open OddWeirdFourCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdFourCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdFourCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdFourCertificateFloors

namespace OddWeirdFourCertificateFloors

open OddWeirdFourCertificateCoordinates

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

end OddWeirdFourCertificateFloors

namespace OddWeirdFourCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdFourCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdFourCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdFourCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdFourCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdFourCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdFourCertificateArithmetic.primeTest_true]
  · exact OddWeirdFourCertificateArithmetic.primeTest_true p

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

end OddWeirdFourCertificateFloors

namespace OddWeirdFourCertificateArithmetic

open OddWeirdFourCertificateCoordinates OddWeirdFourCertificateFloors

private def Candidate (b s q e : ℕ) : Prop :=
  b.Coprime s ∧ b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdFourCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdFourCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdFourCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdFourCertificateTerminal.powerSum q e := by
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

private theorem close_common {n s p r g : ℕ} (nontrivial : 1 < g) (base : g ∣ n) (sigma : g ∣ s) :
    Search n s p r := by
  intro xs _ q e _ _ candidate
  have gNum := dvd_mul_of_dvd_left base (number xs)
  have gSum := dvd_mul_of_dvd_left sigma (divisorSum xs)
  have gOne : g ∣ 1 := candidate.1.gcd_eq_one ▸ Nat.dvd_gcd gNum gSum
  exact nontrivial.ne' (Nat.dvd_one.mp gOne)

private theorem close_gcd {n s p r : ℕ} (nontrivial : 1 < n.gcd s) : Search n s p r :=
  close_common nontrivial (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem close_power_gcd {n s p e r : ℕ} (nontrivial : 1 < n.gcd s) : Power n s p e r := by
  intro a _
  exact close_common nontrivial (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdFourCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdFourCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdFourCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  decide (1 < n.gcd s) || OddWeirdFourCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdFourCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdFourCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      decide (1 < n.gcd s) || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      decide (1 < n.gcd s) || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdFourCertificateArithmetic


namespace OddWeirdFourCertificateArithmetic

open OddWeirdFourCertificateCoordinates ArithmeticFunction Finset

private theorem productNotDeficient {xs : Coordinates} (valid : PrimeCoordinates xs)
    (enough : 2*number xs ≤ divisorSum xs) : ¬ (number xs).Deficient :=
  fun h => enough.not_gt ((deficient_iff_divisorSum_lt valid).mp h)

private theorem candidateAfterThirteen {k q e : ℕ} {xs : Coordinates} (exp : k = 2)
    (candidate : Candidate ((3^4*5^k)*number ((13,1)::xs))
      ((121*powerSum 5 k)*divisorSum ((13,1)::xs)) q e) :
    Candidate (26325*number xs) (52514*divisorSum xs) q e := by
  subst k
  change Candidate ((3^4*5^2)*(13^1*number xs))
    ((121*powerSum 5 2)*(powerSum 13 1*divisorSum xs)) q e at candidate
  rw [← Nat.mul_assoc (3^4*5^2), ← Nat.mul_assoc (121*powerSum 5 2)] at candidate
  exact candidate

private theorem baseExcludesNondeficient {b q e m : ℕ} (bPos : 0 < b) (prime : q.Prime) (repeatPower : 2 ≤ e)
    (primitive : ∀ d∈(b*q^e).properDivisors,d.Deficient) (divides : m∣b) (bad : ¬m.Deficient) : False := by
  have qPower := prime.one_lt.trans_le (Nat.le_self_pow (by omega : e≠0) q)
  have smaller := (Nat.le_of_dvd bPos divides).trans_lt (lt_mul_of_one_lt_right bPos qPower)
  exact bad (primitive _ (Nat.mem_properDivisors.mpr ⟨divides.trans (dvd_mul_right _ _),smaller⟩))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem smallPrimesAtFour {b q e : ℕ} (bPos : 0 < b) (prime : q.Prime) (repeatPower : 2 ≤ e)
    (primitive : ∀ d∈(b*q^e).properDivisors,d.Deficient)
    (value : b.factorization 3=4) (twoFive : 2 ≤ b.factorization 5) :
    (¬7∣b) ∧ (¬11∣b) ∧ (13∣b → b.factorization 5=2 ∧ b.factorization 13=1) := by
  have p3 := (Nat.prime_three.pow_dvd_iff_le_factorization bPos.ne').mpr value.ge
  have p5 := (Nat.prime_five.pow_dvd_iff_le_factorization bPos.ne').mpr twoFive
  have seed := (by decide : (3^4:ℕ).Coprime (5^2)).mul_dvd_of_dvd_of_dvd p3 p5
  have forbid {m : ℕ} (divides : m∣b) (bad : ¬m.Deficient) : False :=
    baseExcludesNondeficient bPos prime repeatPower primitive divides bad
  refine ⟨?_,?_,?_⟩
  · intro seven
    have inside := (by decide : (3^4*25:ℕ).Coprime 7).mul_dvd_of_dvd_of_dvd seed seven
    exact forbid inside (productNotDeficient (xs:=[(3,4),(5,2),(7,1)])
      (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel))
  · intro eleven
    have inside := (by decide : (3^4*25:ℕ).Coprime 11).mul_dvd_of_dvd_of_dvd seed eleven
    exact forbid inside (productNotDeficient (xs:=[(3,4),(5,2),(11,1)])
      (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel))
  · intro thirteen
    have pPrime : Nat.Prime 13 := by decide
    have atLeastOne := (pPrime.dvd_iff_one_le_factorization bPos.ne').mp thirteen
    constructor
    · by_contra! h
      have p5High := (Nat.prime_five.pow_dvd_iff_le_factorization bPos.ne').mpr (show 3 ≤ b.factorization 5 by omega)
      have larger := (by decide : (3^4:ℕ).Coprime (5^3)).mul_dvd_of_dvd_of_dvd p3 p5High
      have inside := (by decide : (3^4*125:ℕ).Coprime 13).mul_dvd_of_dvd_of_dvd larger thirteen
      exact forbid inside (productNotDeficient (xs:=[(3,4),(5,3),(13,1)])
        (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel))
    · by_contra! h
      have p13High := (pPrime.pow_dvd_iff_le_factorization bPos.ne').mpr (show 2 ≤ b.factorization 13 by omega)
      have inside := (by decide : (3^4*25:ℕ).Coprime (13^2)).mul_dvd_of_dvd_of_dvd seed p13High
      exact forbid inside (productNotDeficient (xs:=[(3,4),(5,2),(13,2)])
        (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel))

private theorem firstAfterFive {b q e : ℕ} {p a : ℕ} {xs : Coordinates}
    (coordinates : primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::(p,a)::xs)
    (fit : TailFits 7 ((p,a)::(xs++[(q,e)]))) (seven : ¬7∣b) (eleven : ¬11∣b) : 13 ≤ p := by
  have prime := fit.2.2.1
  have lo := fit.1
  have mem : (p,a)∈primeCoordinates b := by rw [coordinates]; simp
  have divides := (Nat.mem_primeFactors.mp (mem_primeCoordinates.mp mem).1).2.1
  by_contra! h
  have cases : p=7 ∨ p=11 := by interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) prime).elim
  rcases cases with rfl | rfl
  · exact seven divides
  · exact eleven divides

private theorem baseFactor {b p a : ℕ} {ys : Coordinates}
    (coordinates : primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::ys)
    (mem : (p,a)∈ys) : p∈b.primeFactors := by
  have listed : (p,a)∈primeCoordinates b := by rw [coordinates]; simp [mem]
  exact (mem_primeCoordinates.mp listed).1

private theorem thirteenIsFirst {b p a : ℕ} {xs : Coordinates}
    (bPos : 0 < b) (coordinates : primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::(p,a)::xs)
    (low : 13 ≤ p) (thirteen : 13∣b) (exp : b.factorization 13=1) : p=13 ∧ a=1 := by
  have actual : (13,1)∈primeCoordinates b := mem_primeCoordinates.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨by decide,thirteen,bPos.ne'⟩,exp.symm⟩
  rw [coordinates] at actual
  have localMem : (13,1)∈(p,a)::xs := by simpa using actual
  have ordered := primeCoordinates_pairwise b
  rw [coordinates] at ordered
  have tailOrder := (List.pairwise_cons.mp (List.pairwise_cons.mp ordered).2).2
  rcases List.mem_cons.mp localMem with equal | later
  · exact ⟨(congrArg Prod.fst equal).symm,(congrArg Prod.snd equal).symm⟩
  · have higher := (List.pairwise_cons.mp tailOrder).1 _ later
    exact (by omega : False).elim

private theorem nextPrime_le {b p a : ℕ} {xs : Coordinates}
    (coordinates : primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::
      (13,1)::(p,a)::xs) {r : ℕ} (above : 13 < r) (primeFactor : r∈b.primeFactors) : p ≤ r := by
  have mem : (r,b.factorization r)∈primeCoordinates b := mem_primeCoordinates.mpr ⟨primeFactor,rfl⟩
  rw [coordinates] at mem
  have after : (r,b.factorization r)∈(p,a)::xs := by
    simpa [List.mem_cons, Prod.mk.injEq, show r≠3 by omega, show r≠5 by omega, above.ne'] using mem
  have sorted := primeCoordinates_pairwise b
  rw [coordinates] at sorted
  have tailOrder := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).2).2
  rcases List.mem_cons.mp after with equal | later
  · exact (congrArg Prod.fst equal).symm.le
  · exact ((List.pairwise_cons.mp tailOrder).1 _ later).le

private theorem floorWithoutThirteen {b q e p a : ℕ} {xs : Coordinates}
    (coordinates : primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::(p,a)::xs)
    (fit : TailFits 7 ((p,a)::(xs++[(q,e)]))) (seven : ¬7∣b) (eleven : ¬11∣b)
    (thirteen : ¬13∣b) : TailFits 17 ((p,a)::(xs++[(q,e)])) := by
  have low := firstAfterFive coordinates fit seven eleven
  have mem := baseFactor coordinates (by simp : (p,a)∈(p,a)::xs)
  have notThirteen : p≠13 := by
    intro eq
    exact thirteen (eq ▸ (Nat.mem_primeFactors.mp mem).2.1)
  have hPrime : p.Prime := fit.2.2.1
  have minimum : 17 ≤ p := by
    by_contra! h
    interval_cases p <;> first | contradiction | exact ((by decide : ¬ Nat.Prime _) hPrime)
  exact ⟨minimum,fit.2⟩

private theorem exponentBoundWithoutThirteen {b q e : ℕ} {ys : Coordinates}
    (length : ys.length = 4) (rep : 2 ≤ e) (fit : TailFits 17 (ys++[(q,e)]))
    (numberEq : (3^4*5^b.factorization 5)*number ys=b)
    (bound : b*q^e < 10^21) (evenFive : Even (b.factorization 5)) : b.factorization 5 ≤ 14 := by
  by_contra! high
  have minExp : 16 ≤ b.factorization 5 := by obtain ⟨_,hk⟩ := evenFive; omega
  have lowTail := OddWeirdFourCertificateFloors.minimum_le fit (last_repeated ys rep)
  simp only [List.length_append,List.length_singleton,length,totalNumber] at lowTail
  have lowFive := Nat.pow_le_pow_right (by decide : 0 < 5) minExp
  have huge : 10^21 ≤ (3^4*5^16)*OddWeirdFourCertificateFloors.minimum 17 5 := by decide +kernel
  apply bound.not_ge (huge.trans ?_)
  calc
    _ ≤ (3^4*5^b.factorization 5)*(number ys*q^e) := Nat.mul_le_mul (Nat.mul_le_mul_left _ lowFive) lowTail
    _ = _ := by rw [← Nat.mul_assoc,numberEq]

end OddWeirdFourCertificateArithmetic

namespace OddWeirdFourCertificateArithmetic

open OddWeirdFourCertificateCoordinates OddWeirdFourCertificateFloors ArithmeticFunction Finset

private theorem baseCoordinates {b : ℕ} (odd : Odd b) (three : 3 ∣ b) (five : 5 ∣ b) :
    ∃ ys : Coordinates, primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::ys := by
  obtain ⟨xs,coords,minimum⟩ := primeCoordinates_three odd three
  have mem : (5,b.factorization 5) ∈ xs := by
    have all : (5,b.factorization 5) ∈ primeCoordinates b :=
      mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,five,odd.pos.ne'⟩,rfl⟩
    rw [coords] at all
    simpa using all
  have sorted := primeCoordinates_pairwise b
  rw [coords] at sorted
  have sortedTail := (List.pairwise_cons.mp sorted).2
  cases xs with
  | nil => simp at mem
  | cons x ys =>
    rcases List.mem_cons.mp mem with eq | inside
    · exact ⟨ys, by simpa only [eq] using coords⟩
    · have low := minimum x (by simp)
      have high := (List.pairwise_cons.mp sortedTail).1 _ inside
      change x.1 < 5 at high
      omega

private theorem appendedFits {b q e : ℕ} {ys : Coordinates}
    (coords : primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::ys)
    (oddB : Odd b) (oddQ : Odd q) (prime : q.Prime) (positive : 0 < e)
    (largest : ∀ p ∈ b.primeFactors, p < q) : TailFits 7 (ys ++ [(q,e)]) := by
  have inBase (x : ℕ × ℕ) (mem : x ∈ ys) : x ∈ primeCoordinates b := by
    rw [coords]
    simp [mem]
  have exceedsFive := primeCoordinates_pairwise b
  rw [coords] at exceedsFive
  have order := (List.pairwise_cons.mp (List.pairwise_cons.mp exceedsFive).2).2
  have lower x (mem : x ∈ ys) : 7 ≤ x.1 := by
    have high := (List.pairwise_cons.mp (List.pairwise_cons.mp exceedsFive).2).1 x mem
    obtain ⟨k,hk⟩ := primeCoordinates_odd oddB (inBase x mem)
    change 5 < x.1 at high
    omega
  have max x (mem : x ∈ ys) : x.1 < q := by
    rcases x with ⟨p,a⟩
    exact largest p (mem_primeCoordinates.mp (inBase (p,a) mem)).1
  have fiveSmall : 5 < q := by
    apply largest
    have mem : (5,b.factorization 5) ∈ primeCoordinates b := by rw [coords]; simp
    exact (mem_primeCoordinates.mp mem).1
  have seven : 7 ≤ q := by
    obtain ⟨k,hk⟩ := oddQ
    omega
  apply tailFits_of_sorted (by decide)
  · intro x mem
    rcases List.mem_append.mp mem with before | last
    · exact lower x before
    · have eq := List.mem_singleton.mp last
      simpa only [eq] using seven
  · intro x mem
    rcases List.mem_append.mp mem with before | last
    · have localMem := inBase x before
      exact ⟨(primeCoordinates_prime_pos localMem).1,primeCoordinates_odd oddB localMem,
        (primeCoordinates_prime_pos localMem).2⟩
    · have eq := List.mem_singleton.mp last
      subst x
      exact ⟨prime,oddQ,positive⟩
  · rw [List.pairwise_append]
    exact ⟨order,by simp,fun x mem y last => by simpa [List.mem_singleton.mp last] using max x mem⟩

private theorem coprimeWithDivisorSum {b q e : ℕ} (v : b.factorization 3=4)
    (twoFive : 2≤b.factorization 5) (bPos : 0<b) (odd : Odd b) (prime : q.Prime) (repeatPower : 2≤e)
    (primitive : ∀ d ∈ (b*q^e).properDivisors,d.Deficient)
    {E : ℤ} (pos : 0<E) (small : E=2 ∨ E=7 ∨ E=11 ∨ E=22)
    (divides : (Nat.gcd (sigma 1 b) (2*b) : ℤ) ∣ E) : b.Coprime (sigma 1 b) := by
  have p3 := (Nat.prime_three.pow_dvd_iff_le_factorization bPos.ne').mpr v.ge
  have p5 := (Nat.prime_five.pow_dvd_iff_le_factorization bPos.ne').mpr twoFive
  have seed := (by decide : (3^4:ℕ).Coprime (5^2)).mul_dvd_of_dvd_of_dvd p3 p5
  have qPower := prime.one_lt.trans_le (Nat.le_self_pow (by omega : e≠0) q)
  have bad {p : ℕ} (which : p=7 ∨ p=11) (pDvd : p∣b) : False := by
    have cop : (3^4*25:ℕ).Coprime p := by rcases which with rfl | rfl <;> decide +kernel
    have d : 3^4*25*p∣b := cop.mul_dvd_of_dvd_of_dvd seed pDvd
    have lt : 3^4*25*p < b*q^e := (Nat.le_of_dvd bPos d).trans_lt (lt_mul_of_one_lt_right bPos qPower)
    have defic := primitive _ (Nat.mem_properDivisors.mpr ⟨d.trans (dvd_mul_right _ _),lt⟩)
    rcases which with rfl | rfl
    · exact (productNotDeficient (xs:=[(3,4),(5,2),(7,1)])
      (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel)) defic
    · exact (productNotDeficient (xs:=[(3,4),(5,2),(11,1)])
      (by unfold PrimeCoordinates; decide +kernel) (by decide +kernel)) defic
  have seven : b.Coprime 7 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (bad (Or.inl rfl))).symm
  have eleven : b.Coprime 11 := ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr (bad (Or.inr rfl))).symm
  have co : b.Coprime E.toNat := by
    rcases small with rfl | rfl | rfl | rfl
    · exact odd.coprime_two_right
    · exact seven
    · exact eleven
    · exact odd.coprime_two_right.mul_right eleven
  let g := Nat.gcd b (sigma 1 b)
  have gB : g∣b := Nat.gcd_dvd_left _ _
  have gS : g∣sigma 1 b := Nat.gcd_dvd_right _ _
  have link : g ∣ Nat.gcd (sigma 1 b) (2*b) := Nat.dvd_gcd gS (dvd_mul_of_dvd_right gB _)
  have gE : g∣E.toNat := by
    have linkInt : (g:ℤ) ∣ (Nat.gcd (sigma 1 b) (2*b) : ℤ) := by exact_mod_cast link
    have result : (g:ℤ) ∣ (E.toNat:ℤ) := by rw [Int.toNat_of_nonneg pos.le]; exact linkInt.trans divides
    exact_mod_cast result
  have both : g ∣ b.gcd E.toNat := Nat.dvd_gcd gB gE
  rw [co.gcd_eq_one] at both
  exact Nat.dvd_one.mp both

private theorem candidateCoordinates
    {b q e : ℕ} (value : b.factorization 3=4)
    (twoFive : 2 ≤ b.factorization 5) (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (primitive : ∀ d∈(b*q^e).properDivisors,d.Deficient)
    (many : 5 < (b*q^e).primeFactors.card) (count : (b*q^e).primeFactors.card = 7)
    (smallDeficiency : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (primeEq : (q : ℤ) = 2*(∑ d ∈ b.properDivisors, (d : ℤ))/
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))+2)
    (bound : b*q^e < 10^21)
    (gcdDivides : (Nat.gcd (sigma 1 b) (2*b) : ℤ) ∣ (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessValues : let E : ℤ := (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)
      E=2 ∨ E=7 ∨ E=11 ∨ E=22) :
    ∃ ys : Coordinates, primeCoordinates b = (3,b.factorization 3)::(5,b.factorization 5)::ys ∧
      ys.length = 4 ∧ TailFits 7 (ys++[(q,e)]) ∧
      (3^4*5^b.factorization 5)*number ys = b ∧
      Candidate ((3^4*5^b.factorization 5)*number ys) ((121*powerSum 5 (b.factorization 5))*divisorSum ys) q e := by
  let E : ℤ := (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ)
  change E=2 ∨ E=7 ∨ E=11 ∨ E=22 at excessValues
  have excessSmall : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) < 315 := by
    change E < 315
    rcases excessValues with eq | eq | eq | eq <;> omega
  have bPos : 0 < b := by omega
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  have fivePos : 1 ≤ b.factorization 5 := by omega
  have five : 5 ∣ b := (Nat.prime_five.dvd_iff_one_le_factorization bPos.ne').mpr fivePos
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self _ (by omega)).trans (dvd_mul_left _ _))
  obtain ⟨ys,coords⟩ := baseCoordinates oddB three five
  have fits := appendedFits coords oddB oddQ prime (by omega : 0 < e) largest
  have cardinal : (b*q^e).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul bPos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) prime, Finset.union_singleton]
    apply Finset.card_insert_of_notMem
    intro mem
    exact (Nat.lt_irrefl _ ) (largest q mem)
  have baseCard := primeCoordinates_length b
  rw [coords] at baseCard
  have numCoordinates : number (primeCoordinates b) = b := primeCoordinates_prod bPos.ne'
  have num : 3^b.factorization 3*(5^b.factorization 5*number ys) = b := by
    simpa only [coords,number_cons] using numCoordinates
  have numLeft : (3^b.factorization 3*5^b.factorization 5)*number ys = b := by
    rw [Nat.mul_assoc,num]
  have enoughFactors : (b*q^e).primeFactors.card = ys.length+3 := by
    simp only [List.length_cons] at baseCard
    omega
  have isCoordinates : PrimeCoordinates (primeCoordinates b) :=
    ⟨fun _ mem => (primeCoordinates_prime_pos mem).1, primeCoordinates_pairwise b⟩
  have sumB : divisorSum (primeCoordinates b) = sigma 1 b := by
    rw [divisorSum_eq isCoordinates,numCoordinates,sigma_one_apply]
  rw [coords,divisorSum, List.map_cons,List.map_cons,List.prod_cons,List.prod_cons] at sumB
  change powerSum 3 (b.factorization 3)*(powerSum 5 (b.factorization 5)*divisorSum ys) = _ at sumB
  have sumMul : sigma 1 (b*q^e) = sigma 1 b * OddWeirdFourCertificateTerminal.powerSum q e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _),sigma_one_apply_prime_pow prime,
      samePowerSum,powerSum_eq_sum]
  have co := coprimeWithDivisorSum value twoFive bPos oddB prime repeatPower primitive excessPositive excessValues gcdDivides
  have partNat : sigma 1 b = (∑ d ∈ b.properDivisors, d) + b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have part := congrArg (fun x : ℕ => (x : ℤ)) partNat
  push_cast at part
  have candidate : Candidate b (sigma 1 b) q e := by
    refine ⟨co,?_,?_,?_,bound,?_,?_⟩
    · omega
    · exact_mod_cast (show (sigma 1 b : ℤ) < 2*(b : ℤ) by linarith)
    · convert primeEq using 2 <;> congr 1 <;> linarith
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b * OddWeirdFourCertificateTerminal.powerSum q e : ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b * OddWeirdFourCertificateTerminal.powerSum q e : ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+315
        by rw [← sumMul]; linarith)
  have numberEq : (3^4*5^b.factorization 5)*number ys = b := by
    simpa only [← value] using numLeft
  have sumEq : (121*powerSum 5 (b.factorization 5))*divisorSum ys = sigma 1 b := by
    rw [value] at sumB
    rw [Nat.mul_assoc]
    exact sumB
  exact ⟨ys,coords,by omega,fits,numberEq,by rw [numberEq,sumEq]; exact candidate⟩

end OddWeirdFourCertificateArithmetic

namespace OddWeirdFourCertificateArithmetic
open OddWeirdFourCertificateCoordinates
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0x55555555555555555555555555555555,16), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0x1830,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0xc18,2), (0xc60,2), (0x3060,2), (0x180,2), (0x1860,2)],
  #[(0xc0,2), (0x618,2), (0x60,2), (0x630,2), (0xc0c,2), (0x600,2), (0x300,2), (0x18c,2), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,64), (0x3180,2), (0x60c,2), (0x6183,2), (0xc180,2), (0xc186,2), (0x30,2), (0x18c0,2)],
  #[(0x618c,2), (0x183,2), (0x181,2), (0x603,2), (0xc03,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,64), (0xc306,2), (0x1860c0,3), (0x6180,2), (0x3030,2), (0x3186,2), (0x3183,2), (0xc183,2), (0x186,2), (0xc3060,3), (0x3018,2)],
  #[(0x18,2), (0x30c18,3), (0xc6,2), (0x61830,3), (0xc181,2), (0x18186,3), (0x60c18,3), (0x303,2), (0x1830c6,3), (0x60618,3), (0xc318,2), (0xc0c30,3), (0xc18630,3), (0x6181,2), (0x30618,3), (0x6300,2)],
  #[(0x555555,3), (0x3180c0,3), (0x60c30,3), (0x180c,2), (0x181830,3), (0x186060,3), (0xc030,2), (0x1863,2), (0xc60c,2), (0xc060,3), (0x60c3,2), (0x18c060,3), (0x1800,2), (0x6018c,3), (0x600c306,4), (0xc303,2)],
  #[(0xc060,2), (0x180c0c30,4), (0xc00c,2), (0x181860,3), (0x18030,3), (0xc18c,2), (0x3060c0,3), (0x830c,2), (0x630c0,3), (0xc60c0,3), (0xc0180,3), (0x18063,3), (0x630c0c,3), (0xc0318,3), (0xc603030,4), (0x1830c0,3)],
  #[(0x183060,3), (0x555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,96), (0x8018,2), (0xc1860,3), (0x300c60,3), (0x63018186,4), (0x18030c18,4), (0x555555555555555555555555,12), (0xc18030,3), (0x6061803,4), (0x630c0c183,5), (0x18c06061803,6), (0x618183,3), (0xc6000,3), (0xc18060,3), (0x3186060c18,5)],
  #[(0x3030,3), (0x303060,3), (0xc30300,3), (0x60c3186,4), (0x3180c0c3,4), (0x3006183,4), (0x60603,3), (0xc31830,3), (0xc0c1860,4), (0xaaaaaa,3), (0xc,2), (0x1818600c,4), (0x1803,2), (0xc603030c0,5), (0x618060,3), (0x18c303060,5)],
  #[(0x6183,3), (0x300c6,3), (0x18c303060c3,6), (0x31830c18,4), (0xc18186,3), (0x6301818600c,6), (0xc180c6,3), (0x183030,3), (0x6181830618,5), (0xc181830c,4), (0xaaaaaaaaaaaaaaaaaaaaaaaa,12), (0x630618c,4), (0x18c0606180,5), (0xc6183,3), (0xc000,3), (0x63061830,4)],
  #[(0xc30600,3), (0x300c,2), (0x306,2), (0x600630c0c,5), (0x180c03,3), (0xc600,3), (0x60c0c,3), (0x18180,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,96), (0x555555555555,6), (0x6183030,4), (0x18060,3), (0x18c00183,4), (0x60300,3), (0xc06018,4), (0x3186060,4)],
  #[(0x60c300,3), (0x618c3060,4), (0xc60c063018186,7), (0xc618303,4), (0x300c60c318,5), (0x60300c60c318,7), (0xc06018c18630,7), (0x30603180c0c3,6), (0xc18630c18186,6), (0xc6181830,4), (0xc6183030c60c063018186,11), (0x630c0c1830c6183030c60c063018186,16), (0xc03183,3), (0xc0630c0c1830c6183030c60c063018186,17), (0x6060,3), (0xc0c3183,4)],
  #[(0xc18630c1818630603180c0c3,12), (0x618c18,3), (0xc0180c03183,6), (0x6180600c0630c0c1830c6183030c60c063018186,20), (0x603186060,5), (0x630c18,3), (0x618c180c603030c0,8), (0x618c3060618c180c603030c0,12), (0x60c31860c0c3183,8), (0xc180c60303,5), (0x606180600c0630c0c1830c6183030c60c063018186,22), (0x1860c03060c0,6), (0x60300c60c,5), (0x180c0c30060300c60c,9), (0x603180c0c30060300c60c,11), (0x603030c18,5)],
  #[(0x600c3060,5), (0x180630618,5), (0xc0180c031830c60,8), (0x300c600606180600c0630c0c1830c6183030c60c063018186,25), (0xc3060618,4), (0xc0c300c0180,6), (0x618000c0,4), (0xc0300603186060,7), (0x630c60,3), (0x1830c600600c3060,8), (0x603180c0c30060300c60c3180,13), (0xc181830c006060,7), (0xc06018c1863003006183,11), (0xc0c3,3), (0x18c060618030180630618,11), (0xc18630c1818630603180c0c30060300c60c318,19)],
  #[(0xc6181830618c3060618c180c603030c0,16), (0x3018186,4), (0x603030c18c180,7), (0xc303060c31860c0c3183,10), (0x18c00c0c300c0180,8), (0x3030c0300603186060,10), (0xc00060,3), (0x18030c181830c006060,10), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,112), (0xc3060618c180c60303,9), (0x6018c00c0c300c0180,10), (0xc0606183,5), (0x603030c18c1800300c600606180600c0630c0c1830c6183030c60c063018186,32), (0x1803018,4), (0xc6000c18,5), (0xc00,2)],
  #[(0x60c30018,4), (0xc06018c1863003006183030618,14), (0x180c031830c600600c3060,11), (0x55555555555555,7), (0x18063003030c0300603186060,13), (0x30181860c60c0,7), (0x3030618000c0,6), (0x1830c60,4), (0x1803018c303060c31860c0c3183,14), (0xc618c,3), (0x603180c0c30060300c60c318018030c18,17), (0xc03060c,4), (0x630c181863,5), (0x63003,3), (0x1860c03030618000c0,9), (0x1818601803018c303060c31860c0c3183,17)],
  #[(0xc600,2), (0x18030c181830c0060603060c0,13), (0x18c060618030180630618c00c,13), (0xc0180c031830c600600c306,12), (0x6018c,4), (0x180c6181830618,7), (0xc0180c6181830618,9), (0x1830006018c00c0c300c0180,12), (0x30181860c60c0018063003030c0300603186060,20), (0x618c1860c03060c0,8), (0xffbb,2), (0x180c0,3), (0xc6181830618c3060618c180c603030c0180c031830c600600c3060,27), (0xc0c300c0180c6181830618,12), (0x181830c00060,6), (0x1800c0606183,7)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .power 26325 52514 17 1 2
private def z0 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s1 : State := .power 26325 52514 19 1 2
private def z1 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s2 : State := .power 26325 52514 23 1 2
private def z2 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s3 : State := .power 26325 52514 29 1 2
private def z3 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s4 : State := .power 26325 52514 31 1 2
private def z4 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s5 : State := .power 26325 52514 37 1 2
private def z5 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s6 : State := .power 26325 52514 41 1 2
private def z6 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s7 : State := .power 26325 52514 43 1 2
private def z7 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s8 : State := .power 26325 52514 47 1 2
private def z8 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s9 : State := .power 26325 52514 53 1 2
private def z9 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s10 : State := .power 26325 52514 59 1 2
private def z10 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s11 : State := .power 26325 52514 61 1 2
private def z11 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s12 : State := .power 26325 52514 67 1 2
private def z12 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s13 : State := .power 26325 52514 71 1 2
private def z13 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s14 : State := .power 26325 52514 73 1 2
private def z14 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s15 : State := .power 26325 52514 79 1 2
private def z15 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s16 : State := .power 26325 52514 83 1 2
private def z16 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s17 : State := .power 26325 52514 89 1 2
private def z17 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s18 : State := .power 26325 52514 97 1 2
private def z18 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s19 : State := .power 26325 52514 101 1 2
private def z19 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s20 : State := .power 26325 52514 103 1 2
private def z20 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s21 : State := .power 26325 52514 107 1 2
private def z21 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s22 : State := .power 26325 52514 109 1 2
private def z22 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s23 : State := .power 26325 52514 113 1 2
private def z23 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s24 : State := .power 26325 52514 127 1 2
private def z24 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s25 : State := .power 26325 52514 131 1 2
private def z25 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s26 : State := .power 26325 52514 137 1 2
private def z26 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s27 : State := .power 26325 52514 139 1 2
private def z27 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s28 : State := .power 26325 52514 149 1 2
private def z28 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s29 : State := .power 26325 52514 151 1 2
private def z29 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s30 : State := .power 26325 52514 157 1 2
private def z30 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s31 : State := .power 26325 52514 163 1 2
private def z31 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s32 : State := .power 26325 52514 167 1 2
private def z32 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s33 : State := .power 26325 52514 173 1 2
private def z33 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s34 : State := .power 26325 52514 179 1 2
private def z34 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s35 : State := .power 26325 52514 181 1 2
private def z35 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s36 : State := .power 26325 52514 191 1 2
private def z36 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s37 : State := .power 26325 52514 193 1 2
private def z37 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s38 : State := .power 26325 52514 197 1 2
private def z38 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s39 : State := .power 26325 52514 199 1 2
private def z39 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s40 : State := .power 26325 52514 211 1 2
private def z40 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s41 : State := .power 26325 52514 223 1 2
private def z41 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s42 : State := .power 26325 52514 227 1 2
private def z42 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s43 : State := .power 26325 52514 229 1 2
private def z43 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s44 : State := .power 26325 52514 233 1 2
private def z44 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s45 : State := .power 26325 52514 239 1 2
private def z45 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s46 : State := .power 26325 52514 241 1 2
private def z46 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s47 : State := .power 26325 52514 251 1 2
private def z47 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s48 : State := .power 26325 52514 257 1 2
private def z48 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s49 : State := .power 26325 52514 263 1 2
private def z49 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s50 : State := .power 26325 52514 269 1 2
private def z50 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s51 : State := .power 26325 52514 271 1 2
private def z51 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s52 : State := .power 26325 52514 277 1 2
private def z52 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s53 : State := .power 26325 52514 281 1 2
private def z53 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s54 : State := .power 26325 52514 283 1 2
private def z54 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s55 : State := .power 26325 52514 293 1 2
private def z55 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s56 : State := .power 26325 52514 307 1 2
private def z56 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s57 : State := .power 26325 52514 311 1 2
private def z57 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s58 : State := .power 26325 52514 313 1 2
private def z58 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s59 : State := .power 26325 52514 317 1 2
private def z59 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s60 : State := .power 26325 52514 331 1 2
private def z60 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s61 : State := .power 26325 52514 337 1 2
private def z61 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s62 : State := .power 26325 52514 347 1 2
private def z62 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s63 : State := .power 26325 52514 349 1 2
private def z63 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s64 : State := .power 26325 52514 353 1 2
private def z64 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s65 : State := .power 26325 52514 359 1 2
private def z65 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s66 : State := .power 26325 52514 367 1 2
private def z66 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s67 : State := .power 26325 52514 373 1 2
private def z67 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s68 : State := .power 26325 52514 379 1 2
private def z68 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s69 : State := .power 26325 52514 383 1 2
private def z69 : Certificate := (decode 4096 (inflate 0 0x0)).1
private def s70 : State := .power 26325 52514 389 1 2
private def z70 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s71 : State := .power 26325 52514 397 1 2
private def z71 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s72 : State := .power 26325 52514 401 1 2
private def z72 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s73 : State := .power 26325 52514 409 1 2
private def z73 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s74 : State := .power 26325 52514 419 1 2
private def z74 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s75 : State := .power 26325 52514 421 1 2
private def z75 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s76 : State := .power 26325 52514 431 1 2
private def z76 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s77 : State := .power 26325 52514 433 1 2
private def z77 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s78 : State := .power 26325 52514 439 1 2
private def z78 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s79 : State := .power 26325 52514 443 1 2
private def z79 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s80 : State := .power 26325 52514 449 1 2
private def z80 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s81 : State := .power 26325 52514 457 1 2
private def z81 : Certificate := (decode 4096 (inflate 55 0xc1e1fb933c5c1101bd88f0600c03e2e307818d870f61b0cf0300dd4250f00c019e2e15e4421ec363a1a3cf084985c19103a18181b603d6cf06841fcc7fa)).1
private def s82 : State := .power 26325 52514 461 1 2
private def z82 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s83 : State := .power 26325 52514 463 1 2
private def z83 : Certificate := (decode 4096 (inflate 70 0x21ede1e434787837ccc19090f424183c3c18000f0fdc99e2e0880dec478300601f17183c0c6c387b0d86781806ea128780600cf170af2210f61b1d0d1e78424c2e0c881d0c0c0db5681678c19847fa)).1
private def s84 : State := .power 26325 52514 467 1 2
private def z84 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s85 : State := .power 26325 52514 479 1 2
private def z85 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s86 : State := .power 26325 52514 487 1 2
private def z86 : Certificate := (decode 4096 (inflate 113 0x306b85180690c546e800db02420f0f061860f0f00e870e8e1be183006b800c3170af00c1e8f001e0c143d89860f004a83c0c3c18036c0909e1e11c78b8579bb3c1828cf170a0006c09180c181b63a022cde00185c280300f226c360a3f1a0f06b81806f9a80ea01b63a19e1750787a98c3a83050e8061b5605188c1745bfa)).1
private def s87 : State := .power 26325 52514 491 1 2
private def z87 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s88 : State := .power 26325 52514 499 1 2
private def z88 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s89 : State := .power 26325 52514 503 1 2
private def z89 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s90 : State := .power 26325 52514 509 1 2
private def z90 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s91 : State := .power 26325 52514 521 1 2
private def z91 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s92 : State := .scan 13767975 27517336 1525 2
private def z92 : Certificate := (decode 4096 (inflate 138 0x780f99bc180c300b85070f6f0f22a78187c03d4b0dd40c6c741800f0f06301d01467800c02e3619e0c79b8e035c0067844986c7430c186c74031807128686e75243c45cf06f00a1d01df1e0c0c2e089b0ea46143a0c3c18033c224de1e434787837ccc19090f424183c3c18000f0fdc99e2e0880dec478300601f17183c0c6c387b0d86781806ea128780600cf170af2210f61b1d0c036ac12c318)).1
private def s93 : State := .power 26325 52514 523 1 2
private def z93 : Certificate := (decode 4096 (inflate 11 0x4b5e0c684c90fa558116873fa)).1
private def s94 : State := .scan 14241825 28462588 2707 2
private def z94 : Certificate := (decode 4096 (inflate 85 0x63f557eed961ed020906437aabf76cb0f6010483182a17ba6d1e3d9a94452341b6a95605062b4dfbf24e4f80300d755e714abcdc8221278ec786f8a5847c192dbc4dcf57982b0e6131af8180cf580410c115c830c02ea80ac0300f801be8106)).1
private def s95 : State := .scan 14241825 28462588 2551 2
private def z95 : Certificate := (decode 4096 (inflate 113 0x13790dda210faa83cab672cb31feee605db2c06aa4b0301e80e29cc677f9daf5169350b2f2c01e6e5cde80c1de0677f9da243063703c14384cbc0c7a5541d56ae4fbf5b0600c697e3500db54ab028316468ff77300c60c9af8621509a2018037554160eaf551fdee60605d34bf160185d4aa82c1d5c2a3fbde403030bd68106)).1
private def s96 : State := .scan 14241825 28462588 1391 2
private def z96 : Certificate := (decode 4096 (inflate 140 0xfd9e36a78378180e806f0624d0e30b80f03060a1d0d1107c2e4cf1700c0073c003c18d166f4dc3c3cbe31d0c301e0180287b103c3c1b9d7ac006f000dd01920f0f2541e1e44ef9210037a961ba918d8678060f2240170a0c1e00950780063060f030f0600dd019278b85060171b0cf030b7470f70b8ac65bd0156ab8fef73000232debcaad169f7eb60c13098c640f7981b3cceff3b47aa6df2ac1a3118)).1
private def s97 : State := .power 26325 52514 541 1 2
private def z97 : Certificate := (decode 4096 (inflate 8 0xa1c25e07d8117853fa)).1
private def s98 : State := .scan 14399775 28777672 2683 2
private def z98 : Certificate := (decode 4096 (inflate 89 0x12ad7fca5b789bc840c060f407150761c9e57f296de26f21033d4ab048321bd55fbb1ea030383aae47cdd2f5c6eaa81c1ea128e0d4a5b789b9ea038a55e6e411093c740037bcc15611f064b6f0033d4060ac3984c6be067a95608608ae41bcab079bf3306)).1
private def s99 : State := .scan 14399775 28777672 2557 2
private def z99 : Certificate := (decode 4096 (inflate 76 0xc6e7e742cbcb0079b9737a14b514bfdba808b30f71f296de26f21036759f00842d89efe76526dfecf557eed96030057b028416948ff7730e2132a26dfc5e0a1c265e067ac0a1060950039ff1601be106063b568167)).1
private def s100 : State := .scan 14399775 28777672 2383 2
private def z100 : Certificate := (decode 4096 (inflate 107 0x552594c89d4c1aeabcc15563d4fbf5b030b74703110a84d1014699cfe64033d4060eae531fdef1ba4cbbc14384cbe9d0c9830dabe3832019efe767c6a1668c81e030383aad7c9f7eb60c00092727c14384cbe9d0c03de60b076aa9dfe768f54f73f3a165e5803cdcb98cf5a059e0c5d4a3fddcc76a9560506)).1
private def s101 : State := .scan 14399775 28777672 1473 2
private def z101 : Certificate := (decode 4096 (inflate 141 0xde0c49a1c61701e060c143a1a220f85c99e2e01800e78007831a2cde9b878797c63a18603c030050f6207878373af5800de001ba03241e1e4a83c3c89df242006f52c375231b0cf00c1e44802e14183c012a0f000c60c1e061e1463d2d9f2ff6ea000723018325a061ee65bacf7f3b0075188861ebe346b3dfcec86cd98000ba0027abda0410ba1c7fbb9810faa8000751033d6810440b3dfcec1bb54abd8)).1
private def s102 : State := .power 26325 52514 547 1 2
private def z102 : Certificate := (decode 4096 (inflate 21 0x306b8d80009b1e2923c9503078374180dbf408317093fa)).1
private def s103 : State := .power 26325 52514 557 1 2
private def z103 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s104 : State := .power 26325 52514 563 1 2
private def z104 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s105 : State := .power 26325 52514 569 1 2
private def z105 : Certificate := (decode 4096 (inflate 1 0xf)).1
private def s106 : State := .power 26325 52514 571 1 2
private def z106 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s107 : State := .scan 15189525 30353092 2647 2
private def z107 : Certificate := (decode 4096 (inflate 85 0x1fcd006dab67831601928186dfc54a00baa0b0755c8e4f77c64bf171093c743d7981c1d872795fca5b140db5601069ea018d37f98181aea5541d599401fcc3d01c52ae6bf4a3c783d05a80628f1e3d40d611f0607af2ab06449eb002b0f60506)).1
private def s108 : State := .scan 15189525 30353092 2551 2
private def z108 : Certificate := (decode 4096 (inflate 67 0x45a9bfdecfce8597961eb150a5600387e18854182bdb3c210003884e40d10ae4e30f48c2d368f1ecd4a228067a95605082b4483006885727187a46169b478f66a500c06ba9550a585183f67)).1
private def s109 : State := .scan 15189525 30353092 2467 2
private def z109 : Certificate := (decode 4096 (inflate 64 0xe3773c310a84d100c01bde60b07852c2980c894a6aa188f4327206885727187a46169b478f66a51149b650f50182c1e14c300003b7f7fe782870997819eb9983420c1d106bd60104)).1
private def s110 : State := .scan 15189525 30353092 2377 2
private def z110 : Certificate := (decode 4096 (inflate 96 0xc477d72d924faf51294d54311e864e40d10ae4e30f48c2d368f1ecd4a22936a1dd7dad5b3c610d330642667788f7ee4d0d88466a77cc149eef8c97e2e21278edc2c060c8cb616c007d9e308385cd8016ed0438193995fd3fbd9f9d0b2f2c01e6e5cde80c95590d0c1f68104)).1
private def s111 : State := .scan 15189525 30353092 2341 2
private def z111 : Certificate := (decode 4096 (inflate 71 0x4b419e7934869d22ab8022b2f87d2261139bc92256ff67aabf76cb01aa92ca644deb40834610168fcfbbb9e1885426880a34ce7e0f2ac1a3086064798d2eb04bbfdf8e7fc6a1668c879558a92ac5eb02)).1
private def s112 : State := .scan 15189525 30353092 2281 2
private def z112 : Certificate := (decode 4096 (inflate 91 0xe352d924faf51294d54311e864e40d10ae4e30f48c2d368f1ecd4a22936a1dd62600af305d501c54957e517fb7507319b4c40d42fffdff9e0a1c265f4eb6d2cdf40b3c61948f7f3b32338975825dfefc73fe350b3464006300af60d183f88ff40003035ebe3)).1
private def s113 : State := .scan 15189525 30353092 2203 2
private def z113 : Certificate := (decode 4096 (inflate 102 0xc1f8e7fc6a1668c802ca0061cddab998c2f51efe764361f1efdc9a1b108cd4ef98293ddf192fc5c424f1db8580c19196c2d8000ba0027a8f2ac1230a547bf9d9320c4cef11efdc9a1b108cd4ef98293ddf192fc5c424f1db8580c19196c2d8000ba000df4082460b0187fbbaa46143b54ab04)).1
private def s114 : State := .scan 15189525 30353092 2137 2
private def z114 : Certificate := (decode 4096 (inflate 95 0x4327206885727187a46169b478f66a51149b50eeb13005f68b09060c0cf79c541e14af211fdef3d4018fabcff8d42cd190059401728e46c7b182d811feeea84362119a9df30527bbe325f8b8849e3b70b0183232d85b000174004f50060a33057b408c1adc7fa98000fb04)).1
private def s115 : State := .scan 15189525 30353092 2017 2
private def z115 : Certificate := (decode 4096 (inflate 98 0x7c9f050e132fa75b71830603021b2701c5e200780e2a14ab7b27dfad8860c2460690ee3e52dbc4de43768843eaa0001d4622188d4c402ea80c0e0f0a5d325fedd434be2206885727187a46169b478f66a51149b50eeb13005f68b09060c0cf7982c1e14ee13bfcec003187e8167)).1
private def s116 : State := .scan 15189525 30353092 1951 2
private def z116 : Certificate := (decode 4096 (inflate 110 0x314eb6e3060c0604364e038be3a41920db54ab083cacff4008d01a85979600f372ef85ae2992968323d1fefc458eaa82c2958c63fbdcc030e5d5aa1668c802ca00b9472377a89c5a5a31754060b0a5b065fedd430c181208849e3b70b0183232d85b000174004f50060a347246188700daa55b3c21ae4f7f3b0fb04)).1
private def s117 : State := .scan 15189525 30353092 1247 2
private def z117 : Certificate := (decode 4096 (inflate 138 0x286003183036c7433c1803747800010930b80070e7831a12f06f0301e015e4a8191661b01e11b07cec3c1895035c75003a0e180170a300c015e0180c3c3c0c00e8f861e0191689b180f036925dfe76895ea33a0c2019ea558215c90bf7dac22a038657e1b3d5ed9cce0bfd032191501c32bf0d9eaf601673282ff50cc8c265b6dc60c180c086c9c0717c7483241b6ad9e0c8967bf9d8006fc120d18)).1
private def s118 : State := .power 26325 52514 577 1 2
private def z118 : Certificate := (decode 4096 (inflate 14 0xf00c84bc0790d6f0f03e558216123fa)).1
private def s119 : State := .power 26325 52514 587 1 2
private def z119 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s120 : State := .power 26325 52514 593 1 2
private def z120 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s121 : State := .power 26325 52514 599 1 2
private def z121 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s122 : State := .scan 15821325 31613428 2617 2
private def z122 : Certificate := (decode 4096 (inflate 70 0x24912b7fb3d47ac541d560c8b67f9f0e7ae660c5601c3e17ece50607b40831625fd9e10181f008368431b9e1018f501c553fe4f52ad9cc150bdd368e036a95608569bf7e49387ac08c03006bbf3306)).1
private def s123 : State := .scan 15821325 31613428 2503 2
private def z123 : Certificate := (decode 4096 (inflate 56 0xee78620de83c2981bf0c47a193903442b938c3d230b4da3c7b352806baa0b0a5600387e107f8e1056bd45aa77cc149eef8c97e2e212760af4ab08b11f60167)).1
private def s124 : State := .scan 15821325 31613428 2437 2
private def z124 : Certificate := (decode 4096 (inflate 54 0x21bfefc73fe2c36ad9e0d088dc421f1efdc9a1b108cd4ef98293ddf192fc5c424f1db806daa558141a1060187ffeffcf00601aea81c1e14ac18000fb04)).1
private def s125 : State := .scan 15821325 31613428 2371 2
private def z125 : Certificate := (decode 4096 (inflate 70 0x19839b4c40d42fffdff9e0a1c265e067ae66305601c26dd68b76821c0c9ccafe9fdecfce85979600e1c6fccc60b0608d8025980884740116a898e2b5df7fca5b789bc840d9d6f2aa0725566ecfb04)).1
private def s126 : State := .scan 15821325 31613428 2311 2
private def z126 : Certificate := (decode 4096 (inflate 93 0x60634ba178f0642667788f7ee4d0d88466a77cc149eef8c97e2e21278edc2c060c8cb616de80c1e4aac0061ed1f9f7773c310a84d100c019b5601048c162173e8efae5b249f5ea2529aa8623d0c9c81a215c9c61e9185a6d1e3d9a944526d941ec0209188d805ebe3)).1
private def s127 : State := .scan 15821325 31613428 2281 2
private def z127 : Certificate := (decode 4096 (inflate 72 0xa577a3a0cf3c9a434e9155c011597c3e913089cde4912b7fb3d55fbb6580d549606002ea82c1e4b1c6046407138dc4aef6eb45bb410e064e657f4fef67e742cbcb0079b973180f0181c1e4ab0600ddab40)).1
private def s128 : State := .scan 15821325 31613428 2221 2
private def z128 : Certificate := (decode 4096 (inflate 76 0xac54b11138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160306465b0b6000232de80e61560095002d55d8f63e35839b4c40d42fffdff9e0a1c265f4e86005d58a83c9560030c185ebe3)).1
private def s129 : State := .scan 15821325 31613428 2161 2
private def z129 : Certificate := (decode 4096 (inflate 86 0xc1808b4ab275f8c80e271b895dedd68b76821c0c9ccafe9fdecfce85979600f372ef85acf58acc2f582ff6ea03bf92c9cca89289f81a19909e46c012cc04423a008b544c715aefbfe52dbc4de43768843eaa0001d0c1aea5540f30ac18185ebe3)).1
private def s130 : State := .scan 15821325 31613428 2137 2
private def z130 : Certificate := (decode 4096 (inflate 101 0x1310c45e539f8ec5e61839f477d72d924faf51294d54311e864e40d10ae4e30f48c2d368f1ecd4a22936a1dd62600bec3cc6d5a0412c2f107bf9d8300049b2732a24a27e0686642791b004b301108e8022d5131c56bbeff94b6f13790dda210faa800075188861eb67b0a441efe760183f40)).1
private def s131 : State := .scan 15821325 31613428 2083 2
private def z131 : Certificate := (decode 4096 (inflate 71 0x5aabb1ec7c6b07369881a85fffbff3c14384cbe9d6dc60c180c08686dab99b095c983f7dac18d168e062e56f306721368fcfbbb9e1885426880a34ce7f329b8325a0603aaa0b9859285feddb131dab99)).1
private def s132 : State := .scan 15821325 31613428 2011 2
private def z132 : Certificate := (decode 4096 (inflate 99 0x4ba178f0642667788f7ee4d0d88466a77cc149eef8c97e2e21278edc2c060c8cb616c0005d0013d401828d1c0f5e7150792ab4487f7b980311d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b2998594c2e22336ac02cf068c2e11efe7644ef9210037cab04)).1
private def s133 : State := .scan 15821325 31613428 1987 2
private def z133 : Certificate := (decode 4096 (inflate 81 0x12d1846c012cc04423a008b544c715aefbfe52dbc4de43768843eaa0001d4622188d4c625190db56016783460bc287fbb9814a84dbad16ed0438193995fd3fbd9f9d0b2f2c01e6e5df0b5c53252defbd6cf068c3f11efe764a83f40)).1
private def s134 : State := .scan 15821325 31613428 1933 2
private def z134 : Certificate := (decode 4096 (inflate 66 0x3cddcf0c42a1344051a673f994dc192d0348401900c4322a3df1c1a306631fea3deeee78621509a2028d339fcca6e0c9681a4200c8062180600ba9550583c955af43fbdcc00060a1dab99)).1
private def s135 : State := .scan 15821325 31613428 1861 2
private def z135 : Certificate := (decode 4096 (inflate 103 0xc31eff94b6f13790dda210faa800075188862353189466980c8cd28f57982c9566097fb750060ea7f3c14384cbe9d6dc60c180c086c9c0717c7483241b6ad9e305b023fddcc300577dff296de26f21bb4421f550000ea3110c46a63128cd301919a51ea038a92ac012ff6ea1a5f360037cab04)).1
private def s136 : State := .scan 15821325 31613428 1783 2
private def z136 : Certificate := (decode 4096 (inflate 94 0x3e742cbcb0079b977c2d714c94b4191e8ff7e2346bf3029e7abcc160f0a5faa5fedd430c00da7d2fc6a1668c802ca00b9472377a89c5a5a30b1e1d80de92aaca49f7eb62490efe782870997d3adb8c18301810d9380e2f8e904fb2c336af8e305a523fddd5203b54ab04)).1
private def s137 : State := .scan 15821325 31613428 1747 2
private def z137 : Certificate := (decode 4096 (inflate 103 0x48aafaeab542cd190059401728e46ef5138b4b46163c3b0181178c9bcab0283420ac631fbed612ef050e132fa75b71830603021b2701c5f1d209f65a5200e41ea030383c2956a14fbf5b030f0c42a1344051a673f994dc192d0348401900c4322a038657e1b3d5e9560906841599a3f7dac5eb02)).1
private def s138 : State := .scan 15821325 31613428 1597 2
private def z138 : Certificate := (decode 4096 (inflate 126 0x61b6ab615efe760c36b19304c259118cca0de55b39ac97fa004ca3e3000432590b600de038a5b895fedd403022f8e904fb2d2900722980686c741aea554160eab3417dfad8187c0075188862353189466980c8ce830915f4c5a64f52ac0a105a6e3fddd3a924500d54965330b2985cce20638f4c27f1d9080e29309d454f579c542976597fb7500c063b560106)).1
private def s139 : State := .power 26325 52514 601 1 2
private def z139 : Certificate := (decode 4096 (inflate 59 0xd8678304d11f1506b8060f0b0180f06060af0f19d0c499e2e15e0c01ae3600026c78a48f2540c1e0dd0603601bf1b10183c0790f61d3c18076ad02cf068416583fa)).1
private def s140 : State := .scan 15979275 31928512 2617 2
private def z140 : Certificate := (decode 4096 (inflate 77 0x1803442b938c3d230b4da3c783d0182c1d560c8b67f9f216ae660c80630627dd9e10181f40831581913c269f4a014f2aa0eb06342745a61e956cf3d4031a6fb20618dab4082182a17ba6d1cf50555cd4003d2b03e0506)).1
private def s141 : State := .scan 15979275 31928512 2503 2
private def z141 : Certificate := (decode 4096 (inflate 48 0xa846feffcf006dab40b3c20b1db8b537fbd9f9d09ebe38418261139bc92256ff67aa12c36ae661060880c3dff2968307b08b11f60167)).1
private def s142 : State := .scan 15979275 31928512 2437 2
private def z142 : Certificate := (decode 4096 (inflate 70 0x213788f7ee4d0d88466a77cc149eef8c97e2e21278edc2126fa04120d088dc421f1efdc9a1b108cd4ef98293ddf192fc5c424f1db806daa558141a1060187ffeffcf00601aea81c1e14ac18000fb04)).1
private def s143 : State := .scan 15979275 31928512 2371 2
private def z143 : Certificate := (decode 4096 (inflate 70 0x19839b4c40d42fffdff9e0a1c265e067ae66305601c26dd68b76821c0c9ccafe9fdecfce85979600e1c6fccc60b0608d8025980884740116a898e2b5df7fca5b789bc840d9d6f2aa0725566ecfb04)).1
private def s144 : State := .scan 15979275 31928512 2311 2
private def z144 : Certificate := (decode 4096 (inflate 87 0x63073e8efae5b249f5ea2529aa8623d0c9c81a215c9c61e9185a6d1e3d9a944526d43ba819eb0083461019299c6b07369881a85fffbff3c14384cbc0c7a80c164aab90c4aef6eb45bb410e064e657f4fef67e742cbcb0070e37c0209188d805ebe3)).1
private def s145 : State := .scan 15979275 31928512 2281 2
private def z145 : Certificate := (decode 4096 (inflate 69 0x15f8c80e271b895dedd68b76821c0c9ccafe9fdecfce85979600f372e633d733068c20e1d3f03433213c8d8025980884740116a898e2b5df7fca5b789bc86ed1087b051aea81c1e4ab0600ddab40)).1
private def s146 : State := .scan 15979275 31928512 2221 2
private def z146 : Certificate := (decode 4096 (inflate 72 0xac54b11138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160306465b0b60000628780e6159320c4c29f42b6d564f38975825dfefc73fe350b34643d8a83c9560030c185ebe3)).1
private def s147 : State := .scan 15979275 31928512 2161 2
private def z147 : Certificate := (decode 4096 (inflate 73 0x14c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd19005941e55b3d8501dfc964e6544944fc0d0cc84f2360096602211d0045aa2638ad77dff296de26f21bb4421f550000c300d7540f30ac18185ebe3)).1
private def s148 : State := .scan 15979275 31928512 2137 2
private def z148 : Certificate := (decode 4096 (inflate 84 0x18622912c045a5593afc6407138dc4aef6eb45bb410e064e657f4fef67e742cbcb0079b977c2d60c06ba95507cc2b06114896022d2ac9d7e320389c6e2577b75a2dda087032732bfa7f7b3f3a165e5803cdcbbe16b3d5e71598560183f40)).1
private def s149 : State := .scan 15979275 31928512 2083 2
private def z149 : Certificate := (decode 4096 (inflate 74 0x29927a94f6c54fa15b6ab279c4bac12eff7e39ff1a859a3200b280187376ac02cf613ba0ff50cc8d058115cd67ed55d8f63e35839b4c40d42fffdff9e0a1c265f4eb6e3060c063c060f985d905feddb131dab99)).1
private def s150 : State := .scan 15979275 31928512 2011 2
private def z150 : Certificate := (decode 4096 (inflate 86 0x2b95f8c80e271b895dedd68b76821c0c9ccafe9fdecfce85979600f372ef85ae299296831eb04b0bcc1efe7664ebf1901c4e3712bbdbad16ed0438193995fd3fbd9f9d0b2f2c01e6e5df0b5c53252d063d4ab04b0b8c1efe7644ef9210037cab04)).1
private def s151 : State := .scan 15979275 31928512 1987 2
private def z151 : Certificate := (decode 4096 (inflate 98 0x27d138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160306465b0b60002e8009ea00c1468e07a0303cc2b5707f7b9821ac3ef47419e7934869d22ab8022b2f87d2261139bc92256ff67aabf76cb01aa92ca6616530b9980dabe3b0a9c1efe764a83f40)).1
private def s152 : State := .scan 15979275 31928512 1933 2
private def z152 : Certificate := (decode 4096 (inflate 101 0x10bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160306465b0b60002e8009ea00c1468e48c310e3d40730b348bfdbb62c1cfa3beb96c927d7a894a6aa188f4327206885727187a46169b478f66a51149b50eeb13005f68b099743be06781e615ec43fbdcc00060a1dab99)).1
private def s153 : State := .scan 15979275 31928512 1867 2
private def z153 : Certificate := (decode 4096 (inflate 74 0x38ddcf0c42a1344051a673f994dc192d0348401900c4322a03860606eaa82c1e4aab2587dfad8300c38ddcf0c42a1344051a673f994dc192d0348401900c4322a03860606f7982c1e4aec63bfced4bb000cfb04)).1
private def s154 : State := .scan 15979275 31928512 1831 2
private def z154 : Certificate := (decode 4096 (inflate 73 0x10fa44c227379244adfecf557eed9603552594cc2ca617338818e3d309fc741f4083461ce8f7f3b31d0e064e657f4fef67e742cbcb0079b977c2d714c94b4191e8ff7e234630af609068c15dac3f7dac5eb02)).1
private def s155 : State := .scan 15979275 31928512 1777 2
private def z155 : Certificate := (decode 4096 (inflate 113 0x3c149eef8c97e2e21278edc2c060c8cb616c0005d0013d401828d1c918621c009d50a170f3795609185513dfcec8f063a7f296de26f21bb4421f550000ea3110c46a63128cd301919d06100cf580412309227bf9d919fef67e742cbcb0079b977c2d714c94b4191e8ff7e2346bf301860fa059e30c427bf9d80600a1dab99)).1
private def s156 : State := .scan 15979275 31928512 1723 2
private def z156 : Certificate := (decode 4096 (inflate 102 0x3590ca750b2f2c01e6e5df0b5c53252d0647a3fdf88d1afcc0b944d8c0143c071507852adac9f7eb6229eaafddb2c06aa4b2998594c2e671031c7a613f8ec84071403aaa4aab5927dfad888ee7e742cbcb0079b977c2d714c94b4191e8ff7e2346bf3029e01754064aab3127dfad81801dab99)).1
private def s157 : State := .scan 15979275 31928512 1621 2
private def z157 : Certificate := (decode 4096 (inflate 117 0x38be3a413ecb4a401c8a601a1b1d861eaf38a83b102eff3b47a39230c438013aa142e8b328f8c0010c9642d80f52ac20ae7f1fbed614c8f802e8009ea00c1468e48c310e004ea850ba2cca3e3000431828fb3c2152cf7f3b0313f885db2c06aa4b2998594c2e671031c7a613f8ec840714984ea2a015ef8e0d084a33dfceca08ddab67)).1
private def s158 : State := .power 26325 52514 607 1 2
private def z158 : Certificate := (decode 4096 (inflate 92 0x1e5f18678304d11f1506b8060f084985c10f60af0f19d0c499e2e15e0c01ae3600026c78a48f2540c1e0dd0603601bf1b10183c0792730476190f8f98c3d05558b8befd6c182515f86cf50003a3e3a57429fb0c00de80c0e0eba62bfdba86c69f4ab028c16883fa)).1
private def s159 : State := .scan 16137225 32243596 2593 2
private def z159 : Certificate := (decode 4096 (inflate 78 0xc1b3d300c02ea5562a0eb001c4061b4e7c85aa5582418ac188aeaf4c0303c06070755c5c61b8e7301ea55831625fd9d9030c6d5a059d0c308e18f7c315ed9d0dbe18af6810430542f60600af7c66094b000eaa61b573306)).1
private def s160 : State := .scan 16137225 32243596 2473 2
private def z160 : Certificate := (decode 4096 (inflate 59 0x4562d5131c56bbeff94b6f1373d5e60f0a560c0017a9ccafe9fdecfce84015ed02cf08400300d9aed7f0c0de80c0e14b000577dff296c5036d52ac0a10808b37e8167)).1
private def s161 : State := .scan 16137225 32243596 2383 2
private def z161 : Certificate := (decode 4096 (inflate 74 0x2660c84ccef11efdc9a1b108cd4ef98293ddf192fc5c424f1db8580c03781c95611b004b00109bc47bf72686c423353be60a4f77c64bf171093c76e01b6a9560906842181916e3773c3106f40e0f0a561f68104)).1
private def s162 : State := .scan 16137225 32243596 2347 2
private def z162 : Certificate := (decode 4096 (inflate 63 0x46bcf2690d3a4557004565f0fa44c227379244adfecf557eed96030057b00824610c0c8f31a5d60977fbf1cff8b00c2ea5540e4aab8beefdddcf0c42a1344037a072555835eb02)).1
private def s163 : State := .scan 16137225 32243596 2293 2
private def z163 : Certificate := (decode 4096 (inflate 76 0xc0802171d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b0f50383c9561468f63e35839b4c40d42fffdff9e0a1c265e063d4071525560030f68fcfbbb9e1885426880600def30592b1dab99)).1
private def s164 : State := .scan 16137225 32243596 2251 2
private def z164 : Certificate := (decode 4096 (inflate 72 0xc53e856daac9e712eb04bbfdf8e7fc6a16618a05d50182c1e4aab004a8011d8bcc3073e8efae5b249f5ea2529aa8623d0c9c81a215c9c61e9185a6d1e3d9a944526d43ba819ea558141a3056061f4ab02)).1
private def s165 : State := .scan 16137225 32243596 2203 2
private def z165 : Certificate := (decode 4096 (inflate 54 0x30f9fb55763d8f8d60e6d310350bfff7fe782870997d3a193061b56056143032f53db153e856daac9e712eb04bbfdf8e7fc6a1668c81f30ab004a83f99)).1
private def s166 : State := .scan 16137225 32243596 2143 2
private def z166 : Certificate := (decode 4096 (inflate 105 0x603045a62188bca73f1d8bcc3073e8efae5b249f5ea2529aa8623d0c9c81a215c9c61e9185a6d1e3d9a944526d43bac4c015e60baa038acc2b22b16988622f29cfc762f30c1cfa3beb96c927d7a894a6aa188f4327206885727187a46169b478f66a51149b50eeb13004306037bcc1730ac89005ebe3)).1
private def s167 : State := .scan 16137225 32243596 2113 2
private def z167 : Certificate := (decode 4096 (inflate 94 0x311d978631d26c9cca89289f81a19909e46c012cc04423a008b544c715aefbfe52dbc4de43768843eaa0001d46221b6ac0bb0588bc4c3018c749b2732a24a27e0686642791b004b301108e8022d5131c56bbeff94b6f13790dda210faa80007513d5e71598560ddab40)).1
private def s168 : State := .scan 16137225 32243596 2017 2
private def z168 : Certificate := (decode 4096 (inflate 101 0x14c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd190059401728e46c7b40ec2781efe7644ef9210030f2a6388d40c116988622f29cfc762f30c1cfa3beb96c927d7a894a6aa188f4327206885727187a46169b478f66a51149b50eeb13005f61e636ae67b056180fdf6b063459bf67)).1
private def s169 : State := .scan 16137225 32243596 1993 2
private def z169 : Certificate := (decode 4096 (inflate 71 0x49ea53db153e856daac9e712eb04bbfdf8e7fc6a1668c802ca00b9472363da059ec25a483fddcc387d324f529ed8a9f42b6d564f38975825dfefc73fe350b34640165005ca391b1ec03b07f41fe83f40)).1
private def s170 : State := .scan 16137225 32243596 1951 2
private def z170 : Certificate := (decode 4096 (inflate 105 0xcc444e24c69742f1e0c84ccef11efdc9a1b108cd4ef98293ddf192fc5c424f1db8580c19196c2d8000ba0027a803051a39230c03e0167b09d187fa0046b2d320c06305de8e833cf2690d3a4557004565f0fa44c227379244adfecf557eed9603552594cc2ca6171119b560167b0ae41efe761f4ab02)).1
private def s171 : State := .scan 16137225 32243596 1873 2
private def z171 : Certificate := (decode 4096 (inflate 85 0x13c8d8025980884740116a898e2b5df7fca5b789bc86ed1087d540003a8c44311a98c4a334c060c51e5581585788f7f3b28356034d8c19c84da3f3eeee78621509a2028d339fcca6e0c9681a4200c806218067ad02096138b0ff4001bb54ab04)).1
private def s172 : State := .scan 16137225 32243596 1861 2
private def z172 : Certificate := (decode 4096 (inflate 66 0x263369881a85fffbff3c14384cbe9d6dc60c180c086c9c0717c74801f40b097c50ff77303f3eeee78621509a2028d339fcca6e0c9681a4200c8062191501830c6d5a0584d0a3fd035ea55)).1
private def s173 : State := .scan 16137225 32243596 1801 2
private def z173 : Certificate := (decode 4096 (inflate 79 0x45aa2638ad77dff296de26f21bb4421f550000ea3110c46a63128cd301919d0611eb008241a30573b0fdf6b00c48e1606a17ffeffcf050e132fa75b71830603021b2701c5f1d20c906daa55b3c1a3057030fdf6b001805ebe3)).1
private def s174 : State := .scan 16137225 32243596 1777 2
private def z174 : Certificate := (decode 4096 (inflate 73 0x11bfbff3c14384cbe9d6dc60c180c086c9c0717c74827c069d8de030383c9558bc3fbdcc153a44c227379244adfecf557eed9603552594cc2ca617338818e3d309fc764203060f7c7068c16d70ff774e83f40)).1
private def s175 : State := .scan 16137225 32243596 1723 2
private def z175 : Certificate := (decode 4096 (inflate 99 0x74fe52dbc4de43768843eaa0001d4622188d4c62519a603233a0c2457d20fb3c60b0647fbbaa060e2ff3c14384cbe9d6dc60c180c086c9c0717c74827c069d8de038a92ab1447f7b980c7d5e7fc6a1668c802ca00b9472377a89c5a5a30b1e1d80debce2a4aab3827dfad81801dab99)).1
private def s176 : State := .scan 16137225 32243596 1627 2
private def z176 : Certificate := (decode 4096 (inflate 108 0xa34ce7f329b8325a0690803201886454070cafc367a8001d1f1d2ba11be01068415cb63f7dac0311ee5d5aa1668c802ca00b9472377a89c5a5a30b1e1d80c08bc64c1306f4060b07852bd0c7f7b9827400e6e97e350b34640165005ca391bbd44e2d2d1858f0ec06045e32601ec0a30572a8fdf6b063459bf67)).1
private def s177 : State := .scan 16137225 32243596 1505 2
private def z177 : Certificate := (decode 4096 (inflate 126 0xd0e95d0a7ec39900c301ebcc15ba977f9d801136343800639b1818d2d8b81862ea83abc527f7bd2a2a00904fb2d2900722980686c76190f0c37af30583ab8227f7bcf50c0001c53252d0647a3fdf88d1afcc0b944d8d0e0018e6c60630057be38416178ff7730e2768965330b2985cce20638f4c27f1d9080e29309d4562f098d86dab06842f99efe761f68167)).1
private def s178 : State := .power 26325 52514 613 1 2
private def z178 : Certificate := (decode 4096 (inflate 52 0xdb00df157837ac0638e00cf00c1e4d8f01e849bc3dfb89b05787837c90f0f0004840c1e8f0601f8d07835c0c07806d870f63b5609068416903fa)).1
private def s179 : State := .power 26325 52514 617 1 2
private def z179 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s180 : State := .power 26325 52514 619 1 2
private def z180 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s181 : State := .scan 16611075 33188848 2557 2
private def z181 : Certificate := (decode 4096 (inflate 88 0x60466a77cc149eef8c97e2c00c1752aa14b089063fbd9e11eaf30583ac00710186d39ef5f1c18b0600c4c3a76b871be010640318313eec83002875562b0d87a46147b408268431b9060051f049ea018d37060051fe32c4bed21e5540ea11b6a9560906)).1
private def s182 : State := .scan 16611075 33188848 2467 2
private def z182 : Certificate := (decode 4096 (inflate 65 0x10f8f7ee4d0d88466a77cc149eef8c97e2e212760af60d082b45a1c0c9ccafe9fdecfcc0c0d755e7150a560c0017a9ccafe9fdecfcc3d7982c2961fb93456bbeff907a030a561f68104)).1
private def s183 : State := .scan 16611075 33188848 2377 2
private def z183 : Certificate := (decode 4096 (inflate 60 0xc1cda6206a17ffeffcf00601aea92ab2536eb45bb410e064e657f4fef67e742912f6816783421070b9b002dda087032732bfa7f7b3f3a107a030383c29590d0c1f68104)).1
private def s184 : State := .scan 16611075 33188848 2341 2
private def z184 : Certificate := (decode 4096 (inflate 43 0xc2d1f9f7773c310a83057be38c202d1f9f7773c310a83057b998c46ef5839b4c40d42fffdff9e00c035d4aa92ac5eb02)).1
private def s185 : State := .scan 16611075 33188848 2281 2
private def z185 : Certificate := (decode 4096 (inflate 106 0x27d138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160300c01aea5541e4aab03604010b8e833cf2690d3a4557004565f0fa44c227379244adfecf557eed96030057b068c158311503433213c8d8025980884740116a898e2b5df7fca5b789bc86ec7ac5495560003035ebe3)).1
private def s186 : State := .scan 16611075 33188848 2221 2
private def z186 : Certificate := (decode 4096 (inflate 66 0x33f6aaec7b1f1ac1cda6206a17ffeffcf050e132fa7035d4aac541e4b529460bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c0600a7a030383c9560030c185ebe3)).1
private def s187 : State := .scan 16611075 33188848 2161 2
private def z187 : Certificate := (decode 4096 (inflate 89 0x116988622f29cfc762f30c1cfa3beb96c927d7a894a6aa188f4327206885727187a46169b478f66a51149b50eebed6af8ec280efe4b2732a24a27e0686642791b004b301108e8022d5131c56bbeff94b6f13790dda210f60a35d579c541e4aac18185ebe3)).1
private def s188 : State := .scan 16611075 33188848 2137 2
private def z188 : Certificate := (decode 4096 (inflate 82 0x282c08ae6b3f6aaec7b1f1ac1cda6206a17ffeffcf050e132fa743260c36ad9ec37e3045a62188bca73f1d8bcc3073e8efae5b249f5ea2529aa8623d0c9c81a215c9c61e9185a6d1e3d9a944526d43bac4ef461755e60b98560183f40)).1
private def s189 : State := .scan 16611075 33188848 2083 2
private def z189 : Certificate := (decode 4096 (inflate 91 0x18e1d3f95d7a1d2d8a4c83018c177a3a0cf3c9a434e9155c011597c3e913089cde4912b7fb3d55fbb6580d549653227537ae67b1200343a193a8a44b01169564ebf1901c4e3712bbdbad16ed0438193995fd3fbd9f9d0b2f2c01e6e5df08b819ebd8b131dab99)).1
private def s190 : State := .scan 16611075 33188848 2011 2
private def z190 : Certificate := (decode 4096 (inflate 89 0x38b81a92c0954bfdb3801c5a9927a94f6c54fa15b6ab279c4bac12eff7e39ff1a859a3200b280187376ac0231182c45c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd1900594014f0f2aa4b255644ef9210037cab04)).1
private def s191 : State := .scan 16611075 33188848 1987 2
private def z191 : Certificate := (decode 4096 (inflate 92 0x9120e2e06a4b02552ff6ce00716a649ea53db153e856daac9e712eb04bbfdf8e7fc6a1668c802ca00b9470dfe38c461e6df7dac0314f91d0e1d1ce459316068a8c23d34b15cade60ce426d1f9f7773c310a84d1014699cfe6537064b40c075540e4b25564a83f40)).1
private def s192 : State := .scan 16611075 33188848 1933 2
private def z192 : Certificate := (decode 4096 (inflate 115 0x427d34d9903282c08ae6b3f6aaec7b1f1ac1cda6206a17ffeffcf050e132fa75b71830603021b0f6795631183200ff51e60062171363604006388d40c116988622f29cfc762f30c1cfa3beb96c927d7a894a6aa188f4327206885727187a46169b478f66a51149b50eeb13005f68b09060c0cf7992c95565f5fbdcc00060a1dab99)).1
private def s193 : State := .scan 16611075 33188848 1867 2
private def z193 : Certificate := (decode 4096 (inflate 125 0x14b3045a62188bca73f1d8bcc3073e8efae5b249f5ea2529aa8623d0c9c81a215c9c61e9185a6d1e3d9a944526d43bac4c017da2c265d0ef819d558a83e6166417fb750d11a81822d310c45e539f8ec5e61839f477d72d924faf51294d54311e864e40d10ae4e30f48c2d368f1ecd4a22936a1dd62600bed16132e877c0cf01c541f30e503bfced4bb000cfb04)).1
private def s194 : State := .scan 16611075 33188848 1831 2
private def z194 : Certificate := (decode 4096 (inflate 108 0x96c5264180c60bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b2998594c2e671031c78007a554160f985d085feddb15c21d2d8a4c83018c177a3a0cf3c9a434e9155c011597c3e913089cde4912b7fb3d55fbb6580d54965330b2985cce20638f03cab67ec158303f7dac5eb02)).1
private def s195 : State := .scan 16611075 33188848 1783 2
private def z195 : Certificate := (decode 4096 (inflate 91 0x60bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b2998594c2e671031c7a613f8ebd605d86583dfcec8c8327b62a7d0adb5593ce25d60977fbf1cff8d42cd190059401728e46ef5138b4b7221b6ae67b0575a0fdf6b00c0183f99)).1
private def s196 : State := .scan 16611075 33188848 1753 2
private def z196 : Certificate := (decode 4096 (inflate 80 0x1863e35839b4c40d42fffdff9e0a1c265f4eb6e3060c0604364e038be3a413e1ec02cf612ba087efb58182212caec7b1f1ac1cda6206a17ffeffcf050e132fa75b71830603021b2701c5f1d20c906dab00ec16d60ff7731dab40)).1
private def s197 : State := .scan 16611075 33188848 1723 2
private def z197 : Certificate := (decode 4096 (inflate 93 0x138975825dfefc73fe350b34640165005ca391bbd44e2d2d1858f0ec06f5e60b98559e43efd6c45224c69742f1e0c84ccef11efdc9a1b108cd4ef98293ddf192fc5c424f1db8580c19196c2d8000ba0027a803051a39230c438013aa142c306fec16110ff7731dab40)).1
private def s198 : State := .scan 16611075 33188848 1657 2
private def z198 : Certificate := (decode 4096 (inflate 88 0x644a53550c47a193903442b938c3d230b4da3c7b35288a4da877589802fb4584cba1cc6894798d21924e6992ac88f6c256470fdf6b09000001eeee78621509a2028d339fcca6e0c9681a4200c8062191501c32bf0d9eaf605612f3a1feee9d490fb04)).1
private def s199 : State := .scan 16611075 33188848 1621 2
private def z199 : Certificate := (decode 4096 (inflate 81 0x30c7bfe52dbc4de43768843eaa0001d4622188d4c62519a603233a0c2457d3160037a0b0792aad609f7eb629bfdecfce85979600f372ef85ae2992968323d1fefc468d7e605ca26c687000df008241a3056608fdf6b00c005eb02)).1
private def s200 : State := .scan 16611075 33188848 1543 2
private def z200 : Certificate := (decode 4096 (inflate 127 0x53a85979600f372ef85ae2992968323d1fefc468d7e605ca26c687000c7363031a5a015ed0230577e8fdf6b08dcd7c310a84d1014699cfe6537064b40d2100640310c8a80e195f86cf50003a3e3a57423180dab0082460b8d47fbba9fdfb7fb3d55fbb6580d54965330b2985cce20638f4c27f1d9080e29309d4562e181bc060f2555ad13efd6c1818c181bb54ab04)).1
private def s201 : State := .scan 16611075 33188848 1453 2
private def z201 : Certificate := (decode 4096 (inflate 133 0x11d9080e29309d4562f098d86223138fc3234036ad02cf06530bdfceca600e2f8e904fb2d2900722980686c76190f8fcfe32f5ccc20b8827fbb9813d401828d1c918621c009d50a17459947c6000864b21746604658c07bcc1614fd73bfcec189366c3110a84d1014699cfe6537064b40d2100640310c8a80e195f86cf50003a3e3a57429fb0c00de80e2a0f0a56298fef7301f68104)).1
private def s202 : State := .power 26325 52514 631 1 2
private def z202 : Certificate := (decode 4096 (inflate 92 0x3a02367806b81806f00af2f8c33c182688f8a835c03078424c2e03c18182bc3c674312678b85783006b8d80009b1e2931306592331f85800c2ea556297ee57fb750c308e4a580c08bc64c13096446332831c5e65126003ecf062e049feee619f609068415c3dfa)).1
private def s203 : State := .power 26325 52514 641 1 2
private def z203 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s204 : State := .scan 16926975 33819016 2557 2
private def z204 : Certificate := (decode 4096 (inflate 80 0xaefbf9cc7bce2a0eac9845653c7d8448600d754160ec0927dbb20c00a1ef307558322d9fd8000c2eabce29601861c498727bbe3062eac561b0f48c29ea030555e36640c89860306175406074f8bce4f4aa81ab3280f801bf3306)).1
private def s205 : State := .scan 16926975 33819016 2467 2
private def z205 : Certificate := (decode 4096 (inflate 54 0x25a008b544c715aefbfe4075562a14ab87443b9a601805d58a852c180008f54e913089cde4912b7fb394181ec121058edc5a9bfdecf08f50a561f68104)).1
private def s206 : State := .scan 16926975 33819016 2377 2
private def z206 : Certificate := (decode 4096 (inflate 65 0x18f0642667788f7ee4d0d88466a77cc149eef8c97e2e21278e8006f79c541e14c398cda6206a17ffeffcd006daa55b3c1a1058185ba390b0350bfff7fe181bd0383c29590d0c1f68104)).1
private def s207 : State := .scan 16926975 33819016 2341 2
private def z207 : Certificate := (decode 4096 (inflate 66 0x25a0cf3c9a434e9155c011597c3e913089cde4912b7fb3d55f03019eb028c202d1f9f7773c3106f5e64aac86cb4611b004b301108e8022d5131c56bbeff94b6f0033d5e71507852c5eb02)).1
private def s208 : State := .scan 16926975 33819016 2281 2
private def z208 : Certificate := (decode 4096 (inflate 60 0xb1e721368fcfbbb9e188542688783c955818aec7b1f1ac1cda6206a17ffeffcf006216375562a4ab0a347b1f1ac1cda6206a17ffeffcf00601aea82c95560003035ebe3)).1
private def s209 : State := .scan 16926975 33819016 2221 2
private def z209 : Certificate := (decode 4096 (inflate 53 0x19fb55763d8f8d60e6d310350bfff7fe782870997819ea558241a30588b8c0016f306721368fcfbbb9e1885426880600de030383c9560030c185ebe3)).1
private def s210 : State := .scan 16926975 33819016 2161 2
private def z210 : Certificate := (decode 4096 (inflate 64 0x1847a6962b95bcc19c84da3f3eeee78621509a2028d33319e95503cc3022b218b4ab275f8c80e271b895dedd68b76821c0c9ccafe9fdecfce85979600e1c67c541e4aac18185ebe3)).1
private def s211 : State := .scan 16926975 33819016 2137 2
private def z211 : Certificate := (decode 4096 (inflate 74 0x2bd0e96c5264180c60bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b03001754060b9861c418115cd67ed55d8f63e35839b4c40d42fffdff9e0a1c265f4e861ea0b98560183f40)).1
private def s212 : State := .scan 16926975 33819016 2083 2
private def z212 : Certificate := (decode 4096 (inflate 101 0x30c5762f47cbf7e5c60ac54b11138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160306465b0b6000232de81c1f313a06458311d978631d26c9cca89289f81a19909e46c012cc04423a008b544c715aefbfe52dbc4de43768843eaa001ec02cf61b131dab99)).1
private def s213 : State := .scan 16926975 33819016 2011 2
private def z213 : Certificate := (decode 4096 (inflate 108 0xc4306123a6d0632188ecbc318e9364e6544944fc0d0cc84f2360096602211d0045aa2638ad77dff296de26f21bb4421f550000ea3110db54ab188c182277c90cca971f864ea2912c045a5593afc6407138dc4aef6eb45bb410e064e657f4fef67e742cbcb0079b977c2d60c06baa4b255644ef9210037cab04)).1
private def s214 : State := .scan 16926975 33819016 1987 2
private def z214 : Certificate := (decode 4096 (inflate 108 0x968c1818601c4a1a189d5762f47cbf7e5c60ac54b11138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160306465b0b60002e8009ea3cab028c460b00cb645c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd1900594014f0f40e4b25564a83f40)).1
private def s215 : State := .scan 16926975 33819016 1933 2
private def z215 : Certificate := (decode 4096 (inflate 100 0xce4fa9f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eeee78621509a2028d339fcca6e0c9681a4200933d681678c460e4777f3b31d89b645c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd190059401728e1bcab678c460c00060a1dab99)).1
private def s216 : State := .scan 16926975 33819016 1867 2
private def z216 : Certificate := (decode 4096 (inflate 127 0x62183091d3683190c4765e18c749b2732a24a27e0686642791b004b301108e8022d5131c56bbeff94b6f13790dda210faa800075188862353100baa0b2592aecf6ff3b062170c1848e9b418c8623b2f0c63a4d9399512513f03433213c8d8025980884740116a898e2b5df7fca5b789bc86ed1087d540003a8c44311a98805d4aa82c964ab93dbfced4bb000cfb04)).1
private def s217 : State := .scan 16926975 33819016 1831 2
private def z217 : Certificate := (decode 4096 (inflate 111 0x427d34d9903282c08ae6b3f6aaec7b1f1ac1cda6206a17ffeffcf050e132fa75b71830603021b2701c5c00cff1c62305e003fddd52004306123a6d0632188ecbc318e9364e6544944fc0d0cc84f2360096602211d0045aa2638ad77dff296de26f21bb4421f550000ea3110c46a63128cbd681048c4610edf7dac5eb02)).1
private def s218 : State := .scan 16926975 33819016 1783 2
private def z218 : Certificate := (decode 4096 (inflate 116 0xc581a2a308f4d2c572b79833909b47e7dddcf0c42a1344051a673f994dc192d0348401900c4322a030618dab408c461c40f7f3b2335d8bd1f2fdf97182b152c444e24c69742f1e0c84ccef11efdc9a1b108cd4ef98293ddf192fc5c424f1db8580c19196c2d8000ba0027a803051a39230c43806d5814623056680fdf6b00c0183f99)).1
private def s219 : State := .scan 16926975 33819016 1753 2
private def z219 : Certificate := (decode 4096 (inflate 111 0x45a62188bca73f1d8bcc3073e8efae5b249f5ea2529aa8623d0c9c81a215c9c61e9185a6d1e3d9a944526d43bac4c017da2c265d0e6344a3cc690835d579c541f30ab4e07dfad8184c8194160457359fb55763d8f8d60e6d310350bfff7fe782870997d3adb8c18301810d9380e2f8e9003e81188c17c40ff7731dab40)).1
private def s220 : State := .scan 16926975 33819016 1723 2
private def z220 : Certificate := (decode 4096 (inflate 109 0x6030562a58889c498d2e85e3c190999de23dfb934362119a9df30527bbe325f8b8849e3b70b0183232d85b000174004f50060a347246188700275423d5e60b07cc2c142ff6ea0180c0a649ea53db153e856daac9e712eb04bbfdf8e7fc6a1668c802ca00b9472377a89c5a5a30859be8167ec175c0ff7731dab40)).1
private def s221 : State := .scan 16926975 33819016 1657 2
private def z221 : Certificate := (decode 4096 (inflate 97 0x30c7c6b07369881a85fffbff3c14384cbe9d6dc60c180c086c9c0717c74827d96948795507cc2ac621f7eb6061f099512513f03433213c8d8025980884740116a898e2b5df7fca5b789bc86ed1087d540003a8c44311a98c4a334c064674184033d609d82d2c1feee9d490fb04)).1
private def s222 : State := .scan 16926975 33819016 1621 2
private def z222 : Certificate := (decode 4096 (inflate 96 0x305a2dda087032732bfa7f7b3f3a165e5803cdcbbe16b8a64a5a0c8f47fbf11a35f9817289b1802875562b30b868bfdba81418025980884740116a898e2b5df7fca5b789bc86ed1087d540003a8c44311a98c4a334c0646741848afa4060f8059ec257550fdf6b00c005eb02)).1
private def s223 : State := .scan 16926975 33819016 1567 2
private def z223 : Certificate := (decode 4096 (inflate 86 0x25b59f273fe350b34640165005ca391bbd44e2d2d1858f0ec06045e3260984b0f4aacc34d8eff3b54c011d0045aa2638ad77dff296de26f21bb4421f550000ea3110c46a63128cd301919d06122be98b001bd05cc2ad661f7eb60c0c60c0ddab99)).1
private def s224 : State := .scan 16926975 33819016 1531 2
private def z224 : Certificate := (decode 4096 (inflate 88 0xd6f8621509a2028d339fcca6e0c9681a4200c8062191501c32bf0d9ea000747c74ae846301b57c7068c158923f7dac375e1885426880a34ce7f329b8325a0690803201886454070cafc367a8001d1f1d2ba118cf57982c1e4af213bfcec0c18185eb02)).1
private def s225 : State := .scan 16926975 33819016 1453 2
private def z225 : Certificate := (decode 4096 (inflate 132 0x9080f372ef85ae2992968323d1fefc468d7e605ca26c687000c7363031a5b17898f6cf06842a99efe76062433e885426880a34ce7f329b8325a0690803201886454070cafc367a8001d1f1d2ba14fd873201861eb408c16118ff77302370ca750b2f2c01e6e5df0b5c53252d0647a3fdf88d1afcc0b944d8d0e0018e6c60634b62e0618baa0b25559393efd6c6d40c0143b54ab04)).1
private def s226 : State := .scan 16926975 33819016 1187 2
private def z226 : Certificate := (decode 4096 (inflate 124 0xc90780e860606d8e80300c22e303787836c30037878008947226c687000c7363031a5b17f6862437ae69eaf30583af14aff6ea001915064a617338818e3d309fc7642038a4c275158bc26361888c4e3f0c8d001ea5583420acaf1fbed60c6848629d6dc60c180c086c9c0717c74827d9694803914c034363b0c87c7cc6036ac120d082d9b1feee619f4ab08)).1
private def s227 : State := .power 26325 52514 643 1 2
private def z227 : Certificate := (decode 4096 (inflate 32 0x303050e8f00499e01b8e37806781801d0cf09600c3ddf0db00c2e018bd601048315d1dfa)).1
private def s228 : State := .power 26325 52514 647 1 2
private def z228 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s229 : State := .power 26325 52514 653 1 2
private def z229 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s230 : State := .power 26325 52514 659 1 2
private def z230 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s231 : State := .scan 17400825 34764268 2551 2
private def z231 : Certificate := (decode 4096 (inflate 72 0x8ad77df6b07d9e0c80ed740307a80c160eab0001a1dc5e8061eb99835880de8b59ea030756646f588e2618060fb3958070f85fb246183d4170d87a444deb992c6d626636a954b06031b54ac0c7a9560506)).1
private def s232 : State := .scan 17400825 34764268 2437 2
private def z232 : Certificate := (decode 4096 (inflate 64 0xc948aae008acbe1f489844e6f24895bfd9ca0c0f60d082b424192d0045aa2638ad77dff27ad9e1080eb7e39e1e80c1614ac18002f53995fd3fbd9d9030c6d52ac0a1058ed9f60167)).1
private def s233 : State := .scan 17400825 34764268 2371 2
private def z233 : Certificate := (decode 4096 (inflate 53 0x1f9f777399927ad9e0d082c4324d21a748aae008acbe1f489844e6f24895bfd9ea3d4060b07852ae290db04bbfdf8e7d51828780c160f0a566ecfb04)).1
private def s234 : State := .scan 17400825 34764268 2311 2
private def z234 : Certificate := (decode 4096 (inflate 76 0x3031a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c740037bcc0e4ab089303213c8d8025980884740116a898e2b5df7fca5a0c85985d4aa92ac2131ac1cda6206a17ffeffca503cab188d805ebe3)).1
private def s235 : State := .scan 17400825 34764268 2251 2
private def z235 : Certificate := (decode 4096 (inflate 87 0x5bcc19c84da3f3eeee78620c0379560d18b130e24c3ef47419e7934869d22ab8022b2f87d2261139bc92256ff67aabe06033d681048c1625f138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c763c3780c164aac18035ebe3)).1
private def s236 : State := .scan 17400825 34764268 2203 2
private def z236 : Certificate := (decode 4096 (inflate 63 0x4d2c572b79833909b47e7dddcf0c42a1344037a030583c95590d005726544944fc0d0cc84f2360096602211d0045aa2638ad77dff296de26f21030183d7981c1e4aab004a83f99)).1
private def s237 : State := .scan 17400825 34764268 2143 2
private def z237 : Certificate := (decode 4096 (inflate 61 0x114896022d2ac9d7e320389c6e2577b75a2dda087032732bfa7f7b3f3a165e58038719e0798a847a3d34b15cade60ce426d1f9f7773c310a84d100c01baab30ac89005ebe3)).1
private def s238 : State := .scan 17400825 34764268 2113 2
private def z238 : Certificate := (decode 4096 (inflate 73 0x39c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cc37bcc1730b001862bd0e96c5264180c60bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c0600a7a0798560ddab40)).1
private def s239 : State := .scan 17400825 34764268 2017 2
private def z239 : Certificate := (decode 4096 (inflate 97 0xc601c4a1a189d5762f47cbf7e5c60ac54b11138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160306465b0b6000232dec541f30b0a5832340389863db3801c5a9927a94f6c54fa15b6ab279c4bac12eff7e39ff1a859a321e5541f30b063459bf67)).1
private def s240 : State := .scan 17400825 34764268 1993 2
private def z240 : Certificate := (decode 4096 (inflate 81 0x19f6018ea909f4d36640ca0b022b9acfdaabb1ec7c6b07369881a85fffbff3c14384cbe9d6da5c6daa558c462403091d0e1d1ce459316068a8c23d34b15cade60ce426d1f9f7773c310a84d1014699cfe65373d2ab1507cc2ac3f40)).1
private def s241 : State := .scan 17400825 34764268 1951 2
private def z241 : Certificate := (decode 4096 (inflate 96 0xc95ce3513be486654b8fc327514896022d2ac9d7e320389c6e2577b75a2dda087032732bfa7f7b3f3a165e5803cdcbbe16b8a1e9550592c95580084c469f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eeee78621509a2028d339fcca6e0c0f4064b25561f4ab02)).1
private def s242 : State := .scan 17400825 34764268 1873 2
private def z242 : Certificate := (decode 4096 (inflate 121 0x3ca468013f8ce4ae71a89df24332a5c7e193a8a44b01169564ebf1901c4e3712bbdbad16ed0438193995fd3fbd9f9d0b2f2c01e6e5df0b5c53252d06baaf30383c964aaca0d5a2b19c95ce3513be486654b8fc327514896022d2ac9d7e320389c6e2577b75a2dda087032732bfa7f7b3f3a165e5803cdcbbe16b8a1eaf30592c9556001bb54ab04)).1
private def s243 : State := .scan 17400825 34764268 1861 2
private def z243 : Certificate := (decode 4096 (inflate 116 0x88cebd6009fc6725738d44ef9219952e3f0c9d45225808b4ab275f8c80e271b895dedd68b76821c0c9ccafe9fdecfce85979600f372ef85ae299296831ea558241a31182c7a40d218ac67393ea7c8e870e8e722c98b03454611e9a58ae56f306721368fcfbbb9e1885426880a34ce7f329b8325a06908024c7a82c1e4b2555835ea55)).1
private def s244 : State := .scan 17400825 34764268 1801 2
private def z244 : Certificate := (decode 4096 (inflate 116 0xf6d321b4aa2b00c75484fa69b32065058115cd67ed55d8f63e35839b4c40d42fffdff9e0a1c265f4eb6e3060c0604364e038b801bd7981c1e4b2557039fedd40518012c0047edb89b645c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd190059401728e46c003d8241a31184337df6b001805ebe3)).1
private def s245 : State := .scan 17400825 34764268 1777 2
private def z245 : Certificate := (decode 4096 (inflate 118 0x3136c8b81a92c0954bfdb3801c5a9927a94f6c54fa15b6ab279c4bac12eff7e39ff1a859a3200b2802e51c8ddea27167a95605068c460be9dfd77a7144a58323403a3c3a7f2baf43a5b14990603182ef47419e7934869d22ab8022b2f87d2261139bc92256ff67aabf76cb01aa92ca6616530b99c427e336ac0a0d188c15d4e7f774e83f40)).1
private def s246 : State := .scan 17400825 34764268 1747 2
private def z246 : Certificate := (decode 4096 (inflate 122 0x187456018ea909f4d36640ca0b022b9acfdaabb1ec7c6b07369881a85fffbff3c14384cbe9d6dc60c180c086c9c071788005d4aa83c964aab23afdee609c512960c8d00e8f0e9fcaebd0e96c5264180c60bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b2998594c2e671031c78007abcc1e4b256f3bdfad81801dab40)).1
private def s247 : State := .scan 17400825 34764268 1693 2
private def z247 : Certificate := (decode 4096 (inflate 136 0xc0d2e3f0c9d45225808b4ab275f8c80e271b895dedd68b76821c0c9ccafe9fdecfce85979600f372ef85ae2992968323d1fefc468c615ed9e31182bb007efb5831807106300e250d0c4eabb17a3e5fbf2e30562a58889c498d2e85e3c190999de23dfb934362119a9df30527bbe325f8b8849e3b70b0183232d85b000174004f50060a3472461887002741e83c964aad1f3fdba806031dab99)).1
private def s248 : State := .scan 17400825 34764268 1627 2
private def z248 : Certificate := (decode 4096 (inflate 115 0x43a5b14990603182ef47419e7934869d22ab8022b2f87d2261139bc92256ff67aabf76cb01aa92ca6616530b99c40c71e984fe3b21018301aeabcc964aae781fdee601800316068a8c23d34b15cade60ce426d1f9f7773c310a84d1014699cfe6537064b40d2100640310c8a80e195f869850f0182c964aaf081fdee609d000fb04)).1
private def s249 : State := .scan 17400825 34764268 1597 2
private def z249 : Certificate := (decode 4096 (inflate 106 0x193db153e856daac9e712eb04bbfdf8e7fc6a1668c802ca00b9472377a89c5a5a30b1e1d80c08b8c502ea554964aae341fdef1b938024d9399512513f03433213c8d8025980884740116a898e2b5df7fca5b789bc86ed1087d540003a8c44311a98c4a334c064674184033d601188c16820ff7731dab40)).1
private def s250 : State := .scan 17400825 34764268 1543 2
private def z250 : Certificate := (decode 4096 (inflate 115 0x46e2577b75a2dda087032732bfa7f7b3f3a165e5803cdcbbe16b8a64a5a0c8f47fbf11a35f9817289b1a1c00319eaf30383e615a243fbdcc12696c5e61839f477d72d924faf51294d54311e864e40d10ae4e30f48c2d368f1ecd4a22936a1dd62600bed16132e8731a251e634864939a64ab22007ad9fb058783fddd4f0601dab99)).1
private def s251 : State := .scan 17400825 34764268 1483 2
private def z251 : Certificate := (decode 4096 (inflate 92 0x307e39ff1a859a3200b2802e51c8ddea2716968c2c787603022f19304c259118c9be0104b0bf51efe764aa4949bbdbad16ed0438193995fd3fbd9f9d0b2f2c01e6e5df0b5c53252d0647a3fdf88d1afcc0b944d8d0e0018c0c0d752aa0707cc2c0a2ff6ea05ebe3)).1
private def s252 : State := .scan 17400825 34764268 1453 2
private def z252 : Certificate := (decode 4096 (inflate 98 0x2193903442b938c3d230b4da3c7b35288a4da877589802fb4584cba1cc6894798d21924e6992ac88000709a544c199137956c29827bf9d97c98c7387e1885426880a34ce7f329b8325a0690803201886454070cafc367a8001d1f1d2ba14fd86006f5e60798560f0fef7300ddab40)).1
private def s253 : State := .scan 17400825 34764268 1423 2
private def z253 : Certificate := (decode 4096 (inflate 88 0xc767e742cbcb0079b977c2d714c94b4191e8ff7e2346bf302e5136343800639b1818d2d8bc4c7be3834617c4f7f3b2540cf7fca5b789bc86ed1087d540003a8c44311a98c4a334c0646741848afa62d3206426aa039250cc6d5b0b509efe760ddab40)).1
private def s254 : State := .scan 17400825 34764268 1297 2
private def z254 : Certificate := (decode 4096 (inflate 130 0x709a544c19648cc7e17129ccea3c31754060b075e995fedd4306275158bc26361888c4e3f0c8d47a6fe99806dab00b3c18b0d27fbb9879531c7a613f8ec840714984ea2b1784c6c311189c7e191a8f4dc186146bab150a5a215fedd405ea135fbb6580d54965330b2985cce20638f4c27f1d9080e29309d4562f098d86223138fc3234007ac12306119fea600c03b568167)).1
private def s255 : State := .power 26325 52514 661 1 2
private def z255 : Certificate := (decode 4096 (inflate 63 0x7ac03c86b0d8e808d9e01ae0601bc02bcbe30cf0609a23e2a0d700c1e10930b80f06060af0f19d0c30e234660467e13f86c3831478644180f5ccc18fecbfd07cab67841582dfa)).1
private def s256 : State := .scan 17716725 35394436 2503 2
private def z256 : Certificate := (decode 4096 (inflate 86 0xc129aa8623d0c9c81a215c9c61e91851e95610568f0624ec0f26c000636ad0209064076ba0187ac0209062c47819ba0f40e0eab8f492256ff648c307a80e29560c8b67f503031b54ab0440318313e9301836d5811625f263d405870f679560906)).1
private def s257 : State := .scan 17716725 35394436 2383 2
private def z257 : Certificate := (decode 4096 (inflate 71 0x6efdddcd300c0f7981c1e14ab998321321884740116a898e2b5df7f3980f58059e1056848325a008b544c715aefbf9cde80c1615508f7ee4d0d88466a77cc149eef8c97c4cc28d7541614abef87e8167)).1
private def s258 : State := .scan 17716725 35394436 2347 2
private def z258 : Certificate := (decode 4096 (inflate 76 0x30302712eb04bbfdf8e7d518287bce2a0f0ac851e660c84ccef11efdc9a1b108cd4ef98293ddf192fc5c40f4aa82c1e14b00c477d72d924faf51294d54311e864e40d10ae4e30f48c2d368f1e0f4160f0a55835eb02)).1
private def s259 : State := .scan 17716725 35394436 2293 2
private def z259 : Certificate := (decode 4096 (inflate 80 0x6046407138dc4aef6eb45bb410e064e657f4fef67e7420f4164aacc8802171d0679e4d21a748aae008acbe1f489844e6f24895bfd9ea84b0daa5581461019299c6b07369881a85fffbf432938890306061755e715078531dab99)).1
private def s260 : State := .scan 17716725 35394436 2221 2
private def z260 : Certificate := (decode 4096 (inflate 109 0x158a96222712634ba178f0642667788f7ee4d0d88466a77cc149eef8c97e2e21278edc036d58141a3162618033f1d8bcc3073e8efae5b249f5ea2529aa8623d0c9c81a215c9c61e9185a6d1e3d9a940301aeabce2a4b52940c2513f03433213c8d8025980884740116a898e2b5df7fca5b781ec0209184187cab04)).1
private def s261 : State := .scan 17716725 35394436 2161 2
private def z261 : Certificate := (decode 4096 (inflate 73 0x60c045a5593afc6407138dc4aef6eb45bb410e064e657f4fef67e742cbcb0060143e6157300065a64180c60bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafdd8f50181c1e4aac18185ebe3)).1
private def s262 : State := .scan 17716725 35394436 2137 2
private def z262 : Certificate := (decode 4096 (inflate 77 0x30c45225808b4ab275f8c80e271b895dedd68b76821c0c9ccafe9fdecfce85979600e1c6f81584b0600c0631d26c9cca89289f81a19909e46c012cc04423a008b544c715aefbfe52dbc4de4206ceb7af398560183f40)).1
private def s263 : State := .scan 17716725 35394436 2083 2
private def z263 : Certificate := (decode 4096 (inflate 78 0x283190c4765e18c749b2732a24a27e0686642791b004b301108e8022d5131c56bbeff94b6f13790dda210f60af60167b095a96189903282c08ae6b3f6aaec7b1f1ac1cda6206a17ffeffcf050e132f033d7c761b131dab99)).1
private def s264 : State := .scan 17716725 35394436 2011 2
private def z264 : Certificate := (decode 4096 (inflate 96 0xc4306123a6d0632188ecbc318e9364e6544944fc0d0cc84f2360096602211d0045aa2638ad77dff296de26f21bb4421f55000f60104ec1580063aa427d34d9903282c08ae6b3f6aaec7b1f1ac1cda6206a17ffeffcf050e132fa743002ea554160f985644ef9210037cab04)).1
private def s265 : State := .scan 17716725 35394436 1987 2
private def z265 : Certificate := (decode 4096 (inflate 104 0x88d3e4743874739164c581a2a308f4d2c572b79833909b47e7dddcf0c42a1344051a673f9900cf579c541f30abbfd04310b89b1b020031c46a0608b4c4311794e7e3b179860e7d1df5cb6493ebd44a53550c47a193903442b938c3d230b4da3c7b35288a4da8775898021837bce2a0f98564a83f40)).1
private def s266 : State := .scan 17716725 35394436 1933 2
private def z266 : Certificate := (decode 4096 (inflate 104 0xf842e7144a58323403a3c3a7f2baf43a5b14990603182ef47419e7934869d22ab8022b2f87d2261139bc92256ff67aabf76cb01aa92ca644ea60d752aa0b2592ab31d89b645c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd19005941fe38c460c00060a1dab99)).1
private def s267 : State := .scan 17716725 35394436 1867 2
private def z267 : Certificate := (decode 4096 (inflate 107 0x44d8d16960023f6dc4db22e06a4b02552ff6ce00716a649ea53db153e856daac9e712eb04bbfdf8e7fc6a1668c802ca0061cddab028346230583031a2d2c0047edb89b645c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd190059400c39bb5681068c460ad4bb000cfb04)).1
private def s268 : State := .scan 17716725 35394436 1831 2
private def z268 : Certificate := (decode 4096 (inflate 132 0x1c4a7463cdc7219138930278c0c300e250d0c4eabb17a3e5fbf2e30562a58889c498d2e85e3c190999de23dfb934362119a9df30527bbe325f8b8849e3b70b0183232d85b000174004f50060a33053caac541e4b255644007e9034862b19ce4fa9f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eeee78621509a2028d339fcca6e0c9681a42006f4160f2592ac5eb02)).1
private def s269 : State := .scan 17716725 35394436 1783 2
private def z269 : Certificate := (decode 4096 (inflate 153 0x138a5d8006188b8030f20b8d04310b89b1b020031c46a0608b4c4311794e7e3b179860e7d1df5cb6493ebd44a53550c47a193903442b938c3d230b4da3c7b35288a4da877589802fb4584cb80eaac541e4b2557999fedd430c00d1285f2323098bf7a7144a58323403a3c3a7f2baf43a5b14990603182ef47419e7934869d22ab8022b2f87d2261139bc92256ff67aabf76cb01aa92ca6616530b888cdaa55b3c1a31185237df6b00c0183f99)).1
private def s270 : State := .scan 17716725 35394436 1753 2
private def z270 : Certificate := (decode 4096 (inflate 135 0x626d959fc6a16630642e183091d3683190c4765e18c749b2732a24a27e0686642791b004b301108e8022d5131c56bbeff94b6f13790dda210faa80007518886235318946432eac541e4b2556359fedd4180243e9034862b19ce4fa9f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eeee78621509a2028d339fcca6e0c9681a4200c8062183da059e0d188c159e67f7731dab40)).1
private def s271 : State := .scan 17716725 35394436 1723 2
private def z271 : Certificate := (decode 4096 (inflate 131 0x7b6990da55158063aa427d34d9903282c08ae6b3f6aaec7b1f1ac1cda6206a17ffeffcf050e132fa75b71830603021b2701c5e2001754060b0792c95567d5fbdcc030948321317ef4e2894b064680747874fe575e874b629320c06305de8e833cf2690d3a4557004565f0fa44c227379244adfecf557eed9603552594cc2ca61733884fc66d5a04120d188c15dd67f7731dab40)).1
private def s272 : State := .scan 17716725 35394436 1657 2
private def z272 : Certificate := (decode 4096 (inflate 134 0x30c0389434313aaec5e8f97efcb8c158a96222712634ba178f0642667788f7ee4d0d88466a77cc149eef8c97e2e21278edc2c060c8cb616c0005d0013d401828d1c918621c009d4686f0383c964ab53dbfcec0c8c8000189b645c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd190059401728e46ef5138b4b4603d8241a31182b85cfeee9d490fb04)).1
private def s273 : State := .scan 17716725 35394436 1621 2
private def z273 : Certificate := (decode 4096 (inflate 123 0x181812a97fb670038b5324f529ed8a9f42b6d564f38975825dfefc73fe350b34640165005ca391bbd44e2d2d1858f0ec36a9560d188c2c01efe760323403a3c3a7f2baf43a5b14990603182ef47419e7934869d22ab8022b2f87d2261139bc92256ff67aabf76cb01aa92ca6616530b99c40c71e984fe3b21018307b00834623057000fdf6b00c005eb02)).1
private def s274 : State := .scan 17716725 35394436 1567 2
private def z274 : Certificate := (decode 4096 (inflate 106 0x22d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd190059401728e46ef5138b4b46163c3b01811718a05d50182c964aae581fdef3d43003db3801c5a9927a94f6c54fa15b6ab279c4bac12eff7e39ff1a859a3200b2802e51c8ddea2716968c2c7876037b152592aacb01f7eb60c0c60c0ddab99)).1
private def s275 : State := .scan 17716725 35394436 1531 2
private def z275 : Certificate := (decode 4096 (inflate 118 0x3172b79833909b47e7dddcf0c42a1344051a673f994dc192d0348401900c4322a038657e1b3d4000e8f1001b5605188c171a0ff7730216188bca73f1d8bcc3073e8efae5b249f5ea2529aa8623d0c9c81a215c9c61e9185a6d1e3d9a944526d43bac4c017da2c265d0e6344a3cc690c92734c956440f7981c964aec43bfcec0c18185eb02)).1
private def s276 : State := .scan 17716725 35394436 1471 2
private def z276 : Certificate := (decode 4096 (inflate 109 0x13e8efae5b249f5ea2529aa8623d0c9c81a215c9c61e9185a6d1e3d9a944526d43bac4c017da2c265d0e6344a3cc690c92734c95644000384d2a263d2ac13b05f643fddcc09049e712eb04bbfdf8e7fc6a1668c802ca00b9472377a89c5a5a30b1e1d80c08bc64c130964446f8a83e6184477f9d8312687185ebe3)).1
private def s277 : State := .scan 17716725 35394436 1447 2
private def z277 : Certificate := (decode 4096 (inflate 92 0x9348aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b2998594c2e671031c7a613f8ec840714984ea2b1784c6c3111033d681d83018ff52e977fbf1cff8d42cd190059401728e46ef5138b4b46163c3b0181178c982612c88c64df02ec3d91efe760603f40)).1
private def s278 : State := .scan 17716725 35394436 1381 2
private def z278 : Certificate := (decode 4096 (inflate 87 0x6d39ff1a859a3200b2802e51c8ddea2716968c2c787603022f19304c259118cca0c7179900dab00b3c1a30aa27bf9d91218003f1cff8d42cd190059401728e46ef5138b4b46163c3b0181178c982612c88c6650633d4060b9855b1c3efd6c6d4fb04)).1
private def s279 : State := .scan 17716725 35394436 1303 2
private def z279 : Certificate := (decode 4096 (inflate 136 0x634dc192d0348401900c4322a038657e1b3d4000e8f8e95d0a7ec39900c3117004700d12900c57b408241a10566b8fdf6b0a3434c19196c2d8000ba0027a803051a39230c438013aa142e8b328f8c0010c9642e8cc08cfc27f0d00a1ef325558553efd6c65e5803cdcbbe16b8a64a5a0c8f47fbf11a35f9817289b1a1c0031cd8c0c696c5fda1890de87be38c2b19efe7600224c143b54ab04)).1
private def s280 : State := .scan 17716725 35394436 1093 2
private def z280 : Certificate := (decode 4096 (inflate 122 0x3d6031c700678060f26c780f582411901c5b0c1818af681046f2bdfcec85c4a733ab842c186fa059cb62a7fbb9812f99426132e8731a251e634864939a64ab220001c26951306592331f85c4a733a0795605068416cf8ff77301814584cba1cc6894798d21924e6992ac88000709a544c19648cc7e17129cce81e558241a105b1e3fddcc33ec020906)).1
private def s281 : State := .power 26325 52514 673 1 2
private def z281 : Certificate := (decode 4096 (inflate 25 0x1140307ac03c86b0d8e808d9e01ae0601bc02bcbe30cfb998315c8dfa)).1
private def s282 : State := .power 26325 52514 677 1 2
private def z282 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s283 : State := .power 26325 52514 683 1 2
private def z283 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s284 : State := .scan 18190575 36339688 2399 2
private def z284 : Certificate := (decode 4096 (inflate 70 0xd218ac37fdf89e3053caa8549aa9d6fc3057b408241901d6fc3057b008241a5000894a6aa188f43272068818c1aeabcc1d591294cd10181894a0df0082163e9cd003795505564c246d52b3d60906)).1
private def s285 : State := .scan 18190575 36339688 2347 2
private def z285 : Certificate := (decode 4096 (inflate 100 0x85cfa3beb96c927d7a894a6aa188f4327206885727187a444ea60d7540e0f0ac851e660c84ccef11efdc9a1b108cd4ef98293dde3e6175407150a5644e360096602211d0045aa2638ad77df171e956cf08434cc190999de23dfb934362119a9df30527bb86186d5a04121056060c5eb99)).1
private def s286 : State := .scan 18190575 36339688 2293 2
private def z286 : Certificate := (decode 4096 (inflate 63 0x53661839f477d72d924faf51294d54311e864e40d10ae4e30f48c2d368e1e92ac28d1ec7c6b07369881a85fffbf43287abcc160f0a560030f68fcfbbb80063c0607078531dab99)).1
private def s287 : State := .scan 18190575 36339688 2221 2
private def z287 : Certificate := (decode 4096 (inflate 82 0x3172b79833909b47e7dddce6649eb40b3c60c15899512513f03433213c8d8025980884740116a898e2b5df7fc80f0592aac012a004762f30c1cfa3beb96c927d7a894a6aa188f4327206885727187a46169b4701b5601184187cab04)).1
private def s288 : State := .scan 18190575 36339688 2161 2
private def z288 : Certificate := (decode 4096 (inflate 45 0x308f4d2c572b79833909b47e7dddcf0c41806fb3c1a30608b0026962b95bcc19c84da3f3eeee78400de81c1e4aac18185ebe3)).1
private def s289 : State := .scan 18190575 36339688 2137 2
private def z289 : Certificate := (decode 4096 (inflate 63 0x3180716a649ea53db153e856daac9e712eb04bbfdf8e7f5e1adecc2b06114896022d2ac9d7e320389c6e2577b75a2dda087032732bfa7f7b3f3a165e587abce2a0f25560183f40)).1
private def s290 : State := .scan 18190575 36339688 2083 2
private def z290 : Certificate := (decode 4096 (inflate 63 0x44c31ed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d4036d580412c25831e6c073801c5a9927a94f6c54fa15b6ab279c4bac12eff7e39ff1601bf3361b131dab99)).1
private def s291 : State := .scan 18190575 36339688 2011 2
private def z291 : Certificate := (decode 4096 (inflate 102 0x24743874739164c581a2a308f4d2c572b79833909b47e7dddcf0c42a1344051a66633d5e60707cc2ac01410c42e26c6c0800c711a81822d310c45e539f8ec5e61839f477d72d924faf51294d54311e864e40d10ae4e30f48c2d368f1ecd4a22936a1dd40c37bcc0e0f985644ef9210037cab04)).1
private def s292 : State := .scan 18190575 36339688 1987 2
private def z292 : Certificate := (decode 4096 (inflate 107 0x51c190b860c2474da0c64311d978631d26c9cca89289f81a19909e46c012cc04423a008b544c715aefbfe52dbc4de43768843eaa007a956cfd8406a6960c8d00e8f0e9fcaebd0e96c5264180c60bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b0301ebcc160f98564a83f40)).1
private def s293 : State := .scan 18190575 36339688 1933 2
private def z293 : Certificate := (decode 4096 (inflate 87 0x6727d4f91d0e1d1ce459316068a8c23d34b15cade60ce426d1f9f7773c310a84d1014699cfe64033d406072592ab31d89b645c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd190018c1f028c460c00060a1dab99)).1
private def s294 : State := .scan 18190575 36339688 1867 2
private def z294 : Certificate := (decode 4096 (inflate 104 0x89b1a2d2c0047edb89b645c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd1900594014f0f40e0f2592ac2aa0690c56339c9f53e4743874739164c581a2a308f4d2c572b79833909b47e7dddcf0c42a1344051a673f994dc192d033d601068c460ad4bb000cfb04)).1
private def s295 : State := .scan 18190575 36339688 1831 2
private def z295 : Certificate := (decode 4096 (inflate 106 0x22b3c6345a58008fdb7136c8b81a92c0954bfdb3801c5a9927a94f6c54fa15b6ab279c4bac12eff7e39ff1a859a3200b280187376a95609068c461014c90506adeda643695456018ea909f4d36640ca0b022b9acfdaabb1ec7c6b07369881a85fffbff3c14384cbe9d6dc60c180c75540e0f2592ac5eb02)).1
private def s296 : State := .scan 18190575 36339688 1783 2
private def z296 : Certificate := (decode 4096 (inflate 134 0x2260c0348ac53e9d7ac013f8ce4ae71a89df24332a5c7e193a8a44b01169564ebf1901c4e3712bbdbad16ed0438193995fd3fbd9f9d0b2f2c01e6e5df0b5c53252d063d681618c48260060344a17c8c8c262fde9c512960c8d00e8f0e9fcaebd0e96c5264180c60bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b2998594c2e2237556624ab00c0183f99)).1
private def s297 : State := .scan 18190575 36339688 1753 2
private def z297 : Certificate := (decode 4096 (inflate 118 0x22a309000f36608acf18d16960023f6dc4db22e06a4b02552ff6ce00716a649ea53db153e856daac9e712eb04bbfdf8e7fc6a1668c802ca00b9472363df1d8630606000275238854a43e9034862b19ce4fa9f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eeee78621509a2028d339fcca6e0c9681a4200931ea079892b1dab40)).1
private def s298 : State := .scan 18190575 36339688 1723 2
private def z298 : Certificate := (decode 4096 (inflate 150 0x23f2f0301a250be46461317ef4e2894b064680747874fe575e874b629320c06305de8e833cf2690d3a4557004565f0fa44c227379244adfecf557eed9603552594cc2ca61733884fc6eaa82e624abd75bfcec038b4f9812f0301a250be46461317ef4e2894b064680747874fe575e874b629320c06305de8e833cf2690d3a4557004565f0fa44c227379244adfecf557eed9603552594cc2ca6173301b57c7618c15dda7f7731dab40)).1
private def s299 : State := .scan 18190575 36339688 1657 2
private def z299 : Certificate := (decode 4096 (inflate 145 0x120a0d5bdb4c86d2a8ac031d5213e9a6cc8194160457359fb55763d8f8d60e6d310350bfff7fe782870997d3adb8c18301810d9380e2f8e901eaf39892ab42cff6ea0edb14884e29760018622e00c3c82e3410c42e26c6c0800c711a81822d310c45e539f8ec5e61839f477d72d924faf51294d54311e864e40d10ae4e30f48c2d368f1ecd4a22936a1dd62600bed16132e8731a24036ae66c3182b18cfeee9d490fb04)).1
private def s300 : State := .scan 18190575 36339688 1621 2
private def z300 : Certificate := (decode 4096 (inflate 126 0x22b19ce4fa9f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eeee78621509a2028d339fcca6e0c9681a4200c8062191501c3212decc495ae6f7eb6234009fc6725738d44ef9219952e3f0c9d45225808b4ab275f8c80e271b895dedd68b76821c0c9ccafe9fdecfce85979600f372ef85ae2992968323d1fefc468c615e956c3185b37df6b00c005eb02)).1
private def s301 : State := .scan 18190575 36339688 1567 2
private def z301 : Certificate := (decode 4096 (inflate 148 0xa3832170c1848e9b418c8623b2f0c63a4d9399512513f03433213c8d8025980884740116a898e2b5df7fca5b789bc86ed1087d540003a8c44311a98c4a334c064674184033d6010483462305a1efea77de9c512960c8d00e8f0e9fcaebd0e96c5264180c60bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b2998594c2e671031c7a613f8ec84060d755e7150792c95e8ef7eb60c0c60c0ddab99)).1
private def s302 : State := .scan 18190575 36339688 1531 2
private def z302 : Certificate := (decode 4096 (inflate 132 0x30434313aaec5e8f97efcb8c158a96222712634ba178f0642667788f7ee4d0d88466a77cc149eef8c97e2e21278edc2c060c8cb616c0005d0013d401828d1c918621c009d50a17451ec0a0d188c17000ff77302a909f4d36640ca0b022b9acfdaabb1ec7c6b07369881a85fffbff3c14384cbe9d6dc60c180c086c9c0717c74827d969487af30383c964ab67dbfcec0c18185eb02)).1
private def s303 : State := .scan 18190575 36339688 1471 2
private def z303 : Certificate := (decode 4096 (inflate 125 0x308f4d2c572b79833909b47e7dddcf0c42a1344051a673f994dc192d0348401900c4322a038657e1b3d4000e8f8e18af4ab678c460ce83fd66cc116988622f29cfc762f30c1cfa3beb96c927d7a894a6aa188f4327206885727187a46169b478f66a51149b50eeb13005f68b09974398d128f31a43249cd3255910000cf50792c95fa077f9d8312687185ebe3)).1
private def s304 : State := .scan 18190575 36339688 1447 2
private def z304 : Certificate := (decode 4096 (inflate 133 0x158a96222712634ba178f0642667788f7ee4d0d88466a77cc149eef8c97e2e21278edc2c060c8cb616c0005d0013d401828d1c918621c009d50a17459947c6000864b0181b6a95609188c17ca0ff7749b2732a24a27e0686642791b004b301108e8022d5131c56bbeff94b6f13790dda210faa800075188862353189466980c8ce830915f4c5a650b7ac0209188c2141efe760603f40)).1
private def s305 : State := .scan 18190575 36339688 1327 2
private def z305 : Certificate := (decode 4096 (inflate 116 0x1863dff296de26f21bb4421f550000ea3110c46a63128cd301919d06122be98b4c81909aa80ebb0c89e4802ea82e6156d04fbf5b000004b22d438930fbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b2998594c2e671031c7a613f8ec840714984ea2b1784c6c301e81c964aeb43bfcec189307e8167)).1
private def s306 : State := .scan 18190575 36339688 1303 2
private def z306 : Certificate := (decode 4096 (inflate 88 0xdbf8bc14384cbe9d6dc60c180c086c9c0717c74827d9694803914c034363b0c87c7e7f19848018f01c541e4aab6e27dfad83061f8fcff8d42cd190059401728e46ef5138b4b46163c3b0181178c982612c88c6650638bcca24c007f8ec26d09fe83f40)).1
private def s307 : State := .scan 18190575 36339688 1291 2
private def z307 : Certificate := (decode 4096 (inflate 95 0x5ee9b478f66a51149b50eeb13005f68b09974398d128f31a43249cd3255910000e134a89832c9198fc2c0061755e6070792aad549f7eb628feaafddb2c06aa4b2998594c2e671031c7a613f8ec840714984ea2b1784c6c311189c7e191a8f3d6810483460c453fd035ea55)).1
private def s308 : State := .scan 18190575 36339688 1213 2
private def z308 : Certificate := (decode 4096 (inflate 122 0x70cafc367a8001d1f1d2ba14fd8732018622e008e01a25208c80e2d1c6f2ab150a56344fef78dc6b252d0647a3fdf88d1afcc0b944d8d0e0018e6c60634b62fed0c486f5109d4fc0c0600af60104834214ecf7f3b277110c46a63128cd301919d06122be98b4c81909aa80ebb0cf6c543135187c2280f8059e0d082c0f1feee604be64181bb54ab04)).1
private def s309 : State := .power 26325 52514 691 1 2
private def z309 : Certificate := (decode 4096 (inflate 83 0x7830c3000f252183c18238f09603c3d2d06b806e8300af00cf03003c1ae1418180c3ca60dd00c094c2f1b090c31d550557b34fef730558313a8ac5e131b0c446271f8646a3d37f4cc0311a030def30a56aa4fef7301f4ab048415cb5fa)).1
private def s310 : State := .power 26325 52514 701 1 2
private def z310 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s311 : State := .power 26325 52514 709 1 2
private def z311 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s312 : State := .power 26325 52514 719 1 2
private def z312 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s313 : State := .power 26325 52514 727 1 2
private def z313 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s314 : State := .scan 28616301675 57201189584 1823 1
private def z314 : Certificate := (decode 4096 (inflate 82 0x25203894e8c79b8e4322712604f1818601c4a1a189d5762f47cbf7e5c60ac54b11138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160306465b0b60002e8009ea00c1468e48c310e004ea850b879bfb118)).1
private def s315 : State := .scan 29542520475 59051362832 1783 1
private def z315 : Certificate := (decode 4096 (inflate 68 0x96e440d22b14fa75eb004fe3392b9c6a277c90cca971f864ea2912c045a5593afc6407138dc4aef6eb45bb410e064e657f4fef67e742cbcb0079b977c2d714c94b4191e8ff7e234630af7b118)).1
private def s316 : State := .scan 29774075175 59513906144 1783 1
private def z316 : Certificate := (decode 4096 (inflate 68 0x96e440d22b14fa75eb004fe3392b9c6a277c90cca971f864ea2912c045a5593afc6407138dc4aef6eb45bb410e064e657f4fef67e742cbcb0079b977c2d714c94b4191e8ff7e234630af7b118)).1
private def s317 : State := .scan 30237184575 60438992768 1763 1
private def z317 : Certificate := (decode 4096 (inflate 81 0x138fdca407129d18f371c8644e24c09e3030c0389434313aaec5e8f97efcb8c158a96222712634ba178f0642667788f7ee4d0d88466a77cc149eef8c97e2e21278edc2c060c8cb616c0005d0013d401828d1c918621c009d3d7b118)).1
private def s318 : State := .scan 30816071325 61595351048 1741 1
private def z318 : Certificate := (decode 4096 (inflate 60 0x96454612001e6cc1159e31a2d2c0047edb89b645c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cff8d42cd190059401728e46ef5138b3d7b118)).1
private def s319 : State := .scan 31279180725 62520437672 1727 1
private def z319 : Certificate := (decode 4096 (inflate 61 0x12241c6a253a91c42a521f481a43158ce727d4f91d0e1d1ce459316068a8c23d34b15cade60ce426d1f9f7773c310a84d1014699cfe6537064b40d2100640310c033d7b118)).1
private def s320 : State := .scan 31394958075 62751709328 1727 1
private def z320 : Certificate := (decode 4096 (inflate 61 0x12241c6a253a91c42a521f481a43158ce727d4f91d0e1d1ce459316068a8c23d34b15cade60ce426d1f9f7773c310a84d1014699cfe6537064b40d2100640310c033d7b118)).1
private def s321 : State := .scan 31973844825 63908067608 1687 1
private def z321 : Certificate := (decode 4096 (inflate 73 0x13aaec52c13e604bc0c068942f919184c5fbd38a252c191a01d1e1d3f95d7a1d2d8a4c83018c177a3a0cf3c9a434e9155c011597c3e913089cde4912b7fb3d55fbb6580d54965330b2985c4466d5a059ec318)).1
private def s322 : State := .scan 19296225 38545276 2281 2
private def z322 : Certificate := (decode 4096 (inflate 89 0x163ce426d1f9f73d6cf062b0329b30c1cfa3beb96c927d7a1ed0209064343a4309b47e64f29941ea030383ac224c0c84f236009660220c15ec18b10b9f477d72d06bab1590a3ccc1909888dd550555c5f770f6f415571486d8018336af8d070b8d3d4ab06)).1
private def s323 : State := .scan 19296225 38545276 2161 2
private def z323 : Certificate := (decode 4096 (inflate 98 0x22d310c45e539f8ec5e61839f477d72d924faf51294d54311e06ba9550383c29610e89302a53db153e856daac9e712eb04bbfdd18631d558a85642b152c444e24c69742f1e0c84ccef11efdc99eb04841580063065eb11138931a5d0bc78321333bc478028780c2956009507e8167)).1
private def s324 : State := .scan 19296225 38545276 2113 2
private def z324 : Certificate := (decode 4096 (inflate 91 0x52282c08ae6b3f6aaec7b1f1ac1cda6206a17fe13128fcec1aea92ab264030c45225808b4ab275f8c80e271b895dedd68b76821c0c9ccafe80f804120d082c1803018c749b2732a24a27e0686642791b004b301108e8022d5131c56ba1e554160f0a560183f99)).1
private def s325 : State := .scan 19296225 38545276 2011 2
private def z325 : Certificate := (decode 4096 (inflate 116 0x644ef9219952e3f0c9d45225808b4ab275f8c80e271b895dedd68b76821c0c9ccafe9fde23057b0483460b11703525812a97fb670038b5324f529ed8a9f42b6d564f38975825dfefc6a1eb9983460b10c1848c0d210c5762f47cbf7e5c60ac54b11138931a5d0bc78321333bc47bf72686c423353be0051aeabcc0e4aaca08ddab67)).1
private def s326 : State := .scan 19296225 38545276 1987 2
private def z326 : Certificate := (decode 4096 (inflate 83 0x51c190b860c2474da0c64311d978631d26c9cca89289f81a19909e46c012cc04423a008b544c715aefbe2e3d2ad9e0d182b67d8063aa427d34d9903282c08ae6b3f6aaec7b1f1ac1cda6206a17ffefa9d0c8286617562a0f25564a83f40)).1
private def s327 : State := .scan 19296225 38545276 1933 2
private def z327 : Certificate := (decode 4096 (inflate 69 0x19c9f53e4743874739164c581a2a308f4d2c572b79833909b47e7dddca486dab0082584b10e90cfa9f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eeee00186d5ccd84c00060a1dab99)).1
private def s328 : State := .scan 19296225 38545276 1867 2
private def z328 : Certificate := (decode 4096 (inflate 93 0x1e9034862b19ce4fa9f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eeee7841f00b3f610d0cc8c262fde9c512960c8d00e8f0e9fcaebd0e96c5264180c60bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9ea84b0dab4082760ad4bb000cfb04)).1
private def s329 : State := .scan 19296225 38545276 1831 2
private def z329 : Certificate := (decode 4096 (inflate 94 0x313e9d7ac013f8ce4ae71a89df24332a5c7e193a8a44b01169564ebf1901c4e3712bbdbad16ed0438193995fd3fbd9f9d0b2f2c3d406072592ab22003f481a43158ce727d4f91d0e1d1ce459316068a8c23d34b15cade60ce426d1f9f7773c2006f5e71507cc2c5eb02)).1
private def s330 : State := .scan 19296225 38545276 1783 2
private def z330 : Certificate := (decode 4096 (inflate 117 0x10cca458617397cdb2b3f8d42cc60c85c306123a6d0632188ecbc318e9364e6544944fc0d0cc84f2360096602211d0045aa2638ad77dff296de26f21bb4421f5507e660d188c21861120c062a920a0d5bdb4c86d2a8ac031d5213e9a6cc8194160457359fb55763d8f8d60e6d310350bfff7fe782870997818f501c54964ab00c0183f99)).1
private def s331 : State := .scan 19296225 38545276 1753 2
private def z331 : Certificate := (decode 4096 (inflate 125 0xc894ea4710a9487d20690c56339c9f53e4743874739164c581a2a308f4d2c572b79833909b47e7dddcf0c42a1344051a673f994dc181ebce2a0f2592aae2b11604bc0c068942f919184c5fbd38a252c191a01d1e1d3f95d7a1d2d8a4c83018c177a3a0cf3c9a434e9155c011597c3e913089cde4912b7fb3d55fbb6580d549606002eabcc0e0f2592b1dab40)).1
private def s332 : State := .scan 19296225 38545276 1723 2
private def z332 : Certificate := (decode 4096 (inflate 129 0x1379b002780c0348ac53e9d7ac013f8ce4ae71a89df24332a5c7e193a8a44b01169564ebf1901c4e3712bbdbad16ed0438193995fd3fbd9f9d0b2f2c01e6e5df0b5c501fe3b0c60c12985802780c0348ac53e9d7ac013f8ce4ae71a89df24332a5c7e193a8a44b01169564ebf1901c4e3712bbdbad16ed0438193995fd3fbd9f9d0b2f2c01e6e5df0b59e9559892b1dab40)).1
private def s333 : State := .scan 19296225 38545276 1693 2
private def z333 : Certificate := (decode 4096 (inflate 65 0x10cb25c6390b31e78315490506adeda643695456018ea909f4d36640ca0b022b9acfdaabb1ec7c6b07369881a85fffbff3c14384cbe9d6dc60c180c086c3dbd01c56624aaca08ddab40)).1
private def s334 : State := .scan 19296225 38545276 1471 2
private def z334 : Certificate := (decode 4096 (inflate 162 0x2a920a0d5bdb4c86d2a8ac031d5213e9a6cc8194160457359fb55763d8f8d60e6d310350bfff7fe782870997d3adb8c18301810d9380e2f8e904f80d3b1baab159892aadd2bf7b980643f6ea37f58d880c22a301fb560056369fddd52b000c6ef52ac09265f7dac2375b9120e34bf80c0d56aa5fbde7a86004798d810184df57981aac44bf7bc6e4e30905ea823143bd4ab043ea5dfcec004e00111a8061aeea55415562c5fbdcc030984fc7f402b03232076ad020906)).1
private def s335 : State := .scan 19296225 38545276 1447 2
private def z335 : Certificate := (decode 4096 (inflate 142 0xc19184c5fbd38a252c191a01d1e1d3f95d7a1d2d8a4c83018c177a3a0cf3c9a434e9155c011597c3e913089cde4912b7fb3d55fbb6580d54965330b2985cce20638f4c27f1d9080e280780c17312556959fedd437a40d218ac67393ea7c8e870e8e722c98b03454611e9a58ae56f306721368fcfbbb9e1885426880a34ce7f329b8325a0690803201886454070cafc367a807ad0209618c1d16efe760603f40)).1
private def s336 : State := .scan 19296225 38545276 1395 2
private def z336 : Certificate := (decode 4096 (inflate 77 0x1fb004fe3392b9c6a277c90cca971f864ea2912c045a5593afc6407138dc4aef6eb45bb410e064e657f4fef67e742cbcb0079b977c2d714c94b4191e8ff7e2346bf302e513630050eaa82e624aab7eafdef2018185eb99)).1
private def s337 : State := .scan 19296225 38545276 1327 2
private def z337 : Certificate := (decode 4096 (inflate 134 0x2193a8a44b01169564ebf1901c4e3712bbdbad16ed0438193995fd3fbd9f9d0b2f2c01e6e5df0b5c53252d0647a3fdf88d1afcc0b944d8d0e0018e6c60634b402bd2ac120d188c15d903f7dac001219180e4743874739164c581a2a308f4d2c572b79833909b47e7dddcf0c42a1344051a673f994dc192d0348401900c4322a038657e1b3d4000e8f8e95819eb40b0c60b0bdfd005eb04)).1
private def s338 : State := .scan 19296225 38545276 1303 2
private def z338 : Certificate := (decode 4096 (inflate 129 0x1310c45e539f8ec5e61839f477d72d924faf51294d54311e864e40d10ae4e30f48c2d368f1ecd4a22936a1dd62600bed16132e8731a251e634864939a64ab220001c26951306590628f8141a31183e10ff524883022b9acfdaabb1ec7c6b07369881a85fffbff3c14384cbe9d6dc60c180c086c9c0717c74827d9694803914c034363b0c8786dabe383462307e41fe83f40)).1
private def s339 : State := .scan 19296225 38545276 1291 2
private def z339 : Certificate := (decode 4096 (inflate 133 0x15c99512513f03433213c8d8025980884740116a898e2b5df7fca5b789bc86ed1087d540003a8c44311a98c4a334c0646741848afa62d3206426aa039250cc6d5a059e31186683dfcec0364e6544944fc0d0cc84f2360096602211d0045aa2638ad77dff296de26f21bb4421f550000ea3110c46a63128cd301919d06122be98b4c81909aa80e494331b54ab068c460c243fd035ea55)).1
private def s340 : State := .scan 19296225 38545276 1231 2
private def z340 : Certificate := (decode 4096 (inflate 120 0x9881a85fffbff3c14384cbe9d6dc60c180c086c9c0717c74827d9694803914c034363b0c87c7e7f19848018eaac541f30ab7e87dfad80642667788f7ee4d0d88466a77cc149eef8c97e2e21278edc2c060c8cb616c0005d0013d401828d1c918621c009d50a17459947c6000864b2174660467e13f868051f188c15d343f7dac0191595035ebe3)).1
private def s341 : State := .scan 19296225 38545276 1201 2
private def z341 : Certificate := (decode 4096 (inflate 103 0x577dff296de26f21bb4421f550000ea3110c46a63128cd301919d06122be98b4c81909aa80ebb0cf6c54313518319ea55ec16df0ff773023d53a44c227379244adfecf557eed9603552594cc2ca617338818e3d309fc7642038a4c275158bc26361888c4e3f0c8d479eb02ec191c7fa858ddab40)).1
private def s342 : State := .scan 19296225 38545276 1153 2
private def z342 : Certificate := (decode 4096 (inflate 97 0x1f1a859a3200b2802e51c8ddea2716968c2c787603022f19304c259118cca0c71799449811694b1a3f973037a0b0792abcf47f7b9825e63f557eed9603552594cc2ca617338818e3d309fc7642038a4c275158bc26361888c4e3f0c8d47a6fe998061eb40b0988a7fa908183f99)).1
private def s343 : State := .scan 19296225 38545276 1063 2
private def z343 : Certificate := (decode 4096 (inflate 123 0xe131f1852c1aea82af8eaff6ea0c000384d2a260cb24663f0b894e6757085e36131f97b1e070a559d8befd6c183d31699032135501d7619ed8a8626a30f8450072387d22260c030def305853c92eff3b580c1698a64a5a0c8f47fbf11a35f9817289b1a1c0031cd8c0c696c5fda1890dea213a9f8180d218b8c0c6061ec0a30596e3fddd1c019f68104)).1
private def s344 : State := .power 26325 52514 733 1 2
private def z344 : Certificate := (decode 4096 (inflate 37 0x37434bc1e0c943c18c1800b85028061b0e34074342cf0f0060c0de015e0601ae01bb54ab678315865fa)).1
private def s345 : State := .power 26325 52514 739 1 2
private def z345 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s346 : State := .power 26325 52514 743 1 2
private def z346 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s347 : State := .scan 28132816725 56234511872 1823 1
private def z347 : Certificate := (decode 4096 (inflate 82 0x25203894e8c79b8e4322712604f1818601c4a1a189d5762f47cbf7e5c60ac54b11138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160306465b0b60002e8009ea00c1468e48c310e004ea850b879bfb118)).1
private def s348 : State := .scan 28607298525 57182284544 1823 1
private def z348 : Certificate := (decode 4096 (inflate 82 0x25203894e8c79b8e4322712604f1818601c4a1a189d5762f47cbf7e5c60ac54b11138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160306465b0b60002e8009ea00c1468e48c310e004ea850b879bfb118)).1
private def s349 : State := .scan 28725918975 57419227712 1819 1
private def z349 : Certificate := (decode 4096 (inflate 72 0x301a250be46461317ef4e2894b064680747874fe575e874b629320c06305de8e833cf2690d3a4557004565f0fa44c227379244adfecf557eed9603552594cc2ca617338818e3d309fc764203060f7b118)).1
private def s350 : State := .scan 29081780325 58130057216 1789 1
private def z350 : Certificate := (decode 4096 (inflate 59 0x49336608acf18d16960023f6dc4db22e06a4b02552ff6ce00716a649ea53db153e856daac9e712eb04bbfdf8e7fc6a1668c802ca00b9472377a89c5a5a30b1bd7b118)).1
private def s351 : State := .scan 29319021225 58603943552 1783 1
private def z351 : Certificate := (decode 4096 (inflate 68 0x96e440d22b14fa75eb004fe3392b9c6a277c90cca971f864ea2912c045a5593afc6407138dc4aef6eb45bb410e064e657f4fef67e742cbcb0079b977c2d714c94b4191e8ff7e234630af7b118)).1
private def s352 : State := .scan 30267984825 60499488896 1763 1
private def z352 : Certificate := (decode 4096 (inflate 81 0x138fdca407129d18f371c8644e24c09e3030c0389434313aaec5e8f97efcb8c158a96222712634ba178f0642667788f7ee4d0d88466a77cc149eef8c97e2e21278edc2c060c8cb616c0005d0013d401828d1c918621c009d3d7b118)).1
private def s353 : State := .scan 30505225725 60973375232 1753 1
private def z353 : Certificate := (decode 4096 (inflate 71 0x427cf948b0c2e72f9b6567f1a8598c190b860c2474da0c64311d978631d26c9cca89289f81a19909e46c012cc04423a008b544c715aefbfe52dbc4de43768843eaa0001d4622188d4c62519a60f7b118)).1
private def s354 : State := .scan 30979707525 61921147904 1731 1
private def z354 : Certificate := (decode 4096 (inflate 60 0x604b22a309000f36608acf18d16960023f6dc4db22e06a4b02552ff6ce00716a649ea53db153e856daac9e712eb04bbfdf8e7fc6a1668c802ca00b9472377af68f7b118)).1
private def s355 : State := .scan 31572809775 63105863744 1699 1
private def z355 : Certificate := (decode 4096 (inflate 60 0xfdd06591518480079b3045678c68b4b0011fb6e26d91703525812a97fb670038b5324f529ed8a9f42b6d564f38975825dfefc73fe350b34640165005ca391b000f7b118)).1
private def s356 : State := .scan 32047291575 64053636416 1687 1
private def z356 : Certificate := (decode 4096 (inflate 73 0x13aaec52c13e604bc0c068942f919184c5fbd38a252c191a01d1e1d3f95d7a1d2d8a4c83018c177a3a0cf3c9a434e9155c011597c3e913089cde4912b7fb3d55fbb6580d54965330b2985c4466d5a059ec318)).1
private def s357 : State := .scan 32165912025 64290579584 1671 1
private def z357 : Certificate := (decode 4096 (inflate 67 0xc18d819bcd8013c0601a45629f4ebd6009fc6725738d44ef9219952e3f0c9d45225808b4ab275f8c80e271b895dedd68b76821c0c9ccafe9fdecfce85979600f372ef85ae299200af7b118)).1
private def s358 : State := .scan 19770075 39490528 2203 2
private def z358 : Certificate := (decode 4096 (inflate 99 0x4d2c572b79833909b47e61ede80e2a0eac86802b932a24a27e0686642791b004b000614f5e60b07558025400b55763d8f8d60e6c7a80c0e0f52940c2513f03433213c8d801bd0758182c800aac9e712e7ac02ce86874861368d89be01042c0021b1b00baaf350601ea02ac86bd60506)).1
private def s359 : State := .scan 19770075 39490528 2113 2
private def z359 : Certificate := (decode 4096 (inflate 99 0xe70038b5324f529ed8a9f42b6d564f38975825dfe019ea0307852ac01196300e2d4c93d4a7b62a7d0adb5593ce25d60975118001752ab150a61c418115cd67ed55d8f63e35839b4c40d4207d0209082b45a1d2d8a4c83018c177a3a0cf3c9a434e9120cf50181c295730001f68104)).1
private def s360 : State := .scan 19770075 39490528 2011 2
private def z360 : Certificate := (decode 4096 (inflate 95 0xe2e06a4b02552ff6ce00716a649ea53db153e856daac9e712eb04bbfde5871be09182b000c75484fa69b32065058115cd67ed55d8f63e35839b4c40d42ffc26241b6af8e3060a086216068659316068a8c23d34b15cade60ce426d1f9f70183d7981c1e14aca08ddab67)).1
private def s361 : State := .scan 19770075 39490528 1951 2
private def z361 : Certificate := (decode 4096 (inflate 120 0x90cfa9f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eee9606257e060186f0583c9556008d4b460c0c300e250d0c4eabb17a3e5fbf2e30562a58889c498d2e85e3c190999de23dfb9343621190c06dab00b3c60c12a8d44ef9219952e3f0c9d45225808b4ab275f8c80e271b895dedd68b76821c0c9ccafe9106f40715259d185ebe3)).1
private def s362 : State := .scan 19770075 39490528 1873 2
private def z362 : Certificate := (decode 4096 (inflate 100 0xa5d8006188b8030f20b8d04310b89b1b020031c46a0608b4c4311794e7e3b179860e7d1df5cb6493ebd44a53550c47a193903442b938c3d20f50182e6275eb8900e990da55158063aa427d34d9903282c08ae6b3f6aaec7b1f1ac1cda6206a17ffeec60c1eaf30583c9556001bb54ab04)).1
private def s363 : State := .scan 19770075 39490528 1861 2
private def z363 : Certificate := (decode 4096 (inflate 103 0x4e8c79b8e4322712604f1818601c4a1a189d5762f47cbf7e5c60ac54b11138931a5d0bc78321333bc47bf72686c423353be60a4f778f985d501c566160189d7ac013f8ce4ae71a89df24332a5c7e193a8a44b01169564ebf1901c4e3712bbdbad16ed0438193995fd3fbc4c307b159855835ea55)).1
private def s364 : State := .scan 19770075 39490528 1801 2
private def z364 : Certificate := (decode 4096 (inflate 103 0x1a45629f4ebd6009fc6725738d44ef9219952e3f0c9d45225808b4ab275f8c80e271b895dedd68b76821c0c9ccafe9fdecf080c7abce2a0f98580622b159e31a2d2c0047edb89b645c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1b000185d4aa81c1f30b001805ebe3)).1
private def s365 : State := .scan 19770075 39490528 1777 2
private def z365 : Certificate := (decode 4096 (inflate 108 0x9d48e215290fa40d218ac67393ea7c8e870e8e722c98b03454611e9a58ae56f306721368fcfbbb9cc07e66311830464c0308a442714bb000c31170061e4171a0862171363604006388d40c116988622f29cfc762f30c1cfa3beb96c927d7a894a6aa188f4327206885727187a46169b478f07af32592ce83f40)).1
private def s366 : State := .scan 19770075 39490528 1747 2
private def z366 : Certificate := (decode 4096 (inflate 112 0x8e42cc79e0c5524141ab7b6990da55158063aa427d34d9903282c08ae6b3f6aaec7b1f1ac1cda6206a17ffeffcf006dab00b3c623080304f9812f0301a250be46461317ef4e2894b064680747874fe575e874b629320c06305de8e833cf2690d3a4557004565f0fa44c227379244adfecf557c0cf5b3c6230581801dab40)).1
private def s367 : State := .scan 19770075 39490528 1693 2
private def z367 : Certificate := (decode 4096 (inflate 128 0x8bd340d1a84f9f2916185ce5f36cacfe350b31832170c1848e9b418c8623b2f0c63a4d9399512513f03433213c8d8025980884740116a898e2b5df7fca5b789bc86ed1087b051aeabce2a0f2592ac18c03885c6390b31e78315490506adeda643695456018ea909f4d36640ca0b022b9acfdaabb1ec7c6b07369881a85fffbff3c143c386dab998346230806031dab99)).1
private def s368 : State := .scan 19770075 39490528 1657 2
private def z368 : Certificate := (decode 4096 (inflate 63 0x482f541a0cb22a309000f36608acf18d16960023f6dc4db22e06a4b02552ff6ce00716a649ea53db153e856daac9e712eb04bbfdf8e7fc6a1668c802ca0fb3d86308386005eb02)).1
private def s369 : State := .scan 19770075 39490528 1381 2
private def z369 : Certificate := (decode 4096 (inflate 203 0x45a58008fdb7136c8b81a92c0954bfdb3801c5a9927a94f6c54fa15b6ab279c4bac12eff7e39ff1a859a3200b2802e51c8ddea2716968c2c787603022f19300f68167b0c60f4b77f3b224308817dd4aa5b06dfe760c49a253a91818ff0181ab174ff6ea18013887308ff7981afcd6ff3b032252c00425c6fdcc9e1aefe7601a19718e0301ef5f1969abfac6c40611160002755d8a424dafdb3958f27f7775a753031d6e44830bbd4ab676b17df6b08dc5e871e905ea823144bf4ab672b0a4feeea783224c60c4ae1d1a8ccb47f8a55c2e4d9d85cfd7f0430456707e5540d601800bd60108)).1
private def s370 : State := .scan 19770075 39490528 1321 2
private def z370 : Certificate := (decode 4096 (inflate 142 0x2134b064680747874fe575e874b629320c06305de8e833cf2690d3a4557004565f0fa44c227379244adfecf557eed9603552594cc2ca617338818e3d309fc7642038a4c275158bc26361b6a95605618c1c9eefe764469f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eeee78621509a2028d339fcca6e0c9681a4200c8062191501c32bf0d9ea000747c74ae846ff1d86305a1efe8000084985ebe3)).1
private def s371 : State := .scan 19770075 39490528 1297 2
private def z371 : Certificate := (decode 4096 (inflate 137 0x11ce459316068a8c23d34b15cade60ce426d1f9f7773c310a84d1014699cfe6537064b40d2100640310c8a80e195f86cf50003a3e3a57429fb0c00de80e624ad803bfced438d00e8f0e9fcaebd0e96c5264180c60bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b2998594c2e671031c7a613f8ec840714984ea2b1784c6c30067a956c3182b3fcfeee61801bf40)).1
private def s372 : State := .scan 19770075 39490528 1237 2
private def z372 : Certificate := (decode 4096 (inflate 121 0x19fb55763d8f8d60e6d310350bfff7fe782870997d3adb8c18301810d9380e2f8e904fb2d2900722980686c76190f8fcfe32f52ac1a31182b1d07efb580322b2a8a4829b32065058115cd67ed55d8f63e35839b4c40d42fffdff9e0a1c265f4eb6e3060c0604364e038be3a413ecb4a401c8a601a1b1d8643c36d5a059e0d188c15cc03f7dac5ebe3)).1
private def s373 : State := .scan 19770075 39490528 1213 2
private def z373 : Certificate := (decode 4096 (inflate 115 0xe271b895dedd68b76821c0c9ccafe9fdecfce85979600f372ef85ae2992968323d1fefc468d7e605ca26c687000c7363031a5b17f6862420006baaf30592c95d0477f9dac16aaec7b1f1ac1cda6206a17ffeffcf050e132fa75b71830603021b2701c5f1d209f65a5200e45300d0d8ec321f1f9fc65eb40b3c62306c61fe83f40)).1
private def s374 : State := .scan 19770075 39490528 1171 2
private def z374 : Certificate := (decode 4096 (inflate 117 0xc894a6aa188f4327206885727187a46169b478f66a51149b50eeb13005f68b09974398d128f31a43249cd3255910000e134a89832c9198fc2e25396186dab0082760d663fd4862b38975825dfefc73fe350b34640165005ca391bbd44e2d2d1858f0ec06045e3260984b223199418e2f3289300061e80c0e4b2557990fef7301f4ab02)).1
private def s375 : State := .scan 19770075 39490528 1123 2
private def z375 : Certificate := (decode 4096 (inflate 112 0x304a25f8b8849e3b70b0183232d85b000174004f50060a3472461887002754285d16651f18002192c85d198119f84fe1b0e0c51e1910a31be01615a93dfcec0c47831139bc92256ff67aabf76cb01aa92ca6616530b99c40c71e984fe3b2101c52613a8ac5e131b0c446271f8646a3d37f4801eb00ec3409efe760183f99)).1
private def s376 : State := .scan 19770075 39490528 1063 2
private def z376 : Certificate := (decode 4096 (inflate 135 0x57e1b3d4000e8f8e95d0a7ec39900c3117004700d12904640716c3062571701c5cf57983c29560c2fbf5b03000002fb4584cba1cc6894798d21924e6992ac88000709a544c19648cc7e17129cceae10bc6c25eb048c2e59efe766465b0b60002e8009ea00c1468e48c310e004ea850ba2cca3e3000432590ba330233f09fc361c18a3c3220c086caa18c36a956cf1831acff40c848c5ebe3)).1
private def s377 : State := .power 26325 52514 751 1 2
private def z377 : Certificate := (decode 4096 (inflate 89 0x10e3780579413c18c1807430c1800f8a0183d601e43586c74046e5c6063de556b06fbf5b1df8a00e470fa444c1913be019ea558316c34ff77471811784c6c311189c7e191a8f4dfd3300c46a27550c430310c181eaf303852adcc5f7eb601af58415cc5fa)).1
private def s378 : State := .scan 27520602525 55011355784 1869 1
private def z378 : Certificate := (decode 4096 (inflate 81 0xc6a5d8006188b8030f20b8d04310b89b1b020031c46a0608b4c4311794e7e3b179860e7d1df5cb6493ebd44a53550c47a193903442b938c3d230b4da3c7b35288a4da877589802fb4584cba1cc6894798d21924e6992ac88f7b118)).1
private def s379 : State := .scan 28357579575 56683191488 1823 1
private def z379 : Certificate := (decode 4096 (inflate 82 0x25203894e8c79b8e4322712604f1818601c4a1a189d5762f47cbf7e5c60ac54b11138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160306465b0b60002e8009ea00c1468e48c310e004ea850b879bfb118)).1
private def s380 : State := .scan 28835852175 57638526176 1819 1
private def z380 : Certificate := (decode 4096 (inflate 72 0x301a250be46461317ef4e2894b064680747874fe575e874b629320c06305de8e833cf2690d3a4557004565f0fa44c227379244adfecf557eed9603552594cc2ca617338818e3d309fc764203060f7b118)).1
private def s381 : State := .scan 28955420325 57877359848 1813 1
private def z381 : Certificate := (decode 4096 (inflate 72 0x301a250be46461317ef4e2894b064680747874fe575e874b629320c06305de8e833cf2690d3a4557004565f0fa44c227379244adfecf557eed9603552594cc2ca617338818e3d309fc764203063d7b118)).1
private def s382 : State := .scan 29314124775 58593860864 1783 1
private def z382 : Certificate := (decode 4096 (inflate 68 0x96e440d22b14fa75eb004fe3392b9c6a277c90cca971f864ea2912c045a5593afc6407138dc4aef6eb45bb410e064e657f4fef67e742cbcb0079b977c2d714c94b4191e8ff7e234630af7b118)).1
private def s383 : State := .scan 29553261075 59071528208 1783 1
private def z383 : Certificate := (decode 4096 (inflate 68 0x96e440d22b14fa75eb004fe3392b9c6a277c90cca971f864ea2912c045a5593afc6407138dc4aef6eb45bb410e064e657f4fef67e742cbcb0079b977c2d714c94b4191e8ff7e234630af7b118)).1
private def s384 : State := .scan 30509806275 60982197584 1753 1
private def z384 : Certificate := (decode 4096 (inflate 71 0x427cf948b0c2e72f9b6567f1a8598c190b860c2474da0c64311d978631d26c9cca89289f81a19909e46c012cc04423a008b544c715aefbfe52dbc4de43768843eaa0001d4622188d4c62519a60f7b118)).1
private def s385 : State := .scan 30748942575 61459864928 1747 1
private def z385 : Certificate := (decode 4096 (inflate 72 0x6427cf948b0c2e72f9b6567f1a8598c190b860c2474da0c64311d978631d26c9cca89289f81a19909e46c012cc04423a008b544c715aefbfe52dbc4de43768843eaa0001d4622188d4c62519a63d7b118)).1
private def s386 : State := .scan 31227215175 62415199616 1727 1
private def z386 : Certificate := (decode 4096 (inflate 61 0x12241c6a253a91c42a521f481a43158ce727d4f91d0e1d1ce459316068a8c23d34b15cade60ce426d1f9f7773c310a84d1014699cfe6537064b40d2100640310c033d7b118)).1
private def s387 : State := .scan 31825055925 63609367976 1683 1
private def z387 : Certificate := (decode 4096 (inflate 83 0x4b65f13a2181811a8c9806114884e29760018622e00c3c82e3410c42e26c6c0800c711a81822d310c45e539f8ec5e61839f477d72d924faf51294d54311e864e40d10ae4e30f48c2d368f1ecd4a22936a1dd62600bed16120c181bfb118)).1
private def s388 : State := .scan 32303328525 64564702664 1631 1
private def z388 : Certificate := (decode 4096 (inflate 80 0x8ace00111a852cc12c004e3f72901c4a7463cdc7219138930278c0c300e250d0c4eabb17a3e5fbf2e30562a58889c498d2e85e3c190999de23dfb934362119a9df30527bbe325f8b8849e3b70b0183232d85b000174001bfb118)).1
private def s389 : State := .scan 19928025 39805612 2161 2
private def z389 : Certificate := (decode 4096 (inflate 98 0x22d310c45e539f8ec5e61839f477d72d3d5e614c08ac862d2ac9d7e320389c6e2577b737a030583aae1730b95bcc19c84da241271bc160f529460bbd1d0679d867a5541d59320c4fa2712634ba166fb3958194d9860c1e55821583115034324c1e80c0d5800c3b7954b07b3d7c706)).1
private def s390 : State := .scan 19928025 39805612 2083 2
private def z390 : Certificate := (decode 4096 (inflate 107 0x50632188ecbc318e9364e6544944fc0d0cc84f2360096602211d0000c1e558141a105831e6c073801c5a9927a94f6c54fa15b6ab279c4bac12e0c0606eaac542960030c57a1d2d8a4c83018c177a3a0cf3c9a434e7ae66105830060318e9364e6544944fc0d0cc84f2360096600f4aa81c29560143b54ab04)).1
private def s391 : State := .scan 19928025 39805612 1993 2
private def z391 : Certificate := (decode 4096 (inflate 114 0x3534b064680747874fe575e874b629320c06305de8e833cf2690d3a4557004565f0fa400036d582460ac1861c4a821885c4d8d810018e23503045a62188bca73f1d8bcc3073e8efae5b249f5ea2529aa861eb028c1622e06a4b02552ff6ce00716a649ea53db153e856daac9e712eb04bbfdd18631e07255852c191a019f68104)).1
private def s392 : State := .scan 19928025 39805612 1933 2
private def z392 : Certificate := (decode 4096 (inflate 112 0x8ce4ae71a89df24332a5c7e193a8a44b01169564ebf1901c4e3712bbdbad16ed0438193995fd39a006f5e6070792ab31d89b645c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbcb5b8f0def30792ab0010988d3e4743874739164c581a2a308f4d2c572b79833909b47e7ddd20181ef30592ac5ebe3)).1
private def s393 : State := .scan 19928025 39805612 1867 2
private def z393 : Certificate := (decode 4096 (inflate 107 0x4aa5f36cacfe350b31832170c1848e9b418c8623b2f0c63a4d9399512513f03433213c8d8025980884740116a898e2b5d9af769f73063d609614343323098bf7a7144a58323403a3c3a7f2baf43a5b14990603182ef47419e7934869d22ab8022b2f87d2261139bc92256f3183036d5ccd84ad4bb000cfb04)).1
private def s394 : State := .scan 19928025 39805612 1831 2
private def z394 : Certificate := (decode 4096 (inflate 101 0xc09c52ec0030c45c0187905c6821885c4d8d810018e23503045a62188bca73f1d8bcc3073e8efae5b249f5ea2529aa8623d0c9c81a215c9c61e91137a957b080a64828356f6d321b4aa2b00c75484fa69b32065058115cd67ed55d8f63e35839b4c40d42fffdf53201819d5505cc2c5eb02)).1
private def s395 : State := .scan 19928025 39805612 1783 2
private def z395 : Certificate := (decode 4096 (inflate 105 0x10cca458617397cdb2b3f8d42cc60c85c306123a6d0632188ecbc318e9364e6544944fc0d0cc84f2360096602211d0045aa2638ad77df6b871be0167ec21861120c062a920a0d5bdb4c86d2a8ac031d5213e9a6cc8194160457359fb55763d8f8d60e6d310350bfff7e8060f4aa82c1f30b00c0183f99)).1
private def s396 : State := .scan 19928025 39805612 1753 2
private def z396 : Certificate := (decode 4096 (inflate 117 0x609f3025e060344a17c8c8c262fde9c512960c8d00e8f0e9fcaebd0e96c5264180c60bbd1d0679e4d21a748aae008acbe1f489844e6f24895bfd9ca0c03fc7188c20c0003866522c30b9cbe6d959fc6a16630642e183091d3683190c4765e18c749b2732a24a27e0686642791b004b301108e8022d5131c56bbefe731d552592b1dab40)).1
private def s397 : State := .scan 19928025 39805612 1723 2
private def z397 : Certificate := (decode 4096 (inflate 110 0xd1a84f9f2916185ce5f36cacfe350b31832170c1848e9b418c8623b2f0c63a4d9399512513f03433213c8d8025980884740116a898e2b5df7fca5b78019ea0f2592ac030188d44a75238854a43e9034862b19ce4fa9f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eeee6980601755e6072592b1dab40)).1
private def s398 : State := .scan 19928025 39805612 1657 2
private def z398 : Certificate := (decode 4096 (inflate 128 0x1db6414d0346a13e7ca458617397cdb2b3f8d42cc60c85c306123a6d0632188ecbc318e9364e6544944fc0d0cc84f2360096602211d0045aa2638ad77dff296de26f21bb4421f550795605618c15819190018eb72241c6a253a91c42a521f481a43158ce727d4f91d0e1d1ce459316068a8c23d34b15cade60ce426d1f9f7773c310a84d10f0182c1e4b259d490fb04)).1
private def s399 : State := .scan 19928025 39805612 1627 2
private def z399 : Certificate := (decode 4096 (inflate 89 0x10e8d4665b2f89d10c0c08d464c0308a442714bb000c31170061e4171a0862171363604006388d40c116988622f29cfc762f30c1cfa3beb96c927d7a894a6aa188f4327206885727187a46169b478f66a51149b50eeb130057982eabce2b3125a801dab40)).1
private def s400 : State := .scan 19928025 39805612 1327 2
private def z400 : Certificate := (decode 4096 (inflate 214 0x3393ea7c8e870e8e722c98b03454611e9a58ae56f306721368fcfbbb9e1885426880a34ce7f329b8325a0690803201886454070cafc367a8001d1f1d2b030f68104b0c61b2df7dac001210344030327fd00c6377f3b22430f3d0c32fe5540d566e5fbdf43606046a32601827dd4aa82ac8d6ff3b06288606046a32601c3fe01042fb57f515b25c6380c07bd4ab043c95dfcec9cd4296609600032bfbcc1556d25fbdf42180344a436d905340d1a2fb5601672da97f40095c3a351996cbe26180c8fe0ebe25bfced2e88caa195090db6414d1faaa0ed617bf5b0609442e4d0d18002782f6ac020886d187d54b17a9560508)).1
private def s401 : State := .scan 19928025 39805612 1303 2
private def z401 : Certificate := (decode 4096 (inflate 150 0x26f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eeee78621509a2028d339fcca6e0c9681a4200c8062191501c32bf0d9ea000747c74ae846301b5733618c1585e7f7730e2187905c6821885c4d8d810018e23503045a62188bca73f1d8bcc3073e8efae5b249f5ea2529aa8623d0c9c81a215c9c61e9185a6d1e3d9a944526d43bac4c017da2c265d0e6344a3cc690c92734c956440003b0499eb008258630592efe83f40)).1
private def s402 : State := .scan 19928025 39805612 1291 2
private def z402 : Certificate := (decode 4096 (inflate 145 0x17c90cca971f864ea2912c045a5593afc6407138dc4aef6eb45bb410e064e657f4fef67e742cbcb0079b977c2d714c94b4191e8ff7e2346bf302e5136343800639b1818c015ed02c3182bb7cfeee604306123a6d0632188ecbc318e9364e6544944fc0d0cc84f2360096602211d0045aa2638ad77dff296de26f21bb4421f550000ea3110c46a63128cd301919d06122be98b4c81909aa83cab02b0c60b07dfd035ea55)).1
private def s403 : State := .scan 19928025 39805612 1231 2
private def z403 : Certificate := (decode 4096 (inflate 151 0x4b8c158a96222712634ba178f0642667788f7ee4d0d88466a77cc149eef8c97e2e21278edc2c060c8cb616c0005d0013d401828d1c918621c009d50a17459947c6000864b21746604658c0781c1e4b257a21dfe76004b629320c06305de8e833cf2690d3a4557004565f0fa44c227379244adfecf557eed9603552594cc2ca617338818e3d309fc7642038a4c275158bc26361888c4e3ef52ac0a0d188c159083f7dac0191595035ebe3)).1
private def s404 : State := .scan 19928025 39805612 1201 2
private def z404 : Certificate := (decode 4096 (inflate 122 0x3e10b8e833cf2690d3a4557004565f0fa44c227379244adfecf557eed9603552594cc2ca617338818e3d309fc7642038a4c275158bc26361888c4e3f0c8d00062ea5562a4b257fa1dfe769853e856daac9e712eb04bbfdf8e7fc6a1668c802ca00b9472377a89c5a5a30b1e1d80c08bc64c13096446332831c5e651261b560d188c1c987fa858ddab40)).1
private def s405 : State := .scan 19928025 39805612 1153 2
private def z405 : Certificate := (decode 4096 (inflate 122 0x3b9e1885426880a34ce7f329b8325a0690803201886454070cafc367a8001d1f1d2ba14fd8732018622e008e01a25208cbd4ab04ec15d1c3f7dac2872d924faf51294d54311e864e40d10ae4e30f48c2d368f1ecd4a22936a1dd62600bed16132e8731a251e634864939a64ab220001c26951306592331f85c480c060db54ab188c1ad47fa908183f99)).1
private def s406 : State := .scan 19928025 39805612 1093 2
private def z406 : Certificate := (decode 4096 (inflate 108 0xa2302ed9603552594cc2ca617338818e3d309fc7642038a4c275158bc26361888c4e3f0c8d47a6fe998062351360a35d50181c1e4aab18a7dfad8304d102869b7b3d55fbb6580d54965330b2985cce20638f4c27f1d9080e29309d4562f098d86223138fc32351e9bfa66018033d60104b098527fa8a835ebe3)).1
private def s407 : State := .scan 19928025 39805612 1051 2
private def z407 : Certificate := (decode 4096 (inflate 137 0x11d9080e29309d4562f098d86223138fc32351e9bfa660188d44eaa188650cc6d5a041a107145fea5b2d0647a3fdf88d1afcc0b944d8d0e0018e6c60634b62fed0c486f5109d4fc0c0690c5c6063918600c1ebce2a0f0a558fd3efd6c0c22556a859a3200b2802e51c8ddea2716968c2c787603022f19304c259118cca0c71799449811694b1a3f97303036ac147d020d182e0b1feee619f4ab02)).1
private def s408 : State := .power 26325 52514 757 1 2
private def z408 : Certificate := (decode 4096 (inflate 79 0x600cf00dce81807430c1807831f7de0c060185c28391b0e343c3c4cc0c0690c5c6063918624743909ea0ebd1abfdba806047e7f1984c42292a186ba1218934363260a086dab40b3c18ae225fbed60601bb5681678315945fa)).1
private def s409 : State := .power 26325 52514 761 1 2
private def z409 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s410 : State := .power 26325 52514 769 1 2
private def z410 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s411 : State := .power 26325 52514 773 1 2
private def z411 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s412 : State := .scan 26746647525 53464293344 1893 1
private def z412 : Certificate := (decode 4096 (inflate 60 0x90c56339c9f53e4743874739164c581a2a308f4d2c572b79833909b47e7dddcf0c42a1344051a673f994dc192d0348401900c4322a038657e1b3d4000e8f8e18af7b118)).1
private def s413 : State := .scan 26870954175 53712579536 1889 1
private def z413 : Certificate := (decode 4096 (inflate 59 0x302adeda643695456018ea909f4d36640ca0b022b9acfdaabb1ec7c6b07369881a85fffbff3c14384cbe9d6dc60c180c086c9c0717c74827d9694803914c033d7b118)).1
private def s414 : State := .scan 26995260825 53960865728 1889 1
private def z414 : Certificate := (decode 4096 (inflate 59 0x302adeda643695456018ea909f4d36640ca0b022b9acfdaabb1ec7c6b07369881a85fffbff3c14384cbe9d6dc60c180c086c9c0717c74827d9694803914c033d7b118)).1
private def s415 : State := .scan 27368180775 54705724304 1873 1
private def z415 : Certificate := (decode 4096 (inflate 67 0x4ebd6009fc6725738d44ef9219952e3f0c9d45225808b4ab275f8c80e271b895dedd68b76821c0c9ccafe9fdecfce85979600f372ef85ae2992968323d1fefc468d7e605ca26c6873d7b118)).1
private def s416 : State := .scan 27492487425 54954010496 1869 1
private def z416 : Certificate := (decode 4096 (inflate 81 0xc6a5d8006188b8030f20b8d04310b89b1b020031c46a0608b4c4311794e7e3b179860e7d1df5cb6493ebd44a53550c47a193903442b938c3d230b4da3c7b35288a4da877589802fb4584cba1cc6894798d21924e6992ac88f7b118)).1
private def s417 : State := .scan 28611247275 57188586224 1823 1
private def z417 : Certificate := (decode 4096 (inflate 82 0x25203894e8c79b8e4322712604f1818601c4a1a189d5762f47cbf7e5c60ac54b11138931a5d0bc78321333bc47bf72686c423353be60a4f77c64bf171093c76e160306465b0b60002e8009ea00c1468e48c310e004ea850b879bfb118)).1
private def s418 : State := .scan 29481393825 58926589568 1783 1
private def z418 : Certificate := (decode 4096 (inflate 68 0x96e440d22b14fa75eb004fe3392b9c6a277c90cca971f864ea2912c045a5593afc6407138dc4aef6eb45bb410e064e657f4fef67e742cbcb0079b977c2d714c94b4191e8ff7e234630af7b118)).1
private def s419 : State := .scan 29978620425 59919734336 1747 1
private def z419 : Certificate := (decode 4096 (inflate 72 0x6427cf948b0c2e72f9b6567f1a8598c190b860c2474da0c64311d978631d26c9cca89289f81a19909e46c012cc04423a008b544c715aefbfe52dbc4de43768843eaa0001d4622188d4c62519a63d7b118)).1
private def s420 : State := .scan 30102927075 60168020528 1731 1
private def z420 : Certificate := (decode 4096 (inflate 60 0x604b22a309000f36608acf18d16960023f6dc4db22e06a4b02552ff6ce00716a649ea53db153e856daac9e712eb04bbfdf8e7fc6a1668c802ca00b9472377af68f7b118)).1
private def s421 : State := .scan 30475847025 60912879104 1687 1
private def z421 : Certificate := (decode 4096 (inflate 73 0x13aaec52c13e604bc0c068942f919184c5fbd38a252c191a01d1e1d3f95d7a1d2d8a4c83018c177a3a0cf3c9a434e9155c011597c3e913089cde4912b7fb3d55fbb6580d54965330b2985c4466d5a059ec318)).1
private def s422 : State := .scan 30724460325 61409451488 1657 1
private def z422 : Certificate := (decode 4096 (inflate 61 0x10b9f80e1964b8c721663cf062a920a0d5bdb4c86d2a8ac031d5213e9a6cc8194160457359fb55763d8f8d60e6d310350bfff7fe782870997d3adb8c1830180f5a059ec318)).1
private def s423 : State := .scan 31718913525 63395741024 1571 1
private def z423 : Certificate := (decode 4096 (inflate 64 0x9a8018713aad0e3d20bd506832c8a8c24003cd9822b3c6345a58008fdb7136c8b81a92c0954bfdb3801c5a9927a94f6c54fa15b6ab279c4bac12eff7e39ff1a859862bda059ec318)).1
private def s424 : State := .scan 31967526825 63892313408 1545 1
private def z424 : Certificate := (decode 4096 (inflate 63 0x49e9e0c96e361218894ea6063adc89071a894ea4710a9487d20690c56339c9f53e4743874739164c581a2a308f4d2c572b79833909b47e7dddcf0c42a1344030066d58059ec318)).1
private def s425 : State := .scan 20717775 41381032 2083 2
private def z425 : Certificate := (decode 4096 (inflate 103 0x45e9b32065058115cd67ed55d8f18e22336ac02108697c56575e874b629320c06305957ac0209062c45e26180c63a4d9399512506301b5733062c1803018c749b2732a24a0c60fccc1901d6c045a5593af8de030755cc00196990603117183d4ab048d8033e067a95604588b8c01e555e9560506)).1
private def s426 : State := .scan 20717775 41381032 1987 2
private def z426 : Certificate := (decode 4096 (inflate 117 0x111a7c8e870e8e722c98b03454611e9a58ae56f3067213689049c606fccc1a1080d4d2c191a01d1e1d3f95d7a1d2d8a4c83018c177a3a0cf3c9a427a81c1e14ab064a0614b064680747874fe575e874b629320c06305de8e833cf26079560d082b000c75484fa69b32065058115cd67ed55d8f63e352b06baa038a852b2277c90801bf67)).1
private def s427 : State := .scan 20717775 41381032 1873 2
private def z427 : Certificate := (decode 4096 (inflate 102 0x22e0690c56339c9f53e4743874739164c581a2a308f4d2c572b79833909b47e7dc067ac1a3056a5d822d9c9f53e4743874739164c581a2a308f4d2c572b79833909b47e61ede92ac22d92b9c6a277c90cca971f864ea2912c045a5593afc6407138dc4aef6eb433cab6783420ac00859f60167)).1
private def s428 : State := .scan 20717775 41381032 1831 2
private def z428 : Certificate := (decode 4096 (inflate 123 0x3243e9034862b19ce4fa9f23a1c3a39c8b262c0d151847a6962b95bcc19c84da3f3eedfb051f408241a30588744675eb004fe3392b9c6a277c90cca971f864ea2912c045a5593afc6407138dc4aef6eb45bb410e06baa030792b03919184c5fbd38a252c191a01d1e1d3f95d7a1d2d8a4c83018c177a3a0cf3c9a434e9155c01151bc060f25619f4ab02)).1
private def s429 : State := .scan 20717775 41381032 1783 2
private def z429 : Certificate := (decode 4096 (inflate 109 0x119300c229109c52ec0030c45c0187905c6821885c4d8d810018e23503045a62188bca73f1d8bcc3073e8efae5b249f5ea2529aa8623d0c3d4060798587c24916185ce5f36cacfe350b31832170c1848e9b418c8623b2f0c63a4d9399512513f03433213c8d8025980884740116a898e2a0c0f40730b00c0183f99)).1
private def s430 : State := .scan 20717775 41381032 1753 2
private def z430 : Certificate := (decode 4096 (inflate 106 0x61e7ca458617397cdb2b3f8d42cc60c85c306123a6d0632188ecbc318e9364e6544944fc0d0cc84f2360096602211d0045aa2638ad766b0e1bc1f311c96e440d22b14fa75eb004fe3392b9c6a277c90cca971f864ea2912c045a5593afc6407138dc4aef6eb45bb410e064e657f4883795505cc31dab40)).1
private def s431 : State := .scan 20717775 41381032 1723 2
private def z431 : Certificate := (decode 4096 (inflate 102 0x2e31c8598f3c18aa4828356f6d321b4aa2b00c75484fa69b32065058115cd67ed55d8f63e35839b4c40d42fffdf526f82760c12985802780c0348ac53e9d7ac013f8ce4ae71a89df24332a5c7e193a8a44b01169564ebf1901c4e3712bbdbad16ed0438193995fd39b100c1e95507cc31dab40)).1
private def s432 : State := .scan 20717775 41381032 1657 2
private def z432 : Certificate := (decode 4096 (inflate 124 0x968c23cc6c0cde6c009e0300d22b14fa75eb004fe3392b9c6a277c90cca971f864ea2912c045a5593afc6407138dc4aef6eb45bb410e064e657f4fef64180147d0209188c16061f08bd340d1a84f9f2916185ce5f36cacfe350b31832170c1848e9b418c8623b2f0c63a4d9399512513f03433213c8d8025980884740116a898e2b5df79ea4b259d490fb04)).1
private def s433 : State := .scan 20717775 41381032 1621 2
private def z433 : Certificate := (decode 4096 (inflate 117 0x1438f482f541a0cb22a309000f36608acf18d16960023f6dc4db22e06a4b02552ff6ce00716a649ea53db153e856daac9e712eb04bbfdf8e78053d0181c1e4b25a947a417aa0d06591518480079b3045678c68b4b0011fb6e26d91703525812a97fb670038b5324f529ed8a9f42b6d564f38975825dfefc73c3d0383c964ab00c005eb02)).1
private def s434 : State := .scan 20717775 41381032 1567 2
private def z434 : Certificate := (decode 4096 (inflate 147 0x4d400c389d56871e905ea834196454612001e6cc1159e31a2d2c0047edb89b645c0d49604aa5fed9c00e2d4c93d4a7b62a7d0adb5593ce25d60977fbf1cfebc35bd7981e624aab9dc861f488ace00111a852cc12c004e3f72901c4a7463cdc7219138930278c0c300e250d0c4eabb17a3e5fbf2e30562a58889c498d2e85e3c190999de23dfb934362119a9df30527bbe325f8b8849d82bd2ad9e0d188c160c0c60c0ddab99)).1
private def s435 : State := .scan 20717775 41381032 1291 2
private def z435 : Certificate := (decode 4096 (inflate 188 0xaa48232cd7f2aa06ab4cafdee60884e030c25fb5732791bbf9d90d3045678c602bfa0abb0dbfcec1888b025e060344a16797f4060aac7d3fdba809e0300d22b16493eeabcc15b6af7eb600000964798d819bcd8013c0601810ff2ac19525f7dac3f7109f300013aaec52c1377ed020cda2fbed60c684c2e4d0d18002791e636066e377ac020cbc2fbed60c08dc3e91159c00223500c309fcaa83ad516ff3b0326a0061c4eab438f480047f8059cb045fd484073b88caa195000bf6ce720bbf9d92a9244007331abea06ac01bd8183030bd60108)).1
private def s436 : State := .scan 20717775 41381032 1237 2
private def z436 : Certificate := (decode 4096 (inflate 86 0x21738a252c191a01d1e1d3f95d7a1d2d8a4c83018c177a3a0cf3c9a434e9155c011597c3e913089cde4912b7fb3d55fbb6580d54965330b2985cce20638f4c27f1d9080e29309d4562f098d86222067a956cf618c159ae7f773025f320c0ddab99)).1
private def s437 : State := .scan 20717775 41381032 1213 2
private def z437 : Certificate := (decode 4096 (inflate 128 0xaa427d34d9903282c08ae6b3f6aaec7b1f1ac1cda6206a17ffeffcf050e132fa75b71830603021b2701c5f1d209f65a5200e45300d0d8ec321f1f3187a0b9892ad9f6ff3b58295456018ea909f4d36640ca0b022b9acfdaabb1ec7c6b07369881a85fffbff3c14384cbe9d6dc60c180c086c9c0717c74827d9694803914c034363b0c8786dab4082586305b6efe83f40)).1
private def s438 : State := .scan 20717775 41381032 1171 2
private def z438 : Certificate := (decode 4096 (inflate 133 0xc08ae6b3f6aaec7b1f1ac1cda6206a17ffeffcf050e132fa75b71830603021b2701c5f1d209f65a5200e45300d0d8ec321f1f9fc6612f52ad9e0d188c3d81efe764db034b8fc327514896022d2ac9d7e320389c6e2577b75a2dda087032732bfa7f7b3f3a165e5803cdcbbe16b8a64a5a0c8f47fbf11a35f9817289b1a1c0031cd8c0c696c5c0c31755e7312557a00fef7301f4ab02)).1
private def s439 : State := .scan 20717775 41381032 1123 2
private def z439 : Certificate := (decode 4096 (inflate 145 0x12d0679e4d21a748aae008acbe1f489844e6f24895bfd9eaafddb2c06aa4b2998594c2e671031c7a613f8ec840714984ea2b1784c6c311189c7e191a8f4dc1aeabcc164b257911dfe76064c22f29cfc762f30c1cfa3beb96c927d7a894a6aa188f4327206885727187a46169b478f66a51149b50eeb13005f68b09974398d128f31a43249cd3255910000e134a89832c9198fc2c00636af8e0d188c3d41efe760183f99)).1
private def s440 : State := .scan 20717775 41381032 1087 2
private def z440 : Certificate := (decode 4096 (inflate 118 0x25f0fa44c227379244adfecf557eed9603552594cc2ca617338818e3d309fc7642038a4c275158bc26361888c4e3f0c8d47a6fe9980603d7982c1f30ab2b87dfad830438193995fd3fbd9f9d0b2f2c01e6e5df0b5c53252d0647a3fdf88d1afcc0b944d8d0e0018e6c60634b62fed0c486f5109d4fc0c067ac02cfd83598ff40c848c5eb02)).1
private def s441 : State := .scan 20717775 41381032 1051 2
private def z441 : Certificate := (decode 4096 (inflate 105 0x137f9d0b2f2c01e6e5df0b5c53252d0647a3fdf88d1afcc0b944d8d0e0018e6c60634b62fed0c486f5109d4fc0c0690c5c60633d40f30ad551fdee60187f3c14384cbe9d6dc60c180c086c9c0717c74827d9694803914c034363b0c87c7e7f1984c42292a186ba12186f2ab15987e89dfe7606005eb02)).1
private def s442 : State := .scan 20717775 41381032 997 2
private def z442 : Certificate := (decode 4096 (inflate 138 0x2239694803914c034363b0c87c7e7f1984c42292a186ba1218934363260a086dab0283420fa8bfd00187118c802ca00b9472377a89c5a5a30b1e1d80c08bc64c13096446332831c5e65126045a52c68fe5cc0c0dae1a1cc67a956cf18311cff50e8a4da877589802fb4584cba1cc6894798d21924e6992ac88000709a544c19648cc7e17129cceae10bc6c25ea558141a3057698fdf6b0300ddab99)).1
private def s443 : State := .power 26325 52514 787 1 2
private def z443 : Certificate := (decode 4096 (inflate 71 0x490f00d70a3246c3878f254003c180c030784b0015931c40c7548de481aea55629b2d77f9dac1e98b4c81909aa80ebb0cf6c543135187c2280391c3e91130644ef87ac5429566a2fbf5b0fa554160eab)).1
private def s444 : State := .power 26325 52514 797 1 2
private def z444 : Certificate := (decode 4096 (inflate 1 0x3)).1
private def s445 : State := .power 26325 52514 809 1 2
private def z445 : Certificate := (decode 4096 (inflate 1 0x3)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s0.Closed ∧ s1.Closed ∧ s2.Closed ∧ s3.Closed ∧ s4.Closed ∧ s5.Closed ∧ s6.Closed ∧ s7.Closed ∧ s8.Closed ∧ s9.Closed ∧ s10.Closed ∧ s11.Closed ∧ s12.Closed ∧ s13.Closed ∧ s14.Closed ∧ s15.Closed ∧ s16.Closed ∧ s17.Closed ∧ s18.Closed ∧ s19.Closed ∧ s20.Closed ∧ s21.Closed ∧ s22.Closed ∧ s23.Closed ∧ s24.Closed ∧ s25.Closed ∧ s26.Closed ∧ s27.Closed ∧ s28.Closed ∧ s29.Closed ∧ s30.Closed ∧ s31.Closed ∧ s32.Closed ∧ s33.Closed ∧ s34.Closed ∧ s35.Closed ∧ s36.Closed ∧ s37.Closed ∧ s38.Closed ∧ s39.Closed ∧ s40.Closed ∧ s41.Closed ∧ s42.Closed ∧ s43.Closed ∧ s44.Closed ∧ s45.Closed ∧ s46.Closed ∧ s47.Closed ∧ s48.Closed ∧ s49.Closed ∧ s50.Closed ∧ s51.Closed ∧ s52.Closed ∧ s53.Closed ∧ s54.Closed ∧ s55.Closed ∧ s56.Closed ∧ s57.Closed ∧ s58.Closed ∧ s59.Closed ∧ s60.Closed ∧ s61.Closed ∧ s62.Closed ∧ s63.Closed ∧ s64.Closed ∧ s65.Closed ∧ s66.Closed ∧ s67.Closed ∧ s68.Closed ∧ s69.Closed ∧ s70.Closed ∧ s71.Closed ∧ s72.Closed ∧ s73.Closed ∧ s74.Closed ∧ s75.Closed ∧ s76.Closed ∧ s77.Closed ∧ s78.Closed ∧ s79.Closed ∧ s80.Closed ∧ s81.Closed ∧ s82.Closed ∧ s83.Closed ∧ s84.Closed ∧ s85.Closed ∧ s86.Closed ∧ s87.Closed ∧ s88.Closed ∧ s89.Closed ∧ s90.Closed ∧ s91.Closed ∧ s93.Closed ∧ s97.Closed ∧ s102.Closed ∧ s103.Closed ∧ s104.Closed ∧ s105.Closed ∧ s106.Closed ∧ s118.Closed ∧ s119.Closed ∧ s120.Closed ∧ s121.Closed ∧ s139.Closed ∧ s158.Closed ∧ s178.Closed ∧ s179.Closed ∧ s180.Closed ∧ s202.Closed ∧ s203.Closed ∧ s227.Closed ∧ s228.Closed ∧ s229.Closed ∧ s230.Closed ∧ s255.Closed ∧ s281.Closed ∧ s282.Closed ∧ s283.Closed ∧ s309.Closed ∧ s310.Closed ∧ s311.Closed ∧ s312.Closed ∧ s313.Closed ∧ s344.Closed ∧ s345.Closed ∧ s346.Closed ∧ s377.Closed ∧ s408.Closed ∧ s409.Closed ∧ s410.Closed ∧ s411.Closed ∧ s443.Closed ∧ s444.Closed ∧ s445.Closed := by
  have h0 :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 :=
    checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)
  have h5 :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 :=
    checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [] True.intro (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)
  have h26 :=
    checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)
  have h27 :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 :=
    checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)
  have h36 :=
    checkCertificate_sound z36 s36 [] True.intro (by decide +kernel)
  have h37 :=
    checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)
  have h38 :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z51 s51 [] True.intro (by decide +kernel)
  have h52 :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [] True.intro (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 :=
    checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)
  have h63 :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  have h65 :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 :=
    checkCertificate_sound z66 s66 [] True.intro (by decide +kernel)
  have h67 :=
    checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)
  have h68 :=
    checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)
  have h69 :=
    checkCertificate_sound z69 s69 [] True.intro (by decide +kernel)
  have h70 :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 :=
    checkCertificate_sound z71 s71 [] True.intro (by decide +kernel)
  have h72 :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 :=
    checkCertificate_sound z73 s73 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)
  have h80 :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 :=
    checkCertificate_sound z81 s81 [] True.intro (by decide +kernel)
  have h82 :=
    checkCertificate_sound z82 s82 [] True.intro (by decide +kernel)
  have h83 :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 :=
    checkCertificate_sound z85 s85 [] True.intro (by decide +kernel)
  have h86 :=
    checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)
  have h87 :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 :=
    checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)
  have h92 :=
    checkCertificate_sound z92 s92 [] True.intro (by decide +kernel)
  have h93 :=
    checkCertificate_sound z93 s93 [s92] ⟨h92,True.intro⟩ (by decide +kernel)
  have h94 :=
    checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)
  have h95 :=
    checkCertificate_sound z95 s95 [s94] ⟨h94,True.intro⟩ (by decide +kernel)
  have h96 :=
    checkCertificate_sound z96 s96 [s95] ⟨h95,True.intro⟩ (by decide +kernel)
  have h97 :=
    checkCertificate_sound z97 s97 [s96] ⟨h96,True.intro⟩ (by decide +kernel)
  have h98 :=
    checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)
  have h99 :=
    checkCertificate_sound z99 s99 [s98] ⟨h98,True.intro⟩ (by decide +kernel)
  have h100 :=
    checkCertificate_sound z100 s100 [s99] ⟨h99,True.intro⟩ (by decide +kernel)
  have h101 :=
    checkCertificate_sound z101 s101 [s100] ⟨h100,True.intro⟩ (by decide +kernel)
  have h102 :=
    checkCertificate_sound z102 s102 [s101] ⟨h101,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z108 s108 [s107] ⟨h107,True.intro⟩ (by decide +kernel)
  have h109 :=
    checkCertificate_sound z109 s109 [s108] ⟨h108,True.intro⟩ (by decide +kernel)
  have h110 :=
    checkCertificate_sound z110 s110 [s109] ⟨h109,True.intro⟩ (by decide +kernel)
  have h111 :=
    checkCertificate_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)
  have h112 :=
    checkCertificate_sound z112 s112 [s111] ⟨h111,True.intro⟩ (by decide +kernel)
  have h113 :=
    checkCertificate_sound z113 s113 [s112] ⟨h112,True.intro⟩ (by decide +kernel)
  have h114 :=
    checkCertificate_sound z114 s114 [s113] ⟨h113,True.intro⟩ (by decide +kernel)
  have h115 :=
    checkCertificate_sound z115 s115 [s114] ⟨h114,True.intro⟩ (by decide +kernel)
  have h116 :=
    checkCertificate_sound z116 s116 [s115] ⟨h115,True.intro⟩ (by decide +kernel)
  have h117 :=
    checkCertificate_sound z117 s117 [s116] ⟨h116,True.intro⟩ (by decide +kernel)
  have h118 :=
    checkCertificate_sound z118 s118 [s117] ⟨h117,True.intro⟩ (by decide +kernel)
  have h119 :=
    checkCertificate_sound z119 s119 [] True.intro (by decide +kernel)
  have h120 :=
    checkCertificate_sound z120 s120 [] True.intro (by decide +kernel)
  have h121 :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 :=
    checkCertificate_sound z123 s123 [s122] ⟨h122,True.intro⟩ (by decide +kernel)
  have h124 :=
    checkCertificate_sound z124 s124 [s123] ⟨h123,True.intro⟩ (by decide +kernel)
  have h125 :=
    checkCertificate_sound z125 s125 [s124] ⟨h124,True.intro⟩ (by decide +kernel)
  have h126 :=
    checkCertificate_sound z126 s126 [s125] ⟨h125,True.intro⟩ (by decide +kernel)
  have h127 :=
    checkCertificate_sound z127 s127 [s126] ⟨h126,True.intro⟩ (by decide +kernel)
  have h128 :=
    checkCertificate_sound z128 s128 [s127] ⟨h127,True.intro⟩ (by decide +kernel)
  have h129 :=
    checkCertificate_sound z129 s129 [s128] ⟨h128,True.intro⟩ (by decide +kernel)
  have h130 :=
    checkCertificate_sound z130 s130 [s129] ⟨h129,True.intro⟩ (by decide +kernel)
  have h131 :=
    checkCertificate_sound z131 s131 [s130] ⟨h130,True.intro⟩ (by decide +kernel)
  have h132 :=
    checkCertificate_sound z132 s132 [s131] ⟨h131,True.intro⟩ (by decide +kernel)
  have h133 :=
    checkCertificate_sound z133 s133 [s132] ⟨h132,True.intro⟩ (by decide +kernel)
  have h134 :=
    checkCertificate_sound z134 s134 [s133] ⟨h133,True.intro⟩ (by decide +kernel)
  have h135 :=
    checkCertificate_sound z135 s135 [s134] ⟨h134,True.intro⟩ (by decide +kernel)
  have h136 :=
    checkCertificate_sound z136 s136 [s135] ⟨h135,True.intro⟩ (by decide +kernel)
  have h137 :=
    checkCertificate_sound z137 s137 [s136] ⟨h136,True.intro⟩ (by decide +kernel)
  have h138 :=
    checkCertificate_sound z138 s138 [s137] ⟨h137,True.intro⟩ (by decide +kernel)
  have h139 :=
    checkCertificate_sound z139 s139 [s138] ⟨h138,True.intro⟩ (by decide +kernel)
  have h140 :=
    checkCertificate_sound z140 s140 [] True.intro (by decide +kernel)
  have h141 :=
    checkCertificate_sound z141 s141 [s140] ⟨h140,True.intro⟩ (by decide +kernel)
  have h142 :=
    checkCertificate_sound z142 s142 [s141] ⟨h141,True.intro⟩ (by decide +kernel)
  have h143 :=
    checkCertificate_sound z143 s143 [s142] ⟨h142,True.intro⟩ (by decide +kernel)
  have h144 :=
    checkCertificate_sound z144 s144 [s143] ⟨h143,True.intro⟩ (by decide +kernel)
  have h145 :=
    checkCertificate_sound z145 s145 [s144] ⟨h144,True.intro⟩ (by decide +kernel)
  have h146 :=
    checkCertificate_sound z146 s146 [s145] ⟨h145,True.intro⟩ (by decide +kernel)
  have h147 :=
    checkCertificate_sound z147 s147 [s146] ⟨h146,True.intro⟩ (by decide +kernel)
  have h148 :=
    checkCertificate_sound z148 s148 [s147] ⟨h147,True.intro⟩ (by decide +kernel)
  have h149 :=
    checkCertificate_sound z149 s149 [s148] ⟨h148,True.intro⟩ (by decide +kernel)
  have h150 :=
    checkCertificate_sound z150 s150 [s149] ⟨h149,True.intro⟩ (by decide +kernel)
  have h151 :=
    checkCertificate_sound z151 s151 [s150] ⟨h150,True.intro⟩ (by decide +kernel)
  have h152 :=
    checkCertificate_sound z152 s152 [s151] ⟨h151,True.intro⟩ (by decide +kernel)
  have h153 :=
    checkCertificate_sound z153 s153 [s152] ⟨h152,True.intro⟩ (by decide +kernel)
  have h154 :=
    checkCertificate_sound z154 s154 [s153] ⟨h153,True.intro⟩ (by decide +kernel)
  have h155 :=
    checkCertificate_sound z155 s155 [s154] ⟨h154,True.intro⟩ (by decide +kernel)
  have h156 :=
    checkCertificate_sound z156 s156 [s155] ⟨h155,True.intro⟩ (by decide +kernel)
  have h157 :=
    checkCertificate_sound z157 s157 [s156] ⟨h156,True.intro⟩ (by decide +kernel)
  have h158 :=
    checkCertificate_sound z158 s158 [s157] ⟨h157,True.intro⟩ (by decide +kernel)
  have h159 :=
    checkCertificate_sound z159 s159 [] True.intro (by decide +kernel)
  have h160 :=
    checkCertificate_sound z160 s160 [s159] ⟨h159,True.intro⟩ (by decide +kernel)
  have h161 :=
    checkCertificate_sound z161 s161 [s160] ⟨h160,True.intro⟩ (by decide +kernel)
  have h162 :=
    checkCertificate_sound z162 s162 [s161] ⟨h161,True.intro⟩ (by decide +kernel)
  have h163 :=
    checkCertificate_sound z163 s163 [s162] ⟨h162,True.intro⟩ (by decide +kernel)
  have h164 :=
    checkCertificate_sound z164 s164 [s163] ⟨h163,True.intro⟩ (by decide +kernel)
  have h165 :=
    checkCertificate_sound z165 s165 [s164] ⟨h164,True.intro⟩ (by decide +kernel)
  have h166 :=
    checkCertificate_sound z166 s166 [s165] ⟨h165,True.intro⟩ (by decide +kernel)
  have h167 :=
    checkCertificate_sound z167 s167 [s166] ⟨h166,True.intro⟩ (by decide +kernel)
  have h168 :=
    checkCertificate_sound z168 s168 [s167] ⟨h167,True.intro⟩ (by decide +kernel)
  have h169 :=
    checkCertificate_sound z169 s169 [s168] ⟨h168,True.intro⟩ (by decide +kernel)
  have h170 :=
    checkCertificate_sound z170 s170 [s169] ⟨h169,True.intro⟩ (by decide +kernel)
  have h171 :=
    checkCertificate_sound z171 s171 [s170] ⟨h170,True.intro⟩ (by decide +kernel)
  have h172 :=
    checkCertificate_sound z172 s172 [s171] ⟨h171,True.intro⟩ (by decide +kernel)
  have h173 :=
    checkCertificate_sound z173 s173 [s172] ⟨h172,True.intro⟩ (by decide +kernel)
  have h174 :=
    checkCertificate_sound z174 s174 [s173] ⟨h173,True.intro⟩ (by decide +kernel)
  have h175 :=
    checkCertificate_sound z175 s175 [s174] ⟨h174,True.intro⟩ (by decide +kernel)
  have h176 :=
    checkCertificate_sound z176 s176 [s175] ⟨h175,True.intro⟩ (by decide +kernel)
  have h177 :=
    checkCertificate_sound z177 s177 [s176] ⟨h176,True.intro⟩ (by decide +kernel)
  have h178 :=
    checkCertificate_sound z178 s178 [s177] ⟨h177,True.intro⟩ (by decide +kernel)
  have h179 :=
    checkCertificate_sound z179 s179 [] True.intro (by decide +kernel)
  have h180 :=
    checkCertificate_sound z180 s180 [] True.intro (by decide +kernel)
  have h181 :=
    checkCertificate_sound z181 s181 [] True.intro (by decide +kernel)
  have h182 :=
    checkCertificate_sound z182 s182 [s181] ⟨h181,True.intro⟩ (by decide +kernel)
  have h183 :=
    checkCertificate_sound z183 s183 [s182] ⟨h182,True.intro⟩ (by decide +kernel)
  have h184 :=
    checkCertificate_sound z184 s184 [s183] ⟨h183,True.intro⟩ (by decide +kernel)
  have h185 :=
    checkCertificate_sound z185 s185 [s184] ⟨h184,True.intro⟩ (by decide +kernel)
  have h186 :=
    checkCertificate_sound z186 s186 [s185] ⟨h185,True.intro⟩ (by decide +kernel)
  have h187 :=
    checkCertificate_sound z187 s187 [s186] ⟨h186,True.intro⟩ (by decide +kernel)
  have h188 :=
    checkCertificate_sound z188 s188 [s187] ⟨h187,True.intro⟩ (by decide +kernel)
  have h189 :=
    checkCertificate_sound z189 s189 [s188] ⟨h188,True.intro⟩ (by decide +kernel)
  have h190 :=
    checkCertificate_sound z190 s190 [s189] ⟨h189,True.intro⟩ (by decide +kernel)
  have h191 :=
    checkCertificate_sound z191 s191 [s190] ⟨h190,True.intro⟩ (by decide +kernel)
  have h192 :=
    checkCertificate_sound z192 s192 [s191] ⟨h191,True.intro⟩ (by decide +kernel)
  have h193 :=
    checkCertificate_sound z193 s193 [s192] ⟨h192,True.intro⟩ (by decide +kernel)
  have h194 :=
    checkCertificate_sound z194 s194 [s193] ⟨h193,True.intro⟩ (by decide +kernel)
  have h195 :=
    checkCertificate_sound z195 s195 [s194] ⟨h194,True.intro⟩ (by decide +kernel)
  have h196 :=
    checkCertificate_sound z196 s196 [s195] ⟨h195,True.intro⟩ (by decide +kernel)
  have h197 :=
    checkCertificate_sound z197 s197 [s196] ⟨h196,True.intro⟩ (by decide +kernel)
  have h198 :=
    checkCertificate_sound z198 s198 [s197] ⟨h197,True.intro⟩ (by decide +kernel)
  have h199 :=
    checkCertificate_sound z199 s199 [s198] ⟨h198,True.intro⟩ (by decide +kernel)
  have h200 :=
    checkCertificate_sound z200 s200 [s199] ⟨h199,True.intro⟩ (by decide +kernel)
  have h201 :=
    checkCertificate_sound z201 s201 [s200] ⟨h200,True.intro⟩ (by decide +kernel)
  have h202 :=
    checkCertificate_sound z202 s202 [s201] ⟨h201,True.intro⟩ (by decide +kernel)
  have h203 :=
    checkCertificate_sound z203 s203 [] True.intro (by decide +kernel)
  have h204 :=
    checkCertificate_sound z204 s204 [] True.intro (by decide +kernel)
  have h205 :=
    checkCertificate_sound z205 s205 [s204] ⟨h204,True.intro⟩ (by decide +kernel)
  have h206 :=
    checkCertificate_sound z206 s206 [s205] ⟨h205,True.intro⟩ (by decide +kernel)
  have h207 :=
    checkCertificate_sound z207 s207 [s206] ⟨h206,True.intro⟩ (by decide +kernel)
  have h208 :=
    checkCertificate_sound z208 s208 [s207] ⟨h207,True.intro⟩ (by decide +kernel)
  have h209 :=
    checkCertificate_sound z209 s209 [s208] ⟨h208,True.intro⟩ (by decide +kernel)
  have h210 :=
    checkCertificate_sound z210 s210 [s209] ⟨h209,True.intro⟩ (by decide +kernel)
  have h211 :=
    checkCertificate_sound z211 s211 [s210] ⟨h210,True.intro⟩ (by decide +kernel)
  have h212 :=
    checkCertificate_sound z212 s212 [s211] ⟨h211,True.intro⟩ (by decide +kernel)
  have h213 :=
    checkCertificate_sound z213 s213 [s212] ⟨h212,True.intro⟩ (by decide +kernel)
  have h214 :=
    checkCertificate_sound z214 s214 [s213] ⟨h213,True.intro⟩ (by decide +kernel)
  have h215 :=
    checkCertificate_sound z215 s215 [s214] ⟨h214,True.intro⟩ (by decide +kernel)
  have h216 :=
    checkCertificate_sound z216 s216 [s215] ⟨h215,True.intro⟩ (by decide +kernel)
  have h217 :=
    checkCertificate_sound z217 s217 [s216] ⟨h216,True.intro⟩ (by decide +kernel)
  have h218 :=
    checkCertificate_sound z218 s218 [s217] ⟨h217,True.intro⟩ (by decide +kernel)
  have h219 :=
    checkCertificate_sound z219 s219 [s218] ⟨h218,True.intro⟩ (by decide +kernel)
  have h220 :=
    checkCertificate_sound z220 s220 [s219] ⟨h219,True.intro⟩ (by decide +kernel)
  have h221 :=
    checkCertificate_sound z221 s221 [s220] ⟨h220,True.intro⟩ (by decide +kernel)
  have h222 :=
    checkCertificate_sound z222 s222 [s221] ⟨h221,True.intro⟩ (by decide +kernel)
  have h223 :=
    checkCertificate_sound z223 s223 [s222] ⟨h222,True.intro⟩ (by decide +kernel)
  have h224 :=
    checkCertificate_sound z224 s224 [s223] ⟨h223,True.intro⟩ (by decide +kernel)
  have h225 :=
    checkCertificate_sound z225 s225 [s224] ⟨h224,True.intro⟩ (by decide +kernel)
  have h226 :=
    checkCertificate_sound z226 s226 [s225] ⟨h225,True.intro⟩ (by decide +kernel)
  have h227 :=
    checkCertificate_sound z227 s227 [s226] ⟨h226,True.intro⟩ (by decide +kernel)
  have h228 :=
    checkCertificate_sound z228 s228 [] True.intro (by decide +kernel)
  have h229 :=
    checkCertificate_sound z229 s229 [] True.intro (by decide +kernel)
  have h230 :=
    checkCertificate_sound z230 s230 [] True.intro (by decide +kernel)
  have h231 :=
    checkCertificate_sound z231 s231 [] True.intro (by decide +kernel)
  have h232 :=
    checkCertificate_sound z232 s232 [s231] ⟨h231,True.intro⟩ (by decide +kernel)
  have h233 :=
    checkCertificate_sound z233 s233 [s232] ⟨h232,True.intro⟩ (by decide +kernel)
  have h234 :=
    checkCertificate_sound z234 s234 [s233] ⟨h233,True.intro⟩ (by decide +kernel)
  have h235 :=
    checkCertificate_sound z235 s235 [s234] ⟨h234,True.intro⟩ (by decide +kernel)
  have h236 :=
    checkCertificate_sound z236 s236 [s235] ⟨h235,True.intro⟩ (by decide +kernel)
  have h237 :=
    checkCertificate_sound z237 s237 [s236] ⟨h236,True.intro⟩ (by decide +kernel)
  have h238 :=
    checkCertificate_sound z238 s238 [s237] ⟨h237,True.intro⟩ (by decide +kernel)
  have h239 :=
    checkCertificate_sound z239 s239 [s238] ⟨h238,True.intro⟩ (by decide +kernel)
  have h240 :=
    checkCertificate_sound z240 s240 [s239] ⟨h239,True.intro⟩ (by decide +kernel)
  have h241 :=
    checkCertificate_sound z241 s241 [s240] ⟨h240,True.intro⟩ (by decide +kernel)
  have h242 :=
    checkCertificate_sound z242 s242 [s241] ⟨h241,True.intro⟩ (by decide +kernel)
  have h243 :=
    checkCertificate_sound z243 s243 [s242] ⟨h242,True.intro⟩ (by decide +kernel)
  have h244 :=
    checkCertificate_sound z244 s244 [s243] ⟨h243,True.intro⟩ (by decide +kernel)
  have h245 :=
    checkCertificate_sound z245 s245 [s244] ⟨h244,True.intro⟩ (by decide +kernel)
  have h246 :=
    checkCertificate_sound z246 s246 [s245] ⟨h245,True.intro⟩ (by decide +kernel)
  have h247 :=
    checkCertificate_sound z247 s247 [s246] ⟨h246,True.intro⟩ (by decide +kernel)
  have h248 :=
    checkCertificate_sound z248 s248 [s247] ⟨h247,True.intro⟩ (by decide +kernel)
  have h249 :=
    checkCertificate_sound z249 s249 [s248] ⟨h248,True.intro⟩ (by decide +kernel)
  have h250 :=
    checkCertificate_sound z250 s250 [s249] ⟨h249,True.intro⟩ (by decide +kernel)
  have h251 :=
    checkCertificate_sound z251 s251 [s250] ⟨h250,True.intro⟩ (by decide +kernel)
  have h252 :=
    checkCertificate_sound z252 s252 [s251] ⟨h251,True.intro⟩ (by decide +kernel)
  have h253 :=
    checkCertificate_sound z253 s253 [s252] ⟨h252,True.intro⟩ (by decide +kernel)
  have h254 :=
    checkCertificate_sound z254 s254 [s253] ⟨h253,True.intro⟩ (by decide +kernel)
  have h255 :=
    checkCertificate_sound z255 s255 [s254] ⟨h254,True.intro⟩ (by decide +kernel)
  have h256 :=
    checkCertificate_sound z256 s256 [] True.intro (by decide +kernel)
  have h257 :=
    checkCertificate_sound z257 s257 [s256] ⟨h256,True.intro⟩ (by decide +kernel)
  have h258 :=
    checkCertificate_sound z258 s258 [s257] ⟨h257,True.intro⟩ (by decide +kernel)
  have h259 :=
    checkCertificate_sound z259 s259 [s258] ⟨h258,True.intro⟩ (by decide +kernel)
  have h260 :=
    checkCertificate_sound z260 s260 [s259] ⟨h259,True.intro⟩ (by decide +kernel)
  have h261 :=
    checkCertificate_sound z261 s261 [s260] ⟨h260,True.intro⟩ (by decide +kernel)
  have h262 :=
    checkCertificate_sound z262 s262 [s261] ⟨h261,True.intro⟩ (by decide +kernel)
  have h263 :=
    checkCertificate_sound z263 s263 [s262] ⟨h262,True.intro⟩ (by decide +kernel)
  have h264 :=
    checkCertificate_sound z264 s264 [s263] ⟨h263,True.intro⟩ (by decide +kernel)
  have h265 :=
    checkCertificate_sound z265 s265 [s264] ⟨h264,True.intro⟩ (by decide +kernel)
  have h266 :=
    checkCertificate_sound z266 s266 [s265] ⟨h265,True.intro⟩ (by decide +kernel)
  have h267 :=
    checkCertificate_sound z267 s267 [s266] ⟨h266,True.intro⟩ (by decide +kernel)
  have h268 :=
    checkCertificate_sound z268 s268 [s267] ⟨h267,True.intro⟩ (by decide +kernel)
  have h269 :=
    checkCertificate_sound z269 s269 [s268] ⟨h268,True.intro⟩ (by decide +kernel)
  have h270 :=
    checkCertificate_sound z270 s270 [s269] ⟨h269,True.intro⟩ (by decide +kernel)
  have h271 :=
    checkCertificate_sound z271 s271 [s270] ⟨h270,True.intro⟩ (by decide +kernel)
  have h272 :=
    checkCertificate_sound z272 s272 [s271] ⟨h271,True.intro⟩ (by decide +kernel)
  have h273 :=
    checkCertificate_sound z273 s273 [s272] ⟨h272,True.intro⟩ (by decide +kernel)
  have h274 :=
    checkCertificate_sound z274 s274 [s273] ⟨h273,True.intro⟩ (by decide +kernel)
  have h275 :=
    checkCertificate_sound z275 s275 [s274] ⟨h274,True.intro⟩ (by decide +kernel)
  have h276 :=
    checkCertificate_sound z276 s276 [s275] ⟨h275,True.intro⟩ (by decide +kernel)
  have h277 :=
    checkCertificate_sound z277 s277 [s276] ⟨h276,True.intro⟩ (by decide +kernel)
  have h278 :=
    checkCertificate_sound z278 s278 [s277] ⟨h277,True.intro⟩ (by decide +kernel)
  have h279 :=
    checkCertificate_sound z279 s279 [s278] ⟨h278,True.intro⟩ (by decide +kernel)
  have h280 :=
    checkCertificate_sound z280 s280 [s279] ⟨h279,True.intro⟩ (by decide +kernel)
  have h281 :=
    checkCertificate_sound z281 s281 [s280] ⟨h280,True.intro⟩ (by decide +kernel)
  have h282 :=
    checkCertificate_sound z282 s282 [] True.intro (by decide +kernel)
  have h283 :=
    checkCertificate_sound z283 s283 [] True.intro (by decide +kernel)
  have h284 :=
    checkCertificate_sound z284 s284 [] True.intro (by decide +kernel)
  have h285 :=
    checkCertificate_sound z285 s285 [s284] ⟨h284,True.intro⟩ (by decide +kernel)
  have h286 :=
    checkCertificate_sound z286 s286 [s285] ⟨h285,True.intro⟩ (by decide +kernel)
  have h287 :=
    checkCertificate_sound z287 s287 [s286] ⟨h286,True.intro⟩ (by decide +kernel)
  have h288 :=
    checkCertificate_sound z288 s288 [s287] ⟨h287,True.intro⟩ (by decide +kernel)
  have h289 :=
    checkCertificate_sound z289 s289 [s288] ⟨h288,True.intro⟩ (by decide +kernel)
  have h290 :=
    checkCertificate_sound z290 s290 [s289] ⟨h289,True.intro⟩ (by decide +kernel)
  have h291 :=
    checkCertificate_sound z291 s291 [s290] ⟨h290,True.intro⟩ (by decide +kernel)
  have h292 :=
    checkCertificate_sound z292 s292 [s291] ⟨h291,True.intro⟩ (by decide +kernel)
  have h293 :=
    checkCertificate_sound z293 s293 [s292] ⟨h292,True.intro⟩ (by decide +kernel)
  have h294 :=
    checkCertificate_sound z294 s294 [s293] ⟨h293,True.intro⟩ (by decide +kernel)
  have h295 :=
    checkCertificate_sound z295 s295 [s294] ⟨h294,True.intro⟩ (by decide +kernel)
  have h296 :=
    checkCertificate_sound z296 s296 [s295] ⟨h295,True.intro⟩ (by decide +kernel)
  have h297 :=
    checkCertificate_sound z297 s297 [s296] ⟨h296,True.intro⟩ (by decide +kernel)
  have h298 :=
    checkCertificate_sound z298 s298 [s297] ⟨h297,True.intro⟩ (by decide +kernel)
  have h299 :=
    checkCertificate_sound z299 s299 [s298] ⟨h298,True.intro⟩ (by decide +kernel)
  have h300 :=
    checkCertificate_sound z300 s300 [s299] ⟨h299,True.intro⟩ (by decide +kernel)
  have h301 :=
    checkCertificate_sound z301 s301 [s300] ⟨h300,True.intro⟩ (by decide +kernel)
  have h302 :=
    checkCertificate_sound z302 s302 [s301] ⟨h301,True.intro⟩ (by decide +kernel)
  have h303 :=
    checkCertificate_sound z303 s303 [s302] ⟨h302,True.intro⟩ (by decide +kernel)
  have h304 :=
    checkCertificate_sound z304 s304 [s303] ⟨h303,True.intro⟩ (by decide +kernel)
  have h305 :=
    checkCertificate_sound z305 s305 [s304] ⟨h304,True.intro⟩ (by decide +kernel)
  have h306 :=
    checkCertificate_sound z306 s306 [s305] ⟨h305,True.intro⟩ (by decide +kernel)
  have h307 :=
    checkCertificate_sound z307 s307 [s306] ⟨h306,True.intro⟩ (by decide +kernel)
  have h308 :=
    checkCertificate_sound z308 s308 [s307] ⟨h307,True.intro⟩ (by decide +kernel)
  have h309 :=
    checkCertificate_sound z309 s309 [s308] ⟨h308,True.intro⟩ (by decide +kernel)
  have h310 :=
    checkCertificate_sound z310 s310 [] True.intro (by decide +kernel)
  have h311 :=
    checkCertificate_sound z311 s311 [] True.intro (by decide +kernel)
  have h312 :=
    checkCertificate_sound z312 s312 [] True.intro (by decide +kernel)
  have h313 :=
    checkCertificate_sound z313 s313 [] True.intro (by decide +kernel)
  have h314 :=
    checkCertificate_sound z314 s314 [] True.intro (by decide +kernel)
  have h315 :=
    checkCertificate_sound z315 s315 [] True.intro (by decide +kernel)
  have h316 :=
    checkCertificate_sound z316 s316 [] True.intro (by decide +kernel)
  have h317 :=
    checkCertificate_sound z317 s317 [] True.intro (by decide +kernel)
  have h318 :=
    checkCertificate_sound z318 s318 [] True.intro (by decide +kernel)
  have h319 :=
    checkCertificate_sound z319 s319 [] True.intro (by decide +kernel)
  have h320 :=
    checkCertificate_sound z320 s320 [] True.intro (by decide +kernel)
  have h321 :=
    checkCertificate_sound z321 s321 [] True.intro (by decide +kernel)
  have h322 :=
    checkCertificate_sound z322 s322 [] True.intro (by decide +kernel)
  have h323 :=
    checkCertificate_sound z323 s323 [s322] ⟨h322,True.intro⟩ (by decide +kernel)
  have h324 :=
    checkCertificate_sound z324 s324 [s323] ⟨h323,True.intro⟩ (by decide +kernel)
  have h325 :=
    checkCertificate_sound z325 s325 [s324] ⟨h324,True.intro⟩ (by decide +kernel)
  have h326 :=
    checkCertificate_sound z326 s326 [s325] ⟨h325,True.intro⟩ (by decide +kernel)
  have h327 :=
    checkCertificate_sound z327 s327 [s326] ⟨h326,True.intro⟩ (by decide +kernel)
  have h328 :=
    checkCertificate_sound z328 s328 [s327] ⟨h327,True.intro⟩ (by decide +kernel)
  have h329 :=
    checkCertificate_sound z329 s329 [s328] ⟨h328,True.intro⟩ (by decide +kernel)
  have h330 :=
    checkCertificate_sound z330 s330 [s329] ⟨h329,True.intro⟩ (by decide +kernel)
  have h331 :=
    checkCertificate_sound z331 s331 [s330] ⟨h330,True.intro⟩ (by decide +kernel)
  have h332 :=
    checkCertificate_sound z332 s332 [s331] ⟨h331,True.intro⟩ (by decide +kernel)
  have h333 :=
    checkCertificate_sound z333 s333 [s332] ⟨h332,True.intro⟩ (by decide +kernel)
  have h334 :=
    checkCertificate_sound z334 s334 [s333,s321,s320,s319,s318,s317,s316,s315,s314] ⟨h333,⟨h321,⟨h320,⟨h319,⟨h318,⟨h317,⟨h316,⟨h315,⟨h314,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h335 :=
    checkCertificate_sound z335 s335 [s334] ⟨h334,True.intro⟩ (by decide +kernel)
  have h336 :=
    checkCertificate_sound z336 s336 [s335] ⟨h335,True.intro⟩ (by decide +kernel)
  have h337 :=
    checkCertificate_sound z337 s337 [s336] ⟨h336,True.intro⟩ (by decide +kernel)
  have h338 :=
    checkCertificate_sound z338 s338 [s337] ⟨h337,True.intro⟩ (by decide +kernel)
  have h339 :=
    checkCertificate_sound z339 s339 [s338] ⟨h338,True.intro⟩ (by decide +kernel)
  have h340 :=
    checkCertificate_sound z340 s340 [s339] ⟨h339,True.intro⟩ (by decide +kernel)
  have h341 :=
    checkCertificate_sound z341 s341 [s340] ⟨h340,True.intro⟩ (by decide +kernel)
  have h342 :=
    checkCertificate_sound z342 s342 [s341] ⟨h341,True.intro⟩ (by decide +kernel)
  have h343 :=
    checkCertificate_sound z343 s343 [s342] ⟨h342,True.intro⟩ (by decide +kernel)
  have h344 :=
    checkCertificate_sound z344 s344 [s343] ⟨h343,True.intro⟩ (by decide +kernel)
  have h345 :=
    checkCertificate_sound z345 s345 [] True.intro (by decide +kernel)
  have h346 :=
    checkCertificate_sound z346 s346 [] True.intro (by decide +kernel)
  have h347 :=
    checkCertificate_sound z347 s347 [] True.intro (by decide +kernel)
  have h348 :=
    checkCertificate_sound z348 s348 [] True.intro (by decide +kernel)
  have h349 :=
    checkCertificate_sound z349 s349 [] True.intro (by decide +kernel)
  have h350 :=
    checkCertificate_sound z350 s350 [] True.intro (by decide +kernel)
  have h351 :=
    checkCertificate_sound z351 s351 [] True.intro (by decide +kernel)
  have h352 :=
    checkCertificate_sound z352 s352 [] True.intro (by decide +kernel)
  have h353 :=
    checkCertificate_sound z353 s353 [] True.intro (by decide +kernel)
  have h354 :=
    checkCertificate_sound z354 s354 [] True.intro (by decide +kernel)
  have h355 :=
    checkCertificate_sound z355 s355 [] True.intro (by decide +kernel)
  have h356 :=
    checkCertificate_sound z356 s356 [] True.intro (by decide +kernel)
  have h357 :=
    checkCertificate_sound z357 s357 [] True.intro (by decide +kernel)
  have h358 :=
    checkCertificate_sound z358 s358 [] True.intro (by decide +kernel)
  have h359 :=
    checkCertificate_sound z359 s359 [s358] ⟨h358,True.intro⟩ (by decide +kernel)
  have h360 :=
    checkCertificate_sound z360 s360 [s359] ⟨h359,True.intro⟩ (by decide +kernel)
  have h361 :=
    checkCertificate_sound z361 s361 [s360] ⟨h360,True.intro⟩ (by decide +kernel)
  have h362 :=
    checkCertificate_sound z362 s362 [s361] ⟨h361,True.intro⟩ (by decide +kernel)
  have h363 :=
    checkCertificate_sound z363 s363 [s362] ⟨h362,True.intro⟩ (by decide +kernel)
  have h364 :=
    checkCertificate_sound z364 s364 [s363] ⟨h363,True.intro⟩ (by decide +kernel)
  have h365 :=
    checkCertificate_sound z365 s365 [s364] ⟨h364,True.intro⟩ (by decide +kernel)
  have h366 :=
    checkCertificate_sound z366 s366 [s365] ⟨h365,True.intro⟩ (by decide +kernel)
  have h367 :=
    checkCertificate_sound z367 s367 [s366] ⟨h366,True.intro⟩ (by decide +kernel)
  have h368 :=
    checkCertificate_sound z368 s368 [s367] ⟨h367,True.intro⟩ (by decide +kernel)
  have h369 :=
    checkCertificate_sound z369 s369 [s368,s357,s356,s355,s354,s353,s352,s351,s350,s349,s348,s347] ⟨h368,⟨h357,⟨h356,⟨h355,⟨h354,⟨h353,⟨h352,⟨h351,⟨h350,⟨h349,⟨h348,⟨h347,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h370 :=
    checkCertificate_sound z370 s370 [s369] ⟨h369,True.intro⟩ (by decide +kernel)
  have h371 :=
    checkCertificate_sound z371 s371 [s370] ⟨h370,True.intro⟩ (by decide +kernel)
  have h372 :=
    checkCertificate_sound z372 s372 [s371] ⟨h371,True.intro⟩ (by decide +kernel)
  have h373 :=
    checkCertificate_sound z373 s373 [s372] ⟨h372,True.intro⟩ (by decide +kernel)
  have h374 :=
    checkCertificate_sound z374 s374 [s373] ⟨h373,True.intro⟩ (by decide +kernel)
  have h375 :=
    checkCertificate_sound z375 s375 [s374] ⟨h374,True.intro⟩ (by decide +kernel)
  have h376 :=
    checkCertificate_sound z376 s376 [s375] ⟨h375,True.intro⟩ (by decide +kernel)
  have h377 :=
    checkCertificate_sound z377 s377 [s376] ⟨h376,True.intro⟩ (by decide +kernel)
  have h378 :=
    checkCertificate_sound z378 s378 [] True.intro (by decide +kernel)
  have h379 :=
    checkCertificate_sound z379 s379 [] True.intro (by decide +kernel)
  have h380 :=
    checkCertificate_sound z380 s380 [] True.intro (by decide +kernel)
  have h381 :=
    checkCertificate_sound z381 s381 [] True.intro (by decide +kernel)
  have h382 :=
    checkCertificate_sound z382 s382 [] True.intro (by decide +kernel)
  have h383 :=
    checkCertificate_sound z383 s383 [] True.intro (by decide +kernel)
  have h384 :=
    checkCertificate_sound z384 s384 [] True.intro (by decide +kernel)
  have h385 :=
    checkCertificate_sound z385 s385 [] True.intro (by decide +kernel)
  have h386 :=
    checkCertificate_sound z386 s386 [] True.intro (by decide +kernel)
  have h387 :=
    checkCertificate_sound z387 s387 [] True.intro (by decide +kernel)
  have h388 :=
    checkCertificate_sound z388 s388 [] True.intro (by decide +kernel)
  have h389 :=
    checkCertificate_sound z389 s389 [] True.intro (by decide +kernel)
  have h390 :=
    checkCertificate_sound z390 s390 [s389] ⟨h389,True.intro⟩ (by decide +kernel)
  have h391 :=
    checkCertificate_sound z391 s391 [s390] ⟨h390,True.intro⟩ (by decide +kernel)
  have h392 :=
    checkCertificate_sound z392 s392 [s391] ⟨h391,True.intro⟩ (by decide +kernel)
  have h393 :=
    checkCertificate_sound z393 s393 [s392] ⟨h392,True.intro⟩ (by decide +kernel)
  have h394 :=
    checkCertificate_sound z394 s394 [s393] ⟨h393,True.intro⟩ (by decide +kernel)
  have h395 :=
    checkCertificate_sound z395 s395 [s394] ⟨h394,True.intro⟩ (by decide +kernel)
  have h396 :=
    checkCertificate_sound z396 s396 [s395] ⟨h395,True.intro⟩ (by decide +kernel)
  have h397 :=
    checkCertificate_sound z397 s397 [s396] ⟨h396,True.intro⟩ (by decide +kernel)
  have h398 :=
    checkCertificate_sound z398 s398 [s397] ⟨h397,True.intro⟩ (by decide +kernel)
  have h399 :=
    checkCertificate_sound z399 s399 [s398] ⟨h398,True.intro⟩ (by decide +kernel)
  have h400 :=
    checkCertificate_sound z400 s400 [s399,s388,s387,s386,s385,s384,s383,s382,s381,s380,s379,s378] ⟨h399,⟨h388,⟨h387,⟨h386,⟨h385,⟨h384,⟨h383,⟨h382,⟨h381,⟨h380,⟨h379,⟨h378,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h401 :=
    checkCertificate_sound z401 s401 [s400] ⟨h400,True.intro⟩ (by decide +kernel)
  have h402 :=
    checkCertificate_sound z402 s402 [s401] ⟨h401,True.intro⟩ (by decide +kernel)
  have h403 :=
    checkCertificate_sound z403 s403 [s402] ⟨h402,True.intro⟩ (by decide +kernel)
  have h404 :=
    checkCertificate_sound z404 s404 [s403] ⟨h403,True.intro⟩ (by decide +kernel)
  have h405 :=
    checkCertificate_sound z405 s405 [s404] ⟨h404,True.intro⟩ (by decide +kernel)
  have h406 :=
    checkCertificate_sound z406 s406 [s405] ⟨h405,True.intro⟩ (by decide +kernel)
  have h407 :=
    checkCertificate_sound z407 s407 [s406] ⟨h406,True.intro⟩ (by decide +kernel)
  have h408 :=
    checkCertificate_sound z408 s408 [s407] ⟨h407,True.intro⟩ (by decide +kernel)
  have h409 :=
    checkCertificate_sound z409 s409 [] True.intro (by decide +kernel)
  have h410 :=
    checkCertificate_sound z410 s410 [] True.intro (by decide +kernel)
  have h411 :=
    checkCertificate_sound z411 s411 [] True.intro (by decide +kernel)
  have h412 :=
    checkCertificate_sound z412 s412 [] True.intro (by decide +kernel)
  have h413 :=
    checkCertificate_sound z413 s413 [] True.intro (by decide +kernel)
  have h414 :=
    checkCertificate_sound z414 s414 [] True.intro (by decide +kernel)
  have h415 :=
    checkCertificate_sound z415 s415 [] True.intro (by decide +kernel)
  have h416 :=
    checkCertificate_sound z416 s416 [] True.intro (by decide +kernel)
  have h417 :=
    checkCertificate_sound z417 s417 [] True.intro (by decide +kernel)
  have h418 :=
    checkCertificate_sound z418 s418 [] True.intro (by decide +kernel)
  have h419 :=
    checkCertificate_sound z419 s419 [] True.intro (by decide +kernel)
  have h420 :=
    checkCertificate_sound z420 s420 [] True.intro (by decide +kernel)
  have h421 :=
    checkCertificate_sound z421 s421 [] True.intro (by decide +kernel)
  have h422 :=
    checkCertificate_sound z422 s422 [] True.intro (by decide +kernel)
  have h423 :=
    checkCertificate_sound z423 s423 [] True.intro (by decide +kernel)
  have h424 :=
    checkCertificate_sound z424 s424 [] True.intro (by decide +kernel)
  have h425 :=
    checkCertificate_sound z425 s425 [] True.intro (by decide +kernel)
  have h426 :=
    checkCertificate_sound z426 s426 [s425] ⟨h425,True.intro⟩ (by decide +kernel)
  have h427 :=
    checkCertificate_sound z427 s427 [s426] ⟨h426,True.intro⟩ (by decide +kernel)
  have h428 :=
    checkCertificate_sound z428 s428 [s427] ⟨h427,True.intro⟩ (by decide +kernel)
  have h429 :=
    checkCertificate_sound z429 s429 [s428] ⟨h428,True.intro⟩ (by decide +kernel)
  have h430 :=
    checkCertificate_sound z430 s430 [s429] ⟨h429,True.intro⟩ (by decide +kernel)
  have h431 :=
    checkCertificate_sound z431 s431 [s430] ⟨h430,True.intro⟩ (by decide +kernel)
  have h432 :=
    checkCertificate_sound z432 s432 [s431] ⟨h431,True.intro⟩ (by decide +kernel)
  have h433 :=
    checkCertificate_sound z433 s433 [s432] ⟨h432,True.intro⟩ (by decide +kernel)
  have h434 :=
    checkCertificate_sound z434 s434 [s433] ⟨h433,True.intro⟩ (by decide +kernel)
  have h435 :=
    checkCertificate_sound z435 s435 [s434,s424,s423,s422,s421,s420,s419,s418,s417,s416,s415,s414,s413,s412] ⟨h434,⟨h424,⟨h423,⟨h422,⟨h421,⟨h420,⟨h419,⟨h418,⟨h417,⟨h416,⟨h415,⟨h414,⟨h413,⟨h412,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h436 :=
    checkCertificate_sound z436 s436 [s435] ⟨h435,True.intro⟩ (by decide +kernel)
  have h437 :=
    checkCertificate_sound z437 s437 [s436] ⟨h436,True.intro⟩ (by decide +kernel)
  have h438 :=
    checkCertificate_sound z438 s438 [s437] ⟨h437,True.intro⟩ (by decide +kernel)
  have h439 :=
    checkCertificate_sound z439 s439 [s438] ⟨h438,True.intro⟩ (by decide +kernel)
  have h440 :=
    checkCertificate_sound z440 s440 [s439] ⟨h439,True.intro⟩ (by decide +kernel)
  have h441 :=
    checkCertificate_sound z441 s441 [s440] ⟨h440,True.intro⟩ (by decide +kernel)
  have h442 :=
    checkCertificate_sound z442 s442 [s441] ⟨h441,True.intro⟩ (by decide +kernel)
  have h443 :=
    checkCertificate_sound z443 s443 [s442] ⟨h442,True.intro⟩ (by decide +kernel)
  have h444 :=
    checkCertificate_sound z444 s444 [] True.intro (by decide +kernel)
  have h445 :=
    checkCertificate_sound z445 s445 [] True.intro (by decide +kernel)
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h93, h97, h102, h103, h104, h105, h106, h118, h119, h120, h121, h139, h158, h178, h179, h180, h202, h203, h227, h228, h229, h230, h255, h281, h282, h283, h309, h310, h311, h312, h313, h344, h345, h346, h377, h408, h409, h410, h411, h443, h444, h445⟩

private theorem close0 : (State.power 26325 52514 17 1 2).Closed := allRoots.1
private theorem close1 : (State.power 26325 52514 19 1 2).Closed := allRoots.2.1
private theorem close2 : (State.power 26325 52514 23 1 2).Closed := allRoots.2.2.1
private theorem close3 : (State.power 26325 52514 29 1 2).Closed := allRoots.2.2.2.1
private theorem close4 : (State.power 26325 52514 31 1 2).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.power 26325 52514 37 1 2).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.power 26325 52514 41 1 2).Closed := allRoots.2.2.2.2.2.2.1
private theorem close7 : (State.power 26325 52514 43 1 2).Closed := allRoots.2.2.2.2.2.2.2.1
private theorem close8 : (State.power 26325 52514 47 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.1
private theorem close9 : (State.power 26325 52514 53 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.1
private theorem close10 : (State.power 26325 52514 59 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.1
private theorem close11 : (State.power 26325 52514 61 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close12 : (State.power 26325 52514 67 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close13 : (State.power 26325 52514 71 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close14 : (State.power 26325 52514 73 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close15 : (State.power 26325 52514 79 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close16 : (State.power 26325 52514 83 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close17 : (State.power 26325 52514 89 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close18 : (State.power 26325 52514 97 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close19 : (State.power 26325 52514 101 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close20 : (State.power 26325 52514 103 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close21 : (State.power 26325 52514 107 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close22 : (State.power 26325 52514 109 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close23 : (State.power 26325 52514 113 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close24 : (State.power 26325 52514 127 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close25 : (State.power 26325 52514 131 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close26 : (State.power 26325 52514 137 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close27 : (State.power 26325 52514 139 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close28 : (State.power 26325 52514 149 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close29 : (State.power 26325 52514 151 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close30 : (State.power 26325 52514 157 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close31 : (State.power 26325 52514 163 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close32 : (State.power 26325 52514 167 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close33 : (State.power 26325 52514 173 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close34 : (State.power 26325 52514 179 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close35 : (State.power 26325 52514 181 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close36 : (State.power 26325 52514 191 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close37 : (State.power 26325 52514 193 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close38 : (State.power 26325 52514 197 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close39 : (State.power 26325 52514 199 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close40 : (State.power 26325 52514 211 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close41 : (State.power 26325 52514 223 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close42 : (State.power 26325 52514 227 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close43 : (State.power 26325 52514 229 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close44 : (State.power 26325 52514 233 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close45 : (State.power 26325 52514 239 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close46 : (State.power 26325 52514 241 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close47 : (State.power 26325 52514 251 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close48 : (State.power 26325 52514 257 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close49 : (State.power 26325 52514 263 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close50 : (State.power 26325 52514 269 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close51 : (State.power 26325 52514 271 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close52 : (State.power 26325 52514 277 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close53 : (State.power 26325 52514 281 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close54 : (State.power 26325 52514 283 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close55 : (State.power 26325 52514 293 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close56 : (State.power 26325 52514 307 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close57 : (State.power 26325 52514 311 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close58 : (State.power 26325 52514 313 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close59 : (State.power 26325 52514 317 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close60 : (State.power 26325 52514 331 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close61 : (State.power 26325 52514 337 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close62 : (State.power 26325 52514 347 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close63 : (State.power 26325 52514 349 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close64 : (State.power 26325 52514 353 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close65 : (State.power 26325 52514 359 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close66 : (State.power 26325 52514 367 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close67 : (State.power 26325 52514 373 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close68 : (State.power 26325 52514 379 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close69 : (State.power 26325 52514 383 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close70 : (State.power 26325 52514 389 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close71 : (State.power 26325 52514 397 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close72 : (State.power 26325 52514 401 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close73 : (State.power 26325 52514 409 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close74 : (State.power 26325 52514 419 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close75 : (State.power 26325 52514 421 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close76 : (State.power 26325 52514 431 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close77 : (State.power 26325 52514 433 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close78 : (State.power 26325 52514 439 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close79 : (State.power 26325 52514 443 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close80 : (State.power 26325 52514 449 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close81 : (State.power 26325 52514 457 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close82 : (State.power 26325 52514 461 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close83 : (State.power 26325 52514 463 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close84 : (State.power 26325 52514 467 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close85 : (State.power 26325 52514 479 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close86 : (State.power 26325 52514 487 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close87 : (State.power 26325 52514 491 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close88 : (State.power 26325 52514 499 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close89 : (State.power 26325 52514 503 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close90 : (State.power 26325 52514 509 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close91 : (State.power 26325 52514 521 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close92 : (State.power 26325 52514 523 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close93 : (State.power 26325 52514 541 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close94 : (State.power 26325 52514 547 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close95 : (State.power 26325 52514 557 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close96 : (State.power 26325 52514 563 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close97 : (State.power 26325 52514 569 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close98 : (State.power 26325 52514 571 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close99 : (State.power 26325 52514 577 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close100 : (State.power 26325 52514 587 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close101 : (State.power 26325 52514 593 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close102 : (State.power 26325 52514 599 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close103 : (State.power 26325 52514 601 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close104 : (State.power 26325 52514 607 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close105 : (State.power 26325 52514 613 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close106 : (State.power 26325 52514 617 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close107 : (State.power 26325 52514 619 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close108 : (State.power 26325 52514 631 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close109 : (State.power 26325 52514 641 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close110 : (State.power 26325 52514 643 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close111 : (State.power 26325 52514 647 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close112 : (State.power 26325 52514 653 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close113 : (State.power 26325 52514 659 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close114 : (State.power 26325 52514 661 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close115 : (State.power 26325 52514 673 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close116 : (State.power 26325 52514 677 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close117 : (State.power 26325 52514 683 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close118 : (State.power 26325 52514 691 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close119 : (State.power 26325 52514 701 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close120 : (State.power 26325 52514 709 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close121 : (State.power 26325 52514 719 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close122 : (State.power 26325 52514 727 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close123 : (State.power 26325 52514 733 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close124 : (State.power 26325 52514 739 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close125 : (State.power 26325 52514 743 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close126 : (State.power 26325 52514 751 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close127 : (State.power 26325 52514 757 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close128 : (State.power 26325 52514 761 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close129 : (State.power 26325 52514 769 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close130 : (State.power 26325 52514 773 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close131 : (State.power 26325 52514 787 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close132 : (State.power 26325 52514 797 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem close133 : (State.power 26325 52514 809 1 2).Closed := allRoots.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private def smallPrimes : List ℕ := [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allSecondBranches (p : ℕ) (lo : 17 ≤ p) (hi : p < 811) (prime : Nat.Prime p) :
    Power 26325 52514 p 1 2 := by
  have covered : (List.range 811).all (fun t =>
      !(decide (17 ≤ t) && OddWeirdFourCertificateFloors.primeFast t) || smallPrimes.contains t) = true := by decide +kernel
  have found := List.all_eq_true.mp covered p (List.mem_range.mpr hi)
  have listed : p∈smallPrimes := by
    simpa [lo,(OddWeirdFourCertificateFloors.primeFast_true p).mpr prime] using found
  have known : ∀ t∈smallPrimes, Power 26325 52514 t 1 2 := by
    simp only [smallPrimes,List.forall_mem_cons]
    exact ⟨close0, close1, close2, close3, close4, close5, close6, close7, close8, close9, close10, close11,
      close12, close13, close14, close15, close16, close17, close18, close19, close20, close21, close22, close23,
      close24, close25, close26, close27, close28, close29, close30, close31, close32, close33, close34, close35,
      close36, close37, close38, close39, close40, close41, close42, close43, close44, close45, close46, close47,
      close48, close49, close50, close51, close52, close53, close54, close55, close56, close57, close58, close59,
      close60, close61, close62, close63, close64, close65, close66, close67, close68, close69, close70, close71,
      close72, close73, close74, close75, close76, close77, close78, close79, close80, close81, close82, close83,
      close84, close85, close86, close87, close88, close89, close90, close91, close92, close93, close94, close95,
      close96, close97, close98, close99, close100, close101, close102, close103, close104, close105, close106, close107,
      close108, close109, close110, close111, close112, close113, close114, close115, close116, close117, close118, close119,
      close120, close121, close122, close123, close124, close125, close126, close127, close128, close129, close130, close131,
      close132, close133, List.forall_mem_nil _⟩
  exact known p listed

end OddWeirdFourCertificateArithmetic

open OddWeirdFourCertificateArithmetic OddWeirdFourCertificateCoordinates in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro b q j value twoFive evenFive split base prime coprime largest
  dsimp only
  intro bound odd abundant primitive many count deficiency remainder primeEq before after divides positive cases
  have rep : 2 ≤ j+2 := by omega
  obtain ⟨ys,coords,length,fit,_,candidate⟩ := candidateCoordinates value twoFive base prime coprime largest
    rep odd primitive many count deficiency primeEq bound divides positive cases
  have bPos : 0 < b := by omega
  obtain ⟨seven,eleven,exp⟩ := smallPrimesAtFour bPos prime rep primitive value twoFive
  obtain ⟨fiveExp,thirteenExp⟩ := exp split.1
  cases ys with
  | nil => simp at length
  | cons pa rest =>
    rcases pa with ⟨p,a⟩
    obtain ⟨rfl,rfl⟩ := thirteenIsFirst bPos coords (firstAfterFive coords fit seven eleven) split.1 thirteenExp
    have tail : TailFits 15 (rest++[(q,j+2)]) := fit.2.2.2.2.2
    cases rest with
    | nil => simp at length
    | cons sc xs =>
      rcases sc with ⟨s,c⟩
      have small := split.2
      change ∃ r∈b.primeFactors, 13 < r ∧ r < 811 at small
      obtain ⟨r,mem,gt,lt⟩ := small
      have hi := (nextPrime_le coords gt mem).trans_lt lt
      have primeS : Nat.Prime s := tail.2.2.1
      have low : 17 ≤ s := by
        have start : 15 ≤ s := tail.1
        by_contra! h
        interval_cases s <;> exact ((by decide : ¬ Nat.Prime _) primeS)
      have slots : xs.length=2 := by simp at length; omega
      apply allSecondBranches s low hi primeS c tail.2.2.2.2.1 xs slots q (j+2) rep tail.2.2.2.2.2
      have after := candidateAfterThirteen fiveExp candidate
      simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,← Nat.mul_assoc] using after
