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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0x55555555555555555555555555555555,16), (0xc18,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x1830,2), (0x3060,2), (0x1860,2), (0xc60,2), (0x630,2), (0x618,2), (0xc183,2)],
  #[(0x3180,2), (0x6183,2), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0x555555,3), (0xc0c,2), (0xc306,2), (0x18c,2), (0xc060,2), (0x603,2), (0x3186,2), (0x618c,2), (0x3030,2), (0x1863,2), (0xc18c,2), (0x8630,2), (0xaaaaaa,3)],
  #[(0x60c,2), (0xc618,2), (0x183,2), (0xc063,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0xc603,2), (0x60c18,3), (0xc180,2), (0x180,2), (0x3183,2), (0x555555555555555555555555,12), (0x180c,2), (0x61830,3), (0xc181,2), (0xc186,2), (0xc60c,2)],
  #[(0x30c,2), (0x3063,2), (0xaaaaaaaaaaaaaaaaaaaaaaaa,12), (0x60,2), (0xc030,2), (0xc31860,3), (0x6181,2), (0x30c18,3), (0x181,2), (0x6180,2), (0x1860c0,3), (0x618c3,3), (0x600,2), (0x18306,3), (0x1bd5,2), (0xc03,2)],
  #[(0x618c30,3), (0xc3186,3), (0x6300,2), (0xc0c3,2), (0x180c60,3), (0x30c618,3), (0xc1831830,4), (0x63018,3), (0x618303,3), (0xf5555555,4), (0x8630c0,3), (0x5555555555,5), (0xdea,2), (0x1800,2), (0xfeec,2), (0x555555555555,6)],
  #[(0x186,2), (0xc61830,3), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,64), (0x18c306,3), (0xc0c3030,4), (0xaaaaaaaaaaaa,6), (0xc1830,3), (0x18630c,3), (0x3c78,2), (0xaaaaaaaaaa,5), (0x180c18,3), (0x555555555555555555555555555555555555555555555555,24), (0xf555,2), (0x306060,3), (0x79ef,2), (0x18c063,3)],
  #[(0xc318,2), (0xaaaaaaaaaaaaaa,7), (0x3180c0,3), (0x30c6180,4), (0xfdd8,2), (0x30603,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0xf3c7,2), (0xc18630,3), (0xc0c06,3), (0x3de0,2), (0xf79e,2), (0x3018c,3), (0xfbb0,2), (0x1e78,2), (0x300,2)],
  #[(0xcf1e,2), (0x183060,3), (0xfbb3,2), (0x60c60,3), (0x183063,3), (0x3de7,2), (0x60c1860,4), (0x55555555555555,7), (0x183063060,5), (0x618186,3), (0xf1e3,2), (0xc60300,3), (0xc06060,3), (0xc6030,3), (0xfdd9,2), (0xf3de,2)],
  #[(0x7aaa,2), (0x79e3,2), (0xf55555,3), (0x186060,3), (0x6183030,4), (0xc060c18c,4), (0x80c0,2), (0xc318600,4), (0x60c3060,4), (0xc0630c18,4), (0xc1830c18,4), (0x318060,3), (0x3030c0,3), (0x3060c0,3), (0x3060c6,3), (0x18630,3)],
  #[(0x3180c60c,4), (0xc6031830,4), (0x618c300,4), (0x18630180,4), (0x1e3c,2), (0x7bc1,2), (0x18186,3), (0xff76,2), (0xd55555,3), (0xc18186,3), (0xc60180,3), (0xc180c1831830,6), (0xc79e,2), (0xc18183,3), (0x60303,3), (0x3060c18c,4)],
  #[(0xbc1e,2), (0xd555,2), (0x7aaaaaaa,4), (0xf760,2), (0xc1860,3), (0xc60300618c30,6), (0xbd55,2), (0xaaaaaaaaaaaaaaaaaaaa,10), (0x3180c018630c,6), (0xc3180c,3), (0x618c060,4), (0xc0c30,3), (0x618300,3), (0x600c31860,5), (0x18630c0,4), (0xde0f,2)],
  #[(0xe78f,2), (0x3060c306,4), (0x7eec,2), (0x18c0,2), (0x60300,3), (0xeaaa,2), (0xc0c303018c063,7), (0xc180c,3), (0x318630,3), (0xc600,2), (0xc0c1830,4), (0x1863018030c618,7), (0x30c180630,5), (0xf78f,2), (0x7bc,2), (0x303018,3)],
  #[(0x618180,3), (0x18630c18,4), (0x55555555555555555555555555555555555555555555555555555555,28), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab,17), (0xc1818630c0,5), (0x306060c186,5), (0xc031800,4), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab,33), (0x3060618c30,5), (0xf783,2), (0xc78f,2), (0x7bcf,2), (0x60c1860c0c3,6), (0x60c183183,5), (0xf1ef,2), (0x183018c306,5)],
  #[(0xc0630,3), (0xd5555555,4), (0x180c618c,4), (0xc186300,4), (0x6f55,2), (0x555555555555555556,9), (0x37aa,2), (0x183018c,4), (0x183060c60,5), (0x63,2), (0x30618,3), (0x180c603183,5), (0x3060c60c,4), (0x1860c18c,4), (0x6183030c618,6), (0xbd5555,3)],
  #[(0x3030c0c306,5), (0xf555555555555555,8), (0xeecc,2), (0xc180c618303,6), (0x3180c618,4), (0x1860c0c1830c18,7), (0xc618303060c306,7), (0x618030,3), (0xc0c3030c180630,7), (0x6183030c61806,7), (0x6300c,3), (0x1860603180c60c,7), (0x79e,2), (0x7f76,2), (0xc603060c18c,6), (0xc3,2)],
  #[(0xc063018c,4), (0x3d555555,4), (0x3060c3,3), (0x19ea,2), (0xde3c,2), (0xc060c1831830,6), (0x618183,3), (0x18030c6180,5), (0xc06,2), (0xc3186018,4), (0x18630c03,4), (0x1830183063060,7), (0x6181860c031800,7), (0xc6031830c1818630c0,9), (0xbd555555,4), (0x3de3,2)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 19523691225 39028569844 2267 1
private def z0 : Certificate := (decode 4096 (inflate 94 0x21ac087f1a632c904a60f269b81a4030005362f1184ccf67ab064a243098d42a3544c64ac0709634cc195d61800315adfcf22b0c000622fe760302153ab600180008d7680d54ecc329a06854ba190baf80221090030229b8999839f0ac5d8a139d034ce7d139544aa552)).1
private def s1 : State := .scan 19780019775 39539861152 2253 1
private def z1 : Certificate := (decode 4096 (inflate 98 0x23376d9c8a13271846a758d9d46e7200604626f27b7b1a673930741810f065221923cb0022e18b45be910e003022f2d404d2594200496615003488011500512780386425810ae000e380060002532098fbc01250c4580127034ce351001dbe4f2194c5ad93c976e8063d8344aa552)).1
private def s2 : State := .scan 20805333975 41585026384 1789 1
private def z2 : Certificate := (decode 4096 (inflate 95 0x4fe5060304f2d17b87803670c0067419f68b4f22ec0dc0621a0384c96df4d9d30019c00c30c072018430011d9d4265f0ab8832141884b026603cb4318128a146e6918c1da3330a8850e6630865825030ce8326660c6c5c3137887672defb7c9f59d0b7e3f48f58344aa552)).1
private def s3 : State := .scan 42721425 85215218 937 2
private def z3 : Certificate := (decode 4096 (inflate 104 0x934dc610a85e46bf3c18544c0609380c3114930630124566364d09064c62ddb00472ad8d8b01a3006a4d6e233c9a4740d0ac8002358d878021b3ea5c19000c98c5bb6008e55b1b16033d605062c43ac5f0a6cd73b18d0ca9072831cf0615130181bcaa82df261110301a99619383060675533e0506)).1
private def s4 : State := .scan 42721425 85215218 823 2
private def z4 : Certificate := (decode 4096 (inflate 137 0x116d6e1f071b878022206904de4718a23021d15dd766708087dbe2b0c9a5364329064e4c60603c9248acb14358157000c1811788cf22a0c83c3b214793d060f7100494073d035420f27300c22d313d55611245646401190060e370f004440d209bc8e31446043a2bbaecce1010fb7c5619340c01d5508e38327338c3454195083c2419318b76c011cab6362c068c01a29371bc1648acdf9f6012a)).1
private def s5 : State := .scan 42721425 85215218 757 2
private def z5 : Certificate := (decode 4096 (inflate 140 0xc42ff11686e97240cdfc2e4e308780c0d50864a62c06854c2220693002c51796a022206854afb30760d2a5200005c4c003940c2a2306f5561124e3eac0030866e3ef45004db0d15065420f09064c62ddb00472ad8d8b01a30068a4de52008b80e172f8cc5a9a0087dbe7d2aa9202680c8d6b70f838dc3c0111034826f238c511810e8aeebb3384043edf15864d29b219483272639e03e27522b00cfb04)).1
private def s6 : State := .scan 42721425 85215218 733 2
private def z6 : Certificate := (decode 4096 (inflate 108 0x60c36925ddd8e1c188a636179df7d1e4f91c7c3c072000062f98d9a518193c8cc33f3270041e372860706380694485867a80d9a492456be72e0c1843a17f88b4374b92066fe17271843c0606a843253160342a61110349801628bcb501110342a57d983b06952900002e26001ca06151184bcf5669271c3f13)).1
private def s7 : State := .scan 42721425 85215218 691 2
private def z7 : Certificate := (decode 4096 (inflate 117 0x18d4ebaae00183022f119e4541907876428f27a0c1ee2009280e7a06a841e4e601845a639297802672d400335b4384f42a33fb7cbaa8c09f44aa456193fd77384045ff11686e97240cdfc2e4e308780c0d50864a62c06854c2220693002c51796a022206854afb30760d2a5200005c4c003940c2a23097db2333f1ef0aa45c05d38fb4b)).1
private def s8 : State := .scan 42721425 85215218 661 2
private def z8 : Certificate := (decode 4096 (inflate 121 0x16387062298d85e77df4793e471f0f01c800018be6366946064f2330cfcc9c01078dca181c18e01a51218aca0c06084e661d378ac286000b40006f61924938ef53fb750163a28026d868a832a107848326316ed8023956c6c580d18034526f290045c070b97c662d4d0043edf2bc7e6615d2850600c069141e17e78ecc631f189548e8afb6b050fd1)).1
private def s9 : State := .scan 42721425 85215218 631 2
private def z9 : Certificate := (decode 4096 (inflate 135 0x182233c8a8320f0ec851e4f4183dc4012501cf40d5083c9cc0308b4c7252f004ce5a80066b68709e85467f6f97551810b90ca651208863c3147b8b02411037c025512a92657eee8be0e370f004440d209bc8e31446043a2bbaecce1010fb7c561934a6c86520c9c98e7800c6b03691a854683118e081a7080304561d0b064c60f27607698000d480e575637c4e0912a91580cff5dc1c6fd1)).1
private def s10 : State := .scan 42721425 85215218 607 2
private def z10 : Certificate := (decode 4096 (inflate 145 0x60304d23a0685640011ac6c3c0147ad46c19dc01ca0191184c840d0a0000c0d14998c21d158749cc1b8939803018c45e7df0d8ecac00308d0001962b143e78308d00e5060304f2d17b8783e970689548ac2e7faeea107848326316ed8023956c6c580d18034526f290045c070b97c662d4d0043edf2bc7e6615d2850600c069141e17e78ecc769d301df6fb0a93f4e2e180c4a0611a18a3e27068954986bf775803f13)).1
private def s11 : State := .scan 42721425 85215218 571 2
private def z11 : Certificate := (decode 4096 (inflate 152 0x86c3c072000062f98d9a518193c8cc33f3270041e3728607063806944862b28301821399874de2b0a18002d000185ee4a0393002d1f89c20030039dcac07200050a2003034823320a380e440090c5f660c37c02a5522fb05febb8c49a1d90a3c9e8307b88024a039e81aa10793980611698e4a5e0099cb5000cd6d0e13d0a8cfedf2eaa302172194ca24110c78628f716048316308a001810990c5ee2030c4587b5b89548c2ef7dac5eb02)).1
private def s12 : State := .scan 42721425 85215218 541 2
private def z12 : Certificate := (decode 4096 (inflate 182 0x26206943021b1dfd424013d9e0c03130a443268189acd22803c250c011185cbe7909dcea8317c87802139a6046c073361e4cc1278643666c060d2a4f2599c2831a9018622d1c9c2001800065761ac060033ed0e86cce5f0a8398c0d3e8041aa5523031e9c03b7c561934a6c86520c9c98e7800c6b03691a854683118e081a7080304561d0b064c60f27607698000d480e57078576a68180301a670731df6ad16006e60f0990c243117064800793a14a6191b945422800908622c30f900373076f422492492491c48fb241c6fd1)).1
private def s13 : State := .scan 42721425 85215218 487 2
private def z13 : Certificate := (decode 4096 (inflate 109 0x12b000c234000658ac50f9e0c0c29f81f0ca8bf7bde41937000021f6f95e3f330ae942830060348a0f0bf3c7663b4e980efb7d8549fa7170c06250308d58b1b0d01d36bb353048e50308483234068b0025f62604f30803c1c35810fe34c6592094c1e4d37034806000a6c5e230999ecdeb12a9549c89fb681dab4f)).1
private def s14 : State := .scan 42721425 85215218 433 2
private def z14 : Certificate := (decode 4096 (inflate 132 0x1dbe5f100c4de12c0034600d69940c21f4da3c2c191b83cb00123000c0011c004ba44038a00031609e45a13110c43a8ec086480003001cc234000c062410d8ed128830905764e1886b0212c0be3074d5b89549164fa760580c090c5f670cb04526600a40023206013f6ef062b1807f72dce7419f68b4f22ec0dc0621a0384c96df4d9d30019364fc0e48af173fdba8600a1dab4f)).1
private def s15 : State := .scan 4031615025 8029806961 541 2
private def z15 : Certificate := (decode 4096 (inflate 93 0x185ad4a61d34a9c32757c180c5d561842c00773c2c273551a14573d3847dde0c60c6e16139aa8d0a2b9e00a7a03c38c483a7898852271a6951621d34a9c327517ea4a9019aa8d0a2b18f8c123400a9c3274c36addcac03934d18287aac5419503d405800c7a96dab06)).1
private def s16 : State := .scan 4031615025 8029806961 433 2
private def z16 : Certificate := (decode 4096 (inflate 97 0x1fbc774f1310a44e30d0f06693cf3e89f08ba83a742e2fb39049b371ab663aa169cf48237790f2ab8ebecbdc767209366e356cc7542d39e9046ef21e80f1d3d970c01b2dc6cddd2418b8cc1e692dc35f25c06a62aa48b06045651209366e356cc7542d39e03532036656006b92a)).1
private def s17 : State := .scan 4635567225 9225123127 433 2
private def z17 : Certificate := (decode 4096 (inflate 87 0x45725e8fde3ba78988522708f89c48c1158b0c2a927a1426e918b9da3a10f0c01be71fb32c24e60fe66ee920c5c660ec0ae56cac180365b8d9bba4831719a4c18ac1885cd0019bba4806f32600030b5a18af6ee58bc0cdab022b00c0d69ae15ab906)).1
private def s18 : State := .scan 4635567225 9225123127 337 2
private def z18 : Certificate := (decode 4096 (inflate 102 0x2a1c6cddd2418b8cc1e692dc35f25d20c64ac072b30a376b05923ed7edd405440d92f47ef1dd3c4c429138c343c19a4f3fce3f05e3aeb2fa49a57fd30e9d4420f0794de2c118eecdc3169bb18187301ec0255122d25edac08b8625d148ce5a590cb2dcf0b09cd5468515cf4e11f7789201bf2a)).1
private def s19 : State := .scan 10274795325 20539170652 2491 1
private def z19 : Certificate := (decode 4096 (inflate 98 0x2de188a4c6793f0c65a50300c30c07208cc52531603438072831c39800ca8033480301cf768c0ee8000618d5c3831209bcce214d0662d8600cccf0191ab78018d568ecc007448680e78189c47b7314b2c2e5feaa380e598d9fc2f486018636452ba8033b328185ef80f58344aa552)).1
private def s20 : State := .scan 56766825 112852586 359 2
private def z20 : Certificate := (decode 4096 (inflate 98 0x315ebe460a54980c3c7600f1e0f03cf03de70783c7ba1b2d2c8659641d4ad95ab1b69675a0aac607ac606fbb958c06743a0f5e78b3a0695e08b0076b08580328ec781aac60f0fc570cc303de722919cb4386798ea83c30f3e246d9f772b0f2141861802867a81c5403df430f6012a)).1
private def s21 : State := .scan 56766825 112852586 313 2
private def z21 : Certificate := (decode 4096 (inflate 119 0xc3d94c0b0d9e0f03e81e3b007dd502e0fe66ee920c5c660ec0f0c48c29f773033b84607c275f985c440f59843747edd4c00c3c0fc0b0f95583cb85c1c9fa3c5c2e75e3c2a927a1426e918b9da299599243dbc78785eae16e3c5ab7b58af0f006038a42b67209366cc3fe892029188e07f636de80c219ae0186c61ddb83feb45325631dab4b)).1
private def s22 : State := .scan 56766825 112852586 277 2
private def z22 : Certificate := (decode 4096 (inflate 113 0x30f3c0f79c1e0f2d60743a783d0986596e78584e6aa3428ae7a70838742687331bc2248dc5fb75071686c46c660fe49e1f3e89c18aea5a73183c0f3c7fee01ee580d86cfde7ef1dd3c4c429138c343c190730ed66524622fdba800c7af915493d08303781c215ef3bf201e060304bb6de9874e8628fa5c18d29f77335eb02)).1
private def s23 : State := .scan 56766825 112852586 239 2
private def z23 : Certificate := (decode 4096 (inflate 92 0x30476b529873006fa7570872e63fde3ba7898852271868783349e70c51f53aeab80060c08bc4679150641e1d106360b85123903edbbcfde3a0e6f89ca8b677b94cff99bba0187a55831e9bfe2b1983f99bf9c215c1bbf2022b92f47ec6f1f843997edd4db1dab02)).1
private def s24 : State := .scan 56766825 112852586 211 2
private def z24 : Certificate := (decode 4096 (inflate 117 0x16f8bd7efb92a07bc079683cdc610a85e46bf3c18544c0609380c3114930625863034a1810d8efea12009ecf060189852219340c4d6687a994224924578172f22f55777f09fb6af6925ddd8e1c188a636179df7d1e4f91c7c3c072000062f98d9a51bf07a9949248bc13d92310b60a35d5037d87dee66785d2418b8cf84ac887faec6349)).1
private def s25 : State := .scan 5969880225 11864491771 313 2
private def z25 : Certificate := (decode 4096 (inflate 85 0x1e3c4703fbe08b4cf0b5a18ffa246f0fbb98600e867708c0f84ebf30bd66e6158eae708add983c269114a3cba2919cb4b21965d15996153004bb6de98742d82ea80c2160608ace101fd8db7a3f0555da62d3ab0185d5558bd22991f97032b906)).1
private def s26 : State := .scan 5969880225 11864491771 223 2
private def z26 : Certificate := (decode 4096 (inflate 102 0x20f0794de2c118eecdc3169bb181873094303c917060dec3c7581fdbb1e87c2c310bd66e615dc9343e192b88faabbbf84fdb57b492e4fad08922b1376483cc4012edb7a61d3a8841e0f29bc58231dd9b860f505e3bb32f83976dbd30e9d4420f0794de2c118eecc3c3122b2669d3c619f62704)).1
private def s27 : State := .scan 9825342525 19640956192 2591 1
private def z27 : Certificate := (decode 4096 (inflate 100 0x18632d281806186039046629298b01a1c039418e1cc00654019a40180e7bb46077400030c6ae1c18904de6710a683316c300666780c8d5bc00c6ab4766003a2434073c0c4e23db98a596172ff551c072cc6cfe17a4300c31b2295d4019d9940c2f7c0064c60f34605bc0c0f8344aa552)).1
private def s28 : State := .scan 60278175 119761928 337 2
private def z28 : Certificate := (decode 4096 (inflate 104 0x60bbeb07878ec01e3c1e079e07bce0f078f74365a1c336ad2e0c60f2faf9149951657806e65b21b11981850f1f992ce672edb6118c19dacc96603ca3c5c2e743a0f5e78b3a1e3cc36aca8ad58db07aaaab1843a883147d3ccc063c1e2d5bd1e4fa9e80304418d492b185c07b94b7ab86078af57b2a)).1
private def s29 : State := .scan 60278175 119761928 283 2
private def z29 : Certificate := (decode 4096 (inflate 117 0xcac5d51e0fca3c5c2e743a0f5e78b3a1d3cf3603c1e0c08ac5a6785ad4a40d498915c134e9875f8bb6f4c3a7510a64ca10f61fb75300f87597cbebe45521fa1ad99866c03c3c0f770ca60586cf0781f40f1d803eea80307f183a6e1182cbe5f5f22a8c14f59967d960bbeb07878ec01e3c1e079e07bce0f0796bcb4b0f5618431dab4f)).1
private def s30 : State := .scan 60278175 119761928 257 2
private def z30 : Certificate := (decode 4096 (inflate 97 0x12283faf915493d0a13748c7c6b65f33dca7083c2303e13afcc2f59b9857700cf5e1170cf7201f97d7c8aa49e8509ba019ebc22ca9ee47818b82d63cac59d0e9e0f03cf1ffb807b960361b0f79fbc741cc6036ac0a245d13db61519dd66631448ae4bd12200af7845e13dc8fb13)).1
private def s31 : State := .scan 60278175 119761928 227 2
private def z31 : Certificate := (decode 4096 (inflate 101 0x192f47ef1dd391d32c3085686efcbc84f13c11699e16b52987303ad667d2fdba9801d122b92f47ef1d073180f315b2ea5ee41878655df6e785fcf01eb71e5c0c08841e0f29bc58231dd9b862d3763030e603d804aa245712d3806068776e0ffa01c5215b39049a4f0f9f402b6567cd398fd1)).1
private def s32 : State := .scan 60278175 119761928 193 2
private def z32 : Certificate := (decode 4096 (inflate 134 0x738c343c19a4f38628fa9d755c00306045e233c8a8320f0ec851e4f4183dc4012501cf40d5083c9cc0308b4c7252f00baa1124e3a68fedd40a326e188a1eaaaab711fdba9b9a41e0f29bc58231dd9b862d3763030e6128607922f879ad423137184b0c0609a4740d82e1448c40fb68301e0f1e0f1e2e03c3024126cdc6ad98ea85a73d208dde40117afdf725400f56611c74b65cfb02)).1
private def s33 : State := .scan 60278175 119761928 163 2
private def z33 : Certificate := (decode 4096 (inflate 116 0x94496670a0c6a406188b472708006000195d86b01800cfb43a1b3397c2a0e639655a580cd20006128604561400601fac324922c1f7973c5ead32c300331b2788d13e14d9ae76790c8ddc4c1dd0c6d030c386d0218c00049a9b17a0c5252009183358c08de928730a803223090c4cd874dc998e70839001e652492491d0dfd19ec6fd1)).1
private def s34 : State := .scan 6700241025 13308544249 277 2
private def z34 : Certificate := (decode 4096 (inflate 87 0x516cbe5f5f22a927a1426e806ae448aed1a70c30f27f343bb707fd00e290ad9c800d4c922b147640654019d7e2edbd206f9d5610c3007433b84607c275359f4020c80a9f32d90d88cc0c287554216153004bb6c1e82aaf10180c53202b06033cab06)).1
private def s35 : State := .scan 6700241025 13308544249 193 2
private def z35 : Certificate := (decode 4096 (inflate 111 0x41e530e9a54e193abe0c3e5da85fe22d0dd281a7d028915910ff5dc300d9696432cb73c2c273551a14573d3841c3a1343998c219b80c00cf508922f8dfa301d122b92f47ef1dd3c4c429138c343c19a4f3cfa272a891b8beee9ac3f08c0f84ebf30bd66e615dc9343e192b88fa860617541648eb1fb75010f030c70504)).1
private def s36 : State := .scan 7472738025 14835508831 241 2
private def z36 : Certificate := (decode 4096 (inflate 72 0x86b039fccb64362363307f3378289330febbec6a3afc5db7a40d3e8056e7260c3c9fcd0eedc1ff47ab32c03137b2f970710637c65458304a3cd0e0c5334eac0079a1c18ae410c1190648819f380ab27d06)).1
private def s37 : State := .scan 7472738025 14835508831 181 2
private def z37 : Certificate := (decode 4096 (inflate 104 0xb2dcf0b09cd5468515cf4e1070e84d0e6630866e03003a641648e40fe8c61fa01c5215b39049b371ab663aa169cf48237790045ebf7d0f406112460afdbb1e9bfaf915493d0a13748c5ced1d08786308180c57209122bae69c00f343bb707fd00e290ad9c824d9b8d5b0606fa7c48aea9a74641be1)).1
private def s38 : State := .scan 74323575 147399296 257 2
private def z38 : Certificate := (decode 4096 (inflate 104 0x914274b2086e7708c06f47e10cc01c274b2086e7708de554216603d561e4fe6c14a8ac6f03655c03cb580d8e836f1e1e17a6795654608be1e4f5118bab4eab94b02bc3c03a3f7cf170b8dbd1f82ac00145b2ce9bcaa82acc02e061cce467a81ab18c78078781e797540d612207c4cb2801bacf4304)).1
private def s39 : State := .scan 74323575 147399296 223 2
private def z39 : Certificate := (decode 4096 (inflate 108 0x1e50f79c781e01f75403c5c16b1e562ce874f0781e78ffdc03dcb07c4eb6573ddb73fbbb2f97d70a30f7eb65e77bb99ae083cc7558793f9a1ddb064f8ab5b31afd771bb8cbf51d7e2ed8f56666182f4c75e5780e80bf9e01e1e07e0587caac1e5c2e0e4b78f5666041e537d9dccf1309a4450f50384330fb02)).1
private def s40 : State := .scan 74323575 147399296 181 2
private def z40 : Certificate := (decode 4096 (inflate 138 0xd754783f28f170b9d0e83d79e2ce874f3cd80f079b0ee007464cf0b5a94c3a6818619eab3c72a65c00c0e7f32d90d88d8cc1fccd8676bc71c65cc619778f00e8fdf3c5c2e3ce0f078f078655df6e785fcf01eb71e5c0c08841e0f29c04915863b258e1519dd66631448ae4bd122911eb8e28cb9bc01f4e4b02bc3c03a3f7cf170b8f383c1e3c1e19577db9e17f3c0783c797547eccb607e8cfb4b)).1
private def s41 : State := .scan 74323575 147399296 163 2
private def z41 : Certificate := (decode 4096 (inflate 112 0xfa3c5c2e75e3c0783c7859d02ef00426e918b9da3a10f0c610312bab3025d0e01ca0c71618e9a0d122f95edb0c94c1ff4038a42b67209366e356cc7542d39e9075a0b245732efc80ccc628915c97a3f78ee9e2621489c619bd1f82c9176cf7b99a7083c2303e13afcc2f59b9857724d0f864ae230d1edde245833dc8fb00)).1
private def s42 : State := .scan 10043046225 19913875201 193 2
private def z42 : Certificate := (decode 4096 (inflate 80 0x66bb9fccb64362363307f1bd1f99421608f7bc6a672fd475f8bb6f4d26b6600fbb981d8d4ebb9fccb64362380b32b0eef78d42ae32fd475f8bab18baab3088bc3e88309dccf133e8075431addbc470105580626e0f80445ab06)).1
private def s43 : State := .scan 10043046225 19913875201 151 2
private def z43 : Certificate := (decode 4096 (inflate 102 0x2a10986596e78584e6aa3428ae7a70838742687331843233d682f1ddd9703452339696432cb73c2c273551a14573d3841c3a1343998c21919a4caa24563ad3a294797452339696432cb73c2c273551a14573d3841c3830379971dc597b8f3f996c86c46c660fe66ee806a647f8e04cb80cfb4b)).1
private def s44 : State := .scan 10984088025 21772488199 181 2
private def z44 : Certificate := (decode 4096 (inflate 79 0x6b7c788e07f7c11699b7a48c21fb770d2fd475f8bb6f481a7d13ad95d034e88063eba5904373b84607c0f56655ab6c91698f6353aee7f30061eb0f0c19ac87c3635adf181a99c3ec6a2447ab0ac2693b00baab2b00c00c7b06)).1
private def s45 : State := .scan 12992580225 25738450507 163 2
private def z45 : Certificate := (decode 4096 (inflate 97 0x309dccf1309a44528f2e8a4672d2c8600c0d49e11708f6d87f36fb3b99e2613488a51e5d141bc06ccab6ed9018308ef36fb3b99e261348b4f860c5c37bb9874de0fd74b2086e740cf581418add983fd74b2086b074d068f49cc146d281a991f82ab24d109281e3eb061b57fd2a)).1
private def s46 : State := .scan 88368975 175036664 211 2
private def z46 : Certificate := (decode 4096 (inflate 112 0x30578799571f28f17f07805cebc786503d6743a3cf5038430066de3c727941e78b9f4003679e5c158bac216111ad4c7558760a1e0332558dd0125935a3ee30ea4a8cd18935a3ef498226182e3e51e2fe0f00b9d78f03d69d6003b9ea71ecfea9803129be819eb4f4c436340607d2d31c91eb876ac14795530c36a98f4304)).1
private def s47 : State := .scan 88368975 175036664 173 2
private def z47 : Certificate := (decode 4096 (inflate 115 0x4c7558793f9a1ddb83feb45665803dee66ec6a75dcfe65b21b483d406ccd7f698cf158e707b2ae01e5ac06c741b78f0f0bd5c2dc78b56f4f56657adf461861c36e32fd475f8bab18baaabc306df91ae75e7380e8f0f7fd9e781e7b1e6c03c3c0f770ca60586cf078f6ef062dabddcc08d4c7b1a9d773f983dbbc19354e6f01dab02)).1
private def s48 : State := .scan 91880325 181946006 197 2
private def z48 : Certificate := (decode 4096 (inflate 117 0x30a0fbb77659d43cf559842d8bedd4dcd0796bb55e98ebcaf01d017f3c03c3c0f3ced610c019b78f1c9e5079e2e7d000d9e79700f76b32977bb760f2aca93723ec6a71ec3cc754c060cfe4c60c69f1560866181e2f5f4e4b00f2ea82b020f29be9eaaacc01c3635a256302520c31e60b28141830df004db053cf36a9606eac633da2704)).1
private def s49 : State := .scan 91880325 181946006 167 2
private def z49 : Certificate := (decode 4096 (inflate 113 0x608eeeecbe5f5f22935b5f539810798eab0f27f343bb60c9f156b6635faec60188843e1b1ad6f8f11c0929eaccab26df9186f1e655c7ca3c5fc1e0173af1e1940f59d0e8fb73c1e6c360bbcf56661fb401c1fae96410dcec3866d5a5c18b4aff11bc06cfc0ebf287bce3c0f00fbaa01e2e0b58f2b1674f55610ac2bbdccfd1)).1
private def s50 : State := .scan 95391675 188855348 193 2
private def z50 : Certificate := (decode 4096 (inflate 124 0x9c382bc3ccab8f9478bf83c02e75e3c3281eb3a1d3d59843c7db3f004d64b26b47de1519a647f863740182bc3ccab8f9478bf83c02e75e3c03d8295158029eb3e82b1bdb53c03c7bb84c96111ad4c75541a4c113723ec6a403a68219a3126b40607b772b18c0e8f0f7fd9e783d5655600ee0c51f022b1803129061be26594018e1cde80ab180c1d326f4304)).1
private def s51 : State := .scan 585225 1151557 193 3
private def z51 : Certificate := (decode 4096 (inflate 102 0xc134a0fba381e8fc156678037b2cfa0ac6f47aef2ac10c019778f32ae3ce565611195d25372300a7a02ac60300cf0166181e7a141b7ac2b0300023531ec37a0ab001c2e4bf12b54c03a637d2cac6f0030066de3c7259f0241c1d87984dc8cf4ab183d8c67bd12b3b5d6558dd1e66ae279eb02)).1
private def s52 : State := .scan 585225 1151557 181 3
private def z52 : Certificate := (decode 4096 (inflate 128 0xb7d800d8f8ef36fb3b00bab86314f3c0780fbaa3cf158e707b2ae01e5ac1f062b4fc013592c9ad018981853d1f992ccf006f659f4158de8f5c3b582ac0196bb55e98ebcaf0f6ee56064c7b0c39f53cb2bc86dc58d4cacb3019209f400b28cca1e5d5015601d58c7d3410b116b7cd64b26b4060067a80cc9874de0fd58cf5eaf660f1760af6971e9399d54ab3d5559b5c)).1
private def s53 : State := .scan 585225 1151557 173 3
private def z53 : Certificate := (decode 4096 (inflate 107 0x62df3592c9ad1f785464194c81c21785f6ea023b6f9ac964d68fb8c0c2ea80c2161b99dc36e32fb147299325580233ee8e07a0b356067e387aacc8f43d5300626941f76eeca1837c0a0c82a75cc313b86dc65fa803aaa10b0dccee1b7197c4182ead3aac0119f7470f561585460e378fb00ceaa82ab1be55)).1
private def s54 : State := .scan 585225 1151557 163 3
private def z54 : Certificate := (decode 4096 (inflate 142 0x20f0798eab0f27f343a883147d6caedbb94dfeba5904373b846048c1e55adb1a9cc08d4c7b1a9d773f983da7c18ae6bb9060796bb55e98ebcaf01d017f3c03c3c0fc0b0f95587ad3e0caaa74cf83f5d2c821b2d47d2e0cd2a733fa2809763e3bcdbecee678984c44f55584317da0386062770db8cbf51d71bc7f8685b250a6111ad4c755410f40664c006446b531d55334f356067e381eacaae7a7a99330fa55)).1
private def s55 : State := .scan 585225 1151557 149 3
private def z55 : Certificate := (decode 4096 (inflate 168 0x8b7176de9874ea210783ca6f1608c060df4f891714f6d183039fccb64362363307f337f380c91ec3f6ea0df4aa59c26fe78078781f8161f2ab07970b8393f478b85cebc780f078f0b3a02850984f52245728d3831af00b9d78f0ca07ace8747db9e0f361b05dfbec0b0d9e79701e0f2e173a0c00c61ec03845750d3b558793f9a1ddb83fe807ab33c0665087c0fdba993f405581818a3cf17f07805cebc786503d6743a3edcf079b0d82efdf60586cf3cb80f15ee1159034e3f2a98fa1)).1
private def s56 : State := .scan 585225 1151557 127 3
private def z56 : Certificate := (decode 4096 (inflate 186 0x2dcf74051a356cc7542d39e9046ef2006019e0366572472e63ad4a6f1608c7766e18b4dd8c0c3984a181e48be1e6b508c4dc612c30182691d0342a20de924916087b20c1e6c3b86fa6785ad4a61d34a9c32757c187cbb50bfc45a1ba5c903060317555611c77b65c1eea8faac19957bed556303781d028c9d7e617acdcc2bb92687c325711f55777f09fb6ae303d804aa24592bdb76de9874ea210783ca6f1608c7766e18b481be304891fd3eee6067708c0f84ebf30bd66e615dc9343e192b88c347b778915dd34e8533dab022b1bc0f98)).1
private def s57 : State := .scan 585225 1151557 103 3
private def z57 : Certificate := (decode 4096 (inflate 133 0x36f032fbaa0646ea00c888621d330030233079380e120303458313c31c1c070cb780e4544884761b0918002312bdbcce690c01cb0c00395c8819398b00c0d333049c180090ca6300600a795532924938e4e6fd907eaa5691dee61479e1e2e141cb3edabda49777637ad2e0c6a67db43afaacabd0ef7333c19e78ffc9d81e48be1e6a3d2aca8ae227faee0e337ad2cd03f5d8c03f13)).1
private def s58 : State := .scan 585225 1151557 89 3
private def z58 : Certificate := (decode 4096 (inflate 194 0x301e03c7982bc9362d87da85fe22d0dd281a7d0083179674e185f061f2ed42ff11686e940de1832347eee8b833b92687c325711f55777f09fb6af6925c9bd605127a0fddcc30045a6785ad4a61d34a9c32757c187cbb50bfc45a1ac6f0c48b6f77dac8fe558338a9cc36f5625f07318320f7d8c01a2d6288062d018a6b0001159e18e280090c267342b9c540168d643c01ac604b800fe924915c6e7fb7506deca9fab2b44fb750c3c78181bd6fa2800c287aaaadea7f6ec7a5151a14573d3841c3a1343998c219b8fb8c18df3922c58f6407b56ee6e1faec6fa1)).1
private def s59 : State := .scan 585225 1151557 71 3
private def z59 : Certificate := (decode 4096 (inflate 143 0x3c3078306b1bc0078b8214de0648037ca861e01ae141819e03c18185c1bfc1708dcdf77335c770b71e0791a0049c0d338d440076f93c865316b64f25dbab7c87b52bab4cd8c3d83448ce2b7faec0edfb0ad59ef731b0cf107988783717060dd0c006000e98aa578572e03f2c3a6953864eaf830f976a17f800af6b6560c3fd77149366e356cc7542d39e9046ef2006019e0332843e83fa319f860c5f37f88fb00)).1
private def s60 : State := .scan 16405612425 32621014118 307 2
private def z60 : Certificate := (decode 4096 (inflate 95 0x7af915493d0a7d00831a0beee8aedbd30e9d442991f842b9e7643000c0788e07f7c11607d3e0c714fbba2ec0c57af91549398c3d55843747edd4054711c0fef8301c3c4063b707fd4c293d50c4ac0709e246dbd0555e5a291900af696560642830c307c02220f2a96fa306)).1
private def s61 : State := .scan 17420392575 34618219064 307 2
private def z61 : Certificate := (decode 4096 (inflate 92 0x9442a33baccc628915c97a00f32843b87edd43033afc5db7a61d3a18a05d51fb330c01d0cee1181f09d7e6171103d8610ac0079a1ddb83fe80714853d69f0630464192283faf911419f465460974fed90d88cc0c2875541557698b4e9867a81aaf2d4c552b27d06)).1
private def s62 : State := .scan 21479513175 42607038848 211 2
private def z62 : Certificate := (decode 4096 (inflate 92 0x184ee678984d222947974523396964301f13e1159c34e004bf51d7e2edbd206f9c7eccab1065ea603935a3ef0a8ceeb3318a24540d82ad9cd7ebbec6a3afc58a0de3f3255cfc0140904373b0e19e86558686b039e06f0c466723064fa97398c4f8aa5601b54df06)).1
private def s63 : State := .scan 25538633775 50595858632 163 2
private def z63 : Certificate := (decode 4096 (inflate 93 0x1aee7f32d90d88d8cc1fc93b074d124a1fd7756ee6a3afc5db6118df380d995cf7d18c23bcdbecee678984d2229476f2aaccf3f6ecc013592c9ad1f78546774c15ed3e0c6086c779b7d9dccf133e2ac18b06383f36fb3b99b7a651787d10607a80aae7e0780ab2932a)).1
private def s64 : State := .scan 26553413925 52593063578 163 2
private def z64 : Certificate := (decode 4096 (inflate 87 0xc34b2086e7708c0f84ebf30b8881e0332842e41ef788dcf3fbbb2f970710630f4ab5b6b53a4119f76eecbe50c19ec30876fb766009ac964d68fbc2a320ca647e10c006446b531d561e4ec6a4ca8b06383f36fb3b07c02085883cc62d80618f7fd2a)).1
private def s65 : State := .scan 169130025 332867491 163 3
private def z65 : Certificate := (decode 4096 (inflate 141 0x19f98f6353aee7f30061eb0c215ed7d1c2b83f5d2c821b9d033d697067953a218f8ef36fb3b99c8f010860032235a98eaa82036aca8ad53ec6a402bd821833e06eb33e012a2b5c4318be0fd74a06a62aa10ac8863e3bcdbe81a93d5ecc1feac61ec123d2730519bd5991b57aa03868028b1087c36358082ac0070b92c9982bda795aa6014f2a95aeaacab221d983b00cf039ab3cdf0240061863d2a96dab77)).1
private def s66 : State := .scan 169130025 332867491 109 3
private def z66 : Certificate := (decode 4096 (inflate 107 0x5b8063c0c45d8c01efa987eee6041e0f29bc5803d327207f461885eb3730aee49a1e0c31e620c9b3faee0f1ba44528f2e8a4672d2c86596e6c033c7eccab7665c0765f2faf915493d0a13748c1ea48b427bde34037d69d874799e2613488a51e5d148ce5a590cb2dcd80675571df1972faa958077531dab4f)).1
private def s67 : State := .scan 169130025 332867491 97 3
private def z67 : Certificate := (decode 4096 (inflate 127 0x431bc038e00d80f0908dd010f86d072d2c865940d4c80cc9c2bf6ea1819c8aa49e85090c0de10e65fb770cbf8315ca772633c5c283033c036c3a6cbe7c552b0a1febb006ce412693b3cab043803edb5130303f30bd66e615dc0360a0ced3faee7b7dd8c3bb707fd00e290ad9c800cf5ad95c334e1879a1ddb83fe80714856cc0d4cb32b1a7649fe0a0c761faec7b5c)).1
private def s68 : State := .scan 16097901525 31991461282 313 2
private def z68 : Certificate := (decode 4096 (inflate 77 0x60f1e2381fdf0458006fe115831338ceeb3318a245725e803c06ccb001f97d7c8aa49cc6036ad6d0151c4703fbe0c070c01158776e0ffa9860a54560642831db83fe8f5a76180e5063c231be7595601a58378fac0df06)).1
private def s69 : State := .scan 16097901525 31991461282 223 2
private def z69 : Certificate := (decode 4096 (inflate 94 0x33774900de3f055f01ec863d2502a927a1426e9181e9560c5f6bdb6e315848c181f09d7e617acdcc2b1d4c55599ce3f6ea00c12edb7a61d3a8841e0e31efd6d2c7f5d8338bb6f4c3a751083c1c6f1fb32fc9fa3180039fccb64362363307f182bde11fc3eee619f62704)).1
private def s70 : State := .scan 17681301675 35087409148 241 2
private def z70 : Certificate := (decode 4096 (inflate 88 0x1df67733c4c269114a3cba2919cb43867a1e11f03eee8bc3c077d9dccf1309a44528f2ea65678716d6f8f11c09286293062b0635be3c47024b3e80418c0308b0c2410dcee119f2a88ccf1309a45334eac18003130937d3cc10d96a3e045806447e32a)).1
private def s71 : State := .scan 17681301675 35087409148 141 2
private def z71 : Certificate := (decode 4096 (inflate 93 0x1863a023b09cd544c67a82ab52397b8c46c660fe66ee920c58c7bf5b469fd7750848c181f09d7e617acdcc2bb92687c3345328433c7edd8f0024fe68776e0ffa01c5215b39049a4f0f0c0c5d51f922e09fa3d773f996c86c46c660fe49d82bd8915ca34e8c835eb2a)).1
private def s72 : State := .scan 19264701825 38183357014 181 2
private def z72 : Certificate := (decode 4096 (inflate 83 0x6b7c788e07f7c11607c4f84760fbbaf92fd475f8bb6f4d26b6600fbbac00386dc65fa8ebf176c7ab32ad9b648b4c7b1a9d773f983da7c18b06383f36fb3b99e2430f5832021e06d561d82bd821835007aaaae7e00a007ab2ab941ec7b06)).1
private def s73 : State := .scan 263900025 515991311 97 3
private def z73 : Certificate := (decode 4096 (inflate 171 0x65c788e07f7c11699e16b529874d2a70c0c19ec3247d8fdba9e79b02770db8cbf51d7e2eac6f61e1ad6c86092862e916c5f07eac6f8ca9494e9348e18189dc36e32f18ffa548683c37351a988053caa82c8e180030f7d3d01992b0f6314f3cd81ea98446b531d561e4ec69f44e0c605faee0f230045619b8064c2235aeb4c9592691c30313b86fcf4eabab032356fb01be9e5601fa81f132b6cdeeaa992ac7ae14041e46008ac3232317556561748b0c57b022c18dab4b4343220f67a96dab77)).1
private def s74 : State := .scan 7649617725 15291761716 2653 1
private def z74 : Certificate := (decode 4096 (inflate 98 0xc7baa88c25f4785fe22d1c000c309398a49a576f88c34010cc660e120c854a18d33000c18d229f81a1d4ddc0300003b8b0fd4308644367079981a774d8dede23090c4d03117d23021e0018033cf36c343c0173184b22d3cd4d4278308ecc7de0006000310da37640c3d8344aa552)).1
private def s75 : State := .scan 39635325 78823514 397 2
private def z75 : Certificate := (decode 4096 (inflate 117 0x63c1e2d5bdac578780f078f0790ad9c824d2787cf8ab5b4018321c88a0cfa3044c1e23109e246dbcaa82b30c1bdac578780f07c5215b390499bd01e18025d148c87ab2b30c59d0e9e79b01e0f0604562d338bb7a10b17046d8df380aac60069f1553019778f01e038a42b6606c1410ce8c780f0191b93d0b010559cd2290aa4960df2a)).1
private def s76 : State := .scan 39635325 78823514 337 2
private def z76 : Certificate := (decode 4096 (inflate 113 0xc78ec01e3c1e079e07bce0f0796b03a1d3d6e780f0c165b9e16139aa8d0a2b9e3d69e48c71fb750156ccc628915c97a244015ed6cbc67b91e375998c5122b92f4488f566661e0f031d803c783c0f3c0f79c1e0f2d60743a7adc3086596e78584b1802bd8918e2fc0fef801e55832600714a3cba2919cb438679895158c3e1)).1
private def s77 : State := .scan 39635325 78823514 307 2
private def z77 : Certificate := (decode 4096 (inflate 139 0x19f40f1d803eea8170b9d0e9e1e03cf000cddd2418b8cc1e692dc35f25d20c6062991f99491f8bf6ea0321c8aa49e8509ba462406fada64febb18a3c0fa078ec01f7540b85ce874f0f01e780066ee920c5c660f3496e1af92e9046d879895448e45f774b501fdf045a678595f860c7c2ff8a2cf170b9d0e83d79e2ce874f3cd80f079b0ee007464cf0b5a94c3a6953864eaf833cc41224674fbb98fd1)).1
private def s78 : State := .scan 39635325 78823514 277 2
private def z78 : Certificate := (decode 4096 (inflate 96 0x631e302c07ba00795a94de2c118eecdc3169bb181873094303c917c3cd6a19ea659a48b477e8fd1fbc774e474c81c215adbbf2303d6ec0b01ee801e56a5378b0463bb370c5a6ec6061cc250c0f245f0f3500af69f06891696f6d0364bd1fbc741cc6036ad3e0c6f2ff880fd1)).1
private def s79 : State := .scan 39635325 78823514 241 2
private def z79 : Certificate := (decode 4096 (inflate 125 0x189a4b70d7c97483192b01f4b5b87c1c6e1e008881a413791c6288c08745775d99c2021f6f8ac32694d6f2aa6524923913fa384c6ad98ea85a4f532579472e6031c62e768e843c312cc14a8aeb07faec610aee49a1f0c95c461a3d831d81f720f0cd80f7405620f29bc58231dd9b862d3763030e6128607922f879ad423137184386798adc48b2f77dac5eb02)).1
private def s80 : State := .scan 39635325 78823514 211 2
private def z80 : Certificate := (decode 4096 (inflate 150 0x614183dc4012501cf40d5083c9cc0308b4c7252f004ce5a80066b68709e85467f6f97551810b90ca651208863c3147b8b02418b1845000c084c862f71018622c00848c2810ab156a1b7b63572a5523981e9c03b1d140136c3454195083c2419318b76c011cab6362c068c01a2937948022e0385cbe3316a68021f6f95e3f330ae942830060348a0f0bf3c766318f8c4aa4b25fbb99e781bac1cf7e40a070d1737d2cac547faec6fd1)).1
private def s81 : State := .scan 1800729225 3574024069 241 2
private def z81 : Certificate := (decode 4096 (inflate 90 0x35be3c4703fbe08b005d51f99421760fd1c2a5b1efbc2a33baccc6289159d8f6b65601caf5dcfe65b21b48a655610ac180335dcfe65b21b113d40e10ac9e4640127f3438314c554c9590af1e226c8f9515831338ceeb32f5821622dc5063d69e58065207b06)).1
private def s82 : State := .scan 1800729225 3574024069 181 2
private def z82 : Certificate := (decode 4096 (inflate 101 0x6cb4b21965b9e16139aa8d0a2b9e9c20e1d09a1ccc610cdc7de8a0fa7c1a24cb3faec0e8c0651e5d148ce5a590cb2dcf0b09cd5468515cf4e1070e84b0f432a89224febbb506233baccc628915c97a3f78ee9c8e9959922b4a7649442a33baccc628915c97a3f633d0c48ac71a74641be1)).1
private def s83 : State := .scan 46062675 91269332 227 2
private def z83 : Certificate := (decode 4096 (inflate 96 0x874421f0d8d6b7c61e80c219ae08843e1b1ad6ede23a2992b181f5d2c821ade80cc96618ac7383d95700f2d60363a0dbd80992b03d2284e943caa82b300709d2f84cd20d40f69e563187b2ae01e5ac7b4f3033cf03cf63cd9f4b2c0c03003d1330c0f00f689800f2a999eb04)).1
private def s84 : State := .scan 46062675 91269332 181 2
private def z84 : Certificate := (decode 4096 (inflate 143 0x5c1e2e7d000d9e7970562ea8f07e51e2e173a1d07af3c59d0e9e79b01e0f36795784700fbb981cdbecee678984d222947970329901b339fda633c5639c1ecab80796b01b1d06de3c3c2f570b71e2d5bd3d5995eb7d1c421f0d8d6b7c788e04967d5b32afd763740185cebce701d1e1effb3cf03cf63cd8078781eee194c0b0d9e3dbbc18f4bf5d8019f81d7e50f79c781e01f75403c5c16b1e0f0f7988319dab4b)).1
private def s85 : State := .scan 46062675 91269332 157 2
private def z85 : Certificate := (decode 4096 (inflate 128 0xf603f02c3e5560f2e170727e8f170b9d78f01e0f1e16740bbc0078781e39c1e0787ad568a640e48ad49d91e2bc786503d6743a3edcf079b0d82efdf60586cf3cb80f07970ec006de003c5c17afa07b05123587ddd3490d97cbebe45524f4284c27a9122b9469cc08be1e4fe68776e0ffa01c52141863c0665c31865cc063d561e4fe68776e0ffa98526b65720d39bf13)).1
private def s86 : State := .scan 46062675 91269332 131 2
private def z86 : Certificate := (decode 4096 (inflate 135 0x18e131ab663aa169cf48237790045ebf7dc9503de03cb41e6e308542e4a181bd8611245a91efc839d4420f0794de2c118eecdc3169bb181873094303c917c3cd6a1189b8c30166922b0f77e5e01b6de9874ea210783ca6f1608c7766e18b481be304891fd3eee66bbf28f170b9d0e83d79e2ce874f3cd80f079b0ee1be00b8d82e363af0f158de8783134a9c3274c36ac1224566cd38fb13)).1
private def s87 : State := .scan 2366336025 4681701871 151 2
private def z87 : Certificate := (decode 4096 (inflate 116 0x1fbb7765f2e0e20c61e956b6d6a70626b25935a3ef0a8ceeb32061edde0c5675db4c07831c1feba5904373b0e1bd5610b92fb7506d665dc806036a959177201c70f4ab3cdf9196b780f26111ad4c7558760a1e3f085739f461b6b18ed4189dc36e32fd45265459778026111ad4c61cc75541556008cfba387ab0ac2a20cae181eb2a)).1
private def s88 : State := .scan 3009071025 5938729489 107 2
private def z88 : Certificate := (decode 4096 (inflate 121 0xc9f1fd7ebb1ba0e0ec033c7d70df6ea60060faf00d80f090c421f0d8d6b47b00833b29d5f86062767aaaab0cef73348ba40301b569ee4a737a6715866e07b77745398c3cc0b1f417f9446a62014f4c956061e5eb5f5e004d2431067ca8c170b55ade00c98444307ad3ac03110634fa266600a35d4ac63a303d7f9c3aa06ac0f0cd8c01ef9be2704)).1
private def s89 : State := .scan 3728934225 7345106923 101 2
private def z89 : Certificate := (decode 4096 (inflate 116 0x90cd2830c19b56ee5d67f88c678baaf01e039ac964d680c4c0c28780c21629f6ea0507d2b7cd64b8082aac537e5e4b0c716c5f05bda75b87dba9801dab7b6ee76f9ee803055e7d2a2d03dddf084c3fa403c041557bfc579180f5ea9bc018a8831a7d4b2ca30f167479e2eabd755655818b3a3cf03d77c08ac0cbd37b04875631f4d04)).1
private def s90 : State := .scan 65344725 128606786 101 2
private def z90 : Certificate := (decode 4096 (inflate 129 0x170b53de3c0c98446b5318731e3f325709dee66ded6392de3db01e03cb5daaf4c75e57b45325731dee615e1e2ce8f3c032356f9ac940d4c554c95a477b999e0c6079e1e3b00f3c031600363e3a3d2aca8b20ff17b2d5bdb773b7cf740bbe01d50c727e879704761ac61e95608981ba0dbd58304761adeb0ab1bc033c3c0c29e80ab3e981cc20edd5c2c0cd9e5547999eb04)).1
private def s91 : State := .scan 65344725 128606786 71 2
private def z91 : Certificate := (decode 4096 (inflate 139 0x3c019bba483171983cd25b86be4ba418c9580fa5adc3e0e370f004440d209bb00df00e1448ac207faec6e9e079e3ff700f72c06c36783eb01e7801d1e0747879e2e0bd7d2bc0360bbeb0f740b8506039c61a1e0cd21850f019971ca5971e0c28da5904373b84607c2756030baa0366559f6fc830c4ee1b7197ea3afc5a65678615bf21d799577da8f01e3ddc1e078bd7d392c03cbaa10ae53bdccfd1)).1
private def s92 : State := .power 1071225 2074303 61 1 2
private def z92 : Certificate := (decode 4096 (inflate 117 0x63679e1e12791c30313b86dc65f628e53210ae33bdcc286ba45b17c1fab1be32a2c13ddd3501d1f15e4600df4eab83df22a0c37c0900614f2a958063d2b5d5325987807d2d6e1f071b878022206904de4718a23021d15dd766708087dbe2b0c9a5364329064e4c73c0063581b48d42a34188c7040d38401822a06a4f0aa45f45d39f4ab)).1
private def s93 : State := .scan 71772075 141052604 89 2
private def z93 : Certificate := (decode 4096 (inflate 123 0x67601e7872c3006c7c779a0c37c4e545f47f8ad5bdb773b7cf740b82bc3ce595654641faec199577e52f5af8e00268de8fc155681bf2f0ce8f3c7ff383ccabbed4780f527aaf77730eddc9fa6058ebc86b1803fe82276e478306075e7878ec03c300c30e7c558215c6fe2f65ab7b6e7ad2cc28f3c7fd8e867ac08cc0d706f43d494db00de7a661bcdf04)).1
private def s94 : State := .scan 5400045225 10605911239 73 2
private def z94 : Certificate := (decode 4096 (inflate 122 0x2a01861c36e32fd475f8bab1bd8786b5b23c0c11d86e6a353100a7b4eab24df900c6d24761b9a8d4c403a6952229cc0631e393f4c0b1f417f9c3aa3f055bafced3791e224b1c01e620867d93181e3ccabbf297ad7d783da7569bdba80064c62d0987cacc3df8218f64de000c23a06f90f6ee98018f32aef0f0f5d503918051aea80b33f15c333cdab04)).1
private def s95 : State := .scan 1071225 2074303 83 3
private def z95 : Certificate := (decode 4096 (inflate 157 0x180c4de478892cf8ab042f97d763018af2d603b83c0f7ca1ebaac2ab45e8e6a0c98c58303782b30cebc785bb92de3d5565def86cfa04563780216c6f8958c00c7aa79eb4b2b18180cfaf0f3d96ab5d85834a85c94f559558c53cf360605bc1eacac3cec1ff158de000c19e02ab180f604660f06d9e79700f1e2ea8faac6e9e79b00f2ea80aac1ae740ed558de0c0f4aa9bd0960c77540baa032e07c0136cfc02ccf06f1e07954ab1ba7ba858378f4b3fe)).1
private def s96 : State := .scan 1071225 2074303 67 3
private def z96 : Certificate := (decode 4096 (inflate 182 0x2dd57ebf176de9874ea210783f5b8ea8cb9bcf1ce0f655c03cb580d8e836f1e1e17ab85b8f16aded62bc3c0f47eccbf6fb751e0ce59e00d8f8ef36fb3b99b7a03c31cdf92eea80b0c7e6678b851f6ee76f9ee80307062ec1d34a8aea3b901b2aefca5eb5f81004d243d6992d03edd4c1e079cedf1e2ce8f3c5d5783d807556eee618076078ffe70787b91d3155055586dee6679b0303af3c3c7601e79b56085b2faec1ae74059f417a678f6ee5637833d96ade878f6d5a79980770781edbd1f61879e07bd0958c6de82b1d3f00)).1
private def s97 : State := .scan 1071225 2074303 53 3
private def z97 : Certificate := (decode 4096 (inflate 121 0x1e31dc00d0a8ceeb3318a245725e8fde3a0e6301b5605122b1269cf1466a3afc5db7a61d0b60ed665085710ec87f81246e41ebf8626953864eaf830f976a17f88b4374b92066fe17271843c0606a843253160342a61110349801628bb057b04a91a51efb58b9d014663524debf5dc6c780f1e446b531d561e4f511bd6610f1f6afe0460d933d8fa1)).1
private def s98 : State := .scan 1071225 2074303 43 3
private def z98 : Certificate := (decode 4096 (inflate 138 0x786f1e01d0d09180625756604ba1c039418e2da8d700ed32c300331b2788d13e14d9ae76790c8ddc4c1dd0c6d2a7d6994938e723fb755f9832ec9e2e74618c19ae01da65860066364f11a27c29b35cecf2191bb8983ba18da061870da04318000935362f418a4a40123066b1811bd2301bd669271daa7f6ea79e6c085c6775998c5122b92f47ef1dd36f56648d91fb753d6a79bd69e5733f88fa55)).1
private def s99 : State := .scan 1071225 2074303 37 3
private def z99 : Certificate := (decode 4096 (inflate 168 0xbf83c315a86def7263875f2df370c45a3603c1cba2c000c4a60fda974fe41509ff68000c99c6e3b4d184300d0e9e305fb1382548b6fd7faeed4bf811f47ebb1e18f5e1896180c1348e81a15900046b1b0f0051eb51b067700728064461321034280003034526630874561d27306e1829e81c9248ee6fe8d87331843371f7a28026d868a832a107848326316ed8023956c6c580d18034526f290045c070b97c662d4d0043edf2bc7e661418a659a49245805ec967478fe9e601faec6ed5)).1
private def s100 : State := .scan 24367155075 48285437684 181 2
private def z100 : Certificate := (decode 4096 (inflate 92 0x1c274b2086e7708c0f84ebf21833cca10ac41d9019cdbecee678984d222947970329901b339fdbb3a0fbb7765f2c2cdf778315cd76d01c2e4b26b47de15190641c6f1fe1833590f86c6b5bb730f7e54808781b55410f5555947981853d59584d2767a81b0f432a)).1
private def s101 : State := .scan 566678025 1097396311 67 3
private def z101 : Certificate := (decode 4096 (inflate 135 0xcd8d31d561e4fe68776e0ffa01d326508680fdba8fac57f11258e002692118a1d553255886fce383c8f11258e0018149821ff64f743002631684b3e965830494f7988223e58f063ad57e760c37a06ab18a3eb12b98c5a130fe91eb4eb55f9d8f0cf00446892e83b7a0aab35bdccebc18488314c80ac18f0563e18de71d90dfbe59401ecf4ab180cd8c7b61800df1333a376acf0db6dab02)).1
private def s102 : State := .scan 566678025 1097396311 43 3
private def z102 : Certificate := (decode 4096 (inflate 183 0x6f9e01e0c4425db6f4c3a751083c1e53786f2aa6508579cec80ca462381fdf045a6785ad0c57b12751fd7600f1e2381fdf045a678595d72245b63db61e3f2ac11ab6d63a19e121078f6045d4faec610b61b0cf063060f69674d930d8678183050e8678485eb4f40dc830f3630c0312e8a4672d2c86596e78584e6aa3428a8183d01922b85764b3a0507d2b7cd64b26b40626061d3418acd3b94be15258e00269218843e1a6146baa3f326e7b796000c4418da48ec358c01efc10b0609280c0c19daaafde3d2a96298de992ac3f13)).1
private def s103 : State := .scan 63011925 124150598 103 2
private def z103 : Certificate := (decode 4096 (inflate 131 0x7b2fe0740b9d79ce03a3c3dff679e079ec79b00f0f0d1421769f6ea186e8390cd283eedde038619bf2f067ca3c032356f9ac964d2e18baa033255a26fc80781ef9558e4b78f6c0780f2d76aae4a8e83f5d830dfbe3c3ce1fd2b7cd58cf59515d07720f3c036c741c1fc8c0f099af570b55ade0f5a796063b00f3c3967975565829e1e655de3d81201828ddaacc00c67a95ba904)).1
private def s104 : State := .power 1703025 3267121 37 1 2
private def z104 : Certificate := (decode 4096 (inflate 116 0x34a60e797547da17e4c33e9b219483272639e0031ac0da1be05062b170feee66b8d870784d22294797452339696432cb73c2c273551319eaab2456b4efc83d561e4fe68776e0ffa01eaccf0199421f03f6ea60f01e3ddc1e078bd7d392c0af0f00e8fdf3c5c2e3ce0f1eb4f8332a9d8be0fd74b2086b057b028328a9cdf811603ebb)).1
private def s105 : State := .scan 2862785025 5629249483 89 2
private def z105 : Certificate := (decode 4096 (inflate 121 0x15f86062770db8cbf515c8317c9fe2061bf297ad7d7806c0bf9e1e2806795654721faec00c6d24761b9a8d4c403a69516c1fe2319e3ff9c1e655df6a3c078f770eb4c9781f6ea032311a3d800d50a4c10b80f77335c111a24ba0f23864fa01043bec9801971ebcf0f1d8079e6d5a79621929037ce06b3b64259f02333c20e3780b30c6c7d3161eb04)).1
private def s106 : State := .scan 73230075 143753324 73 2
private def z106 : Certificate := (decode 4096 (inflate 135 0x1ed80f01e5aed57a63af2bc07405fcf00f0f03f02cf81418b42f7731d0c3cc0b1f417f9446a633dae4a8bc8ff106f5e7878ec03cf0e58600d8f60af6545741dc81fecb56f6ddcedf3dd0f1f82b5ac8601e73b7c78b3a3cf00c30f7e0863d9378f00f1e655df94bd378f505559adee615e3c2ddc9fa1e5cf0566b850167d05e99e3dbba601e3ccabbcf501558332aef8016506787a9657b04)).1
private def s107 : State := .scan 73230075 143753324 59 2
private def z107 : Certificate := (decode 4096 (inflate 106 0x7358ecdc3169bb181873094303c917c3cd6a1189b8c25860304d23a0685640011ac6c3c0147ad46c19dc07caaa46f47dc8f7af3c59d0e9e79b01e0f361dc37c0171b05c6c75e1e2b1bd0f1ed80f03ddc2d581605f061f2ed42ff1a29949160af7b98d9e3c88d6a63aac3c9fcd0e0c7860c7e5faec6fa1)).1
private def s108 : State := .scan 3761982225 7373892097 53 2
private def z108 : Certificate := (decode 4096 (inflate 113 0x1eab54eecdeb0aac89973787ae916c5f07eb2503f0d937e5e1e2ce8f3c5d5780f01b3f03250353155325e87dba8f9bc8f11258e001bda755aedee669e30e8f8a8831ab9042bb5fc40c37dd50167d05e99e3d82170bebbc944688c15eddcac63baa02cfa079b569656060c21d10633d69666785401863e899800cf2cbbe0104)).1
private def s109 : State := .scan 1703025 3267121 59 3
private def z109 : Certificate := (decode 4096 (inflate 159 0x79e167d05eae16ab5bc3e30476bed62e1466e1810b9286062eab0abd9edd4c30d9f5e1e7b2d4f75eddcb29f5d8780730a0019eb4b337beaff12b180cebc7be98b0f6319ecf55959861e72d8f486613ea59594eee974fcf4b36ac08cc3c18a1d3d7f3c03c787b61b569e5e4faec6e8f07dd578f0b73dd7b4f2b89ddcc7430f0796b79b05d503598183dcb3de61315e2b1e57b4b47830c7700f72cf2ea81ac5c0301bc059980558dd1e0c7aa61ef0158b9d3313)).1
private def s110 : State := .scan 1703025 3267121 43 3
private def z110 : Certificate := (decode 4096 (inflate 132 0xdcb9e2ea80ad4fad94c9f96a7d6c0606e8306b9e3eb13eb651ed85f3b186d941f4adf3592c9ad1f7c1418e63f5d8dd1f58e4b78f6c0780f2d63c3067e39a2992dc3edd478321d10636923b0d630f601042d37d76314f00ee0f03df2ab16b55415b56478515860088cacdf77376c98157f3c74f555563019f5e1e7b2076860baa02cc33af1e03d8016060c3d0a6d9e7ab0acc3f00)).1
private def s111 : State := .scan 1432244025 2747761291 47 3
private def z111 : Certificate := (decode 4096 (inflate 121 0x3030c5c2bc9d1851aea5a2fcec181baacf555589f5b280378783061752f97e760642a7c9eacaac60f0183795a2f6ea1a77805733dba830652530c14f72cf060064c4028d755555acf6ea03a899b9061e17f3db0c01113d555723f3b0f1e2e0379be0456839bcacc7f119d3c3c1e5ac60c36ac08ae4777670f5019a37954b033aa958c61e3d4ad49)).1
private def s112 : State := .scan 1432244025 2747761291 37 3
private def z112 : Certificate := (decode 4096 (inflate 178 0x2efffdc2300c88d6a63aac3c9fcc7aacf0cab7e71862c006c7c779b7d9dccd87988316d9eee67c2fb38892c70013490c41bcaa992ad436430494072c31c5862817555556008ac323237acab24d23d12b062ea992b01edd430dd1e0d704543c1b61fceaacd7b99af40384f13c11699e16b5290f58610bc57e8d8d0cd4ebb9fccb64362363301857bc22d01ee59a8d4c7b1a9d773c0cf581418bc2f77670791498c5a130fe91eb4ef6bf38c313791e218cf5821f764f143002620146baa02ac18ed60aad2f9d8fa55)).1
private def s113 : State := .scan 125948925 245592974 43 2
private def z113 : Certificate := (decode 4096 (inflate 138 0xe875e60586cf3cb80f07970ec006de003c5c17afa650f7cab51e2ea83f55777f09fb6af68de84491e4bf6ea78798163e82fe0740b9d1931ec30e7d13952e29cc743a7ad5bdb773b7cf740bab4eaf37b7531b961d1f15106357208576bf89e16ee4fd302c75e3d7aad7776739679700f39dbef0ae6dac367d7879ec1eb85d555598fcec6f0f061e17fe581eb2cc0c5787aef80158c2e75e965cde1)).1
private def s114 : State := .scan 3221775 6271672 59 2
private def z114 : Certificate := (decode 4096 (inflate 105 0xc31833cf1d037c8f505715f91ae75e3c2ddc9fa1e5cf0555a2dee6679b3ebc3cf65aad7615b8fcec6367d7879ecb56f608d9b6c2a3519f78f69e62d9335c6c367d7879ec7ad2cac277733f02c367d78780fa59598fe29d30eae3da59d364cc8bd0c306f89958cc608db7a02b30f07b97134c3cc7b02)).1
private def s115 : State := .scan 74925 142538 53 3
private def z115 : Certificate := (decode 4096 (inflate 114 0x62e31e1822a069f44cb81f5dc58306f801be0098ded62bd75acbc2fc8c94c1e394c81ae07e7633af302c3679e5d50370592fe3c78baa02c33c3cdaa563787a929801c31867a80ab00c31752acf4ab8dcbc6f1f6657add4947ffd9f00433cdaa9bd0a61829e79b54b0f6ea16500c67a96532ef0f570cebc7a999e78058bbcdf00)).1
private def s116 : State := .power 2025 3751 37 1 3
private def z116 : Certificate := (decode 4096 (inflate 153 0x1971d61e28ca043a20c6839be085c2faec0c78abf9d82bda79ab65bd1e3d6969ec7f50d1b286f50ad5c2ca0060c6ae1806eab3d2ae53ff6a959ea5bcc16532f776318f17a065021d909f5dcb05f5dc3aafe760af69e6ad972418f5a5a663c18b001b1f1de6df6760f80419994e664b83110636923b0d63007bf042b9dfc567d05eae16ab5bc079828215cefe21fc010d586345370c09f52d136d31f79bd035783dba9e181be0466330f954ab)).1
private def s117 : State := .scan 3404025 6462973 43 3
private def z117 : Certificate := (decode 4096 (inflate 181 0x10933ac062ea78590dfa2563339dbe3c59d1e78baaf01e03679e0df2a2b80ee41eb5bcd8181d79e1e2e74f4155c2f6ea61e2e173af2d603b8555723f3b18e0f579c8deaaf8bf2f1e2e173af2d6036ad2cd9b23dfd1e2e173af2d75968590df6e785fe925637db9e17f8fab0f2e63d5662edeae1650714dc30216deaaad47e76304ba29191bc0d588f6ea6f38f173a7a02b03030f00b30c3cdaa5879f44ac6366061e72f1bc0556776ea6f38f173a7a3ec14f738aa5606bac62bdef9651e78bfe015819759e956336ca3cad82)).1
private def s118 : State := .scan 87075 165044 47 3
private def z118 : Certificate := (decode 4096 (inflate 94 0xd58ce3c0c3df2b033938059b0dabfe330f2ce874f5fcf03da59743ebb18bbfff700f68956037b999e2e75e57a00615e1e5d4ab1ba3c7a55ff198187863a1863b5560f74c5631fd37a3d80158c11ac02ac62e75e1e5d501ce3d4df004c1edac60ea265d67a66bbcdf00)).1
private def s119 : State := .scan 2025 3751 29 4
private def z119 : Certificate := (decode 4096 (inflate 121 0x36f1bdd4b33c2fd3c3740c7b330ae942830060348a0f0bf3c7663b4e980efb7d8531f4fc7618fdee63b0062b8694fbb99ae0a2d97cbebe45524f4284cfa27c22b1469c78064c2235a98eaa8203cc4a8accbb909e9266b907f429b65bcd9ed946480df004c019eeaa5987ab856331f4c28feb330f03747830df004db3caa5947f59563171b553313)).1
private def s120 : State := .scan 2025 3751 19 4
private def z120 : Certificate := (decode 4096 (inflate 226 0x715a62a9747d6ca7ab1f4853780678a10c18c0780ab0639706bf608d8a7065c0c65faa95eef6ea01e6d52b2dfc467403ce3bea85703fbe08b4cf0b5a94c3a6953c1448b4e7b6d4f996c86c46c660fe66ee920c5c65eb4b891794f6d87a7dab045abed62e7403c1bc186f40558c07f555747d6ca650c3170af062ea80b6dba9863a35c0378f0f01e0c889e2ac6f91354ac7da742a223d8015d3b4e9e18fd206f9d856caf7b9863c189745233967af542b4e1800381fd8db7a64ad05d921230607c275359f44e085b73db6a606a86db08c6f9c7e0aac9d46ebf2c1bd8557698b601560143aac7b124653a621e552e03edd4ebe954db6ea6186f536f88fa55)).1
private def s121 : State := .scan 2025 3751 17 4
private def z121 : Certificate := (decode 4096 (inflate 39 0x3c0c2bcae1bae56e618057806784441e0d70a00c2e1efc10b4977dac760177547d5adf3b1bc3c3f2a9dae47d)).1
private def s122 : State := .scan 2648143125 5280148874 601 2
private def z122 : Certificate := (decode 4096 (inflate 112 0x1c8237790045ebe7a992bd3397999825d20c64ac067a993453fa3fc5d8c0c3984a181d6992b5d397d9da73d208dde400c033c7e64f24fe8e372dc35f25d20c64adeb066c8fddd1506542d39e9046ef200607520c60035a73d208dde400c78fcca2a00dfc27edabc17540603940c3eda25600e293e8016060c09f1be2706)).1
private def s123 : State := .scan 2823710625 5628290558 607 2
private def z123 : Certificate := (decode 4096 (inflate 93 0x11ab663aa169cf482377900300df5b4066aa3428ae7a70838742687331bd8610b0dc83223eaaeefe13f6d58187b02832021feaaeefe13f6d5e02111506542d39e9046ef21e80cc95600aeefe13f6067c7ab099c61a1f149f5dcac0301ca06061efa00c3a63033cab06)).1
private def s124 : State := .scan 2823710625 5628290558 463 2
private def z124 : Certificate := (decode 4096 (inflate 121 0x1e48be1dbd05578972e18034cd873094303c917a62aa64f34fbdef33f035a73d208dde40117af830c7d1831849f6d0043c31840c4aeacc097438072831c5862bda7c18ac847faee2d8ea85a73d208dde40117af830df5b5f0fddd1796c7ba10f0c610312bab3025d0e01ca3a95b3f23eda60c6da3a10f0c610312bab3025d0e018053d665587e0106)).1
private def s125 : State := .scan 3087061875 6150503084 593 2
private def z125 : Certificate := (decode 4096 (inflate 95 0x48bb534a9c32757c187cbb41830baab3c30058231dd9b862d3763030e603da5c18b10c95c47d55ddfc27ec0cf8c1a3400a9c32757c187c80606a4ca8b107988022b9e9c20e1c181bc0664acc6ceaf830f91eb4ec083862d326ea4110c0c99980610a6f556f8303d8f4ab06)).1
private def s126 : State := .scan 3087061875 6150503084 487 2
private def z126 : Certificate := (decode 4096 (inflate 100 0x91426e920c5c660f3496e1af92e906325603e96038ee83fb750d2c0600215dc9343e192b88faabbbf84fdb57b46f47f8e0001de31dd3c4c429138c343c19a4f3fce3f32e1803b92687c325711f55777f09fb6ae31f1e11620f1bba483171983cd25b86be4ba418c0c68accac959f4ab2a)).1
private def s127 : State := .scan 3262629375 6498644768 571 2
private def z127 : Certificate := (decode 4096 (inflate 101 0x118b9da3a10f0c610312bab3025d0ec059957189074f1310a44e30d0f8a4fa27064046ad98ea85a73d208d9be27064066aa3428ae7a7083870606f01842c3720c88faabbbf84987bf2a4043fd55ddfc24df2a88cf22b9e9c20c0d5c8216244039c6198f6156428060300a7a3eab00a3cab06)).1
private def s128 : State := .scan 3262629375 6498644768 463 2
private def z128 : Certificate := (decode 4096 (inflate 119 0xe9b9bba483171983cd25b86be4ba418c9580e566146baaab245a01ec8600c45215b39049b371ab663aa169cf48237790045ebf8082c9164ef7bde67e0083c1e5378b0463bb370c5a6ec6061cc250cf80448ac008c5cf0b09cd5468515cf4e1070e84d0c00617547e65086041e5378b0463bb370c5a6ec6061cc0028f80708ac0303036b92a)).1
private def s129 : State := .scan 3262629375 6498644768 367 2
private def z129 : Certificate := (decode 4096 (inflate 112 0x187db57b492eeec6067ad2e0c5d59d3a13278cc1e692dc35f25d20c64ac07d2d68306f019970d787f6ea1b3d73b47421e18c20625756604ba1c039418e2d629f156246847db6172f9343e192b88faabbbf84fdb57b492e4c6f03922b0c3970642a6785ad4a61d34a9c32757c187cbb50bfc45a1ac61ed3e246c07db5bf2a)).1
private def s130 : State := .scan 3525980625 7020857294 523 2
private def z130 : Certificate := (decode 4096 (inflate 99 0x426e918b9da3a10f0c610312bab30183a6e118267dc9343e192b88faabbbf84f52b680ba462e768e843c31840c4ae0e37b32c2e260c774f1310a44e11f008320e7b20c5c660f3460a1e3f0558033171983cd19e5582183171983cd19f042c50a1b0f0c07ab31787cf8aa560c0cdab06)).1
private def s131 : State := .scan 3525980625 7020857294 433 2
private def z131 : Certificate := (decode 4096 (inflate 94 0x3d1fbc774f1310a44e30d0f06693ce18a3b0e7d2a893acfebb960327260fe66ee920c5c660f3496e1af92e906325603d14178f070343a751083c1e5378b0463bb370c5a6ec6061cc250c01bc7e0b24560c27fbcfde3ba7898852271868783349e79f53e25799f9f62704)).1
private def s132 : State := .scan 3525980625 7020857294 337 2
private def z132 : Certificate := (decode 4096 (inflate 100 0x180625756604ba1c039418e2da8d700f45665b29ec80c88ccd8dd3c4c429138c343c19a4f38628fa9d7060df028915c90ff5de20010aee49a1f0c95c47d55ddfc27edabda49727d682c917407b2180c10ad66e615dc9343e192b88faabbbf84fdb57b492c703d1f82c91e6bf6ea01bf2a)).1
private def s133 : State := .scan 4052683125 8065282346 433 2
private def z133 : Certificate := (decode 4096 (inflate 98 0x22363307f337749062e33079a4b70cc033c0e48b0d64840d0e9d4420f0794de2c118eecc2935b2c18181e08b4cf0b5a94c3a695386060cf1fb32c26914856ce4126cdc6ad83037d2e0c8696030010aee49a1e0c31b5654809451ae8061ef56671dad0c57b4f2b00c0d69ae15ab906)).1
private def s134 : State := .scan 4052683125 8065282346 337 2
private def z134 : Certificate := (decode 4096 (inflate 106 0x6068b4cf0b5a94c3a6953864eaf830f976a17f88b436f6615ecaa245c7bdb6a738a57822d33c2d6a530e9a54e193abe0c3e5da85fe22d0d630f60d123797ddd8a007f7c11699e16b529874d2a70c9d5f061f2ed42f052a89264febbb4c5a75f985eb3730aee49a1f0c95c47d55ddfc24df0489201bf2a)).1
private def s135 : State := .scan 4140466875 8239353188 429 2
private def z135 : Certificate := (decode 4096 (inflate 84 0xc4ebf30bd66e615dc9343e192b88faa146175491593a8ce5a590cb2dcf0b09cd544c780b32c24e60fe66ee920c5c669961842c26914856ce4126cdc680780e1c52141899e16b431d37540118b9b00cf555800ee6c037d2cc10a679be0106)).1
private def s136 : State := .scan 4140466875 8239353188 337 2
private def z136 : Certificate := (decode 4096 (inflate 107 0x42f59b9857724d0f864ae23eaaeefe13f6d5ed24b931bc066524560eec80c88c8a0ffa01c5215b39049b371ab663aa169cf48237790045ebe0cea41a24576ad3a13273018321c8aa49e8509ba462e768e843c31840c4aeacc060e9a5512436d25fc8aa49e8509ba462e768e843c31840c061eb02891869304)).1
private def s137 : State := .scan 4579385625 9109707398 397 2
private def z137 : Certificate := (decode 4096 (inflate 80 0x34628915c97a3f78ee9e2463a68921b692fe45524f4284dd23173b4531556655e5a2919cb4b21965b9e1612deb0c225d3f8586217acdcc2bb8063d4216127307f3373e89ca90d28306b3730a8537b4eb0604565006c1202b906)).1
private def s138 : State := .scan 4842736875 9631919924 367 2
private def z138 : Certificate := (decode 4096 (inflate 85 0x109ccc628915c97a3f78ee9e2462817556648ac84c9cc060c8722a927a1426e918b9da07a55e121b692fe45524f4284dd2303da5c1b0d15c97a3f6378fc21593a8ce5a590cb29ea64b093983f9276f47e0aab9f80181158b005d55561cdf0506)).1
private def s139 : State := .scan 4930520625 9805990766 367 2
private def z139 : Certificate := (decode 4096 (inflate 76 0x84e6631448ae4bd1fbc774e460c9f44e2460974fed90d88d8cc1fccddd00d4c80d9959bf86c46c660fe66e7d028318237c4f045a671760a35d5c3960327260fe307fd04d67a003a6ea8600d969f861eb022b4fa272a)).1
private def s140 : State := .scan 14630625 29011807 367 3
private def z140 : Certificate := (decode 4096 (inflate 103 0x1822b38407f7c11699c5d82bda5c18b060300c21915c97a003fe9561a2b92f40f654581849cc73f01eaccf618ae5b44ac184fcf4b78fcc960608ace30d2983fe807ab33c7e0aac037a40df3b0cba7f0b9f402220f2a960c6d5ea86256039bfe8f559564e86eab06bbe96588a429ed822b032b904)).1
private def s141 : State := .scan 14630625 29011807 313 3
private def z141 : Certificate := (decode 4096 (inflate 122 0x61d9f4c3a751083c1e5378b0463bb370c5a6ec6061cc250c01bc2248bc57e8ebfe9874ea210783ca6f1608c7766e18b4dd8c0c3984a1bd1f9971ce59701c2e69998c5122b92f47ef1dd3c4c4291384033e2704891ed3eeec507f43d5a6863d7c8aa49e8509ba462e768e843c31840c4ae0e3799491602fd1c64185f81ab001513f47d590d60a1dab4f)).1
private def s142 : State := .scan 14630625 29011807 277 3
private def z142 : Certificate := (decode 4096 (inflate 137 0x15d187cbb50bfc45a1ba5c90306149ada747eee8b8326318b9da3a10f0c610312bab3025d0e01ca0c716d4543c312560fddcc300437f78ee9e2621489c61a1e0cd279c3147d4d43050489160074e5fddcb0600c00e2926cdc6ad98ea85a73d208dde40117afdf72461efc12246e07db5812c86596e78584e6aa3428ae7a7083874268733184337018019ea65245f3bdee617d555601801835eb02)).1
private def s143 : State := .scan 14630625 29011807 211 3
private def z143 : Certificate := (decode 4096 (inflate 178 0x2621e0dc5c18374300d8e80a8d403d01580dec830d650e6630866e3ef45079560c565e3fd7714a3862692dc35f25d20c64ac07d29e30f01666c27f4715ed4d2a70c9d5f061f2ed42ff11686decdf13e12e87eee8ac2ac118eecdc3169bb181873094303c917a647e6508571472e180301e935b2b8069c00cf9e0df281837a9ade5a2dec8008598fa25975d3a1ac145e0a54571ddb6a307988783717060c0191ad6e1e1663d0ca8ea2fb6b0270838742687331843371f7a2800c2bdad95d18ff5d83fa3043067cfb04)).1
private def s144 : State := .scan 14630625 29011807 157 3
private def z144 : Certificate := (decode 4096 (inflate 184 0x63a19e134783022a015e005c71760af2b4374787b66f00dc541ae03c181877c183c5c0c307878307ab0c91c2bf6ea0c300d700dd07073c1be7e0f8a42836c0ca4803727879e1e2e14603c02bc853780e86060f00d1807878183078b9e65247a2fdba9eac5c0070b61e28f060300dd00de060c0c2e15e0c0183c8dc9cde00003027d00378beda0c8d463a257693fd773d85fe22d0d63784fecfb698214efd0c48f09f77305c60030af0619486b050e83963c180c037805790b8b8c324615ed3cbacba70cdeb02831688f6d6301dab4f)).1
private def s145 : State := .scan 1633618125 3240061286 211 2
private def z145 : Certificate := (decode 4096 (inflate 85 0xc8d6b7c788e07f7c00f80708e41f77303b9a8ebf176de9a4d6cc01f774d5819fddd97cb83883187b5b2c41e151ad6f8e403033c7e64b00c45f0f27f357254560c6b7c606a647e0aac9e4640127634fa971199c8e9903560c000de5583cdf06)).1
private def s146 : State := .scan 1633618125 3240061286 157 2
private def z146 : Certificate := (decode 4096 (inflate 116 0x86c9e8509ba462e768e843c31840c4aeacc097438072831c5b51ae01da65860ae56e24587bdb66d4af045a6785ad4a61d34a9c32757c187cbb50bfc45a1b7b37c4e0d125e9fd775878a303109a44528f2e8a4672d2c86596e78584e6aa2633d55648bf27e8de2860049fcd0eedc1ff4038a42b67209349d9f00891658f726f01dab4f)).1
private def s147 : State := .scan 1794301875 3553615604 163 2
private def z147 : Certificate := (decode 4096 (inflate 97 0x60d4ebb9fccb64362363301853d1fb32bd077e71b1d186092c9ad1f78546775998c4afa95b3cafd7607460f1ee86f76eecbe50c1beef063d2fd761e66b80301e0c30e1b7197ea3ae3037c020c56ecc1feba5907c6551e939828d7b8d0cf43043042b3231daab00dd6618f7fd2a)).1
private def s148 : State := .scan 1954985625 3867169922 157 2
private def z148 : Certificate := (decode 4096 (inflate 116 0x305fcf11087c3635adf1c806067aac216a5f6ea0c1e03679e5c125935a3ef0a8cc50f503842b92fa30354292e2a750c300603c7d56f9bf203714c80aadb37e4607afe0740b9d1931ec6a75c7a80c21600c18a076aab18a79e03c07832235a98eaa98aa992ac0cf54db00013592c9a5dd682ac0070b9281a9903564667e3d2a96f3104)).1
private def s149 : State := .scan 1954985625 3867169922 103 2
private def z149 : Certificate := (decode 4096 (inflate 97 0x10d185e40117afdf72540f780f2d079b8c2150bc8d7e7830a8980c1270186229260c4b0c606943021b1dfd424013d9e0c0313088cc3a95ba929c7eee679e5c10cf1e2381fdf045a678595d72245738d3b9c008837a02cbf698c3770185c65fa8ebf16a93ebbc18b06f7731dab4f)).1
private def s150 : State := .scan 2597720625 5121387194 107 2
private def z150 : Certificate := (decode 4096 (inflate 126 0x193088d6a630e6f69d785f6ea6d8018b001b1f1de6e8a0aad33bdccc0067dbb9dbe7ba05c15e83c5d83a6951651eee8ec261fd2b7cd58c1e992e43edd4c00e1311a3d800d8f60af654b0a737a452c31c5b167a82aac628fb773b7cf740b80f50556062ce8f3c5d5780f3d555581971b1f417f03d562f258e07a06ac60791bd1f59db06f01563181e7bd0a3e0104)).1
private def s151 : State := .scan 26780625 52259053 107 3
private def z151 : Certificate := (decode 4096 (inflate 94 0x2a1efa3c261f2b30a35d559564de20c67ac08c18ec12187b044db0245449741e470c0c07a3f0555c1ef915061be048030a7954ac031e958f5a799801f084c3e7d4b2b180c129037ce3eac6f4f67c552b18f295c2c0c5de55ff15806188a6019f134c4aded5c2ce81eb4b)).1
private def s152 : State := .scan 26780625 52259053 101 3
private def z152 : Certificate := (decode 4096 (inflate 160 0xb7cd64b26970c5d5a75e17dbb4a036c619b8064c2232bae4a9114e98ce10707f23006f61558022b0cdc0f69e5883f91bd03564299e6f80410cd0adc0326111ad4c61cde992ad337e5e41fc934a0c3214de992e13edd4c00f7c78b3a3cf1755e03c06cf3c1818c1e554c9741f6ea0e892e83c8e181887457ad325e07dba98a24ba0f23860600d3e80754de07461e2ce8f3c5d5780fbb96063b00f3c3967b6ac08ac0cbd6bcf7d1304c700ac600c74c9b6ac10ced5)).1
private def s153 : State := .scan 26780625 52259053 83 3
private def z153 : Certificate := (decode 4096 (inflate 182 0x307837832738f8ef36fb3b3d4c95a577bc46b5e49a507dd1c0f40664ac53e8e2347b001b1f1de6830df13951847ebb9151ec006c7c779b4c80cc9610f0048669418675a0b17cd500df4f8f002b89e842cc003d3427ddcc3d55043d55620fdbb4a004866941f74703caa9935bda18b14ba0f2386062770df9cc9600c8549638009a48620de8fc155722a3d800d8f60a376b055843c01219a0f696808e80cf501618676b32563023b31ec6a43caa82ac1bedd4c302fe787ba021f0d8d6b7c7201819eab085715dee637a958fb00)).1
private def s154 : State := .scan 26780625 52259053 67 3
private def z154 : Certificate := (decode 4096 (inflate 120 0xdf5ac012300426e918b9da3a10f0c610312bab3025d0e01ca0c716d46b807699618019f2e8d6e24ff3faec799571c2fc788e07f7c11699e165782891ec3eee970026be3c4703fbe08b000df13e11608efb593f6ee69d93dd02800063581b48d42a34188c7040d38401822b0e85832630793b03b4c000583052a893313f7267b54ac677731d3f00)).1
private def s155 : State := .scan 26780625 52259053 43 3
private def z155 : Certificate := (decode 4096 (inflate 149 0x746180f00c88819e03c18185c1bf3c3c0c28747eac3d6f6f00cf063943c2420f06b85001e0c1eab3245e31ec86f7e1fd77313c035c28c0180e6ade01c8036c7433c76b32637b4c11d035ea2a0d700de3c3c07833591a19e60f21f7745e1e03bee895947f8a1a45a12b07a3f085701dee667859f4129bc58231dd9b862d3763030e6128607922f879ad423137184b0c0609a4740d0ac80023433d0d48b2c3a70fe045e6faec3f13)).1
private def s156 : State := .scan 1575298125 3127794098 277 2
private def z156 : Certificate := (decode 4096 (inflate 78 0xc728a2d97cbebe4551829e554ca10b09a4ee678984d2229479745233963d406cd1701c2fc788e064733498321819d7e2eda583780c2160c0b67176c7a992b001e68751062bd95202a38830a7a06ac9b860cf0397033052a)).1
private def s157 : State := .scan 1575298125 3127794098 211 2
private def z157 : Certificate := (decode 4096 (inflate 86 0x31c0fef822d33c2d6a530e9a54e193abe0c3e5a282c91642fd1ecf15ebe45524f4284dd23173b47421e18037cec324568cec86383d97cbebe45524f4284dd2312037c4e247f0fbba2f0fa3d8e1519dd66631448ae4a87371e957845650d38fb04)).1
private def s158 : State := .scan 1575298125 3127794098 163 2
private def z158 : Certificate := (decode 4096 (inflate 121 0x3b1c383114c6c2f3befa3c9f238f8780e40000c5f31b34a30327919867e64e0083c6e50c0e0c700d2890c56506030baa03089271c9a7f6ea7ab12f9343e192b88faabbbf84fdb57b492eeec70e0c4531b0bcefbe8f27c8e3d9f00a919c1f6d3c30c0714856ce4126cdc6ad98ea85a73d208dde40117afdf72540f783eef06891d9beee679e03f4f)).1
private def s159 : State := .scan 71569625625 141820769233 151 2
private def z159 : Certificate := (decode 4096 (inflate 93 0x1488a1ea06bd67e8e33bacc81bc25754d3a1746d2c821b9d870de3f325620ec80ce6df67733c4c27a9066753a21c1fae96410d96f7e0c765faec0119f76eecb0b6f2aa11356067f77650c1be012a3042a5b1e0c4c0c287aaaae2d3cb019eb2ac180331ede81ac2b906)).1
private def s160 : State := .scan 1830751875 3621656324 157 2
private def z160 : Certificate := (decode 4096 (inflate 121 0x147dd51f5a98eab0f27f301a7d4f831997ebb030f01f7547d6a63aac3c9ea30a6f56610ad4be8c193030ff8ac4bb945adec3d12ac0b7e4018e18180f40d669f6ea6186de3db01e03c7ba1bddbb07c020c7b1faec01600f40566197780d80f390c421f0d8d4f1bd01992c0c180599e00c078f4779a0cea410c10d8ef34f555564667e3d2a96f3104)).1
private def s161 : State := .scan 1830751875 3621656324 103 2
private def z161 : Certificate := (decode 4096 (inflate 100 0xc4ac07d2d6e1f071b878022206904de4718a23021d15dd766708087dbe2b0c9a5364329064e4c73c0063581b48d42a34188c7040c015ef0aa457213fd7775400c39fccb64362363307f33774035323fc70265cf0f74018c029e552acdb7e465ebb1a9d773f996c1ed6cb46f7731dab4f)).1
private def s162 : State := .scan 2597113125 5103243002 83 2
private def z162 : Certificate := (decode 4096 (inflate 118 0x3a19a8d4c7b1a9c7b0f4306398fd771b88d1ec006c7c779b4c8fcc9d9ed3019f417ab85aad6f01e03eea8f3d4c95641b206220c6d24761ac69c3aa3f057f5f91967d05eae16ab5bc079828215ceeee9a4740db1866e3e30476dc8f1efa3e2a20c69f4020898018f32aefca3cdab022b00e892e7ac08cd180c0c5d501563780eb30db6dab04)).1
private def s163 : State := .scan 42575625 82310371 73 3
private def z163 : Certificate := (decode 4096 (inflate 126 0xe8fa8432532c31c5862817569d66bf3b180610e8831b48c146baa0ab65f9d8c0675e5ac0770781ef943c7af570ec3a3b051f772b18eea80b3e81e6d5a5958183087441bd59599e00115c1158c00c7aaf69e561e01a2d1900455eb022b06233eff895830de8facc00189ad323eb08e8c0f5016f2a9571b30a35d4ac631edbcab0f335d4ab00af4b6d6318f4df02)).1
private def s164 : State := .scan 42575625 82310371 53 3
private def z164 : Certificate := (decode 4096 (inflate 155 0x30cebcc0b0283eeddd97ca1837dde0c7a5faee8230064c2235a98eab0f27635260c5b67bba6a00636923b0dcd46a6201d34a8b60f7730e8f0987f481f772c4b0c71618af6966085494306f81160c6d5951603ebb181bedd35f1e226c8f2aca8e61f77670192283f92694186429bcaa992ada3649cb1b491d86e6a353107956545621db642008e81b620c37ddd0d0c8df50ada282ab1bc63679e2f51dddd97cbeb851be015b2d3bdddcacc23c7b82)).1
private def s165 : State := .scan 42575625 82310371 43 3
private def z165 : Certificate := (decode 4096 (inflate 128 0x1e433a50a0c0180d2283c2fcf1d98ed3a603be830c3b5922c567973cbe954ccb219d1e0f06732d806eb41578cf7bd00013592c9ad1f78546775993d5578635b21824b73dc0326111ad4c7554c842b14fa38549638009a486210f86c6b4532717b40773dc0326111ad4c61cde8fcca2b3f8e00269218833cab04304c40134908c57b4f8f00060de80b3e0c5763f88fa55)).1
private def s166 : State := .power 50625 94501 29 2 3
private def z166 : Certificate := (decode 4096 (inflate 187 0xdd1e3c31b0cf0630603e04d9b943c1e0d704541f113d3bac8630607ac2ac033c223281bc05f564a060158af6ea1866d5a5a1a58189ae08e3b2988307b00430de06ab960327cbd2b3d60866784840c1e0c4e86e80ac41c6e8f9edeac01e019e0c0c15e03e0e78b4e50306171b0e6007c3441bc188b8f23203619e0c0f5a7c1a24646fbb98fa01830237a4a180cf505570f1fedd41c2f3b3c8646ee260ee863681861c36810c600024d4d8bd0629290048c19ac6046e0fd4adc48ae083fbb997822c83ddccf858f262014fd6574bf3b1bd54ab)).1
private def s167 : State := .scan 5632486875 11261495168 4133 1
private def z167 : Certificate := (decode 4096 (inflate 102 0xc0c08e0029b5af85ce212d400006018be45c06069450a130f000622f0731830010c8480c072099c363b0984cfc0018970023600a2c43ce008c01a510a18032911885d5a3b0db7b01812c8643c0000938c1817ca6cd66618885c4193c61802670fed4d2354d98833b33f84b03b3988344aa552)).1
private def s168 : State := .scan 58066875 114913216 181 2
private def z168 : Certificate := (decode 4096 (inflate 118 0xde03605fcf1c9e5079e2e7d000d9e7970562ea8f1ec0a0c685faec0e8c7ba05c15e1e655c7ca3c5fc1e0173af1e194c141906009a486210f86c6b5a3d83165780301b3f03afca1ef38f03c03c7b2a30065de3ccab8f9478bf87a0ab088d6a630e63d855637404964d2e1bd5558c0fab7ab2b30c5639c1e3d40d580060e98b280ea26f4304)).1
private def s169 : State := .scan 58066875 114913216 151 2
private def z169 : Certificate := (decode 4096 (inflate 124 0xac7383d95700f2d60363a0dbc78785eae16e3c5ab7b58af0f3456677fb419c9e5079e2e7d000d9e7970562ea8f07e51e2e173a1d07af3c3dd5566572df46cfc0ebf287bce3c0f00fbaa01e2e0b58f2b16743a783c1eb0f0deb64a0fbb7765f2860cf61842ccbedd4c062770db8cbf51d7aeb057b4b8322a9cc00363e3bcdbecee67899f40a0c785faec6fd1)).1
private def s170 : State := .scan 58066875 114913216 107 2
private def z170 : Certificate := (decode 4096 (inflate 128 0x8718c19ae01da65860066364f11a27c29b6033c7e65085895efcbc1831ba7898852271868783349e70c51f53aeab80060c08bc4679150641e1d90a3b1e3f66923943ef73300d8c3cc0b0d9e0f03e81e3b007dd502e173a1d3c3c079e006c741f28f0f03c73a418b8cc1e692d43aaa0b2456acec91ae2edbd30e9d4420f0794de2c11885b7aab245794efc8f3c0f5eb4b)).1
private def s171 : State := .scan 58066875 114913216 97 2
private def z171 : Certificate := (decode 4096 (inflate 161 0xfecc329a06854ba190baf80221090030229b8999839f0ac5d8a139d034cc30c399b0c073841cf20f1706428072bc786007140044616c6a80029a30064440d0a004bc01273181a501863baa3f329249248d24be5cf6c301c800018be6366946064f2330cfcc9c01078dca181c18e01a51218aca0c06084e661d378ac286000b4000617b9280e4c00b47e270800c00e772b01c8001428800c0d208cc828e03910024317d9c32c11400baab3249249248b121e5cfa55)).1
private def s172 : State := .scan 2638119375 5210407136 103 2
private def z172 : Certificate := (decode 4096 (inflate 131 0xea7ccb64362363307f337749062e334cacf1c6997e5ccebd07fae96410dcec386f55842e4bedd4018382c36ac08ae4bb900e38009a4846f555ba7dba9b60b8c3d6ab5bc0793088d6a63aa7ac18f23f5d81b02c7d05fc0e808d4c7b0c39f402545771bed62e098c58628f81158c15f061be265940a018d5c2ca303d7f9446a62015ef541e197780269211bd559f4dc033e012a)).1
private def s173 : State := .scan 4926268125 9846248192 1687 1
private def z173 : Certificate := (decode 4096 (inflate 103 0x6a4072b83c2bb5340c0180d338398efb568b003730784c8612188b8324003c9d0a530c8dca2a114004843116187c801b983cb8192286456453c8ace1060c004f0601885cbc00188680e600399c664c6383c723018d5ed25f100c4de12c0034600d69940c21f4da3c2c191b83c3867d19544aa552)).1
private def s174 : State := .scan 67483125 133057408 113 2
private def z174 : Certificate := (decode 4096 (inflate 120 0x304866941f76ec0606c1418b2cff16fb02c7d05fc0e8173af39c074787bfecf3df4654761faec187879c3fa56f9ac940d4c554c97a1f6ea6062efca42a4b1c004d2431067956545761dc8f1ffce0f32aefb51e03c7b6f2aa0aab030f2f5afaf00d9f77305c2d56b780f1eb4f404761ac603d6558c0f231e06cce831b04661872cf7a12b0f4ab04)).1
private def s175 : State := .scan 67483125 133057408 89 2
private def z175 : Certificate := (decode 4096 (inflate 109 0x30a9f32d90d88d8cc1fccddd2418b18af69f12451fd763078a3c3dff679e079ec79b00f0f03ddc3298161b3c1e07d03c7600fbaa3e275b2b1eedac6f76eecbe5c1c418cf5ad95d37723c5fcf1c9e5079e2e7d000d9e7970562ea8f07e51e2e1d85de0c5957bba2b8f8ef36fb3b99e2430f581418d8bf5d8dd3f13)).1
private def s176 : State := .scan 3466749375 6825240224 97 2
private def z176 : Certificate := (decode 4096 (inflate 119 0xf7cf740b82bd07fae943d01842d53edd41d1ec006c7c76413e80410ae53b9065c6c7d05fc0e8173a3263d8b052654c4a74b0c716c5f05806799373da6f01c262347b001b1f1d033d6545611dc80067479e3ff9c1e655df6a3de620880c8c468f6003573aa60304a658638b0c51f042ce8062e3b80f5df0241dbab85819b1d54b07aa62b904)).1
private def s177 : State := .scan 4408374375 8657803616 73 2
private def z177 : Certificate := (decode 4096 (inflate 129 0x3ce3ce3bcdbecee678984c4660f5a7c18ac6b7dac5c0608ec37351a98f61873e804a8e23f5d8c2192e83c8e18189dc3433b5993e3da60378f32aefca5eb5f5e01b7b4ead77b750111a24ba0f23861eb4eab6dbdccc301e73b7c78b3a3cf1755eed60aab4de8e6f23c44967c558218f64de000c23a06f90f6ee98018f32aef0f0f5d503918051aea80b33f15c333cdab04)).1
private def s178 : State := .scan 1569375 3024032 67 3
private def z178 : Certificate := (decode 4096 (inflate 127 0x578300f1e655df94bd6bcf3b582aadd6f731b0c32efbaa02cfa0bd37a0abf1f9d8c0c367d7879ecb53dd7b772b185cebcb580d9f0230af2d60367c4cac6fbaa030458378f01f00333cd9aeaacacfe83361b3ebc3cf60f5df4f2b29fc418af5d500f36ac08b2874f5fcf01e8fac1bdcb2a965796b5530cf6d637c08b0f06055cdf002b180cebd752cdbd0159878df13)).1
private def s179 : State := .scan 1569375 3024032 53 3
private def z179 : Certificate := (decode 4096 (inflate 137 0x17631d78789dccf1309a44528f2e8a4672d2c86594f5245e23dee674fc0558c75e57ad478b730e1b7197ea2447a80c21769f6ea7862e3b85aad6f01e4c2235a1bc0664f4f68f019318b4261fd2019eb4eae77b7530189bc8f11259f156085f2faec60315e5ac0770781ef943c7ac10e3b2abd42192903784b28cb580ee0f0e5d3cb0306042e4b3ea5a6d810e18a3e0498018f4cfa68226d8fa1)).1
private def s180 : State := .scan 1569375 3024032 43 3
private def z180 : Certificate := (decode 4096 (inflate 155 0xf0f4bc1f9d8ccf746632172194ca2411007baa03325b82f2e3c1806217acdcc2bb92687c325711f55777f09fb6af6925ddd8c0cf5a7c1a246a6ff897f00346c9e6c3064440d260058a2f2d404440d0a95f660ec1a54a40000b8980072818544612fb64667e00604d291abd14ca11247703efcef007a3f78ee9e2621489c61a1e0cd279c3147d4ebaae07aac2248e55fb751faaa647d720f7b998070b92c9a5c31755857e5f6ea607f027df88fa55)).1
private def s181 : State := .scan 1508169375 2909118784 43 3
private def z181 : Certificate := (decode 4096 (inflate 174 0xce9e1e7433b84607c275f90c19e3f085614efce395ebb9fccb6436236330187bf5b4c1fd760c9cc37351a98f6353ae0c0de3f08677b431629741e470c0c4ee1b0937c025460eec37351a988053d32c2c37351a98807fd044341e1b9a30af6965601c3698aa55830c2ea8fcc95c8f6ea05781837c01837201861e0dea64059af733018783741832929b60a78611d036c619b80603e27042bbdddd9c1e00eaf50860deaaab83b0c01113d40d87f3acb3c31674018c19391bc0d870d60ed557a256605ab4b)).1
private def s182 : State := .scan 3148723125 6187358474 83 2
private def z182 : Certificate := (decode 4096 (inflate 111 0x5b317c1fae96b9062e33fc537f24d283ee8e68a64b70fb75301bd79e1e3b00f3c396780f7b1e6c15eca8ae83b69832311a3d800d50a4f5407720cec0f1ffce0f32aefb51ef31043beca6f23c44963803cc410bcdf5d8dd000c98c5a130f95987bf042ca0066c7d05e99e3da598220c6839be045631b780eb30db6dab04)).1
private def s183 : State := .scan 80544375 158005672 67 2
private def z183 : Certificate := (decode 4096 (inflate 125 0x1beb5daaf4c75e5780e80bf9e01e1e07e0587caac1e5c2e7b0f0ceb7e7787830c177e52f5afaf002692118af6545621dc80d81d79e1e3b00f3c396180360a085d6faec60f3606075e7878ec03cf36ac10b65f5d830de3cf65ab7a1e3cbaac2b25f9d8df754059f417ab841558374f00ee0f03df287aeab0b35c280b3e82f4d5a596501675eed5861e7a9657b04)).1
private def s184 : State := .scan 1873125 3591038 59 3
private def z184 : Certificate := (decode 4096 (inflate 110 0xf6de01dc1e07be5562d70555badee636f72cf2e01e73b7c787bc155ecf6ea79e2e08dc85860f81158c1411bc05563019b79ea5977d2cb28c0c55fcf1d03785337297c29ecf581198786173af2d603b83c1eb4f2ba9ddccf3c3c18e874f5ff44b303078f6de552ac6f1f55878f6c7430f0795c2b18dbd0155ffd9f13)).1
private def s185 : State := .scan 1873125 3591038 43 3
private def z185 : Certificate := (decode 4096 (inflate 177 0x606b8ec1822b8bd76333c3c181f985eb3730aee49a1f0c95c47d55ddfc27edabda49726378fc2248de5fb7537cadf3c5c2e3ce0f078f078655df6e785fcf01eb760580f740562b1bd03a3c3d7a679edab0289288febb07e8596ee8bfd063fe331987953866e0193088d6a630e63c7e64ab04df979ffce0f32aefb51e03dcb86cf8ab2a58538f03ce76f8f167479e2eabc3d69d6abf3b1ed8e808d464011518baaaaccbf2028ac3001853d59563019f5e1e03e2658a29ea02cc33af1ea5606bac6e9eb0acc3f00)).1
private def s186 : State := .power 50625 94501 37 1 3
private def z186 : Certificate := (decode 4096 (inflate 109 0x63c06d8f1e8887a06ab2bb750d07034f8ddb2948f600588633e01fe2b19abd09fb6af6925ddd8e1c188a636179df7d1e4f91c7c3c072000062f98d9a518193c8cc33f3270041e3728601eaab08924915a59cb8f03109a44528f2e8a4672d2c86596e78584e6aa26301b56ef12431fd77ff63baa02af2f9d8deab)).1
private def s187 : State := .scan 3659326875 7164309812 59 2
private def z187 : Certificate := (decode 4096 (inflate 119 0x6aa8da5904373b0e19e620c572ddc8f6c0780f2d76a781823bbbb2c2dbd0384347da3c78ec03cf0e59e03decb3af2413e2aca9314e7baf32aefca5eb5f5e01b02930440538f0306042f23110375a0aba5f9d8c0630679e3a06f91ea0ae2bf2053d7f3c03c7995779eaaaacabd4018636ac08ac63baa02cebd7540e5deff8999e001d3158df77)).1
private def s188 : State := .scan 85100625 162825223 53 3
private def z188 : Certificate := (decode 4096 (inflate 105 0x3171832a10c94cb0c67a82ab55edd41d5fcf1d030dec2fcbf38e29b86042dbd555a8fcec3c853d9eb4b334323519f7c367d4f2b19ddd2e8a6e1813ea59f364f147c1eae6f8115819822caf0f3b007dd578f03d565743f3b1e3383c1e5adef03558787a98a4a3c7863678f4aa58bfc059e1879b54b798)).1
private def s189 : State := .scan 2176875 4158044 53 3
private def z189 : Certificate := (decode 4096 (inflate 128 0x1b58c0c6a2cde47201bc155c2f6ea6d9f755e3c2ddc96f1eac2dcb26f41f755e3c2dcf5a798b64f147d62bd7541b56965878060306f801651f022ca3cf1700f72cf2e03d5656c3f3b0f0df6e785fcf6de81aac86f733a3302c367c4cb0f17637a3ecc3033e13997ac090c069f15ab8661e6f6b15e1ec08ac7bce0f4aa561e3ccf501565783c7b6a9587bb5679edb798)).1
private def s190 : State := .scan 50625 94501 43 4
private def z190 : Certificate := (decode 4096 (inflate 181 0x10f8b4f8b41f5d8307a5bd0a019fd4ff26500c15e570ac6091c30313b86dc65fa803c0610ad33bdccc0c8831b491d86e6a81d4951a07ebb1ba3c32ef1e7b2d5bdb73d60869d93c51f755e3c2ddc96f785b2fb58b82372161800df4b2b182823061f44cc06e59ef428f330dd6f615987caa60853d9ea5bd0998187b8e9e0c1438e1ea06bc1f9d8f0c7434506f1f5581a92981ba0ed4c3c02ac780ceb2b76ab33c0cd8c7a6f2acf5015983ccc0c31b3e12de80aac0c7860e98b06fc02b3e96b5533f00c7552ac62e31e9bcb3df)).1
private def s191 : State := .scan 50625 94501 23 4
private def z191 : Certificate := (decode 4096 (inflate 180 0x78af1e2e060b850618c1179bebb0783272f08e9ea06ab25bdcc287433c2420f064fa96d9b6eb1bc1861805c28fa5a18193979e60ac186181f4ebc3eb651a3f6f0f9d8c87f8dd1e0c183c1bcaa5594dee660fba9563037998dafd5cdcae188a05524f4284dd23173b47421e18c20625756604ba1c039418e2c3147c020d12469fd763d3fc00aec777338fe552c0fd3cf1478bdaa5667aec1878e4832631684c3fa4033d69d5cef6ea7a33efa3e2863a682355f6b170a0c01216181e3eb08e8c2b8567ad3cac617d2a99b82)).1
private def s192 : State := .scan 50625 94501 17 4
private def z192 : Certificate := (decode 4096 (inflate 74 0x783c98807fc5e6faec603ce701d18033c00d8e80879e0610937e506281700dd0c0c0db01e0c143e19806171cbb298cae448acfda70fe96cdb91ed8678183050e8678484013e2e83ddd15eb415603f3b198ced5)).1
private def s193 : State := .scan 40840453125 81026423786 211 2
private def z193 : Certificate := (decode 4096 (inflate 93 0x145b2f97d63037c020c5728d3a2dadf1e2381250c5260c7a0fbba6b15866a75dcfe65b00c37aac217edf6ea021e06d561e4fe687062b9062c5f67733c4c262330a642186006055fafc5d58de111701c2fc606a6415590af187ac2b0605b0606f8995bb20c9f400df06)).1
private def s194 : State := .scan 44857546875 88867690604 163 2
private def z194 : Certificate := (decode 4096 (inflate 94 0x35dcfe65b21b11981850f55842f11ef788cb0c12fd475f8bb6c237a036659b7dba8087d6a63aac3c9fcd0ea275accb46fb763c00a2c421f0d8d6b7c720181be9f062c45a63d8d4ebb9e06ae418ad53ec6a75c181bcc96171a1cac02bd81162fa7a80aae7e0780ab2932a)).1
private def s195 : State := .scan 48874640625 96708957422 151 2
private def z195 : Certificate := (decode 4096 (inflate 88 0xec6a75dcfe65b21b11c059972df6ea023bcdbecee678984d22290d7ad6cd2bf5d8026b25935a3ef0a8ceeb327aaaf0c6b64304b83134a0fbb77659f44e0cfca75cc313b86dc65fa81ec1a3400a0fba3922cc757b307fab1bc31a85424df134033cab2a)).1
private def s196 : State := .scan 669515625 1306877803 97 3
private def z196 : Certificate := (decode 4096 (inflate 124 0x18f0c707fae96410dcee1180c037d6d8d4e8c800610fe95be6b25934b86f1f992bd8ef788caf491d86e6a3437d3ab26fe49a033ad05c2c358c015ed3d0d0786b1b05df82165c1210031b491d86e6a353100a7955325887dba868646e2347b001bc260eec358c07aaaae454761cfa048606065dbb582ac242008e81a403780ac019d6561edab0243431eb4f)).1
private def s197 : State := .scan 39382453125 78218881598 183 2
private def z197 : Certificate := (decode 4096 (inflate 105 0x378f0180cf52bbd69c001857e1c37aab117edd8f4b50283c2302460146ed60ab067e8e152e0c30e678984d222980993187edd4055fafc5d58c76b32558a32f0bc3c9fcd0e0c60a545708d3a79190049fcc069f44e091199e261348a669d58300062613113d585800ca4480606fa7958073a3d2c5df5b)).1
private def s198 : State := .scan 45768796875 90569231324 151 2
private def z198 : Certificate := (decode 4096 (inflate 98 0x20f31d561e4fe68776e0e1837c02b6575ddb663d8d4ebb9fccb601bad665e37dba809ac964d68fbc2a33bacc81bc3063b2fd77079880269218843e1b1ad6edcc3fe83158176d0c62f83f5d2879550861d3783f59281e3f0556002431087c36347ab0aac19ac879ea02ac030f4ab2a)).1
private def s199 : State := .scan 1064390625 2058391621 61 3
private def z199 : Certificate := (decode 4096 (inflate 101 0x61e3c63d1ad6f8f11c0fec6d9fc22c81df6b1d85b2130fe95be6ac60f2aa64ba0fb753d29a24ba0f23860600d3e89c10b00f774d4074787831eb4b4343066dbcc756b0336a958c76e780de950bc89853d055a2fcec788cfbe8ec147ddcb0639fb6dab4f31b3c62e00c0c57a567a96dab02)).1
private def s200 : State := .scan 1451671875 2873713216 163 2
private def z200 : Certificate := (decode 4096 (inflate 109 0x10c781823bbbb2f97d63037c02b67d5faee2c063d40597ed3046618378fabdaef7330023531d1357da630c078f770785c65fa8ebf169959e1856c83c379e03decb3a339b7d9dcce460c9f44e0c5705db4c0180f47d9ae00c07b970db8cbf503d804a900675e4c7b1a900f7e085971c1f9a0c31b5696608533cab2a)).1
private def s201 : State := .scan 1687078125 3327457408 113 2
private def z201 : Certificate := (decode 4096 (inflate 125 0x30064c2235a98eaa821e8fcc95a177b9980170b55ade03c07dd51e78ac4c61cc78fcc95c27d18c21fd2b7cd64b26970de3f32559c6fc8141cb0c716c5f062ec1efca9514ed7861e3b00f3c396780f7b2cffe8220eddcedf3dd02e0af1560883ac725bc7b603c07b77304c62d1037d2cac60afc327d02334623803e899861cb3c1ea02ab03a31eebd2b1ef3104)).1
private def s202 : State := .scan 39234375 75624032 67 3
private def z202 : Certificate := (decode 4096 (inflate 150 0xf06383c8f11258e001bda756bbdba9b60ec0f1ffce0f32aefbae9d5a6f6ea3e1b219bc8e403782ab85edd4c43a6a0c988057b776cdc807755e3c2dcf5811628a03d1330cebc7807b452e07c0136c07a9657b4b2b062433791e218cf58215caeee63a1a7f5700ff8ac188c87a02de81b35c72d8f4866ec7b0bd2fc80a2b0c00614f56558c067d78781e8fda187a12b18eeaaa581bcb2bc7ac08b0f00c019ea6780acc00f67a958df13)).1
private def s203 : State := .scan 39234375 75624032 53 3
private def z203 : Certificate := (decode 4096 (inflate 128 0x33af2e319dd66631448acec1f00831684f72637bb7765f2e0e20c67ad6cb26f77670797394cb0c716c5860df2a300fd771498c5a130fe903e27044edb642008e81be47a81aae0ec3cc410bcbe7630578189a507ddbbb2c2dbd0384347da7861c1fc934a0fba39a2993f3da3c7818030c300446892e3d58556cb7bc46160c98c583037b0aac1939063d4b6d58226d8fa1)).1
private def s204 : State := .scan 39234375 75624032 43 3
private def z204 : Certificate := (decode 4096 (inflate 136 0xbbedd0b6f2a966cf7b9980c3cd475f8bb6f481be71fb33e07edd41c9ad1f785465eb2a2cbbfc463d7e50f768fbc2a33baccc6257d4ada5a9d41f76ec0606c14a8ecbf5d8dd1ed5811e36433679e2ce814662f83f5d2c821ade81c21fded85c9638009a486210f86c6a78dee1aa6c8630600220c6d24761b9a30ffa085701db63a06c44967d022b5420ede8fb00ceaa618f4ab2a7df88fa55)).1
private def s205 : State := .scan 39234375 75624032 37 3
private def z205 : Certificate := (decode 4096 (inflate 169 0x16b1863c3147b8b02418b1845000deacc21742bcbf2e67fdf045a6785ad4a61d34a9c32757c187cbb50bfc52655122da5ee4c7d00c235adf1e2381fdf0602650857a0ec92986c6b5be3c4703232d8f30f315b2fbbddcc3f095dceee679e1e0f390faf9114eb4c9602f7bd00070b92c9ad1f78546775998c1eac3c306d90c125a3d800d8f8ef36fb3b1e9560c5769db431e49a507dd1c91746545629db622068b62f82c033aaa0ab00c62f82c037ddcb14298187be5603e9a0c584faec6ed5)).1
private def s206 : State := .scan 2013609375 3951355672 67 2
private def z206 : Certificate := (decode 4096 (inflate 123 0x1ef5f943de71e1f78546775998c4acc6d5ad9b57ebb83cee1b7197ea3af5d60af697062d8bddccd71c57630cdc032611195d72547c1faee36638b4261fd20180f31d501dc80601d81e3ff9c1e655de3d77c03aa3777301810bc8c440dd682b6afc8c378f3d96adedbbc2562bbba5defa3c3c19e12caf00111a23057b4f33002e0f0c12018c3d2a9657b04)).1
private def s207 : State := .scan 46828125 89803538 53 3
private def z207 : Certificate := (decode 4096 (inflate 130 0x62e30c62bc934a0c3066d5951711eeec548f11258e00f310433ecb7a3c0c43643f143030c28780adeaaac8ecde478892c70f5a7735928ac300446892e7ac10c3b2de8f030067a99eb2b33ca3c1f755e3c2ddc96f784cdb21850eaf50a656556537b999e2e08dc85bd1f59802343780ab180cf2db56048f063ce5b1e908f6965d0faec6e8f9c698ac63cc219e2e7552b1bdf1)).1
private def s208 : State := .scan 2127515625 4071881473 43 3
private def z208 : Certificate := (decode 4096 (inflate 149 0x6363a30c1c1fae96410dcec386f55842b0afa361c1fc934a0fba39a2993f3da7861d125d0791c30310e8abd6545641bed63b0018f2810e88319eb4f2c182433763d6561211e95608f37745d8c3c1ba0e0e3d5ed3ccc015e019ea85b6b0c067a55b4f46cf89958c01b6b39ddcc06f312c86030e98c0cf89a61829e3c3c1e7216181eb2ab51e8c6eab11bdccc31d803c18615ec08c6cf8015a0ef52ca32bc552cba9580f2b3d537d1)).1
private def s209 : State := .scan 54421875 103983044 53 3
private def z209 : Certificate := (decode 4096 (inflate 117 0x1878af370c085c943031755855ecf6ea0c3c1e0c4d418336ad2cb89f5d87998674f0f2823061b56045723bbb39a255cc6b1579c8deaaf8b20c51f58ab9be045743bb99e1879cb7fc8f3d405660146bac86f730af76accaf5b9e17f7ac08c2bc3cb8180de8faccf0f367954ac3c7bc7d8e8678b874c595e1e5d4acc0581eeaa6f2ccf798)).1
private def s210 : State := .scan 1265625 2363251 43 4
private def z210 : Certificate := (decode 4096 (inflate 99 0xf062e36f030c60ca84325206f9d8564bf3b1e19e3ca043a20c67ad3cace77767078038e60160c15e96dab4f2ca3d54b060440c3a648db580de5581a9298a237954ac18759bcaa558dd063c37f53be59418023580558051aea5837ab85946065de1e552cdaa59752ae627b3d335cb00)).1
private def s211 : State := .scan 1265625 2363251 31 4
private def z211 : Certificate := (decode 4096 (inflate 151 0x18d9f530f06ec0617540d5a8f6ea7a0f176f2d03edd41c1e1b21f8a181911d095830cfa5958313adc305d501564c4183d802186f0355c39eb4f2b191fcacaf1e060c0f84ebf30bd66e6b9063617ddccf3c59d0280636923b0dcd46a6201d34a8ae43b930e8f8af24d01837992c03edda55ce5206f9c0d57076019d6f1f82aac6edd4db1ad58af5f22a927a1426e918b9da3a10f0c4b1eb0489164cf6d3f954ae2f5d8f17f00431f99b5c)).1
private def s212 : State := .scan 1265625 2363251 23 4
private def z212 : Certificate := (decode 4096 (inflate 178 0x62bd71f88df5878a7831106f560c10f8a51e5d148c87955055588b2f30e2edb08c6f9c0664ae69d92847fd3aad77a3679e0c03c98e3f3b84607c275f90c1be01063327ddcc0b2f97d7c8a647e10ad71df97f615e2fcec78ce3ce4200cee1181f09d7e4306780c21ba3f6ea1a18357edddb2fb58ec026faaaabc3e7631fd037ca838dd1eea81be3da1861b54fbb26f5787ae14006213488a51e5d148ce5a59a2842b46764304957f775cdb4c0c3619e0df13316c9806f963cfa270d930e5cf030ff932fa8fab1be55)).1
private def s213 : State := .scan 1265625 2363251 17 4
private def z213 : Certificate := (decode 4096 (inflate 46 0xe87434306e8f0f424de015e4407a760fbb9800618b85787a80abc076431c1e4c3147835cf5955f606eabf8c18aeb777335ced5)).1
private def s214 : State := .scan 1170703125 2245116038 43 3
private def z214 : Certificate := (decode 4096 (inflate 160 0x1b187911c2303e13afcc2f59b9857724d0f864acc3fe891d53eee8e9833fbbb2f970710630f6b6566ddcbe8f17018019318b4261f2b30f7e0863d93c51ae1400c23a06f90f6ee562bbb99f0b0181863b5565720872b93006e8037958eeee61c264e6306750ac181baacf5556600daacdb6862c06175405856431cb298cfa599a62cfaf0f2a10c1bd85763f3b01a767a80ad47e76378787a98780dd6f035581b08de8fba2fcbc3c3d8df00303053caa599e1eb02)).1
private def s215 : State := .scan 1360546875 2599608044 47 3
private def z215 : Certificate := (decode 4096 (inflate 121 0x386c67dff132ec8611a8cfbc7b022b39ddd2e9fc7300b060af4b6d5a796500618f48407a257b3dba803046a320f8115c4eee8ac268ac307d2cba1f5d81be71f56302151a8c87a06ab71e8cc1159dcfa04e1b6b022a069f44d067a80acc3033fa3c5c2e75ec08c12e0653202ab18a3c7aea55878f7983043e98aa6618dbcab0f2a9614c5bab1bd49)).1
private def s216 : State := .scan 31640625 59082001 29 4
private def z216 : Certificate := (decode 4096 (inflate 167 0xdd067f43bdcce8c7837830c300b851f4b376c9e060a19e06127a62b90ef730a1a183780ab00ef7a00053cab3d4165d2cabd42991f5592def118583067d1a00f69e608ac8a7dd45ec10b2bc3c18cf0f0978c0c2e1431e981ed0c30c06d5bb9657cec67b550d0afa4c403a62b20edbac90b0c006f8121819391bc7d61211e95608f3774541937abc45ab4b68db581159d9ea06c14f4055806960de3eb36a96f3056318f960188833fa9df2ca00c01863aa958f52b601981e6f2ccf302)).1
private def s217 : State := .scan 31640625 59082001 17 4
private def z217 : Certificate := (decode 4096 (inflate 51 0x1e1eaedb960702c1478327c556edb632036187a3eac57b750c3c1bd28f0636ac08b69f5dcb01ae1460c304583048700ab061be085747aec635c)).1
private def s218 : State := .scan 791015625 1477050751 31 4
private def z218 : Certificate := (decode 4096 (inflate 152 0x18185791901c5462eaacb0afce33c0c18287433c24207584740cf7d3bc2fce08e81aa10c9481a7d4b2d37d772c065000df381b0e1ac09f400b0633d56587bc909ea02ac989e95aea8fac0c2bda796066c6181bc3c1897030010bc89857b4f2c37d778761d1e1e7aaaaac56f7a0488315c2b6020ab93eb65c127a2b0c01110c532aaae67b763d1103ade06ab8b0676ab781b3c32e09398f08de81ac287806f2a95806033d4b6d537c4e23f1)).1
private def s219 : State := .scan 791015625 1477050751 17 4
private def z219 : Certificate := (decode 4096 (inflate 9 0x1e7837d8edd4c1ec6fa1)).1
private def s220 : State := .scan 19775390625 36926269501 17 4
private def z220 : Certificate := (decode 4096 (inflate 7 0x5de3c0cbb0f798)).1
private def s221 : State := .scan 494384765625 923156738251 17 4
private def z221 : Certificate := (decode 4096 (inflate 1 0xf)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s121.Closed ∧ s192.Closed ∧ s213.Closed ∧ s217.Closed ∧ s219.Closed ∧ s220.Closed ∧ s221.Closed := by
  have h0 :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 :=
    checkCertificate_sound z4 s4 [s3] ⟨h3,True.intro⟩ (by decide +kernel)
  have h5 :=
    checkCertificate_sound z5 s5 [s4] ⟨h4,True.intro⟩ (by decide +kernel)
  have h6 :=
    checkCertificate_sound z6 s6 [s5] ⟨h5,True.intro⟩ (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [s6] ⟨h6,True.intro⟩ (by decide +kernel)
  have h8 :=
    checkCertificate_sound z8 s8 [s7] ⟨h7,True.intro⟩ (by decide +kernel)
  have h9 :=
    checkCertificate_sound z9 s9 [s8] ⟨h8,True.intro⟩ (by decide +kernel)
  have h10 :=
    checkCertificate_sound z10 s10 [s9] ⟨h9,True.intro⟩ (by decide +kernel)
  have h11 :=
    checkCertificate_sound z11 s11 [s10] ⟨h10,True.intro⟩ (by decide +kernel)
  have h12 :=
    checkCertificate_sound z12 s12 [s11] ⟨h11,True.intro⟩ (by decide +kernel)
  have h13 :=
    checkCertificate_sound z13 s13 [s12,s2] ⟨h12,⟨h2,True.intro⟩⟩ (by decide +kernel)
  have h14 :=
    checkCertificate_sound z14 s14 [s13,s1,s0] ⟨h13,⟨h1,⟨h0,True.intro⟩⟩⟩ (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 :=
    checkCertificate_sound z16 s16 [s15] ⟨h15,True.intro⟩ (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [s21] ⟨h21,True.intro⟩ (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [s22] ⟨h22,True.intro⟩ (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [s23] ⟨h23,True.intro⟩ (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)
  have h26 :=
    checkCertificate_sound z26 s26 [s25] ⟨h25,True.intro⟩ (by decide +kernel)
  have h27 :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 :=
    checkCertificate_sound z29 s29 [s28] ⟨h28,True.intro⟩ (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [s30] ⟨h30,True.intro⟩ (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [s31] ⟨h31,True.intro⟩ (by decide +kernel)
  have h33 :=
    checkCertificate_sound z33 s33 [s32,s27] ⟨h32,⟨h27,True.intro⟩⟩ (by decide +kernel)
  have h34 :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 :=
    checkCertificate_sound z35 s35 [s34] ⟨h34,True.intro⟩ (by decide +kernel)
  have h36 :=
    checkCertificate_sound z36 s36 [] True.intro (by decide +kernel)
  have h37 :=
    checkCertificate_sound z37 s37 [s36] ⟨h36,True.intro⟩ (by decide +kernel)
  have h38 :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 :=
    checkCertificate_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)
  have h40 :=
    checkCertificate_sound z40 s40 [s39] ⟨h39,True.intro⟩ (by decide +kernel)
  have h41 :=
    checkCertificate_sound z41 s41 [s40] ⟨h40,True.intro⟩ (by decide +kernel)
  have h42 :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 :=
    checkCertificate_sound z43 s43 [s42] ⟨h42,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z49 s49 [s48] ⟨h48,True.intro⟩ (by decide +kernel)
  have h50 :=
    checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)
  have h51 :=
    checkCertificate_sound z51 s51 [] True.intro (by decide +kernel)
  have h52 :=
    checkCertificate_sound z52 s52 [s51] ⟨h51,True.intro⟩ (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [s52] ⟨h52,True.intro⟩ (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [s53,s50] ⟨h53,⟨h50,True.intro⟩⟩ (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [s54,s49,s47,s45] ⟨h54,⟨h49,⟨h47,⟨h45,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [s55,s44,s43,s41] ⟨h55,⟨h44,⟨h43,⟨h41,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [s56,s37,s35,s33] ⟨h56,⟨h37,⟨h35,⟨h33,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [s57,s26,s24,s19,s18] ⟨h57,⟨h26,⟨h24,⟨h19,⟨h18,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [s58,s16,s14] ⟨h58,⟨h16,⟨h14,True.intro⟩⟩⟩ (by decide +kernel)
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
    checkCertificate_sound z66 s66 [s65,s64,s63,s62] ⟨h65,⟨h64,⟨h63,⟨h62,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h67 :=
    checkCertificate_sound z67 s67 [s66,s61,s60] ⟨h66,⟨h61,⟨h60,True.intro⟩⟩⟩ (by decide +kernel)
  have h68 :=
    checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)
  have h69 :=
    checkCertificate_sound z69 s69 [s68] ⟨h68,True.intro⟩ (by decide +kernel)
  have h70 :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 :=
    checkCertificate_sound z71 s71 [s70] ⟨h70,True.intro⟩ (by decide +kernel)
  have h72 :=
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 :=
    checkCertificate_sound z73 s73 [] True.intro (by decide +kernel)
  have h74 :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 :=
    checkCertificate_sound z75 s75 [] True.intro (by decide +kernel)
  have h76 :=
    checkCertificate_sound z76 s76 [s75] ⟨h75,True.intro⟩ (by decide +kernel)
  have h77 :=
    checkCertificate_sound z77 s77 [s76] ⟨h76,True.intro⟩ (by decide +kernel)
  have h78 :=
    checkCertificate_sound z78 s78 [s77] ⟨h77,True.intro⟩ (by decide +kernel)
  have h79 :=
    checkCertificate_sound z79 s79 [s78] ⟨h78,True.intro⟩ (by decide +kernel)
  have h80 :=
    checkCertificate_sound z80 s80 [s79] ⟨h79,True.intro⟩ (by decide +kernel)
  have h81 :=
    checkCertificate_sound z81 s81 [] True.intro (by decide +kernel)
  have h82 :=
    checkCertificate_sound z82 s82 [s81] ⟨h81,True.intro⟩ (by decide +kernel)
  have h83 :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 :=
    checkCertificate_sound z84 s84 [s83] ⟨h83,True.intro⟩ (by decide +kernel)
  have h85 :=
    checkCertificate_sound z85 s85 [s84] ⟨h84,True.intro⟩ (by decide +kernel)
  have h86 :=
    checkCertificate_sound z86 s86 [s85] ⟨h85,True.intro⟩ (by decide +kernel)
  have h87 :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z96 s96 [s95,s94,s93] ⟨h95,⟨h94,⟨h93,True.intro⟩⟩⟩ (by decide +kernel)
  have h97 :=
    checkCertificate_sound z97 s97 [s96,s92,s89,s88] ⟨h96,⟨h92,⟨h89,⟨h88,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h98 :=
    checkCertificate_sound z98 s98 [s97,s87,s86] ⟨h97,⟨h87,⟨h86,True.intro⟩⟩⟩ (by decide +kernel)
  have h99 :=
    checkCertificate_sound z99 s99 [s98,s82,s80,s74] ⟨h98,⟨h82,⟨h80,⟨h74,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h100 :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 :=
    checkCertificate_sound z102 s102 [s101,s100] ⟨h101,⟨h100,True.intro⟩⟩ (by decide +kernel)
  have h103 :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 :=
    checkCertificate_sound z104 s104 [s103] ⟨h103,True.intro⟩ (by decide +kernel)
  have h105 :=
    checkCertificate_sound z105 s105 [] True.intro (by decide +kernel)
  have h106 :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 :=
    checkCertificate_sound z107 s107 [s106] ⟨h106,True.intro⟩ (by decide +kernel)
  have h108 :=
    checkCertificate_sound z108 s108 [] True.intro (by decide +kernel)
  have h109 :=
    checkCertificate_sound z109 s109 [] True.intro (by decide +kernel)
  have h110 :=
    checkCertificate_sound z110 s110 [s109,s108,s107] ⟨h109,⟨h108,⟨h107,True.intro⟩⟩⟩ (by decide +kernel)
  have h111 :=
    checkCertificate_sound z111 s111 [] True.intro (by decide +kernel)
  have h112 :=
    checkCertificate_sound z112 s112 [s111] ⟨h111,True.intro⟩ (by decide +kernel)
  have h113 :=
    checkCertificate_sound z113 s113 [] True.intro (by decide +kernel)
  have h114 :=
    checkCertificate_sound z114 s114 [] True.intro (by decide +kernel)
  have h115 :=
    checkCertificate_sound z115 s115 [] True.intro (by decide +kernel)
  have h116 :=
    checkCertificate_sound z116 s116 [s115,s114,s113] ⟨h115,⟨h114,⟨h113,True.intro⟩⟩⟩ (by decide +kernel)
  have h117 :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 :=
    checkCertificate_sound z118 s118 [] True.intro (by decide +kernel)
  have h119 :=
    checkCertificate_sound z119 s119 [s118,s117,s116,s110,s105,s104,s112] ⟨h118,⟨h117,⟨h116,⟨h110,⟨h105,⟨h104,⟨h112,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h120 :=
    checkCertificate_sound z120 s120 [s119,s99,s102,s73,s72,s71,s69] ⟨h119,⟨h99,⟨h102,⟨h73,⟨h72,⟨h71,⟨h69,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h121 :=
    checkCertificate_sound z121 s121 [s120,s59,s67] ⟨h120,⟨h59,⟨h67,True.intro⟩⟩⟩ (by decide +kernel)
  have h122 :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 :=
    checkCertificate_sound z123 s123 [] True.intro (by decide +kernel)
  have h124 :=
    checkCertificate_sound z124 s124 [s123] ⟨h123,True.intro⟩ (by decide +kernel)
  have h125 :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 :=
    checkCertificate_sound z126 s126 [s125] ⟨h125,True.intro⟩ (by decide +kernel)
  have h127 :=
    checkCertificate_sound z127 s127 [] True.intro (by decide +kernel)
  have h128 :=
    checkCertificate_sound z128 s128 [s127] ⟨h127,True.intro⟩ (by decide +kernel)
  have h129 :=
    checkCertificate_sound z129 s129 [s128] ⟨h128,True.intro⟩ (by decide +kernel)
  have h130 :=
    checkCertificate_sound z130 s130 [] True.intro (by decide +kernel)
  have h131 :=
    checkCertificate_sound z131 s131 [s130] ⟨h130,True.intro⟩ (by decide +kernel)
  have h132 :=
    checkCertificate_sound z132 s132 [s131] ⟨h131,True.intro⟩ (by decide +kernel)
  have h133 :=
    checkCertificate_sound z133 s133 [] True.intro (by decide +kernel)
  have h134 :=
    checkCertificate_sound z134 s134 [s133] ⟨h133,True.intro⟩ (by decide +kernel)
  have h135 :=
    checkCertificate_sound z135 s135 [] True.intro (by decide +kernel)
  have h136 :=
    checkCertificate_sound z136 s136 [s135] ⟨h135,True.intro⟩ (by decide +kernel)
  have h137 :=
    checkCertificate_sound z137 s137 [] True.intro (by decide +kernel)
  have h138 :=
    checkCertificate_sound z138 s138 [] True.intro (by decide +kernel)
  have h139 :=
    checkCertificate_sound z139 s139 [] True.intro (by decide +kernel)
  have h140 :=
    checkCertificate_sound z140 s140 [] True.intro (by decide +kernel)
  have h141 :=
    checkCertificate_sound z141 s141 [s140,s139,s138,s137] ⟨h140,⟨h139,⟨h138,⟨h137,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h142 :=
    checkCertificate_sound z142 s142 [s141,s136,s134] ⟨h141,⟨h136,⟨h134,True.intro⟩⟩⟩ (by decide +kernel)
  have h143 :=
    checkCertificate_sound z143 s143 [s142,s132,s129,s126] ⟨h142,⟨h132,⟨h129,⟨h126,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h144 :=
    checkCertificate_sound z144 s144 [s143,s124,s122] ⟨h143,⟨h124,⟨h122,True.intro⟩⟩⟩ (by decide +kernel)
  have h145 :=
    checkCertificate_sound z145 s145 [] True.intro (by decide +kernel)
  have h146 :=
    checkCertificate_sound z146 s146 [s145] ⟨h145,True.intro⟩ (by decide +kernel)
  have h147 :=
    checkCertificate_sound z147 s147 [] True.intro (by decide +kernel)
  have h148 :=
    checkCertificate_sound z148 s148 [] True.intro (by decide +kernel)
  have h149 :=
    checkCertificate_sound z149 s149 [s148] ⟨h148,True.intro⟩ (by decide +kernel)
  have h150 :=
    checkCertificate_sound z150 s150 [] True.intro (by decide +kernel)
  have h151 :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 :=
    checkCertificate_sound z152 s152 [s151] ⟨h151,True.intro⟩ (by decide +kernel)
  have h153 :=
    checkCertificate_sound z153 s153 [s152,s150] ⟨h152,⟨h150,True.intro⟩⟩ (by decide +kernel)
  have h154 :=
    checkCertificate_sound z154 s154 [s153,s149,s147] ⟨h153,⟨h149,⟨h147,True.intro⟩⟩⟩ (by decide +kernel)
  have h155 :=
    checkCertificate_sound z155 s155 [s154,s146] ⟨h154,⟨h146,True.intro⟩⟩ (by decide +kernel)
  have h156 :=
    checkCertificate_sound z156 s156 [] True.intro (by decide +kernel)
  have h157 :=
    checkCertificate_sound z157 s157 [s156] ⟨h156,True.intro⟩ (by decide +kernel)
  have h158 :=
    checkCertificate_sound z158 s158 [s157] ⟨h157,True.intro⟩ (by decide +kernel)
  have h159 :=
    checkCertificate_sound z159 s159 [] True.intro (by decide +kernel)
  have h160 :=
    checkCertificate_sound z160 s160 [] True.intro (by decide +kernel)
  have h161 :=
    checkCertificate_sound z161 s161 [s160] ⟨h160,True.intro⟩ (by decide +kernel)
  have h162 :=
    checkCertificate_sound z162 s162 [] True.intro (by decide +kernel)
  have h163 :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 :=
    checkCertificate_sound z164 s164 [s163,s162] ⟨h163,⟨h162,True.intro⟩⟩ (by decide +kernel)
  have h165 :=
    checkCertificate_sound z165 s165 [s164,s161] ⟨h164,⟨h161,True.intro⟩⟩ (by decide +kernel)
  have h166 :=
    checkCertificate_sound z166 s166 [s165,s159,s158] ⟨h165,⟨h159,⟨h158,True.intro⟩⟩⟩ (by decide +kernel)
  have h167 :=
    checkCertificate_sound z167 s167 [] True.intro (by decide +kernel)
  have h168 :=
    checkCertificate_sound z168 s168 [] True.intro (by decide +kernel)
  have h169 :=
    checkCertificate_sound z169 s169 [s168] ⟨h168,True.intro⟩ (by decide +kernel)
  have h170 :=
    checkCertificate_sound z170 s170 [s169] ⟨h169,True.intro⟩ (by decide +kernel)
  have h171 :=
    checkCertificate_sound z171 s171 [s170,s167] ⟨h170,⟨h167,True.intro⟩⟩ (by decide +kernel)
  have h172 :=
    checkCertificate_sound z172 s172 [] True.intro (by decide +kernel)
  have h173 :=
    checkCertificate_sound z173 s173 [] True.intro (by decide +kernel)
  have h174 :=
    checkCertificate_sound z174 s174 [] True.intro (by decide +kernel)
  have h175 :=
    checkCertificate_sound z175 s175 [s174] ⟨h174,True.intro⟩ (by decide +kernel)
  have h176 :=
    checkCertificate_sound z176 s176 [] True.intro (by decide +kernel)
  have h177 :=
    checkCertificate_sound z177 s177 [] True.intro (by decide +kernel)
  have h178 :=
    checkCertificate_sound z178 s178 [] True.intro (by decide +kernel)
  have h179 :=
    checkCertificate_sound z179 s179 [s178,s177] ⟨h178,⟨h177,True.intro⟩⟩ (by decide +kernel)
  have h180 :=
    checkCertificate_sound z180 s180 [s179,s176,s175,s173] ⟨h179,⟨h176,⟨h175,⟨h173,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h181 :=
    checkCertificate_sound z181 s181 [] True.intro (by decide +kernel)
  have h182 :=
    checkCertificate_sound z182 s182 [] True.intro (by decide +kernel)
  have h183 :=
    checkCertificate_sound z183 s183 [] True.intro (by decide +kernel)
  have h184 :=
    checkCertificate_sound z184 s184 [] True.intro (by decide +kernel)
  have h185 :=
    checkCertificate_sound z185 s185 [s184,s183] ⟨h184,⟨h183,True.intro⟩⟩ (by decide +kernel)
  have h186 :=
    checkCertificate_sound z186 s186 [s185,s182] ⟨h185,⟨h182,True.intro⟩⟩ (by decide +kernel)
  have h187 :=
    checkCertificate_sound z187 s187 [] True.intro (by decide +kernel)
  have h188 :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  have h189 :=
    checkCertificate_sound z189 s189 [] True.intro (by decide +kernel)
  have h190 :=
    checkCertificate_sound z190 s190 [s189] ⟨h189,True.intro⟩ (by decide +kernel)
  have h191 :=
    checkCertificate_sound z191 s191 [s190,s188,s187,s186,s180,s172,s171,s181,s166,s155] ⟨h190,⟨h188,⟨h187,⟨h186,⟨h180,⟨h172,⟨h171,⟨h181,⟨h166,⟨h155,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h192 :=
    checkCertificate_sound z192 s192 [s191,s144] ⟨h191,⟨h144,True.intro⟩⟩ (by decide +kernel)
  have h193 :=
    checkCertificate_sound z193 s193 [] True.intro (by decide +kernel)
  have h194 :=
    checkCertificate_sound z194 s194 [] True.intro (by decide +kernel)
  have h195 :=
    checkCertificate_sound z195 s195 [] True.intro (by decide +kernel)
  have h196 :=
    checkCertificate_sound z196 s196 [] True.intro (by decide +kernel)
  have h197 :=
    checkCertificate_sound z197 s197 [] True.intro (by decide +kernel)
  have h198 :=
    checkCertificate_sound z198 s198 [] True.intro (by decide +kernel)
  have h199 :=
    checkCertificate_sound z199 s199 [] True.intro (by decide +kernel)
  have h200 :=
    checkCertificate_sound z200 s200 [] True.intro (by decide +kernel)
  have h201 :=
    checkCertificate_sound z201 s201 [] True.intro (by decide +kernel)
  have h202 :=
    checkCertificate_sound z202 s202 [] True.intro (by decide +kernel)
  have h203 :=
    checkCertificate_sound z203 s203 [s202] ⟨h202,True.intro⟩ (by decide +kernel)
  have h204 :=
    checkCertificate_sound z204 s204 [s203,s201] ⟨h203,⟨h201,True.intro⟩⟩ (by decide +kernel)
  have h205 :=
    checkCertificate_sound z205 s205 [s204,s200] ⟨h204,⟨h200,True.intro⟩⟩ (by decide +kernel)
  have h206 :=
    checkCertificate_sound z206 s206 [] True.intro (by decide +kernel)
  have h207 :=
    checkCertificate_sound z207 s207 [] True.intro (by decide +kernel)
  have h208 :=
    checkCertificate_sound z208 s208 [] True.intro (by decide +kernel)
  have h209 :=
    checkCertificate_sound z209 s209 [] True.intro (by decide +kernel)
  have h210 :=
    checkCertificate_sound z210 s210 [s209] ⟨h209,True.intro⟩ (by decide +kernel)
  have h211 :=
    checkCertificate_sound z211 s211 [s210,s208,s207,s206,s205] ⟨h210,⟨h208,⟨h207,⟨h206,⟨h205,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h212 :=
    checkCertificate_sound z212 s212 [s211,s199,s198,s197,s196,s195,s194,s193] ⟨h211,⟨h199,⟨h198,⟨h197,⟨h196,⟨h195,⟨h194,⟨h193,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h213 :=
    checkCertificate_sound z213 s213 [s212] ⟨h212,True.intro⟩ (by decide +kernel)
  have h214 :=
    checkCertificate_sound z214 s214 [] True.intro (by decide +kernel)
  have h215 :=
    checkCertificate_sound z215 s215 [] True.intro (by decide +kernel)
  have h216 :=
    checkCertificate_sound z216 s216 [s215,s214] ⟨h215,⟨h214,True.intro⟩⟩ (by decide +kernel)
  have h217 :=
    checkCertificate_sound z217 s217 [s216] ⟨h216,True.intro⟩ (by decide +kernel)
  have h218 :=
    checkCertificate_sound z218 s218 [] True.intro (by decide +kernel)
  have h219 :=
    checkCertificate_sound z219 s219 [s218] ⟨h218,True.intro⟩ (by decide +kernel)
  have h220 :=
    checkCertificate_sound z220 s220 [] True.intro (by decide +kernel)
  have h221 :=
    checkCertificate_sound z221 s221 [] True.intro (by decide +kernel)
  exact ⟨h121, h192, h213, h217, h219, h220, h221⟩

private theorem close0 : (State.scan 2025 3751 17 4).Closed := allRoots.1
private theorem close1 : (State.scan 50625 94501 17 4).Closed := allRoots.2.1
private theorem close2 : (State.scan 1265625 2363251 17 4).Closed := allRoots.2.2.1
private theorem close3 : (State.scan 31640625 59082001 17 4).Closed := allRoots.2.2.2.1
private theorem close4 : (State.scan 791015625 1477050751 17 4).Closed := allRoots.2.2.2.2.1
private theorem close5 : (State.scan 19775390625 36926269501 17 4).Closed := allRoots.2.2.2.2.2.1
private theorem close6 : (State.scan 494384765625 923156738251 17 4).Closed := allRoots.2.2.2.2.2.2

private theorem withoutThirteen (k : ℕ) (low : 2 ≤ k) (high : k ≤ 14) (even : Even k) :
    Search (3^4*5^k) (121*powerSum 5 k) 17 4 := by
  obtain ⟨t,eq⟩ := even
  have cases : k=2 ∨ k=4 ∨ k=6 ∨ k=8 ∨ k=10 ∨ k=12 ∨ k=14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close0
  · exact close1
  · exact close2
  · exact close3
  · exact close4
  · exact close5
  · exact close6

end OddWeirdFourCertificateArithmetic

open OddWeirdFourCertificateArithmetic OddWeirdFourCertificateCoordinates in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro b q j value twoFive evenFive split base prime coprime largest
  dsimp only
  intro bound odd abundant primitive many count deficiency remainder primeEq before after divides positive cases
  have rep : 2 ≤ j+2 := by omega
  obtain ⟨ys,coords,length,fit,numberEq,candidate⟩ := candidateCoordinates value twoFive base prime coprime largest
    rep odd primitive many count deficiency primeEq bound divides positive cases
  have bPos : 0 < b := by omega
  obtain ⟨seven,eleven,_⟩ := smallPrimesAtFour bPos prime rep primitive value twoFive
  have adjusted : TailFits 17 (ys++[(q,j+2)]) := by
    cases ys with
    | nil => simp at length
    | cons pa xs =>
      rcases pa with ⟨p,a⟩
      exact floorWithoutThirteen coords fit seven eleven split
  have high := exponentBoundWithoutThirteen length rep adjusted numberEq bound evenFive
  exact withoutThirteen (b.factorization 5) twoFive high evenFive ys length q (j+2) rep adjusted candidate
