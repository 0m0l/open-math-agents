import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-!
The kernel checks this finite certificate by evaluating the exact integer
bounds and divisor subset residues at each leaf.

Checker, soundness proofs and transport by Maurizio Parton with Codex, taken from
the accepted proofs of the sibling steps. Uses the coordinate lemmas from #15985.
The certificate data below were generated with Claude Code.
-/

-- Credit: Maurizio Parton with Codex (checker, soundness proofs, transport)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.lean

namespace OddWeirdFourAfterThirteenCertificateCoordinates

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


end OddWeirdFourAfterThirteenCertificateCoordinates

namespace OddWeirdFourAfterThirteenCertificateCoordinates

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

end OddWeirdFourAfterThirteenCertificateCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Power 567 968 13 1 5`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdFourAfterThirteenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdFourAfterThirteenCertificateCoordinates

namespace OddWeirdFourAfterThirteenCertificateCoordinates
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

end OddWeirdFourAfterThirteenCertificateCoordinates

namespace OddWeirdFourAfterThirteenCertificateCoordinates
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

end OddWeirdFourAfterThirteenCertificateCoordinates






namespace OddWeirdFourAfterThirteenCertificateIntervals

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


end OddWeirdFourAfterThirteenCertificateIntervals

namespace OddWeirdFourAfterThirteenCertificateResidues

open OddWeirdFourAfterThirteenCertificateIntervals Finset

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

end OddWeirdFourAfterThirteenCertificateResidues


namespace OddWeirdFourAfterThirteenCertificateTerminal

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

end OddWeirdFourAfterThirteenCertificateTerminal

namespace OddWeirdFourAfterThirteenCertificateArithmetic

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

end OddWeirdFourAfterThirteenCertificateArithmetic

namespace OddWeirdFourAfterThirteenCertificateFloors

open OddWeirdFourAfterThirteenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdFourAfterThirteenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdFourAfterThirteenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdFourAfterThirteenCertificateFloors

namespace OddWeirdFourAfterThirteenCertificateFloors

open OddWeirdFourAfterThirteenCertificateCoordinates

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

end OddWeirdFourAfterThirteenCertificateFloors

namespace OddWeirdFourAfterThirteenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdFourAfterThirteenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdFourAfterThirteenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdFourAfterThirteenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdFourAfterThirteenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdFourAfterThirteenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdFourAfterThirteenCertificateArithmetic.primeTest_true]
  · exact OddWeirdFourAfterThirteenCertificateArithmetic.primeTest_true p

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

end OddWeirdFourAfterThirteenCertificateFloors

namespace OddWeirdFourAfterThirteenCertificateArithmetic

open OddWeirdFourAfterThirteenCertificateCoordinates OddWeirdFourAfterThirteenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdFourAfterThirteenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdFourAfterThirteenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdFourAfterThirteenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdFourAfterThirteenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdFourAfterThirteenCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdFourAfterThirteenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdFourAfterThirteenCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdFourAfterThirteenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdFourAfterThirteenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdFourAfterThirteenCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdFourAfterThirteenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdFourAfterThirteenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdFourAfterThirteenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdFourAfterThirteenCertificateResidues.closed n s || OddWeirdFourAfterThirteenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdFourAfterThirteenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdFourAfterThirteenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdFourAfterThirteenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdFourAfterThirteenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdFourAfterThirteenCertificateArithmetic


namespace OddWeirdFourAfterThirteenCertificateArithmetic

open OddWeirdFourAfterThirteenCertificateCoordinates OddWeirdFourAfterThirteenCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdFourAfterThirteenCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdFourAfterThirteenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdFourAfterThirteenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdFourAfterThirteenCertificateArithmetic

namespace OddWeirdFourAfterThirteenCertificateArithmetic
open OddWeirdFourAfterThirteenCertificateCoordinates
open OddWeirdFourAfterThirteenCertificateFloors OddWeirdFourAfterThirteenCertificateResidues

/-
A faster evaluator for the same certificates, with its own soundness proof.
Cheap bounds run first, the divisor table uses odd divisors only, and small
primes are read from a bitmap. Written with Claude Code.
-/

private def fbits (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | f+1, d, b => cond (Nat.beq (n%d) 0) (fbits n f (d+2) (b ||| b <<< d)) (fbits n f (d+2) b)
private def fall (g b : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => cond (Nat.beq ((b >>> (g*k)) % 2) 1) (fall g b k) false
private def fclosed (n s : ℕ) : Bool :=
  cond (Nat.ble 74 (Nat.gcd n s)) true (cond (Nat.ble (Nat.gcd n s) 3) false
    (fall (Nat.gcd n s) (fbits n 73 1 1) (146/(Nat.gcd n s)+1)))
private def fprime (p : ℕ) : Bool :=
  cond (Nat.ble 1024 p) (primeTest p) (Nat.beq ((0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac >>> p) % 2) 1)
private def fadv (p : ℕ) : ℕ := cond (Nat.ble 1024 p) (advance 32 p) ((encodedAdvances >>> (11*p)) % 2048)
private def fmin : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => Nat.rec ((fadv p)^2) (fun _ _ => fadv p * fmin r (fadv p+1)) r
private def fnum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => fadv p * fnum r (fadv p+1)
private def fden : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => (fadv p-1) * fden r (fadv p+1)
private def fterm (n s p : ℕ) : Bool :=
  OddWeirdFourAfterThirteenCertificateTerminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdFourAfterThirteenCertificateTerminal.lastPrime n s)))
private def fsimple : State → Bool
  | .scan n s p r => Nat.ble (2*n) s || (Nat.ble (10^21) (n*fmin (r+1) p) ||
      ((Nat.ble 2 p && Nat.ble (s*fnum (r+1) p) (2*n*fden (r+1) p)) || fclosed n s))
  | .power n s p e r => Nat.ble (2*(n*p^e)) (s*powerSum p e) ||
      ((Nat.ble 1 p && Nat.ble (10^21) ((n*p^e)*fmin (r+1) (p+2))) ||
      ((Nat.ble 2 p && Nat.ble (s*p*fnum (r+1) (p+2)) (2*n*(p-1)*fden (r+1) (p+2))) || fclosed n s))
private def fhigh (n s p : ℕ) : Bool := Nat.ble (2*n*p) (s*(1+p))
private def fauto : ℕ → State → Bool
  | _, .scan n s p 0 => fterm n s p
  | 0, st => fsimple st
  | fuel+1, .power n s p e r => fsimple (.power n s p e r) ||
      (fauto fuel (.scan (n*p^e) (s*powerSum p e) (p+2) r) && fauto fuel (.power n s p (e+1) r))
  | fuel+1, .scan n s p (r+1) => fsimple (.scan n s p (r+1)) ||
      cond (fhigh n s p)
        (let high := bisectOdd (fhigh n s) p 64 0 ((Nat.sqrt ((10^21)/n)+2-p)/2+1)
         Nat.beq (high%2) 1 && (fhigh n s high && fauto fuel (.scan n s (high+2) (r+1))))
        (Nat.beq (p%2) 1 && (fauto fuel (.scan n s (p+2) (r+1)) &&
          cond (fprime p) (fauto fuel (.power n s p 1 r)) true))
private def fcheck (available : List State) : State → Certificate → Bool
  | st, .done => fauto 0 st
  | st, .automatic => fauto 16 st
  | st, .solved index => decide (available[index]? = some st)
  | .power n s p e r, .exponent fixed higher =>
      fcheck available (.scan (n*p^e) (s*powerSum p e) (p+2) r) fixed && fcheck available (.power n s p (e+1) r) higher
  | .scan n s p (r+1), .prime skip take =>
      Nat.beq (p%2) 1 && (fcheck available (.scan n s (p+2) (r+1)) skip &&
      cond (fprime p) (fcheck available (.power n s p 1 r) take) true)
  | .scan n s _ (r+1), .jump B rest =>
      Nat.beq (B%2) 1 && (fhigh n s B && fcheck available (.scan n s (B+2) (r+1)) rest)
  | _, _ => false

private theorem fbits_sound {n : ℕ} (nPos : 0 < n) : ∀ (f d b : ℕ), 0 < d →
    (∀ u, b.testBit u = true → ∃ S ⊆ n.divisors, (∀ x ∈ S, x < d) ∧ ∑ x ∈ S, x = u) →
    ∀ u, (fbits n f d b).testBit u = true → ∃ S ⊆ n.divisors, ∑ x ∈ S, x = u := by
  intro f
  induction f with
  | zero =>
    intro d b _ inv u hit
    obtain ⟨S,sub,_,total⟩ := inv u hit
    exact ⟨S,sub,total⟩
  | succ f ih =>
    intro d b dPos inv u hit
    have weaker : ∀ u, b.testBit u = true →
        ∃ S ⊆ n.divisors, (∀ x ∈ S, x < d+2) ∧ ∑ x ∈ S, x = u := by
      intro v hv
      obtain ⟨S,sub,small,total⟩ := inv v hv
      exact ⟨S,sub,fun x hx => (small x hx).trans (by omega),total⟩
    rw [fbits] at hit
    cases test : Nat.beq (n%d) 0 with
    | false =>
      rw [test] at hit
      exact ih (d+2) b (by omega) weaker u hit
    | true =>
      rw [test] at hit
      refine ih (d+2) (b ||| b <<< d) (by omega) ?_ u hit
      intro v hv
      simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq] at hv
      rcases hv with old | ⟨le,new⟩
      · exact weaker v old
      · obtain ⟨S,sub,small,total⟩ := inv _ new
        have fresh : d ∉ S := fun h => (lt_irrefl d) (small d h)
        have dvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true test)
        refine ⟨insert d S,?_,?_,?_⟩
        · exact Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd,nPos.ne'⟩) sub
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · omega
          · exact (small x hx).trans (by omega)
        · rw [Finset.sum_insert fresh,total]
          omega

private theorem fall_sound {g b : ℕ} : ∀ {m : ℕ}, fall g b m = true → ∀ k < m, b.testBit (g*k) = true := by
  intro m
  induction m with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro check k hk
    rw [fall] at check
    cases test : Nat.beq ((b >>> (g*m)) % 2) 1 with
    | false => rw [test] at check; exact absurd check (by simp)
    | true =>
      rw [test] at check
      by_cases same : k = m
      · subst same
        have bit := Nat.eq_of_beq_eq_true test
        rw [Nat.testBit_eq_decide_div_mod_eq,← Nat.shiftRight_eq_div_pow]
        exact decide_eq_true bit
      · exact ih check k (by omega)

private theorem fclosed_sound {n s b E : ℕ} (checked : fclosed n s=true) (prefixDivides : n∣b) (bPos : 0<b)
    (pos : 0<E) (small : E<147) (divides : n.gcd s∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  have nPos : 0 < n := Nat.pos_of_dvd_of_pos prefixDivides bPos
  have base : n.gcd s∣b := (Nat.gcd_dvd_left _ _).trans prefixDivides
  rw [fclosed] at checked
  cases large : Nat.ble 74 (Nat.gcd n s) with
  | true => exact singleDivisor bPos small pos (Nat.le_of_ble_eq_true large) base divides
  | false =>
    rw [large] at checked
    cases tiny : Nat.ble (Nat.gcd n s) 3 with
    | true => rw [tiny] at checked; exact absurd checked (by simp)
    | false =>
      rw [tiny] at checked
      have gPos : 0 < n.gcd s := Nat.gcd_pos_of_pos_left _ nPos
      obtain ⟨k,rfl⟩ := divides
      have kBound : k ≤ 146/n.gcd s := (Nat.le_div_iff_mul_le gPos).mpr (by
        rw [Nat.mul_comm]; omega)
      have hit := fall_sound checked k (Nat.lt_succ_of_le kBound)
      obtain ⟨S,sub,total⟩ := fbits_sound nPos 73 1 1 (by decide) (by
        intro u hu
        have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hu
        subst eq
        exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩) _ hit
      exact ⟨S,sub.trans (Nat.divisors_subset_of_dvd bPos.ne' prefixDivides),total⟩

private theorem fclose_common {a b n s p r : ℕ} (check : fclosed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdFourAfterThirteenCertificateTerminal.powerSum q e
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
  exact candidate.1 (fclosed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

set_option maxRecDepth 100000 in
private theorem bitmapChecked : (List.range 1024).all (fun p =>
    Nat.beq ((0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac >>> p) % 2) 1 == primeFast p) = true := by decide +kernel

private theorem fprime_eq (p : ℕ) : fprime p = primeFast p := by
  rw [fprime]
  cases test : Nat.ble 1024 p with
  | true =>
    have large := Nat.le_of_ble_eq_true test
    simp only [cond_true,primeFast,if_neg (not_lt_of_ge large)]
  | false =>
    have small : p < 1024 := by
      by_contra! large
      rw [Nat.ble_eq_true_of_le large] at test
      exact absurd test (by simp)
    exact eq_of_beq (List.all_eq_true.mp bitmapChecked p (List.mem_range.mpr small))

private theorem fadv_eq (p : ℕ) : fadv p = advance 32 p := by
  rw [← cachedAdvance_eq,fadv]
  cases test : Nat.ble 1024 p with
  | true =>
    have large := Nat.le_of_ble_eq_true test
    simp only [cond_true,cachedAdvance,if_neg (not_lt_of_ge large)]
  | false =>
    have small : p < 1024 := by
      by_contra! large
      rw [Nat.ble_eq_true_of_le large] at test
      exact absurd test (by simp)
    simp only [cond_false,cachedAdvance,if_pos small,tableAdvance]

private theorem fmin_eq (r p : ℕ) : fmin r p = minimum p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    cases r with
    | zero => simp only [fmin,minimum,fadv_eq]
    | succ r => simp only [fmin,minimum,fadv_eq] at ih ⊢; rw [← ih]

private theorem fnum_eq (r p : ℕ) : fnum r p = numerator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [fnum,numerator,fadv_eq,ih]

private theorem fden_eq (r p : ℕ) : fden r p = denominator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [fden,denominator,fadv_eq,ih]

private theorem fterm_sound {n s p : ℕ} (verified : fterm n s p = true) : Search n s p 0 := by
  simp only [fterm,Bool.or_eq_true] at verified
  rcases verified with arithmetic | common | composite
  · exact terminal_sound (by simp only [terminal,arithmetic,Bool.or_true,Bool.true_or])
  · exact fclose_common common (dvd_refl _) (dvd_refl _)
  · exact terminal_sound (by simp only [terminal,composite,Bool.or_true])

private theorem fsimple_sound {st : State} (verified : fsimple st = true) : st.Closed := by
  cases st with
  | scan n s p r =>
    simp only [fsimple,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,fmin_eq,fnum_eq,fden_eq] at verified
    rcases verified with high | size | ⟨positive,low⟩ | common
    · exact close_high high
    · exact close_size size
    · exact close_low positive low
    · exact fclose_common common (dvd_refl _) (dvd_refl _)
  | power n s p e r =>
    simp only [fsimple,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,fmin_eq,fnum_eq,fden_eq] at verified
    rcases verified with high | ⟨positive,size⟩ | ⟨positive,low⟩ | common
    · exact close_power_high high
    · exact close_power_size positive size
    · exact close_power_low positive low
    · intro a _
      exact fclose_common common (dvd_mul_right _ _) (dvd_mul_right _ _)

private theorem odd_of_beq {p : ℕ} (h : Nat.beq (p%2) 1 = true) : Odd p :=
  Nat.odd_iff.mpr (Nat.eq_of_beq_eq_true h)

private theorem fauto_sound {fuel : ℕ} {st : State} (verified : fauto fuel st = true) : st.Closed := by
  induction fuel generalizing st with
  | zero =>
    cases st with
    | power n s p e r => exact fsimple_sound verified
    | scan n s p r =>
      cases r with
      | zero => exact fterm_sound verified
      | succ r => exact fsimple_sound verified
  | succ fuel ih =>
    cases st with
    | power n s p e r =>
      simp only [fauto,Bool.or_eq_true,Bool.and_eq_true] at verified
      rcases verified with simple | branch
      · exact fsimple_sound simple
      · exact split_power (ih branch.1) (ih branch.2)
    | scan n s p r =>
      cases r with
      | zero => exact fterm_sound verified
      | succ r =>
        simp only [fauto,Bool.or_eq_true] at verified
        rcases verified with simple | branch
        · exact fsimple_sound simple
        · cases upper : fhigh n s p with
          | true =>
            simp only [upper,cond_true,Bool.and_eq_true] at branch
            exact split_jump (odd_of_beq branch.1) (Nat.le_of_ble_eq_true branch.2.1) (ih branch.2.2)
          | false =>
            simp only [upper,cond_false,Bool.and_eq_true] at branch
            apply split_prime (odd_of_beq branch.1) (ih branch.2.1)
            intro prime
            have isPrime : fprime p = true := (fprime_eq p).trans ((primeFast_true p).mpr prime)
            exact ih (by simpa only [isPrime,cond_true] using branch.2.2)

private theorem fcheck_sound (cert : Certificate) (st : State) (available : List State)
    (known : KnownClosed available) (verified : fcheck available st cert = true) : st.Closed := by
  induction cert generalizing st with
  | done => exact fauto_sound (by simpa only [fcheck] using verified)
  | automatic => exact fauto_sound (by simpa only [fcheck] using verified)
  | solved index =>
    simp only [fcheck,decide_eq_true_eq] at verified
    exact closed_at known verified
  | exponent fixed higher ihFirst ihSecond =>
    cases st with
    | scan n s p r => simp [fcheck] at verified
    | power n s p e r =>
      simp only [fcheck,Bool.and_eq_true] at verified
      exact split_power (ihFirst _ verified.1) (ihSecond _ verified.2)
  | prime skip take ihFirst ihSecond =>
    cases st with
    | power n s p e r => simp [fcheck] at verified
    | scan n s p r =>
      cases r with
      | zero => simp [fcheck] at verified
      | succ r =>
        simp only [fcheck,Bool.and_eq_true] at verified
        apply split_prime (odd_of_beq verified.1) (ihFirst _ verified.2.1)
        intro prime
        have isPrime : fprime p = true := (fprime_eq p).trans ((primeFast_true p).mpr prime)
        exact ihSecond _ (by simpa only [isPrime,cond_true] using verified.2.2)
  | jump B rest ih =>
    cases st with
    | power n s p e r => simp [fcheck] at verified
    | scan n s p r =>
      cases r with
      | zero => simp [fcheck] at verified
      | succ r =>
        simp only [fcheck,Bool.and_eq_true] at verified
        exact split_jump (odd_of_beq verified.1) (Nat.le_of_ble_eq_true verified.2.1) (ih _ verified.2.2)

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


private def s0 : State := .scan 95823 177144 47 5
private def z0 : Certificate := (decode 4096 0x78f0f0787879ef3de780f3cf555555555555727eec1e3c3cf79ef3c1eaaaaaaaaaab3cf555559e078f0f3de7bd5555555bd567aaaab783c0f7ab7aadeab7aaaaab1e1e0f3c7879ef3de780f3cf555555555555589fbb078f0f3de7bcf0f5555555555679eaaaab3c0f1e1e7bcf7aaaaaaab7aacf555566f1e079e3c3deaaaaaac1ef56f5566f1e79eab3deaab1e7adeaaac07b7aadeb378f5655555558f0f1eab78f1ef59bd5bd55bd555).1
private def s1 : State := .power 4120389 7794336 59 1 3
private def z1 : Certificate := (decode 4096 0xf078f79ef3c079e3de0f78f1ef5555555555555555617eec3c3cf79ef3c079e3de3d55555555555557a7eecf1e1e3cf7bd55bdeaaaaaaaaacf03c7879ef3de780f7aaaaaaaaaaaab3c7879eaaaaaab079eab7aaaaab78f1ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd9bde7bcf79e03cf1ef07bdeaaaaaaaaaaaaabf3f763cf0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd83c3cf79ef3c079e7aaaaaaaaaaaaacc079ef3de783d555555559878f3deab379eaaaaaaaaab01e7bcf79e03cf1ef07bd55555555555555667eec3c7879ef3de780f3cf555555555555589fbb3cf55559bc79e3c3cf79ef3c0f5555555555560f0f3de7bcf0f5555555556603cf79ef555559879ef555555563c1e1e7bcf7aaaaaab301ef5566f5559eaaaaab).1
private def s2 : State := .scan 193658283 374128128 71 3
private def z2 : Certificate := (decode 4096 0x1ef1e3cf1e3de0f79ef03d555555555555555623fbb0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaab7bf7678f0f3de78f01e78f78f5555555559e07aaaaaaaaaaaaab378f079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eec780f3c7bc1ef1e3cf3d55555555555555f5fbb30f3de780f3c7bc1ef1e3cf3d5555555555555555697eecc3c79ef3c079e3de0f7aaaaaaaaaaaab379ef3c079e7aaaaaab3c0f55555555555558f1ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd981e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f7661e3cf79e03cf3d555555559bcf79e07aaaacf5555555560f0f3de79edeaaaaaab301e7bcf7bd555559879e6f55555555).1
private def s3 : State := .scan 9101939301 17591816352 61 3
private def z3 : Certificate := (decode 4096 0x1e0f3c7bc1ef3de0781e7bcf1ef0f5555555555555555555d4feec1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaab11fdd9e3c3c3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb79e3c079e3de0f78f1ef55555555555555803cf1ef07bdeaaaaaaaaab0078f7aaac1ef558f555555555555555556781e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecf1e1e3cf79e03cf1ef07bdeaaaaaaaaaaaab79e3c079e3deaaaaaaac01e78f7aaaaaab03d55555555555560f1e1e3cf79e03cf1ef5555555556f3c780f7aaaaac07aab7aaaaaaaaacf1e1e7bd5555555555).1
private def s4 : State := .power 4120389 7794336 47 1 3
private def z4 : Certificate := (decode 4096 0x3c78f78f3de0f03cf79e3de0f7aaaaaaaaaaaf97f7678f0f3de783cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eecf0078f783de3c79e7aaaaaaaaaaacf1ef07bdeaaaaaaaaaaaaaaaaaaaaaaacfd5558f1ef1e7bc01e079ef5555555e2feecf1e1e7bcf03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf767803c7bc1ef1e3cf3d5555555555678f783def5555555555555555555555566f1e1ef07bcf781ef555555555f4feecde79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb1ef07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feec78f783de3c79e3c7bdeaaaaaaaaaaaab01fdd9803cf1ef07bc78f3cf5555555555555737eecc3c79ef3c079e3de0f78f1ef55555555555555559bcf79e03cf1ef07bdeaaaaaaaaaab3c079e7aacf7aaaaaaaaaaaaaaaab3eaaaaab).1
private def s5 : State := .scan 161078463 305219112 47 4
private def z5 : Certificate := (decode 4096 0x3d8f1ef078f3de78f783cf5555555576bfbb0f07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaab99fdd9e3c3cf79e3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaab3c01e3de0f78f1eaaaaaaaab3c7bdeaaaaaaaaaaaaaaaaaacf07bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaae47f7678f0f3de78f01e78f783de3c7bd555555555555567803c7bd556f5555555555555583c7879ef3c780f3c7bc7aaaaaaaaacf00f6f555555555555679eaaaaaaaaab1e3de0f00f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb0f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab4bf7678f0f3de78f0f555bd5555555555678079ef3de780f3c7bc1ef55555555555555599fbb3c7879ef3def55555555560f1e1e7aaaaab7aaaaab783c0f1e1e7bcf79e0f555555555559e7aaab079eab7aaab3c0f5bd56f5555555).1
private def s6 : State := .scan 6926373909 13429640928 73 3
private def z6 : Certificate := (decode 4096 0x781e7bcf1ef079eaaaaaaaaaaab65fdd9e3c3c1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaae07f76f3c1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf7601e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb0078f783de3c79e7aaaaaaaaaaac1ef07bc78f3deaaaaaaaaac3c1ef1e3deaaaaaab781ef5bdeaaaaaaaaaaaaaaaaaaab078f0f00f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fddbcf1e03cf1ef07bc78f3cf555555555555555600f3c7bc1ef1e3cf3d55555555555555803c7bc1ef7aaaaaab07bc1ef55555878f55bdeaaaaaaaaaaaaaaacf1e1e3cf1e03cf3d5555559e0f555556f3c07aadeacf5555555555).1
private def s7 : State := .scan 6926373909 13429640928 59 3
private def z7 : Certificate := (decode 4096 0x3def1e78f0f3de79ef03c0f3de78f787aaaaaaaaaaaaae17f7678078f3c78f783de7bc0f03cf79ef5555555555555555555763fbb3c7bc1e1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaac0f3c78f783de7bc0f7aaaaaaaaaaaaaac79e3c7bcf5555555555555555555555555555687eede0f78f3c7878f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaec7f76f3c0f78f1e78f1ef07bcf781e079ef3c7bd555555555555555555555555743fbb0f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaad07f7600f1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaab0f07bc78f3c78f7bd55555555555bc0f1e3cf3d55555878f3cf5555581e7bd5563deaaaaaaaaaaaaaaaaaaaaaaaacf7d555).1
private def s8 : State := .scan 95823 177144 41 5
private def z8 : Certificate := (decode 4096 0x3c7bd59ef79ef3c079e3de0f78f1e78f1ef078f7af97f76781ef5564bfbb03deaaaaaaaaaaaaaaaaaaaaaaaaaaab8bf763c9fd55561fd5987b7ab3c78f783c0f1e1e7bcf7aaaaaaab7aacf55679edeaaaaaaab5f8f0fde3c1e78f0f3de7bcf0f55555555555d1fbb078f0f3de7bd55555559eaab303c7879ef3deaaaaaaadeab1e78f0f3def55555560f0f7aaaacc7aaaac78f66f56f555601e3c3deaaaab3d558f559bc79ef56f55bd555555567d5).1
private def s9 : State := .scan 209181609 403888320 67 3
private def z9 : Certificate := (decode 4096 0x7879e3c7bc1ef3de07aaaaaaaaaaaabf1fdd9bc79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf76079e3de0f78f1e79eaaaaaaaaaaaaf6fdd983c079e3de0f78f1e79eaaaaaaaaaaaaaab6bf7661e3cf79e03cf1ef07bdeaaaaaaaaaaaab379ef3c079e3de3d555555556780f5555555555555558f00f3c7bc1ef1e3cf1e3de0f79ef55555555555555555555adfbb3c7879ef3c780f3cf5555556783d55555555555566f1e1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd980f3de7bcf01e78f78f555555555555559878f3de783d555559bcf79eb7aaaaaaaac1e1e7bcf7bd5555556603cf7bd55566f555555).1
private def s10 : State := .scan 3545451 6731472 59 4
private def z10 : Certificate := (decode 4096 0x3c1ef03de0f78f1e78f1ef07bcf781ef55555555555555555555c0feecf1e1e3cf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaade78f01e78f783deaaaaaaaaaac01e78f78f55555555807b3d55555555555555567bc1e3c3c79ef3c07bd5555556f3c787aaacf55555555678f55555556f1f55bc78f0f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f7678f0f1e7bcf0f55555bcf3dbd5555555556603cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f7678f0f3de7bdeaaaaaaaaacc783c3cf79ef3c07bd55555555555980f3de7bcf0f55555555981ef3deaab31edef5bcdeaaaaaac1e1e7aaaab31ef5555558f078f0f3d55555bd55981e7aadeab31e79bd5bd55555).1
private def s11 : State := .scan 166636197 323110656 71 3
private def z11 : Certificate := (decode 4096 0x3c79e3c3cf79e78f783de3c79e3c7bdeaaaaaaaaaaaab01fdd9e00f1ef07bc78f3cf555555555559e3de0f0f1ef555607ab7aaaaaaaaaaaaaaaaaaaaaacde3c3cf1e3def555557e3fbb300f78f1e79eaaaaaaae87f7661e03cf1ef07bc78f55555555555adfbb379ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf01e78f783def555555678f7bd55555555555555583c3cf79e3c079e3de0f78f1e7bd5555555555555567803c7bc1ef5555559eaaaaaaaaaaab301e7bcf1e03cf1ef07bdeaaaaaaaaaab3c01e7aadeaaaaaaaaab30f1e78f01e79eaaaaaacf07aaaaab379ef3d6f5555555555).1
private def s12 : State := .scan 152454393 296184768 89 3
private def z12 : Certificate := (decode 4096 0xf1e78f783de3c79ef55555555556f7eede780f3c7bc1ef1e3deaaaaaaaaaaab9bf7600f3c7bc1ef1e3d555555555555803c7bc1ef55555583de0f7aaaaac3c1ef5556f0f555555555555556607bcf1e03cf1ef07bd55555555559e00f1ef5559e3d555555555663cf1e03cf1ef07bd5555555555803cf1ef1eaaaaaaab0078f7aaac3d63d555555556f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaacf01e78f78f55556f55555558f1e03cf1ef1eaaaaaaaab3c01e7aadeaaaaaaccf79e03cf1ef07bd55555555580f3cf559eaaaaacf01ef6f5555bd555555).1
private def s13 : State := .scan 152454393 296184768 79 3
private def z13 : Certificate := (decode 4096 0x1e78f03deb89fdd9878f3deaaacc7f763c79e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555555e8feecf78f1e7bd5555723fbb33def783de3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555555555e0feecf78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feec01e3deaab3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaab0f58f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaac7bc1ef1e3cf1e3def555555555556f07bc78f3cf5555561e3cf7aaaab1e3deaaaaaaaaaaaaaaaaaaaaac1e1e07bc78f3cf5555555b0feede78f1ef07bc78f3deaaaaaaaaabfbf760f3c7bc1ef1e3cf7aaaaaaaaaaab3bf7600f1ef07bc78f7aaaaaaaaab07bc1ef1e3d555555561e0f7bd5556f03dbdeaaaaaaaaaaaaaaaaacc7d55).1
private def s14 : State := .scan 10214444331 20140564224 109 2
private def z14 : Certificate := (decode 4096 0xf7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd9e1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd9fdd80f78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef5555555555555555555555555555555763fbb3de3c79e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555556a3fbb1e3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f76f07bc78f3c78f783de7bc0f03cf79ef5555555555555555555556f1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f03d555555555555555583c78f783de7bc0f7aaaaaaaaaaaab3c0f783de7bc7aaaaaaaac7bcf5555555555555555555).1
private def s15 : State := .scan 152454393 296184768 67 3
private def z15 : Certificate := (decode 4096 0x7bde3cf3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0c7fdd9e3c3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae37f76f3cfd555555555a1fbb1e3cf1e1e3f8bfbb79e1ef07bcf7aaaaaada7f763c78f783def5555555a4feec007bc78f3cf5555555b0feec783de3c79e7aaaaaaaac87f761e0f78f1e79eaaaaaaaade078f1e7bd555561e3cf7aaaab03cf7aaac1ef567aaaaaaaaaaaaaaaaaaaaaaaacc3cf1e1e7bcf1e3c7bdeaaaae27f767803de0f78f1e79eaaaaaaaab41fdd9e3de0f0f1e7bd555581e7bd5561edeaaaaaaaaaaaaaaaaaaaaaab31f555).1
private def s16 : State := .power 152454393 296184768 59 1 2
private def z16 : Certificate := (decode 4096 0xf1e1e7bcf79e03cf1ef03de7bdeaade7f761ef3def555673fbb0f783de7bd5555633fbb0f1ef07bdeaaaaaea7f76781ef7aab7aaaaaaaaaaaaaaaaaaaaaab93f76f1e1e7bcf7878f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae13fdd9e03de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8dfdd9e3de0f7bde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f760f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca7f760f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03cf79e3de0f7aaaaaaaaaaaaaaacf01e079ef3c7bdeaaaaaaaaaab000f3de7bd55555607bd5555555555555555555555555555555555589fbb).1
private def s17 : State := .scan 7165356471 14216868864 211 2
private def z17 : Certificate := (decode 4096 0x7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d55555555555555555555555555555555555555555555555555555555555555555555731feec0f3cf3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab90ff7678f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555555555555555555701feec1e3c78f0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3deaaaaaaaaaaaaaaaab3c00f07bcf1e1ef55555555563c1ef3d55555555555555555555555555555555555).1
private def s18 : State := .scan 7165356471 14216868864 151 2
private def z18 : Certificate := (decode 4096 0x1ef1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f0787bd55555555555555555555555555555555555555555555555555556acffbb1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f5555555555555555555555555555555555555555555555555555555555555555555555555555a63feec79e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab307fdd9e3c7bc1e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8cff7679e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf93fdd81f555555555555555).1
private def s19 : State := .scan 3545451 6731472 43 4
private def z19 : Certificate := (decode 4096 0x79e3c7bc7bc79e3c3cf79e3cf79e3def5555576bfbb3c01e3de0f79ef03c0f3deaaaaaaaaaaaaaaca7f7678f783c3c79e3c7bc1ef3de07aaaaaaaaaaaaaaac0f3c78f783de7bc0f555555555555560f1e3de0f79ef03d55555555555678f1ef079edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0fdd9ef078f0f3de78f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaac47f767803c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaacf1ef07878f3cf555558f07bd5bd5555555555555555555559e3c3cf79e3c01e3deaab7aaaaadeaaaaaaaaaaaaaaaab3cf3c7bc1f3faaaaaabbbf763c1fde5faaaaaacf1e3de3cf1e1e7bcf3dec57f7678078f1ef07bcf78f555555555693fbb3c7bc1e1e3cf1e3def5555555581e78f1ef7aaaaaab078f1ef7aaaaacf1eaaaaaaaaaaaaaaaaaaaaaaaabc3f766f1e7bc7bde0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d55555555555555555555555555555555555555555555555555555555555557a1feecf1e1e1e7bd57e3fbb379ef0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb3c079e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaab07bd5663de0f0f1e79eaaaab03cf7aaac1ef56f55555555555555555555555563f5555558f1f5555).1
private def s20 : State := .scan 5959903131 11598326256 79 3
private def z20 : Certificate := (decode 4096 0xf1e1e0781e7bcf1ef7aaaaaaaaaba5fddbcf3de0f79ef03c0f3de7bd5555555555555633fbb078f783de7bc0f03cf7aaaaaaaaaaaaaaaf27f76007bc78f3c78f783de7bc0f03d5555555555555555555f0feec07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaae87f761e0f78f1e78f1ef07bcf781ef5555555555555555555bc0f1e3cf1e3de0f79ef03d555555555555555878f3c78f783de7bc0f5555555555555558f1e781ef7aab7aaaaaaaaaaaaaaaaaaaaaaaacf1e1e3cf079e3de0f78f1e78f1ef07bcf78f555555555555555555555edfbb3c01e3de0f78f1e79eaaaaaaaaaab3c7bc1ef7aaaaaaaaaaaaade7801e78f783de3c79e7aaaaaaaaaaaaaab0078f783de3c7aaaaaaaaac1ef07bdeaaaaac3c1ef5556f7aaaaaaaac0078f783def555555678f555555800f5bd5bd555555555555).1
private def s21 : State := .scan 216847449 419476992 79 3
private def z21 : Certificate := (decode 4096 0x78079e3de0f78f1e7bd555555555555737eecc3de780f3c7bc1ef1e3d5555555555555657eecc0f79ef3c079e3de0f7aaaaaaaaaaaaab31e7bcf01e78f78f55555555555bcf79e03cf1ef07bd5555555555558f79e03cf1ef55555555599ef3c079e3deaaaaaaacf01e79eaaaaac0f5555555555560f0f1e7bcf01e78f78f55555555555bcf1e03cf3d555555803deaaab07aaaaaaaaaacc078f3de780f7aaaaaaade78f07aaab03d56f5555556607bcf3dbd55598f3def556f3def6f5563def559bd555555).1
private def s22 : State := .scan 2970513 5668608 71 4
private def z22 : Certificate := (decode 4096 0x78f3c78f783def55555555557a3fbb3c7878f3c079e3de0f78f1e79eaaaaaaaaaaaaaaaeafddbcf1e03cf1ef07bc78f3deaaaaaaaaaaaaaab0079e3de0f78f1eaaaaaaaaaaaac01e3de3d555583deab1eaaaaaaaaaaaaaaab078f0f1e7bcf01e78f783de3c7aaaaaaaaaaaaaaab79e3c079e3de0f7aaaaaaaaaab0079e3de3d5555555601edeaaaaaaaaaaaacf1e1e3cf3dbd55bcf555555555981e3c3cf79e3c079e3deaaaaaaacf03d555555555559e7aaab1f563c1e1e3cf79e03deaaaaaab79e3c3d5567aaaaaaab301e3cf79e1eaaaab79e7b7aaaaab303def5599ef6f7aaaaaab07ab31e6f55555).1
private def s23 : State := .scan 199024371 385465344 79 3
private def z23 : Certificate := (decode 4096 0x3c3de0f78f1e79eaaaaaaaab41fdd980f3c7bc1ef1e3cf7aaaaaaaaaaaaf6fdd983cf01e78f783def55555555555d5fbb30f79e03cf1ef07bd55555555555e5fbb79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaac7bcf01e78f783deaaaaaaaaaaab33de780f3c7bc1ef1e3d55555555555559e03cf1ef07bdeaaaaaaaaab01e78f7aaacf3d6f555555555555560f0f1e7bcf01e78f783de3c7aaaaaaaaaaaaaaab79e3c079e3de0f7aaaaaaaaaab0079e3de3d5555555601ecf555555555555980f1e7bcf01e78f783deaaaaaaaaaaaade78f01e78f7aaaaaaab0079e7aaaaab03d555555556607bcf1e0f55567aaaacc79e3c3d55607aadeaaade7bcf0f5559eaab1e3c3d556f5599ef3d655555555).1
private def s24 : State := .power 199024371 385465344 73 1 2
private def z24 : Certificate := (decode 4096 0x3de0f79ef555555b4feecf1e1e7bcf1e03cf1ef07bc78f3deaaaaaaaaaaaaaab3c01e3de0f7bd5555559e3def555555555555555558f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f555555555555555555555555555555555793fbb1e3cf3d555d8feecc3c1ef1e3cf7aaaaaaab21fdd980f3c7bc1ef1e3d555555555677eecc03cf1ef07bdeaaaaaaaab9bf7603cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaaac6fdd8079e3de0f7aaaaaaaaac6fdd99ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf01e78f783de3c79e7aaaaaaaaaaaaaab00f678f783def555555678f783deaaaab1ef1eab7aaaaaaaaaaaaaaaab).1
private def s25 : State := .scan 175260267 340116480 73 3
private def z25 : Certificate := (decode 4096 0x3c78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfdd9e3c3c1e3deaabd1fdd9bcf79ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaaad07f76780f3c7bc1ef1e3cf1e3de0f79ef55555555555555555587acc7bc1e1e3cf7aaaab03deab1ef555555555555555555555558f3c1e79eaafc7f7661e0f783def55555c0feecde7bc1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb3c079e3de0f78f1e79eaaaaaaaaaab3c7bc1ef7aaaaaaaaaaaaaaaaaab07879ef3cf01e78f783de3c7bd5555555555557d7eecf0078f783deaaaaab3c7bdeaaaaaaaaaaaaaacc079ef3c780f3c7bc1ef7aaaaaaaaaaacf0078f78f555567aaaaaaaaaab30f1e78f01e78f7aaaaaaab3c03dbd55555566f3de783d555bd555555555).1
private def s26 : State := .scan 11742437889 23127920640 73 2
private def z26 : Certificate := (decode 4096 0x1e78f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555788ffbb1e78f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeb3fdd9e3c3cf79ef79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555613fbb3c079ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555a0feec3d663de0f0f1e78f1ef07bcf7aaaaaaaaaaaac0f3c78f7bd55555583c78f7bd55556f55555555555555555555555).1
private def s27 : State := .scan 10340355753 20072540928 73 3
private def z27 : Certificate := (decode 4096 0xf3c7878f1e78f1ef07bcf7bd5555555555763fbb79e07bc78f3c78f783de7bd55555555555555d0feec3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaab41fdd803c7bc1ef1e3cf3d555555555560f783de3c79e7aaaaaaaaaac3c1ef1e3cf3d55555555bc0f1e3cf3d55555878f3deaaaac0f3deaab07bd5bd555555555555555555555560f1e1e1ef07bc78f3c78f783de7bd555555555555555683fbb79e1e78f783de3c79e3c7bdeaaaaaaaaaaaaaab3bf7603cf1ef07bc78f3c78f7bd5555555555555556b7eec01e3de0f78f1e79eaaaaaaaaaab07bc1ef1e3cf3d55555555561e0f78f1e7bd55555556f03deb3dbd5555555555555555559e3c3c79e3c079e3de0f7aaaaaaaaaab3c01e7aadeaaaaaab79e0079e7aaaaab03d555603d55bd5555555555).1
private def s28 : State := .scan 2970513 5668608 59 4
private def z28 : Certificate := (decode 4096 0x1ef07bc79e3c3c79ef03d5555fcfeede7878f783de7bdeaaaaaaabc9fdd879e3c7bc1ef3def5555555555f8feec03c1ef1e3cf1e3def5555555555590feec3de0f78f1e78f1ef7aaaaaaaaaaaad07f761e0f78f1e78f1ef7aaaaaaaaaaab781e3c79e7aaaaab0f1e79eaaaab03cf3d55583deacf3d555555555555555555555555567afeaaade3cf9fd58f1e78f0f3de78f78f1e79eaaaaab11fdd9e00f1ef07bc78f3cf555555555559e3de0f0f1ef555607ab7aaaaaaaaaaaaaaaaaaaaaacc7f5556f1e3c0f79ef7aaab39fdd9e3c3c3cf1ef07bc78f3cf55555555555777eede78079e3de0f78f1e79eaaaaaaaaaaaaab1bf7600f3c7bc1ef1e3cf7aaaaaaaaaaaaaac01e3de0f78f1e7bd555555555583de0f78f1eaaaaaaab0f07bdeaaab787aaaaaaaaaaaaaaaaaaacefc3f5559f555).1
private def s29 : State := .scan 139614111 272093184 79 3
private def z29 : Certificate := (decode 4096 0xf3c7879ef3def078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb7f76780f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab59fdd9e3de0f0f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaac783c78f783de7bc0f03cf79e3def555555555555555555559e3c7bc1e3de07bd55556780f5559eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07879ef3de7807f27f7678f783cf67aaaaaaaaaaaaaaaaaacc079ef3de7807bc78f555723fbb3c7bc1ef7aaaaaaaaaaaaaaaacc3c79e3deb11fdd9e00f1ef5559e3d5555555566f3de780f3c7bc1ef1e3cf1e3de0f7bd5555555555555555678f783c3c7bd55581eadeaaaaaaaaaaaacf01e78f7bd555bd555555555555).1
private def s30 : State := .scan 139614111 272093184 71 3
private def z30 : Certificate := (decode 4096 0xf0f3de7bcf01e78f783de3deaaaaaaaaaaaaaaaaaae4fdd9bcf1e1e7bcf780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555555555bc7fbb3c079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf5fdd9e3de0f79ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555557d3fbb03c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f760f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03cf79e3de1eaaaaaaaaaaaaab3c0781e7bcf1ef7aaaaaaaaaaac003cf7aaaab3d555555555555555555555555555555555f1fbb1f55).1
private def s31 : State := .scan 9354145437 18502336512 127 2
private def z31 : Certificate := (decode 4096 0x3def3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd555555555555555555555555555555555555555555555555555555555555555555555ac7fbb3c7bc1ef3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f555555555555555555555555555555555555555555555557ebfbb0079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab95fdd80781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555555555555555564bfbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef0783d5555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaac0f3c78f783cf555555678f03cf5556f55555555555555555555555555555).1
private def s32 : State := .scan 6561863217 12794048256 101 3
private def z32 : Certificate := (decode 4096 0x1e78f1e78f1ef07bcf78f555555555555663fbb3c01e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaab3c7bc1e1e3cf3d55556079e7aaab079eab7aaaaaaaaaaaaaaaade781ef07bc78f3c78f783de7bd5555555555555555c0feec01e3de0f78f1e78f1ef7aaaaaaaaaaaaaac1ef07bc78f3c78f7bd55555555555561e0f78f1e79eaaaaaaaade078f1e79eaaaaac3c79e7aaaaac0f3deaab0f6f55555555555555800f1ef07bc78f3c78f7bd5555555555555678f783c3c79ef5555607bd56f555555555556001ef07bc78f3deaaaaaaaaac3c1ef1e3d555555bc0f6f7aaaaaab07bc3d55561ef5bd555555555).1
private def s33 : State := .power 2970513 5668608 47 1 3
private def z33 : Certificate := (decode 4096 0x1e3c781e78f783de3c79e3c7bcf55555555555555555cdfbb78f3cf79ef3c079e3de0f78f1e78f1ef03cf7aacf6f5555555555555555555555555b9fbb3c3c3cf79ef3c079e3de03de07aaaac17f767bcf78f5556f3fbb00f79ef7aaaab59fdd81ef07bcf7bd555555b4feecf03de0f79ef55555563de7aaaaaaaaaaaaaaaaaaaaaaaaae4fdd83c7879ef3de780781ef55568bfbb1ef3de07aaaaade7f761ef07bcf781eaaaaaaab19fddbc0f3c78f783de7bdeaaaaaaaaac27f763cf1e3de0f79ef7aaaaaaaaaafc7f763c1e3c7bc1ef7aaaaaaaacf03def556f5555555555555555555555559e3c3d7eaaaaaaaaaaaaac78f01e78f783de3c79ef5555555555555637eecde3c3cf79ef1ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555700ffbb3c03f55555555599fbb3eaaaaab).1
private def s34 : State := .scan 127732059 249418752 113 3
private def z34 : Certificate := (decode 4096 0x780f7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd55555555555555555555555555e0feecf1ef07878f3c78f783de7bdeaaaaaaaaaaaac0f3c78f783de7bd555555555583c78f7bd5555679eaaaaaaaaaaaaaac079e3de0f78f1e78f1ef07bcf7bd555555555555555558f783de3c79e3c7bc1ef7aaaaaaaaaaaaaab781e3c79e7aaaaab0f1e79eaaaab03cf3d55583deadeaaaaaaaaacf1ef07878f3cf5555581e7bd5561edeaaaaaaaac3c1e1e3cf7aaaab03d5bd55555bc07b7acf6f5555555555).1
private def s35 : State := .scan 127732059 249418752 101 3
private def z35 : Certificate := (decode 4096 0x1e7bcf01e78f7bd5555555556f3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feecf01e79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb3c7bc1e1e3cf1e3de0f79ef03c0f3de7bd555555555555555555556079e3c7bc1ef3de0781eaaaaaaaaaaaaaaaac1e3c7bc1ef3de07bd5555555555559e3c7bcf5555555555555555555558f79e03cf1eaaaaaaaaccf79ef1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd80f0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb3de0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fdd8f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555556f03c78f3c78f783de7bc0f7aaaaaaaaaaaaaaaac3c79e3c7bc1ef3de07aaaaaaaaaaaaaaac0f3c78f783de7bc7aaaaaaaaaaaac1e3c7bc1ef3deaaaaaaaab3c0f7bd55bd55555555555555559f555).1
private def s36 : State := .scan 10090832661 19953500160 149 2
private def z36 : Certificate := (decode 4096 0x1e0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55fddbde079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef55555555555555555555555555555555555555555562bfbb1e1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab79fdd9e1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555633fbb1ef03cf781e079ef3c7bc1e3c78f78f3de3d5555555555555555555555558f781e079ef3c7bc1e3c78f78f3def555555555555555555555559e03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3deaaaaaaaaaaaaac0f1e78f783deaaaaaac78f783deaaaaab3c3deb3dbd55555555555555555555555).1
private def s37 : State := .scan 10090832661 19953500160 109 2
private def z37 : Certificate := (decode 4096 0x3cf0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7aff767879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad0bfdd80f0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef03d55555555555555555555555555555555555555555555555555555555555555d87fbb3cf78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef55555555555555555555555555555555555555555555555555555555641feec7878f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9dfddbc1f5555555555).1
private def s38 : State := .scan 9324440307 18456987648 163 2
private def z38 : Certificate := (decode 4096 0x3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555555555555555555555555d6feecf03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab35fdd8f780f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd8f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e78f783c78f1ef1e7bc1e0f55555555555555555558f1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaacf0f078f1e3de3cf78f5555555555556078f1e3de3cf7bd555555555560f1e1ecf55555555555555555555555555).1
private def s39 : State := .scan 9324440307 18456987648 127 2
private def z39 : Certificate := (decode 4096 0xf78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557c5feecf3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555759feec78f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555a27fbb783cf3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d55555555555555555555555555555555555555555555555555555555555887fbb79ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf555555555555555555555555555555555555555555555555555555555907fbb0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d55555555555555555555555555555555555555555555555555555567bfbb1f555555555).1
private def s40 : State := .scan 127732059 249418752 71 3
private def z40 : Certificate := (decode 4096 0x1e7bcf01e78f783de3c79eaaaaaaaaaaaaaaab4bf7663de7bcf01e78f783de3c7aaaaaaaaaaaaaaaac2fddbcf79ef7bc1e03cf79e03cf79e0079e1e0f0f3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace5ff767bc7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555744ffbb02fd5555555f9fbb1ef0f3def03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab127fddbcf3f55555e9fbb07879ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaaab301e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaaab303de7bcf01e78f7bd5555555555667d5555555).1
private def s41 : State := .scan 8558047953 16960475136 199 2
private def z41 : Certificate := (decode 4096 0x3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd55555555555555555555555555555555555555555555555555563bfbb01ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef55555555555555555555555555555555555555555555555561bfbb03c79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7bd555555555555555555555555555555555555555563c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef555555555555555555555555555555555555559e1e0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f03de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaac7879ef0780f3de780f55555555555555583de0f01e7bcf0f5555555555558f0780f3de787aaaaaaaaaaac0f01e7bcf0f555555555560f03d55555555555555555555555555).1
private def s42 : State := .scan 8558047953 16960475136 157 2
private def z42 : Certificate := (decode 4096 0x1ef0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4cff761e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac93fdd9e00f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd55555555555555555555555555555555555555555555555555555555555555555e47fbb1ef03c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff7f761e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d555555555555555555555555555555555555555555555555555555defeecf7d5555555555).1
private def s43 : State := .scan 8558047953 16960475136 127 2
private def z43 : Certificate := (decode 4096 0x3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad05ff7678f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab627fdd8f1e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf41ff76f07bc1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd2ff76f3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555645feec7d5555555).1
private def s44 : State := .scan 7536191481 14965125120 271 2
private def z44 : Certificate := (decode 4096 0x1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef5555555555555555555555555555555555555555555555555555555555555557e1feec3c1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab30ff76781e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f5555555555555555555555555555555555555555555555555555555555583c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783de78f01e3cf1e1e7878f55555555555581e78f0f3c3c7aaaaaaaaaab078f0f3c3deaaaaaaab3c781ef56f55555555555555555555555555555555).1
private def s45 : State := .scan 7536191481 14965125120 199 2
private def z45 : Certificate := (decode 4096 0x7879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab56ff7600f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556e5feec0f3cf0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4cff7678f0f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781ef555555555555555555555555555555555555555555555555555555555555555555555555555d27fbb078f1e3df555555555555555555).1
private def s46 : State := .power 2970513 5668608 43 1 3
private def z46 : Certificate := (decode 4096 0x1eb3c78f78f03cf1ef07bc78f3c78f783def5555555555555555555737eecf3cf79e03cf1ef07bc78f3c78f783de7aaaaaaaaaaaaaaaaaaaaaaab4bf76079ef3de780f3c7bc1ef1e1ecf1e3de0f1ef567aaaaaaaaaaaaaaaaaaaaaaaaaaecfdd9e3c3cf79e3c01e3cf1e3de0f79ef7aaaaaaaaaaab31fdd9e3de0f0f1e78f1ef7aaaaaaaac0f3c78f7bd55555583cf559e7aaaaaaaaaaaaaaab3c01e3de0f0f1e79eaaaab03cf3d55583deadeaaaaaaaaacf1ef078f59eaaaaaaaaaaaaaaaaaaaaaaaaaaab3cf79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d5555555555555555555555555555555555555555555555555555555555555ea7fbb1e3cf78f1e78f555555623fbb07bc78f3c78f783c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3eff767dfaaaaaaaaaaaaaaba1fddbc7bcf00fd5555d5fbb3eaaaaaab).1
private def s47 : State := .scan 4993432353 9767011584 109 3
private def z47 : Certificate := (decode 4096 0x3c01ef3de07aaaaabb9fdd8f07bcf781eaaaaaaae67f760f1ef07bcf78f55555555653fbb780f1e78f1ef07bcf7aaaaaaaaaaacc7f761e3cf1e3de0f79ef55555555555581e78f1ef07bdeaaaaaaaaac79e07bdeaadeaaaaaaaaaaaaaaaac00f783de7bc0f555555558cfeecf1ef07878f3c78f783def5555555555581e78f1ef7aaaaaab1e78f555555555555555800f78f1e78f1ef07bcf7aaaaaaaaaaaaac47f7601ef1e3cf1e3de0f7bd5555555555555d0feede078f1e78f1ef7aaaaaaaab0f1e79eaaaab03cf3d5558f3c7aaaaaaaaaaab07bc1e1e3cf3d55556079e7aaab1e79eaaaaaaaaab0f07878f3cf5555581e79eaaac7aaaaaab7803c79e7aaaaac0f3deaab7aab01e7bd5563cf555581ef55bd555555555555).1
private def s48 : State := .scan 109908981 215407104 145 3
private def z48 : Certificate := (decode 4096 0x1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f03cf79e3def55555555555555555555560f1e3de0f79ef03c0f3de7bd55555555555555555678f1ef078f78f5559e7b7aaaaaaaaaaaaac079e3c7bc1ef3de0781e7bcf1ef55555555555555555555583c78f783de7bc0f03cf7aaaaaaaaaaaaaaaab3c0f783de7bc0f7aaaaaaaaaac7bc0f3de3d5558f7bd5679ecaaaaaaaaaaaac03c78f783de7bc0f03d555555555555556781ef07bcf781eaaaaaaaaac7bc0f3deab1ef567aaaaaaaaaac1e07bc1ef3de3d555555563de7aaaaab3c7bd5555555).1
private def s49 : State := .scan 13958440587 27572109312 131 2
private def z49 : Certificate := (decode 4096 0x3c781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555555b2feec79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555555555560bfbb7807bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd9e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba9fdd83c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd83c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaab1ef03cf781e079ef3c7bdeaaaaaaaaaaaab1ef03c0f3de78f7bd5555555555559e03c0f3de78f7aaaaaaaaaab000f3deaaaacf555555555555555555555).1
private def s50 : State := .scan 109908981 215407104 113 3
private def z50 : Certificate := (decode 4096 0x1e03de7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555555555555555555721feecf1ef078781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555555555b2feec3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd81ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace7f7678f1ef078f781e079ef3c7bc1e3c78f78f3def555555555555555555555559e03c0f3de78f783c78f1ef1ef5555555555555555555580079ef3c7bc1e7aaaaaaaaaaac0f3c78f783deaaaaab3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac078fd678f783c78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb03cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef07bcf781e079ef3c7bc1e3c7bd55555555555555555555555559e3c7bc1e3de0781e7bcf7aaaaaaaaaab3c0781e7bd555555580f6f5555555555555555555563de0f3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb1fdd81e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555560f1e3de0f79ef03c0f3de78f783cf555555555555555555555559e3c7bc1e3de0781eaaaaaaacf01ef555607bd5555555555555555556f1f55555555).1
private def s51 : State := .scan 11980078929 23694781440 151 2
private def z51 : Certificate := (decode 4096 0x1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb5fdd83c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe5fdd8781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555555555555555a2feecf03de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555559cfeec7bc0f3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaab1ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef55555555555555555581e3cf1ef079eaaaaaab1e3de0f3d5555559e1e0f7aaab03deaab3d55555555555555555555555).1
private def s52 : State := .scan 11980078929 23694781440 113 2
private def z52 : Certificate := (decode 4096 0xf7bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556d5feec079e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def5555555555555555555555555555555555555555555555555555555555555555555f47fbb3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc3fdd8f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555555555601feede0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f555555555555555555555555555555555555555555555557ebfbb7d555555555).1
private def s53 : State := .scan 11100807081 21971524608 151 2
private def z53 : Certificate := (decode 4096 0xf1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad03fdd81e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5dfdd878f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd55555555555555555555555555555555555555555555555555e6feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef5555555555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f01e7bcf3d55555555555555555555555555581e78f1ef078f1e3de3cf78f5555555555555559e3c0f1e3c7bc79ef7aaaaaaaaaaac1e3d55555555555555555555555555).1
private def s54 : State := .scan 8682809499 17232568320 263 2
private def z54 : Certificate := (decode 4096 0x3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd5555555555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e787bd555555555555555555555555803c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaab003c1ef3c7878f1e78f3d5555555555555558f03cf1e1e3c7bd55555555bc1e1e3d555563c1ecf555555555555555555555555555).1
private def s55 : State := .scan 8682809499 17232568320 211 2
private def z55 : Certificate := (decode 4096 0x1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf93fdd81e0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab68ff760f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef5555555555555555555555555555555555555555555555555555555555555555555751feecf00f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb0ff76783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f78f5555555555555555555555555555555555555555555555555555555555555661feec1e1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555555555555555555a07fbb1f5555555555555).1
private def s56 : State := .scan 8682809499 17232568320 173 2
private def z56 : Certificate := (decode 4096 0xf7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad01ff763de01e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae4bfdd9e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555745feecf3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9cff7607d555555555).1
private def s57 : State := .scan 7363901727 14647683072 397 2
private def z57 : Certificate := (decode 4096 0x78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555678f03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaab3c00f3c3cf1e07bc01e3c1ef5555555555555555555581e1e78f03de00f1ef5555555555555556079e3c0f7803c7bd5555555555555581e3c0f7803deaaaaaaaaaab3c01ef007aaaaaaaac0f0f56f55555555555555555555555555555555).1
private def s58 : State := .scan 7363901727 14647683072 353 2
private def z58 : Certificate := (decode 4096 0x1e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbcff763c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d555555555555555555555555555555555555555555555555555555555555555555555555583c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e1f55555555555).1
private def s59 : State := .scan 7363901727 14647683072 283 2
private def z59 : Certificate := (decode 4096 0xf7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef55555555555555555555555555555555555555555555555555555555680ffbb0780f3c78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabdaff760f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d555555555555555555555555555555555555555555555555555555555555555555555635feec003de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1ef555555555555555555555555555555555555555555555555555555555555555555555555555997fbb1e07879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0f55555555555555555555555555555555555555555555555555555555555555555555555555555705feede7d55555555555555555).1
private def s60 : State := .scan 109908981 215407104 67 3
private def z60 : Certificate := (decode 4096 0x3c1ef3de0781e7bcf03c3d556c2ffbb3c3cf01e1eaaaaaaaaf79ff760f03de78f1ef03cf1e1e0f0f07878f1e7878f3c3d55555555555555555555555555555555778ffbb03c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c7bd55555555555555555555555555555555555555668ffbb1e1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c7bd555555555555555555555555555555555555555555555555cc3feec3c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef555555555555555555555555555555555555555555555555555d83feec00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7bd555555555555555555555555555555555555555555555555555555b03feee7f5555555555555555555555555acfeec3deb89fdd98f1e7aaacc7f7663de3de0f78f01ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07bd555555555555555555555555555555555555555555555555555555678ffbb3c1fd555555555580feec1e78f783def5555555677eecc1e03cf1ef0f555555555b5fbb307bcf79e03cf1ef555555555717eecc79ef3c079e3d555555556f3de0f0781ef07bcf783c079ef3c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab217fdd9e03de1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab82ff7678f783efd5555555555558f79e03cf1eaaaaaaaaccf78fd67d55555555555).1
private def s61 : State := .scan 3959693829 7739775648 73 3
private def z61 : Certificate := (decode 4096 0x1ef3c079e3de0f78f1e78f1ef07bcf781ef55555555555555555555555555657eec3cf79ef3c079e3de0f78f0f678f1ef078f781ef555559e03deaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaafcfdd9e3c3cf79e3c00f1ef07bcf781e079ef555555555555555e4feecf1ef07878f3c78f783de7bc0f7aaaaaaaaaaaaaaab03cf1e3de0f79ef03d555555555555583c78f783de7bc0f5555555555559e3c7bc1e3deacf55555555555555555555559e00f1ef07878f3c78f783de7bdeaaaaaaaaaaaac0f3c78f783de7bd555555555583c78f7bd5555679eaaaaaaaaaab3c7bc1e03cf7aaac3dbd5558f555555555555555555555).1
private def s62 : State := .scan 92085903 175903992 37 4
private def z62 : Certificate := (decode 4096 0x1ef1ef1e7bc3c78f3c78f783de7bc0f555555555555555a8feecf1e1e7bcf1e03cf1ef07bc78f3c78f783c0f5592feecf0f567aaaaaaaaaaaaaaaaaaaaaaab3c01e3de0f1ef5f2feec3de07aaab85fdd83de7bc0f55555773fbb3c78f783c7bd59eaaaaaaaaaaaaaaaaacf1ef0780f3c78f783de7bd555555555583c78f783de7bd55555555678f55555601e3c7bdeaaaab3c7aaaac1e3d55bd55555555555555555555555555572fbb1e3d5b3eecde78f1ef1e3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb3df55555556798f1ef07803c0f3de78f783c78f7aaaaaaaaaaaaaaab25fdd9e3c3cf79e079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eecf0078f783de3c79e7aaaaaaaaaaacf1ef07bdeaaaaaaaaaaaaaaaaaaab078f0f3de78f01e78f783de3c79e7aaaaaaaaaaaaaaab3c01e3de0f7bd5555559e3d555555555555559e3c3cf79e7b7aaaaaaaaaaacf03c7879ef3c780f3c7bc1ef7aaaaaaaaaaacf0079eab7aaaaaaaaaaaab3cf55560f3d56f55555555555).1
private def s63 : State := .scan 95823 177144 31 5
private def z63 : Certificate := (decode 4096 0x1e47fab07b17dd98f1e3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7801e3d5963feec1e7bd5618ffbb078f1ef00f1e3de3c7aaaaaaaaac1e3d5555555555555555555555555555555555555555555555555555555555555555555555555557e1feede07faaaabe7dd9e78f1e0f79ef1eaaaaad67f76f1e7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaab41fdd9e03cf1ef07bc78f3c78f783def5555555555555555555737eec3cf79e03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaaaaaad2fdd9e3c3c79ef3c079e3de0f3c7bc1ef3def5555555d4feec1e3c7bc1ef3def555555555c4feec79e3d555555555555555556f3f7f5555555555555555d3eecd7f4fe3c1fd55555560f1e3d5583deab1e7aaaaaccf79e3cf1e3de0f79ef1eaaaaaaaaaaadc7f763c79e7bcf79e03cf1ef07bc78f3c78f783c7bc0f55556780f55587aaaaaaaaaaaaaaaaaaaaaaaaaaaadcfddbc79e3c3cf79ef3c003cf79ef55555aafeec0781e7bcf7aaaaaaaac97f761ef3de0781e7bd555555555bcfeede03c7bc1ef3de0781eaaaaaaaaaaaab29fdd878f783de7bc0f03d5555555555555e4feec3cf1e3de0f79ef03deaaaaaaaaaaaac27f763cf03de0f79ef03d5555555558f781e7bdeaac7bdeab3cf6f555555555555555555555555555555f1fbb3de5faaaaaaaaab33f567d55).1
private def s64 : State := .scan 2778867 5314320 73 4
private def z64 : Certificate := (decode 4096 0xf1e1e3cf3d555663fbb30f783de3c79ef55555555e0feecc3c03cf1ef07bd55555555cdfbb379ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf01e78f783def555555678f5555555555555560f0f3de78f01e78f783deaaaaaaaaaacf0078f78f555567aaaaaaaaaaaacc079ef3c780f3c7bc7aaaaaaaaacf0079eab7aaaaaaaaaacc3c79e3c07bd555567aaacde7bdedeaaaaaaaaac783c3cf79e3c079e3de0f7aaaaaaaaaab3c03dbd55555555555980f3de78f01e78f7aaaaaaab3c1eaaaaaaaacc3c79e3c3d556f5566f55555587acc7bd5555).1
private def s65 : State := .scan 186184089 361373760 73 3
private def z65 : Certificate := (decode 4096 0x1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd9e3c3c78f5763fbb379ef783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f76780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaab3c7bc1e1e3cf3d55556079ef55587b7aaaaaaaaaaaaaaaaaaaaaaac79e0f7ae27f7661e1ef07bdeaaaad07f766f3de1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf76780f3c7bc1ef1e3cf3d5555555555678f783def55555555555555555560f0f3de78079e3de0f78f1eaaaaaaaaaaab1bf767803c7bc1ef5555559e3def555555555555556603cf79e3c079e3de0f7aaaaaaaaaab3c01e3deaab3d55555555559878f3c780f3cf5555556781eaaaaab379ef3c0f5555bd555555555).1
private def s66 : State := .scan 2778867 5314320 59 4
private def z66 : Certificate := (decode 4096 0x1ef0f3c7879ef3de7807d17f7678f783c3cf3d556e3fbb03cf3d55583cf559e7aaaaaaaaaaaaaaaaaaaaaaad8fdd9e1e78f0f3de79ecf0079e3c7bdeaaaaafc7f7678f783c3c79e7aaaaac0f3cf55560f7ab7aaaaaaaaaaaaaaaaaaaaaaac1e3c3cf79e78f1ef07bcf7aaaaaaaad27f767807bc1ef1e3cf3d55555555e0feecf1ef07878f3deaaaac783deadeaaaaaaaaaaaaaaaaaaaaacf1e1e7bcf1e00f1ef07bdeaaaaaacf1eaaaaaab3d55555555555559bc78f1e78f0f3de79e3c79e7aaaaad47f767803c7bc1ef1e3cf7aaaaaaaaaab3c7bc1e7b3d55555555555555555555667eac0f3c7879ef3cf3c7bc1ef1e3cf3d55555555556f7eecf0078f783de3c7bd5555555559e3de0f7bd555555555555555555560f1e1e7bcf3c079e3de0f78f1e7bd55555555555557d7eecf0078f783de3c7aaaaaaaaacf1ef7aaaaaaaaaaaaaaab3c7879ef3c7adeaaaaaaaaab37d555).1
private def s67 : State := .scan 119491281 233830080 109 3
private def z67 : Certificate := (decode 4096 0x1e780f1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef55555555555555555555555555555555555555555556cbfbb3c7bc1e3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd81e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555555583c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f3de7bd55555555559e03c0f3deaaaaaaac07b7aaaaaaaaaaaaaaaaaaaaaaaaaacf01e78f783c3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555556079e3c7bc1ef3de0781e7bd5555555555555555560f1e3de0f79ef03c0f5555555555555559e3c7bc1e3deadeaaaaaaaaaaaaaaaab3c7bc1e03cf1e3de0f7bd55555555583c78f7bd5555679eaaaab00f3d56f55bd555555555555).1
private def s68 : State := .scan 9439811199 18706406400 163 2
private def z68 : Certificate := (decode 4096 0xf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7bd555555555555555555555555555555555555555555555555555555555555555555555555609feecf1e3de0f0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef55555555555555555555555555555555555555555555555555555aefeecf3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555555555555555555555556dbfbb01e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab75fdd81e78f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555678f03c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f0f3de0f01e7bcf0f555555555555560f783c079ef3c3d555555555556781e03cf79e7aaaaaaaaab0f55555555555555555555555555555555).1
private def s69 : State := .scan 8722863513 17303425920 211 2
private def z69 : Certificate := (decode 4096 0xf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf0ff76079e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae03fdd9e3c3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555555555555555555555555556bbfbb078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3cf55555555555555555555555555560f01e78f01e3c1ef3c787bd555555555555567801e0f79ef555555bd555555555555555555555555555555).1
private def s70 : State := .scan 8722863513 17303425920 151 2
private def z70 : Certificate := (decode 4096 0x79e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae71ff763c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc1ff76079e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac3bfdd9e3c7bc1e78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab24ff7678f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace3fdd81f555555555555555).1
private def s71 : State := .scan 8005915827 15900445440 271 2
private def z71 : Certificate := (decode 4096 0x1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555556d1feec01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc8ff7678f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac23fdd83c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d555555555555555555555555555555555563c1ef3c780f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaab03cf1e1e78783de0f7bd55555555555555583c7879e1e0f787aaaaaaaaaaaab3c781e1e3d55559e0f6f55555555555555555555555555555555555).1
private def s72 : State := .scan 8005915827 15900445440 193 2
private def z72 : Certificate := (decode 4096 0x3c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf21ff7679e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaefbfdd803c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555775feec0f3c78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f0787bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555779feecf1e78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3def555555555555555555555555555555555555555555555555555555555555555555555555555557e9feec1e3c78f7d5555555555555555555).1
private def s73 : State := .scan 2778867 5314320 43 4
private def z73 : Certificate := (decode 4096 0x3ecfbb378f1ef1e1ef1e3cf1e3de0f9fd555555555555b0feec78f783de3c79eaaaaaaaab01fdd9bc79e3de0f1fd555555677eec7bcf01e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e007bd555555555555555555555555555555555555555555557acffbb3c7bc1ef78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f0787bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555be7fbb1e5faaaaaaaaaaaaababf763cf79e03cf1ef07bd55555555555697eecc1e7bcf79e03cf1ef1eaaaaaaaaaaaadcfdd9878f3de780f3c7aaaaaaaaacde79faaaaaaaaaaaaaaab67dd9e3c7bc783cf1ef07bc78f3c78f79eaaaaaaaaaaaaaaaad6fdd9e79ef3c079e3de0f78f1e78f55555555555555555697eec0f3de7bcf01e78f783de3c79e3c7bcf55555555555555555555555d9fbb3c7879ef3c7801e78f1ef07bdeaaaaaaaab71fdd9e3de0f0f1e79eaaaab03cf3d55583cf55bd555555555555567803c7bc1e1e3cf7aaaab03cf7aaac1ef56f555555555678f783c7acf55555555555555555555555555598f1f5555).1
private def s74 : State := .scan 102818079 201944160 151 3
private def z74 : Certificate := (decode 4096 0x1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555555555560bfbb01ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd9fdd9e3c7bc1e3de0781e7bcf1ef078f1e3de3cf7bd55555555555555555555556780f03cf79e3de0f1e3deaaaaaaaaaaaaaaaac003cf79e3de0f3d55555555556079e3c7bc3d5555678f7bd5555555555555555555555601ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555557d3fbb3c78f783c7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaab3c0781e7bcf1ef079eaaaaaaaaaaaaab000f3de78f783deaaaaaaaaaac0f3c78f7aaadeaaaaaaaaaaaaaaaaaac1e3c7bc1e3de0781e7bcf1ef079eaaaaaaaaaaaaaaacf01e079ef3c7bc1ef55555555555556001e7bcf1ef7aaaaaaaac0f3def555555555555555559e3c7bc1e3c07bd55581ef555559e0f559555555555555).1
private def s75 : State := .scan 13057896033 25848852480 151 2
private def z75 : Certificate := (decode 4096 0x3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555555555555555555555555555555f07fbb078f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d5555555555555555555555555555555555555555555555555555556fbfbb0f078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafb7f7678f1ef079ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555555555555555c2feecf01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f01e7bcf0f55555555555555555555555555556079e3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaab3c781e3c78f78f3de3d5555555555560f1e3cf55555555555555555555555555555).1
private def s76 : State := .scan 11207170611 22213857600 193 2
private def z76 : Certificate := (decode 4096 0x78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555681feecf0f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaef7f7600f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd555555555555555555555555555555555555555555555555565bfbb03cf1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879ef5555555555555555555555555555555555555555555678f03c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3c3cf783c079ef3c078f0f55555555555555555560f783c079ef3c078f7aaaaaaaaaaaaaaab3c0f01e7bcf01eaaaaaaaaaaab0780f3d55555555555555555555555555555).1
private def s77 : State := .scan 8122628241 16155532800 379 2
private def z77 : Certificate := (decode 4096 0xf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555555555555559e00f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7bd55555555555555555555555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555560f783c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc7bd5555555555555555555555555555555555678f03de781e1e7879e3c0f7803c783c7bd5555555555555555555555555567bcf03c0f0f3c781ef007bd55555555555556781e3c0f781eaaaaaaaab3c78f5555555555555555555555555555555555).1
private def s78 : State := .scan 8122628241 16155532800 283 2
private def z78 : Certificate := (decode 4096 0xf3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783cf555555555555555555555555555555555555555555555555555555557ddfeec1e03cf0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c3d5555555555555555555555555555555555555555555555555555555555555555555655feecf00f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d5555555555555555555555555555555555555555555555555555555555555555555555745feec783de78f01e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef55555555555555555555555555555555555555555555555555555555555555555555555581e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555555555555555555).1
private def s79 : State := .scan 102818079 201944160 79 3
private def z79 : Certificate := (decode 4096 0x7bc1ef3de0781e7bcf1e3c3c78f3c3c7bd5555555555d33feec1e3c78f1e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc1ff7607bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae01ff7678feaaaaaaaaaaaaaaaaaaaaaaaaae67f76783deb11fdd98783cf1ef55559dfbb379ef3c079e3de0f3de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0aff761e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f0787bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555559e7fbb0f3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb4ff7678f1ef07dfaaaaaaaaaaaaaaaaaaaaacf01e78f783cfd55555678f783df555555555555555555).1
private def s80 : State := .scan 86144877 170058240 211 3
private def z80 : Certificate := (decode 4096 0x79e1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f555555555555555555555555555555555555555555555555555555577bfbb3c781e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c7bd55555555555555555555555555559e0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79ef555555555567801e1eaaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f03c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555583c78f1e1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaac1e03cf1e03d55559e3d555555555555555555555559e3c0f1e3c7879ef0780f3de780f1e0f7bd555555555555555555560f783c079ef3c078f0f555555555555555559e0780f3de780f1ef5555555555555583c079e3cf55bd55555555555555555583c78f1e07bc1e03cf79ef55555555556781e03deaaaaaac3d555560f03c1eaaaab7aacf7bd555555555555555555).1
private def s81 : State := .scan 17142830523 34011648000 211 2
private def z81 : Certificate := (decode 4096 0x3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada3fdd81e7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe0ff7678f0f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00ff760f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e1e7878f55555555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e1e787bd555555555555555555555555555555560f01e78f01e3c1ef3c7878f1ef555555555555555559e00783de78f0f7aaaaaaaaab1e0f5555555555555555555555555555555555).1
private def s82 : State := .scan 16625961261 32991298560 211 2
private def z82 : Certificate := (decode 4096 0xf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555555555bc7fbb03cf03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803d555555555555555555555555555555555555555555555555555555555555555761feecf1e7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555555d07fbb078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd5555555555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3d55555555558f07bcf3d555555555555555555555555555555555555).1
private def s83 : State := .scan 14041614951 27889551360 271 2
private def z83 : Certificate := (decode 4096 0x7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef5555555555555555555555555555555555555555555555555555555555555555555555cc7fbb01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea3fdd9e01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef555555555555555555555555555555555555555555555555555555555555555691feec1e03cf1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555555555555558f07bcf1e03c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaab03cf1e1e78783de0f7bd55555555555555583c7879e1e0f783def555555555555559e3c0f0f07bd555556780f56f55555555555555555555555555555555555).1
private def s84 : State := .scan 86144877 170058240 163 3
private def z84 : Certificate := (decode 4096 0x78f1ef079e3c1e3c7bc78f3de0783de78f1ef03cf3d5555555555555555555555555559c3feecf003c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f5555555555555555555555555555555555555d03feec079ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef555555555555555555555555555555555555555555555555578dfeec0f3c1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad0bfdd9e3c1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf33fdd83c78f1e3faaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1e3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd5555555555555555555555555555555555555555555555555555555555555555555555ba7fbb05faaaab3c03f55581f555555555555).1
private def s85 : State := .scan 13524745689 26869201920 277 2
private def z85 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3d55555555555555555555555555555555555555555555555555555555555555555555555709feecf3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee3fdd83c079ef3c00f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf55555555555555555555555555555555555555555555563c1ef3c780f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaac0f3c7879e1e0f783de3cf1e1e7bd555555555555555555555583c7879e1e0f783de3cf1e1ef555555555555555555559e3c0f0f07bc1ef1eaaaaaaaaaacf007bc1ef7aaaaaab0781ef555bd555555555555555555555555555555555555).1
private def s86 : State := .scan 13007876427 25848852480 283 2
private def z86 : Certificate := (decode 4096 0x1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd4ff760f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d555555555555555555555555555555555555555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f79e3c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555556079e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c3cf0f07bc1ef1e78f0f3de781e1e7bd55555555555555555555555555559e3c0f0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaab3c01ef07bc79e3c3cf79e7aaaaaaaaaaaaaaab0781ef1e78f0f7aaaaaaaaab07bc7bd555555555555555555555555555555555555555).1
private def s87 : State := .scan 86144877 170058240 151 3
private def z87 : Certificate := (decode 4096 0x78f3c78f783de7bc078f1ef1e3cf781e0f79e3c7bc0f555555555555555555555648ffbb03cf079e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf6ff7678f1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79ef55555555555555555555555555555555555555555555555555555cd7fbb078f1e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb3fdd878f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bd555555555555555555555555555555555555555555555555555555555555555555fa7fbb3efd5555555555555555555555555555555663fbb03cf1e3de0f3de079e3c3d5555555624ffbb3c7bc78f3de0783de78f1ef03cf3d55555555555555555555728ffbb000f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7eff76079e3de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabaaff7678f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd55555555555555555555555555555555555555555555555555555555555785feec1e3c78f0f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae93fdd87eaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555).1
private def s88 : State := .scan 10940399379 21767454720 373 2
private def z88 : Certificate := (decode 4096 0xf3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef555555555555555555555555555555555555555555555555d17fbb01e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad0bfdd9e3c0f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c01ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def5555555555555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bd555555555555555555555555555555555555583de0f1e1e7bcf03c3cf0f3c781ef0078f07bd55555555555555555555555555555678f03de781e1e7879e3c0f7803c7bd555555555555555555555567bcf03c0f0f3c781ef007aaaaaaaaaaaaab3c0f1e07bc0f5555555559e3c0f5555555555555555555555555555555555555).1
private def s89 : State := .scan 86144877 170058240 109 3
private def z89 : Certificate := (decode 4096 0xf78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f078f078f1ef5555555760ffbb3c003c783c7bd555555555b03feecf1e07801e3deaaaaaac00f67aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff7f76780f79ef03c0f3de78f783c78f1ef0783de78f7aaaaaab9c7fdd9e78f1e7bc0f07bcf7aaaaaaaaaaaaf51ff760f01e79e78f03de00f1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7bfdd9e00f79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab26ff763c1ef3c780f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae4bfdd87eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf9fdd9e3de0f7d5555555555).1
private def s90 : State := .power 95823 177144 29 1 4
private def z90 : Certificate := (decode 4096 0x3de3def1ef5566fbb3c3c7bd557cfbb3c78f555555566f3cf1e1e7bcfbf55555555d1fbb1e3de3c79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab68ff767bc3f555555abeecf3c7bc79ef3de7aaabb9fdd9e3c79e3c7bc1ef3deaaaaaaaaaab31fdd81ef07bc78f3c78f783def555555555555555703fbb3c7879ef3c780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaab3c01e3de0f1ef7abe9fdd81e3def555793fbb1e79eaaaaaaaaaab3c7bc1e03cf3d555bd567aaaaaaaaaaaaaaaaaaaaaaaaaac5f766faaab).1
private def s91 : State := .scan 160886817 314607744 89 3
private def z91 : Certificate := (decode 4096 0x79ef3de780f3d55555555559878f3de787aaaaacde7bcf01ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeecf1ef07878f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555556079e3c7bc1ef3de0781e7bcf1ef07bd5555555555555555555555560f1e3de0f79ef03c0f3de78f7bd5555555555555555555678f1ef078f781eaaaacf0f567aaaaaaaaaaaaaaaaaaaaaaab3c079e3de0f0f1e78f1ef07bcf781ef5555555555555556079e3c7bc1ef3de07aaaaaaaaaaaaab078f1ef07bcf7bd5555555559e3d555555555559e3de0f01e79eaaac1ef56f555601ef56f55bd55555555555555555).1
private def s92 : State := .scan 12710058543 25168619520 127 2
private def z92 : Certificate := (decode 4096 0xf3c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555576dfeecf1ef0781e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1ef555555555555555555555555555555555555555555555555555555555555555555651feec783c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae03fdd9e3c7bc1e3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe5fdd9e0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555555555592feec003cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd55555555555555555555555555555555556079ef3c781e3c78f78f3de0f01ef5555555555555555583c78f1e1e7bdeaaac1ef7aacf79555555555555555555555555555555555555555).1
private def s93 : State := .scan 2203929 4251456 73 4
private def z93 : Certificate := (decode 4096 0x78f7bcf79e01faaaaaab8bf763cf79ef3c079e3d5555555557e7eecc7d55563c3c3cf79ef3c079e3d555555555555a9fbb301e7bcf79e03deaaaaaaaaab30f1e7bcf0f555559bcf79e03c78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaabd1fdd9e3de0f0f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaac783c78f783de7bc0f5555555555559e3d5555555555555556780f3c7bc1e1e3cf1e3def555555558f079eab7aaaaaaaaab3c7bc1e7b7aaaaaaaaaaaaaaaaaab07879ef3c781eaaab3d5555555980f3de78f03d5556f55555661e3cf1eb7aab379ef3c0f5555bd555555555).1
private def s94 : State := .scan 147663243 289099008 109 3
private def z94 : Certificate := (decode 4096 0x1e780f3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef0f555555555555555555555555555555555555555555555555569bfbb3c7bc1e7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeec3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb078f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d55555555555555555555555555555559e3c7bc1e3de0781e7bcf1ef07bd555555555555556780f03cf79e3de1eaaaaaaaaaaaac003cf79ef555555bd55555555555555555555555556780f3c7bc1e1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555581e78f1ef07bcf781e079ef3c7bc3d555555555555555555555560f1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaab3c78f783c7bc0f55556787ab7aaaaaaaaaaaaaaaaaab3c7bc1e03cf1e3de0f79ef1eaaaaaaaaaaab078f1ef07bcf7bd5555555559e3d555558078f1ef07bdeaaaaaaab3cf55560f3d56f55555555555555).1
private def s95 : State := .scan 11665396197 23127920640 163 2
private def z95 : Certificate := (decode 4096 0x3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadf3fdd9e3c7bc1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf43fdd9e7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555555d07fbb01e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7f76079ef3c781e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f0f3de0f01e7bcf01e3c1ef3c7bd555555555555555555555583de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bdeaaaaaaaaaaaaaaaab0780f3c787aaacf3d555555555555555555555555555555555555555).1
private def s96 : State := .scan 10779416739 21393326592 211 2
private def z96 : Certificate := (decode 4096 0x1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe4ff76079ef3c79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd0ff760f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd5555555555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e787bd5555555555555555555555559e00783de78f0f1e3cf1e7aaaaaaaaaaaaaaab1e0f79e3cf55555555555555555555555555555555555555).1
private def s97 : State := .scan 147663243 289099008 73 3
private def z97 : Certificate := (decode 4096 0x7bc7bc1ef079e1e3cf0f3c0783cf5555555555555555fb3feec1e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae71ff7678f1ef078f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555917fbb3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0787bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555639feec17eaaaaaaaaaaaaaaaaaaab01fdd8f01e78f783c07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae5bfdd8f0fd55555555555637eec79e03cf1ef5555555757eecc3de7bcf01e78f555555555c5fbb30f1e7bcf03d5555566f3df555555555).1
private def s98 : State := .scan 94768947 187064064 211 3
private def z98 : Certificate := (decode 4096 0x3cf79e3c0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def55555555555555555555555555555555555555555555555560f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7bd5555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c7bd55555555555555555555555556781e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783def55555555567801ef55bd55555555555555555555555555555581e7bcf1e078f1e3c3cf783c079ef3c078f0f55555555555555555560f783c079ef3c078f7aaaaaaaaaaaaaaab3c0f01e7bcf01eaaaaaaaaaaab0780f3d5555555555555555583c78f1e07bc1e03deaaaaaaab3c0f07aaaaadeaaac1e1eadeab3d55555555555555555).1
private def s99 : State := .scan 18290406771 36290428416 199 2
private def z99 : Certificate := (decode 4096 0xf79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7bd55555555555555555555555555555555555555555555555555555555555555555555629feec03de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab98ff76079ef3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab80ff760f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef5555555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879e1e3d5555555555555555555555555555555560f01e78f01e3c1ef3c7878f1ef555555555555555559e00783de78f0f7aaaaaaaaab1ef55555555555555555555555555555555555).1
private def s100 : State := .scan 15447338361 30678506496 271 2
private def z100 : Certificate := (decode 4096 0x1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1ef555555555555555555555555555555555555555555555555555555555555555555d47fbb0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef5555555555555555555555555555555555555555555555555555555555555555c47fbb3c1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc3fdd83c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd5555555555555555555555555555555563c1ef3c78781e78f0f3c3c1ef0f5555555555555583c7879e1e0f7aaaaaaaaaab3c781e1ef555678f5555555555555555555555555555555555).1
private def s101 : State := .scan 94768947 187064064 163 3
private def z101 : Certificate := (decode 4096 0x1e3c7bc1e3c783c78f78f078f1ef1e3cf781e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaab307fdd9e79e3c0f7803c783c78f78f078f1ef1e3cf781e0f79ef555555555555555555555555555555555555563dfeec03cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9aff76079ef3c79ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f555555555555555555555555555555555555555555555555555555555555555555669feec1e3c78fbf5555555555555555555555555559e3c7bc1e3cfd59e00079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555555555a47fbb03cf79e3cf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d55555555555555555555555555555555555555555555555555555567bfbb078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e1e787bd5555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879ef55555555555555555555555555555583c079e3c078f07bcf1e1e3d5555555555555567801e0f79ef555555bd55555555555555555555555555555555581f555555555555).1
private def s102 : State := .scan 14878724679 29556122112 271 2
private def z102 : Certificate := (decode 4096 0x1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac13fdd83c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd555555555555555555555555555555555555555555555555555555555555555555559c7fbb3cf3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555555555555555555555558c7fbb0780f3de7801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f79e3c3c0f3c7879e1e0f783de3cf1ef555555555555555555560f1e1e78783de0f78f5555555555555559e3c0f0f07bc1ef7aaaaaaaaab3c01ef0f5555583def55555555555555555555555555555555555555).1
private def s103 : State := .scan 14310110997 28433737728 277 2
private def z103 : Certificate := (decode 4096 0x3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555555555555555555555729feecf0f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae93fdd83c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd5555555555555555555555555555555555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef03d5555555555555555555555555555555555555555555555555563c1ef3c78781e78f0f3c3c1ef07bc79e3c3cf79e07bd5555555555555555555555555560f1e1e78783de0f78f3c7879ef3c3d55555555555555555555555678f03c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaab3c01ef07bc79e3deaaaaaaaaaac1e07bc7aaaab07bcf5555555555555555555555555555555555555555).1
private def s104 : State := .scan 94768947 187064064 151 3
private def z104 : Certificate := (decode 4096 0xf1e78f1ef07bcf1ef7abe27fdd803c78f78f078f1ef1e3cf781e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaf21ff76079ef3c78f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555555555f97fbb078f1e3c78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf555555555555555555555555555555555555555555555555555555555555ba7fbb2fd555555555555555555555555555555581e78f1ef079ef03c1ef3c78f7bd55555555555e63feecf3c7bc783c78f78f1e7bc0f07bcf1ef555555555555555555555558c3feec03cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8eff76079ef3c79e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3cff760f1e3c79faaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555).1
private def s105 : State := .scan 12035656269 23944200192 331 2
private def z105 : Certificate := (decode 4096 0x79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad6bfdd8f07bcf1e1e1e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7bd55555555555555555555555555555555555555555555555be7fbb078f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd55555555555555555555555555555555555555559e00f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e3c3cf79e07879e1e78f03de00f5555555555555555555555555678f03de781e1e7879e3c0f78f5555555555555555559e3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaab3c0f03c3cf1e0f555555559e078f3d555bd555555555555555555555555555555555555555555).1
private def s106 : State := .scan 2203929 4251456 43 4
private def z106 : Certificate := (decode 4096 0x3cf3c7879ef3def1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e01ef55a43feecf3c783deaaaaec1ff76781e00f7803deaaaaaaaffbfdd9e078f03de00f7aaaaaaaaaaacf1e0780f55587aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7f76780f3de7bc0f03cf79e3de0f1e3c780f7aaaeb1ff760f1ef1e3cf781ef55555555556c8ffbb3c7bc783c78f78f1e7bc0f5555555555555555ac3feec1e03cf0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacdbfdd9e00feaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee7f7678f783efd555555555555555555d1fbb3cf78f3c7879ef3de7803de3c79eaaaab11fdd9e3de0f3d9eaaaaaaaaaaaaaaaaaaaaae0fdd98f1ef1e7bc1e3cf55598feecf1e1e7bcf1e03cf1ef07bd55555555559e00f1ef1eaaaacf1ef3d5555555555555555555566f1e03def555d0feeccfd580f3c7bc1ef55555557b7eec3de780f3c7bc7aaaaaaaaab2bf7678f0f3de78f01e78f7bd555555567803c7aab7aaaaaaaaaaaaaab37d5555555).1
private def s107 : State := .scan 81545373 161555328 283 3
private def z107 : Certificate := (decode 4096 0x780f3c78f1e78f0f3c3c1ef07bc79e3c3cf79e07bd5555555555555555555555555555759feecf003de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d555555555555555555555555555555556a9feec783de78f0f03cf1e1e78783de0f78f3c7bd555555555555555555583c7879e1e0f783de3cf1ef5555555555555555559e3c0f0f07bc1ef1eaaaaaaaaaacf007bc1ef7aaaaaab0781ef7aaab07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e00783de78f0f1e3cf1e1e78783de0f78f3c787bd555555555555555555555555555555563c1ef3c78781e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaac1e3c3cf0f07bc1ef7aaaaaaaaaaaaaacf1e078783de1eaaaaaaab3c01ef55587aaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c78781e78f0f3c3c1ef07bd5555555555555560f1e1e78783de1eaaaaaaaaaaaacf1e07878f55556780f567aaaaaaaaaaaaaaaaaaaab1e0f79e3c3c03c7879e1ef555555559e3c0f7ab7aaaaaab078f03deadeaaaab3c78f5555555555555555555555555555).1
private def s108 : State := .scan 81545373 161555328 271 3
private def z108 : Certificate := (decode 4096 0x3de781e1e7879e3cf5555555555555d37fbb3c3c3cf79e07879e7aaaaaaaaaaaabbaff760f01e78f0f3c3c1ef07bc79e3c3cf79e07879ef55555555555555555555555555605feecf003c78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555555967fbb1e0f79e3c3c0f3c7879e1e0f783de3cf1e1ef55555555555555555555560f1e1e78783de0f78f3c787bd5555555555555555555678f03c3c1ef07bc79e3deaaaaaaaaaaaaacf007bc1ef1eaaaaaaac1e07bc7aaaab07bcf5555555555555555555555555555555555555555560f3de3cf1e1e7bcf03c3cf3d5555555555555556d5feec1e03cf0f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaad73fdd9e01e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555555557e9feec783de78f0f03cf1e1e78783de0f78f3c787bd55555555555555555555583c7879e1e0f783de3cf1ef5555555555555555559e3c0f0f07bc1ef1eaaaaaaaaaacf007bc1ef1eaaaaaaac1e07bdeaaac1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3df555).1
private def s109 : State := .scan 81545373 161555328 211 3
private def z109 : Certificate := (decode 4096 0x1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e1e79eab4eff760f0f3cf555576dfeecf1e01e7bcf03c3cf7aaaaaaaaaab06ff76781e78f0f3de781ef55555555555cd7fbb07bc1ef078f0f3de787aaaaaaaaacf1e07bcf3d5559ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf79e3c0f1e3c7bc79ef0780f3c0f0f3c3cf1e7aaaaaaaaaab56ff767801e78f0f3de781e1e79eaaaaaaaaaaaaaab1aff763c1ef3c787879e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaacf3fdd83c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555559e3c0f0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3deaaaaaaaaaaaaac1e07bc79e3c3deaaaaaaaaac1ef078f7aaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3df555555555555555).1
private def s110 : State := .scan 81545373 161555328 151 3
private def z110 : Certificate := (decode 4096 0x1e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab74ff7601e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd555555555555555555555555555555555555555827fbb00f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca3fdd9e3c7bc1e78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c780f7ab36ff76783d5cb7fbb3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcdfdd9e3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783c3cf7aab0eff760f787bcf03deaaaaba6ff7678f03de787aaaab3c787aaacf1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf5fdd81f555555555555555).1
private def s111 : State := .scan 231220899 453488640 137 3
private def z111 : Certificate := (decode 4096 0x783de078f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feec1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555678f1ef078f781e079ef3c7bc3d55555555555556780f03cf79e3def5555555555580079ef555567aaaaaaaaaaaaaaaaaaab781e079e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555583c78f783de7bc0f03cf79e3de0f3d5555555555555555555555678f1ef078f781e079ef5555555559e03c0f55555580f6f5555555555555555bc03c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaab3c0f783de7bc0f03cf79ef55555555555555563de079ef03deaaaaac7bc0f7aaaaacf01eaab0f55555555555560f03de0f79ef03c0f3deaaaaaaaaaaaaab1ef03cf781eaaaab1ef03d55559e1eadeaaaaaaaaacf03de0f1ef7aacf7955555563de3d555555555555).1
private def s112 : State := .scan 1820637 3542880 127 4
private def z112 : Certificate := (decode 4096 0x1ef07bc3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f761e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba9fdd9e3c7bc1e3de0781e7bcf1ef079eaaaaaaaaaaaaaaacf01e079ef3c7bc1e7aaaaaaaaaaaaaac003cf79e3def5555555581e7bdeaaaaaaaaaaaaaaaaaaaaaaaab1f5560f783de01e3c7bc1ef3de0781e7bcf1ef5555555555555555555678f1ef078f781eaaaacf0f56f5555555555583c78f783c7bdeab3cf6555555555679eaaaaaaaaab0f07bc03c78f783de7bc0f03cf7aaaaaaaaaaaaaaaab3c78f783c7bdeab3de5555555555583c78f783cf6f55555555bd5555556f03c03c78f783de7bc0f5555555555559e3c7bcf555555583c7aab7aaaade01e07bdeaadeaab3c7aaaac3dbd555555555).1
private def s113 : State := .scan 198449433 389716800 157 3
private def z113 : Certificate := (decode 4096 0x78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f76781ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555563de079ef03c0f3de78f783cf55555555555555558f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef079eaaaaaaaaaaaaab000f3de78f7bd55555556079ef7aaaaaaaaaaaaaaaaaab0781ef07bcf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaac7bc0f3de0781e7bcf1ef079eaaaaaaaaaaaaaaab1ef03c0f3de78f783deaaaaaaaaaaaaaab3c0781e7bcf1ef0f5555555555556001e7bcf1ef5555555607bd5555555555555559e07bc1e3de0781e7bcf1ef5555555555559e03c0f3de7bd555555556001eaab3d55555555558f7807bc0f03d55555559e03deaaac0f7aaaaab1e03deaaac3d5559e3d655555555555).1
private def s114 : State := .scan 198449433 389716800 137 3
private def z114 : Certificate := (decode 4096 0x783de03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd80f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae97f7678f1ef078f781e079ef3c7bc1e3c78f78f3de0f01ef555555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555580079ef3c7bc1e3c78f78f3def5555555555555555556079e3c7bc1e3c7bd55555555678f03cf5556f555555555555555555555555556f03c3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555555555556f3fbb00f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef55555555555555555555556780f03cf79e3de0f1e3deaaaaaaaaaaaaaaaac003cf79e3de0f3d55555555556079e3c7bdeaaacf3d5555555555555555555556f1f55555).1
private def s115 : State := .scan 25203077991 49883750400 163 2
private def z115 : Certificate := (decode 4096 0x1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555579bfbb3c03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f763de079ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def55555555555555555555555555555555555555558f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef1e7bc7aaaaaaaaaaaaaaacf0f078f1e3de3cf7bd5555555555581e3c78f78f3def5555555555583c0f7aac3dbd5555555555555555555555555).1
private def s116 : State := .scan 198449433 389716800 127 3
private def z116 : Certificate := (decode 4096 0x3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac33fdd801e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab78ff76f03de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae83fddbc0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef55555555555555555555555555555555555555555555555555555aefeec3f55555555583de0f7878f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f760f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555555dafeecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d55555555555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e0f5555555555555555555555581e78f1ef078f1e3de3cf7bd5555555555555678f03c78f7aaaaaac1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7d55).1
private def s117 : State := .scan 183884337 361373760 157 3
private def z117 : Certificate := (decode 4096 0x3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef55555555555555555555555555555555555555555c2feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de3d555555555555555555555580079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaac0f3c78f783cf555555678f03deaab7aaaaaaaaaaaaaaaaaaaaab078f1ef078f781e079ef3c7bc1e3c78f78f3def555555555555555555555559e03c0f3de78f783c78f1ef1e7bd555555555555555555556001e7bcf1ef079eaaaaaaaaaab03cf1e3de0f7aaaaaacf1e7b7aaaaaaaaaaaaaaaaaaaacf1e3de0f1e03c0f3de78f7aaaaaaaaaab000f3deaaaacf55555678003d556f55560f5555555555555).1
private def s118 : State := .scan 23353310799 46255841280 157 2
private def z118 : Certificate := (decode 4096 0x1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1ef555555555555555555555555555555555555555555555555555555555555555555651feec1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d555555555555555555555555555555555555555555555555555555555556a1feecf1e3de0f1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb5fdd9e03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab95fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd55555555555555555555555555555555555555581e78f1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e3c78f78f3de0f01e7bcf0f55555555555555555555583c78f1e1e7bc7aaaab07bc7aaacf0f56f55555555555555555555555555555555).1
private def s119 : State := .scan 20043392733 39751113600 199 2
private def z119 : Certificate := (decode 4096 0xf3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab48ff7600f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe0ff76079e1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5dfdd9e3c0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def55555555555555555555555555555555555555555555555560f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7bd5555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c7bd55555555555555555555555556781e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783def55555555567801ef55bd555555555555555555555555555555555).1
private def s120 : State := .scan 143830323 283430400 199 3
private def z120 : Certificate := (decode 4096 0xf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555678783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaab03c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaac1e078f78f3de0f07aaaaaaaaaaab03de3cf78f55555563c3cf78f555560f7bd563deb3dbd55555555555555555555580079e3c7bc1e3c78f78f3de0f01e7bcf7aaaaaaaaaaaaaaaaaaaaaab3c3c1e3c78f78f3de0f07aaaaaaaaaaaaaaaac0f1e3c7bc79ef0783d55555555555555583c0f1ef1e7bdeaaaaaab03de3cf7bd555558f0f3deaab0f6f5555555555555555581e78f0f078f1e3de3cf7bd5555555555581e3c78f78f3def5555555555583c0f7aac3dbd5555555567803c78f7aaaaaac1e3d555581e3d5556f55555555555).1
private def s121 : State := .scan 143830323 283430400 191 3
private def z121 : Certificate := (decode 4096 0x3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f5555555555555555555555555555555555555555555555586feecf0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f76001e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d555555555555555555555555555555555555555581e78f1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaab078f1e3c3cf783c1eaaaaaaab07bc1e0f5555556787ab7aaaaaaaaaaaaaaaaaaaaaaab1e0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd5555555555555555555555555555555555555555555555eafeec003cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c3c1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaab03c78f1ef1e7bc1e03cf79e03d555555555555555555555583c0f1ef1e7bc1e03deaaaaaaaaaaaab03de3cf783c07bd555555555558f0f3de0f07aaaaaaaac1ef1eaab1e3d561eadeaaaaaaaaaaaaaaaaaaaaaab3df55).1
private def s122 : State := .scan 143830323 283430400 173 3
private def z122 : Certificate := (decode 4096 0x7bc1e1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555555555601feecf1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabddfdd8078f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfdd81e78f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555559e3c0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f0f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaab07bc1e03cf79e03d55555555555559e0780f3de787aaaaaaaaaab0781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1ef07d5555).1
private def s123 : State := .scan 23444342649 46482585600 229 2
private def z123 : Certificate := (decode 4096 0xf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc3d5555555555555555555555555555555555555555555555555678783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd5555555555555555555555555555555555555555556078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d555555555555555555555555555555555555555560f03c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555563c3cf783c079ef3c078f07bcf1e1ef55555555555555555555555560f783c079ef3c078f07bcf1ef5555555555555555555558f0780f3de780f1e0f79ef55555555555555555560780f3de780f1e0f79ef55555555555555555583c079e3c07aaaab03d563d55555555555555555555555).1
private def s124 : State := .scan 21430718127 42514560000 211 2
private def z124 : Certificate := (decode 4096 0x3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad23fdd81e787bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd9e3cf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d55555555555555555555555555555555555555555555555555555567bfbb078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e1e787bd5555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879ef55555555555555555555555555555583c079e3c078f07bcf1e1e3d5555555555555567801e0f79ef555555bd555555555555555555555555555555).1
private def s125 : State := .scan 143830323 283430400 149 3
private def z125 : Certificate := (decode 4096 0x78f0f3c781ef0078f078f1ef1e0f1e3de3c79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7bfdd9e3c7bc1e07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd555555555555555555555555555555555555555555555555555555555555558a7fbb3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f0f555555555555555555555555555555555555555555555555555555555555555555fc7fbb05faaaaaaaaaaaaaaab78f0780f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555555555555555555555ca7fbb1ef00f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf0ff76783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab30ff7679e3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab60ff7600f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaef7f76079e7eaaaaaaaaaaaaaaaacf1f555555).1
private def s126 : State := .scan 19704754251 39113395200 229 2
private def z126 : Certificate := (decode 4096 0x3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7bd55555555555555555555555555555555555555555555555555555555555555559c7fbb3c78079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555555555a47fbb078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef555555555555555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e78783de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaac783de78f01e3deaaac7bd555555555555555555555555555555555555).1
private def s127 : State := .scan 18841772313 37412812800 241 2
private def z127 : Certificate := (decode 4096 0x3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bd555555555555555555555555555555555555555555555555555555555555689feec1e3c78f03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec3fdd83de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783de3d5555555555555555555555555563c1ef3c780f1e78f0f3c3c7aaaaaaaaaaaac0f3c7879e1ef55555555563cf1e3d55555555555555555555555555555555555555).1
private def s128 : State := .scan 143830323 283430400 131 3
private def z128 : Certificate := (decode 4096 0xf07bc78f3c78f783cf0f3c781ef0078f078f1ef1e0f1e3de3c7bd55555555555555555555555555555565dfeecf1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab46ff7600783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555555897fbb03cf1e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555555555555ba7fbb3c7dfaaaaaaaaaaaaaaaaaaaaaaaaab21fdd8783de3c79e3c7bc1e783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def555555555555555555555555555555555555555555555715feecf1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf5555555555555555555555555555555555555555555555555917fbb007878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef5555555555555555555555555555555555555555555555555555555555619feec0f3cfd55555555555555555555556f07d5555).1
private def s129 : State := .scan 18266451021 36279091200 283 2
private def z129 : Certificate := (decode 4096 0xf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac23fdd83c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd55555555555555555555555555555555555555555555600f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac00f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac781e78f0f1e3cf1e1e78783de0f78f3c787bd5555555555555555555555555556f07878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaac780f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaab03cf1e1e78783de0f7bd5555555555555558f07879e1e0f7aaaaaaaaab1e07878f55556078f55560f6f55555555555555555555555555555555).1
private def s130 : State := .scan 18266451021 36279091200 241 2
private def z130 : Certificate := (decode 4096 0x78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff760f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1ef555555555555555555555555555555555555555555555555555555555555c27fbb0780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd555555555555555555555555555555555555555555555555555555555555671feec78f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa3fdd803cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef5555555555555555555555555555555555555555555555555555555555555791feec780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd55555555555555555555555555555555555555555555555555555555555555c47fbb7d5555555555).1
private def s131 : State := .scan 15677505207 31177344000 353 2
private def z131 : Certificate := (decode 4096 0xf0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac780f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d5555555555555555555555555555555555558f07879e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac781e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555581e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555803de0f78f3c7879ef3c0f0f3cf55555555555555555555560f03de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaac1ef078f0f3de781e1e7bd555555555555583c3cf79e07879ef55555555555563c0f79e07bd55555678f0f5559e0f5555555555555555555555555555555).1
private def s132 : State := .scan 15677505207 31177344000 243 2
private def z132 : Certificate := (decode 4096 0x1e1e3c7bc783cf55555555750ffbb0078f078f1ef1e0f7aaaaaaaaaaaaaab107fdd8f1e3c0f7803c783c78f78f0f555555555555555555555cf7fbb01e7879e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaaaaaabf6ff7601e1e7879e3c0f7803c783c78f7bd555555555555555555555555572dfeec781e1e7879e3c0f7803c783c78f7bd555555555555555555555555557cdfeec1e03cf3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef5555555555555555555555555555555555555f17fbb0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef55555555555555555555555555555555555555645feec00f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd555555555555555555555555555555555555555556b9feec780f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc0f55555555555555555555555555555555555555555555719feede7d555555555555555555555555555).1
private def s133 : State := .scan 143830323 283430400 101 3
private def z133 : Certificate := (decode 4096 0x1e0f03cf79e3de0f1e3c7bc79ef0780f3c3deae61ff767800f7803c783deaaaaaaaaaab007fdd8f07bcf1e07879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaadebfdd879e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaad6bfdd8f3c783c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaabd2ff767803de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879e1e78f3d555555555555555555555560f783c7879ef3c0f0f3cf555555555555559e3c0f79e07879ef5555555559e3c0f0f3deaaaaaaacf03cf555555555555555555555555555555555555555555555555555555555555555555555592feede7bcf783de7bc0f03cf79e3df7eaaaaaaaaaaaaaaaafa7f76780f0f78f1e78f1ef00f078f1ef1e3cf78f5555555555555dc3feec78f1ef1e0f1e3de3c79ef1eaaaaaaaaaaaaaaaaaca1ff76780f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaab7eff7601e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def555555555555555555555555555555555555555bd7fbb03cf3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7cff76787878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4cff767eaaaaaaaaaaaaaaaaaaaaaaaad87f767d5555555).1
private def s134 : State := .scan 132906501 262173120 229 3
private def z134 : Certificate := (decode 4096 0xf0f078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaab03c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaac1e078f78f3de0f01e7bcf0f5555555555555555581ef1e7bc1e03cf79e7aaaaaaaaaaaaaab1e1e7bc1e03cf79ef55555555555583de0f01ef555555558f0783d5555581e0f55555bd555555555555567803c78f1ef1e7bc1e03cf79e03d555555555555555555555583c78f1e1e7bc1e0f5555555583de3d556787ab7aaaaaaaaaaab03c0f1ef1e7bc1e03deaaaaaaaaaaaab03de3cf783c07bd555555555558f0f3de0f07aaaaaaaac1ef1eaab1e3d561eadeaaaaaaaaaab0781e3c3cf7bd55583def559ef2aaaaaac0f0f3def55560f7ab3d55558f5555555555).1
private def s135 : State := .scan 26448393699 52434624000 211 2
private def z135 : Certificate := (decode 4096 0x3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555555555555555555555555556bbfbb03cf1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf0f078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879ef555555555555555555555555555555555555555560f03c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f78f3de0f01e7bcf01e3c1ef3c787bd555555555555555555555555558f0f3de0f01e7bcf01e3c1ef3c7bd555555555555555555555583de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaac783c079ef3c078f07bdeaaaaaaaaaaaaaaaaac0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaac1e03cf1e1eaab03d56f555555555555555555555555555).1
private def s136 : State := .scan 25650954693 50861585280 229 2
private def z136 : Certificate := (decode 4096 0xf783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd555555555555555555555555555555555555555555555555565bfbb3c3c1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d555555555555555555555555555555555555555555583c0f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef555555555555555555555555555555555607bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaab1e0f01e7bcf01e3c1ef3c7bd555555555555555555560780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaac1e03cf1e03d5555803d55583d555555555555555555555555).1
private def s137 : State := .scan 132906501 262173120 193 3
private def z137 : Certificate := (decode 4096 0x79e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555555555555555555721feec078f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d555555555555555555555555555555555555555555555555555555fefeec0f3efd5555555567807eaab000f3c78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555678783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e078f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaac0f78f3de0f01e7bcf01e3c3d555555555555555555558f0f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaab07bc1e03cf79e03d55555555555558f0780f3de780f55555555555560780f3de787aaaaaaaaaab0781eaaaaaaaaaaaaaaaaaaaaaaac0f3df555555555).1
private def s138 : State := .scan 25385141691 50337239040 199 2
private def z138 : Certificate := (decode 4096 0x7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf43fdd8078f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd555555555555555555555555555555555555555555555555555555701feec0f3cf783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555555555555b6feecf1e078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f0f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555560f783c079ef3c078f07bcf1e1ef555555555555555555555559e0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaac1e03cf1e03c7bd5555559e0f55555555555555555555555555555555).1
private def s139 : State := .scan 22992824673 45618122880 211 2
private def z139 : Certificate := (decode 4096 0x79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd5555555555555555555555555555555555555555555555555555555555555b47fbb03cf0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d555555555555555555555555555555555555555555555555555555555557c1feecf1e78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff7f760f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e1e7878f55555555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e1e787bd555555555555555555555555555555560f01e78f01e3c1ef3c7878f1ef555555555555555559e00783de78f0f7aaaaaaaaab1e0f5555555555555555555555555555555555).1
private def s140 : State := .scan 21663759663 42996391680 263 2
private def z140 : Certificate := (decode 4096 0xf78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd5555555555555555555555555555555555555555555555555555558f0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef55555555555555555555555555555555555555555555563c1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd55555555555555555555555555555555555555555581e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd5555555555555555555555555555555555555555560f01e78f01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaab0078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaab003c1ef3c7878f1e78f3d5555555555555558f03cf1e1e3c7bd55555555bc1e1e3d555563c1ecf555555555555555555555555555).1
private def s141 : State := .scan 21663759663 42996391680 199 2
private def z141 : Certificate := (decode 4096 0x79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabdcff76007bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab94ff76079e1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef55555555555555555555555555555555555555555555555555555555555556d1feecf01e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc3fdd9e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc3fdd83c0f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555e07fbb1f5555555555555555).1
private def s142 : State := .scan 20866320657 41423352960 271 2
private def z142 : Certificate := (decode 4096 0x1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf5555555555555555555555555555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd5555555555555555555555555555555555555555555555555563c1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3de00f1e0f79e3c3c78f3c7879e1e0f783def55555555555555555555555555555600783de78f0f1e3cf1e1e7878f5555555555555555555558f03cf1e1e3c79e3c3cf3d55555555555555bc1e1e3c79e3c3cf7aaaaaaaaaaaab1e03c79e3deaaaaab03cf1ef555563cf5555555555555555555555555555).1
private def s143 : State := .scan 20866320657 41423352960 211 2
private def z143 : Certificate := (decode 4096 0xf1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def555555555555555555555555555555555555555555555555555f67fbb03cf078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae13fdd9e1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef555555555555555555555555555555555555555555555555555555555555631feec3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada3fdd83c3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d55555555555555555555555555555555555555555555555555555555555557a1feec1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab10ff763df555555555555555).1
private def s144 : State := .scan 132906501 262173120 157 3
private def z144 : Certificate := (decode 4096 0xf3c1ef1e3cf7aaaaab947fdd8f7803cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1bfdd8f1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d5555555555555555555555555555555555555ed7fbb3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef55555555555555555555555555555555555555555555d97fbb04feaaaaaaaaaaaaac1e001e3c1e3c7bc783c78f78f1eaaaaaaaaaaaaaaaaaaaaaba07fdd8f781e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf4bfdd8f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd55555555555555555555555555555555555555555555555b17fbb3c7f5555555559e07bc1e3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def55555555555555555555555555555555555555555555555555555556e9feecf0f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba4ff760bf55555555563de000f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab48ff7679faadf555555555).1
private def s145 : State := .scan 19803068649 39325968000 251 2
private def z145 : Certificate := (decode 4096 0x3c78f1e780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae23fdd80f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc3fdd9e0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d55555555555555555555555555555555555555559e00783de78f0f1e3cf1e1e78783de0f78f3c787bd555555555555555555555555555555563c1ef3c780f1e78f0f3c3c1ef55555555555556079e3c3cf0f1eaaaaaaaaaac79e3c0f3d56f5555555555555555555555555555555555555).1
private def s146 : State := .scan 18208190637 36179890560 277 2
private def z146 : Certificate := (decode 4096 0x3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef55555555555555555555555555555555555555555555555555aa7fbb3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef5555555555555555555555555555555555555555555555555555b27fbb0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d5555555555555555555555555555555555555555555555555559e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f79e3c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaac79e3c0f0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaacf007bc1ef1e78f0f7aaaaaaaaaaaab0781ef1e78f7aaaaaaab07bcf5555555555555555555555555555555555555555).1
private def s147 : State := .scan 132906501 262173120 137 3
private def z147 : Certificate := (decode 4096 0x3c79e3c7bc1ef3de01e3de3c1e3c7bdeaaaaaaaaaafa1ff76079e79e07879e1e78f03de00f1e0f1e3de3c1ef55555555555555555555555555555556cdfeecf1e783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae2bfdd83c78f1e78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff765faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f76f03c78f3c78f783c7bc01e3c1e3c7bc783c78f7bd55555555555555555555680ffbb3cf0f3c3cf1e07bc01e3c1e3c7bc783cf5555555555555555555555555555bb7fbb001ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd55555555555555555555555555555555555555555a57fbb03cf1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabacff7678f03de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1ef55555555555555555555555555555555555555555555555555555558a7fbb03f55555555555555555555555556f1f55555).1
private def s148 : State := .scan 17410751631 34606851840 283 2
private def z148 : Certificate := (decode 4096 0xf3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf73fdd83c079e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad93fdd9e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555558f07bcf1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555563cf1e078783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaab3c01ef07bc79e3c3cf79e07bd5555555555555555560f03de3cf1e1e7bcf0f555555555555560f783c7879ef3c3d55555555678f03deacf7bd555555555555555555555555555555555555555555555).1
private def s149 : State := .scan 16879125627 33558159360 347 2
private def z149 : Certificate := (decode 4096 0x79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d5555555555555555555555555555555555555555556f07878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d55555555555555555555555555555555555555563c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555556079e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaab1e078783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaab03c1ef07bc79e3c3cf79e07879ef55555555555555555555555803de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaab0781ef1e78f0f3de781ef55555555555555583de0f1e1e7bcf0f55555555583c3cf79e1eaaaaaaab1e07bcf3d5559e3cf55bd55555555555555555555555555555).1
private def s150 : State := .scan 16879125627 33558159360 257 2
private def z150 : Certificate := (decode 4096 0x3cf0f3c781ef0078f078f1ef1ef5555555555555555555555571dfeec1e07879e1e78f03de00f1e0f1e3def555555555555555555555555555f37fbb1e78f0f3de781e1e7879e3c0f7803c783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacebfdd81ef1e78f0f3de781e1e7879e3c0f7803c783c7bd5555555555555555555555555555555555957fbb1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac2bfdd87bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab72ff760f01e7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f55555555555555555555555555555555555555555555659feec7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f555555555555555555555555555555555555555555555699feec00f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad53fdd8f07d5555555555555555555555).1
private def s151 : State := .scan 132906501 262173120 109 3
private def z151 : Certificate := (decode 4096 0x1e0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f01ef007aaaaaae01ff760f03de07aaaaaaacfbfdd8f0f0f3c781ef1eaaaaaaaaabceff763c1e07879e1e78f07aaaaaaaaaaaaac5bfdd8f3c0f0f3c3cf1e0f55555555555555b37fbb01e7bcf03c3cf0f3c79eaaaaaaaaaaaaaab86ff760f3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaad6bfdd83de0f1e1e7bcf03c3cf3d555555555555560f0f3de781e1e79eaaaaaaaaaaaab1e07bcf03c3cf7aaaaaaaaacf1e07879ef555555567801e7bd5559eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55fdd9e03c78f783de7bc0f03cf79e07bc783cf555555730ffbb1e3c7bc783deaaaaaaaaca1ff760f2fd555555555555555555555793fbb3de78f1ef07bcf781e079e078f1ef1e0f3d5555555555c43feecf1e7879e3c0f7803c783c78f78f07bd555555555555555555555555977fbb078f1e3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf8bfdd87879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd555555555555555555555555555555555555555555c17fbb3cfd55555555555555555555555555555613fbb1f5555555).1
private def s152 : State := .scan 1820637 3542880 73 4
private def z152 : Certificate := (decode 4096 0xf3c7879ef3de787aaaaaaaaaaaac79e3c3cf3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd55555555555555555555555555555555555555555555555555555555befeede7efeaaaaaaaab1e78f0f2feaaaaacf01e7bcf79eaaaaab303de7bdeaaacc79ef3d556f3de0f3c7bc1ef0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4eff760f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae6bfdd9e3c7bc1e3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab98ff767cfeaaaaaaaaaaaaaaaaaaab5bf767803c7bc1ef07f5555555678f783de5faaaaaaaaaaaaaac7accf79e01faaaab3c07d5555555555555).1
private def s153 : State := .scan 121982679 240915840 257 3
private def z153 : Certificate := (decode 4096 0x1e3c3cf783c079ef3c078f07bcf1e1ef55555555555555555555555560f783c079ef3c078f07bcf1ef5555555555555555555559e0780f3de780f1e0f79ef55555555555555555583c079e3c07aaaab3c7aaaaaaaaaaaaaaaab03c3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79ef55555555555555555556781e03cf79e03c783def5555555555555555583c079e3c3d556f55555555555558f03de0f01e7bcf01e3c3d555555555555555563c1e03cf79e03c7bd5555555555555581e03cf79e03c7bd555555555555560f01e78f3d563d95555555555560783c079ef3c07aaaaaaaaaaaab03c079ef3c07aaaaaaaaaaaac1e03cf55555555601e03cf79e03d5555555555560f01e7aaaaaaab03c0f555556f5555555).1
private def s154 : State := .scan 121982679 240915840 239 3
private def z154 : Certificate := (decode 4096 0x1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f0f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3d555555555555555555555583c079e3c078f07bdeaaaaaaaaacf003deab7aaaaaaaaaaaaaaaaaaaaaaab03c0f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03de3cf783c079ef3c078f07bcf1e1e3c79e3cf5555555555555555555555555555555563c3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaab1e0f01e7bcf01e3c1ef3c7878f5555555555555555555555581e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783def555555555600f1e1eaaaaaab01ef5555555555555555555555583c7d5555).1
private def s155 : State := .scan 27934033491 55410643200 241 2
private def z155 : Certificate := (decode 4096 0x1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae77f760f03c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7879ef0780f3de780f1e0f79e3c3c78f3c7879e1ef5555555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555581e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3deaaaaaaaaaaab0078f07bcf1ef55555555555801e0f7bd555563cf5555555555555555555555555).1
private def s156 : State := .scan 25738345269 51074158080 257 2
private def z156 : Certificate := (decode 4096 0xf1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3cf55555555555555555555555555555555555555555555555555555607bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef55555555555555555555555555555555555555555555555558f0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def55555555555555555555555555555555555555563c1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd5555555555555555555555555555555555555581e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaab0078f07bcf1e1e3c79e3cf5555555555555555555801e0f79e3c3c78f7aaaaaaaaaaaab1e079e3c3deaaaaade0f7aacf5555555555555555555555555).1
private def s157 : State := .scan 24274553121 48183168000 271 2
private def z157 : Certificate := (decode 4096 0xf3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd555555555555555555555555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaac01e3c1ef3c7878f1e78f0f3c3c1ef55555555555555555555555555801e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaab1e079e3c3c78f3c79eaaaaaaaaaaade0f0f1e3cf1ef55555555563c07ab1ef55555555555555555555555555).1
private def s158 : State := .scan 24274553121 48183168000 211 2
private def z158 : Certificate := (decode 4096 0x3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff76079e79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf63fdd9e0079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab48ff76780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d55555555555555555555555555555555555555555555555555555555c47fbb0781e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555555555555555557c1feec0f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef55555555555555555555555555555555555555555555555555555555563df555555555555555).1
private def s159 : State := .scan 23542657047 46737672960 277 2
private def z159 : Certificate := (decode 4096 0x1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555581e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3d5555555555555555555555555555555803c783de78f0f1e3cf1e1e78783de0f7bd55555555555555555555555555555801e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaab1e079e3c3c78f3c7879e1ef5555555555555555bc1e1e3c79e3c3cf3d55555555555563c078f3c79eaaaaaac0f3c7bd55558f3d55555555555555555555555555).1
private def s160 : State := .scan 23542657047 46737672960 229 2
private def z160 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf13fdd9e0f79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae63fdd9e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac63fdd83c03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555555555555555555555555555d87fbb0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab90ff763c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555555).1
private def s161 : State := .scan 121982679 240915840 193 3
private def z161 : Certificate := (decode 4096 0x3c7bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd5555555555555555555555555555555555557e5feec078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae73fdd81e7cfeaaaaaaaab3c01fd556001e783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555555555555555555555555556e1feecf03cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555555555555555555555555555555f07fbb3c79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555556c1feec1e5faaaaaaaaaaab03cf1e078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad77f767eaab3c7d55555555555).1
private def s162 : State := .scan 23298691689 46255841280 241 2
private def z162 : Certificate := (decode 4096 0x3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad63fdd83c78f1e1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf5555555555555555555555555555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555560f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3c3cf0f07bc3d5555555555555555555555558f07bcf1e03c79e3cf5555556079e3cf55555bd555555555555555555555555555555555).1
private def s163 : State := .scan 21103003467 41919356160 271 2
private def z163 : Certificate := (decode 4096 0xf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d55555555555555555555555555555555555555555555555556f1feec3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d5555555555555555555555555555555555555555555555555556b1feecf1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d5555555555555555555555555555555555555555555555555557d1feec1e03cf1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd55555555555555555555555555555555555555558f07bcf1e03c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaac0f3c7879e1e0f783de3cf1ef555555555555555555563cf1e078783de0f7bd5555555559e00f7aaac3d555555555555555555555555555555555555).1
private def s164 : State := .scan 19883176677 39510197760 317 2
private def z164 : Certificate := (decode 4096 0xf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e079e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab783c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e03c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c7879e1e0f783de3cf1e1e7bcf0f555555555555555555555555563c1e1e78783de0f78f3c7879ef3c3d555555555555555555555563c0f0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3deaaaaaaaaaaaaac1e07bc79e3c3deaaaaaaaaac1ef1ef5555555555555555555555555555555).1
private def s165 : State := .scan 19883176677 39510197760 241 2
private def z165 : Certificate := (decode 4096 0x1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6aff760f0f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab82ff76079e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5cff763c1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803d55555555555555555555555555555555555555555555799feec1e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd3fdd87bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f78f5555555555555555555555555555555555555555555555ea7fbb07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f78f55555555555555555555555555555555555555555555555ca7fbb0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d5555555555555555555555555555555555555555555559f5555555555555555555).1
private def s166 : State := .scan 121982679 240915840 163 3
private def z166 : Certificate := (decode 4096 0x3c78f783de7bc0783deaabf87fdd81e787879e1e78f03de00f1e0f1e3deaaaaaaaaaaaaaaaaaaaaaaab36ff76783cf1e1e7bcf03c3cf0f3c781ef0078f07bd555555555555555555555555555555cd7fbb1fd55555555555555555559e07bc1ef3c78f1ef1e0f7aaaaaaaab287fdd80f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaddbfdd81e78f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab52ff7678f0f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd555555555555555555555555555555555555555556b9feec1e3c78fbf55555555555555555555555563de03cf79e07879e1e78f03de00f1e0f1e3def55555555555555555555555555555e37fbb3c3de3cf1e1e7bcf03c3cf0f3c781ef0078f078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2aff7601e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd55555555555555555555555555555555555555555779feec0f3c3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f5555555555555555555555555555555555555555555555555555d27fbb3c79faaaaaaaaaaaab7d5555555).1
private def s167 : State := .scan 19151280603 38064702720 317 2
private def z167 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf55555555555555555555555555555555555555555555555c27fbb003c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac781e78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade0f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e03c79e3c3cf0f07bc1ef1e78f0f3de781ef55555555555555555555555555556079e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555558f07879e1e0f783de3cf1e1e7bcf0f555555555555555555555558f03c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de79eaaaaaaaaaaaaaaac1e07bc79e3c3cf7aaaaaaaaaab07bc1e3c3deaaaab0787bd55563cf5555555555555555555555555555555555).1
private def s168 : State := .scan 19151280603 38064702720 163 2
private def z168 : Certificate := (decode 4096 0x1e78f1ef07bcf781e079e0f1e0f1e3def5555555556a0ffbb3c3cf0f3c781ef0078f078f1ef555555555555555555555a77fbb3c3cf0f3c781ef0078f078f1ef55555555555555555555555bb7fbb0781ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555957fbb00f783de3cf1e1e7bcf03c3cf0f3c781ef007bd55555555555555555555555555555555665feec7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd5555555555555555555555555555555555555e17fbb078f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f5555555555555555555555555555555555555555de7fbb079e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803d55555555555555555555555555555555555555555ae7fbb1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc0f555555555555555555555555555555555555555558e7fbb0780f3de7d55555555555555555555555555555555555555).1
private def s169 : State := .scan 18175419171 36137376000 277 2
private def z169 : Certificate := (decode 4096 0x3cf1e1e7bcf03c3cf0f3c781ef007bd55555555555555555555555555cd7fbb3c0f78f3c7879ef3c0f0f3c3cf1e07bc01ef555555555555555555555555555555a57fbb0780f3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d555555555555555555555555555555555555639feecf00f3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f3d5555555555555555555555555555555555555555769feec783de78f01e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac79e3c0f0f07bc1ef1e78f0f3de781ef5555555555555555555559e00f783de3cf1e1e7bcf0f555555555555555560f03de3cf1e1e7bcf0f555555555555560f783c7879ef5555559e3c1ecf5555555555555555555555555555555555555555555555).1
private def s170 : State := .scan 121982679 240915840 137 3
private def z170 : Certificate := (decode 4096 0xf79ef03c0f3de78f783c78f1ef1e7bc1e03cf07879e1e78f03de00f7aaaaaaaaaaaaaaaaabd6ff767803cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaab9aff763c1ef3c781e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab02ff760f1e1e78783de0f78f3c7879ef3c0f0f3cf5555555555555555555555555555779feec79e3c0f0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555567803de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaab0781ef1e78f0f3de781ef55555555555555583de0f1e1e7bcf0f5555555559e3c0f79e1eaaaacf1e7aadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb9fddbc078f783de7bc0f03cf79e3c3deaee1ff760f1e3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaab86ff765faaaaaaaaaaaaaaaaaaaaaaaaaab29fddbc0fdf8feec7d555555).1
private def s171 : State := .scan 121982679 240915840 127 3
private def z171 : Certificate := (decode 4096 0x7bc0f3de78f783c78f1ef1e7bc1e03cf79e03c780f660ffbb7807aaba07fdd8f03cf1e0f555557ddfeec3cf0f3c783d555555569dfeec780f0f3c3cf1e7aaaaaaaaaab56ff763c03cf79e07879e1e78f3d555555555555555837fbb3c0f3c7879ef3c0f0f3cf55555555555555735feec1e07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaab07bc1e3c3cf79e07879ef555555555555560f0f3de781e1e7bd5555555555558f03de781ef5555559e3c0f7aaaab3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac57f76781e079ef3c7bc1e3c78f78f3de0f01e7bcf0007bc01eaaaaaaadfbfdd8f07bcf1e03c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaabbaff76079e3c3cf79e07879e1e78f3d55555555555555555558d7fbb1e78f03c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaad4bfdd9e00f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879ef55555555555555555583de0f1e1e7bcf03c3cf7aaaaaaaaaaaaab3c781ef3c3d55559e3c3d55678f55555555555555555555555555555555555555555555555555555555555555555555e2feec7d55).1
private def s172 : State := .scan 107417583 212572800 277 3
private def z172 : Certificate := (decode 4096 0x78780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef5555555555555555555555555555555555555555557e1feec1e03cf1e03c783de78f0f1e3cf1e1e78783de0f78f555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783def555555555555555555555555558f07bcf1e03c79e3c3cf0f1eaaaaaaaaaaab03cf1e1e7878f555555555563cf1e079eab3cf555555555555555555555555555555559e0780f3c780f1e0f79e3c3c78f3c7879e1e0f783def55555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783deaaaaaaaaaaaaaaaaaaaaaaaaac783de78f01e3cf1e1e7878f55555555555581e78f0f3c3deaaaaaaaaac79e3c0f7ab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e00783de78f0f1e3cf1e1e7878f5555555555555555555558f07bcf1e03c79e3cf5555556079e3deaaaadeaaaaaaaaaaaaaaacf003c1ef3c780f563deaaaaaaaaaab1e0f79e3d55555555555555555555).1
private def s173 : State := .scan 107417583 212572800 241 3
private def z173 : Certificate := (decode 4096 0x78f1e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2cff761e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff76787bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad53fdd83c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f79e3c078f3c7879e1e0f783def5555555555555555581e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaac79e3c0f0f07bc3d555555567803deaab0f5555555555555555555555555555555555555555555583c78f1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef5555555555555555555555555555555555555555b47fbb3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc8ff760f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac783de78f01e3cf1e1e7878f55555555555581e78f0f3c3c7aaaaaaaaaab1e78f03c3deaaacf1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555).1
private def s174 : State := .scan 107417583 212572800 211 3
private def z174 : Certificate := (decode 4096 0x79ef3c7bc1e3c78f3de781e1e7879e3cf5555555555555d37fbb0f1e1e7bcf03c3cf3d555555555555675feecf1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaeabfdd83c079e1e78f0f3c3c1ef07bc79e3c3cf79e07bd55555555555555555555555555ae7fbb3c03c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd3fdd8f07bcf1e03c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaac0f3c7879e1e0f783de3cf1e1ef55555555555555555555563cf1e078783de0f78f555555555567803de0f78f555555560f783def5555555555555555555555555555555555555555555555555555555581e78f1e7879e1e78f3d55555555bb7fbb078f1e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555785feec1e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555779feecf1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac73fdd83c079e3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3cf55555555555555555555555555555555555789feecf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783de78f01e3cf1e1e78783de0f78f55555555555555555581e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaab1e78f03c3c1ef07bdeaaaaaaaaacf007bc1ef55555583def555555555555555555555555555555555555555555555555678f7d5555555).1
private def s175 : State := .scan 107417583 212572800 193 3
private def z175 : Certificate := (decode 4096 0xf781e079ef3c7bc1e3c78f78f3de0f01e79e1e7bcf03c3cf3d55555555555fd7fbb3c01ef07bc79e3c3cf79e07879ef5555555555555555555f97fbb1e0f79e3c0f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaab1cff76079e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaac79e3c0f0f07bc1ef1e78f0f7aaaaaaaaaaaaaaab3c01ef07bc79e3c3deaaaaaaaaaaaac1e07bc79e3deaaaaaaac1ef1ef555555555555555555555555555555555555555555555555555555555555559e03c0f3de78f783c78f1ef0f3d77dfeecf1e1e78f3d5555579dfeec1e03cf3de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaac2bfdd9e003cf0f07bc1ef1e78f0f3de781ef5555555555555555555555685feec783de78f01e3cf1e1e78783de0f78f3c7879ef3cf5555555555555555555555555581e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaab1e78f0f3c01ef07bc79e3deaaaaaaaaaac1e07bc7aaaab07bcf55555555555555555555555555555555555555555555555555555555555607d5555).1
private def s176 : State := .scan 1820637 3542880 59 4
private def z176 : Certificate := (decode 4096 0x1ef3de7bcf01e78f5555555555f9fbb3cf79ef3c079e3c79e3c3cf0f07bc1ef1e78f0f3de781ef55555555555555555555555555555d67fbb3c7bc1ef07bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeb7f760f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f3d83de1e7bcf3d555e37fbb3c781ef567bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf5fdd9e3c7bc1f7eaaaaaaaaaaaaaaaaaaaaaaaadcfddbc79e3c3cf78f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef55555555555555555555555555555556d9feede7bcf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab08ff767807eaaaaaaaaaaaf8fdd879e3c3cf79ef3c079ef55555555555555d1fbb37d555).1
private def s177 : State := .power 95823 177144 19 1 4
private def z177 : Certificate := (decode 4096 0x3def3c78f78f3de7aaaaaaaaaf1f76f79e3c7bc7bde7bcf01e78f783de3c79ef55555555555555555c5fbb3c1e7bcf79e03cf1ef07bc78f3cf5555555555555555555599fbb0f1e1e7bcf79e03cf1ef07bc783c7aab3cf555555555555555555555589fbb3c7879ef3c780f3c7bc1ef03cf5560f5bd55555555555556780f3c7bc1eaaaaaaaaaaaaaaaaaaaaaaaaaabc7ddbcf7bde78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1ef555555555555555555555555555555555555586feecf1e78f1ef07bcf781e079ef3c7bc1e3c78f1e78f0f3c3c7aaaaaaaaabdcff760f1e3cf1e1e7878f555555555555759feecf1e1e3c79e3c3cf0f3d5555555555555719feec1e03cf3c078f07bcf1e1e3c79e3c3cf3d555555555555555555555771feecf003c1ef3c7878f1e78f1eaaaaaaaaaaaaaaab1e0f79e3c078f3d5556079eaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd8f1f5555570fbb).1
private def s178 : State := .scan 16194087 29950888 47 5
private def z178 : Certificate := (decode 4096 0x78079e03cf1ef5555555757eecf1e7bcf79e03cf1ef55555555555b9fbb07879ef3de780f3cf555555555555a9fbb3c7879ef7aaaaaaaaaaac1e1e1e7bcf79e03cf3d555555555555c9fbb078f0f3de7bcf07aaaaaaaaaaacf3d55556781e3c3cf79ef55555556f559eaaaac0f1e3c3cf79ef3c07bd555555555557c7eec1e3c3cf79ef7aaaaaaaacf3d55556781e3c3cf7aaaaaacf5561edeaaaab0781ef56f55bd56f5555563c01e1e7bd5561edeaaacf1eb7aaab1eab01ef5bd5bd56f5555).1
private def s179 : State := .scan 696345741 1317839072 61 4
private def z179 : Certificate := (decode 4096 0x1ef3de780f3cf55555555585fbb1e7bcf79e03cf3d5555555556e7eec1e1e7bcf79e03deaaaaaaaaaad4fdd9e03cf79ef3c1eaaaaaaaac3c79ef55bd5555555561e1e7bcf79e03deaaaaaaaaabd3f760f1e1e7bcf79e03deaaaaaaaaaaaacf3d5556078f0f3de7bcf07aaaaaaaaaaacf01e7bcf7aaaaac3cf555555583c07bd55bd556f5555580f3c7879ef3de783d55555555556c7eec1e3c3cf79ef7aaaaaaaadeaac0f1e1e7bcf7aaaaaaab3cf55560f3d56f555601e3c3deaaaab7aadeb03d6f55bd555).1
private def s180 : State := .scan 696345741 1317839072 47 4
private def z180 : Certificate := (decode 4096 0x7878f3de3cf1e1e7bcf079e7aaabdbf76781eaaaaaaaaaaaaaaaac3cf78f3c787879e7aabbbf76f3c03cf3d5555637eec01ef555581eaaaaaaaaaaaaaaab07bc3d9e3c3c3de780f7aaaaaaf2fddbcf1e03deaaaab01eaac1eaaaaaaaaaaaaab3c0f3c7bd555ddfbb3c7878f3de783d55555bcf1e0f555607aadeaaaaaaaaaac1e3c3c79ef3c1eaaaaade78f0f55581eab7aaaaaaaaacf1e1e7bd555555555555563c03de0f7aaabc1fdd9e03cf1ef55555737eec1ef3c079e3deaaaaaaaaf2fdd9e3c3c79ef3c1eaaaaade78f0f55581eab7aaaaaaaaaaaaab079ef3de780f3cf55555555717eec079ef3de780f3cf5555555555599fbb3c7878f3def556f3def555555555559e0f1e1e7bcf79e03deaaaaaaaaaaac4fdd9e3c3c7b7aaaaaaab079eab7aaaaab7d555).1
private def s181 : State := .scan 599181219 1138133744 59 4
private def z181 : Certificate := (decode 4096 0x1e7bc79e3c3c03cf3d5555cdfbb79e3c07bd5555603d5583d55555555555555583de1ef783fbb3c7878f3de780f7aaaaaaade78f07aaab01eaadeaaaaaaaaaaab3de0f1e1e3cf79e1eaaaab79e7b3d555555559e3d555555581ef0f3c7bd556f7eecf0f79e03cf3d555555657eec3c79ef3c1eaaaaade78f07aaab03d56f5555555555558f003cf3d5555637eecf1e1e7bcf1e1eaab7aaaaaaaaaade0f01e7bcf79e0f5555555561e3cf79e1eaaaab79e7b7aaaaaaaacf01e7aaadeaaaaaaac0f07bcf79e03deaaaaaaac2fdd9e3c3cf79e7b7aaaaaaaaaade0f01e7bcf79e1eaaaaaaab0f1e7bd56f5555559e3d555558f079eab7aab78f55555).1
private def s182 : State := .scan 599181219 1138133744 43 4
private def z182 : Certificate := (decode 4096 0x1e78f5c0feec781e1e7bcf79e07aaaaaaaaaae4fdd8f1e1e7bcf79e07aaaaaaaaaaaf8fdd878f3c7879ef3de781eaaaaaaaaaaaabc3f763c79e3c3cf79ef3d5555555555bc1e3c3cf79ef3c0f555555555556780f3de78f7b7eecf07aaaaaaaab0f1e78f0f55581eab7aaab79e3d67aaaaaaaaaaaaaaaaab07878f3c7879ef3de787aaaaaaaaaaaaf0fdd9ef1e78f0f3de7bcf01ef55555555555555687eec1ef1e78f0f3de7bcf00f6f55555555555555567bc1e3c3c3debbbf76f3c0f558dfbb01eaac1eaaaaaaaaaab3c7878f3cf6f556f3cf6f55555555555555558f1f5555).1
private def s183 : State := .scan 502016697 958428416 67 4
private def z183 : Certificate := (decode 4096 0x78f3c7879ef3c1eae6fdd9eaaaaaaaaaac3cf1e1e3e77eede79e0f557d7eec0f55bd555555555583c3dedefdd878f3c1eaaaeafddbcf1e1eaab3d555555559e03cf79ef7aaaaab0f1e7bdeaadeaaaaaaaab03cf1e1e7bcf1e1eaab7aaaaaaaaab078f0f3de79edeaaaaaaab3cf555581e0f07aaadafdd878f3de787aaaaade79edeaaaaaaab3c079ef3def5555561e3deb7aaaaaaab0780f3def5555879ef555555bd555).1
private def s184 : State := .scan 502016697 958428416 43 4
private def z184 : Certificate := (decode 4096 0xf3c78f7803d558dfbb0f79e07aaaaaf2fdd9ef3de781eaaaaab8bf76079ef3de783d5555555d9fbb3c079ef3def5555561e3cf7bd55bcf3d9eaaaaaaaaaaaaaaaaacf1e00f3d555cdfbb783cf79ef3c0f55555556e7eecf0f0f3de7bcf07aaaaaaaaab93f760f1e1e7bcf7bd5555555678f0f1e7bcf555bcf3d9eaaaaaaaaaaaaaaaac78783de3cf1e1e7bcf79e0f555555555555559e1e78f0f3de7bcf07aaaaaaaaaaaab078f0f3de7bc3dedfbb7aaaaaaaaacf1e1e3cf7bd55bcf3d95555555555556f1f555555).1
private def s185 : State := .scan 469628523 898526640 59 4
private def z185 : Certificate := (decode 4096 0x3c3cf79ef3c3d55555557a7eec3cf1e1e7bcf7bd55555556c7eecf0f3c7879ef3def55555555560f1e1e7bcf79eaaaaaaaacf1e1e7bcf55555555555580f3c7879ef3def55555555591fbb3c3cf1e1e7bcf79e0f55555555555560f1e1e7bcf79e0f555555555559e3c3c79e7b7aab79e7b2aaaaaaaaaaab07879e3c3cf79ef3c1eaaaaaaaaaaaac1e3c3cf79ef1edeaaaaaaaab3c7878f3def556f3d5555555556781e3c3c7f6fddbcf3d9eaaaaaaaacf1e1e3cf7bd55bd555555583c7879ef555555bd55555).1
private def s186 : State := .scan 16194087 29950888 23 5
private def z186 : Certificate := (decode 4096 0x7bde3decf7bcf1e1e7bdeaaaaaad8fdd9e7bc79e3c3cf7aaaaaaaab83f763c3c79ef1e78f0f3def5555555555561e7bc79e3c3c3debcbf76f3d5555555555583de3cf1e1e3dbcf55555555559e07bd797eecf1e1e3dbd555555583c7879ef555555bd55555555555575eec7bde78f0f3de7bdeaaaaaaab63f763cf78f3de3cf1e1e7bcf79eaaaaaaaaaaaaabd7dd9ef78f1ef1e7bc03d5637eecf1e1e3cf7bd55bcf3dbd5555555555555556cfbb3c78f780f56b7eecf3cf79e1eaaaad2fdd81e7bcf79e1eaaaaaabb3f7678f0f3def5555555555555563c9fd55555558f58f3c7bc79ef1e781eb9bf761e3cf7bd55bcf3d9eaaaaaaaaaaaaaaac5f7678feaab1e7dfab3c3f59f555555).1
private def s187 : State := .power 567 968 13 2 5
private def z187 : Certificate := (decode 4096 0x799ef79ef3c783d85fbb1e7ab73f761e3c3cf5555627eec3cf1e1e7aaaaaae8fdd879e3c3cf555555583deacf3d555555555555c3eecbfaab33c7bc79ef1e78f0f3de78f01e78f783de3c7aaaaaaaaaaaaab3c01e3de0f7bd5555559e3de0f7bd555555555555555555555555abeece7f3def1e7bcf1e3de1ecf555555555575eecdef79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7bd5555555555555555555555555555555555555555c6feec7bde780f3c7bc1e3faaaaaaaaaaacafdd9e7879ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaab53f7677eaaaebdd87efaaaab).1
private def s188 : State := .power 567 968 13 1 5
private def z188 : Certificate := (decode 4096 0x1f3).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h0 : s0.Closed :=
  fcheck_sound z0 s0 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h1 : s1.Closed :=
  fcheck_sound z1 s1 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h2 : s2.Closed :=
  fcheck_sound z2 s2 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h3 : s3.Closed :=
  fcheck_sound z3 s3 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h4 : s4.Closed :=
  fcheck_sound z4 s4 [s2,s3] ⟨h2,⟨h3,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h5 : s5.Closed :=
  fcheck_sound z5 s5 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h6 : s6.Closed :=
  fcheck_sound z6 s6 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h7 : s7.Closed :=
  fcheck_sound z7 s7 [s6] ⟨h6,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h8 : s8.Closed :=
  fcheck_sound z8 s8 [s0,s1,s4,s5,s7] ⟨h0,⟨h1,⟨h4,⟨h5,⟨h7,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h9 : s9.Closed :=
  fcheck_sound z9 s9 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h10 : s10.Closed :=
  fcheck_sound z10 s10 [s9] ⟨h9,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h11 : s11.Closed :=
  fcheck_sound z11 s11 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h12 : s12.Closed :=
  fcheck_sound z12 s12 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h13 : s13.Closed :=
  fcheck_sound z13 s13 [s12] ⟨h12,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h14 : s14.Closed :=
  fcheck_sound z14 s14 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h15 : s15.Closed :=
  fcheck_sound z15 s15 [s13,s14] ⟨h13,⟨h14,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h16 : s16.Closed :=
  fcheck_sound z16 s16 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h17 : s17.Closed :=
  fcheck_sound z17 s17 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h18 : s18.Closed :=
  fcheck_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h19 : s19.Closed :=
  fcheck_sound z19 s19 [s10,s11,s15,s16,s18] ⟨h10,⟨h11,⟨h15,⟨h16,⟨h18,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h20 : s20.Closed :=
  fcheck_sound z20 s20 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h21 : s21.Closed :=
  fcheck_sound z21 s21 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h22 : s22.Closed :=
  fcheck_sound z22 s22 [s21] ⟨h21,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h23 : s23.Closed :=
  fcheck_sound z23 s23 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h24 : s24.Closed :=
  fcheck_sound z24 s24 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h25 : s25.Closed :=
  fcheck_sound z25 s25 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h26 : s26.Closed :=
  fcheck_sound z26 s26 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h27 : s27.Closed :=
  fcheck_sound z27 s27 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h28 : s28.Closed :=
  fcheck_sound z28 s28 [s22,s23,s24,s25,s26,s27] ⟨h22,⟨h23,⟨h24,⟨h25,⟨h26,⟨h27,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h29 : s29.Closed :=
  fcheck_sound z29 s29 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h30 : s30.Closed :=
  fcheck_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h31 : s31.Closed :=
  fcheck_sound z31 s31 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h32 : s32.Closed :=
  fcheck_sound z32 s32 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h33 : s33.Closed :=
  fcheck_sound z33 s33 [s30,s31,s32] ⟨h30,⟨h31,⟨h32,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h34 : s34.Closed :=
  fcheck_sound z34 s34 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h35 : s35.Closed :=
  fcheck_sound z35 s35 [s34] ⟨h34,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h36 : s36.Closed :=
  fcheck_sound z36 s36 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h37 : s37.Closed :=
  fcheck_sound z37 s37 [s36] ⟨h36,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h38 : s38.Closed :=
  fcheck_sound z38 s38 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h39 : s39.Closed :=
  fcheck_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h40 : s40.Closed :=
  fcheck_sound z40 s40 [s35,s37,s39] ⟨h35,⟨h37,⟨h39,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h41 : s41.Closed :=
  fcheck_sound z41 s41 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h42 : s42.Closed :=
  fcheck_sound z42 s42 [s41] ⟨h41,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h43 : s43.Closed :=
  fcheck_sound z43 s43 [s42] ⟨h42,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h44 : s44.Closed :=
  fcheck_sound z44 s44 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h45 : s45.Closed :=
  fcheck_sound z45 s45 [s44] ⟨h44,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h46 : s46.Closed :=
  fcheck_sound z46 s46 [s40,s43,s45] ⟨h40,⟨h43,⟨h45,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h47 : s47.Closed :=
  fcheck_sound z47 s47 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h48 : s48.Closed :=
  fcheck_sound z48 s48 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h49 : s49.Closed :=
  fcheck_sound z49 s49 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h50 : s50.Closed :=
  fcheck_sound z50 s50 [s48,s49] ⟨h48,⟨h49,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h51 : s51.Closed :=
  fcheck_sound z51 s51 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h52 : s52.Closed :=
  fcheck_sound z52 s52 [s51] ⟨h51,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h53 : s53.Closed :=
  fcheck_sound z53 s53 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h54 : s54.Closed :=
  fcheck_sound z54 s54 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h55 : s55.Closed :=
  fcheck_sound z55 s55 [s54] ⟨h54,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h56 : s56.Closed :=
  fcheck_sound z56 s56 [s55] ⟨h55,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h57 : s57.Closed :=
  fcheck_sound z57 s57 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h58 : s58.Closed :=
  fcheck_sound z58 s58 [s57] ⟨h57,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h59 : s59.Closed :=
  fcheck_sound z59 s59 [s58] ⟨h58,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h60 : s60.Closed :=
  fcheck_sound z60 s60 [s50,s52,s53,s56,s59] ⟨h50,⟨h52,⟨h53,⟨h56,⟨h59,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h61 : s61.Closed :=
  fcheck_sound z61 s61 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h62 : s62.Closed :=
  fcheck_sound z62 s62 [s61] ⟨h61,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h63 : s63.Closed :=
  fcheck_sound z63 s63 [s8,s19,s20,s28,s33,s46,s47,s60,s62] ⟨h8,⟨h19,⟨h20,⟨h28,⟨h33,⟨h46,⟨h47,⟨h60,⟨h62,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h64 : s64.Closed :=
  fcheck_sound z64 s64 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h65 : s65.Closed :=
  fcheck_sound z65 s65 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h66 : s66.Closed :=
  fcheck_sound z66 s66 [s64,s65] ⟨h64,⟨h65,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h67 : s67.Closed :=
  fcheck_sound z67 s67 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h68 : s68.Closed :=
  fcheck_sound z68 s68 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h69 : s69.Closed :=
  fcheck_sound z69 s69 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h70 : s70.Closed :=
  fcheck_sound z70 s70 [s69] ⟨h69,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h71 : s71.Closed :=
  fcheck_sound z71 s71 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h72 : s72.Closed :=
  fcheck_sound z72 s72 [s71] ⟨h71,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h73 : s73.Closed :=
  fcheck_sound z73 s73 [s66,s67,s68,s70,s72] ⟨h66,⟨h67,⟨h68,⟨h70,⟨h72,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h74 : s74.Closed :=
  fcheck_sound z74 s74 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h75 : s75.Closed :=
  fcheck_sound z75 s75 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h76 : s76.Closed :=
  fcheck_sound z76 s76 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h77 : s77.Closed :=
  fcheck_sound z77 s77 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h78 : s78.Closed :=
  fcheck_sound z78 s78 [s77] ⟨h77,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h79 : s79.Closed :=
  fcheck_sound z79 s79 [s74,s75,s76,s78] ⟨h74,⟨h75,⟨h76,⟨h78,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h80 : s80.Closed :=
  fcheck_sound z80 s80 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h81 : s81.Closed :=
  fcheck_sound z81 s81 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h82 : s82.Closed :=
  fcheck_sound z82 s82 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h83 : s83.Closed :=
  fcheck_sound z83 s83 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h84 : s84.Closed :=
  fcheck_sound z84 s84 [s80,s81,s82,s83] ⟨h80,⟨h81,⟨h82,⟨h83,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h85 : s85.Closed :=
  fcheck_sound z85 s85 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h86 : s86.Closed :=
  fcheck_sound z86 s86 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h87 : s87.Closed :=
  fcheck_sound z87 s87 [s84,s85,s86] ⟨h84,⟨h85,⟨h86,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h88 : s88.Closed :=
  fcheck_sound z88 s88 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h89 : s89.Closed :=
  fcheck_sound z89 s89 [s87,s88] ⟨h87,⟨h88,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h90 : s90.Closed :=
  fcheck_sound z90 s90 [s73,s79,s89] ⟨h73,⟨h79,⟨h89,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h91 : s91.Closed :=
  fcheck_sound z91 s91 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h92 : s92.Closed :=
  fcheck_sound z92 s92 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h93 : s93.Closed :=
  fcheck_sound z93 s93 [s91,s92] ⟨h91,⟨h92,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h94 : s94.Closed :=
  fcheck_sound z94 s94 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h95 : s95.Closed :=
  fcheck_sound z95 s95 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h96 : s96.Closed :=
  fcheck_sound z96 s96 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h97 : s97.Closed :=
  fcheck_sound z97 s97 [s94,s95,s96] ⟨h94,⟨h95,⟨h96,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h98 : s98.Closed :=
  fcheck_sound z98 s98 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h99 : s99.Closed :=
  fcheck_sound z99 s99 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h100 : s100.Closed :=
  fcheck_sound z100 s100 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h101 : s101.Closed :=
  fcheck_sound z101 s101 [s98,s99,s100] ⟨h98,⟨h99,⟨h100,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h102 : s102.Closed :=
  fcheck_sound z102 s102 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h103 : s103.Closed :=
  fcheck_sound z103 s103 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h104 : s104.Closed :=
  fcheck_sound z104 s104 [s101,s102,s103] ⟨h101,⟨h102,⟨h103,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h105 : s105.Closed :=
  fcheck_sound z105 s105 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h106 : s106.Closed :=
  fcheck_sound z106 s106 [s93,s97,s104,s105] ⟨h93,⟨h97,⟨h104,⟨h105,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h107 : s107.Closed :=
  fcheck_sound z107 s107 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h108 : s108.Closed :=
  fcheck_sound z108 s108 [s107] ⟨h107,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h109 : s109.Closed :=
  fcheck_sound z109 s109 [s108] ⟨h108,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h110 : s110.Closed :=
  fcheck_sound z110 s110 [s109] ⟨h109,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h111 : s111.Closed :=
  fcheck_sound z111 s111 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h112 : s112.Closed :=
  fcheck_sound z112 s112 [s111] ⟨h111,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h113 : s113.Closed :=
  fcheck_sound z113 s113 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h114 : s114.Closed :=
  fcheck_sound z114 s114 [s113] ⟨h113,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h115 : s115.Closed :=
  fcheck_sound z115 s115 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h116 : s116.Closed :=
  fcheck_sound z116 s116 [s114,s115] ⟨h114,⟨h115,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h117 : s117.Closed :=
  fcheck_sound z117 s117 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h118 : s118.Closed :=
  fcheck_sound z118 s118 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h119 : s119.Closed :=
  fcheck_sound z119 s119 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h120 : s120.Closed :=
  fcheck_sound z120 s120 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h121 : s121.Closed :=
  fcheck_sound z121 s121 [s120] ⟨h120,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h122 : s122.Closed :=
  fcheck_sound z122 s122 [s121] ⟨h121,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h123 : s123.Closed :=
  fcheck_sound z123 s123 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h124 : s124.Closed :=
  fcheck_sound z124 s124 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h125 : s125.Closed :=
  fcheck_sound z125 s125 [s122,s123,s124] ⟨h122,⟨h123,⟨h124,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h126 : s126.Closed :=
  fcheck_sound z126 s126 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h127 : s127.Closed :=
  fcheck_sound z127 s127 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h128 : s128.Closed :=
  fcheck_sound z128 s128 [s125,s126,s127] ⟨h125,⟨h126,⟨h127,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h129 : s129.Closed :=
  fcheck_sound z129 s129 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h130 : s130.Closed :=
  fcheck_sound z130 s130 [s129] ⟨h129,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h131 : s131.Closed :=
  fcheck_sound z131 s131 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h132 : s132.Closed :=
  fcheck_sound z132 s132 [s131] ⟨h131,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h133 : s133.Closed :=
  fcheck_sound z133 s133 [s128,s130,s132] ⟨h128,⟨h130,⟨h132,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h134 : s134.Closed :=
  fcheck_sound z134 s134 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h135 : s135.Closed :=
  fcheck_sound z135 s135 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h136 : s136.Closed :=
  fcheck_sound z136 s136 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h137 : s137.Closed :=
  fcheck_sound z137 s137 [s134,s135,s136] ⟨h134,⟨h135,⟨h136,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h138 : s138.Closed :=
  fcheck_sound z138 s138 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h139 : s139.Closed :=
  fcheck_sound z139 s139 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h140 : s140.Closed :=
  fcheck_sound z140 s140 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h141 : s141.Closed :=
  fcheck_sound z141 s141 [s140] ⟨h140,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h142 : s142.Closed :=
  fcheck_sound z142 s142 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h143 : s143.Closed :=
  fcheck_sound z143 s143 [s142] ⟨h142,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h144 : s144.Closed :=
  fcheck_sound z144 s144 [s137,s138,s139,s141,s143] ⟨h137,⟨h138,⟨h139,⟨h141,⟨h143,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h145 : s145.Closed :=
  fcheck_sound z145 s145 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h146 : s146.Closed :=
  fcheck_sound z146 s146 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h147 : s147.Closed :=
  fcheck_sound z147 s147 [s144,s145,s146] ⟨h144,⟨h145,⟨h146,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h148 : s148.Closed :=
  fcheck_sound z148 s148 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h149 : s149.Closed :=
  fcheck_sound z149 s149 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h150 : s150.Closed :=
  fcheck_sound z150 s150 [s149] ⟨h149,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h151 : s151.Closed :=
  fcheck_sound z151 s151 [s147,s148,s150] ⟨h147,⟨h148,⟨h150,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h152 : s152.Closed :=
  fcheck_sound z152 s152 [s112,s116,s117,s118,s119,s133,s151] ⟨h112,⟨h116,⟨h117,⟨h118,⟨h119,⟨h133,⟨h151,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h153 : s153.Closed :=
  fcheck_sound z153 s153 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h154 : s154.Closed :=
  fcheck_sound z154 s154 [s153] ⟨h153,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h155 : s155.Closed :=
  fcheck_sound z155 s155 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h156 : s156.Closed :=
  fcheck_sound z156 s156 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h157 : s157.Closed :=
  fcheck_sound z157 s157 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h158 : s158.Closed :=
  fcheck_sound z158 s158 [s157] ⟨h157,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h159 : s159.Closed :=
  fcheck_sound z159 s159 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h160 : s160.Closed :=
  fcheck_sound z160 s160 [s159] ⟨h159,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h161 : s161.Closed :=
  fcheck_sound z161 s161 [s154,s155,s156,s158,s160] ⟨h154,⟨h155,⟨h156,⟨h158,⟨h160,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h162 : s162.Closed :=
  fcheck_sound z162 s162 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h163 : s163.Closed :=
  fcheck_sound z163 s163 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h164 : s164.Closed :=
  fcheck_sound z164 s164 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h165 : s165.Closed :=
  fcheck_sound z165 s165 [s164] ⟨h164,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h166 : s166.Closed :=
  fcheck_sound z166 s166 [s161,s162,s163,s165] ⟨h161,⟨h162,⟨h163,⟨h165,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h167 : s167.Closed :=
  fcheck_sound z167 s167 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h168 : s168.Closed :=
  fcheck_sound z168 s168 [s167] ⟨h167,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h169 : s169.Closed :=
  fcheck_sound z169 s169 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h170 : s170.Closed :=
  fcheck_sound z170 s170 [s166,s168,s169] ⟨h166,⟨h168,⟨h169,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h171 : s171.Closed :=
  fcheck_sound z171 s171 [s170] ⟨h170,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h172 : s172.Closed :=
  fcheck_sound z172 s172 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h173 : s173.Closed :=
  fcheck_sound z173 s173 [s172] ⟨h172,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h174 : s174.Closed :=
  fcheck_sound z174 s174 [s173] ⟨h173,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h175 : s175.Closed :=
  fcheck_sound z175 s175 [s174] ⟨h174,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h176 : s176.Closed :=
  fcheck_sound z176 s176 [s152,s171,s175] ⟨h152,⟨h171,⟨h175,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h177 : s177.Closed :=
  fcheck_sound z177 s177 [s176] ⟨h176,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h178 : s178.Closed :=
  fcheck_sound z178 s178 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h179 : s179.Closed :=
  fcheck_sound z179 s179 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h180 : s180.Closed :=
  fcheck_sound z180 s180 [s179] ⟨h179,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h181 : s181.Closed :=
  fcheck_sound z181 s181 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h182 : s182.Closed :=
  fcheck_sound z182 s182 [s181] ⟨h181,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h183 : s183.Closed :=
  fcheck_sound z183 s183 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h184 : s184.Closed :=
  fcheck_sound z184 s184 [s183] ⟨h183,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h185 : s185.Closed :=
  fcheck_sound z185 s185 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h186 : s186.Closed :=
  fcheck_sound z186 s186 [s178,s180,s182,s184,s185] ⟨h178,⟨h180,⟨h182,⟨h184,⟨h185,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h187 : s187.Closed :=
  fcheck_sound z187 s187 [s63,s90,s106,s110,s177,s186] ⟨h63,⟨h90,⟨h106,⟨h110,⟨h177,⟨h186,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h188 : s188.Closed :=
  fcheck_sound z188 s188 [s187] ⟨h187,True.intro⟩ (by decide +kernel)

private theorem close0 : (State.power 567 968 13 1 5).Closed := h188

end OddWeirdFourAfterThirteenCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdFourAfterThirteenCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdFourAfterThirteenCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdFourAfterThirteenCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdFourAfterThirteenCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdFourAfterThirteenCertificateCoordinates.divisorSum [x] *
          OddWeirdFourAfterThirteenCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdFourAfterThirteenCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdFourAfterThirteenCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdFourAfterThirteenCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdFourAfterThirteenCertificateArithmetic.State.power 567 968 13 1 5).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  change OddWeirdFourAfterThirteenCertificateArithmetic.Power 567 968 13 1 5 at h
  intro a aLower
  have run := h a aLower
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdFourAfterThirteenCertificateCoordinates.TailFits (13 + 2) (xs ++ [(q,e)]) := by
    generalize hp : ((13 + 2):ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdFourAfterSevenSplitCoordinates.number_cons (by rfl) xs
  have coordinateSumEq (p a : ℕ) := (OddWeirdFourAfterSevenSplitCoordinates.powerSum_eq_sum p a).trans
    (OddWeirdFourAfterThirteenCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdFourAfterSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdFourAfterSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  exact transport OddWeirdFourAfterThirteenCertificateArithmetic.close0
