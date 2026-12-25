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

namespace OddWeirdFourAfterFifteenCertificateCoordinates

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


end OddWeirdFourAfterFifteenCertificateCoordinates

namespace OddWeirdFourAfterFifteenCertificateCoordinates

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

end OddWeirdFourAfterFifteenCertificateCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Search 567 968 15 6`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdFourAfterFifteenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdFourAfterFifteenCertificateCoordinates

namespace OddWeirdFourAfterFifteenCertificateCoordinates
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

end OddWeirdFourAfterFifteenCertificateCoordinates

namespace OddWeirdFourAfterFifteenCertificateCoordinates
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

end OddWeirdFourAfterFifteenCertificateCoordinates






namespace OddWeirdFourAfterFifteenCertificateIntervals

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


end OddWeirdFourAfterFifteenCertificateIntervals

namespace OddWeirdFourAfterFifteenCertificateResidues

open OddWeirdFourAfterFifteenCertificateIntervals Finset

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

end OddWeirdFourAfterFifteenCertificateResidues


namespace OddWeirdFourAfterFifteenCertificateTerminal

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

end OddWeirdFourAfterFifteenCertificateTerminal

namespace OddWeirdFourAfterFifteenCertificateArithmetic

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

end OddWeirdFourAfterFifteenCertificateArithmetic

namespace OddWeirdFourAfterFifteenCertificateFloors

open OddWeirdFourAfterFifteenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdFourAfterFifteenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdFourAfterFifteenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdFourAfterFifteenCertificateFloors

namespace OddWeirdFourAfterFifteenCertificateFloors

open OddWeirdFourAfterFifteenCertificateCoordinates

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

end OddWeirdFourAfterFifteenCertificateFloors

namespace OddWeirdFourAfterFifteenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdFourAfterFifteenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdFourAfterFifteenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdFourAfterFifteenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdFourAfterFifteenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdFourAfterFifteenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdFourAfterFifteenCertificateArithmetic.primeTest_true]
  · exact OddWeirdFourAfterFifteenCertificateArithmetic.primeTest_true p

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

end OddWeirdFourAfterFifteenCertificateFloors

namespace OddWeirdFourAfterFifteenCertificateArithmetic

open OddWeirdFourAfterFifteenCertificateCoordinates OddWeirdFourAfterFifteenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdFourAfterFifteenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdFourAfterFifteenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdFourAfterFifteenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdFourAfterFifteenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdFourAfterFifteenCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdFourAfterFifteenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdFourAfterFifteenCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdFourAfterFifteenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdFourAfterFifteenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdFourAfterFifteenCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdFourAfterFifteenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdFourAfterFifteenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdFourAfterFifteenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdFourAfterFifteenCertificateResidues.closed n s || OddWeirdFourAfterFifteenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdFourAfterFifteenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdFourAfterFifteenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdFourAfterFifteenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdFourAfterFifteenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdFourAfterFifteenCertificateArithmetic


namespace OddWeirdFourAfterFifteenCertificateArithmetic

open OddWeirdFourAfterFifteenCertificateCoordinates OddWeirdFourAfterFifteenCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdFourAfterFifteenCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdFourAfterFifteenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdFourAfterFifteenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdFourAfterFifteenCertificateArithmetic

namespace OddWeirdFourAfterFifteenCertificateArithmetic
open OddWeirdFourAfterFifteenCertificateCoordinates
open OddWeirdFourAfterFifteenCertificateFloors OddWeirdFourAfterFifteenCertificateResidues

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
  OddWeirdFourAfterFifteenCertificateTerminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdFourAfterFifteenCertificateTerminal.lastPrime n s)))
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
  let total := sigma*OddWeirdFourAfterFifteenCertificateTerminal.powerSum q e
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


private def s0 : State := .scan 509733 929280 37 4
private def z0 : Certificate := (decode 4096 0x3c7adeab1e7ab379e3c7bd555bd5bd5663deb379ef1e7bc7bd555557afbb1ef1e7bc7bd555555abeecf1e3de3cf5555558f7aaab379ef5678f1ef555663c7aaacf559ef6f5558f66f3cf58f56f56f59bd5).1
private def s1 : State := .power 476847 843128 31 1 4
private def z1 : Certificate := (decode 4096 0x1ef558f1e3eafbb1eaab379e78f78f7aaaab17dd8f556f5580f5bd5bd66f7b2aab0783deb17ddbd59ef55599ef7bc79ef1ef5555566fbb3de3de3cf7bd55555cbeec79eaaab379e3c7bc7bd555558f55678f1ef7aaaac7bd9bd5567bd55678f59e3deab7ab7acdeaab).1
private def s2 : State := .power 567 968 29 1 5
private def z2 : Certificate := (decode 4096 0xf03c7bd555bd59eaadeab7ac0f1eb7aadeab1e1ef66fbb1ef72fbb1eaab31eb3c78f7aaab7ab3deaab00f7aadeadeb37aaac787b7acdeacaacfc79e7b7b7acdeacaac0f03c7bd555bd5bd56f558f01eb7ab7acdeaab079edeab33def78f3de3deaaaaacdf767ab379ef56f559ef3d6f59bd5563eac78f66f5667bdeb37ab2ab).1
private def s3 : State := .scan 404271 743424 41 4
private def z3 : Certificate := (decode 4096 0x7b379e3c7bdeaaaab3cf78f3c7879ef55555555707eede7bc79e3c3cf55555555607eec7878f3deaaade3cf7bd55561ef5599eaaaaacf1e1edeaaac787b37aaab7aacde78f56f5678f566f5678f563c7aaac78f7aaab3d56f5).1
private def s4 : State := .scan 14958027 28250112 43 3
private def z4 : Certificate := (decode 4096 0xf3c7878f3de3cf7aaaaaab378f3de7aab1ecdeaaaaaaacf79e3c3cf79ef3c1eaaaaaaaaaab63f7663cf1e1e7bcf79e0f55555555555591fbb1e1e3cf78f7aaaaab78f3de3cf555555bc79ef1e7bd555555bc79ef1e7aaaaab307bd599ef3d559e6f5555555678f1ef7aaaacc78f78f3def55559bc7aaaaac78f5555).1
private def s5 : State := .power 13041 23232 31 2 4
private def z5 : Certificate := (decode 4096 0x78f1e1edeaaaac1e7aab1ef55556781eadeadeaaac783c7aab3deab379e3d5bd5bd55583c78f556f5599ef03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf7678f1ef07bc7bd5559ef3d5555555566f3c781e7bc79ef555556efbb378f3de3deaaac7bd66f5555555678f3d555567bcf1e3def55555bd66f3c7ab37ab7aaab).1
private def s6 : State := .scan 13041 23232 31 5
private def z6 : Certificate := (decode 4096 0x2fc1e3d67aab1ef599ecf3c7879ef3de780f7aaaaaaaaaaaaf8fdd8f1ef1e7bc79ef5555556f07bdeab7aaaaaab3c78f7bd5556f55598f7acde780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb3cf0f3de7bcf01e78f7bd5555555555555a9fbb1e0f3de3cf1e1ef555555557efbb1e7bc79e7aaaaaaddf761e7bc79ef55555598f3de3cf55558f1eab33d9bd5555555599fab3eaac787b7acdef5598f66f3c7aab3c78f7bd55563deaab3dedeab379ef6f56f559e6555).1
private def s7 : State := .scan 13992993 26484480 41 3
private def z7 : Certificate := (decode 4096 0x3de7bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb3c781e78f0f3de7bcf0f55555555555647eecdef78f3c7879ef3def5555555555a1fbb1e7bc79e7aaaaac78f3deaaacde3cf59eaaaaaaaaaacde678f1ef3de3cf1e1e7aaaaaaaab03f7663cf78f3deaaaabf7dd98f3de3cf1eaaaaaab07bc7bd55599ef1e7bd55559ef1e7aaacde3d55555555678f1e6f55555).1
private def s8 : State := .power 11723859 22302720 43 1 2
private def z8 : Certificate := (decode 4096 0xf3c78f781e1e7bcf79e03cf1ef5555555555555727eecf1e78f0f3de7bcf07aaaaaaaaaaaba3f760f1e1e7bcf7aaaaaaab3d555555555667bde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f7663c7bde7bcf01e78f783de3c79ef55555555555555555c5fbb37878f0f3de7bcf01e79eaaaaaaaaaaaab13f766f1e1e7bcf79e03cf55555555555589fbb3de78f0f3de7bcf07aaaaaaaaaaad8fdd9879e3c3cf79ef3c3d55555555555663cf1e1e7bcf79eaaaaaaaaab078f0f3de7bd555555599e3c3cf79ef7aaaaaaaacf1e1e7bd5555663deaaaaaaaaaaab).1
private def s9 : State := .scan 11723859 22302720 41 3
private def z9 : Certificate := (decode 4096 0xf379ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557e5feecf31e03cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eecde3cf3de7bcf01e78f783def555555555555556e7eec7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd9bc7879ef3de780f3c7bd5555555555555c9fbb1e78f0f3de7bcf03d5555555555583c3cf79ef3c3d555555555980f3de7bd5555661e7bd5555555555555559be78f07879ef3de780f3c7bd5555555555556a7eecde3de3cf1e1e7bcf79eaaaaaaaaabc3f763c79e3c3cf79ef55555555566f1e78f0f3def555555558f3cf558f66f555555555663c7bc79ef1ef55563deb37bdbd55566f1ef5555555).1
private def s10 : State := .scan 433782783 847503360 43 2
private def z10 : Certificate := (decode 4096 0x7878f3c001e00f07879e3de3c00781ef00f0f3c0f01e0f79e1e3c79ef3c7879ef1e0f783c3cf01e0f03de3cf780780f3c7878f3c01e1e0f1e3c3c1e0780f3c78f78001ef07879e03cf0f03c781e78f003c1ef00f00079ef03c79e078f0f3c3c007bcf781e0007bc78f1e78f781e781ef07bc03de01e3c00f00f0f3de7bc0078781e3c1ef3c7bc783de0783de0f01e3cf1e1e3c780781ef3c078f3c3c1e1e3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaccc7ff7678f1e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f766f01e78f783de3c7bd55555555557b7eecc0f3c7bc1ef1e3cf1e3de0f79ef3d555555555555555555555cdfbb3de780f3c7bc1ef1e3cf1e3def555555555555555555757eecde0f3de7bcf01e79eaaaaaaaaab73f7663cf79ef3c079e3de0f7bd55555555555555767eecf7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd98f0f3de7bcf01e79eaaaaaaaaaaacc3cf79ef7aab379ef3d559ef7b3d55555555555555555).1
private def s11 : State := .scan 378189 696960 31 4
private def z11 : Certificate := (decode 4096 0x78f7aaba7dd9e3c78f7bd5555678f7aaaaaac78f3c7aaacde78f1ef1ef0f3de7bcf01e78f78f55555555555555e9fbb3c78f0f3de7bcf01ef555555555555f1fbb078f0f3de7bdeaaaaaaab3cf5555555555583d598f1ef3d55555555987e9f7678f1ef0f3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555555bdfbb3de0f79ef3c079e3de0f78f1e7bd5555555555555555585fbb3c7879e3de783d5555679edeaaaaaaaaaaaaaaaae9f7677f27dd8fd5583c7adeab1e7ab379e3c79e7bc79e3c3deaaaaaaab03f760f78f3deaaaacf79eaaaaaaaacf1e3d5555599f58f66f3de78f0f3de7bcf07aaaaaaaaaaad8fdd98f0f1e7bc7bd555559bc79ef1e7aaaaab1e7bdeab3deaaaaaaacf1e3def555598f3d55566f3d6678f0f1ef5566f555663d55bd555).1
private def s12 : State := .scan 405796797 768932736 41 3
private def z12 : Certificate := (decode 4096 0x7bc79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feecf0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb1e3cf1e1e7bcf79e03deaaaaaaaaaaabe3f76f3cf1e1e7bcf79e1eaaaaaaaaaaba3f763cf783deadeaaaaaaaaab379e3c7bdef1e78f0f3de7bd555555555a1fbb1e7bc3dbd5555555559ef79ef3c079e3de0f78f1e7bd5555555555555555717eec78f78f3c7879ef3def555555555787eedef1e78f0f3de7bdeaaaaaaaaab43f763de3cf1e1e7bcf7aaaaaaaaaae0fdd9ef1e78f0f3def555555555c1fbb1e3c7bd55987bd5663dedeaaaaaaaaacf1e079ef1e7bd55555bbeecde3cf78f3cf55555563c7bd66f55555563c3deb7bdbd6f55555).1
private def s13 : State := .power 339991911 647522304 43 1 2
private def z13 : Certificate := (decode 4096 0x3cf1e3de3cf0f0f3de7bcf01e78f7aaaaaaaaaaaaab93f760f1e1e7bcf79e0f555555555559e7aaaaaaaaaaacf7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaac37f761e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555555d2feec78f780f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555f5fbb3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf7663c1e1e7bcf79e03cf1ef5555555555555727eeccf1e1e7bcf79e03cf3d555555555555627eecf1e1e7bcf79e03cf5555555555557c7eec79e3c3cf79ef3c1eaaaaaaaaaab07879ef3def5555555980f3deaaacc1ecdeaaaaaaaaaaaaab).1
private def s14 : State := .scan 339991911 647522304 41 3
private def z14 : Certificate := (decode 4096 0x3de78f1e7bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb78f3c79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f760f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd9e3c3c79ef55bdeaaaaaaaaaaaaaaab37cf1e3cf3de7bcf01e78f783def555555555555556e7eede3cf0f3c7879ef3def55555555560f1e1e7bd5555567aaaaaaaaac78f1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f766f1e3c79e3c3cf79ef7aaaaaaaaaacde3cf1e1e7bcf7bd5555555558f3c7879eaaaaac7b31eaaaaaaaaaac7878f3c3d5bd5556f1e3c7bd559bc7bd567aaaab0f3cf6f555663d555555).1
private def s15 : State := .scan 12579700707 24605847552 59 2
private def z15 : Certificate := (decode 4096 0x1e7bc0f03cf79e3de0f7aaaaaaaaaaaaaab05fdd87bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f76f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaab69fdd98f0f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf766079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eecc7bcf79e03cf1ef07bc78f3cf55555555555555555a5fbb0f79ef3c079e3de0f78f1ef5555555555555555617eecc079ef3de780f3c7bc1ef5555555555555556607bcf79e03cf3d55555555598f3de780f7aaaaaaade7bcf01e7aaaaaaab1ef3c07bd5555559ef3c0f5555567bcf07aaab03d56f6f55555555555555).1
private def s16 : State := .scan 10967481 20235072 31 4
private def z16 : Certificate := (decode 4096 0x1e78f1e3def5555583c7bdeaaab1e3d55555563de3c7bc79ef003cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaaac6fdd9e3c3cf1ef3c079e3deaaaaaaaab3c780f3cf55555567aaaaaaaaaaaaaaaab67dd8f3c7aaacde78f1ef1e79e1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f760f1e1e7bcf79e03deaaaaaaaaaaaacf1e1e7aaaaaaaaaaaaaab0f598f1eaaaaaab0f1ead9f76679e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae15ff763cbf55574fbb1faab078f3d560f56f55599f59e3d678f0f3de7bcf01e79eaaaaaaaaaaaae4fdd8f1e3cf78f3deaaaaaddf76f1e7bc79ef5555558f3def555555559e3c7879ef7aaab7aaaac78f5555663d6f678f1ef1e7bd555bd5558f0f1e7bd5559bdedeaaab1e7aaab3cf5bd5555).1
private def s17 : State := .scan 318056949 586840320 31 4
private def z17 : Certificate := (decode 4096 0x1e3cf1e3de3cf783de3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555555555683fbb3de0f79e03cf1ef07bc78f3cf5555555555555555797eecf1e1e78f79e0f555559e3c3d556f555555555555555574fbb1e78f5559bcf1e3de3c3cf79ef3c079e3de0f7aaaaaaaaaaaaaaaccfdd9e3c7879ef3de780f7aaaaaaaaaaaaf8fdd83c7879ef3de787aaaaaaaaaab3cf5555555555583d598f1ef3d555555558f1e78f3d55566f3c78f79ef1e78f0f3deaaaaaaaae0fdd8f3de3cf7aaaab3de3deaaaaaaaaacf1e3d5555583c79eaaacf7aacde79bd5bd555).1
private def s18 : State := .scan 299943 535304 31 5
private def z18 : Certificate := (decode 4096 0x7acc1e3c79eaaadeab33de78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd9e3c7bc79ef1e7bd5555bd55555566f3c78f3c7879ef3def55555555591fbb31e79ef1e78f0f7aaaaaaaabf7dd9bc79ef1e7aaaac78f559bd55555559e3c7bdeaaccf555559ef3c78f783deadeaaaaaacf7aacde78f3d5599eab7aaab1e7bcf1e7aaab7acdef6f559e555).1
private def s19 : State := .scan 252252063 466249784 31 4
private def z19 : Certificate := (decode 4096 0x78f1e3de3cf78f3c781ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaab3c7bcf01e78f783def555555555555678f01e78f78f5555555559e07aaaaaaaaaaaaaaaaaaaf9f761e3deaae9f766f3c78f78f3de79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f763cf1e07bcf7bd5559e3deadeaaaaaaaaaaaaaaac3d663ccf55555563c79e7aab379e3c7bcf3c7879ef3de783d55555555555d1fbb1e7bcf55555555678f37aaaab078f1ef55556f59bc1eaccf55bd555).1
private def s20 : State := .scan 213859359 394014720 37 4
private def z20 : Certificate := (decode 4096 0x1e3cf1e1e3d5e1fbb783deadeaaaaaab31e3c7bc3dbd5555559ef0f3de7bcf01e78f78f55555555555555e9fbb1e3cf3de3cf7aaaaafdf76f1e7bc7bd5559eaaaaaab3c78f78f3deadeaaaaac7bd5555807ac8fdd8f0f1e7bd555bdeaaaab078f7bd5556f559bc1e7aab1e3d556f56f55).1
private def s21 : State := .scan 200061981 369388800 31 4
private def z21 : Certificate := (decode 4096 0x78f78f1ef1ef78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaab91fdd9ef1ef01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaafafdd9e3c3cf1ef3c079e7aaaaaaaacf1e03deaaaab3d5555555555555555b3eec79e3c7bc7aaaaaab379e3c7bc7bcf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd9ef3c3cf79ef3c079e3deaaaaaaaaaaaab53f760f1e1e7bcf79e0f555555555559e3c3cf5555555555555560f1ef1e7aaaaaacc78f78f3d6f55555555563c79e3c79ec3def0fdd9eaaaaaaacde78f1ef7bc79e3c3cf79ef555555555687eec79ef1e78f0f7aaaaaaaacf787b7aaaaaaaaab3c78f5555560f1e3c3cf7aaac3dbd5555559e3deaaacde0f3d5598f3d555bd555).1
private def s22 : State := .scan 6898689 12312960 29 5
private def z22 : Certificate := (decode 4096 0xf78f1e3de3cf78f3d55555555f3eecf1e3c7bc79ef1ef55555555560f1ef1e79fe3f761edeaaaaaaaac7878f3c3d59eaaaade7aaaaaaaab078f1e0f7af8fdd9ef6c7eec79ef1ef55555555560f1e3de3deaab83f763cf79eaaaaaaac780f3def5556f5bd555556781e3c3cf78f55556f55558f1eaaab7aaaacfd81e3c78f783de3deaaacf79eaaaaaaaadeab7aac7d58f00f78f3deaaaad5f763cf55567bd566f3dedeadeab1ef599555).1
private def s23 : State := .scan 4601425563 8495971440 31 4
private def z23 : Certificate := (decode 4096 0x1e3de3c7bc79ef1e79eaaaaaaaaab67dd9e3c78f787bdf9fbb3c787bd556a7eec1ef567aaaaaaaaaac1e3de0f1e1ef55557c7eecf0f3deaab07bd59eaaaaaaaab1e1e0f78f7aaab3c3deab3d5555bc1eb7aaaaaaaaab0787eafdd8f03cf1e1ef55555591fbb3de3cf1e1ef5555555a1fbb07bc79ef555567bc3dbd55555555583c7879ef1e7bd5555560f78f7aaab3def55555558f01ef55bd6f5555559e078f0f3deaab7aaaac7bd5567bd5555).1
private def s24 : State := .power 567 968 23 1 5
private def z24 : Certificate := (decode 4096 0x78f0ff60787879ef3deaaaabd3f763c1e7bc79ef55555fbeede0f78f7aaab1e3d56f555555560f0f1e7bc7bd55555bc1ef56f5555563deaaaacf03c3dbd555bd5bd55583c7bd5bd56f55559bfab1ebfb39fd5600f1e3deaaaba7dd9e3c78f78f3d55555560f1ef1e7aaaaaac787bd6f555555560f1e3c3ded0fdd8f7ae0fdd87b7aaaaaab078f0f7aadeaaab1e3d555559e078f7bd55563deaab7aaaac7f77ecfdbeab).1
private def s25 : State := .power 14360409 27258880 47 1 2
private def z25 : Certificate := (decode 4096 0xf1e1e3cf1e1e7bcf7bd555555555e1fbb783de3cf7aaaab3c3deab1ef55555555607879ef3de780f3c7bd5555555555555c9fbb30f1e78f0f3de7bdeaaaaaaaaaf0fddbc79e3c3cf79ef3d555555555787eede3cf78f3cf555558f1e7bd555bc79e7aaaac3deab1e7aab1ef6f5555555563c3de3cf1e1e7bcf7aaaaaaaaab43f76f78f3c7879ef3def5555555555a1fbb7bc79e3c3cf79ef7aaaaaaaaaad0fddbcf78f3c7879ef7aaaaaaaaae0fdd983de3cf7aaaab33de3cf3d555567bc79eaab30f7aac79eaac79ef5558f37b7aaaaaaaab).1
private def s26 : State := .power 333963 619520 43 2 3
private def z26 : Certificate := (decode 4096 0x79e3c3c79e3c3cf79ef7aaaaaaaaabc3f76f07bc79ef55556787bd561edeaaaaaaaac78787b7aab7aaaab3c781e78f0f3de7bdeaaaaaaaab23f76f07bc79e3c3deaaaaaaab3c3cf7aaac3dbd555555558f03cf1e1e7bcf7bd55555555647eecde3cf78f3cf555558f1e7bd5559bc79eaac79eb7aaaaaaaab1e1e1edeaade3cf5bd559ecdeaaaab).1
private def s27 : State := .scan 333963 619520 43 4
private def z27 : Certificate := (decode 4096 0xfcf8f03cf78f3deaaaaaddf766f1e7bc7bd5558f7acdef6f55555661ef5879ef7aaab33d5bc79ef3d555663d56f3d66f5555583c7aaac0f787b7aaaacc7bd5558f1ef37adedef55558f3d66f555).1
private def s28 : State := .scan 561391803 1067432960 47 3
private def z28 : Certificate := (decode 4096 0xf1e1e3c3cf79ef3c07bd5555555555589fbb787bc79e3c3cf79ef555555555687eec78f3c787bd55555561e78f0f7aaaaaab07bd59eaaaaaaaab1e0f1e1e7bcf79e03deaaaaaaaaaaabe3f76f3c7879ef3de781eaaaaaaaaaaad8fdd8f3c7879ef3de783d55555555555d1fbb31e7bc79e3c3cf7bd5555555558f1e78f0f7aaaaaaacc3cf7aaac79e7aaab1e7acf55555555581ef07bc79ef55556787bd567aaaaaacc3c1ef7aac7b7aaab0f3de3deaaaab31e7bcf5563d9bd55581ef56f5598f55555).1
private def s29 : State := .power 561391803 1067432960 43 1 2
private def z29 : Certificate := (decode 4096 0x3cf78f1ef07bcf781e079ef3c7bd555555555555555555a4feec78f3de7bcf01e78f783de3c7bd555555555555555585fbb7878f0f3de7bcf01ef55555555555627eecf0f3c7879ef3def55555555560f1e1e7bcf7aaaaaaab3d555555555679e3c7bc1ef3de0781e7bd555555555555555713fbb3c79e3c7bc1ef3de0781e7bcf1ef078f1ef555555555555555555555555555663fbb1e079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecc1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd8f3de7bcf01e78f783def555555555555555d9fbb079ef3de780f3c7bc1ef55555555555555599fbb31ef3c7879ef3de781eaaaaaaaaaaad8fdd83cf1e1e7bcf7bd55555555647eec79e3c3cf79ef3d55555555591fbb0f3c7879ef3def55555555563cf1e1e7bcf7bd5555555558f3c7879ef7aaaaaab3c7aaaaaaaaaaab).1
private def s30 : State := .scan 10352853 19224480 43 4
private def z30 : Certificate := (decode 4096 0xf59e3c7aaaacf1e3cf3c7879ef3de783d55555555555d1fbb783de3cf1e1e7bd5555555567879ef55587b7aaaaaaaab1e0f3c7879ef3de787aaaaaaaaaaae8fdd9bc79ef1e78f0f3d555555558f1e7bd5559bc79e7aaab1e7adeaaaaaaaac78783deadeaade3cf7bd567bd55583dbd566f555559e3c3deb7aaab1e1ef59bd555bd5).1
private def s31 : State := .power 10773 19360 31 2 4
private def z31 : Certificate := (decode 4096 0x79e079eaac7bd5563dbd55558f078f5561eb7aacc7bd59e3c78f3c7879ef3de787aaaaaaaaaaab23f76f07bc79e3c3deaaaaaaab3c3cf7aaac3dbd555555558f1ef07bd5bd55bd55559e3c3deb7aaab7aaaab1e7bcf07bcf781e079ef3c7bc1e3c7bd55555555555555555555acfeec78f79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf76f03c3cf79ef3c079e3deaaaaaaaaaaaaae4fdd9e3cf1e1e7bcf79e0f55555555555747eec1e3c3cf79ef5555555679eaaaaaaaaaab3c78f7878f3c7879ef3def555555555787eecf0f3c7879ef555555560f7ab7aaaaaaaab1e1e0f78f7aaab3cf6f5555bcf5555559beaab).1
private def s32 : State := .scan 13433931 25555200 59 3
private def z32 : Certificate := (decode 4096 0xf3de3cf7aaaaaac1ef1eaab3def5555879ef1e7bd5555563cf78f3cf55555563cf78f7aaab1ef59bdedeaaab0f3de3cf7aaaaaacc79ef1e7bd5555560f78f55599ef1e7aaaacf79eacde67adeaaab03def559eaac79ef3d558f66f55583def5599ef1eaab3def59bdeaaac7bd55).1
private def s33 : State := .power 13433931 25555200 47 1 2
private def z33 : Certificate := (decode 4096 0x78f1e3c7879ef3de780f7aaaaaaaaaaaaf8fdd878f3c7879ef3def555555555787eecf0f3c7879ef555555560f7ab7aaaaaaaab1e0f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd8f0f3de7bcf01e78f7aaaaaaaaaaaaab93f76f1ef1e78f0f3de7bcf5555555555e1fbb1e3cf1e1e7bcf7aaaaaaaaab30f3c7879ef555555563cf1e1e7bdeaaaaaaab1e79eab3deaaaaaaaaac78f1e1e7bcf79e03cf3d555555555555c9fbb31e3c3cf79ef3c07bd555555555557c7eecde78f0f3de7bcf03d55555555555b1fbb0f78f3c7879ef3deaaaaaaaaad0fdd9bde3cf1e1e7bcf7bd555555555687eecf78f3c7879ef555555559879e3c3deaaaaaacc79e3c3cf555555583deaccf3d5679eaaaaaaaaab).1
private def s34 : State := .power 312417 580800 43 2 3
private def z34 : Certificate := (decode 4096 0x79e3c79e3c3cf79ef3c07bd5555555555589fbb0f1e78f0f3de7bdeaaaaaaaaaf0fdd9e1e78f0f3deaaaaaaac1ef56f5555555563c079ef1e7bd5555560f78f7aaab3cf6f555581ef1eaab3def55567aaaaab3c78f781e78f0f3de7bcf0f55555555555647eecf0f3c7879ef3deaaaaaaaab078f0f7aaaaadeaaaaaaaacc780f3de3cf7aaaaaac1ef1ef555679edeaaab378f3de3deaaac7bd66f7b7aaab1eaaaaab).1
private def s35 : State := .scan 525172977 1000718400 47 3
private def z35 : Certificate := (decode 4096 0x1e3c1ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaab0bf76f0f1e1e7bcf79e03cf3d555555555555627eecf0f3c7879ef3de787aaaaaaaaaaaac1e3c3cf79ef555555567aaaaaaaaac7879ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaabf3f766f0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f763cf1e1e7bcf79e03deaaaaaaaaaaabe3f761e78f0f3de7bcf0f55555555555d1fbb378f3c7879ef3de7aaaaaaaaaac79e3c3cf7bd5555559e3d55555555558f079ef1e78f0f7aaaaaaaac0fdd83de3cf7aaaab3c3deab3d5555bcf3de3cf1e1e7aaaaaaaaafdf763cf78f3cf555558f1ef5566f1e7aab1eaaaab03de3deaaacf0f56f55563cf78f3d55563c7bd55987ab1ef559eaaab1e3d9bd5bd55555).1
private def s36 : State := .scan 22582438011 44031609600 47 2
private def z36 : Certificate := (decode 4096 0x1ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef0f55555555555555555555555555555555555555555555555555c6feec780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaf6fdd81e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb3c079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafddbcf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaaaeafdd8f3cf79ef3c079e3de0f7bd55555555555555b9fbb1e1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f7663c3cf79ef3c079e3deaaaaaaaaaaaab53f763c3cf79ef3c079e7aaaaaaaaaaaab93f763cf1e1e7bcf79e0f555555555559e03cf79ef55555983d99ef55555555555555).1
private def s37 : State := .scan 312417 580800 41 4
private def z37 : Certificate := (decode 4096 0x1ecde78f1e03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf760f79ef3c079e3de0f78f1e7bd5555555555555555585fbb3cf0f3de7bcf01e78f78f55555555555555e9fbb078f0f3de7bcf01ef555555555555678f0f3d55555555555555a7f587f5677e3f1e3eaaab078f3dbd55563c3c1ef56f556f1e7adeaadeaaac78f78f3de7aaaac79eb7aab33d98f56f55558f1e55555).1
private def s38 : State := .scan 9684927 18585600 67 3
private def z38 : Certificate := (decode 4096 0xf3cf1e1e7bcf79e0f55555555555b1fbb078f0f3de7bdeaaaaaaab3cf5555599e78f0f3de7bcf01ef555555555555f1fbb33cf1e1e7bcf79e0f55555555555b1fbb79e3c3cf79ef3c1eaaaaaaaaaab63f7679e3c3cf79ef3c0f555555555555d1fbb078f0f3de7bdeaaaaaaab33c7879ef3de7aaaaaaaab3c787bd559bd5555567879e3c3cf79ef3c3d5555555555563cf1e1e7bcf7bd5555555558f3c7879ef5555559e3d5555981e3c3cf7aaaaaacf5563cf1e1e7bd55555678f555583c7879ef55555599e3c3cf55555678f55558f3cf55bd555).1
private def s39 : State := .power 9684927 18585600 59 1 2
private def z39 : Certificate := (decode 4096 0x3c3de780f3c7bc1ef1e3deaaaaaaaaaaaaaacafdd9e3cf79ef3c079e3de0f7bd55555555555555b9fbb07879ef3de780f3c7bd5555555555556a7eecf1e1e7bdeaaaaaaaaaaacf1ef07bc78f3deaaaaaaaaac07f7663def3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf761ef3de780f3c7bc1ef555555555555585fbb33cf79ef3c079e3de3d555555555557e7eecf3de7bcf01e78f783def555555555555556e7eec79e1e7bcf79e03cf1ef5555555555555a9fbb3c079ef3de783d55555555981ef3def555663cf7aade7bd563deadedeaaaaaaaaaaade0f79e03cf1ef1eaaaaaaaaabcbf766f3de780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaaaad2fdd9ef3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f7661e7bcf79e03deaaaaaaaabb3f7663cf79ef3c079e3de0f7bd55555555555555767eec0f0f3de7bcf0f555555555c9fbb31e1e7bcf79e03cf1eaaaaaaaaaaaab93f7678f0f3de7bcf0f555555559879ef66f7b7aaaaaaaaaaab).1
private def s40 : State := .scan 455191569 892108800 67 2
private def z40 : Certificate := (decode 4096 0xf07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01ef55555555555555555555555555555555555556b3fbb3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae27f766f78f1e78f1ef07bcf781e079ef3c7bc1e3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaab51fdd8f378f783de3c79e3c7bc1ef3de0781e7bdeaaaaaaaaaaaaaaaaaaaaaaaab01fdd9e3cf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf7661e7bcf79e03cf1ef07bc78f55555555555555566f3de780f3c7bc1ef3d55555555555567bcf01e78f787aaaaaaaaab0079e3de3d55555556603cf5bd555555555555555).1
private def s41 : State := .scan 21394003743 41947699200 59 2
private def z41 : Certificate := (decode 4096 0x7bc783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f555555555555555555555555555555555555555555555555555555555555555555555555555927fbb78f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555555555555555a2feecf1ef5c4feecf3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f763de0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fdd9e00f3c7bc1ef55555555737eecc1ef3c079e7aaaaaaacafdd98f3de780f3cf555555556f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaac7bcf01ef55555567bcf01e78f783de3c7bd5555555555555559ef3c079e3de0f7bd5555555555607aacc079e7aacf555555555555555555).1
private def s42 : State := .scan 9684927 18585600 47 3
private def z42 : Certificate := (decode 4096 0x79e3de00f5578bfbb3c79e3c7bc1ef3de3d55555555557e3fbb0f07bc78f3c78f783de7bdeaaaaaaaaaaaaaaac87f7678f0f3c7bcf01e78f783de3c7bd5555555555555559e3c079e3de0f7bd555555555567803cf55bd55555555555555555558beecf07f558beec78f3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab38ff766f2fd555563c3f78f7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf761e7bcf79e03cf1ef55555555555b9fbb37bc3cf79ef3c079e3de3d55555555555557a7eec7bc7879ef3de780f7aaaaaaaaaaab13f76780f3de7bdeaaaaacc3c7b37aaaaaaaaaab31f55555).1
private def s43 : State := .scan 416451861 817766400 89 2
private def z43 : Certificate := (decode 4096 0x3c3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feecc3cf3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf766783cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf760f3c7bc1ef1e3cf1e3de0f79ef0f5555555555555555555555adfbb781e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb01e78f783de3c79e3c7bc1ef3def555555555555555555555637eecf79e03cf1ef07bc78f3c78f79eaaaaaaaaaaaaaaaaaab0079e3de0f78f1e79eaaaaaaaaaaaaaacc01e3de0f78f1eaaaaaaaab3c7bc1ef3d55555560f783def5555563de0f79eaaaaab1ef07bdeaaab03deaab33d5555555555555).1
private def s44 : State := .scan 416451861 817766400 61 2
private def z44 : Certificate := (decode 4096 0xf0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad21ff7663c1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc0f55555555555555555555555555555555555555555555555555555555555555761feecf783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555555555557dbfbb379e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555555576bfbb781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf55555555555555555555555555555555555555555555562bfbb1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf5555555555555555555555555555555555b4feecf1f5555555).1
private def s45 : State := .power 9684927 18585600 43 2 2
private def z45 : Certificate := (decode 4096 0x1e7bc79ef0f3de07bd55557f3fbb3c7878f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaab7bf761e78f783de3c79e3c7bc1ef3def5555555555555555555677eecf00f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb3c01e3de0f78f1e7bd555555555583de0f78f1ef5555555561e0f7bd5556f03dbd55555555555555555555555ebeecf78f3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd55555555555555555555555555555555555555555555555555555555555555555555555555b27fbb3def783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555555555555b6feec7bde7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555555555556f3fbb3c3fa3fbb30f1e78f7aaadefdd9bc79e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf767bc079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaac6fdd803deaaab301e78f783de3c79ef5555555555678f7bd555555555555555555557afbb).1
private def s46 : State := .scan 16280362287 32022988800 73 2
private def z46 : Certificate := (decode 4096 0x1e78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf78f55555555555555555555555555555555555555555555555555555555555555555555555555e27fbb1e1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae77f7678f0f1ef723fbb3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd9fe1fdd87bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd9ef1ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555703fbb0f3d5fdfbb301e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaacf1ef07bc78f3c78f7bd55555555555563de0f78f1e79eaaaaaaaade078f1e7bd55556f03d5bd555555555555555555555).1
private def s47 : State := .scan 300232737 576734400 59 3
private def z47 : Certificate := (decode 4096 0x78079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eecf1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd83cf79ef3c079e3de0f7bd55555555555555b9fbb3c7879e3def559ef7aaaaaaaaaaaaacde3c7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd9bc7879ef3de780f3cf555555555555727eec79e3c3cf79ef3c0f555555555556780f3de7bd5555661e7bd5555555560f1e1e7bcf79e03deaaaaaaaaaaabe3f760f1e1e7bcf7bd5555555679eaaab378f3c7879ef3def555555559e03deaacdeaaaac79e3d55bd55555).1
private def s48 : State := .scan 12910007691 25376313600 67 2
private def z48 : Certificate := (decode 4096 0x3de78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555745feecf7bde3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae83fdd8f781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd9e1e7ad27f7661e1ef07bc78f7aaaaaaab41fdd9bde3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb3de3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb01e78f783deaaaaaaab5bf76603cf1ef07bc78f3cf555555555559e3de0f7bd555555555555555555555).1
private def s49 : State := .scan 9307214847 17879347200 47 3
private def z49 : Certificate := (decode 4096 0x1ef1ef1ef79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaab0dfdd9e7bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaac67f761e3c79e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555556a3fbb3c7879e3de780f3c7bc1ef1e3cf3d5555555555555555678f01e78f783de3c79ef5555555555555559e00f1ef1eaaaadeaaaaaaaaaaaaaaaaaab97dd8f1ef1e03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaaac6fdd9e7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf76079ef3de780f3c7bc1ef55555555555555767eecf1e1e78f7bd567bdeaaaaaaaaaaaab783c3c3cf79ef3c079e7aaaaaaaaaaaab93f760f1e1e7bcf79e0f555555555559e7aaaaacf03c7879ef3deaaaaaaacf5560f5bd55555555).1
private def s50 : State := .power 312417 580800 31 2 3
private def z50 : Certificate := (decode 4096 0x3cf78f7b97dd8f7aaaaaac79ef7bc79e78f3def5556c1feec01e7bcf1ef078f1e3de3cf7bd5555555555555555572bfbb3c78787bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb3c7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f767879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf767803c7bc1ef1e3cf3d555555555560f783de3c79e7aaaaaaaaaac3c1ef1e3cf7aaaaaaaade07bd6f7aaaaaaaaaaaaaaaaaaaaaaab37ddafd55563cf3cf78f3c7879e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaab49fdd9e3c79e3c7bc1ef3de0781e7bd55555555555555555598feecf0078f783de3c79e3c7bc1ef3de07bd5555555555555555555559e3de0f781e79eaaadeaaaaaaaaaaaaaaaaaaaaaaafdf766f7bc3f559beecf78f787f77f7679e7bc0f03cf79e3deaaaaaaaaaaabf9fdd83cf1e3de0f79ef03c0f3de7bd555555555555555555f8feecf1e1e79e780f3c7bc1ef1e3cf1e3def555555555555555555757eecf1e03cf1ef07bc78f3cf55555555555555567803c7bc1ef555555bd55555555555555555572fbb31e3eaaaaaab).1
private def s51 : State := .scan 389583999 741952640 47 3
private def z51 : Certificate := (decode 4096 0x1e3c79e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfddbc783cf1e1e7bcf7bd55555555647eec3cf1e1e7bcf7bd55555555583c7879ef5555559e7aaaaaaaaaac781e7bcf79e03cf1ef07bd55555555555555d9fbb0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f767879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd9e1e7bcf79e03cf1ef7aaaaaaaaaaaaab53f763c78f3c7879ef3def55555555559879e3c3cf79ef5555555558f3c7879ef3def55555555563cf1e1e7aaaaab3c7aaaaaaaaaab1e3cf1e78f0f3de7bdeaaaaaaaaaf0fdd8f3c3cf7aaac3dbd55555566079ef1e7bd55557efbb1e3c7bd5587ab7aaaac79ef1e7bd55557efbb1e7bc79e7aaaaaab1e3c7bd55987ab1ef559eaaaac3cf3dbd5558f1e3d56f3d59ecf5bd5558f55555).1
private def s52 : State := .scan 9060093 16862560 43 4
private def z52 : Certificate := (decode 4096 0x1eb3c78f7879ef3de780f3c7bc1ef55555555555555599fbb1e7879e3c3cf79ef7aaaaaaaaab078f0f3deaaaaab3d5555555563c0f3de3cf1e1ef555555557efbb1e787bd567aaaab0f3c3d5bd555bd555567d678f0f1e7aaadeaaac780f3de3deaaaab1e7aaade3cf78f3d555558f3deaaacf67adeaaab03d598f5555).1
private def s53 : State := .scan 15230016333 29054190880 43 3
private def z53 : Certificate := (decode 4096 0x1e78f1e7bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb79e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eec78f3de7bcf01e78f783de3c7bd55555555555555557e7eec79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f760f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd9e03cf79ef3c3d5555555607bcf7aaac79ef55bdeaaaaaaaaaaaaaaacf1e3def3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf76f7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf763cf3cf1e1e7bcf79e0f55555555555b1fbb078f0f3de7bdeaaaaaaab3cf55555555558f07bc79e3c3cf79ef555555555687eec79e1ef5587b7aaaaab0f1e3deaac3deab1ef555558f1ef5bd5555555).1
private def s54 : State := .scan 280862883 539601920 61 3
private def z54 : Certificate := (decode 4096 0x79e3de7bcf01e78f783de3c79ef55555555555555555617eec079ef3de780f3c7bc1ef55555555555555599fbb3c7878f3def5563deacf7bd55555555555598f078f0f3de7bcf01ef555555555555f1fbb078f0f3de7bdeaaaaaaab3c079ef5556f55555bde78f0f3de7bcf03d55555555555b1fbb1e78f0f3de7bcf555555556780f3deaaacdeaaaab03c7879ef3def555555559e7aaab1e78f0f3de7bdeaaaaaaab3c07bd55879eaab7aaaab1e78f556f55555).1
private def s55 : State := .power 280862883 539601920 59 1 2
private def z55 : Certificate := (decode 4096 0x3c78780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd83cf79ef3c079e3de0f7bd55555555555555b9fbb3c079ef3de780f3cf55555555555607bcf79e0f55555563cf79e1eaaaab1ef7aacf7bd55555555555563de3c79e3c7bc1ef3de07bd555555555555555588feecc78f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf7663de780f3c7bc1ef1e3cf3d5555555555555555e5fbb79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf763c79ef3de780f3c7bc1ef55555555555555767eecf01e7bcf79e03cf3d55555555555981ef3de783d55555598f3def556f3de7aaac7bdeab3de7aab3def67aaaaaaaaaaaaab).1
private def s56 : State := .scan 13200555501 25900892160 73 2
private def z56 : Certificate := (decode 4096 0x1ef3de07aaaaaace7f76f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeec78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb3c1e3de0f78f1e79eaaaaaaaaaafefdd9800f3c7bc1ef1e3cf7aaaaaaaaaaaaab1bf7663cf01e78f783de3c7aaaaaaaaaaaaababf76f3c079e3de0f78f1e79eaaaaaaaaaaaaaaaeafdd9ef3c079e3de0f78f1eaaaaaaaaaaaaab2bf76f79e03cf1ef07bc78f3cf555555555555555595fbb3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaac01e78f783deaaaaaaaaacc01e7aacf1ef1eaaaacf1ef558f5555555555555555).1
private def s57 : State := .power 280862883 539601920 47 1 2
private def z57 : Certificate := (decode 4096 0x78f78f00f3de78f783deaaaaaaaaab95fdd9ef03c0f3de78f787aaaaaaaaaaaaae17f760f1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaae27f76781ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaae07f7600f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd8f01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf763c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9e3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf0078f783deaaaaab07bc1ef5555587b7bd555555555555555555555abeede3def1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6aff76f1e03d564bfbb37d555572fbb).1
private def s58 : State := .scan 12077103969 23742484480 97 2
private def z58 : Certificate := (decode 4096 0x3de3c79ef55555623fbb1ef1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555557c3fbb1e0f78f1e7bd555555590feedef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd8f783de3c79ef55555555683fbb1ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555703fbb0f1ef07bc78f555555557f7eecde79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb03cf1ef07bd5555555edfbb30078f7aaacf1ef07bc78f3cf5555555555587ac7bc1ef1e3cf3d55555555563de0f78f1e7bd55555556f07bc78f3deaaaaaaac1ef7adef55555555555555).1
private def s59 : State := .power 280862883 539601920 43 1 2
private def z59 : Certificate := (decode 4096 0xf78f3de03cf5573bfbb3c78787bc78f3c78f783de7bc0f03cf79ef555555555555555555555588feec1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaad87f76787bc1ef1e3cf1e3de0f79ef03c0f5555555555555555555555703fbb3c01e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3def55555555555558783de3c79e7aaaaaaaab781e3c79ef55555bc0f56f55555555555555555555555576fbb7bc79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd555555555555555555555555555555555555555555555555555555555555555555557b1feede7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555555555555555555a87fbb1e1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd9e1f29fddbc78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad27f761f55555555566fbb).1
private def s60 : State := .scan 280862883 539601920 41 3
private def z60 : Certificate := (decode 4096 0x79e7bc79e0f1ef07bd55555a6feec1ef3de0781e7bcf1ef7aaaaaaaaaaaaade7f761ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaafa7f763c7bc1ef3de0781e7bcf1ef55555555555555555653fbb3cf1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaec7f7678078f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaab01fdd83de0f78f1e78f1ef07bcf781ef5555555555555555555561e0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaac0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaab03c78f3c78f783def555555555556f03cf1e3def55555563cf3d55555555555555555555555555fbeecc7f5f8f1ef1e787bc1ef1e3cf1e3de0f79ef03c0f5555555555555555555555703fbb0079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecf1e07bcf79e03cf1ef07bd55555555555559e3de780f3c7bd55555555678f01e79eaaaaaacf07aaaaaaaaaaaaaaaaab30fdf55555).1
private def s61 : State := .scan 8706749373 16744522080 43 3
private def z61 : Certificate := (decode 4096 0xf1e7bc3cf7bd5721feecf1e1e0f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555556e3fbb0f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaabd1fdd9e0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb3c01e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaab0f07bc78f3c78f7bd55555555555bc0f1e3cf3d55555bc0f3deaab07bd5bd5555555555555555555555555bbeecf1ef1e78f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaabb5fdd8783de7bc0f03cf79e3de0f1e3c7bc79ef5555555555555555555555555733fbb3c7879e079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eecf1e03cf1ef07bc78f3c78f7bd5555555555555555559e00f1ef07bc78f7aaaaaaaaab3c7bdeaaaaaaaaaaaaaaaaaaaaad5f763c7bc79e01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf761e7bcf01e78f783de3c79ef5555555555555555697eecf1e1e78f79e0f555559e3c3d556f5555555555555bc79e078f0f3de7bcf07aaaaaaaaaaacf3d55583cf55bd555555555).1
private def s62 : State := .scan 8145023607 15649075200 47 3
private def z62 : Certificate := (decode 4096 0x7b78f78f1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaab2dfdd9e07bcf781e079ef3c7bc1e3c78f78f3de3d55555555555555555555555555acfeec1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd9e3c3cf3de780f3c7bc1ef1e3cf3d555555555555555657eecf1e03cf1ef07bc78f3deaaaaaaaaaaaaaab3c01e3de3d5555bd55555555555555555572fbb1e3de3c0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9e79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf76079ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaecfdd9e3c3cf1ef7aacf7bd5555555555556f0787879ef3de780f3c7bd5555555555555c9fbb078f0f3de7bcf07aaaaaaaaaaacf1e1e7aaaaaaaab3c0f1e1e7bcf7aaaaaaab3cf55560f5bd55555555).1
private def s63 : State := .scan 262742697 489033600 31 4
private def z63 : Certificate := (decode 4096 0xf3cf678f1eaaaaaab1e7bdef1e79e0f07aaaaacc3fdd81e7bcf1ef078f1e3de3cf78f5555555555555555566bfbb3c7878f783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd87bc1ef1e3cf1e3de0f79ef03c0f3de7bd5555555555555555555555555c0feecf1e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecf0078f783de3c79e7aaaaaaaaaaac1ef07bc78f3cf55555555558783de3c79ef55555555bc0f7adef5555555555555555555555566fbb3eaaab1e0f1eaac1eac7bd55598f7ab07ab1e3de7879ef3de780f3c7bd5555555555556a7eec79e78f0f3de7bcf07aaaaaaaaaaaba3f767879e3c3cf79ef55555555583c787bd55556f5555555563c7bc79ef1e7bd5555560f78f7aaab3c3d5bd555607bc7bd5559e7b7aaab3d555559e3c783dbd56f55558f3d555555).1
private def s64 : State := .power 10773 19360 29 1 4
private def z64 : Certificate := (decode 4096 0x7879e7bdeb37dd8f1ef55cbeec78f55555558f3c0f1ef7aaaac787bd6f555560f1eaab1e7aaaaaaaf3fd879ef1f57dd8f1eaaaaaab1e7a7faaac7a3fd558f3c3fd9efeaaad7f1e7bc79e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc1ff767cfeaabb7dd98fe3c0f783de7bc1e03d5555555555555b8bfeede3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae89ff777ead5f763f555583de7aab3333eaab).1
private def s65 : State := .power 247779 464640 59 1 3
private def z65 : Certificate := (decode 4096 0x7bc79ef55556787bd563deaaaab079edeab7aab03de3cf7aaaab3c3deab1ef555558f3de3cf3d555563c7bd55987bd563cf5563dedeaaaab1e3c7aaccf67adeab1ef59bd55581ef1e7bd55559e1ef558f7aaaaacc1ef1e7bd555599ef1e79eaaaab3de3cf555987bd5663cf5563deaaaab079edeab33de7ab33d99eb7aacf7b37aaab).1
private def s66 : State := .scan 11645613 22302720 61 3
private def z66 : Certificate := (decode 4096 0x3c7879ef3de780f3cf555555555555589fbb3c79e3c3cf79ef3c3d5555555555747eec1e3c3cf79ef555555567aaaaab30f1e1e7bcf79e03cf3d555555555555627eeccf1e1e7bcf79e03cf5555555555557c7eecf3cf1e1e7bcf79e0f55555555555747eecc3cf1e1e7bcf79e1eaaaaaaaaaaab31e78f0f3de7bcf555555555583c7879ef3deaaaaaaaccf1e1e7bcf7bd5555555678f555555583c3cf1e1e7bd555555583deadeaaaccf78f3c7879ef3deaaaaaaaaacc3cf1e1e7bd555555598f3c7879ef7aaaaaaaac1ef56679eab3cf555559ef1e79eaaac79e7aacf7aaab307b7aacc3d99eb3deaab1ef55555).1
private def s67 : State := .scan 547343811 1048692480 59 3
private def z67 : Certificate := (decode 4096 0x780f3de7bcf01e78f783deaaaaaaaaaaaaaab33f7679e3c3cf79ef3c07bd5555555555589fbb078f0f3de7bcf0f5555555555679eaaaaaab78f7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd83c3cf79ef3c079e7aaaaaaaaaaaab93f766f3c7879ef3de780f7aaaaaaaaaaaaf8fdd8f3c7879ef3def555555559e03cf7aaab37aaaaaaaade3c78f3c7879ef3def55555555559879e3c3cf79ef5555555558f3c7879ef3def55555555563cf1e1e7aaaaab3deaaaac0f3c787bd55555583deadeaacc0f7ab7aac79e7aacf7aaac7bd55555).1
private def s68 : State := .scan 247779 464640 47 4
private def z68 : Certificate := (decode 4096 0xf1e03c3cf79ef3c079e7aaaaaaaaaaaab93f7678f3c7879ef3de787aaaaaaaaaaae8fdd83c7879ef3deaaaaaaacf5555560f0f3c7879ef3deaaaaaaaab078f0f7aaaaadeaaacf03deadeab7aaaaaaac797eaab1e3def79ef3c079e3de0f78f1e7bd5555555555555555717eec79e1e7bcf79e03cf1ef5555555555555a9fbb1e3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd9bde78f0f3de7bcf07aaaaaaaaaaad8fdd8f3c7879ef3def555555559e03cf7aaab37aaaaaaaaccfd5558f1f03def55bd563c7bd66f7b7aacf37aaac1ef7aaccf7bd66f7b7b7aacf7b37aaac7bd955555).1
private def s69 : State := .scan 10654497 20444160 67 3
private def z69 : Certificate := (decode 4096 0x79e78f0f3de7bcf07aaaaaaaaaaad8fdd83c7879ef3def555555559e7aaaaaccf3c7879ef3de780f7aaaaaaaaaaaaf8fdd99e78f0f3de7bcf0f55555555556c7eede78f0f3de7bcf07aaaaaaaaaaad8fdd9e78f0f3de7bcf03d55555555555747eec1e3c3cf79ef55555556678f0f3de7bdeaaaaaaab3c787bd559bd5555567879e3c3cf79ef7aaaaaaaaab1e78f0f3de7bdeaaaaaaaaac79e3c3cf7aaaaaacf1eaaaacc0f1e1ef555559eaac79e3c3deaaaab3c7aaaac1e3c3deaaaab33c7879eaaaaacf1eaaab1e7bd5bd555).1
private def s70 : State := .power 10654497 20444160 61 1 2
private def z70 : Certificate := (decode 4096 0xf79ef3c079e3de0f7aaaaaaaaaaaaac2fdd9e7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd83c7879ef3de780f7aaaaaaaaaaaab3c7879eaaaaaaaaab1e7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaaac2fdd83cf79ef3c079e3deaaaaaaaaaaaecfdd9bde1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f763cf1e1e7bcf79e03deaaaaaaaaaaaacf01e7bcf7bd555559878f66f555555555560f79ef3c079e3deaaaaaaaaab0bf766f3de7bcf01e78f783de3c7bd55555555555555557e7eecf0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f7667879ef3de783d55555555e9fbb7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd9e1e7bcf79e03cf1ef7aaaaaaaaaaaaab53f760f1e1e7bcf7bd55555556678f0f3de7bcf03d555555555559e3c3cf79ef7aaaaab30f3deaccf7aaaaaaaaaab).1
private def s71 : State := .power 10654497 20444160 59 2 2
private def z71 : Certificate := (decode 4096 0xf3c7bc1ef1e3deaaaaaaaaabbbf760f79e03cf1ef07bdeaaaaaaaaaaabcbf767879ef3de780f3c7bc1ef55555555555555767eec0f0f3de7bcf01e78f7aaaaaaaaaaaaab93f7678f0f3def5555555555563c7bc1ef1e3d55555555fdfbb3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd8f3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb0f79ef3c079e3deaaaaaaaaab0bf7663cf79ef3c079e3deaaaaaaaaaab73f763cf79ef3c079e3de0f7bd55555555555555767eec78f0f3de7bcf01e78f7aaaaaaaaaaaaab93f76780f3de7bcf0f55555555981ef3deaab31ede7bd56f7b7aaaaaaaaaaab).1
private def s72 : State := .scan 500761359 981319680 67 2
private def z72 : Certificate := (decode 4096 0x1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd9e79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb37bde3c79e3c7bc1ef3de0781e7bcf1ef078f555555555555555555555555555c8feec79e3de0f78f1e78f1ef07bcf781e07bd555555555555555555555557f7eecf1e780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb30f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaab379ef3c079e3de0f79eaaaaaaaaaaaab3de780f3c7bc3d555555555803cf1ef5555556603cf5bd555555555555555).1
private def s73 : State := .scan 23535783873 46142469120 59 2
private def z73 : Certificate := (decode 4096 0xf03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd5555555555555555555555555555555555555555555555555555555555555555555555fc7fbb78f3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac17f7679e7bd584feec79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feec7bde0f78f1e78f1ef07bcf781e079ef3c7bd5555555555555555555555555783fbb3c01e78f7aaaaab9bf76607bcf01ef555555e5fbb31e7bcf07aaaaab79ef3c079e3de0f78f1e7bd555555555555555563de783d555567bcf01e78f783de3c7bd5555555555555559ef3c079e3de0f7aaaaaaaaaab3c079e7aacf555555555555555555).1
private def s74 : State := .scan 10654497 20444160 47 3
private def z74 : Certificate := (decode 4096 0x1e78f787bc7aae17f767879e3c7bc1ef3deaaaaaaaaab71fdd87bc1ef1e3cf1e3def55555555555783fbb3c7879e3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaacf1e03cf1ef07bd55555555559e00f3d56f555555555555555555562fbb3c9fd562fbb1e3cf3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa3fdd9bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1dfdd83faaaaac797e3cf1ef07bdeaaaaaabbbf7661e78f783de3c79e3c7bc1ef3de1eaaaaaaaaaaaaaaaaaaaaaf6fdd83de780f3c7bd55555555e5fbb379ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf767bcf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd9879ef3de783d5555555d9fbb30f3de7bcf01e78f783def555555555555555667eec0f0f3de7bdeaaaaaae4fdd9bc7879ef3de780f3c7aaaaaaaaaaaaab13f7678f0f3de7bcf0f555555559879ef66f7b7aaaaaaaaaaab3f1f55555).1
private def s75 : State := .scan 458143371 879563520 61 3
private def z75 : Certificate := (decode 4096 0x1e3de7bcf01e78f783de3c79ef5555555555555555697eec79ef3de780f3c7bc1ef7aaaaaaaaaaaaaafcfdd9bc3cf79ef3c079e3de0f7aaaaaaaaaaaaaaaccfdd8f78f0f3de7bcf01e79eaaaaaaaaaaaab13f76780f3de7bcf0f555555559878f66f7b7aaaaaaaaaaac783c3cf79ef3c079e7aaaaaaaaaaaab93f766f3c7879ef3de780f7aaaaaaaaaaaaf8fdd8f3c7879ef3def555555559e03cf7aaab37aaaaaac1e78f0f3de7bcf0f55555555555d1fbb078f0f3de7bd55555559eaab378f3c7879ef7aaaaaab3c7aaaac79ef56f55555).1
private def s76 : State := .scan 19700164953 37821696000 47 3
private def z76 : Certificate := (decode 4096 0x1e78f78781ef55568bfbb3c79e3c7bc1ef3de07aaaaaaaaaaaabf1fdd8783de3c79e3c7bc1ef3de3d555555555555555590feecf1e1e78f79e03cf1ef07bc78f7aaaaaaaaaaaaaaab3c780f3c7bc1ef7aaaaaaaaaaacf0079eab7aaaaaaaaaaaaaaaaaaab17dd8f03c7bc1ef1e3cf1e3de0f79ef03d55555555555555555555fdfbb0f3c079e3de0f78f1e79eaaaaaaaaaaaaaaaeafdd9e3cf79ef3c079e3de0f7bd55555555555555b9fbb07879ef3de780f3c7bd5555555555556a7eecf1e1e78f7ab7aaaaaaaaaaab079ef3c079e3de0f78f1e7bd5555555555555555a5fbb3c1e7bcf79e03cf1ef07bd55555555555555667eec3c7879ef3de780f3cf555555555555589fbb3c7878f6f7aaaaaaaaaaac1e3c7879ef3de780f7aaaaaaaaaaaaf8fdd83c7879ef3def555555559e7aaaaacf03c7879ef5555559eaac3dbd55555555).1
private def s77 : State := .scan 416516499 800574720 67 3
private def z77 : Certificate := (decode 4096 0x3c1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f7660f3de7bcf01e78f783deaaaaaaaaaaaaaab33f76f0f3de7bcf01e78f78f55555555555555e9fbb1e78f0f3de7bcf01ef5555555555556780f3de7bdeaaaaacc0f7ab31ededeaaaaaaaab03c3cf79ef3c079e7aaaaaaaaaaaab93f760f1e1e7bcf79e0f555555555559e7aaaacc0f1e1e7bcf79e1eaaaaaaaaaacf3d5558f3c7879ef3def555555559e03cf7aaab37aaaab1e78f5567bd5555).1
private def s78 : State := .power 416516499 800574720 59 1 2
private def z78 : Certificate := (decode 4096 0x3c79e3c7bdeaaaaaaec7f760f1ef07bc78f3cf55555555557f7eecf1e03cf1ef07bc78f3cf555555555555555b5fbb07bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaaac2fdd9e3c3c79ef3c1eaaaaac7bcf07aaaaacf3dbd5555555555556f78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555555a8feec78f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefdd803cf1ef07bc78f3deaaaaaaaaaaaaac6fdd9bdef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf763de7bcf79e03cf1ef07bc78f55555555555555557e7eecf01e7bcf79e03cf1ef555555555555661e3cf79e0f5555566f3de787aaaab3def67aaaaaaaaaaaaab).1
private def s79 : State := .scan 19576275453 38427586560 61 2
private def z79 : Certificate := (decode 4096 0x1e1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555765feec78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00ff767bdef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae17f763cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae27f76783de0f7aaaad07f7661e00f3c7bd55555637eecde780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb3de780f3c7bc1ef1e3cf3d55555555555555580f556603cf1ef07bd555556f55555555555555555).1
private def s80 : State := .scan 416516499 800574720 47 3
private def z80 : Certificate := (decode 4096 0x3c7bc79ef07bc1ef3de3d5555557d3fbb3c78780f3c7bc1ef1e3cf1e3def5555555555555555adfbb01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaae6fdd9e3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf0078f783de3c7aaaaaaaaac1ef07bdeaaaaac7bdeaaaaaaaaaaaaaaaaaaaaad5f763efd5abeec787e00f3c7bc1ef1e3cf3d5555555555556b7eecf1ef3c079e3de0f78f1e7bd555555555555555797eec1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd9e3c3cf1ef7aacf7bd5555555555558f01e78f783de3c79e3c7bc1ef3def555555555555555555555637eec79e03cf1ef07bc78f3deaaaaaaaaaaaaaababf76679ef3c079e3de0f78f1eaaaaaaaaaaaaaab4bf76f79ef3c079e3de0f78f1e7bd5555555555555555717eec78f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd9e03cf79ef3c07bd5555555556607bcf79e1eaaaaab31e7bdeaade7bdeaac7bdeab3def559ef7aaaaaaaaaaaab1f55555).1
private def s81 : State := .scan 17910209457 35225287680 73 2
private def z81 : Certificate := (decode 4096 0xf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade3fdd8f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555555555557dbfbb3c7879e3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f76f07bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaae87f767bde3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb1ef6f7eecc079e3de0f78f1e78f1ef7aaaaaaaaaaaaaacf1ef07bc78f3c78f7bd55555555555563de078f1e7bd55556f03d5bd555555555555555555555).1
private def s82 : State := .scan 247779 464640 41 4
private def z82 : Certificate := (decode 4096 0xf78f3de3cf1e1e7878f3c78f783de7bdeaaaaaaaaaaabd1fdd9e07bc78f3c78f783de7bd55555555555555d0feecf0078f783de3c79e7aaaaaaaaaaacf1ef07bc0f3deaab7aaaaaaaaaaaaaaaaaaaaaaaaddf76f1e3de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c03feecf5fd5576fbb4feacde1fd67bc7bc79e78f783de7bc7aaaaaaaaea7f760f78f1e78f1ef07bcf7bd555555555555588feecf1e1e78f79e03cf1ef07bc78f3cf555555555555555559e3c079e3de0f78f1ef555555555555559e00f1ef555bd55555555555555555572fbb31e03de0f78f1e79eaaaaaaaaae07f760f01e78f783de3c79e7aaaaaaaaaaaaaaadafdd9e3de7bcf01e78f783de3c7bd555555555555555585fbb0f0f3de7bcf01e78f78f55555555555555e9fbb3c7879e3deadeaaaaaaaaaaacefd55558fd67d5).1
private def s83 : State := .scan 7681149 14868480 79 3
private def z83 : Certificate := (decode 4096 0x78f0f1edef5555556678f01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaac6fdd987bcf79e03cf1ef07bc78f3cf55555555555555555a5fbb33de7bcf01e78f783de3c7bd5555555555555556f3de780f3c7bc1ef1e3cf55555555555555556f3de780f3c7bc1ef1e3d5555555555555567bcf01e78f783de3c7bd5555555555555559ef3c079e3de0f7bd5555555555600f3c7bc7aaaaaaaacc03d9eb3deaaaaaaaaaaaaacf1e1e7bcf79e03cf1ef5555555556f3de780f3c7bd55555555678f01ef555559eaaaaab30f3de7bcf07aaaaacf1e1eaab7aaab307bcf0f5555679edeaade7bcf07aaaaacf79eb3deaaac79edeab3de7acf5567bd5555555).1
private def s84 : State := .scan 560723877 1100267520 79 2
private def z84 : Certificate := (decode 4096 0xf3c79e3c7bc1ef3de0781e7bcf1ef078f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f7678f3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eecc3c079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaac6fdd99e780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb79e03cf1ef07bc78f3c78f79eaaaaaaaaaaaaaaaaaababf76f7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafddbde780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaaacafdd9ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaac01e78f783de3c7bd5555555555556600f1ef1eaaaacf1ef0f5555583deab1ef7aab1ef555555555555555).1
private def s85 : State := .scan 7681149 14868480 71 3
private def z85 : Certificate := (decode 4096 0x3de1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555555d2feec78f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd9e3c3cf03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf76f780f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555f5fbb3de780f3c7bc1ef1e3cf3d5555555555555559e00f1ef07bdeaaaaaac1ef07bd555563def55555555555555555661e78f0f1f6bf767bdd5fbb3def55555555563c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feecf1e1e7bde780f3c7bc1ef1e3cf1e3def555555555555555555757eecf79e03cf1ef07bc78f3cf55555555555555567803c7bc1ef555555bd555555555555561fab1f55).1
private def s86 : State := .scan 514636983 1011056640 97 2
private def z86 : Certificate := (decode 4096 0xf1ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555703fbb33de78f783de3c79e3c7bc1ef3de07bd555555555555555555555bdfbb3cf1ef07bc78f3c78f783de7bc0f3d5555555555555555555555ddfbb78f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefdd8f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefdd9ef01e78f783de3c79e3c7bc1ef3def555555555555555555555637eec01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaacc01e3de0f78f1e7bd55555555559e3de0f78f1e79eaaaaaaaaaab07bc1ef1e3deaaaaaaaac7bc1ef1e3cf5555555558f03def555660f5555555555555).1
private def s87 : State := .scan 7681149 14868480 61 3
private def z87 : Certificate := (decode 4096 0x3c7bc79e1eaaaadb9ff767bc79e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc2ff763def0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd0ff7678f0f3de78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f767bc3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feecf0078f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaacf1ef07bc0f3deaab07bd5bd5555555555555555555555555660f78f3c7878ffdfbb1ef5ddfbb3c3d6b7eecf07aaaaaaaaaaaaaaccf1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf83fdd9bc78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad77f763de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555596feec79ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb9fdd9e3c78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaabd1fdd983f555555567d55).1
private def s88 : State := .scan 453187791 892108800 89 2
private def z88 : Certificate := (decode 4096 0xf1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555555559afeecc3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f555555555555555555555555555555555793fbb379e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd9ef7bc78f3c78f783de7bc0f03cf79e3de0f1eaaaaaaaaaaaaaaaaaaaaaaaaaab91fdd81ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaaad87f76603cf1ef07bc78f3c78f783de7bc0f3d55555555555555555555560f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaacc7bc1ef1e3cf1eaaab1e78f5563d98f555555555555555555555).1
private def s89 : State := .scan 453187791 892108800 67 2
private def z89 : Certificate := (decode 4096 0x3de03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabdb7fdd9e3de3c79ef03c1ef3c78f781e78f0f078783cf555555555555555555555555555555558a3feecdef1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555675feec79e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def5555555555555555555555555555555555555555555555555555555555555555555f47fbb3c7d55555).1
private def s90 : State := .scan 26738079669 52649287680 73 2
private def z90 : Certificate := (decode 4096 0x3cf03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacfbfdd8f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555555555555555555555555555555d27fbb3c7879e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79ef555555555555555555555555555555555555b4feede3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f767bcf1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f767803c7bc1ef1e3cf1e3de0f79ef03c0f55555555555555555555555583de0f78f1e78f1ef07bcf781ef5555555555555555555563de078f1e78f1ef07bdeaaaaaaaaaaade079e3c7bdeaaaaaac1e7aacf3d555555555555555555555555).1
private def s91 : State := .scan 361014003 713687040 131 2
private def z91 : Certificate := (decode 4096 0x3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfdd98f783de3def3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555556f3fbb1e0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555633fbb303de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31ef07bcf781e079ef3c7bc1e3c78f78f3d55555555555555555555567bc0f03cf79e3de0f1e3cf5555555555555555581e079ef3c7bc1e3d5555555555581e3cf1ef7aaaacde78f555555555555555555555555555).1
private def s92 : State := .scan 361014003 713687040 89 2
private def z92 : Certificate := (decode 4096 0xf0f3def1e3deaaab547fdd9bc0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7eff767bc3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555897fbb1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb3fdd980f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc0ff767d5555555555).1
private def s93 : State := .scan 16967658141 33558159360 149 2
private def z93 : Certificate := (decode 4096 0xf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f555555555555555555555555555555555555555555555555bafeede0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555555b2feec3c0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f76780f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd55555555555555555555555555555555555555ecfeec7bc0f3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaab1ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de3d555555555555555555555580079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaac0f3de78783deaaac0f7aaacf555555555555555555555555).1
private def s94 : State := .scan 7681149 14868480 47 3
private def z94 : Certificate := (decode 4096 0x1e1e7bcf79e03cf1ef07bd55555555555555667eede1e79e7879e03c1ef555555555558f3feedef03cf1e1e0f0f07878f1e7878f3c3cf01e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab927fdd9ef3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabceff76780f0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef5555555555555555555555555555555555555555555555555555555555555555555751feecf7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf43fdd8f784feaaaaaaaaaaaaaabd3f761fda9fbb1e0f3de3cf1e1e7bcf79e00f3d56f5555555555555555fbeecf3efd57efbb0fd6efbb7d555).1
private def s95 : State := .scan 330289407 654213120 223 2
private def z95 : Certificate := (decode 4096 0x1ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaccf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaac0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaac1e3c78f78f3de0f01e7bcf0f55555555555555555555583c0f1ef1e7bc1e03deaaaaaaaaaaaab31e3de3cf783c1eaaaaaaaaab0f1e7bc1e0f55555555661e7bc1e0f555555558f3de1eaaaab1e7bc7aaac78f55bc7aac3d58f563d5555555555555555).1
private def s96 : State := .scan 330289407 654213120 173 2
private def z96 : Certificate := (decode 4096 0x1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def555555555555555555555555555555555555555555557fbfbb3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7dfdd8f3c1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabedfdd983cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555555555555555555fafeede79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f76781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55fdd83cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f760781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555607d555555555555).1
private def s97 : State := .scan 330289407 654213120 139 2
private def z97 : Certificate := (decode 4096 0x3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaad4bfdd983cf07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781ef555555555555555555555555555555555555555555555555555555555555555555555555556c9feede0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd555555555555555555555555555555555555555f47fbb0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef5555555555555555555555555555555555555555555555555555555555555555555751feec7bde0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d55555555555555555555555555555555555555555555555555555555555557a1feec1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f555555555555555555555555555555555555555557c1feecc7d55555555).1
private def s98 : State := .scan 330289407 654213120 109 2
private def z98 : Certificate := (decode 4096 0x3c3c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1e78003c01e0f0f3c7bc7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c1ef07879e03c1e07bc79ef00f01e78f0f1e7803c3c1e3c78783c0f01e78f1ef003d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e8dffbb3c078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc1ff760f3c783d555556ddfeec3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafdbfdd8f7d5555555).1
private def s99 : State := .scan 14202444501 28146032640 163 2
private def z99 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf78f55555555555555555555555555555555555555555555555555555555555555555555555555e27fbb3c78f783cf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d55555555555555555555555555555555555555555555555555555567bfbb3cf078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabedfdd80f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d555555555555555555555555555555555555555555555561bfbb03cf79e3c0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3c3cf783c079ef3c07aaaaaaaaaaaaaaac1ef0780f3de787aaaaaaaaaaaacf03c079ef3cf55555555560f03d55555555555555555555555555555555555).1
private def s100 : State := .scan 12912011469 25618391040 257 2
private def z100 : Certificate := (decode 4096 0x1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f1e780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaab1e03c783de78f0f1e3deaaaaaaaaaaaaaaaab0078f07bcf1e1e3d5555555555555600783de78f0f7aaaaaaaaab00f79e3deaaaaab03cf7aade3dbd555555555555555555555555).1
private def s101 : State := .scan 12912011469 25618391040 193 2
private def z101 : Certificate := (decode 4096 0x1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f5555555555555555555555555555555555555555555555555555555555555555555555555555555619feecf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad93fdd80f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555555555555555555555558c7fbb03cf79e1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555555555555555555a07fbb0f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00ff760f1f5555555555555555).1
private def s102 : State := .scan 7681149 14868480 41 3
private def z102 : Certificate := (decode 4096 0x1e79e3de0f781e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd1ff763cf0f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1ef5555555555555555555555555555555555555555555555555555555555555555555555fd7fbb1ef0078f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d5555555555555555555555555555555555555555555555555555555555555555555555555555555799feec7f55555555555555555ddfbb37bcf01e78f783de3c79eaaaaaaaaaaaaaaeafddbcf01e1e783d555567cffbb3c7bc1ef07878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d555555555555555555555555555555555555555555555555555555555555555555555555555555719feecbf5555555555555757eede79fab4bf767d5).1
private def s103 : State := .scan 238115619 461387520 73 3
private def z103 : Certificate := (decode 4096 0x1e3c1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f76787bc78f555723fbb30f079e3de3d555559dfbb3783cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf767bde03cf1ef07bc78f3c78f7bd55555555555555555f5fbb007bd5556603cf1ef07bc78f7aaaaaaaaab3c7bdeaaaaaaaaaaaaaaaab1e783c7bc1ef7aaaaaafefdd9878f3c079e3deaaaaaaaeafdd9bdef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf767bcf01e78f783de3c79ef55555555555555580f556603cf1ef1eaaaadeaaaaaaaaaaaacf01e78f79e03cf1ef5555555559e3c079e7aaaaaab3c03dbd555555555661e0f79e0f555559e3c1eaaacf5559bcf79e0f55567bd5567bcf5bd555555555).1
private def s104 : State := .scan 238115619 461387520 67 3
private def z104 : Certificate := (decode 4096 0x3cf79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f0f555555555555555555555555555555555555555555555555555555555555555555555cc7fbb1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555596feecf1e1e0f7abe1fdd9bde0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fdd9ef78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaab01fdd8f3cf55bdfbb301e78f783de3c79e3c7bdeaaaaaaaaaaaaab3c7bc1ef3d55555555555555555555563c79e3c3cf1e3de0f78f1e7bd5555555557f7eecf079e3de0f78f1ef55555555555edfbb3c01e3de0f7aaaaaacf1ef7aaaaaaaaaaaaaaaaab37d5).1
private def s105 : State := .scan 10238971617 20301050880 193 2
private def z105 : Certificate := (decode 4096 0x1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb0ff767879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe0ff7600f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfdd81e7bcf1e078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3c3cf783c079ef3c078f07bcf1e1ef55555555555555555555555560f783c079ef3c078f07bcf1ef5555555555555555555559e0780f3de780f1e0f79ef55555555555555555583c079e3c07aaaab3cf55555555555555555555555555555555).1
private def s106 : State := .scan 7381584189 14303477760 73 3
private def z106 : Certificate := (decode 4096 0xf79ef03c0f3de78f783deaaaaaaaaaaaaaaaabd9fdd9e3c3c1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaacefdd83cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaaf6fdd9e780f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555f5fbb3c01e3de0f78f1ef55555555560f783de3c7aaaaaaaac7bc3d55555555555555555583c7878f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf767bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafdd9e3c079e3de0f78f1e7bd5555555555555567803c7bc7aaaab07bd56f5555555555555678f0f07bcf01e79eaaaaaaab3c783d5559eaab1e3c1eaaadeab3d55555555).1
private def s107 : State := .scan 7381584189 14303477760 59 3
private def z107 : Certificate := (decode 4096 0x1ef3de3cf1e1e78f781e079ef3c7bc3d555555555555582feecf1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaafa7f767800f78f1e78f1ef07bcf781e079ef5555555555555555555556c3fbb3c7bc1ef03cf1e3de0f79ef1eaaaaaaaaaaab078f1ef07bcf7aaaaaaaaacf1eaaaaaaaaaaaaaaaaaaaaaaaaaac0fddbc1ef07bc1e7aaaabadfdd9e3c3c1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaf87f7607bc78f3c78f783de7bc0f03cf79ef55555555555555555555555743fbb3cf1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9e00f1ef07bc78f3c78f7bd555555555555560f783de3c79e3c7bdeaaaaaaaaaaaab1ef03c78f7aaaade7aaaaaaaaaaaaaaaaaaaaaacf7d555).1
private def s108 : State := .power 247779 464640 31 2 3
private def z108 : Certificate := (decode 4096 0x1e7bcf1ef5555558f3de079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecf3cf79ef3c079e3de0f78f0f678f1ef078f781eaaaacf01eaab0f5555555555555555555555555555b9fbb1e5faaaaaaac79e1ef1e3cf1e3de7aaaaaaaaaab61fdd9bc079e3de0f787bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6aff7603cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555685feecf1e3de0f3f5555555555555555555637eecf3de7bcf01e78f783de3c79ef55555555555555555617eecc783de3cf1e1e7bcf3d9e01ef1e3cf3d55555c8feecf1ef07bc0f7aac7bd55555555555555555555555707eecde3eaaaaaaaab).1
private def s109 : State := .scan 7185591 13939200 79 3
private def z109 : Certificate := (decode 4096 0x78f0f3d5555599e3de3c79e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555556a3fbb30f3cf3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf766f0f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaabdbf767bc079e3de0f78f1e78f1ef07bcf55555555555555555555637eec01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaacc079e3de0f78f1e79eaaaaaaaaaab07bc1ef1e3deaaaaaaaacc7aaaaaaaaaaaaaab3c7879ef3de780f3c7bc1ef1e3cf3d5555555555555555678f01e78f783de3c79ef5555555555555559e00f1ef1eaaaadeaaaaaaaaab30f3de7bcf01e78f783deaaaaaaaaaaab3c780f3c7bd55555559e07aaaaaacde7bcf01e78f7bd5555555600f3cf555556603d5555567bc01ef55559bd59e6555555555).1
private def s110 : State := .scan 524548143 1031500800 79 2
private def z110 : Certificate := (decode 4096 0x1e78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad37f7678f7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeecc3cf1ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9bde0f78f1e78f1ef07bcf781e079ef3c7bcf55555555555555555555555555643fbb3de78f783de3c79e3c7bc1ef3de0781ef555555555555555555555555fdfbb0f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf76603cf1ef07bc78f3c78f79eaaaaaaaaaaaaaac1ef07bc78f3cf555555555598f783de3d5555555555555555555).1
private def s111 : State := .scan 481434597 947865600 89 2
private def z111 : Certificate := (decode 4096 0x7bde78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac37f7661e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd9bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc3d5555555555555555555555555555555c4feecf78f1e78f1ef07bcf781e079ef3c7bc1e3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f761ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feecc079e3de0f78f1e78f1ef07bcf781e07bd55555555555555555555555583de0f78f1e78f1ef07bcf781ef55555555555555555555663de0f78f1e78f55558f3c7aab0f598f555555555555555555555).1
private def s112 : State := .scan 7185591 13939200 67 3
private def z112 : Certificate := (decode 4096 0x7bc79e3c3cf79ef3c1eaaaaaaaaaaaaab33cf781e78f0f0787bd5555555555555f13feecde7879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb6ff763c0f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555555557f1feecf2fd555559ef78f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d555555555555555555555555555555555555555555555555555555555555555555555555555555b67fbb1e7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555555641feecf1e1e7bde3c79e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555556a3fbb3def07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feecf0078f783de3c79e3c7bc1ef3def555555555555555555678f783de079ef55587b7aaaaaaaaaaaaaaaaaaaaaaab30f3c7879ef3def555555555661fab1f555).1
private def s113 : State := .scan 438321051 864230400 103 2
private def z113 : Certificate := (decode 4096 0xf1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f767bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd83de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555559cfeecc07bc79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555763fbb078f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaabd1fdd98f783de3c79e3c7bc1ef3de079eaaaaaaaaaaaaaac79e3c7bc1ef3de079eaaaaaaaaaaaab078f783de7bc0f55555555555981ef07bcf78f5555555598f78f555555555555555555555).1
private def s114 : State := .scan 438321051 864230400 73 2
private def z114 : Certificate := (decode 4096 0x1ef03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1e78003c01e0f0f3c7bc7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c1ef07879e03c1e07bc79ef00f01e78f0f1e7803c3c1e3c78783c0f01e78f1ef0003de0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3f3ff763c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac51ff7678f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab14ff7661e7bc7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd555555555555555555555555555555555555555555555555579bfbb37d5555555).1
private def s115 : State := .scan 15872970519 31460774400 163 2
private def z115 : Certificate := (decode 4096 0x7bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf53fdd9e3c7bc1e1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555555555601feecf1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabddfdd80f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcdfdd81e7bcf1e078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555560f1e3c7879ef0780f3de780f1ef5555555555555555583de0f01e7bcf01eaaaaaaaaaaaaacf03c079ef3c07aaaaaaaaaaaac1e03cf5555555555555555555555555555555555555).1
private def s116 : State := .scan 7185591 13939200 47 3
private def z116 : Certificate := (decode 4096 0x3cf01e78f783de079e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783cf55555555555555555555555555555555555555555555555555555555555555555555555555555555556b9feecbf5555555555555b5fbb31e3c79e3c3cf78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555e07fbb3def1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcdfdd9e03def07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555633fbb3c7bc1ef03cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaab078f1ef07bcf781e079ef3c7bd55555555555555555559e3c7bc1e3de07aaaab3c3d5bd555555555555555555555555555555591fbb33de3cf1e1e7bcf79e1eaaaaaaaaaaaad0fdd9bcfda1fbb1f55555).1
private def s117 : State := .scan 308980413 613324800 241 2
private def z117 : Certificate := (decode 4096 0x1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1ef555555555555555555555555555555555555555555555555555555555555555555a47fbb0783cf783c079ef3c07aaaaaaaaaaaaaac43fdd98f0f1e7bc1e03cf79e7aaaaaaaaaaaaacde3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef555555555555555555555555555555555555555555555555555563cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f01ef55555559bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555801eaacc079e3c078f07bcf1e1e3c79e3c3cf0f07bc3d555555555555555555555555555567801e0f79e3c3c78f3c7879e1ef55555555555555555555807bcf1e1e3c79e3c3cf3d555555555555555560f79e3c3c7bd555555555555555555555555555555555).1
private def s118 : State := .scan 308980413 613324800 163 2
private def z118 : Certificate := (decode 4096 0xf3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac19ff7678f1ef07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad2bfdd9ef79e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d17fbb03cf0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae33fdd81e01e3c1ef3c7bd5555555557f1feecde78f7d5555555555555555555).1
private def s119 : State := .scan 12078978471 24017241600 317 2
private def z119 : Certificate := (decode 4096 0x1e007878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac33fdd87bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd5555555555555555555555555555555555555555555555555555555555559a7fbb07bcf1e1e079e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7bd555555555555555555555555555555555555555555555555563cf1e078783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1ef5555555555555555555555555555555555555555678783c0f78f3c7879ef3c0f0f3c3cf1e07bc01ef55555555555555555555555555555560f783c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaab3c781ef3c0f0f3c3cf1e7aaaaaaaaaaaaaacf79e0781ef56f5555555555555555555555555555555555555555555).1
private def s120 : State := .scan 7185591 13939200 41 3
private def z120 : Certificate := (decode 4096 0x79e3de0f79ef03c0f3de78f0f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaae91ff760f1e3c79e781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781ef5555555555555555555555555555555555555555556cdfeec1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d5555555555555555555555555555555555555555555556f5feecf3c79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabeaff760f01e78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def555555555555555555555555555555555555555555555555555555557b9feed7eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca7f766f0f78f1e7bd555555b0feecc7bc1ef1e1e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab657fdd87eaaaaaaae07f767d5).1
private def s121 : State := .scan 208382139 404701440 89 3
private def z121 : Certificate := (decode 4096 0x783cf1ef07bd555555677eec0f3c7bc1ef55555555adfbb3cf01e78f78f55555555f5fbb3c01e7aac3d6f55555555555981e7bcf01e79eaaaaaab2bf7678f01e79eaaaaaacf03d555555660f79e03cf3d5555555678f01ef555559e0f555556f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab3de780f3c7bc1ef1e3d555555555555581eab301e78f7aaadeaaaaaab1e3c1eaaacf07aaaaacf79e03cf1ef07bdeaaaaaaaaaab03d56603cf3d5679eb7aaaaaaab3de07aacc07bdbd555567bd555555).1
private def s122 : State := .power 208382139 404701440 73 1 2
private def z122 : Certificate := (decode 4096 0x79e3c3cf3f93fbb3c78f3deaaacc7f767803c7bc1ef7aaaaaab3c7bc3d5555555555555555558f3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab38ff7678f0f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feede78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb3def1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab51fdd9e03cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555563de078f1e78f1ef7aaaaaaaab781e79eaaac1e7aadeaaaaaaaaaaaaaaaaaaaaaab).1
private def s123 : State := .scan 12711310479 25091489280 103 2
private def z123 : Certificate := (decode 4096 0x79e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef555555555555555555555555555555555555555555555555555555555555555847fbb3def1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d55555555555555555555555555555555555555555555555555555567bfbb3c07bde7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade7f76783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555555acfeec7bc0f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb1fddbc0f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555583c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaab3c78f781e7bc0f03d555555563de07bd55556780f7aaab0f55555555555555555555555555).1
private def s124 : State := .scan 208382139 404701440 61 3
private def z124 : Certificate := (decode 4096 0xf3c7879ef3de780f3c7bc1ef03cf7aaac1ef56f5555555555555555555556c7eecf3c7879ef3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555555555555555555555558c7fbbbf555555747eec78f1e78f0f3de78f7ae27f767807bc1ef1e3deaaaaaabc1fdd83de0f78f1eaaaaaaab1ef03dbdeaaaaaaaaaaaaaaaaaaaaccfc79e3c3c3deb11fdd8f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd8f6c3fbb07bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaba1fdd9ef78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feec79e7aadefdd980f3c7bc1ef1e3cf1e3def555555555555559e3de0f78f1e78f1ef7aaaaaaaaaaaaac7bc0f1e3cf7aaaaade7aaaaaaaaaaaaaaaaaaacf1f5555555).1
private def s125 : State := .scan 12294546201 24282086400 83 2
private def z125 : Certificate := (decode 4096 0x1e3c3cf79ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd4ff767bcf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef5555555555555555555555555555555555555555555555555555555555555555611feecf01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab95fdd9e3de0f783cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd83c78f783de7bc0f03cf79e3de0f1e3c7bc7bd5555555555555555555555555555678f1ef078f781e079ef3c7bd555555555556780f03cf7aaaaaaab000f555bd55555555555555555555555555555555).1
private def s126 : State := .scan 9793960533 19425669120 193 2
private def z126 : Certificate := (decode 4096 0xf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb8ff767879ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7bd5555555555555555555555555555555555555555555555555555555555555555555b47fbb00f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab50ff76079ef3c781e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c7bd55555555555555555555555555559e0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79ef555555555567801e1eaaac3dbd555555555555555555555555555555555555).1
private def s127 : State := .scan 8960431977 17806863360 331 2
private def z127 : Certificate := (decode 4096 0x1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd55555555555555555555555555555555555555555555555555555555601ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef5555555555555555555555555555555555555555555555555555583de0f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac78781e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555603cf0f07bc1ef1e78f0f3de781e1e7bd55555555555555555555555556078783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaac0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaab007bc1ef1e78f0f3de787aaaaaaaaaaaaaaaab0781ef1e78f0f3deaaaaaaaaaac1ef078f7aaac1ef55bd5555555555555555555555555555).1
private def s128 : State := .scan 8960431977 17806863360 281 2
private def z128 : Certificate := (decode 4096 0x78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd3fdd8f1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab74ff760f01e1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf5555555555555555555555555555555555555555555555555555555555555555555559c7fbb1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf555555555555555555555555555555555555555555555555555555555555555555555600f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac07d555555555555).1
private def s129 : State := .scan 8960431977 17806863360 239 2
private def z129 : Certificate := (decode 4096 0x1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae1bfdd8f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555bd7fbb078f07879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f07878f5555555555555555555555555555555555555555555555555555555555555555555555555555555555817fbb1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1cff7603c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabccff767d5555555555).1
private def s130 : State := .scan 208382139 404701440 43 3
private def z130 : Certificate := (decode 4096 0xf3c7bcf555653fbb78f3c78f783de78f1e7878f3c3cf01e3d5555555555555559b3feec03c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb47fdd81e7bcf07f55555555555555555555763fbb3de78f783de3c79e3d55555555555bdfbb0f3c7bc1ef0f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbeff760f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad1bfdd9e3c7bc1f7eaaaaaaaaaaaaaaaaabdbf763c79e3c3cf79ef3c079e3de0f787f27f760f7ab7aaaaaaaaaaaaaaaaaaaaaf8fdd8fdf1fbb7d5555).1
private def s131 : State := .scan 6043082031 11736806400 67 3
private def z131 : Certificate := (decode 4096 0x79ef1e78f0f3c3c0f3de78f783deaaaaaaaaaaad97f76787bcf781e079ef3c7bc1ef5555555555555555673fbb3c03c78f3c78f783de7bc0f03cf79ef555555555555555555555a8feecf1ef07bc0f3c78f783de7bc0f555555555555560f1e3de0f79ef1eaaaaaaaaaacf1eaaaaaaaaaaaaaaaaaaaaaaaaaacf0f3c7879e3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaab89fdd9e1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555e8feecf0078f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaab3c7bc1ef03cf3d55583cf55bd555555555555555555555560f1e1e781ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaae87f7679e3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb3c01e3de0f78f1e78f1ef7aaaaaaaaaaaaaacf1ef07bcf55555555555555555559e3c3cf1e3c079e3de0f7bd555555555567803cf55bd5555559e3c03dbd55556f55555555555).1
private def s132 : State := .scan 245053431 471067520 61 3
private def z132 : Certificate := (decode 4096 0x3c781e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb1e780f3c7bc1ef1e3cf1e3def555555555555555555757eecdef3de780f3c7bc1ef1e3cf3d5555555555555555697eec79e03cf79ef3c079e7aaaaaaaaaaab30f3de7bcf07aaaaaab1e7bdeaacde7bcf5563d9bdecf55555555555558f0f3de7bcf01e78f783def555555555555556e7eecdef0f3de7bcf01e78f78f55555555555555e9fbb1e780f3de7bdeaaaaacc3cf7bd563d9bd55555555607879ef3de780f3cf555555555555727eec79e3c1edeaaaaaab378f3c079ef55566f555563cf3d555555).1
private def s133 : State := .scan 245053431 471067520 47 3
private def z133 : Certificate := (decode 4096 0x1e3de3cf1e7bcf1ef079eaaaaaaaaed7f763cf1e0f3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555555bdfbb3c0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9e3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaab3c01e3de0f78f1ef555555555678f03deaab7aaaaaaaaaaaaaaaaaaaaab57dd98f1ef3c7bc1ef5555569bfbb0f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaea7f76783de3c79e3c7bc1ef3de0781e7bcf1ef5555555555555555555555556c3fbb1e78f03de7bcf01e78f783de3c7aaaaaaaaaaaaaaaab3c7bcf01e78f783deaaaaaaaaaaab3c780f3c7bd55555559e07aaaaaaaaaaaaaaaaaacc079e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaadc7f761e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaac07f7679e03cf1ef07bc78f3c78f7bd55555555555555555f5fbb1e78f03de7bcf01ef555555559e3de783d5555679edeaaaaaaaaaaaab37d555).1
private def s134 : State := .scan 9579879477 18446575840 43 3
private def z134 : Certificate := (decode 4096 0xf79ef1e78f003cf79e3de0f3d5555555555cafeecf1ef3de0781e7bcf1ef07bd555555555555555773fbb3cf1ef07bcf781e079ef3c7bc3d555555555555555555753fbb3c003de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaba1fdd9e3c0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaac1ef03cf1e3de0f79ef7aaaaaaaaaaac79e3d5555555555555555555555555581fbb3c78f78f3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd9e3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd8f3c781ef3de780f3c7bd55555555559e3de780f3cf555555559e3c07bd555567aaaaaaaaaaaaac1e3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb1e78f03de7bcf07aaaaaab3c7bdeab3def555555555559e1e78f03de7bd5567bdeaaaaaaab1e7bd5555555555).1
private def s135 : State := .scan 176666427 342594560 89 3
private def z135 : Certificate := (decode 4096 0xf79e03cf1ef07bc78f5555555555555595fbb3c7bcf01e78f783def555555555555678f01e78f783deaaaaaaaaaacf0078f7aaacf5555555555661e3cf79e03cf1ef1eaaaaaaaaaab379ef3c079e3de0f7aaaaaaaaaaaac79e03cf1ef555555559bcf01e78f7aaaaaaab0079e7aaaaab303d55555560f79e03cf1ef5555555559e3c079e3deaaaaaaacf07aaaaab378f3c079e7aaaaaaacde780f3cf555555600f7aaaacc1eaaaab0780f7aaaaadeb3780f5566f5679555555).1
private def s136 : State := .scan 176666427 342594560 71 3
private def z136 : Certificate := (decode 4096 0xf1e78f078f3c78f783def555555555763fbb3c1ef1e3cf1e3def5555555555b0feecf0f783de3c79e7aaaaaaaaab81fdd9e00f1ef07bc78f3deaaaaaaaaaacf1e07bc78f3deaaaaaaac1ef03d5bd55555555555555555555566f1e783de4feecc3c3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feec7bc1ef1e3deaaaaaabc1fdd9bc7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fdd8f3c7bc1ef7aaaaaab7bf766f1e78f783de3c79e3c7bc1ef3de07bd55555555555555555555559dfbb01e78f783deaaaaaaab5bf76603cf1ef07bc78f3cf555555555559e3de0f78f1e7bd555555583def555555555555555555558f3c7d5555).1
private def s137 : State := .scan 11836650609 23296430080 73 2
private def z137 : Certificate := (decode 4096 0x1ef07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf4bfdd8f3c787bc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb0f7ae27f766f78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef5555555555555555555555555555555763fbb1e3c7aaad47f766f1ef1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555557c3fbb01ef7aaae87f76603cf1ef07bc78f3c78f783de7bc0f55555555555555555555587acc7bc1ef1e3cf1e3de0f7bd555555555555560f781e79eaaac1ef56f55555555555555555555555).1
private def s138 : State := .scan 7596656361 15074160640 223 2
private def z138 : Certificate := (decode 4096 0x1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef555555555555555555555555555555555555555555555555555555555555555691feecf79e3cf78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba0ff760f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d5555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef0f55555555555555555555555555555555555560f007bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaab3c780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3d5555555555807bcf1e1e3d5555555560f1e3c3deaaaab3d55555555555555555555555555555555).1
private def s139 : State := .scan 7596656361 15074160640 163 2
private def z139 : Certificate := (decode 4096 0x1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3cf555555555555555555555555555555555555555555555555555555555555555555555555555555557b0ffbb3c78f03de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a57fbb078f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f3d555555555555555555555555555555555555555555555555555555555555555555555555555555555558e7fbb3c78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3def555555555555555555555555555555555555555555555555555555555555555555555555555555ba7fbb00078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade3fdd81f555555555555555).1
private def s140 : State := .scan 5698917 10706080 31 4
private def z140 : Certificate := (decode 4096 0x1e79ef3c79eaaaaac1f7663cf79e3c7bc1ef3de3d555555555584feecdef3c7bc1ef1e7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e007bd555555555555555555555555555555555555555555555555555555555555557c4ffbb27f555555555bdfbb3def3c079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaaaacafdd98f1e1e7bcf79e03cf1ef07bc03de7bdeaaaad67f7607bc1ef3deaaaaab69fdd9e3c79edeaaaaaaaaaaaaaaaaaaaaaaaae4fdd98f78f3c7879ef3de7801e3de0f79ef7aaaaaaaaf27f7678f3c78f3c78f783def55555555555a8feec1ef03cf3d55583cf559e3d555555555555555555555555787eecde3cf1fd5afd55555555563cf3f667b33eb3c78f783cf3c7879ef3de783d55555555556c7eec79e7aaaaacf0f3d55bd555555660781e3c3cf79ef3c07bd555555555557c7eecf0f3c7879ef3def55555555563cf5555560f0f3c787bd5555558f7aaab3d55559803de3cf1e1e7bcf7aaaaaaaaaab3c3cf7aaacf555583c3deab7aadeaacde3c78f7aab378f3d55bd5607ab7acdeaab1e79bd5bd555555555).1
private def s141 : State := .scan 4792789197 9324995680 73 3
private def z141 : Certificate := (decode 4096 0x79e3c3cf3c7bc1e3c7bd555555579bfbb3c3c0f3de78f783cf555555555555b2feecf0078f1ef07bcf781e079ef3c7bc1ef5555555555555555555555c4feecf1e3de3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555555623fbb07bc0f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781eaaaaaaaaaaaaaab3c78f03de7bc7aaaaaac1e3deadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac79e3c0f3c7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f767879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf767803c7bc1ef1e3cf3d5555555555678f03de3c7bd55555583def555555555555559e3c03cf1ef07bc78f3c78f783de7bd55555555555555555555637eecf0078f783de3c79ef5555555555678f03def5556f555555555678f0078f783def555555678f0f56f555555559e03d5555555555555).1
private def s142 : State := .scan 5636228913 10835404800 59 3
private def z142 : Certificate := (decode 4096 0x7bcf1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f763de78f783de3c79e3c7bc1ef3de07bd555555555555555555555bdfbb3de780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb07bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf7678f0f3c7bcf0f5555679edeaaaaaaaaaaaab78f079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eecf7bcf79e03cf1ef07bc78f3cf55555555555555555a5fbb03cf79ef3c079e3de0f7bd55555555555555767eecf1e1e3cf7bd558f7bd567bdeaaaaaaaaaaaac79e0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f761e3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd9e3c3c7b7aaaaaaaaacf03c7879ef3de787aaaaaaaaaab3cf55560f5bd55555).1
private def s143 : State := .scan 131075091 246259200 43 4
private def z143 : Certificate := (decode 4096 0x78f1eaaab1f57dd8f78f1e7bc1e03cf79e03c783def55555555555555555557c1feecf78781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba5fdd81e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f555555555555555555555555555555555793fbb3c7879e780f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555f5fbb3c780f3c7bc1ef1e3cf3d5555555555555559e00f1ef07bdeaaaaaacf1eaaaaaaaaaaaaaaaaaaaad5f763c7d55560f3d558f1ef1ef3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f7678f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd83c7879ef3de783d5555555555678f0f3d55555555563cf1e78f0f3de7bcf0f55555555555d1fbb078f0f3de7bd55555559eaaab3c0f1e1ef55555bd56f55555558f1ef1e7bc79e3c3cf7aaaaaaaaacf0f3deaab0f6f5555583c3deab1ef555679edeaaab03c3deab3d559ef5558f555555).1
private def s144 : State := .scan 4063327821 7880294400 73 3
private def z144 : Certificate := (decode 4096 0x1e7bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaaaaaf57f7678f0f1ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd87bc1ef1e3cf1e3de0f79ef03c0f3de7bd5555555555555555555555555c0feecf1e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecf0078f783de3c79e7aaaaaaaaaaac1ef07bc78f3cf55555555558f781ef5bdeaaaaaaaaaaaaaaaaaaab078f0f03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaaf6fdd80f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9e3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaab3c01e3de0f78f1eaaaaaaaab07bc1ef7aaaaab1ef7aaaaaaaaaaaaaaab3c78783de780f3c7bc7aaaaaaaaaab3c780f3c7bd55555559e0f5555563c780f3cf5555556783d5555678f5bd555555555).1
private def s145 : State := .scan 4063327821 7880294400 59 3
private def z145 : Certificate := (decode 4096 0x1ef1e78f0f3cf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaf37f7678781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaab65fdd9e01e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def555555555555555555555555555555613fbb3c7bc1ef03cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaab078f1ef07bcf781e07aaaaaaaaaaaaaaacf1e3de0f3dbd555555555555555555555555555555e1fbb78f3de0079ef3c3d5555555a47fbb3c7878f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f761e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3c7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555623fbb3c01e3de0f78f1e78f1ef07bcf781ef55555555555555555555560f783de3c79e3c7bc1ef3de3d5555555555555555558f781e3c79e7aaaaab781e79eaaac1ef567aaaaaaaaaaaaaaaaaaaaaaaaacf7d555).1
private def s146 : State := .scan 3801177639 7387776000 73 3
private def z146 : Certificate := (decode 4096 0x3cf1e1e787bcf781e079ef3c7bc1e3c78f78f3de3d55555555555555555555555559cfeecf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaca7f76780783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f7678f783de079e3c7bc1ef3def5555555555583c78f7bd5555679eaaaaaaaaaaaaaaaaaaaaaaaac1e3c3cf3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb1fdd9e1ef1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555557c3fbb3c01e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaab3c7bc1ef1e0f7ab7aaaaaaaaaaaaaaaaaaaaab3c7879e3c780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaacf0078f783deaaaaab7aaaaaab3c7803c7bd556f55555bd555555555).1
private def s147 : State := .scan 3801177639 7387776000 61 3
private def z147 : Certificate := (decode 4096 0xf3c7879ef3de7803cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaed7f7678f783de1e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaab49fdd83c78f783de7bc0f03cf79e3de0f3d5555555555555555555555678f1ef078f781e079ef3c7bdeaaaaaaaaaaaacf01e079ef3c7bd555555555580079ef55556f555555555555555555555555555555555f1fbb1ef1e78f0f3cf078f1e3de3cf783c1eaaaaaaaaaaaaaaafb7f76781e7bcf1ef078f1e3de3cf78f5555555555555555556abfbb3c03c78f783de7bc0f03cf79e3de0f1e3c7bc79ef55555555555555555555555555555a4feecf1ef07bc0f3c78f783de7bc0f03cf79ef555555555555555555560f1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaacf1e3de0f1ef7aacf5555555555555555555555555555555e1fbb3df555).1
private def s148 : State := .scan 3014727093 5663980960 43 4
private def z148 : Certificate := (decode 4096 0x7bc79ef1eaaaaab57dd8f0f1e7bc7bd55555879ef1e7aaaaab07bc3dbd5558f1ef5561ef559eaaaaaaaac1e1e3cf787b7aaaaab0f3de1edeaaaab078f7ae8fdd8f7aaab3c7adeaaaaaab1e00f78f5559e7b7aaab07bdeab7aab01edef559ef5558f555555).1
private def s149 : State := .power 10773 19360 23 3 4
private def z149 : Certificate := (decode 4096 0x1e3cf3de78f1e7b0f1eaf0fdd9e1eac7aaaaaaaaaaac1f76f1e7bcf1e1e3d5e1fbb783de3d5563c7aac7ac7aaaaaaaaaaaac79e3faaaaac7bcf79e3c7bc79e7b7aaaaaaaaab87dd9e7bcf783de7bc0f03cf79e3de7aaaaaaaaaaaaaaaaafa7f7678f1f7eaaaaaac1f76f3cf79e3c7bc3d9eaaaaaaaab07dd8f3de78f783de3c79e3c7bc1ef3de0781e7bcf1ef3d55555555555555555555555555557f7eecf79ef3c079e3de0f78f0f3def55c87fbb3c78f783c3cf79e3de0f3d5555555566bfbb3c079ef3c7bc1e7aaaaaaaaaab95fdd80079ef3c7bc1e7aaaaaaaaaaac0f3de78f3dbd5555555555555555555555555555555555697eec787eaaaaaab1e1ef607eec7edf763cf55559beaaaab).1
private def s150 : State := .power 10773 19360 23 1 4
private def z150 : Certificate := (decode 4096 0x11fe3de7bc7acd7f7678f1ef7879ef3de780f3c781e7aaac77f760f780781e7bcf1ef7aaaaaaaaaac97f761e7bc0f03cf79e3def5555555555557f3fbb3c78f03de7bc0f03cf7aaaaaaaaaaaac1e3de0781eaaaaaaacf01e07aaaaaac07b3d5555555555555555555555555555555e9fbb1e787faaaaaaaaae1f767bfaac79e7bcf1e7aaaaab07dd9e7bc79e3c7bc1ef3de07aaaaaaaaaaaaadc7f7678f1ef3cf1e1e7bcf3efbfbb3c03de7bc0f03cf79e3def5555555555555bcfeecf1ef07bc0f3c78f783de7bc0f03d555555555555555583c78f783de7bc0f03d55555555555555678f1ef078f781eaaaacf0f567aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba3f762feaaaaaaab07dd9e7cfeab07dd8f0feabef777e3c7eaac1ef7aaccccfaaaab).1
private def s151 : State := .scan 272847771 519281664 47 3
private def z151 : Certificate := (decode 4096 0x3c78f7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fddbc0f3c7879ef3de787aaaaaaaaaaab23f767879e3c3cf79ef55555555583c787bd55556f5555555563c79e1e7bcf79e03cf1ef5555555555555a9fbb378f78f3c7879ef3de7aaaaaaaaaaf0fdd8f1e78f0f3de7bd5555555559bc79e3c3cf7bd555555563cf3d567bd5555555558f0f07bc7bd5559e7b7aaaade3cf78f3d55563deb37bdbd555607bc7aaacf7bd55598f55555).1
private def s152 : State := .scan 6345297 11801856 41 4
private def z152 : Certificate := (decode 4096 0x78f59e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaab00ff763c78f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefddbc79ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaab0bf7679e1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f760f1e1e7bcf79e03deaaaaaaaaaaaacf1e1e7aaaaaaaaaaaaaab0f58f1ef1ef1e1e7bcf79e03cf3d555555555555627eecf0f3c7879ef3de787aaaaaaaaaaaac1e3c3cf79ef555555567aaaaaaaaac78f783de3cf7aaaab3c3deab1ef555556f07bdeab7aaaaaaacc0f56f5678f1ef3d555559f59e3c3c1ef56f556f55563c3c1ef56f5566f5556f55).1
private def s153 : State := .scan 5935923 11064240 41 4
private def z153 : Certificate := (decode 4096 0x1ef3c78f78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb1e79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb3cf3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf760f79ef3c079e3de0f78f1ef5555555555555555617eecf1e1e78f79e1eaaaacf3dbd55555555555555556798f1ef07bc79e3c3cf7aaaaaaaaacf0f3deaab0f6f5555583c3deab1ef555679edeaaaaaaaacc7bd599e3c7bc7879ef3de780f3c7bc7aaaaaaaaaaaaab33f7678f1e1e7bcf79e03deaaaaaaaaaaabe3f760f1e1e7bcf7bd5555555679eaaaaaaaaab31e0f78f3c7879ef3deaaaaaaaaad0fdd83de3cf1e1ef555555559e1e7bd5561edeaaaaacde3cf78f3cf555558f1ef5566f1e7aab1eaaaac78f1eab379eb7aac7bd66f5555555678f1ef3d555598f1e6f55555).1
private def s154 : State := .scan 184013613 354055680 59 3
private def z154 : Certificate := (decode 4096 0x1ef07bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaab11fdd9e3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd83c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9e3c3cf1ef3c079e7aaaaaaaacf1e03deaaaab7aaaaaaaaaaaaacde3c79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf766f79ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaabf3f763de1e7bcf79e03cf1ef0f555555555555557a7eecf01e7bcf79e0f55555555661e3cf7bd559bcf7bd567aaaaaaaaaac0f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd81e1e7bcf79e03cf3d555555555555c9fbb3c7879ef7aaaaaaaab378f3c7879ef3de780f3d5555555555556780f3de7bdeaaaaacc3cf7aaaaaaab1e780f3deaaacdeaab3cf5555555).1
private def s155 : State := .scan 7912585359 15578449920 73 2
private def z155 : Certificate := (decode 4096 0xf1e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555566dfeec780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555555555bc7fbb3c7878f1ef07bcf7aaaaaaba9fdd9bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae27f767bc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaabd1fdd87bc78f3cf55555588feecc0783de0f78f1eaaaaaaab31ef07bc78f3cf55560f3d56f55555555555555555555555).1
private def s156 : State := .scan 5336394777 10279416576 47 3
private def z156 : Certificate := (decode 4096 0x3de3cf7bfa9feec1e3c7bc79ef0780f3de780f5555555555555555555befeecf1e1e78f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f7679ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd9e03cf1ef07bc0f7aac7bd555555555555555555555555576fbb1e3de3cf783de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555d0feec0f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555677eecf1e1e78f79e03cf1ef07bd55555555555678f01e78f7aaaaaaab7aaaaaaaaaaaaade3cf07879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd9e3c3c79ef558f7ab7aaaaaaaac1e3c3cf5555567bd555555555).1
private def s157 : State := .scan 172141767 321231768 31 4
private def z157 : Certificate := (decode 4096 0xf1e78f647eecf1e3d55555563cf79ef1e78f0f00f3de78f783c78f1ef1e7bc1e03cf79ef5555555555555555555555555572bfbb0781e7bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaae97f76783de7bc0f03cf79e3de0f1e3c7bc79ef0783d55555555555555555555555555555ecfeecf01e0f78f1e78f1ef07bcf781e079ef3c7bc1ef555555555555555555555555555f0feec3c1ef1e3cf1e3de0f79ef03c0f3de78f7bd55555555555555555555555555bc0f1e3cf1e3de0f79ef03c0f5555555555555555556f03cf1e3de0f79ef03d555555555555583c78f783de7bc7aaaaaaaaaab3c7aaaaaaaaaaaaaaaaaaaaaaaaaae0fdd9f55558f0f1ef55b3eec1ef558f1eaaaacc78f1eaaab079eaac78f79e03cf1ef07bc78f3c78f7bd555555555555555556d7eec79e3c3cf79ef3c079e3deaaaaaaaaaaaab53f760f1e1e7bcf79e0f555555555559e7aaaaaaaaaac78f78f3c7879ef3de787aaaaaaaaaaab23f763cf0f3deaab0f6f555556f1e7879ef55587b7aaaaac79ef555555560f7aac78f78f3c3d5bd555bd55563c7bd5555555).1
private def s158 : State := .power 204687 368808 29 1 4
private def z158 : Certificate := (decode 4096 0x1ef1e78f78f55707eecf1e3de3cf55555555558f3c78f1e07bd59eaacf55555678f3d55555563fb78f3c7bcf55c1fbb3c78f7aaaaaaab31e7bde3cf1e1e79e78f783c78f1ef1e7bd5555555555555c6feecf0781e7bcf1ef078f1ef555555555555555d2feecf01e78f783de079e3c7bc1ef3de0781e7bd5555555555555555563cf1e3de0f3dbd555555555555555555555555555555687eecde78f1e3c007bc1e1e0f1e3c3deaaaaaaaaaaaaaaaaaaaaaaf50ffdd9f7eabf7dd9ef78f3c7bdead43fdd80f3de78f783c78f1ef1e7bd5555555555555555eafeecf1e1e787bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fdd9e3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd9e03cf1ef07bdeaaaaaaaaaaaaaaaaaaaaaaacdf7663c3f55555558f3eaab).1
private def s159 : State := .scan 202435443 389461248 61 3
private def z159 : Certificate := (decode 4096 0x3c79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf76079e3de0f78f1e78f1ef07bcf78f555555555555555555555edfbb37bc079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaabebf763def3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd9e03cf79ef3c079e3de3d5555555555555661e3cf79e0f5555566f3de781eaaaaacf79eb3deaaaaaaaaaaaaac78f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab4bf766f79ef3de780f3c7bc1ef1e3d5555555555555555f9fbb1ef0f3de7bcf01e78f7bd5555555555557a7eecf01e7bcf79e0f55555555661e3cf7aacde7bdeab3d555555555603cf79ef3c079e3de0f7aaaaaaaaaaaaaaaccfdd878f0f3de7bcf01e79eaaaaaaaaaaaab13f7678f0f3def5555555566f1e78f0f3de7bcf03d555555555559e03cf79ef7aaaaab30f3deaaaaaaac79e03cf7aaab37aaacf3d555555).1
private def s160 : State := .scan 4707801 8851392 43 4
private def z160 : Certificate := (decode 4096 0x3deaccf7bc79e78f3deaab60ff761e079ef3c7bc1e3c7bd55555555555558afeecf1e1e79e3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb3c3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb3c079e3de0f7bd555555555555555555555559beecc78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaab59fdd81ef1e3cf1e3de0f79ef03c0f3de78f7bd555555555555555555555555f0feecf0f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefdd879e03cf1ef07bc78f3c78f7bd555555555555555555d5fbb3c7879e3de780f3cf555555559e3c1eaaadeaaaaaaaaaaaab37d55559e3c7bc1e1e1e7bcf79e03cf3d555555555555c9fbb078f0f3de7bcf07aaaaaaaaaaacf3d55556781e3c3cf79ef555555567aab07adeaaaaaaaacc78078f3c7879ef3def555555555787eecf0f3c7879ef555555560f7ab7aaaaac1e1e7bd5561edeaaacf0f7aadeaaab378f1e3cf7aaab378f3d558f7b7aaab03deab3d59bcf5bd5558f1ef59bd5bd555555).1
private def s161 : State := .scan 7913813481 15250948416 43 3
private def z161 : Certificate := (decode 4096 0x7bde3cf1e1e78f79e3de0f1e3deaaaaaaaaabf5fdd9e03c0f3de78f783cf555555555555578bfbb3c079e3de0f781e78f1ef07bcf781e07aaaaaaaaaaaaaaaab1e78f1ef3d5555555555555555555555555555a1fbb3c78f78f78f1ef07bcf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd9e783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f7603cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eecf1e1e78f79e03cf1ef1eaaaaaaaaaacf1e03cf1ef55555556f55555555555560f00f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb0f3de780f3c7bc1ef1e3cf3d5555555555555555697eecf1e1e78f79e0f555559e3c3d556f555555555559e01e7bcf79e03cf1ef07bd55555555555555667eecf1e1e78f7bd567bdeaaaaaaaaac1e3c3cf7bd555555bd555555555).1
private def s162 : State := .scan 145941831 283244544 79 3
private def z162 : Certificate := (decode 4096 0x1e7879e3c7bdeaaaab09fdd98783de0f78f1e7bd55555555703fbb379e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf767bc3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eec03cf1ef07bdeaaaaaaaab9bf76603c1ef5598f787aaaaaaaaaaaaaaaaacf01e78f01e78f783de3c79ef555555555555556d7eecf1e03cf1ef07bc78f3deaaaaaaaaaaaaaab3c1eaaaaaaaacc3c1ef3c079e3de0f7aaaaaaaaaaaacf1e03cf1ef07bd5555555555bd559bcf79e03cf1ef1eaaaaaaaab0079e3deaaaaaacc07aaaaaacf7803cf3d55555981eaaab3d55555555).1
private def s163 : State := .scan 9778102677 19260628992 73 2
private def z163 : Certificate := (decode 4096 0xf7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf31ff763cf3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783cf555555555555555555555555555555555555555555555555555555555555555555555555555555555555557b9feecf1e1e7bde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd9ef3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd83cf7aab71fdd980f07bc1ef5555598f783de079e3c7bc1ef7aaaaaaaaab078f1ef7aaaaacf3d555555555555555555555555).1
private def s164 : State := .scan 145941831 283244544 59 3
private def z164 : Certificate := (decode 4096 0x1e79e3c3cf79ef3c079e3de0f781e78f1ef07bcf7bd555555555560f1e3de0f79ef5555555559e3d55555555555555555555555747eecde3cf3f563c79e3c3cf1e78f1ef07bcf7bd5555555557e3fbb3cf78f1e78f1ef07bcf7bd555555555555723fbb3c079e3de0f781e7bd5560f7ab7aaaaaaaaaaaaaaaaaaaaaaab378f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555555555601feecf0f82feecc3c3c79e7aaaacc7f766f7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feecf7bde0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaf07f760f783de3c7aaaaaaab81fdd980f07bd5663de0f781e7bd5563deaaaaaaaaaaaaaaaaaaaaaab1f55555).1
private def s165 : State := .scan 6275498733 12462759936 271 2
private def z165 : Certificate := (decode 4096 0x3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1ef55555555555555555555555555555555555555555555555555555555555555555791feec1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef555555555555555555555555555555555555555555555555555555555555555847fbb3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555583de78f0f03cf1e1e78783deaaaaaaaaaaab1e78f03c3deaaacf3d555555555555555555555555555555555).1
private def s166 : State := .scan 6275498733 12462759936 193 2
private def z166 : Certificate := (decode 4096 0x1e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac41ff7679e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2eff7603de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6aff76079ef3c787bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79ef55555555555555555555555555555555555555555555555555555555555555555555555555556a9feec1e3c78f7d5555555555555555555).1
private def s167 : State := .scan 3959260641 7709562432 61 3
private def z167 : Certificate := (decode 4096 0x79e7bcf79e03cf1ef07bc03cf5558efeec3cf1ef079eaaaaaae37f7678f1ef078f781e079ef3c7bdeaaaaaaaaaaaacf01e079ef3c7bdeaaaaaaaaaab000f3de7bd55555607bd55555555555555555555555555555555b9fbb1e78f3c7879ef3cf1e3c7bc79ef7aaaaaaaab3dfdd9e03cf1ef07bc0f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaab078f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f7aaaaacf01ef55561eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae8fdd83c7879e79ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaab75fdd9e781e079ef3c7bc1e3c7bd5555555555555555a2feecf01e78f783de3c1e3c7bc1ef3de07bd5555555555559e3c7bcf55555555555555555555555555678f0f3c79e78f783de3c79e3c7bc1ef3de07bd555555555555555555555bdfbb3c079e3de0f79eaaaaaaaaaaaab3c780f3c7bc3d555555555bd555555555555).1
private def s168 : State := .scan 204687 368808 23 5
private def z168 : Certificate := (decode 4096 0x1e3def3de78f1ef03d647eecf0f563deaaaaaaaaaab87dd8f3c78f1e1e7bc79eaaaaac1ef1ef55567bdeaaaaaaab3c78f03c3d59eaacf3dbd55583deadeaaaaaaaaaaacc7bcf79e3c7efeaaaaab87dd9bcf3de78f1ef0f6f5555555560fbb31e78f79ef03cf55555559cfeecde1ef1e3cf1e3de0f5fd555555555555b0feecf03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf7663c9fd55555563cf1fd9dfaaaaac3f0f3c0f1ef1e7bdeaaaaaab1e1ef5bd555583c7aaadeaaaac783c79eaaacf1ef55566f079eaacc78f783d6f55555567bd55558f3eaac79e3d678f1ef1e7bd556f55558f7aaacf7aacde7bdbd5955555).1
private def s169 : State := .power 120560643 224266240 43 1 3
private def z169 : Certificate := (decode 4096 0x3c7bc1ef5d1fbb3c3d59eaaaaaaac78783deacf555bcf5555560f1ef07ba3f763deb3dbd55555563c79e1e7bcf79e03cf1ef5555555555555a9fbb78f78f3c7879ef3def555555555787eecf78f3c7879ef555555563cf7ab7aaaaaaaab03de1edeaaab31ef31e7bc7bd5559ef7b7aaaade7aaaaab).1
private def s170 : State := .power 3889053 7008320 31 1 4
private def z170 : Certificate := (decode 4096 0xf1e781e3de1e7bd5b1fbb3c3deab0f6f5555555563c3c1ef1ef5556787bd567aaaab783d6f55555560f1eaab7aaaab1e0f1e3de3cf787b7aaaaaaaaab078f78f3c7bd747eec7bd555555558f0f07bdeab3def5555bc1eb7aaaaaaacdf0787bd6f55563c7bc7bdbd55bd5558f1eaaaaaab).1
private def s171 : State := .power 112782537 210249600 43 1 3
private def z171 : Certificate := (decode 4096 0x3c78f03deacf7bd5559eaaaaac1e3de3cf79eaaaaaaac78f7bde7bcf01e78f783de3c79ef55555555555555555c5fbb1e7879ef3de780f3c7bd5555555555556a7eecf7bcf1e1e7bcf79e0f55555555555b1fbb1e78f0f3de7bdeaaaaaaab3cf55555555558f0f7adef78f3c7879ef3deaaaaaaaaad0fdd8f3de3cf7aaaab3de3deab0f6f555556f1e7bc79ef555567bc7bd563deaaaab1e7bdedeab7aaaaaab).1
private def s172 : State := .scan 3496258647 6727987200 47 3
private def z172 : Certificate := (decode 4096 0xf78f3def55559beecf78f3c79e3c3cf0f1eaaaaaaaaaab1cff767bde3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879ef5555555555555555555555555555555555557fbfbb1e0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab25fdd9e3c3cf3cf1ef07bc78f3c78f783de7bc0f03d555555555555555555555556f7eecf03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf767803c7bc1ef1e3cf3d5555555555678f787aaaaaaaaaaaaaaaaaaaaaabd7dd8f1ef1e3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f767bc79e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf763de780f3c7bc1ef1e3cf1e3def555555555555555555757eecf1e1e78f79e03cf3d5555555678f07aaab3d5555555555555bc79ef3de7bcf01e78f783de3c7bd555555555555555585fbb1e1e7bcf79e03cf1ef1eaaaaaaaaaaaaaccfdd9e3c3c79ef7aab1ef56f55555555567bc1e3c3cf79ef3c07bd5555555555559e3c3cf555555583cf55bd55555555).1
private def s173 : State := .power 112782537 210249600 31 1 3
private def z173 : Certificate := (decode 4096 0xf1e78f78f3d555c1fbb3c78f783de3deaaacf1eb7aaaaaaaaaaac78f1eaf0fdd99e7bc7aaac0fdd9e7bc79e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaab64ff7678f0f07bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd878f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feecf1e3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555598feecf0078f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaac3c1ef1e3cf1e3de0f79ef03d555555555555555555bc0f1e3cf1e3de0f7bd55555555555bc0f3c78f7bd55555583cf55bd5555555555555555555555557efbb3eaaab).1
private def s174 : State := .scan 3270693573 6104246720 31 4
private def z174 : Certificate := (decode 4096 0x78f3c7bc79eaaae0fdd8f1e7bc79eaaaaaedf763c3c79ef1e7aaaaaade3c78f7aab0f3d5583d6f55555555555563cf03c7bc79e7b07bd59eaaaaaaaab1e079ef55d1fbb1e787bd561edeaaaaac3c78f7aab0f7aac3dbd555563c0f56f5bd555555583c1e7bc7bd55581fbb1e787bd567aaaab0f3c3d5bd555bd55563c7bd5555555).1
private def s175 : State := .scan 3889053 7008320 29 5
private def z175 : Certificate := (decode 4096 0x1e3fbbf1e0f1e3de3cf79eaaaaaaaac1e3de3cf787b7aaaaaaaab1e0ff1fbb0f78f55a1fbb3cf6f555581ef1eaab3cf6f55560f7bd56f555555599f83c3c3dbd55bd5558f0f7acde3cf78f5559ef7aaab3d55558f1ef55555555be0f1eb7aacc03c3c79ef7aaaac3cf7aaadeaaab1ef5558f6f559bcf3d6f565555).1
private def s176 : State := .scan 89448219 168199680 47 4
private def z176 : Certificate := (decode 4096 0x7879eade7aaaab1e3de3cf79e03cf1ef07bc78f3cf5555555555555555797eecf78f3de7bcf01e78f783def555555555555555d9fbb03c3cf79ef3c079e3deaaaaaaaaaaaaae4fdd9e3c3cf7bd555555555563cf7bc7879ef3de780f7aaaaaaaaaaab13f760f1e1e7bcf79e1eaaaaaaaaaacf3d55556781e3c3cf79ef555555567aab0f6f5555555563c7bc7bc79e3c3cf79ef7aaaaaaaaabc3f767bc79e3c3cf7aaaaaaab07bd5bd555563cf0f3deaab0f6f555678f5bd5556f1e787bd561edeaaacf3dbd5558f55555).1
private def s177 : State := .scan 3846273417 7400785920 59 3
private def z177 : Certificate := (decode 4096 0xf7bde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f763c3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feecf7879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd8f79e03cf1ef07bc78f3cf555555555555555757eecf1e1e78f79e03deaaaaaacf1e0f5556f5555555555555bc78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb3de03cf1ef07bc78f3c78f783def555555555555555555558dfbb1ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab4bf7678f0f1e7bcf07aaaaab1ef3c1eaaaab3c787aaadeaaaaaaaaaaaac79ef3de7bcf01e78f783de3c7bd555555555555555585fbb0f0f3de7bcf01e78f78f55555555555555e9fbb3c7878f3deab1ef56f5555555556781e3c3cf79ef3c07bd5555555555559e3c3cf555555583cf55bd55555).1
private def s178 : State := .scan 2772894789 5382389760 73 3
private def z178 : Certificate := (decode 4096 0x78f7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaba0ff7678f0f0f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f7678f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555555a8feecf03de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555d0feecf0078f783de3c79e3c7bc1ef3de3d555555555555555555583de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaac7bc0f1e3cf3d55555bc0f3deaab0f6f5555555555555555555555583c78787bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb3c7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f767879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf767803c7bc1ef1e3cf3d555555555560f783de3c79e7aaaaaaaaaac7bc0f7adeaaaaaaaaaaaaaaaaab3c78783de780f3c7bc1ef1e3d55555555555555678f01e78f783deaaaaaaaaaacf00f6f55555558f1e03cf1ef07bd55555555559e01edeaaaaaacf1e07aaaacf5555555555).1
private def s179 : State := .scan 2772894789 5382389760 59 3
private def z179 : Certificate := (decode 4096 0x1e79e3c3cf1e03cf79e03c783de7bd555555555555555611feecf0f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaef7f767807bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f5555555555555555555555555555555556f3fbb3c7bc1ef03cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555560f1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03deaaaab3c07bd55587aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba3f76f1e7bc79e3c3c7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab79fdd83de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555557b3fbb3c3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f76780783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f761ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555a0feec7bc0f1e3cf1e3de0f79ef1eaaaaaaaaaaaaab781e78f1ef07bcf7aaaaaaaaaab078f1ef7aaaaacf1eaaaaaaaaaaaaaaaaaaaaaaaaaacf7d555).1
private def s180 : State := .scan 89448219 168199680 31 4
private def z180 : Certificate := (decode 4096 0x1e79ef3c78f787bc7aad0fdd9e1eac7aaaaaaaaaaac1f763cf78f78f1e78f1ef07bcf781e079ef3c7bc1e3c78f5555555555555555555555555555555f0feecf780f3c7bc1ef1e3cf1e3de0f3c79ef0783d55555556c1feecf1e3de3cf783c1eaaaaaaaaaae03fdd800f1e3c7bc79ef1eaaaaaaaaaaac77f76079ef3c781e3c78f78f3def5555555555583c78f3d55555555555555555555555555555555555555f5fbb1e5faaaaaaac787bc7aad0fdd83cf79eaaaddf763c3c7bd5587bd563d55555598f1e3de3cf55555558f78f7aab37dd9ef1e7878f1e78f0f3deaaaaaaaaaaae33fdd9ef78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3dfdd8f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555555555555555a2feecf1e1e79e78f783de3c79e3c7bc1ef3de07bd555555555555555555555bdfbb3c0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9e00f1ef07bc78f3cf555555555559e3de1eaaaaaaaaaaaaaaaaaaaaaaf5f763c3f55559f5555).1
private def s181 : State := .scan 2593998351 5045990400 73 3
private def z181 : Certificate := (decode 4096 0x1e3cf1e1e79e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f7679e0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f767801e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3c7bc1ef03cf1e3de0f79ef03c0f555555555555555560f1e3de0f79ef03deaaaaaaaaaaaacf1e3de7aaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c3cf3c1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d55555555555555555555555555555555555733fbb3c78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb3c03de0f78f1e78f1ef07bcf781e079ef3c7bd5555555555555555555555555783fbb3c7bc1ef1e0f1e3def555559e7aaaaaaaaaaaaaaaaaaaaaaacf1e1e78f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaabebf767803c7bc1ef1e3deaaaaaaaaacf1ef7aaaaaaaaab3c7803c7bc1ef7aaaaaab7aaaaacf5555555555).1
private def s182 : State := .scan 2593998351 5045990400 61 3
private def z182 : Certificate := (decode 4096 0x1e7879ef3de7803cf783c079ef3c07aaaaaaaaaaaaaac43fdd9e3de0f783de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd81ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaab39fdd9e3c7bc1e3de0781e7bcf1ef078f1e3de3cf7bd55555555555555555555556780f03cf79e3de0f1e3c7bc7bd55555555555555555556001e7bcf1ef079eaaaaaaaaaab03cf79e3def555555555555555555555555555555555555555a9fbb1e79e3c3cf1e7bcf01e3c1ef7aaaaaaaaaaabe8ff7679e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaad03fdd9e01ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae17f7678f783de079e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555583c78f783de7bc0f03cf79e3de0f3d5555555555555555555555678f1ef078f781e07aaaaaaab3c07bd55581ef5555555555555555555555555555555555d1fbb3df555).1
private def s183 : State := .scan 2142868203 3994771440 31 4
private def z183 : Certificate := (decode 4096 0x78f3c79ef1e78f0f3de7bdeaaaaaaaaaaafdf761ef1e7bc79e3c3cf7bd555555555557afbb1e1e3cf3d87bdd5fbb3c7879ef7aaaaaaaaaaab783c7bcf7aab0bf7603cf79ef5555667eecf1e1e7aaaaaaaab3c0f1e1e7bd55555679eaaac1e7aadeaaaaaaaaaaaac79e078f3de7bcf07aaaaab8bf760f0f3de7bcf0f555555556a7eecf3cf1e1e7bcf7bd55555556c7eec1e3c3cf79ef5555555679eaaaaaaaaab1e0f78f3c7879ef3deaaaaaaaaad0fdd83de3cf7aaaab3c3deab0f6f55555607bc79ef55556787bd563deaaaab079edeab7aaaaaab078f03de3d5567bdeaaacf555563c7bd5555555).1
private def s184 : State := .scan 1699516161 3195817152 43 4
private def z184 : Certificate := (decode 4096 0x3de3cf78f3c7879ef7aaaaaaaaaaaaf5f763c3c79ef0fd5fbb3c7879eaaaaaaaaaac3cf7879ef5697eecf1e1e7aaaaaaaaaac1e3de7bd5585fbb0f0f3deaaaf4fdd9e7aaaaacf03c787bd5555679eaaac1eb7aaaaaaaaab078f03debcbf767879ef3deaaabb3f7607879ef5555727eecf3d55555583cf1e1e7bd5555627eec1e3c3deaaaab3d5556781ef567aab0f6f5555555563c03c79e3c3deaaaaaaf0fdd9e1e78f0f7aaaaaab07bd5bd555560f0f3deaab0f6f555678f5bd55560787bd561edeaaacf3dbd5558f555555).1
private def s185 : State := .scan 73892007 133159048 23 5
private def z185 : Certificate := (decode 4096 0xf1ef3de78f1e3c3cf5556a7eec1e7bd5747eecf0f3deaab07bd5bd555555555570fbb78f3de78f079e3c3cf555555d1fbb783de3cf7aaaab3c3cf7aaac1e3deaab3c7aaaaaaaaaaaaaab1e79faaaaac7bede3cf03c1e1e7bcf79e1eaaaaaaaad4fddbc0f3c7879ef3def55555555591fbb3c3cf1e1e7bd555555583deadeaaaaaaaac78783de3deaaacf3dbd5556f3d5555583c3c3dbd55bd555bd55558f3c7bd5955555).1
private def s186 : State := .power 567 968 19 1 5
private def z186 : Certificate := (decode 4096 0xf67facf1ef79ef3c78f781e7aac8fdd9e1e7aab1ef55555555555c3eec79e3c78f0f3de3cf3d55555583de3cf55559e1e7aab7aaaaaaaacf1e3c0f0f7aacf5567aab3d55555555558f3de78f1ef1e78f747eec7bd5555555555a3eede7bde079ef3c7bc1e3c7bd55555555555558afeecf1e3d3fd5555570fbb8ff5581feaadbfacbf93f8fe0f3d9eaaccccfbf1fab37d5560f1eb7aaccf79e07bdeaacc7bd5555bd5667bcf1e3def5555bd59e3c3dbd5558f0f6f7adeaaac79bd5567bd9566f3d67bd9eb2b2aaaaab).1
private def s187 : State := .power 6062931 11292688 43 1 3
private def z187 : Certificate := (decode 4096 0x1e78f1e1e7bcf5555bd5555678f1e7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaaac2fdd9bc79ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaecfdd8f0f3c7879ef3de783d55555555555d1fbb378f3c7879ef7aaaaaab0787bd555663d55555555558f1ef79e3c3cf79ef3c1eaaaaaaaaaab63f763cf783deadeaaaaaab3079ef1e78f0f3deaaaaaaaab03f763cf78f7aaaaab7bcf78f3c7879eaaaaaaaac0fdd8f1e3deaacde3d555561e7bcf55558f1e3deaacc3d599eaaab1eaaaaab).1
private def s188 : State := .scan 6062931 11292688 41 4
private def z188 : Certificate := (decode 4096 0x1e3c7aab3c78f7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feedef07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feec79ef01e7bcf79e03cf1ef07bd55555555555555667eecf1e07bcf79e1eaaaaab3c7bdeab3def555555555555555559e3c7bde780f3c7bc1ef1e3cf1e3def555555555555555555757eec79ef078f0f3de7bcf07aaaaaaaaaaacf3d55555555563c7bc79e3c3cf79ef7aaaaaaaaac8fdd8f3de1edeaaaaade3cf787b7aaaaadeaaaaacdf3c780f3de3cf7aaaaaadeb378f1ecdeaab7aaaac0f5663d5555).1
private def s189 : State := .scan 218429379 418423808 53 3
private def z189 : Certificate := (decode 4096 0xf1ef1e79e7bcf79e03cf1ef07bdeaaaaaaaaaaaaabf3f760f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd9e3c0f79ef7aaab3c7bd5bd555555555555663de3cf1e3c3cf79ef3c07bd555555555557c7eec1e3c3cf79ef7aaaaaaaacf3d5555556f1e3c7879ef3de780f3cf555555555555589fbb37bcf1e1e7bcf79e07aaaaaaaaaaab63f763cf1e1e7bcf79eaaaaaaaac1e1e7bcf7aaaaaab301ef5566f55555555879e3cf1e1e7bcf79e0f55555555555747eec1e3c3cf79ef555555567aaaaab31e079e3c3deaaaaaac1ef56f556607bd5bd563cf59ef5558f3d6f5555555).1
private def s190 : State := .power 218429379 418423808 47 1 2
private def z190 : Certificate := (decode 4096 0x1e3c79e079ef3c7bc1e3c78f78f3de3d55555555555555555557cbfbb78f3c79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb0780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb3c781ef3de780f3c7bc7aaaaaaaaaaaacf1ef3c079e7aaaaaaaacf1e03deaaaab01eaadeaaaaaaaaaaaaaaaab1e3c0f03cf79e3de0f1e3deaaaaaaaaaaaaaaabc5fdd9bc78f3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555555bdfbb3783cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf763cf79e03cf1ef07bc78f3cf5555555555555555797eec7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf766079ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaecfdd9878f3de780f3cf5555555566f3de780f3d55555567bcf03d555607aacdeaaaaaaaaaaaaaaaab).1
private def s191 : State := .scan 8539064793 16385095936 43 3
private def z191 : Certificate := (decode 4096 0x1e3de3cf0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaad97f760f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555653fbb3c780f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555677eecf00f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb3c780f3c7bc1ef1e3cf3d555555555555555803cf1ef07bc78f3cf55555555555555600f1ef07bdeaaaaaac1ef07bd555561e3d561eadeaaaaaaaaaaaaaaaaaaaaad5f761ec5f763c7bc79e7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feec1e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf7678f0f3c7bcf01e78f783def555555555555678f01e78f78f5555555559e01edeaaaaaaaaaaaaaaaaaaaac78f78f3c1e7bcf79e03cf1ef07bd55555555555555667eec3c7879ef3de780f3cf555555555555589fbb3c7879ef7aaaaaaaaaaab78f3c0f1e1ef555559eaac3dbd555555555).1
private def s192 : State := .scan 187950861 361366016 59 3
private def z192 : Certificate := (decode 4096 0x3de3cf7879ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf7678f03de7bcf01e79eaaaaaaaaacf1ef3c1eaaaab3c787aaacf55555555555556f1e03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf766f1e7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaaac2fdd879ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f76603cf79ef3c079e3de3d5555555555555661e3cf79e0f5555566f3de781eaaaaacf79eb3deaaaaaaaaaaaaab0f3de1e7bcf79e03cf1ef07bc78f55555555555555557e7eecf1e1e78f79e1eaaaacf3dbd55555555555598f1e0f1e1e7bcf79e0f555555555559e3c1edeaaaaaab303c7879ef3de787aaaaaaaaaab3cf555663c1e1e7bd55556603deaacdeaab3ccf5555555).1
private def s193 : State := .scan 187950861 361366016 47 3
private def z193 : Certificate := (decode 4096 0x78f78f1ef0f556dbfbb378f78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f761e78f1ef07bcf781ef5555555555555f8feecc03de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaba1fdd98780f3c7bc1ef1e3cf1e3def5555555555555555adfbb3780f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb3de780f3c7bc1ef1e3cf3d555555555555555803cf1ef07bc78f3cf555555555555556603cf1ef07bdeaaaaaac1ef07bd5555663def5555555555555555555556afbb1e3de3cf783c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eecf1e07bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaaacf1ef3c079e3de0f7bd5555555555559e3c079e3de3d555555556781eaaaaaaaaaaaaaaaaab31f555).1
private def s194 : State := .scan 8081887023 15900104704 103 2
private def z194 : Certificate := (decode 4096 0xf78f1e78f1ef07bdeaaaaaaaaaaae47f767bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555623fbb03de3c79e3c7bdeaaaaaaaaab61fdd9bdef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd83de0f78f1e79eaaaaaaaaae07f76f1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd803c7bc1ef1e3deaaaaaaaaacf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaac1ef07bc78f555555558f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaac7bc1ef1e3cf1e3def55555555555607bd5560f78f1e79eaaaaaaab07bc78f3cf555556f1e3cf7aaaab1e3cf7aaac7bd555555555555555).1
private def s195 : State := .scan 315945397341 622633645568 95 2
private def z195 : Certificate := (decode 4096 0x79ef3c7bc1e3c78f78f3def5555555555555556ebfbb3cf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaae17f7679ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555558cfeec1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaf27f76007bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555555f0feec07bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaba1fdd8783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaab03de3c79e3c7bc1ef3de0781e7bd555555555555555555555581e3c79e3c7bc1ef3de07bd55555555555555561e3cf1e3de0f79ef03d555555555555556079e3c7bc1ef3de3d5555555555563cf03def556f55555555555555555555).1
private def s196 : State := .power 5079753 9509632 37 1 3
private def z196 : Certificate := (decode 4096 0xf78f63deaaaaccf3de3cf1e5faaaaaab83f766f1e7bc79e3c3cf1e78f1ef07bcf781e079ef3c7bc1e3c7bd55555555555555555555555557e3fbb3c7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555623fbb3c01e3de0f78f1e78f1ef07bcf781ef555555555555555555555678f783c3c79e7aaaaac0f3cf55560f7ab7aaaaaaaaaaaaaaaaaaaaaaaaab77ddbc79ef1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03fdd8f660f781ef555560bfbb303c78f783de7bdeaaaaaaaab89fddbcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f761e3cf1e3de0f79ef5555555555598feeccfd5555555555dbeecfaab).1
private def s197 : State := .power 163863 297176 31 2 4
private def z197 : Certificate := (decode 4096 0x1e781e3deaaac7878f3d556f555560f1eaab7aaaab1e7bcf3de3cf1e1e79e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f55555555555555555555555555555555753fbb3c3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f767801ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaae07f7678f783c3c79e3c7bc1ef7aaaaaaaaaaac0f3c78f7bd55555583cf55bd5555555555555555555555557efbb3c78f78f3de0f3d56f5555555555587b7acde0f5663c7bc79e07bd5bd56f555555559eaaab).1
private def s198 : State := .scan 163863 297176 31 5
private def z198 : Certificate := (decode 4096 0x5fc9fcf1fd981eadeacf31e3de3cf03deadeab7aaaaaaaad7e1faab3c78f78f3c3cf1e1e7bcf7aaaaaaaaac1e3c3deaaaab7aaaaab78f3c3deab7aaaaaaac7878f3c3cf1e1e7bcf7aaaaaaaaac1e3c3deaaaab7aaaaab378f03deab1ef5566f1eadeaaaaaab1e3de7aaacc7bc7aadef5555555583c0f3d558f7aaacf7aaaccfacf79e3c7bde78f0f3de7bcf07aaaaaaaaaaad8fdd8f3c3cf1e1ef55555560f7ab7aaaaaaaab1e3de3cf78f7aaaaac79eaab3dbd5555678f1eaab7aacdef678f1eaab1e1ef59bd555bd5bd555).1
private def s199 : State := .scan 204337161 392272320 59 3
private def z199 : Certificate := (decode 4096 0x3def1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd8f3cf3de7bcf01e78f783de3c7bd55555555555555557e7eec3c3cf79ef3c079e3de3d55555555555557a7eecf1e1e78f7ab7aaaaaaaaaaab378f0f3de7bcf01e78f783def555555555555556e7eecde1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaaaccfdd8f78f0f3de7bcf01e78f5555555555555627eec1e1e7bcf79e0f5555555555980f3de7bdeaaaaacc3c7b37aaaaaaaaaab1e0f3c7879ef3de787aaaaaaaaaaae8fdd83c7879ef3deaaaaaaacf5559bc79e3c3cf7bd55555583c3deaaab31eaaab1e3d9bd5bd55555).1
private def s200 : State := .scan 4752027 8915280 41 4
private def z200 : Certificate := (decode 4096 0x3def1e7bc3c79ef1eaaaad83fdd9e3c3cf3c78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f76781ef1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaaaae87f767803c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaacf1ef07878f3cf5555581e7bd556f55555555555555555555555576fbb3cc78f78f3cf79e03cf1ef07bc78f3cf555555555555555595fbb0f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f7678f0f3c7bcf0f5555679edeaaaaaaaaaaaac79e078f0f3de7bcf0f5555555555679eaaac1eb7aaaaaaaaaacc7bd599e78f78f3c78f783de7bc0f03cf79e3de0f1e3c7bc7bd55555555555555555555555555653fbb03de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f7678f0f3c7bcf01e78f783de3c79ef5555555555555555678f01e78f783de3c7aaaaaaaaaaaaab3c01e3deaab7aaaaaaaaaaaaaaaaaaab17dd98f1f55559e3c7bc79e07bd5bd56f555555598f01e787bd561edeaaaab3d59bc79e6f555bd55555).1
private def s201 : State := .scan 175824999 338780640 61 3
private def z201 : Certificate := (decode 4096 0xf1e1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaac47f766f1e0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd8f01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf7661e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd9878f3de780f3c7bc1ef55555555555566f3de780f3c7bc7aaaaaaaaaab3de780f3c7aaaaaaac01e79eaaaaacc0f55555555555555558f1e0f3de7bcf01e78f783def555555555555556e7eecf1e1e78f7bd567bdeaaaaaaaaab378f07879ef3de783d5555555556603cf79ef7aaaaab30f1ecdeaaaaab07879eaaaacc7bd5555555).1
private def s202 : State := .scan 7560474957 14906348160 79 2
private def z202 : Certificate := (decode 4096 0x1e3c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad11ff7678f0f3de1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd9ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac17f76780f3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd8f1e3deaaad47f7663de0f78f1e78f1ef07bcf781e079ef555555555555555555563c79e3c7bc1ef3de07bd555555555555560f1e3de0f79ef03d55555555555678f1ef3d55555555555555555555555555).1
private def s203 : State := .scan 147312837 285288960 79 3
private def z203 : Certificate := (decode 4096 0xf07bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaae07f76603cf1ef07bc78f3c78f7bd555555555555555edfbb30f1e7bcf01e78f783de3c79ef555555555555555559bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaacf79e03cf1ef07bdeaaaaaaaaaab0079e3de0f7bd5555555556603cf1ef55587acdeaaaaaaaaaaaaac1e1e78f79e03cf1ef07bc78f5555555555555559e3c079e3de0f7aaaaaaaaaab3c03dbd55555555555980f3c7bcf01e78f78f5555555555678f01e78f7aaaaaaab3c1eaaaaaaaacc3c1ef3c1eaaaab3c787aaadeaacde7bcf59ef5559ef3d655555555).1
private def s204 : State := .scan 147312837 285288960 71 3
private def z204 : Certificate := (decode 4096 0xf7b0dfdd80f79ef03c0f5555555557b3fbb3c7879e0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaf6fdd9e780f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555f5fbb3c01e3de0f78f1ef555555555678f7bd555555555555555559bc7bc78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad27f761e3cf1e3de0f79ef1eaaaaaaaaaaaacc7f7661ef07bc78f3c78f783def55555555555555783fbb30f00f3c7bc1ef1e3cf3d5555555555555cdfbb37bc079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaabebf767bcf01e78f783de3c79e7aaaaaaaaaaaaaaab0079e3de0f78f1eaaaaaaaaaaaacc079e3de0f7bd55555583deab31eaaaaaaaaaaaaaaab1f55).1
private def s205 : State := .scan 6334451991 12552714240 163 2
private def z205 : Certificate := (decode 4096 0x783c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1ef5555555555555555555555555555555555555555555555555555555555555555555555555827fbb3c78f783c3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555555555555555555555555556bbfbb3cf783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555555555555b6feec079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f76079e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f5555555555555555555555555555555555559e3c0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3de0f783c079ef3c3d555555555556781e03cf79e7aaaaaaaaab0f55555555555555555555555555555555).1
private def s206 : State := .scan 147312837 285288960 43 3
private def z206 : Certificate := (decode 4096 0xf79e03cf1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab367fdd9e3de0f7bc7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7cff763de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3def555555555555555555555555555555555555555555555555555555555555555555555555555555769feec3f5555555555555757eecf1e7bcf79e03cf1ef07bc1ef5a6feec0f3deaacd7f7678f1ef078f781ef555559e03deaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaecfdd98f1ef3de3cf1e1e781ef3de0781e7bd55555555555acfeecf3c78f783de7bc0f03cf7aaaaaaaaaaaaaaab49fdd9e01e0f78f1e78f1ef07bcf781ef555555555555555555643fbb3c7bc1e1e3cf1e3de0f79ef7aaaaaaaaaaaab03cf1e3de0f79ef555555555560f1e3def555559e7aaaaaaaaaaaaaaaaaaaaaaaaaac0fdd9bc79f5555555).1
private def s207 : State := .scan 5450574969 10840980480 379 2
private def z207 : Certificate := (decode 4096 0x3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd55555555555555555555555555555555555555555555555555555555555555555555678f03c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c01ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0781ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef078f0f3de781e1e7879e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07bcf03c3cf0f3c781ef0078f078f7aaaaaaaaaaaaaaaaaaaaaaaaaaacf79e0781e1e78f03de00f7aaaaaaaaaaaaaacf03c781ef03d55555555678f03d55555555555555555555555555555555555).1
private def s208 : State := .scan 5450574969 10840980480 313 2
private def z208 : Certificate := (decode 4096 0xf78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2aff7678079e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d17fbb0f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c17fbb07bcf1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f555555555555555555555555555555555555555555555555555555555555555555555555555563c7d5555555555555555).1
private def s209 : State := .scan 4752027 8915280 31 4
private def z209 : Certificate := (decode 4096 0xf1e7bcf1e3def5555555598f783de7bc0f03cf0f3de780f3de79eaaaaaaaaaaf95ff7678f1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae99ff760f1e3c7bc1ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd55555555555555555555555555555555555555555555555555555555555555555555555555555680ffbb3cf3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555563dfeec1e03cf9fd55555555555555555555555555555555733fbb3c7bc1ef1e3cf1e3de0f79ef03cf55555555555555555555703fbb31fd5560f79e3deaaaaccf79e3c3cf79ef3c03c0f3de78f783cf555555555558afeecf1ef079e3c7bc1ef3de0781e7bcf1ef0f55555555555555555555693fbb079e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaabf1fdd8f3c78f783c7bc0f03d55555559e03c0f55555580f6f5555555555555555555555555555555556c7eecdef797eab43f7678f1ef7df7f763cf7878f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feecf1e1e78f79e03cf1ef07bdeaaaaaaaaaaaacf1e03cf1ef07bd55555555559e01edeaaaaaaaaaaaaaaaaaccfd5555567d55).1
private def s210 : State := .scan 5925777669 11388973024 47 3
private def z210 : Certificate := (decode 4096 0x1f57ddbc7bc79ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac17f761e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feecf1e1e78f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf7678f01e78f783de3c79e7aaaaaaaaaaaaaaab3c01e3de0f7aaaaaacf1eaaaaaaaaaaaaaaaaaaaab97dd8f31ef7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feec79e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafdd879ef3de780f3c7bc1ef1e3d5555555555555555f9fbb3c7879e3de787aaaab3cf6f5555555555555bc79e7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf7603cf79ef3c079e3de0f7aaaaaaaaaaaaaaaccfdd9e3c0f79ef3c3d55555678f7bd567bdeaaaaaaaaaaaac79e078f0f3de7bdeaaaaaaab3cf55560f5bd55555555).1
private def s211 : State := .scan 5098924971 9835931248 59 3
private def z211 : Certificate := (decode 4096 0x7bc78f0f5555689feec79ef0f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaab91fdd9e3c3cf1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab3c780f3c7bc1ef1e3deaaaaaaaaaaaaab3c01e3deaab7aaaaaaaaaaaaaaaaab78f3de1ef07bc78f3c78f783de7bc0f03cf79e3def55555555555555555555555555783fbb3c781ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd9e3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaacf1e03cf1ef07bdeaaaaaaaaaab0079e3de0f7aaaaaaaaab0079eab3d555555555555555558f3de0f1e07bcf79e1eaaaaab3c7bdeab3def555555559e3d5555555).1
private def s212 : State := .scan 219253773753 432780974912 127 2
private def z212 : Certificate := (decode 4096 0x7bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555773fbb1e0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaae67f760f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555653fbb3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd80f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f761e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555560f1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaacf1e3c0f79ef03c0f3deaaaaaaaaaaab03cf781ef5555563de07bd55556780f7aaab0f55555555555555555555).1
private def s213 : State := .scan 137808783 258840296 37 4
private def z213 : Certificate := (decode 4096 0x3cf79e78f0f3c1e03cf79e7aaaaaaaab70ff7678f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaf77f761e3de0f1e3c7bc79ef0783d5555555555555555569bfbb02fd555555555555d1fbb3de7bc79e3c3cf07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaabd9fdd9e1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f555555555555555555555555555555555793fbb3c03c1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb3c7bc1e1e3cf1e3de0f79ef1eaaaaaaaaaaaaac0f3c78f783de7bd555555555583c78f7bd5555679eaaaaaaaaaaaaaaaaaaaaaaaaab03f763cc3f5555563c7bd9beec79eaaab31e3c7aaaacfac1ef558f1ef1e787879ef3de780f3cf555555555555727eec1e3c3cf79ef3c1eaaaaaaaaaab3cf55555563cf03c787bd55556f55bd55555561ecc7bc79e1e7bd5561edeaaaab1e7bd5558f5bd555555).1
private def s214 : State := .scan 4272072273 8282889472 73 3
private def z214 : Certificate := (decode 4096 0x3c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaba5fdd9e3c1e0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fdd9e3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eecf079e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd8079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eec01e3de0f78f1e79eaaaaaaaaaab07bc1ef1e3cf7aaaaaaaaab0f07bc78f7aaaaaaac0f78f1ef555555607bd6f7aaaaaaaaaaaaaaaaaaaac1e3c079e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf7679e03cf1ef07bc78f3c78f783def555555555555555555557d7eecf1e03cf1ef07bc78f3cf555555555555555600f3c7bc1ef1e3cf3d55555555555555803c7bc1ef7aaaaaab07bc1ef55555878f5587ab7aaaaaaaaaaaaaaab3c781e3de780f3c7bc1ef5555555555559e3c079e3deaaaaaaacf03d555555678f1e03deaaaab01eaadeaab3c07aadeacf5555555555).1
private def s215 : State := .scan 4272072273 8282889472 47 3
private def z215 : Certificate := (decode 4096 0x7bde7bcf01e78f783de0f3def55621feec3c78f78f3deaaaaaaff7f7678f1ef078781e7bcf1ef079eaaaaaaaaaaab65fdd9e03c0f3de78f783cf5555555555555580079ef3c7bc1ef55555555556079e3c7bdeaaacf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8bf763c7bde3cf1e1e7879ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaacd7f7679ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaae17f7678078f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef5555555555555555555555555555555763fbb3c7bc1e1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f7aaaaaaaaaaaaaac1e3c7bc1ef3de07bd5555555555559e3c7bcf5555555555555555555555555555687eede3cf7d555555).1
private def s216 : State := .scan 3768849 7132224 59 4
private def z216 : Certificate := (decode 4096 0xf3c1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf761ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf7678f0f3c7bcf01ef555555678f07aaab7aaaaaaaaaaaab1e783c7879ef3de780f3cf555555555555589fbb3c7879ef7aaaaaaaac1e7aadeaaaaacde3c3c3cf79ef3c079e3de3d55555555555557a7eec1e3c3cf79ef3c07bd5555555555559e3c3cf555555566f1e78f0f3de7bcf03d5555555555583c3cf79ef3c3d555555555980f3de7bd5555661e7bd55555558f07879ef3deaaaaaacc07bd559bd556799eaaaaaac78078f0f3deaaaaab3d55bd66f1e7bd5bd56f5555).1
private def s217 : State := .scan 162060507 313817856 79 3
private def z217 : Certificate := (decode 4096 0x1e3c7bc1ef1e3cf1e3def555555555555580feecc03cf1ef07bc78f3cf5555555555555adfbb30f1e7bcf01e78f783de3c7bd55555555555555566f3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab3de780f3c7bc1ef7aaaaaaaaaaac01e78f783deaaaaaaaaacc079e7aac3d66f555555555555560f0f3c7bcf01e78f783def555555555555678f01e78f783deaaaaaaaaaacf00f6f555555555556603cf1ef3c079e3de3d55555555559e3c079e7aaaaaab3c1eaaaaaaaacc3c1ef3c1eaaaab3c787aaadeaacde7bcf59ef5559ef3d655555555).1
private def s218 : State := .scan 9885690927 19456707072 73 2
private def z218 : Certificate := (decode 4096 0x1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e783d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555665feec78f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf0ff7678f0f0f3d5c4feecdef1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec7f767bc7bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555555f0feec07bc78f3deaaaaaaba1fdd980f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555560f783deaaaab31ef07bc78f3cf5555581e79eaaac1ef56f55555555555555555555555).1
private def s219 : State := .scan 162060507 313817856 61 3
private def z219 : Certificate := (decode 4096 0xf1e79faaac783ddafeec3c1ef3de07bd5555555733fbb3c7879e079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaab5bf7678f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaaacf0078f783de3c7bd5555555559e3def5555555555555555566f1ef3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f760f1e78f1ef07bcf7aaaaaaaaaaabd1fdd983de0f78f1e78f1ef7aaaaaaaaaaaad07f7661e00f3c7bc1ef1e3cf7aaaaaaaaaaaaab1bf766f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaac01e78f783def5555555555980f3c7bc1ef55555587acc7aaaaaaaaaaaaaaaac7d5555).1
private def s220 : State := .scan 3768849 7132224 43 4
private def z220 : Certificate := (decode 4096 0x1e3deaab33c79ef3de780f3c7bc1ef07bd7ebfbb007aab95fdd9e3c7bc1e3de07aaaab3c07aaacf555555555555555555555555555767eecc78f79ef1e78f0f3cf07bcf781e07aaaaaaaaaab99fdd9e3c78f783de7bc0f7aaaaaaaaaaaae27f767807bc1ef1e3cf1e3de0f79ef03d555555555555555555e0feecf1ef07878f3c78f783def5555555555581e78f1ef7aaaaaab078f1ef7aaaaacf3d5555555555555555555555555607eeccfd55559e3c7bc79e0f1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9e3c3cf1ef3c079e3de0f7bd5555555555559e3c079e3de0f7aaaaaaaaaab3c03dbd555555555555560f1e1e78f79e03cf1ef5555555559e3c079e7aaaaaab3c1eaaaaaaaaaab3c7879ef5555555555555598f1f5555).1
private def s221 : State := .scan 6335435169 12288821952 61 3
private def z221 : Certificate := (decode 4096 0xf7bc79e3c3cf01e7bcf1ef079eaaaaaaaaaae57f7679ef3de0781e7bcf1ef07bd555555555555555bcfeecf0078f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaacc7f7678f783c3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03deaaaaaaaaaaaaab1e78f1ef3d5555555555555555555555555555a1fbb1e783de78f783cf555555586feecf1e1e79ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd9e79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaaadefdd9e00f1ef07bc78f3c78f7bd5555555555555678f783c3c7aaacf5555555555555555555560f1e1e781e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb3cf01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf767803c7bc1ef1e3deaaaaaaaaacf1ef7aaaaaaaaaaaaaaab3c7879e3c780f3cf5555556783d5555678f5bd555555555555).1
private def s222 : State := .scan 139447413 271024512 83 3
private def z222 : Certificate := (decode 4096 0xf0f3c7bc78f3cf55555588feecf3de0f78f1e79eaaaaaaaaf07f767803c7bc1ef1e3cf7aaaaaaaaaab3c7bc1e7b3d555555555555555556603cf3c7bc1ef1e3cf7aaaaaaaaab01fdd9e1e78f783de3c79ef55555555555677eecf0078f783de3c7aaaaaaaaacf1ef07bdeaaaaaaaaaaaaaaab30f0780f3c7bc1ef7aaaaaaaaaab6bf7678f01e78f783deaaaaaaaaaacf0078f7aaacf1eaaaaaaaab379ef3c079e3de0f78f1e7bd55555555555555600f3c7bd555555980f3c7bc1ef5555559eaaaaaab3de00f3c7bd555555980f3c7bd556f55555801edeaaab33d55555555).1
private def s223 : State := .scan 8506292193 16803519744 103 2
private def z223 : Certificate := (decode 4096 0x1e78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac73fdd9ef3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae63fdd9e03cf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555555dafeecf1ef07bde3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba9fdd8f78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555a4feec1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555559e3c7bc1e3de0781e7bcf1ef7aaaaaaaaaaaab3c0781e7bcf1ef55555555556001e7bd5555bd555555555555555555555555555).1
private def s224 : State := .scan 139447413 271024512 59 3
private def z224 : Certificate := (decode 4096 0xf3c3cf79ef3c079e3de0f1ec97f761e7bdeabf9fdd80f79ef7aaaaf67f7678f1ef3d555555555555555555555555a9fbb379e3c3cf3f555557c7eec78f1e78f0f3de78f79ef7aaaee7f767801e3cf1e3def55555557a3fbb3c7bc1e1e3cf3d55556079e7aaab07bd5bd555555555555555555555559bc79e3c3c3cf5713fbb37bc79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb1fdd9ef1ef1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555557c3fbb01ef7aaae87f76603cf1ef07bc78f3c78f783de7bc0f55555555555555555555583deab31ef07878f3cf555558f07bd5bd5555555555555555555559f555555).1
private def s225 : State := .scan 5996238759 11925078528 353 2
private def z225 : Certificate := (decode 4096 0x1e3c3c783c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd5555555555555555555555555555555555555555555555555559e00f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc7bd55555555555555555555555555555555555555583de0f1e1e7bcf03c3cf0f3c781ef0078f07bd55555555555555555555555555555678f03de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaacf03c0f0f3c783d55555556781e3cf5556f5555555555555555555555555555555555555).1
private def s226 : State := .scan 5996238759 11925078528 283 2
private def z226 : Certificate := (decode 4096 0x7879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d5555555555555555555555555555555555555555555555555555555555555555555555555555555559b7fbb0780f3cf07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557a5feecf00f1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7cff76079e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad73fdd83de7d55555555555555555).1
private def s227 : State := .scan 116834319 228231168 103 3
private def z227 : Certificate := (decode 4096 0x79ef781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd9e03de3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555693fbb3c7bc1e1e3cf1e3de0f79ef03c0f3de78f7bd55555555555555555555556079e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaab078f1ef07bcf781e07aaaaaaaaaaaaaaacf1e3de0f1ef567aaaaaaaaaaaaaaaaaaaaaaab3de780f1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f7678f783c3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03deaaaaaaaaaaaaab078f1ef07bcf781eaaaaaaaaaaab3c78f79eaaaaaaaaaaaaaaaaaab0079eaaaacc079e3de0f0f1e78f1ef7aaaaaaaac0f3cf55560f3d56f555555555678f783c7acf5555555555555).1
private def s228 : State := .scan 9229911201 18258493440 109 2
private def z228 : Certificate := (decode 4096 0xf3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c783d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f83feecf01e078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf8ff7678f783def3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef555555555555555555555555555555555555555555555555c6feec781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555556cbfbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaab03cf79e3c0f3d555bd555555555555555555555555555555555).1
private def s229 : State := .scan 8528905287 16889106432 151 2
private def z229 : Certificate := (decode 4096 0xf0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea3fdd8f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad43fdd878f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555681feecf1e3de0f3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac57f76781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555555555555555555564bfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555581e7bcf1e078f1e3de3cf783c07bd555555555555555560f1e3c7bc1ef7aacf79555555555555555555555555555555555).1
private def s230 : State := .power 3768849 7132224 31 1 3
private def z230 : Certificate := (decode 4096 0x79e3deaae9f766f3c78f3c79e3c7bcf5555555663fbb378f1ef3c079e3de0f78f1e7aaaaaaaaaaaaaaacafdd9bdef3de780f3c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555db7fbb3c7bc1f7eaaaaaaaaaaaae2fdd8f0f3de79e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7e7fdd9e7eaaaaccfdd8f0f3de7bcf01e78f783deaaaaaaaaaaaaaaaf4fdd980f3de7bcf01e78f783de7aaaaaaaaaaaaaaaab30f1e7bcf01e78f787aaaaaaaaaaab37d5555555555555564fbb).1
private def s231 : State := .scan 3169602009 6212167104 103 3
private def z231 : Certificate := (decode 4096 0x1ef3c079e3de0f787b07bd7ebfbb3c78f783c7bc0f7aaaaacf01ef555607bd5555555555555555555555555559e3c079e3de0f3cf79ef555bafeec3c0f3deaaaac57f7600f03d55555e2feecf1e3de0f1ef03d55559e03d5561eaaaaaaaaaaaaaaaaaaaaaaaacf0078f783cf1ef07bcf781ef5555555555d4feec1e3c7bc1ef3de07bd55555555555713fbb078f1ef07bcf781ef555555555555678f1ef078f7bd5679edeaaaaaaaaaaaaaaaaaacf1ef0780f3c78f783de7bdeaaaaaaaaaab078f1ef07bcf7bd5555555559e3c7bcf55555555601e3c7bc1ef3deaaaaaaaab3c7aaaac1e3d55bd555555555555555).1
private def s232 : State := .scan 3727391661 7230886432 61 3
private def z232 : Certificate := (decode 4096 0xf7bc79e3c1e3c78f78f3de0f01e7bcf3d555555555555555559efeecf0f3de78f783c78f1ef1e7bc1e03cf79ef55555555555555555555555559afeecf3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaae17f7678078f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef5555555555555555555555555555555763fbb3c783de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feec1e1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f03d555555555555555583c78f783de7bc0f7aaaaaaaaaaaab3c78f03de7bd55559eaaaaaaaaaaaaaaaaaaaaaaaaaaaad0fdd8f3c3cf1e0f1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab51fdd9e783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f7678f1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb3c01e3de0f78f1e78f1ef7aaaaaaaaaaaaaacf1e07bc78f3cf5555555583c3c7aaacf5555555555555555555563cf1e078f79e03cf1ef07bdeaaaaaaaaaaaacf1e03cf1ef07bd55555555559e01edeaaaaaaab3c78f01e78f7aaaaaaab3c0f55555678f5bd555555555555).1
private def s233 : State := .scan 3207290499 6244856464 61 3
private def z233 : Certificate := (decode 4096 0x79e7bcf79e03cf1ef07878f1ef1e7bdeaaaaaaabbdfdd87bc1e3c78f78f3def555555555556dbfbb07bcf1ef078f1e3de3cf7aaaaaaaaaaaaaabf5fdd9e3c79e0781e7bcf1ef078f1ef555555555555555568bfbb078f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef079eaaaaaaaaaaaaab000f3de78f783deaaaaaaaaaac03de78f783deaaaaaaacf79e3cf6f5555555555555555555555555555555555555b9fbb1e7bc79e3c0f0f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9e3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd9e00f1ef07bc78f3c78f783de7bd55555555555555555678f03de3c79e7aaaaaaaac1e1e3cf7aaaab03deab1ef555555555555555559e3c79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb3c01e3de0f78f1e79eaaaaaaaaaab3c781ef1e3cf7aaaaaaab079edeaaaaaaaaaaaacf1e00f1ef07bc78f3deaaaaaaaaaacf1e07bdeaaac1ef7aaaaaaaaaaacf0078f556f55555555555555555).1
private def s234 : State := .scan 2687189337 5258826496 109 3
private def z234 : Certificate := (decode 4096 0x3c03c0f3de78f783cf555555555558afeecf1e0f79ef03c0f3de78f783cf555555555555555557b3fbb079e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555a4feec1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaafc7f760f1e3de0f79ef03c0f3de78f7bd5555555555555555555678f1e07bcf781e079ef55555555555583c7bc0f03d55555559e03c0f55555580f67aaaaaaaaaaaaaaaaaaaaaaaaaab3c01e3cf78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaae47f760f0f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaab078f1ef07bcf781e07aaaaaaaaaaaaaaacf1e3c0f79ef1eaaaaab078f7ab3d555555555555555559e3c0f0f1e78f1ef07bcf781ef5555555555555556079e3c7bc1ef3de07aaaaaaaaaaaaab078f1ef07bcf78f5555555555678f1e7b7aaaaaaaaaaac1e03cf1e3de0f79ef555555555560f1e3def555559e3d555558079eab3cf55560f3d56f55555555555555).1
private def s235 : State := .scan 2687189337 5258826496 97 3
private def z235 : Certificate := (decode 4096 0x1ef3de7803deb10ff7678f3c7bc1e7aaaaabcdfdd83c1e079ef3c7bc1e7aaaaaaaaaaaaba5fdd83de0781e7bcf1ef079eaaaaaaaaaaaaaab05fdd81ef3de0781e7bcf1ef07bd55555555555555559cfeecf1e3c0f79ef03c0f3de78f7bd55555555555555583de780f03cf79ef55555555580079ef5555607bd5555555555555555555555555555555678f79e00f783c78f7aaaaaaaeb7f7678f0781e7bcf1ef079eaaaaaaaaaaaae97f760f03de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaab59fdd81ef07bcf781e079ef3c7bc1ef55555555555555555556d3fbb03c7bc1ef3de0781e7bcf1ef0f55555555555555555555e4feecf1e3c0f79ef03c0f3de78f7aaaaaaaaaaaaaaac1e3de0781e7bd555555556780f03cf7aaaaaaab000f5559eaaaaaaaaaaaaaaaaaaaaaaaaaaab3df555).1
private def s236 : State := .power 163863 297176 23 2 4
private def z236 : Certificate := (decode 4096 0x3c7bde3c7bc79ef1ef555555556cfbb1e7bcf1e3de3cf78f7aaaaaaaaaaacf1e3c79ef1eab43f763cf0f563d55555555678f1e1e79edeaaadeaaaaaaaaab1e3de3cf7aaaab57dd9bde3c7bc79ef1e78f783de3c79e3c7bc1ef3de0781e7bcf1eaaaaaaaaaaaaaaaaaaaaaaaaaaaab3bf763cf1e2fd555555555555b3eec79ef3c78f3f5555558f3c78f7bd555559bcf1e3df555560f3d5598f31ef1e7879e3c0f79ef3c3d55555678f7ab3def55555555563cf7aaaaaadeaaaaaaaaab).1
private def s237 : State := .scan 163863 297176 23 5
private def z237 : Certificate := (decode 4096 0x19fe3c78f78f3def1e3cf1e3de0f79ef03cf5555555555555555a8feec3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555603fbb3c7879e9feaaaaaaaaaaaaaf9f7671fe0f7bd5667bcf783de7bc0f03cf79e3c3cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f5555555555555555555555555555555555555555555555d93feec1e3c78f780f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabaeff76787faaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd9e3cdfd555559ef78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaac07f7678f1ebfaaaaace7f555558f78f3de78f1ef1e7aaaaaaaaaac1e3dd1fbb3c78f0f7aadeaaaaaacf1e3c787bd563cf7aaaaaaab3c78f7aaaaaaaade3cf79e3c7bdeaaaaaaab1ef3c7bc1eaaaaae37f767bcf3c7bc1ef1e3cf1e3de0f79ef03c0f3de78f3dbd55555555555555555555555555555ddfbb0feaaab2fd567edf55).1
private def s238 : State := .scan 227277981 439820480 79 3
private def z238 : Certificate := (decode 4096 0x79e0f01e78f783def55555555556d7eecc1ef3de780f3c7bc1ef555555555555717eecf79ef3c079e3de0f78f1e7bd5555555555555555563cf79e03cf1ef555555555663de780f3c7bd5555555567bcf01e78f783def55555555555563cf01e79eaaaaaab379e03cf1ef1eaaaaaaaab007bd5556603dedeaaaaaaaaaaaacf007bcf79e03cf1ef5555555555678f79e03cf3d5555555678f01ef555559eaaaaab303c7bcf07aaaaacf3dbd5558f3de783d555559bcf79e1eaaaac79e1eaaacdef67bd555583de787aaaab3cf6f55663def558f7acdef67aab1ef59bd5555555).1
private def s239 : State := .scan 3113397 5943520 71 4
private def z239 : Certificate := (decode 4096 0x79e3c7bdeaaaaafc7f7678f003cf1ef07bc78f3cf5555555555555737eecf1e03cf1ef07bc78f3deaaaaaaaaaaaaaadafdd9e3c079e3de0f78f1e7bd5555555555555567803c7bc1ef55555583de3d55587b7bd555555555555555560f1e07bcf01e78f783de3c79ef5555555555555555e5fbb3c7bcf01e78f783de3c7bd5555555555555559e3c079e3de0f7bd555555555567803cf559eaaaaaaaaaaaab3c781e3de780f7aaaaaab3c783d555bd5559e3cf6f55bd55555555981e3c3cf1ef3c079e3de0f7bd5555555555559e3c079e3de0f7aaaaaaaaaab3c03dbd5555555555559e3c3cf1ef7aadeaaaaaaab1f563cf007bcf79e03deaaaaaaab3c7bcf07aaaaacf3dbd55555981e3deacf7bd5558f3def5566f3def558f66f55583deadeb379eb7aaaaaab3c01eb7aab33d55555).1
private def s240 : State := .scan 189917217 368498240 97 3
private def z240 : Certificate := (decode 4096 0x1e3de780f3c7bd55555555678f01e78f7aaaaaaab3c03dbd555555563cf79e03cf1ef55555555566f3de780f3c7bc1ef1e3d5555555555555563cf01e79eaaaaaab379e03cf1ef07bd5555555555803deaaab301ef6f5555555583de780f3c7bd55555555678f01e79eaaaaaacf03d55555663c780f3cf5555556781eaaaaac79e03deaaaaacde780f3c7bd555555580f556607aaaaab0780f7aaaaadeb3780f55660f55567995555).1
private def s241 : State := .scan 189917217 368498240 79 3
private def z241 : Certificate := (decode 4096 0x1e7878f3deaabb1fdd983de0f7bd555783fbb3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd878f783deaaaaafefdd99e78f783deaaaaab7bf7679e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb03cf1ef1eaaaaabdbf766f03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf7600f3c7bd555555980f3c7bc1ef1e3cf7aaaaaaaaaab3c7bc1ef1e3cf7aaaaaaaaab1ef07bdeaaab783def555607b7aaaaaaaaaaaaaaaaaacf0003cf1ef07bdeaaaaaaaaac6fdd9e7bcf01e78f783deaaaaaaaaaab2bf7678f01e78f783deaaaaaaaaaacf0078f7aaac1ef558f555555555555987d5555).1
private def s242 : State := .scan 13863956841 27268869760 79 2
private def z242 : Certificate := (decode 4096 0xf078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac77f7678f01ef56e3fbb3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd8f7bd723fbb30f7bd57c3fbb0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb1ef07bd555e0feecde3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555c0feec3c7bc7aaaafefdd9807b3c7bc1ef1e3cf1e3de0f7bd5555555555555555678f783de3c79e3c7bdeaaaaaaaaaaaab1ef07bc78f3cf555555556f07bc78f3cf5555555581e3c79ef55555bc0f56f55555555555555555555).1
private def s243 : State := .power 3113397 5943520 61 1 3
private def z243 : Certificate := (decode 4096 0x3cf0f3c7879e7bc78f3c78f7bd55555555c8feecf3de0f78f1e78f1ef7aaaaaaaaaaabc1fdd9e00f1ef07bc78f3cf555555555559e3de0f781ef558f7aaaaaaaaaaaaaaaaaaaaaaac1e3c3cf1e3de0f78f1e78f1ef7aaaaaaaaaaaaabfbf76783cf1ef07bc78f3cf5555555555557b7eecf0078f783de3c79ef5555555555678f787aaaaaaaaaaaaaaaaacf1e1e78f1e03cf1ef1eaaaaaaaab3c03dbd5555559e3c1eaaadeaaaaaaaaaaaac78f1e78f03c7bdeaab29fdd9e3c79e7aaaacc7f76783de3c79e7aaaaaaad87f767803c7bc1ef1e3cf7aaaaaaaaaab07bc1ef1e3cf7aaaaaaaaab0f07bc78f7aaaaaaac0f78f1ef555555607bd6f3d55555555555555555555661e78f0f3c7bc78f3cf55555588feecf3de0f78f1e79eaaaaaaaaf07f767803c7bc1ef1e3deaaaaaaaaacf1ef07bdeaaaaaaaaaaaaaaaaaaab0fd58faaaab).1
private def s244 : State := .scan 183690423 356611200 79 3
private def z244 : Certificate := (decode 4096 0x79e1ecc3c783def555643fbb378f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaab81fdd9ef3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd81e78f7aaaabdbf76603cf1ef07bc78f3cf555555555559e3de0f7bd5555555555555555559e03cf00f3c7bc1ef7aaaaaaaaab1bf7678f01e78f783deaaaaaaaaaacf0078f7aaadeaaaaaaaaab30f07bcf01e78f7aaaaaaaaacf1e03cf3d5555559e01edeaaaaaab379ef3c079e3de0f7aaaaaaaaaab01eaacc07bdbd5555559ef01eaacc0f55559e6f555555555).1
private def s245 : State := .scan 183690423 356611200 61 3
private def z245 : Certificate := (decode 4096 0x3c79e3c3cf79e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555555555555555555701feecf7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc3d555555555555555555555555555555555555555555555555571bfbb3c079ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555557d3fbb3c7bc1ef03cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef5555555555555555555678f1ef078f781eaaaacf0f56f5555555555555555555555555555555647eec78f1e78f0f3c7bc9fdd9e3c79e7aaaacc7f767803c7bc1ef1e3cf7aaaaaaaaaab3c7bc1ef3d5555555555555555555566f1ef783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f78f55555555555555555555555555555555555555555555555555555555555555e87fbb3c78787bf1fdd9bcf1e78f1ef07bcf781e079ef3c7bc1e3c7bd55555555555555555555555555598feecf787bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd8f1eac87f76603cf1ef07bc78f3c78f783de7bc0f5555555555555555555559e3de0f781e7bd5560f7ab7aaaaaaaaaaaaaaaaaaaaaaac7d5555).1
private def s246 : State := .scan 10837734957 21046004320 73 3
private def z246 : Certificate := (decode 4096 0x1e78f07bc1ef3def55555633fbb3c79e3c7bc1ef3deaaaaaaaaafc7f7679ef1e3cf1e3de0f7bd55555555555c8feecf0078f783de3c79e7aaaaaaaaaaac1ef07bc78f3cf55555555558783de3c79e7aaaaaaaab03de3c79e7aaaaaaaac0f1e3cf7aaaaade079ef55587b7aaaaaaaaaaaaaaaaaaaaaaac1e3c1e3c79e3c7bc1ef3deaaaaaaaaaaab51fdd9e783de3c79e3c7bdeaaaaaaaaaab21fdd9e3c7bc1ef1e3cf1e3def55555555555557f7eecf0078f783de3c79e7aaaaaaaaaaac1ef07bc78f3cf55555555558783de3c79ef5555555581ef1e3cf7aaaaaaab03c78f7aaaade7aaaaaaaaaaaaaaaaaaacf1e078f79e03cf1ef07bc78f3cf555555555555555559e3c079e3de0f78f1e7bd5555555555555567803c7bc7aaaab3c7aaaaaaaaaacf1e3c079e3de0f7bd555555555567803cf559eaaaaaab3c7807b7aaaaacf5555555555).1
private def s247 : State := .scan 8745532173 17016297760 73 3
private def z247 : Certificate := (decode 4096 0xf3c7879ef3c7be5fdd9e00f1e3de0f79ef55555555713fbb3c79ef1e3cf1e3def55555555723fbb07bc0f3cf55560f3d5679eaaaaaaaaaaaaaaaaaaaaaaaac1e3c3cf1ef3de07aaaaabb9fdd9e78f783de7bdeaaaaaaba9fdd9e001ef1e3cf1e3def5555555555743fbb3c781ef1e3cf3d555555560f78f079eab3cf555555555555555555555559e3c0f0f783de3c79e3c7bdeaaaaaaaaaaaae07f767879e3de0f78f1e78f1ef7aaaaaaaaaaaaaaacefdd9e00f1ef07bc78f3cf555555555559e3c0f78f1e7bd555555583def555555555555559e3c03cf1ef07bc78f3cf555555555555558dfbb3c01e3de0f78f1e7bd55555555559e3c0f7bd555bd5555555559e3c01e3de0f7bd5555559e3c3d5bd555555567803d6f55555555555555).1
private def s248 : State := .scan 146329659 285288960 79 3
private def z248 : Certificate := (decode 4096 0x1e78f0f3def3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555555555555555555555558c7fbb3def1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad03fdd9e03def03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae17f7678f783de3c1e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03d55555559e03deaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c079ef3de780f3c7bdeaaaaaaaaaaaab30f1e7bcf00f1ef5580feedeaaaaaab379ef7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feecf01e78f783de3c79e3c7bc1ef3de07bd5555555555555555555559e3de0f781e79eaaac1e7aadeaaaaaaaaaaaaaaacf78fa0feecc079e3de0f78f1e78f1ef07bcf7bd5555555555555555559e3de0f781e7bd5561edeaaaaaaaaaaaaab003dbd5556603cf1ef0f55555bd555555555555).1
private def s249 : State := .scan 10682065107 21111383040 103 2
private def z249 : Certificate := (decode 4096 0x3cf0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7aff767bc3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabccff76780f1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5dfdd9e3de0f78783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae67f761e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba9fdd9e3c7bc1e3de0781e7bcf1ef079eaaaaaaaaaaaaaaacf01e079ef3c7bc1e7aaaaaaaaaaaaaac003cf79e3de1eaaaaaaaaac0f3def55555555555555555555555555555555).1
private def s250 : State := .scan 8926109199 17687915520 163 2
private def z250 : Certificate := (decode 4096 0x1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe3fdd9e3c7bc1e0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef5555555555555555555555555555555555555555555555555555573bfbb3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeb7f7601e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb5fdd81e78f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555678f03c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555583c78f1ef07bc1e03cf79e7aaaaaaaaaaacf03c079ef3deaaaaaaaab0f55555555555555555555555555555555).1
private def s251 : State := .scan 6877493973 13414524640 103 3
private def z251 : Certificate := (decode 4096 0xf1e78f1ef07bcf7bd5555555557e3fbb3c00f783de3c79e3c7bdeaaaaaaaaaaaae07f760f783de3c79e3c7bdeaaaaaaaaaaaab0f07bc78f3cf55555555607bc78f3cf5555555581e3c79e7aaaaab781e79eaaac1ef5679eaaaaaaaaaaaaaaaab3c7803c7bc1ef1e3cf1e3def5555555555555583de0f78f1e79eaaaaaaaaab0f07bc78f3cf55555555607bc78f3cf5555555581e3c79e7aaaaab781e7bd5560f7ab3d555555555555559e001ef07bc78f3deaaaaaaaaac3c1ef1e3cf7aaaaaaaac0f78f1e7bd555555581ef5bdeaaaaaac1ef07bdeaaaaac3deb3dbd555555555).1
private def s252 : State := .power 3113397 5943520 47 1 3
private def z252 : Certificate := (decode 4096 0x1e3c7879e3de0f78f1e78f1ef3d5555555555555557b7eede3cf1e1e7bcf79e03cf1ef07bc3def5c2feec0f79ef5559cfeecf07bc1ef7aaaabe9fdd8f3dbd555555555555555555555556a7eec1e3c3cf79ef3c0781eae97f761e7bc7aaafe7f763de7bdeaabb9fdd81e3de0f79ef555555753fbb78f078f1ef7aaaaacf03def556f5555555555555555555555559e3c0f1ef03d55560bfbb3c7bc1ef3de3d5555557d3fbb3c00f78f1e78f1ef07bdeaaaaaaaaaaaaf87f7678f03de3c79e3c7bdeaaaaaaaaaab07bc0f3cf55560f3d5679eaaaaaaaaaaaaaaaaaacf1fd555555555555563c783cf1ef07bc78f3deaaaaaaaaaaaad6fdd9bde780f0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f55555555555555555555555555555555555555555555555555578cffbb3c7bc1ef07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf53fdd97eaaaaaaaaaaaaaeafdd8f1e1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaaabd3f766f1e1e79faaaab93f763eaaaaaaab).1
private def s253 : State := .scan 133876071 261514880 109 3
private def z253 : Certificate := (decode 4096 0x1e780f1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f7679ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feec783de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555d0feede0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab03c78f3c78f783de7bc0f03d555555555555555555bc0f3c78f783de7bc0f7aaaaaaaaaaaaaac1e3c7bc1ef3de07aaaaaaaaaaaacf03de0f79ef7aaaaaaac79ecf5555555555555555555803cf55556603cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaab1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaac0f78f1e78f1ef07bcf7bd55555555555555581e3c79e3c7bdeaaaaaaaade079e7aaab079eab3cf555555555559e3de0f781e79eaaac1ef56f5555555561e0f781e7bd5561edeaaaaaab03de079ef5558f7aaaaaab03cf56f3d55555555555).1
private def s254 : State := .scan 13789235313 27197547520 107 2
private def z254 : Certificate := (decode 4096 0xf79e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef5555555555555555555555555555555555555555555f2feecf01e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feec7bc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f76f7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feec0f1e3cf1e3de0f79ef03c0f3de78f7bd55555555555555555555555bc0f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781eaaaaaaaaaaaaaab3c0f783de7bc0f7aaaaaaaaaac781ef3de3d555556079ef558f7ab3d5555555555555555555555).1
private def s255 : State := .scan 133876071 261514880 97 3
private def z255 : Certificate := (decode 4096 0x1ef3de780f3c7bdeaaaaaaaaaab3de79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac43fdd9ef7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f76780f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab59fdd9e3def3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f760f781e78f1ef07bcf781e079ef3c7bc1ef55555555555555555555555583c78f783de7bc0f03cf79e3def555555555555555555559e3c781ef3de0781eaaaaaaaaaac1ef3c07aaacf5555555555555555555555555563cf79e03cf1eaaaaaaaab31ef3c1eaaaab1fac79e03cf1eaaaaaaacdf555).1
private def s256 : State := .scan 10576209609 20921190400 149 2
private def z256 : Certificate := (decode 4096 0x3de3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555579bfbb78f01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555555d2feecf0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555555bcfeec781ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555563de0781e7bcf1ef078f1e3de3cf783c07bd55555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef0783d55555555555555555555555556001e7bcf1ef078f1e3de3cf7bd555555555555555555807bcf1ef078f1ef5555555555678f1ef078f1ef5555555559e1e0f3d5556079eaaacf555555555555555555555555).1
private def s257 : State := .scan 10576209609 20921190400 109 2
private def z257 : Certificate := (decode 4096 0x3cf1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc1ff76780f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade3fdd9e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1ef555555555555555555555555555555555555555555555555555555555555555555a47fbb1ef78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba0ff76f78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555681feec1f5555555555).1
private def s258 : State := .scan 9772953183 19352101120 181 2
private def z258 : Certificate := (decode 4096 0x7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd7f760781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd8f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf97f76781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555555555555592feec003cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555555601ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaab3c3c1e3c78f78f3de0f01ef555555555555555556078f1e3de3cf783c07bd555555555555555560f1e07bc79ef1eaaaaaac7bc1ef563dbd5555555555555555555555555).1
private def s259 : State := .scan 9772953183 19352101120 137 2
private def z259 : Certificate := (decode 4096 0xf3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1cff76f7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d55555555555555555555555555555555555555555555555555555555555555555555555555555555a67fbb079e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa3fddbc3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae43fdd83c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab80ff76787bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f763df55555555555).1
private def s260 : State := .scan 8166440331 16213922560 283 2
private def z260 : Certificate := (decode 4096 0xf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555560f01e3cf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd5555555555555555555555555555555555803c783de78f0f1e3cf1e1e78783de0f78f555555555555555555555555555555600783de78f0f1e3cf1e1e78783de0f7bd5555555555555555555555555601ef3c7878f1e78f0f3c3c1ef0f5555555555555555555555581e78f0f1e3cf1e1e7878f555555555555555558f1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaac1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaac780f1e78f0f3cf55555555563c783deab0f6f555555555555555555555555555).1
private def s261 : State := .scan 8166440331 16213922560 229 2
private def z261 : Certificate := (decode 4096 0x3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac53fdd9e0078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade3fdd9e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555555555555555555555555555771feec1e3c03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec3fdd8f783de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7d5555555555555).1
private def s262 : State := .scan 8166440331 16213922560 193 2
private def z262 : Certificate := (decode 4096 0xf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab16ff767879e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1aff7601e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0bfdd80f1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f55555555555555555555555555555555555555555555555555555555555555555555555555555555fa7fbb3df555555555).1
private def s263 : State := .scan 133876071 261514880 61 3
private def z263 : Certificate := (decode 4096 0x787bc78f3deaaaaaad87f76f783de3c3c079ef55555a2bfeecf0f1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01ef5555555555555555555555555555555555555555555555555555a13feec78f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab287fdd81e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab76ff763faaaaaaaaaaaaaaf07f763c7bcf01e78f783de3c7bd5555555555555595fbb33cf79e03cf1ef07bdeaaaaaaaaaaaad2fddbde7bcf01e0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556adfeecf0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e57fbb2fd55555555717eec7879ef1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f0787bd5555555555555555555555555555555555555555555555f73feecf3f5555667eecf01e7bcf79e03cf1ef0f55555555555555661f555555555).1
private def s264 : State := .scan 7898688189 15690892800 277 2
private def z264 : Certificate := (decode 4096 0x3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee3fdd9e3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae63fdd83c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f78f5555555555555555555555555555555555555555555555555555559e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd5555555555555555555555555555555555555560f79e3c078f3c7879e1e0f783de3cf1e1e7bd5555555555555555555555563c79e3c0f0f07bc1ef7aaaaaaaaab3c01ef07bd5555560f7bd555555555555555555555555555555555555).1
private def s265 : State := .scan 7898688189 15690892800 193 2
private def z265 : Certificate := (decode 4096 0x3c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd55555555555555555555555555555555555555555555555555638ffbb3cf1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab387fdd80f0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacbbfdd81e78f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e783d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f97fbb3c78f1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaef3fdd83c78f1ef1f555555555555555555555).1
private def s266 : State := .power 3113397 5943520 43 1 3
private def z266 : Certificate := (decode 4096 0x7acf1e3de7bc78f3c78f783de7bd555555555555623fbb1e79ef3c079e3de0f78f1e78f3d5555555555555555595fbb0f3de7bcf01e78f783de3c79e3c7bcf5555555555555555555555f9fbb3c7879e3de780783de7bdeaaaab99fdd9e3de0f781e78f1ef7aaaaaab079eab3cf555555555555555559e3c01e3c7bc1ef3def555555555c4feecf1ef07bc0f3cf55560f3d5679eaaaaaaaaaaaaaaacf0078f783de079ef55583deadeaaaaaaaaacf1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaab3de78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba2ff763c79e3cf1eaaaacc7f76f78f1e78f1ef079faaaaaaaaaaae47f76faaaab).1
private def s267 : State := .scan 5233620357 10240684960 103 3
private def z267 : Certificate := (decode 4096 0x1ef3c079e0f64bfbb3c7ab45fdd81e0f79ef7aaaaae67f76f078f783def55555594feec79e07bdeaadeaaaaaaaaaaaaaaaaab3c7807e97f761ef1eaac17f7601ef3def55556b3fbb3de0f79ef7aaaaab19fdd80f1e3de0f7bd5555555c4feede079e3c7bdeaaaaaac79e3d55555555555555567800f1e78f1ef7aaaaaaacc7f761ef1e3cf1e3def55555555723fbb1ef1e3cf1e3def55555555588feec0f1e3cf3d55555bc0f3cf55563cf3d555555555560f783de079e7aaab1eaaaaaaab0f07bc0f3cf5556f55555607bc0f3deaab1e7aaaaaaac0f03cf7aaadeaade3d5555555555555).1
private def s268 : State := .scan 96515307 190192640 199 3
private def z268 : Certificate := (decode 4096 0x1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef5555555555555555555555555555555555555601ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d5555555555555555555555555555559e3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaacf0f078f1e3de3cf783c079ef3c3d55555555555555555555581e3c78f78f3de0f01e7bcf3d555555555555555555560f03c7bc79ef0783d5555555555581ef1e7bc7aaaaaab1ef07bdeab1ef59edeaaaaaaaaaaaaaaaaaaaaac000f79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c78f1ef1e7bc1e03cf79ef5555555555555555555555678783c78f1ef1e7bc1e0f555555555555555581e3c78f78f3de0f07aaaaaaaaaaaaaaab0781e3de3cf7bd555555607bc79ef7aaaaab1ef0f6f555555555555555558078f1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaacf1e078f1e3de3cf7bd555555555560f1eaaaaaaaacf1e1e0f1e3c7bc79ef7aaaaaaaaaaab03c78f1ef1e7bdeaaaaaaaaaab0781ef5587b7aaaaaaaaacf0078f1ef55555583cf555581e3d5556f55555555555).1
private def s269 : State := .scan 96515307 190192640 191 3
private def z269 : Certificate := (decode 4096 0x7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0dfdd9e1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555555559afeec003cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555559e3c0f1e3c7bc79ef0780f3de780f555555555555555555555560f1e3c7bc1ef0783d5555559e1eadeaaaaaaaaaaaaaaaaaaaaaaac783cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879ef55555555555555555555555555555555555555555555557abfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555678f1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555559e1e0f1e3c7bc79ef0780f3de780f5555555555555555555555581e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaac1e078f78f3de0f01ef555555555555581ef1e7bc1e03deaaaaaaaaaaac7bc1ef1eaab1e3d561eadeaaaaaaaaaaaaaaaaaaaaaab3df55).1
private def s270 : State := .scan 96515307 190192640 173 3
private def z270 : Certificate := (decode 4096 0xf783c3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03fdd9e3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555557bbfbb01e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcdfdd81e78f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555559e3c0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f783de0f01e7bcf01eaaaaaaaaaaaaacf03c079ef3c3d555555555583c0f5555555555555555555555555555555558f03c0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555555555555555555555555558efeecf3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f7600f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f7601ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef555555555555555555555555555555555555555678f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555678f03c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555583c78f1ef07bc1e03cf79e7aaaaaaaaaaacf03c07bd55555587aaaaaaaaaaaaaaaaaaaaaaaaaaab07d5555).1
private def s271 : State := .scan 15731995041 31191592960 223 2
private def z271 : Certificate := (decode 4096 0x3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555555555555555555555555d6feecf1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf0f078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e078f78f3de0f01e7bcf01e3c1ef3c7878f1ef555555555555555555555555555555581ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaac7bc1ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaab1e0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaac0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaab0780f1e780f555558f01eaaaac0f558f5555555555555555555555555).1
private def s272 : State := .scan 15731995041 31191592960 173 2
private def z272 : Certificate := (decode 4096 0xf79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab94ff763c780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555555555555555555555555555671feec03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc3fdd81e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc0f55555555555555555555555555555555555555555555555555555555555555761feecf0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe0ff7600f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaef7f7607d555555555555).1
private def s273 : State := .scan 15152903199 30050437120 229 2
private def z273 : Certificate := (decode 4096 0x78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9dfdd9e1e0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def555555555555555555555555555555555555555555555555581e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd5555555555555555555555555555555555555555555555560f03c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d555555555555555555555555555555558f783de0f01e7bcf01e3c1ef3c7878f5555555555555555555555558f0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaac0f01e7bcf01e3c1ef3c7878f555555555555555555555560f01e3cf01e3c1ef7aaaaaaaaaade00f1e1eaaaaaab01ef55555555555555555555555555).1
private def s274 : State := .scan 15152903199 30050437120 181 2
private def z274 : Certificate := (decode 4096 0x3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac53fdd80f79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae63fdd8f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa3fdd9e3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab08ff7603de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae83fdd80f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d55555555555555555555555555555555555555555555555555555567bfbb3df555555555555).1
private def s275 : State := .scan 14380780743 28528896000 199 2
private def z275 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3d555555555555555555555555555555555555555555555555555555555555555555555555827fbb00079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555555555a47fbb03cf1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac83fdd9e3cf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d55555555555555555555555555555555555555555555555555555567bfbb078f1e3de0f783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c7aaaaaaaaaaaaaaacf003c1ef3deaaaaab00f79ef55556f55555555555555555555555555555555555).1
private def s276 : State := .scan 96515307 190192640 149 3
private def z276 : Certificate := (decode 4096 0x1e07bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae61ff761e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1eff7678f1ef0781ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783def5555555555555555555555555555555555555555555555555555555555555555555555555555629feecf1fd555555555555bc01ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783cf555555555555555555555555555555555555555555555555555555555555555555555655feecf078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f555555555555555555555555555555555555555555555555555555555555555555555555555555558e7fbb1f7eaaaaab0787eaacf1f555555).1
private def s277 : State := .scan 13415627673 26626969600 223 2
private def z277 : Certificate := (decode 4096 0x780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555555555555555555555555555dc7fbb3c79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7bd5555555555555555555555555555555555555555555555555555555555555555557d1feecf1e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f5555555555555555555555555555555555555555555555555555555555555556e1feec1e3c78f78f3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555559e00783de78f0f1e3cf1e1e7bd55555555555555555601ef3c7878f1e78f3d555555555555560f1e3c3c78f7aaaaaaaacf1e03d5bd555555555555555555555555555555555555).1
private def s278 : State := .scan 13222597059 26246584320 229 2
private def z278 : Certificate := (decode 4096 0x780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555555555555555555555555555671feecf1e01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef555555555555555555555555555555555555555555555555555555555555555691feec1e3c78f783de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaac1ef3c780f1ef5556f55555555555555555555555555555555555).1
private def s279 : State := .scan 96515307 190192640 137 3
private def z279 : Certificate := (decode 4096 0xf783de3c0783c3c78f7aaaaaaaaab7a7fdd9e3c7bc1e07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4aff7679e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3d5555555555555555555555555555555555555555555555555555555555555555555555555d17fbb00f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae33fdd81e7dfaaaaaaaaaaaaaaaaaaaaaaac0f78f03de079e3c3c1e1e0f0f1eaaaaaaaaaaaaaaaaaaad89ff7678f1e03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0787bd555555555555555555555555555555555555555555555555555555555555cb7fbb078783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3d55555555555555555555555555555555555555555555555555555555555555555555555c97fbb3c78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d55555555555555555555555555555555555555555555555555555555555555555555555555779feec01ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de7bd5555555555555555555555555555555555555555555555555555555555555555555555555555aa7fbb01faaaaaaaaaaaaaaaaaaaaac1f555).1
private def s280 : State := .scan 12643505217 25105428480 241 2
private def z280 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad13fdd83c78f1ef07bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f5555555555555555555555555555555555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd55555555555555555555555555555555555559e00783de78f0f1e3cf1e1e78783de0f78f555555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaab07bcf1e03c79e3c3cf0f1eaaaaaaaaaaab1e3cf1e3d55555555555555555555555555555555555555).1
private def s281 : State := .scan 12257443989 24344657920 313 2
private def z281 : Certificate := (decode 4096 0x780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef55555555555555555555555555555555555555555555801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f555555555555555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaab1e3c3c78f3c7879e1e0f783de3cf1ef555555555555555555555555560f0f1e3cf1e1e78783de0f78f3c7bd5555555555555555555555558f01e3cf1e1e78783de0f7bd555555555555555563c783c3cf0f07bc3d5555555555580f3c3c1ef5555555581e1e3d555581e3d55583dbd555555555555555555555555).1
private def s282 : State := .scan 12257443989 24344657920 257 2
private def z282 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae13fdd83c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab38ff763de00f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd55555555555555555555555555555555555555555555555555555555555555555e47fbb1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab88ff763c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab08ff760f01e3cf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadf55555555555555).1
private def s283 : State := .scan 12257443989 24344657920 211 2
private def z283 : Certificate := (decode 4096 0xf0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadebfdd80f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f55555555555555555555555555555555555555555555555555555555555555555555f17fbb3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7cff76787878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad33fdd87878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac33fdd83c7d55555555555).1
private def s284 : State := .scan 96515307 190192640 127 3
private def z284 : Certificate := (decode 4096 0x3c7bc78f3c78f0f078783c3c7aaaaaaaaaaab6a7fdd80783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d55555555555555555555555555555555555dc3feec78f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f07878f5555555555555555555555555555555555555555943feecf01ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0787bd55555555555555555555555555555555555555555555555556fdfeec17eaaaaaaaaaaaaaaaaf87f767bc1ef1e3cf1e3de0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1ef5555555555555555555555555555555555555555555555555555555977fbb3cf3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc6ff7600783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab12ff76079e3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd3fdd9e3cfd555555555555555555555555590feec7d55).1
private def s285 : State := .scan 10520168463 20921190400 397 2
private def z285 : Certificate := (decode 4096 0x3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef55555555555555555555555555555555555555555555555581e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac01ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def5555555555555555555555555555555555555583de0f1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaab07879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaac781ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaab3c781e1e7879e3c0f781eaaaaaaaaaaaaaaaaab3c00f3c3cf1e0f555555555581e1e78f3d55555581e78f3d5555581e3cf5556f55555555555555555555555555).1
private def s286 : State := .scan 10520168463 20921190400 347 2
private def z286 : Certificate := (decode 4096 0x3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7bd5555555555555555555555555555555555555555555555555555555555555555c67fbb0f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1ef55555555555555555555555555555555555555555555555555555555555555555867fbb07878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e3c1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf555555555555555555555555555555555555555555555555555580f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef5555555555555555555555555555555555555555555555555587d555555555555).1
private def s287 : State := .scan 10520168463 20921190400 283 2
private def z287 : Certificate := (decode 4096 0x1e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe6ff760f01e0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781ef555555555555555555555555555555555555555555555555555555555c97fbb0783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab12ff761e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab22ff7600f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabdcff76078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef555555555555555555555555555555555555555555555555555555555555557d9feec1f5555555555555555).1
private def s288 : State := .scan 9941076621 19780034560 409 2
private def z288 : Certificate := (decode 4096 0x7bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd5555555555555555555555555555555555555555555560f03de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef078f0f3de781e1e7879e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e1e7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e07bcf03c3cf0f3c781ef0078f078f1ef5555555555555555555555555555678f03c3cf0f3c781ef0078f078f1ef5555555555555555555555555559e0079e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaac0f0f3c781ef0078f07bd555555555555555556079e3c0f7803c7bd5555555555555581e3c0f7803c7bd5555555555559e3c0f003deaaaab007bd555555555555555555555555555555555).1
private def s289 : State := .scan 9941076621 19780034560 349 2
private def z289 : Certificate := (decode 4096 0x79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9aff763de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadabfdd8f00f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7bd55555555555555555555555555555555555555555555555555d97fbb1e3c1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd5555555555555555555555555555555555555555555555555555e17fbb01e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf555555555555555555555555555555555555555555555555556078783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555555560783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf5555555555555555555555555555555555555555555555561f555555555555555).1
private def s290 : State := .scan 96515307 190192640 103 3
private def z290 : Certificate := (decode 4096 0x1e7bc0f03cf79e3de0f1e3c7bc3c78f781eaaaaaad09ff760f07bcf1e3de07aaaaaaaaaaab1c7fdd9ef03c1ef3c78f781eaaaaaaaaaaaaabcc7fdd83c0783de00f1e0f1e3de3c1e3c7bc78f3de0783de7bd55555555555555555555555555555555700ffbb01ef0078f078f1ef1e0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadfbfdd878f03de00f1e0f1e3de3c1e3c7bc78f3de0783de7bd55555555555555555555555555555555555573dfeec001e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781ef55555555555555555555555555555555555555555cb7fbb0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf1bfdd80f1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555ed7fbbbf5555555555555555555555555555555555555560bfbb3de7bc1ef3de0781e7bcf00f3c78787aaaaaaaabd27fdd8f1ef03cf1e1e1eaaaaaaaaaaab227fdd83c3c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf5555555555555555555555555555555d43feec01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab107fdd8f781e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0eff7603c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd5555555555555555555555555555555555555555555556adfeecfd55555555555555555555555555f4feecf01f555555).1
private def s291 : State := .scan 9361984779 18638878720 367 2
private def z291 : Certificate := (decode 4096 0x1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaabf07fdd8f1e78f07879e3c0f7803c783c78f78f078f1ef1e3d555555555555555555555555555555977fbb3c03c3cf0f3c781ef0078f078f1ef1e0f1e3def555555555555555555555555555555557adfeec1e3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab26ff760f783c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07bcf03c3cf0f3c781ef0078f078f1ef1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e1e7879e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c0f0f3c781ef0078f078f1ef5555555555555555555559e078f03de00f1e0f1ef5555555555555555678f03c00f1ef5555556007b3d55555555555555555555555555555555555555555555).1
private def s292 : State := .scan 3113397 5943520 31 4
private def z292 : Certificate := (decode 4096 0xf78f3c7879ef3de7801e3de7aaaaf27f7678f783de079e3d55560f7ab7aaaaaaaaaaaaaaaaaaaaaaaf0fdd9ef1ef0f3de781e1e7879e3c0f7803c783c7bd55555555555555555555555555557f5feecf1e1e79ef3c7bc1e3c78f78f3de0f01e7bcf00f60f07bcf7aaaaae71ff760f1e3de3c79ef03deaaaaaaaaaad91ff7678f09feaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f767c7faaaaaaaab83f763cf78f1ef78f55c2feedef783de7bcf5555558cfeec79e0f3c7bc1ef1e3cf1e3de7aaaaaaaaaaaaaaaaf6fdd87bcf01e78f783de3c79e3d555555555555555595fbb3c781ef3de780f3c7bc1ef0f79ef7aab79fdd8f3c78f3dbd5555555555555555555559e1feaaaaaaaaaaaaab67dd9efe5fc78f7bc3cf79ef3c079e3de0f78f0f82feecf1eaaaaaaaaaaaaaaaaaaaabd3f763cf9fd5555663c79e3c3cf79ef3c00f79ef5559cfeec7bc1ef7aaaac67f76078f7bd555e4feecf1e3def5555a4feec03c79e7aaaabd1fddbc0f3cf55560f3d5679eaaaaaaaaaaaaaaaaaaaaaaae8fdd8f3c7f55577ecfc79f5555555555).1
private def s293 : State := .scan 90288513 178305600 211 3
private def z293 : Certificate := (decode 4096 0x1e79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd0ff7678f0f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555e07fbb078f1e3de0f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef5555555555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7bd55555555555555555559e00783de78f0f1eaaaaaaaaaac03de78f0f7aaaaaaaac1ef3d5555555555555555555555555555555555581e78f1e078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f783de0f01e7bcf01e3c1ef3c7878f1e78f3d55555555555555555555555555556781e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de7bd55555555559e00787aaab0f6f555555555555555555555555555678f03c78f1ef07bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c787bd55555555555555555555583c079e3c078f7aaaaaab3c07bd555555555555555555555560f1e3c7bc1e0780f3de787aaaaaaaaaab0781eaaaaaab3c0f03d55555bd555555555555555555).1
private def s294 : State := .scan 17967414087 35661120000 211 2
private def z294 : Certificate := (decode 4096 0xf79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555aa7fbb03cf1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def5555555555555555555555555555555555555555555555555555555555555555555f47fbb3c781e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb0ff760f1e3c7bc1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd55555555555555555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555555555555555583c079e3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaab00f79e3c3c78f3c79eaaaaaaaaaaaaab07bcf1e03d5bd555555555555555555555555555555555555555).1
private def s295 : State := .scan 17425683009 34591286400 229 2
private def z295 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab78ff7678f03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca3fdd83c78f1ef07bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e0f783def55555555555555555555555555555567801e0f79e3c3c78f3c7879e1e3d55555555555555555555601ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaac1ef3c780f1ef5556f55555555555555555555555555555555555).1
private def s296 : State := .scan 14717027619 29242118400 283 2
private def z296 : Certificate := (decode 4096 0x783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba4ff760f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1ef5555555555555555555555555555555555555555555555555555555555555559e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc0f555555555555555555555555555555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c780f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555563c79e3c0f0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaacf007bc1ef1e78f7aaaaaaaaaab0781ef1eaaaac1ef3d55555555555555555555555555555555555555).1
private def s297 : State := .scan 90288513 178305600 163 3
private def z297 : Certificate := (decode 4096 0x1e3c7bc1ef3c3def55b13feec00f1e3de3c1e3c7bc78f3de0783de7bd555555555555555555555555a43feec0f3c7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555564dfeecf1e3de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bd55555555555555555555555555555555555555555555555555f97fbb078f1e3de03de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab94ff7678feaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f55555555555555555555555555555555555555555555555555555555725feec01e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2cff76079f7eaaaaaaaab3c03f55581f555555555555).1
private def s298 : State := .scan 14175296541 28172284800 279 2
private def z298 : Certificate := (decode 4096 0x1e7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad33fdd83c079ef3c00f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd5555555555555555555555555555555555555555555555555555555555807bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c780f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac78f3c781e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781ef55555555555555555583c0f78f3c7879ef3c3d555555555555583de0f1e1e7bd55555678f3d5555555555555555555555555555555555555555555).1
private def s299 : State := .scan 11466641151 22823116800 129 2
private def z299 : Certificate := (decode 4096 0x3c0f3de78f783c78f1ef1e7bc1e03cf1ef5a63feecf00f1e3de3c1e3c7bdeaaaaaaaaaaaea1ff761e3c1e3c7bc783cf555555555555760ffbb07bcf1e0f0f3c3cf1e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaaaaaaaaaddbfdd8f1e78f01e78f0f3de781e1e7879e3c0f7803c783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac6bfdd9e0f07bc79e3c3cf79e07879e1e78f03de00f1e0f1ef555555555555555555555555555555555555c57fbb0781ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef078f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaab3c781ef3c0f0f3c3cf1e07bc01ef55555555555555555555567bcf03c0f0f3c781ef1eaaaaaaaaaacf03c783d5555678f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf97f7).1
private def s300 : State := .power 3113397 5943520 29 1 3
private def z300 : Certificate := (decode 4096 0x79e1e7bcf79e03cf1ef07bc78f3c7bd5555555555555555555556a7eede78f0f3de783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc0f55555555555555555555555555555555555555555555555555b27fbb3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d555555555555555555555555555555555555555555555555555555555555761feecf01f7ecf1ef07bc0f3c78f783de7bc007bcf1ef555557b8ffbb03cf03de00f1e0f1e3de3c1e3c7bc78f3de07bd555555555555555555555555555557fdfeecf1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d555555555555555555555555555555555555555555d37fbb078f1e3de0f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac73fdd9faaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555555555555555b1fbb).1
private def s301 : State := .scan 59154543 113224056 61 4
private def z301 : Certificate := (decode 4096 0x1e3cf78f3c7879e7bcf1ef078f1e3de3cf78f55555555555555561bfbb3c0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaac97f76780f3c7bc1ef03cf1e3de0f79ef03c0f555555555555555560f1e3de0f79ef03deaaaaaaaaaaaacf1e3de0f3dbd55555555555555555555555555555583c7879e0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaabd9fdd9e1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd9e03cf1ef07bc783c78f7bd5555679eaaaaaaaaaaaaaaaaaaaaaab3c7879e3cf01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf76780f3c7bdeaaaaaaaaacf1e03deaaaab7aaaaaaaaaaaab1e781e3c3cf1e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecf01e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb3c079e3def555555555555555678f0f3c78f01e78f7aaaaaaab7aacf7bd55555555583c7879e3c783d555bd56f5555556f55555).1
private def s302 : State := .scan 2543645349 4981858464 79 3
private def z302 : Certificate := (decode 4096 0xf3c7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd555555555555555555555555555555edfbb3c7879e3de780f3c7bc1ef00f03cf79e3de0f3d55555555555564bfbb07bc0f03cf79e3de0f7aaaaaaaaaaaaaab05fdd9e3c7bc1e3de0781e7bcf1ef5555555555559e03c0f3de7bd555555556001e7bd555581ef555555555555555555555555555555678f01e78f783de01ef3de0781e7bcf1ef07bd55555555555555555acfeec1ef07bcf781e079ef3c7bc3d555555555555555557d3fbb3c78f783c7bc0f03cf7aaaaaaaaacf01e079ef55555556001eaab3d555555555555555555555555559e03cf1ef07bc03c78f783de7bc7aaaaaaaaaab3c7aaaac1e3d55bd555555555555555555555).1
private def s303 : State := .power 163863 297176 19 2 4
private def z303 : Certificate := (decode 4096 0x7bcf5a7bb78f7be27eec79e1e3de3cf78f3deaaaaaaaabe7dd83c7bc79ef1ef5555555563c3c79e1e7aab1ef5555561e7879eaac7bd555563cf0f7aadeaaaaaaaaaaaab4f76f1ef78f0f3de7bcf01e78f783de0f1ef07bcf78f55555555653fbb078f1ef07bcf78f5555555555678f1ef078f7ab3d555555555555555555555555555589fbb1e3c7bd572fbb378f1ef079ef3c7bc1eaaaaaaaab55fdd8f3def783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaabc1fdd87eaaaaaaaf9f760f7aacc78f7d555555555a7bb).1
private def s304 : State := .scan 47356407 85901288 31 5
private def z304 : Certificate := (decode 4096 0xf1e7bc79ef1e78f0f3de7bcf5555555555556efbb07bc79ef1e78f0f3c1eae6fdd9e3c3d556f55555555555555abeec7878f3de1e7bcf07aaaaad2fdd9e3c3cf1ef567bdeaaaaaaaaaaaab78f3de0f3d56f555555555559e078f78f3c1e79eaaaf6fdd879e03deaaaababf7678f0f3c7bdeab3cf6f55555555555555558f0f1e78f1e1e7bcf79e1eaaaaaaaaabe3f760f1e1e7bcf7bd5555555679eaaaaaab78f3c0f7ab7aadeaaaaaaab078f78f3c7adeaaaaaab1e3deaaaaaaac79e078f1e7bcf79e03cf3d5555555556e7eec79ef078f0f3de7bd55555559eaaaaaaaab1e0f3de3cf1e1e7bd55555555607eec79ef3d5555879ef7aaab7aaaaac1e3cf6f5555bd556781ef55bd5bd555).1
private def s305 : State := .scan 47356407 85901288 23 5
private def z305 : Certificate := (decode 4096 0x1eb1ef79e3c7bc79e7d2fdd81e7bd55d9fbb3cf5555555555593eec79ef3c78f3c7879ef5555589fbb1e7bc1e3c3cf7bd5555559e3c3cf7aaaaaaaaaaaaaaaab3c78f1e1e7bc79e3c3cf79ef7aaaaaaaaaaaab1e7879e3c3cf79ef7aaaaaaaaab078f0f3def555555678f55555555555678f1e1e781e3c3cf7aaaaaacf3d55583cf55bd555563cf3dbd55555555555563de3cf7bed7eecf1e3de3cf0f3c7879ef3def55555555560f1e1e78f7ab3def555555559e3d555555555555558f3def78f3c7879ef3deaaaaaaaaad0fdd9e3c7879ef07bdbf7678f0f3c7bdeab3def55555555555563cf783c7879eaaaaadeaaaaaaaaaab3c78f1e1e7879ef3de783d5555555d9fbb03c3cf79ef3c3d55555555727eecf1e1e7bdeaaaaaaaaaab1e781e3c3cf7aaaaaacf5561edeaaaaaaaaacf1e3c7adeaaaaaaaadf55).1
private def s306 : State := .scan 567 968 17 6
private def z306 : Certificate := (decode 4096 0x1ef78f7aad3ddbc79ef5f1fbb79ef1e7bd555707eec79ef3c78f78f3cf7b4bf76079eabb3f7679eaaaaaaaaaab078f78f3c3c3cf5555c9fbb07bd59ef55555555563c079ef55647eec79e1e7bd5560f5bd55555879e1e7bd5560f59e3d55555563cf03cf559ef55583deadeaaaaaaaaaaaaaad3dd83fd59efe7bc78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf5555555555555555555555555555555559efeec5fe7f55587f5677e3f1f78f3d6558f3d667959565555).1
private def s307 : State := .scan 567 968 15 6
private def z307 : Certificate := (decode 4096 0x7d).1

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
  fcheck_sound z2 s2 [s0,s1] ⟨h0,⟨h1,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h3 : s3.Closed :=
  fcheck_sound z3 s3 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h4 : s4.Closed :=
  fcheck_sound z4 s4 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h5 : s5.Closed :=
  fcheck_sound z5 s5 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h6 : s6.Closed :=
  fcheck_sound z6 s6 [s3,s4,s5] ⟨h3,⟨h4,⟨h5,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h7 : s7.Closed :=
  fcheck_sound z7 s7 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h8 : s8.Closed :=
  fcheck_sound z8 s8 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h9 : s9.Closed :=
  fcheck_sound z9 s9 [s8] ⟨h8,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h10 : s10.Closed :=
  fcheck_sound z10 s10 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h11 : s11.Closed :=
  fcheck_sound z11 s11 [s7,s9,s10] ⟨h7,⟨h9,⟨h10,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h12 : s12.Closed :=
  fcheck_sound z12 s12 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h13 : s13.Closed :=
  fcheck_sound z13 s13 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h14 : s14.Closed :=
  fcheck_sound z14 s14 [s13] ⟨h13,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h15 : s15.Closed :=
  fcheck_sound z15 s15 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h16 : s16.Closed :=
  fcheck_sound z16 s16 [s12,s14,s15] ⟨h12,⟨h14,⟨h15,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h17 : s17.Closed :=
  fcheck_sound z17 s17 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h18 : s18.Closed :=
  fcheck_sound z18 s18 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h19 : s19.Closed :=
  fcheck_sound z19 s19 [] True.intro (by decide +kernel)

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
  fcheck_sound z22 s22 [s20,s21] ⟨h20,⟨h21,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h23 : s23.Closed :=
  fcheck_sound z23 s23 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h24 : s24.Closed :=
  fcheck_sound z24 s24 [s6,s11,s16,s17,s18,s19,s22,s23] ⟨h6,⟨h11,⟨h16,⟨h17,⟨h18,⟨h19,⟨h22,⟨h23,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z27 s27 [s25,s26] ⟨h25,⟨h26,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h28 : s28.Closed :=
  fcheck_sound z28 s28 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h29 : s29.Closed :=
  fcheck_sound z29 s29 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h30 : s30.Closed :=
  fcheck_sound z30 s30 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h31 : s31.Closed :=
  fcheck_sound z31 s31 [s30] ⟨h30,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h32 : s32.Closed :=
  fcheck_sound z32 s32 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h33 : s33.Closed :=
  fcheck_sound z33 s33 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h34 : s34.Closed :=
  fcheck_sound z34 s34 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h35 : s35.Closed :=
  fcheck_sound z35 s35 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h36 : s36.Closed :=
  fcheck_sound z36 s36 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h37 : s37.Closed :=
  fcheck_sound z37 s37 [s32,s33,s34,s35,s36] ⟨h32,⟨h33,⟨h34,⟨h35,⟨h36,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h38 : s38.Closed :=
  fcheck_sound z38 s38 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h39 : s39.Closed :=
  fcheck_sound z39 s39 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h40 : s40.Closed :=
  fcheck_sound z40 s40 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h41 : s41.Closed :=
  fcheck_sound z41 s41 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h42 : s42.Closed :=
  fcheck_sound z42 s42 [s38,s39,s40,s41] ⟨h38,⟨h39,⟨h40,⟨h41,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h43 : s43.Closed :=
  fcheck_sound z43 s43 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h44 : s44.Closed :=
  fcheck_sound z44 s44 [s43] ⟨h43,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h45 : s45.Closed :=
  fcheck_sound z45 s45 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h46 : s46.Closed :=
  fcheck_sound z46 s46 [] True.intro (by decide +kernel)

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
  fcheck_sound z50 s50 [s47,s48,s49] ⟨h47,⟨h48,⟨h49,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z55 s55 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h56 : s56.Closed :=
  fcheck_sound z56 s56 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h57 : s57.Closed :=
  fcheck_sound z57 s57 [s56] ⟨h56,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h58 : s58.Closed :=
  fcheck_sound z58 s58 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h59 : s59.Closed :=
  fcheck_sound z59 s59 [s58] ⟨h58,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h60 : s60.Closed :=
  fcheck_sound z60 s60 [s54,s55,s57,s59] ⟨h54,⟨h55,⟨h57,⟨h59,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h61 : s61.Closed :=
  fcheck_sound z61 s61 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h62 : s62.Closed :=
  fcheck_sound z62 s62 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h63 : s63.Closed :=
  fcheck_sound z63 s63 [s62] ⟨h62,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h64 : s64.Closed :=
  fcheck_sound z64 s64 [s37,s42,s44,s45,s46,s50,s52,s53,s60,s61,s63] ⟨h37,⟨h42,⟨h44,⟨h45,⟨h46,⟨h50,⟨h52,⟨h53,⟨h60,⟨h61,⟨h63,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h65 : s65.Closed :=
  fcheck_sound z65 s65 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h66 : s66.Closed :=
  fcheck_sound z66 s66 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h67 : s67.Closed :=
  fcheck_sound z67 s67 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h68 : s68.Closed :=
  fcheck_sound z68 s68 [s65,s66,s67] ⟨h65,⟨h66,⟨h67,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h69 : s69.Closed :=
  fcheck_sound z69 s69 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h70 : s70.Closed :=
  fcheck_sound z70 s70 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h71 : s71.Closed :=
  fcheck_sound z71 s71 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h72 : s72.Closed :=
  fcheck_sound z72 s72 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h73 : s73.Closed :=
  fcheck_sound z73 s73 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h74 : s74.Closed :=
  fcheck_sound z74 s74 [s69,s70,s71,s72,s73] ⟨h69,⟨h70,⟨h71,⟨h72,⟨h73,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z78 s78 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h79 : s79.Closed :=
  fcheck_sound z79 s79 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h80 : s80.Closed :=
  fcheck_sound z80 s80 [s77,s78,s79] ⟨h77,⟨h78,⟨h79,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h81 : s81.Closed :=
  fcheck_sound z81 s81 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h82 : s82.Closed :=
  fcheck_sound z82 s82 [s68,s74,s75,s76,s80,s81] ⟨h68,⟨h74,⟨h75,⟨h76,⟨h80,⟨h81,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h83 : s83.Closed :=
  fcheck_sound z83 s83 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h84 : s84.Closed :=
  fcheck_sound z84 s84 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h85 : s85.Closed :=
  fcheck_sound z85 s85 [s83,s84] ⟨h83,⟨h84,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h86 : s86.Closed :=
  fcheck_sound z86 s86 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h87 : s87.Closed :=
  fcheck_sound z87 s87 [s85,s86] ⟨h85,⟨h86,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h88 : s88.Closed :=
  fcheck_sound z88 s88 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h89 : s89.Closed :=
  fcheck_sound z89 s89 [s88] ⟨h88,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h90 : s90.Closed :=
  fcheck_sound z90 s90 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h91 : s91.Closed :=
  fcheck_sound z91 s91 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h92 : s92.Closed :=
  fcheck_sound z92 s92 [s91] ⟨h91,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h93 : s93.Closed :=
  fcheck_sound z93 s93 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h94 : s94.Closed :=
  fcheck_sound z94 s94 [s87,s89,s90,s92,s93] ⟨h87,⟨h89,⟨h90,⟨h92,⟨h93,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h95 : s95.Closed :=
  fcheck_sound z95 s95 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h96 : s96.Closed :=
  fcheck_sound z96 s96 [s95] ⟨h95,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h97 : s97.Closed :=
  fcheck_sound z97 s97 [s96] ⟨h96,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h98 : s98.Closed :=
  fcheck_sound z98 s98 [s97] ⟨h97,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z101 s101 [s100] ⟨h100,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h102 : s102.Closed :=
  fcheck_sound z102 s102 [s94,s98,s99,s101] ⟨h94,⟨h98,⟨h99,⟨h101,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h103 : s103.Closed :=
  fcheck_sound z103 s103 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h104 : s104.Closed :=
  fcheck_sound z104 s104 [s103] ⟨h103,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h105 : s105.Closed :=
  fcheck_sound z105 s105 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h106 : s106.Closed :=
  fcheck_sound z106 s106 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h107 : s107.Closed :=
  fcheck_sound z107 s107 [s106] ⟨h106,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h108 : s108.Closed :=
  fcheck_sound z108 s108 [s104,s105,s107] ⟨h104,⟨h105,⟨h107,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h109 : s109.Closed :=
  fcheck_sound z109 s109 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h110 : s110.Closed :=
  fcheck_sound z110 s110 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h111 : s111.Closed :=
  fcheck_sound z111 s111 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h112 : s112.Closed :=
  fcheck_sound z112 s112 [s109,s110,s111] ⟨h109,⟨h110,⟨h111,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z116 s116 [s112,s114,s115] ⟨h112,⟨h114,⟨h115,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h117 : s117.Closed :=
  fcheck_sound z117 s117 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h118 : s118.Closed :=
  fcheck_sound z118 s118 [s117] ⟨h117,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h119 : s119.Closed :=
  fcheck_sound z119 s119 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h120 : s120.Closed :=
  fcheck_sound z120 s120 [s116,s118,s119] ⟨h116,⟨h118,⟨h119,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h121 : s121.Closed :=
  fcheck_sound z121 s121 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h122 : s122.Closed :=
  fcheck_sound z122 s122 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h123 : s123.Closed :=
  fcheck_sound z123 s123 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h124 : s124.Closed :=
  fcheck_sound z124 s124 [s121,s122,s123] ⟨h121,⟨h122,⟨h123,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h125 : s125.Closed :=
  fcheck_sound z125 s125 [] True.intro (by decide +kernel)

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
  fcheck_sound z128 s128 [s127] ⟨h127,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h129 : s129.Closed :=
  fcheck_sound z129 s129 [s128] ⟨h128,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h130 : s130.Closed :=
  fcheck_sound z130 s130 [s124,s125,s126,s129] ⟨h124,⟨h125,⟨h126,⟨h129,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h131 : s131.Closed :=
  fcheck_sound z131 s131 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h132 : s132.Closed :=
  fcheck_sound z132 s132 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h133 : s133.Closed :=
  fcheck_sound z133 s133 [s132] ⟨h132,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z136 s136 [s135] ⟨h135,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h137 : s137.Closed :=
  fcheck_sound z137 s137 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h138 : s138.Closed :=
  fcheck_sound z138 s138 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h139 : s139.Closed :=
  fcheck_sound z139 s139 [s138] ⟨h138,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h140 : s140.Closed :=
  fcheck_sound z140 s140 [s133,s134,s136,s137,s139] ⟨h133,⟨h134,⟨h136,⟨h137,⟨h139,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h141 : s141.Closed :=
  fcheck_sound z141 s141 [] True.intro (by decide +kernel)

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
  fcheck_sound z144 s144 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h145 : s145.Closed :=
  fcheck_sound z145 s145 [s144] ⟨h144,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h146 : s146.Closed :=
  fcheck_sound z146 s146 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h147 : s147.Closed :=
  fcheck_sound z147 s147 [s146] ⟨h146,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h148 : s148.Closed :=
  fcheck_sound z148 s148 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h149 : s149.Closed :=
  fcheck_sound z149 s149 [s143,s145,s147,s148] ⟨h143,⟨h145,⟨h147,⟨h148,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h150 : s150.Closed :=
  fcheck_sound z150 s150 [s82,s102,s108,s120,s130,s131,s140,s141,s149] ⟨h82,⟨h102,⟨h108,⟨h120,⟨h130,⟨h131,⟨h140,⟨h141,⟨h149,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h151 : s151.Closed :=
  fcheck_sound z151 s151 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h152 : s152.Closed :=
  fcheck_sound z152 s152 [s151] ⟨h151,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h153 : s153.Closed :=
  fcheck_sound z153 s153 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h154 : s154.Closed :=
  fcheck_sound z154 s154 [] True.intro (by decide +kernel)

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
  fcheck_sound z157 s157 [s156] ⟨h156,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h158 : s158.Closed :=
  fcheck_sound z158 s158 [s153,s154,s155,s157] ⟨h153,⟨h154,⟨h155,⟨h157,True.intro⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z161 s161 [] True.intro (by decide +kernel)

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
  fcheck_sound z164 s164 [s162,s163] ⟨h162,⟨h163,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h165 : s165.Closed :=
  fcheck_sound z165 s165 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h166 : s166.Closed :=
  fcheck_sound z166 s166 [s165] ⟨h165,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h167 : s167.Closed :=
  fcheck_sound z167 s167 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h168 : s168.Closed :=
  fcheck_sound z168 s168 [s152,s158,s160,s161,s164,s166,s167] ⟨h152,⟨h158,⟨h160,⟨h161,⟨h164,⟨h166,⟨h167,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h169 : s169.Closed :=
  fcheck_sound z169 s169 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h170 : s170.Closed :=
  fcheck_sound z170 s170 [s169] ⟨h169,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h171 : s171.Closed :=
  fcheck_sound z171 s171 [] True.intro (by decide +kernel)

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
  fcheck_sound z174 s174 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h175 : s175.Closed :=
  fcheck_sound z175 s175 [s170,s171,s173,s174] ⟨h170,⟨h171,⟨h173,⟨h174,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h176 : s176.Closed :=
  fcheck_sound z176 s176 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h177 : s177.Closed :=
  fcheck_sound z177 s177 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h178 : s178.Closed :=
  fcheck_sound z178 s178 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h179 : s179.Closed :=
  fcheck_sound z179 s179 [s178] ⟨h178,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h180 : s180.Closed :=
  fcheck_sound z180 s180 [s176,s177,s179] ⟨h176,⟨h177,⟨h179,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z184 s184 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h185 : s185.Closed :=
  fcheck_sound z185 s185 [s183,s184] ⟨h183,⟨h184,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h186 : s186.Closed :=
  fcheck_sound z186 s186 [s27,s28,s29,s31,s64,s150,s168,s175,s180,s182,s185] ⟨h27,⟨h28,⟨h29,⟨h31,⟨h64,⟨h150,⟨h168,⟨h175,⟨h180,⟨h182,⟨h185,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h187 : s187.Closed :=
  fcheck_sound z187 s187 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h188 : s188.Closed :=
  fcheck_sound z188 s188 [s187] ⟨h187,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h189 : s189.Closed :=
  fcheck_sound z189 s189 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h190 : s190.Closed :=
  fcheck_sound z190 s190 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h191 : s191.Closed :=
  fcheck_sound z191 s191 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h192 : s192.Closed :=
  fcheck_sound z192 s192 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h193 : s193.Closed :=
  fcheck_sound z193 s193 [s192] ⟨h192,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h194 : s194.Closed :=
  fcheck_sound z194 s194 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h195 : s195.Closed :=
  fcheck_sound z195 s195 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h196 : s196.Closed :=
  fcheck_sound z196 s196 [s193,s194,s195] ⟨h193,⟨h194,⟨h195,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h197 : s197.Closed :=
  fcheck_sound z197 s197 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h198 : s198.Closed :=
  fcheck_sound z198 s198 [s188,s189,s190,s191,s196,s197] ⟨h188,⟨h189,⟨h190,⟨h191,⟨h196,⟨h197,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h199 : s199.Closed :=
  fcheck_sound z199 s199 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h200 : s200.Closed :=
  fcheck_sound z200 s200 [s199] ⟨h199,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h201 : s201.Closed :=
  fcheck_sound z201 s201 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h202 : s202.Closed :=
  fcheck_sound z202 s202 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h203 : s203.Closed :=
  fcheck_sound z203 s203 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h204 : s204.Closed :=
  fcheck_sound z204 s204 [s203] ⟨h203,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h205 : s205.Closed :=
  fcheck_sound z205 s205 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h206 : s206.Closed :=
  fcheck_sound z206 s206 [s204,s205] ⟨h204,⟨h205,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h207 : s207.Closed :=
  fcheck_sound z207 s207 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h208 : s208.Closed :=
  fcheck_sound z208 s208 [s207] ⟨h207,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h209 : s209.Closed :=
  fcheck_sound z209 s209 [s200,s201,s202,s206,s208] ⟨h200,⟨h201,⟨h202,⟨h206,⟨h208,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h210 : s210.Closed :=
  fcheck_sound z210 s210 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h211 : s211.Closed :=
  fcheck_sound z211 s211 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h212 : s212.Closed :=
  fcheck_sound z212 s212 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h213 : s213.Closed :=
  fcheck_sound z213 s213 [s210,s211,s212] ⟨h210,⟨h211,⟨h212,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h214 : s214.Closed :=
  fcheck_sound z214 s214 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h215 : s215.Closed :=
  fcheck_sound z215 s215 [s214] ⟨h214,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h216 : s216.Closed :=
  fcheck_sound z216 s216 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h217 : s217.Closed :=
  fcheck_sound z217 s217 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h218 : s218.Closed :=
  fcheck_sound z218 s218 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h219 : s219.Closed :=
  fcheck_sound z219 s219 [s217,s218] ⟨h217,⟨h218,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h220 : s220.Closed :=
  fcheck_sound z220 s220 [s216,s219] ⟨h216,⟨h219,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h221 : s221.Closed :=
  fcheck_sound z221 s221 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h222 : s222.Closed :=
  fcheck_sound z222 s222 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h223 : s223.Closed :=
  fcheck_sound z223 s223 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h224 : s224.Closed :=
  fcheck_sound z224 s224 [s222,s223] ⟨h222,⟨h223,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h225 : s225.Closed :=
  fcheck_sound z225 s225 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h226 : s226.Closed :=
  fcheck_sound z226 s226 [s225] ⟨h225,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h227 : s227.Closed :=
  fcheck_sound z227 s227 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h228 : s228.Closed :=
  fcheck_sound z228 s228 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h229 : s229.Closed :=
  fcheck_sound z229 s229 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h230 : s230.Closed :=
  fcheck_sound z230 s230 [s227,s228,s229] ⟨h227,⟨h228,⟨h229,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h231 : s231.Closed :=
  fcheck_sound z231 s231 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h232 : s232.Closed :=
  fcheck_sound z232 s232 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h233 : s233.Closed :=
  fcheck_sound z233 s233 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h234 : s234.Closed :=
  fcheck_sound z234 s234 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h235 : s235.Closed :=
  fcheck_sound z235 s235 [s234] ⟨h234,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h236 : s236.Closed :=
  fcheck_sound z236 s236 [s232,s233,s235] ⟨h232,⟨h233,⟨h235,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h237 : s237.Closed :=
  fcheck_sound z237 s237 [s198,s209,s213,s215,s220,s221,s224,s226,s230,s231,s236] ⟨h198,⟨h209,⟨h213,⟨h215,⟨h220,⟨h221,⟨h224,⟨h226,⟨h230,⟨h231,⟨h236,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h238 : s238.Closed :=
  fcheck_sound z238 s238 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h239 : s239.Closed :=
  fcheck_sound z239 s239 [s238] ⟨h238,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h240 : s240.Closed :=
  fcheck_sound z240 s240 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h241 : s241.Closed :=
  fcheck_sound z241 s241 [s240] ⟨h240,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h242 : s242.Closed :=
  fcheck_sound z242 s242 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h243 : s243.Closed :=
  fcheck_sound z243 s243 [s241,s242] ⟨h241,⟨h242,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h244 : s244.Closed :=
  fcheck_sound z244 s244 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h245 : s245.Closed :=
  fcheck_sound z245 s245 [s244] ⟨h244,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h246 : s246.Closed :=
  fcheck_sound z246 s246 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h247 : s247.Closed :=
  fcheck_sound z247 s247 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h248 : s248.Closed :=
  fcheck_sound z248 s248 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h249 : s249.Closed :=
  fcheck_sound z249 s249 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h250 : s250.Closed :=
  fcheck_sound z250 s250 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h251 : s251.Closed :=
  fcheck_sound z251 s251 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h252 : s252.Closed :=
  fcheck_sound z252 s252 [s248,s249,s250,s251] ⟨h248,⟨h249,⟨h250,⟨h251,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h253 : s253.Closed :=
  fcheck_sound z253 s253 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h254 : s254.Closed :=
  fcheck_sound z254 s254 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h255 : s255.Closed :=
  fcheck_sound z255 s255 [s253,s254] ⟨h253,⟨h254,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h256 : s256.Closed :=
  fcheck_sound z256 s256 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h257 : s257.Closed :=
  fcheck_sound z257 s257 [s256] ⟨h256,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h258 : s258.Closed :=
  fcheck_sound z258 s258 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h259 : s259.Closed :=
  fcheck_sound z259 s259 [s258] ⟨h258,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h260 : s260.Closed :=
  fcheck_sound z260 s260 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h261 : s261.Closed :=
  fcheck_sound z261 s261 [s260] ⟨h260,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h262 : s262.Closed :=
  fcheck_sound z262 s262 [s261] ⟨h261,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h263 : s263.Closed :=
  fcheck_sound z263 s263 [s255,s257,s259,s262] ⟨h255,⟨h257,⟨h259,⟨h262,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h264 : s264.Closed :=
  fcheck_sound z264 s264 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h265 : s265.Closed :=
  fcheck_sound z265 s265 [s264] ⟨h264,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h266 : s266.Closed :=
  fcheck_sound z266 s266 [s263,s265] ⟨h263,⟨h265,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h267 : s267.Closed :=
  fcheck_sound z267 s267 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h268 : s268.Closed :=
  fcheck_sound z268 s268 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h269 : s269.Closed :=
  fcheck_sound z269 s269 [s268] ⟨h268,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h270 : s270.Closed :=
  fcheck_sound z270 s270 [s269] ⟨h269,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h271 : s271.Closed :=
  fcheck_sound z271 s271 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h272 : s272.Closed :=
  fcheck_sound z272 s272 [s271] ⟨h271,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h273 : s273.Closed :=
  fcheck_sound z273 s273 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h274 : s274.Closed :=
  fcheck_sound z274 s274 [s273] ⟨h273,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h275 : s275.Closed :=
  fcheck_sound z275 s275 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h276 : s276.Closed :=
  fcheck_sound z276 s276 [s270,s272,s274,s275] ⟨h270,⟨h272,⟨h274,⟨h275,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h277 : s277.Closed :=
  fcheck_sound z277 s277 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h278 : s278.Closed :=
  fcheck_sound z278 s278 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h279 : s279.Closed :=
  fcheck_sound z279 s279 [s276,s277,s278] ⟨h276,⟨h277,⟨h278,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h280 : s280.Closed :=
  fcheck_sound z280 s280 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h281 : s281.Closed :=
  fcheck_sound z281 s281 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h282 : s282.Closed :=
  fcheck_sound z282 s282 [s281] ⟨h281,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h283 : s283.Closed :=
  fcheck_sound z283 s283 [s282] ⟨h282,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h284 : s284.Closed :=
  fcheck_sound z284 s284 [s279,s280,s283] ⟨h279,⟨h280,⟨h283,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h285 : s285.Closed :=
  fcheck_sound z285 s285 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h286 : s286.Closed :=
  fcheck_sound z286 s286 [s285] ⟨h285,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h287 : s287.Closed :=
  fcheck_sound z287 s287 [s286] ⟨h286,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h288 : s288.Closed :=
  fcheck_sound z288 s288 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h289 : s289.Closed :=
  fcheck_sound z289 s289 [s288] ⟨h288,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h290 : s290.Closed :=
  fcheck_sound z290 s290 [s284,s287,s289] ⟨h284,⟨h287,⟨h289,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h291 : s291.Closed :=
  fcheck_sound z291 s291 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h292 : s292.Closed :=
  fcheck_sound z292 s292 [s239,s243,s245,s246,s247,s252,s266,s267,s290,s291] ⟨h239,⟨h243,⟨h245,⟨h246,⟨h247,⟨h252,⟨h266,⟨h267,⟨h290,⟨h291,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h293 : s293.Closed :=
  fcheck_sound z293 s293 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h294 : s294.Closed :=
  fcheck_sound z294 s294 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h295 : s295.Closed :=
  fcheck_sound z295 s295 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h296 : s296.Closed :=
  fcheck_sound z296 s296 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h297 : s297.Closed :=
  fcheck_sound z297 s297 [s293,s294,s295,s296] ⟨h293,⟨h294,⟨h295,⟨h296,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h298 : s298.Closed :=
  fcheck_sound z298 s298 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h299 : s299.Closed :=
  fcheck_sound z299 s299 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h300 : s300.Closed :=
  fcheck_sound z300 s300 [s297,s298,s299] ⟨h297,⟨h298,⟨h299,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h301 : s301.Closed :=
  fcheck_sound z301 s301 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h302 : s302.Closed :=
  fcheck_sound z302 s302 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h303 : s303.Closed :=
  fcheck_sound z303 s303 [s301,s302] ⟨h301,⟨h302,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h304 : s304.Closed :=
  fcheck_sound z304 s304 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h305 : s305.Closed :=
  fcheck_sound z305 s305 [s304] ⟨h304,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h306 : s306.Closed :=
  fcheck_sound z306 s306 [s2,s24,s186,s237,s292,s300,s303,s305] ⟨h2,⟨h24,⟨h186,⟨h237,⟨h292,⟨h300,⟨h303,⟨h305,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h307 : s307.Closed :=
  fcheck_sound z307 s307 [s306] ⟨h306,True.intro⟩ (by decide +kernel)

private theorem close0 : (State.scan 567 968 15 6).Closed := h307

end OddWeirdFourAfterFifteenCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdFourAfterFifteenCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdFourAfterFifteenCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdFourAfterFifteenCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdFourAfterFifteenCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdFourAfterFifteenCertificateCoordinates.divisorSum [x] *
          OddWeirdFourAfterFifteenCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdFourAfterFifteenCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdFourAfterFifteenCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdFourAfterFifteenCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdFourAfterFifteenCertificateArithmetic.State.scan 567 968 15 6).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  change OddWeirdFourAfterFifteenCertificateArithmetic.Search 567 968 15 6 at h
  have run := h
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdFourAfterFifteenCertificateCoordinates.TailFits (15) (xs ++ [(q,e)]) := by
    generalize hp : ((15):ℕ) = p at fits ⊢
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
    (OddWeirdFourAfterFifteenCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdFourAfterSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdFourAfterSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  exact transport OddWeirdFourAfterFifteenCertificateArithmetic.close0
