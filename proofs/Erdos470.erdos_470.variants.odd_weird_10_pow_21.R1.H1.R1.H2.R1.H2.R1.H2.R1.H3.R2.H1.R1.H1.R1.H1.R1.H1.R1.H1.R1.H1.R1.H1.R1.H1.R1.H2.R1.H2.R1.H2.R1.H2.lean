import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
The kernel checks this finite certificate by evaluating the exact integer
bounds and divisor subset residues at each leaf.

Checker, soundness proofs and transport by Maurizio Parton with Codex, taken from
the accepted proofs of the sibling steps. Uses the coordinate lemmas from #15985.
The certificate data below were generated with Claude Code.
-/

-- Credit: Maurizio Parton with Codex (checker, soundness proofs, transport)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.lean

namespace OddWeirdThreeEightThirteenCertificateCoordinates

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


end OddWeirdThreeEightThirteenCertificateCoordinates

namespace OddWeirdThreeEightThirteenCertificateCoordinates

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

end OddWeirdThreeEightThirteenCertificateCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Power 189 320 13 1 4`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeEightThirteenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeEightThirteenCertificateCoordinates

namespace OddWeirdThreeEightThirteenCertificateCoordinates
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

end OddWeirdThreeEightThirteenCertificateCoordinates

namespace OddWeirdThreeEightThirteenCertificateCoordinates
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

end OddWeirdThreeEightThirteenCertificateCoordinates






namespace OddWeirdThreeEightThirteenCertificateIntervals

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


end OddWeirdThreeEightThirteenCertificateIntervals

namespace OddWeirdThreeEightThirteenCertificateResidues

open OddWeirdThreeEightThirteenCertificateIntervals Finset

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

end OddWeirdThreeEightThirteenCertificateResidues


namespace OddWeirdThreeEightThirteenCertificateTerminal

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

end OddWeirdThreeEightThirteenCertificateTerminal

namespace OddWeirdThreeEightThirteenCertificateArithmetic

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

end OddWeirdThreeEightThirteenCertificateArithmetic

namespace OddWeirdThreeEightThirteenCertificateFloors

open OddWeirdThreeEightThirteenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeEightThirteenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeEightThirteenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeEightThirteenCertificateFloors

namespace OddWeirdThreeEightThirteenCertificateFloors

open OddWeirdThreeEightThirteenCertificateCoordinates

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

end OddWeirdThreeEightThirteenCertificateFloors

namespace OddWeirdThreeEightThirteenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeEightThirteenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeEightThirteenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeEightThirteenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeEightThirteenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeEightThirteenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeEightThirteenCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeEightThirteenCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeEightThirteenCertificateFloors

namespace OddWeirdThreeEightThirteenCertificateArithmetic

open OddWeirdThreeEightThirteenCertificateCoordinates OddWeirdThreeEightThirteenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeEightThirteenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeEightThirteenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeEightThirteenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeEightThirteenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeEightThirteenCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeEightThirteenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeEightThirteenCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeEightThirteenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeEightThirteenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeEightThirteenCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeEightThirteenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeEightThirteenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeEightThirteenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeEightThirteenCertificateResidues.closed n s || OddWeirdThreeEightThirteenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeEightThirteenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeEightThirteenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeEightThirteenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeEightThirteenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeEightThirteenCertificateArithmetic


namespace OddWeirdThreeEightThirteenCertificateArithmetic

open OddWeirdThreeEightThirteenCertificateCoordinates OddWeirdThreeEightThirteenCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeEightThirteenCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeEightThirteenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeEightThirteenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeEightThirteenCertificateArithmetic

namespace OddWeirdThreeEightThirteenCertificateArithmetic
open OddWeirdThreeEightThirteenCertificateCoordinates
open OddWeirdThreeEightThirteenCertificateFloors OddWeirdThreeEightThirteenCertificateResidues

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
  OddWeirdThreeEightThirteenCertificateTerminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdThreeEightThirteenCertificateTerminal.lastPrime n s)))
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
  let total := sigma*OddWeirdThreeEightThirteenCertificateTerminal.powerSum q e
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


private def s0 : State := .scan 31941 58560 41 4
private def z0 : Certificate := (decode 4096 0x7bc79ef1eaaaaab57dd8f3d5559ef55983de3cf78f7aaaaaaf5f763cf55563de3cf78f7aaaaab37dd98f1eaaab3cf78f3de3cf5555557afbb1ef1e7bc7bd555555abeec78f7aaaab3c7bd563cf556f5598f59ef6f567bd9bd59e67ac799bd56f56f5).1
private def s1 : State := .scan 1181817 2225280 43 3
private def z1 : Certificate := (decode 4096 0x3cf78f3deaaaabf7dd8f0f1ef556f55556678f1ef1e7aaacdeaaaac1e7bc79ef555556efbb3378f3de3cf1eaaaaaabb7dd81ef1e7bc7aaaaaab3330f1ef556f1ef556f1e7aaade7ab7bd555560f3d559981ef1ef55559998f37aaab1e666f555).1
private def s2 : State := .power 31941 58560 37 1 3
private def z2 : Certificate := (decode 4096 0x3cf7879ef1e78f0f7aaaaaaaabf7dd8f0f1ef556f555560f56f5559ef1e1e7bcf79e03cf3d555555555555c9fbb1e3cf1e1e7bcf7bd555555555e1fbb1e1e3cf78f7aaaaab787b7aaaaaaacc78f1ef7aaaaacf3cf78f3c7879eaaaaaaaabf7dd8f0f1e7bd555bc79eaab7aaaab3c787b37aaab7aaaccf7bcf1e1e7bcf79e0f55555555555b1fbb0f78f3c7879ef55555555707eec7878f3def5555bdeaaaaacdef1e1e7bcf79e03cf3d555555555555627eede78f0f3de7bcf03d55555555555b1fbb3cf78f3c7879ef7aaaaaaaaae0fdd8f0f1e7bc7aaaaade3cf78f7aaaaab78f3de7aaaab78f55555566fab).1
private def s3 : State := .scan 990171 1873920 47 3
private def z3 : Certificate := (decode 4096 0x1e3c3c79ef1e7bd555555bc79ef1e7bd555555bc79ef1e7aaaaaade0f7bd5667bcf5567bd9bd555555879ef1e78f0f7aaaaaaaac0fdd999878f3de3deaaaaacde3cf78f3d5555566f0f67bdeab33de7aab3cdeaaaaaac078f3deaaadef5566663dedef5bd555).1
private def s4 : State := .power 990171 1873920 43 2 2
private def z4 : Certificate := (decode 4096 0xf3de7bcf01e78f783deaaaaaaaaaaaaab73f763c3cf78f3c7879ef55555555581fbb783de3deaaacf0f7aacf5555555561ef3de780f3c7bc7aaaaaaaaaaab0bf7679ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f763c1ef1e78f0f3deaaaaaaaae0fddbcf78f3c7879ef55555555581fbb78f3de3cf55558f1ef55661ef558f3d558f5555555559e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf7663c79ef1e78f0f3deaaaaaaaae0fdd9bc1ef1ef555667bc79eaaab3de3deaacde3deab1eaaaaaaaab).1
private def s5 : State := .power 990171 1873920 41 2 2
private def z5 : Certificate := (decode 4096 0x1ef1ef07bc78f3deaaaaaaaab81fdd87bcf01e78f783de3c7bd55555555555555797eec7878f3c7879ef3def555555555787eede0f78f3deaaaacf0f7aac3dbd55555555566f0f78f1ef555556c3fbb0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb1ef07bc78f3c78f783de7bc0f03cf7bd555555555555555555555555c0feecf3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9ef3c079e3de0f78f1e78f55555555555555555e5fbb1e079e3c3cf79ef55555555647eec79e3c3cf79ef7aaaaaaaaac8fddbc79e3c3cf79ef3d555555555787eede0f78f3deaaaaccf78f3cf555559ef1e7bd5559bc79ef5558f3d558f3d67aaaaaaaaaab).1
private def s6 : State := .scan 36636327 71208960 47 2
private def z6 : Certificate := (decode 4096 0x1e3de0f78f1e78f1ef07bcf781e079ef3cf55555555555555555555555555c0feec1ef3c3d555797eecccc1e1ef555a9fbb3c3cf79ef3c079e3deaaaaaaaaaaaab53f767879ef3de780f3c7bdeaaaaaaaaaaaaad4fdd8f0f3de7bcf01e78f79eaaaaaaaaaaaaaae4fddbc0f591fbb1e78f0f3de7bdeaaaaaaaab23f766f1e78f0f3de7bcf7aaaaaaaaaabc3f763d9bc79e3c3cf79ef7aaaaaaaaaacde3cf1e1e7bdeaaaaaaab31e7bd599e3d559e7accf5555555555).1
private def s7 : State := .power 990171 1873920 37 3 2
private def z7 : Certificate := (decode 4096 0x3cf79e7bc78f3c78f7bd55555555623fbb1e03cf79ef3c079e3de0f7aaaaaaaaaaaaaaaccfddbc1e78f0f3de7bcf07aaaaaaaaaaaba3f767bc1e3c3deaaaab3d555555555559ef1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555556cbfbb3cf78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f763c0f3de7bcf01e78f78f5555555555555d9fbb0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f76f1e79e3c3cf79ef3c1eaaaaaaaaaaae8fdd8f1e78f0f3de7bdeaaaaaaaaab30f3c7879ef3deaaaaaaaab31e78f0f7aaaaac7b31eaaaaaaaaaaaab).1
private def s8 : State := .scan 990171 1873920 37 3
private def z8 : Certificate := (decode 4096 0x27f33de3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555555555555555555555555555555557fbfbb37bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f76f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de783d555555555555555555555555555555555555633fbb0feaad7e67e78f3de7bcf01e78f783de7aaaaaaaaaaaaaaabb3f76f0f3de7bcf01e78f783d555555555555557a7eec1e78f0f3de7bd5555555747eecccc3cf78f3deaaaac0fddbcf78f3c787bd5555555607eede7bc79e3c3cf55555555607eecf3de3cf1e1e7bd555555555fbeede0f7ab3de3deaaaccf78f3deaaaacf78f3d5566f1ef558f563d5555555567d55).1
private def s9 : State := .scan 30695301 58150080 41 3
private def z9 : Certificate := (decode 4096 0x1ef1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f7679e78f783de3c79ef55555555555ddfbb31e0f1e1e7bcf79e03deaaaaaaaaaaabe3f766f1e7bc79e3c3cf7aaaaaaaaac78f3c787bd55555566f1e79eaaac79eb3deaaaaaaaaaab379e3c7bc1ef1e7bd55559e1ef558f7aaaaaaaaab33de7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd98f1ef78f3c7879ef3deaaaaaaaaad0fdd9bc1ef1e7bd555599ef1e79eaaaab3de3deaacde3cf5563cdedeaaaaaaaaacf1e0f3de3cf7aaaaafdf766f1e7bc79eaaab1e3d566f3d6f555555598f1e6f55555).1
private def s10 : State := .power 30695301 58150080 37 1 2
private def z10 : Certificate := (decode 4096 0x1e7bcf1e3de1e3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd9ef078f0f3de7bd5555555bd5555555555667bde78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef555555555555555555555555555555555555555555555555555555555555555555555555555559a7fbb378f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f7678f1e79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f766f078f0f3de7bd5555557c7eecde78f0f3de7bcf03d55555555555b1fbb3c79e3c3cf79ef7aaaaaaaaac8fdd9bc3d99e3c3cf7bd5555559e3c3deaaab31eaaaaaaaaaaaab).1
private def s11 : State := .power 926289 1756800 43 1 2
private def z11 : Certificate := (decode 4096 0xf1e3de0f78f3c7879ef5555555559e1e7bd5561edeaaaaaaaaac3cf1ef07bd555555ddfbb31e0f1e1e7bcf79e0f55555555557c7eecde3cf78f3c7879ef5555555558f1e78f0f7aaaaaaacde3cf7aaac79eb3deaaaaaaaaaacc03cf1ef55555737eecc0f3c7bc1ef1e3cf1e3de0f79ef3d555555555555555555555cdfbb301e7bcf7bd5555667eecccc1e7bd5747eeccf3c7879ef3de781eaaaaaaaaaaaba3f766f07bdeab3de3cf1e1ef5555555599ef1e78f0f3deaaaaaaaab3de3cf3d55566f1e78f555587b33deacf37aaaaaaaaaab).1
private def s12 : State := .scan 926289 1756800 41 3
private def z12 : Certificate := (decode 4096 0xf79e3c7bc0f3c7879ef3def55555555591fbb3c3cf1e1e7bd555555583deadeaaaaaaaaab3787bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f7678f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd98f1ef0f3de7bcf01e78f78f55555555555555e9fbb3781e7bd5591fbb31e78f0f3de7bcf555555555647eecf78f3c7879ef3deaaaaaaaaacde3cf1e1e7bdeaaaaaaab1e679eab3decdeaaaaaaaaaab37c1e3de0f78f3deaaaacf0f7aacf5555555663c79ef1e78f0f3de7bd555555555707eecde0f78f7aaab33de3cf3d555567bc7bd559bc79eaac7aaaaaaaacc0f783deadeaaab3330f7acde3d566f55555).1
private def s13 : State := .scan 34272693 66758400 43 2
private def z13 : Certificate := (decode 4096 0x1ef01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab88ff7678f1ef79e03cf1ef07bc78f3c7aaaaaaaaaaaaaaaab2bf766f1ef0f3de7bcf01e78f78f55555555555555e9fbb33c3cf79ef3c079e3de7aaaaaaaaaaaaaad4fdd9ef1e1e7bcf79e03cf55555555555589fbb378f3c7879ef3def5555555599e3c3cf79ef3deaaaaaaaab3c7879ef3def555555598f0f3d5566f555555555555).1
private def s14 : State := .power 926289 1756800 37 1 2
private def z14 : Certificate := (decode 4096 0x3cf79e3c7bc0f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd9ef078f0f3de7bcf0f5555555555679eaaaaaaaaaaaacf79e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555558e7fbb3c7803cf1ef07bd55555555cdfbb378f1e7bcf79e03cf1ef07bd55555555555555d9fbb0f0f3de7bcf01ef55555555556a7eecde3cf1e1e7bcf79e1eaaaaaaaaaac1e1e7bcf7bd5555556603cf79ef555559bd555555555555599e783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade1ff766fab).1
private def s15 : State := .scan 28714959 56217600 67 2
private def z15 : Certificate := (decode 4096 0x78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd98f1e78f1ef07bcf781e079ef3c7bc1e3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f76783de3c79e3c7bc1ef3de0781e7bcf1ef07aaaaaaaaaaaaaaaaaaaaaaaaaaaba1fdd9bcf1ef07bc78f3c78f783de7bc0f03deaaaaaaaaaaaaaaaaaaaaaaabfbf763c0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd980f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaab1bf767bcf01e78f783de3c79e3c7bcf5555555555555555555d5fbb31ef79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaae2fdd9879ef3de780f3c7bc3d555555555559bcf79e03cf7aaaaaacf3d555555555555).1
private def s16 : State := .scan 779009049 1479225600 37 3
private def z16 : Certificate := (decode 4096 0x3def3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadebfdd9e3c0f3c7bc1ef1e3cf3d55555555555677eecde3de7bcf79e03cf1ef07bc78f55555555555555557e7eec0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f766f1e78f0f3de7bcf07aaaaaaaaaaac1e1e7bcf79e1eaaaaaaaaacc079ef3def55555661e7bd555555555555555e3eecf79e3c7bc1e3c3cf79ef3c07bd555555555557c7eecf0f3c7879ef3def55555555560f1e1e7bd555556f55555555559bcf3de0f78f1e78f1ef07bcf78f55555555555555555683fbb31e07879ef3de780f3cf555555555555727eecde3def1e78f0f3de7bdeaaaaaaaaab43f763c79e3c3cf7aaaaaaaacde3cf1e1e7aaaaaaac79e7aac7b37aaaaaaaaaab3c78f783de3cf7aaaab3c3cf7aaac3dbd5555555598f0f0f6f5566f555555).1
private def s17 : State := .scan 22591262421 42897600960 31 3
private def z17 : Certificate := (decode 4096 0x1e78f783de7bc0f03cf79e3def5555555555555773fbb3c3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaabd1fdd81ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaae07f7678f0f1e7bcf01e78f783de3c7aaaaaaaaaaaaaaab79e3c079e3de0f7aaaaaaaaaab0079e3de3d5555555601ecf555555555555555555558beec7bde7bc1e7aaabedfdd8f1e0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fddbc3cf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd9ef078f0f3de7bcf07aaaaaaaaaaacf1e1e7aaaaaaaaaaaaaaaf1f7679bcf79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaaadefdd8f1ef1e1e7bcf79e03cf3d555555555555627eede1ef1e78f0f3de7bd555555555a1fbb3c3cf1e1ef55555560f7ab7aaaaaaaaab3c78f783de3cf7aaaab3c3deab1ef5555555563c3c3dbd55bd5555555).1
private def s18 : State := .power 31941 58560 29 1 3
private def z18 : Certificate := (decode 4096 0x1f3fb79e3de3cf79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555dcfeec7f27f766f1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f763c7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fdd879e3de0f7aaaaaabbbf7661e03cf1ef5555557d7eecc3c79ef3c1eaaaaacde7bcf01e78f783deaaaaaaaaaacf01ef6f555555555555555555562fbb07f559bc78f7807bcf781e07aaaaaaaaaad67f7679e3c79e3c7bc1ef3de07bd555555555555555a8feec3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555603fbb3c7879ef3c780f3c7bc7aaaaaaaaacf00f6f55555555555555555555f3eeccde3c79ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabadfdd9bcbf55555b3eec3f3eaab).1
private def s19 : State := .scan 734643 1405440 59 3
private def z19 : Certificate := (decode 4096 0x787f8fdd9e1ef5587b7aaaaab3787b33c7879ef3de780f3d555555555555f1fbb3cf3c7879ef3de787aaaaaaaaaaae8fdd9bc79e3c3cf79ef3d55555555563cf1e1e7bdeaaaaaac1e1ef555598f555555566f1e7bc79ef5558f7b7aaab33de3cf1e1e7aaaaaaab378f3c7aaaac3d99ef5679bd55559ef1e79eaaac79eb3d5566f0f667adeab3d5555).1
private def s20 : State := .scan 734643 1405440 47 3
private def z20 : Certificate := (decode 4096 0x1e3de1f3bf7679ef3c1eaaab2bf761e7bcf79e1eaaaaabf3f7678f0f3def55555555555555663c79e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca7f766f1e3cf1ef07bc78f3c78f783de7bc0f3d5555555555555555555555677eecf01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf766f7bcf01e78f783de3c79e3d555555555555555595fbb1ef3de7bcf01e78f783de3c7bd55555555555555557e7eecf1e7bcf79e03cf1ef07bd55555555555555d9fbb301e7bcf79e03cf1ef555555555555661e3cf79e0f5555566f3de7adeaaaaaaaaaaaaaaab303de0f3deab73f7678787bd555c9fbb078f0f7aaaaadeaaaaaab3331f555).1
private def s21 : State := .scan 31589649 61839360 67 2
private def z21 : Certificate := (decode 4096 0x3de3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bd5555555555555555555555555555555d8feecde3c79e3c7bc1ef3de0781e7bcf1ef078f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f767bc1ef1e3cf1e3de0f79ef03c0f3de78f79eaaaaaaaaaaaaaaaaaaaaaaaaaac87f766f3c7bc1ef1e3cf1e3de0f79ef03c0f7aaaaaaaaaaaaaaaaaaaaaaaafefdd8f01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf766f01e78f783de3c79e3c7bc1ef3d555555555555555555557d7eecf7bcf01e78f783de3c79e3d555555555555555595fbb31e7bcf79e03cf1ef07bc78f3d5555555555555555617eecc3cf79ef3c079e3def55555555559bcf79e03cf7aaaaaacf3d555555555555).1
private def s22 : State := .scan 1234934883 2421573120 67 2
private def z22 : Certificate := (decode 4096 0x3c1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555555555555555555564bfbb3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd9bde78f1ef07bcf781e079ef3c7bc1e3c78f78f3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd8f783de3c79e3c7bc1ef3de0781e7bcf1ef07aaaaaaaaaaaaaaaaaaaaaaaaaaaac87f767bc7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f7663c1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb30f1e7bcf01e78f783de3c79ef555555555555555559bcf79e03cf1ef07bcf555555555556780f3c7aab0f59bd5555555555555555).1
private def s23 : State := .scan 734643 1405440 41 3
private def z23 : Certificate := (decode 4096 0x3cf1ef1e7bc03deaae87f7678f0f3de78f01ef555559e07aaaaaaaaaaaaaaaaaab17dd99e3cf3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555557b9feecde5faaaac5f766f1e3de3cf3def07f7603cf1ef55557b7eecf1e1e7bcf1e1eaab3d5555555555555557cfbb1e3de3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae27f767bdef07bc78f3c78f783de7bc0f03cf79e3def55555555555555555555555555783fbb1e1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf7678f0f3de78f01e78f7aaaaaaab3c1eaaaaaaaaaaaaaaaaaaf9f766f1e3cf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc3d5555555555555555555555555555555555555555555555555a6feecde1faaaaad9f767d5).1
private def s24 : State := .scan 27181791 53406720 79 2
private def z24 : Certificate := (decode 4096 0x7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f766f3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf3d55555555555555555555555555555555555555557f3fbb3cf783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd98f3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd9879e78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd9bcf781e78f783de3c79e3c7bc1ef3de7aaaaaaaaaaaaaaaaaaaaab9bf767803c7bc1ef1e3cf7aaaaaaaaaab33c7bc1ef1e3cf3d5555555555678f783de3c79e7aaaaaaaaaacc7bc1ef555555555555555555).1
private def s25 : State := .power 734643 1405440 37 1 2
private def z25 : Certificate := (decode 4096 0x3def1e7bc79e3c3cf79e79e3de0f7bd555555bdfbb3c01e3de3d55559e3d55555555555555555559beedef1e3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f3d5555555555555555555555555555555555555555555555555555555555555570dfeecf78f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f555555555555555555555555555555555555555555555557ebfbb3c7879ef3def3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaadefdd9e00f1ef07bc78f3c78f7bd5555555555555678f783c3c7aaacf5555555555555555555555559beeccf3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd73ff766f1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaafb3fdd987bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab94ff767bde0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd0ff766f1f555557afbb).1
private def s26 : State := .scan 22773933 44974080 131 2
private def z26 : Certificate := (decode 4096 0x3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef55555555555555555555555555555555555555555568bfbb31ef07bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc3d5555555555555555555555555555555c4feec0f3c78f7bd55555598f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef3d5555555555555555555555555555555583cf5599e3c7bc1ef3de0781e7bcf1ef078f1e7aaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaab31e3de0f79ef03c0f3de78f783cf55555555555555555555663de0f79ef03c0f3de79eaaaaaaaaaab1e0781e7bd555555566f03c0f3def5555555581e7acf555555555555555555555).1
private def s27 : State := .scan 22773933 44974080 89 2
private def z27 : Certificate := (decode 4096 0x3cf1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0783d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555cb3feecc3cf78f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6cff766f3def0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0f55555555555555555555555555555555555555555555555555555555555555987fbb3c03c0f3de78f7bd555555562bfbb31e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f767d5555555555).1
private def s28 : State := .scan 388626147 744883200 47 3
private def z28 : Certificate := (decode 4096 0x1e3c7bc1e78f1ef07bcf781e07aaaaaaaaaaaaaaabf1fdd9e3de0f78f1e78f1ef07bcf781ef5555555555555555555683fbb00f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9e3c3cf79e3c079e7aaaaaab3c1eaaaaaaaaaaaaaaaaaab31e1e0f3de7bcf01e78f783def555555555555556e7eecf0f0f3de7bcf01e79eaaaaaaaaaaaae4fdd83c7879ef3de783d5555555555679eaaaaaab378f079e3c3cf79ef7aaaaaaaaac8fdd9bc79e3c3cf79ef7aaaaaaaaab1e78f0f3d555558f663d5555581e78f0f3deaaaaaaac1ef56f5566f1e79eab3deaab1e7bd5bd55555555).1
private def s29 : State := .scan 388626147 744883200 41 3
private def z29 : Certificate := (decode 4096 0x3cf78f3c3def5596feec1ef3de0781e7bcf7aaaaaaaaaaabb9fdd9e3c3cf79e01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf767803c7bc1ef1e3cf7aaaaaaaaaab3c7bc3d5555555555555555555555ebeecde78f78f781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd83def559cfeecde3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f763c3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feec3de0f78f1e7bd55555555a0feecc079e3de0f78f1ef55555555555edfbb30f0f79e03cf1ef07bd55555555555e5fbb379ef3c079e3de0f78f1eaaaaaaaaaaaaacf01e78f7aaadeaaaaaaaaaaaaaaaaaaac5f767d5).1
private def s30 : State := .scan 12047410557 23836262400 127 2
private def z30 : Certificate := (decode 4096 0x783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac53fdd9e3de0f3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555555555555555555555556dbfbb07bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd7f7601e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555556abfbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555556001e7bcf1ef078f1e3de3cf78f55555555555555555556079ef3c781e3c7bd5555560f5555555555555555555555555555555).1
private def s31 : State := .scan 8938401381 17132372160 43 3
private def z31 : Certificate := (decode 4096 0x3f2fbb3c7bc7bc0f3de78f783c78f1ef1e7bc1e0f555555555555555555555558afeecf0f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d55555555555555555555555555555793fbb03de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555557c3fbb3c7878f3de780f3c7bc1ef1e3cf3d55555555555555555bcf1e03cf1ef07bc78f5555555555555600f3c7bc1ef7aaaaaaaaaac01e3deaab0f5bd555555555555555555558beecf1e3de3de3c79e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555556a3fbb3cf3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555555bdfbb0f01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf7678f0f3de78f01ef555559eaaaaaaaaaaaaaaaac78f78f1e7bcf79e03cf1ef07bd55555555555555d9fbb3cf1e1e7bcf79e03cf3d555555555555627eec1e3c3cf79ef3c3d55555555559e7aaaaaaade0f0f3c7879ef3deaaaaaaaab078f0f7aaaaacf55559e07bd5bd56f55555555).1
private def s32 : State := .scan 8938401381 17132372160 31 3
private def z32 : Certificate := (decode 4096 0x78f3de7bcf01e78f7803deab9dfdd9ef07bd555b6feec1ef3c7bc1ef5555555fafeec03cf79e3de1eaaaaaaaad57f7678781e079ef3c7bdeaaaaaaaaaab45fdd8f781e7bc0f03cf7aaaaaaaaab1ef03c0f3deaaaaaaaab3c0781e7bd55555558007aaacf555555555555555555555555555555767eec78f3de1ecf1e1e3c78f783de7bc0f03cf79e3de0f1e3c7bc7bd555555555555555555555555555693fbb79e7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feec0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb0078f783de3c79e3c7bc1ef3de07bd55555555555555555555583de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaab1ef03c78f3c78f7bd55555555878f3cf5555581e79eaaac1e7aacf3d555555555555555555555555556efbb3cdf555).1
private def s33 : State := .power 31941 58560 23 3 3
private def z33 : Certificate := (decode 4096 0xf1e079e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaae6fdddfaac7bc79ef3de78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb47fdd9e01faaaaaaaabb3f763c78f01e78f3d5555555736ffbb3de3cf3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa3fdd9e3c3cf79ef7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feecf01e78f783de3c79e3c7bc1ef3de07bd5555555555555555555559e3de0f0f1e79eaaaab03cf3d55583cf55bd5555555555555555555555555bbeecfaaaab).1
private def s34 : State := .scan 31941 58560 23 4
private def z34 : Certificate := (decode 4096 0x13fcc7bde780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaab2bf76666f3c3cf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaaaab53f7666f3c1ef557fd7feecc8ff556c7eec0ff6feaaaac5fde3cf79e7bcf1ef7aaaaabb5fdd9e78f3c78f783de7bc0f03cf79ef5555555555555555555598feec781e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f76f0f3c7879ef3de783d55555555556c7eecf783c7879ef5555559eaaaaaaaaaaacf79e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf763c1ef1e78f0f3de7bd555555555707eede0f78f3deaaaacf0f7aacf55555555678f1ef07bc7aaacf7bd55555563c7aaaaaaacc9fc3faab2fd587e7d5555).1
private def s35 : State := .power 606879 1171200 73 1 2
private def z35 : Certificate := (decode 4096 0x3c7bde780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaaacafdd9e0f3de7bcf01e78f783def555555555555556e7eecc3c79ef3c079e7aaaaaaaab379ef3c0f55559eaaaaaaaaab0f79e03cf1ef07bc78f3cf555555555555555595fbb33de780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaaabcbf7678f1e7bcf79e03cf1ef07bcf555555555555555767eecc3cf79ef3c079e3def5555555555598f3de780f3cf555555556f3de780f3c7aaaaaaaaade7bcf01e7bd55555556f3de780f3d555555667bcf01eaaaacf7aaaaaaaaaab).1
private def s36 : State := .scan 606879 1171200 71 3
private def z36 : Certificate := (decode 4096 0x3def1ef07bc78f3c78f783de7bc0f03d5555555555555555555555603fbb79e3de0f78f1e78f1ef07bcf781e7aaaaaaaaaaaaaaaaaaaaaadefdd8f780f3c7bc1ef1e3cf1e3de7aaaaaaaaaaaaaaaaaafafdd9e0f79ef3c079e3de0f78f1ef5555555555555555617eecc0f79ef3c079e3de3d55555555555663cf79e03cf1ef5555555556f3de780f3c7bdeaaaaaaaaab1ef3c079e3deaaaaaaaab33de780f3d555559ef555555555559be0f1e1e3cf79e1eaaaab79e7b7aaaaaaaaccf1e1e7bcf79e03cf1eaaaaaaaaaaab30f3de7bcf03d555555663cf79e1eaaaab79ef3c1eaaaaade7bcf03d555556f3de783d5555667bcf5bd5555555678f03de7bd55663cf7aade7bdeaade6f55559879ef566f5555555).1
private def s37 : State := .scan 40660893 79641600 73 2
private def z37 : Certificate := (decode 4096 0xf07bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaae87f76f07bc78f3c78f783de7bc0f03cf79e3de7aaaaaaaaaaaaaaaaaaaaaaaaaab21fdd81e78f783de3c79e3c7bc1ef3de07bd55555555555555555555559dfbb30f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaabdbf7678f3de780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaaabcbf7661e7bcf79e03cf1ef07bcf55555555555555663cf79e03cf1ef07bd555555555555bcf79e03cf1ef07bdeaaaaaaaaaaaab79ef3c079e3de0f79eaaaaaaaaaaaaade7bcf01e78f783def555555555555667bcf01e78f79eaaaaaaaacf01ef55555555555555).1
private def s38 : State := .scan 35805861 70272000 73 2
private def z38 : Certificate := (decode 4096 0x79ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb9fdd8f79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555613fbb31e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f7678f1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaae07f7661e7bc079e3de0f78f1e78f1ef3d555555555555555557d7eecde7bcf01e78f783de3c79e3d55555555555555567803c7bc1ef55555599e3de0f79eaaaaaab3c7bc3d55566f555555555555555).1
private def s39 : State := .scan 2112545799 4147219200 73 2
private def z39 : Certificate := (decode 4096 0x1e781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555557cbfbb03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f763de3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555693fbb3c3de0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaf07f76601e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf76601e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb01e78f783de3c79e3c7bc1ef3def555555555555555555555637eecf01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf7667bcf01e78f783de3c79e3d55555555555555567803c7bc1ef7aaaaaab3c7bc1ef3d55555560f783deaaaab1ef07bdeaaaaac7bc3d55bd5555555555555555).1
private def s40 : State := .power 606879 1171200 59 1 2
private def z40 : Certificate := (decode 4096 0x78f3def5555bc78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd9ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f763de3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555693fbb3c7879ef3c780f3c7bc1ef1e3cf3d5555555555555559e00f1ef07bdeaaaaaadeaaaaaaaaaaaaaaaaade3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd9ef79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d555555555555555555555555555555555555555555555561bfbb33f5556f1e78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab80ff7663c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad77f76781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae57f766faaab).1
private def s41 : State := .scan 28523313 56217600 101 2
private def z41 : Certificate := (decode 4096 0x3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae57f766f3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f767807bc78f3c78f783de7bc0f03d555555555555555555c8feeccf78f1e78f1ef07bcf781e079ef3c7bc1e3d55555555555555555555555555588feecf0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb31ef07bc0f3cf555663cf1e3de0f79ef03deaaaaaaaaaaaaab07bd599e3c7bc1ef3de7aaaaaaaaaacf1e3de0f79ef7aaaaaaaab31e3de0f7bd555559bd555555555555555555).1
private def s42 : State := .scan 28523313 56217600 73 2
private def z42 : Certificate := (decode 4096 0x1e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf1dff763cf3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f0787bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c77fbb3c783cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca3fdd9879f5555555).1
private def s43 : State := .scan 1340595711 2643398400 131 2
private def z43 : Certificate := (decode 4096 0x1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f763c79e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555555e8feec78f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fddbc1ef1e3cf1e3de0f79ef03c0f3de79eaaaaaaaaaaaaaaaaaaaaab781e78f1ef07bcf781e07aaaaaaaaaaaaaaaab1e78f1ef07bcf781e07bd555555555555555563cf1e3de0f79ef03cf555555555555583c7bc1ef3de07aaaaaaaaaaacc0f783de7bc7aaaaaaaac7bc1ef3de1eaaaaaaaac781ef3def5555598f55555555555555).1
private def s44 : State := .scan 1340595711 2643398400 89 2
private def z44 : Certificate := (decode 4096 0x1e7bcf1e1e3c79e3c3cf0f07bd5555555555555555557a9feecc0f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae03fdd983de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2dfdd9e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfdd8f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd7f7667bdef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae17f767801e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec7f767d5555555555).1
private def s45 : State := .scan 606879 1171200 47 3
private def z45 : Certificate := (decode 4096 0x1ef1e78f0f3d5555555a1fbb37bcf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef03d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b95ffbb1ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555963feecf27f5555687eecf1fd707eec3c79ef1e7aaaaabb7dd99997ef1e7bc3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feec79e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecf1e1e3cf79e03cf1ef07bd555555555555bcf1e03cf1ef55555556781eaaaaaaaaaaaaaaccf7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feeccfd59f555555).1
private def s46 : State := .scan 26095797 51532800 157 2
private def z46 : Certificate := (decode 4096 0x79e7aaab1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def555555555555555555555555555555558f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef3d5555555555555555555555555555555583deaccf1e3de0f79ef03c0f3de78f783c78f3d5555555555555555555555555678f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaacc78f783de7bc0f03cf79e3de0f3d555555555555555555558f783de7bc0f03cf79e3de0f1eaaaaaaaaaaaaaaaaaaaab1e07bcf781e079ef3c7bc3d5555555555555555660f79ef03c0f3de79eaaaaaaaaaaade7bc0f03cf7bd5555555559e03c0f3deaaaaaaac0f03cf7bd55555556079eb3d55555555555555).1
private def s47 : State := .scan 26095797 51532800 127 2
private def z47 : Certificate := (decode 4096 0xf03cf7aaaaaf97f76781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555557cbfbb1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f763c0f03d5555568bfbb781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555555555555555a2feedef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd81ef3de07aaaaaace7f7661ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07bd5555555555555555555555555555555555557b3fbb78078f783def555555793fbb378f1ef07bcf781e079ef3c7bc1e3c78f78f3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fddbc7d5555555).1
private def s48 : State := .scan 26095797 51532800 101 2
private def z48 : Certificate := (decode 4096 0x1e3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555967fbb3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef3d555555555555555555555555555555555555555555555555555555555555555555555555555555ba7fbb783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac53fdd99ef7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc3d55555555555555555555555555555555555555555555555555555555555555e87fbb3c07d555555).1
private def s49 : State := .scan 1122119271 2217081600 127 2
private def z49 : Certificate := (decode 4096 0xf3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bd55555555555555555555555555555555555555555555555555a6feec79ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaab75fdd98f783de3de3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba9fdd8f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc0f783de7bc0f03cf79e3de0f1e3c7bc7bd5555555555555555555555555598f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaacf781e079ef3c7bc3d55555555555581e079ef3deaaaaab03cf5555555555555555555555555).1
private def s50 : State := .scan 48251128653 95335680000 131 2
private def z50 : Certificate := (decode 4096 0xf3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f7603c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba5fddbc00f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb7878f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f760f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f783de7bc0f03cf79e3de0f1e3c7bc79ef55555555555555555555555555563de079ef03c0f3de78f783cf55555555555555558f781e079ef3c7bc1ef5555555555555559e03c0f3de78f787aaaaaaaaaaaab000f3de7bd55555607bd55555555555555555555555).1
private def s51 : State := .power 606879 1171200 43 1 2
private def z51 : Certificate := (decode 4096 0xf78f0f3de7bdeaaaaaab13f76f1e1e7bc79e3c3cf79e07879e1e78f03de00f1ef55555555555555555555555555555f57fbb79e78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab24ff7678078f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f76bf55555555555589fbb78f0f3de7bcf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc4ff767807eaaaaaaaaaab13f76f3c787878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e33feecc3c7bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2aff7667d55555b1fbb).1
private def s52 : State := .scan 1020163599 2017977600 173 2
private def z52 : Certificate := (decode 4096 0x79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaabf9fddbde7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555555555556f3fbb1e07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaab307bcf781e079ef3c7bc1e3c78f78f3de0f01ef555555555555555555555555555556f3de0781e7bcf1ef078f1e3de3cf783c07bd55555555555555555555555555556780f03cf79e3de0f3d555555555555560781e7bcf1ef078f1e3de3cf78f555555555555555555555560781e7bcf1ef078f1e3de3cf7bd555555555555555555807bcf7aaacc7b379e3de0f1e3deaaaaaaaab3c7bc1e7aaaade0f3d55583d5555555555555555555).1
private def s53 : State := .scan 1020163599 2017977600 127 2
private def z53 : Certificate := (decode 4096 0x78f07bcf7aaaaaaaac13fdd9e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf5555555555555555555555555555555555555555555555555555555555555555555559c7fbb01e7bcf01e3c1ef7aaaaaaaaaaaaaca3fddbc079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555555555711feec79ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf555555555555555555555555555555555555555555555555555555555907fbb783cf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef5555555555555555555555555555555555555555555555555569bfbb780f3de78f783c78f1ef1e7bc1e0f5555555555555555555557abfbb079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d55555555555555555555555555555555555555555555aafeec780781e7bcf1ef078f1e3de3cf78f5555555555555555555555e2feecc7d55555555555).1
private def s54 : State := .scan 18813249 37478400 617 2
private def z54 : Certificate := (decode 4096 0xf03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade003de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade781ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0f03cf1e1e0f0f07878f1e7878f3c3cf01e3d55555555555555555555555555555555580f3c78783c3c1e1e3c79e1e3cf0f3c078f5555555555555555555555555555555558078f0f078783c3c78f3c3c79e1e787aaaaaaaaaaaaaaaaaaaaaaaaaaac1e1e0f0f07878f1e7878f3c3cf0f555555555555555555555555558f0078783c3c78f3c3c7bd555555555555555560f007878f1e7bd5555555560f0f03deab0f6f5555555555555555555555555555555).1
private def s55 : State := .scan 18813249 37478400 547 2
private def z55 : Certificate := (decode 4096 0x1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555583c0f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7bc03c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bd555555555555555555555555555555555555555555555555555555555555555555555583c7878f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab78f07bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3def55555555555555555555555555555555555555555555555555555567d55555555555555555).1
private def s56 : State := .scan 18813249 37478400 499 2
private def z56 : Certificate := (decode 4096 0x1e1ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac01ff767803de00f1ef555555555581ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555600f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555555).1
private def s57 : State := .scan 18813249 37478400 479 2
private def z57 : Certificate := (decode 4096 0x78f078f1ef1ef5555555555983feecf1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab307fdd8780f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe07fdd800f1e0f1e3deaaaaaaaaaaae81ff7600f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae81ff761f55555).1
private def s58 : State := .scan 18813249 37478400 443 2
private def z58 : Certificate := (decode 4096 0xf78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf91ff76078f1ef7aaaaad11ff7661ef78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf61ff760f78f079eaaaaaae61ff766f3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa1ff76781f555555555).1
private def s59 : State := .scan 18813249 37478400 409 2
private def z59 : Certificate := (decode 4096 0xf0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555993feec1ef1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555de3feec1e79ef5718ffbb31ef78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad51ff767d55555555).1
private def s60 : State := .scan 18813249 37478400 383 2
private def z60 : Certificate := (decode 4096 0xf3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabae7fdd8f0f78783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c001eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabba7fdd9e783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabea7fdd87d555555).1
private def s61 : State := .scan 18813249 37478400 367 2
private def z61 : Certificate := (decode 4096 0x1e7bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555632ffbb1e1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a8bfeec79f5555).1
private def s62 : State := .scan 18813249 37478400 347 2
private def z62 : Certificate := (decode 4096 0x1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2b7fddbcf03cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557faffbb1e1f55555).1
private def s63 : State := .scan 18813249 37478400 317 2
private def z63 : Certificate := (decode 4096 0x1ef007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555971ffbb01e0f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad60ffdd8f07d5555555).1
private def s64 : State := .scan 5324149467 10643865600 3057 1
private def z64 : Certificate := (decode 4096 0x1e3c0f3c7801e0f78078003cf781e3cf03c7879e1e003de7bc0f0003de3c78f3c7bc0f3c0f783de01ef00f1e007807879ef3de003c3c0f1e0f79e3de3c1ef03c1ef0780f1e78f0f1e3c03c0f79e03c79e1e0f0f1e3c0078f783c079e3c01ef0780f3de0f01e787803cf1ef3c7bc0f3c00f001e07bcf1e3de3c007bc78078f03de3c0f00f79e3c079ef007800783c7bc1ef07bc1e3de0f783c7878000f07bc1e1e3c1e00f1e0781ef0078f3c78f007bc1e03c79ef3c003de078f00f0f1e3c01e01ef3c7bc78f078f03c0f007bc79e00f0f03d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s65 : State := .scan 18813249 37478400 283 2
private def z65 : Certificate := (decode 4096 0x1e078f1e03cf1e07878f3c001e00f07879e3de3c00781ef00f0f3c0f01e0f79e1e3c79ef3c7879ef1e0f783c3cf01e0f03de3cf780780f3c7878f3c01e1e0f1e3c3c1e0780f3c78f78001ef07879e03cf0f07eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf51ffdd83c079ef780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f7800f1ef1e78f01e3cf78f3c781e3c780f3c781e1e3cf0007803c1e1e78f78f001e07bc03c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab693ff767d55555555).1
private def s66 : State := .scan 5286522969 10568908800 3365 1
private def z66 : Certificate := (decode 4096 0xf7807bc03c7801e01e1e7bcf7800f0f03c783de78f78f07bc0f07bc1e03c79e3c3c78f00f03de780f1e78783c3c78f001e3de0f01e78f007bc1e03cf783c079e1e00f3c7bcf1ef03cf003c00781ef3c78f78f001ef1e01e3c0f78f03c03de78f01e7bc01e001e0f1ef07bc1ef078f783de0f1e1e0003c1ef07878f07803c781e07bc01e3cf1e3c01ef0780f1e7bcf000f781e3c03c3c78f007807bcf1ef1e3c1e3c0f03c01ef1e7803c3c003cf79e3de079e03c000783c781e03c783c0f79e3c3c783de780f1e3cf1ef07bc03c0f0f007bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s67 : State := .scan 5211269973 10418995200 3989 1
private def z67 : Certificate := (decode 4096 0x1e07bcf1e3de3c007bc78078f03de3c0f00f79e3c079ef007800783c7bc1ef07bc1e3de0f783c7878000f07bc1e1e3c1e00f1e0781ef0078f3c78f007bc1e03c79ef3c003de078f00f0f1e3c01e01ef3c7bc78f078f03c0f007bc79e00f0f000f3de78f781e780f0001e0f1e0780f1e0f03de78f0f1e0f79e03c78f3c7bc1ef00f03c3c01e78f03de3c78f0003c780f3c3c1e1e07803cf79e001e078f78078f1e03c1e03cf0001e3c78f0f1e7bc0f1e7bc7800f1ef3c01ef3c0f78f3c001e3c79e1e0f0000f00f78f3de7bc1e03c79e1e0f3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s68 : State := .scan 18813249 37478400 277 2
private def z68 : Certificate := (decode 4096 0x1e03cf1e3de0007bc1e1e780f3c3c0f1e079e3c00f07bc03c001e7bc0f1e781e3c3cf0f001ef3de078001ef1e3c79e3de079e07bc1ef00f78078f003c03c3cf79ef001e1e078f07bcf1ef1e0f781e0f783c078f3c7878f1e01e07bcf01e3cf0f07878f1e003c7bc1e03cf1e00f783c079ef0780f3c3c01e78f79e3de079e0078017eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbd9ffdd9e7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c1ef07879e03c1e07bc79ef00f01e78f0f1e7803c3c1e3c78783c0f01e78f1ef0003de0f0f3c079e1e078f03cf1e00783de01e000f3de078f3c0f1e1e787800f79ef03c000f78f1e3cf1ef03cf03de3f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555567e3ffbb7d5).1
private def s69 : State := .scan 5098390479 10194124800 4029 1
private def z69 : Certificate := (decode 4096 0x3de3c03c781ef1e07807bcf1e03cf7803c003c1e3de0f783de0f1ef07bc1e3c3c000783de0f0f1e0f0078f03c0f7803c79e3c7803de0f01e3cf79e001ef03c7807878f1e00f00f79e3de3c783c781e07803de3cf0078780079ef3c7bc0f3c078000f078f03c078f0781ef3c7878f07bcf01e3c79e3de0f780781e1e00f3c781ef1e3c78001e3c079e1e0f0f03c01e7bcf000f03c7bc03c78f01e0f01e78000f1e3c7878f3de078f3de3c0078f79e00f79e07bc79e000f1e3cf0f0780007807bc79ef3de0f01e3cf0f078f003cf78f000f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s70 : State := .scan 583210719 1163001600 823 2
private def z70 : Certificate := (decode 4096 0x1ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1ef5555555555555555555555555555555555555555555555555555555555555555555555555556781e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf79e001e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007879e3c780f3c78f0f1e079e3de0f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07879e3c7803c78f0f1e079e3deaaaaaaaaaaaaacf1e3c3c0f56f55555555555555555555555555555555555555555555).1
private def s71 : State := .scan 583210719 1163001600 739 2
private def z71 : Certificate := (decode 4096 0x7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3cf5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556780f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555583c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf0f3c003c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555583c0f783df555555555555555555555).1
private def s72 : State := .scan 583210719 1163001600 691 2
private def z72 : Certificate := (decode 4096 0x3c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555583c01e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07807aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078781e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555555).1
private def s73 : State := .scan 583210719 1163001600 631 2
private def z73 : Certificate := (decode 4096 0xf3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c001eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac39ff760f79e3c783c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade9ff7601e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc78f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f53feecf1e1f555555555555555).1
private def s74 : State := .scan 583210719 1163001600 547 2
private def z74 : Certificate := (decode 4096 0x1e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c07bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555706ffbb078f1ef00f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade5ff760f1e3de3c1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3cf5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555bf3feecf781f555555555555555555555).1
private def s75 : State := .scan 583210719 1163001600 487 2
private def z75 : Certificate := (decode 4096 0x1ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb0ffdd9e000f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b41ffbb3c781e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556ceffbb003c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556a6ffbb1f555555555555555).1
private def s76 : State := .scan 606879 1171200 31 3
private def z76 : Certificate := (decode 4096 0x1e1ef3c7878f1e78f0f3c3c1ef07bc01e1e1eaaaaaaf3cffdd9e3c000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae64ffdd9e1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03cf5555555555555555555555555555555555555555555555555555555557027feecf03c2feaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae53fdd9e3c7bc1e7bc1e03cf0f0079e3de78f781e7801e003c0f79e3c7bc7cfeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadfb7ff760feaaaaadf7f763c3cf1eaaabdbf766667879ef3de783d5555555667eecc3cf3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb57fddbcf781e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab107fdd9e05faaaaaaaaaccfdd99f9f5555).1
private def s77 : State := .scan 17599491 35136000 1471 2
private def z77 : Certificate := (decode 4096 0x1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1ef555555555555555555555555555555555555555555555555555555555555555555678f03c0f003c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0079e3c3cf0f3c079e3de78f78f07801e3cf780079ef0783d555555555555555555555555555555555555555555560f1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783cf555555555555555555555555555555555555555559e3c3cf03c079e3de78f78f07801e3cf78007aaaaaaaaaaaaaaaaaaaaaaaaaaaab3c01e3de78f78f07801e3cf781eaaaaaaaaaaaaaaaaaaaab3c7bcf1e1e0f003c79ef555555555555807801e3cf7aaaaaaaaaab078f5555555555555555555555555555555555555555555).1
private def s78 : State := .scan 17599491 35136000 1381 2
private def z78 : Certificate := (decode 4096 0x3c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555600f07803de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555567bcf1e07bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c780f555555555555555555555555555555555555555555555555555555555555555555555555555555607d5555555555555555555555).1
private def s79 : State := .scan 17599491 35136000 1303 2
private def z79 : Certificate := (decode 4096 0xf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555558000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0001e3c787d5555555555555555555).1
private def s80 : State := .scan 17599491 35136000 1249 2
private def z80 : Certificate := (decode 4096 0xf007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555583c01e3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c7bc1ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7d5555555555555).1
private def s81 : State := .scan 17599491 35136000 1213 2
private def z81 : Certificate := (decode 4096 0x3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de00f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3def5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555581f555555555).1
private def s82 : State := .scan 17599491 35136000 1171 2
private def z82 : Certificate := (decode 4096 0xf1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7801e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555607d5555555555).1
private def s83 : State := .scan 17599491 35136000 1129 2
private def z83 : Certificate := (decode 4096 0x3de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e03d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555800f03c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0787d5555555555).1
private def s84 : State := .scan 17599491 35136000 1093 2
private def z84 : Certificate := (decode 4096 0xf783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9c3ff7678f1e1e07800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555).1
private def s85 : State := .scan 17599491 35136000 1069 2
private def z85 : Certificate := (decode 4096 0x783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3c03de787807bcf0f1e3cf0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f11ffbb001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f007bc03de003c7878f3de7878f07bc1e03c1e3c0f79ef0781ef00f78f3de0f0f00780079e3c3c03de78780f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555de1ffbb3df555555).1
private def s86 : State := .scan 17599491 35136000 1033 2
private def z86 : Certificate := (decode 4096 0x1e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7a3ff763c1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f7800f1ef1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556947feec1ef1f555555555).1
private def s87 : State := .scan 17599491 35136000 997 2
private def z87 : Certificate := (decode 4096 0x7bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1e78003d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555cf1ffbb01e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf63ff7678f783df555555555).1
private def s88 : State := .scan 17599491 35136000 967 2
private def z88 : Certificate := (decode 4096 0x78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f00783c3cf1ef1e003c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc93ff7678f1e0f3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f007bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556fc7feec7d5555555).1
private def s89 : State := .scan 17599491 35136000 907 2
private def z89 : Certificate := (decode 4096 0x3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc1e1e780f0781ef1e7bc03c079e3c3c79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacacffdd9e0f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc1e1e780f0781ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab633ff760f0f3c78f01f555555555555555).1
private def s90 : State := .scan 17599491 35136000 859 2
private def z90 : Certificate := (decode 4096 0x1e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc1e1e780f0781ef1e7bc03c079e3c3c79e00f0f078f1e1e0f03c079e3c7bc000f783c3cf01e78781e3c0f3c7801e0f7807807aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab38bff76780078f3c7879e1e780f3c7bcf1ef1e0f003c79ef000f3de0f03de0f0f1e3c7803c79ef03c1e078780780f1e7bcf783c0f1e3c01ef00f7800f1e1e3cf79e1e3c1ef0780f078f03de7bc1e07bc03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f7800f1ef1e78f01e3cf78f3c781e3c780f3c781e1e3cf0007803c1e1e78f78f001e07bc03c3cf03c0783de7878f1e7bcf1e1e7bc783de0f0f3c0783c0f78f3de01e03cf1e1e3cf0078783c78f0f0781e03cf1e3de0007bc1e1e783d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555bf9ffbb3de7801f555555555555).1
private def s91 : State := .scan 17599491 35136000 829 2
private def z91 : Certificate := (decode 4096 0x781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1e78003c01e0f0f3c7bc7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c1ef07879e03c1e07bc79ef00f01e78f0f1e7803c3c1e3c78783c0f01e78f1ef0003de0f0f3c079e1e078f03cf1e00783de01e000f3de078f3c0f1e1e787800f79ef03c000f78f1e3cf1ef03cf03de0f78f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557557feec1e03cf7d5555555).1
private def s92 : State := .scan 14484381093 28952064000 1753 1
private def z92 : Certificate := (decode 4096 0x1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef3de0f03de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1e78003c01e0f0f3c7bc7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c1ef07879e03c1e07bc79ef00f01e78f0f1e7803c3c1e3c78783c0f01e78f1ef0003de0f0f3c079e1e078f03cf1e00783de01e000f3de078f3c0f1e1e787800f79ef03c000f78f1e3cf1ef03cf03de0f7807bc03c7801e3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s93 : State := .scan 13850799417 27687168000 2111 1
private def z93 : Certificate := (decode 4096 0x3de01ef1e7bc1e1e00f000f3c787807bcf0f00f79e1e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1e78003c01e0f0f3c7bc7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c1ef07879e03c1e07bc79ef00f01e78f0f1e7803c3c1e3c78783c0f01e78f1ef0003de0f0f3c079e1e078f03cf1e00783de01e000f3de078f3c0f1e1e787800f79ef03c000f78f1e3cf1ef03cf03de0f7807bc03c7801e01e1e7bcf7800f0f03c783de78f78f07bc0f07bc1e03c79e3c3c78f00f03de780f1e78783c3c78f001e3de0f01ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s94 : State := .scan 13322814687 26633088000 2475 1
private def z94 : Certificate := (decode 4096 0x1e000f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc1e1e780f0781ef1e7bc03c079e3c3c79e00f0f078f1e1e0f03c079e3c7bc000f783c3cf01e78781e3c0f3c7801e0f78078003cf781e3cf03c7879e1e003de7bc0f0003de3c78f3c7bc0f3c0f783de01ef00f1e007807879ef3de003c3c0f1e0f79e3de3c1ef03c1ef0780f1e78f0f1e3c03c0f79e03c79e1e0f0f1e3c0078f783c079e3c01ef0780f3de0f01e787803cf1ef3c7bc0f3c00f001e07bcf1e3de3c007bc78078f03de3c0f00f79e3c079ef0078f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s95 : State := .scan 13217217741 26422272000 2489 1
private def z95 : Certificate := (decode 4096 0x3c01e0f0f3c7bc7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c1ef07879e03c1e07bc79ef00f01e78f0f1e7803c3c1e3c78783c0f01e78f1ef0003de0f0f3c079e1e078f03cf1e00783de01e000f3de078f3c0f1e1e787800f79ef03c000f78f1e3cf1ef03cf03de0f7807bc03c7801e01e1e7bcf7800f0f03c783de78f78f07bc0f07bc1e03c79e3c3c78f00f03de780f1e78783c3c78f001e3de0f01e78f007bc1e03cf783c079e1e00f3c7bcf1ef03cf003c00781ef3c78f78f001ef1e01e3c0f78f03c03de78f01e7bc01e03d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s96 : State := .scan 13006023849 26000640000 2525 1
private def z96 : Certificate := (decode 4096 0xf0f3c7bc7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c1ef07879e03c1e07bc79ef00f01e78f0f1e7803c3c1e3c78783c0f01e78f1ef0003de0f0f3c079e1e078f03cf1e00783de01e000f3de078f3c0f1e1e787800f79ef03c000f78f1e3cf1ef03cf03de0f7807bc03c7801e01e1e7bcf7800f0f03c783de78f78f07bc0f07bc1e03c79e3c3c78f00f03de780f1e78783c3c78f001e3de0f01e78f007bc1e03cf783c079e1e00f3c7bcf1ef03cf003c00781ef3c78f78f001ef1e01e3c0f78f03c03de78f01e7bc01e001e0f3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s97 : State := .scan 12900426903 25789824000 2541 1
private def z97 : Certificate := (decode 4096 0x3c7bc7800f03de01e1e781e03c1ef3c3c78f3de78f0f3de3c1ef07879e03c1e07bc79ef00f01e78f0f1e7803c3c1e3c78783c0f01e78f1ef0003de0f0f3c079e1e078f03cf1e00783de01e000f3de078f3c0f1e1e787800f79ef03c000f78f1e3cf1ef03cf03de0f7807bc03c7801e01e1e7bcf7800f0f03c783de78f78f07bc0f07bc1e03c79e3c3c78f00f03de780f1e78783c3c78f001e3de0f01e78f007bc1e03cf783c079e1e00f3c7bcf1ef03cf003c00781ef3c78f78f001ef1e01e3c0f78f03c03de78f01e7bc01e001e0f1ef07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555).1
private def s98 : State := .scan 17599491 35136000 709 2
private def z98 : Certificate := (decode 4096 0x3c0f01e0f79e1e3c79ef3c7879ef1e0f783c3cf01e0f03de3cf780780f3c7878f3c01e1e0f1e3c3c1e0780f3c78f78001ef07879e03cf0f03c781e78f003c1ef00f00079ef03c79e078f0f3c3c007bcf781e0007bc78f1e78f781e781ef07bc03de01e3c00f00f0f3de7bc0078781e3c1ef3c7bc783de0783de0f01e3cf1e1e3c780781ef3c078f3c3c1e1e3c7800f1ef0780f3c7803de0f01e7bc1e03cf0f0079e3de78f781e7801e003c0f79e3c7bc7800f78f00f1e07bc781e01ef3c780f3de00f000f078f783de0f783c7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557713ffbb078787bc79e3c078f3de3cf1e078f1e03cf1e07878f3c001e00f0787efeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac247ff761e3c79e07bc0078f78f3c780f1e7bc79e3c0f1e3c079e3c0f0f1e78003c01e5fd55555555555555555555555555555555555555555555555555555555555579c3ffbb3c03c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e09fd5555555555555555555555555555555555555555555555555555555555555555555555555555557783ffbb03de3cf783c3c01e001e78f0f00f79e1e01ef3c3c78f3c0f7800f1ef1e78f01e3cf78f3c781e3c780f3c781e1e3c7f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555557483ffbb3c3cf0003de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c17eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7dbff760f03de0f078f0fd5555a35ffbb3df555555555555555555555555555555).1
private def s99 : State := .scan 17599491 35136000 673 2
private def z99 : Certificate := (decode 4096 0x3c000f78f1e3cf1ef03cf03de0f7807bc03c7801e01e1e7bcf7800f0f03c783de78f78f07bc0f07bc1e03c79e3c3c78f00f03de780f1e78783c3c78f001e3de0f01e78f007bc1e03cf783c079e1e00f3c7bcf1ef03cf003c00781ef3c78f78f001ef1e01e3c0f78f03c03de78f01e7bc01e001e0f1ef07bc1ef078f783de0f1e1e0003c1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac197ff7678f03c78783c0f01e78f1ef0003de0f0f3c079e1e078f03cf1e00783de01e000f3de078f3c0f1e1e787800f79ef03c000f78f1e3cf1ef03cf03de0f7807bc03c7801e01e1e7bcf7800f0f03c783de78f78f07bc0f07bc1e03c79e3c3c78f00f03de780f1e78783c3c78f001e3de0f01e78f007bc1e03cf783c079e1e00f3c7bcf1ef03cf003c00781ef3c78f78f001ef1e01e3c0f78f03c03de78f01e7bc01e001e0f1ef07bc1ef078f783de0f1e1e03d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555cacffeec1e1f555555555).1
private def s100 : State := .scan 11530701 22311360 71 3
private def z100 : Certificate := (decode 4096 0x3def79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab79fdd8f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3c7879ef3c780f3c7bc1ef1e3cf3d5555555555555559e0f55555555555559bc78f78f1e78f1ef07bcf781e079ef3c7bc1e3d5555555555555555555555555557c3fbb3c78f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555677eecc3c3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb379ef3c079e3de0f78f1ef555555555555559e03c1ef559bd5555555555555563ccf1ef3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf7661e3cf79e03cf1ef07bdeaaaaaaaaaaaab379ef3c079e3de1eaaaaaaaaacf01eaaaaaaaaaaab3c7879ef3c783d555bd555559878f3def5566f55555555).1
private def s101 : State := .scan 11530701 22311360 59 3
private def z101 : Certificate := (decode 4096 0xf1e7bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4aff763c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555555555a47fbb3c7879ef3de7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555623fbb3c079e3de0f781e79eaaac1ef56f55555555555555555555555556efbb3783de3cf1e1e7bdeaaaaaaaaaccf1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5dfdd9bc1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555556abfbb1e7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd9e3c7bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555555f0feecc3cf0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb379ef3c079e3de0f78f1e78f1ef3d5555555555555555556780f07bc1ef7aaaaab31ef5555555555555555559f555).1
private def s102 : State := .scan 495820143 981699840 167 2
private def z102 : Certificate := (decode 4096 0x78f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd555555555555555555555555555555555aefeecc0f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb7f7663de0f78781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555555555555574bfbb3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef555555555555555555555555555555555555555560781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e78f783c78f1ef1e7bc1e0f55555555555555555559bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaacf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaac1e078f78f3deaaaaaacc78f78f3deaab1ef6f5555555555555555555555555555).1
private def s103 : State := .scan 495820143 981699840 109 2
private def z103 : Certificate := (decode 4096 0x3def1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab883ff76780f07bc1ef1e78f0f7aaaaaaaaaaadcbfdd98f783de3def1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555555555555555555741feec78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaef7f767d55555555555555).1
private def s104 : State := .scan 19383108381 38442473280 199 2
private def z104 : Certificate := (decode 4096 0x79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf23fdd803cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555555555555555555555555555555f07fbb03cf1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabddfdd9e3c0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def55555555555555555555555555555555555555555555555560f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7bd5555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c7bd55555555555555555555555556781e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783def55555555567801ef55bd555555555555555555555555555555555).1
private def s105 : State := .scan 11530701 22311360 41 3
private def z105 : Certificate := (decode 4096 0x783cf1ef07bc3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef55555555555555555555555555555555555555555977fbb1e78f1ef079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd555555555555555555555555555555555555555555555555555555555555555555555ac7fbb3efd55555555555555555556b7eecde7bcf01e78f78f5555555555e5fbb33de79faab0bf7679e1e7bcf783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab32ff76780f3c7bc1ef0f3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe7f7601ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f7678f1ef078f781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c7bd555555555555555580079ef3c7bc1e7aaaaaaaaaaac0f3c78f7bd5559e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab53f7663c7d5555).1
private def s106 : State := .scan 219083319 423974400 73 3
private def z106 : Certificate := (decode 4096 0x78f3c78f7bd5555555e8feecf1e1e7bcf1e03cf1ef07bc78f3deaaaaaaaaaaaaaab3c01e3de3d5555bd555555555555563def1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555723fbb3c1e78f783de3c79ef55555555555ddfbb30780f3c7bc1ef7aaaaaaaaaafafdd98f79e03cf1ef07bd5555555555657eedef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf763de780f3c7bc1ef55555555555599ef3c079e3de0f78f1ef555555555555559e03cf1ef5559e3deab1eaaaaaaaaaaaaaaab1e783c079e3de0f78f1eaaaaaaaaaaaab6bf7660f79ef3c079e3de0f7aaaaaaaaaaaab8bf7663cf79e03cf1ef1eaaaaaaaaaab79ef3c079e3de0f7bd55555555555563de780f3c7bd55555555667bcf01e78f78f5555555559e03dedeaaaaaaaaaaaacf01e3cf79e03cf1ef5555555556f3c780f7aaaaacf555555981ef3cf6f555663cf3dbd55bcf7bdbd558f7bd566f55555555).1
private def s107 : State := .scan 219083319 423974400 67 3
private def z107 : Certificate := (decode 4096 0xf3def3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555556ebfbb1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeecf07bc78f3deaaaaac47f766078f783de3c7aaaaaaaabfbf7660f3c7bc1ef7aaaaaaab3bf761e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf760f3c7bc1ef55555557b7eeccf79e03cf1ef07bc78f3c78f7bd5555555555555555559e01ecf1ef07bc78f7aaaaaaaaab3c7bc1ef7aaaaab1ef07bd555bdeaaaaaaaaaaaaaaaaaac1ef582feec3cf1e3def5555584feecf1e1e3c079e3de0f78f1e79eaaaaaaaaaaaaaafafddbcf1e03cf1ef07bc78f3deaaaaaaaaaaaaaab3c01e3de0f7aaaaaac1ef07bd555561edeaaaaaaaaaaaaaaaab37d5).1
private def s108 : State := .power 219083319 423974400 59 1 2
private def z108 : Certificate := (decode 4096 0xf1e7bc79e3c3c78f1ef07bcf7bd55555555a4feede79ef1e3cf1e3de0f79ef555555555555723fbb3c01e3de0f78f1e79eaaaaaaaaaab07bc1ef1e3cf3d55555555561e0f78f1e79eaaaaaaaade078f1e7bd55556f03cf7aaac1ef567aaaaaaaaaaaaaaaaaaaaaaaaaaddf763cf3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadf9ff767bcf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab62ff763de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d5555555555555555555555555555555555555555555555555555555555555987fbb3c7878f7b09fdd9bcf787bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd9e03cf1ef07bc78f3c78f783de7bc0f5555555555555555555559e3de0f781e79eaaac1ef56f55555555555555555555555556efbb).1
private def s109 : State := .power 219083319 423974400 47 1 2
private def z109 : Certificate := (decode 4096 0x3cf0f3de7bcf01e78f783de1ef7ae17f760f79ef7aaaee7f76783de0f79ef555557d3fbb1ef3d555555555555555555555555a9fbb1e1e7bcf79e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabacff76780f3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555557bbfbb3c7bc1ef0f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeec0f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd9e3c7bc1e3de0781e7bcf1ef079eaaaaaaaaaaaaaaacf01e079ef3c7bc1e7aaaaaaaaaaaaaac003cf79e3de1eaaaaaaaaac0f3c7bd5bd555555555555555555555555555555555555c9fbb).1
private def s110 : State := .scan 9420582717 18654873600 173 2
private def z110 : Certificate := (decode 4096 0x1e0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d5555555555555555555555555555555555555555555555555f6feec7bc0079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab95fdd9e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef55555555555555555555555555555555555555555562bfbb3c0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab25fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaab3c3c1e3c78f78f3de0f01ef555555555555555556078f1e3de3cf783c07bd555555555555555560f1e07bc79ef1eaaaaaac7879ef7aaab07bdeab1ede5555555555555555555555555555).1
private def s111 : State := .scan 9420582717 18654873600 131 2
private def z111 : Certificate := (decode 4096 0x3cf78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabaaff763c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad73fddbc1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d55555555555555555555555555555555555555555555555555555555555555555555731feede0f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab50ff761e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555555555555555555a07fbb3c7d5555555555).1
private def s112 : State := .scan 4162583061 8055572160 67 3
private def z112 : Certificate := (decode 4096 0x1e7bde7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaadd7f761e0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae67f7678f0f03cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eede78f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaaacf0078f783de3c7bd55555555583de0f7bd555558783deaaadef5555555555555555556783de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f7678f0f1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf76f3c780f3c7bc1ef1e3deaaaaaaaaaaaaab3c01e3deaab07bd563d55555555555555560f1e1e3cf79e03cf1ef07bdeaaaaaaaaaaaab79e3c079e3de3d5555555567807b7aaaaaaaaaaaab3c7878f3cf6f556f555555555).1
private def s113 : State := .scan 4162583061 8055572160 43 3
private def z113 : Certificate := (decode 4096 0x1ef79ef3c079e3de0f783de3d55a87fbb0f1ef1e7bdeaaaaad03fdd9e1e0f1e3c7bc79ef7aaaaaaaaaaafb7f763de003cf79e3de0f1e3deaaaaaaaaaaaab95fdd9e079ef3c7bc1e3c7bd55555555555558afeecf03c0f3de78f783c78f7aaaaaaaaaaaaaaab25fdd80079ef3c7bc1e7aaaaaaaaaaac0f3c78f783cf555555678783deaaac0f7aaacf555555555555555555555555555555555555c5fbb3c7879ef3de7803c78f1ef1e7bc1e0f55555555555557bbfbb3c7bc1ef0f07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555ccfeec0f783de7bc0f03cf79e3de0f1e3c7bc79ef555555555555555555555555555b4feecf1e3de0f1ef03c0f3de78f783cf5555555555555556780f03cf79e3de0f3d55555555555556001e7bcf1ef0f5555555556079e3deadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae4fdd8f1e3cf78783c079ef3c078f7aaaaaaaaaaaaaacc3fdd9e3c3cf79e0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb3c01e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaab3c7bc1ef03cf3d55583deadeaaaaaaaaaaaaaaaaaaaaaaaaaddf76f1f555555).1
private def s114 : State := .power 31941 58560 19 1 3
private def z114 : Certificate := (decode 4096 0xf78f3c3fd556deede3cf0f3c7bc1ef1e3cf1e3de0f7bd555555555555555555edfbb37bde780f3c7bc1ef1e3cf1e3de0f79eaaaaaaaaaaaaaaaaaaaaaacafddbde7bcf01ef0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaddbfddb7f5555555717eecbf8f27f783faaaaaaaaadbddbde1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ef3feec7afd55b7bb78f1ef1e0f1e3de3c79ef03c1ef3c78f3c1e03c79e3c3c78f00f03de780f1e78783c3c78f001e3de0f01e78f007bc1e03cf783c079e1e00f3c7bcf1ef03cf003c00781ef3c78f78f001ef1e01e3c0f78f03c03de78f01e7bc01e001e0f1ef07bc1ef078f783de0f1e1e0003c1ef07878f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadfd7ff7603f55555555555555555555555555556d0ffbb7dd7bb).1
private def s115 : State := .scan 9230949 17977920 89 3
private def z115 : Certificate := (decode 4096 0xf0f3de79e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feecf007bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb3c7bc1e1e3cf1e3de0f79ef7aaaaaaaaaaaab03cf1e3def55555560f1e3def555559e7aaaaaaaaaaaaaaaaaaaab30f1e78f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaad07f767803c7bc1ef1e3cf1e3de0f79ef5555555555555555559e3de0f0f1e7bd555581ef55bd555555555555559bcf79e03cf1ef07bc78f3c7aaaaaaaaaaab07bc1ef1e3cf3d555555555663de0f7bd9eaaaaaaaaaaacf01e0f783deaaaab31ef5559e6f55555555555).1
private def s116 : State := .scan 729244971 1438233600 101 2
private def z116 : Certificate := (decode 4096 0x79e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabddfdd9bcf78f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fdd9e03de78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feec1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb31ef07bc78f3c78f783de7bc0f03cf79e3def555555555555555555555558f1e78f1ef07bcf781e07bd55555555555555583c7bc1ef3de07bd55555555555981ef07bcf781eaaaaaaaaacc7bc1ef3d67bd555555555555555555555555).1
private def s117 : State := .scan 673859277 1330366080 127 2
private def z117 : Certificate := (decode 4096 0x3cf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd87bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555555773fbb31ef07bde3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb1fdd8f1e78f1ef07bcf781e079ef3c7bc1e3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaac79e3c7bc1ef3de0781e7bcf1ef078f5555555555555555555555560f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaacc0f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaab31ef07bcf781e07bd555555563c0f03d5555559bc0f3d555607bdbd555555555555555555555).1
private def s118 : State := .scan 9230949 17977920 73 3
private def z118 : Certificate := (decode 4096 0x1e79e3c3cf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae93fdd9bcf79e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555555555555555555701feecf02fd555555555555d1fbb07accf1e3deaabd07fdd98f78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d555555555555555555555555555555555555ce7fbb30f1faaaaab3c7879ef3c7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555555773fbb3c03c78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f7678f783c3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03deaaaaaaaaaaaaab078f1ef07bcf781eaaaaaaaaaaab3c7aaaaaaaaaaaaaaaaaaaaaab31f5555).1
private def s119 : State := .scan 32132933469 63659814720 157 2
private def z119 : Certificate := (decode 4096 0x3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef55555555555555555555555555555555555555555555555555555557f1feec03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef5555555555555555555555555555555555555555555555555555555555555947fbb3c78f783cf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef55555555555555555555555555555555555555555555555555e6feecf1ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf5fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555559e3c0f1e3c7bc79ef0780f3de780f1ef55555555555555555555555560f1e3c7bc1ef0783d5555559e0783d55556f55555555555555555555555555555555).1
private def s120 : State := .scan 9230949 17977920 59 3
private def z120 : Certificate := (decode 4096 0x1ef79e03cf1ef079e78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb4ff761faaaaaaaaaaaab2bf766f1e79e3c3cf79e3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd5555555555555555555555555555555555555555555555555555555555cc7fbb3c01e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb5fdd9e3de0f3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb0f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd83c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03cf79e3def5555555555556780f03cf79e3deaaaaaaaaaac003cf7aaaab3d555555555555555555555555555555555f1fbb37d555).1
private def s121 : State := .scan 396930807 791028480 661 2
private def z121 : Certificate := (decode 4096 0x79e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f0787bd5555555555555555555555555555555555555555555555555555555555555555555558078f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d55555555555555555555555555555555555555555555555555555555555559e3c01e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e00f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bd555555555555555555555555555555555555555555583c3c0f3c3c79e1e780f0781ef07bcf783c079ef555555555555555555555555555555560f0f1e7879e03c1e07bc1ef3de0f01e7bd555555555555555555555555555556780f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaac1e1e780f0781ef07bcf783c07bd5555555555555555555555559e1e7800781ef07bcf7bd555555555560f03def55555555555555555555555555555555555555).1
private def s122 : State := .scan 396930807 791028480 607 2
private def z122 : Certificate := (decode 4096 0x79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab001ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c78f7d5555555555555).1
private def s123 : State := .scan 396930807 791028480 523 2
private def z123 : Certificate := (decode 4096 0x1e3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf51ff7600078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac11ff760783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb87fdd83c78f78f078f1ef1f555555555555555555555).1
private def s124 : State := .scan 396930807 791028480 463 2
private def z124 : Certificate := (decode 4096 0x3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfa7fdd9e0781ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf89ff76780f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaef1ff7678f03df555555555555555).1
private def s125 : State := .scan 396930807 791028480 421 2
private def z125 : Certificate := (decode 4096 0xf01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade5ff760f7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3cf5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557fcffbb3c78078f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f0078f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f33feecf7d5555555555).1
private def s126 : State := .scan 396930807 791028480 397 2
private def z126 : Certificate := (decode 4096 0x78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabeb7fdd9e0f3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1d7fdd83df555555).1
private def s127 : State := .scan 396930807 791028480 331 2
private def z127 : Certificate := (decode 4096 0x3c1e078780780f1e7bcf783c0f1e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7ebff763c1ef3c783c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac48ffdd8f03c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e41ffbb3c787d5555555555555555).1
private def s128 : State := .scan 2667744261 5196672960 73 3
private def z128 : Certificate := (decode 4096 0x3de78f0f3de79e7bc1e03cf79e1eaaaaaaaaaaab90ff767800f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555d2feecf1ef079e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def555555555555555555555555555555613fbb03cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bd555555555555555555555555555555583c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f3deaaaaaaaab3c0781eaaaaab01edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad8fdd83c7879ef3c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaab55fdd9e0078f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd9e3de0f0f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaab1e0f1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaacf1e3de0f1ef7aacf795555555555555555555555555555559e3c3cf79e3c01e3de0f78f1e79eaaaaaaaaaab3c7bc1e7b7aaaaaaaaaaacf0078f556f55555555555555).1
private def s129 : State := .scan 199727073 376242560 41 3
private def z129 : Certificate := (decode 4096 0x3def1e1e7bcf79e03deaaaaaaaaaaac4fdd9ef78f3c7879ef3deaaaaaaaaad0fdd8f0f6f1e7bc7aaaaade3cf7bd555bd555559bcf3cf78f3c787bd55555555fbeec78f78f3deaaade3deab7aaaaacf1e7bc79e7aaaaaaddf763c7bc7bd55bc79eaab7bdbd5555678f1eaab3d55).1
private def s130 : State := .scan 5398029 9901120 37 4
private def z130 : Certificate := (decode 4096 0x3c3cf78f7aaab03f763c3c79ef55561ef55bd555560f0f6f5556f55599f59e1ef1e7bdeaaab37dd8f0f6f555563de3cf7aaab37dd9ef1e7bc7bd555557afbb1e3d55560f563deab7aacc7bd583d5bdbd59ef6f6f56f55).1
private def s131 : State := .power 167338899 316835840 43 1 2
private def z131 : Certificate := (decode 4096 0x78f07bc7aab83f76f07bd59eaaaaaab3cf79ef3c079e3de0f78f1ef5555555555555555617eec78f3de3cf1e1e7bcf7aaaaaaaaaae0fddbc79ef1e7bd55559ef1ef559eaaaaaaaacf79ef3de780f3c7bc1ef1e3d5555555555555555f9fbb1e7bcf79e03cf1ef07bcf555555555555555767eec78f3de3cf1e1e7bd55555555c1fbb79ef1e78f0f3def555555555607eede3cf78f3d55563c7bd55bc79eaab0f7aac7bd567aaaaaaaab).1
private def s132 : State := .scan 167338899 316835840 41 3
private def z132 : Certificate := (decode 4096 0x1ef07bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaba1fdd9e780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb1e3c79e3c3cf79ef3c3d5555555555591fbb78f3de3cf1e1ef555555559ef1e7bd555bc79ef55587b7aaaaaaaaaacdf3c78f78f3de3cf7aaaaaab78f3de3d5567bdbdeaaaaaab1e3de3cf78f3deaaaaaade3cf78f3d555556f1e7bcf5563d9bd5555558f1ef55555).1
private def s133 : State := .scan 6191539263 12039761920 43 2
private def z133 : Certificate := (decode 4096 0x7879ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf57f767bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef555555555555555555555555555555555555555582feecf0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb1e3c3cf79ef3c079e3de0f7aaaaaaaaaaaaaaaccfddbc3cf79ef3c079e3de1eaaaaaaaaaaaaaaf4fddbc78f3c7879ef3de783d55555555555647eec78f3c7879ef3def5555555555bc79e3c3cf79ef7aaaaaaaaaac3cf1e1e7bcf7aaaaaaaaacc79e3c3cf5555563d9bd5555555555).1
private def s134 : State := .scan 5187505869 9831812160 41 3
private def z134 : Certificate := (decode 4096 0x79e3c1ef5f1fbb787bc7bd55a1fbb3c3deab0f6f555555555598f1e3de0f78f7aaab3c3deab1ef55555555567bcf79e03cf1ef07bc78f3cf55555555555555555a5fbb1e1e3d5e1fbb78f3c7879ef3deaaaaaaaabc3f76f1e7bc79ef555567bc7bd563deaaaaaaaaac1e0f3de3deaaabf7ddbc1ef1eaab3cf6f55555558f079ef55fbeecde3cf78f7aaab3def6f55555558f1ef55555).1
private def s135 : State := .power 156542841 297033600 43 1 2
private def z135 : Certificate := (decode 4096 0x78f0f67d8fdd87bdeb43f767bdeaaaaaaab3c78f7bcf1e1e7bcf79e0f55555555555b1fbb1ef78f3c7879ef3deaaaaaaaaad0fdd9ef1e78f0f7aaaaaab07bd5bd5555555559e3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaab3bf76079e3de0f78f1e78f1ef07bcf79eaaaaaaaaaaaaaaaaaaaaae6fdd8f1e78f0f3de7bcf07aaaaaaaaaabe3f76f3c7879ef3de781eaaaaaaaaaaad8fddbc79e3c3cf79ef3d55555555591fbb1e7bc79e3c3cf7bd5555555558f1e78f0f7aaaaaaacc3cf7aaac79e7aaab1e7acf7aaaaaaaaaab).1
private def s136 : State := .scan 156542841 297033600 41 3
private def z136 : Certificate := (decode 4096 0x1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f7678f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd8f1e1e7bcf79e03cf1ef1eaaaaaaaaaaaaaccfddbcf0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd8f3cf1e1e7bcf79e1eaaaaaaaaaaba3f767bc79e3c3cf79ef55555555583c787bd555567aaaaaaaaaab37cf1e3def1e78f0f3de7bd555555555a1fbb78f3de3cf7aaaab3c3deab1ef5555555563c79ef1e78f0f3de7bd555555555707eecde79ef1e78f0f3d555555557efbb1e7bc79e7aaaaac78f7aab378f3d558f555555558f1ef1e7bd556f5bc79ef7aaab3d5bcf5bd55555).1
private def s137 : State := .scan 5792085117 11287276800 43 2
private def z137 : Certificate := (decode 4096 0x1ef1eaf4bfddbc1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd55555555555555555555555555555555555555555555555555555555555555555555555557c9feecf0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae97f763c7bc079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafddbcf01e78f783de3c79e3c7bcf5555555555555555555d5fbb7bcf79e03cf1ef07bc78f3c7aaaaaaaaaaaaaaaaab4bf763c3cf79ef3c079e3de1eaaaaaaaaaaaaab33f7678f0f3de7bcf01e78f7aaaaaaaaaaaaab93f76678f0f3de7bcf01ef55555555555627eecc79e3c3cf79ef3d5555555583c3cf79ef7aaaaaaacc079ef55566f555555555555).1
private def s138 : State := .scan 4852828071 9505075200 71 2
private def z138 : Certificate := (decode 4096 0x1ef78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaab91fdd981ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaba1fddbde0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaf07f763c3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eec01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf7660f79e03cf1ef07bc78f3cf5555555555555555797eecc0f79ef3c079e3de0f7bd5555555555555663cf79e03cf1ef07bd555555555555bcf79e03cf1ef07bdeaaaaaaaaaaaab1ef3c079e3de0f7aaaaaaaaaaaaccf79e03cf1ef7aaaaaaaacf01e78f55555580f55555555555555).1
private def s139 : State := .scan 156542841 297033600 31 3
private def z139 : Certificate := (decode 4096 0xf3c7bc7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f767bc79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feec7bde0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaf07f7678f0f3de78f01e78f783def555555555559e00f3d56f555555555555555555562fbb1e3c7bc79ef0780f3de780f1e0f79ef5555555555555555555555781feec3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555555555555555555555555555cefeede3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae27f76bf555557cfbb0f79e3c7bc79ef0f6f5555555555e3eeccf3f567d55).1
private def s140 : State := .scan 5398029 9901120 29 4
private def z140 : Certificate := (decode 4096 0x1ef3c7bc79ef1e78f0f3d5555555555558beec7bde78f1ef0f79ef55c5fbb3de1e3c3cf7aaaaac4fdd9e7aaaaaaaaaaabc7dd9e3c783c3cf79ef555556a7eecf1e1e7bcf7aaaaaab13f761e3cf1e1e7bd5555555e1fbb3c3cf1e1ef55555560f7ab7aaaaaaaaab078f3de3cf1e1e7bcf7aaaaaaaaab43f760f78f3deaaaacf0f3deaab0f6f5555555563c079ef1eaaaac3dbd559edeaaaaaaaace7f6f1e7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1dfdd9e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb1e3de7bcf79e03cf1ef07bc78f55555555555555557e7eede3cf1e1e7bcf79e03deaaaaaaaaaaabe3f767bc79e3c3cf79ef555555567aaaaaaaaaaab0feaac1ef3c78f787f8fdd83deac8fddbc3dbd55555555556679e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac23fdd9dfab1faab1f55).1
private def s141 : State := .scan 124154667 237626880 59 3
private def z141 : Certificate := (decode 4096 0xf79e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd8f78f0f3de7bcf01e79eaaaaaaaaaaaab13f767879e3c3cf79ef3c3d5555555555560f1e1e7bcf7aaaaaaab3d555556f1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f763cf1e1e7bcf79e03cf5555555555557c7eec3cf1e1e7bcf79e0f55555555555747eecde3cf1e1e7bcf79eaaaaaaaaab1e78f0f3def55555560f0f7aaaacc7aaaaaaab78f79e3c3cf79ef3c0f555555555556c7eec1e78f0f3de7bdeaaaaaaaab23f7661e78f0f3de7bdeaaaaaaaaac79e3c3cf79ef7aaaaaaaaab1e78f0f3d555558f663d55555563c78f3c7879ef555555559879e3c3deaaaaaac79e3c3cf55555558f3cf559ef55556079ef55587b7aab307b7aac79eb3d558f55555).1
private def s142 : State := .power 124154667 237626880 47 1 2
private def z142 : Certificate := (decode 4096 0x3c78f3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f76f1ef1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9ef780f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555f5fbb0f79ef3c079e3de0f78f1e7bd5555555555555555717eecf1e1e3cf79e0f555556f3c787aaacf555555555555555563c7bc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb37bc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f763c79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555677eecf01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf766f7bcf01e78f783de3c79e3d555555555555555595fbb1ef3de7bcf01e78f783de3c7bd55555555555555557e7eec1e7bcf79e03cf1ef07bd55555555555555d9fbb301e7bcf79e03cf1ef555555555555661e3cf79e0f5555566f3de7adeaaaaaaaaaaaaaaab).1
private def s143 : State := .scan 5338650681 10455582720 71 2
private def z143 : Certificate := (decode 4096 0xf3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd99e0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fddbde0f78f1e78f1ef07bcf781e079ef3c7bd5555555555555555555555555783fbb1e0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd8f01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf7661e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd981ef3de780f3c7bc1ef7aaaaaaaaaaaaaacc79ef3c079e3de0f7aaaaaaaaaaaab79ef3c079e3de0f7bd55555555555563de780f3c7bc7aaaaaaaaaab33de780f3c7aaaaaaacf01e7aaaab03d5555555555555).1
private def s144 : State := .power 124154667 237626880 43 1 2
private def z144 : Certificate := (decode 4096 0xf1ef555f3eec78f7bde0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6dfdd8f3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f767bcf78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f763de78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaab7bf7678f0f3de78f01e78f78f5555555559e07aaaaaaaaaaaaaaaaaaaf9f763c7bc78f78f3de0f01e7bcf01e3c3d5555555555555555555557fbfbb7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f76f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7bd55555555555555555555555555555555555555555555cafeec7bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd9f555557cfbb).1
private def s145 : State := .scan 4593722679 9029821440 97 2
private def z145 : Certificate := (decode 4096 0x3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555557c3fbb31ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd9ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555a0feec3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555c0feeccf78f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555677eecf079e3de0f78f1e78f1ef07bcf7bd55555555555555555555adfbb0078f783de3c79e7aaaaaaaaaaacf1ef07bc78f3cf5555555555583de0f78f1e79eaaaaaaaaab1ef07bc78f3cf55555555558f783de7ab79eb3d55555555555555).1
private def s146 : State := .scan 4593722679 9029821440 59 2
private def z146 : Certificate := (decode 4096 0x7bc0f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ddbfeec78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab12ff767bd9bc1e03deaaaaabb0ff7663c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555555572bfbb1e7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaafe7f7661e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaab49fdd987d555555555).1
private def s147 : State := .scan 3848794677 7604060160 131 2
private def z147 : Certificate := (decode 4096 0xf0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd5555555555555555555555555555555555555555555555eafeec7bc1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeedef783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd83c7bdeaab29fdd9e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f55555555555555555555555555555555594feec79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555561eb31e3de0f79ef03c0f3de78f783c78f1ef1ef5555555555555555555555555563de079ef03c0f3de78f783deaaaaaaaaaaaaaaac7bc0f03cf79e3de0f7aaaaaaaaaaaaaaacf01e079ef3c7bdeaaaaaaaaaab000f3de7bd55555607bd55555555555555555555555).1
private def s148 : State := .power 124154667 237626880 31 1 2
private def z148 : Certificate := (decode 4096 0xf7879ef3de78003cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaf23fdd9e3de0f079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555557abfbb01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae97f761ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd55555555555555555555555555555555555c2feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3def5555555555555555555556001e7bcf1ef078f1ef55555555555556079ef3c781ef555bd55555555555555555555555555555555555555e9fbb78f0f3de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae2bfddbcf783c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1ef5555555555555555555555555555555555555555555555555555555555555555555555555827fbb3de03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab88ff7603de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8dfdd9f55555555555589fbb).1
private def s149 : State := .scan 3600485343 7128806400 151 2
private def z149 : Certificate := (decode 4096 0x78f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf0ff763def1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555555555555555555741feec78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbdfdd9e3c7bc1e0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae97f76780f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef0780f3de780f1ef5555555555555555555555555555555581e7bcf1e078f1e3de3cf783c1eaaaaaaaaaaaaaaac1e3c78f0f3deaab0f6f55555555555555555555555555555555).1
private def s150 : State := .scan 124154667 237626880 29 3
private def z150 : Certificate := (decode 4096 0x79ef3de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e3d5555555555555555555555555555555555555555555555555555555555555555557907feecf01ef0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfaff7678f783d7f555555555555585fbb9fc7bc79ef1eaaaaedf7663fcdf767bc7be25feede78f07bcf1e1e3c79e3cf5555555555555555e27fbb1ef3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f767bcf783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd8f7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feecf1e1e3de780f3c7bc1ef1e3cf3d555555555555555657eede78f01e78f783de3c7bd5555555555555600f3c7bc1ef7aaaaaaaaaac01e3deaab07bd56f55555555555555555555cbeecefc7e3c7d5555555).1
private def s151 : State := .scan 65677818843 125942246400 31 3
private def z151 : Certificate := (decode 4096 0x3de7bcf7bd555f9fbb1e79ef1e78f0f3de7bcf555555555555fbeecf3c7bc79ef1e78f0f1e787aaaeafddbcf3d9eaaaaaaaaaaaaaab97dd83c7bc79ef03d6b7eecf1e1e7bcf7bd55555555555555563c0f01ef55556d7eec3cf79ef3c1eaaaaaafcfdd9e3c3cf79ef3c3d55555555a9fbb078f0f3de7bdeaaaaaaab3cf55555558079ef3de783d5555555667eecf3c7879ef3de787aaaaaaaaab13f760f1e1e7bcf7bd5555555679eaaaaaac1e1e78f0f3de7bdeaaaaaaaaac1e3c3cf7aaaaaacf55559e07bd5bd56f55555555555).1
private def s152 : State := .scan 102562551 198022400 73 3
private def z152 : Certificate := (decode 4096 0x3c079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafdd9e3c3c79ef3c079e3deaaaaaaaaade78f01ef555559eaaaaaaaaab1e780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb3c3cf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfddbcf79ef3c079e3de0f79eaaaaaaaaaaaaaafcfdd81ef3de780f3c7bc7aaaaaaaaaaaacc79ef3c079e3deaaaaaaaaade7bcf01e78f7bd55555555563de780f3cf5555555599ef3c079eaaaaacf7aaaaaaaaaab1e780f3de7bcf01e78f78f55555555555555879ef3de780f3c7bdeaaaaaaaaaaaab03de7bcf01ef5555555598f3de783d55555bcf79e07aaaaaac7bcf07aaaaaccf79eb7aaaaaaaacf01e3cf7aadef5555878f3deab379eaaaac0f59bd555555).1
private def s153 : State := .scan 6871690917 13465523200 71 2
private def z153 : Certificate := (decode 4096 0x1e78f1ef07bcf781e079ef3c7bc1e3c7bd55555555555555555555555557e3fbb3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd9e3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaab51fdd9ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feec7bcf1ef07bc78f3c78f783de7bc0f03d555555555555555555555556f7eecf0780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb79e03cf1ef07bc78f3cf555555555555555757eec0f79ef3c079e3de0f78f1e7bd55555555555555555663cf79e03cf1ef07bdeaaaaaaaaaaaab79ef3c079e3de0f79eaaaaaaaaaaaaac7bcf01e78f783def555555555555667bcf01e78f787aaaaaaaaab3c03dbdbd55555555555555).1
private def s154 : State := .scan 6256315611 12277388800 73 2
private def z154 : Certificate := (decode 4096 0xf3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaafe7f763de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555559cfeec7bc79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb1fdd9e1e3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eec00f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd98780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9e780f3c7bc1ef1e3cf1e3def555555555555555555757eeccf79e03cf1ef07bc78f3deaaaaaaaaaaaaaab3c01e3de0f7aaaaaacf1ef07bdeaaaaaac1ef1eaaac7bc3d55563def5bd5555555555555555).1
private def s155 : State := .scan 102562551 198022400 61 3
private def z155 : Certificate := (decode 4096 0x78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555555555557dbfbb0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaf97f760781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feeefd5563c7eb07bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb00f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9e1ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd878f3de780f3c7bc7aaaaaaaaaaade78f01e79eaaaaaacf07aaaaaaaaaaaaadef1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd8f01e78f783de3c79e3c7bc1ef3def555555555555555555555637eecf0f79ef3c079e3de0f78f1e7bd5555555555555555717eecc3c79ef3c079e3de3d555555555566f3de780f3c7aaaaaaacf7aaaaaaaaaaadf555).1
private def s156 : State := .scan 6051190509 11881344000 73 2
private def z156 : Certificate := (decode 4096 0x1e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaad57f763c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f763cf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555653fbb3c03de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaba1fdd981e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecc079e3de0f78f1e78f1ef07bcf78f5555555555555555555556b7eec0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd8079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaac6fdd99ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf0078f783def555555678f783de7aaaaaaac1ef07bdeaaaaac7bc1ef7aaaaab1ef0f556f3d55555555555555555).1
private def s157 : State := .power 102562551 198022400 59 1 2
private def z157 : Certificate := (decode 4096 0x1ef1e1ef55d47fbb3de0f1e3c7bc79ef0783d555555555555555f6feec79ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaabb5fdd87bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555633fbb3c07bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd8781e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf76f3c780f3c7bc1ef1e3cf1e3def55555555555555555567803c7bc1ef1e3d5555555560f783def5555561e0f7aaab7bd55555555555555555555bdef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d37fbb1ef3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab90ff7678f783c78f1ef1e7bdeaaaaaaaaaaaacb7f766faaab).1
private def s158 : State := .scan 4820439897 9505075200 109 2
private def z158 : Certificate := (decode 4096 0x7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f767801e78f1ef07bcf7bd5555555555b8feec79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feec1e3cf1e3de0f79ef555555555557a3fbb1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaf47f763c7bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555555f0feede0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaade079ef5558f3c78f783de7bc0f03d55555555555555558f3c78f783de7bc0f7aaaaaaaaaaaab3c78f783de7bc7aaaaaaaac7bcf5555555555555555555).1
private def s159 : State := .power 102562551 198022400 47 1 2
private def z159 : Certificate := (decode 4096 0x3de3cf1e1e3c78f78f3de0f01e7bcf3d5555555555555557fbfbb79e0f3de78f783c78f1ef1e7bc1e0f5555555555555555555557abfbb3c00f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d55555555555555555555555555555793fbb1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def555555555555555555555555555555613fbb078f3c78f783de7bc0f03cf79e3de0f1e3c7bc7bd555555555555555555555555555555663fbb781e3c79e3c7bc1ef3de0781e7bcf1ef07bd55555555555555555555555556f03cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bd55555555555555559e07bc1ef3de07bd55555555561e0f79ef03d55555556f03cf7bd558f7bd563dbcaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc3f76f78f0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b63feecf1e1e1ef5d6feecf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc3d5555555555555555555555555555555555555555555555555a6feecf79ef5586feeccf7d555555555a1fbb).1
private def s160 : State := .scan 4410189693 8712985600 137 2
private def z160 : Certificate := (decode 4096 0xf03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f76f07bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d55555555555555555555555555555555555733fbb787ca7f763c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f763cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1ecc78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaab1ef07bcf781e079ef3c7bc1e3c7bd555555555555555555555bc0f3de0781e7bcf1ef07bd5555555555555558f781e079ef3c7bc1ef5555555555555558f03c0f3de78f7bd5555555555580f03cf79e3def5555555555580079ef3deaaaaab3d5555555555555555555).1
private def s161 : State := .scan 4410189693 8712985600 89 2
private def z161 : Certificate := (decode 4096 0x7bc3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc78f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f9bfeec3cf3de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafcbfddbcf781e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe3fdd9e03def3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef55555555555555555555555555555555555555555555555561bfbb3c1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555556abfbb1f555555555555).1
private def s162 : State := .scan 102562551 198022400 41 3
private def z162 : Certificate := (decode 4096 0x79e7bcf79e03cf079ef3deaaafa3fddbc03c7bc79ef0783d5555555555601feede0f783c78f1ef1e7bc7aaaaaaaaaaaaaeb7f763cf0781e7bcf1ef078f1e3de3cf7bd5555555555555555557cbfbb00781e7bcf1ef078f1e3de3cf7bd5555555555555555555578bfbb781e7bc0f03cf79e3de0f1e3c7bc7bd55555555555555555555563de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaac781e079ef3c7bc1e3c7bd5555555555555555603c0f3de78f783c78f7aaaaaaaaaaaaaaaab000f3de78f783cf5555555555581e78f1ef079eaaaaaacf0f07bd55581ef55583cf5555555555555555555555555555555555555555b9fbb378f0f3de7bcf003c7bc79ef0780f7aaaaaaaaaaaab00ff7603c78f1ef1e7bc1e0f5555555555555558efeec1ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaabf5fddbc0f03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaab45fddbc0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaace7f761ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555633fbb3c0f783de7bc0f03cf79e3de0f1e3c7bc79ef55555555555555555555555555563de079ef03c0f3de78f783cf55555555555555558f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef079eaaaaaaaaaaaaab000f3de78f783deaaaaaaaaaac0f3c78f7aaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae4fddbc1fd589fbb5f8f0fdf55555).1
private def s163 : State := .scan 3179439081 6336716800 599 2
private def z163 : Certificate := (decode 4096 0x78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab78f07bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef55555555555555555555555555555555555563c0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef555555555555555555555555555555555556f001ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaab79e07bc0f3c78783c3c1e1e3c79ef555555555555555555555558781e78f0f078783c3c78f7aaaaaaaaaaaaaaaaaaaab01e78f0f078783c3c78f7aaaaaaaaaaaaaaaaaaaac03c78783c3c1e1e3c7bd555555555555555560f0f078783c3c78f7aaaaaaaaaaaaaaaac7803c3c1e1e3d555555555583c01e1ef5555580f5bd555555555555555555555555555555).1
private def s164 : State := .scan 3179439081 6336716800 509 2
private def z164 : Certificate := (decode 4096 0x3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bd555555555555555555555555555555555555556c4ffbb003de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d555555555555555555555555555555555555555559e3feec0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783cf555555555555555555555555555555555555555555ee3feec003cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd1ff761e3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f07bd5555555555555555555555555555555555555555555555555ea3feec1e078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c078f5555555555555555555555555555555555555555555555555555688ffbb1ef00f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7d5555555555555555555555).1
private def s165 : State := .scan 1948688469 3772326720 67 3
private def z165 : Certificate := (decode 4096 0x1e7bdef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f763de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd555555555555555555555555555555555555555fcfeecf1e1e3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf76f3c03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaaac6fdd9e03c1ef07bc78f7aaaaaaaab0f07bdeaaab781edeaaaaaaaaaaaaaaaaaaaab3de3de3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555763fbb3c7878f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf76f3c780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaacf01e0f7aac3dbd55555555555555558f3c7878f3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaab79e3c079e3de0f7aaaaaaaaaab3c079eaaaaaaaaaaaab3c7878f3cf6f556f555555555).1
private def s166 : State := .scan 1948688469 3772326720 59 3
private def z166 : Certificate := (decode 4096 0x3cf7bd55fbeec79ef3deb46ff763def3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab58ff7678f0f3de79e3c79e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555556a3fbb3c079e3de0f781e79eaaac1e7aadeaaaaaaaaaaaaaaaaaaaaaaaaaddf76f1e7bcf1e3cf1e1e78783de0f78f3c7bd555555555555555555555d67fbb1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc0ff7678f0f0f1e78f1ef07bcf781e079ef3c7bc1e3c7bd55555555555555555555555555598feede79e0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fdd9e03c1ef07bc78f3c78f783de7bd555555555555555561e0f78f1e78f1ef7aaaaaaaaaaab781e3c79e7aaaaab781e7bd5561edeaaaaaaaaaaaaaaaaaaaaaaaaab1f55).1
private def s167 : State := .scan 83793604167 165982375680 173 2
private def z167 : Certificate := (decode 4096 0x78f78f3de0f01e7bcf01e3c1ef3c7878f5555555555555555555555555555601feec7bc0f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac37f763de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd7f76783cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555557abfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555581e78f1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaab3c3c1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaab03c78f1ef1e7bc1e03cf79e03d555555555555555555555583c781ef1e7bc1e03deaaaaaaaaaaac7879ef0783d555555560f78f5558f1eab0f56f5555555555555555555555555555).1
private def s168 : State := .power 5398029 9901120 19 2 3
private def z168 : Certificate := (decode 4096 0x3def6deede3cf79ef3c1eaaaaf2fdd9ef0f3de7bcf07aaaaaaaabd3f763c1e7bc79e3c3cf79ef3c1eaaaaaaaaaaaaaafdf761e7bc79e3c3cf79ef3c1eaaaaaaaaaaaaaaac1ef1e78f0f3de787ae6fdd9eaaaaaaaaaaac78f3c7879ef3c787aaadeaaaaaaaaab0f3c7878787aab6bf76f3cf6f55555555560f00f558dfbb0f1e7bdeaade79edeaaaaaaab3c079ef3def5555561e7bd555555555555555556deede3cf79ef3c079e3de00f79e3c3c78f3c79eaaaaaaaaaaaab94ff76f0f3de780f1e0f79e3c3c78f3c7bd55555555555555555555631feec03c079ef3c078f07bcf1e1e3c7bd55555555555555555555555761feecf0fd5555555555555555797eecf3c3cf79e0f783deaaaabb2ff76780f3c7bc1ef0f3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe7f7603de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555557b3fbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef55555555555555555555556780f03cf79e3de0f1e3deaaaaaaaaaaaaaaaac003cf79e3de0f3d55555555556079e3c7bdeaaacf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad4fdd8f1f5555555b7bb).1
private def s169 : State := .scan 123242400099 243171507200 109 2
private def z169 : Certificate := (decode 4096 0x3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555586feec03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae57f7600f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd83c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f760f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f76f03c78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555878f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555563c1e3c7bc1ef3de0781e7bcf1ef55555555555555555556781ef07bcf781e07aaaaaaaaaaaab1ef03cf781eaaaab1ef1eaab3cf6f55555555555555555555555).1
private def s170 : State := .scan 113882217813 224933644160 131 2
private def z170 : Certificate := (decode 4096 0xf03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba5fdd87bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade7f76f03c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb0f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd879e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555613fbb078f1ef07bcf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f783de7bc0f03cf79e3de0f3d555555555555555555558f781e7bc0f03cf79e3def55555555555558f781e079ef3c7bd555555555556780f03cf79ef5555555558007aaacf555555555555555555555).1
private def s171 : State := .scan 1560030381 3039643840 73 3
private def z171 : Certificate := (decode 4096 0xf3c7879ef3c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555e47fbb1e3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab60ff76001e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d555555555555555555555555555555555555555aafeec7eaaaaaaaaaaaaf8fdd8f3c7879ef3df5555555678f0f3de781e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaacefdd803c7bc1ef1e3cf1e3def5555555555555583de0f78f1e79eaaaaaaaaab0f07bc78f3cf555555556f03c78f55561e3d5567aaaaaaaaaaab001e3de0f78f1e79eaaaaaaaaaab3c7bc1e7b7aaaaaaaaaac003de0f7bd555558783deaaadef55560f56f555555555555555).1
private def s172 : State := .scan 95161853241 188457918080 173 2
private def z172 : Certificate := (decode 4096 0xf1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555573bfbb1ef0079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555557abfbb03cf79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f7678781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f76001e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f1e78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaac78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaab3c3c1e3c78f78f3de0f01e7bcf3d5555555555555555555581e3c78f78f3de0f01e7bcf7aaaaaaaaaaaaaaaaaaab0781e3de3cf783c1eaaaaaaaaaaac0f78f3de3d5555558f783def558f7acf6f5555555555555555555555555555).1
private def s173 : State := .scan 1560030381 3039643840 59 3
private def z173 : Certificate := (decode 4096 0x3def3c079e3de0f1e3deaac73fdd807bcf1e1e3d555555558a7fbb0780f1e0f79e3c3deaaaaaaaaaaaaace3fdd9e3c7bc1e078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaab1dfdd9e78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f7600f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555566bfbb03cf1e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaacf1e078f1e3de3cf783c079ef3cf5555555555555555555583c78f1ef07bc1e0f5555556781e0f55555bd5555555555555555555555555555555555555555555595fbb7bcf79e03cf0f7b82ff76f03c078f07bcf1e1e3d5555555555555771feec7bcf01e3c1ef3c7878f5555555555555555cc7fbb01e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaab70ff761ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaae83fdd9e1faaaaaaaaaaaaaaaaab4bf763cf7d555).1
private def s174 : State := .scan 5398029 9901120 17 4
private def z174 : Certificate := (decode 4096 0x1efa3eeccf79ef03c0f3de78f783c78f1ef1e7bc1e07aaaaaaaaaaaaaaaaaaaaaaaaaab45fdd8f37f55555a3eecd7f7bc3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef0f3de0f01ef55555555acbfeec7bc1ef3de0f01ef55555555555792ffbb01e07bc1ef3de0f01ef5555555555555555a8bfeec0f3c0783c0f783de7bc1e03d555555555555555555555bf3feecf3c79e1e780f0781ef07bcf78f555555555555555555555b73feecf001e1e3c79e1e3cf0f3c0783c0f783de7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaab467fdd8078783c3c78f3c3c79e1e780f0781ef07bcf7bd5555555555555555555555555555555556b4ffbb0783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6a7fdd83cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f7bd55555555555555555555555555555555555557e4ffbb3c9fd5555555555555555555555555555555555555555555555555555555b87fbb1e1fd5575eec3d63efd5661fab1f555).1
private def s175 : State := .scan 912266901 1673293760 31 4
private def z175 : Certificate := (decode 4096 0x7acf3dbd5558f3de7bc0f03cf79e3de1eaaaaaaaaaaaaac17f76787bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaad87f763c7bc3cf79ef3c079e3de3d55555555555557a7eede079e3c3cf79ef3c3d5555555555591fbb1e3cf1e1e7bcf7aaaaaaaaab783c787bd555567aaaaaaaaaaab3de78f3de7bcf01e78f783def555555555555555d9fbb1e1e7bc79e3c3cf7aaaaaaaaac0fddbc1ef1ef55563c7bd5587ab7aaaaaaaacf1e1e3cf78f7aaaaab783def559eaaaaab1e3d55555563cf79e3cf78f3deaaaaaddf763c3c7bd55bdeaaaab3c79eaadeaab3de7bd5bd555).1
private def s176 : State := .scan 26455740129 50198812800 37 3
private def z176 : Certificate := (decode 4096 0x1e7bcf0f03cf79e3def55555555574bfbb1e3de780f3c7bc1ef1e3cf1e3def555555555555555555757eecf3de780f3c7bc1ef1e3cf3d5555555555555555697eec079ef3de780f3c7bc7aaaaaaaaaaaaab33f767bc1e3c3cf79ef7aaaaaaaacf3d5555555555559ef3c0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd8f0f3c7879ef3de783d55555555556c7eec3cf1e1e7bcf7bd55555555647eec1ef1e78f0f3deaaaaaaaab3c3cf7aaac3dbd5555555559e3c78f3de3cf1e1ef555555557efbb07bc79ef55556787bd567aaaaaaab1e03cf7aaadeb3dbd555555).1
private def s177 : State := .scan 20982138723 40159050240 43 3
private def z177 : Certificate := (decode 4096 0xf1e3c079ef5555cafeec3cf1e3de0f79ef03deaaaaaaaaaaaac27f7679ef07bc78f3c78f783de7bc0f555555555555555555783fbb00f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9e3c3c79ef3c079e3de0f7aaaaaaaaaaaab79e3c079e7aaaaaab007bd55560f5555555555555555557cfbb3c78f3c78f3c78f783de7bc0f03d555555555555555556a3fbb03cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb3cf79e03cf1ef07bc78f3cf555555555555555595fbb0f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f7678f0f3de79edeaaaaaaaaaaaaaaab1e03cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f760f1e1e7bcf79e03deaaaaaaaaaaabe3f767879e3c3cf79ef7aaaaaaaaab078f0f3deaaaaab7aaaaab079e3c3cf79ef3c1eaaaaaaaaaab63f767879e3c3cf79ef55555555583c787bd555567aaaaab07879e3c3deaaaaaac1ef56f5556783dbd56f55555555).1
private def s178 : State := .scan 912266901 1673293760 23 4
private def z178 : Certificate := (decode 4096 0x1e3cf79ef3c079e3de0f78f1e7aaaaaaaaaaaaaaaaac2fddbde3c3cf79ef3c079e3de0f787ca7f760f3d5678f5555555555555555555555627eec7bde3cf787e57f7678f0f0f783de3c79e3c7bc1ef3def5555555555555555683fbb79e1e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaacefdd80f3c7bc1ef1e3cf1e3def5555555555555555adfbb0078f783de3c79e7aaaaaaaaaaac1ef07bc78f3cf55555555558f781ef59edeaaaaaaaaaaaaaaaaaaaaaaacdf767dfaaaaac7bc78f783c78f783de7bc0f03cf7aaaaaaaaaaaaaaaae27f7679ef07bc78f3c78f783de7bc0f03d555555555555555555555e0feec079e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd9e3c3c79ef3c079e3de0f7aaaaaaaaaaaab79e3c079e3deaaaaaaac01e79eaaaaac1eaaaaaaaaaaaaaaaaaaf9f761faadf55).1
private def s179 : State := .scan 17333071119 33465875200 67 3
private def z179 : Certificate := (decode 4096 0x1e3cf1e3de0f79ef5555555555598feec7bc78f3c78f783def55555555555588feec3cf1ef07bc78f3c78f7bd55555555555556f7eecf0f3c079e3de0f78f1e79eaaaaaaaaaaaaaaaeafdd878f3de780f3c7bc1ef7aaaaaaaaaaaaade78f01e78f78f5555555559e07aaaaaaaaaaaaaab0f1ef07bc78f3c78f7bd555555555555603fbb003cf1ef07bc78f3cf555555555555558dfbb3c7879ef3c780f3cf55555567aaaaaaaaaab03c079e3de0f78f1e79eaaaaaaaaaaaaaab6bf767879ef3de780f3c7bc1ef7aaaaaaaaaaaaaafcfdd878f3de780f3c7bd555555555bcf1e03deaaaab3d55555555560f01e7bcf79e03cf1ef55555555555561e3cf79e0f555556f3cf6f555555559e03cf7bd5556f555555).1
private def s180 : State := .scan 17333071119 33465875200 47 3
private def z180 : Certificate := (decode 4096 0x1ef78f3c7879ef3de7801e79eaab71fdd83c79e7aaaabd1fdd81ef1e3cf3d555555f0feede078f1e7bd55556f03cf7aaac3dbd55555555555555555555555a1fbb1e1e3cf3d83c7bc1ef3deaaaaaab29fdd9e3c3c03cf1ef07bc78f3cf5555555555555737eede78f01e78f783de3c79e7aaaaaaaaaaaaaaab3c01e3de0f7bd55555583de0f7aaaaac3c7aadef5555555555555555555561e0f5e2feec3de7bdeaaace7f761e3cf1e3de0f79ef5555555555763fbb3c1e3de0f78f1e78f1ef7aaaaaaaaaaaaabfbf761e1e03cf1ef07bc78f3cf555555555555555b5fbb79e3c079e3de0f78f1e7bd5555555555555567803c7bc1ef55555583de3d55587b7aaaaaaaaaaaaaaaaaaab1f55555).1
private def s181 : State := .power 189 320 13 2 4
private def z181 : Certificate := (decode 4096 0xf3d6679ef3d568fbb37bc79ef3deaaaadbddbde3cf7bc7879ef3de780f3c7bc1ef0f60f7ab3d55555555555555555555627eec1feaaaaebddb7f55665fd6679ef3c78f78f3e7f5555555568fbb33def783c079ef3c01fd555555555555e87fbb3def03c0f3de78f783c78f1ef1e7bc1e03cf79e01e7bd5a77fbb1e0f79e3c07bc79e3c3cf79e1eaaaaaaaaaaab2aff763c03de0f78f3c7879ef3cf555555555555555997fbb3c781e1e0f783de3cf1e1e7bd55555555555555559e00f783de3cf1e1ef55555555555560f03de3cf1ef555555560f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae17f7663cbf55555a3eeccfcfaab).1
private def s182 : State := .power 189 320 13 1 4
private def z182 : Certificate := (decode 4096 0x1f3).1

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
  fcheck_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z6 s6 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h7 : s7.Closed :=
  fcheck_sound z7 s7 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h8 : s8.Closed :=
  fcheck_sound z8 s8 [s3,s4,s5,s6,s7] ⟨h3,⟨h4,⟨h5,⟨h6,⟨h7,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h9 : s9.Closed :=
  fcheck_sound z9 s9 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h10 : s10.Closed :=
  fcheck_sound z10 s10 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h11 : s11.Closed :=
  fcheck_sound z11 s11 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h12 : s12.Closed :=
  fcheck_sound z12 s12 [s11] ⟨h11,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z16 s16 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h17 : s17.Closed :=
  fcheck_sound z17 s17 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h18 : s18.Closed :=
  fcheck_sound z18 s18 [s12,s14,s15,s16,s17] ⟨h12,⟨h14,⟨h15,⟨h16,⟨h17,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h19 : s19.Closed :=
  fcheck_sound z19 s19 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h20 : s20.Closed :=
  fcheck_sound z20 s20 [s19] ⟨h19,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h21 : s21.Closed :=
  fcheck_sound z21 s21 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h22 : s22.Closed :=
  fcheck_sound z22 s22 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h23 : s23.Closed :=
  fcheck_sound z23 s23 [s20,s21,s22] ⟨h20,⟨h21,⟨h22,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h24 : s24.Closed :=
  fcheck_sound z24 s24 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h25 : s25.Closed :=
  fcheck_sound z25 s25 [s24] ⟨h24,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h26 : s26.Closed :=
  fcheck_sound z26 s26 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h27 : s27.Closed :=
  fcheck_sound z27 s27 [s26] ⟨h26,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h28 : s28.Closed :=
  fcheck_sound z28 s28 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h29 : s29.Closed :=
  fcheck_sound z29 s29 [s28] ⟨h28,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h30 : s30.Closed :=
  fcheck_sound z30 s30 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h31 : s31.Closed :=
  fcheck_sound z31 s31 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h32 : s32.Closed :=
  fcheck_sound z32 s32 [s31] ⟨h31,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h33 : s33.Closed :=
  fcheck_sound z33 s33 [s29,s30,s32] ⟨h29,⟨h30,⟨h32,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h34 : s34.Closed :=
  fcheck_sound z34 s34 [s0,s2,s8,s9,s10,s18,s23,s25,s27,s33] ⟨h0,⟨h2,⟨h8,⟨h9,⟨h10,⟨h18,⟨h23,⟨h25,⟨h27,⟨h33,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h35 : s35.Closed :=
  fcheck_sound z35 s35 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h36 : s36.Closed :=
  fcheck_sound z36 s36 [s35] ⟨h35,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h37 : s37.Closed :=
  fcheck_sound z37 s37 [] True.intro (by decide +kernel)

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
  fcheck_sound z40 s40 [s38,s39] ⟨h38,⟨h39,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z43 s43 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h44 : s44.Closed :=
  fcheck_sound z44 s44 [s43] ⟨h43,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h45 : s45.Closed :=
  fcheck_sound z45 s45 [s36,s37,s40,s42,s44] ⟨h36,⟨h37,⟨h40,⟨h42,⟨h44,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h46 : s46.Closed :=
  fcheck_sound z46 s46 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h47 : s47.Closed :=
  fcheck_sound z47 s47 [s46] ⟨h46,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h48 : s48.Closed :=
  fcheck_sound z48 s48 [s47] ⟨h47,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h49 : s49.Closed :=
  fcheck_sound z49 s49 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h50 : s50.Closed :=
  fcheck_sound z50 s50 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h51 : s51.Closed :=
  fcheck_sound z51 s51 [s48,s49,s50] ⟨h48,⟨h49,⟨h50,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h52 : s52.Closed :=
  fcheck_sound z52 s52 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h53 : s53.Closed :=
  fcheck_sound z53 s53 [s52] ⟨h52,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z57 s57 [s56] ⟨h56,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z60 s60 [s59] ⟨h59,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h61 : s61.Closed :=
  fcheck_sound z61 s61 [s60] ⟨h60,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h62 : s62.Closed :=
  fcheck_sound z62 s62 [s61] ⟨h61,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h63 : s63.Closed :=
  fcheck_sound z63 s63 [s62] ⟨h62,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h64 : s64.Closed :=
  fcheck_sound z64 s64 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h65 : s65.Closed :=
  fcheck_sound z65 s65 [s63,s64] ⟨h63,⟨h64,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z71 s71 [s70] ⟨h70,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h72 : s72.Closed :=
  fcheck_sound z72 s72 [s71] ⟨h71,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h73 : s73.Closed :=
  fcheck_sound z73 s73 [s72] ⟨h72,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h74 : s74.Closed :=
  fcheck_sound z74 s74 [s73] ⟨h73,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h75 : s75.Closed :=
  fcheck_sound z75 s75 [s74] ⟨h74,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h76 : s76.Closed :=
  fcheck_sound z76 s76 [s45,s51,s53,s68,s69,s75] ⟨h45,⟨h51,⟨h53,⟨h68,⟨h69,⟨h75,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z79 s79 [s78] ⟨h78,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h80 : s80.Closed :=
  fcheck_sound z80 s80 [s79] ⟨h79,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h81 : s81.Closed :=
  fcheck_sound z81 s81 [s80] ⟨h80,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h82 : s82.Closed :=
  fcheck_sound z82 s82 [s81] ⟨h81,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h83 : s83.Closed :=
  fcheck_sound z83 s83 [s82] ⟨h82,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h84 : s84.Closed :=
  fcheck_sound z84 s84 [s83] ⟨h83,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h85 : s85.Closed :=
  fcheck_sound z85 s85 [s84] ⟨h84,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h86 : s86.Closed :=
  fcheck_sound z86 s86 [s85] ⟨h85,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h87 : s87.Closed :=
  fcheck_sound z87 s87 [s86] ⟨h86,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h88 : s88.Closed :=
  fcheck_sound z88 s88 [s87] ⟨h87,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h89 : s89.Closed :=
  fcheck_sound z89 s89 [s88] ⟨h88,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h90 : s90.Closed :=
  fcheck_sound z90 s90 [s89] ⟨h89,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h91 : s91.Closed :=
  fcheck_sound z91 s91 [s90] ⟨h90,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h92 : s92.Closed :=
  fcheck_sound z92 s92 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h93 : s93.Closed :=
  fcheck_sound z93 s93 [] True.intro (by decide +kernel)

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
  fcheck_sound z97 s97 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h98 : s98.Closed :=
  fcheck_sound z98 s98 [s91,s92,s93,s94,s95,s96,s97] ⟨h91,⟨h92,⟨h93,⟨h94,⟨h95,⟨h96,⟨h97,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h99 : s99.Closed :=
  fcheck_sound z99 s99 [s98] ⟨h98,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z102 s102 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h103 : s103.Closed :=
  fcheck_sound z103 s103 [s102] ⟨h102,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h104 : s104.Closed :=
  fcheck_sound z104 s104 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h105 : s105.Closed :=
  fcheck_sound z105 s105 [s101,s103,s104] ⟨h101,⟨h103,⟨h104,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z108 s108 [] True.intro (by decide +kernel)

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
  fcheck_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h112 : s112.Closed :=
  fcheck_sound z112 s112 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h113 : s113.Closed :=
  fcheck_sound z113 s113 [s112] ⟨h112,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h114 : s114.Closed :=
  fcheck_sound z114 s114 [s76,s99,s105,s107,s108,s109,s111,s113] ⟨h76,⟨h99,⟨h105,⟨h107,⟨h108,⟨h109,⟨h111,⟨h113,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h115 : s115.Closed :=
  fcheck_sound z115 s115 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h116 : s116.Closed :=
  fcheck_sound z116 s116 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h117 : s117.Closed :=
  fcheck_sound z117 s117 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h118 : s118.Closed :=
  fcheck_sound z118 s118 [s115,s116,s117] ⟨h115,⟨h116,⟨h117,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h119 : s119.Closed :=
  fcheck_sound z119 s119 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h120 : s120.Closed :=
  fcheck_sound z120 s120 [s118,s119] ⟨h118,⟨h119,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h121 : s121.Closed :=
  fcheck_sound z121 s121 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h122 : s122.Closed :=
  fcheck_sound z122 s122 [s121] ⟨h121,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h123 : s123.Closed :=
  fcheck_sound z123 s123 [s122] ⟨h122,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h124 : s124.Closed :=
  fcheck_sound z124 s124 [s123] ⟨h123,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h125 : s125.Closed :=
  fcheck_sound z125 s125 [s124] ⟨h124,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h126 : s126.Closed :=
  fcheck_sound z126 s126 [s125] ⟨h125,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h127 : s127.Closed :=
  fcheck_sound z127 s127 [s126] ⟨h126,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h128 : s128.Closed :=
  fcheck_sound z128 s128 [] True.intro (by decide +kernel)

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
  fcheck_sound z133 s133 [] True.intro (by decide +kernel)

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
  fcheck_sound z139 s139 [s136,s137,s138] ⟨h136,⟨h137,⟨h138,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h140 : s140.Closed :=
  fcheck_sound z140 s140 [s130,s132,s133,s134,s139] ⟨h130,⟨h132,⟨h133,⟨h134,⟨h139,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z143 s143 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h144 : s144.Closed :=
  fcheck_sound z144 s144 [s143] ⟨h143,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h145 : s145.Closed :=
  fcheck_sound z145 s145 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h146 : s146.Closed :=
  fcheck_sound z146 s146 [s145] ⟨h145,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h147 : s147.Closed :=
  fcheck_sound z147 s147 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h148 : s148.Closed :=
  fcheck_sound z148 s148 [s147] ⟨h147,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h149 : s149.Closed :=
  fcheck_sound z149 s149 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h150 : s150.Closed :=
  fcheck_sound z150 s150 [s141,s142,s144,s146,s148,s149] ⟨h141,⟨h142,⟨h144,⟨h146,⟨h148,⟨h149,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h151 : s151.Closed :=
  fcheck_sound z151 s151 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h152 : s152.Closed :=
  fcheck_sound z152 s152 [] True.intro (by decide +kernel)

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
  fcheck_sound z155 s155 [s152,s153,s154] ⟨h152,⟨h153,⟨h154,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z158 s158 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h159 : s159.Closed :=
  fcheck_sound z159 s159 [s158] ⟨h158,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h160 : s160.Closed :=
  fcheck_sound z160 s160 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h161 : s161.Closed :=
  fcheck_sound z161 s161 [s160] ⟨h160,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h162 : s162.Closed :=
  fcheck_sound z162 s162 [s155,s157,s159,s161] ⟨h155,⟨h157,⟨h159,⟨h161,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h163 : s163.Closed :=
  fcheck_sound z163 s163 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h164 : s164.Closed :=
  fcheck_sound z164 s164 [s163] ⟨h163,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z168 s168 [s166,s167] ⟨h166,⟨h167,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h169 : s169.Closed :=
  fcheck_sound z169 s169 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h170 : s170.Closed :=
  fcheck_sound z170 s170 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h171 : s171.Closed :=
  fcheck_sound z171 s171 [s169,s170] ⟨h169,⟨h170,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h172 : s172.Closed :=
  fcheck_sound z172 s172 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h173 : s173.Closed :=
  fcheck_sound z173 s173 [s171,s172] ⟨h171,⟨h172,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h174 : s174.Closed :=
  fcheck_sound z174 s174 [s140,s150,s151,s162,s164,s168,s173] ⟨h140,⟨h150,⟨h151,⟨h162,⟨h164,⟨h168,⟨h173,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h175 : s175.Closed :=
  fcheck_sound z175 s175 [] True.intro (by decide +kernel)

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
  fcheck_sound z178 s178 [s175,s176,s177] ⟨h175,⟨h176,⟨h177,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z181 s181 [s34,s114,s120,s127,s128,s174,s178,s180] ⟨h34,⟨h114,⟨h120,⟨h127,⟨h128,⟨h174,⟨h178,⟨h180,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h182 : s182.Closed :=
  fcheck_sound z182 s182 [s181] ⟨h181,True.intro⟩ (by decide +kernel)

private theorem close0 : (State.power 189 320 13 1 4).Closed := h182

end OddWeirdThreeEightThirteenCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdThreeEightThirteenCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdThreeEightThirteenCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdThreeEightThirteenCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdThreeEightThirteenCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdThreeEightThirteenCertificateCoordinates.divisorSum [x] *
          OddWeirdThreeEightThirteenCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdThreeEightThirteenCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdThreeEightThirteenCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdThreeEightThirteenCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdThreeEightThirteenCertificateArithmetic.State.power 189 320 13 1 4).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  change OddWeirdThreeEightThirteenCertificateArithmetic.Power 189 320 13 1 4 at h
  intro a aLower
  have run := h a aLower
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeEightThirteenCertificateCoordinates.TailFits (13 + 2) (xs ++ [(q,e)]) := by
    generalize hp : ((13 + 2):ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdThreeEightPrimeAfterSevenSplitCoordinates.number_cons (by rfl) xs
  have coordinateSumEq (p a : ℕ) := (OddWeirdThreeEightPrimeAfterSevenSplitCoordinates.powerSum_eq_sum p a).trans
    (OddWeirdThreeEightThirteenCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdThreeEightPrimeAfterSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdThreeEightPrimeAfterSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact transport OddWeirdThreeEightThirteenCertificateArithmetic.close0
