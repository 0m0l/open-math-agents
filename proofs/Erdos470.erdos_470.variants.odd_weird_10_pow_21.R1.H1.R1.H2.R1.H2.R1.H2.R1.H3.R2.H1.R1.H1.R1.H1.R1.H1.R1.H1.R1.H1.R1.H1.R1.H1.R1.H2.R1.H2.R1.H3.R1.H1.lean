import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-!
The kernel checks this finite certificate by evaluating the exact integer
bounds and divisor subset residues at each leaf.

Checker, soundness proofs and transport by Maurizio Parton with Codex, taken from
the accepted proofs of the sibling steps. Uses the coordinate lemmas from #15985.
The certificate data below were generated with Claude Code.
-/

-- Credit: Maurizio Parton with Codex (checker, soundness proofs, transport)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.lean

namespace OddWeirdThreeEightSevenSquaredCertificateCoordinates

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


end OddWeirdThreeEightSevenSquaredCertificateCoordinates

namespace OddWeirdThreeEightSevenSquaredCertificateCoordinates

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

end OddWeirdThreeEightSevenSquaredCertificateCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Search 1323 2280 9 5`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeEightSevenSquaredCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeEightSevenSquaredCertificateCoordinates

namespace OddWeirdThreeEightSevenSquaredCertificateCoordinates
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

end OddWeirdThreeEightSevenSquaredCertificateCoordinates

namespace OddWeirdThreeEightSevenSquaredCertificateCoordinates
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

end OddWeirdThreeEightSevenSquaredCertificateCoordinates






namespace OddWeirdThreeEightSevenSquaredCertificateIntervals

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


end OddWeirdThreeEightSevenSquaredCertificateIntervals

namespace OddWeirdThreeEightSevenSquaredCertificateResidues

open OddWeirdThreeEightSevenSquaredCertificateIntervals Finset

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

end OddWeirdThreeEightSevenSquaredCertificateResidues


namespace OddWeirdThreeEightSevenSquaredCertificateTerminal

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

end OddWeirdThreeEightSevenSquaredCertificateTerminal

namespace OddWeirdThreeEightSevenSquaredCertificateArithmetic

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

end OddWeirdThreeEightSevenSquaredCertificateArithmetic

namespace OddWeirdThreeEightSevenSquaredCertificateFloors

open OddWeirdThreeEightSevenSquaredCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeEightSevenSquaredCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeEightSevenSquaredCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeEightSevenSquaredCertificateFloors

namespace OddWeirdThreeEightSevenSquaredCertificateFloors

open OddWeirdThreeEightSevenSquaredCertificateCoordinates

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

end OddWeirdThreeEightSevenSquaredCertificateFloors

namespace OddWeirdThreeEightSevenSquaredCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeEightSevenSquaredCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeEightSevenSquaredCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeEightSevenSquaredCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeEightSevenSquaredCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeEightSevenSquaredCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeEightSevenSquaredCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeEightSevenSquaredCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeEightSevenSquaredCertificateFloors

namespace OddWeirdThreeEightSevenSquaredCertificateArithmetic

open OddWeirdThreeEightSevenSquaredCertificateCoordinates OddWeirdThreeEightSevenSquaredCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeEightSevenSquaredCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeEightSevenSquaredCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeEightSevenSquaredCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeEightSevenSquaredCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeEightSevenSquaredCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeEightSevenSquaredCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeEightSevenSquaredCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeEightSevenSquaredCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeEightSevenSquaredCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeEightSevenSquaredCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeEightSevenSquaredCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeEightSevenSquaredCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeEightSevenSquaredCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeEightSevenSquaredCertificateResidues.closed n s || OddWeirdThreeEightSevenSquaredCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeEightSevenSquaredCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeEightSevenSquaredCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeEightSevenSquaredCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeEightSevenSquaredCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeEightSevenSquaredCertificateArithmetic


namespace OddWeirdThreeEightSevenSquaredCertificateArithmetic

open OddWeirdThreeEightSevenSquaredCertificateCoordinates OddWeirdThreeEightSevenSquaredCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeEightSevenSquaredCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeEightSevenSquaredCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeEightSevenSquaredCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeEightSevenSquaredCertificateArithmetic

namespace OddWeirdThreeEightSevenSquaredCertificateArithmetic
open OddWeirdThreeEightSevenSquaredCertificateCoordinates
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


private def s0 : State := .power 1323 2280 29 1 4
private def z0 : Certificate := (decode 4096 0x787ab1ef55bd6f1ef55bd61eac7ab1ef6f558f33d6f55bd6f1ef55bd98f37b7aadeb).1
private def s1 : State := .scan 30429 54720 31 4
private def z1 : Certificate := (decode 4096 0xf1e1e7aba7dd9bcf3d56f5587b7acdef55563cf7bdbd66f7aaab31e7bcf3d56f559e78f7aaba7dd9bcf1eaadeab33de78f7aaab379e3c7aaaab379e7aacccf3d567aab3def59bdeccf5bd66f5558f7b33d655).1
private def s2 : State := .scan 25590789 47661120 31 3
private def z2 : Certificate := (decode 4096 0x79ef7aaab1e7bcf3de3cf1e1ef555555557efbb3d555663de3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd9bcf1e1e7bcf79e07aaaaaaaaaaab63f767bcf78f3c7879ef7aaaaaaaaab03f766f1e7bc79ef555556efbb378f3de3cf1eaaaaaabb7dd9e7bc79ef1e7aaaaaabd7dd98f1ef555555560f7bd567bc78f7aaaf9f76f5599e78f78f3d555562fbb37bc78f79eaaaad9f767bd5567bcf1eaacf7aacde7bd5bd555).1
private def s3 : State := .scan 370229643 667039080 29 4
private def z3 : Certificate := (decode 4096 0x1ef01e7bcf7aaaab33f7678f78f3c787bd5555555c1fbb1e3cf78f3deaaaaabb7dd8f0f6f555555560f1e3de3deaaaac5f760f1ef5556f5559e3d6f5555bc7bc7879ef3de780f3cf555555555555589fbb1ef1ef55687eecde3cf78f3deaaaaaddf763de3cf78f555559beecc78f55555558f1e3de3cf7aaaaae5f766f1e3deaabe7dd9eaac1e3deaab7acde7bd5bd5556078f1ef555bd56f558f1e3c7bd555b3eecc78f7aaacf1e7aaab3deaab0f6f59bdeaaac7bdbd55).1
private def s4 : State := .power 1323 2280 23 1 4
private def z4 : Certificate := (decode 4096 0xf2fd58f78f0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f761ef5d1fbb379ef1e78f0f3deaaaaaaaae0fdd83cf7aab77dd98f1eaaaaaab1e0f78f3def55555abeecde78f78f7aaaab17dd9ef555878f7aad9f76f59bcf7ab7aaaaccf660f1e3deaab7aaccf78f1ef5556cfbb379e3cf5556f559ef7b3deab37bd5558f3d6f555598f78f79e3c3cf79ef3c1eaaaaaaaaaab63f767bde3cf78f3deaaaaabb7dd8f663d555558f0f7ac5f766f78f1ef5556cfbb7aac1e7aadeb379eb7aaaaccfd9beab).1
private def s5 : State := .scan 11852757 22398720 37 3
private def z5 : Certificate := (decode 4096 0x7bdeab3de3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f7678f1ef1e7bc1ef56f5555555555599e3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555559cfeecde1ef1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555555b0feecf1e3cf3c7879ef3de781eaaaaaaaaaaaba3f766f1e7bc79e7aaaacde1eccf7ab3cdeaaaaaaaaaaab3de780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb3cf3de7bcf01e78f783def555555555555556e7eecc7879ef1e78f0f3deaaaaaaaab03f766f1e3c7bd559bc7bd567aaaaaaaaacde78f1ef1e7bdeaaaaaaab33de3c3cf79ef3c079eaaaaaaaaaaab13f7663c7bc79ef1e79eaaaaaab378f3def59bdeaaaaaaab3c7878f3de3d555566f3d555598f5555).1
private def s6 : State := .scan 382347 699960 31 4
private def z6 : Certificate := (decode 4096 0xf79e3c7bdeaaaaaacf1e3c7bdeaaaab7aaab1e3cf1e7aaaacde78f1ef1e79edeaaaaaaab07ab37aaaab31f560f1eb7aac79eacde78f3d555bd5663deb37bde3cf1e1e7bcf7bd555555555687eecf1e1e3deaacdef6f5555566f33c78f7aaaab3d558f66f3de3de3cf7aaaaae5f7663deaab7acde79bd5bd555).1
private def s7 : State := .scan 321553827 609665160 37 3
private def z7 : Certificate := (decode 4096 0xf79e3cf5555599ef3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab20ff7678f1e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf766f3cf79ef3c079e3de0f79eaaaaaaaaaaaaaab73f763c3c7879ef3de783d5555555555f1fbb378f3c7879ef3def5555555583c3cf7aaaaacc07bd559bd55555555555559ef1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada7f7678f1ef3c7879ef3de780f7aaaaaaaaaaaaf8fdd8f3c3cf1e1ef55555560f7ab7aaaaaaaaaaccf667bc079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaabebf7663c78f3c7879ef3de787aaaaaaaaaaab23f766f7bc79e3c3cf79ef7aaaaaaaaaad0fdd8f1e3cf7aaab378f3d558f3d67aaaaaaaaaacf1e3de3cf0f56f555555598f01ef55bd66f555555).1
private def s8 : State := .power 382347 699960 29 2 3
private def z8 : Certificate := (decode 4096 0x7bde3c7bc79ef5555556cfbb07bcf1e3de3cf79eaaaaaaaaab3c78f1e7bc7bd55a1fbb1e7bdeaaaaaaab3c7bd5555559bc78f78f7aaaaaf9f766f1e3c79ef3c7bc1e3c7bd555555555559afeecde3c3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd9bcf3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf763cf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf761ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd9879ef3de780f3c7bc1ef1e3d5555555555555555f9fbb30f1e7bcf01e78f7aaaaaaaaab379ef3c079e3d555555559ef3c079eaaaaac07aab37aaaaaaaaaaaaaaaaad9f763eab).1
private def s9 : State := .scan 110498283 202329480 29 4
private def z9 : Certificate := (decode 4096 0x1ef78f1ef1e79e79eab7bf761e03deaaabebf7678f0f3c7bdeab3cf6f5555555555555555b3eec79ef3c78f3cf79ef3c079e7aaaaaaaaabf3f763cf783c7879ef3def555555559eaaaaaaaaaaacf1e3c79e3cf1e1e7bcf7bd555555555e1fbb1e7879ef55587b7aaaaaaaaab3c78f555555566f1e7bcf78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f7678f0f3c787bd55556c7eecde3c78f7aab378f7b7aaaaaaaaaaac3c1eaafafdd9e3c7bc79e1eadeaaaaaaaacde3c7879ef3deaaaaaac4fdd98f0f1e7bc79ef55555566f1e3d9bd555555583c7bdeaaab37aaaab1e1e3cf1e1e7bcf7bd555555555e1fbb3c78f7bd555559bcf1e1ecdeaaaadeab078f556f59bd555).1
private def s10 : State := .scan 9614241 18358560 47 3
private def z10 : Certificate := (decode 4096 0x78f0f1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaab01fdd9bc7bde7bcf01e78f783de3c79ef55555555555555555c5fbb0f3de7bcf01e78f783def555555555555556e7eecdef0f3de7bcf01e78f78f55555555555555e9fbb1ef1e1e7bcf79e03deaaaaaaaaaaac4fdd83c3cf79ef3c1eaaaaaaaaab301e7bcf7bd555559878f66f5555555555555598f1ef1e7bc79e3c3cf79ef7aaaaaaaaaaac78f3c787bd55555566f1e79eaaac79e7aacf7aaaaaab3783c3deab3d5599ef1e7aaacde3cf7aaac7bd5559ef1ef559eacdef6f5555555).1
private def s11 : State := .scan 375849747 718904520 43 3
private def z11 : Certificate := (decode 4096 0xf378f1e7bb5fdd9bc79ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feec3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaad07f766f3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd8f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd87bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf7661e7bcf79e03cf1ef07bc78f55555555555555557e7eecc3c79ef3c079e3deaaaaaaaaacde7bcf01ef555559ef55555555555555555b3eecf1e3de03cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eecf1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd83cf79ef3c079e3de0f7bd55555555555555b9fbb3c7879ef3def555555555555555598f0f0f3c7879ef3de783d55555555556c7eecf0f3c7879ef3def55555555560f1e1e7bd555556f5555566f1e3c79ef55566f1e79eaaac79eb3deaaaac0f7aac3dbd559bc7bdbd56f55555555).1
private def s12 : State := .scan 355726917 697625280 59 2
private def z12 : Certificate := (decode 4096 0x3cf3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555917fbb378f3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf55555555555555555555555555555555555555555557cbfbb3c3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555557b3fbb3787f87f7661ef1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555555b0feecf1ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555703fbb31e1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf7661e7bcf79e03cf1ef07bc78f3cf5555555555555555566f3de780f3c7bc1ef3d555555555559e03cf1ef7aaab0f59bd555555555555555555).1
private def s13 : State := .scan 8272719 15855120 43 3
private def z13 : Certificate := (decode 4096 0x79e3eab17dd9e3c7bc78f3de7bcf01e78f783def555555555555555d9fbb1e1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f766f1e78f0f3de7bcf07aaaaaaaaaaac1e1e7bcf7bd5555556603cf79ef555559bd555555566f07bc1e3c3deaaaab7aaab33de3cf1e1e7bcf7bd55555555566f078f0f7aaaaaccf1e1e7aaaaab3cf598f7aaaaaacf78f3cf558f66f55566f1e79bd5bd555555555).1
private def s14 : State := .power 223587 417240 37 1 3
private def z14 : Certificate := (decode 4096 0x1e7e5f76f559ef78f78f0f1e3c7bc79ef55555555573bfbb3de079e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaab71fdd9e3c3cf79e3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf0078f783deaaaaab3d5555555555555555555cbeecf1e3de0f783c7879ef3deaaaaaaadeaaacf555555556679ef1e078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf8ff767bc78f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb1ecc3c78f3cf55555a8feecc3c3cf1ef07bdeaaaaaabbbf766f3de03cf1ef07bc78f3c78f783def555555555555555555558dfbb3c079e3de0f78f1e7bd55555555559e3de1eaaaaaaaaaaaaaaaaaaaaaaf5f766fab).1
private def s15 : State := .scan 6931197 13351680 71 3
private def z15 : Certificate := (decode 4096 0xf7bcf79e03cf1ef07bc78f3cf55555555555555555a5fbb1e3cf79ef3c079e3de0f7bd55555555555555767eec7879ef3de783d55555555e9fbb301e7bcf79e1eaaaaaaab30f1e7bd566f3def55555555559bc3c3cf79ef3c1eaaaaaaaaf4fdd9bc3cf79ef3c079e3de1eaaaaaaaaaaaaaaf4fdd9e3c3cf79ef3c079e7aaaaaaaaaaaaacc7879ef3de783d555555559879ef3deab379eaaaaaaaac1e7aaccf1e1e7bcf79e0f555555555598f0f3de7bdeaaaaacc3cf7aaaaaacf01e7bd5559bd5663d5555).1
private def s16 : State := .scan 6931197 13351680 59 3
private def z16 : Certificate := (decode 4096 0x3de3def07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555558cfeec3cf7aafc7f766f3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd8f79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaaadefdd81e78f783deaaaaaaaf6fdd9879e03cf1ef5555555757eecc3c79ef3c1eaaaaacde7bcf01e78f78f5555555559e07aaaaaaaaaaaaaaaab3783cf01e78f783deaaaaaaaaafafdd87bcf79e03cf1ef07bd555555555555c5fbb3c7879ef3c787aaadeaaaaaaaaaab33c0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9bcf01e78f783de3c79e3c7bcf5555555555555555556d7eec3de7bcf01ef5555555c5fbb33de7bcf01e78f783de3c79eaaaaaaaaaaaaaaaab0bf7679e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd98f0f3de7bcf01e78f7aaaaaaaaaaaab30f3de7bcf07aaaaab379ef3d6f555555555559f555).1
private def s17 : State := .scan 298041471 587473920 89 2
private def z17 : Certificate := (decode 4096 0x1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d55555555555555555555555555555555555555555555555555555555555555555555731feecc3cf0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd5555555555555555555555555555555555555555555555eafeecde7bc3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f76780f7bc78f3c78f783de7bc0f03cf79e3de0f1eaaaaaaaaaaaaaaaaaaaaaaaaaab91fdd83de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f7663de0f78f1e78f1ef07bcf781e7aaaaaaaaaaaaaaaac78f3c78f783de7bc0f7aaaaaaaaaaaaaac79e3c7bc1ef3de1eaaaaaaaaaab078f783de7bdeaaaaaaaacc0f783de7bd5555559bd555555555555555555555).1
private def s18 : State := .scan 298041471 587473920 73 2
private def z18 : Certificate := (decode 4096 0xf7bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0783c781ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae20ffdd8f781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbeff76787bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555d97fbb31f5555).1
private def s19 : State := .scan 6931197 13351680 43 3
private def z19 : Certificate := (decode 4096 0x1ef78f3c7879ef3c1e07aaaaba5fdd9e01e78f1ef07bcf781eaaaaaaaaaaab09fdd9e3de0f0f1e78f1ef07bcf7aaaaaaaaaaaac0f3c78f783def55555555560f1e3def555559e3d5555555555555555555555555a1fbb33cfd707eecf1e3de7bc1e03cf79e03cf79e0079e1e0f0f3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe97fdd9ef07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab32ff763c780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd555555555555555555555555555555555555555555555555555555555555555f87fbb3c7879ef3de3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f76780f3c7bc1ef1e3cf1e3de0f79ef03d55555555555555555555678f783c3c79e7aaaaac0f3cf55560f7ab7aaaaaaaaaaaaaaaaaaaaaaaaab77dd98f1f5555).1
private def s20 : State := .scan 256454289 507363840 167 2
private def z20 : Certificate := (decode 4096 0x1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555556cbfbb30f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd555555555555555555555555555555555555555570bfbb31ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac781e079ef3c7bc1e3c78f78f3de0f01ef55555555555555555555555555559bc0f03cf79e3de0f1e3c7bc79ef0780f3d55555555555555555555555555560781e7bcf1ef078f1e3de3cf787aaaaaaaaaaaaaaaaaaaac0f1e78f783c78f1ef1ef55555555555559bcf1ef078f1e7aaaaaaaaab3c3c1e3c7bd5555559bc1e3d555603d663d5555555555555555555555).1
private def s21 : State := .scan 256454289 507363840 127 2
private def z21 : Certificate := (decode 4096 0x7bc783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f555555555555555555555555555555555555555555555555555555555555555555555555555927fbb1e780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf63fdd98f783de3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555596feec79e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb5fdd8f781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd9f5555555555).1
private def s22 : State := .scan 6931197 13351680 37 3
private def z22 : Certificate := (decode 4096 0x79ef3de780f3c7bc1ef1e3cf1e3de0f01eaaf17f76780f55587aaaaaaaaaaaaaaaaaaaaaaaaaaac2fdd98f3de7bde0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557f0ffbb3c03f55555555767eecf79e3c3cf79ef7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555555d07fbb3c07bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f7678f783c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb03cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaac79e3c7bc1e3de0781e7bd555555556780f03d55555603dbd555555555555555555555555555555555b1fbb37d5).1
private def s23 : State := .scan 1624806729 3104001120 59 3
private def z23 : Certificate := (decode 4096 0x3c7879ef3deaaaaaabe3f761e3cf1e1e7bd5555555e1fbb3c3cf1e1ef55555560f7ab7aaaaab7bcf1e1e7bcf79e0f55555555555b1fbb1ef78f3c7879ef3deaaaaaaaaad0fdd8f1e7bd5559bc79e3c3deaaaaaac79ef567bd555555bc79ef1e78f0f3deaaaaaaaab1e3cf7aaab30f3deaab1e7bd5563decf7aaaaaac78f1ef55661ef558f7aac7bd55581ef559eaccf6f6f5555).1
private def s24 : State := .scan 37786203 70545480 43 4
private def z24 : Certificate := (decode 4096 0x3c78f07bc79e3c3cf79ef555555555687eecf0f3c787bd55555583deadeaaaab0787bd561edeaaacf1eb7aaaaaaaac1e0f703fbb783de783d5555e5fbb3c3cf79ef3c1eaaaaaaaecfdd81e1e7bcf79e1eaaaaaaaab93f7678f0f1e7bd56f555555555555558f1ef03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf763def3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd879ef55b9fbb37bc3cf79ef3c079e3de3d55555555555557a7eec7bc7879ef3de780f7aaaaaaaaaaab13f763d99eaaaaaaaaab1e3eaaab078783de3cf7aaaab3c3deab0f6f555556f079edeab7aaaaab1e07bc79e3c3cf79ef5555555555c1fbb07bc79ef55556787bd563deaaaaacde3cf78f3deaaaac78f7aab378f7aacf55558f1ef59bdedeab3cdeaaaaaac783dbd6f3d6f5bd5555).1
private def s25 : State := .scan 1398089511 2680728240 59 3
private def z25 : Certificate := (decode 4096 0xf61e7bcf7aaafcfdd9ef078f0f3deaaaaab3cf5555555bcf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf763cf3de7bcf01e78f783def555555555555556e7eec787bd55e9fbb378f3c7879ef3de783d5555555555679eaaaaaab78f0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f760f0f7aaab93f76678f0f7aaaac4fdd98f3c7879ef3de787aaaaaaaaaab3cf55555563c3cf7aae8fdd9879ef55598f3c7879ef5555559ef555563c3dbd55983dbd5663cf5bd55555).1
private def s26 : State := .power 1398089511 2680728240 43 1 2
private def z26 : Certificate := (decode 4096 0x3c7bc79ef1e78f0f3de78f0f555bd55555555555556afbb78f07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4aff76f1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad53fdd8f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae37f767bc78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb3c7879ef79e03cf1ef07bc78f3cf555555555555555595fbb79e3c079e3de0f78f1e7bd55555555555555600f3c7bc1ef1e3d555555555555803c7bc7aaaab07bd563d5555555555555555555572fbb).1
private def s27 : State := .scan 37786203 70545480 37 4
private def z27 : Certificate := (decode 4096 0xf3cf78f3de3cf1e1e3dbcf1ef6fdd80f556f555555555555557afbb3bf3c78f78f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fdd8f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3de3c0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9e3c3cf79e3c079e7aaaaaab3c1eaaaaaaaaaaaaaaaaaab1e1faaaaab3cf1e3de3cf0f7ab81fdd803cf3d5555cdfbb3c7878f3de787aaaaade79ecf55555555555555556cfbb078f780f3c7bd5555edfbb3c7bcf01e79eaaaaaaaf2fdd83cf79ef3c07bd55555555b9fbb3c7879ef3def55555555555555558f00f3de7bcf01ef555555555667eec1e3c3cf79ef3c1eaaaaaaaaaaf8fdd9e1e78f0f3de7bdeaaaaaaaaac1e3c3cf7aaaaaadeaaaaac0f3c7879ef3de787aaaaaaaaaaae8fdd9e1e78f0f3de7bd5555555560f1e1ef555559eaaaaac1e1e7bd5560f7ab7aaab3c1edeab7aaaaaaaab37d5).1
private def s28 : State := .scan 1171372293 2257455360 59 3
private def z28 : Certificate := (decode 4096 0x78f3de3cf1e1e7aaaaaaaaaab78f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab59fdd9ef78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555555a8feec7bc7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f7678f0f3de78f01e78f78f5555555559e01edeaaaaaaaaaaaaaaaaade3cf780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaab1bf763de7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd9e3c3cf79ef3c07bd5555556f3c787aaacf5555555555563c79eaab30f563c79ef3de780f3c7bc1ef55555555555555767eecf1e1e3cf7bd55bcf7bd5555555558f3c7878f6f555555bd55555).1
private def s29 : State := .scan 50369008599 99328035840 109 2
private def z29 : Certificate := (decode 4096 0x1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555555555555578bfbb0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee7f7600f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f761e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd83de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fddbc0f1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaac3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f03d555555555555555583c78f783de7bc0f7aaaaaaaaaaaab3c0f783de7bc0f55555555563de07bd6f555555555555555555555).1
private def s30 : State := .scan 1171372293 2257455360 43 3
private def z30 : Certificate := (decode 4096 0x78f3c7879ef3deaaaaaaaac8fddbde3cf1e1e79ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabadfddbcf3f555555555687eec3cf78f3c7879ef3def555555555557efbb1e7bc3de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555765feec79e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01ef555555555555555555555555555555555555555555555555555555555555555847fbb3c7879ef3c3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f767803c7bc1ef1e3cf1e3de0f79ef03d55555555555555555555678f783c3c79e7aaaaac0f3cf55560f7ab7aaaaaaaaaaaaaaaaaaaaaaaaab77dd8f1f5555).1
private def s31 : State := .scan 43340774841 85783303680 163 2
private def z31 : Certificate := (decode 4096 0x78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd55555555555555555555555555555555555555555555555555e6feecf00f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab55fdd8f781e7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd55555555555555555555555555555555555555563de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaab03c79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaac78f783c78f1ef1e7bc7aaaaaaaaaaaaaaacf0f078f1e3de3cf7bd5555555555581e3c78f78f3def5555555555583c0f7aac3dbd5555555555555555555555555).1
private def s32 : State := .scan 1171372293 2257455360 37 3
private def z32 : Certificate := (decode 4096 0x1ef3de7bcf00f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d5555555555555555555555555555555555705feec3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d5555555555555555555555555555555555555555c67fbb003c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab78ff76f03de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae83fdd9e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555555555555555555a07fbb03c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555555555555555555555555556bbfbb0fd5555555555555555f9fbb3cf1e1e7bcf7bd5555555f1fbb37d5).1
private def s33 : State := .scan 1095799887 2116364400 61 3
private def z33 : Certificate := (decode 4096 0x1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd5555555555555555555555555555555555555555555555555555555807fbb3def781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd555555555555555555555555555555555555555570bfbb1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb3c7879ef3c780f3c7bc1ef1e3cf3d5555555555555559e00f1ef07bd55555678f55555555555555555558f3de78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f763c7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fdd9e3c3cf79e3c079e3de0f7aaaaaaaaaab3c03dbd5555555555555558f1eab378f01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaab1bf7678f0f3de78f01ef555559eaaaaaaaaab1e78f0f3de78f0f555bd55555556f55555).1
private def s34 : State := .scan 1095799887 2116364400 43 3
private def z34 : Certificate := (decode 4096 0xf1e1e7bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae33fdd9e003c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd555555555555555555555555555555555555555555555555555cefeecf1ef0787bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab39fdd87bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeec3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb3c78f783c7bc0f03cf79e3de0f3d5555555555555559e03c0f3de78f783cf5555555555555580079ef3c7bdeaaaaaaab03cf7bd555555555555555555555555555555555555c9fbb079e3c3cf7aaaaaaac8fdd98f0f1e7bc79e3c3deaaaaaaaaab37d5555).1
private def s35 : State := .scan 40544595819 80421847200 199 2
private def z35 : Certificate := (decode 4096 0xf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef55555555555555555555555555555555555555731feec0783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc3fdd81e79e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d555555555555555555555555555555555555555555555fefeecf1e078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f3d55555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1ef55555555555555555555555555583c079e3c078f07bcf1ef5555555555559e00783def55555bd555555555555555555555555555555555).1
private def s36 : State := .scan 869082669 1693091520 73 3
private def z36 : Certificate := (decode 4096 0x1ef3c7879ef3cf0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab30ff767801e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef55555555555555555555555555555555555555555556cbfbb3c7bc1e3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd81e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555555583c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f3de7bd55555555559e03c0f3deaaaaaaac07b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab63f763cf1e1e7bcf0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f767803c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555594feecf1ef07878f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaab1e0f1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaacf1e3de0f1ef7aacf795555555555555555555555555555559e3c3cf79e3c01e3de0f78f1e79eaaaaaaaaaab3c7bc1e7b7aaaaaaaaaaacf0078f556f55555555555555).1
private def s37 : State := .scan 53014042809 104971674240 151 2
private def z37 : Certificate := (decode 4096 0x1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555711feec0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf83fdd878f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd555555555555555555555555555555555555555555555555fefeecf1e3de0f0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fdd9e03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf79e3c0f1e3c7bc79ef0783d55555555555555583c78f1e1e7bdeaaac1ef56f55555555555555555555555555555555).1
private def s38 : State := .scan 869082669 1693091520 61 3
private def z38 : Certificate := (decode 4096 0xf7bcf79e01ef3c0f0f3deaaaaaaaba6ff7678f783cfd555555555555c5fbb1e7879ef3cf78f3c7879ef3c0f0f3cf5555555555555555b57fbb3c03cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab90ff7678f783c3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f761ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555555555555555c2feec0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaac003cf79e3de0f3d55555555556079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab53f763e27eecdf555).1
private def s39 : State := .scan 37786203 70545480 17 4
private def z39 : Certificate := (decode 4096 0xf79efe3eeccf79e7bcf01e3c1ef3c7879eaaaaaaaaaaaaaaaafa3fdd9e3c7cfeaaaaad1f763de780f1e0f79e3c3c7aaaaaaaaaaaaaab38ff763c3cf1ef07bc78781e1e7bd5555558b7fbb3c78f783c0f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d555555555555555555555555555555555555609feecf1fd5555555555555555555edfbb3cf79ef7aaac2fdd9dfaaab78f7bcf01e7aaaaaacafdd9ef3cf1e1e7bcf79e03cf5555555555555747eecf1e3de0f3c7bc7aaab01fdd801e78f7aaaaaac6fdd9e3c3cf79e3c1eaaacf555555555556783de7bcf01e79eaaaaaaaae2fdd9e3c3cf79e3c3d556f55555555560f1e1e7bcf7bd55555556f55555555555561fab1f55555).1
private def s40 : State := .power 1323 2280 13 2 4
private def z40 : Certificate := (decode 4096 0x1e7bcf3de78f1ef5555568fbb1ef1e7bcf1e3def555555556f1e79ec1ef56efbb1e7aaaaaab079e3deab97dd83c7bd5558f0f7acf6f5555556781e3def55558f0f7acf6f5555583c7aaac79eaaaaaaaaaab34feb33de7bde78f1ef1e7bc3e27eedeaaaaaaaaabc7dd9998f78f3de78f1ef7aaaaaaaab33378f3de78f3d5555559983fab2fc7bd667ecde78f1ef0787bd563deaaacf3dbd5555555667d678f0f07bc79ef55556787bd563deaaaaacde3c7bd66f7b7aacf37aaaaaab31e3decdeaaaaaaaaaaab).1
private def s41 : State := .scan 19370043 36719400 61 4
private def z41 : Certificate := (decode 4096 0x78f3def01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf763def3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd9e3c3cf1ef3c1eaaaab7aaaaaaaaab1e3cf5559bc7879ef3de780f3c7bc1ef55555555555555599fbb3c7879e3deadeaaaaaaab1e78f0f3d55555bd555563c787bd89fbb3d5566f1e78f0f3de7bcf07aaaaaaaaaaacf1e1e7aaaaaaac79e7aadeaaac07b7aadeb378f3d6f55bd555).1
private def s42 : State := .scan 716691591 1395337200 67 3
private def z42 : Certificate := (decode 4096 0x7bc7879ef0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaecbfdd9ef3c01ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabadfdd9e3de0f03de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555555acfeec0f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de7bd555555555555555555555555555555555556d3fbb03c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f7678f1ef078f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef07bd555555555555580079ef3c7bd555555581ef55555555555555555555555555555555555627eec79ef56c7eecde3cf1e1e7bc1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555556abfbb3de7803c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd9e3de0f0f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaac783c78f783de7bc0f5555555555559e3c7bcf55555555555555555555555555678f0f3c7bcf0078f783de3c79e7aaaaaaaaaaacf1ef079edeaaaaaaaaaaaacf79e00f5bd555555555555555).1
private def s43 : State := .scan 43718187051 86510906400 127 2
private def z43 : Certificate := (decode 4096 0x3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8cff7678f783c78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf77f761e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555579bfbb079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f7678f1ef078f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de0f01e7bcf3d55555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef1e7bdeaaaaaaaaaaaaab3c7bc1e3d55555555555555555555555555555555).1
private def s44 : State := .scan 600471333 1175020800 103 3
private def z44 : Certificate := (decode 4096 0xf3de78078f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f7678f783cf07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555ccfeec3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555753fbb078f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d55555555555555555555555555555559e3c7bc1e3de0781e7bcf1ef07bd555555555555556780f03cf79e3de1eaaaaaaaaaaaac003cf79ef55555581ef55555555555555555555555555555567bcf0078f783c3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555556079e3c7bc1ef3de0781e7bd5555555555555555560f1e3de0f79ef03c0f5555555555555559e3c7bc1e7b7aaaaaaaaaaaaaaaaacf1ef0780f3c78f783def55555555560f1e3def555559e7aaaaac03cf55bd56f55555555555555).1
private def s45 : State := .scan 47437235307 94001664000 151 2
private def z45 : Certificate := (decode 4096 0x1e78f0f3c3c1ef07bc79e3c3cf79e07bd55555555555555555555555559e7fbb1e00f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d5555555555555555555555555555555555555fc7fbb3c78f783c1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9dfdd9e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def555555555555555555555555555555555555555555555555575bfbb01e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f76079e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f5555555555555555555555555555555555559e3de0f1e3c7879ef0780f3de787aaaaaaaaaaaaab07bc1e03cf79e7aaaaaaaaaaacf03c079ef3deaaaaaaaab0f55555555555555555555555555555555555).1
private def s46 : State := .scan 43834407309 86951539200 181 2
private def z46 : Certificate := (decode 4096 0xf078f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef55555555555555555555555555555555789feecf3cf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf63fdd801e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555b87fbb03cf0f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00ff7678f783c78f1e1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c7879ef55555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3deaaaaaaaaaaab3c00f07bdeaaaab00f7bd555bd555555555555555555555555555555555555555).1
private def s47 : State := .scan 19370043 36719400 31 4
private def z47 : Certificate := (decode 4096 0x3de3c7bc787bc78f3c78f783de7bc079e3c3deaaaab5aff76079e79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaab3cff7678f783c78f1e0f3de780f1e0f79e3c3c78f3c7879e1e3d5555555555555555555555555555d47fbb003cf79e03c783de78f0f1e3cf1e1e7878f555555555555555555555555555555a47fbb3c1e03cf79e03c783de78f0f1e3cf1e1e787bd5555555555555555555555555555556e1feec1e03cf1e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f7aaaaaaaaaaaaaaac03de78f0f1e3deaaaaaaaaaab07bcf1e03d59eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd9ef1e78f783de3c1ef5db7fbb3c78f5fd555555555555559dfbb1ef3c079e3de0f9fd5555555555d5fbb3c7879e3faaaaaaaaaaaaaad9f763cf79e3c3e97eecde79ef3de7817eaaaaaaab73f761faaaaaaab3de78f1e79e3c3cf79ef7aaaaaaaad8fdd87bc79e3c3cf79ef555555555687eecf0f3c7879ef3deaaaaaaaab078f0f3de7bdeaaaaaaab3cf5555555555566f078f783de3cf1e1e7bcf7bd555555555567879e3c3cf7bd555555560f1e1e78f7ab7aaaaaab3d55555555663c079ef1e78f0f3d55555555560f787b3cf555559e0f3deafcfdd9e7aaab079eab7aaaaab37d5555555).1
private def s48 : State := .scan 1323 2280 11 5
private def z48 : Certificate := (decode 4096 0x3de78f7bc78f78f3deaaaaaad9f763cf79e3c7bc79ef1eaaaaaaaaaacf79e3c783d9eaac1e7b7aadeaaaaaaaaaaaac3dd9bcf1e3de3cf78f3c7879e787aafafdd9ef3d55555555555555abeecf7f55587bb3335fccf79e3c1edeab3d55559bcf27f5559bcf1ef7bd89fbb1ef78f3de3cf1ef555555559beecf0f1ef1e7bc79e7aaaaaaaaabe7dd9e3c7879e1e7bd5560f7ab3d555558f3c1edeab7aaaaaaaaaaaaacccc1fcefd5559bc7e3ef55555).1
private def s49 : State := .scan 1323 2280 9 5
private def z49 : Certificate := (decode 4096 0x7d).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h0 : s0.Closed :=
  checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h1 : s1.Closed :=
  checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h2 : s2.Closed :=
  checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h3 : s3.Closed :=
  checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h4 : s4.Closed :=
  checkCertificate_sound z4 s4 [s1,s2,s3] ⟨h1,⟨h2,⟨h3,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h5 : s5.Closed :=
  checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h6 : s6.Closed :=
  checkCertificate_sound z6 s6 [s5] ⟨h5,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h7 : s7.Closed :=
  checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h8 : s8.Closed :=
  checkCertificate_sound z8 s8 [s7] ⟨h7,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h9 : s9.Closed :=
  checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h10 : s10.Closed :=
  checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h11 : s11.Closed :=
  checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h12 : s12.Closed :=
  checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h13 : s13.Closed :=
  checkCertificate_sound z13 s13 [s12] ⟨h12,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h14 : s14.Closed :=
  checkCertificate_sound z14 s14 [s13] ⟨h13,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h15 : s15.Closed :=
  checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h16 : s16.Closed :=
  checkCertificate_sound z16 s16 [s15] ⟨h15,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h17 : s17.Closed :=
  checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h18 : s18.Closed :=
  checkCertificate_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h19 : s19.Closed :=
  checkCertificate_sound z19 s19 [s16,s18] ⟨h16,⟨h18,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h20 : s20.Closed :=
  checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h21 : s21.Closed :=
  checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h22 : s22.Closed :=
  checkCertificate_sound z22 s22 [s19,s21] ⟨h19,⟨h21,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h23 : s23.Closed :=
  checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h24 : s24.Closed :=
  checkCertificate_sound z24 s24 [s23] ⟨h23,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h25 : s25.Closed :=
  checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h26 : s26.Closed :=
  checkCertificate_sound z26 s26 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h27 : s27.Closed :=
  checkCertificate_sound z27 s27 [s24,s25,s26] ⟨h24,⟨h25,⟨h26,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h28 : s28.Closed :=
  checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h29 : s29.Closed :=
  checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h30 : s30.Closed :=
  checkCertificate_sound z30 s30 [s28,s29] ⟨h28,⟨h29,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h31 : s31.Closed :=
  checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h32 : s32.Closed :=
  checkCertificate_sound z32 s32 [s30,s31] ⟨h30,⟨h31,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h33 : s33.Closed :=
  checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h34 : s34.Closed :=
  checkCertificate_sound z34 s34 [s33] ⟨h33,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h35 : s35.Closed :=
  checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h36 : s36.Closed :=
  checkCertificate_sound z36 s36 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h37 : s37.Closed :=
  checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h38 : s38.Closed :=
  checkCertificate_sound z38 s38 [s36,s37] ⟨h36,⟨h37,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h39 : s39.Closed :=
  checkCertificate_sound z39 s39 [s27,s32,s34,s35,s38] ⟨h27,⟨h32,⟨h34,⟨h35,⟨h38,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h40 : s40.Closed :=
  checkCertificate_sound z40 s40 [s10,s11,s14,s22,s39] ⟨h10,⟨h11,⟨h14,⟨h22,⟨h39,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h41 : s41.Closed :=
  checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h42 : s42.Closed :=
  checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h43 : s43.Closed :=
  checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h44 : s44.Closed :=
  checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h45 : s45.Closed :=
  checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h46 : s46.Closed :=
  checkCertificate_sound z46 s46 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h47 : s47.Closed :=
  checkCertificate_sound z47 s47 [s41,s42,s43,s44,s45,s46] ⟨h41,⟨h42,⟨h43,⟨h44,⟨h45,⟨h46,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h48 : s48.Closed :=
  checkCertificate_sound z48 s48 [s0,s4,s6,s8,s9,s40,s47] ⟨h0,⟨h4,⟨h6,⟨h8,⟨h9,⟨h40,⟨h47,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h49 : s49.Closed :=
  checkCertificate_sound z49 s49 [s48] ⟨h48,True.intro⟩ (by decide +kernel)

private theorem close0 : (State.scan 1323 2280 9 5).Closed := h49

end OddWeirdThreeEightSevenSquaredCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdThreeEightSevenSquaredCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdThreeEightSevenSquaredCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdThreeEightSevenSquaredCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdThreeEightSevenSquaredCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdThreeEightSevenSquaredCertificateCoordinates.divisorSum [x] *
          OddWeirdThreeEightSevenSquaredCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdThreeEightSevenSquaredCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdThreeEightSevenSquaredCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdThreeEightSevenSquaredCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdThreeEightSevenSquaredCertificateArithmetic.State.scan 1323 2280 9 5).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  change OddWeirdThreeEightSevenSquaredCertificateArithmetic.Search 1323 2280 9 5 at h
  have run := h
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeEightSevenSquaredCertificateCoordinates.TailFits (9) (xs ++ [(q,e)]) := by
    generalize hp : ((9):ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdThreeEightPrimeHigherSevenSplitCoordinates.number_cons (by rfl) xs
  have coordinateSumEq (p a : ℕ) := (OddWeirdThreeEightPrimeHigherSevenSplitCoordinates.powerSum_eq_sum p a).trans
    (OddWeirdThreeEightSevenSquaredCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdThreeEightPrimeHigherSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdThreeEightPrimeHigherSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  exact transport OddWeirdThreeEightSevenSquaredCertificateArithmetic.close0
