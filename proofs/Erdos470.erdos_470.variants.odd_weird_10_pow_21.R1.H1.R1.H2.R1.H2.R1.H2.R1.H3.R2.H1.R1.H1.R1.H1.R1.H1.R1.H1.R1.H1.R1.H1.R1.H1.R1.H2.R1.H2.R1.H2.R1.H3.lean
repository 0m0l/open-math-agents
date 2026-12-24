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

namespace OddWeirdThreeEightFifteenCertificateCoordinates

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


end OddWeirdThreeEightFifteenCertificateCoordinates

namespace OddWeirdThreeEightFifteenCertificateCoordinates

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

end OddWeirdThreeEightFifteenCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdThreeEightFifteenCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeEightFifteenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeEightFifteenCertificateCoordinates

namespace OddWeirdThreeEightFifteenCertificateCoordinates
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

end OddWeirdThreeEightFifteenCertificateCoordinates

namespace OddWeirdThreeEightFifteenCertificateCoordinates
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

end OddWeirdThreeEightFifteenCertificateCoordinates






namespace OddWeirdThreeEightFifteenCertificateIntervals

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


end OddWeirdThreeEightFifteenCertificateIntervals

namespace OddWeirdThreeEightFifteenCertificateResidues

open OddWeirdThreeEightFifteenCertificateIntervals Finset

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

end OddWeirdThreeEightFifteenCertificateResidues


namespace OddWeirdThreeEightFifteenCertificateTerminal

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

end OddWeirdThreeEightFifteenCertificateTerminal

namespace OddWeirdThreeEightFifteenCertificateArithmetic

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

end OddWeirdThreeEightFifteenCertificateArithmetic

namespace OddWeirdThreeEightFifteenCertificateFloors

open OddWeirdThreeEightFifteenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeEightFifteenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeEightFifteenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeEightFifteenCertificateFloors

namespace OddWeirdThreeEightFifteenCertificateFloors

open OddWeirdThreeEightFifteenCertificateCoordinates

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

end OddWeirdThreeEightFifteenCertificateFloors

namespace OddWeirdThreeEightFifteenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeEightFifteenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeEightFifteenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeEightFifteenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeEightFifteenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeEightFifteenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeEightFifteenCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeEightFifteenCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeEightFifteenCertificateFloors

namespace OddWeirdThreeEightFifteenCertificateArithmetic

open OddWeirdThreeEightFifteenCertificateCoordinates OddWeirdThreeEightFifteenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeEightFifteenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeEightFifteenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeEightFifteenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeEightFifteenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeEightFifteenCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeEightFifteenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeEightFifteenCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeEightFifteenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeEightFifteenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeEightFifteenCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeEightFifteenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeEightFifteenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeEightFifteenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeEightFifteenCertificateResidues.closed n s || OddWeirdThreeEightFifteenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeEightFifteenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeEightFifteenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeEightFifteenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeEightFifteenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeEightFifteenCertificateArithmetic


namespace OddWeirdThreeEightFifteenCertificateArithmetic

open OddWeirdThreeEightFifteenCertificateCoordinates OddWeirdThreeEightFifteenCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeEightFifteenCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeEightFifteenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeEightFifteenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeEightFifteenCertificateArithmetic

namespace OddWeirdThreeEightFifteenCertificateArithmetic
open OddWeirdThreeEightFifteenCertificateCoordinates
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


private def s0 : State := .power 4347 7680 29 2 3
private def z0 : Certificate := (decode 4096 0x1e7b3d63d5bd63d6f663deab7ade7ac7ab1ef66f6f558f7b7aadeb).1
private def s1 : State := .scan 2299563 4070400 29 4
private def z1 : Certificate := (decode 4096 0x3dbd56f5bc7bdbd56f58f58f3deadeab1e7adeab7ac1edeab1eacc7bd9bdbd56f5bd).1
private def s2 : State := .power 189 320 23 2 4
private def z2 : Certificate := (decode 4096 0x3c03dbd56f581ef56f558f7b7aadeb3d8f7b7aac3d9bdbd56f5bd563eac7bc7bdbd56f5983dbd567acc7bd99ef56f55bd66f2ab).1
private def s3 : State := .power 104139 192000 31 1 2
private def z3 : Certificate := (decode 4096 0x1ecc79ef3cf55667b3d67aaaac79ef3c7aaaccf67acf7ab3deaaaac7bc78f7aaab67dd9998f3cf5566f3c7bd55599ecf599e7aacf37aaaab1e78f3d5574fbb3333de7ab379e7aab33d9eb3deacf7ab3deacf7aaaab).1
private def s4 : State := .power 3020031 5574400 31 1 2
private def z4 : Certificate := (decode 4096 0x3c79ef3cf559eaaab1e79e3deaae9f766f3cf559e3d559ef555563cf3c79eaaba7dd98f3d5678f55678f7aaacf7b7aaaab1ef1e3deaaad9f766663cf3d559bcf1ef555667b3d67bd59e7aacf7b7aaaab).1
private def s5 : State := .power 3591 6400 29 3 3
private def z5 : Certificate := (decode 4096 0x1e7aab7ade3cf7bdbd555bd63d63cf79e7aacf55558f3de79eaacdef67acf55558f558f58f3de79eab3d55563cf3c7bd55d3eecde78f5567bd55558f3de78f55599ecf59ef567bd55558f7aab).1
private def s6 : State := .scan 82593 153600 37 3
private def z6 : Certificate := (decode 4096 0x79e78f7aad9f7678f3d5559e3d5bd55666678f3d567acf7aacc79eab3c7aab3c7bd5567bd59ef6f559bcf59ef5679bd59ef56f55).1
private def s7 : State := .scan 2560383 4915200 41 2
private def z7 : Certificate := (decode 4096 0xf78f3de3cf7aaaaaaedf766f1e7bc79e3d55555576fbb31ef1e7bc7bd555557afbb3de3cf78f7aaaaaaf5f767bc79ef1e7aaaaaabd7dd9ef1e7bc79ef5555555ebeecf78f3de3cf3d5555555ebeecf3c7bc79ef7aaaaaac5f7678f78f3de7aaaaaab17dd9e3de3cf7bd5555562fbb1ef66663d5555).1
private def s8 : State := .power 82593 153600 31 3 2
private def z8 : Certificate := (decode 4096 0x3d98f3de7bc79e3c3deaaaaaaab03f766f78f3de3cf7aaaaaaedf76f78f3de3cf5555559beec1ef1e7bc7aaaaaad5f76f1ef1e7bcf555555cbeec78f55555558f3de7bc79e3c3deaaaaaaab03f76678f3de3cf7aaaaaaedf76f1e7bc79e7aaaaaabb7ddbde3cf78f3d5555566fbb07bc79ef1eaaaaab57dd8f78f3de3deaaaaaad5f76f1ef1e7bcf555555cbeec78f7aaaaaaab).1
private def s9 : State := .scan 2395197 4608000 31 2
private def z9 : Certificate := (decode 4096 0x1ef1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fddbc78f783de7bc0f03cf79e3de0f1e3c7bc79ef0f5555555555555555555555555555555a4feecc1ef1e3cf1e3de0f79ef03c0f3de78f783c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaae87f763de1e7bcf79e03cf1ef5555555555557a7eeccccf7bc79e3c3cf79ef555555555687eecdef1e78f0f3de7bcf5555555555687eecde79ef1e78f0f7aaaaaaaabf7dd9e7bc79e3c3cf555555555fbeecc79ef1e78f7aaaaaaaddf767bde3cf78f7aaaaab37dd9bde3cf78f3deaaaaaacdf7663c7bc7bd55566663cdef55555555).1
private def s10 : State := .scan 69460713 133785600 41 2
private def z10 : Certificate := (decode 4096 0x1e79e3c3cf79ef3c1eaaaaaaaaaaae8fdd99e78f0f3de7bcf03d55555555555747eeccf78f3c7879ef3deaaaaaaaaad0fddbde3cf1e1e7bcf7aaaaaaaaab43f76f78f3c7879ef3def5555555555a1fbb3de3cf1e1e7bcf555555555707eec1e7bc79ef555556efbb1e7bc79ef555556efbb1e7bc79e7aaaaaaddf76f1e7bc79e3d55555576fbb03de3cf7bd5555599987b7b7bd6f3d5bdedecf5bd55555).1
private def s11 : State := .power 82593 153600 29 3 2
private def z11 : Certificate := (decode 4096 0x7bc3c0f3deaaaaaba5fdd9e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f55555555555555555555555555555555594feec79e79e3c3cf79ef3c1eaaaaaaaaaaae8fdd9bdef1e78f0f3de7bd555555555a1fbb3de3cf1e1e7bdeaaaaaaaab83f760f3de3cf7aaaaab77ddbc79ef1e79eaaaaaaedf763c3dbdeb7bdbd55555555bc781eaaab65fdd99e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd8f3cf3c7879ef3de783d55555555555d1fbb37bde3cf1e1e7bcf7aaaaaaaaab43f7667bc79e3c3cf7bd55555555707eecf1e7bc79e7aaaaaaddf7663c7bdeb3799eb7aaaaaaaab).1
private def s12 : State := .scan 82593 153600 29 3
private def z12 : Certificate := (decode 4096 0x5fde1ef55d2feec3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba5fdd8781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555555555555574bfbb1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f763de7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaaafcfdd999a7f5558feefc79e3c3cf79ef3c1eaaaaaaaaaaf8fdd9999e79ef1e78f0f7aaaaaaaabf7dd99e7bc79e3c3cf555555555fbeeccf1e7bc79ef555555dbeede3cf78f3deaaaaabb7dd9bde3cf78f3deaaaaaacdf7678f78f3de3deaaaaaad5f76607bd566663cdeaaaaaaac78f3c7879ef3def55555555591fbb3331faab1f55).1
private def s13 : State := .power 1899639 3539200 31 1 2
private def z13 : Certificate := (decode 4096 0x1e3cf7bcf78f3c787bd5555555607eecf1e7aaaaaab1e78f3c7879ef3def55555555591fbb37bcf78f3c7879eaaaaaaaac0fdd8f1e7bc79ef555555dbeecc0f78f3def55555661ecdeaaaaaaacc78f0f3de7bcf01e78f7aaaaaaaaaaaaab93f7666679ef1e78f0f3de7bd555555555707eeccf78f3c7879ef3def5555555555707eecc79ef1e7bd55557efbb3cf78f3cf555557efbb31e7bc79e3d555555bbeecf3de3cf78f3d555555ebeecc0f78f7aaaacc7bc79eaaaacc79bdeaaaaaaab).1
private def s14 : State := .scan 1899639 3539200 29 3
private def z14 : Certificate := (decode 4096 0x7bc7bd5aefeec79ef79e3c3cf79ef3c1eaaaaaaaaaab63f7678f1e1e7bd556f5555555566f078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac77f763cf7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd9bcf1e1e7bcf79e03deaaaaaaaaaaabe3f766f3c7879ef3de781eaaaaaaaaaaad8fdd9ef78f3c7879ef3deaaaaaaaaad0fdd98f7bc79ef1e7aaaaaacdf7663de3cf79eaaaacc3cf7aaacc79ef7aaab7aaaaaaaab37c79ef1e3deaabe7ddbd566660f1ef555bd663c7bd556678f1eaaab3c7ab37aacde7bd599ef66f56f5555).1
private def s15 : State := .power 43691697 81408000 31 1 2
private def z15 : Certificate := (decode 4096 0xf3def55563cf7bcf78f3c787bd5555555607eecf7bc79ef1ef5555566fbb1e1edeaaaaaaac79e3cf1e1e7bcf7bd55555555647eecdef3de3cf1e1e7aaaaaaaab03f767bc79ef1e7bd5555576fbb31e1ecdeaaaaaaac79e7bc79e3c3cf79ef7aaaaaaaaaab83f766f3cf78f3c787bd55555555fbeecf3de3cf1e1e7aaaaaaaaafdf763cf78f3cf555555bbeec3de3cf78f7aaaaaaf5f767bc79ef1e7aaaaaabd7dd8f78f3de3cf5555555abeec78f7aaaaaaab).1
private def s16 : State := .power 43691697 81408000 29 2 2
private def z16 : Certificate := (decode 4096 0xf1e7bcf1eaaaaab7bc78f1ef1ef55555559efeec79ef79e3c3cf79ef3c1eaaaaaaaaaab63f7678f1e1e7bd556f555555556f3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555557bbfbb1e7879ef3de780f3c7bc1ef55555555555555599fbb37bc7879ef3de780f7aaaaaaaaaaab13f76f3c7879ef3de781eaaaaaaaaaaad8fdd9ef78f3c7879ef3deaaaaaaaaad0fdd9ef1e78f0f3def555555555c1fbb1e1e3cf7bd5556f1e7bcf555561e7bd5563cf7bd5559eaaaaaaaab).1
private def s17 : State := .scan 43691697 81408000 29 3
private def z17 : Certificate := (decode 4096 0x1fbde0f3d555f6feecde7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe7f763cf78f0f3de7bcf01ef55555555555627eecde3cf1e1e7bcf7bd55555555647eecde3cf1e1e7bcf79eaaaaaaaaabc3f7679e7bc79e3c3cf555555555fbeecc78f78f3d5566f33d6f555555556f8f33de78f7aaacf1e7aaab0f5bdbd5663d67bd59ef6f56f5555).1
private def s18 : State := .scan 1004909031 1872390400 31 3
private def z18 : Certificate := (decode 4096 0x79ef3c7aaaaab1e7bde7bc79e3c3deaaaaaaab03f767bde3cf78f7aaaaab37dd8f1ef6f555555563cf3de3cf1e1e7bcf7aaaaaaaaaae0fdd9bcf3de3cf1e1ef555555557efbb1e7bc79e7aaaaaaddf7679ef1e7bc7bd555557afbb1ef1e7bc79eaaaaaab57dd81ef1ef555598f55555558f3de78f7aaacf566f3d67bd5bd555).1
private def s19 : State := .power 1004909031 1872390400 29 1 2
private def z19 : Certificate := (decode 4096 0xf1e7bcf1e7aaaaaaade78f1e3de3cf783c1eaaaaaaaaaaaaaf77f763cf7bcf1e1e7bcf79e0f55555555555b1fbb3cf78f3c7879ef55555555707eec78f78f3def5555879ef555bd55555555bde0f1e3c7bc79ef1eaaaaaaaaaaabedfddbcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe7f763cf78f0f3de7bcf01ef55555555555627eecde3cf1e1e7bcf7bd55555555647eede3cf1e1e7bcf79eaaaaaaaaabc3f7679e7bc79e3c3deaaaaaaaafdf763cf78f3cf555555bbeec7878f7aab78f3d556f7b7aaaaaaaab).1
private def s20 : State := .power 68229 121920 29 2 3
private def z20 : Certificate := (decode 4096 0x3c3cf3dbd5558f3cde78f7aaacf3d6f555563deaac3cf3dbd55598f3de3c7bd555b3eecde78f3d5559e7acdeaaaac7bd55879ef7aaab1e7bde3deab67dd9e7adeaaaac79e78f78f7aaaab17dd9bde3cf556cfbb07bd566f555563cf78f1ef7aaaad9f766f3c7bd55678f3d5559e3c7aaaac3d63d58f7aadeaaaac79eaab).1
private def s21 : State := .scan 68229 121920 29 4
private def z21 : Certificate := (decode 4096 0x7de3cf79e3deaab7aaab1e7bc78f7aaab67dd9bcf1e7aaab0f59bd555598f3c7bc79ef5555562fbb3333cf1ef5574fbb33c78f55574fbb31e7aacf1eaaccf1e7aaab3deccf555558f3d66667bd555bc7ab1eac7bd563cccf556f5).1
private def s22 : State := .power 1569267 2926080 31 1 2
private def z22 : Certificate := (decode 4096 0xf1e7bdef1e78f0f3de7bd555555555a1fbb3c79eaaaaaac79ef3c7879ef3de783d55555555556c7eecdef78f3c7879ef3def5555555555a1fbb3c79ef1e7bd55555bbeecc7878f7aab37aaaaaaab31e1e7bcf79e03cf1ef07bd55555555555555667eeccccf78f3c7879ef3def555555555787eecde3cf1e1e7bcf79eaaaaaaaaabc3f766f3de3cf1e1e7bd55555555c1fbb3de3cf1e1e7bd55555555c1fbb33cf78f3c7879ef5555555557efbb3def1e7bc79eaaaaab37dd981ef1e7bd555566661ecdef59bdeaaaaaaab).1
private def s23 : State := .scan 1569267 2926080 29 3
private def z23 : Certificate := (decode 4096 0x7bc79ef78f0f3de7bcf01e79eaaaaaaaaaaaab13f7678f1e1e7bdeaaac3dbd55555555566f3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe8ff763cf79ef3de780f3c7bc1ef1e3d5555555555555555f9fbb379e1e7bcf79e03cf1ef5555555555555a9fbb378f0f3de7bcf01e78f5555555555555627eecf1e78f0f3de7bdeaaaaaaaab23f7663c7bc79ef1e7aaaaaacc3cf78f5555663cf79eaaab1eaaaaaaaaacdf1e7bcf1ef1e7bd555558beecf5566660f1ef555bd6678f7aad9f76678f1eaaab3c7ab37aacde7bd599ef66f56f5555).1
private def s24 : State := .power 68229 121920 23 3 3
private def z24 : Certificate := (decode 4096 0x78f78f3de78f0f1ef5561ef55bd55555555bc79ef7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd9e3c7bc79ef1ef555558f3deadeaaaaaaaaab0f3de78f3d5555558f3de3cf1e1e7bcf7bd55555555647eecf3cf78f3c787bd55555555fbeec78f78f3deaaadef555555558f03deaf9f760f7aadeab3787acf5bd5bd555558f78f3de7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf7678f1ef1e7bc7bd555563cf7bd555555555559879ef3c7aaaaab31e78f0f3de7bcf01e78f7aaaaaaaaaaaaab93f766f1e78f0f3de7bcf555555555647eecf79ef1e78f0f3deaaaaaaaab03f7663c3c79ef55566f3d555555558f3de3c7bd557cfbb7acde79eb37ab7aaaaab).1
private def s25 : State := .power 1296351 2316800 29 2 3
private def z25 : Certificate := (decode 4096 0x79e3c7bd5561eb7aaaab3d5879e78f7aad9f76f55563c3df3eecc79eab3c7bd55679eb7aaaab1ef5561e79e3deab67dd87adeaaaac78f8beeccf6f1ef55b3eecf3d6f555563cf1e3deaabe7dd9bcf1ef5559e3cf555679eb1eadeaaaac79eaab).1
private def s26 : State := .scan 1296351 2316800 29 4
private def z26 : Certificate := (decode 4096 0xf879e3c7bd5561eb7aaaab1e3d99ecf1ef5559e7adeaaaac79ef1e3deaaad9f766f3c79eaaacf3d66f555563cccf3c79eaaba7dd9bcf1ef5559e3cf555678f7aaacf7b7aaaab1e667aaade3d58f7aac799bd56f5).1
private def s27 : State := .power 29816073 55603200 31 1 2
private def z27 : Certificate := (decode 4096 0x79ef3c7aaaaab1e7bdef1e78f0f3de7bd555555555a1fbb3c79ef1e7bd55555bbeec78f7b7aaaaaaab1e79e3c3cf79ef3c07bd555555555557c7eecdef78f3c7879ef3def5555555555a1fbb3cf3de3cf7aaaaafdf7663c3c7bd559bd55555558f3c79e3c3cf79ef3d55555555591fbb379ef1e78f0f3deaaaaaaaae0fdd9ef1e78f0f3def555555555c1fbb79ef1e78f0f3d5555555581fbb3de3cf78f3deaaaaabb7ddbc79ef1e79eaaaaaaedf76f78f3de3cf7aaaaaab37dd8f0f6f7ade7ab7aaaaaaab).1
private def s28 : State := .power 29816073 55603200 29 2 2
private def z28 : Certificate := (decode 4096 0x78f3de78f3d5555556f7fe3fdd8f3de3c3cf79ef3c079e7aaaaaaaaaaaab93f7678f1ef1e7bc7aaaab0f6f5555555555bde03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf55555555555555555555555555555555555555555555555555555555555555555555771feec79e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf766f7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd8f0f3de7bcf01e78f5555555555555c9fbb3c79e3c3cf79ef7aaaaaaaaac8fddbc79e3c3cf79ef3d555555555787eec7878f3de3deaaaaade3cf78f3d5555561e7bc7aaaab1e7bcf55559eaaaaaaaab).1
private def s29 : State := .scan 29816073 55603200 29 3
private def z29 : Certificate := (decode 4096 0x7ef378f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd55555555555555555555555555555555555555555555555555e6feec79ef0f3de7bcf01e78f78f55555555555555e9fbb379e3c3cf79ef3c07bd555555555557c7eeccf3c7879ef3de783d55555555555d1fbb3cf78f3c7879ef7aaaaaaaaae0fdd98f1ef1e7bcf5555661e7bd55663cf7aaac7aaaaaaaaab7c1ef7aaccccf7bc7bd56cfbb3c79eaaacf3d63d5bd566f3d67bd59ef6f56f5555).1
private def s30 : State := .scan 15772702617 29469696000 29 3
private def z30 : Certificate := (decode 4096 0x7bc79ef3c781e7bc7aaaaddf761e7bdeaaac79eaaaaaaaaaade3cf7bc3cf79ef3c079e3de3d55555555555557a7eecf1e3de3cf78f7aaaaac79ef56f5555555555879e7f8fdd9e3c7bdeaaaaaaab1e7bc79e3c3cf79ef3c3d5555555555591fbb3de7bc79e3c3deaaaaaaab03f763c7bc79ef5556f7aaaaaaaac781e3deaabe7dd83deab7aacde1eb3d6f56f5555).1
private def s31 : State := .power 1296351 2316800 23 2 3
private def z31 : Certificate := (decode 4096 0x1e3de3cf07bd5667eec3cf7aae8fdd8f0f1e7bc7bd55555879ef1ef5555583deadeaaaaaaaaab78f3c3cf7aab23f763cf78f3deaaaac0fdd8f0f1e7bd555bdeaaaaaaab1e783d6f56f5555563eac7bc79ef3de7bcf01e78f783de3c79ef55555555555555555617eecf1e3de3cf78f7aaaaac79ef7aaaaaaaaaaab30f3de78f3d55555598f3c7879ef3de780f3c7bd5555555555555c9fbb378f3c7879ef3de7aaaaaaaaab23f767bcf78f3c7879ef55555555581fbb31ef78f3de3deaaaaacdf7661e3cf7aaab379eaaaaaaaac79ef1e3deaabe7dd9eacde79eb37ab7aaaaab).1
private def s32 : State := .power 24630669 44019520 29 1 3
private def z32 : Certificate := (decode 4096 0xf3c78f7aaac3d6f555567ab0f3cf1ef55b3eec3d6f555563c1e3deaabe7dd98f1ef5559e3deaab0f59eb7aaaab1ef5561e78f1ef55587adeaaaac78f1e3deaaad9f766f3c7bd5561eb37aaaab1e79e3deaae9f7663cf559e3deaab3c7aab3deaaaac79eaab).1
private def s33 : State := .scan 566505387 1056468480 31 3
private def z33 : Certificate := (decode 4096 0x3cf3de3d5687eec1e7bdeaab77dd8f0f6f555555563cf7bde3cf1e1e7bcf7aaaaaaaaab43f7678f3d5555558f3c79e3c3cf79ef7aaaaaaaaac8fdd9bcf78f3c7879ef55555555707eede7bc79e3c3cf55555555607eecf78f3de3cf7aaaaaaedf76f78f3de3cf5555559beec78f7b7bd6f555555563cf3cf5b3eecf1ef5559e7adeab31eb3d67bd5bd555).1
private def s34 : State := .power 566505387 1056468480 29 1 2
private def z34 : Certificate := (decode 4096 0xf78f3de78f1e1e7bdeaaac3dbd5555555556f01e3c1ef3c7878f55555555555556f1feec79ef1e1e7bcf79e03cf3d555555555555c9fbb3de3cf1e1e7bcf7bd555555555e1fbb1e3de3cf78f7aaaaab78f3def5556f555555556f78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd55555555555555555555555555555555555555555555555555e6feec79ef0f3de7bcf01e78f78f55555555555555e9fbb379e78f0f3de7bcf07aaaaaaaaaaaba3f7679ef1e78f0f3deaaaaaaaae0fdd98f1ef1e7bdeaaab378f3d559eaaaaaaaab).1
private def s35 : State := .scan 24630669 44019520 23 4
private def z35 : Certificate := (decode 4096 0x3c7bc79e0f3de7bd555599fbb3c78f0f3de3deaaaab07bd5bd5555555556f1e7879e3c3cf7aaaaaaac8fdd8f3de3cf1e1ef5555555581fbb1e1e3cf7aaab7bd555555563cf07adeadeaaaaac7bc79ef3c78f0f3de3deaaaab1e7bdeaaaaaaaaaaacde3cf378f3c7879ef3def55555555591fbb1e7bd581fbb30f7b37dd98f7bd555555563c0f1ef555f3eedeb3787acdeadeaaaaacbf3f558fbc7ab1ef55bd55).1
private def s36 : State := .power 189 320 19 1 4
private def z36 : Certificate := (decode 4096 0x1ef5678f78f3c79e3c3cf79ef3c3d5555555555747eecf1e3c3deab7aaaaaaaab78f3cf3de3cf1e1ef5555555581fbb1ef1e7bc7bd555559beec787b7aaaaaaab1e78f5bd555558f78f3c79eab3d5556f5bd556f6eff59bfcaff5617faab67f989feac8ff55678f0f3c3cf78f7aaaab77dd83de3cf78f555555abeec79eaaaaaac79e7b7aaaaab303ff7f558bfab27f560feacbf3f1e667aaadf1e66679555bdec79bd563ccdeab7aaab).1
private def s37 : State := .power 54621 98240 31 1 3
private def z37 : Certificate := (decode 4096 0xf1e7bcf3d567aab7aac79ef7b7acdef55563cf79e3deaab7aaccf3c79eaaba7dd9bcf1ef555bd567bcf59eacdef6f55563cf79e7aacf55679e3deaae9f766f3cf559e3d559ef55599ef3c7bd5559bcf1e3d555598f3d56678f7aaacf1e7aaab3dedeaab1ef599ecf59eb7acdeaab).1
private def s38 : State := .power 1584009 2947200 31 1 2
private def z38 : Certificate := (decode 4096 0x78f79e3c3cf79ef3c1eaaaaaaaaaab63f767bde3cf78f3deaaaaabb7ddbd5558f3cf78f3c7879ef55555555707eecdef1e7bc79e7aaaaaabb7dd9e7bc79ef1ef555555ebeecc78f555555598f3cf1e1e7bcf79e1eaaaaaaaaaaba3f7679e3c3cf79ef3c3d5555555555747eecde3cf1e1e7bcf79ef5555555555787eecf1e7bc79ef555556efbb31e7bc79e7aaaaaaddf766f7bc79ef1ef5555566fbb7bc79ef1e7aaaaaacdf7667bc79ef1e7bd5555557afbb3de3de3cf79eaaaaab97dd981ef559998f37aaaaaaab).1
private def s39 : State := .power 45936261 85567040 31 1 2
private def z39 : Certificate := (decode 4096 0x3cf7bd5558f3de79ef1e78f0f7aaaaaaaabf7dd9ef78f3de3deaaaaacdf763c3dbd55555558f3c3cf79ef3c079e3deaaaaaaaaaaaab53f767bc79e3c3cf79ef7aaaaaaaaabc3f766f3cf78f3c7879eaaaaaaaabf7dd9ef78f3de3deaaaaacdf7663c3d9bd55555558f1e1e7bcf79e03cf3d555555555555c9fbb379e3c3cf79ef3c0f555555555556c7eecf3de3cf1e1e7bdeaaaaaaaab83f766f1e7bc79ef555556efbb1e7bc79e7aaaaaaddf76f1e7bc79e7aaaaaabb7dd9e7bc79ef1e7aaaaaabd7dd8f78f3de3cf5555555abeec78f78f3d555598f7aaaaaaab).1
private def s40 : State := .power 54621 98240 29 3 3
private def z40 : Certificate := (decode 4096 0x787bd563de78f0f3de7bcf07aaaaaaaaaaad8fdd9ef78f3de3cf7aaaaaaedf7678f78f3de3d555556afbb1e7aaaaaab1e7bde3c7bd555b3eecf1ef55bd55679bdedeaaab1eb31ef3c7879ef3de781eaaaaaaaaaaad8fdd9e7bc79e3c3cf7aaaaaaaab83f766f78f3de3cf3d555555dbeecf3de3cf78f7aaaaaaf5f7663c7aaaaaaac3d99e78f78f7aaaab17dd9bde3c7bdeaaab67dd9eaacf79e3deaab7acde7adeaaab).1
private def s41 : State := .power 54621 98240 29 1 3
private def z41 : Certificate := (decode 4096 0xbf3f1e7bc78f7aaaf9f7678f7aadeaab33cf1ef1e7aaaaac5f766f1e3def5557cfbb78f1ef3d5555b3eecf1e3d5567aaab3de78f7aaacf1eaacf7aacc7acf7ab3deadeaaab7c79ef78f7aad9f76f559e78f78f7aaaab17dd9bde3cf556cfbb3d5599e3c7bd557cfbb31e3de7aaaaf9f7663c7bd5566678f1ef555561eb3333d55583cf55bd663cf5599e3deaab3cdeab379eb33cdeadeaaab).1
private def s42 : State := .power 1256283 2357760 37 1 2
private def z42 : Certificate := (decode 4096 0xf3de79e3c3cf79ef3c3d5555555555747eecf1e3c3deab7aaaaaab3cf0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd9bcf3c7879ef3de787aaaaaaaaaaae8fdd9e3c3c79ef7aaaacde3cf556f555555667bc7879ef3de780f7aaaaaaaaaaab13f766f1e1e7bcf79e03cf55555555555589fbb378f3c7879ef3def55555555591fbb3378f3c7879ef3de7bd5555555555e1fbb0f3de3cf1e1ef555555557efbb33307bc79ef1ef555555ebeecccc3c7bd559bc79eaab37bd99eb7aaaaaab).1
private def s43 : State := .scan 38944773 75448320 41 2
private def z43 : Certificate := (decode 4096 0x1e0f78f1e79eaaaaaaae87f7660f78f1e78f1ef07bcf781e079ef3c7bc1eaaaaaaaaaaaaaaaaaaaaaaaaaaae87f766f0f3c7bc1ef1e3deaaaaaaaaaabdbf761e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf766f01e78f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaaaaaafafdd9ef3de7bcf01e78f783de3c7bd55555555555555557e7eecc3cf1e1e7bcf7bd55555556c7eecccc1ef1e7bd555707eeccf78f3c7879ef7aaaaaaaaae0fdd98f3de3cf7aaaaafdf766660f78f5559999ef1e7aaacde3deab31e7aab1ef5555555555).1
private def s44 : State := .power 1256283 2357760 31 1 2
private def z44 : Certificate := (decode 4096 0xf1e0f7aab1dfdd9ef3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eecf1e3de3cf0f7aac7bd5555555555558f3de78f1ef07bcf781ef555555555555613fbb379e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf767bde780f3c7bc1ef1e3cf3d555555555555555657eecc7878f3c7879ef3def555555555787eecde3c78f3deaaacde3cf5563dedeaaaaaaaaaaaacc79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf5fdd9bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3cf55555555555555555555555555555555555555555fcfeecfaab).1
private def s45 : State := .scan 1056534003 2053608960 41 2
private def z45 : Certificate := (decode 4096 0xf1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555555555601feecdef66f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd9e1ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaaad87f7663c79e1e7bcf79e03cf1ef5555555555555a9fbb33c7879ef3de783d555555555627eeccf1e1e7bcf79e03cf5555555555557c7eec79ef1e78f0f3de7bd5555555559879e3c3deaaaaaacc79e3c3cf7bd555555560f7ab33cf559ef66f55555555555).1
private def s46 : State := .scan 1256283 2357760 29 3
private def z46 : Certificate := (decode 4096 0x1e79ef783de7bc0f03cf79e3de0f3d555555555555555555ccfeecf1e3cf1e1e7bcf79e03deaaaaaaaaaaac4fdd8f3c3cf1e1e7bd555555583deadeaaaaaaaaaaac1f7667878f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783def55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a83feed7eac1f7667e3e7bc79ef1e7bd55555bbeecf1e7aaaacde79ef1e78f0f7aaaaaaaabf7dd98f3de3cf3d555556efbb3cf78f3de3cf5555557afbb31e3deaaaab31e3d5583de3cf78f555555abeecc78f555598f1ef1e7bdeaaaaae5f766f1ef1e7bcf555555cbeecc0f7aacccc7aaaacf33d66f55555).1
private def s47 : State := .scan 28894509 54326720 37 3
private def z47 : Certificate := (decode 4096 0x1e7bde1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f7678f1e1e7bc7aaaab7aaaaaab33de7bcf79e03cf1ef07bc78f55555555555555557e7eecdef1e1e7bcf79e03cf1eaaaaaaaaaaaaac4fdd9e3c79ef1e79eaaaaab77dd98f78f3de3cf5555559879ef1eaaaacc79ef1eaaaac7aaaaaaab3def78f3c7879ef3def5555555555a1fbb3cf3de3cf7aaaaafdf76607bc79ef1ef55555559878f7aab37bdbd555559bcf1e7aaab33def1e7bc79eaaaaab37dd98f1ef1e7aaaab31ef55556781ef5598f55598f5555).1
private def s48 : State := .scan 895729779 1738455040 37 2
private def z48 : Certificate := (decode 4096 0x1e079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf23fdd9e3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555559cfeecde78f3c78f783de7bc0f5555555555555598feecc3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd9e079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecc7879ef3de780f3c7bc1ef55555555555555599fbb31e79e3c3cf79ef3c1eaaaaaaaaaaae8fdd9bc79ef1e79eaaab30f3deaab31e79eaaac79e6f555555555555).1
private def s49 : State := .scan 28894509 54326720 29 3
private def z49 : Certificate := (decode 4096 0x1e7bcf1e7aaaaae1f766f3de7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555555641feecf7bcf781e079ef5555555556f3fbb31ef1ef07bc78f3c78f783de7bc0f5555555555555555555580feecc1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd9bcf3de7bcf01e78f783def555555555555556e7eec7878f0f3de7bcf07aaaaaaaaaabe3f766f3cf1e1e7bcf79e0f55555555555747eec783c3cf7aaaaacc07bd559bd5555555555555c3eecc79ef5583eecf3def1e3de0f79ef03c0f3de78f783cf5555555555555555555555a4feecf1e3de3cf0f3c787bd5555559eaaaaaaaaaac1f7661fab1f55).1
private def s50 : State := .scan 664573707 1249612800 31 3
private def z50 : Certificate := (decode 4096 0x1e7bcf1e7aaaaab07dd98f3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe8ff7679ef3de0781e7bcf1ef078f1ef5555555555555555555dcfeecde3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555557c3fbb3c1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb31e1e78f0f3de7bcf07aaaaaaaaaaad8fdd9bc78f1e7bd5559bc79e7aaab1e7acf7aaaaaaaaaaaaab07bcf55667bcf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd9bde3c3cf79ef3c079e3d555555555555589fbb3c7878f3de3deaaaaacde3cf79eaaab3d55555567bdef1e78f0f3de7bd555555555a1fbb3c78f7bd555559bcf7bc79ef1ef5555566fbb31e1ecdeaaaacf5555).1
private def s51 : State := .scan 15285195261 28741192640 31 3
private def z51 : Certificate := (decode 4096 0x3cf79e3c7bdeaaaaaab07dd8f3cf79e03c783def555555555557d1feecf78f78f1e78f1ef07bcf781e079ef3c7bc1ef555555555555555555555555555f0feecf780f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555f5fbb1e3cf3c7879ef3de787aaaaaaaaaaae8fddbc79e1e7bd5561edeaaaaaaaaaaaac79ef78f0f3de7bcf01e79eaaaaaaaaaaaab13f767bc79e3c3cf79ef555555555e1fbb1e3de3cf78f55555bc79ef7aaab7aaaaaab1e78f3d555663c7aab3cf78f3de3deaaaaabd7dd8f3d5559e3d5bd5555).1
private def s52 : State := .power 1037799 1964800 47 1 2
private def z52 : Certificate := (decode 4096 0x7878f3de3cf7aaaaaab0f3de3deaaaab1e7aaaaaacc7bde3cf1e1e7bcf7aaaaaaaaab43f7661e3cf78f3deaaaaaade3cf78f3deaaaaaade3cf78f3cf5555555bc79ef66f7b7b7aaaaaaac1ef1e78f0f3deaaaaaaaae0fdd999878f3de3deaaaaacde3cf78f3cf55555559879ef1ef555558f3de3deaaaab31e7bc79ef55555587b3333def59bdeaaaaaab).1
private def s53 : State := .scan 44625357 86451200 47 2
private def z53 : Certificate := (decode 4096 0x79ef3de780f3cf5555555557e7eecde7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaaafcfdd8f3de7bcf01e78f783de7aaaaaaaaaaaaaaabb3f761e78f0f3de7bd5555555b1fbb379e3c3cf79ef3c0f555555555556c7eecc1ef1e7bd555707eecf78f3c7879ef55555555707eecf78f3c7879ef7aaaaaaaaae0fddbcf78f3c7879ef55555555581fbb1e7bc7bd5557efbb3cf78f3c787bd55555555fbeecf3de3cf1e1e7aaaaaaaaafdf7679ef1e78f555555fbeec1ef566667bc79eaab378f7aac79eaac79eaac7bd55555555).1
private def s54 : State := .power 1037799 1964800 43 2 2
private def z54 : Certificate := (decode 4096 0x3cf79ef3c079e3de0f7aaaaaaaaaaaaabf3f763c1ef1e78f0f3de7bd555555555707eecf3de3cf1e1ef5555555581fbb1e787bd567aaaaaaaab1e7bcf01e78f7aaaaaaaaad2fddbcf79ef3c079e3de0f78f1ef55555555555555555f9fbb078f0f3de7bcf01ef555555555555f1fbb30f78f3c7879ef3deaaaaaaaaad0fdd9ef1e78f0f3de7bd555555555707eec7bc79e3c3cf7aaaaaaaab83f76f3de3cf1e1ef5555555581fbb1e3c7bd55987bd563cf5563d5555555567bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaad2fdd98f1ef78f3c7879ef3deaaaaaaaaad0fdd98f78f3c787bd5555555c1fbb379ef1e78f0f3d5555555581fbb1e7bc7bd55987ab31e7aab1eaaaaaaaab).1
private def s55 : State := .scan 1744540119 3385350400 43 2
private def z55 : Certificate := (decode 4096 0xf78f1eaab51fddbc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f76f07bc78f3c78f783de7bc0f03cf79e3de7aaaaaaaaaaaaaaaaaaaaaaaaaab21fdd9e03cf1ef07bc78f3c78f783de7bd55555555555555555555637eecf01e78f783de3c79e3c7bcf5555555555555555556d7eec7879ef3de780f3c7bc1ef55555555555555599fbb3079e3c3cf79ef55555555d1fbb3cf1e1e7bcf79e1eaaaaaaaaaaba3f763cf1e1e7bcf79e0f55555555555591fbb3c79e3c3cf7aaaaaaabc3f76f1e78f0f3de7bdeaaaaaaaaaf0fddbc79e3c3cf79ef3d555555555787eec79ef1e7bd5559bc79ef5558f3cf55563cf5bd555555555).1
private def s56 : State := .scan 1037799 1964800 41 3
private def z56 : Certificate := (decode 4096 0x1ef783de3c79ef5555555643fbb0f01e78f783de3c7aaaaaaaaaaaaadafdd8f03cf1e1e7bcf79e1eaaaaaaaaaaac8fdd9e3cf1e1e7bcf7bd555555555e1fbb1e7879ef55587b7aaaaaaaaaacc7f677e3f59f01e3cf7bd55561e7bd556f55663de3cf7bd555661e7bd55663cf7bd5559eaab30f7adef6f5bdededeb7bd9bdbd6f55555).1
private def s57 : State := .scan 32171769 62873600 73 2
private def z57 : Certificate := (decode 4096 0x7bde780f3c7bc1ef1e3cf3d555555555555555657eedef3c079e3de0f78f1e78f5555555555555555657eecf79e03cf1ef07bc78f3c7bd55555555555555555e5fbb1ef3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f76679ef3de780f3c7bc1ef1eaaaaaaaaaaaaaaadcfdd9e3c3cf79ef3c079e3d555555555556607bcf79e0f55555567bcf79e07aaaaaaacf79ef3c07aaaaaaab3de7bcf07aaaaab31ef3c3d55559ef3c1eaaaab3de7bd5567bcf5667b33d6795555555555).1
private def s58 : State := .scan 32171769 62873600 47 2
private def z58 : Certificate := (decode 4096 0x3c0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c787bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d63feede7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad3bfdd8f1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5dfdd98f78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555a4feede3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555693fbb1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f76f1e3cf1e3de0f79ef03c0f3de78f783c78f3d5555555555555555555555555555e8feecc79ef01e78f783de3c79e3c7bcf555555555555555555f5fbb37d555555).1
private def s59 : State := .power 1037799 1964800 31 3 2
private def z59 : Certificate := (decode 4096 0x1e78f1ef79ef03c0f55555555bcfeede3cf03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf760f79e03cf1ef07bc78f3cf5555555555555555797eecf1e07bcf79e03cf3d5555555559e3de780f7aaaaaab3c783d555bd5555555555555555d3eecf1e3def3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555556f3fbb78f1e78f783deaaaaab7bf7660f3c7bc1ef55555557b7eec1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb1e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf76781e7bcf79e0f5555555767eecc0f79ef3c3d5555567bcf79e03cf3d5555555558f3def55663deacf79e03deaaaaaac7b379e0f5556f555555555555555574fbb).1
private def s60 : State := .power 1037799 1964800 31 1 2
private def z60 : Certificate := (decode 4096 0x1f9e3c7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f766f1e7bcf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf766f079e3de0f78f1e78f1ef07bcf79eaaaaaaaaaaaaaaaaaaaab5bf763cf79e03cf1ef07bc78f3c7aaaaaaaaaaaaaaaaaf2fdd9e3c79ef3de780f3c7bc1ef55555555555555767eecc3c79ef3c079e7aaaaaaaab379ef3c079eaaaaaab3de781eaaab03d566f5555555555555555574fbb3de780f1e07800783c78783de0003cf1ef03cf01e3c0001e07878f07bcf003c1e1e01ef0780f3de078f00f1e1e7879e3c3c78f03c79e3c787803cf003cf03de0f1ef0781ef3c00f1e0003c79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac301fff767d64fbb).1
private def s61 : State := .scan 30096171 58944000 73 2
private def z61 : Certificate := (decode 4096 0x783de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555d0feecdef07bc78f3c78f783de7bc0f03cf79e3def55555555555555555555555555783fbb1e3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb3079e3de0f78f1e78f1ef07bcf787aaaaaaaaaaaaaaaaaaaaaad6fdd9e3cf79e03cf1ef07bc78f3c7aaaaaaaaaaaaaaaaaf2fdd9879ef3de780f3c7bc1ef7aaaaaaaaaaaaacc7bcf01e78f78f5555555555667bcf01e78f783d555555555559e3c079e3deaaaaaaaccf01e78f7aaaaaaab3c079e3d555556603d5555555555555).1
private def s62 : State := .scan 872788959 1711340800 79 2
private def z62 : Certificate := (decode 4096 0xf783de3c79e3c7bc1ef3de0781e7bcf1ef3d5555555555555555555555555590feecf1e0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaab5bf7661ef79e03cf1ef07bc78f3cf555555555555555595fbb3de780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaaabcbf763cf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab31ef3c079e3de0f78f1e7bd55555555555555559ef3c079e3de0f78f1e7aaaaaaaaaaaaaaaac79e03cf1ef07bc78f555555555555559bcf01e78f783de7aaaaaaaaaaab0079e3de0f7aaaaaaaaab30079eab3c7aab0f5bdbd5555555555555).1
private def s63 : State := .scan 872788959 1711340800 59 2
private def z63 : Certificate := (decode 4096 0xf1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef555555555555555555555555555555555555555555555555555555555555555555555557d9feec783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f55555555555555555555555555555555555555555555555555555555555555555555555555749feede79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f7bd5555555555555555555555555555555555555555555555555555555555555555557d1feede0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d5555555555555555555555555555555555555555555555555555555555555987fbb1e7bde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd9bde3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555693fbb3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bcf55555555555555555555555555555557e3fbb1f55555).1
private def s64 : State := .power 1037799 1964800 29 3 2
private def z64 : Certificate := (decode 4096 0x1e78f78f3cf3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaab09fdd8783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaab21fdd9e3c0f79e03cf1ef07bc78f3cf5555555555555555797eecf1ef3c079e3de0f78f1e7bd55555555555555559e3c079e3de0f7bd555555555567803cf559eaaaaaaaaaaaaaaaaaaab17dd9e3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f5555555555555555555555555555555555555555555555555555555555555555d87fbb1e7bde78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feec7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb3c03cf3d5556b7eecc3c79ef3c1eaaaaacde7bcf01e78f783de3c79ef555555555555555567bcf01e78f783def555555555559e00f3d56f555555555555555555562fbb).1
private def s65 : State := .scan 1037799 1964800 29 3
private def z65 : Certificate := (decode 4096 0x13f9e0feab17dd8f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03fdd9bdef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac37f766079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae57f763cf7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feecefd555557cfbb3f1e7bcf78f3c78f7bd555555d8feec783cf79ef3c079e3de0f7bd55555555555555b9fbb3c3cf79ef3c079e3de3d55555555555557a7eec79ef078f0f3deaaaaab3d555555555559999f555).1
private def s66 : State := .scan 23869377 47155200 127 2
private def z66 : Certificate := (decode 4096 0x79e3deaab8dfdd99ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c3d555555555555555555555555555555555555555555555557ebfbb3c3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd98f783de3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef0781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd83cf5599e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaab31ef07bcf781e079ef3c7bc1eaaaaaaaaaaaaaacf781e079ef3c7bcf5555555555560781e7bdeaaaab03cf5555555555555555555555555).1
private def s67 : State := .scan 23869377 47155200 101 2
private def z67 : Certificate := (decode 4096 0x1e3de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555957fbb37bcf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf3fdd9ef780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb8ff767bc079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555555555711feecc07d555555).1
private def s68 : State := .scan 548995671 1086534400 181 2
private def z68 : Certificate := (decode 4096 0x1e0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feec0f3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacde7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaab03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaac79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaacde0f783c78f1ef1e7bdeaaaaaaaaaaaab31ef078f1e3de3cf7bd5555555555601e3deaaacc7bd5555555555555555555).1
private def s69 : State := .scan 548995671 1086534400 139 2
private def z69 : Certificate := (decode 4096 0x1e1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea3fdd80f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab20ff766f1e0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555555555555555555555555558efeec7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555555555555555555555555571bfbb1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555555555556ebfbb30079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae57f76603c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def55555555555555555555555555555555555574bfbb37d5555555555).1
private def s70 : State := .scan 548995671 1086534400 103 2
private def z70 : Certificate := (decode 4096 0xf1e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557b47feecf79e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf67fdd9e03de78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3cff760f0f1e3cf1e1e78783de0f7bd5555555555555555555619feecc3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555771feecdf555555555).1
private def s71 : State := .scan 12626900433 24992256000 127 2
private def z71 : Certificate := (decode 4096 0x1ef0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c17fbb3c7bc1ef03c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd55555555555555555555555555555555555555555555555555556bbfbb0f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcdfdd9e3c7bc1e3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaab03cf79e3c0f1e3c7bc79ef7aaaaaaaaaaac1e3d55555555555555555555555555555555).1
private def s72 : State := .power 1037799 1964800 23 1 2
private def z72 : Certificate := (decode 4096 0x7bcf79ef3c079e3de0f783daefeec3c7bdeaaf37f7678079ef3c7bd555555aafeec783c0f3deaaaaaba5fdd81e7bc0f03cf7aaaaaaaaab1ef03c0f3deaaaaaaaab3c0781eaaaaab01ecf555555555555555555555555555557e7eede7bcf78f0781ef07bcf783c07bd555555555555555556c2ffbb3c0bf55555557e7eecf3cfd56e7eecf1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4f7fdd9879f55555f1fbb).1
private def s73 : State := .scan 19718181 37429440 43 3
private def z73 : Certificate := (decode 4096 0x79e3c78f1e1e7bcf79e03deaaaaaaaaaaabe3f763cf0f3c787bd55555583deadeaaaaaaaaaccf3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eecc78f78f0f3de7bcf01e79eaaaaaaaaaaaab13f76679e3c3cf79ef3c1eaaaaaaaaaab63f76679e3c3cf79ef3c0f555555555555d1fbb1e7bc79e3c3deaaaaaab30f3c787bd55555598f3cf55560f7ab33cf559ef5555555555678f0f1e78f0f3de7bdeaaaaaaaaaf0fdd9bc78f1e7bd5559bc79eaac7bdbd5555555598f1ef1e7bcf55559eacdef55555).1
private def s74 : State := .scan 611263611 1197742080 53 2
private def z74 : Certificate := (decode 4096 0x1e3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab48ff766f1e78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd9bc7bc78f3c78f783de7bc0f03cf79e3de0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd8f79e3de0f78f1e78f1ef07bcf781e7aaaaaaaaaaaaaaaaaaaaaadefdd9e3de780f3c7bc1ef1e3cf1e3def555555555555555555757eecc3cf79ef3c079e3de0f7bd55555555555566f3de780f3c7bc1ef7aaaaaaaaaaaab3de780f3c7bc3d555555555803cf1ef5555556603d555555555555555555).1
private def s75 : State := .scan 19718181 37429440 31 3
private def z75 : Certificate := (decode 4096 0x1ec5f7678f78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaab29fdd83de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaac47f7678f0f3c7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaacf1e03cf1ef07bc78f55555555555556787aaaaaaaaaaaaaaaaab17dd987ebe7dd87b3333de3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab35fdd9e78f1ef07bcf78f5555555555c4feecc7879ef3de780f3c7bc1ef7aaaaaaaaaaaaaafcfdd9bde1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f763c1e78f0f3de7bcf0f55555555555647eecde3cf1e1e7bcf7bd5555555558f3c7879ef7aaaaaab3c7aaaaaaaaaaaacdf555).1
private def s76 : State := .scan 374645439 711257600 43 3
private def z76 : Certificate := (decode 4096 0x3cf1e3de78f0f3de7bcf01ef555555555555f1fbb1e7879e3c3cf7aaaaaaab07bd5bd5555555559ef1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eec79ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaab0bf7663de3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd9e3c3cf79ef3c079eaaaaaaaaaaaaf8fdd8f1e1e7bcf79e0f55555555557c7eede78f0f3de7bcf03d55555555555b1fbb1e3c79e3c3cf7aaaaaaaacc3cf1e1ef55555563cf1e1e7aaaaaaac79e7aacf7aaaaaaaaaab3c78f78f3c7879ef3def555555555787eede3cf0f7aac3dbd555555558f1ef1e78f0f3de7bdeaaaaaaaaaf0fdd9bcf78f3c7879ef7aaaaaaaaae0fdd8f1e3deaacde3cf5563dedeaaaaaaaac78f0f3de3cf7aaaaaac79ef7aaaaab301e7bdeaaadeb78f3de7aaaacf56f3d6f55555).1
private def s77 : State := .scan 11614008609 22760243200 73 2
private def z77 : Certificate := (decode 4096 0x3c79e3c7bc1ef3de07bd555555555555557a3fbb7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feec79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf76783c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd983de7bcf01e78f783de3c79ef55555555555555555c5fbb3de7bcf01e78f783de3c79ef5555555555555555558f3de780f3c7bc1ef1e3d55555555555555598f79e03cf1ef07bdeaaaaaaaaaaaacf79e03cf1ef07bdeaaaaaaaaaaaac79e03cf1ef07bd555555555566f3c079e3de3d55555555600f3c7bd5555559807b3d6f55555555555555).1
private def s78 : State := .scan 374645439 711257600 31 3
private def z78 : Certificate := (decode 4096 0x3de3deab97ddbc7bc79e1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada7f761ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555723fbb3c7879e3de780f3c7bc1ef1e3cf3d5555555555555555678f01e78f783de3c7bd555555555555567803c7bd556f5555555555555555555cbeec78f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab30ff76f1e3cf1e3de0f79ef03c0f55555555555555584feeccfd555557cfbb1e7bdef3c7bc1e3c78f78f3de3d55555555555555586feecf78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef5555555555555555555555555555555763fbb1e3cf3de7bcf01e78f783def555555555555556e7eede1e7bcf79e03cf1ef1eaaaaaaaaaaaaaccfdd8f3c3cf1e1e7bcf7bd55555555583c7879ef5555559eaaaaaaaaaacdf555).1
private def s79 : State := .scan 10864717731 21337728000 61 2
private def z79 : Certificate := (decode 4096 0x79ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab407fdd8f3de3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab35fdd8f7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeecf03de3c79e3c7bc1ef7aaaaaaaaaaaabe1fdd98781e78f783de3c79e7aaaaaaaaaaaabdbf766f03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf767bcf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaaac01e78f783de3c7aaaaaaaaaaaab301e78f783de3c7aaaaaaaaac1ef5598f5555555555555555555).1
private def s80 : State := .scan 8616845097 17070182400 157 2
private def z80 : Certificate := (decode 4096 0x1e780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555555555555555555555555555671feec3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555555555711feecf1e3de0f3cf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555555555555555555555555571bfbb3c79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f76001e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd55555555555555555555555555555555555555555581e7bcf1e078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaab078f1e3de0f783c1eaaaaaacf0f56f55555555555555555555555555555555).1
private def s81 : State := .scan 374645439 711257600 23 3
private def z81 : Certificate := (decode 4096 0x3cf1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaaafefdd9ef3c07bc7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf91ff7678f783de5faaaaaaaaaaaaaf2fdd8f7bc7bd559beedef1e7bcf01e7bcf7aaaaaaac23fdd83de78f783c78f1ef1e7bc1e0f55555555555555555557ebfbb3c781ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555588feecf1ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaaad07f7679e78f783de3c79e3c7bc1ef3de07bd555555555555555555555bdfbb3c01e3de0f78f1e78f1ef7aaaaaaaaaaaaaac1ef07bc78f3cf55555555558783de3c79e7aaaaaaaab03de3c79ef55555556078f1eaaade7aaaaaaaaaaaaaaaaaaaaaaaacdf763cfd5abeedf55).1
private def s82 : State := .scan 7118263341 13513992640 31 3
private def z82 : Certificate := (decode 4096 0x3de3de3cf78f3d5555555cbeec78f783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaab30ff76f1e7bdef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555723fbb1e78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd9e3c0f79ef3c079e3de0f78f1e7bd55555555555555555678f79e03cf1ef07bdeaaaaaaaaaaaacf1e03cf1ef1eaaaaaaaab3c03dbd55555555555555555557cfbb1e3cf1e3de3cf7bd5555555598f1e3de3cf55555559e79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb1e3cf1e1e7bcf79e03deaaaaaaaaaaabe3f76f79e3c3cf79ef3c1eaaaaaaaaaab63f763cf78f3c787bd55555583deadeaaaaaaaaac1e1fc3f76f7aaaac78f79ef1e78f0f3deaaaaaaaae0fdd8f3de3deab1ef5555555560f598f78f3def5556f5bd5555555).1
private def s83 : State := .power 54621 98240 19 2 3
private def z83 : Certificate := (decode 4096 0xf599e7bcf01e78f783de3c79e3c7bc1e79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaae37f7679e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaadd7f76001e7bcf1ef078f1ef55555555555556079ef3c781e7aaab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabcbf763def1e7bc7aaaaacdf763de3cf78f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab35fdd8f7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeecf1e1e780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9e3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaab3c01e3de0f78f1eaaaaaaaab3c7aaaaaaaaaaaaaaaaaaaab57dddfaaac7eb3c79bde3cf7bde0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd0ff763c3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879ef55555555555555555555555555555555555555555555557abfbb3c7878f07bd55643fbb378f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaab81fdd9ef3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd81e79eaaaf6fdd980f3c7bc1ef7aaaaaaaaaaaaaaaaaaaaaaab37dd9beaab).1
private def s84 : State := .power 15785469 28397120 29 2 3
private def z84 : Certificate := (decode 4096 0x781e3c3deaaaaf8fdd9e1e7bc79ef555556efbb7aaab079e3c7bd555b3eedeab7aab07b3cf3de3cf7aaaab03f7678f5555563cf1e1e7bcf79e03deaaaaaaaaaaabe3f761ef1ef555c1fbb31e7bc7aaabf7dd8f3de3cf7aaaaab77dd87bc79ef5555ebeec7bc79ef1ef5555556afbb03deab31eaaaaaab1e1e3de3cf7aaaaab17dd9878f7aaaf9f76f1e3deaaad9f7678f7aadeaab078f7aaacf566f3deadeaaab).1
private def s85 : State := .scan 15785469 28397120 29 4
private def z85 : Certificate := (decode 4096 0x3e1e79e3cf78f7aaaaaedf76f555661f63f766f1e78f0f3de7bcf5555555555e1fbb3cf3de3cf7aaaaafdf7667edf766f78f3de3cf5555559beecf78f78f3def5555572fbb31e3d55555560f3c78f7aaab67ddbd56678f1ef555f3eecde78f3d555bd567bcf3d567bd566f3d6f5555879ef5558f1e3deab67dd9bcf3d56f5587b7acdef55560f1e7aacf556679e3deaae9f766f3cf559e3d559ef5559e7b7b7acdef655563cf5955).1
private def s86 : State := .scan 363065787 681530880 31 3
private def z86 : Certificate := (decode 4096 0xf1e7bcf1e3de3cf3dbd5555555555663c0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc5fdd9e3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555557c3fbb3781e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb3cf79ef3c079e3de0f78f1ef5555555555555555617eecc78f3de3cf1e1e7bd55555555c1fbb378f1e3deaacde3cf5563d5555555555560f3d9e3c7bdeaaaaaaccf78f0f3de7bcf01e79eaaaaaaaaaaaab13f766f78f3c7879ef3de7aaaaaaaaaaf0fdd9e3c7bc79ef55566f7b7aaaaaab3de79ef1e7bd55557efbb3cc79eaaab31e3d5599ef1ef1e7bdeaaaaae5f7663c7aaaacf5555).1
private def s87 : State := .scan 8350513101 15703607360 29 3
private def z87 : Certificate := (decode 4096 0xf3de78f1e7bdf9fbb1e78f3deaba3f763cf55555555555a3eecde7bc078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaabb8ff767bcf78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f7678f1ef1e7bc79ef555bd55555555560fbb1e7bc7879ef3de780f3cf555555555555727eecf03cf7aab77dd987b378f3def5556f55555561e3deabc3f7678f1ef7aaaaab378f78f3def55559beecc0f78f7aaaacc7aaaacf3d55555).1
private def s88 : State := .scan 299923911 567942400 43 3
private def z88 : Certificate := (decode 4096 0x3c7bd55678f1ef79ef1e78f0f3deaaaaaaaab03f763cf0f7aac7bd5555555559e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf7679ef3de780f3c7bc1ef3d555555555555556e7eec7bcf1e1e7bcf79e0f55555555555b1fbb31e7bc79e3c3cf7aaaaaaaab83f76f3de3cf1e1e7bdeaaaaaaaaac0fddbde7bc79e3c3deaaaaaaab03f7679ef1e78f0f3d555555557efbb1e3c7bd55987bd563cf5563d55555555678f1ef1e7bc79ef5555556f1e7bdeaaaaaab1e3de3cf78f3deaaaaaacde3cf78f3d555558f1ecdeaaaaaac78f0f3deaab7aab30f7adef6f5bd5555).1
private def s89 : State := .scan 9297641241 18174156800 59 2
private def z89 : Certificate := (decode 4096 0x3de3de0f79ef03c0f3de78f783c78f1ef1e7bd555555555555555555555555555d4feecf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae27f76f78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaabb1fdd98f0079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaac6fdd98f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf76f3c079e3de0f78f1e79eaaaaaaaaaaaaaaaeafdd8f79ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaabf3f76780f3de7bcf01e78f7aaaaaaaaaaaab303de7bcf07aaaaaab3de7bcf03d55555563cf79e0f55555663de787aaaab3de783d555563deb379eb3d5555555555555).1
private def s90 : State := .scan 299923911 567942400 31 3
private def z90 : Certificate := (decode 4096 0x7bc78f78f3def5555555b3eede3c7bc79ef0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb0f79e03cf1ef07bc78f3cf555555555555555595fbb3c7879e3de780f7aaaaaab3c783d555bd5555555555555556cfbb3cf1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555983feec78f1ef1e7bc1e0f55555555555807fbb30fd555d3eec79ef0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb3de03cf1ef07bc78f3c78f7bd55555555555555555f5fbb1e3cf3c7879ef3de787aaaaaaaaaaae8fddbde3cf1e1e7bcf7bd555555555e1fbb1e7879ef55587b7aaaaaaaaaacdf555).1
private def s91 : State := .power 299923911 567942400 29 1 2
private def z91 : Certificate := (decode 4096 0xf3c7bc79ef1ef555555562fbb3c79e1e3d555719feede0f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaca3fdd8f3def1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd80f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb3c783de780f3c7bc1ef1e3cf3d555555555555555657eecf1ef3c079e3de0f78f1e7bd55555555555555559e3c079e3de0f7bd555555555567803c7bd5561eb7aaaaaaaaaaaaaaaaaaaab17dd8f1e3cf7bd557c1feecdef3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555556ebfbb1e0f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555e8feecde0f78f1e78f1ef07bcf781e079ef3c7bc3d55555555555555555555555555743fbb1e3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb3c3de780f3c7bc1ef1e3cf3d555555555555555657eecc3c79ef3c079e3de0f7aaaaaaaaaaaab379ef3c079e3de0f7bd5555555555559ef3c079e3def55555555803cf3d55555980f55555555555555555557cfbb).1
private def s92 : State := .scan 6898249953 13630617600 103 2
private def z92 : Certificate := (decode 4096 0x1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaccbfdd9ef783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe4ff76780f1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb7f7678f783de3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd8f78f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad27f7678f1ef078f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef07bd555555555555580079ef3c7bd5555555bd555555555555555555555555555).1
private def s93 : State := .power 15785469 28397120 19 2 3
private def z93 : Certificate := (decode 4096 0xf59e3cf78f3de3cf1e1e7bcf7bd5555555555555ebeede78f78f3de3cf1e0f79ef55c5fbb3c7bd59ef7aaaaaaaaaaaaaaac5f763cf0f3cf55bdfbb1e1e3c3cf79ef3c3d55555555589fbb3cf1e1e7bcf79e1eaaaaaaaaaad8fdd8f3c3cf1e1ef55555560f7ab7aaaaaaaaab078f1ef1e78f0f3deaaaaaaaae0fdd8f3c3deab1ef5555555563c079ef7aaab7adeaaaaaaaaaacf1ef78f3de3cf5555559beecde3c7bc79ef78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555555a8feec7bc7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f7678f0f3c7bcf01e78f783def555555555555678f01e78f78f555555555bd555555555555555f3eec78f3c78f78f3c3deab1ef55555555559bcf1e3def3c7879ef3de783d55555555556c7eec79ef1e78f0f7aaaaaab07bd5bd55555555583c7bc79ef7aaaaaaacc78f7aaaaaaaaaab).1
private def s94 : State := .scan 15785469 28397120 19 4
private def z94 : Certificate := (decode 4096 0xdfcf79ef3de780f3c79ff8ff760f783c78f78f3de0f07aaaaaaaaaaaadf7f761e0f1e3c7bc79ef0783d555555555555555f6feecf1e3c781e7bcf1ef078f1e3de3cf78f55555555555555555555f2feec1e3de0781e7bcf1ef078f1e3de3cf7bd55555555555555555555556780f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1ef55555555555555555807bcf1ef078f1ef555555555567bcf1e079eaaac1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf3f76f1e1e7afeaaaab13f764fe3faaacf1ef3cf79e3c7bc79e1e7bd5561edeaaaaaaaaaaac1f760f0f0f3de7bdeaaaaaae4fdd9e3c7879ef1eaaaadeaaaaaacf1e3cf5556f5555565fab1e79ef1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace7f7678f1ef78f0f3de7bcf01e79eaaaaaaaaaaaab13f763cf78f3c7879ef555555560f7ab7aaaaaaaaaaab07dd99faac7d55).1
private def s95 : State := .scan 4562000541 8206773440 19 4
private def z95 : Certificate := (decode 4096 0xf3cf559ef1e1e7bcf7bd555555627eec78f1ef1e79ec0f3c7bd555677eecf1e1e78f79e0f555559e3c3d5567aaaaaaaaaaaaaaaaf9f76f3c78f78f3cf3c079e3deaaaaaaaeafdd879ef3de780f3cf5555555557e7eecf1e07bcf79e0f555555678f79e1eaaaacf3dbd5555555555555555d3eec79e0f3de7bcf01e78f78f5555555555556e7eec7879ef1e78f0f3deaaaaaaaab03f763cf78f3c787bd55555555fbeec79e1ef559eaaaaaaaac1e3c3cf78f7aaaaac79eaaaaab1e1ef5bd555555555587ac7bc79ef03cf1ef07bc78f55555555555737eecf1e3de3cf0f7aacf5555555555563cf7bc79e3c3cf79ef7aaaaaaaaabc3f7678f1ef7aaaaaab3c78f556f5555563de3de3cf1e1e7bcf7bd555555555e1fbb3cf78f3de3deaaaaacdf76f55563cf1e3deaab7aadeaade3cf1e7aacf556f55bd555).1
private def s96 : State := .scan 189 320 17 5
private def z96 : Certificate := (decode 4096 0x3dbfd9d7fb32ff67f89feaacf1e7bcf1e3de3cf55555555a3eede7bcf03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555557cbfbb3c78f79e1e7bcf79e03cf1ef5555555555555a9fbb1e7879e3c3cf79ef55555555583c787bd55556f55555555555c3eee3fd563cf78f3de0f01ef555555555f07fbb3c78f7bcf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd8f3c79e3c3cf79ef3c3d5555555555747eec1e3c3cf79ef555555567aaaaaaaaaaad1f7661feab37f562feac9fc7f1ef667bd59555559df8fc7cf663d58f5663cdedeab7ade55655).1
private def s97 : State := .scan 189 320 15 5
private def z97 : Certificate := (decode 4096 0x7d).1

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
  checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h3 : s3.Closed :=
  checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h4 : s4.Closed :=
  checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h5 : s5.Closed :=
  checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h6 : s6.Closed :=
  checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h7 : s7.Closed :=
  checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h8 : s8.Closed :=
  checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)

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
  checkCertificate_sound z12 s12 [s6,s7,s8,s9,s10,s11] ⟨h6,⟨h7,⟨h8,⟨h9,⟨h10,⟨h11,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h13 : s13.Closed :=
  checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)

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
  checkCertificate_sound z16 s16 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h17 : s17.Closed :=
  checkCertificate_sound z17 s17 [s15,s16] ⟨h15,⟨h16,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h18 : s18.Closed :=
  checkCertificate_sound z18 s18 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h19 : s19.Closed :=
  checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)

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
  checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h23 : s23.Closed :=
  checkCertificate_sound z23 s23 [s22] ⟨h22,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h24 : s24.Closed :=
  checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h25 : s25.Closed :=
  checkCertificate_sound z25 s25 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h26 : s26.Closed :=
  checkCertificate_sound z26 s26 [s25] ⟨h25,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h27 : s27.Closed :=
  checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h28 : s28.Closed :=
  checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h29 : s29.Closed :=
  checkCertificate_sound z29 s29 [s27,s28] ⟨h27,⟨h28,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h30 : s30.Closed :=
  checkCertificate_sound z30 s30 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h31 : s31.Closed :=
  checkCertificate_sound z31 s31 [s30] ⟨h30,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h32 : s32.Closed :=
  checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h33 : s33.Closed :=
  checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h34 : s34.Closed :=
  checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h35 : s35.Closed :=
  checkCertificate_sound z35 s35 [s32,s33,s34] ⟨h32,⟨h33,⟨h34,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h36 : s36.Closed :=
  checkCertificate_sound z36 s36 [s3,s4,s5,s12,s14,s17,s18,s19,s21,s23,s24,s26,s29,s31,s35] ⟨h3,⟨h4,⟨h5,⟨h12,⟨h14,⟨h17,⟨h18,⟨h19,⟨h21,⟨h23,⟨h24,⟨h26,⟨h29,⟨h31,⟨h35,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h37 : s37.Closed :=
  checkCertificate_sound z37 s37 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h38 : s38.Closed :=
  checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h39 : s39.Closed :=
  checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h40 : s40.Closed :=
  checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h41 : s41.Closed :=
  checkCertificate_sound z41 s41 [s38,s39,s40] ⟨h38,⟨h39,⟨h40,True.intro⟩⟩⟩ (by decide +kernel)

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
  checkCertificate_sound z44 s44 [s43] ⟨h43,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h45 : s45.Closed :=
  checkCertificate_sound z45 s45 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h46 : s46.Closed :=
  checkCertificate_sound z46 s46 [s42,s44,s45] ⟨h42,⟨h44,⟨h45,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h47 : s47.Closed :=
  checkCertificate_sound z47 s47 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h48 : s48.Closed :=
  checkCertificate_sound z48 s48 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h49 : s49.Closed :=
  checkCertificate_sound z49 s49 [s47,s48] ⟨h47,⟨h48,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h50 : s50.Closed :=
  checkCertificate_sound z50 s50 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h51 : s51.Closed :=
  checkCertificate_sound z51 s51 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h52 : s52.Closed :=
  checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h53 : s53.Closed :=
  checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h54 : s54.Closed :=
  checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h55 : s55.Closed :=
  checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h56 : s56.Closed :=
  checkCertificate_sound z56 s56 [s52,s53,s54,s55] ⟨h52,⟨h53,⟨h54,⟨h55,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h57 : s57.Closed :=
  checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h58 : s58.Closed :=
  checkCertificate_sound z58 s58 [s57] ⟨h57,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h59 : s59.Closed :=
  checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h60 : s60.Closed :=
  checkCertificate_sound z60 s60 [s58,s59] ⟨h58,⟨h59,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h61 : s61.Closed :=
  checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h62 : s62.Closed :=
  checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h63 : s63.Closed :=
  checkCertificate_sound z63 s63 [s62] ⟨h62,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h64 : s64.Closed :=
  checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h65 : s65.Closed :=
  checkCertificate_sound z65 s65 [s56,s60,s61,s63,s64] ⟨h56,⟨h60,⟨h61,⟨h63,⟨h64,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h66 : s66.Closed :=
  checkCertificate_sound z66 s66 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h67 : s67.Closed :=
  checkCertificate_sound z67 s67 [s66] ⟨h66,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h68 : s68.Closed :=
  checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h69 : s69.Closed :=
  checkCertificate_sound z69 s69 [s68] ⟨h68,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h70 : s70.Closed :=
  checkCertificate_sound z70 s70 [s69] ⟨h69,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h71 : s71.Closed :=
  checkCertificate_sound z71 s71 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h72 : s72.Closed :=
  checkCertificate_sound z72 s72 [s67,s70,s71] ⟨h67,⟨h70,⟨h71,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h73 : s73.Closed :=
  checkCertificate_sound z73 s73 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h74 : s74.Closed :=
  checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h75 : s75.Closed :=
  checkCertificate_sound z75 s75 [s73,s74] ⟨h73,⟨h74,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h76 : s76.Closed :=
  checkCertificate_sound z76 s76 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h77 : s77.Closed :=
  checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h78 : s78.Closed :=
  checkCertificate_sound z78 s78 [s76,s77] ⟨h76,⟨h77,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h79 : s79.Closed :=
  checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h80 : s80.Closed :=
  checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h81 : s81.Closed :=
  checkCertificate_sound z81 s81 [s78,s79,s80] ⟨h78,⟨h79,⟨h80,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h82 : s82.Closed :=
  checkCertificate_sound z82 s82 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h83 : s83.Closed :=
  checkCertificate_sound z83 s83 [s75,s81,s82] ⟨h75,⟨h81,⟨h82,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h84 : s84.Closed :=
  checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h85 : s85.Closed :=
  checkCertificate_sound z85 s85 [s84] ⟨h84,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h86 : s86.Closed :=
  checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h87 : s87.Closed :=
  checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h88 : s88.Closed :=
  checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h89 : s89.Closed :=
  checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h90 : s90.Closed :=
  checkCertificate_sound z90 s90 [s88,s89] ⟨h88,⟨h89,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h91 : s91.Closed :=
  checkCertificate_sound z91 s91 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h92 : s92.Closed :=
  checkCertificate_sound z92 s92 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h93 : s93.Closed :=
  checkCertificate_sound z93 s93 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h94 : s94.Closed :=
  checkCertificate_sound z94 s94 [s85,s86,s87,s90,s91,s92,s93] ⟨h85,⟨h86,⟨h87,⟨h90,⟨h91,⟨h92,⟨h93,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h95 : s95.Closed :=
  checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h96 : s96.Closed :=
  checkCertificate_sound z96 s96 [s0,s2,s36,s37,s41,s46,s49,s50,s51,s65,s72,s83,s94,s95] ⟨h0,⟨h2,⟨h36,⟨h37,⟨h41,⟨h46,⟨h49,⟨h50,⟨h51,⟨h65,⟨h72,⟨h83,⟨h94,⟨h95,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h97 : s97.Closed :=
  checkCertificate_sound z97 s97 [s96] ⟨h96,True.intro⟩ (by decide +kernel)

private theorem close0 : (State.scan 189 320 15 5).Closed := h97

end OddWeirdThreeEightFifteenCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdThreeEightFifteenCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdThreeEightFifteenCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdThreeEightFifteenCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdThreeEightFifteenCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdThreeEightFifteenCertificateCoordinates.divisorSum [x] *
          OddWeirdThreeEightFifteenCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdThreeEightFifteenCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdThreeEightFifteenCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdThreeEightFifteenCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdThreeEightFifteenCertificateArithmetic.State.scan 189 320 15 5).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  change OddWeirdThreeEightFifteenCertificateArithmetic.Search 189 320 15 5 at h
  have run := h
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeEightFifteenCertificateCoordinates.TailFits (15) (xs ++ [(q,e)]) := by
    generalize hp : ((15):ℕ) = p at fits ⊢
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
    (OddWeirdThreeEightFifteenCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdThreeEightPrimeAfterSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdThreeEightPrimeAfterSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  exact transport OddWeirdThreeEightFifteenCertificateArithmetic.close0
