import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-!
The kernel checks this finite certificate by evaluating the exact integer
bounds and divisor subset residues at each leaf.

Checker, soundness proofs and transport by Maurizio Parton with Codex, taken from
the accepted proofs of the sibling steps. Uses the coordinate lemmas from #15985.
The certificate data below were generated with Claude Code.
-/

-- Credit: Maurizio Parton with Codex (checker, soundness proofs, transport)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H3.lean

namespace OddWeirdThreeNineThirteenCertificateCoordinates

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


end OddWeirdThreeNineThirteenCertificateCoordinates

namespace OddWeirdThreeNineThirteenCertificateCoordinates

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

end OddWeirdThreeNineThirteenCertificateCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Power 189 320 13 1 5`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeNineThirteenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeNineThirteenCertificateCoordinates

namespace OddWeirdThreeNineThirteenCertificateCoordinates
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

end OddWeirdThreeNineThirteenCertificateCoordinates

namespace OddWeirdThreeNineThirteenCertificateCoordinates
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

end OddWeirdThreeNineThirteenCertificateCoordinates






namespace OddWeirdThreeNineThirteenCertificateIntervals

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


end OddWeirdThreeNineThirteenCertificateIntervals

namespace OddWeirdThreeNineThirteenCertificateResidues

open OddWeirdThreeNineThirteenCertificateIntervals Finset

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

end OddWeirdThreeNineThirteenCertificateResidues


namespace OddWeirdThreeNineThirteenCertificateTerminal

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

end OddWeirdThreeNineThirteenCertificateTerminal

namespace OddWeirdThreeNineThirteenCertificateArithmetic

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

end OddWeirdThreeNineThirteenCertificateArithmetic

namespace OddWeirdThreeNineThirteenCertificateFloors

open OddWeirdThreeNineThirteenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeNineThirteenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeNineThirteenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeNineThirteenCertificateFloors

namespace OddWeirdThreeNineThirteenCertificateFloors

open OddWeirdThreeNineThirteenCertificateCoordinates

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

end OddWeirdThreeNineThirteenCertificateFloors

namespace OddWeirdThreeNineThirteenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeNineThirteenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeNineThirteenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeNineThirteenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeNineThirteenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeNineThirteenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeNineThirteenCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeNineThirteenCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeNineThirteenCertificateFloors

namespace OddWeirdThreeNineThirteenCertificateArithmetic

open OddWeirdThreeNineThirteenCertificateCoordinates OddWeirdThreeNineThirteenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeNineThirteenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeNineThirteenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeNineThirteenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeNineThirteenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeNineThirteenCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeNineThirteenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeNineThirteenCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeNineThirteenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeNineThirteenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeNineThirteenCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeNineThirteenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeNineThirteenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeNineThirteenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeNineThirteenCertificateResidues.closed n s || OddWeirdThreeNineThirteenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeNineThirteenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeNineThirteenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeNineThirteenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeNineThirteenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeNineThirteenCertificateArithmetic


namespace OddWeirdThreeNineThirteenCertificateArithmetic

open OddWeirdThreeNineThirteenCertificateCoordinates OddWeirdThreeNineThirteenCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeNineThirteenCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeNineThirteenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeNineThirteenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeNineThirteenCertificateArithmetic

namespace OddWeirdThreeNineThirteenCertificateArithmetic
open OddWeirdThreeNineThirteenCertificateCoordinates
open OddWeirdThreeNineThirteenCertificateFloors OddWeirdThreeNineThirteenCertificateResidues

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
  OddWeirdThreeNineThirteenCertificateTerminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdThreeNineThirteenCertificateTerminal.lastPrime n s)))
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
  let total := sigma*OddWeirdThreeNineThirteenCertificateTerminal.powerSum q e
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


private def s0 : State := .power 1373463 2576640 47 1 3
private def z0 : Certificate := (decode 4096 0x1e3c3c79ef3d5555bc78f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd9ef78f0f3de7bcf01e79eaaaaaaaaaaaab13f763cf1e1e7bcf79e1eaaaaaaaaaacf3d5555556f1e7bc79e3c3cf79ef5555555558f3c787bd555567aaaacf78f3deadeab7aaaaaaac78f78f0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f767bde3c3cf79ef3c07bd5555555555589fbb1e78f0f3de7bcf0f5555555555679eaaaaaab378f3de3cf1e1e7bcf7bd55555555566f1e78f0f3de7bdeaaaaaaaaac79e3c3cf5555563d9bd55559ef1e78f0f7aaaaaab07bd5bd559bc79e7aacf7aaac79eb7aaaaaaaab).1
private def s1 : State := .scan 31941 58560 43 5
private def z1 : Certificate := (decode 4096 0x1e3de0f0f7aac3dbd5559e0f6f55bd55555563c3c1e1eadeab7aab7aaaab078f783c3deab0f6f5556787bd56f555555598f0f07adeaacdef555559f1e3de3cf78f56f55bd55bc79ef1eab379eb7aac7bd66f5556f1ef555555678f1ef1e7adeaadeaaac78f79eacdef5555bd5).1
private def s2 : State := .scan 2308791303 4439550720 47 3
private def z2 : Certificate := (decode 4096 0xf78f3de3d55555ebeec7bc79e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d555555555555555555555555555555555555555555555611feecf783cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f763cf783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd9e3c3cf79e3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaab3c01e3de0f78f1eaaaaaaaab3c7bdeaaaaaaaaaaaaaaaaaaaaad5f763c3c79ef3d5555bc7bc7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f767bde03cf1ef07bc78f3c78f783def555555555555555555557d7eec7bde7bcf01e78f783de3c79ef55555555555555555c5fbb3c7879ef3c787aaadeaaaaaaaaaaaab78f3de3cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f763c7879ef3de780f3cf555555555555727eecf1e1e3dbd5555555563deb378f3c7879ef3de787aaaaaaaaaab3cf55560f5bd55555555).1
private def s3 : State := .scan 53692821 100898880 43 4
private def z3 : Certificate := (decode 4096 0x1e3c7bc1ef1ef5556783dbd56f555555559f583c3c79ef3d5555bc1e7f8fdd87b7aaab3c1edeab7aaaaaaac7878f3de3d555566f1e7bde78f0f3de7bcf07aaaaaaaaaaad8fdd8f3c7879ef3def55555555bd5558f7acde3cf1e1ef55555bd56f55555558f0f07bdeab7aab78f3de3deab1ef55567bdedeaaab78f555555).1
private def s4 : State := .scan 1181817 2225280 47 4
private def z4 : Certificate := (decode 4096 0x3c78f78f7bc1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaf07f767bc79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd9e3c3cf79e3c3d556f55555555555559bc79ef3de7bcf01e78f783de3c7bd55555555555555557e7eecde3c7879ef3de780f3c7aaaaaaaaaaaaae4fdd83c3cf79ef3c07bd55555555555980f3de7bcf0f555555559878f3deab37aaaaaaaaacf783c7879ef3de780f7aaaaaaaaaaaab3cf55559bc783c3cf7aaaaacc07bd559bd5567aaaaaaaaac78f78f3de0f7ab7aaab7aab78f3de3cf1e1e7bcf7aaaaaaaaab378f3cf558f66f555567bc1ef56f5566f1ef555556f1e3cf5663d66f55bd55555).1
private def s5 : State := .scan 50818131 97912320 67 3
private def z5 : Certificate := (decode 4096 0x1e7879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd9bc079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaac6fdd98f7bcf79e03cf1ef07bc78f3cf55555555555555555717eec79ef3de780f3c7bc1ef1e3d5555555555555555f9fbb301e7bcf79e03cf1ef1eaaaaaaaaaaaaab303de7bcf01e79eaaaaaaaaacc79ef3c1eaaaaade7bcf03d5555563de783d5555667bcf59ef5555555555559ef079ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f7678f0f1e7bcf0f55555bcf7bd5555555556601e7bcf79e03cf1ef07bd55555555555555667eecf1e1e7bcf7bd55555555598f07879ef3de783d5555555556603cf79ef7aaaaab303de7bd55663dbdeb7aaaaaac1e1e7aaaab31ef555555).1
private def s6 : State := .power 50818131 97912320 59 1 2
private def z6 : Certificate := (decode 4096 0xf6f1e1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd9fdd9ef1ef1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9e3c3c79ef3c079e3de0f78f1eaaaaaaaaaaaaaaade78f01e78f783deaaaaaaaaaac01e78f7aaaaaab00f6f555555555555555556f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd9e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f766f1ef3c7bc1ef1e3cf1e3de0f79ef03cf5555555555555555555555bdfbb01e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb30f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf7661e3cf79e03cf1ef07bdeaaaaaaaaaaaab379ef3c079e3de1eaaaaaaaaacf01eaaaaaaaaaaaaaaaab).1
private def s7 : State := .scan 2388452157 4699791360 79 2
private def z7 : Certificate := (decode 4096 0x7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555556c1feec783c78f1ef1e7bc1e03cf79e03c783de7bd5555555555555555555555555555f6feecc01e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f7661e0f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd9bcf783de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555d0feecf01e78f783de3c79e3c7bc1ef3de1eaaaaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaab31ef07bc78f3c7aaaaab1e3cf3d5558f3d67bd5555555555555555555555).1
private def s8 : State := .scan 1986634377 3834157440 47 3
private def z8 : Certificate := (decode 4096 0x1e7bc79e3c3cf79e07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab59fdd9e01ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555723fbb3c7bc1e1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaac0f3c78f783de7bc0f555555555555563cf1eaaaaaaaaaaaaaaaaaaaaaaaaab83f763c3c79ef7aaaade3cf1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd55555555555555555555555555555555555555555555555555555eefeecf78f3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd9e3c3cf79e3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf0078f783deaaaaab3d555555555555555556f1e7bc7879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd9e3c3c79ef3c079e3de0f7aaaaaaaaaaaab79e3c079e3deaaaaaaac01e79eaaaaac0f5555555555555567bc79e3c3c79ef3c3d55556f3cf6f555555559e3d5555555555).1
private def s9 : State := .scan 85425278211 168702927360 127 2
private def z9 : Certificate := (decode 4096 0xf03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf97f763c0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f7607bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab39fddbc03c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f763c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd81e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def555555555555555555555555555555558f3c0f783de7bc0f03cf79e3de0f3d555555555555555555558f781e7bc0f03cf79ef555555555558f781e079ef3deaaaaaaaaaacf01e079ef5555555603dbd555555555555555555555).1
private def s10 : State := .scan 1181817 2225280 41 4
private def z10 : Certificate := (decode 4096 0xf3dec4fddbcf1e1e1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaab8cff76f3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb0ff761e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab80ff7602feaaaaaaaaaaab63f769fd59bcf1e1e3cf7bd55566f1e7bc7bde780f3c7bc1ef1e3cf3d555555555555555657eecf1e1e7bcf1e0f5556f555555555559ef1e78f0f3d55555bd5555555559ef1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea9ff767bc1fd5555dbeec797ef0fd5555567d5).1
private def s11 : State := .scan 58420089 112435200 67 3
private def z11 : Certificate := (decode 4096 0x79ef79e03cf1ef07bc78f3cf555555555555555595fbb37bde7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaab8bf763c3cf79ef3c079e3de0f7bd55555555555555599fbb0f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd980f3de7bcf01ef55555555559878f3def5566f3def6f555555555559ef3cf79ef3c079e3de0f7bd55555555555555b9fbb07879ef3de780f3c7bd5555555555556a7eecf1e1e7aaaaaaab378f78f0f3de7bcf01e7aaaaaaaaaaaac4fdd83c3cf79ef3c1eaaaaaaaaab301e7bcf7bd555559878f66f555555563c1e1e7bcf7bd5555556603cf7aaab37aaacf5555).1
private def s12 : State := .scan 990171 1873920 59 4
private def z12 : Certificate := (decode 4096 0x7bd6f1e7bde7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd8f1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f7678f0f1e7bdeaade7bdeaaaaaaaaaab3de07879ef3de780f3cf555555555555727eecf1e1e3dbd555555583cf55bd55555bc7d56f1e7bde78f0f3de7bcf07aaaaaaaaaaad8fdd83c7879ef3def555555559e7aaaacc0f1e1e7bcf7aaaaaaab7aac79e3c3cf79ef7aaaaaaaac1e1e7bd55556603deaacdeaaaac78f663d559ef5555601e3c3cf7aaaaaacf5563d5667b1e7bd5bd56f5555).1
private def s13 : State := .scan 46538037 89948160 71 3
private def z13 : Certificate := (decode 4096 0x3def1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec7f763cf783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaad07f7678f0f3de78f01e78f783deaaaaaaaaaacf0079eab7aaaaaaaaaaaaaab378f3cf1ef07bc78f3c78f783de7bc0f3d5555555555555555555555ddfbb01e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb30f3c079e3de0f78f1e79eaaaaaaaaaaaaaaaeafdd9878f3de780f3c7bc1ef7aaaaaaaaaaaaacde7bcf01e78f7bd55555556780f555555555555563c3de780f3c7bc1ef1e3cf3d5555555555555555e5fbb30f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f7661e3cf79e03cf1ef55555555566f3de780f3d555559ef55555555583c3cf79e3c1eaaadeaaaaaab301e7bcf3dbd555559879e6f55555555).1
private def s14 : State := .scan 46538037 89948160 59 3
private def z14 : Certificate := (decode 4096 0xf78f3de1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc3fdd8f3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7bd555555555555555555555555555555555555555555dafeecf1e1e7bcf3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf767803c7bc1ef1e3cf3d5555555555678f783cf67aaaaaaaaaaaaaaaaaaaaaaaacde3cf79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd5555555555555555555555555555555555555555fcfeecde3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada7f763cf78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f763c1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb3079e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb30f1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf766f3de780f3c7bc1ef1e3cf555555555555556780f3c7bdeaaac1ef559bd55555555555555559f555).1
private def s15 : State := .scan 2187287739 4229437440 67 3
private def z15 : Certificate := (decode 4096 0x79ef3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb9fdd8f1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3c7878780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb79e3c079e3de0f78f1e7bd55555555555555600f3c7bc1ef1e3cf7aaaaaaaaaaaaaac01e3de0f7aaaaaac1ef1eaaac3dbd5555555555555555567bc78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb3c7878f3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaab79e3c079e3de0f7aaaaaaaaaab0079e3de3d5555555601ecf5555555555555563cf1e1e3cf79e03cf1ef1eaaaaaaaaaab79e3c079e7aaaaaab007bd55560f555555555559e3c3c7bd6f555555555).1
private def s16 : State := .scan 42577353 82452480 79 3
private def z16 : Certificate := (decode 4096 0x783de0f78f1e78f1ef07bcf781e079ef555555555555555555555555c0feecc03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf7660f79e03cf1ef07bc78f3cf555555555555555595fbb31e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaab79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaac7bcf01e78f783de3c79ef5555555555555555667bcf01e78f783de7aaaaaaaaaaab3c079e3de0f7bd555555555600f1ef5559e3d5587ac7ab7aaaaaaaaaaaaab07878f3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaab79e3c079e3de0f7aaaaaaaaaab0079e3de3d5555555601ecf555555555555980f1e7bcf01e78f783deaaaaaaaaaaaade78f01e79eaaaaaac01e79eaaaaac1eaaaaaaaacc0f79e3c1eaaadeaaacc79e3c3d5567aaade7bcf07aaab7aab1e3c3d556f5599ef3d655555555).1
private def s17 : State := .scan 3108146769 6101483520 83 2
private def z17 : Certificate := (decode 4096 0x3c79e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555555e8feecc3de0f78f1e78f1ef07bcf781e079ef3c7bd5555555555555555555555555783fbb300f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb30079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaac6fdd80f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaab1bf76780f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555f5fbb33de780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaab3c079e3de0f78f1e79eaaaaaaaaaaaaaac01e3de0f7bd5555559e3de0f7bd55555583de0f7aaaaac7bc1ef7aaaaab1ef0f556f55555555555555).1
private def s18 : State := .scan 42577353 82452480 71 3
private def z18 : Certificate := (decode 4096 0x1ef3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd7f763c1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f7678f0f079e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf76f3cf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaafafdd803cf1ef07bc78f3cf55555555555555600f1ef07bc78f7aaaaaaaaab07bc1ef7aaaaab0f07bd555bc3d55555555555555555566f1e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d55555555555555555555555555555555653fbb3c7879ef3c780f3c7bc1ef1e3cf3d5555555555555559e00f1ef07bdeaaaaaacf1eaaaaaaaaaaaaaaab1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb1faab1f55).1
private def s19 : State := .scan 2852682651 5606768640 97 2
private def z19 : Certificate := (decode 4096 0xf78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555555d0feecc3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd8f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb3c7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f7667bc3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eecf03cf1ef07bc78f3c78f783de7bcf555555555555555555555737eec01e3de0f78f1e79eaaaaaaaaaab3c7bc1ef1e3cf1eaaaaaaaaaaac1ef07bc78f3cf55555555558f783de3c79e7aaaaaaaaaac7bc1ef1e3cf55555556f07bcf56f7b3d55555555555555).1
private def s20 : State := .scan 2512063827 4947148800 79 2
private def z20 : Certificate := (decode 4096 0x7bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed3fdd81e7bcf01e3c1ef7aaaaaaaaaaaaba8ff7661e0f1e3c7bc79ef0780f3de780f55555555555555555555557dbfbb30f01ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaab59fdd9bcf78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd9e03c7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fdd83de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaacc7bc1ef1e3cf1e3de0f79eaaaaaaaaaaac78f3c78f79eaaaaaab1e78f5561eb31ef555555555555555555555555).1
private def s21 : State := .power 42577353 82452480 59 1 2
private def z21 : Certificate := (decode 4096 0x7bd81fbb79ef1ef0f3cf5555c17fbb3c78787bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c3d55555555555555555555555555555555555555773fbb79e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555a4feec1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb00f783de3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555555555e0feec1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab0f07bc78f3c78f783de7bc0f03d555555555555555555555bc0f1e3cf1e3de0f79ef1eaaaaaaaaaaaaab0f1e78f1ef07bcf7bd55555555555581e78f1ef07bdeaaaaaaaaac1e3c7bdeaaaab3c7aaaaaaaaaaaaaaaaaaaaaaaaaab03f7679e3de78f78f07801e3cf780079ef0781ef07878f1e3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab78bff767bcf078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557e0ffbb1f5557efbb).1
private def s22 : State := .scan 2001135591 3957719040 127 2
private def z22 : Certificate := (decode 4096 0x1e0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab28ff7678f783de3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879ef55555555555555555555555555555555555555555555559afeec78f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fdd8f7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd8f3de0781e7bd555555557f3fbb301ef3de0781eaaaaaaaaaf67f7663de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaac7bd66f03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1ef5555555555555555581e78f1ef079eaaaaaacf1e07bd556f55555555555555555555555555555).1
private def s23 : State := .scan 94053372777 186095247360 157 2
private def z23 : Certificate := (decode 4096 0xf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0dfdd80f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf57f767803c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f763de079ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de0f01e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaac0f1e78f783c78f1ef1e7bdeaaaaaaaaaaaaaac78f783c78f1ef1e7bd55555555555559e1e0f1e3deaaaaaac0f1e3deaaaaab078f5555555555555555555555555).1
private def s24 : State := .scan 42577353 82452480 47 3
private def z24 : Certificate := (decode 4096 0x1e3cf79ef3c01ef3c7878f1e78f0f3cf555555555555555ea7fbb0078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaade3fdd81e03cf79e03c783de78f0f1e3cf1ef55555555555555555555555557e1feede01e3c78f78f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555555555556bbfbb3c1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555f6feec9fd555555555555555767eede1e7bcf79e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8eff767803faaaaaaaaabd3f763cbf78f3cf79e03c783de78f0f1eaaaaaaaaaaaaaaab98ff766f3cf783c079ef3c078f07bcf1e1ef55555555555555555555555621feecf1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab80ff763c781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555555555b2feec3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f55555555555555555555555555555555555773fbb30f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac27f7660fd55555559f555555).1
private def s25 : State := .scan 1830826179 3547330560 67 3
private def z25 : Certificate := (decode 4096 0xf3de3cf79e03c783de78f0f1e3cf1e1e78783de0f78f5555555555555555555555555555555555b47fbb1e78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfdd9e3c3cf79e3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eecf0078f783de3c79e3c7bdeaaaaaaaaaaaaab3c7bc1e1e3d5567aaaaaaaaaaaaaaaaaaaaaacf78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae67f7678f0f3de78f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaaacf0078f783de3c7bd5555555559e3def555555555555555558f3c7879ef3c780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaacf0078f78f555567aaaaaaaaaaaaacf1e1e7bcf5555555555).1
private def s26 : State := .scan 1664477451 3228764160 73 3
private def z26 : Certificate := (decode 4096 0x78f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae37f7678f0f01ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaba1fddbcf1e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf760f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefdd803c7bc1ef1e3cf1e3def5555555555555583de0f78f1e79eaaaaaaaaab0f07bc78f3cf555555556f03c78f7aaaac3c7aaacf5555555555555555555563cf1e1e0f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefddbcf3c079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafdd803cf1ef07bc78f3c78f7bd55555555555555555803c7bc1ef1e3deaaaaaaaaac1ef07bc78f555555558783def5555bc3d5555555555555555678f0f1e78f01e78f7aaaaaaab3c0f555555bcf00f556f56795555555555).1
private def s27 : State := .scan 1664477451 3228764160 59 3
private def z27 : Certificate := (decode 4096 0xf591fbb78f3c7879ef3c1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd9e0078f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feecf1ef07878f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaab1e78f1ef078f7bd567bcaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc3f76f1e7bc7bc078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee3fdd9e3c3c3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fddbcf3c78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f760f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd803c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaac1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaab0f07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaade078f1e78f1ef7aaaaaaaab0f1e78f1ef7aaaaaaaac0f3cf55563cf3d555555555555555555555555563deb37d555).1
private def s28 : State := .scan 1664477451 3228764160 43 3
private def z28 : Certificate := (decode 4096 0x1e3de0f78f1e78f1ef07bcf780f1e1ef5555fa7fbb03c3c078f07bcf1ef55555555555671feecf79e03c783de7bd55555555556b1feecf003cf79e03c783de7bd55555555555555691feecf01e7bcf01e3c1ef3deaaaaaaaaaaaaaaae23fdd83c781ef1e7bc1e03cf79e03c7bd55555555555555555563c3cf783c079ef3c078f7aaaaaaaaaaaaaaaaac1ef0780f3de780f555555555555563c1e03cf79e03d55555555555581e03cf79e03d5555555555560f01e78f3d561eb7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab81fdd9e7bcf01e78f783c7bcf1e1e3c79e3c3cf3d555555555555557a9feec3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaabb8ff763cf1e3de0f1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad37f7679e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555555555556ebfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555555555556079e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f0f3de0f01ef55555555560f783c1eaaaaaacf03c1eaaaab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf2fdd8f1f5555).1
private def s29 : State := .scan 36636327 71208960 101 3
private def z29 : Certificate := (decode 4096 0x3cf1e03cf1ef07bc78f3cf555555555555555600f3c7bc1ef1e3cf7aaaaaaaaaaaaaac01e3de0f7bd55555583de0f7aaaaac3c7aadeaaaaaaaaade7bcf01e78f783de3c79e3d5555555555555556780f3c7bc1ef7aaaaaab07bc1ef5555598f7aaaaaaaaab1e3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf0078f783deaaaaab3d555555667bcf01e78f783de7aaaaaaaaaab0078f7aaacf1ef7aaab07bd563d5bd555556780f3c7aab0f59bd5555603d555555).1
private def s30 : State := .scan 36636327 71208960 83 3
private def z30 : Certificate := (decode 4096 0xf0f078f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaabd1fddbcf3de0f78f1e78f1ef07bcf781e079ef3c7bd5555555555555555555555555783fbb1e3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb0078f783de3c79e3c7bc1ef3def55555555555555555560f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaac3c1ef1e3cf1e3def555555555556f03c78f3cf5555561e3cf7aaaab03cf7aaac7bd55555555555555555555980f0f783de3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555555555683fbb79e1e78f783de3c79e3c7bc1ef3de07bd55555555555555555555559dfbb01e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb0078f783de3c79e7aaaaaaaaaaac1ef07bc78f3cf55555555558783de3c79ef55555555bc0f7acf6f5555555555555555981ef3c780f3c7bc1ef1e3cf1e3def55555555555555555567803c7bc1ef1e3d55555555678f7bd5555555555667d5555).1
private def s31 : State := .scan 2894269833 5696716800 103 2
private def z31 : Certificate := (decode 4096 0xf3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f7667bcf78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f767bc1ef1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaaaab21fdd803c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaacf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3de0f79ef03d555555555555555555563de0f78f1e78f1ef07bcf78f55555555555555555563de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaab783de3c79e3d555556f1e3cf1eaaaaac0f3cf555663cf3d563d9bd5555555555555555).1
private def s32 : State := .scan 36636327 71208960 73 3
private def z32 : Certificate := (decode 4096 0x3c79e3c3cf79e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f767801ef1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555557c3fbb3c7bc1e1e3cf1e3de0f79ef03d555555555555556079e3c7bc1ef3de3d5555555555560f1e3de0f79ef7aaaaaaaaab3c7aaaaaaaaaaaaaaaaaaaaaaaaacc783c7bc79ef0780f3de780f555555555555555555807fbb30079ef3c7bc1e3c78f78f3de0f01e7bcf3d5555555555555555555555555572bfbb307bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555633fbb31e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd55555555555555555555555555555a4feede78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feecfd5555567d55).1
private def s33 : State := .scan 184683724407 364091412480 101 2
private def z33 : Certificate := (decode 4096 0xf3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f76f3cf79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d55555555555555555555555555555555556f3fbb1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555555555555555633fbb003c79e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555555e8feec3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd807bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaba1fddbc0f1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaab0f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f7aaaaaaaaaaaaaac1e3c7bc1ef3de07aaaaaaaaaaaacf03de0f79ef7aaaaaaac7bcf555555555555555555555).1
private def s34 : State := .scan 2454633909 4842209280 131 2
private def z34 : Certificate := (decode 4096 0x1e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555713fbb79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555613fbb1e78f3c78f783de7bc0f03cf79e3de0f1e3c7bc7bd555555555555555555555555555555663fbb783de3c79e3c7bc1ef3de0781e7bcf1ef07bd55555555555555555555555556f1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03deaaaaaaaaaaaaab1e78f1ef07bcf781e079ef3c7bd5555555555555555555563cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaac1e3de0f79ef03d55555555556607bc1ef3de3d555555563de0f79ef03deaaaaaaaaab1e07bcf7bd5555660f79ef7aab79ef7aacf7955555555555555555).1
private def s35 : State := .scan 2454633909 4842209280 79 2
private def z35 : Certificate := (decode 4096 0x79e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac55ff7678f001e7bcf7aaaaaad23fdd98f1ef1e7bc1e0f5555555555a07fbb78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d555555555555555555555555555555555555555555555555555555fefeecf1e3c7bc79ef0783d55555555555567bfbb33de1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd5fdd9e0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab25fdd803c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaab29fdd8f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd9f5555555555555).1
private def s36 : State := .scan 2161543293 4272537600 127 2
private def z36 : Certificate := (decode 4096 0xf3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7dfdd81e7aab9dfdd98f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef555555555555555555555555555555555555555582feec787bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f763cf783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd83de0f79ef03c0f555555555555b4feecc0f783de7bc0f7aaaaaaaaaacc7bc1ef3de0781e7bcf1ef078f1ef5555555555555555558f66f03c0f3de78f783cf5555555555555580079ef3c7bc1ef55555555556079e3c7bd556f55555555555555555555555555).1
private def s37 : State := .scan 127531054287 252150927360 149 2
private def z37 : Certificate := (decode 4096 0x1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf97f760f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef55555555555555555555555555555555574bfbb07bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f555555555555555555555555555555555582feec0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace7f76781ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1ef03cf781e079ef3c7bc1e3c78f78f3def5555555555555555555555563de0781e7bcf1ef078f1e3de3cf7bd55555555555555555555556780f03cf79e3de0f1e3c7bc7bd55555555555555555556001e7bcf1ef079eaaaaaaaaaab03c79e3de0f7aaaaaab1e3de1eaaaab3c3deb7bd55555555555555555555555).1
private def s38 : State := .scan 1721907369 3418030080 229 2
private def z38 : Certificate := (decode 4096 0x780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555555555555555555555555555dc7fbb3c780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd55555555555555555555555555555555555555555555555555555555555555555e47fbb078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e0f783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c00f07bcf1e1e3c79e3c3cf0f7aaaaaaaaaaaaaaaaaaaac783de78f01e3deaaac7bd555555555555555555555555555555555555).1
private def s39 : State := .scan 1721907369 3418030080 163 2
private def z39 : Certificate := (decode 4096 0xf1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab267fdd9e3c7bc1ef1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacabfdd9ef78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557c5feec0f7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d55555555555555555555555555555555555555555555555555555555555555555555555555555555a67fbb03cf7d5555555555555555).1
private def s40 : State := .scan 36636327 71208960 47 3
private def z40 : Certificate := (decode 4096 0x78f783def3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae10ffdd8f79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab357fdd8bfaaaaaaab81fdd8f1e7879ef3de3d803cf783c079ef3c078f07bcf1ef555555555555555555555621feec1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaac03fdd87bc1e3c78f78f3de0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f76f09fd555555555555555a9fbb1e1e7bcf79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555de7fbb3c01fd5555555555c9fbb78f797eaf0fdd9ef1e78f0f1faaaaaaab37d555555).1
private def s41 : State := .scan 1575362061 3133194240 397 2
private def z41 : Certificate := (decode 4096 0x78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bd555555555555555555555555555555555555555555555555555555581e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7bd55555555555555555555555555555555555555555555555555555803de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd55555555555555555555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e3c3cf79e07879e1e78f03de00f1e0f1e3def555555555555555555555555555555555678f03de781e1e7879e3c0f7803c7bd5555555555555555555555678f03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaab3c00f3c3cf1e07bc01eaaaaaaaaaaaaaaac0f0f3c781ef03d555555555556079e3c0f78f5555555556078f07aaaaacf00f5563d55555555555555555555555555555).1
private def s42 : State := .scan 1575362061 3133194240 353 2
private def z42 : Certificate := (decode 4096 0xf1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555d67fbb1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef555555555555555555555555555555555555555555555555555555555555555555555560f1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e1f55555555555).1
private def s43 : State := .scan 1575362061 3133194240 313 2
private def z43 : Certificate := (decode 4096 0x7bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555615feec0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb2ff76003cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555685feec780f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f3d555555555555555555555555555555555555555555555555555555555555555555555555555555555558e7fbb79f5555555555).1
private def s44 : State := .scan 1575362061 3133194240 271 2
private def z44 : Certificate := (decode 4096 0x78f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab607fdd83c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559f7fbb03cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d77fbb3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555569dfeec1e03cf7d5555555555).1
private def s45 : State := .scan 1575362061 3133194240 239 2
private def z45 : Certificate := (decode 4096 0x1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e00f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e33feec1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f007aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5a7fdd83c783c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa1ff763df55555555).1
private def s46 : State := .power 36636327 71208960 43 1 2
private def z46 : Certificate := (decode 4096 0xf781e079ef3c7bc1e3c78f78f3de0f01ef55555555555555555555555555568bfbb7bc1ef3de07878f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab523ff760780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae95ff763de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e000f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555632ffbb3c7d55555555555555633fbb).1
private def s47 : State := .scan 990171 1873920 37 4
private def z47 : Certificate := (decode 4096 0x3cf79e3c079eaaccfddbc1e79eaae8fdd9ef079eab7aaaaaaaaaaaccf78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaff7f7661fedfd559ebfb31e3c3cf78f3d555607eede0f78f5559e1eac7bd5555555559e3c1ef1eaae0fdd9bc9fd5555561fd678f0f1e7bdeaaab78f3de1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea3fdd8f3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef0f555555555555555555555555555555555555555555555555569bfbb3c7879ef3c78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd9e00f1ef07bc78f3c78f7bd5555555555555678f783c3c7aaacf555555555555555555555555bcbf555558f0fd5563c7d55555).1
private def s48 : State := .scan 1319897943 2558603520 67 3
private def z48 : Certificate := (decode 4096 0xf3de3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d5555555555555555555555555555555555619feec79e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555555555c07fbb3c7879ef3cf783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd9e00f1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaacf1ef07878f3deaaaac0f3deaab1ef55555555555555555555555563c7aacde3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef555555555555555555555555555555555555555568bfbb3c7879ef3c0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaab5bf767803c7bc1ef1e3cf7aaaaaaaaaab3c7bc1ef7aaaaaaaaaaaaaaaaaaaac79e3c3cf79e3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf0078f783deaaaaab3c7aaaaaaaaaaaaaab3c7879ef3cf6f55555555555).1
private def s49 : State := .scan 1135726137 2209703040 67 3
private def z49 : Certificate := (decode 4096 0x3de78f0f3de79e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd555555555555555555555555555555555555555555555c87fbb3c00781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555555555555574bfbb3c7bc1e79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555613fbb03cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bd555555555555555555555555555555583c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f3deaaaaaaaab3c0781eaaaaab01edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad8fdd83d647eecde3cf1e1e7bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca7f7678007bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaaaaba1fdd9e3de0f0f1e78f1ef07bcf78f555555555555563c1e3c7bc1ef7aaaaaaaacf3d5555555555555555555555678f0f3de78f0078f783def555555678f55555559e0f55555555555555).1
private def s50 : State := .scan 31941 58560 31 5
private def z50 : Certificate := (decode 4096 0xf1e7bc79ef3c7bc1e3c78f78f3de0f01e7bcf01e3cf55555555555555555555555555555566bfbb3c78f78bfaaaaaaab3de78f1ef07bc79ef555567879ef55583d6f55555555559bc7b31e1ef1e7aaad0fdd9bc9fd5555560f1ef07bc79eaaab3c3cf3d5558f7aaaaaaaab31e1e0f7bd5679edeaaab378f1e7ab378f3c7879ef3de787aaaaaaaaaab3cf55563deaaac3dbd66f3d6f5555555555583fab1e783cf78f3deaaaabf7dd8f0f1e7bc79e3c3cf55555555556f07bc3f57eecf3d555567bc1eb7aaaaaaaaab078f783de03cf7aaaccfddbd5559ef1ef5555555563c3c1ef07bd5bd555bd55bd5555566bf59e7ecdf555).1
private def s51 : State := .scan 926289 1756800 59 4
private def z51 : Certificate := (decode 4096 0xf78f3de3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555c0feec781e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb3c7879ef3c780f3cf5555556783d555555555555567bc7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaad2fdd9e3c3cf79e3c3d556f55555555560f1e1e7bcf7bd55555556f5555566f1e7bcf3de7bcf01e78f783def555555555555556e7eec1e1e7bcf79e03cf1ef5555555555555a9fbb3c7879ef7aaaaaaaab378f78f0f3de7bcf01e78f5555555555555627eec1e1e7bcf79e0f5555555555980f3de7bcf0f555555559878f66f555555563c1e1e7bcf7bd5555556603cf79ef555559bd5567aaaac03c7879ef3de783d5555555555679eaaac7bd559bc783c3cf7aaaaacc7aab3d558f55555).1
private def s52 : State := .scan 2046172401 3965097600 67 3
private def z52 : Certificate := (decode 4096 0x3cf7bc078f07bcf1e1e3c79e3c3cf0f07bc1ef55555555555555555555555555555dc7fbb1ef783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f55555555555555555555555555555555555555555555b6feecf1e1e7bcf3c7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f767803c7bc1ef1e3cf1e3def555555555555559e3de0f0f1ef555607ab7aaaaaaaaaaaaaaaaaaaaaaacf78f0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd55555555555555555555555555555555555555ecfeecf1e1e7bcf3c079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafdd9e00f1ef07bc78f7aaaaaaaaab3c7bc3d5555555555555555558f3c7879ef3c780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaacf0078f78f555567aaaaaaaaaaaaacf1e1e7bcf5555555555).1
private def s53 : State := .scan 39830427 77299200 79 3
private def z53 : Certificate := (decode 4096 0x1e07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f55555555555555555555555555555555555ecfeecc1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555555f8feecc3c1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaae07f766f3de0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9e03cf1ef07bc78f3c7aaaaaaaaaaab07bc1ef1e3cf7aaaaaaaaab31ef07bdedeaaaaaaaaaaaaaaaaaac1e1e7bcf3c079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafdd9e00f1ef07bc78f7aaaaaaaaab3c7bc3d5555555555555556603cf79e3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf0078f783deaaaaab3d55555555559878f3c780f3c7bc1ef555555555567807b7aaaaaaacde7bcf03d5556f55555555).1
private def s54 : State := .scan 39830427 77299200 71 3
private def z54 : Certificate := (decode 4096 0x7bc7879ef3c078f07bcf1ef555555555555555d47fbb3c7879ef3c7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555623fbb3c01e3de0f78f1e78f1ef07bcf781ef555555555555555555555678f783c3c79e7aaaaac0f3cf55560f7ab7aaaaaaaaaaaaaaaaaaaaaaab378f78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d555555555555555555555555555555555555555555555555555555fefeec79e3de0f1e3c7bc79ef0780f3de780f555555555555555555555555571bfbb30f3de0781e7bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe7f7661e0f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb379ef7bc1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaf07f76780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3de0f7bd555555555555555663de0f78f1e79eaaaab1e3cf5563dedeaaaaaaaaaaaaaaaaaaaaaab1f55).1
private def s55 : State := .scan 2668638609 5256345600 79 2
private def z55 : Certificate := (decode 4096 0x79e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555558e7fbb1e03c787aaaaaaaee3fdd9878f1e3de3cf783c079ef3c3d5555555555555555559efeecc3c3de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaabb9fdd9bcf7bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd9e03cf783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaad07f760f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555598f783de3c79e3c7bc1ef3deaaaaaaaaaaab1e3cf1e3de7aaaaaaac79e3c7bcf5555561eb31ef555555555555555555555555).1
private def s56 : State := .scan 39830427 77299200 59 3
private def z56 : Certificate := (decode 4096 0x1e79e3c3cf79e1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555601feecf007bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555555555560bfbb3c7bc1e78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef5555555555555555555555555555555763fbb03cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f03d55555559e03deaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae8fdd9bc79ef3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ca3feec3f5559f555).1
private def s57 : State := .scan 1557091809 3026966400 67 3
private def z57 : Certificate := (decode 4096 0xf1e78f0f3de78f79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1ef55555555555555555555555555555555555555555555557ebfbb3c00f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de7bd555555555555555555555555555555555556d3fbb3c7bc1e1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783de7bc0f03cf79e3def55555555555555555555563cf1e3de0f1ef1eaab3cf6f5555555555555555555555555555555647eec7b378f3c7879ef3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3cf555555555555555555555555555555555555f4feecf003de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f7678f783c3c79e3c7bc1ef3de07aaaaaaaaaaaaaaac0f3c78f783de7bc7aaaaaaaaaaaac79e3d55555555555555555555555563cf1e1e7bcf3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f767803c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaacf1ef07878f3c78f7bd55555556f555555555555555555678f0f3de78f0078f7aaadeaaaab3d55555555555).1
private def s58 : State := .scan 34272693 66758400 89 3
private def z58 : Certificate := (decode 4096 0x3cf79e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555693fbb3c03de0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaf07f7678f783c3c79e3c7bc1ef3def5555555555556079e3c7bc1ef3deaaaaaaaaaac1e3c7bdeaaaab3cf55555555555555555555661e3cf3de0f78f1e78f1ef07bcf781e079ef3c7bd5555555555555555555555555783fbb3c01e3de0f78f1e78f1ef07bcf7bd5555555555555555559e3de0f0f1e7bd555581e7bd5563deaaaaaaaaaaaaaaab379ef3c079e3de0f78f1e78f5555555555560f783de3c79e7aaaaaaaaaacc7bc1ef3d67aaaaaaaaaaab3c0783de0f7aaaaacc7bd5560f566f55555555555).1
private def s59 : State := .scan 34272693 66758400 79 3
private def z59 : Certificate := (decode 4096 0xf3c7878f1e3de3cf78f55555555fefeecde7bc0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555555572bfbb3c07bc78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555693fbb1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaab09fdd98f783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaac78f3c78f783de7bc0f03d5555555555555560f1ef07bcf7bd55555555981ef07bcf7aaaaaab31ef07bcf7bd567aaaaaaaaaaaaaaaaaaaaaaaaaaaaab07879ef3c7bc0f03cf79e3de0f1e3c7bc79ef0783d5555555555555555555555555560bfbb3c01e3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555598feecf1ef07878f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03deaaaaaaaaaaaaab078f1ef07bcf781eaaaaaaaaaaab3c78f79eaaaaaaaaaaaaaaaaaaaaaaaaacc7d55).1
private def s60 : State := .scan 2296270431 4539571200 127 2
private def z60 : Certificate := (decode 4096 0x1e7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555555641feec7df7f7663de0f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555555555555578bfbb1ef79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555555bcfeec783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555555acfeec7bc1ef3de07bd555555558cfeecc0f783de7bc0f555555555663de0f79ef03c0f3de78f783c78f1ef1ef55555555555555555555567bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaac003cf79e3de0f3d55555555556079e3c7bdeaaacf3d555555555555555555555555555).1
private def s61 : State := .scan 34272693 66758400 67 3
private def z61 : Certificate := (decode 4096 0xf3c3cf79ef1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae4bfdd9e01faaaaaaaaaad4fdd9ef1e1e7bcf03c7bd555609feecf00f3c7bc1e3c78f78f3de0f01e7bcf0f555555555555555555555555c6feecf1ef079ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f760f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d5555555555555555555555555555594feec1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555678f1ef078f781e079ef3c7bc1ef5555555555555559e03c0f3de78f7bd55555555556001e7bcf7aaaaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab13f766f1f555).1
private def s62 : State := .scan 1473725799 2937369600 691 2
private def z62 : Certificate := (decode 4096 0x3c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e00f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078781e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac79e03cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f555555555555555555555555555555555555555567879e001e07bc1ef3de0f01e7bcf01e7bcf3d555555555555555555555555560f03de0f1ef0780f3deaaaaaaaab3c0f01e7bd55555558f555555555555555555555555555555555555).1
private def s63 : State := .scan 1473725799 2937369600 613 2
private def z63 : Certificate := (decode 4096 0xf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c787bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555800f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bcf1e3c079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c787d5555555555555555555).1
private def s64 : State := .scan 1473725799 2937369600 541 2
private def z64 : Certificate := (decode 4096 0x3de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf71ff7603c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783def5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557d8ffbb078f1ef078f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad91ff760f1e3de079ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555555555555).1
private def s65 : State := .scan 1473725799 2937369600 457 2
private def z65 : Certificate := (decode 4096 0x7bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3def555555555555555555555555555555555555555555555555555555555555555555555555a4bfeecf79e0783c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad59ff76780783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc78f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555bd3feecf1e079e079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c93feec01f555555555555555555555).1
private def s66 : State := .scan 34272693 66758400 43 3
private def z66 : Certificate := (decode 4096 0x7bc079ef3c078f07bcf1e1e3c79e3c078f0f1e3c007bc7aaaaaaaaaaaaaaac90ffdd9e07bc1ef1e0f783de3c01e7bcf1e3c3c78f01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf7dff760f0f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae6dff760f78079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f55555555555555555555555555555555555555555555555555555555555555571affbb3c783f55555555555555555555555555555555555555555c47fbb3c78f7bcf01e78f783de1ef7c9feec3cf01e3deaaaaaaf63fdd9e3c7bc1e783c78f1ef1e7bc1e03cf79ef55555555555555555557dbfbb3cf1ef078f1e3de3cf783c07bd55555555555555555579bfbb003cf79e3de0f1e3c7bc79ef0783d555555555555555555555eafeec0f3c78f783c78f1ef1e7bc7aaaaaaaaaaaaaaacf1e078f1e3de3cf78f55555555555583c78f1e1e7bd5561edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2bf766f1f555555).1
private def s67 : State := .scan 926289 1756800 37 4
private def z67 : Certificate := (decode 4096 0x3cf79e3c7bc0f3d5767eecf783deadeaaaaaaaaaab33e7f567bc3de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f7678f1ef07f555555663c78f783de3cf55559e1eac7bd55555555599e079e3de0f78f1e78f1ef079e03cf79e03c783de7bd555555555555555c47fbb3c7bc1e03cf79e03c783def555555555555555555a87fbb0078f78f3de0f01e7bcf01e3c3d555555555555555555555807fbb03cf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaabadfdd9e3c0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaac1e3c78f0f3de0f01ef55555555560f783c07bd55555556781e0f5555587aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9bf7663cbf55559e3c1ef7ab83f766f0fd5555663c7d55555).1
private def s68 : State := .scan 28714959 56217600 127 3
private def z68 : Certificate := (decode 4096 0x1e3c7bc1ef3de07bd555555555753fbb31ef07bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555563c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555558f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaac3d663c7bc1e3de07aaaab3c3d5bd55555555555555555583de0f0f1e78f1ef07bcf78f55555555555556079e3c7bc1ef3def5555555555583c78f783de7bdeaaaaaaaaacf1e3de7aaaaaaaaaaaaab31ef07bc78f3c78f783de7bc7aaaaaaaaaaaac79e3c7bc1ef3def55555555563d98f5555563c79e3c7bc1ef7aaaaaaaac7b33d5558f3cf55bd555555555).1
private def s69 : State := .scan 28714959 56217600 101 3
private def z69 : Certificate := (decode 4096 0x1e7bcf01e78f783c781e7bcf1ef07bd55555555557cbfbb0f03c0f3de78f7bd555555555568bfbb0f79ef03c0f3de78f7bd5555555555556f3fbb3c78f783c7bc0f03d55555559e03c0f55555580f6f55555555555555555555555555559bcf79e03de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8dfdd879ef55dafeecc7bc1ef7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeec79e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca7f763cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f7bd5556607bdeaacc7bc1ef3de0781e7bcf1ef07bd555555555555556780f03cf79e3def5555555555580079ef3deaaaaab03deaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c07d555555).1
private def s70 : State := .scan 2268481761 4497408000 193 2
private def z70 : Certificate := (decode 4096 0x1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555555555555555555a87fbb3de7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555555641feec03c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555557bbfbb03cf1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3c3cf783c079ef3c078f07bcf1ef555555555555555555555560f783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef7aaaaaaaaaaaaaaaaac1e03cf1e1eaab3cf55555555555555555555555555555555).1
private def s71 : State := .scan 28714959 56217600 79 3
private def z71 : Certificate := (decode 4096 0x1e03cf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab443ff7678f783de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe6ff763c7bcf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555679feecf1e3de0f3f5555555555555555555637eec79e03cf1ef07bc78f3c78f783c3cf55aefeecf3de0f3d5556dbfbb01e7bcf1ef07bd5555555bafeec0f3c78f787aaaaacf1e7b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaababf7661ef3de780f3c7bc1ef1e1f7dfdd9e3c7bc1e0f03cf79e3de0f7aaaaaaaaaaaae97f76780f03cf79e3de1eaaaaaaaaaaaac003cf79e3def5555555581e78f7ab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8bf7661e7d55555).1
private def s72 : State := .scan 2096192007 4160102400 229 2
private def z72 : Certificate := (decode 4096 0x3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1ef55555555555555555555555555555555555555555555555555555555555555555791feecf1e3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad43fdd83c78f1e1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd555555555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e787bd5555555555555555555555559e00783de78f0f1e3cf1ef5555555555555558f07bcf1e0f6f55555555555555555555555555555555555).1
private def s73 : State := .scan 2096192007 4160102400 163 2
private def z73 : Certificate := (decode 4096 0x1e0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeb1ff7678f1ef07bc3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555685feecf78f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f3d555555555555555555555555555555555555555555555555555555555555555555555555555555555557d9feec01e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555555555555555555555555555555d27fbb03cf7d5555555555555555).1
private def s74 : State := .scan 1923902253 3822796800 283 2
private def z74 : Certificate := (decode 4096 0xf07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781ef555555555555555555555555555555555555555555555555555555555555555555555555556c9feec1e03cf1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bd55555555555555555555555555555555555555555555555555555555555555559e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783de78f01e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaab078f0f3c3c1ef07bc79e3c3cf79e07bd55555555555555555555555559e3c0f0f07bc1ef1e78f0f3deaaaaaaaaaaaaaaaacf007bc1ef1e78f0f7aaaaaaaaaaaab0781ef1eaaaac1ef3d55555555555555555555555555555555555555).1
private def s75 : State := .scan 1923902253 3822796800 229 2
private def z75 : Certificate := (decode 4096 0xf3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556cdfeecf1e783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8aff760f1e3c79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf4ff7607bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79ef55555555555555555555555555555555555555555555555555555555555555555555555555556a9feecf7d5555555555555).1
private def s76 : State := .scan 1923902253 3822796800 193 2
private def z76 : Certificate := (decode 4096 0x1ef3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac39ff767bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a93feec0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f03d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b43feec0f3df555555555).1
private def s77 : State := .scan 28714959 56217600 59 3
private def z77 : Certificate := (decode 4096 0x1e7bc1e3c78f78f3deaaaaaaaaaaaeb7f766f1e3c79e3c7bc1f7eaaaaaaaaabd1fdd9e0f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaba1fdd9bcf1ef07bde0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5d7fdd8f3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555572cffbb0fd55555555fdfbb1f55555).1
private def s78 : State := .scan 53628939 104002560 79 3
private def z78 : Certificate := (decode 4096 0x78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd981ef1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555557c3fbb30f03cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eecde7bcf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaaacf01e78f783de3c7bd55555555583de0f7bd5555598f79eaaaaaaaaaaaaaaab07879ef3c780f3c7bc1ef1e3cf3d5555555555555559e00f1ef07bd55555678f55555555555556603cf79e3c079e3de0f78f1eaaaaaaaaaaaaacf0078f7aaadeaaaaaaaaab30f1e78f01e78f7aaaaaaab3c0f5555559bcf79ef56f55555555).1
private def s79 : State := .scan 734643 1405440 71 4
private def z79 : Certificate := (decode 4096 0xf01e3c78f78f3de0f01e7bcf0f55555555555555555556bbfbb3c7879ef3c3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaaae07f767803c7bc1ef1e3cf1e3de0f7bd5555555555555555678f783c3c79ef5555607ab7aaaaaaaaaaaaaaaaaaaaab078f0f3de780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9e00f1ef07bc78f3deaaaaaaaaaacf1ef07bdeaaaaaaaaaaaaaaaaaacf1e1e7bcf1e0f5556f55555555559bc7d58f07879ef3c780f3c7bc1ef7aaaaaaaaaaacf0079eab7aaaaaaaaaaab301e7bcf1e03cf1ef55555556781eaaaaaaaab30f1e78f07aaab7aab379ef555555561eb31ef55555).1
private def s80 : State := .scan 49221081 95569920 79 3
private def z80 : Certificate := (decode 4096 0x1e0781e7bcf1ef078f1e3de3cf78f555555555555555555555d2feecc0f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd98780f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555555d0feecde7bde78f783de3c79e3c7bc1ef3de07bd555555555555555555555bdfbb3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaac1ef07bc78f3cf555555555598f783de3c7bd5559eaaaaaaaaaaaaaaaaaab07879ef3c1e78f783de3c79e3c7bc1ef3de3d555555555555555555557b7eecf0078f783de3c79e7aaaaaaaaaaacf1ef07bdeaaaaaaaaaaaaaaaaacc079ef3c780f3c7bc1ef1e3cf1e3def55555555555555555567803c7bc1ef7aaaaaab3c7bdeaaaaaaaaaaaab30f1e78f01e78f783def555555555559e00f3d56f55555559bcf79e03d55559ef555555555).1
private def s81 : State := .scan 49221081 95569920 71 3
private def z81 : Certificate := (decode 4096 0x7bc79e3c3cf79e1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3c00f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb3c7bc1e1e3cf1e3de0f7bd55555555556079e3c7bdeaaaaaac1e7aadeaaaaaaaaaaaaaaaaaaaaaaacde3de03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab88ff763c78f78f3de0f07aaaaaaaaaaabfdfdd9803cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaab95fdd987878f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaab89fdd9bcf78f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9e03cf1ef07bc78f3c78f783de7bc0f55555555555555555555583de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaab31ef07bc78f3c7aaaaab1e3cf1eaaab1e79eab1ecdeaaaaaaaaaaaaaaaaaaaaaaab1f55).1
private def s82 : State := .scan 2557292283 4976663040 73 3
private def z82 : Certificate := (decode 4096 0x3c79e3c3cf79e0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555eafeecf0078f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d55555555555555555555555555555555653fbb3c7bc1e1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bd55555555555555559e3c7bc1e3def559ef2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c3cf79e7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3cf55555555555555555555555555555555555633fbb3c00f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9e3de0f0f1e78f1ef07bcf781eaaaaaaaaaaaaaab1e0f1e3de0f79ef7aaaaaaaaab3c7aaaaaaaaaaaaaaaaaaaaaaab3c7879ef3c7803c7bc1ef1e3d55555555678f7bd55555556783d555555555555).1
private def s83 : State := .scan 1622826387 3172078080 79 3
private def z83 : Certificate := (decode 4096 0x7bcf79ef3c079e3de0f1ef1e7bc1e03cf79e03c7bd55555555555555555641feec783de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaeb7f7678f1ef078f781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaab03cf79e3c0f1e3c7bc79ef7aaaaaaaaaaac1e3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafcfdd9e3c3cf79e3c00f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd9e3de0f0f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f79ef03c0f3de7bd555555555555555555583c78f783de7bc0f03cf7aaaaaaaaaaaaaaaab3c78f783c7bdeab3de555555555555555555555559e00f1ef07878f3c78f783de7bc7aaaaaaaaaaaaab03cf1e3de0f79ef555555555560f1e3def555559e7aaaaaaaaaaacf1ef0780f3deaab0f6f55563d5555555555555555555).1
private def s84 : State := .scan 734643 1405440 47 4
private def z84 : Certificate := (decode 4096 0x3c78f78f1e78f783de3c79e3c7bc1ef3c7b04ff76000f3de79eaaaaaad23fdd81e7bcf1e1e3c7bc79ef0783d555555555555defeec1e3c78f0f3def55560f7bd5679edeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacefdd9ef7bcf01e78f783de1e1eabe4ff761e780f1ef5555557b1feecf1e3de0f3c1e3c78f78f3de0f01e7bcf3d55555555555555555557dbfbb3cf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaf37f7600f3de78f783c78f1ef1e7bc1e0f5555555555555555555559afeec0f3de78f03c78f1ef1e7bc7aaaaaaaaaaaac1e3c78f0f3deaab07bd59eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacafdd83faaaaaaaacc78f78f3c7879ef3c03cf79e03c7bd5555555555691feecf000f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaad57f7678f783c3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f761e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feec1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f3de78f7aaaaaaaaaaaacf01e079ef3deaaaaaaaab000f555bd555555555555555555555555555555557c7eecfbf55566f1e3f59f555555).1
private def s85 : State := .scan 31589649 61839360 127 3
private def z85 : Certificate := (decode 4096 0x783c7bc1ef3de07aaaaaaaaaabc9fdd98f783de3c79e3c7bc1ef3de0781e7bcf1ef07bd55555555555555555555555558f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaac79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaac3d663c7bc1e3de3d55679edeaaaaaaaaaaaaaaaaaac1ef07878f3c78f783de7bd555555555556079e3c7bc1ef7aaaaaaaaab078f1ef7aaaaacf1eaaaaaaaaaacc7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaab1e78f1ef07bcf7aaaaaaaaacf1eaaaaac78f3c78f7bd5555679eaaac7bdbd555555555).1
private def s86 : State := .scan 31589649 61839360 101 3
private def z86 : Certificate := (decode 4096 0x3cf79e03cf1ef0783c0f3de78f7aaaaaaaaae97f760f781e079ef3c7bd5555555555582feec0f79ef03c0f3de7bd55555555555673fbb3c78f783c7bc0f7aaaaacf01ef555607bd55555555555555555555555555566f3de780f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f555555555555555555555555555555555555555555555557ebfbb01eab55fdd98f783de3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd8f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f555555555555555555555555555555555793fbb1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555561eb31e3de0f1ef03c0f3de78f787aaaaaaaaaaaaaacf01e079ef3c7bdeaaaaaaaaaab000f3deaaaadeaaaaaaaaaaaaaaaaaaaaaaaaab3c07d555555).1
private def s87 : State := .scan 2495582271 4947148800 163 2
private def z87 : Certificate := (decode 4096 0xf3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555759feecf1e3de0f7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555556c1feecf1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef5555555555555555555555555555555555555555555555555555555c07fbb001e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1dfdd81e7bcf1e078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c78f0f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783def5555555555555555556781e03cf79e03c7bd555555555555560f01e78f3d56f55555555555555555555555555555555555555).1
private def s88 : State := .scan 31589649 61839360 79 3
private def z88 : Certificate := (decode 4096 0x3de03c78f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559bbfeecf1ef07bde3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacebfdd8f0fd555555555555f5fbb1ef3c079e3de0f78f1e78f1ef079e0f7aaafb7f7679e3de0f7aaaaaf37f7600f3de78f7bd5555566bfbb03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2bf7660f79ef3c079e3de0f78f079eaf77f7678f1ef0780f03cf79e3deaaaaaaaaabc5fdd9e03c0f3de78f7aaaaaaaaaab000f3deaaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0bf7661e7d55555).1
private def s89 : State := .scan 2306044377 4576112640 201 2
private def z89 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab04ff76079ef3c79e3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab60ff760f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d5555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1ef55555555555563c1ef3cf555555555555555555555555555555555555555).1
private def s90 : State := .scan 2306044377 4576112640 157 2
private def z90 : Certificate := (decode 4096 0xf3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac29ff763c78f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a23feecf1e3de0f79e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf73fdd9ef1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f5555555555555555555555555555555555555555555555555555555555555555555555555555555619feedf55555555555).1
private def s91 : State := .scan 2116506483 4205076480 277 2
private def z91 : Certificate := (decode 4096 0x1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac93fdd9e078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab04ff760f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef555555555555555555555555555555555555555555555555555555555559e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555558f07bcf1e1e079e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaab078f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaaacf1e078783de0f78f3c7bd55555555555559e00f783de3d555555583c0f7bd55583d55555555555555555555555555555555555555).1
private def s92 : State := .scan 2116506483 4205076480 199 2
private def z92 : Certificate := (decode 4096 0x1e0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6c7fdd8003c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf81ff76079ef3c783c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555897fbb078f1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de7bd5555555555555555555555555555555555555555555555555555555555555555555555555555729feec7d5555555555555555555).1
private def s93 : State := .scan 31589649 61839360 59 3
private def z93 : Certificate := (decode 4096 0x3cf1ef078f1ef5555555569bfbb378f78f1e78f1ef07bcf078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa9ff767dfaaaaaaaaaaaad47f767bc1ef1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555555590feecde78f783de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d4bfeec3f5555555fdfbb1f55555).1
private def s94 : State := .scan 1234934883 2421573120 109 3
private def z94 : Certificate := (decode 4096 0x1e03cf1ef078f1e3c7bc79ef0780f3de780f555555555555555555557bbfbb03de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaab2dfdd8f3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef0783d5555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaab03cf79e3c0f1e3c7bc7bd55555555583c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf0078f783c7bcf781e079ef3c7bc1e3c78f78f3de0f01ef555555555555555555555555555555dcfeec3c1ef3de0781e7bcf1ef078f1e3de3cf783c07bd5555555555555555555555555555555733fbb1e78f1ef078f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef079eaaaaaaaaaaaaab000f3de78f787aaaaaaaaab03deaaaaaaaaaaaaaaaaaaaaaaaacf1ef0780f3c78f783de7bc0f03cf79e3de0f3d5555555555555555555555558f3c78f783c7bc0f7aaaaacf01ef55561eaaaaaaaaaaaaab03cf1e3de0f1ef03d55559e1eacf5555555555563cf3d555555555555555).1
private def s95 : State := .scan 27181791 53406720 151 3
private def z95 : Certificate := (decode 4096 0x78f3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe5fdd8f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555555555555555a2feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc7bd55555555555555556079ef3c781ef555bd555555555555555555555563c79ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555555dcfeecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3deaaaaaaaaaaaaac0f3de78f3dbd5555555555555555555558f3c78f783c7bc0f03cf79e3de0f1e3c7bc7bd5555555555555555555559e03c0f3de78f783c78f7aaaaaaaaaaaaaaaab000f3de78f783cf5555555555581e7bcf3d5555555555555555559e3c7bc1e3c0781e7bd55555558007aaadeaaaab3c03dbd555bd555555555555).1
private def s96 : State := .scan 3452087457 6836060160 151 2
private def z96 : Certificate := (decode 4096 0x1e3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada3fdd8f7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf43fdd8f78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555681feecf1e3de0f3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555555558afeecf0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555555555555555574bfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555555555556079ef3c781e3c78f78f3de0f01ef5555555555555555583c78f1e1e7bdeaaac1ef7aacf79555555555555555555555555555555555).1
private def s97 : State := .scan 2962815219 5874739200 193 2
private def z97 : Certificate := (decode 4096 0x1e3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc3fdd9e79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d555555555555555555555555555555555555555555555555555555555555c87fbb01e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555555555555555555555555555555557fbfbb03cf79e3c0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d555555555555555555555555555555555555555555583c78f1e1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaab0780f3c780f55556783d555555555555555555555555555555555).1
private def s98 : State := .scan 27181791 53406720 109 3
private def z98 : Certificate := (decode 4096 0xf03de78f78f3de781ef1e00f55555555555555556fc7feecf1ef07bc79e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadbbfdd8f79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0783d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ad7fbb1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b17fbb3c78f783efd555555555555555555737eecf01e78f783cfd5555560f783de3c79e3c7bcf5555555555555663de0f7d5555555555).1
private def s99 : State := .scan 2147361489 4272537600 409 2
private def z99 : Certificate := (decode 4096 0xf783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0f55555555555555555555555555555555555555555555555555555555555555555555555560f03de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f03c3cf1e07bc01e3c1e3c7bc783c78f7bd55555555555555555555555555556781e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1ef55555555555555800783c78f7aaaaaaab00f1ef55556f55555555555555555555555555555555555).1
private def s100 : State := .scan 2147361489 4272537600 331 2
private def z100 : Certificate := (decode 4096 0x1e781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad9bfdd8f07bcf1e1e1e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f17fbb03cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e17fbb3c781e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f07878f55555555555555555555555555555555555555555555555555555555555555555555555555555556787d5555555555555555555).1
private def s101 : State := .scan 2147361489 4272537600 277 2
private def z101 : Certificate := (decode 4096 0xf79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555678ffbb3c78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb47fdd83c079e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555af7fbb3c07d5555555555555).1
private def s102 : State := .scan 1821179997 3631656960 661 2
private def z102 : Certificate := (decode 4096 0x1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace9ff7600f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6a7fdd9e3c01e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf3d555555555555555555555555555555555555555555555555560f007878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e1e079e1e3cf0f3c0783c0f783de7bc1e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e780f3c3cf01e0f03de0f79ef0780f3deaaaaaaaaaaaaaaaaaaaaaaaaaab07879e03c1e07bc1ef3de0f01ef55555555555555555555555567879e001e07bc1ef3de0f01ef5555555555555555583c0f783c7bc7aaacf3dbd555555555555555555555555555555555555555555).1
private def s103 : State := .scan 27181791 53406720 67 3
private def z103 : Certificate := (decode 4096 0x787bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f1e3cf555e3bfeec001e0f0f3c78f07aaaaaaaaaaaabe37fdd803cf0f07879e3c783d5555555555555555febfeec1e3c7bc3de0f01e7bcf01e7bcf003cf0f07879e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaace5ff760f1e3de0f01e0f03de0f79ef0780f3de780f3de7801e7878f55555555555555555555555555555555555555602ffbb01e780f0781ef07bcf783c079ef3c079ef3c00f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3e7fdd9e1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f555555555555555555555555555555555555555557dcffbb00f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d555555555555555555555555555555555555555555555fb3feec1ef3c78fbf55555555555555555555555555555555555555555555555555555555555555555555555555555555ca7fbb3de3de7bc0f03cf79e3c3cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1dff760f1e3c7879e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f78f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555764ffbb0fd555555555555555555557f3fbb0f783de7bc0f03cf79ef555555555555557d3fbb3078f3c78f783de7bc0f03d5555555555555555663fbb30f0f1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaafefdd9bcf7d5555555555).1
private def s104 : State := .scan 22773933 44974080 211 3
private def z104 : Certificate := (decode 4096 0x1e7bcf1e78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555555555555555555555681feec1e3c78f0f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e1e78783de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1ef555555555555555555567801e0f79e3c3c7aaaaaaaaaab1ef5555555555555555555555555555555581e7bcf1e078f1e3c3cf783c079ef3c078f07bcf1e1e3d555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f5555555555555555555555559e0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c7bd5555559e0f55555555555555555555560f1e3c781ef0780f3de780f1ef5555555555555556781e03cf79e03d5555555555560f01e7aaaaaaaaaac1e0780f3de787aaaaaaaaaab0781eaaaaaab3c0f03d55555bd555555555555555555).1
private def s105 : State := .scan 4532012667 8994816000 211 2
private def z105 : Certificate := (decode 4096 0x7bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79ef55555555555555555555555555555555555555555555555555555555555555555555555555555ca7fbb03cf79e3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb0ff760f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d555555555555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555559e00783de78f0f1e3cf1e7aaaaaaaaaaaaaaab1e0f79e3c3cf5555555555555555555555555555555555555555).1
private def s106 : State := .scan 4395369069 8724971520 211 2
private def z106 : Certificate := (decode 4096 0x78f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d5555555555555555555555555555555555555555555555555555555555555555555555555555555799feec0f3de78f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc8ff760f1e3c7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d55555555555555555555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d555555555555555555555555555555555555555555555560f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bd5555555555555555555555555555567801e0f79e3c3c78f3c7879e1ef555555555555555555558f07bcf1e1e07bd56f55555555555555555555555555555555555555555).1
private def s107 : State := .scan 3712151079 7375749120 277 2
private def z107 : Certificate := (decode 4096 0x7bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f7bd55555555555555555555555555555555555555555555555555555555555555555555555555558a7fbb3cf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac93fdd83c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d55555555555555555555555555555555555555555555555558f07bcf1e1e079e3c3cf0f07bc1ef1e78f0f3de781ef55555555555555555555555555583c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555559e3c0f0f07bc1ef1e78f0f7aaaaaaaaaaaaaaab3c01ef07bc79e3deaaaaaaaaaac1e07bc7aaaab07bcf5555555555555555555555555555555555555555).1
private def s108 : State := .scan 3712151079 7375749120 199 2
private def z108 : Certificate := (decode 4096 0x3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab427fdd80f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac21ff76079ef3c783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d97fbb078f1e3cf79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555669feec7d5555555555555555555).1
private def s109 : State := .scan 3575507481 7105904640 277 2
private def z109 : Certificate := (decode 4096 0x3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555b67fbb3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf3d55555555555555555555555555555555555555555555555555555555555555555555555555555555719feec1e03cf79e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783de78f0f03cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781ef55555555555555555583c0f78f3c7879ef3c3d555555555555583de0f1e1ef555559e3cf55555555555555555555555555555555555555555555).1
private def s110 : State := .scan 3575507481 7105904640 199 2
private def z110 : Certificate := (decode 4096 0x3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f03d55555555555555555555555555555555555555555555555555555555555555555555555555555557bcffbb003c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabec7fdd81e7bcf1e79ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555578dfeec1e3c78f3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555679feec7d5555555555555555555).1
private def s111 : State := .scan 3438863883 6836060160 313 2
private def z111 : Certificate := (decode 4096 0xf79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555669feecf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f79e3c3c0f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c01ef07bc79e3c3cf79e07879e1e78f3d555555555555555555555555560f03de3cf1e1e7bcf03c3cf3d55555555555555555583de0f1e1e7bcf03c3cf7aaaaaaaaaaaaab3c781ef3c3d55559e3c3d556f55555555555555555555555555555555555555).1
private def s112 : State := .scan 3438863883 6836060160 241 2
private def z112 : Certificate := (decode 4096 0xf7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab807fdd83c78f1e7bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555615feec0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c97fbb3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e17fbb0780f3df555555555555555555).1
private def s113 : State := .scan 22773933 44974080 151 3
private def z113 : Certificate := (decode 4096 0x1e78f1ef07bdfa43ff7679e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3def55555555555555555555555555555555555555756ffbb00f0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555c73feec0f3de78f5fd555555555555555555713fbb1e3cf1e3de0f3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf7bd5555555555555555555555555555555555555555555555555555555556eaffbb3e7f555555555563cf1e3de0f3c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad99ff7678feaaaaaaaab3cc78f783c79e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f17fbb05faaaab3c03f55581f555555555555555).1
private def s114 : State := .scan 2892289491 5756682240 457 2
private def z114 : Certificate := (decode 4096 0x1ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f3d5555555555555555555555555555555555555555555555555555555555555555559e3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d555555555555555555555555555555555555555555555555555555555555556781e07879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf5555555555555555555555555555555555555555555555556781e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f5555555555555555555555555555555555555555555678f03c00f1e0f1e3de3c1e3c7bc78f3de0783de7bd5555555555555555555555555555555800783c78f78f078f1ef1e3cf781ef555555555555555555555558078f1ef1e0f1e3de3c79ef03d5555555555555555555560f1e3de01e3c7bc78f7aaaaaaaaab078f5555555555555555555555555555555555).1
private def s115 : State := .scan 2892289491 5756682240 397 2
private def z115 : Certificate := (decode 4096 0x3de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556d5feecf07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555615feec1e07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf0f55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555583de0f1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e1f555555555555555).1
private def s116 : State := .scan 2892289491 5756682240 313 2
private def z116 : Certificate := (decode 4096 0x79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c78f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557e8ffbb3c0078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab487fdd8f07bcf1e1e0f03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557cdfeec1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555568dfeecf1e1f555555555555555555555).1
private def s117 : State := .scan 2482358697 4947148800 607 2
private def z117 : Certificate := (decode 4096 0xf3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd5555555555555555555555555555555555555555555555555555559ef001ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bcf1e3c079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03c78783c3c1e1e3c79e1e3cf0f3c0783cf555555555555555555555555555555559e3c01e1e0f0f1e3cf0f1e7879e03c1ef55555555555555555555555555583c01e1e3c79e1e3cf0f3c0787aaaaaaaaaaaaaaaaaaaaab078781e7878f3c3cf07aaaaaaaaaaaab07878f3c3cf0f55555555556780f3c3cf0f555555560f0f3c3d555556f55555555555555555555555555555555555555).1
private def s118 : State := .scan 2482358697 4947148800 499 2
private def z118 : Certificate := (decode 4096 0x1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf3d555555555555555555555555555555555555555555555555555555555555e13feecf1e079e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bd5555555555555555555555555555555555555555555555555555555555555555555c63feec003c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae91ff76078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad11ff760f1e3de01e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef1f555555555555555555555555555).1
private def s119 : State := .scan 22773933 44974080 109 3
private def z119 : Certificate := (decode 4096 0x7bc1e03cf79e03c783de78f0f1e3cf1e1e783cf0f07879e3c7bd55555555555646ffbb079e7bcf01e7bcf003cf0f07879e3deaaaaaaaaaaaaaaaaaaaaaaab957fdd83de01e07bc1ef3de0f01e7bcf01e7bcf003cf0f0787bd5555555555555555555555555555555555555c8bfeecf1e079e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd9ff76783c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d5555555555555555555555555555555555555555555555555f33feecf03c079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb27fdd9e2fd55555555555555555555555555555555555555555555555555555661feecf01e3c0f3de78f783c78f1e079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8d7fdd807bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783def5555555555555555555555555555555555555555555555555555555752ffbb3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaef9ff760f01e79faaaaaaaaaaaaaaaaaaaaaaaaaab65fdd9e3de0f7d5555555555).1
private def s120 : State := .power 31941 58560 23 1 4
private def z120 : Certificate := (decode 4096 0x1e3de3cf7aaaaac7bc79ef3def5555767eec78f3de3cf1e1e7bcf79eaaaaaaaaaaaaddf767bcf1ef1e7bc79e3c3cf79e7b7aaaaaaaaaaaaaaac5f7678f1ef07879e3c3cf79ef7aaaaaaaaab078f0f3de7bcf1eaaaaaaaaab3c7879ef3cf6f555555555559e078f0f3de7bcf07aaaaaaaaaaacf1e1e7bcf5555555560f3d56f55555555555555663def3c7879ef3e7f55555556c7eec7bde3cf78f3d5555566fbb33de0feaaf5f7679e3de3c1e079ef3c7bc1e3c78f78f3de3d55555555555555555555592feecf7bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bcf555555555555555555555555555555584feec7bc1ef1e3cf1e3de0f79ef03c0f3de78f783c78f1e0f07aaaadc3fdd87bc7aaf43fdd9e1eadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac87f7678f0f3de7dfaaaaaaaaaaaaaab17dd9878f78f3def5555557cfbb378f0fd556cfbb3eaaaaab).1
private def s121 : State := .scan 606879 1171200 101 4
private def z121 : Certificate := (decode 4096 0x3cf1e00f1ef07bc78f3c78f783def5555555555555555583de0f78f1e78f1ef7aaaaaaaaaaaaac3c1ef1e3cf3d55555555bc0f1e3cf7aaaaade07bd56f555555555555678007bc1ef1e3d555555561e0f7bd5556f0f5555583def5563deaaaaaaaaade7bcf01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaac1ef07bc78f3deaaaaaaaaacc7bc1ef1e3d5bd5555555555559e03c1ef07bc78f5555555598f7bd55583d59bd555555563c7803c7bc1ef1e3cf1e3def555555555555559e3de0f79eaaaaaaaaaaacf0078f7bd555bd55555599ef3c0783de0f7aaaaac7bc1ef555558f7bd6f55581edeab7b7aaaaaacf01ef65555555).1
private def s122 : State := .scan 4807088559 9382483200 101 3
private def z122 : Certificate := (decode 4096 0xf3c1ef3de0781e7bd55555555557b3fbb3c03de3c79e3c7bc1ef3de07bd555555555555555723fbb3c7bc1ef03cf1e3de0f79ef7aaaaaaaaaaac1e3c7bc1ef3def555555555678f555555555555555555bcf1e00f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaad07f760f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaac3c1ef1e3cf1e3de0f79ef03d555555555555555555bc0f1e3cf1e3de0f79ef7aaaaaaaaaaaaade079e3c7bdeaaaaaac1e3c7bdeaaaab3c7aaaaaaaaaaaaaaaacf000f783de3c79e3c7bdeaaaaaaaaaaaab0f07bc78f3cf555555556f03c78f3deaaaab781ef558f7aaaaaaaaab07bc1ef03d5bd55555561e0f79eaaaade0f555555555555).1
private def s123 : State := .scan 47943441 93696000 109 3
private def z123 : Certificate := (decode 4096 0xf3c01e3c7bc1ef7aaaaaaab89fddbcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd83cf1e3def555555b8feede3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bd5555555555555555555555555555555d8feec7bde3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f76f07bc78f3c78f783de7bc0f03cf79e3def555555555555555555555556f03deab31e78f1ef07bcf781e07aaaaaaaaaaaaaaacf1e3de0f79ef03d5555555558f781e7bd567b7aaaaaaaaaaaaaaaaaaaaab3c01e3de0f78f07bd5bd55555555583de0f78f1e79eaaaaaaaaab1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaade0f78f1e78f1ef07bcf7bd5555555555556f1e3cf1e3def555559e3d5555555555581e0f78f1e79eaaaaaaaade078f1e7bd55556f1e3deaaaaaaaac7bc1ef1e3cf3d56f5555555563de0f78f1e79eab7aaaaaaade0f78f1ef5555bd5555555555).1
private def s124 : State := .scan 47943441 93696000 101 3
private def z124 : Certificate := (decode 4096 0x3cf79e00f79ef03deaaaaabb9fdd8f07bcf781ef55555555ccfeec1e3de0f79ef03d555555555653fbb780f1e78f1ef07bcf78f555555555555663fbb78f078f1ef07bcf7bd5555555559e07bc1ef7aaaaab1ef3d555555555555555555556f3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef55555555555555555555555555555555555555555555555555558efeecf01e1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd9fdd8f783de7bd5555633fbb31ef07bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03deaaaab3c07aaacf555555555555555555555555563de780783de7bc0f7aaaaaaaae67f7678f783de3c1e3c7bc1ef3deaaaaaaaab3c7aaaaaaaaaaaaaaaaab33df55).1
private def s125 : State := .scan 44302167 86668800 127 3
private def z125 : Certificate := (decode 4096 0x1e3de0f781e79eaaac1ef56f55555555560f1e79eaaaaf47f76f1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab51fdd8f0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb783de3c79e3c7bc1ef3de0781e7bd55555555555555555556f03d58f3c78f783de7bc0f7aaaaaaaaaaaaaac79e3c7bc1ef3de07bd5555555555559e3c7bc1ef3de3d555555563de7aaaaaaaaaaaaaab003de3c79e7aaaaaaaba1fddbc0f1e3cf7aaaaade079ef55583deacf5555555558f783de3c79e3c7bc1ef3de07bd555555555555563cf1e3de0f79ef1eaaaaaaaaaacf1eaaaaaaaaaac7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaab1e78f1ef07bcf7aaaaaaaaacf1eaaaaaaaab783de3c79e3c7bdeaaaaaac79e7aadeaaab78f1e79eab3cf55560f5bd555555555).1
private def s126 : State := .scan 4828936203 9533568000 127 2
private def z126 : Certificate := (decode 4096 0x7bda2feedef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555555555555555c2feec3de7bd55dcfeec7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab39fdd8f3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f76f079e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555555f8feede079ef5558f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaab1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaacf1e3de0f79ef03c0f3de78f7bd555555555555555558f781e7bc0f03d555555563de0781eaaaaaaacf01ef555607bd555555555555555555555).1
private def s127 : State := .power 44302167 86668800 101 1 2
private def z127 : Certificate := (decode 4096 0x79ef3c0787bb5fdd81ef56cbfbb7803de7bc0f5555557b3fbb7878f783de7bc0f555555555753fbb0f1e3de0f79ef1eaaaaaaaaad27f76781ef07bcf7bd55555563de07bd6f55555555555555555555555bcf783c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1ef5555555555555555555555555555555555555555555555555555555555555555555555555827fbb3c07bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555555555555555555555555571bfbb3c7bc1ef1e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d55555555555555555555555555555555653fbb1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d55555555555555555555555555555558f663c7bc1e3de0781e7bcf1ef07bd555555555555556780f03cf79e3def5555555555580079ef3deaaaaab03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab).1
private def s128 : State := .scan 3499871193 6933504000 193 2
private def z128 : Certificate := (decode 4096 0x1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfdd9e79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab75fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1ef5555555555555555555555555555555555555555556079e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf0f078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaac0f1e3c7bc79ef0780f3de780f1ef55555555555555555555555560f03c7bc79ef0780f3de787aaaaaaaaaaaaaaaaac0f78f3de0f01e7bcf7aaaaaaaaaaaaaac7879ef0780f7aaaaaaaaab07bc1e0f55555563c1e0f5555560783d55556f55555555555555555555555).1
private def s129 : State := .scan 3499871193 6933504000 137 2
private def z129 : Certificate := (decode 4096 0x3cf0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7aff76f078f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0cff76f1e3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab48ff7678f3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab20ff763de0f78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd55555555555555555555555555555555555555555555555555e6feedf55555555555555).1
private def s130 : State := .scan 44302167 86668800 79 3
private def z130 : Certificate := (decode 4096 0x3cf79e03de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf51ff767803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555740ffbb07f55555555e5fbb3c0f3de7bcf01e78f783de0f7afd7f7601eab55fdd9e1e07bd555a2feec7bc0f3de07aaaaac7bc0f55556780f55587aaaaaaaaaaaaaaaaaaaaaaaaaaaabb3f76607bcf79e03cf1ef07bc0f79ef03deaaaaaace7f761ef07bcf781eaaaaaaab19fdd9e3c7bc1ef3de555555555555555555555555559afc7bcf00fbafeecf1ef07bc3c78f783de7bc7aaaaaaaaab49fdd83c78f783de7bdeaaaaaaaaacf1e3de7aaaaaaaaaaaaaaaaaaaab33de7807eaaaacf01f555555555555).1
private def s131 : State := .scan 606879 1171200 73 4
private def z131 : Certificate := (decode 4096 0xf79e03cf1ef07bc78f3c78f783cff6feecf3def37f7600f3deaacd7f7607bd5555555555555555555555555555595fbb3c7879ef3c7800781e7bcf1ef0f5555555555564bfbb3c7bc1ef03cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaab078f1ef07bcf781e07aaaaaaaaaaaaaaacf1e3de0f1ef03d55559e03d5561eaaaaaaaaaaaaaaaaaaaaaaaacf0078f783de079e3c7bc1ef3de07bd555555555555560f1e3de0f79ef03d55555555555678f1ef079edeaaaaaaaaaaaaaaaab3c7bc1ef00f3d56f55bd55555555555555555555583fab1e780f3de7bcf01e1ef5d6feec1e7bcf7aaabb5fddbc07bc0f03d55555560bfbb78f03de0f79ef03deaaaaaaaaada7f76781ef07bcf781ef55555555558f781e7bc7aaab1ef1eaab3cf67aaaaaaaaaaaaaaaaaaaaaaaaaaaab303de7bcf001e07aaaaba5fdd9e3de0f78f078f1ef07bcf78f5555555555678f1ef3d55555555555555555555566bf555556780f1faaacc0f79e3c01e3de0f78f1e78f1ef07bcf7bd5555555555555555559e3de0f781e7bd5560f7ab7aaaaaaaaaaaaaacf0078f783def5555556f5555555599f5555555).1
private def s132 : State := .scan 3059277039 5988345600 127 3
private def z132 : Certificate := (decode 4096 0x1e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaab89fdd878f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaec7f76f03c78f3c78f783de7bc0f03d555555555555555555bc0f3c78f783de7bc0f7aaaaaaaaaaaaaac1e3c7bc1ef3de07bd5555555555559e07bc1ef3de07aaaaaaaaab1ef03cf78f55563def559e7b2aaaaaaaaaaaaaaaaab07bc1ef03cf1e3de0f79ef03deaaaaaaaaaaaaab078f1ef07bcf781ef555555555555678f1ef078f7ab3d55555555555555558783de079e3c7bc1ef3de07bd555555555555560f1e3de0f79ef03d55555555555678f1ef3d555555555556f03c0f3c78f783de7bc7aaaaaaaaaaaac1e3c7bc1ef3deaaaaaaaab3c7aaaaaade01e3c7bdeaaaab3c7aaaac1e3d55bd555555555).1
private def s133 : State := .scan 3059277039 5988345600 79 3
private def z133 : Certificate := (decode 4096 0x780f3c7bc1ef1e3cf1e3de0f79ef03c0f3def555555555555555555555555555557d7eecf1e1e3cf79e03cf1ef07bc1ef3de0781e7bcf1ef5555555555555dcfeec3c1ef3de0781e7bcf1ef555555555555555ccfeecf1e3de0f1ef03c0f55555556780f7aaab01edeaaaaaaaaaaaaaaaaaaaaaaaaaaab79e3c01e7bcf1ef07bd555555576bfbb0f03cf79e3de0f7aaaaaaaaaaaf97f761ef03c0f3de78f787aaaaaaaaaaaaae17f76f01ef07bcf781e079ef3c7bd5555555555555557d3fbb7878f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaab49fdd83c78f783de7bc0f03cf7aaaaaaaaaaaaaaaab3c0f783de7bc0f03d5555555555558f781e7bc0f7aaaaab1ef03deaaaab3c07aaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaacf01f555555555555).1
private def s134 : State := .scan 40660893 79641600 131 3
private def z134 : Certificate := (decode 4096 0x1ef27f76f00f1e79eaaaaf47f76f03cf3d55583deacf3d55555555563de0f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaab1e78f1ef07bcf781e079ef3c7bc3d5555555555555555555559e3c7bc1e3de07bd55556780f5559eaaaaaaaaaaaaaaaaab1ef07bc78f3c78f783de7bc0f03cf79e3def55555555555555555555563cf1e3de0f79ef03c0f3de7bd55555555555555555678f1ef078f78f5559e7b7aaaaaaaaaaaaaaaade0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaab1e78f1ef07bcf781ef555555555555678f1ef3d555555556f1e3cf1e3de0f79ef1eaaaaaaaaaacf03de0f79ef5555556f555560f03def556f5559e3d5555555555).1
private def s135 : State := .scan 40660893 79641600 125 3
private def z135 : Certificate := (decode 4096 0x3c7bc1ef03cf3d55583cf559e7aaaaaaaaaaacf0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d555555555555555555555555555555555555ecfeec78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fddbc1e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f76f03cf7aaac79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaac79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaab3c78f783de7bc0f03cf79e3def5555555555555555563de079ef03c0f555555558f781e07aaaaaaab3c07bd55581ef55555555555555555555567d5).1
private def s136 : State := .scan 4432037337 8760576000 137 2
private def z136 : Certificate := (decode 4096 0x3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555555555555555555fafeede0f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555555555555555a2feede3c3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555557b3fbb1ef783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f7678f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1ef03cf781e079ef3c7bc1e3c7bd5555555555555555558f781e079ef3c7bc1e3c7bd555555555555555556780f03cf79e3de0f3d55555555555556001e7bcf1ef07bd555555555581e78f1ef555bd55555555555555555555555).1
private def s137 : State := .scan 4106750193 8123443200 109 2
private def z137 : Certificate := (decode 4096 0x1e03c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf81ff76780f3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab38ff7678f783de3c1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555556abfbb1e1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555555d2feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf78f55555555555555555555556001e7bcf1ef078f1e3de3cf7bd55555555555555555581e78f1ef078f1ef5555555559e3c0f3d555bd555555555555555555555555555555555).1
private def s138 : State := .scan 40660893 79641600 89 3
private def z138 : Certificate := (decode 4096 0x3de780f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaaaaaabcbf76607bcf79e03cf1ef07bc78f3c78f783de79edeaaaaaaaaaaaaaaaaaaaaaaaaab31e7bcf01e78f783de3c1ef97f76783de07aaaac17f763de079ef7aab1ef7aacf795555555555555555555555556f3efd563de780f3c7bc1ef0f8afeec01eaaf17f7678f1ef078f7ab3d5555555555555555555555599ef3c07bc78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff7f76783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd55555555555555555555555555555555555555555555555555563bfbb0fd5555556781f555555555).1
private def s139 : State := .scan 3212210547 6371328000 239 2
private def z139 : Certificate := (decode 4096 0x78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac77f76078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e078f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef5555555555555555555555555555555555555555581ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555563c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaab03c079ef3c078f07bcf1e1e3c7bd55555555555555555555555583c079e3c078f07bcf7aaaaaaaaaab0078f07bcf7aaaaaaaaab003c3d555bd55555555555555555555555).1
private def s140 : State := .scan 3212210547 6371328000 181 2
private def z140 : Certificate := (decode 4096 0x3c1e1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae13fddbc078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade3fdd9e3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe8ff7603de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d55555555555555555555555555555555555555555555555555555555555557a1feec0f3c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d5555555555555555555555555555555555555555555555555555556fbfbb3c7d55555555555555).1
private def s141 : State := .scan 3212210547 6371328000 137 2
private def z141 : Certificate := (decode 4096 0xf3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab677fddbc1e0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555758ffbb78f1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555937fbb3c79e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab22ff763df55555555555).1
private def s142 : State := .scan 2968245189 5893478400 277 2
private def z142 : Certificate := (decode 4096 0x1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef555555555555555555555555555555555555600f1e0f79e3c3c78f3c7879e1e0f783de3cf1ef555555555555555555555555555555555600783de78f0f1e3cf1e1e78783de0f7bd555555555555555555555555563c0f3c7878f1e78f0f3c3c1ef5555555555555555556f07878f1e78f0f3c3c7aaaaaaaaaaaaaaab1e03c79e3c3cf3d55555555581e78f0f3deaaaaaaac783cf5563cf55555555555555555555555555555).1
private def s143 : State := .scan 2968245189 5893478400 229 2
private def z143 : Certificate := (decode 4096 0xf79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad53fdd9e01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac13fdd8078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade3fdd83c00f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd55555555555555555555555555555555555555555555555555555555555555555691feec0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf0ff763c7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555555555555555555a87fbb1f555555555555).1
private def s144 : State := .scan 2968245189 5893478400 191 2
private def z144 : Certificate := (decode 4096 0x79e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabceff76f1e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab36ff7679e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacebfdd803cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e17fbb03cf7d555555555).1
private def s145 : State := .scan 606879 1171200 67 4
private def z145 : Certificate := (decode 4096 0x3cf7bc78f3c78f783de7bc0f03d555555555555555555c8feecde0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaba1fddbc1ef1e79ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb83ff763c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fabfeecf1e079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab527fdd8f784feaaaaaaaaaaaab21fdd8f0f3c1fd5557b7eecf2fd555559ef79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaaadefdd87eab37d5).1
private def s146 : State := .scan 35805861 70272000 127 3
private def z146 : Certificate := (decode 4096 0x79e3de0f78f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab95fdd8f0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555555555592feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaab03cf1e3de0f3d5555559e3c0f3d555bd555555555555555555555555555560f783de3c79e7aaaaaaaaaacc7bc1ef1e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bd55555555555555555555555555555678f1ef078f781e079ef3c7bd555555555556780f03cf79ef5555555558007aaadeaaaaaaaaaaaaab1e78f1ef078f781e079ef5555555559e03c0f55555580f6f555555555555678f1ef078f7956f55555555555555555).1
private def s147 : State := .scan 3902838849 7729920000 157 2
private def z147 : Certificate := (decode 4096 0x1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad23fdd8f3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf55555555555555555555555555555555555555555555555555555555555621feecf1e3de0f0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f7679e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac57f76001e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef55555555555555555555555555555555555556079e3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078f1e3de3cf783c079ef3c3d5555555555555555555560f1e3c7879ef1eaaaac1ef1eaab3cf6f55555555555555555555555555555555).1
private def s148 : State := .scan 2828663019 5621760000 283 2
private def z148 : Certificate := (decode 4096 0xf1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf33fdd83c079e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf8ff767801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f79e3c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d55555555555555555555555555555555555556079e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555558f3c781e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781ef55555555555555555583c0f78f3c7879ef3c3d555555555555583de0f1e1e7bd55555678f3d555555555555555555555555555555555555555555).1
private def s149 : State := .scan 2828663019 5621760000 229 2
private def z149 : Certificate := (decode 4096 0x3de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c787bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557fdfeecf1e79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab66ff760f1e3c78f1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaef3fdd83c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555639feecf7d5555555555555).1
private def s150 : State := .scan 35805861 70272000 79 3
private def z150 : Certificate := (decode 4096 0x3c79e3c7bc1ef3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1ef555555555555555555555555555555555555555555555555555555555555555555555555555556daffbb3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c0bfeec00f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555678ffbb03cfbf555555555555555556e3fbb3c0f783de3c79e3c7bc1ef3de3d55555555555555555703fbb30f1e03cf1ef07bc78f3c78f783def555555555555555555557d7eecde7bcf01e00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae81ff7678f783de1faaaaaaaaaaaacf01f555555555555).1
private def s151 : State := .scan 2613827853 5200128000 409 2
private def z151 : Certificate := (decode 4096 0x1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d5555555555555555555555555555555555555555555555555555555555555555560f03de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd555555555555555555555555555555555555555555555555555555555583de0f1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555678f03de781e1e7879e3c0f7803c783c78f78f078f1ef1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f03c3cf1e07bc01e3c1e3c7bc783deaaaaaaaaaaaaaaaaaaaaaaaaacf03c781ef0078f078f1ef1ef555555555555555555559e3c0f003c783deaaaaaaaab000f7aacf5555555555555555555555555555555555).1
private def s152 : State := .scan 2613827853 5200128000 331 2
private def z152 : Certificate := (decode 4096 0x3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacebfdd8f07bcf1e01e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab42ff7607879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff3fdd8f3c781e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f55555555555555555555555555555555555555555555555555555555555555555555555556787d5555555555555555555).1
private def s153 : State := .scan 2613827853 5200128000 271 2
private def z153 : Certificate := (decode 4096 0x783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f007bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555558e3feec1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab947fdd9e78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559c3feec1e03cf3c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556edfeecf01f555555555555555).1
private def s154 : State := .scan 2398992687 4778496000 547 2
private def z154 : Certificate := (decode 4096 0x78f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07bd555555555555555555555555555555555555555555555555555555555555555555555555555560f1e3de01e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f7bd555555555555555555555555555555555555555555555555555555555555560f1e3de3c1ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e783d5555555555555555555555555555555555555555559e03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab001ef3c78f781e78f0f078783c3c78f3c3c79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef3c78f01e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaab00f1e1e0f0f07878f1ef555555555555555559e3c01e1e0f0f7aaaaaaaaab0780f56f55555555555555555555555555555555555555555).1
private def s155 : State := .scan 2398992687 4778496000 487 2
private def z155 : Certificate := (decode 4096 0x79e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556ddfeecf03c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3cf55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555800783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1f555555555555555).1
private def s156 : State := .scan 2398992687 4778496000 421 2
private def z156 : Certificate := (decode 4096 0x1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555748ffbb07bc3c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555750ffbb3c7801e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f0787bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555620ffbb3cf0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab207fdd9e0787d5555555555555555).1
private def s157 : State := .scan 2398992687 4778496000 313 2
private def z157 : Certificate := (decode 4096 0x3cf003c079e3c7878f03cf1ef07bdeaaaaaaaaaaaaaaaaaaaaae6dff763c1ef3c781e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c3d5555555555555555555555555555555555555555555555555555555555555555571cffbb0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad99ff763cf1e0f3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab027fdd9e07bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4c7fdd83df555555555555555555555555555).1
private def s158 : State := .scan 2112545799 4147219200 137 3
private def z158 : Certificate := (decode 4096 0xf07bc01e079ef3c7bc3d5555555555578bfbb0f3de0781e7bcf1ef7aaaaaaaaaaaabf9fdd9e3c7bc1e3de0781e7bd555555556780f03d55555603dbd5555555555555555556f03c3c1ef3de0781e7bcf1ef555555555555555ccfeec3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaba9fdd9e3c7bc1e3de07bd55556780f7aaab03deaaaaaaaaaaaaaaab78078f1ef07bcf781e079ef55555555555555556781ef07bcf781e07aaaaaaaaaaaab1ef03cf781ef5555563de07bd55556780f55581ef5555555555555583c0f783de7bc0f03d5555555555558f781e7bc0f7aaaaab1ef03d55559e03d5561eaaaaaaaaaab3c0f783c7bc0f55556787ab3d55555558f7807bdeab3cf6f5563def55bd55555555555555).1
private def s159 : State := .scan 2112545799 4147219200 109 3
private def z159 : Certificate := (decode 4096 0x3c079e3de0f78f1e78f1ef00f783deaaaacb7f7678f787aaaaf37f7678f79e3def55557ebfbb000f3de78f7aaaaaaab03cf7bd5555555555555555555555555555559e00f1ef00f3d56bbfbb787bcf1ef07bd55555586feec03cf79e3de0f7aaaaaaaaab55fdd9e00f03cf79e3def555555555578bfbb1ef03cf781e079ef3deaaaaaaaaaab1ef03c0f3de7bd55555555559e03c0f3deaaaaaaac003d5567aaaaaaaaaaaaaaaaaaaaaac1ef07bc03cf79e3de0f7aaaaaaaaab55fdd80f03cf79e3de1eaaaaaaaaaaba5fdd9e3c7bc1e3de0781e7bd555555556780f03cf7aaaaaaab000f5559eaaaaaaaaaaaaaaaaaaaab1f5555555).1
private def s160 : State := .scan 28523313 56217600 193 3
private def z160 : Certificate := (decode 4096 0xf1ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf5fdd80079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555559e3c0f1e3c7bc79ef0780f3de780f1ef55555555555555555555555560f1e3c7879ef0780f7aaaaaaaaab07bc1e0f5555556781e0f55555bd5555555555555555555555678003cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaac1e3c78f0f3de0f07aaaaaaaac1ef1eaab3c3d5bd55555555555555555555580079e3c7bc1e3c78f78f3de0f01e7bcf0f5555555555555555555555559e3c0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaac1e3c78f0f3def55560f7bd567bcaaaaaaaaaaaaaaaaaac0f3c78f03c78f1ef1e7bc7aaaaaaaaaaaac1e3c79eaaaaaaaaacf1e078f5555bd555555555555).1
private def s161 : State := .scan 4649300019 9219686400 199 2
private def z161 : Certificate := (decode 4096 0xf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f5555555555555555555555555555555555555555555555555555555555555555d87fbb007bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf03fdd81e79e0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d5555555555555555555555555555555555555555555555555f6feecf1e078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555555555555555555555560f1e3c7879ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c787bd55555555555555555555583c079e3c078f7aaaaaab3c07bd555555555555555555555555555555555).1
private def s162 : State := .scan 4478160141 8882380800 199 2
private def z162 : Certificate := (decode 4096 0x3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc7bd55555555555555555555555555555555555555555555555555555555555555555555f47fbb01ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd0ff76079e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7dfdd9e3c0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d555555555555555555555555555555555555555555555555583c78f1e1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd5555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7bd5555555555555555555555555560f01e7bcf003c3d555bd555555555555555555555555555555555).1
private def s163 : State := .scan 3622460751 7195852800 277 2
private def z163 : Certificate := (decode 4096 0xf3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf63fdd9e79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac63fdd83c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef555555555555555555555555555555555555555563c1ef3c780f1e78f0f3c3c1ef07bc79e3c3deaaaaaaaaaaaaaaaaaaaaaab03cf1e1e78783de0f78f3c7bd55555555555555555558f3c781e1e0f783def55555555567803de1eaaaab0f55555555555555555555555555555555555).1
private def s164 : State := .scan 3622460751 7195852800 211 2
private def z164 : Certificate := (decode 4096 0x1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555571dfeec0f3c0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e783d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555665feecf1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555ee7fbb078f1e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3d5555555555555555555555555555555555555555555555555555555555555555555555557f1feec7d5555555555555555).1
private def s165 : State := .scan 28523313 56217600 127 3
private def z165 : Certificate := (decode 4096 0x3cf78f1e78f1ef078f781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555698ffbb3c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f43feec03faaaaaaaaaaaaaaaac47f7607bc78f3deaaaaaad87f7663de0f78f1ef79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae9bfdd9e3c7bc1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd5555555555555555555555555555555555555555555555555555555555555555555555fc7fbb3efd55555555558f3c78f783c0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab28ff7679faaaaaaaaacf1e3de0f7d5555555555555555).1
private def s166 : State := .scan 3109041117 6183936000 373 2
private def z166 : Certificate := (decode 4096 0xf3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e78f03c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd555555555555555555555555555555555555555555555555555555555567803de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bd555555555555555555555555555555555555555555555555555583c0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd55555555555555555555555555555555555555555555583de0f1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781ef3c0f0f3c3cf1e07bc01e3c1e3c7bd55555555555555555555555555559e3c0f0f3c3cf1e07bc01e3c1e3deaaaaaaaaaaaaaaaaaaaaaaaaacf03c0f0f3c781ef007bd55555555555556781e3c0f7803d55555555559e3c0f5555555555555555555555555555555555555).1
private def s167 : State := .scan 3109041117 6183936000 283 2
private def z167 : Certificate := (decode 4096 0x3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ef7fbb0780f3cf1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafabfdd9e003c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555897fbb1e0f79e3c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7d5555555555555555555555).1
private def s168 : State := .scan 3109041117 6183936000 229 2
private def z168 : Certificate := (decode 4096 0x3cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c0f555555555555555555555555555555555555555555555555555569affbb3c79e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed9ff760f1e3c781e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3def5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555710ffbb000f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d03feecf7d5555555555555).1
private def s169 : State := .scan 1340595711 2643398400 101 3
private def z169 : Certificate := (decode 4096 0xf1ef07bd55555a6feede79ef03c0f3de78f783deaaaaaaaaaaaaab85fdd9e01e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaec7f760f1e78f1ef07bcf781e079ef3c7bd5555555555555555555557a3fbb03de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaabe1fddbc0f1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaab781e78f1ef07bcf781e07aaaaaaaaaaaaaaaab078f1ef07bcf781e07aaaaaaaaaaaaaaacf03de0f79ef03c0f3def5555555555555563de079ef03c0f7aaaaaaaab1ef03c0f7aaaaaaaacf00f67aaaac03d6f5555555555555555555555555555).1
private def s170 : State := .scan 606879 1171200 47 4
private def z170 : Certificate := (decode 4096 0x1ef78f3c78783fd5555555a1fbb3de3cf3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8eff7678f0f3de7bc1ef3de0781e7efeaaaaaaaaaaad67f76780bfaaaaaaaaaaaaaab83f763c7bc79ef03c0f3de78f783d555555555555e2feec7bc78f783de7bc0f03cf79e3de7aaaaaaaaaaaaaaaaaaab49fdd9e3c3c01e78f783de3c79e3c7bc1ef3de03fbbfbb03cf1e3deaab3cf555555555555555555555555555555637eede7cfeaaaaaaaaaaaade3c78f1e3de3cf783c079e3faaaaaaaaaaaaaaaab5dfdd9e079ef3deaaaaae57f766f3de7bc0f03cf1e7bcf1e3c3c78f001ef55555555555555555dc1ffbb3c78f79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c7bd5555555555555555555555555555555555555555555555555555555555555b6bfeec1e3c78fbf55555555555555555555773fbb0fd55556f1f55555).1
private def s171 : State := .scan 26095797 51532800 241 3
private def z171 : Certificate := (decode 4096 0x1e3c0f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7879ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaab07bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaac783c079ef3c078f07bcf1e1ef555555555555555555555581e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaab0780f3c780f1ef555555600f1ef5555560f55555555555555555555560f1e07879ef0780f3de780f1e0f7bd555555555555555555560f783c079ef3c078f0f555555555555555559e0780f3de780f1ef5555555555555583c079e3deadeaaaaaaaaaaaab1e07bc1e03cf79e03d55555555555558f0780f3de780f55555555555560780f3de780f55555555555583c079eaaaaaaaaab03c1e03cf79e1eaaaaaaaaaab03c079ef3c3d555555555583c0f555555580780f3de787aaaaaaaaaab0781eaaaaab03c0f555556f55555555555).1
private def s172 : State := .scan 26095797 51532800 229 3
private def z172 : Certificate := (decode 4096 0x1e1e0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555555555555555555555556078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c0f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf5555555555555555555555555555555555563c3cf783c079ef3c078f07bcf1e1e3c79e3cf55555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaac783c079ef3c078f07bcf1e1e3c7bd55555555555555555555555560780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79ef5555555555600f1e0f7bd55555555801ef55bd555555555555555555555555567803c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3c3cf783c079ef3c078f07bcf1e1e3d555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f5555555555555555555555559e0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c7bd5555559e03deaaaaaaaaaaaaaaaaaaaaaaadf555).1
private def s173 : State := .scan 5506213167 10924953600 241 2
private def z173 : Certificate := (decode 4096 0x78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879ef5555555555555555555555555555555555555555555555555555555555c07fbb078f03de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555555555555563c1e03cf79e03c783de78f0f1e3cf1e1e7878f55555555555555555555555555555555560780f3de780f1e0f79e3c3c78f3c7879e1e3d5555555555555555555555555555555560f01e78f01e3c1ef3c7878f1ef55555555555555555803c783de78f0f1e3deaaaaaaaaaaaaaaab003c1ef3c787bd5555555558f03cf7aade3dbd5555555555555555555555555555).1
private def s174 : State := .scan 5193063603 10306560000 263 2
private def z174 : Certificate := (decode 4096 0x3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac7879ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd5555555555555555555555555555555555555555555555560f783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783de78f0f1e3cf1e1e787bd555555555555555555555555803c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaab003c1ef3c7878f1e78f3d5555555555555558f03cf1e1e3c7bd55555555bc1e1e3d555563c1ecf555555555555555555555555555).1
private def s175 : State := .scan 26095797 51532800 199 3
private def z175 : Certificate := (decode 4096 0x3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac53fdd81e783cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bd5555555555555555555555555555555555555555555555555555555555555555555d47fbb3c03c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec3fdd9e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de3d5555555555555555555555555555555555555555555555555555555555555987fbb078f2fd5555555555555556001e79e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555555555555555555555555555555555721feecf0f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad03fdd9faaaaaaab03cf7d5555555).1
private def s176 : State := .scan 5036488821 9997363200 271 2
private def z176 : Certificate := (decode 4096 0x79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f555555555555555555555555555555555555555555555555563c1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3cf5555555555555555555555555555555555555555555555560780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd5555555555555555555555555555555555555555555560f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef0f55555555555555555555555555555803c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaab003c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaab1e079e3c3c78f3c79eaaaaaaaaaaade0f0f1e3cf1ef55555555563c078f7aaab1ef55555555555555555555555555).1
private def s177 : State := .scan 5036488821 9997363200 211 2
private def z177 : Certificate := (decode 4096 0x7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d555555555555555555555555555555555555555555555555555555555555555555555555555555719feec0f3c780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d55555555555555555555555555555555555555555555555555555555555555555555671feecf00f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f07bd5555555555555555555555555555555555555555555555555555555555555555651feec03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad23fdd83c783de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab20ff763df555555555555555).1
private def s178 : State := .scan 4984297227 9894297600 229 2
private def z178 : Certificate := (decode 4096 0xf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3def55555555555555555555555555555555555555555555555555555555555555555555557f1feecf1e079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd555555555555555555555555555555555555555555555555555555555555555555947fbb078f1e3c3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555555555555555555555555555555583de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd555555555555555555555555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d5555555555555555555555555555555555555555555555560f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaac783de78f01e3cf1ef55555581ef55bd555555555555555555555555555555555555).1
private def s179 : State := .scan 26095797 51532800 191 3
private def z179 : Certificate := (decode 4096 0x78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3def5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557d5feecf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555725feec01e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb3fdd81e7dfaaaaaaaaab1e79e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d17fbb01faaaab3df55).1
private def s180 : State := .scan 4514572881 8966707200 271 2
private def z180 : Certificate := (decode 4096 0x79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac63fdd80f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef5555555555555555555555555555555555555555555555555555555555555555555751feecf3c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555555555711feec1e03cf1e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555555567801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf0f5555555555555555555555555555555555558f07bcf1e03c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaab03cf1e1e78783de0f7bd5555555555555558f3c781e1e3d55559e0f6f55555555555555555555555555555555555).1
private def s181 : State := .scan 4514572881 8966707200 199 2
private def z181 : Certificate := (decode 4096 0x1ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c78f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a03feec01e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555570dfeec0f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab02ff7678f1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf555555555555555555555555555555555555555555555555555555555555555555555555555555555c67fbb078f1e3df555555555555555555).1
private def s182 : State := .scan 4253614911 8451379200 317 2
private def z182 : Certificate := (decode 4096 0x78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555600783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e079e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d5555555555555555555555555555555555556f07878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e03c79e3c3cf0f07bc1ef1e78f0f3de781ef55555555555555555555555555556079e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaab1e0f0f3c3c1ef07bc79e3c3cf79e7aaaaaaaaaaaaaaaaaaaaaac781e1e0f783de3cf1e1ef55555555555555560783de0f78f3c7bd555555555555803de0f78f3c7bd555555555583c0f78f555560f7bd55555555555555555555555555555).1
private def s183 : State := .scan 4253614911 8451379200 271 2
private def z183 : Certificate := (decode 4096 0x3de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef555555555555555555555555555555555555555555555555555555555555555555555555555557a9feec1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad93fdd8f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac93fdd878f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad13fdd83c079e3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555555555555555555555555567d55555555555).1
private def s184 : State := .scan 4253614911 8451379200 229 2
private def z184 : Certificate := (decode 4096 0x3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafebfdd9e07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab72ff76783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557a5feec1e3c3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad33fdd8f7d5555555555).1
private def s185 : State := .scan 4253614911 8451379200 191 2
private def z185 : Certificate := (decode 4096 0xf1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed9ff761e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555fd3feecf07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ff7601e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555660ffbb03cf7d555555555).1
private def s186 : State := .scan 4097040129 8142182400 347 2
private def z186 : Certificate := (decode 4096 0x79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd5555555555555555555555555555555555555555555555556f07878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf5555555555555555555555555555555555556079e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3cf555555555555555555555555555555555558f07879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555563c0f0f07bc1ef1e78f0f3de781ef55555555555555555555581e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaab007bc1ef1e78f0f3de787aaaaaaaaaaaaaaaab0781ef1e78f0f3de79eaaaaaaaaaaaac1ef078f0f7aaaaac1ef55bd555555555555555555555555).1
private def s187 : State := .scan 4097040129 8142182400 277 2
private def z187 : Certificate := (decode 4096 0xf1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555d67fbb0f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae33fdd87878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d5555555555555555555555555555555555555555555555555555555555555555555555555555555867fbb0780f3de00f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac00f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd55555555555555555555555555555555555555555555555555555555558f07d55555555555555555).1
private def s188 : State := .scan 4097040129 8142182400 239 2
private def z188 : Certificate := (decode 4096 0x3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac9bfdd879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555c37fbb078f01e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab42ff763c3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555556b9feec7d555555555).1
private def s189 : State := .scan 4097040129 8142182400 191 2
private def z189 : Certificate := (decode 4096 0x3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab9d7fdd80f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc7bd555555555555555555555555555555555555555555555555592bfeecf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f7bd5555555555555555555555555555555555555555555555555555555555555555555555565cffbb00f781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad31ff76079e3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555573dfeecf1f555555555555).1
private def s190 : State := .scan 3888273753 7729920000 331 2
private def z190 : Certificate := (decode 4096 0x783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab64ff763c1ef3c780f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3def5555555555555555555555555555555555555555555555555556079e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c7bd5555555555555555555555555555555555555555555555563cf1e078783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c01ef07bc79e3c3cf79e07879e1e78f03de3d5555555555555555555555555555560f03de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaab07bc1e3c3cf79e07879e7aaaaaaaaaaaaaacf1e07bcf03c3cf7aaaaaaaaacf1e07bd55559e3d55555555555555555555555555555555555).1
private def s191 : State := .scan 3888273753 7729920000 271 2
private def z191 : Certificate := (decode 4096 0x7bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d57fbb03de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b97fbb3c1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac4bfdd83c079e1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f5555555555555555555555555555555555555555555555555555555555555555555555555555555619feecf01f555555555555555).1
private def s192 : State := .scan 26095797 51532800 149 3
private def z192 : Certificate := (decode 4096 0x1ef1e3de0f79e03cf1ef07bc7bd5555555555a7bfeec00783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac85ff76079e3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed1ff7678f078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556a0ffbb078f1e3e7f55555555555555555555555555a4feede079eaac79e3c7bc07f5555555563cf1e3de17eaaaaaab3c78f783c3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae61ff7679faaaaaab1ef07d5555555555).1
private def s193 : State := .scan 3575124189 7111526400 397 2
private def z193 : Certificate := (decode 4096 0x1e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c01ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd555555555555555555555555555555555555555555555555555555560f03de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef555555555555555555555555555555555555555555555555560f783c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf555555555555555555555555555555555555559e3c0f79e07879e1e78f03de00f1e0f1e3de3c3d5555555555555555555555555555555678f03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555559e0781e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaacf03c781ef0078f7aaaaaaaaaaaab3c781e03d556f55555555555555555555555555555555).1
private def s194 : State := .scan 3575124189 7111526400 313 2
private def z194 : Certificate := (decode 4096 0x1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556f5feecf003de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b97fbb1e0f79e3c078f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f555555555555555555555555555555555555555555555555555555555555555555555555555555563cf1e1f555555555555555555555).1
private def s195 : State := .scan 3575124189 7111526400 241 2
private def z195 : Certificate := (decode 4096 0x1e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef5555555555555555555555555555555555555555555555555555555555555e0bfeec1e3c78f0f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555dc3feec3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c783d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555610ffbb3c01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c783d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556c0ffbb0780f3df555555555555555555).1
private def s196 : State := .scan 3418549407 6802329600 421 2
private def z196 : Certificate := (decode 4096 0xf78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c3d55555555555555555555555555555555555555555555555555555555555555555555583de0f1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd55555555555555555555555555555555555555555555555559e3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f03c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f1e07bc01e3c1e3c7bc783c78f78f1ef555555555555555555555555555559e3c0f7800783c78f78f0f555555555558078f1ef1ef5555555583cf55555555555555555555555555555555555).1
private def s197 : State := .scan 3418549407 6802329600 367 2
private def z197 : Certificate := (decode 4096 0x783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8aff7603de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d97fbb1e78f03c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555559e00f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f07878f555555555555555555555555555555555555555555555555555555555555555555555555555560f7d5555555555555).1
private def s198 : State := .scan 3418549407 6802329600 277 2
private def z198 : Certificate := (decode 4096 0x79e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec9ff76787bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaef1ff760f01e7801e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555740ffbb3c0079e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf6ff763c1ef3c787d5555555555555555555555).1
private def s199 : State := .scan 3314166219 6596198400 479 2
private def z199 : Certificate := (decode 4096 0x1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf55555555555555555555555555555555555555555555555555607879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f55555555555555555555555555555555555555555555556079e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f5555555555555555555555555555555555555555555556078f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1ef555555555555555555555555555555555555607801e3c1e3c7bc783c78f78f1e7bc0f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003c1e3c7bc783c78f78f1e7bc0f5555555555555555555555601e3c7bc783c78f78f1e7bc7aaaaaaaaaaaaaaaaaaab0781ef1e0f1e3de3c7bd55555555555563de01e3c7bdeaaaaaac1e3d5555555555555555555555555555).1
private def s200 : State := .scan 3314166219 6596198400 421 2
private def z200 : Certificate := (decode 4096 0xf78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1ef078f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c7bd55555555555555555555555555555555555555555555555555555555555555555555555555583c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f55555555555555555555555555555555555555555555555555555555555555555555555563c0f79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f3d5555555555555555555555555555555555555555555555555555555555559e07d55555555555555).1
private def s201 : State := .scan 3314166219 6596198400 383 2
private def z201 : Certificate := (decode 4096 0x7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555775feec780f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555655feec07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a57fbb01ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab72ff760f7d555555555).1
private def s202 : State := .scan 3314166219 6596198400 347 2
private def z202 : Certificate := (decode 4096 0x781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ef7fbb781e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555575dfeec7801e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e03d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555572dfeec1ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555564dfeec79f555555555).1
private def s203 : State := .scan 3314166219 6596198400 281 2
private def z203 : Certificate := (decode 4096 0x79e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f5555555555555555555555555555555555555555555555555555555577cffbb3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3d555555555555555555555555555555555555555555555555555555555556dcffbb0780f3cf78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad51ff761e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555e23feec00f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab707fdd8f07d5555555555555555).1
private def s204 : State := .scan 2844441873 5668608000 617 2
private def z204 : Certificate := (decode 4096 0x3c0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef555555555555555555555555555555555555555555555603c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0f55555555555555555555555555555555555555555555800f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c078f55555555555555555555555555555555555555556079e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade78f0f03cf1e1e0f0f07878f1e7878f3c3cf0f555555555555555555555555555555603cf1e1e0f0f07878f1e7878f3c3d55555555555555555555555555601e3c3c1e1e0f0f1e3cf0f1e787aaaaaaaaaaaaaaaaaaaaaaaac1e1e0f0f07878f1e7878f7aaaaaaaaaaaaaaaaaaaab1e00f0f07878f1e7878f7aaaaaaaaaaaaaaaaac1e00f0f1e3cf7aaaaaaaaac1e1e079ef55587b3d5555555555555555555555555555555).1
private def s205 : State := .scan 2844441873 5668608000 541 2
private def z205 : Certificate := (decode 4096 0x1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab847fdd81e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd5555555555555555555555555555555555555555555555555555555555555555dc3feec1e07bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bd555555555555555555555555555555555555555555555555555555555555563de01e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d555555555555555555555555555555555555555555555555555555560f1e1e3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade3c1ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f07bd55555555555555555555555555555555555555555555559f5555555555555555555).1
private def s206 : State := .scan 2844441873 5668608000 463 2
private def z206 : Certificate := (decode 4096 0x1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01ef55555555555555555555555555555555555555555570cffbb3c079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bd5555555555555555555555555555555555555555555555f93feec1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac49ff761e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01ef555555555555555555555555555555555555555555555555555913feec0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7c7fdd9e01e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03d555555555555555555555555555555555555555555555555555555555b63feec0f0f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de3d555555555555555555555555555555555555555555555555555555555668ffbb007d5555555555555555555).1
private def s207 : State := .scan 26095797 51532800 109 3
private def z207 : Certificate := (decode 4096 0x3def0780f3de780f1e0f79e3c3c78f3c7879e0f003cf7aaaaaab5d7fdd83c3c079ef3c079ef3c00f7aaaaaaaaaaaaaaaaaab057fdd83de1e03c1e07bc1ef3de0f01e7bcf01e7bcf3d55555555555555555555555555555c0bfeec7879e03c1e07bc1ef3de0f01e7bcf01e7bcf3d55555555555555555555555555555555ef3feec780f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01ef5555555555555555555555555555555555555558b3feecf9fd555555555555555555555555555555555555555555555e87fbb3c078f03cf79e3de0f1e0f1e3c079e3c7878f03deaaaaaaaaaaaaaaaaab2b7fdd8f1e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e3d555555555555555555555555555555555555562affbb0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c787bd555555555555555555555555555555555555555555555555762ffbb0feaaaaaaaaaaaaaaaaaad97f767bde0781e7bcf1ef078f1e3c783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3d555555555555555555555555555555555555555555555555555555555555555555555560cffbb2fd555555555555555555570bfbb1e1ef3de0781e7879e3c780f3c78f0f1e079e3de0f7bd5555555555555555555555555c5bfeecf1e7eaaaaaaaaaaaaabd9fddbc1f5555555555).1
private def s208 : State := .power 606879 1171200 43 1 3
private def z208 : Certificate := (decode 4096 0x1ef1e1e7bcf79e00f1ef07bd55555a6feecf1ef07bc3c7bc1ef3de0781e7bcf1ef55555555555555555d4feec1e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f55555556780f03d55555601eb7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab13f76f3c7879e78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e79ef792ffbb001e7aaae45ff760f79e3c7878f3c3cf01e0f7aaaaaaaaaaaaacb9ff7603c79e1e3cf0f3c0787aaaaaaaaaaaaaaabb67fdd9e3c03c3c78f3c3c79e1e783d55555555555555555e33feec1e00f0f1e3cf0f1e7879e1eaaaaaaaaaaaaaaaaab078781e7878f7aaaaaab07878f7aaaaacf01ef5587b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd3fddbcf7d5555555b1fbb).1
private def s209 : State := .scan 841741173 1651040640 109 3
private def z209 : Certificate := (decode 4096 0x780f3c7bc1ef0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3dfdd87bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd55555555555555555555555555555555b6feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783def5555555555555555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaab03cf1e3de0f1e3c7bc79ef0783d5555555555555555559e3c0f1e3c7bc79ef7aaaaaaaaaaac1e3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e78f783de01e3c7bc1ef3de0781e7bcf1ef07bd55555555555555555555559e3c7bc1e3de07bd55556780f7aaab0f55555555555560f1e3de0f1ef03d55559e03d5567aaaaaaaaaacf3d555555555555555).1
private def s210 : State := .scan 11530701 22311360 73 4
private def z210 : Certificate := (decode 4096 0xf1e3de3c79e3c7bc1ef3de0781e7bcf1ef078f1e3cf3c078f0f55555555ec7fbb079ef3c078f0f5555555555f47fbb3c0f3de780f1ef5555555555947fbb0780f3c787aaacf1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f7678f0f3de7beaaaaaaaab1e78f0f3de78f01e78f783de3c3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555555555556f3fbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf7bd55555555555555555555580079ef3c7bc1e3c7bd555555555555581e78f1ef07bd55555678f3dbd5555555555555555555555555555555559e03cf1ef07bc783c78f79eaaaaadeaaaaaaaaaaaaaaaaaaaaacf1e1e7bcf1e03cf1ef3d55555555bd555555555).1
private def s211 : State := .scan 772556967 1517172480 109 3
private def z211 : Certificate := (decode 4096 0x1e03cf1ef07bc078f1e78f7aaaaaaabccff760783de78f0f1e3deaaaaaaaaaaaba4ff7678f1ef07878f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaef7f76783c78f1ef1e7bc1e03cf79e03c783de7bd555555555555555555555555555cefeec079e3de0f1e3c7bc79ef0780f3de780f1e0f7bd555555555555555555555555555555c6feec0f3c78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555559e3c0f1e3c7bc79ef0780f3de780f555555555555555555555560f1e3c7879ef0780f3de79eaaaaaaaaaaaac1ef0780f3de7bd55555555559e0780f7aaaaaab0781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c079e3de0f780f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555d4feecf1e3de0f1ef03c0f3de78f783cf5555555555555556780f03cf79e3de0f3d55555555555556001e7bcf1ef0f5555555556079ef7aaaaaaaaaaaaaaaaaab078f1ef078f781e079ef3c7bc1ef5555555555555559e03c0f3de78f787aaaaaaaaaaaab000f3de78f7aaaaaaab03deaaaaaaaaaaaaaaacf1e3de0f1e03deaaac3d5559e3d655555555555555555555555).1
private def s212 : State := .power 31941 58560 19 2 4
private def z212 : Certificate := (decode 4096 0xf78f3de7bd5555b7bb78f3def79ef3c1eaaaaae2fdd9e3c3cf79ef3c3d55555555727eec781e7bc79e3c3cf79ef3c1eaaaaaaaaaaaaaab77ddbc1ef1e78f0f0f7b7eede78f07aaab3d555555555559e1e78f0f1ef3c3d55595fbb79e3c1eaaacf555555555583c7878f3de787aaaaade79ecf55555555678f0f1ef5bd555555555555555556deede3cf79ef3de780f3c7bc1ef0f78f3de3d5555741feec0f1e3de3cf78f555555555defeecf1e3de0f0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaba5fdd9e03c0f3de78f783c78f1ef1e7bd555555555555555555556001e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaab03cf1e3de0f1e3deaaaaaaaab3c781e3d55560f3d55555555555555555555555555555555555555617eec7b31e079ef1eaaab77dd9bc79ef079ef3c7bc1e3c78f78f3de0f01e7bcf0f5555555555555555555555555556abfbb1e7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3cf555555555555555555555555555555555555f4feecf1e1e7bcf3f555555555563deb37d5555555555b7bb).1
private def s213 : State := .scan 31941 58560 19 5
private def z213 : Certificate := (decode 4096 0x6fef79e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf00f660ffbb001eaabe07fdd800f5555d03feec03de03d55555803feecf007bc7aaaaac0f0f56f55555555555555555555555555555555555555555555555555555555555555555556fbfbb1e7879ef3de780f3c7bc078f783d555569bfbb78079ef3c7bc1eaaaaaaaab55fdd8f3c3de7bc0f03cf79e3deaaaaaaaaaaaade7f763de079ef03c0f3deaaaaaaaaac7bc0f03cf7bd5555555559e03c0f3def555555558007aaac7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab33f766bfa7f555575eec3f8f79e3de3cf78f3c7879ef7aaaaaaaaaaaaab17dd8f7bcf1e3de1e7bcf7bd555f9fbb3de0f1e1e7bcf7aaaaaaab3c7879ef3d5555555555555555e3eecf79e3c7bc3de3cf1e1e7bcf7aaaaaaaaab43f767879e3c3cf79ef55555555583c7879ef3def555555559e7aaaaaaaaaaacf1e3de0f01e7bcf7bd5555d9fbb3c7879eaaaaaab078f0f3d55555bd5559e079eab7aadeaaaaaaaaaaacdef1e5faaad9f761faadf555).1
private def s214 : State := .scan 9230949 17977920 127 4
private def z214 : Certificate := (decode 4096 0xf1ef0783c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f55555555555555555555555555555d4feec3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaab49fdd9e3c7bc1e3de0781e7bcf1ef079eaaaaaaaaaaaaaaacf01e079ef3c7bc3d55555555555580079ef3c7bd555555581ef555555555555555555601e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555559e3c7bc1e3de0781e7bcf1ef7aaaaaaaaaaaab3c0781e7bcf1ef55555555556001e7bd55559eaaaaaaaaaaaaaac1e3c7bc1e3de0781e7bcf7aaaaaaaaaab3c0781e7bd55555558007aaadeaaaaaaaaaaaacf1e3de0f1e7b7aadeaaaaaaaaaaaaaaaab3c7bc1e00f1e3de0f79ef03c0f3de7bd55555555555555555678f1ef078f78f5559e7b7aaaaaaaaaaac1e3c7bc1e3deacf55555555679eaaaab00f1e3de7aaaaab7aac7bd555555555).1
private def s215 : State := .scan 1006173441 1977571200 157 3
private def z215 : Certificate := (decode 4096 0xf03cf79e3de0f1e3c7bc79ef0783d5555555555555555555555555e2feecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf7bd55555555555555555555580079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaac0f3c78f783cf555555678f03cf5556f55555555555555555555560f1e3de0f1ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf7aaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3deaaaaaaaaaaaaac0f3c78f783deaaaaab3c783d56f555555555555555555559e3c7bc1e3c0781e7bcf1ef7aaaaaaaaaaac003cf7aaaab3d555559e000f3deaaaacf555580f6f55555555555555).1
private def s216 : State := .scan 1006173441 1977571200 127 3
private def z216 : Certificate := (decode 4096 0x78f783c7bd6c9feec1ef3c07aaaaab98ff760780f3de787aaaaaaaaafc3fdd9e3c7bc1e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaab0dfdd9e1e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaab35fdd80079ef3c7bc1e3c78f78f3de3d555555555555555555581e78f1ef078f1e3de3cf7bd5555555555555678f03c78f1ef1e7bdeaaaaaaaaaab078f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1ef0783cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaab75fdd803cf79e3de0f1e3c7bc79ef0783d5555555555555555555555cafeecf1e3de0f1ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf7bd55555555555555555555580079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaab03cf1e3de0f1e3deaaaaaaaab3c781e7aaab7aaaaaaaaaaaaaaaaaaaaaaac7d5555555).1
private def s217 : State := .scan 729244971 1438233600 151 3
private def z217 : Certificate := (decode 4096 0x1e3cf1e3de0f79ef03c0f3de78f783c78f1ef07bdeab3cf6f55555555555555555555555555555555563c1e3c7bc1ef3de0781e787aec3fdd9e3cf78f3de3d5555741feec1e3c78f787b3d555555555555555555555555555559e3c7bc1e3cf1ef1e7bc7aaaaaab40ff760078f1e3de3cf7bd55555555573bfbb03cf1e3de0f1e3c7bc79ef5555555555555678f03c78f7aaaaaac1e3d55555555555555567803de0f1e3c7bc79ef7aaaaaaaaaaaaeb7f76079e3c7bc1e3c78f78f7aaaaaaaaaaaab3c781e3c7bd5555560f1eaaaaaaaaaaaaaac003cf1e3de0f1e3deaaaaaaaab3c781e7aaab079eaaaaaaaaaab03cf1e3c0f3d555bd5559e3def55555555555555555555555).1
private def s218 : State := .scan 673859277 1330366080 109 3
private def z218 : Certificate := (decode 4096 0x1e3de3cf783c0f55555555555c07fbb3c01ef03c0f3de78f783c78f1ef1e7bcf5555555555555555555555582feecf1ef079e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bd5555555555555555555555555555555d8feec0f3c78f783de7bc0f03cf79e3de0f1e3c7bc7bd55555555555555555555555555555583c78f783de7bc0f03cf79e3de0f1e3c7bd55555555555555555555555555678f1ef078f781e079ef3c78f3def55621feec1e3c79eaaaaaaaaaaaaaaaaaacf01e079e3def56a1feecf1e78f78f3deaaaab40ff760f1eaaaaaaaaaaaaaac003cf0f1ef1e7bd55555601feecf1e0f1e3deaaaab9dfdd83c7aaaaaaaaaaab03cf1e3c0f3d55583cf555555678f3dbd555555555555555555555555555555555).1
private def s219 : State := .scan 232115247 435649280 47 4
private def z219 : Certificate := (decode 4096 0x1e3c7bdef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf76079ef3de780f3c7bc1ef55555555555555767eecf3c7879ef3de780f3cf555555555555589fbb078f0f3de7bcf0f5555555555679eaaaaaab07879ef3de780f3c7bd555555555555e9fbb3cf3c7879ef3de783d55555555556c7eec1e3c3cf79ef7aaaaaaaacf3d55555583c3cf1e1e7bcf7aaaaaaaaac1e3c3deaaaab3d5556781ef56f55bd55555563c01ef1e7bd55559e1ef5587b7aaaaac1e1eadeab7aab01e3d567b7aac7bd6f5558f55555).1
private def s220 : State := .scan 199727073 376242560 47 4
private def z220 : Certificate := (decode 4096 0x3c78f78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaada7f763de0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fdd9ef0f79e03cf1ef07bc78f3cf555555555555555595fbb3c7879ef3c783d555bd5555555555556f1e78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd9ef0f79ef3c079e3de0f78f1e7bd5555555555555555717eecf1e1e3cf79e0f555556f3cf67aaaaaaaaaaaaac1ef0f0f3de7bcf01e78f7aaaaaaaaaaaabd3f7678f0f1e7bd56f7aaaaaaaaab3de0f3d56f5555555563c03c7879ef3de780f3cf555555555555589fbb3de0f1e1e7bcf7aaaaaaab3d5555583de0f7ab7aaab7aab01e3cf1e1e7bd55555556f07bd59eaaab1e1edeaadeaab03c7bd55bd5bd55555).1
private def s221 : State := .scan 8588264139 16554672640 61 3
private def z221 : Certificate := (decode 4096 0xf1ef1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555753fbb1e3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaab51fddbc1e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecf0f79e03cf1ef07bc78f3cf555555555555555595fbb0f1e7bcf01e78f783def5555555555555bcf1e03cf1ef5555555600f3cf55555607aaaaaaaaaaaaaaaac079e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb783de780f3c7bc1ef1e3cf3d5555555555555555e5fbb3c0f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd878f3de780f7aaaaaaade78f07aaab03d56f5555555555558f0f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f7678f0f3de79edeaaaaaaaaab783c079ef3de787aaaaaaaac3c79ef55bd55555678f5555555).1
private def s222 : State := .scan 8588264139 16554672640 47 3
private def z222 : Certificate := (decode 4096 0xf1e7bc79e3c3c1e3de0f79ef03c0f3de78f783cf555555555555555555555793fbb79e7bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaae47f7607bc78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaaaaad87f7600f1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3de0f79ef03d555555555555555555561e0f78f1e78f1ef07bcf7bd5555555555555556f03c78f3c78f7bd55555555878f3c78f7bd55555556079e7aaab079eab3cf555555555555555555555555555bbeec78f7bc7bc79ef7aaaaab40ff763def3de0781e7bcf1ef078f1ef5555555555555555556f3fbb3de0f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaad07f7678f0f1e7bcf01e78f783de3c7bd5555555555555556f3c780f3c7bc1ef5555555555600f3c7bc7aaaaaaaac03d9eaaaaaaaaaaaaaaaaab7d555).1
private def s223 : State := .scan 7864928253 15208120320 67 3
private def z223 : Certificate := (decode 4096 0x1e3de7bc0f03cf79e3de0f3d5555555555555555dcfeec0f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaab71fdd9e3c3c3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafddbcf1e03cf1ef07bc78f3cf555555555555555600f3c7bc1ef1e3cf7aaaaaaaaaaaaaac01e3de0f7aaaaaac1ef1eaaac3dbd555555555555555556780f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb3c7878f3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaab79e3c079e3de0f7aaaaaaaaaab0079e3de3d5555555601ecf5555555555555560f1e1e3cf79e03cf1ef1eaaaaaaaaaab79e3c079e7aaaaaab007bd55560f555555555559e3c3c7bd6f555555555).1
private def s224 : State := .scan 167338899 316835840 47 4
private def z224 : Certificate := (decode 4096 0xf63c7bc79ef078f783cf555555a6feecf1e1e7bcf1e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf767803c7bc1ef1e3cf1e3def555555555555559e3de0f0f1eaab3d555555555555555555555556f1f555558f1ef078f79e03cf1ef07bc78f3cf5555555555555555797eec1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd9e3c3c79ef3c3d55556f3def555555555559e03c3cf79ef3c079e3deaaaaaaaaaaaaae4fdd9e3c3c79ef55bd555555583c7879eaaaaadeaaaaade01e3c3cf79ef3c07bd555555555557c7eec1e3c3cf79ef7aaaaaaaadeaac0f1e1e7bcf7bd55555556780f7aab7aaaab079eab7aaab00f1e1e7bd555556f559eac0f5bd56f5555555).1
private def s225 : State := .scan 7195572657 13940776960 73 3
private def z225 : Certificate := (decode 4096 0x1ef07bcf781e079ef3c7bc1ef555555555555555555633fbb3c07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555b0feec3c0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb79e3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaab0079e3de0f78f1e79eaaaaaaaaaaaaaac01e3de0f78f1eaaaaaaaab07bc1ef7aaaaab0f07bd555bdeaaaaaaaaaaaaaaaab0783cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd878f79e03cf1ef07bc78f3cf555555555555555595fbb79e3c079e3de0f78f1e7bd55555555555555600f3c7bc1ef1e3d555555555555803c7bc7aaaab07bd563d555555555555559e03cf79e3c079e3deaaaaaaacf03d5555555561e3cf1e0f555607aadeaaade78f59555555555).1
private def s226 : State := .scan 7195572657 13940776960 67 3
private def z226 : Certificate := (decode 4096 0x3de1ef3c7bc1e7aaaaaaac37f767878f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaea7f761e03de3c79e3c7bc1ef3de0781e7bcf1ef5555555555555555555555555d0feede79e78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaab7bf760f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555677eec01e3de0f78f1e78f1ef7aaaaaaaaaaaaaac1ef07bc78f3cf55555555558783de3c79e7aaaaaaaab781e3c7aaab0f1eaab3d55555555555555555555561ef079eaaab6dfdd87bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaade7f7678f0f3de78079e3de0f78f1e78f1ef07bcf7bd5555555555555555555558dfbb3c01e3de0f78f1e7bd55555555559e3de1eaaaaaaaaaaaaaaaaaab7d5).1
private def s227 : State := .scan 7195572657 13940776960 47 3
private def z227 : Certificate := (decode 4096 0xf1e7bcf79e03cf1ef07bc3f1bfbb01e7bd557abfbb3c01e07aaaaabc5fdd8f781e7bc0f7aaaaab1ef03deaaaab3c07aaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaecfdd8f1ef3de3cf1e1e1ef03c0f3de78f783deaaaaaaaaaaaaaac17f76f3c78f783de7bc0f03cf79e3def55555555555555555594feec79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaac27f76001ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaba1fdd87bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaad07f761e0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaab781e3c79e3c7bc1ef3de07aaaaaaaaaaaaaaab0f1e78f1ef07bcf78f55555555555556079e3c7bc1ef3def5555555555583c78f783def555555559e07bdeaadeaaaaaaaaaaaaaaaaaaaaaaaaaab03f76f1f55555).1
private def s228 : State := .scan 6191539263 12039761920 79 3
private def z228 : Certificate := (decode 4096 0x1e1e78f783deaaaaab8dfdd8787bc1ef3de0781e7bcf1ef5555555555555555f4feede79e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaabb1fdd8f78f1e78f1ef07bcf781e079ef55555555555555555555c8feec03c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaac07f760f783de3c79e3c7bc1ef3de07bd555555555555555555558783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaab781e3c79e3c7bc1ef7aaaaaaaaaaab0f1e78f1ef7aaaaaaaac783cf559e3d555555555555555555555559e03cf79e3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eecf0078f783de3c79e3c7bdeaaaaaaaaaaaaab3c7bc1e1e3d5567aaaaaaaaaaaaaaaab0f1e78f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaaac01e78f783de3c79e7aaaaaaaaaaaaaab0078f783de3c7aaaaaaaaac1ef07bdeaaaaac3c1ef5556f7aaaaaaaaaade7801e78f783de3c7bd555555555555600f1ef07bd5555560f78f55561edeaaaaaaac0078f7aaac1ef558f55555580f555555555555).1
private def s229 : State := .scan 6191539263 12039761920 67 3
private def z229 : Certificate := (decode 4096 0x1e3cf1e1e7bcf3c3d57dbfbb1e7bcf1ef7aaaaadd7f76001ef3de0781e7bd55555555555acfeec3de0f79ef03c0f3deaaaaaaaaaaaabe9fdd878f1ef07bcf781e07aaaaaaaaaaaaaad27f76f03c78f3c78f783de7bc0f7aaaaaaaaaaaaaaaac3c79e3c7bc1ef3de07bd55555555555555581e78f1ef07bcf781ef5555555555555583c78f783de7bc0f5555555555559e07bc1ef3de07aaaaaaaaab0f07bcf78f5555556f03cf7bd558f7bd563dbcaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac8fdd8f1e78f0f3de780f03cf79e3def555555555578bfbb3c00f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaab71fdd9e3de0f0f1e78f1ef07bcf781eaaaaaaaaaaaaaab03cf1e3de0f79ef03d555555555555583c78f783de7bc0f5555555555559e3c7bcf55555555555555555555555555556f1f555).1
private def s230 : State := .scan 5398029 9901120 31 5
private def z230 : Certificate := (decode 4096 0x3de7aab3c78f7aaac1ef559eaaaab1e7bcf781ef555560bfbb3c3de3c79e3c7bc1ef3de3d555555555555555b0feec78f7879ef3de780f3c7bc01e7bd557abfbb01e7bd55572bfbb00f03d555564bfbb0f3de0781eaaaaaaafe7f7678783de7bc0f7aaaaaaaae67f763de079ef03d555563de07aaaab3c3d59eaaaaaaaaaaaaaaaaaaaaaaaaaaaaf4fddbc5fd55555558f3c7bd55598f7ab4feb0feaaab1e3cf5663d6bf58fd5583deac7b7aacc7bd59f59e3c01ef1ef555679edeaaac1eb7aab1eb7aaaacf55555).1
private def s231 : State := .scan 156542841 297033600 59 4
private def z231 : Certificate := (decode 4096 0xf78f781e7bcf1ef079eaaaaaaaaaab15fdd9e1e3de0f79ef03c0f3de78f783cf555555555555555555555793fbb01ef1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaaab61fdd9e3c3cf79e3c079e3de0f78f1eaaaaaaaaaaaaacf0078f7aaadeaaaaaaaaaaaaaaaab078f783de3c79e3c7bc1ef3de0781e7bcf1ef55555555555555555555555555683fbb00f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9e3c3cf79e3c079e7aaaaaab3c1eaaaaaaaaaaaaab3c0f79e03cf1ef07bc78f3cf5555555555555555797eecf1e1e7bcf1e1eaab7aaaaaaaaab078f0f3de7bdeaaaaaaab7aaaaab03cf3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaadefdd83c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9e3c3c79ef3c079e3deaaaaaaaaade78f01ef5555580f556f5555555555559e07bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf7678f0f1e7bcf07aaaaab79e7b7aaaaaaaaab078f0f1e7bdeaadef5555556f5555583c0f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd9e3c3c79ef55bd555555583c7879eaaaaadeaaacf03cf55bd56f5555).1
private def s232 : State := .scan 7357513527 14257612800 61 3
private def z232 : Certificate := (decode 4096 0x79e7bc79e3c3cf79e79e3c7bc1ef3de0781e7bcf1ef5555555555555555555613fbb3c01ef07bc78f3c78f783de7bc0f03d555555555555555555555683fbb3c7bc1e1e3cf1e3de0f79ef55555555555581e78f1ef7aaaaaab078f1ef7aaaaadeaaaaaaaaaaaaaaaaaaaaaaaabf7dd83de1ef079eaaab6dfdd9e3c3cf79e78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feecf0078f783de3c79e3c7bdeaaaaaaaaaaaaab3c7bc1e1e3deaaac0f56f555555555555555555555559e01ef3de0781e7bcf1ef07bd55555555555555557b3fbb3c7879ef3cf01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf767803c7bc1ef1e3deaaaaaaaaacf1ef0f55555555555555555560f1e1e7bcf1e03cf1ef07bc78f3deaaaaaaaaaaaaaab3c01e3de3d55559eaaaaaaaaaaaab3c7879ef3d55555555555).1
private def s233 : State := .scan 6731342163 13069478400 73 3
private def z233 : Certificate := (decode 4096 0xf3c7878f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaac27f76f3c3de3c79e3c7bc1ef3de0781e7bd555555555555555555557c3fbb1e0f78f1e78f1ef07bcf781e079ef5555555555555555555555643fbb0078f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaac1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaab0f07bc78f3c78f783de7bd555555555555555bc0f1e3cf3d55555878f3cf5555581e79eaaac1ef56f5555555555555555555555583c7878f07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaab21fddbcf3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf76079e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd803c7bc1ef1e3cf1e3def5555555555555583de0f78f1e79eaaaaaaaaab0f07bc78f3deaaaaaaab781e3c7aaab3dbd5555555555555555559e3c3c79e3c079e3de0f7bd555555555567803cf55bd5555556f3c00f3c7bd55555581eaaab00f555bd5555555555).1
private def s234 : State := .scan 6731342163 13069478400 61 3
private def z234 : Certificate := (decode 4096 0x78f3c7879ef3c3de1eaaacb7f760f3de78f7bd5555566bfbb00f07bcf781e079ef3deaaaaaaaaaaaaae67f763c7bc1ef3de0781e7bd5555555555555753fbb078f1ef07bcf781e079ef5555555555555555c4feede078f1e78f1ef07bcf781ef5555555555555555878f3c78f783de7bc0f7aaaaaaaaaaaaaaab03cf1e3de0f79ef03deaaaaaaaaaaaaab078f1ef07bcf781eaaaaaaaaaaab3c78f781e7bdeaac7bdeab3def5555555555555555555555555555555647eec79ef1e78f0f00f03cf79e3de1eaaaaaaaaaaabc5fddbcf1ef07bcf781e079ef3c7bd5555555555555557d3fbb1e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaad27f76003de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaab61fdd8f07bc78f3c78f783de7bc0f03d55555555555555555555643fbb0f07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaade078f1e78f1ef07bcf781eaaaaaaaaaaaaaaac3c79e3c7bc1ef3de07aaaaaaaaaaaaaaac0f3c78f783de7bc7aaaaaaaaaaaac1e3c7bc1ef3deaaaaaaaab3c7aaaaaaaaaaaaaaaaaaaaaaaaaab3df555).1
private def s235 : State := .scan 5792085117 11287276800 101 3
private def z235 : Certificate := (decode 4096 0x79e0f78f1e78f1ef07bcf781ef555555555555555556c3fbb3c01e3de0f78f1e78f1ef07bcf78f5555555555555555555678f783c3c79e7aaaaac0f3cf55560f7ab7aaaaaaaaaaaaaaaade783cf1ef07bc78f3c78f783de7bc0f555555555555555555555777eec01e3de0f78f1e78f1ef7aaaaaaaaaaaaaac1ef07bc78f3c78f7bd55555555555561e0f78f1e79eaaaaaaaade078f1ef5555878f7aaab3d55555555555800f1ef07bc78f3cf555555555559e3de0f3dbd5555555556001ef07bdeaaaaac3c1ef5556f7aaab07bdeaac7bd555555555).1
private def s236 : State := .scan 5792085117 11287276800 59 3
private def z236 : Certificate := (decode 4096 0x3de780f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555555757eedef3de780f3c7bc1ef1e3cf1e3de0f79e7b0f55555555555555555555555555a5fbb1e1e7bcf79e03cf1ef03d8f76bfbb07bd7cbfbb0f03deaaad17f7678f1ef03cf78f55563de3d55679edeaaaaaaaaaaaaaaaaaaaaaaaaaaaccfdd9ef078f0f3de787bd596feec1e7bcf7aaaacd7f7601e0f79ef03c0f5555555555733fbb1e3de0f79ef03c0f555555555555753fbb078f1ef07bcf781ef555555555555c4feede078f1e78f1ef07bcf781eaaaaaaaaaaaaaaac3c79e3c7bc1ef3de07aaaaaaaaaaaaaaac783c78f783de7bc7aaaaaaaaaab3c78f79eaaaaaaaaaaaaaaaaaaaaaaaaaacf1e1e7d5555555555).1
private def s237 : State := .scan 4852828071 9505075200 109 3
private def z237 : Certificate := (decode 4096 0x1e03cf1ef03ded17f763def560bfbb01ef3deaaaf67f760f783def55557d3fbb3c7aaaaaaaaaaaaaaaac01e78f783c0f79ef5555acfeec0f783def55555b4feec0f1ef7aaabc9fdd9e3d555555555555556000f79ef5557b3fbb0f1ef07bdeaaaaaea7f76f03c79e3c7bdeaaaaaaec7f763c79e3c7bdeaaaaaab31fdd81e79eaaac1e7aacf3d555555555560f783c3c79e7aaaaac0f3cf55560f3d5679eaaaaaaaaab0f07878f3cf5555581e79eaaac1e7aadeaaaaaab7803c79e7aaaaac0f3deaab07bd5bd555603cf7aaac1ef56f555601ef56f55bd555555555555).1
private def s238 : State := .scan 156542841 297033600 31 4
private def z238 : Certificate := (decode 4096 0xf3d8beec78f78f3c78f783de7bcf555555555713fbb3cf783de3c79e3c7bc1ef3def5555555555555555e0feec079e3de0f78f1e78f1ef3d5555555555555557b7eecf1e1e3cf79e03cf1ef07bc787b3c78f79eaaaaaaaaaaaaaaaaaaaab79f3faaaaaaaaaaaaaaaf9f763cf79e1eae97f763c1fd555558f3c7bd55598f7ab3c0f3c7bc1ef1e3cf1e3de0f79ef3d555555555555555555555cdfbb1e3de78f0f3de7bcf000781e7bcf1ef5555555555e2feecf1ef078f3c78f783de7bc0f03d555555555555555f8feec0f3c78f783de7bc0f7aaaaaaaaaaaaaac1e3c7bc1ef3de07bd5555555555559e3c7bc1e3def559e7b7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab63f777eaaaac7b1e3cfd5558f1f5555555).1
private def s239 : State := .scan 8318362689 16158627840 73 3
private def z239 : Certificate := (decode 4096 0x79e3c3c1ef07bcf781ef5555555556d3fbb79e78f3c78f783de7bc0f5555555555555763fbb1ef1e3cf1e3de0f79ef03d555555555555555c8feec03c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaab01fdd83de0f78f1e78f1ef07bcf7bd555555555555555558f781e3c79e3c7bdeaaaaaaaac3c79e3c7bdeaaaaaaab03cf3d55583cf559e7aaaaaaaaaaaaaaaaaaaaaaaab078f0f1ef1e3cf1e3de0f79ef03d555555555555555c8feede78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaad07f761e3de0f78f1e78f1ef07bcf78f5555555555555555555fdfbb0078f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3def55555555555558f781e3c79ef55555878f3deaaaacf55555555555555555559e3c3c79e3c079e3de0f78f1ef555555555555559e00f1ef555bd5555556f3c00f3c7bc7aaaaaaaac03d9eaaaaac00f6f5555bd5555555555).1
private def s240 : State := .scan 7573434687 14732866560 79 3
private def z240 : Certificate := (decode 4096 0x1e3c3c3de7bc0f7aaaaaaee7f76f3cf1e3de0f79ef03deaaaaaaaaaaad27f760f3c78f783de7bc0f5555555555555b8feec03de0f78f1e78f1ef07bcf7bd555555555555555783fbb07bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaab1ef03c78f3c78f7bd55555555878f3c78f7bd555555563c1e7aacf1eaaaaaaaaaaaaaaaaaaaaaaacf1e1e3cf00f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb3c01e3de0f78f1e7bd55555555559e3de1eaaaaaaaaaaade7801e78f783de3c79e7aaaaaaaaaaaaaab0078f783def55555560f783deaaaab1eaaaaaab001e3de0f7aaaaaacf5555600f5bd555555555555).1
private def s241 : State := .scan 124154667 237626880 61 4
private def z241 : Certificate := (decode 4096 0x1e78f0f3de7bcf00f03deaaad17f761ef3de07aaaaabb9fdd8f780f3c78f783de7bdeaaaaaaaaabf1fdd879e3c7bc1ef3def55555555556e3fbb03cf1e3de0f79ef7aaaaaaaaaaac1e3c7bc1ef3deaaaaaaaab3c0f7bd55bd555555555555555555555556c7eecf0f3c7879ef3c0781eaaaaaf17f761ef3de07bd55555773fbb0079e3c7bc1ef3de07aaaaaaaaaaaabf1fdd878f3c78f783de7bc7aaaaaaaaaaaab31fdd8f781e3c79e3c7bc1ef3deaaaaaaaaaaaac3c79e3c7bc1ef3deaaaaaaaaaaab03cf1e3de0f7bd55555555583c78f7bd5555678f555555555555555555555555587eaaaac1efab3c0f1e1e3cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaab7bf76f3c079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eec01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaac01e3de0f78f1e7bd555555555583de0f78f1ef5555555563de07b7aaaaaaaaaaaaaaaaaacf1e1e3cf1e03cf1ef1eaaaaaaaab3c0f555555bcf003deaaab7ab3caaaaaaaaaac1e3c3c79e3c07bd555567aaade78f5bd55555556f55555).1
private def s242 : State := .scan 7325125353 14257612800 61 3
private def z242 : Certificate := (decode 4096 0xf1e7bcf79e03cf1ef07bc78f3c78f783cf6f5555555555555555555555555767eec1e3c3cf79ef3c079e3de0f0f783de7bc7aaaaaaab69fdd878f1ef07bcf7bd55555555a4feec1e3c7bc1ef3def555555555678f1ef3d55555555555555555555555557c7eecf0f3c7879ef3de7801ef07bcf781eaaaaaaaab69fdd9e3de0f0f1e78f1ef07bcf7aaaaaaaaaaaac0f3c78f783de7bd555555555583c78f7bd5555678f555555555555555555555555583c7879ef3c0f79ef03deaaaaaaad67f767807bc78f3c78f783de7bc7aaaaaaaaaaaaaae47f7678f783c3c79e3c7bdeaaaaaaab1e0f1e3def555559e3d555555555555555555555559e3c3cf79e3c01e3de0f78f1ef555555555678f7bd55555556783d555555555555555).1
private def s243 : State := .scan 5338650681 10455582720 101 3
private def z243 : Certificate := (decode 4096 0xf3de780f3c7bc1ef1e3cf1eaaaaaaaaaaaaaaaaab79e3c079e3de07c17f76f0facfeec0f7bd56d3fbb3c7aaaaaaaaaaaaaaaac01e78f783cf7bd633fbb0f1ef7aaba9fdd83cf559e7aaaaaaaaaaaaaab003dee67f763de03c79e7aaaacc7f761e3cf3d55556079e7aaab079eab3cf5555555555583de0f0f1e79eaaaab03cf3d55583deadeaaaaaaaac7bc01e3cf7aaaab03cf7aaac3dbd555603cf7aaac3dbd55581ef55bd55555555555555).1
private def s244 : State := .scan 124154667 237626880 43 4
private def z244 : Certificate := (decode 4096 0x1ec78f78f79e3c7bc1ef7aaaaaaaac27f7679ef07bc78f3c78f79eaaaaaaaaaaabc1fdd8079e3de0f78f1e78f55555555555556b7eecf1e1ebf5555555555555f3eecf1e3def1e3cf1e3de0f7bd55555555556a3fbb1e3cf1ef07bc78f3c78f79eaaaaaaaaaaaaaaacefdd9e7bcf01e78f783de3c79e3d555555555555555595fbb0f3de7bcf01e78f783de3c79e3c7bcf5555555555555555555555f9fbb3c7879ef3c7801e3de0f79ef5555555793fbb3c7bc1e1e3cf3d55556079e7aaab079eab3cf55555555555555567803c7bc1e1e3cf3d55556079ef55583deadeaaaaaaaaacf1ef0780f56f558f55555555555555555555555555563c79fb7d5555).1
private def s245 : State := .scan 102562551 198022400 79 4
private def z245 : Certificate := (decode 4096 0x780f3de7bcf01e78f783def5555555555555555878f3de780f3c7bc0f3deac27f76f1e1edeaaaaaaaaaaaaaaab79e3c078fe4feec1e7bd57e3fbb781e3c7bd5556f3d555555555559e00783de3c7aaaaaac87f761e0f7bd5556f03dbdeaaaaaac0f07bdeaaab781edeaaaab0f03dbd555bcf55555555555555559e03cf79e3c003de3c79ef5555555d0feecf1ef07bdeaaaaaaaaaab3c01e3def5556f5555555555878f3c7803c7bc1ef7aaaaaab07bc1ef7aaaaab0f07bd555bc0f6f5555555555678007bc7aaab0f1eab7bd55583d5bd55555556f3c78007bd561edeaab07ab7aaaaaacf007bd5bd555555555555).1
private def s246 : State := .scan 102562551 198022400 71 4
private def z246 : Certificate := (decode 4096 0x1e3de0f78f1e7bd55555555580feec00f3c7bc1ef1e3cf55555555555558dfbb3c7879ef3c780f3c7bc1ef1e1edeaaaaaaaaaaaaab3c01e3de0f79eaaaaaab3c7bcf55555555555555555581e03cf1ef07bc78f3d55555555555556d7eecf0f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f761e3cf79e03cf1ef07bc78f3d5555555555555555bcf1e03cf1ef07bc3cf7ab09fdd87b7aaaaaaaaaaaaaacf003cf7ab09fdd81e3deaabd1fddbc0f7ade7aaaaaaac0f78f1eaaae47f76f03deb7bd555558781edef5555bc1eaaaaaaaaaaaaaaaaaab1f55).1
private def s247 : State := .scan 102562551 198022400 61 4
private def z247 : Certificate := (decode 4096 0xf1e7bc3c79e7aaabb1fdd9e0f1ef07bc78f3deaaaaaaaaabfbf761e1e03cf1ef07bc78f3d55555555555556d7eede78f01e78f783de3c7bd555555555555567803c7bc1ef3d55555560f783def5555561e0f79eaaaade07bd6f3d5555555555555555555555580f1e7bd55598feec7bc78f3cf55555588feec3cf1ef07bc78f3cf55555555555bdfbb3c3cf01e78f783de3c79eaaaaaaaaaaaaaaeafdd878f3de780f3c7bc1ef1e3cf55555555555555556f3c780f3c7bc1ef1e3deaaaaaaaaaaaaab3c01e3de0f783df8feedeaaaaaaab07bc0f84feede7aaaaaac3c078f5598feede7aaaab781ef5bd5555555555555555555567d55).1
private def s248 : State := .scan 5398029 9901120 19 5
private def z248 : Certificate := (decode 4096 0xf78f3de78f3d555555b7bb7bc79ef78f0f3de7bcf01e78f783de3deaaaaaaaaaaaaaaaaaab13f767bde3cf1e1e7bcf79e0079eab71fdd83c79eaaaf47f7607bc78f3d55555f0feede07bd6f3d55555555555555555555687eec78f78f3de0f653fbb3c7878079e3de0f78f1e7aaaaaaaaaaaab9bf76f3c780f3c7bc1ef1e3cf5555555555555567803c7bc1ef7aaaaaab07bc1ef555558783deaaade0f79eaaaaaaaaaaaaaaaaaaaaaaab1fd555555575eecf1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaac2fddbde3c3cf79ef3c079e3de0f78f07adeaaaaaaaaaaaaaaaaaaaac4fdd8f7bc79ef1e78f0f0f783de3c79e3d555555555a0feede7879e3de0f78f1e7bd555555555559dfbb01e78f783de3c79ef5555555555556b7eec01e3de0f78f1e7aaaaaaaaaac1ef07bc78f3d5555555563de078f1eaaac3c79eaaab1e7aaaaaaaaaaaaaaaaaaaaaaaaab37dd9f7eaaaab1e7edf555).1
private def s249 : State := .power 189 320 13 1 5
private def z249 : Certificate := (decode 4096 0x79ef0f58f555599e7bcf1e7aaaab47dd9afeaccf3deb47dd99ef3c78f78f1ecde79e3c3cf79f3faaaaaaaae8fdd8f3c7879ef3c3c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaab65fdd9e01e78f1ef07bcf781e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd9e3de0f1fd55555555555555555678f0f3de78f02fd55559e01faaaaaaaaaaaaaaaaaaaaaad1f766fab3).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h0 : s0.Closed :=
  fcheck_sound z0 s0 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h1 : s1.Closed :=
  fcheck_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h2 : s2.Closed :=
  fcheck_sound z2 s2 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h3 : s3.Closed :=
  fcheck_sound z3 s3 [s2] ⟨h2,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z8 s8 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h9 : s9.Closed :=
  fcheck_sound z9 s9 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h10 : s10.Closed :=
  fcheck_sound z10 s10 [s4,s5,s6,s7,s8,s9] ⟨h4,⟨h5,⟨h6,⟨h7,⟨h8,⟨h9,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z18 s18 [s16,s17] ⟨h16,⟨h17,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h22 : s22.Closed :=
  fcheck_sound z22 s22 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h23 : s23.Closed :=
  fcheck_sound z23 s23 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h24 : s24.Closed :=
  fcheck_sound z24 s24 [s18,s19,s21,s22,s23] ⟨h18,⟨h19,⟨h21,⟨h22,⟨h23,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z27 s27 [s26] ⟨h26,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h28 : s28.Closed :=
  fcheck_sound z28 s28 [s27] ⟨h27,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z32 s32 [s30,s31] ⟨h30,⟨h31,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z35 s35 [s34] ⟨h34,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h36 : s36.Closed :=
  fcheck_sound z36 s36 [] True.intro (by decide +kernel)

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
  fcheck_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h40 : s40.Closed :=
  fcheck_sound z40 s40 [s32,s33,s35,s36,s37,s39] ⟨h32,⟨h33,⟨h35,⟨h36,⟨h37,⟨h39,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z44 s44 [s43] ⟨h43,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h45 : s45.Closed :=
  fcheck_sound z45 s45 [s44] ⟨h44,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h46 : s46.Closed :=
  fcheck_sound z46 s46 [s45] ⟨h45,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h47 : s47.Closed :=
  fcheck_sound z47 s47 [s12,s14,s15,s24,s25,s28,s40,s46] ⟨h12,⟨h14,⟨h15,⟨h24,⟨h25,⟨h28,⟨h40,⟨h46,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z50 s50 [s1,s3,s10,s47,s48,s49] ⟨h1,⟨h3,⟨h10,⟨h47,⟨h48,⟨h49,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h51 : s51.Closed :=
  fcheck_sound z51 s51 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h52 : s52.Closed :=
  fcheck_sound z52 s52 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h53 : s53.Closed :=
  fcheck_sound z53 s53 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h54 : s54.Closed :=
  fcheck_sound z54 s54 [s53] ⟨h53,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h55 : s55.Closed :=
  fcheck_sound z55 s55 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h56 : s56.Closed :=
  fcheck_sound z56 s56 [s54,s55] ⟨h54,⟨h55,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h57 : s57.Closed :=
  fcheck_sound z57 s57 [] True.intro (by decide +kernel)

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
  fcheck_sound z60 s60 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h61 : s61.Closed :=
  fcheck_sound z61 s61 [s59,s60] ⟨h59,⟨h60,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z64 s64 [s63] ⟨h63,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h65 : s65.Closed :=
  fcheck_sound z65 s65 [s64] ⟨h64,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h66 : s66.Closed :=
  fcheck_sound z66 s66 [s61,s65] ⟨h61,⟨h65,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h67 : s67.Closed :=
  fcheck_sound z67 s67 [s51,s52,s56,s57,s66] ⟨h51,⟨h52,⟨h56,⟨h57,⟨h66,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h68 : s68.Closed :=
  fcheck_sound z68 s68 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h69 : s69.Closed :=
  fcheck_sound z69 s69 [s68] ⟨h68,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h70 : s70.Closed :=
  fcheck_sound z70 s70 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h71 : s71.Closed :=
  fcheck_sound z71 s71 [s69,s70] ⟨h69,⟨h70,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h72 : s72.Closed :=
  fcheck_sound z72 s72 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h73 : s73.Closed :=
  fcheck_sound z73 s73 [s72] ⟨h72,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h74 : s74.Closed :=
  fcheck_sound z74 s74 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h75 : s75.Closed :=
  fcheck_sound z75 s75 [s74] ⟨h74,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h76 : s76.Closed :=
  fcheck_sound z76 s76 [s75] ⟨h75,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h77 : s77.Closed :=
  fcheck_sound z77 s77 [s71,s73,s76] ⟨h71,⟨h73,⟨h76,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h78 : s78.Closed :=
  fcheck_sound z78 s78 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h79 : s79.Closed :=
  fcheck_sound z79 s79 [s78] ⟨h78,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h80 : s80.Closed :=
  fcheck_sound z80 s80 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h81 : s81.Closed :=
  fcheck_sound z81 s81 [s80] ⟨h80,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z84 s84 [s79,s81,s82,s83] ⟨h79,⟨h81,⟨h82,⟨h83,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h85 : s85.Closed :=
  fcheck_sound z85 s85 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h86 : s86.Closed :=
  fcheck_sound z86 s86 [s85] ⟨h85,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h87 : s87.Closed :=
  fcheck_sound z87 s87 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h88 : s88.Closed :=
  fcheck_sound z88 s88 [s86,s87] ⟨h86,⟨h87,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h89 : s89.Closed :=
  fcheck_sound z89 s89 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h90 : s90.Closed :=
  fcheck_sound z90 s90 [s89] ⟨h89,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z93 s93 [s88,s90,s92] ⟨h88,⟨h90,⟨h92,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z98 s98 [s95,s96,s97] ⟨h95,⟨h96,⟨h97,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h99 : s99.Closed :=
  fcheck_sound z99 s99 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h100 : s100.Closed :=
  fcheck_sound z100 s100 [s99] ⟨h99,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z103 s103 [s98,s101,s102] ⟨h98,⟨h101,⟨h102,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h104 : s104.Closed :=
  fcheck_sound z104 s104 [] True.intro (by decide +kernel)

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
  fcheck_sound z107 s107 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h108 : s108.Closed :=
  fcheck_sound z108 s108 [s107] ⟨h107,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h109 : s109.Closed :=
  fcheck_sound z109 s109 [] True.intro (by decide +kernel)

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
  fcheck_sound z113 s113 [s104,s105,s106,s108,s110,s112] ⟨h104,⟨h105,⟨h106,⟨h108,⟨h110,⟨h112,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h114 : s114.Closed :=
  fcheck_sound z114 s114 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h115 : s115.Closed :=
  fcheck_sound z115 s115 [s114] ⟨h114,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h116 : s116.Closed :=
  fcheck_sound z116 s116 [s115] ⟨h115,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z119 s119 [s113,s116,s118] ⟨h113,⟨h116,⟨h118,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h120 : s120.Closed :=
  fcheck_sound z120 s120 [s84,s93,s94,s103,s119] ⟨h84,⟨h93,⟨h94,⟨h103,⟨h119,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z124 s124 [s123] ⟨h123,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z128 s128 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h129 : s129.Closed :=
  fcheck_sound z129 s129 [s128] ⟨h128,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h130 : s130.Closed :=
  fcheck_sound z130 s130 [s125,s126,s127,s129] ⟨h125,⟨h126,⟨h127,⟨h129,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h131 : s131.Closed :=
  fcheck_sound z131 s131 [s121,s122,s124,s130] ⟨h121,⟨h122,⟨h124,⟨h130,True.intro⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z135 s135 [s134] ⟨h134,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h136 : s136.Closed :=
  fcheck_sound z136 s136 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h137 : s137.Closed :=
  fcheck_sound z137 s137 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h138 : s138.Closed :=
  fcheck_sound z138 s138 [s135,s136,s137] ⟨h135,⟨h136,⟨h137,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h139 : s139.Closed :=
  fcheck_sound z139 s139 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h140 : s140.Closed :=
  fcheck_sound z140 s140 [s139] ⟨h139,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z144 s144 [s143] ⟨h143,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h145 : s145.Closed :=
  fcheck_sound z145 s145 [s131,s133,s138,s141,s144] ⟨h131,⟨h133,⟨h138,⟨h141,⟨h144,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h146 : s146.Closed :=
  fcheck_sound z146 s146 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h147 : s147.Closed :=
  fcheck_sound z147 s147 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h148 : s148.Closed :=
  fcheck_sound z148 s148 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h149 : s149.Closed :=
  fcheck_sound z149 s149 [s148] ⟨h148,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h150 : s150.Closed :=
  fcheck_sound z150 s150 [s146,s147,s149] ⟨h146,⟨h147,⟨h149,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z153 s153 [s152] ⟨h152,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h154 : s154.Closed :=
  fcheck_sound z154 s154 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h155 : s155.Closed :=
  fcheck_sound z155 s155 [s154] ⟨h154,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h156 : s156.Closed :=
  fcheck_sound z156 s156 [s155] ⟨h155,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z164 s164 [s163] ⟨h163,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h165 : s165.Closed :=
  fcheck_sound z165 s165 [s160,s161,s162,s164] ⟨h160,⟨h161,⟨h162,⟨h164,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h166 : s166.Closed :=
  fcheck_sound z166 s166 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h167 : s167.Closed :=
  fcheck_sound z167 s167 [s166] ⟨h166,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z170 s170 [s145,s150,s153,s157,s159,s165,s168,s169] ⟨h145,⟨h150,⟨h153,⟨h157,⟨h159,⟨h165,⟨h168,⟨h169,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h171 : s171.Closed :=
  fcheck_sound z171 s171 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h172 : s172.Closed :=
  fcheck_sound z172 s172 [s171] ⟨h171,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h173 : s173.Closed :=
  fcheck_sound z173 s173 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h174 : s174.Closed :=
  fcheck_sound z174 s174 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h175 : s175.Closed :=
  fcheck_sound z175 s175 [s172,s173,s174] ⟨h172,⟨h173,⟨h174,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h176 : s176.Closed :=
  fcheck_sound z176 s176 [] True.intro (by decide +kernel)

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
  fcheck_sound z179 s179 [s175,s177,s178] ⟨h175,⟨h177,⟨h178,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h180 : s180.Closed :=
  fcheck_sound z180 s180 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h181 : s181.Closed :=
  fcheck_sound z181 s181 [s180] ⟨h180,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h182 : s182.Closed :=
  fcheck_sound z182 s182 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h183 : s183.Closed :=
  fcheck_sound z183 s183 [s182] ⟨h182,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h184 : s184.Closed :=
  fcheck_sound z184 s184 [s183] ⟨h183,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h185 : s185.Closed :=
  fcheck_sound z185 s185 [s184] ⟨h184,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h186 : s186.Closed :=
  fcheck_sound z186 s186 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h187 : s187.Closed :=
  fcheck_sound z187 s187 [s186] ⟨h186,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h188 : s188.Closed :=
  fcheck_sound z188 s188 [s187] ⟨h187,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h189 : s189.Closed :=
  fcheck_sound z189 s189 [s188] ⟨h188,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h190 : s190.Closed :=
  fcheck_sound z190 s190 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h191 : s191.Closed :=
  fcheck_sound z191 s191 [s190] ⟨h190,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h192 : s192.Closed :=
  fcheck_sound z192 s192 [s179,s181,s185,s189,s191] ⟨h179,⟨h181,⟨h185,⟨h189,⟨h191,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h193 : s193.Closed :=
  fcheck_sound z193 s193 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h194 : s194.Closed :=
  fcheck_sound z194 s194 [s193] ⟨h193,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h195 : s195.Closed :=
  fcheck_sound z195 s195 [s194] ⟨h194,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h196 : s196.Closed :=
  fcheck_sound z196 s196 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h197 : s197.Closed :=
  fcheck_sound z197 s197 [s196] ⟨h196,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h198 : s198.Closed :=
  fcheck_sound z198 s198 [s197] ⟨h197,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z201 s201 [s200] ⟨h200,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h202 : s202.Closed :=
  fcheck_sound z202 s202 [s201] ⟨h201,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h203 : s203.Closed :=
  fcheck_sound z203 s203 [s202] ⟨h202,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h204 : s204.Closed :=
  fcheck_sound z204 s204 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h205 : s205.Closed :=
  fcheck_sound z205 s205 [s204] ⟨h204,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h206 : s206.Closed :=
  fcheck_sound z206 s206 [s205] ⟨h205,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h207 : s207.Closed :=
  fcheck_sound z207 s207 [s192,s195,s198,s203,s206] ⟨h192,⟨h195,⟨h198,⟨h203,⟨h206,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h208 : s208.Closed :=
  fcheck_sound z208 s208 [s207] ⟨h207,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h209 : s209.Closed :=
  fcheck_sound z209 s209 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h210 : s210.Closed :=
  fcheck_sound z210 s210 [s209] ⟨h209,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h211 : s211.Closed :=
  fcheck_sound z211 s211 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h212 : s212.Closed :=
  fcheck_sound z212 s212 [s210,s211] ⟨h210,⟨h211,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h213 : s213.Closed :=
  fcheck_sound z213 s213 [s50,s67,s77,s120,s170,s208,s212] ⟨h50,⟨h67,⟨h77,⟨h120,⟨h170,⟨h208,⟨h212,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h214 : s214.Closed :=
  fcheck_sound z214 s214 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h215 : s215.Closed :=
  fcheck_sound z215 s215 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h216 : s216.Closed :=
  fcheck_sound z216 s216 [s215] ⟨h215,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z219 s219 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h220 : s220.Closed :=
  fcheck_sound z220 s220 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h221 : s221.Closed :=
  fcheck_sound z221 s221 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h222 : s222.Closed :=
  fcheck_sound z222 s222 [s221] ⟨h221,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h223 : s223.Closed :=
  fcheck_sound z223 s223 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h224 : s224.Closed :=
  fcheck_sound z224 s224 [s223] ⟨h223,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z227 s227 [s226] ⟨h226,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h228 : s228.Closed :=
  fcheck_sound z228 s228 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h229 : s229.Closed :=
  fcheck_sound z229 s229 [s228] ⟨h228,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h230 : s230.Closed :=
  fcheck_sound z230 s230 [s219,s220,s222,s224,s227,s229] ⟨h219,⟨h220,⟨h222,⟨h224,⟨h227,⟨h229,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z234 s234 [s233] ⟨h233,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h235 : s235.Closed :=
  fcheck_sound z235 s235 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h236 : s236.Closed :=
  fcheck_sound z236 s236 [s235] ⟨h235,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h237 : s237.Closed :=
  fcheck_sound z237 s237 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h238 : s238.Closed :=
  fcheck_sound z238 s238 [s231,s232,s234,s236,s237] ⟨h231,⟨h232,⟨h234,⟨h236,⟨h237,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h239 : s239.Closed :=
  fcheck_sound z239 s239 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h240 : s240.Closed :=
  fcheck_sound z240 s240 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h241 : s241.Closed :=
  fcheck_sound z241 s241 [s239,s240] ⟨h239,⟨h240,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h242 : s242.Closed :=
  fcheck_sound z242 s242 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h243 : s243.Closed :=
  fcheck_sound z243 s243 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h244 : s244.Closed :=
  fcheck_sound z244 s244 [s241,s242,s243] ⟨h241,⟨h242,⟨h243,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h245 : s245.Closed :=
  fcheck_sound z245 s245 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h246 : s246.Closed :=
  fcheck_sound z246 s246 [s245] ⟨h245,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h247 : s247.Closed :=
  fcheck_sound z247 s247 [s246] ⟨h246,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h248 : s248.Closed :=
  fcheck_sound z248 s248 [s230,s238,s244,s247] ⟨h230,⟨h238,⟨h244,⟨h247,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h249 : s249.Closed :=
  fcheck_sound z249 s249 [s213,s214,s216,s217,s218,s248] ⟨h213,⟨h214,⟨h216,⟨h217,⟨h218,⟨h248,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem close0 : (State.power 189 320 13 1 5).Closed := h249

end OddWeirdThreeNineThirteenCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdThreeNineThirteenCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdThreeNineThirteenCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdThreeNineThirteenCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdThreeNineThirteenCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdThreeNineThirteenCertificateCoordinates.divisorSum [x] *
          OddWeirdThreeNineThirteenCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdThreeNineThirteenCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdThreeNineThirteenCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdThreeNineThirteenCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdThreeNineThirteenCertificateArithmetic.State.power 189 320 13 1 5).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  change OddWeirdThreeNineThirteenCertificateArithmetic.Power 189 320 13 1 5 at h
  intro a aLower
  have run := h a aLower
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeNineThirteenCertificateCoordinates.TailFits (13 + 2) (xs ++ [(q,e)]) := by
    generalize hp : ((13 + 2):ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdThreeNinePrimeAfterSevenSplitCoordinates.number_cons (by rfl) xs
  have coordinateSumEq (p a : ℕ) := (OddWeirdThreeNinePrimeAfterSevenSplitCoordinates.powerSum_eq_sum p a).trans
    (OddWeirdThreeNineThirteenCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdThreeNinePrimeAfterSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdThreeNinePrimeAfterSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  exact transport OddWeirdThreeNineThirteenCertificateArithmetic.close0
