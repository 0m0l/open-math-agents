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

namespace OddWeirdThreeNineFifteenCertificateCoordinates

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


end OddWeirdThreeNineFifteenCertificateCoordinates

namespace OddWeirdThreeNineFifteenCertificateCoordinates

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

end OddWeirdThreeNineFifteenCertificateCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Search 189 320 15 6`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeNineFifteenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeNineFifteenCertificateCoordinates

namespace OddWeirdThreeNineFifteenCertificateCoordinates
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

end OddWeirdThreeNineFifteenCertificateCoordinates

namespace OddWeirdThreeNineFifteenCertificateCoordinates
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

end OddWeirdThreeNineFifteenCertificateCoordinates






namespace OddWeirdThreeNineFifteenCertificateIntervals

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


end OddWeirdThreeNineFifteenCertificateIntervals

namespace OddWeirdThreeNineFifteenCertificateResidues

open OddWeirdThreeNineFifteenCertificateIntervals Finset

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

end OddWeirdThreeNineFifteenCertificateResidues


namespace OddWeirdThreeNineFifteenCertificateTerminal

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

end OddWeirdThreeNineFifteenCertificateTerminal

namespace OddWeirdThreeNineFifteenCertificateArithmetic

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

end OddWeirdThreeNineFifteenCertificateArithmetic

namespace OddWeirdThreeNineFifteenCertificateFloors

open OddWeirdThreeNineFifteenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeNineFifteenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeNineFifteenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeNineFifteenCertificateFloors

namespace OddWeirdThreeNineFifteenCertificateFloors

open OddWeirdThreeNineFifteenCertificateCoordinates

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

end OddWeirdThreeNineFifteenCertificateFloors

namespace OddWeirdThreeNineFifteenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeNineFifteenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeNineFifteenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeNineFifteenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeNineFifteenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeNineFifteenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeNineFifteenCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeNineFifteenCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeNineFifteenCertificateFloors

namespace OddWeirdThreeNineFifteenCertificateArithmetic

open OddWeirdThreeNineFifteenCertificateCoordinates OddWeirdThreeNineFifteenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeNineFifteenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeNineFifteenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeNineFifteenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeNineFifteenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeNineFifteenCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeNineFifteenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeNineFifteenCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeNineFifteenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeNineFifteenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeNineFifteenCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeNineFifteenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeNineFifteenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeNineFifteenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeNineFifteenCertificateResidues.closed n s || OddWeirdThreeNineFifteenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeNineFifteenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeNineFifteenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeNineFifteenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeNineFifteenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeNineFifteenCertificateArithmetic


namespace OddWeirdThreeNineFifteenCertificateArithmetic

open OddWeirdThreeNineFifteenCertificateCoordinates OddWeirdThreeNineFifteenCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeNineFifteenCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeNineFifteenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeNineFifteenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeNineFifteenCertificateArithmetic

namespace OddWeirdThreeNineFifteenCertificateArithmetic
open OddWeirdThreeNineFifteenCertificateCoordinates
open OddWeirdThreeNineFifteenCertificateFloors OddWeirdThreeNineFifteenCertificateResidues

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
  OddWeirdThreeNineFifteenCertificateTerminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdThreeNineFifteenCertificateTerminal.lastPrime n s)))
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
  let total := sigma*OddWeirdThreeNineFifteenCertificateTerminal.powerSum q e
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


private def s0 : State := .power 189 320 29 1 5
private def z0 : Certificate := (decode 4096 0x1ef56f55bd6f1e1edeb37bd567aab3d5bc783cf559eacdef559eaac1ef56679ecf59eacdef6f559e5558f5581ef56f558f3d558f3de7adeb37ab3caab1e1edeb37ab31ef59bcf59eb7acdeacf32aadeb).1
private def s1 : State := .power 134757 245760 37 1 3
private def z1 : Certificate := (decode 4096 0xf03c7bd555bd5bd561ef1e7bc7bd555559beec78f78f3def5555572fbb1e7aaaaccf678f1ef55563deaab3deaab307bc79ef1ef555555ebeec3c7bc7bd55558beec7aaacde7bc79ef1ef555555ebeecf78f3de3cf5555557afbb1e3de3cf7aaaaae5f76678f78f3d555562fbb1e7aaaacc0f1ef5556f5667bd59e3c7bd55598f1ef3d55558f337aaacf31eadeaab).1
private def s2 : State := .power 4347 7680 31 1 4
private def z2 : Certificate := (decode 4096 0x781e3deaaac7aab7aadeab1e01ef55bd5bd66f55583c7adeab33def78f3de3deaaaaacdf7678f1eaaaacde78f3d555bd567bc1ef559bd5bd66f5558f80f5bd5bd6607bd56f560f7aacdeac1ef558f7aac7ab7ab3d59bcf2b2aab).1
private def s3 : State := .scan 126063 230400 37 4
private def z3 : Certificate := (decode 4096 0x1e3c7aab7aac3cf78f3deaaaac0fdd9e3cf55559bcf1e3d5556f55981e7bc7bd5555bbeecf1e7aaaacde3cf78f3cf555555bbeecf1e3d555598f1eaaccc78f78f7aaaae5f766663ccc7bd55559e666f55583d6f598f599e3c7bd55599eab3cdeab379ef5655).1
private def s4 : State := .scan 3907953 7372800 41 3
private def z4 : Certificate := (decode 4096 0xf3c78f783def559eaaaaaaacde3cf79ef3c079e3de0f79eaaaaaaaaaaaaaaaecfdd9ef1e1e7bcf79e03deaaaaaaaaaaac4fdd98f1ef1e7bc79ef55555566f1e7bcf5563d9bd5555555663c78f787b7aaaaaab07bd591fbb31e1ecde3dedeaaaaaaccf78f3c7879ef3de7aaaaaaaaaaf0fdd98f331ef1e7bc7bd555559bc7aaaaaacf1e3de3deaacdeaaacc7bd555).1
private def s5 : State := .power 126063 230400 31 1 3
private def z5 : Certificate := (decode 4096 0x1e3cf3c7bd5603fbb3c78f783de3cf7aaaab3de1edeaaaaaaaaaab3c78f1ef07bd5bd555555bd5558f07bcf0f5555e5fbb3c78f783de3deaaacf3dbd555555559bc79e3c3cf79ef55555556c7eecc7878f3de3deaaaaacde3cf7ab3deaaaaaaac1e3def555599eaaaab307bcf1e3de0f78f3deaaaacf78f7aaaaaaaaaaacf79e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecf1e1e3deabc3f766f1e7bc79ef555567bc7bd555555555566787bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd9bc079e3de0f78f1e78f1ef07bcf7bd5555555555555555555558dfbb3c78f3de3cf1e1e7bdeaaaaaaaab83f766f07bc79ef5555667bc79ef555567bc79eaab378f7aaaaaaaaaaacfaab).1
private def s6 : State := .power 3655827 6689280 37 1 3
private def z6 : Certificate := (decode 4096 0x3c1ef1e7bc7bd555557afbb1e7aaab07ab7aaaccf3de3cf1e1ef5555555a1fbb3de3cf1e1e7bd55555555c1fbb3de3cf78f3deaaaaabb7dd8f0f6f7adef6f5555566f3c78f555587bc79ef1ef555555ebeecc7bc79ef1ef5555556afbb1e3deaaaac1eacc79eaadeaab).1
private def s7 : State := .scan 113330637 214056960 43 3
private def z7 : Certificate := (decode 4096 0x3cf1e1ef55555b1fbb1e1e3cf78f7aaaaab78f3d55555563dec4fdd98f0f1e7bc7aaaaacde3cf55555558f3dead8fddbcf1e1e7bcf79e0f55555555555b1fbb3cf1e1e7bcf79e0f55555555555747eec7878f7aab78f3de3deaaaaade3cf78f3d555556f1e7bc7bd5555663cf7aaaaaaab079eaac7878f3deaaade3cf7bd5556f55563c7bc79ef7aaaacdeaaac78f5555).1
private def s8 : State := .scan 113330637 214056960 37 3
private def z8 : Certificate := (decode 4096 0x1e7bc0f5637eec783cf1e1e7bcf7aaaaaaaae8fddbc79ef0f6f5555555555599e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d55555555555555555555555555555555653fbb3787bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd8f783de3c79e3c7bc1ef3de0781e7bdeaaaaaaaaaaaaaaaaaaaaaaaae07f7679ef3c079e3de0f78f1e78f55555555555555555e5fbb1e1ec79e3c3cf79ef7aaaaaaaaac8fddbc79e3c3cf79ef3d555555555787eedef78f3c7879ef3deaaaaaaaaad0fdd98f3de3cf7aaab378f3deaab31e7acf55555555555679ecf79e03cf1ef07bc78f3cf5555555555555555797eec0f7aaccfdd9e1e7bcf79e03cf1ef5555555555555a9fbb1e0f3de3deaaabf7dd9e7bc79ef55555fbeec3cf78f7aaaaacc79ef7b7aaaaaaaab37d5).1
private def s9 : State := .scan 3655827 6689280 31 4
private def z9 : Certificate := (decode 4096 0x78f3c3c7879ef3de780f7aaaaaaaaaaab13f763c3c79ef1e7bd555555bc79ef7aaaaaaaac1e3def5555bd55558f3de3c79e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555555e8feecf1e0f1e1ef55557c7eecde3c78f7aab378f7b7aaaaaaaaaaac07ab9bf7678f1ef1e787bd567aaaaaaaaacde0f0f3de7bd55555727eecc781e7bc79ef555556efbb378f1ef59bdeaaaaaaab078f7bd55566f555561fab1f3c78f5561e3de3deaaaac5f763c7bc7bd555558f7aaacf7b7aacdef67bdbd5bd555).1
private def s10 : State := .scan 106018983 193996800 31 4
private def z10 : Certificate := (decode 4096 0x3c79ef1ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555703fbb3c781e78f0f7aaaaaac8fdd9bc79ef1e7bd55558f1ef5566f1ef6f5555555555583de780f7aaaaaaf2fdd9e3c7bc1ef1ef555679edeaaaaaaaacde3cf1e1e7bcf7bd55555556c7eecc7878f3de3deaaaaacde3cf7ab3deaaaaaaac1e3def555599eaaaab1e0f78f3c7879ef55555555707eecf1e3def5555566f3c78f5555bd560f5bd66f555).1
private def s11 : State := .scan 84084021 154132160 31 4
private def z11 : Certificate := (decode 4096 0xf1e7bc7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd9e1e7bcf0f5555697eecc1e1e7bcf7aaaaab53f766f1e3c79ef55566f1e7bd5555555555560f1ef557f7eecf1e3de3cf0f7aadeaaaaaaaacde0f3de7bcf07aaaaaaabb3f766079e3c3cf79ef7aaaaaaaaac8fdd983cf78f3c787bd55555555fbeecde3c78f559bcf5bd555555560f1ef1e7aaaaaacc1eb33d5555558f0f3c7879ef3de783d55555555556c7eecf1e3c3cf7aaadeaaaaacde781ef1e7bc7aaaaaab30f66f7b7aaaaacf3d55583c79eaaadeb37bdbd555).1
private def s12 : State := .scan 66687327 122112000 31 4
private def z12 : Certificate := (decode 4096 0x3c79ef3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd9e3c3cf1e1e7bcf79e0f55555555555b1fbb378f3de3cf1e1ef555555558f1e7bd5559bc79eb3deaaaaaaaaaaab3de03cf1ef07bdeaaaaaaaaac6fdd9e3c7bc1ef1ef5556787ab7aaaaaaaab378f1e1e7bcf79e03cf3d555555555555627eecc7878f3de3cf7aaaaaab378f3de7aab1ecdeaaaaaaac1e3de1edeaaaaacc79eaaaaaac79e78f3c7879ef3def555555555787eecf1e3def5555566f3c787b37aaaab7aac1e3d55bd66f555).1
private def s13 : State := .scan 2299563 4070400 29 5
private def z13 : Certificate := (decode 4096 0x3de3cf79e3de0f78f1e79eaaaaaaaaae07f763c0f0f3de7bcf01e79eaaaaaaaaaaaae4fddbc79ef07bd5bd555555555567bc7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd8f079ef1e78f0f7aaaaaaaabf7ddbc79e7b7aaaaaaaac1e3def5555bd55558f3c3c79ef1e7bd5555576fbb1e1edef5555583cf556f5559e3d6f5555bede3cf1eb7aadeab1e079ef1e7bd55555bbeec3de3cf78f7aaaaaaf5f763cf555598f59e78f78f3def5555558beec7bd5567bdbd55601e3deaaadeadeb37bd95558f0f6f59bd5bd55).1
private def s14 : State := .scan 52889949 93619520 29 5
private def z14 : Certificate := (decode 4096 0x1eb7acf63cf79ef1e3cf1e3de0f79ef7aaaaaaaaaaaaab11fdd9e03cf1ef07bc78f3c78f783de7bd55555555555555555555637eec783cf1e1e7bcf79e0f55555555555747eede0f78f3c7879ef5555555559ef0f6f555555555559ef3cf1e1e7bcf79e03deaaaaaaaaaaabe3f763c3c79ef1e7bd555555bc1ef7aacf555555583c7bdeaaab1ef5555558f3de79ef1e7bc7bd555557afbb1e7aaab07ab7aaacf1eb7aaaacf63cf7878f78f3deaaaaac5f763d559ef555bd56f5).1
private def s15 : State := .power 189 320 23 1 5
private def z15 : Certificate := (decode 4096 0x781feacdfd58f35fd9bc1e3d6f5599ef1e7bc79ef555556efbb3c0f78f7aaaacc7aaaab379e3cf599eaaacf3d5559ef078f7aaab31ef555bd66f3cdeacaaac79ef7acdeadeaaab1ef1e7bc7bc1ef5555703fbb1ef3c079e3de0f7aaaaaaaaaaacafdd8f0f1e78f0f3de7bdeaaaaaaaaaf0fddbc1ef1e7bd55559ef0f6f555555555559e0f3c7879ef3de787aaaaaaaaaaae8fdd8f0f1e7bc7bd55555bc1ef56f55555560f1ef7aaaadeaaaac79e07bc79ef1eaaaaab57dd8f3d5559ef5559ef7aaaae7f63fbbf0fd56f8f0f6f59bd598f66f7b7acdeacaaab).1
private def s16 : State := .power 111321 204800 43 1 3
private def z16 : Certificate := (decode 4096 0x1e7aab7ab079eaac78f5559eab07ab1e7aab1e3d556f5678f3d558f1ef1ef555598f5558f331ef55563decdeaab).1
private def s17 : State := .scan 187130601 352870400 43 3
private def z17 : Certificate := (decode 4096 0x1ef1ef55687eec7878f3deaaadef555558f1eaf0fddbde3cf1e1e7bcf7aaaaaaaaab43f763c7bc79ef1eaaaab7bd555563def5a1fbb7bc79e3c3cf79ef555555555687eecf78f3c7879ef7aaaaaaaaae0fdd8f7bc79ef1ef5555566fbb31ef1e7bdeaaab78f3de7aaaab78f3deaab33d5555583c3dbd55581ef5598f7b7aaab1e3dedef5bcdeaaab1ef66f555).1
private def s18 : State := .scan 3450951 6355200 41 4
private def z18 : Certificate := (decode 4096 0xf1e3c7bc1ef56f55555560f7ab23f76f1e78f0f3de7bdeaaaaaaaaaf0fdd8f0f1e7bd555bc79ef1ef5555561e7bd55663dedeaaaaaac1e1e3cf7aaab7bd55563c3c7bd559bd5559eaacc0f3d55bd583cf5566f560f3d558f0f6f6f55563c7bd9bd5558f556f5).1
private def s19 : State := .power 3591 6400 31 1 4
private def z19 : Certificate := (decode 4096 0x78f3c0f0f6f5556f56f55563c0f1e78f0f3de7bd55555555787eec7878f3de3deaaaaade1edeaaaaaac1e1e3deaadeaaadeab303cf556f560f0f6f55563c3dbdeb7aaab3d56f55563d7eaac1e1e3c3deaaab13f763c3c79ef1e7bd555555bc1ef1eaab1edeaaaaaaac1e1e3cf78f55555bc3dbd555558f7aaaab33301ef1ef555c1fbb1e1e3cf7bd5556f7aaaaac1e1edeaaadeab33f66f9e7ac7ab2aaab).1
private def s20 : State := .power 104139 192000 43 1 3
private def z20 : Certificate := (decode 4096 0x1e3def55558f7aaac1e1edeaaac78f7bd55563cf555678f1ef7aaaacc79eaaac1e7aab1e3def55558f1ef1ef556f1e7aaadeaaac7998f78f3d5566f33d6f55558f1eaaab).1
private def s21 : State := .scan 175057659 330816000 43 3
private def z21 : Certificate := (decode 4096 0x7b1e1e3cf7bd55561e7bd5560f7ab7aaaaaab3c787b378f3de3deaaaab1e7bc7aaacf7bd555555567bc7879ef3de780f7aaaaaaaaaaab13f76f3c7879ef3de781eaaaaaaaaaaad8fdd8f1ef1e7bc79ef5555556f1e7bc79eaaaaab78f3de3deaaaab1e7bc79eaaaaac79ef3d558f66f555555560f1ef7aaaac78f78f3de3d55556f7aaaac78f78f3de3d555566f1e7bdeaaacf555563c7bd5555).1
private def s22 : State := .power 3228309 6144000 47 1 2
private def z22 : Certificate := (decode 4096 0x1e3c7bc78f3c7879ef3de787aaaaaaaaaaab23f767bc79e3c3cf79ef55555555583c787bd55556f5555555563c7879ef3de780f3c7bc1ef55555555555555599fbb7879ef3de780f3c7bc3d55555555555555e9fbb78f1e78f0f3de7bcf07aaaaaaaaaaaac8fdd8f1e78f0f3de7bdeaaaaaaaaab30f3c7879ef3deaaaaaaaab1e78f0f3de7bdeaaaaaaaaac79e3c3cf5555567bd5555555558f1e7879ef3de780f3c7bdeaaaaaaaaaaaaad4fdd9bc0f3c7879ef3def55555555591fbb378f3c7879ef3de7bd5555555555e1fbb3de3cf1e1e7bcf7bd555555555661e78f0f3deaaaaaaacc79e3c3cf79eaaaaaaaac1ef56678f55679eaaaaaaaaab).1
private def s23 : State := .scan 138817287 270336000 59 2
private def z23 : Certificate := (decode 4096 0x79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd9ef3c079e3de0f78f1e78f55555555555555555e5fbb79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf76f3de7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaaac2fdd983c3cf79ef3c079e3deaaaaaaaaaaaab53f7663c3cf79ef3c079e3d555555555555727eecf3c7879ef3de780f3d555555555555f1fbb33cf1e1e7bcf79e0f55555555555b1fbb79e3c3cf79ef3c0f555555555556c7eecf3c7879ef3de781eaaaaaaaaaaaba3f760f1e1e7bcf7bd55555556678f0f3de7bcf55555555678f0f3d5566f55555555).1
private def s24 : State := .power 3228309 6144000 43 2 2
private def z24 : Certificate := (decode 4096 0x1e3c7bc79ef7aaaaaaaacf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555555555555555a2feec78f79e03cf1ef07bc78f3cf555555555555555757eede3de1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f767bcf1e1e7bcf79e03deaaaaaaaaaaabe3f760f1e1e7bcf7bd5555555679eaaaaaaaaaab3c3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7bd5555555555555555555555555555555555555555555eafeecc78f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9bc7bc3cf79ef3c079e3de1eaaaaaaaaaaaaaaf4fdd9e3c3cf79ef3c079e7aaaaaaaaaaaab93f766f3c7879ef3de780f3d555555555555f1fbb1e78f0f3de7bcf555555556780f3deaaacdeaaaaaaaaaaab).1
private def s25 : State := .scan 3228309 6144000 43 3
private def z25 : Certificate := (decode 4096 0xbf3cf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd9ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555555555560bfbb7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab19fdd8f0fd55567c79998f783de3deaaacf3dbd5556f1e7bc79ef55555598f3de3cf55558f1eab33d9eb7aaaade0f78f7aaab33de3cf7aaaab3de7ab33d99eb7aaaade3cf78f7aaab1ef59bdedeaaacc7bd555555).1
private def s26 : State := .scan 5426787429 10586112000 47 2
private def z26 : Certificate := (decode 4096 0xf1e03cf79e03c783de78f0f1e3cf1e1e7bd5555555555555555555555555555f87fbb78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c3d555555555555555555555555555555555555555555555555555555fefeec78f79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaaadefdd8f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefddbc1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb31e7bcf79e03cf1ef07bc78f3d5555555555555555617eecf1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f7660f3de7bcf01e78f78f5555555555555667eede1e7bcf79e03cf1ef0f555555555555557a7eec79e3c3cf79ef3c079eaaaaaaaaaaaab3c079ef3def555556607bd599ef55555555555555).1
private def s27 : State := .scan 100077579 190656000 43 3
private def z27 : Certificate := (decode 4096 0x3c78f78f3de1edeaaaaaaaaaccf078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac77f7663c781e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb378f1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaabb3f7679e1e7bcf79e03cf1ef5555555555555a9fbb37bc7879ef3de780f3c7aaaaaaaaaaaaab13f763cf1e1e7bcf79e0f555555555559e03cf79ef555559bd55555555555678f1ef1e78f0f3de7bcf01ef555555555555f1fbb3de3cf1e1e7bcf7bd5555555558f3c7879ef5555559eaaaaaaaab31e3de3cf78f3deaaaacf0f7aacf555566f1e3d9bd5bd555555).1
private def s28 : State := .scan 3102404949 5910528000 43 3
private def z28 : Certificate := (decode 4096 0xf1e3de1e7bd5f9fbb3c787bd556a7eec1e3c3deaaaab3d555555555679e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555555576bfbb1e3c079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaab1bf76f1e3cf79ef3c079e3de0f7bd55555555555555767eecf7bc7879ef3de780f3cf555555555555589fbb1e78f0f3de7bcf07aaaaaaaaaaacf3d555555555560f0f3deafcfddbc1ef5f1fbb3c3cf7aaac1ef567aaaaaaaaac78f78f79e3c3cf79ef3c1eaaaaaaaaaab63f760f591fbb378f3c7879ef3def55555555563cf1e1e7bd5555567aaaaaaaaac78783de3d55679edeaaab78f3de3deaaac7b378f56f555581ef1eaab3cf6f555663cf5bd555555).1
private def s29 : State := .power 104139 192000 31 2 3
private def z29 : Certificate := (decode 4096 0x1e3cf1e3c03d5637eede079ef3de787aaaaaaaecfdd9e78f0f3de7bdeaaaaaab13f760f1e1e7bcf7aaaaaaab3cf5555555555583c7bc3cf1e1e7bcf7bd55555556c7eecf0f3c7879ef3deaaaaaaaab078f0f3deaaaaab3d5555555563c3c1ef1ef5556787ab7aaaade0f5bd5555555558f1e78f1ef0f679e7bd5f9fbb0f0f7aabd3f7679eaaaaaaaaaaaccfd5563cf79e3c7bc79e03cf1ef07bc78f3c78f7bd555555555555555556d7eecf7bcf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd8f7879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd9e3c3cf1ef56f55555555555555559beaab).1
private def s30 : State := .scan 104139 192000 31 4
private def z30 : Certificate := (decode 4096 0x13f8f3c78f78f3de3cf55555555574fbb3331e78f1ef1e7bc7bd55555555566f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555bf7fbb0feacefd5560f0f7b8bf763c3de3cf7aaab43f763de3cf7aaaae0fdd83de3deaaacf78f7aaaaaaaaab078f0f3de3deaaaab07bc7aaadeaaaaac787bd6f55555599981ef6c7eec7878f3de3d555561e7bc7aaaab07bdeab3d55555560f1e1e7bd556f55558f7aaab33f66f9ef6f63d5bd5555).1
private def s31 : State := .power 3020031 5574400 43 1 3
private def z31 : Certificate := (decode 4096 0x3c3c79ef7aaaac3cf7aaadeaaab1ef55583c3c79ef1eaaaab7bd55563c3c79ef55566f1e7bd556f55558f1ef555560f0f1e7bdeaaab0f3deaab7aaaac3c79ef7aaabb7dd9878f7aab78f3def5555bd5558f1ef1e7bdeaaab78f3def5555bc79ef5558f3d55bd55563c7ab31eaaab).1
private def s32 : State := .scan 5076672111 9604691200 43 3
private def z32 : Certificate := (decode 4096 0x7bd5667eec7879ef1ef555607eec3cf78f7aaaaac79e1eadeaaaaaaab3cf0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd81ef5647eecc1e7bc7aaabf7dd8f3de3cf7aaaaab77dd879ef7aaab1e7bc79ef5555558f3de3d56f7b7aaaaaaaac1e1e3cf78f7aaaaab78f3d5555563c3c79ef7aaaade3cf78f7aaaaab0f3deaab1e7bc7aaaab7aaaac0f0f7aadeaacc7bd5555).1
private def s33 : State := .power 93620961 178380800 47 1 2
private def z33 : Certificate := (decode 4096 0x1e3de3cf0f7aac7bd555555558f1e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf76f1e79e78f0f3de7bcf07aaaaaaaaaaaba3f76f1e78f0f3de7bdeaaaaaaaaac79e3c3cf79ef5555555679eaaaaaaaaab1e3de7bcf79e03cf1ef07bc78f55555555555555557e7eecf3de7bcf01e78f783de7aaaaaaaaaaaaaaadcfddbc79ef3de780f3c7bc1ef55555555555555767eecc79e3cf1e1e7bcf79e1eaaaaaaaaaaac8fdd9bc79e3c3cf79ef7aaaaaaaaab1e78f0f3de7bcf55555555558f3c7879ef7aaaaaab3c7aaaaaaaaaab).1
private def s34 : State := .scan 4025701323 7848755200 47 2
private def z34 : Certificate := (decode 4096 0x3de3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7f767bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafd7f763cf1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f7663c1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb01e78f783de3c79e3c7bc1ef3def555555555555555555555637eedef01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaafafdd98f3de1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f767879ef3de780f3c7bdeaaaaaaaaaaaaad4fddbc7879ef3de780f3c7bd5555555555555c9fbb1e1e7bcf79e03cf1eaaaaaaaaaaaab93f763cf1e1e7bcf79e07aaaaaaaaaaab3c079ef3deaaaab0f3de7bdeaaaaac1ecf59ef55555555555555).1
private def s35 : State := .scan 93620961 178380800 43 3
private def z35 : Certificate := (decode 4096 0xf1e3de3cf787b3d55555555567bc78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfdfdd8f1e3cf1ef07bc78f3c78f783de7bc0f55555555555555555555559dfbb78f3def0f3de7bcf01e78f78f55555555555555e9fbb1e78f0f3de7bcf01ef555555555555678f0f3d555555555555558fd67c78f78f3de3cf7aaac3dbd555555663de3cf78f7aab78f7aacf55556f79ef1e78f0f7aaaaaaaac0fdd98f3de3deaacc3deab1e7aab1eaaaab78f3c3d5bd55598f555555).1
private def s36 : State := .scan 2902249791 5535379200 43 3
private def z36 : Certificate := (decode 4096 0x1e3c7bc79e79ef57e7eec3c3deaaf4fdd9eaaaaaaaaab3de03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f55555555555555555555555555555555555555555555555555555555711feec78f78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feede3cf78f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd8f1e1e7bcf79e03cf3d555555555555c9fbb3c7878f6f7aaaaaaaaaaaaaaab078f78f3c7bd7c7eec1ef567aaaaaaaaac78f78f1ecdef3c7879ef3de783d55555555556c7eec79e3c3cf79ef7aaaaaaaacf3d55555555563c3c79e1eacf55556f1e3d9bc7bd563dedeaaaaac3cf3dbd55598f555555).1
private def s37 : State := .power 3020031 5574400 31 1 3
private def z37 : Certificate := (decode 4096 0x78f3c78f0f6f1e3cf79ef3c3d555557e7eec3cf79ef3c3d555555767eec0f0f3de7bdeaaaaaae4fdd9e03cf79ef5555581ef3deaab1edef55555555555555560f07bcf07aaaabcbf76f1e79e78f0f3de7bdeaaaaaaab63f760f1e1e7bcf7aaaaaaab3cf55555555558f0f1e787bd561edeaaaaade3cf7aaaaaaaaaab1e1e3c7bc79e7eafdd83deb0bf7679eaaaaaaaaaae9f7667eaab1e7bcf3c78f3c7879e1e0f783de3cf1e1e7bcf0f555555555555555555555555555759feec78f0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb78f3de7bcf01e78f783de3c79ef5555555555555555697eede7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf763de1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f76780f3de7bcf07aaaaaaaab03de7bdeaaac79ef7aab1ef56f55555555555555559beaab).1
private def s38 : State := .scan 2715007869 5173248000 43 3
private def z38 : Certificate := (decode 4096 0x1e3c7bc1ef3deaac2fdd9e7879ef3deaaaabd3f760f1e1e7bd55555679eaaaaaaaaaab3def3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef55555555555555555555555555555555555555555555555561bfbb1e3c0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fddbc79e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd9ef1e1e7bcf79e03cf3d555555555555c9fbb1e78f0f3de7bcf07aaaaaaaaaaacf3d555555555560f07bcf7aab0bf76f0f1e1e7bd5555627eecf0f3c787bd55555583deacf5555555558f0f7bf3f766f1e78f0f3de7bcf07aaaaaaaaaabe3f761ef5d1fbb378f3c7879ef3def55555555563cf1e1e7bd5555567aaaaaaaaac78783de3deaaacf0f7aacf55556f1e7bc7bd5558f7acde3deab3d555581ef1ef5556787ab7aaab31e3d9bd5bd555555).1
private def s39 : State := .scan 87580899 161664000 31 4
private def z39 : Certificate := (decode 4096 0x78f3c78f1ef07bcf07aaaabcbf767879ef3de783d5555555d9fbb03c3cf79ef3c3d55555555727eecf1e1e7bdeaaaaaaaaaaaaaaacf1e3de0f3dbd56f55555555563c79e3c7bc3d9e3de7bd5585fbb0f0f3de7bd55557a7eecf3d555555555559beaab1e03c3cf79ef7aaaaaad4fdd8f079ef1e7bd55557efbb0f3de3cf7aaaaaac1ef1ef555679edeaaaaaaab078f0f3de3d555583deadeaaaaac78f5555663deac1e1e3cf7bd5556f7aaaac7878f3def55559bc7bd567aaaab1e7aaab3cf5bd5555).1
private def s40 : State := .scan 2539846071 4688262400 31 4
private def z40 : Certificate := (decode 4096 0x3c79e3c7803cf1ef55555737eede0f3de7bcf01ef555555556e7eec3c3cf79ef3c1eaaaaaaaab53f761e1e7bcf79e0f555555555727eec1e3c3cf79ef3c1eaaaaaaaaaab3c079ef3deaaaab07b7aaaaaaaaaaaaaac1e0f3de7bcf01e79eaaaaaaaaab73f76f078f0f3de7bcf07aaaaaaaaaabe3f767879e3c3cf79ef7aaaaaaaaab078f0f3deaaaaab3d5555555563c3c1ef1ef5556787bd567aaaab781edeadeaaaaaaaaac79e07878f3deaaac3deab7aaaac7bd5563dbd5555).1
private def s41 : State := .scan 82593 153600 47 4
private def z41 : Certificate := (decode 4096 0x78f5558f1ef1ef6f55bd55563c7bc1ef56f556f1e7bdeab3deaaadeaaac78f78f3de3deaaaab1e7adeaaccf663d5bd55563c79555).1
private def s42 : State := .scan 3551499 6758400 59 3
private def z42 : Certificate := (decode 4096 0x3de3cf78f3deaaaaab07bc7bd5559e7b7aaaade3cf78f3deaaaaab1e7bc79e7aaaaaab1e7bc79eaaab1e3d5667b3d6f5555bc79ef1e7bd55555663cf78f3c7aaaaaaac1ef1ef555667bc79eaaab3de7ab33d99eb7aaaac0f78f5559ef7aaab1e7bc7bd5558f7acdef6f55560f78f55599ef1eaab3def59bdededeaaac7bd55).1
private def s43 : State := .power 3551499 6758400 47 1 2
private def z43 : Certificate := (decode 4096 0x3c7aaac78f78f0f3de7bcf01e79eaaaaaaaaaaaae4fdd8f1e78f0f3de7bdeaaaaaaaab23f767879e3c3cf7aaaaaaab07bd5bd555555558f1e1e7bcf79e03cf1ef1eaaaaaaaaaaaaaccfddbc3cf79ef3c079e3def5555555555555e9fbb78f1e78f0f3de7bcf555555555647eec78f3c7879ef3deaaaaaaaaacc3cf1e1e7bcf7aaaaaaaaac79e3c3cf7bd555555563cf3d567bd5555555558f1e7879ef3de780f3c7bdeaaaaaaaaaaaaad4fdd9bde3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd99e3c3cf79ef3c079eaaaaaaaaaaaaf8fdd878f3c7879ef3def555555555787eecde3cf1e1e7bcf79ef5555555555787eecf78f3c7879ef3def55555555559879e3c3cf7aaaaaaab31e78f0f3deaaaaaaac1ef56678f55679eaaaaaaaaab).1
private def s44 : State := .power 82593 153600 43 2 3
private def z44 : Certificate := (decode 4096 0x1e3de1ecf5555558f0f7acf6f5555583c7bdeaaab1e3de3c3cf79ef3c079e7aaaaaaaaaaaab93f763c79e3c3cf79ef3c3d5555555555591fbb3de3cf1e1e7bcf7aaaaaaaaac1e3c3deaaaab7aaaaaaaab1e3de3cf78f3deaaaaab1e7bc7bd5559e7b7aaaade3cf78f5559ef7aaab3d555559e3c7bc7bcf1e1e7bcf79e0f55555555555b1fbb3de3cf1e1e7bcf7aaaaaaaaac1e3c3deaaaab3d55555555663c7bc79ef1e7bd5555563cf78f7aaab3c3d5bd55566f1e7bc7bd5558f7acdef6f55563cf7ab7aaaaaab).1
private def s45 : State := .scan 138838833 264652800 47 3
private def z45 : Certificate := (decode 4096 0x78f7bd55563c7bcf79e03cf1ef07bc78f3cf55555555555555555a5fbb78f1e1e7bcf79e03cf1ef5555555555555727eecf79e78f0f3de7bcf07aaaaaaaaaaaba3f760f1e1e7bcf7aaaaaaab3cf55555555558f1ef79ef3c079e3de0f78f1e7bd5555555555555555717eecde3cf79ef3c079e3de0f79eaaaaaaaaaaaaaaaecfdd8f78f0f3de7bcf01e7aaaaaaaaaaaac4fdd8f3c7879ef3de783d55555555556c7eecde3cf1e1e7bcf79eaaaaaaaaab1e78f0f3de7bdeaaaaaaab3c7aaaaaaaaaab1e3de7bc79e3c3cf7aaaaaaaab83f763cf78f3deaaaacf0f7aac7bd55555bde7bc79e3c3cf7bd55555555581fbb1e7bc79e7aaaaac78f7aab378f3d558f55555bc79ef1e7bd55559e1ef559eaaab1e7bc79eaaab1e3deaacc3deab1ef559eaaab1e3deb37bdbd5679bd555555).1
private def s46 : State := .scan 5970069819 11644723200 47 2
private def z46 : Certificate := (decode 4096 0x1ef783c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaf43fddbc78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef555555555555555555555555555555555555555555555555555559efeec78f79e3de0f78f1e78f1ef07bcf781ef5555555555555555555556f7eec3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eede079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eec079e3de0f78f1e78f1ef07bcf55555555555555555555637eec79ef3de780f3c7bc1ef1e3cf5555555555555555585fbb3c79ef3de780f3c7bc1ef55555555555555767eeccf0f3de7bcf01e78f78f55555555555555e9fbb3c3cf79ef3c079e3def55555555555556a7eec79e3c3cf79ef3c079eaaaaaaaaaaaab3c079ef3def555556607bd599ef55555555555555).1
private def s47 : State := .scan 82593 153600 37 4
private def z47 : Certificate := (decode 4096 0x78f1e3de3cf78f3d55555555560f1ef1e7bc7bd555555558f07b0f1ef55e1fbb3de3deaaaaac1ef1ef55687eecf78f7aaaaac1ef3d55bd555555566660f1e3de3cf79eaaaaaaaac1e3de3cf3dbd55555563c1e7bdeab03f760f7ab3d5560f6f559eaaaaab31e3c7bc79ef5555555678f1ef0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb1ef3de780f3c7bc1ef1e3cf3d5555555555555555697eecf78f3de7bcf01e78f783deaaaaaaaaaaaaaaecfdd81e1e7bcf79e03cf3d555555555555c9fbb3c7879ef7aaaaaaaaaaaaaaab2feb4feacc7f5f8f30fd55567d55).1
private def s48 : State := .scan 2560383 4915200 67 3
private def z48 : Certificate := (decode 4096 0x78f1e1e7bcf79e03deaaaaaaaaaaabe3f760f1e1e7bcf79e1eaaaaaaaaaacf3d55556678f0f3de7bcf01e78f5555555555555c9fbb31e3c3cf79ef3c07bd555555555557c7eecf1e1e7bcf79e03cf5555555555557c7eecf1e1e7bcf79e07aaaaaaaaaaaf8fdd83c7879ef3def5555555599e3c3cf79ef3deaaaaaaaab3c7879ef7aaaacdeaaaaab3c79e3c3cf79ef3c1eaaaaaaaaaaae8fdd9e78f0f3de7bcf07aaaaaaaaaaaba3f763cf1e1e7bcf7bd55555556780f7aab37aaaaacc0f1e1e7bd5555567aab1e78f0f3def555555678f555583c7879ef55555599e3c3cf79eaaaaaab3c7bd555587b33cf55bd555).1
private def s49 : State := .power 2560383 4915200 59 2 2
private def z49 : Certificate := (decode 4096 0x3de3cf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf7679e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaaafcfdd87879ef3de780f3c7bc7aaaaaaaaaaaaaaf4fdd9e3c3cf1ef56f555555555556f7bc1ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaf07f7663cf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf763cf79e03cf1ef07bc78f3cf55555555555555555a5fbb31ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaab0bf76f3de7bcf01e78f783de3c79eaaaaaaaaaaaaaaaaafcfdd8f7879ef3de780f3c7bc3d55555555555555e9fbb3c079ef3de783d55555555981ef3def555663cf7bd55bcf7bd558f7ab3def559eaaaaaaaaaaab).1
private def s50 : State := .scan 2560383 4915200 59 3
private def z50 : Certificate := (decode 4096 0x7ef0780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb37bcf01e78f783de3c79e3d555555555555555595fbb3def3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd99e7bcf79e03cf1ef07bc78f55555555555555557e7eeccf3de7bcf01e78f783de7aaaaaaaaaaaaaaadcfdd87879ef3de780f3c7bd555555555555e9fbb33c3cf79ef3c079e3def55555555555556a7eecf1e1e7bcf79e07aaaaaaaaacc3cf79ef7aab31ef5667bcf5567bd555555555555bc79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd8f3de7bcf01e78f783de3c7bd55555555555555557e7eecde3cf79ef3c079e3de0f7bd55555555555555767eec78f0f3de7bcf01e78f5555555555555c9fbb3c079ef3de787aaaaaaaacc3c79ef559bdedeaaaaaaaaaab31f55).1
private def s51 : State := .scan 120338001 235929600 73 2
private def z51 : Certificate := (decode 4096 0x79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaac27f7663cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bcf55555555555555555555555555555555b8feec3c1ef1e3cf1e3de0f79ef03c0f55555555555555555555590feecdef07bc78f3c78f783de7bc0f03cf79e3def55555555555555555555555555783fbb3c781e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb30f3de7bcf01e78f783de3c79ef5555555555555555598f79e03cf1ef07bc78f7aaaaaaaaaaaaaaab33de780f3c7bc1ef1e3cf55555555555555559e3c079e3de0f7aaaaaaaaaab33c079e3de0f79eaaaaaaaaaaacf01e78f783deaaaaaaaaacc079e3d559ef555555555555555).1
private def s52 : State := .scan 5655886047 11093606400 73 2
private def z52 : Certificate := (decode 4096 0x3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd9e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f55555555555555555555555555555555594feec78f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9e079e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf7660780f3c7bc1ef1e3cf1e3def555555555555555555b5fbb30f79e03cf1ef07bc78f3cf5555555555555555797eecf79e03cf1ef07bc78f3cf5555555555555555797eec7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaacf79e03cf1ef07bc78f3cf555555555555555559ef3c079e3de0f78f1ef55555555555555803cf1ef07bdeaaaaaaaaab30078f7aaacf1ef7aaab0f58f56f555555555555555).1
private def s53 : State := .power 2560383 4915200 47 2 2
private def z53 : Certificate := (decode 4096 0xf3c7bc783cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555556abfbb3de78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d55555555555555555555555555555555653fbb03de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f7678f0f3c7bcf01e78f783de3c79ef5555555555555555678f01e78f783de3c7aaaaaaaaaaaaab3c01e3deaab7aaaaaaaaaaaaaaaaaaab17dd9e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad73fddbc783cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f7679ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555dcfeecdf5555562fbb).1
private def s54 : State := .scan 110096469 216268800 101 2
private def z54 : Certificate := (decode 4096 0x3cf1ef07bc78f3deaaaaaaaaaabbbf7679e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb1e78f783de3c79e3c7bc1ef3de079eaaaaaaaaaaaaaaaaaaaaaab3bf761e78f783de3c79ef55555555555677eec79e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf761e78f783de3c79e3c7bc1ef3de07bd55555555555555555555557b7eecf00f3c7bc1ef7aaaaaaaaab1bf766f01e78f783de3c79e3c7bc1ef3d555555555555555555557d7eecf01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaacc03d9e3de0f78f1e7bd55555555559e3de0f78f1e7aaaaaaaaaacf1ef07bc78f555555558f783de3c7bd555555558f03def555660f555555555555).1
private def s55 : State := .scan 110096469 216268800 71 2
private def z55 : Certificate := (decode 4096 0x7bc7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab40ff7667bc1ef5556dbfbb7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb7f76f3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8dfdd87bcf781e079ef5555555556f3fbb30f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd9fdd9e3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaab51fdd987bc7bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaac07f7667d5555555).1
private def s56 : State := .scan 110096469 216268800 59 2
private def z56 : Certificate := (decode 4096 0x1e78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf43ff7679ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab157fddbc783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b53feecc7bc078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee3fdd9f555).1
private def s57 : State := .scan 4734148167 9304473600 73 2
private def z57 : Certificate := (decode 4096 0xf3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab80ff763c3c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba5fdd9e1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaac27f7661e0f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaab81fdd9bcf1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb3de1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf7601e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb301e78f783de3c79e7aaaaaaaaaaac1ef07bc78f3deaaaaaaaaacc7bc1ef3d55555555555555555555).1
private def s58 : State := .power 2560383 4915200 43 2 2
private def z58 : Certificate := (decode 4096 0xf78f7aaaf5f767bc7bf79feecf79e3de3cf783c079ef3c078f07bcf1e1e3d555555555555555555555555555701feec78f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad97f7678f0f07bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaab81fdd8f1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb3c1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf767803c7bc1ef1e3cf3d555555555560f783de3c79ef55555555563de07bd6f7aaaaaaaaaaaaaaaaaaaaaaaaf5f767bc7bcf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555679feecf7bd8c7fbb37d5557afbb).1
private def s59 : State := .scan 4304003823 8468889600 103 2
private def z59 : Certificate := (decode 4096 0x78f3c78f783de7bc0f03cf79e3de1eaaaaaaaaaaaaaaaaaaaaaaabd1fddbc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f767bc1ef1e3cf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaaaaaaaaae87f761ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaab41fdd9803c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaacf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaab1ef07bc78f3c78f783de7bd555555555555555563c0f78f1e78f1ef7aaaaaaaaaaacc1ef1e3cf3d55555bc0f3deaab1e7bd5563cf5555555555555555).1
private def s60 : State := .scan 4304003823 8468889600 67 2
private def z60 : Certificate := (decode 4096 0x7bc78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab8a7fdd9ef78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0787bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555ce7fbb1ef78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba0ff767803c0f3de78f783c78f7aaaaaaaaaaaaaaaaf17f76603c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaf27f7660f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaab71fdd9e3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555598feedf555555555).1
private def s61 : State := .scan 79371873 152524800 59 3
private def z61 : Certificate := (decode 4096 0x3de3cf3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf767bde780f3c7bc1ef1e3cf3d555555555555555d5fbb0f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f7678f0f3c7bcf0f5555679edeaaaaaaaaaaaab378f3c3cf79ef3c079e3de0f7aaaaaaaaaaaaaaaccfdd9bcf0f3de7bcf01e78f7bd5555555555555a9fbb1e78f0f3de7bcf03d555555555559e03cf79ef7aaaaab30f3deaaaaaaaab0f1e1e7bcf79e03deaaaaaaaaaaac4fdd83c7879ef3de787aaaaaaaaaab3cf55559bc79e3c3cf79ef3d555555559e03deaacdeaaaac79e3d55bd55555).1
private def s62 : State := .scan 3412990539 6711091200 73 2
private def z62 : Certificate := (decode 4096 0x781e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc8ff763def3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef55555555555555555555555555555555555555555555555561bfbb3c1ef07bcf781e079ef3c7bc1e3c78f78f3de3d5555555555555555555555555557d3fbb30f03de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feecdef783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd9ef3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eec3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd980f3c7bc1ef1e3cf1e3de7aaaaaaaaaaaaaab07bc1ef1e3cf3d555555555663de0f78f555555555555555555555).1
private def s63 : State := .scan 79371873 152524800 43 3
private def z63 : Certificate := (decode 4096 0x3c79ef1eaaaaedf766f78f79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab66ff76799faaab37dd9e3de3cf3de0f01e7bcf01e3c1ef3c7878f1e78f0f3cf55555555555555555555555555555555621feecf78f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fdd8f3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd9e3c3cf00f3c7bc1ef1e3cf1e3de0f7bd5555555555555555555637eecf1e03cf1ef07bc78f3cf55555555555555567803c7bc1ef7aaaaaab3c7aaaaaaaaaaaaaaaaaaaab57dd98f1f5555).1
private def s64 : State := .scan 2460528063 4728422400 47 3
private def z64 : Certificate := (decode 4096 0x7bc79ef1eaaaaab57ddbc7bc78f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1ef55555555555555555555555555555555555555555555555555555aefeecf7bde7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaade7f763c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feecf1e1e79e780f3c7bc1ef1e3cf1e3def555555555555555555757eecf1e03cf1ef07bc78f3cf55555555555555567803c7bc1ef555555bd55555555555555555572fbb1e1e3deaade3c3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eecf79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd8f3cf79ef3c079e3de0f7bd55555555555555b9fbb3c7879e3def559ef7aaaaaaaaaaaaac3cf55663cf79e1e7bcf79e03cf1ef5555555555555a9fbb1e78f0f3de7bcf01ef555555555555678f0f3d555555559e6f1e78f0f3de7bdeaaaaaaab3cf55560f5bd55555555).1
private def s65 : State := .power 82593 153600 31 3 3
private def z65 : Certificate := (decode 4096 0x3c79e7bc79ef1e78f1eaaaaaaaab37dd8f1ef1e7bc79e3c3cf3f57eedeaaaaaaaaaaaab97dd8f0f1e78f7af2fdd83cf79ef5556e7eecf3d5555556f078f0f3de7bd55555a9fbb078f0f3deaaaaab3cf555559e078f0f7aaaaacf5560f5bd5555555555558f3de7bc79eaaab03f76678f3de3cf5555576fbb7bc783deaad5bfdd9ef0f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d555555555555555555555555555555555555555555d47fbb1ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef555555555555555555555555555555555555555555555555c6feecf1e1e03de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555743fbb3de0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaf07f7678f1ef07bc78f3c78f783de7bc0f03d55555555555555555555555fdfbb3c01e3de0f78f1e78f1ef7aaaaaaaaaaaaaac1ef07bc78f3cf55555555558f781e3c7bd5556f3d5555555555555555555555566fbb3eaaab).1
private def s66 : State := .power 82593 153600 31 1 3
private def z66 : Certificate := (decode 4096 0xff1e79e7bc78f1e78f0f3c3c1ef5555555555555f67fbb3c7879e7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c3d5555555555555555555555555555555555558cfeecf3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd9e00f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaad07f7678f783de079e3c7bdeaaaaaac79e7aaaaaaaaaaaaaaaaaaaaaaaaaabf7dd9efeaab1e3cf5591fbb3331e3cf79eaaabb7dd9bc5fd5dbeece7f0fef5f76bf3c78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0cff766f1e1e079ef3c7bc1e3c7bd5555555555555574bfbb37bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae17f7678f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de7bd555555555555555555555555555555555556d3fbb33f5555562fbb1e3eaaaaaab).1
private def s67 : State := .scan 2395197 4608000 67 3
private def z67 : Certificate := (decode 4096 0x1e3de7bcf01e78f783de3c7bd555555555555555585fbb0f0f3de7bcf01e78f78f55555555555555e9fbb3c7879e3deadeaaaaaaaaaccf79ef3c079e3de0f78f1e7bd5555555555555555a5fbb31ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd9bcf79ef3c079e3de0f78f1ef55555555555555555f9fbb0f0f3de7bcf01e78f78f55555555555555e9fbb37879ef3de780f3c7bdeaaaaaaaaaaaabd3f7678f0f3de7bcf03d55555555661e7bcf7bd5598f7ab33de7aab3deaaaaaaaaaacf7879ef3de780f3c7bc1ef7aaaaaaaaaaaaaaab33f763de3c3cf79ef3c079e3d555555555555589fbb3c079ef3de787aaaaaaaacc3c7b37bdbd55555555981e3c3cf79ef3c07bd5555555555559e3c3cf5555555983c7879ef3de780f7aaaaaaaaaaaab33c7879ef3de781eaaaaaaaaaaacf1e1e7bcf79eaaaaab30f3cdef5555555583cf5599e3c3cf7bd55566f5559e3d55555).1
private def s68 : State := .scan 146107017 285696000 67 2
private def z68 : Certificate := (decode 4096 0x3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaaae07f76678f783de3c79e3c7bc1ef3de0781ef555555555555555555555555fdfbb3c1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb300f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb3780f3c7bc1ef1e3cf1e3de7aaaaaaaaaaaaaaaaaafafdd879ef3c079e3de0f78f1e7bd5555555555555555a5fbb37bcf79e03cf1ef07bc78f3cf55555555555555555717eecf1e1e7bcf79e03cf1ef1eaaaaaaaaaaaaab30f3de7bcf03d55555663de783d5555667bcf03d555559e3c3d55667bd59e6f555555555555).1
private def s69 : State := .scan 2395197 4608000 59 3
private def z69 : Certificate := (decode 4096 0x7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f763c7bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555555f0feec1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaae07f766f1e78f783de3c79e3c7bc1ef3de07bd55555555555555555555559dfbb1ef3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf767879ef3de780f3c7bc1ef1e3d5555555555555555f9fbb30f1e7bcf01e78f7aaaaaaaaab379ef3c079e3d555555559ef3c0f555580f5566f555555555555559bc79ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555a0feecf00f3c7bc1ef1e3cf1e3de0f79ef5555555555555555555558dfbb0f3de780f3c7bc1ef1e3cf3d5555555555555555697eecf1e1e78f79e0f555559e3c3d556f555555555555661fab1f55).1
private def s70 : State := .scan 5290990173 10400256000 73 2
private def z70 : Certificate := (decode 4096 0x3def1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555555555555555555741feec7bc0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef5555555555555555555555555555555555555555555558afeecf0f1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaad27f7661e3de0f78f1e78f1ef07bcf781e079ef55555555555555555555555e0feecdef1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9ef1e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaacefdd80f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd980f3c7bc1ef1e3cf3d555555555560f783de3c79e7aaaaaaaaaacc7bc1ef3d55555555555555555555).1
private def s71 : State := .scan 102993471 202752000 101 2
private def z71 : Certificate := (decode 4096 0x1e78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d55555555555555555555555555555555653fbb31e7ab89fdd9bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc3d5555555555555555555555555555555613fbb3cf1e3deaaad47f766f78f1e78f1ef07bcf781e079ef3c7bc1e3d55555555555555555555555555723fbb3c7bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555555f0feecc01e7aaccf1ef07bc78f3c78f783de7bc0f3d555555555555555555555678f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaacc7bc1ef1e3cf1eaaab1e78f5563d98f555555555555555555).1
private def s72 : State := .scan 102993471 202752000 71 2
private def z72 : Certificate := (decode 4096 0x3de3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef0787bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ba3feecde1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555837fbb1e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d55555555555555555555555555555555555555555555555555555555555555555555731feecf1e79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaed7f7661e7d5555555).1
private def s73 : State := .power 2395197 4608000 43 1 2
private def z73 : Certificate := (decode 4096 0x79ef55fbeecf3de3dfecff7678f0f3cf783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f7679e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feecf007bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb3c7bc1ef03cf1e3def55555560f1e3def555559e7aaaaaaaaaaaaaaaaaaaaaaaaaabf7dd98f1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf1e1e7879e03cf1ef3c7bc783c00f1e7bc003cf783c0f783c3c78f1e00f1e7bc0f0781e1e01e03c79ef3de0f03c78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacddff767d56efbb).1
private def s74 : State := .scan 4026326157 7939584000 79 2
private def z74 : Certificate := (decode 4096 0x1ef79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfc7fdd9e3c3c7bc1e7aaaadb7f766f79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f767bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc5fdd8f79ef03c0f3de7bd55555555556f3fbb301e3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadc7f761e3cf1e3de0f79ef03d5555555555555663fbb31ef07bc78f3c78f783de7bc0f03d55555555555555558f0f598f1ef3d55555555555555555555555555).1
private def s75 : State := .scan 74251107 147456000 283 2
private def z75 : Certificate := (decode 4096 0x3c1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555980f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac783de78f0f1e3cf1e1e78783de0f78f3c7bd555555555555555555555555555583de78f0f1e3cf1e1e78783deaaaaaaaaaaab1e0f0f3c3c7aaaaaaaacc7879e7aacf3d555555555555555555555555555555).1
private def s76 : State := .scan 74251107 147456000 251 2
private def z76 : Certificate := (decode 4096 0x1e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1ef555555555555555555555555555555555555555555555555555555555555c27fbb30780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab38ff7663c03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaca3fdd9bc079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab48ff763c780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef007bd555555555555555555555555555555555555555555555555555555555555555f87fbb01e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e0f5555555555555555555555555555555555555555555555555555555555761feecdf55555555).1
private def s77 : State := .scan 74251107 147456000 199 2
private def z77 : Certificate := (decode 4096 0x3de7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad3bfdd81e3de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555957fbb03c3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f7bd55555555555555555555555555555555555555555555555555555555ee7fbb379e3de1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de7bd5555555555555555555555555555555555555555555555555555555555555555555555555555729feec1f5555555555555).1
private def s78 : State := .scan 74251107 147456000 163 2
private def z78 : Certificate := (decode 4096 0x3def07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07801e3cf780079ef0781ef07878f1e3c01e3cf781e0f03c3c03c078f3de7bc1e078f1e00f7807bc0078f0f1e7bcf0f1e0f783c0787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf40ffdd9e3c7bc1ef00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556c0ffbb3df555555555).1
private def s79 : State := .scan 2395197 4608000 31 3
private def z79 : Certificate := (decode 4096 0x3de3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3cf55555555555555555555555555555555555555693fbb307bc780f0780f3de78f0f3de3c0f07bcf79e3c0f03c3c0f1e78f0f3c3cf01e78f79e3de3c1e0078f3de001e7bc1e07bc1e1e3c78f0078f3de0783c0f0f00f01e3cf79ef0781e3c7803de01ef001e3c3c79ef3c3c783de0f01e0f1e07bcf783c0f7807bc79ef0787803c003cf1e1e01ef3c3c03de7878f1e781ef001e3de3cf1e03c79ef1e78f03c78f01e78f03c3c79e000f00783c3cf1ef1e003c0f7807879e0780f07bcf0f1e3cf79e3c3cf78f07bc3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555565a7feec9fd55555d0feec7998f79ead0fdd9bde0feab43f7677e79bde3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab62ff7679faaab37dd98f3331f5555555).1
private def s80 : State := .scan 69460713 133785600 71 3
private def z80 : Certificate := (decode 4096 0xf3de7bcf01e78f783de3c79ef55555555555555555c5fbb03cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f7678f0f1e7bdeaac7bdeab3def5555555555983c3cf79ef3c079e3de3d55555555555557a7eecf1e1e78f7ab7aaaaaaaac79e1e7bcf79e03cf1ef7aaaaaaaaaaaaab53f76780f3de7bcf07aaaaaaaab303de7bdeaaacc79ef55bcf7bd558f7ab3def559eaaaaaaaac79e03cf79ef7aaaaab303deaccf7aaaaaacf1ef55555).1
private def s81 : State := .power 69460713 133785600 61 1 2
private def z81 : Certificate := (decode 4096 0x3c79ef1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaae07f7600f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9e3c3cf1ef3c079e3deaaaaaaaab3c780f3cf5555556783d5555555555555558f3de0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fdd9bde3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eec7bc079e3de0f78f1e78f1ef07bcf555555555555555555555f5fbb3c1ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaab0bf76607bcf79e03cf1ef07bd555555555555598f3de780f3c7bd555555555bcf79e03cf1ef7aaaaaaaaaac7bcf01e78f7aaaaaaaaacf79e03cf1ef7aaaaaaaaab3de780f3d55555803deaaab37aaaaaaaaaaaaab).1
private def s82 : State := .power 69460713 133785600 59 1 2
private def z82 : Certificate := (decode 4096 0x7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555555a6feec79ef0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb1e79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb3c7878f3de780f3c7bc1ef7aaaaaaaaaaaaac7bcf01e78f783deaaaaaaaaaaab3c780f3c7bd55555559e07aaaaaaaaaaaaaaaab7879ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf57f763cf78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555555a8feecdef07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feec7879e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaaaf6fdd9e0f79e03cf1ef07bc78f3cf5555555555555555797eecc3c79ef3c079e3de0f7aaaaaaaaaaaab379ef3c079e3de1eaaaaaaaaaab3de780f3c7bdeaaaaaaab0079e7aaaaab301eaaaaaaaaaaaaaaaab).1
private def s83 : State := .scan 3264653511 6421708800 79 2
private def z83 : Certificate := (decode 4096 0x79e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabddfdd9e0f79ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555555773fbb30f1e3c79e3c7bc1ef3de0781e7bcf1ef078f1ef55555555555555555555555555556a3fbb378f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9ef3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd878f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd980f3c7bc1ef1e3cf1e3de0f79ef55555555555555555583de0f78f1e78f1ef7aaaaaaaaaaaaacc7bc1ef1e3cf556f55555555555555555555).1
private def s84 : State := .power 69460713 133785600 47 1 2
private def z84 : Certificate := (decode 4096 0x1e7bcf5556efbb1e7bde1e787bd55555c17fbb1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7bd5555555555555555555555555555556a1feecf1e1e0f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd8f1e78f1ef07bcf781e079ef3c7bc1e3c7bd55555555555555555555555555598feecf07bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd9e00f1ef07bc78f3c78f783de7bc0f55555555555555555555583de0f78f1e78f1ef07bcf7bd555555555555555558f781e3c79e7aaaaab781e7bd5560f7ab7aaaaaaaaaaaaaaaaaaaaaaaaab77ddbc79ef1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03d55555555555555555555555555555555555555555555555555555555555555555555555555d27fbb1f555576fbb).1
private def s85 : State := .scan 2986810659 5886566400 113 2
private def z85 : Certificate := (decode 4096 0x3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaea7f76601ef1e3cf1e3de0f79ef03c0f3de78f7aaaaaaaaaaaaaaaaaaaaaaae47f767bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555623fbb03de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaad87f760f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555555d0feec781ef1e3cf1e3de0f79ef03c0f555555555555555555555983de3c79e3c7bc1ef3de07bd5555555555555556f03cf1e3de0f79ef1eaaaaaaaaaaab1e78f1ef07bcf781eaaaaaaaaaaaaac79e3c7bc1ef3def55555555560f1ef07bcf7aaaaaaaacc0f7bd559bd555555555555555).1
private def s86 : State := .scan 2986810659 5886566400 73 2
private def z86 : Certificate := (decode 4096 0x1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0b7fdd8f3c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555db7fbb3c01e7bcf7aaaaabc8ff7660f1ef078f1e3de3cf78f55555555555555e6feecc781e7bcf1ef078f1e3de3cf7bd5555555555555555558afeec781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555555b2feec0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaab25fddbc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f767bde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd9f5555555555).1
private def s87 : State := .scan 69460713 133785600 41 3
private def z87 : Certificate := (decode 4096 0xf3cf1e1e00f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaab78ff760f3de780f1e0f79e3c3c78f3c7879ef5555555555555555555555555751feecf0f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00ff767803de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac17f760f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb1ef00f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fddbc0f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaab1e78f1ef03cf781e07aaaaaaaac7bc0f03d55555559e03deaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae8fdd99ef1eab43f76f78f3c7879e79ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f7679e0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef555555555555555555555555555555555555555568bfbb3c00f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab71fdd9e3de0f781e78f1ef07bcf781e07aaaaaaaaaaaaaaaab078f1ef07bcf781ef555555555555678f1ef3d5555555555555555555555555555a1fbb3e7f5c1fbb0fe3cbf3f1e7d5555555).1
private def s88 : State := .scan 2153282103 4281139200 373 2
private def z88 : Certificate := (decode 4096 0x1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d555555555555555555555555555555555555555555555555555563c1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac079e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c7bd555555555555555555555555555555555555560783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab007bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879e1e78f03de3d5555555555555555555555555560f783c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaab07879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaab1e07bcf03c3cf3d5555555559ef3c07b3d555555555555555555555555555).1
private def s89 : State := .scan 2153282103 4281139200 313 2
private def z89 : Certificate := (decode 4096 0x1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadb3fdd81e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf55555555555555555555555555555555555555555555555555555555555555555555555555555555e67fbb007bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf53fdd807bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f7bd555555555555555555555555555555555555555555555555555555555555555555555555555560f783c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7bd555555555555555555555555555555555555555555555555555555555555555558f0f1f555555555555555).1
private def s90 : State := .scan 2153282103 4281139200 277 2
private def z90 : Certificate := (decode 4096 0x3de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556d5feec07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555a57fbb3de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0aff760f01e0f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f3d555555555555555555555555555555555555555555555555555555555555555555555555555555555557d9feedf555555555).1
private def s91 : State := .scan 2153282103 4281139200 241 2
private def z91 : Certificate := (decode 4096 0x1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f007bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555558c3feec1e1e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555565dfeec03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab56ff763c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555bd7fbb1f555555555).1
private def s92 : State := .scan 2014360677 3879936000 47 3
private def z92 : Certificate := (decode 4096 0x79ef1e7aaaaaddf7663c3c79ef1ef5555566f1e3c79e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555555e8feecf79e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaabfbf763c079e3de0f78f1e78f1ef07bcf7aaaaaaaaaaaaaaaaaaaaac6fdd9e3c3cf1ef3c079e3deaaaaaaaab3c780f7aaaaacf55555555555558f3def3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaababf763cf79ef3c079e3de0f78f1ef5555555555555555617eecf1e1e78f79e1eaaaacf3dbd555555555567bc79e1e7bcf79e03cf1ef5555555555555a9fbb3c7879e3deadeaaaaaaab1e78f0f3d55555bd55555555).1
private def s93 : State := .power 82593 153600 29 3 3
private def z93 : Certificate := (decode 4096 0x3de3cf79ef1e78f0f3def555555555c1fbb1e3cf78f3c7879ef3def55555555555576fbb1e1e3cf787f6fdd9e3c3cf1ef567bdeaaaaaaaaaaaab0f3de03d58dfbb3c7878f3deab1ef56f5555555555583cf3c3d55757eec1ef3def55585fbb3c7878f6f7aaaaaaaaab3c0f0f3de7bd55555a9fbb3c7879eaaaaaab079eab3d5555555555555bcf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f55555555555555555555555555555555555555653fbb1e79e7bd5747eecde7bc79e7bd571dfeecf1e1e780f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc5fdd9e07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab59fdd9e00f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f7678f783de079e3c7bc1ef3de07aaaaaaaaaaaaab078f1ef07bcf7bd5555555559e3d5555555555555555555555555707eecfaaaab).1
private def s94 : State := .power 1899639 3539200 43 1 3
private def z94 : Certificate := (decode 4096 0xf1e3c0f78f7aaab3c3deab7aaab079edeab7aaaaaab33c78f78f3c3cf79ef3c079e3deaaaaaaaaaaaab53f767bde78f0f3de7bcf07aaaaaaaaaaad8fdd8f3cf555555555598f1ef79e3c3cf79ef3c1eaaaaaaaaaab63f763def1e78f0f3de7bd555555555a1fbb3de3cf1e1ef55555567aaaaaacc7bcf78f3c7879ef55555555707eec79ef1e7bd55559ef1ef55bd55566f1e7bc79eaaab3de3deaacde3cf556f55563cf7bd66f7b7aacf37aaaaaaab).1
private def s95 : State := .scan 1899639 3539200 41 4
private def z95 : Certificate := (decode 4096 0x7bcf1e3de1ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaaad87f763c1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb3de7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf763cf1e07bcf79e0f555555678f7bd567bdeaaaaaaaaaaaaaaaab078f78f3de3cf555555555981ef0ff1fbb3c3deab7aaaaab307bdb1fbb0f78f55a1fbb3cf6f55559bc79ef1e78f0f7aaaaaaaacf78f3deaab7aaab1e7bc7bd56f55bd55555566f9e07bc1ef7aacf7bd5555598787b7aab379eaaaacc787bd66f7b7aab31e6f55555).1
private def s96 : State := .scan 58888809 113254400 59 3
private def z96 : Certificate := (decode 4096 0xf78f783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f767bc1e78f783de3c79e3c7bc1ef3de3d555555555555555555555adfbb1e78f03de7bcf01e79eaaaaaaaaacf1ef3c07bd5555559e3c1eaaadeaaaaaaaaaaaab378f3cf79ef3c079e3de0f78f1ef5555555555555555617eecde3cf79ef3c079e3de0f79eaaaaaaaaaaaaaaaecfdd8f3c079ef3de787aaaaaaaacc3cf79ef7aaab1e7bd566f7b3d55555555567bde1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f763cf1e07bd59eaaaaaaacde3cf01e7bcf7aaaaacc3cf5bd5555558f3cf5555555).1
private def s97 : State := .scan 58888809 113254400 47 3
private def z97 : Certificate := (decode 4096 0xf3de3cf1e1e3c79e3c3cf0f07bc1ef1e78f7aaaaaaaaaaaaaaaaaaaaaaaaadd3fdd9ef1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5dfdd8f3c781ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaaad07f7678f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf76780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9e00f1ef07bc78f3deaaaaaaaaaacf1e07bdeaaac3d5555555555555555555555ebeecc78f78f3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb9fdd9ef3c79e3c7bc1ef3de0781e7bcf1ef078f1ef555555555555555555555555555663fbb1e78f07bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf7678f79e03cf1ef07bdeaaaaaaaaaaaacf1e03cf1ef07bd55555555559e01edeaaaaaaaaaaaaaaaaaab31f555).1
private def s98 : State := .scan 2532218787 4983193600 101 2
private def z98 : Certificate := (decode 4096 0x3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd9bcf1e78f1ef07bcf781e079ef3c7bc1e3c7bd55555555555555555555555555598feec3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd9bc3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feec7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd55555555555555555555555555e0feecc079e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaab07bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaab30f07bc78f3c78f783def5555555555555566f07bc78f3c78f79eaaaaaaaaaaac1ef1e3cf3d5558f3cf559ef55555555555555555).1
private def s99 : State := .power 58888809 113254400 43 1 2
private def z99 : Certificate := (decode 4096 0x79ef1e7aaaabf7dd98f3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f0780f3def555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557ecffbb3de1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad0bfdd8f3c0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba5fdd9878f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd9f5555555556efbb).1
private def s100 : State := .power 1899639 3539200 31 1 3
private def z100 : Certificate := (decode 4096 0x78f3def3de3cf1e1e7bcf555555555581fbb3c78f783cf3de787aaaab4bf763cf1e07bcf7aaacf7bd5555555559e1e78f03deacf55555558f3d555555555555663cf3de3cf1e1e7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeb7f7678781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555555b2feecf0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555555673fbb3c03c78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaad47f7678f03de3c79e3c7bc1ef3de0781e7bcf1ef555555555555555555555555560f781e78f1ef07bcf781ef555555555555558f3c78f3dbd5555555555555555555555555555c1fbb33f3eaaab).1
private def s101 : State := .scan 68696645157 135636300800 97 2
private def z101 : Certificate := (decode 4096 0xf78f0f3c3c1ef07bc79e3c3cf79e07879ef5555555555555555555555555556f9feecf7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07bd555555555555555555555555555555555555555557b1feecf3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba0ff76780781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555555555555555555a2feecf1e1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555555b4feec1ef03cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaab3c78f03de7bc0f03cf79e3deaaaaaaaaaaaaaab078f781e079ef5555555559e03c0f55555580f6f55555555555555555555555555555).1
private def s102 : State := .power 1899639 3539200 29 2 3
private def z102 : Certificate := (decode 4096 0x7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaab1dfdd8f3de1e7bd555e9fbb37bcf1e1f55556c7eec7bc79ef555687eecc3de3cf78f3d5555566fbb30f1e7bc7aaaaacde3cf7bc78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555693fbb1e78f0f7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaacafdd9e3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab3c780f3c7bc1ef7aaaaaaaaaaacf0078f7aaacf5555555555555555563c78f7aab378f3c781ef3de780f3cf555555555678f79e0f555559e3c3d556f55555555563cf1eaaaaaaaaaaaaaab).1
private def s103 : State := .scan 1878742971 3581952000 47 3
private def z103 : Certificate := (decode 4096 0x3c1ef3c1eaaaaf2fddbc1e1e7bcf79e1eaaaaaaaad4fdd9e79e3c3cf79ef7aaaaaaaad8fdd83c7879ef3deaaaaaaacf3d55555555563c3cf7bd5697eecde79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f763c7879ef3de780f3cf555555555555727eec79e3c3deaaaab63f766f3cf1e1e7bcf79e1eaaaaaaaaaaba3f763cf1e1e7bcf7aaaaaaab3deaaaaaaaaac781ef1e78f0f3deaaaaaaaae0fdd83de3cf7aaaab3c3deab1ef555556f3de3cf1e1e7bd55555555c1fbb1e7bc79ef555563c7bd559bc7bd563deaaaaac0f78f3deaaaacf0f7aacf55558f3de3cf7aaaab1e3deaacc3deab1ef559eaaab1e3deb37bdbd5679bd555555).1
private def s104 : State := .scan 43691697 81408000 41 4
private def z104 : Certificate := (decode 4096 0xf1e3de03cf3d555edfbb3c7bcf01ef555555e5fbb079ef3de783d5555556e7eecf1e1e3cf7bd558f7ab3def5555555555555555583c79e03cf3d55555f5fbb0f3de7bcf01ef55555555f9fbb3c7879ef3de783d555555556a7eec1e3c3cf79ef3c3d55555555559e3c3cf555555555555563c0f3c7879ef3de787aaaaaaaaaaae8fdd83de3cf1e1e7bcf7aaaaaaaaaab3c3cf7aaac1ef56f55555607bc79e3c3deaaaaaaab3c3cf7aaac3dbd555560f0f7aacf5567bd5555555663c78f03de3cf7aaaab3c3deab1ef5555583cf6f55bd5555559f583c3c1ef1ef555679edeaaab79eaaaac780f3de3cf7aaaaaac1ef1ef555679edeaaab378f3def558f66f5558f555558f1ef6f55555).1
private def s105 : State := .scan 1354442607 2605056000 59 3
private def z105 : Certificate := (decode 4096 0x1e3cf787bd95fbb3cf5555555bc79ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555a0feecf780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaab1bf763de7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd9e3c3cf1ef3c1eaaaab3c787aaadeaaaaaaaaaaaab0f3de1ef717eecf3d55555598f1f0bf766f3cf79ef3c079e3de0f7bd55555555555555b9fbb1e7879ef3de780f3c7bd5555555555556a7eecf1e1e3cf7aadef55555555563c1ef567aaacc1edeab1e78f0f3de7bcf07aaaaaaaaaaacf3d5558f3cf55bd55555).1
private def s106 : State := .power 1354442607 2605056000 43 1 2
private def z106 : Certificate := (decode 4096 0x1e79ef1e78f0f3de7bcf555555555555fbeec79ef0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f0f555555555555555555555555555555555555555555555625feec783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaec3fdd9e3c3cf3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fddbcf1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f76787bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaf87f767803c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555560f783de3c79e3c7bc1ef3de3d5555555555555555558f781e3c79e7aaaaab781e79eaaac1ef56f55555555555555555555555556efbb).1
private def s107 : State := .power 43691697 81408000 31 1 3
private def z107 : Certificate := (decode 4096 0x1e3cf7bcf78f3c7879ef3de783d5555555555555607eecf1e3de0f1ef3c079e7aaaaaaabcbf760f3de7bcf01ef555555556e7eecf1e1e78f7bd567bdeaaaaaaaaaab3c07879ef3de783d555555555c9fbb3c7879ef7aaaaaaaac1e7aadeaaaaaaaaaaaac79e7bc79e3c3cf79ef5555555555c1fbb33f0f78f3de3cf1e1e7bdeaaaaaaaaaaabd7dd8f78f7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c3d55555555555555555555555555555555555555555555555555555555555555555555ac7fbb3def79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d555555555555555555555555555555555555555555555561bfbb1e0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb3c7879ef0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaabdbf7679e03cf1ef07bc78f3c78f783def555555555555555555557d7eecf0078f783de3c7bd5555555559e3def5555555555555555555556afbb1e3eaaaaaab).1
private def s108 : State := .scan 1267059213 2442240000 61 3
private def z108 : Certificate := (decode 4096 0x78f3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c07bd555555555555555555555555555555555594feecf787bc78f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaab61fdd8f3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd9e3c3cf1ef3c079e3de0f7aaaaaaaaaaaacf1e03cf1ef55555556781eaaaaaaaaaaaaaaab1e7bc1e78f783de3c79e3c7bc1ef3def555555555555555555556b7eec79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd9e3c3cf1ef3c07bd5555559e3c1eaaadeaaaaaaaaaab1e3cf5559bc78f3de7bcf01e78f783def555555555555555d9fbb3c7879e3def559ef7aaaaaaaaab1e78f0f3def5555556f55555).1
private def s109 : State := .scan 1267059213 2442240000 31 3
private def z109 : Certificate := (decode 4096 0x1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef555555555555555555555555555555555555555555fcfeec79ef1e1e7bcf7aaaaaab13f766f78f3c7879ef1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb7f7678f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf97f767803c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd9e3de0f781e78f1ef07bcf781e079ef55555555555555555583c78f783de7bc0f03d55555555555555678f1ef078f7ab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc3f761e7bc79e3c3cf79ef55555555555fbeecc7878f3de3cf1e1e7aaaaaaaaaab37d5555555).1
private def s110 : State := .scan 1004909031 1872390400 43 4
private def z110 : Certificate := (decode 4096 0x3c3de7bcf01e78f783de3c79ef55555555555555555c5fbb1e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd81e1e7bcf79e03cf3d555555555555c9fbb3c79e3c3cf79ef3c3d5555555555747eec1e3c3cf79ef555555567aaaaaaaaac781ef1e78f0f3deaaaaaaaae0fdd83de3cf7aaaab3c3deab1ef55555607bc79ef555563c7bd5587bd567aaaac0f7adef559ef555555560f01e7bc79ef55555583de3d5567bdeaaab03def559eaacf555563c7bd5555).1
private def s111 : State := .scan 31152179961 59916492800 59 3
private def z111 : Certificate := (decode 4096 0xf07bc1ef1e3cf7aaaaaaaab41fdd9e01e78f783de3c7aaaaaaaaaaaac6fdd879ef3c079e3de0f7bd555555555555a5fbb3c7878f3de780f7aaaaaaac7bcf07aaaaacf1e1eaab7aaaaaaaaaaaaade079ef3de780f3c7bc1ef7aaaaaaaaaaaaaafcfdd8f3de7bcf01e78f783deaaaaaaaaaaaaab73f760f0f3de7bcf01e78f7aaaaaaaaaaaaad4fdd9e03cf79ef3c3d5555555607bcf7aaac79ef55bdeaaaaaaaaac1e1e7bcf79e03cf1ef5555555555555a9fbb078f0f3de7bcf01ef555555555555678f0f3d555555581e3c3cf79ef3c1eaaaaaaaaaab3c079ef3deaaaab07b7aaaaaab0780f7aab7aaacf555555).1
private def s112 : State := .scan 29142361899 56171712000 59 3
private def z112 : Certificate := (decode 4096 0x78f3c78f3deaaacc7f7607bc1ef1e3d5555555c0feecf1e1e78f79e03cf1ef1eaaaaaaaaaacf1e03cf1ef555555567807b7aaaaaaaaaaaaaaaaab07b3c1ef1e3deaaaaad87f760f3c7bc1ef1e3d555555555ddfbb3c7878f3de780f3c7bc7aaaaaaaaaaac7bcf01e78f7aaaaaaaaacf1e03cf1ef55555556781eaaaaaaaaaaaaaaab0781e78f783def555555556b7eec1ef3c079e3de0f7aaaaaaaaaaabcbf7678f0f1e7bcf01ef55555558f79e03deaaaaaacf1e0f5556f555555555559e03cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f7678f0f1e7bdeaac7bdeab3def55555555560f1e1e3cf7aadef55555567bd555555).1
private def s113 : State := .power 3591 6400 23 3 4
private def z113 : Certificate := (decode 4096 0x3c7bc79ef78f3c7879ef3de780f3c7bdeaaaaaaaaaaaaaaaabc3f7678f3de3cf1e1e7bcf3def5c8feecf0078f78f5555678f5555555555555555556efbb1e2feaaaaaaade3cf78f3de3cf1e1e1efc7f7678f5763fbb3c3def55f0feecf0078f783deaaaaab07bc7aaab1ef7aaaaaaaaaaaaaaaaaaab77dd9e3de3cf78f3c78783cf1ef07bdeaaaaaaacefdd83cf1ef07bdeaaaaaaabdbf7679e03cf1ef07bd555555555f5fbb3c01e3deaab07bd563d55555555555555555555abeec793faaaaaaac79e3faaaaac7bc79ef79e3c3cf79ef3c1eaaaaaaaaaab63f7679ef1e78f0f3de7bcf07aaaaaaaaaaaaab83f763c3c79ef1e78f0f3cf79e03deaaaaacafdd9e3c07bd55556783d55555555555555561e7bc3fc3fbb3c7878f3de780f7aaaaaaac7bcf01ef555555678f07aaab3c1eaaaaaaaaaaaaaaac79e07bcf01e79eaaaaaaaf2fdd9e3c3c79ef3c3d555563de787aaaab3c787aaadeaaaaaaaaac1e3c3c79ef3c3d555563def559ef7aaaaaaaacf1eaaaaaaaaaaaaaabbf67e3cfaaaab).1
private def s114 : State := .scan 3591 6400 23 5
private def z114 : Certificate := (decode 4096 0x21ff01ff3eff1e6ff5555657fbc3c0f3de78f783c78f1ef1e7bc1e03cf5555555555555555555555555574bfbb1e3de0f79ef3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae90ffdd80f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad15ff76079ef3c0f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555770ffbb2ff555555555555555555e4feec7b3fd5569fee3fc0ff55563f7f6bfb9fc79e3fb3bf1edec7ab1eaaaaab3f6f83c7adeab33de7adeab33def67bdbd596655555).1
private def s115 : State := .scan 2115099 3901440 41 4
private def z115 : Certificate := (decode 4096 0xf1e3c7bc1ef1ef555679edeaaaaaaab07879ef3deaaaaab93f76f1e1e7bcf79e03deaaaaaaaaaaac4fdd8f03cf78f3deaaaaaddf76f1e7bc79ef55555561e7bc7bd5555663cf78f5558f7acdef6f5555555583c3c79ef1ef555556f0f6f5555563c3c79ef1ef5555566f3d55558f3d55566078f7bd5556f560f1ef7aaaaccf5583c7bdeaaab1e1e3cf7aaab78f3deaaadef55558f1ef1ef5566f55563c7aaaacf7b3d6f55).1
private def s116 : State := .scan 61337871 117043200 43 3
private def z116 : Certificate := (decode 4096 0x1e3c7bc79e7bcf7aae2fdd81e7bd55d9fbb3cf5555555555599e78783de0f78f3c7879ef3c0f0f3c3cf1e0f555555555555555555555555555555b17fbb31e3c7bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555555f0feecde3de780f3c7bc1ef1e3cf1e3de7aaaaaaaaaaaaaaaaaaaeafdd9ef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaab4bf766f79ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaabf3f763cf0f3de7bcf01e78f7bd5555555555555a9fbb3c079ef3de783d555555559878f3deab379ef7aacf55555555555555559e3c7bc79e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd9ef1e1e7bcf79e03cf3d555555555555c9fbb1e78f0f3de7bcf07aaaaaaaaaaacf3d555555555663c7bc79ef1e78f0f7aaaaaaaacf78f3deaab1ef6f5555566f1e7bc7bd559bc7bd567aab3def59bd5555555).1
private def s117 : State := .scan 1978641 3657600 31 4
private def z117 : Certificate := (decode 4096 0x1e3cf79e3c7bc0f3c7bc1ef55555559dfbb3cf79e03cf1ef5555555595fbb0f3de7bcf01e79eaaaaaaaaafcfdd9e3c3cf1ef3c3d55559e7b7aaaaaaaaaaaaaaaaacf1e3de0f0f7aac7bd5559ef5555555555663cf3c78f78f1ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555703fbb3de03cf1ef07bc78f3c78f783de7bd55555555555555555555637eec7bcf79e03cf1ef07bc78f3cf55555555555555555a5fbb3c7879e3de783d5555678f0f555bd5555555555555555d3eecdf5558f3de1ef7abcbf7663c3de3cf7aaab43f766f79ef1e78f0f3deaaaaaaaab03f763cf78f3deaaaac78f559bc7bd563deaaaaaaaaac1e3de0f78f7aaab3cf6f555555598f0f7acdeaaaab31e3deaab33c7878f3de3deaaaaacde3cf7ab3deaaaaaacc78f37aaaab3cf59bd5555).1
private def s118 : State := .scan 57380589 106192320 41 4
private def z118 : Certificate := (decode 4096 0xf01e78f7aaaaaabebf763c1e78f0f3de7bcf0f55555555555d1fbb3c79e3c3cf79ef7aaaaaaaaabc3f763cf0f3deaab0f6f55555555560f1e3cf78f3deaaaabf7dd8f3c3d5bd55555563c07bd56f5bd5555663c7bd5560f0f1e7bc79ef5555556f1e7bdeaaaaaab1e1e3cf78f3deaaaaaacde3cf78f7aaaaac78f66f55555563c3deb7bdbd6f5555678f1ef5556f55).1
private def s119 : State := .scan 1778798259 3398154240 43 3
private def z119 : Certificate := (decode 4096 0x1e3c7bc79e07aac6fdd879ef3c1eaaaab4bf7678f0f3c7bd59ef7aaaaaaaaaaaaaaaaacf1e3c7bc783c78f78f1e7bd5555555555555555e43feec78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fddbc79ef79e03cf1ef07bc78f3cf555555555555555757eec7bcf79ef3c079e3de0f78f1eaaaaaaaaaaaaaaaafcfdd9e3c3cf79ef3c1eaaaaac7bcf0f5555679edeaaaaaaaaaaaaaaaab078f78f3c3cf79ef3c3d555555767eec0f0f3de7bdeaaaaaae4fdd9e3c3c7b7bd555555555555558f1ef1e1ef5b9fbb37bc3cf79ef3c079e3de3d55555555555557a7eec7bc7879ef3de780f7aaaaaaaaaaab13f7678f0f3d55555555555558f0f1e7879e3c3deaaaaaac1ef56f555556f1e3c79ef55566f1e78f0f7aaaaaab1e7bd5bd55555879e1e7bd5560f7ab7aaaaacc781ef559eaccf6f6f55555555).1
private def s120 : State := .power 68229 121920 29 2 4
private def z120 : Certificate := (decode 4096 0x3de3cf79e3c7bc1e78f783def5555555ddfbb3cf3c079e3de0f7aaaaaaaaaababf760f79ef3c079e3de3d5555555555585fbb3c7879e3de787aaaab3cf6f555555555555555559e3c7bc1e1ef558f7aaab3cf6f555555555558f3c78f7aaadeaaab78f3def1e3de3cf079e3de3d555557b7eec3cf01e78f7aaaaaaababf7678f0f3c7bcf07aaaaacf1e0f5556f5555555555555555b3eecf1e3de3cf1eb7aaaaaaaaaaac79ef1e3de3cf1ee07f7600f7aaae6fdd9e3c3c79ef7aab1ef7aacf7bd5555555555555556cfbb33f5558f3eaab).1
private def s121 : State := .power 1569267 2926080 43 1 3
private def z121 : Certificate := (decode 4096 0x3c78f03de3cf7aaaab3c3deab0f6f5555583c3d5bd56f5555556678f1ef1e3cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f767bde3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd8f3c7879ef3de783d5555555555679eaaaaaaaaab31e3def1e78f0f3de7bdeaaaaaaaaaf0fdd8f3de3cf1e1ef555555559ef1e7bd5563dedeaaaaaccf663cf78f3cf555559ef1e7bd5559bc79eaac7bdbd555563cf78f559bcf5bd567bdeb37aaaaaaab).1
private def s122 : State := .scan 2637937827 5041635840 43 3
private def z122 : Certificate := (decode 4096 0xf3c78f7bcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd8f78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feecf7bc079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafdd8f79ef3c079e3de0f78f1e7bd5555555555555555a5fbb3c7879e3de783d5555678f0f555bd555555555555555560f1ef1e79ef7e7eec79eaaaaaaaab31e0f607bd591fbb3c3deab1ef5555566f1ef78f3c7879ef3deaaaaaaaaad0fdd8f7acde3cf1e1ef55555563cf7ab7aaaaac78f66f1ef558f7b7aaab3cdef6f55555555).1
private def s123 : State := .scan 48647277 93634560 67 3
private def z123 : Certificate := (decode 4096 0xf3def3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf766f7bcf79e03cf1ef07bc78f3cf55555555555555555717eec7879ef3de780f3c7bc1ef7aaaaaaaaaaaaaaab33f76780f3de7bcf01ef55555555559878f3def5566f3de7aab3def6f555555555559ef3cf79ef3c079e3de0f7bd55555555555555b9fbb07879ef3de780f3c7bd5555555555556a7eecf1e1e78f7ab7aaaaaaaab378f78f0f3de7bcf01e78f5555555555555627eecf01e7bcf7bd555559878f66f555555563cf01e7bcf7aaaaacdeaab3cf55555).1
private def s124 : State := .scan 48647277 93634560 47 3
private def z124 : Certificate := (decode 4096 0xf7bc79ef3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d5555555555555555555555555555555555555555cc7fbb1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555596feecf1e1e79e0f78f1e78f1ef07bcf781e079ef3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaab21fdd9e78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaab01fdd9e03cf1ef07bcf5555555555555555555555559beecc78f78f3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd9ef78f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555580feec780f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaab1bf7678f0f3c7bcf01e78f7aaaaaaaaacf1e03cf3d555555bd55555555555566f1f55555).1
private def s125 : State := .scan 2091832911 4119920640 79 2
private def z125 : Certificate := (decode 4096 0xf0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf33fdd9e078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaad77f7661e07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf0f55555555555555555555555555555555555ecfeecde7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3cf555555555555555555555555555555555555f4feecf79e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555555f8feec3c79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab31fdd980f07bc1ef1e3cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaaaaaaaaacc7bc1ef1e3cf1e3de7aaaaaaac79e3c7bcf5555561eb31ef555555555555555555555555).1
private def s126 : State := .scan 48647277 93634560 41 3
private def z126 : Certificate := (decode 4096 0xf78f3c7879e78f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7f7678f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555555dafeecf01e78f783de079e3c7bc1ef3de0781e7bcf1ef5555555555555555555558f3c78f783c7bdeab3cf655555555555555555555555555555555e1fbb31ef1e7bd555707eeccf1e3cf79ef1eaaaaaabf9bff767bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb87fdd87eaaafdf767d5).1
private def s127 : State := .scan 1319753547 2548615680 43 3
private def z127 : Certificate := (decode 4096 0x7bc7879ef7bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaab0aff76787bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab54ff76780f3c7bc1ef03de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab69fdd81e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f555555555555555555555555555555555793fbb3c78f783c7bc0f03cf79e3de0f3d5555555555555559e03c0f3de78f783deaaaaaaaaaaaaac003cf79e3deaaaaaaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac4fdd83cf1e1ef55555591fbb31e1e3cf78f3cf55555559bc79ef79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd5555555555555555555555555555555555555555fcfeec79e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def5555555555555555555555555555555f8feecf1e1e78f01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaab6bf7678f01e78f783de3c79e7aaaaaaaaaaaaaaab3c1eaaaaaaaaaaaaaaac78f1e7aaacde3de03cf1ef07bc78f3c78f783def555555555555555555557d7eecf1e1e78f79e03cf1ef5555555559e3c07bd55556f55555555563cf1e1e78f79e0f555559e3c3d556f555555559e3d55555555555).1
private def s128 : State := .power 68229 121920 23 3 4
private def z128 : Certificate := (decode 4096 0x3c79ef55561e7bd5563cf7bd5555587b378f3de3cf1e1e7bcf79e03cf1ef0f55555555555555555591fbb3c78f783c79e3de0f78f1e7bd5555555555777eec1e03cf1ef07bc78f5555555555555b5fbb3c7879e3de780f3cf555555559e3c07bd55556f555555555559e0f3de7bcf01e78f783def55555555555555f9fbb3c7879e3de787aaaab3cf6f55555555560f1e1e78f7ab7aaaaaab7aaaaaaaaaaaab1e7bcf1e3c1ef1e78f0f3de7bd555555555a1fbb3c3cf1e1ef55555560f7ab7aaaaac1e1e7bd5561edeaaacf1eb7aaaaaaaacf1e7aaaaaaaab).1
private def s129 : State := .scan 68229 121920 23 5
private def z129 : Certificate := (decode 4096 0x3fcc7bcf3de780f1e0f79ef5555555555557d1feec79ef3de7bd557e7eecf7f55566f1e7bdef1e78f0f3de7bdeaaaaaaaaab43f7678f1ef079e03deaaabebf761ef3de783d55555c5fbb3c7879e3def559ef7aaaaaaaaaaacf00f3de7bcf0f5555555667eecf1e1e78f7ab7aaaaaaaac1e3c3cf555556f555555555555663cbfaab1e7cfecc7f3c78783def559ef7aaaacde3cf5bd5555598f1e6f55555555565f9fb78f3c0f1ef7aaaadeadeaaac783c78f783de3deaaacf3dbd55555556f59bc1e3def555599eab7aaab1e7d558f3de7bd5bd66f55555).1
private def s130 : State := .power 1296351 2316800 31 1 4
private def z130 : Certificate := (decode 4096 0x1e3cf03c7bdeaaab7ab7aaab1e078f0f3de7bcf01e79eaaaaaaaaaaaab13f763c3c79ef1e7bd555555bc1ef1eaab1ef5bdeaaaaaaab07878f3de3d55556f0f6f5555563deaaacc0f1ef7aaaadeac1e1e3cf7aaab7bd55563c3c79ef5556f1e7aaac3deab37aaaac799eaaacf7b7aaaab).1
private def s131 : State := .scan 37594179 69504000 41 4
private def z131 : Certificate := (decode 4096 0x787bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf763c3de3cf1e1e7bcf7aaaaaaaaab43f763de3cf1e1e7bd55555555c1fbb07bc79ef55556787bd563deaaaaaaaaac1e3c3cf78f3deaaaaab07bc7bd5559ef7aaaaaaac787bd6f5555598f1ef55583c3c79ef1ef555556f07bd5bd555558f0f1e7bc7bd555559bc79ef1ef555558f3d6f5555563c7bd55558f63cf556f55).1
private def s132 : State := .scan 1165419549 2224128000 47 3
private def z132 : Certificate := (decode 4096 0xf0079e3de0f7aaaaaaaab9bf76f079ef3de780f3c7bc7aaaaaaaaaaaab73f76787879ef3de780f3c7bd5555555555555c9fbb078f0f3de7bcf07aaaaaaaaaaacf1e1e7aaaaaaaaaaaaab1e0079e3deaaaaab1bf766f1e1e7bcf79e03cf1ef07bd55555555555555667eec3c3cf79ef3c3d55555555a9fbb37bc7879ef3de780f7aaaaaaaaaaab13f763cf1e1e7bcf79e1eaaaaaaaaaacf01ef5566f555555555558f0f07bc79e3c3cf7aaaaaaaaacf0f3deaab0f6f555556f1e7bc79e3c3deaaaaaaab1e3cf7aaab378f3deaab1e7adeaaaaac0f78f3c787bd555555567879ef55587b7aaaaacc78f1ef55661eac7bd567aab0f6f59bd555555).1
private def s133 : State := .power 1165419549 2224128000 43 1 2
private def z133 : Certificate := (decode 4096 0xf3c78f7803cf1ef07bdeaaaaaaaab9bf7679e7bcf01e78f783deaaaaaaaaaaab4bf76079ef3de780f3c7bc1ef55555555555555767eecf1e1e78f7bd567bdeaaaaaaaaaaaaaaaab3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03d5555555555555555555555555555555555555555555555555555555555555555555555555555555867fbb1e1ec3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feecf7bc1fdd98f3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd8f3de783d5555697eecc7bcf79e0f55555585fbb79ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaabf3f763de1e7bcf79e03cf1ef1eaaaaaaaaaaaaabd3f76780f3deaaacc3cf79ef55bcf7ab7aaaaaaaaaaaaaaab).1
private def s134 : State := .scan 33797166921 64573849600 43 3
private def z134 : Certificate := (decode 4096 0x1e78f03c7bc1ef7aaaaaabc9fddbc7803cf1ef07bc78f3cf555555555555558dfbb1e03cf1ef07bc78f3cf555555555555555b5fbb07bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf76780f3de7bcf01e78f7aaaaaaaaaaaab03de7bcf01ef555555558f3de783d555558f79e1eaaaacf3dbd5555555555555555678f0f3c7bc1ef1e3cf1e3def55555555555555bdfbb78f3c1e7bcf79e03cf1ef07bd55555555555555667eec3c7879ef3de780f3cf555555555555589fbb3c7878f6f555555555555558f0f1e7879e3c3deaaaaaac1ef56f555556f1e07ab7acf6f55555555).1
private def s135 : State := .power 1296351 2316800 29 1 4
private def z135 : Certificate := (decode 4096 0x1eb7ac7ac79e3faaac79e07878f3de3cf7aaaaaab0f3de3deaaaab1e7aaaaaac787bd6f555560f1eaab7aaaaac7ac79ef3c78f783cf1ef07bc78f3cf55555555555777eecf3cf01e78f783de3c79ef555555555555555d5fbb0f3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaabf3f7678f0f3c7bcf0f5555679edeaaaaaaaaaaaaaaaab3c78f783c3deab1ef555679edeaaaaaaaaaab1e79e3c7bc3de0f78f1ef5555555e0feecf01e78f783def555555555cdfbb07bcf01e78f783deaaaaaaaaaaaf2fdd9e3c3c79ef3c07bd55555563de780f7aaaaaab3c787aaadeaaaaaaaaaaaaaaaae9f7677e3f55558f3eaab).1
private def s136 : State := .scan 1282091139 2446540800 59 3
private def z136 : Certificate := (decode 4096 0xf1e78f0f3de7bdeaaaaaaaaaf0fdd83de3cf1e1ef555555559e1e7bd5561edeaaaaadef1e78f0f3de7bdeaaaaaaaaaf0fdd8f3de3cf1e1ef555555558f1e7bd5559bc79ef5558f3d6f55555607bc79ef55556787bd561edeaaaab1e7bc79ef555563c79ef555661ef558f3d558f7b7aaaaac78f1ef55661eac7bd567aab1ef59bd555).1
private def s137 : State := .scan 29816073 55603200 43 4
private def z137 : Certificate := (decode 4096 0x78f1e07bc79e3c3deaaaaaaab3c3cf7aaac3dbd555560f0f7aacf5567bd555555583c00f3c7bc1ef5555555558dfbb783cf79ef3c079e3deaaaaaaaaaab73f76787879ef3de780f3cf555555555555727eec1e3c3cf79ef3c1eaaaaaaaaaab3cf55555555558f0f01e79eaaaaafafdd9bcf79e03cf1ef07bc78f3cf5555555555555555797eec7879ef3de780f3c7bc1ef55555555555555599fbb07879ef3def555555727eecde78f0f3de7bcf01ef555555555555f1fbb1e78f0f3de7bcf0f5555555555678f555555555563c7d55560f0f07bc7bd5559e1ef559eaaaade0f5bd555558f03cf78f3c787bd55555555fbeec1ef1ef5556787ab7aaaacde3cf78f3d55563c7aacde7adeaaac79ef56f5555563c7bdbd5555).1
private def s138 : State := .scan 50120818713 95804313600 43 3
private def z138 : Certificate := (decode 4096 0x79e3c79ec1ef07bdeaaaad07f7678079e3de0f7aaaaaaaaac6fdd879ef3c079e3de0f7aaaaaaaaaaaad2fdd9e3c3c79ef3c07bd55555563de783d5555678f0f555bd555555555555555560f1e79e3de0f7bd555555bdfbb0f79e03cf1ef07bd5555555555657eecf1e7bcf79e03cf1ef1eaaaaaaaaaaaadcfdd83c3cf79ef3c079e3deaaaaaaaaaaaab53f7678f0f3def5555555555555563c1e3c3cf79ef3c07bd5555555555589fbb0f1e78f0f3de7bdeaaaaaaaaaf0fdd9e1e78f0f3deaaaaaaac1ef56f5555560f78f3c7879ef3deaaaaaaaaad0fdd9e1e78f0f7aaaaaab07bd5bd555560f0f7aac3dbd5559e3d6f55555555).1
private def s139 : State := .scan 924298263 1779302400 61 3
private def z139 : Certificate := (decode 4096 0x3cf3d83c3d55b5fbb3c7879e3deacf7bd55555555555598f1ef757eecc7bd797eede7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd8f1e7bcf79e03cf1ef07bd55555555555555d9fbb3c7879ef3def556f3def559ef7aaaaaaaaaaac3cf79ef555f9fbb07879ef3deaaaaad4fdd9e7aaaacc07879ef5555727eecf3d5558f78f0f3de7bcf01e79eaaaaaaaaaaaab13f7678f0f3dedef555555558f3cf559ef555555).1
private def s140 : State := .power 924298263 1779302400 47 1 2
private def z140 : Certificate := (decode 4096 0x78f3de3cf1e1e7bcf79e07aaaaaaaaaaaaaaaaedf76f78f3de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f7bd5555555555555555555555555555555555555555555555555555555555d57fbb3def0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc3fdd8f1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555555559afeecf1e1e7bcf783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaad07f767bcf3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaabbbf767803c7bc1ef1e3cf3d5555555555678f783def5555555555555555555555566fbb).1
private def s141 : State := .scan 39744825309 78289305600 73 2
private def z141 : Certificate := (decode 4096 0xf03c1ef3c78f7bd5555555555d63feec7bcf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3cff7678f0f3c7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab39fddbde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd9ef3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd9e01ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd83de0f78f1e78f1ef07bcf781e079ef55555555555555555555555563de078f1e78f1ef07bcf7bd5555555555556f03cf1e3de0f7bd55555555583c78f7bd5555678f5555555555555555555555555).1
private def s142 : State := .power 29816073 55603200 31 1 3
private def z142 : Certificate := (decode 4096 0xf1e7bdef1e78f0f3de7bcf01e78f7bd55555555555555555a1fbb3c78f783c03cf1ef07bc78f5555555555558dfbb0f3de780f3c7bc1ef555555555555a5fbb3c7879e3de783d5555678f0f555bd5555555555678079ef3de780f3c7bc1ef55555555555555599fbb3c7879e3def559ef7aaaaaaaaab078f0f3def5555556f55555555555563cf1e78f0f3de7bcf01e7aaaaaaaaaaaaaac8fdd9bcf78f3c7879ef3de787aaaaaaaaaaaaae0fddbcfbf5607eec7e3c3c79ef01eae6fdd9e3c3c79ef558f7ab3def5555555555555bc78f1e78f1ef07bcf781e079ef3c7bc1e3c7bd5555555555555555555555555557a3fbb3de78f783de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaaaaafefdd8f780f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555f5fbb3c3e17eecc3cf79ef3c079e3deaaaaaaaab3c780f7aaaaacf55555555555556faaaaaaab).1
private def s143 : State := .scan 864666117 1668096000 61 3
private def z143 : Certificate := (decode 4096 0x1e3c0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc5fdd9ef79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd55555555555555555555555555555584feec7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb3c7879ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaacf1e03cf1ef07bdeaaaaaaaaaab3c01e7aadeaaaaaaaaaaaaaaaab1e7bde3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb1e03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaaac6fdd9e3c3cf79ef3c079e3deaaaaaaaab3c780f3cf55555567aaaaaaaaaaab1e1fabf7678f0f3d55555559bc7bde7bcf01e78f783de3c79ef55555555555555555c5fbb3c7879ef3de783d5555678f0f555bd5555555558f3c7879ef3def559ef7aaaaaaaacf3d555555).1
private def s144 : State := .scan 864666117 1668096000 43 3
private def z144 : Certificate := (decode 4096 0x79e78f0f3de03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad23fdd9ef3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7dfdd9e01e7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd555555555555555555555555555555555555555fcfeecf1ef07bc0f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555583c78f783de7bc0f03cf79e3de0f3d5555555555555555555555678f1ef078f781ef555559e03deaaac0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae8fdd87bc79e3c3cf79ef7aaaaaaaaaab83f7663c3c79ef1e78f0f3cf7babf767bdeaaaaaaaaaaaab37d5555).1
private def s145 : State := .scan 25075317393 48430387200 47 3
private def z145 : Certificate := (decode 4096 0xf78f3c7879ef3de780f3c7bdeaaaaaaaaaaaaaaaabc3f763c3c79ef1e78f0f3c0f3c7bc1ef55555555adfbb3cf01e78f783deaaaaaaaaafafdd9e00f1ef555bd55555555555555555879ef07bd713fbb3c787803cf1ef07bd55555555637eec780f3c7bc1ef5555555555b5fbb3c780f3c7bc1ef555555555567803c7bd5561eb7aaaaaaaaaaaaaaaaaac79e003cf1ef07bdeaaaaaaaaac6fdd9e3c3c79ef3c079e3deaaaaaaaaac7bcf01e78f7aaaaaaaaacf1e03deaaaab3d55555555560f1e1e3cf79e03deaaaaaab1ef3c1eaaaab3c787aaadeaaaaaaab3c7879ef55555555555555).1
private def s146 : State := .power 1296351 2316800 23 2 4
private def z146 : Certificate := (decode 4096 0x7878f3def5555879ef7aaab1e7bdeaaaaac3c79eaab378f3de3cf1e1e7bcf79e03cf1e3cf7aafc7f760f79eaaaaaaaaaaaaaaaaaaab23f7678f1ef078f3c7bc1ef1e3cf3d55555555555ddfbb1e78f03de7bcf01e78f78f5555555555559e3de780f3cf555555559e3c07bd555567aaaaaaaaaaab3c3cf1e07bcf79e03deaaaaaaab3c7bcf0f5555679edeaaaaaaaaac79e3d555555555555558f3de78f1e0f78f3c7879ef3deaaaaaaaaad0fdd9e1e78f0f7aaaaaab3d55560f0f3deaab7aadeaaaaaacf1e7aaaaaaaab).1
private def s147 : State := .scan 714289401 1320585600 31 4
private def z147 : Certificate := (decode 4096 0xf3def55563cf379e3c787bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaab61fddbc1e03cf1ef07bc78f3c78f7bd555555555555555556d7eecf3cf79ef3c079e3de0f78f1ef55555555555555555f9fbb0f0f3de7bcf01e78f78f55555555555555e9fbb3c7878f3deab1ef56f555555555555555678f1ef01e7bcf79e03cf1ef07bd55555555555555667eecf3c7879ef3de780f7aaaaaaaaaaab13f760f1e1e7bcf79e1eaaaaaaaaaacf3d55555555563c3c1ef1e78f0f7aaaaaaaacf0f3deaab0f6f555556f0787ab7aadeaaaaaaaaac79ef3c78f0f3de3d555587b7aaaaab1e3d55563dbd5555).1
private def s148 : State := .scan 17561666997 33806991360 47 3
private def z148 : Certificate := (decode 4096 0x3def1e7bc79e3c3cf1ef07bc78f3c78f783def555555555555555a0feecf1e78f783de3c79e3c7bdeaaaaaaaaaaaaaaeefdd9e00f1ef07bc78f3cf555555555559e3de0f7bd555555555555555555555559beec78781e3cf1e3de0f79ef03d55555555555555e8feecf1e3de0f78f1e78f1ef07bcf7bd555555555555555557f7eec3c079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaaaafafdd9e3c3cf1ef3c079e3deaaaaaaaab3c780f7aaaaacf55555555555556f079e7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaad2fdd81e7bcf79e03cf1ef07bd55555555555555d9fbb3c7878f3def5563def559ef7aaaaaaaaaaacf078f0f3de7bcf01e79eaaaaaaaaaaaab13f7678f0f1edef5555555583cf55bd55555555).1
private def s149 : State := .scan 566505387 1056468480 31 4
private def z149 : Certificate := (decode 4096 0x3d8f3def3de3cf1e1e0f79ef7aaab39fdd9e0f79ef7aaaaae67f7678f1e3de0f79ef55555555713fbb3c03de0f78f1e79eaaaaaaaaf07f760f783de3c79e7aaaaaaaaaac7bc0f1e3cf3d55555bc0f3deaab07bd59eaaaaaaaaaaaaaaaaaaaaaaaab03f767d55563cf79e3c78f79e03cf1ef07bc78f3cf5555555555555555797eec079ef3de780f3c7bc1ef55555555555555599fbb3c78f0f3de7bcf01ef555555555555f1fbb078f0f3de7bcf0f5555555555679eaaaaaaaaab1e0f1e78f0f3de7bdeaaaaaaaaaf0fdd83de3cf1e1ef555555559e1e7bd5561edeaaaaac0f78f3deaaaacf0f7aac7bd555560f0f56f55bd55555583c781ef1ef555679edeaaacf555563c7bd5555555).1
private def s150 : State := .scan 16428656223 31694054400 43 3
private def z150 : Certificate := (decode 4096 0x1e79e3c3cf79ef3c079e3de0f781e79eaaac1ef56f5555555555555555555555d1fbb3c78f003d55e2feecf3cf1e3de0f79ef1eaaaaaaaaaac27f761e0f78f1e78f1ef07bcf7bd55555555555555590feecf1e1e78f79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaacf1e03cf1ef07bdeaaaaaaaaaab3c01e7aadeaaaaaaaaaaaaaaaab079e3de0f78f1e78f1ef07bcf7bd5555555555555555580feec01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaab9bf7678f0f3c7bcf01e78f7aaaaaaaaacf1e03cf3d5555559eaaaaaaaaaaacf07bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf7678f0f3c7bcf07aaaaacf1e1eaab7aaaaaaaaab078f0f3c7bdeab3def55555555bd555555555).1
private def s151 : State := .power 189 320 19 3 5
private def z151 : Certificate := (decode 4096 0xf3c7879ef7aaab1e78f5bd55555878f3def5555bc79f9feaaad3fd5603cf3dbd5558f3c7adeaaab8ff61eac79ef3c7878f7aab7aaab7ab7aaab7aaab07f87b78f3de3c3cf79ef3c079e3def55555555555555c9fbb6feaaaadef1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf3d55555555555555555555555555555555555555555579bfbb1e7bc3cf79ef3c1eaaaaaaaaf4fdd9afeaaae7f1e78fecefd555561fbe3c1eb7acdeaaaaab).1
private def s152 : State := .scan 2020977 3733120 41 4
private def z152 : Certificate := (decode 4096 0x3c78f1e79ef1e78f0f7aaaaaaaac0fdd8f3de7aaaaaaaab3c79ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaecfdd879e3c3deaaaab63f7660f78f3deaaab83f76f3de3cf1e1ef5555555581fbb1e7bc79ef55555fbeecf3de3cf1e1ef555555557efbb1e3c7aacc3d59bd5555555678f0f1e7bc7bd555559bc79ef1ef555558f1ecdeaaaaaac0f0f3deaab7aab30f7adedeaaaab379e3c7bd55559e3c7bc79ef1eaaaab30f3deaab31e7bdeaaacf555563c3d9bdeaacc7bdbd55559e3d58f555).1
private def s153 : State := .power 1693251 3143680 43 1 3
private def z153 : Certificate := (decode 4096 0x78f78f3c3cf7aaac3dbd555555558f0f7adeaaaac1e3de3cf0f3deaab0f6f55555555663c3c79eaab37aaaab3c0f7abb3f7661ef6c7eecf3c7879ef3de787aaaaaaaaaaae8fddbc78f7acde3cf7aaac7bdbd555555558f1e3cf1e1e7bcf79e1eaaaaaaaaaaac8fdd9bc79ef1e7bd5559bc79e7aaab1e7acf5555555558f079ef1ef5555fbeecde3cf7bdbd55555987bd61ef559bd6f3d5bdecdeaaaab).1
private def s154 : State := .scan 2846354931 5416560640 43 3
private def z154 : Certificate := (decode 4096 0x3c78f78f3cf3c7879ef555555b1fbb078f0f7aaaaacf3d5555555555679ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555557d3fbb1e3def3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd9f0bf7663c7f8fdd98f7ae8fdd9e78f0f3de7bcf0f55555555555d1fbb1e78f0f3de7bd55555559e7aaaaaaaaaaac1e1e1e7bcf7aaaaaf4fddbc79e1e7bd5560f7ab3d5555555563c3d9bc78f1ef5566f1e78f0f7aaaaaab1e7bd5bd5555555581ef1e787bd561edeaaaaaab30f1e79edeaaab78f1ef59bdeaaab0f3def55566f55555).1
private def s155 : State := .scan 2693962341 5256232960 47 2
private def z155 : Certificate := (decode 4096 0x7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d55555555555555555555555555555555555555555555555555555556c1feec78f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaada7f7663de3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb79e3de0f78f1e78f1ef07bcf781e7aaaaaaaaaaaaaaaaaaaaaadefddbc79e3de0f78f1e78f1ef07bcf781eaaaaaaaaaaaaaaaaaaaaab3bf7663cf3cf79ef3c079e3de0f7bd55555555555555b9fbb37879ef3de780f3c7bc1ef55555555555555599fbb31ef1e1e7bcf79e03cf55555555555589fbb07879ef3de783d5555555556603cf79ef7aaaaab303de7bd5567bcf7bd5558f66f55555555555555).1
private def s156 : State := .scan 62650287 119459840 43 3
private def z156 : Certificate := (decode 4096 0x79e3c7bc79ef1e7879ef3de780f3c7bd5555555555556a7eecf1e1e7bdeaaaaaaaaaaaaaaacfacf1e3cf79e03cf1ef07bc78f3cf5555555555555555797eecde3cf3c7879ef3de780f7aaaaaaaaaaaaf8fdd9bc79e3c3cf79ef7aaaaaaaac1e1e7bd55556603deaacdeaaaaaaaaaab1e3de3c7b378f3deadeaaaaaab30f7acf7bd687eecc79ef1ef6f555556f1e7bc79ef55566f1ef6f555556f1e7bcf555598f555555).1
private def s157 : State := .scan 1693251 3143680 37 4
private def z157 : Certificate := (decode 4096 0x1e78f1e3de3cf783c3cf79ef3c3d55555555a9fbb3c781ef3deaab3def55555555555555560f1ef1e7bc1e3c3cf79ef7aaaaaaaacf3d55555555563c3c79ef0f6f555556f55555599ef3de78f03de00f1ef55555555555563dfeec78f3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fddbc79ef1e79ef3de780f3c7bc1ef7aaaaaaaaaaaaaab73f7678f03de7bcf07aaaaaab3c7bdeab3cf6f55555555555555555677eacf3f66f9e07bc79eaaaacc7bd5558f1e6f55563cf59bd5555).1
private def s158 : State := .power 54621 98240 31 2 4
private def z158 : Certificate := (decode 4096 0x3c79e078f78f3c3cf7aaac1ef56f5555555563c3c79eaab7aaaab7aaab1e79e3c7bc79ef0f79e0f555595fbb3c7879e3deacf7bd5555555555555555d3eecde78f1ef1e7bc7879ef3de780f3c7bc7aaaaaaaaaaaaab33f7678f0f3c7bd5bd5555555555555559e3c3c79ef0f6f5555566f1e79bd5555555560f1e3de3cf3c7879ef3de787aaaaaaaaab13f760f1e1e7bcf7bd5555555679eaaaaaaaaaab3c78f555566f078f78f3c3cf1e1ef55555560f7ab7aaaaaaaab31e1e3cf5559bd55559eaaab).1
private def s159 : State := .scan 1584009 2947200 41 4
private def z159 : Certificate := (decode 4096 0xf79e3c7bc3cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eec79ef0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f763de3c3cf79ef3c079e7aaaaaaaaaaaaac4fdd9e3c3cf7bd55555555555555583c7bc79e3c787bd5555f1fbb07bd59eaaaaaaaab31e0f78f7aab43f763cf0f7aac7bd555559bc78f7acde3deab3d55563cf37aaaaaaaacc78f1e1e79edeaaadeaaaab33c78f78f07ac8fdd9bc79e3c3cf79ef5555555558f3c787bd555567aaaaaaaaacc78f78f3de3cf7aaaaaac79ef1eadeaaab33d98f3def59bdedeaaac7aaaaaacf1e1e3cf5559bd55598f1ef55555).1
private def s160 : State := .scan 58608333 111993600 43 3
private def z160 : Certificate := (decode 4096 0xf3c78f07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab59fdd9bc79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feec79e0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9bc7bde7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaab8bf761e7bcf79e03cf1ef07bdeaaaaaaaaaaaaaadcfdd980f3de7bcf01e78f78f555555555555559878f3de783d555559bcf79e07aaaaab3de7acf7aaaaaaaaaaaaaaaaaacf1e3def1e1e7bcf79e03deaaaaaaaaaaac4fdd8f3de3cf7ab7aaaaab33d98f3de3cf1e1ef55555559bc79e7aacf7aaaaaac79ef3d59bd5555555).1
private def s161 : State := .scan 49104279 94310400 47 3
private def z161 : Certificate := (decode 4096 0x1ef1ef1e7bc3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555555555555557b3fbb1ef1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb1fdd9e3c3cf3de780f3c7bc1ef1e3cf3d555555555555555657eecf1e03cf1ef07bc78f3deaaaaaaaaaaaaaab3c01e3de3d55559eaaaaaaaaaaaaaaaaaaae5f7663c7bc79ef79ef3c079e3de0f78f1e7bd5555555555555555a5fbb1e3cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f7678f0f3c7bdeab3def55555555555559bc79ef79e3c3cf79ef3c1eaaaaaaaaaab63f760f1e1e7bcf7bd5555555679eaaab378f3c7879ef3def5555555583c3cf7aaaaacc7aaaac78f663d55bd55555555).1
private def s162 : State := .scan 2111483997 4149657600 79 2
private def z162 : Certificate := (decode 4096 0x783c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac97f7607bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f7660f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f7661e0f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb37bcf1ef07bc78f3c78f783de7bc0f03deaaaaaaaaaaaaaaaaaaaaaaaadefdd9ef079e3de0f78f1e78f1ef07bcf787aaaaaaaaaaaaaaaaaaaaaad6fdd8079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecc079e3de0f78f1e78f5555555555560f783de3c79ef555555555663de0f7bdbd555555555555555555).1
private def s163 : State := .scan 49104279 94310400 41 3
private def z163 : Certificate := (decode 4096 0x3c79ef0f3de781e1e7879e3cf55555555555555560dfeec79ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae63fdd9e3c3cf3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd9e7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feecf0078f783de3c79e3c7bc1ef3de07bd5555555555555555555559e3de0f0f1e78f1ef7aaaaaaaac0f3cf5556f555555555555555555555555bbeeccf78f3de3cf7aaaaaab37dd99ef1e7879ef3c078f07bcf1e1e3c79e3c3cf0f07bd55555555555555555555555555555751feecdef1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabfdfdd87eaaaaaf5f767d5).1
private def s164 : State := .scan 1816858323 3583795200 109 2
private def z164 : Certificate := (decode 4096 0x1e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab95fdd80f03cf79e3de0f1e3c7bc79ef0780f3de7bd555555555555555555555555555564bfbb301ef1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555555555555a4feec79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd55555555555555555555555555555584feecc7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd555555555555555555555563c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaab1e78f1ef07bcf781e07aaaaaaaaaaaaaaac1e3de0f79ef03c0f55555555555555981ef07bcf781ef555555555598f783de7bcf5563d9bd5555555555555555555555).1
private def s165 : State := .power 1584009 2947200 31 1 3
private def z165 : Certificate := (decode 4096 0x3c79ef78f3de3cf1e1e7bcf79e07aaaaaaaaaaaaaaaaedf7678f1ef1e781e3c3cf79ef3c3d55555555559e7aaab07adeaaaaaaaaaaaacc79e78f0f3deaaaaaae8fdd9bc7bc0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c01e0f01e7bcf1e1e7bc781e0f79ef3c781e078781e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb17fdd9e3c3c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaff7f766f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f55555555555555555555555555555555555555555555555557dbfbb3cfd55555555787eecfaab).1
private def s166 : State := .scan 1975259223 3764949760 47 3
private def z166 : Certificate := (decode 4096 0x3c3cf79e0f55555a5fbb78f3c79e3c3cf79ef7aaaaaaaaba3f760f1e1e7bcf7aaaaaaab3cf55555555558f0f79ef7aab8bf766f1e7bcf79e03cf1ef07bd55555555555555d9fbb1e3cf7ab63f766f1e78f0f3de7bdeaaaaaaaaac79e3c3cf79ef555555567bd55555555581e79e3c3cf79ef55555556c7eec79e1e78f0f7aaaaaab07bd5bd5555556607bc79e3c3deaaaaaaae0fdd8f3c3deab1ef555556f79ef1e78f0f7aaaaaaaac0fdd8f1e3deaacde3deab3d5555879e1ef559eaaab1e3c7bd55987bd563d5bd5558f55555).1
private def s167 : State := .scan 45936261 85567040 41 4
private def z167 : Certificate := (decode 4096 0xf1e3de3cf3cf79e0f55555a5fbb03cf79ef3c1eaaaaaaaecfdd9e3c0f79ef7aaab3c7bd59ef7aaaaaaaaaaaaaaaaac1e3c780f7aaaab6bf763cf0f0f3de7bcf07aaaaaaaaab93f760f1e1e7bcf79e1eaaaaaaaaaacf3d55555555563c079e3c3cf79ef3c3d5555555555591fbb1e7879ef55587b7aaaaab0f3c3cf7aaac3dbd555563cf7aaaaaaaacc78f1e1e787bd567aaaacf5555567d60f0f1e7bdeaaab7aaab1e03cf78f3deaaaaab1e7bdeaaab378f1ecdeaab7aaaac0f5663d5555).1
private def s168 : State := .scan 1699641657 3251547520 47 3
private def z168 : Certificate := (decode 4096 0x3c78f783de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555d0feec79ef1e3cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f7678f0f3c7bdeab3def555555555555555581e3c3d55b5fbb1e7bc1e3c3cf79ef5555555679eaaaaaaaacc03cf79ef5555667eec79ef07bd59eaaaaab7bc3cf79ef3c079e3de3d55555555555557a7eec783cf7aab23f766f1e78f0f7aaaaacf7aaaaaab0f3de0f7ab7aaaaac78f1e7bd555987bd5663cf7ab3deaaaaab1e3c3dbd55983dbd566f5555555).1
private def s169 : State := .scan 45936261 85567040 35 4
private def z169 : Certificate := (decode 4096 0x79e78f78f3de3cf1e07bcf0f5555e5fbb3c7bcf0f5555679ecf55555555555555562fbb30f1ef1e7bc1ef6fdd9e3c3cf1ef7aacf7bd555555555555555f3eede3c7879ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d55555555555555555555555555555555555555555557abfbb7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe7f763cf78f780f3c7bc1ef1e3cf1e3de0f7bd55555555555555555555f5fbb3c7879ef3de780f3c7bc7aaaaaaaaaaaacf79ef3c079e3deaaaaaaaab3c780f7aaaaac07aab7aaaaaaaaaaaaaaaaad9f763f5567d5).1
private def s170 : State := .scan 1424024091 2738145280 53 3
private def z170 : Certificate := (decode 4096 0x7bc79ef1e78f03deacf5555555555559878f3de1f4bf7679eaaaaaab78f3def01e78f783de3c79e3c7bdeaaaaaaaaaaaaaaaaafafdd8f7bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf7678f0f3c7bcf07aaaaacf3dbd55555555555561e7bc3e17eecf3d55555598f0f61ecf555983dbd563cf1e1e7bcf79e1eaaaaaaaaaacf1e0f6f55555563cf3d56f5555555).1
private def s171 : State := .scan 61233035913 120478392320 79 2
private def z171 : Certificate := (decode 4096 0x1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7bd55555555555555555555555555555555555555555555555555555555781feecf1e1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb3def78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaab91fdd9e783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f760f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb0078f783de3c79e3c7bc1ef3def55555555555555555560f783de3c79e3c7bc1ef3deaaaaaaaaaaaaaaaab0f07bc78f3c78f7bd5555555555581ef1e3cf1e3def5555555555581e3c79e7aaaaab0f1e79eaaaab03cf7aaac3dbd555555555555555555555).1
private def s172 : State := .scan 52688891367 104049520640 131 2
private def z172 : Certificate := (decode 4096 0xf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7bd555555555555555555555555555555555555555570bfbb01ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabd9fdd9e0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555555ccfeec0f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555555555555a4feec78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555713fbb03cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef07bcf781e079ef3c7bc1e3c7bd55555555555555555555555559e3c781ef3de0781e7bcf1ef0f5555555555555555581e7bc0f03cf79ef555555555558f781e079ef3deaaaaaaaaaacf01e079ef5555555603dbd55555555555555555555).1
private def s173 : State := .scan 1424024091 2738145280 37 3
private def z173 : Certificate := (decode 4096 0x1ef3c78787bc1ef1e78f0f3de781e1e7879e3c0f7803deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaecbfdd9ef78f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab24ff7679e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc3fdd83c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03fdd801e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555555556cbfbb5faaaaaaaaaaaaad8fdd9e7bc79e3c3cf7bd55555555707eecde3cf78f3c7879ef3def555555555555bbeede3cf78f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacb3fdd87eaaaaedf761ef1e7bc79e3c3cf79ef7aaaaaaaaaaaaabd7dd8f78f3de079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f3d5555555555555555555555555555555555555555555572bfbb1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79ef555555555555555555555555555555555555b4feecf1e1e7bc0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaaae6fdd9e3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaab3c01e3de0f7bd5555559e3def5555555555555555555556afbb1f5555).1
private def s174 : State := .power 54621 98240 29 2 4
private def z174 : Certificate := (decode 4096 0xf1eab78f79e3c3cf79ef3c0f555555555556c7eecf7bc79ef1e78f0f3de79f21fdd9e01edeaaaaaaaaaaaaaaaabb7dd9e3c7bc79e078f0f3de7bcf0f5555555555679eaaac1eb7aaaaaaaaaaaab1e7bde3c7bc79ef0f01e78f783deaaaaaaaaafafdd9e3c3cf1ef3c079e7aaaaaaaacf1e03deaaaab3d5555555555555555b3eecf1e3c3cf783c787bd55556f55555bd5555559e3c78f0f3c3d5bd555bd55556f5555bc79e1e7bcf79e1eaaaaaaaad4fdd9ef3cf78f3c7879ef3de783d55555555555555fbeecf1e3de3cf078f0f3de7bcf07aaaaaaaaaac4fdd9e3c3cf555555583cf55bd55555555555587eacfab).1
private def s175 : State := .scan 54621 98240 29 5
private def z175 : Certificate := (decode 4096 0xdfd7f1e79e3c7bc79ef0f3c3d55757eecf1e1e78f7ab3def5555555555555555b3eecf1e3c3cf783deadeaaaab7aaaaaab33c78f783cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad57f763cf78f0f3c7bc1ef1e3cf1e3de0f79ef03d5555555555555555555555edfbb3c7879e3de780f3c7bc7aaaaaaaaaab3c780f3c7bd55555559e0f5555555555555555557cfbb39fd587f555df87eac1e078f0f3de3d5555bd55563c7aaaadeab33eb3de0f0f1ef556f55563c3d9bdedeaaab07acdeaab3dedeab379e565555).1
private def s176 : State := .scan 54020169 103741440 59 3
private def z176 : Certificate := (decode 4096 0xf7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd5555555555555555555555555643fbb1e7bdef3de780f3c7bc1ef1e3cf7aaaaaaaaaaaaaaaaae2fdd8f0f3de7bcf01e78f783deaaaaaaaaaaaaaab33f7678f0f3c7bdeab3def5555555555555987ab31e79ef3de780f3c7bc1ef1e3deaaaaaaaaaaaaaaaac2fdd9bc79ef3de780f3c7bc1ef3d555555555555555d9fbb1e3c3cf79ef3c079e3def55555555555555c9fbb07879ef3de780f7aaaaaaaaaaab301e7bcf79e1eaaaaaaab30f1e7bd566f7b7aaaaaaaaaaac79ef79e3c3cf79ef3c1eaaaaaaaaaab63f760f1e1e7bcf7bd5555555679eaaab378f3c7879ef3def5555555583c3cf7aaaaacc7aaaac78f663d55bd55555).1
private def s177 : State := .scan 1256283 2357760 43 4
private def z177 : Certificate := (decode 4096 0x1e3c7879e7c2fdd8f3d555558f3c1edeab7aaaaaaaaccf78f78f3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb1e3c79e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555555e8feecf1e1e79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf7678f01e78f783de3c79ef5555555555555559e00f1ef1eaaaacf555555555555555555572fbb31e3eaaab3c7878f3de3deaaaaacde3cf78f3deadeab7aaaaaaacc78f78f3de3cf7aaac3dbd555567ab378f1ef59bd556f55555).1
private def s178 : State := .scan 2111811723 4062420480 43 3
private def z178 : Certificate := (decode 4096 0x78f3def78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaadabfdd8f079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781ef555555555555555555555555555555555555555555555651feecf1e1e78f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f7678f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaac47f767803c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaacf1ef07878f3cf5555581e79eaaadeaaaaaaaaaaaaaaaaaaaaaaab77dd87bc79ef1e7aaaaaabd7dd98f0f1e7bc7bd555559bc79ef3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd8f3de7bcf01e78f783de3c79ef55555555555555555617eecf1e1e78f79e0f555559e7b7aaaaaaaaaaaab1e3cf566f1e78f0f3de7bcf07aaaaaaaaaaacf3d5558f3cf55bd555555555).1
private def s179 : State := .scan 46482471 89594880 61 3
private def z179 : Certificate := (decode 4096 0x798f3cf1e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f766f1e79e3de0f78f1e78f1ef07bcf781e7aaaaaaaaaaaaaaaaaaaaaabbbf7601e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb30f79e03cf1ef07bc78f3cf555555555555555595fbb30f1e7bcf01e78f783def55555555555559bcf79e03cf1ef07bdeaaaaaaaaaaaacf79e03cf1ef7aaaaaaaac01e78f7aaaaaab301eaaaaaaaaaaaaaaaac79ef1e7bcf79e03cf1ef07bc78f7aaaaaaaaaaaaaaaab0bf7678f0f3c7bcf0f5555679edeaaaaaaaaab378f07879ef3de780f7aaaaaaaaaaab301e7bcf79e1eaaaaaaab30f1e7bd566f7b7aaaaaab07879eaaaacc7bd5555555).1
private def s180 : State := .scan 1998746253 3942174720 103 2
private def z180 : Certificate := (decode 4096 0x78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7bd555555555555555555555555555555555555555555555555565bfbb3de781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555557cbfbb1e0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaab45fdd980f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab89fdd83cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaab71fdd98f783de3c79e3c7bc1ef3de0781e7bcf1ef555555555555555555555563c79e3c7bc1ef3de0781e7bd5555555555555555563cf1e3de0f79ef03c0f55555555555555583c7bc1ef3de07bd55555555555981ef07bcf781ef555555555598f783de7bd59ef555555555555555555555555).1
private def s181 : State := .scan 46482471 89594880 43 3
private def z181 : Certificate := (decode 4096 0x7bc79e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf67fdd9e3c3c78f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaacf7f7667eaaaaaaaf0fdd9e3c7bdef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def555555555555555555555555555555555555557a1feec79ef1ef07bc78f3c78f783de7bc0f03cf79e3def5555555555555555555555555590feecf1e1e78f79e03cf1ef07bc78f7aaaaaaaaaaaaaaab3c780f3c7bc1ef7aaaaaaaaaaacf0079eab7aaaaaaaaaaaaaaaaab37d5555).1
private def s182 : State := .power 1256283 2357760 37 1 3
private def z182 : Certificate := (decode 4096 0x3cf1e78f0f3deaaaaaae8fdd9e3c7879ef1e78f0f3def555555555558f3de0f3d56f5555555555599ef1e1e78f0f3c3c1ef07bc79e3c3cf7aaaaaaaaaaaaaaaaaaac0bfdd9e03c783de78f0f1e3cf1e1e78783de0f78f3c787bd5555555555555555555555555555555555fc7fbb3c03de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac37f7678f783c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3cf555555555555555555555555555555555555f4feec1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e0f55555555555555555555555555555555594feec79e3c7bc1e3de0781e7bcf1ef07bd555555555555556780f03cf79e3def5555555555580079ef3deaaaaab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab13f766fab).1
private def s183 : State := .scan 38944773 75448320 79 3
private def z183 : Certificate := (decode 4096 0x1e03de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555d0feecc3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf7661e3de780f3c7bc1ef1e3cf3d555555555555555657eecde7bcf01e78f783de3c79e3d555555555555555559ef3c079e3de0f78f1e7aaaaaaaaaaaaaab0079e3de0f78f1eaaaaaaaaaaaacc079e3def55560f7aacdeaaaaaaaaaaaaac1e1e78f79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaacf1e03cf1ef07bdeaaaaaaaaaab3c01e7aadeaaaaaaaaaaacc079e3de780f3c7bc1ef5555555555559e3c079e3deaaaaaaacf03d55555555661e0f79e03deaaaaaacf1e0f5556f5566f3de783d55581eab37aaacf79ef5655555555).1
private def s184 : State := .scan 38944773 75448320 71 3
private def z184 : Certificate := (decode 4096 0xf78f1e3c7bc79ef0780f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab5dfdd8f7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab85fdd9e3c3cf1e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecf01e78f783de3c79e3c7bc1ef3def555555555555555555555cdfbb3c01e3de0f78f1e7bd55555555559e3de0f7bd555555555555555555559bc79ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555557d3fbb1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d555555555555555555555555555555584feecc0f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd98781e78f783de3c79e3c7bc1ef3de07aaaaaaaaaaaaaaaaaaaaaabdbf766f03cf1ef07bc78f3c78f783de7bcf555555555555555555555737eecf79e03cf1ef07bc78f3c78f79eaaaaaaaaaaaaaaaaaab0079e3de0f78f1e79eaaaaaaaaaaaaaacc079e3de0f78f1ef55555555560f783def55555663de7aaaaaaaaaaaaaaaaab1f55).1
private def s185 : State := .scan 38944773 75448320 47 3
private def z185 : Certificate := (decode 4096 0x7bcf79ef3c01e1e3d5556c5feecf1ef078f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac83fdd878f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd555555555555555555555555555555559efeec1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3d55555555555555555555555555555555575bfbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555555555556780f03cf79e3de0f1e3c7bc79ef0780f3de780f1ef5555555555555555555555555555555555580079ef3c7bc1e3c78f78f3de0f01e7bcf0f55555555555555555555555555556079ef3c781e3c78f78f3def5555555555583c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafcfdd98f1e7bc79e3c3cf3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef55555555555555555555555555555555555555555c2feecf3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f767801ef1e3cf1e3de0f79ef03c0f3de78f783cf5555555555555555555555555557c3fbb3c7bc1e1e3cf1e3de0f79ef03d555555555555556079e3c7bc1ef3de3d5555555555560f1e3de0f79ef7aaaaaaaaab3c7aaaaaaaaaaaaaaaaaaaaaaaaaae0fdd9bc79f555555).1
private def s186 : State := .scan 1674625239 3319726080 163 2
private def z186 : Certificate := (decode 4096 0x1e78f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeb3fdd9e3c7bc1ef78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad83fdd9ef3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab80ff760783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7bd55555555555555555555555555555555555555555555555555563bfbb03cf79e3c0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7bd555555555555555555555555555555555555583c78f1ef07bc1e03cf79e03c783def5555555555555555556781e03cf79e03c7bd555555555555560f01e78f3d56f55555555555555555555555555555555555555).1
private def s187 : State := .power 38944773 75448320 43 1 2
private def z187 : Certificate := (decode 4096 0xf780f3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c0001e3c787803c1e03cf79e3c3cf78f03c1ef3de78f03c0f0f03c79e3c3cf0f3c079e3de78f78f07bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555dbbfeecf1ef07bc7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555775feec79e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c7bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556c5feec7d555555555555f5fbb).1
private def s188 : State := .scan 1440956601 2867036160 417 2
private def z188 : Certificate := (decode 4096 0x781ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf5555555555555555555555555555555555555555555555555555555555555555583de0f1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c7bd55555555555555555555555555555555555555555555555555555678f03de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781ef555555555555555555555555555555555555555555559e3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f5555555555555555555555555555555555555555559e0781e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f1e07bc01e3c1e3c7bc783cf555555555555555555555559e3c0f003c783c78f78f7aaaaaaaaaaaaaac003c1e3c7bd55555558078f7aaaab3d555555555555555555555555555555555).1
private def s189 : State := .scan 1440956601 2867036160 337 2
private def z189 : Certificate := (decode 4096 0xf3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab86ff760f79e3c3c783cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555645feecf1e078783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e3d55555555555555555555555555555555555555555555555555555555555555555555555555555559e00f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f0f55555555555555555555555555555555555555555555555555555555555555555555555561f55555555555555555555).1
private def s190 : State := .scan 1440956601 2867036160 283 2
private def z190 : Certificate := (decode 4096 0x1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef0787bd555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555ba3feec1e03cf0f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557bdfeecf00f3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556cdfeec7d5555555555555).1
private def s191 : State := .scan 38944773 75448320 37 3
private def z191 : Certificate := (decode 4096 0x1ef3de0781e7bcf1e79e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555568effbb078f1e3de07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555778ffbb3efd5555555555555555555555fcfeecf07bc78f3c78f783de7bc0f03cf79e3cf1e0f79e3deaaaaaaac93fdd83c78f1ef0f783c079ef3c078f0f5555555555555555e87fbb3c0f01e7bcf01e3c3d55555555555555583c079e3c07aaaab3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae87f7667e7d55).1
private def s192 : State := .scan 1056534003 2053608960 73 3
private def z192 : Certificate := (decode 4096 0x3c787bc79e3c3cf79e07879e1e78f3d555555555555555555555795feecf1e1e79ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f0f555555555555555555555555555555555555556f3fbb3cf1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555d4feecf000f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555555d0feecf1ef07878f3c78f783de7bc0f55555555555555581e78f1ef07bcf7bd555555555560f1e3de0f7bd5555555678f55555555555555555555555558f3c7879e1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb3c7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555623fbb3c01e3de0f78f1e78f1ef07bcf781ef555555555555555555555678f783c3c79e7aaaaac783deadeaaaaaaaaaaaaaaaaaaaaacf1e1e78f1e03cf1ef07bc78f3cf55555555555555567803c7bc1ef5555559eaaaaaab3c7803c7bd556f55555bd555555555).1
private def s193 : State := .scan 1056534003 2053608960 61 3
private def z193 : Certificate := (decode 4096 0x3cf1e1e7bde3c3cf0f07bc1ef1e78f0f3de781e1e7bd555555555555555555555555555be7fbb3c03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab78ff767803de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f555555555555555555555555555555555555555555555557ebfbb3c7bc1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f76078f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feec1e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555678f1ef078f781e079ef3c7bc3d55555555555556780f03cf79e3def5555555555580079ef55556f555555555555555555555555555555555f1fbb1e3c7aacdf555).1
private def s194 : State := .scan 28894509 54326720 43 4
private def z194 : Certificate := (decode 4096 0xf1ef1e7bc79e3c3cf79ef7aaaaaaaaaaaaacdf76607bc79ef1e78f03debcbf7678f7ab7aaaaaaaaaaaaacc3c79ef1e78f07b3d55555555559bc79ef780f3c7bc1ef1e3cf1e3def555555555555555557d7eec79e3c3cf79ef3c07bd5555555678f79e0f555559e7b7aaaaaaaaaaaab1e03deab33f763cf5559bc79e3c3cf7ab3d55555563deaaaaaaaaac1e3de3cf0f3cf5556f5555555981e1e79e78f0f3de7bd5555555b1fbb1e79eaaaaaac79e3d6f555556603cf0f3c787bd5555558f7aaaaadeb378f03deab7acdef5556f55555).1
private def s195 : State := .scan 45971163819 90834275840 109 2
private def z195 : Certificate := (decode 4096 0xf3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1ef555555555555555555555555555555555555555555555555555556c9feecf003de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555596feecf1e0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555555555555555564bfbb079e0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab99fdd878f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaea7f761e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f555555555555555555555555555555693fbb3c78f03de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaab078f781e079ef3c7bc1e7aaaaaaaaaaaaaaab3c0781e7bcf1ef0f5555555555556001e7bcf1ef5555555601ef56f55555555555555555555555555555).1
private def s196 : State := .scan 28894509 54326720 37 4
private def z196 : Certificate := (decode 4096 0x79ef3de7bcf0f555555f9fbb37bc787878f078f1ef7aaaaaaaaab507fdd9ef3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad4bfdd9e7eaaaaaac4fdd9e079ef1e78f0f3def55555555556efbb30f1e7bc79e3c3cf7bd555555555559bc79ef1e78f0f03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf767bde780f3c7bc1ef1e3cf1e3def555555555555555555757eecf1e03cf1ef07bc78f3cf55555555555555567803c7bc1ef5555559e3def555555555555555555558f1e3cf3d55566f1e798f03d6f55555555555555567bdef1e78f0f3de7bcf0f555555555555687eecf1e3c3cf78f3c781ef3de787aaaaaacf1ef7aacf3dbd5555555555558f3c3cf1e07bcf7aaacf1ef56f555555558f3deaaaaaaaaaab37d5).1
private def s197 : State := .scan 895729779 1738455040 71 3
private def z197 : Certificate := (decode 4096 0x78f3d5566f1e78f0f79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555613fbb3def78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaab91fdd9e7bc1ef1e3cf1e3de0f79ef03c0f3de78f7bd55555555555555555555555555e0feecf0078f783de3c79e3c7bc1ef3def555555555555555555678f03de3c79e7aaaaaaaac1e1e3cf7aaaab03cf7aaac7bd555555555555555555555563cf1e078f79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaacf1e03cf1ef07bdeaaaaaaaaaab3c01e7aadeaaaaaaab3c78f01e78f78f5555555559e01edeaaaaaacf1e0f5556f5555555555).1
private def s198 : State := .scan 895729779 1738455040 37 3
private def z198 : Certificate := (decode 4096 0x3c0f3de780f1e0f79e3c3c7aaaaaaaaaaaaaaaaaaaf23fdd9ef0f78f1e78f1ef07bcf780f1e78f0f3deaaaaaaafabfdd80f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaae0bfdd9ef3c78f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555ea7fbb078f1e3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac23fdd9e0780f3de780f1e0f79e3c3c78f3c7879e1e3d5555555555555555555555555555555560f01e78f01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f3d555555555555555807bcf1e1e3c79e3deaaaaaaaaaaaaac1e3c7878f1e78f7aaaaaaaaaab3c7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad87f767980f3deaab33f7660f3c7879eaaaaaba3f766f1e7d55555555).1
private def s199 : State := .scan 664573707 1249612800 31 4
private def z199 : Certificate := (decode 4096 0xf1e7bdfe1fdd9e3c7bc79e1e78f0f3cfa8feecf3c1ef55590feecf0078f7aaacf5555555555555560f1e1e79e3de0f7aaaaac07f76783cf1ef1eaaaaabdbf767803cf55bd5555555555559e3c3cf1e3c07bd55556783d5555678f07aaab7aaaaaaaaaaaaaaaaaaaac79ef78f0f3de7bcf01e78f78f555555555555555627eecf1e3c3cf783cf7aafc7f7678f0f3c780f3c7bc1ef5555555555b5fbb3c780f3c7bc1ef555555555567803c7bd5567aaaaaaaaaaaaaaaaab1e7bc1e3c3cf1ef3c1eaaaab3c787aaadeaaaaaaab3c7aaaaaaaaaaaaacf79e3c7879e780f3c7bc1ef1e3cf7aaaaaaaaaaaaaafafdd87bcf79e03cf1ef07bc78f555555555555555717eecf1e1e78f79e0f555559e3c3d556f55555555555563cf03c7879ef3de780f7aaaaaaaaaaaab3c7879eaaaaaab079eab7aaaaaaaaab3c78f0f3cf6f5556f55555555).1
private def s200 : State := .power 54621 98240 23 1 4
private def z200 : Certificate := (decode 4096 0x1e1ef70fbb3d83d67bd555563cc3fd563de7bcf1e3c79ef3de781eaaaaaaadcfdd8f3c79e3c3cf79ef3c3d5555555555747eec79e3c0f79ef3d555678f79eaacf3dbd555555555555555555c3eecde6feac5fd5558f3cf7bc1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf3d5555555555555555555555555555555555555555555733fbb3c787b39fd55555583eecde3cf79e3c7bc79e1e78f0f3de7bdeaaaaaaaaac1e3c3cf79e7b7aaaaaaaacf1e1e7bd55555555555555555660feacbf3cfd9beaaaab).1
private def s201 : State := .power 1037799 1964800 61 1 3
private def z201 : Certificate := (decode 4096 0x1e3cf078f0f3de7bcf01e79eaaaaaaaaaaaab13f7678f0f3d55555560f3d56f555558f3de3cf79ef3c079e3de0f7aaaaaaaaaaaaaabb3f7607879ef3de780f3cf555555555555727eecf1e07bcf7aaacf7bd55555555983c7879ef3de780f7aaaaaaaaaaab13f7678f0f3d55555563cf1e1e7bcf79e03cf55555555555559e03cf79ef7aaaaab303deacf7bd567bd55555558f3c079ef55566f5559e7aaaaaab).1
private def s202 : State := .scan 61230141 117888000 61 3
private def z202 : Certificate := (decode 4096 0x78f3de3de0f78f1e78f1ef07bcf781e079ef555555555555555555555555603fbb378f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaaacefdd8f79e03cf1ef07bc78f3c78f79eaaaaaaaaaaaaaaaaaababf76783cf79ef3c079e3de0f7bd55555555555555b9fbb30f1e7bcf01e79eaaaaaaaacde7bcf01e78f5555555567bcf03d555603d559bd55555555555558f3def3de7bcf01e78f783de3c7bd55555555555555557e7eec3c3cf79ef3c079e3de3d55555555555557a7eecf1e1e78f7ab7aaaaaaaab378f1e1e7bcf79e03cf1eaaaaaaaaaaaab93f76780f3de7bcf0f555555559878f3deab37bdbd555555563cf01e7bcf7aaaaacc3cf7aaaaaacf3d555555).1
private def s203 : State := .scan 1037799 1964800 53 4
private def z203 : Certificate := (decode 4096 0x1e1ecde3cf78f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd8f0f78f1e78f1ef07bcf781e079ef3c7bc1ef5555555555555555555555555556c3fbb3c783cf01e78f783de3c79e7aaaaaaaaaaaaaaababf7678f79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaacf1e03cf1ef07bc78f555555555555567803c7bd5567aaaaaaaaaaaaaaaaab1e7bc79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaaf2fdd9e3c0f79ef3c079e7aaaaaaaaab3c7bcf07aaaaacf1e1eaab7aaaaaaaaab078f03de7bcf07aaaaaab3c7bdeab3def555555559e3d55555555663de3cf7bcf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf763de03cf1ef07bc78f3c78f7bd55555555555555555f5fbb3c781ef3de780f3c7bc7aaaaaaaaaaaacf1ef3c079e7aaaaaaaacf1e03deaaaab3d55555555555563cf783c3cf79ef3c079e3deaaaaaaaaaaaab53f7678f03de7bdeaaacf1ef56f5555555583c781ef567aaaaab3deaaaaaacfdbe3c03c7879ef3deaaaaaaacf5560f5bd5599ec79ef56f55bd55555).1
private def s204 : State := .scan 48776553 94310400 73 3
private def z204 : Certificate := (decode 4096 0xf1ef1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9e1e03cf1ef07bc78f3c78f783def555555555555555555557d7eecc3c79ef3c079e3de0f78f1ef55555555555555559bcf79e03cf1ef07bcf55555555555559ef3c079e3de0f7bd5555555555600f3c7bc7aaaaaaaacc079eb3deaaaaaaaaaaaaaab1e787bcf79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaab8bf7661e3cf79e03cf1ef1eaaaaaaaaaab379ef3c079e3def55555555567bcf01e78f5555555803deaaab37aaaaaaaaacf01e78f79e0f555559e3c3d556f55555661e0f7ab7acdef55555555).1
private def s205 : State := .scan 2975369733 5847244800 73 2
private def z205 : Certificate := (decode 4096 0xf3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7dfdd8f03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f76783cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf1fdd98783de0f78f1e78f1ef07bcf781e079ef555555555555555555555555c0feecdef3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555555bdfbb3de0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd8079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecc079e3de0f78f1e78f5555555555560f783de3c79ef555555555663de0f5555555555555555555).1
private def s206 : State := .scan 48776553 94310400 59 3
private def z206 : Certificate := (decode 4096 0x7bc79ef078f07bcf1e1e3c79e3cf55555555555555555609feec783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1ef55555555555555555555555555555555555558efeecf1e1e783de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feecf0f783de3c79e3c7bc1ef3de0781e7bd55555555555555555555555703fbb3c01e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaab3c7bc1ef03d5bd55555555555555555555555566f31e781e7bcf01e3c1ef3c787bd55555555555555555791feeccfd5563cf7bc78f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad27f7603de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feecf1e1e78f79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaacf1e03cf1ef07bdeaaaaaaaaaab3c01e3deaab7aaaaaaaaaaaaaab37d555).1
private def s207 : State := .scan 2292497991 4434553600 59 3
private def z207 : Certificate := (decode 4096 0x3c79ef5556f1e7bc1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaab14ff763de3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf7f7678f0f3c3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaaaf87f7678f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaad07f767803c7bc1ef1e3cf1e3de0f79ef5555555555555555559e3de0f781ef558f7aaaaaaaaaaaaaaaaaaaaaaaaaab78f3de3de0f78f1e78f1ef07bcf781e079ef3c7bc3d55555555555555555555555555590feecf1e07bcf01e78f783de3c79e7aaaaaaaaaaaaaaaabcbf7678f79e03cf1ef07bc78f3deaaaaaaaaaaaaaaaacf1e03cf1ef07bdeaaaaaaaaaab3c01e7aac3d6f5555555555555558f3c781ef3de780f3c7bc1ef7aaaaaaaaaaaaaacf1ef3c079e3de0f7aaaaaaaaaaaacf1e03cf1ef55555556781eaaaaaaaaaaacf1e078f7bd567bdeaaacf3dbd55555555555).1
private def s208 : State := .scan 44625357 86451200 87 3
private def z208 : Certificate := (decode 4096 0x3de7bcf01e78f783de3c7aaaaaaaaaaaaaaaab3c7bcf01e78f783deaaaaaaaaaaab3c780f3c7bd55555559e07aaaaaaaaacc0f1ef3c079e7aaaaaaaacf1e03deaaaab3d55563cf79e03cf1ef55555555566f3de780f3c7aaaaaaaab1e780f7aaaaab379e03cf55555603d559bd555583de780f7aaaaaab3c783d555bd5598f1e0f5556f558f3c1eaaab379e0f555607aacdeaab0787aaadeb379ef56555555).1
private def s209 : State := .scan 3257651061 6397388800 97 2
private def z209 : Certificate := (decode 4096 0x3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaab7bf7679e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb03cf1ef07bc78f3c78f783de7bc0f55555555555555555555557b7eecc0f3c7bc1ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaaaaaaab5bf76079e3de0f78f1e78f1ef07bcf79eaaaaaaaaaaaaaaaaaaaaae6fdd8f01e78f783de3c79e3c7bc1ef7aaaaaaaaaaaaaaaaaaaabebf766f3c079e3de0f78f1e78f1ef3d555555555555555555600f3c7bc1ef1e3cf3d555555555555559803c7bc1ef1e3d55555555678f783de3c7bd55555555583de0f7bd555558f783de7aaaaaac7bc1ef7aaaac0f7aaac1ef7aaab3d55555555555).1
private def s210 : State := .scan 44625357 86451200 73 3
private def z210 : Certificate := (decode 4096 0x1e3c1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad67f7678f0f3c0f3c7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaaaaaaaaaaaaad6fdd9e780f3c7bc1ef1e3cf1e3def555555555555555557d7eecf0078f783de3c7bd5555555559e3def555555555555555558f3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f76781ef1e3cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd983f5555558f3c1e78f783de3c79e3c7bc1ef3de07bd555555555555555555555777eecc1e03cf1ef07bc78f3c78f7bd55555555555555555f5fbb3c079e3de0f78f1e78f1ef3d555555555555555555b5fbb1ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf7663de780f3c7bc1ef1e3cf3d555555555555555567bcf01e78f783de3c79e3d555555555555555558f3c079e3de0f78f1e7bd5555555555555559bcf01e78f783de3c79eaaaaaaaaaaaaaac01e78f783de3c7aaaaaaaaaaaab30078f78f5555678f7bd55583deab1ef7aab1ef5555555555555559e7d555).1
private def s211 : State := .scan 2722146777 5359974400 127 2
private def z211 : Certificate := (decode 4096 0xf1ef07bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaaaab01fdd9e3de0f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaaaaaac1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaab1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaab0f07bc78f3c78f783de7bc0f5555555555555555556f07bc78f3c78f783de7bc0f555555555555555555607bc78f3c78f783de7bc7aaaaaaaaaaaaaaaab07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaab03c78f3c78f783def555555555556f1e3cf1e3de7aaaaaaaaade079e3c7bdeaaaaaac79e3d55563cf1eaac3d663d55555555555).1
private def s212 : State := .scan 2722146777 5359974400 89 2
private def z212 : Certificate := (decode 4096 0x1e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaf37f7660f79ef03c0f3de78f783c78f1ef1e7bc1e0f5555555555555555555555555555bcfeec7bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab39fdd87bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555f4feecc78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd8f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc9fdd879e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555557e3fbb379e3cf1e3de0f79ef03c0f3de78f783c78f1ef1ef555555555555555555555555555555598feec7bc78f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555555c8feecc07d555555555).1
private def s213 : State := .power 44625357 86451200 61 1 2
private def z213 : Certificate := (decode 4096 0x79e7bc78f1e3cf1ef5555555967fbb3c7879e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f7678f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafc7f767801ef07bc78f3c78f783de7bc0f03cf79ef5555555555555555555555555703fbb3c7bc1ef03cf1e3def55555560f1e3def55555bd5555555555555555555555557efbb3cf7bcf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c783d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555563dfeec7bc783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f555555555555555555555555555555555555555555555555555555555555555555555555555927fbb3c7d555557efbb).1
private def s214 : State := .scan 2632896063 5187072000 83 2
private def z214 : Certificate := (decode 4096 0x3c1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaac83fdd9878f781e079ef3c7bc1e3c78f78f3de3d555555555555555555555570bfbb3787bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf67f767bc78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555e4feec79e3c7bc1ef3de0781e7bcf1ef078f1e3de3deaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd980f783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f761ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaaad07f7663de0f78f1e78f1ef07bcf7aaaaaaaaaab1e78f1ef3d5555583c7bdeaaab31ef55555555555555555555555).1
private def s215 : State := .scan 155340867717 306123699200 97 2
private def z215 : Certificate := (decode 4096 0x3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb5fdd9e3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac17f7678f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe9fdd9e007bc78f3c78f783de7bc0f03cf79e3de0f3d555555555555555555555555555f0feec783de3c79e3c7bc1ef3de0781e7bcf1ef0f555555555555555555555555555643fbb0f07bc78f3c78f783de7bc0f03cf79ef555555555555555555555555607bc78f3c78f783de7bc0f03cf7aaaaaaaaaaaaaaaaaaaaaab03c78f3c78f783de7bc0f7aaaaaaaaaaaaaaaade079e3c7bc1ef3de3d5555555555560f1e3de0f79ef7aaaaaaaaab3c0f7bd55bd5555555555555555555).1
private def s216 : State := .scan 44625357 86451200 59 3
private def z216 : Certificate := (decode 4096 0xfc1fbb3de3cf1e07f5555555c1fbb79ef1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab6a7fdd8f0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555625feed7eaaab03f767e3cf7878f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaab9dfdd8f7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd55555555555555555555555555555555555555c2feecf1e07bc1ef1e3cf1e3de0f79ef03c0f3de7bd555555555555555555555555683fbb3c79e3de0f78f1e78f1ef07bcf781ef5555555555555555555555ddfbb3c079e3de0f78f1e78f1ef07bcf7bd55555555555555555555737eecf0078f783de3c79ef555555555560f783de3c79ef55555555561e0f78f1eaaaaaac0f7bd55581edeaaaaaaaaaaaaaaaaaaab37d555).1
private def s217 : State := .scan 2097391779 4149657600 127 2
private def z217 : Certificate := (decode 4096 0x3de0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe4ff7678f783de3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d55555555555555555555555555555555555555555555555fafeec781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3cf555555555555555555555555555555555555555555555cafeec3c0f5557cbfbb30f03deaaad17f7663de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555556001e7bcf1ef078f1e3de3cf78f55555555555555555556079e3c7bc1e3c78f78f7aaaaaaaaaaaab3c781e3c7bd555556f55555555555555555555555555555).1
private def s218 : State := .scan 98577413613 195120358400 173 2
private def z218 : Certificate := (decode 4096 0xf3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd5555555555555555555555555555555555eafeec78781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab65fdd80f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab05fdd8f781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf01e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3de0f1e3c7bc79ef0783d5555555555555555555678f1ef078f1e3de3cf78f5555555555555559e1e0f1e3c7bc79ef7aaaaaaaaaaab03c78f1ef1e7bdeaaaaaaaaaab078f0f6f55555555555555555555555).1
private def s219 : State := .power 44625357 86451200 47 1 2
private def z219 : Certificate := (decode 4096 0xf79ef3de7807b03c78f3c7bd5555555e67fbb00f1e0f79e3c3c78f7aaaaaaaaaaaaaab04ff7679e03c783de78f0f1e3deaaaaaaaaaaaaaaaabd8ff76078f3de0f01e7bcf01e3c1ef3c7878f55555555555555555555555556c1feede0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaabddfdd81ef078f1e3de3cf783c079ef3c078f07bcf1ef555555555555555555555555555555565bfbb3c3f5555555555555555555f9fbb1e7bc0f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc783de0f78f0079ef3c78f0f1e3c007bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781e1e078f3c7879e1e780f3c7bcf1ef1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0d7fdd9ef1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555628ffbb3c07d55555555d9fbb).1
private def s220 : State := .scan 1918890351 3719366400 61 3
private def z220 : Certificate := (decode 4096 0x7bcf78f78783de0f78f5555555557c5feecf1e1e783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f5555555555555555555555555555555555557b3fbb3c3c7bc1ef3de0781e7bcf1ef078f1e3de3cf783c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf27f76780783de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaaaaac87f7678f783de079e3c7bc1ef3deaaaaaaaaaac1e3c7bdeaaaab3cf5555555555555555555555555581fbb1e7bc79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555555555560bfbb3c7879e3cf1ef07bc78f3c78f783de7bc0f7aaaaaaaaaaaaaaaaaaaaaaeefdd9e03cf1ef07bc78f3c78f783de7bdeaaaaaaaaaaaaaaaaaaaab9bf767803c7bc1ef1e3cf7aaaaaaaaaab3c7bc3d5555555555555555558f3c7879e3c079e3de0f78f1e78f1ef7aaaaaaaaaaaaaaaaaadafdd9e3c079e3de0f78f1e79eaaaaaaaaaaaaaaacf0078f783deaaaaab7aaaaaaaaaaaab3c7879e3c783d5559eaacf3dbd555555555555).1
private def s221 : State := .power 1037799 1964800 43 1 3
private def z221 : Certificate := (decode 4096 0x78f07bc79eaaae0fdd9e7bc79eaaab03f763cf0f563deaaaaaaaaacf1e1ef1eab43f7677eaaaac7e3de78f07879ef555705feecf3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaee3fdd9e78f3de0f01e7bcf01e3c1ef3c7878f1ef5555555555555555555555555556c1feecf000781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef5555555555555555555555555555555555555555e2feecf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafa7f760f781e78f1ef07bcf781e079ef3c7bc1e3c78f78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaacf1e3c0f79ef03c0f3de78f7aaaaaaaaaaaaaaac1e3de0781e7bd555555556780f03d5555561eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab63f7663eaaab).1
private def s222 : State := .scan 1744540119 3385350400 73 3
private def z222 : Certificate := (decode 4096 0x3c7bc78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3dfdd9e3c079e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feecf0f78f1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd9e3de0f78f1e78f1ef07bcf781e079ef3deaaaaaaaaaaaaaaaaaaaaaaaab41fdd9e00f1ef07bc78f3c78f783de7bd5555555555555555560f783de3c79e3c7bdeaaaaaaaaaaaab0f07bc78f3cf55555555607bc78f3cf5555555581e3c79ef55555bc0f7aadeaaaaaaaaaaaaaaaaaaaaac79e3c1ef07bc78f3c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaaaaaaaabc1fdd9e79e3de0f78f1e78f1ef07bcf781ef5555555555555555555556f7eecf03cf1ef07bc78f3c78f783de7bc7aaaaaaaaaaaaaaaaaaaaab5bf767803c7bc1ef1e3cf3d555555555560f783de3c79ef55555555561e0f78f1eaaaaaac0f78f1eaaaaab03dbd55555555555555555678f03c7bcf01e78f783de3c7bd5555555555555559e3c079e3de0f7aaaaaaaaaab3c01e7aadeaaaaaaab3c78f01e78f78f5555555559e07aaaaab3c783d555bd555555555).1
private def s223 : State := .scan 106416947259 209891724800 103 2
private def z223 : Certificate := (decode 4096 0x3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e3d5555555555555555555555555555555555555555555565bfbb3c781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1e3c7bd5555555555555555555555555555555555555555557cbfbb3c01e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555c4feec1e78f1ef07bcf781e079ef3c7bc1e3c78f78f3def55555555555555555555555555555556e3fbb0f1e3cf1e3de0f79ef03c0f3de78f783c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaab51fdd9ef1e3cf1e3de0f79ef03c0f3de78f783cf55555555555555555555555555723fbb03c78f3c78f783de7bc0f03cf79e3def555555555555555555555556f03cf1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaaab1e781ef07bcf781eaaaaaaaaac781ef3de3d555556079ef558f7ab3d55555555555555555555555).1
private def s224 : State := .scan 1744540119 3385350400 47 3
private def z224 : Certificate := (decode 4096 0x1e780f3c7bc1ef01e3c79e3deaaaaaaaf33fdd8f3c78f783c3c78f78f3de0f01e7bcf01e3c1ef3c7bd5555555555555555555555555577bfbb3c0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555558efeec07bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0dfdd81e78f1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaac1e3c78f783de0f01e7bcf3d55555555556781e03cf79ef55555555583c0f5555555555555555555555555555555555555555555555556d7eec783dd1fbb1e78f0f3cf78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef55555555555555555555555555555555555555d07fbb3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaeb7f76780783de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae67f7678f783de079e3c7bc1ef3de0781e7bcf1ef07bd5555555555555555555555563cf1e3de0f1ef03d55559e1eacf5555555555555555555555555555555591fbb3c7abc3f76f1e78f01e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe0ff7679faaaaaaabc3f763cf37d555555).1
private def s225 : State := .scan 32171769 62873600 131 3
private def z225 : Certificate := (decode 4096 0x783de3c79e3c7bc1ef3def555555555555555581ef1e3cf1e3de0f79ef7aaaaaaaaaaaaaaab03c78f3c78f783de7bd555555555555bc0f3c78f7bd55555583cf559e3d55555555558f783de3c79e3c7bdeaaaaaac79e7aac7b31eaaaaaaaaaac01ef1e3cf1e3de0f79ef55555555555555583de079e7aaab079eab3d5555555bc1ef1e3cf3d5558f3cf558f66f5555555581ef03cf3d55583cf55bd55555583de3c79e7aaab1e7bd58f66f555555560f78f1e7bd5563cf55556f1ef5555555).1
private def s226 : State := .scan 32171769 62873600 113 3
private def z226 : Certificate := (decode 4096 0x1e3cf1e3de0f79ef03c0f3de7bd5555555555555555555d8feec78f1e78f1ef07bcf781e079ef55555555555555555556a3fbb03de3c79e3c7bc1ef3de0781eaaaaaaaaaaaaaaaaaaaf87f760f78f1e78f1ef07bcf781e07aaaaaaaaaaaaaaaaaaaad87f76078f1e78f1ef07bcf781ef5555555555555555bc0f3c78f783de7bc0f7aaaaaaaaaaaaaac1e3c7bc1ef3de07aaaaaaaaaaaacf03de0f79ef1eaaaaaaab1e07bcf7aaaab3d555555555555555556600f1ef07bc0f3c78f783def55555555560f1e3def555559e7aaaaaaaaaaac1ef07bc78f3c78f783de7bc0f555555555555555555558f783de3c79e3c7bc1ef3de0781e7bd5555555555555555555555558783de3c79e3c7bc1ef3def5555555555555555bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaab03de3c79e3c7bc1ef3def55555555555555560f78f1e78f1ef07bcf781ef55555555555555555560f78f1e78f1ef07bcf7bd5555555555556f03cf3d5558f3c78f7bd5555558f3c78f7bd555563d98f5555555555567d5555).1
private def s227 : State := .scan 3506722821 6916096000 131 2
private def z227 : Certificate := (decode 4096 0x3cf1e3de0f79ef03c0f5555555555555555b8feede3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bd5555555555555555555555555555555d8feec3c78f3c78f783de7bc0f7aaaaaaaaaaaaaaab51fddbde3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaae47f767bc78f3c78f783de7bc0f555555555555555723fbb3de3c79e3c7bc1ef3de0781e7bcf1ef079eaaaaaaaaaaaaaaaaaaaaaaaaaab11fdd83de3c79e3c7bc1ef3de0781e7bcf1ef7aaaaaaaaaaaaaaaaaaaaaaab781e78f1ef07bdeaaaaaaaaac79e3c7bc1ef3de0781e7bd5555555555555555563cf1e3de0f79ef03c0f55555555555555587acc78f783de7bc0f55555555563de0f79ef1eaaaaab07bcf7aacf6f5555555555555555).1
private def s228 : State := .scan 3313692207 6538854400 137 2
private def z228 : Certificate := (decode 4096 0x1e78f1ef07bcf781ef555555555555613fbb79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf78f5555555555555555555555555555555613fbb1e78f1ef07bcf781ef5555555555555f8feec79e3c7bc1ef3de0781e7bcf1ef078f1e3de3cf7bd5555555555555555555555555555555b8feec1ef1e3cf1e3de0f79ef03c0f3de78f783cf555555555555555555555555556f03cf1e3de0f79ef555555555563cf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaaab1e78f1ef07bcf781e079ef3c7bd555555555555555555583c7bdeaaab31e3de0f79ef03c0f3deaaaaaaaaaaaaab1ef07bcf781ef5555555583de7bc0f55555bcf781eaaaacf0f56f5555555555555555).1
private def s229 : State := .power 32171769 62873600 103 1 2
private def z229 : Certificate := (decode 4096 0xf1ef079eaaaaeb7f76780783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaae67f7678f783de079e3c7bc1ef3de0781e7bd5555555555555555560f1e3de0f79ef03c0f3deaaaaaaaaaaaaaaaacf1e3de0f1ef03d55559e03d5567aaaaaaaaaaaaaaaaaaaaaaaaac1e7aad77f766f78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf37f760f3de78f783deaaaaaaaacd7f76601e0f79ef03c0f3deaaaaaaaaaaab99fddbde0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f763c7bc1ef3de0781eaaaaaaaaaaaaea7f7678f783de7bc0f03cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab29fdd8faaaaaaaab).1
private def s230 : State := .scan 32171769 62873600 101 3
private def z230 : Certificate := (decode 4096 0xf3c78f1ef5555eefeecf007bcf781e079ef3c7bc1ef5555555555555555dcfeec783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaae67f760f1ef07bcf781e079ef3c7bc3d555555555555555555594feecf1e3de0f79ef03c0f3de78f787aaaaaaaaaaaaaaaaaaaab49fdd80f1e78f1ef07bcf781e079ef3c7bd55555555555555555555598feede079e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaab078f1ef07bcf781e079ef55555555555555556781ef07bcf781e07aaaaaaaaaaaab1e07bcf781e07aaaaaaaaaab03cf781ef5555563de07bd55556780f7aaab0f55555555555555555555555555677e079ef3c7bc1e7aaaaaaaaacd7f76780f3c7878f3c78f783de7bc0f03cf79ef555555555555555555557a3fbb07bc0f3c78f783de7bc0f03d555555555555555583c78f783de7bc0f03d55555555555555678f1e07bcf781eaaaaaaac1e3def559ef2aaaaaaaaaaaaaaaaaaaaaab378f781e079ef3c7bc3d55555555555570bfbb30078f1ef07bcf781e07aaaaaaaaaaaaaab89fddbcf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd8fd555559f555).1
private def s231 : State := .scan 3120661593 6161612800 109 2
private def z231 : Certificate := (decode 4096 0x3def1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3cf55555555555555555555555555555555555555555555555555555555741feec3ddefeecc0781e079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555555555555578bfbb1e7bc0f03cf7aaaaaaaaafe7f7661e0f79ef03c0f5555555555733fbb379ef07bcf781e079ef3c7bc1e3c78f78f3de0f01e7bcf3d555555555555555555555555555555555557d3fbb07bc78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaab1e78f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaac1e3def5555981ef7aab31ef07bcf781e079ef3c7bd5555555555555560f79e03c0f55555580f6f55555555555555555555555555).1
private def s232 : State := .scan 32171769 62873600 89 3
private def z232 : Certificate := (decode 4096 0xf3de7bcf003c78f78f3deaaaaaaaef7f763de0f1e3c7bc7bd5555555556dbfbb079ef3c7bc1e3c7bd555555555576bfbb03cf79e3de0f1e3deaaaaaaaaaaaad57f7603de0781e7bcf1ef079eaaaaaaaaaaaaaab05fddbc03de7bc0f03cf79e3de0f3d555555555555555556b3fbb07bc1ef3de0781e7bcf1ef07bd5555555555555555557d3fbb3c0f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaac781ef3de0781e7bcf1ef7aaaaaaaaaaaaaaab03cf781e079ef3c7bd5555555555558f781e079ef3c7bd555555555556780f03cf79ef55555555580079ef5555607bd5555555555555555555555555555555556607bcf3dee43fdd9e003c0f3de78f783cf55555555555574bfbb3c7bc1ef03cf1e3de0f79ef03c0f3de78f7bd55555555555555555555583c78f783de7bc0f03cf79e3deaaaaaaaaaaaaaaaaaaacf1e3de0f79e03c0f55555580f6f555555555555555555555555555559ef79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783cf5555555555555555555555555555555555555555555555555555555555555555555557b1feecf3f5559f555).1
private def s233 : State := .scan 2541569751 5029888000 173 2
private def z233 : Certificate := (decode 4096 0x1ef03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab15fdd8f37bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad17f760f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c7bd5555555555555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaab00f79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaacf1e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaab3c3c1e3c78f78f3def555555555556078f1e3de3cf7aaaaaaaaaab0781ef55bd555555555555555555555).1
private def s234 : State := .scan 2541569751 5029888000 127 2
private def z234 : Certificate := (decode 4096 0x3de3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555739feecf1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de7bd5555555555555555555555555555555555555555555555555555555555555555555555555555aa7fbb1ef3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1ef555555555555555555555555555555555555555555555555555555555555555555558c7fbb781e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc8ff760f3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab80ff76f1e3def3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef55555555555555555555555555555555555555555555555561bfbb3c7d55555555555).1
private def s235 : State := .scan 2348539137 4652646400 193 2
private def z235 : Certificate := (decode 4096 0xf3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef0f555555555555555555555555555555555555555555555555569bfbb3def3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e787bd55555555555555555555555555555555555555555555556ebfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03de78f783c78f1ef1e7bc1e03cf79e03c783de78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555559e1e0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555581e3c78f78f3de0f01e7bcf01e3deaaaaaaaaaaaaaaaaaaaaaaaac1e078f78f3de0f01e7bcf0f5555555555555555581ef1e7bc1e03cf79ef555555555555558f783de0f07aaaaaab1e0f07aaaaab03c1eaaaab3d55555555555555555555555).1
private def s236 : State := .scan 2348539137 4652646400 149 2
private def z236 : Certificate := (decode 4096 0x1e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac33fddbc7bc078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f079eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaee3fdd8f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad23fdd9e3cf78f3de0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac83fdd8f7bc78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3cf55555555555555555555555555555555555555555555555555555559efeec1e3de0f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783def5555555555555555555555555555555555555555555555555596feedf55555555555).1
private def s237 : State := .scan 2348539137 4652646400 127 2
private def z237 : Certificate := (decode 4096 0x1e3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab347fdd9e01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad81ff763de1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fd7fbb79ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783def555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555d57fbb07d55555).1
private def s238 : State := .scan 32171769 62873600 73 3
private def z238 : Certificate := (decode 4096 0xf7bcf01e78f783de3c79e3c7bc1e783c78f1ef1ef5555555557dbfbb3cf1ef078f1ef55555555e6feec01e7bcf1ef078f1ef5555555555566bfbb03cf1e3de0f3d5555559e3c0f7aaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab2bf767bcf02fd55555e5fbb1e79ef7bc1e1e0f1e3c3c0f3c78f78f03c1e00f79e3de3cf79e07bc780003c78f0f00783c079ef3c7879ef1e0783de7bcf1e0781ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556f87feecf78f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef1e0783c01ef3c7bc79ef3c0f78f000078f1e1e00f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555933feecf00fd55555556e7eecf1f5555).1
private def s239 : State := .scan 1898134371 3772416000 313 2
private def z239 : Certificate := (decode 4096 0xf1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafe3fdd9e00783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bcf1e03c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1e3cf1e078783de0f78f3c7879ef3c0f0f3deaaaaaaaaaaaaaaaaaaaaaaab3c01ef07bc79e3c3cf79e07bd5555555555555555560f03de3cf1e1e7bcf0f555555555555560f783c7879ef5555559e3cf55555555555555555555555555555555555).1
private def s240 : State := .scan 1898134371 3772416000 229 2
private def z240 : Certificate := (decode 4096 0x3de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c787bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555803feecf1e79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab66ff760f1e3c7bc1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555558e7fbb3c1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3cf55555555555555555555555555555555555555555555555555555555555555555555555555555555e67fbb0780f3df555555555555555555555).1
private def s241 : State := .scan 1898134371 3772416000 193 2
private def z241 : Certificate := (decode 4096 0x1ef79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e000f5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555f6bfeecf780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e079e3c7bc781e0f007bcf1ef1e7bcf03de3c01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad05ff760787bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3c7800f783c3c1e3c78781e78f1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559e3feec0f3df555555555).1
private def s242 : State := .scan 32171769 62873600 47 3
private def z242 : Certificate := (decode 4096 0xf79e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad3bfdd8f1e3c78f78f3de7aaaaaaaaaad77f7663de3c7bc1ef3de0781e7bcf1ef078f1ef555555555555555555555555693fbb1e78f1ef079faaaaaaaab71fddbc78f3c78f783de7bc0f03cf79e3de0f1eaaaaaaaaaaaaaaaaaaaaaaaaabd1fdd98f3de03cf1ef07bc78f3c78f781e3cf7bd555b07fbb1ef1e7bdeaaaac83fdd9e3c78f78f3deaaaaaab7dfdd80f783c78f7aaaaaab6dfdd807bcf1ef078f1ef5555555555678f1ef079eaaaaaacf0f079eaaab03cf55560f3d55555555555555555555555555555555555f5fbb37d555555).1
private def s243 : State := .scan 997324839 1951046400 103 3
private def z243 : Certificate := (decode 4096 0x1e1e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaada3fdd9e0079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacd7f7678f783de0f1e3de0f79ef03c0f3de78f783c78f1ef1e7bc7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae27f760f1e3de0f79ef03c0f3de78f783c78f1ef1e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f3de78f7bd5555555555559e03c0f3de7bd555555556001eaab3d555555555555555555555555555678f007bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef555555555555555555555555555555555555555582feecf1ef07bc0f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f55555556780f7aaab03deaaaaaaaaaaaaaaaaaaaaaaaaab3c01e3de0f781e78f1ef07bcf781ef5555555555555583c78f783de7bc0f7aaaaaaaaaaaab3c78f79eaaaaaaaaaaaaaacf1ef07bc03cf55bd56f55555555555555).1
private def s244 : State := .scan 997324839 1951046400 73 3
private def z244 : Certificate := (decode 4096 0xf079e3de0f78f1e78f1ef0783cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaba8ff76783c079ef3c078f07bcf1e1e3d555555555555555555555b87fbb007bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaabc0ff76079e078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaac77f7678f03c78f1ef1e7bc1e03cf79e03c783def55555555555555555555555555560f1e3c7bc1ef0780f3de780f55555555555556781e03cf79e03d5555555555560f01e78f3d56f5555555555555555555555555555555555555555555555555adfbb1e7bcf01e78f783de3c3c079ef3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaaaaaae23fdd9e3c7bc1e3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c787bd5555555555555555555555555555555555a6feecf3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadd7f76001e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaab078f1e3de0f783c1eaaaaaacf03c1eaaaab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf2fdd9e3c3cf7d5555555).1
private def s245 : State := .scan 30096171 58944000 113 3
private def z245 : Certificate := (decode 4096 0x3debadfdd9e3de0f781ef07bcf781ef5555555556d3fbb03c7bc1ef3de07bd5555555555793fbb3c78f783c7bc7aaacf3dbd5555555555555555555556603c07bcf781ef55555556b3fbb31ef07bc78f3c78f783de7bc0f03cf79e3de0f3d5555555555555555555555558f3c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaab0f598f1ef078f781ef555559e03deaaac3d555555555555555555560f783de079e3c7bc1ef3deaaaaaaaaaac1e3c7bc1ef7aaaaaaaacf1eaaaaaaaaaacc7bc1ef1e3cf1e3de0f79ef1eaaaaaaaaaacf1eaaab1e78f556f5555555555555).1
private def s246 : State := .scan 3099905613 6130176000 109 2
private def z246 : Certificate := (decode 4096 0x3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad9bfdd9e03cf01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac23fdd9e3de0f78f0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555555555555555564bfbb1ef3de0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabf9fdd87bdeaee7f7661f59fdd98f783de7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf7bd55555555555555555555580079ef3c7bc1e3c7bd555555555555581e78f1ef079eaaaaaacf1e0f55bd555555555555555555555555555555555).1
private def s247 : State := .scan 30096171 58944000 101 3
private def z247 : Certificate := (decode 4096 0x3cf79e03cf1ef07bc03cf79e3deaaaaaad57f7603c0f3de78f7aaaaaaaaae97f7678f1ef078f781e07aaaaaaab3c07bd55580f6f55555555555555555555555555559bcf3f567bcf01ef1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf3d55555555555555555555555555555555555555555555555555555567bfbb3c7bc1ef1e0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d5555555555555555555555555555555555556b3fbb1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79ef555555555555555555555555555555555555b4feec78f7bd55d4feecc78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaab3c0781e7bcf1ef079eaaaaaaaaaaaaab000f3de78f783deaaaaaaaaaac0f3c7bd5bd5555555555555555555555555555559f555).1
private def s248 : State := .scan 2377597509 4715520000 199 2
private def z248 : Certificate := (decode 4096 0x1e079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf23fdd8079ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac43fdd81e78f1e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bd55555555555555555555555555555555555555555555555555555eefeecf1e078f1e3de3cf783c079ef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab078f1e3de0f783c079ef3c078f07bcf1e1e3c7bd55555555555555555555555556781e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaac1e03cf1e03c783def55555555567801ef55bd555555555555555555555555555555555).1
private def s249 : State := .scan 2197020483 4361856000 229 2
private def z249 : Certificate := (decode 4096 0x783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab64ff7678f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab58ff760f1e3c7bc1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d5555555555555555555555555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3c78f3c7879e1e0f783de3d55555555555555555555555555555559e00783de78f0f1e3cf1e1e78783de1eaaaaaaaaaaaaaaaaaaaaaaaac03de78f0f1e3cf1e1e78783deaaaaaaaaaaaaaaaaaaaab07bcf1e03c79e3c3cf7aaaaaaaaac78f3d55555555555555555555555555555555555555).1
private def s250 : State := .scan 2197020483 4361856000 163 2
private def z250 : Certificate := (decode 4096 0x1ef783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabc97fdd9e3c7bc1ef3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac9bfdd9ef3de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabaaff7601e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555de7fbb03cf7d5555555555555555).1
private def s251 : State := .scan 30096171 58944000 73 3
private def z251 : Certificate := (decode 4096 0x1ef783de3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f03cf1e3de3c0f07803de78f78f3de781ef1e0000f1e3c3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad3dff765faaaaaabc1fdd8f079e3de0f78f1ef1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3aff7678f1ef07bdef3c078f07bcf1e1e3c79e3c3cf0f07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f07bd555555555555555555555555555555555555555555555555555555555555555555555ac7fbb3cfd55555555555555555556b7eecf07bcf01e78f783de3c79e3c7bc1e79ef3c7bdeaaaab75fdd9e079ef3c7bdeaaaaaab55fdd80079ef3c7bd555555581e7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf2fdd9879f5555555).1
private def s252 : State := .scan 1835866431 3654528000 439 2
private def z252 : Certificate := (decode 4096 0xf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559e3c0f79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3de781e1e781e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c781e0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac003c1e3c7bc783c78f78f1e7bc0f07bcf1e3def555555555555555555555555555555601e3c7bc783c78f78f1e7bc0f07bcf1e3def5555555555555555555555555555583c78f0f078f1ef1e3cf781e0f7bd5555555555555555558f078f1ef1e0f7ab3d55555555555555555555555555555555555555555555).1
private def s253 : State := .scan 1835866431 3654528000 367 2
private def z253 : Certificate := (decode 4096 0x3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f3d55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559f7fbb1e3cf1e07bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555937fbb3c07879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01ef555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555775feec1e7bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556d5feec1ef1f555555555555555555).1
private def s254 : State := .scan 1835866431 3654528000 313 2
private def z254 : Certificate := (decode 4096 0x1e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf49ff767801ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e03cf79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab147fdd8783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c780f3c78f0f1e079e3de0f78f07bc1ef1e00f3de78f1e1e3d5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fc3feec1ef3c787d5555555555555).1
private def s255 : State := .scan 872788959 1711340800 139 3
private def z255 : Certificate := (decode 4096 0x7bc0f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac1e3c7bc1ef3de0781e7bcf1ef078f1ef5555555555555555555555555678f1e07bcf781e079ef3c7bc3d555555555555555560f1ef03c0f3de7bd55555555559e03c0f3deaaaaaaac07b7aaaaaaaaaaaaaaaaaab03c0f3c78f783de7bc0f03cf79e3de0f3d55555555555555555555555583c78f783de7bc0f03cf79e3de0f7aaaaaaaaaaaaaaaaaaaaaab3c78f783c7bc0f7aaaaacf01ef55561eaaaaaaaaaaaaaade01e3c7bc1ef3de0781e7bcf1ef5555555555555555555678f1e07bcf781ef5555555581e7bc0f555558f781eaaaacf0f56f5555555555583c78f03de7bc0f55555556079ef1eaaac7bdeab3de555555555678f1e3d6f55555555555).1
private def s256 : State := .scan 110844197793 219051622400 137 2
private def z256 : Certificate := (decode 4096 0x1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555cafeec781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef5555555555555555555555555555555555555555f2feec0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab79fddbc3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac67f760f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555653fbb3c78f03de7bc0f03cf79e3de0f1e3c7bc7bd55555555555555555555555581e7bc0f03cf79e3de0f3d55555555555555563de0781e7bcf1ef079eaaaaaaaaaaaaaaacf01e079ef3c7bc1e7aaaaaaaaaaaaaac003cf79e3def55555555807bcf7aaacf7bd55555555555555555555555).1
private def s257 : State := .scan 872788959 1711340800 115 3
private def z257 : Certificate := (decode 4096 0xf3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f555555555555555555555555555555555555c6feec3f5560f783de0f1ef07bcf781e079ef3c7bc1e3c78f78f3de0f01ef5555555555555555555555555555555555653fbb078f1ef07bcf781e079ef3c7bc1e3c78f78f3de3d55555555555555555555555555555559e3c7bc1e3de0781e7bcf1ef07bd555555555555556780f03cf79e3def5555555555580079ef3deaaaaab03deaaaaaaaaaaaaaaaaaaaaaaac3c1ef0f3c78f783de7bc0f03cf79e3de0f1e3c7bc79ef7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab09fdd83c78f783de7bc0f03cf79e3de0f1e3c7bc79ef5555555555555555555555555555559e3c7bc1e3de0781e7bcf1ef5555555555559e03c0f3de7bd555555556001eaab7aaaaaaaaaaaaaaaaaaadf555555).1
private def s258 : State := .scan 95133996531 188247488000 157 2
private def z258 : Certificate := (decode 4096 0x78f783c78f1ef1e7bc1e03cf79e03c783de78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab4dfdd81e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555566bfbb3c78f1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03c783de7bd55555555555555555555555555555555555555560bfbb03cf781e079ef3c7bc1e3c78f78f3de0f01e7bcf01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab1ef03c0f3de78f783c78f1ef1e7bc1e03cf79e03d55555555555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f3de78f783c78f1ef1e7bc1e0f55555555555555555555555807bcf1ef078f1e3de3cf7bd5555555555555559e3c7bc1e3c78f78f3def555555555555559e1e0f1e3deaaaaaac0f1e3deaaaaab078f5555555555555555555555555).1
private def s259 : State := .scan 89897262777 177979443200 181 2
private def z259 : Certificate := (decode 4096 0x1e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1ef555555555555555555555555555555555555eafeec00f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef5555555555555555555555555555555555555592feec0781e7bcf1ef078f1e3de3cf783c079ef3c078f07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf17f76780f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd55555555555555555555555555555555555556001e7bcf1ef078f1e3de3cf783c079ef3c07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03de78f783c78f1ef1e7bc1e03cf79e7aaaaaaaaaaaaaaaaaaaaaaaab3c78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaab3c3c1e3c78f78f3de0f07aaaaaaaaaaaaaaaac0f1e3c7bc79ef1eaaaaaaaaaaab0781e3de3cf7bd555555607bc79ef7aaaaab3d555555555555555555555).1
private def s260 : State := .scan 872788959 1711340800 97 3
private def z260 : Certificate := (decode 4096 0xf3de780f3c7bc1ef0f3c078f07bcf1e1e3c79e3deaaaaaaaaaaaaaaaaaaaf63fdd83c079ef3c078f07bcf1e1e3c7bd5555555555555555555555847fbb3c78f0f1e3c7bc79ef0780f3de780f1e0f79e3c3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad77f760f79e3cf79e3de0f1e3c7bc79ef0780f3de780f1e0f79ef55555555555555555555555555555555576bfbb000f3de78f783c78f1ef1e7bc1e03cf79e03c783def55555555555555555555555555555555555807bcf1ef078f1e3de3cf783c079ef3c078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1e3c7bc79ef0780f3de780f1ef555555555555555555555555555678f03c78f1ef1e7bc1e03cf79e03d555555555555555555555583c78f1ef07bc1e0f5555556787ab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf2fdd9e3de780f079e7aaaf0bfdd879e3c3c78f3c7879ef5555555555555769feecf07bcf1e1e3c79e3cf55555555555555f27fbb00f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaabf0ff76f0f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaad03fdd83c78f1ef1e7bc1e03cf79e03c783de78f0f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabddfdd9e3c7dfaaaaaaaaaaaaaaaaaaab3c78078f0f1e3cf1e1e7bd555555555555fa7fbb078f07bcf1e1e3c79e3cf5555555555555555689feec00f3de780f1e0f79e3c3c78f3c7bd55555555555555555555555691feec0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaabb0ff76078f1e3de3cf783c079ef3c078f07bcf1e1e3d5555555555555555555555555555559efeede1faaaaaaaaaaaacf7d5555).1
private def s261 : State := .scan 872788959 1711340800 53 3
private def z261 : Certificate := (decode 4096 0x78f7b7bc1e03cf79e03d55555555555661feec79ef3cf1e3de0f79ef03c0f3de78f783c78f1ef1e7bc1e03cf3d87bc4ff760f555555555555555555555555555555555555555557e3fbb1ef07bc78f3c78f783de7bc0f007bd5967fbb3cf3c7bd55769feecf03c783de7bd555555689feec1e3c1ef3deaaaaaaae13fdd83c03cf79e03c783def5555555555555947fbb0780f3de780f1e1eaaaaaaaaaaaaac23fdd8f783de0f01e7bcf01e3deaaaaaaaaaaaaaaac783c079ef3c078f7aaaaaaaaaaaaaab03c079ef3c078f7aaaaaaaaaaaaaac1e03c79e1eaaac787aaac0f558f555555555555555555555555555555555555555555555590feecf1e1f55555555555).1
private def s262 : State := .scan 1037799 1964800 29 4
private def z262 : Certificate := (decode 4096 0x1e78f78f3de3cf1e1e7bdeaaaaaaaaaaaaac5f764ff62fbb1e3c78f78f7aaaaac03fdd9bc0f3de78f783c78f1ef03c1e1e78f1e03cf1e3c3c781e78f783de3c1ef07bc7803cf79e3c7878f1e003de0f0f078f1e1e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac4dff7678f79e03cf79e0079e1e0f0f3c78f01e78f1e1e3c0f3c7bc1ef1e0f783de3c01e7bcf1e3c3c78f001ef078783c78f0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad55ff760f01e7c7faaaaaaaaaaaaaaaaaaaaaaaaae57f763cf7bc78f3c78f783de7bc0f03cf79e3de0f5555555555555555555555555723fbb30ff555555f3eede78f1ef1e7bc3f97eecf1e07acf7aaaaaaaaaaaaaaba7dd9e3c7bc79fbfaaaaaaae9f76f2feb27dd8f3def07bc78f3c78f783de7bc0f03cf3defd3fdd9e0783def5555749feec78f0f5555e27fbb078f003cf79e03d55555555691feec7bc1ef0780f3de787aaaaaaaaaaaac783c079ef3c3d555555555560780f3de787aaaaaaaaaab0780f1e7bd563deadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab21fdda7f5663f9e1ef1eab43f7665faaac787eaab1f555555).1
private def s263 : State := .scan 23869377 47155200 211 3
private def z263 : Certificate := (decode 4096 0x1e7bcf1e780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae23fdd83c78f1ef07bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3cf5555555555555555555555555555555555555555555555556781e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef55555555555555555555555555555555555555555555583c079e3c078f07bcf1e1e3c79e3c3cf0f07bd5555555555555555555555555567801e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879ef555555555555555560f79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac0f3de78f03c78f1ef07bc1e03cf79e03c783de78f0f1e3cf1e1e79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c0f01e7bcf01e3c1ef3c7878f1e78f0f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3deaaaaaaaaaaaaab3c00f07bcf7aaaaaac03def5556f55555555555555555555555560f1e3c7bc1e0780f3de780f1e0f79ef55555555555555555583c079e3c07aaaab3c7aaaaaaaaaaab3c0f01e78f0f5559e7aaaaaaaaab0f55555555555555555555).1
private def s264 : State := .scan 4750006023 9431040000 211 2
private def z264 : Certificate := (decode 4096 0x79e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad0bfdd81e7bcf1e01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab78ff760f1e3c7bc1ef0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d5555555555555555555555555555555555555555555555555555559e0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf3d555555555555555555555555555555555555555555555555555560f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783deaaaaaaaaaaaaaaaaaaaaaaab07bcf1e1e3d5555555555555555555555555555555555555555).1
private def s265 : State := .scan 4606789761 9148108800 241 2
private def z265 : Certificate := (decode 4096 0x3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd55555555555555555555555555555555555555555555555555555555555555555555555555b27fbb078f1e3de1e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de07aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc3fdd9e0780f3de780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c783d555555555555555555555555555555555555555555555555555555555560f01e78f01e3c1ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf003c1ef3c7878f1e78f0f3c3c1ef07bc79e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaab00f79e3c3c78f3c7879e1e0f783de3d555555555555555555555555583de78f0f1e3cf1e07bd5bd555555555555555555555555555555555555555).1
private def s266 : State := .scan 3890708451 7733452800 313 2
private def z266 : Certificate := (decode 4096 0x783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab64ff767801e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f3d5555555555555555555555555555555555555555555555555555555555555555601ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1ef55555555555555555555555555555555555555555555555555555555555555583de78f0f1e3cf1e078783de0f78f3c7879ef3c0f0f3c3cf1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e79eaaaaaaaaaaaaaaaaaaaaac1e07bc79e3c3cf79e07879ef55555555555555555583de0f1e1e7bcf0f5555555559e3c0f7ab3def55555555555555555555555555555555555555).1
private def s267 : State := .scan 3890708451 7733452800 211 2
private def z267 : Certificate := (decode 4096 0xf078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3c00f3c3c1e1e78f1e03cf1e3c3c781e78f783def555555555555555555555555555555555555555555555555555555555555555555555555555555555555555b53feec0f3de78f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555977fbb078f1e3de1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab82ff7678f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f07878f5555555555555555555555555555555555555555555555555555555555555555555555555555555555557b9feec1e03cf7d5555555555555555555555555).1
private def s268 : State := .scan 3747492189 7450521600 331 2
private def z268 : Certificate := (decode 4096 0xf79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab94ff7601ef3c7878f1e78f0f3c3c1ef07bc79e3c3cf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de07bd555555555555555555555555555555555555555555555555555555555555555555555555560f79e3c3c78f3c781e1e0f783de3cf1e1e7bcf03c3cf0f3c781ef0078f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf007bc1ef1e78f0f3de781e1e7879e3c0f7803d5555555555555555555555555555555560f03de3cf1e1e7bcf03c3cf0f3c783d55555555555555555555555583de0f1e1e7bcf03c3cf0f3c79eaaaaaaaaaaaaaaaaaacf1e07bcf03c3cf7aaaaaaaaacf1e07879ef55555556783d555555555555555555555555555555555555).1
private def s269 : State := .scan 3747492189 7450521600 211 2
private def z269 : Certificate := (decode 4096 0xf79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc7bd55555555555555555555555555555555555555555555555555555558cbfeec0f3de78f0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7878f1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf21ff760f1e3c7bc0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bd55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555655feecf07bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0787aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabb2ff760f01e7bcf01f555555555555555555555555555555).1
private def s270 : State := .scan 3031410879 6035865600 489 2
private def z270 : Certificate := (decode 4096 0x3c0f1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e1eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf1e07801e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab000f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac03c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1ef55555555555555555555555555555555555555555555560f1e3c3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f3d5555555555555555555555555555555558f078f1ef1e0f781e0f79e3c7bc0f5555555555555559e03c1ef3c78f7bd55555555556003de78f1ef7aaaaaaaac1ef3d555555555555555555555555555555555555555).1
private def s271 : State := .scan 3031410879 6035865600 439 2
private def z271 : Certificate := (decode 4096 0xf79e07879e1e78f03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab26ff7678f03de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783c0f783de7bc1e0f555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559e3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de3d555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555556781e07879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab7d555555555555).1
private def s272 : State := .scan 3031410879 6035865600 337 2
private def z272 : Certificate := (decode 4096 0x79e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c7bd55555555555555555555555555555555555555555555555555555555555555555555556e4ffbb07bcf1e1e3c79e3c03de00f1e0f1e3de3c1e3c7bc78f3de0783de78f1ef03cf1e1e0f0f07878f1e7878f3c3cf01e0f03de0f79ef0780f3de780f3de7801ef55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555600ffbb3c0f3c781ef0078f078f1ef1e0f1e3de3c79ef03c1ef3c78f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bcf783c079ef3c079ef3cf555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555557ddfeec1e0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bd5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555fb7fbb07bc7d5555555555555555555555555).1
private def s273 : State := .scan 23869377 47155200 127 3
private def z273 : Certificate := (decode 4096 0x1e7bcf1ef078f1e3de3cf783c079e0f03de0f79ef0780f3de780f3de7801e78783c3cf1e3c079e3c7bd555555555555555555555555555555555555555555555555a8bfeecf001e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf0f07879e3c783d5555555555555555555555555555555555555555555555555555555555555555556b4ffbb17f5555555555555555555555555555fafeecf1ef07bc78f1ef07bcf1eca0ffdd827f5555555555793fbb1e78f1ef0783c781e78f783de3c1ef07bdeaaaaaaaaaaaaaaaaaaabd77fdd9e3de780f3de7801e78783c3cf1e3c079e3c7878f03cf1ef07bc7bd5555555555555555555555555555555555555555555555aabfeec03faaaaaaaaaaaacf1e3de0f1e0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bc1ef3de0f01e7bcf01e7bcf003cf7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf5bfdd807bc1ef1e78f0f3de781e1e7879e3c0f7803c783c78f78f078f1ef1e3cf781e0f79e3c7bc0f3c78783c3c1e1e3c79e1e3cf0f3c0783deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafcbfdd81e7bcf1f7eaaaaaaaaaaab3c03f55581f555555555555555555555).1
private def s274 : State := .scan 2601762093 5187072000 571 2
private def z274 : Certificate := (decode 4096 0x783c3c78f3c3c79e1e780f0781ef07bcf78f55555555555555555555555555555555833feec783c78f78f078f781e78f0f078783c3c78f3c3c79e1e780f0781ef07bdeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac89ff7678f1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e07bd55555555555555555555555555555555555555555c13feec007bcf1e3de079e3c3c1e1e0f0f1e3cf0f1e7879e03c1e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab07bcf1e3c079e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef5555555555555555555555555555555555601e3c3c1e1e0f0f1e3cf0f1e7879e03c1ef5555555555555555555555555555555678f0078783c3c78f3c3c79e1e780f1eaaaaaaaaaaaaaaaaaaaaaaaaac1e00f0f1e3cf0f1e7879e1eaaaaaaaaaaaaaaaaab078781e7878f3c3d5555555560f0f1ef555559e03deab0f6f55555555555555555555555555555555555555555555555).1
private def s275 : State := .power 1037799 1964800 23 1 3
private def z275 : Certificate := (decode 4096 0x1ef3de7bdeaaafcfdd9e7bcf79e03cf1ef07bc03c78f1ef1e7bdeaaaaaaaaaac77f761e78f783c78f1ef1e7bcf5555555555555571bfbb3c78f01e079ef3c7bc1e3c78f78f3deaaaaaaaaaaaaaaaaaaaaf17f760f1ef03c0f3de78f783c78f1ef1ef5555555555555555555556780f03cf79e3de0f1e3deaaaaaaaaaaaaaaaac003cf79e3de0f1eaaaaaaaaaaac03de78f783c7aaaaaaaab3de78f03deaab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadcfdd9e3c3cf7bcf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3c1e3c7bc783c78f78f1e7bc0f07bcf1e3de079e3c3c1e1e0f0f0f607ac85ff76780f3c3d55577cffbb07879e1eaaaaab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacf3fdd9ef780f1e0f79e3c3c78f3c7879e1e0f783de3cf1e1e7bcf03c3cf079e03cf7aaaaaacd5ff7678f03cf03de0f79ef0780f3deaaaaaaaaaaaaaaaec5ff76003c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaad79ff76078f3c3cf01e0f03de0f79ef0780f7aaaaaaaaaaaaaaaaaaaaaaaaaaacb9ff760f1e3cfd555555555555555555555555555555555555555555555555555555555555555dc7fbb3c07d55555555555f1fbb).1
private def s276 : State := .scan 847881783 1646895360 71 3
private def z276 : Certificate := (decode 4096 0x78f3d5566f1e3c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01e3deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad13fdd9e3c3cf7bc78f783de7bc0f03cf79e3de0f1e3c7bc79ef0783d555555555555555555555555555555555693fbb3c78f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaaacc7f76780f3c7bc1ef03cf3d55583cf55bd555555555555555555555563cf1e1e7bc3de3c79e3c7bc1ef3de0781e7bcf1ef07bd555555555555555555555555555b0feecf0f783de3c79e3c7bc1ef3de0781e7bcf7aaaaaaaaaaaaaaaaaaaaaaaaab81fdd9e03cf1ef07bcf55555555555555555559e3c3cf1e3c079e3de0f7bd55555555556787aaaab3cf6f5555555555).1
private def s277 : State := .scan 19718181 37429440 43 4
private def z277 : Certificate := (decode 4096 0x3cf1e1e3c3deaaab13f766f3cf1e1e7bc3cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f0f3c3cf1e07bc01eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba8ff7678f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e78783de0f78f3c7879ef3c0f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaae03fdd9e03cf1ef07bc0f3c78f783de7bc0f03cf79e3de0f1e3deaaaaaaaaaaaaaaaaaaaaaaaaaab078f1ef07bcf781e079ef3c7bc1e7aaaaaaaaaaaaaaaaaaaaaaacf1e3de0f1ef03c0f55555556780f7aaab03deaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaba3f763cfaaaaaaac1e3de3cf0f3c787bd55555583c7879ef3def555555559e3d555555555598f01e7bc79e3c3cf55555555558f3c3cf3d55583d6f5555566f1e3c79eaab378f79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaaab4bf7678f0f3c7bcf07aaaaacf1e1eaab7aaaaaaaaab1e78f0f3c7bdeab3def55555555bd555563c0f7aadeb378f3cf55bd56f55555555).1
private def s278 : State := .scan 611263611 1197742080 103 3
private def z278 : Certificate := (decode 4096 0x79ef3c079e3de0f783de78f783c78f1ef1e7bc1e03cf79e03c783de78f0f1e3cf1e1e7878f555555555555555555555555555555555555555555555557ebfbb0079ef3c7bc1e3c78f78f3de0f01e7bcf01e3c1ef3c7878f1e78f7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab95fdd9e3c7bc1e3de0781e7bcf1ef078f1e3de3cf783c079ef3cf555555555555555555555555555555559e03c0f3de78f783c78f1ef1e7bc1e03deaaaaaaaaaaaaaaaaaaaaaaaaaaac003cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaac0f3c78f783c78f1ef1ef555555555555678f03c78f7aaaaaadeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab3c780f3c7bc1ef00781e7bcf1ef078f1e3de3cf783c079ef3c078f07bcf1e1ef555555555555555555555555555555555555555555e2feec3de7bc0f03cf79e3de0f1e3c7bc79ef0780f3de780f1e0f7bd5555555555555555555555555555555555555556f3fbb3c78f783c7bc0f03cf79e3de0f1e3c7bc79ef1eaaaaaaaaaaaaaaaaaaaaaaab3c0781e7bcf1ef078f1e3de3cf7bd55555555555555555555580079ef3c7bc1e3c7bd555555555555581e78f1ef07bd55555678f3dbd5555555555555555555555555555555559e03cf1ef07bc03c78f783de7bc0f7aaaaaaaaaaaab3c78f79eaaaaaab078f1ef3d55555bd555555555555555).1
private def s279 : State := .scan 611263611 1197742080 73 3
private def z279 : Certificate := (decode 4096 0x1e3de3c79e3c7bc1ef3de0781e79e78783de1eaaaaaaaba2ff7678f3c78f3c7879e1e3d555555555556d9feec1e3c78f7879ef3c078f07bcf1e1e3c79e3c3cf7aaaaaaaaaaaaaaaaaaaaaaaac63fdd9e079ef3c078f07bcf1e1e3c79e3cf55555555555555555555555651feec1e03cf1e03c783de78f0f1eaaaaaaaaaaaaaab3c00f07bcf1e1e3d5555555555807bcf1e1ef5555555583de79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabe1fdd8f79e3de0f78f1e78f1ef079e3c79e3c3cf0f07bc1ef1eaaaaaaaaaaaaaaaaab6cff7679ef3c7878f1e78f0f3c3c1ef07bdeaaaaaaaaaaaaaaaaaaaaab34ff7601e03c783de78f0f1e3cf1e1e78783de1eaaaaaaaaaaaaaaaaaaaaaaaaaaaace3fdd81e79e0f01e7bcf01e3c1ef3c7878f1e78f0f3c3c7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc3fdd9e3c7bc79ef0780f3de780f1e0f79e3c3c78f3c7879e7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab20ff760f1e3c7bc1ef0780f3de780f1e0f79e3c3c78f3c7bd55555555555555555555555555559e0780f3de780f1e0f79e3c3c78f7aaaaaaaaaaaaaaaaaaaaaaaab0780f3c780f1e0f79e3c3deaaaaaaaaaaaaab3c00f07bcf1ef5555555601ef3c7bd5555560f79eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaadefdd9e3c3cf7d5555555).1
private def s280 : State := .scan 374645439 711257600 59 4
private def z280 : Certificate := (decode 4096 0xf3de0f1e79eaaab31fdd9e3c3cf3de780f3c7bc1ef1e3d5555555555555657eecf1e03cf1ef07bdeaaaaaaaaaab3c01e3de3d5555bd555555555555555563cf03c079e3de0f78f1e7bd55555555555555b5fbb3c7879e3de780f3cf555555559e3c1eaaacf555555555583c7879e3de787aaaab3cf6f555555559e3d5555555879e07bcf01e78f783de3c7bd55555555555555797eecf1e07bcf79e03cf3d5555555559e3de783d5555678f0f555bd55555555583c781ef3de783d5555559e3def559ef7aaaaaaaacf1eaaaaaab1e781e7aacf556f5555).1
private def s281 : State := .scan 16109753877 31295334400 73 3
private def z281 : Certificate := (decode 4096 0xf3c7879e7b3cf1ef55d8feecf00f1ef07bdeaaaaac07f760f783deaaaab0f07bd55581ef55587aaaaaaaaaaaaaaaaaab078f03cf7aafc7f7678f78f1ef5555623fbb3c7bc1ef1e3d555555683fbb3c01e3de0f7aaaaaac1ef07bd555561e3d561eadeaaaaaaaaaaaaaaacf1e079e780f3c7bc1ef5555555555757eecf1e03cf1ef07bd55555555559e00f1ef5559e3d555555555678f1e03cf1ef555555567803cf5587adeaaaaaaacf1e01ecf5555567bd5555555555).1
private def s282 : State := .scan 374645439 711257600 43 4
private def z282 : Certificate := (decode 4096 0x3cf3cf1ef07bdeaaaaaabbbf763c1e3c3cf79ef3c079e3de0f7bd555555555555555557c7eecf3c7879ef3de780f3c7bc1ef7aaaaaaaaaaaaaaaaaab63f763cf3f5555555678f1e3de3cf1e1e7bcf79e007bc78f55557c3fbb3c7bc1ef7aaaaaaaaaaaaaaaaaaaaae0fdd8f3c3cf1e1e78f1ef07bc78f7aaaaaaaaafefdd9e0f3c7bc1ef1e3d5555555555edfbb3c01e3de0f7aaaaaacf1eaaaaaaaaaaaaaaab078f0f3c03cf1ef07bdeaaaaaaaaac6fdd9e3c079e3de0f7aaaaaaaaaab3c01e3de3d5555bd5555555555559e3c3cf1e3c07bd555567aab3cf6f55555555555555558f1f5555).1
private def s283 : State := .power 54621 98240 19 2 4
private def z283 : Certificate := (decode 4096 0x79e3def63cf79eaaaaaab3cf79e0f5555797eec78f78f3de3cf1e1e780f3c7aaaaae6fdd9e3c079e3d55555567803d6f5555555555555555556afbb78f1ef1e79ec1e3de1eaaaafefdd9e3c0f79ef3c079e3d555555555678f79e03cf1eaaaaaaaacf1e03cf555556781eaaaaaaaaaaaaaaaaaabe7dd8f3efd55555678f7bc79ef1e78f0f3deaaaaaaaaaab37dd9bc78f78f3cfd555557cfbb1e7bcf1e3cf0f3de7bdeaaaaaf4fdd8f3c3cf1e1e7bd555555583c7879ef5555559e3c3cf1ef56f55555555555555559beaaaaab).1
private def s284 : State := .scan 15785469 28397120 31 5
private def z284 : Certificate := (decode 4096 0x79edeab7aac78f66f3c78f3c7bc1ef1e3cf1e3de0f79ef03c0f555555555555555555555557f7eede3cf781e1e7bcf79e03cf3d555555555555c9fbb3c781ef3deaab3def555555555555555678f1ef1e7bc1e3c3cf79ef7aaaaaaaacf5555555558f0f1e7bc7bd55555bd55555679bcf1e3de3cf0f3deaab0f6f5555555563c3deb7aaaab7aaab1e1edeb379e3c7879ef7aaab7aaaac78f5555bd56f55).1
private def s285 : State := .scan 457778601 851913600 31 4
private def z285 : Certificate := (decode 4096 0xf1ef1e78f0f3de79f75fdd9e01e3de0f79ef03d555555555d4feecf1ef07878f3c78f783de7bdeaaaaaaaaaaaac0f3c78f783de7bd555555555583c78f783def555555559e3d555555555555555555555555787eecf7bde3cf78781e7bcf1ef555555562bfbb3c7879e78f783de3c79e3c7bc1ef3de07bd5555555555555555555580feecf0f3c7bc1ef1e3cf1e3de0f79ef03d555555555555555555555677eecf0078f783de3c79e7aaaaaaaaaaacf1ef079edeaaaaaaaaaaaaaaaaaaaaaaacdf7678f1ef1e781e3c3cf79ef555555567aab07adeaaaaaaaaaaaac79ef3c78f7bcf1e3de0f79ef03c0f3de78f783deaaaaaaaaaaaaaaaaaaaaaac27f763cf7879ef3c079e3de0f78f1e7bd5555555555555555a5fbb3c7879e3de783d5555678f0f555bd5555555555555555678f1e1e7bc1ef56f55555bd5555559e6f3c78f0f3def5556f55555bd555).1
private def s286 : State := .scan 363065787 681530880 37 4
private def z286 : Certificate := (decode 4096 0x79ef78f3c7879ef3de7803c7bc1ef3de3d5555555594feecf1ef07878f3c78f7bd55555556079e3c7bdeaaaaaac1e3c7bdeaaaab3c7aaaaaaaaaaaaaaaaaaaaaaaaaf0fdd9e3c7879ef0f3c7bc1ef1e3cf1e3de0f79ef03deaaaaaaaaaaaaaaaaaaaaadefdd9e3c3cf1ef3c079e3de0f7aaaaaaaaaaaacf1e03cf1ef1eaaaaaaaab3c0f55555555555555558f3de0f1e1e78f7ab7aaaaaab7aaaaaaaaaaacf379e3c7879e3cf79ef3c079e3de0f7bd55555555555555b9fbb07879ef3de780f3c7bd5555555555556a7eecf1e1e78f7ab7aaaaaaaaaaac79e078f0f3de7bd55555559eaac3dbd5555555559e3c78f5bd555555).1
private def s287 : State := .scan 15785469 28397120 23 5
private def z287 : Certificate := (decode 4096 0x1e3c79ef3c7aaaab07dd83de78f55559e3deadeaaaaac79e7bd560fbb378f3de079e3de0f78f1e7bd555555555555737eecf1e3de3cf007bcf781ef55555556b3fbb3c7879e079e3de0f78f1e78f1ef07bdeaaaaaaaaaaaaaaaaaab5bf7679e03cf1ef07bc78f3c78f7bd55555555555555555f5fbb3c01e3de0f78f1ef555555555678f7bd555555555555555560f1e1e79ef3c079e3de0f78f1e79eaaaaaaaaaaaaaaab2bf7678f01e78f783de3c79ef5555555555555559e00f1ef1eaaaacf55555555555559e3c3cf1e3c1eaaadeab3d55555555555555555565faaab01e7bcf7aaaab079ecf55678f5bd55567edf55).1
private def s288 : State := .scan 299923911 567942400 47 4
private def z288 : Certificate := (decode 4096 0x3c78f0f3de1f15fdd9e3c3cf3c7bc1ef1e3cf1e3def555555555555580feecf0f3c7bc1ef1e3cf1e3def5555555555555559dfbb3c01e3de0f78f1e79eaaaaaaaaaab3c7bc1ef7aaaaaaaaaaaaaaaaaaaaaaac79e07bc1ef1e3cf1e3de0f79ef5555555555555555a0feecf1e1e78f79e03cf1ef07bc78f5555555555555559e3c079e3de0f7aaaaaaaaaab3c01e7aadeaaaaaaaaaaaaab078f0f3c7bcf01e78f78f5555555555678f01e79eaaaaaacf07aaaaaaaaaaacf1e1e79edeaaaaaaaaaaaaaac780f3c79e3de0f78f1e78f1ef07bcf7bd555555555555555555777eec1e03cf1ef07bc78f3c78f7bd555555555555555556d7eecf1e1e78f79e03cf3d5555555678f01ef555559eaaaaaaaaaaaab1e781e1e7bcf79e03cf1ef5555555555555a9fbb3c7879ef7aaaaaaaac1e7aadeaaaaac3cf078f0f3de7bcf01ef55555555555627eecf1e07bcf7aaacf555555583c783dbd555567aaaaab1e783dbd56f5555555).1
private def s289 : State := .scan 12896728173 24989465600 73 3
private def z289 : Certificate := (decode 4096 0x7bcf78f555556b3fbb3c781e3de0f78f1e78f1ef7aaaaaaaaaaaaabfbf76781e78f783de3c79e7aaaaaaaaaaaaad6fdd9e780f3c7bc1ef1e3cf3d55555555555555f5fbb3c01e3de0f78f1ef55555555560f783def5555561e0f7bd555607bd5561eaaaaaaaaaaaaaaaaaac1e3c1e03cf1ef07bc78f3cf555555555555557d7eecf3de780f3c7bc1ef1e3cf3d555555555555555657eecf1e03cf1ef07bc78f3deaaaaaaaaaaaaaab3c01e3de3d555583deab1eaaaaaaaaaaaaaacf1e078f79e03cf1ef5555555559e3c07bd555567aaaacf1e3c1eaaadeab3d55555555).1
private def s290 : State := .scan 299923911 567942400 31 4
private def z290 : Certificate := (decode 4096 0xf3c78f3deb89fddbc79e79e03cf1ef07bc78f7aaaaaaaaaaaaaaeafdd879ef3de780f3c7bc1ef3d55555555555555f9fbb3c781ef3de780f3c7bc1ef3d555555555555559e3de780f3c3d9f89fdd81fd1fddbcf55555555555559e3c078f7b09fdd83c7aacc7f767bda8feec0f7adef555555555559e003de0f7aaaad07f761e0f7aaab03deaab0f5555583def5561ef5bd55555555555555555555555d3eec79ef3cf3de7bcf01e78f783de3c79e7aaaaaaaaaaaaaaaaaaadcfdd8f1ef3de3cf1e1e79e7bdeabf9fdd9e1ef07bcf7aaaaaada7f767800f78f1e79eaaaaaab61fdd9e3de0f781e7bd5560f7ab7aaaaaaaaaaaaaaaaaaaaaaaab03f763cf78f3c781ef7ab05fdd9e1ef07bcf7aaaaaada7f767879e3c7bc1ef7aaaaaaaaadc7f767801ef07bc78f3cf555555555703fbb07bc1ef1e3cf3d55555555561e0f78f1e79eaaaaaaaac0f78f1e79eaaaaaaab03c78f3deaaaab781e7bd5561edeaaaaaaaaaaaaaaaaaaaaaaaabf7dd8f3cfd55555559f5555).1
private def s291 : State := .scan 189 320 15 6
private def z291 : Certificate := (decode 4096 0xf379e3de3d7cfbb1e78f1ef555bd5555559ef1e1e7bcf79e03cf55555555555589fbb1e3c7bc79e07bc78f3d555555d0feec0f3c7bc1ef1e3d555555555677eecf1e1e78f79e03cf1ef1eaaaaaaaaaacf1e03cf1ef1eaaaaaaaab3c01e3de1eaaaab7aaaaaaaaaaaaaaaaaaaaf9f765feaab67fab34ff47f81feaadbf8bfaaace7f0feb5fac7e3e5555).1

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
  fcheck_sound z5 s5 [s4] ⟨h4,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z8 s8 [s7] ⟨h7,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h9 : s9.Closed :=
  fcheck_sound z9 s9 [s6,s8] ⟨h6,⟨h8,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z15 s15 [s2,s3,s5,s9,s10,s11,s13,s14] ⟨h2,⟨h3,⟨h5,⟨h9,⟨h10,⟨h11,⟨h13,⟨h14,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z18 s18 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h19 : s19.Closed :=
  fcheck_sound z19 s19 [s16,s17,s18] ⟨h16,⟨h17,⟨h18,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z22 s22 [] True.intro (by decide +kernel)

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
  fcheck_sound z25 s25 [s22,s23,s24] ⟨h22,⟨h23,⟨h24,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z28 s28 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h29 : s29.Closed :=
  fcheck_sound z29 s29 [s27,s28] ⟨h27,⟨h28,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h30 : s30.Closed :=
  fcheck_sound z30 s30 [s20,s21,s25,s26,s29] ⟨h20,⟨h21,⟨h25,⟨h26,⟨h29,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z33 s33 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h34 : s34.Closed :=
  fcheck_sound z34 s34 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h35 : s35.Closed :=
  fcheck_sound z35 s35 [s33,s34] ⟨h33,⟨h34,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h36 : s36.Closed :=
  fcheck_sound z36 s36 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h37 : s37.Closed :=
  fcheck_sound z37 s37 [s35,s36] ⟨h35,⟨h36,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z40 s40 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h41 : s41.Closed :=
  fcheck_sound z41 s41 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h42 : s42.Closed :=
  fcheck_sound z42 s42 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h43 : s43.Closed :=
  fcheck_sound z43 s43 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h44 : s44.Closed :=
  fcheck_sound z44 s44 [] True.intro (by decide +kernel)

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
  fcheck_sound z47 s47 [s41,s42,s43,s44,s45,s46] ⟨h41,⟨h42,⟨h43,⟨h44,⟨h45,⟨h46,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z57 s57 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h58 : s58.Closed :=
  fcheck_sound z58 s58 [s57] ⟨h57,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h59 : s59.Closed :=
  fcheck_sound z59 s59 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h60 : s60.Closed :=
  fcheck_sound z60 s60 [s59] ⟨h59,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z63 s63 [s61,s62] ⟨h61,⟨h62,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h64 : s64.Closed :=
  fcheck_sound z64 s64 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h65 : s65.Closed :=
  fcheck_sound z65 s65 [s64] ⟨h64,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h66 : s66.Closed :=
  fcheck_sound z66 s66 [s50,s51,s53,s56,s58,s60,s63,s65] ⟨h50,⟨h51,⟨h53,⟨h56,⟨h58,⟨h60,⟨h63,⟨h65,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z69 s69 [s67,s68] ⟨h67,⟨h68,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z72 s72 [s71] ⟨h71,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z75 s75 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h76 : s76.Closed :=
  fcheck_sound z76 s76 [s75] ⟨h75,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h77 : s77.Closed :=
  fcheck_sound z77 s77 [s76] ⟨h76,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h78 : s78.Closed :=
  fcheck_sound z78 s78 [s77] ⟨h77,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h79 : s79.Closed :=
  fcheck_sound z79 s79 [s69,s70,s73,s74,s78] ⟨h69,⟨h70,⟨h73,⟨h74,⟨h78,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z84 s84 [s83] ⟨h83,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z87 s87 [s80,s81,s82,s84,s86] ⟨h80,⟨h81,⟨h82,⟨h84,⟨h86,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z93 s93 [s92] ⟨h92,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h94 : s94.Closed :=
  fcheck_sound z94 s94 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h95 : s95.Closed :=
  fcheck_sound z95 s95 [s94] ⟨h94,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h96 : s96.Closed :=
  fcheck_sound z96 s96 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h97 : s97.Closed :=
  fcheck_sound z97 s97 [s96] ⟨h96,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h98 : s98.Closed :=
  fcheck_sound z98 s98 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h99 : s99.Closed :=
  fcheck_sound z99 s99 [s98] ⟨h98,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h100 : s100.Closed :=
  fcheck_sound z100 s100 [s97,s99] ⟨h97,⟨h99,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h101 : s101.Closed :=
  fcheck_sound z101 s101 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h102 : s102.Closed :=
  fcheck_sound z102 s102 [s101] ⟨h101,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z107 s107 [s105,s106] ⟨h105,⟨h106,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h108 : s108.Closed :=
  fcheck_sound z108 s108 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h109 : s109.Closed :=
  fcheck_sound z109 s109 [s108] ⟨h108,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z112 s112 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h113 : s113.Closed :=
  fcheck_sound z113 s113 [s104,s107,s109,s110,s111,s112] ⟨h104,⟨h107,⟨h109,⟨h110,⟨h111,⟨h112,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h114 : s114.Closed :=
  fcheck_sound z114 s114 [s19,s30,s31,s32,s37,s39,s40,s47,s66,s79,s87,s91,s93,s95,s100,s102,s113] ⟨h19,⟨h30,⟨h31,⟨h32,⟨h37,⟨h39,⟨h40,⟨h47,⟨h66,⟨h79,⟨h87,⟨h91,⟨h93,⟨h95,⟨h100,⟨h102,⟨h113,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z117 s117 [s116] ⟨h116,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z120 s120 [s118,s119] ⟨h118,⟨h119,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z126 s126 [s124,s125] ⟨h124,⟨h125,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z129 s129 [s115,s117,s120,s121,s122,s126,s127,s128] ⟨h115,⟨h117,⟨h120,⟨h121,⟨h122,⟨h126,⟨h127,⟨h128,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h130 : s130.Closed :=
  fcheck_sound z130 s130 [] True.intro (by decide +kernel)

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
  fcheck_sound z133 s133 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h134 : s134.Closed :=
  fcheck_sound z134 s134 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h135 : s135.Closed :=
  fcheck_sound z135 s135 [s131,s132,s133,s134] ⟨h131,⟨h132,⟨h133,⟨h134,True.intro⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h136 : s136.Closed :=
  fcheck_sound z136 s136 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h137 : s137.Closed :=
  fcheck_sound z137 s137 [s136] ⟨h136,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z141 s141 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h142 : s142.Closed :=
  fcheck_sound z142 s142 [s139,s140,s141] ⟨h139,⟨h140,⟨h141,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z150 s150 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h151 : s151.Closed :=
  fcheck_sound z151 s151 [s130,s135,s137,s138,s142,s144,s145,s146,s147,s149,s150] ⟨h130,⟨h135,⟨h137,⟨h138,⟨h142,⟨h144,⟨h145,⟨h146,⟨h147,⟨h149,⟨h150,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z155 s155 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h156 : s156.Closed :=
  fcheck_sound z156 s156 [s155] ⟨h155,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h157 : s157.Closed :=
  fcheck_sound z157 s157 [s153,s154,s156] ⟨h153,⟨h154,⟨h156,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h158 : s158.Closed :=
  fcheck_sound z158 s158 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h159 : s159.Closed :=
  fcheck_sound z159 s159 [] True.intro (by decide +kernel)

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
  fcheck_sound z163 s163 [s161,s162] ⟨h161,⟨h162,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h164 : s164.Closed :=
  fcheck_sound z164 s164 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h165 : s165.Closed :=
  fcheck_sound z165 s165 [s163,s164] ⟨h163,⟨h164,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z168 s168 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h169 : s169.Closed :=
  fcheck_sound z169 s169 [s167,s168] ⟨h167,⟨h168,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h170 : s170.Closed :=
  fcheck_sound z170 s170 [] True.intro (by decide +kernel)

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
  fcheck_sound z173 s173 [s170,s171,s172] ⟨h170,⟨h171,⟨h172,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h174 : s174.Closed :=
  fcheck_sound z174 s174 [s169,s173] ⟨h169,⟨h173,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h175 : s175.Closed :=
  fcheck_sound z175 s175 [s152,s157,s158,s159,s160,s165,s174] ⟨h152,⟨h157,⟨h158,⟨h159,⟨h160,⟨h165,⟨h174,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z179 s179 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h180 : s180.Closed :=
  fcheck_sound z180 s180 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h181 : s181.Closed :=
  fcheck_sound z181 s181 [s179,s180] ⟨h179,⟨h180,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z188 s188 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h189 : s189.Closed :=
  fcheck_sound z189 s189 [s188] ⟨h188,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h190 : s190.Closed :=
  fcheck_sound z190 s190 [s189] ⟨h189,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h191 : s191.Closed :=
  fcheck_sound z191 s191 [s185,s187,s190] ⟨h185,⟨h187,⟨h190,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z196 s196 [s194,s195] ⟨h194,⟨h195,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h197 : s197.Closed :=
  fcheck_sound z197 s197 [] True.intro (by decide +kernel)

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
  fcheck_sound z200 s200 [s177,s178,s182,s191,s193,s196,s198,s199] ⟨h177,⟨h178,⟨h182,⟨h191,⟨h193,⟨h196,⟨h198,⟨h199,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z203 s203 [s201,s202] ⟨h201,⟨h202,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h204 : s204.Closed :=
  fcheck_sound z204 s204 [] True.intro (by decide +kernel)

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
  fcheck_sound z208 s208 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h209 : s209.Closed :=
  fcheck_sound z209 s209 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h210 : s210.Closed :=
  fcheck_sound z210 s210 [s208,s209] ⟨h208,⟨h209,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h211 : s211.Closed :=
  fcheck_sound z211 s211 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h212 : s212.Closed :=
  fcheck_sound z212 s212 [s211] ⟨h211,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h213 : s213.Closed :=
  fcheck_sound z213 s213 [s212] ⟨h212,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z216 s216 [s210,s213,s214,s215] ⟨h210,⟨h213,⟨h214,⟨h215,True.intro⟩⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z220 s220 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h221 : s221.Closed :=
  fcheck_sound z221 s221 [s216,s219,s220] ⟨h216,⟨h219,⟨h220,True.intro⟩⟩⟩ (by decide +kernel)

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
  fcheck_sound z229 s229 [s228] ⟨h228,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h230 : s230.Closed :=
  fcheck_sound z230 s230 [s226,s227,s229] ⟨h226,⟨h227,⟨h229,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h231 : s231.Closed :=
  fcheck_sound z231 s231 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h232 : s232.Closed :=
  fcheck_sound z232 s232 [s230,s231] ⟨h230,⟨h231,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z237 s237 [s236] ⟨h236,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h238 : s238.Closed :=
  fcheck_sound z238 s238 [s232,s234,s237] ⟨h232,⟨h234,⟨h237,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h239 : s239.Closed :=
  fcheck_sound z239 s239 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h240 : s240.Closed :=
  fcheck_sound z240 s240 [s239] ⟨h239,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h241 : s241.Closed :=
  fcheck_sound z241 s241 [s240] ⟨h240,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h242 : s242.Closed :=
  fcheck_sound z242 s242 [s238,s241] ⟨h238,⟨h241,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h243 : s243.Closed :=
  fcheck_sound z243 s243 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h244 : s244.Closed :=
  fcheck_sound z244 s244 [s243] ⟨h243,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h245 : s245.Closed :=
  fcheck_sound z245 s245 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h246 : s246.Closed :=
  fcheck_sound z246 s246 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h247 : s247.Closed :=
  fcheck_sound z247 s247 [s245,s246] ⟨h245,⟨h246,True.intro⟩⟩ (by decide +kernel)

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
  fcheck_sound z250 s250 [s249] ⟨h249,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h251 : s251.Closed :=
  fcheck_sound z251 s251 [s247,s248,s250] ⟨h247,⟨h248,⟨h250,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h252 : s252.Closed :=
  fcheck_sound z252 s252 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h253 : s253.Closed :=
  fcheck_sound z253 s253 [s252] ⟨h252,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h254 : s254.Closed :=
  fcheck_sound z254 s254 [s253] ⟨h253,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h255 : s255.Closed :=
  fcheck_sound z255 s255 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h256 : s256.Closed :=
  fcheck_sound z256 s256 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h257 : s257.Closed :=
  fcheck_sound z257 s257 [s255,s256] ⟨h255,⟨h256,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h258 : s258.Closed :=
  fcheck_sound z258 s258 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h259 : s259.Closed :=
  fcheck_sound z259 s259 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h260 : s260.Closed :=
  fcheck_sound z260 s260 [s257,s258,s259] ⟨h257,⟨h258,⟨h259,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h261 : s261.Closed :=
  fcheck_sound z261 s261 [s260] ⟨h260,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h262 : s262.Closed :=
  fcheck_sound z262 s262 [s203,s206,s207,s221,s224,s242,s244,s251,s254,s261] ⟨h203,⟨h206,⟨h207,⟨h221,⟨h224,⟨h242,⟨h244,⟨h251,⟨h254,⟨h261,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h263 : s263.Closed :=
  fcheck_sound z263 s263 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h264 : s264.Closed :=
  fcheck_sound z264 s264 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h265 : s265.Closed :=
  fcheck_sound z265 s265 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h266 : s266.Closed :=
  fcheck_sound z266 s266 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h267 : s267.Closed :=
  fcheck_sound z267 s267 [s266] ⟨h266,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z270 s270 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h271 : s271.Closed :=
  fcheck_sound z271 s271 [s270] ⟨h270,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h272 : s272.Closed :=
  fcheck_sound z272 s272 [s271] ⟨h271,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h273 : s273.Closed :=
  fcheck_sound z273 s273 [s263,s264,s265,s267,s269,s272] ⟨h263,⟨h264,⟨h265,⟨h267,⟨h269,⟨h272,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h274 : s274.Closed :=
  fcheck_sound z274 s274 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h275 : s275.Closed :=
  fcheck_sound z275 s275 [s273,s274] ⟨h273,⟨h274,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h276 : s276.Closed :=
  fcheck_sound z276 s276 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h277 : s277.Closed :=
  fcheck_sound z277 s277 [s276] ⟨h276,True.intro⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h278 : s278.Closed :=
  fcheck_sound z278 s278 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h279 : s279.Closed :=
  fcheck_sound z279 s279 [s278] ⟨h278,True.intro⟩ (by decide +kernel)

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
  fcheck_sound z282 s282 [s280,s281] ⟨h280,⟨h281,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h283 : s283.Closed :=
  fcheck_sound z283 s283 [s277,s279,s282] ⟨h277,⟨h279,⟨h282,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h284 : s284.Closed :=
  fcheck_sound z284 s284 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h285 : s285.Closed :=
  fcheck_sound z285 s285 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h286 : s286.Closed :=
  fcheck_sound z286 s286 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h287 : s287.Closed :=
  fcheck_sound z287 s287 [s284,s285,s286] ⟨h284,⟨h285,⟨h286,True.intro⟩⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h288 : s288.Closed :=
  fcheck_sound z288 s288 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h289 : s289.Closed :=
  fcheck_sound z289 s289 [] True.intro (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h290 : s290.Closed :=
  fcheck_sound z290 s290 [s288,s289] ⟨h288,⟨h289,True.intro⟩⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem h291 : s291.Closed :=
  fcheck_sound z291 s291 [s0,s15,s114,s129,s151,s175,s200,s262,s275,s283,s287,s290] ⟨h0,⟨h15,⟨h114,⟨h129,⟨h151,⟨h175,⟨h200,⟨h262,⟨h275,⟨h283,⟨h287,⟨h290,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem close0 : (State.scan 189 320 15 6).Closed := h291

end OddWeirdThreeNineFifteenCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdThreeNineFifteenCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdThreeNineFifteenCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdThreeNineFifteenCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdThreeNineFifteenCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdThreeNineFifteenCertificateCoordinates.divisorSum [x] *
          OddWeirdThreeNineFifteenCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdThreeNineFifteenCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdThreeNineFifteenCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdThreeNineFifteenCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdThreeNineFifteenCertificateArithmetic.State.scan 189 320 15 6).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  change OddWeirdThreeNineFifteenCertificateArithmetic.Search 189 320 15 6 at h
  have run := h
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeNineFifteenCertificateCoordinates.TailFits (15) (xs ++ [(q,e)]) := by
    generalize hp : ((15):ℕ) = p at fits ⊢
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
    (OddWeirdThreeNineFifteenCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdThreeNinePrimeAfterSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdThreeNinePrimeAfterSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  exact transport OddWeirdThreeNineFifteenCertificateArithmetic.close0
