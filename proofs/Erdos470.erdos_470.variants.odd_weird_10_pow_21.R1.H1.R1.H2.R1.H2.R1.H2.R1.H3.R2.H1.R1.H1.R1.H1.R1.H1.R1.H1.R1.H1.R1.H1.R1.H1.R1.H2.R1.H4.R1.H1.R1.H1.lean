import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

/-!
The kernel checks this finite certificate by evaluating the exact integer
bounds and divisor subset residues at each leaf.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from #15985
and the search criterion of the direct ancestors.
-/

namespace OddWeirdThreeTenSevenCertificateCoordinates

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


end OddWeirdThreeTenSevenCertificateCoordinates

namespace OddWeirdThreeTenSevenCertificateCoordinates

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

end OddWeirdThreeTenSevenCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdThreeTenSevenCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeTenSevenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeTenSevenCertificateCoordinates

namespace OddWeirdThreeTenSevenCertificateCoordinates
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

end OddWeirdThreeTenSevenCertificateCoordinates

namespace OddWeirdThreeTenSevenCertificateCoordinates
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

end OddWeirdThreeTenSevenCertificateCoordinates






namespace OddWeirdThreeTenSevenCertificateIntervals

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


end OddWeirdThreeTenSevenCertificateIntervals

namespace OddWeirdThreeTenSevenCertificateResidues

open OddWeirdThreeTenSevenCertificateIntervals Finset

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

end OddWeirdThreeTenSevenCertificateResidues


namespace OddWeirdThreeTenSevenCertificateTerminal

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

end OddWeirdThreeTenSevenCertificateTerminal

namespace OddWeirdThreeTenSevenCertificateArithmetic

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

end OddWeirdThreeTenSevenCertificateArithmetic

namespace OddWeirdThreeTenSevenCertificateFloors

open OddWeirdThreeTenSevenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeTenSevenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeTenSevenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeTenSevenCertificateFloors

namespace OddWeirdThreeTenSevenCertificateFloors

open OddWeirdThreeTenSevenCertificateCoordinates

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

end OddWeirdThreeTenSevenCertificateFloors

namespace OddWeirdThreeTenSevenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeTenSevenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeTenSevenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeTenSevenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeTenSevenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeTenSevenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeTenSevenCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeTenSevenCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeTenSevenCertificateFloors

namespace OddWeirdThreeTenSevenCertificateArithmetic

open OddWeirdThreeTenSevenCertificateCoordinates OddWeirdThreeTenSevenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeTenSevenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeTenSevenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeTenSevenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeTenSevenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeTenSevenCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeTenSevenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeTenSevenCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeTenSevenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeTenSevenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeTenSevenCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeTenSevenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeTenSevenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeTenSevenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeTenSevenCertificateResidues.closed n s || OddWeirdThreeTenSevenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeTenSevenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeTenSevenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeTenSevenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeTenSevenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeTenSevenCertificateArithmetic


namespace OddWeirdThreeTenSevenCertificateArithmetic

open OddWeirdThreeTenSevenCertificateCoordinates OddWeirdThreeTenSevenCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeTenSevenCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeTenSevenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeTenSevenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeTenSevenCertificateArithmetic

namespace OddWeirdThreeTenSevenCertificateArithmetic
open OddWeirdThreeTenSevenCertificateCoordinates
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0x555555,3), (0xaaaaaa,3), (0x630,2), (0xc60,2), (0x3186,2), (0xc61,2), (0xc618,2), (0x3060,2)],
  #[(0x1860,2), (0x1863,2), (0x3180,2), (0x18c3,2), (0x55555555555555555555555555555555,16), (0xc183,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x1bd5,2), (0xc18c,2), (0xc603,2), (0x18c,2), (0x8630,2), (0xc306,2), (0x6183,2), (0xf555,2), (0x618c,2)],
  #[(0xaaaaaaaaaa,5), (0x60c,2), (0xf55555,3), (0xc063,2), (0x183,2), (0x3063,2), (0xbd55,2), (0xc060,2), (0xc180,2), (0x6f55,2), (0x55555555555555,7), (0xaaaaaaaaaaaaaa,7), (0xc3186,3), (0xdea,2), (0xc030,2), (0x3183,2)],
  #[(0x618,2), (0x618c3,3), (0xc186,2), (0xd555,2), (0x30c61,3), (0xfbb0,2), (0xaaaaaaaaaaaa,6), (0x7aaa,2), (0x18630c,3), (0x318630,3), (0xd55555,3), (0x555555555555555555555555,12), (0x60c18,3), (0xfdd8,2), (0x183063,3), (0x7eec,2)],
  #[(0xdeaa,2), (0xc3,2), (0x180,2), (0xc0c,2), (0x603,2), (0xadea,2), (0x5555555556,5), (0x6f5555,3), (0xc181,2), (0xc618c,3), (0xbd5555,3), (0xf5555555,4), (0x5555555558,5), (0x60c60,3), (0xfeec,2), (0x18630,3)],
  #[(0x30c618,3), (0x30c18,3), (0x7aaaaa,3), (0x60c0,2), (0xc18318,3), (0xeaaa,2), (0xaaaaaaaaaaaaaaaaab,9), (0xc60c,2), (0x7aaaaaaa,4), (0x3060c603,4), (0xc18c0630,4), (0xc18063,3), (0xbd555555,4), (0x63018,3), (0x860c,2), (0xaaaaaaaaab,5)],
  #[(0xc300,2), (0x1860c603,4), (0x180c60,3), (0x1bd555,3), (0xdeaaaaaa,4), (0xaaab,2), (0x180c18,3), (0x318630c0,4), (0x3d55,2), (0x1806,2), (0xf760,2), (0xbd56,2), (0xc6180,3), (0x5bd5,2), (0x186300,3), (0x3d5555,3)],
  #[(0x3180c618,4), (0x7f76,2), (0x186,2), (0xdeab,2), (0xcf55,2), (0xc3060c60,4), (0x3030,2), (0xdeaaaa,3), (0x61830,3), (0xc18c06,3), (0xc18c063,4), (0x63018c3,4), (0x1860c0,3), (0x180618c3,4), (0x30c6183,4), (0xc18630,3)],
  #[(0x60,2), (0xc318,2), (0x6181,2), (0x18306183,4), (0x618c30,3), (0xc6183,3), (0x7aaaaaaaaaaaaaaa,8), (0x78f0,2), (0x8630c618,4), (0xc618c30,4), (0xc60c18,3), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0xc6183180,4), (0x7aaaaaaaaa,5), (0x3063018c,4), (0xeaaaaa,3)],
  #[(0x7aaaaaaaaaaa,6), (0x318,2), (0xc18c060,4), (0x318060,3), (0x3fbb,2), (0x300c3,3), (0x183063018c,5), (0x63060,3), (0xc1830c18,4), (0x30c6180,4), (0x318306,3), (0xeaaaaaaa,4), (0xcf1e,2), (0x180618c30630,6), (0x181,2), (0x618300,3)],
  #[(0xc030c6183,5), (0x30c0,2), (0x186300c030,5), (0x5860,2), (0xaaaaaaaaaaaaaaaaac,9), (0x30630618,4), (0xc60180,3), (0xc1831830,4), (0x60c3060c603,6), (0x6f555555,4), (0xaaac,2), (0x555555555555555556,9), (0xaaaaaaaaaaaaaaaab0,9), (0xc603060,4), (0xc318630c,4), (0x618c3063,4)],
  #[(0x3f76,2), (0xf556,2), (0xd5555555,4), (0x63018c31806,6), (0x180c1830630618,7), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0x318600,3), (0x6f5,2), (0x1bd55555,4), (0xc1863018,4), (0x80c0,2), (0xc180,3), (0x37aaaaaa,4), (0x60c186,3), (0xc6030,3), (0x183060,3)],
  #[(0xfdd9,2), (0x555555555555555558,9), (0x3180c618c030,6), (0x1860c603060c18,7), (0xf555555555555555,8), (0x19ea,2), (0x30603,3), (0x60c3,2), (0x30c,2), (0xc6183180c183,6), (0xcf5555,3), (0xab0c,2), (0x5618,2), (0x60c183183,5), (0xaaaaac,3), (0xc79e,2)],
  #[(0xc180630,4), (0xc0600c3186,5), (0xc19e,2), (0x318f,2), (0x18c31860,4), (0xf3de,2), (0xbf76,2), (0xe18c,2), (0x6f55555555,5), (0xf555555555,5), (0xaaaaab,3), (0x7aadea,3), (0x603180,3), (0xdeaaac,3), (0xc63,2), (0xc618c300,4)],
  #[(0xc618c0300c3,6), (0xdeaaaaaaaaaa,6), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab,17), (0xc18c1863,4), (0x306,2), (0xc0630c18,4), (0x1bd5555555,5), (0x19e,2), (0xde3c,2), (0x37aa,2), (0xef1e,2), (0xc60180618c30630,8), (0x7863,2), (0xfbb3,2), (0xb7aa,2), (0x7aab,2)],
  #[(0x31ea,2), (0x7aaaaaaaaaaaaa,7), (0x378f,2), (0x619e,2), (0x6180,2), (0x18630c18c,5), (0xc1830,3), (0x18600c,3), (0x30c6,2), (0x3de7,2), (0xf55555555555,6), (0xc618030,4), (0xbd55555555,5), (0xdeaaaaaaaa,5), (0xde0,2), (0xc306018c,4)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 21200751 41260800 97 4
private def z0 : Certificate := (decode 4096 (inflate 123 0x6264878ef31d0d7aff6ddf54e07d62ad06030c5c775860180f016cdc4001e552cdababc8dc9ea5d57bbaebb6ee83fe2ac9e48c1807d503f20ab834498d179de20015b005698d9e754d9e57101d36732d902b2b206f872c7a59754ad60186041ae0c08f530c17996dd20480aa031ed4b2c19e40ac878618106b87f5590f635624f18916a7b818d8bd6db2a)).1
private def s1 : State := .scan 21200751 41260800 73 4
private def z1 : Certificate := (decode 4096 (inflate 112 0x1878f0307877e4a015e0dd02e03c1be54d4a74958e8683300dffe3c07a0ab30fb7500c603a1a0cc037ff8f73a81182b2783780e67028ed77e455d18f6aac175459619f6f060634a7d53acf0a31dd46e86780f01e55e0a3dddff0c3c2a80d70af01e7aab46acd126f06d811ea6182f3fe3dccf980f9bac5d52b82c703f08)).1
private def s2 : State := .scan 1279855863 2508656640 135 3
private def z2 : Certificate := (decode 4096 (inflate 79 0x18221759ce82cd250345e55046c53aa3c2966b7c3accb64e23066019e13a4acc28180f847300737580f5d5a403002eb39d06e20880aa78031298221b24c6b47cdbd366041b840c1beb2a906b9835ca5581202a80c7b52edb08)).1
private def s3 : State := .scan 1279855863 2508656640 97 3
private def z3 : Certificate := (decode 4096 (inflate 132 0xb39e0c0de01cc701fd7d0fdba81dd4e249f15630e7b0a8f81a83101ec11c07f5dc1ae1a0da49e97042b92e6a00a844a2b0a8f8181f08e0c6a4b24a6e0788569f4929b81e221b5acf81450ae17776bb0118caf0f73344f4af4817b50c3852cd6f8e8437f11a67b4d9ce8369277ac50f394926cfebcd061be55048ed7727118330e7502fa0c2580c94d300018a3980f7b2e099dab02)).1
private def s4 : State := .scan 1115829 2063040 31 5
private def z4 : Certificate := (decode 4096 (inflate 146 0x1e1e3c3dd1e3d7030578067818eea37433c078075860652ac3faef2554ef357987a5bc262ce0b89e060fa902c4fad88ec28c2bc3dec8ae4f5d8dd01180c1bc3d4b2b18031323dd4967e4b1a6f9f240077e3b6263eb21cc301cce04869bac38ab79b2c5c11cff605ef2066b9d006030a36ab3219ce8cc00ba1bcb28c3cbbe48008730c0f095bf3a446367f1606b08e81a607a59ccccf0966b83e0ab18030f540660f537b2)).1
private def s5 : State := .scan 6642730809 13212057600 349 2
private def z5 : Certificate := (decode 4096 (inflate 122 0x611d01d0ebb32064b33c86bc42f8d4d93c620fa6634f8011ca200c3d01dac595c739ed4f3006a258a393100301875185492499787e28c6036acee29a301d8a393100301875185492499787d5ec7048a6ea5f069c00c07438786181219e4a2e9028a1825fd097687ff8093f8759283060abd91ddd92ac0c0180181ff00baa6d60ad87a12ac92b560514)).1
private def s6 : State := .scan 6642730809 13212057600 277 2
private def z6 : Certificate := (decode 4096 (inflate 111 0x44a0d0697c932f81a244231510c50c0d3c3071f903dc595c00ff5dc1aa7128341a5f24cbe0689108c5443143034f0c1c707c0316f73faee843091de2a006985f22506834be4997c0d122118a886286069e1be098b729fd760ca080e350a8ee64c182af64777a79f487270c834ba91ba9398e6704c59d0beee9437cab04)).1
private def s7 : State := .scan 7270390413 14450688000 313 2
private def z7 : Certificate := (decode 4096 (inflate 108 0x87c3019f6a421a89628e4c400c061d4615249265e1f8a3180dab02c5958934e18003cb8301d0ebb32064b33c86bc42f8d4d6019e2d1656598610f8e4c2c52f834e00603a1c3c30c09081a5b01daac29083bc50ebb32064b33c86ac558180031c6af8c3880603147e08300707a446d803795ab2159f6f2b24514)).1
private def s8 : State := .scan 7270390413 14450688000 197 2
private def z8 : Certificate := (decode 4096 (inflate 116 0xc0300f0157b95fe76004728803cf20e610760580c03085c3379e2791fdba80b34be612e89d36f927300c21ec301cc3ee0600c9a77143783e6bc990dd83123bc5400d30be44a0d0697c932f81a244231510c50c0d3cd4c13165622d38311d83443b95787e128776ad8020f3ea2536fe0c85552f0300c58e098b2e39e6a1801836453b)).1
private def s9 : State := .scan 8211879819 16308633600 271 2
private def z9 : Certificate := (decode 4096 (inflate 104 0xccc3e180cfb5210d44b147262006030ea30a92490f516f10a1fe76018030921855210778d0c8e357c61c403110cfb18003037e2cc21f7758181389246a1fbda1dd83123bc5400d30be4487b8bdd4e000308981a79536180e350a8e80e5b2bab51243f6a421a8818ef4eb8353cc0180d1e30a3cab14)).1
private def s10 : State := .scan 8211879819 16308633600 193 2
private def z10 : Certificate := (decode 4096 (inflate 124 0xe35364f1883e998d3e004728803cf20e610760580c030858c6b98b2ba81febba1c3c30c090cf251a78f80e350f635ca8606a200e4376c12180127dc40b16566ed38011dcc983055ec8eef4f3e90e4e1906975237527dec86ecc00c4b607b5f1069fe7600443b95787e128776ad8020f3ea2536fe0c85552f0300c06019f6feed62cd05fb7637189e0de6704)).1
private def s11 : State := .scan 8525709621 16927948800 243 2
private def z11 : Certificate := (decode 4096 (inflate 101 0x115a68c26380f2e0c0743aecc8192ccf21af190daab4873ddf4c701e5c180e875d99032599e434c066d59dc50ad69a0c420d8501c861f82404660f488dcb861ca82450b00c00d7a491a87ef687760c48ef03780c5960c001c6a1fbda1dd83123c6e92cc3087c72601896eb29083980ce7514)).1
private def s12 : State := .scan 8525709621 16927948800 193 2
private def z12 : Certificate := (decode 4096 (inflate 124 0x34c2f9128341a5f24cbe0689108c5443143034f0c1c7e45099f04c59756f358e4c400c061d4615249265e1f8a31803cb128e80f3dba8a8320c60fa0c38b03dac599cbf6ea0221dcabc3f0943bb56c01079f5129b7f0642aa97818060300cfb5936b165622e7a0301c861f82404660f488dcbb43ffc049e316697cc25d13a6860cfb58b2d19ef7d79f60102)).1
private def s13 : State := .scan 10094858631 20024524800 199 2
private def z13 : Certificate := (decode 4096 (inflate 119 0x5cb76c683c3e3930b14be0d380180e870f0c302433c945de2d165ea3ed542a871af99888772af0fc250eed5b0061b6ab707daa151f035062106c280e430fc12023307a446e5c3067cee285903cd792069874776c683c3e39308bc50ad910653d81078981a795361e1b592e98e03cb83b44ecb00c00d7a491a1851e04860006019472c0ce6714)).1
private def s14 : State := .scan 52304967 103219200 211 3
private def z14 : Certificate := (decode 4096 (inflate 93 0x10adfd5e24c09c492350fded0eec189187b6aab36cf4c7928a80f7d31c0797cdc1df4c701230658f5769a0c420d0d5eeac06008e806aaacf84835803e1c468550e358e09dc604e2480f8268c3199181be55ba8837a8b01ab616cd0f0c31f54307aca4ac031edadeb04)).1
private def s15 : State := .scan 52304967 103219200 139 3
private def z15 : Certificate := (decode 4096 (inflate 116 0x18f2b27a3fc08be8f77305de03ba8c5fb02305657f082b4fa483fe6504300ca7b020f13034f2a6c301c6a151dcc983055e8f4ee28620fbb9813e9874776c683c3e3930b14be0d381ec2209147f53a19ada446c319987c3019f6e94ae0b23a15438d7c8a832c73bd1863330f8650ea556a10c2510f863d68c18004a57b142c07cab04)).1
private def s16 : State := .scan 2836279017 5557708800 73 3
private def z16 : Certificate := (decode 4096 (inflate 97 0x1f81e442f2f06f01d02eaab0467a783037807838506d86780f01e07056f4f6a7673c181bd9178476f7800c6a4ac000f2a9673a9de23770e974b25b365ea7dba808cc1b843d9517d1eee996498c0780ac18137ba706a7128eece454c185520d73063db89dc8e818673a2b0f61104)).1
private def s17 : State := .scan 3727150713 7280179200 79 3
private def z17 : Certificate := (decode 4096 (inflate 97 0xf08730c02e1418f50157004ba1c315ed189735aa41a5c3d8468c180f84201ed8682b327b53b383215a6d7e19729f6ea1a0c60ad69b0947823e29d0a06566dcc0e2158074d9c8301f2ad1d6986d54f4820bae0054f359618af6545885860cf65f3aaf1ab0add066ec7ae20dab04)).1
private def s18 : State := .scan 4739504913 9234892800 73 3
private def z18 : Certificate := (decode 4096 (inflate 105 0x1077877efc1896c0dab719f42efa061bcd956b99ec2e3bb3b9710ac139ae5b2786bac940733d1da0cf2b82afb61e40f75323e08831b885769cd69086bd42efb3782b72e20383e5a254781476bbd32a960ceb795eb2b76cbd6a2dd77d243c3198b837a56ac850306733405d17b048feda1f172b478df2a)).1
private def s19 : State := .scan 5873341617 11421849600 67 3
private def z19 : Certificate := (decode 4096 (inflate 128 0x31e38fae004e741f159a7dba868363b261837c11894e85032b36e6f4d95724d9c7a8d3e9245fe6de95c1575b00c1e0c12300c98b66f776b800308eecee51e823a29d0f0c663856f827723b7b0c07a6cac9e48e1790560c737569253f4018f8abdcef78fc330119c1ecc0f09d201def9fc5182b4c603aaa0b23a20f4ad228267fbe188962a5302cfb1a3d29a618ed9c4)).1
private def s20 : State := .scan 6895819359 13599129600 79 2
private def z20 : Certificate := (decode 4096 (inflate 133 0x197305d83107c120e8630a20023311a154333300c50e1ec0885210741aeca23307a7c540721000624e60181bf178b628fddd9c8518e61d1ddb1a0f0f8e4c2c52f834e0060396c0f6ad01fb753dd53c00c78f171c6745c9851851aea9b559e33d181864c76ca0c3351e2e23ddccc31fa0f2e3ad69b5fe7904155e87b51ec6e830f1e31d930c4a608831e062e0c01bcd96154063da453b)).1
private def s21 : State := .scan 102922677 199987200 79 3
private def z21 : Certificate := (decode 4096 (inflate 135 0x79c01e95785dee66033c5c6de01e8b930a8ffc6ac499e832b21894c09714e6f1ed9e0033a3cf03d71f3c781891f7a6704404643031cdacc060193165181e78b8d9f2194d307ae361b6e75044f000c71a83d521a8d754ad781f6ee20015ae3da2059fabd49583d952603141aec541922a637d76374f3cd801971b781e7b9d163bd334c1ec6f268171e2003856e23a7b6ac08cdd53c03e0102)).1
private def s22 : State := .scan 102922677 199987200 71 3
private def z22 : Certificate := (decode 4096 (inflate 139 0xd8f5e853064c5837bbb5c0031ea222036aca8c5948365eeb0cf84ad590a06564312981182b3e630a3e765631c2a3a03a1d76640c966790d7885f1a9b278c41f4cc69f002394401cdf6be24e3fced871868369d1ddb1a0e3790459e3718531a3cdca7378f6cf0019d781e78b8f390b9c83268bd9d9a3291acbff5987860fa878f030466dd4082b01ec6f030f1e06063488ac0c87b1a4486ac5583e55)).1
private def s23 : State := .scan 113046219 219340800 73 3
private def z23 : Certificate := (decode 4096 (inflate 183 0x43e1fe3a15438d7ccc443b9571851e091447539e10a63006b87bca0c067cf1e1ee47ebdfb1a5b36ab0c67b9a9f0051aea90392e26ffca0066c75e079e2e367d3462bd827718d22330f0c0f747878f39b581ed828f2b48a086067c920d706048a045947bb9980c7ba0fd07971b1d190ad347c6f0382ab40f6a3046706061bcd956fb7b99baa78018f0f6c1f50f1ef205806181472ca0501dd6303cf7334f4ad563c0054647a8b1c10c73fb3c84c7332c18e6702334861941aec565b2b558dd3cf360065d63dcdaae62007b52d37b2)).1
private def s24 : State := .scan 1687257 3225600 73 4
private def z24 : Certificate := (decode 4096 (inflate 110 0xc0cf01d7731706f6900ef73351338f03db1d1e3c3c3c500c6b1eac6eee60302c307f9cad6dd637fe5003363af03d222c77a66987baf654597042a1d5191c846f05570bdbb8803ade40cc8318c1801af18dab4637fe694830619f556456065c0039c5ca16379b2ae93222ca05076cde2b1bc7be520cf4cdc7acd8f4a)).1
private def s25 : State := .scan 1687257 3225600 61 4
private def z25 : Certificate := (decode 4096 (inflate 104 0x1e061bc0f752d360bf2a9818e8f83536720c01cb66cac53bde3fb6c741ea9499beb2b72187b1bf480635ca6eb08bd7208594faaf0138f322a9d0f01e0f660780c15741f6ee20015ae3da2059fabee0b00ca3c11012818568c1759ccb603a477b771000bcef160c143aaf0cb0adc35038f55d619b1e)).1
private def s26 : State := .scan 1687257 3225600 47 4
private def z26 : Certificate := (decode 4096 (inflate 163 0xc5c6de858f0606f8d61ea80d70af01e0176baa41055f75bd96c78305780618b8eeb769652d654e1801ae54b30005d4abb7ced8b353fc09303171ce00e86ff74c3d3ea11864c5a57bba3807b2b967a06c84155a2f6ea0c31ecb63c2512931afd771a004ba1c37af8967b0bbee3558177bc76bb12a3e8e5aaa600de57055793dba9f3f405670a30f5e18038e5faa4af2bdaa25390600e5b5f6ccf617390603cab022bb4e6b54833023dcc07954b2ea9b415c93d3f2ac6f33)).1
private def s27 : State := .scan 1591083351 3121574400 127 3
private def z27 : Certificate := (decode 4096 (inflate 98 0x2b33c997c240ab56cf61660ceefeae31a5410b42f774cb25a6d7f9e56ac1801a9f79f8ab0012c858de40b001c418c1e84b0f1bacad80233a2e4d4aac699e8c2a906974b2163795ab06006a7de645023000309a92b000de5691413b91daee4c306fa6180180f84201ed22a60c2a9c4)).1
private def s28 : State := .scan 1823924817 3567513600 97 3
private def z28 : Certificate := (decode 4096 (inflate 104 0x31db369d19bc155eb77bc772bc3dc80f1b055b17dba808c863c1c3997c241055f27dba80ad69b5f24a6b0ec73b2c93ddd75db4bb18de9b2b0012c0676101175ecab57d4f246a0f54f04418cf59d9621710ad318034aa300e9b39b451831facfb1ae57a96c0d593cbbac19f0240318006f2b3d6db2a)).1
private def s29 : State := .scan 2289607749 4459392000 73 3
private def z29 : Certificate := (decode 4096 (inflate 83 0x31e6c143e223595e1ee668878b386e307e14b35be3a17e2c71436e523551e14b35be1d665b271183300cf09d2566140c07c2398039bac07aea8b2eb603c87f50075dcc5c18eaaab41b2f1c064a6990b0c4a4b07b3d4175d806f478df2a)).1
private def s30 : State := .scan 2289607749 4459392000 61 3
private def z30 : Certificate := (decode 4096 (inflate 138 0x35c07af01a5aaa708fdba80634f3733443c155ef7b57377d31b4705deeeba8c34daf92537034b8230a9c30037d79bde9d7040111c969d8cf5d5800c792d3b1b89af00a3e11142b05ddd1507e2401e3a1543c91ee081e6b15c2ed3a21e81d596b3d85c4ed3f5e6ef80d229d958e735e14b35be3924ea765619cd6a906974b35adeab03285aff3cd95600bf0625b03560021c31a54a6285c4faec7b1e)).1
private def s31 : State := .scan 158603845257 313346611200 139 2
private def z31 : Certificate := (decode 4096 (inflate 77 0x10ad06d3a38682b86e342874ba59adf1d0bf1178a1719eee8cecfebcddf1ea2ccab880e9b39d06d18f2bab49031e0e1cc86f36ab00233a2e4c2a533b3031a9fa00c4b65718cad870d60304460de158003f1b8301ee7504)).1
private def s32 : State := .scan 172807174683 340994841600 83 2
private def z32 : Certificate := (decode 4096 (inflate 92 0xf03261c60c4a6047b0fbbb7399878c64d04641fd77380046745c98547c0d410c186ab165619def1da8f0a59adf1e1a0ab70fb7501bdbd7af8b03d2182215ad36bc1f08e0c1b852c96aaa0b278ce898d179515a350ad3186954685c4407332b42e6fcb1e96e753b)).1
private def s33 : State := .scan 2367221571 4608038400 83 3
private def z33 : Certificate := (decode 4096 (inflate 95 0x632bc3dce64606f8a16c5eeed700247a8d143862bd9d9588735adea2dd4082c8c0175863d68c0390d1cb06784c16510b995ebd7c590415f171a8002b4608e030df2aaf00e0ff384aac011596d978b36564e3011983fce40b0adc8778ab00a35d52055ce000636a96e6702)).1
private def s34 : State := .scan 2600063037 5053977600 73 3
private def z34 : Certificate := (decode 4096 (inflate 141 0x3c3c6166eab2a3fcec0c006be494dc08329ec083f1356ab9a9833bbfabc498138924de2cd1b8d40019acb64e2306604a6765661cd6b7a8b73024504406f6f50bc32c5011dbdc5e8c03a6c33b28060a36aab0064a4df3b2b0300c00bace741b46f4ae0aad63bde3fb6c741ea90d5eeae0f0b99561590a96ac5df008254ee50bcd65ba700d5adddddf0c44aaf8d8e0064d29a654001799168dbcf5a630e2f02)).1
private def s35 : State := .scan 38806911 74323200 53 4
private def z35 : Certificate := (decode 4096 (inflate 91 0x1d7878a39650ebd39bec30f74183c798401f0f73997acecb06f774707f2b62703d4bf2a9818f8fe7be966c09386247a8d131bcdab41cd7be188962a5302cfb1a3c61754ad606085302c307f9c15e53d61c43c91e4f40efec00376fb5e63049fa9222b478b1d9)).1
private def s36 : State := .scan 38806911 74323200 41 4
private def z36 : Certificate := (decode 4096 (inflate 174 0x1e3ea0dddd6a7d6db1d7818e4819e2ef80530deee6786232783780d80f0c631d55560ccf5e728601e0c0dec8bc23b7b01d3587e63bafd760089456146193408ba6f773030b661bc81618cba450aed7776b816f58215c5ebb03035c6c3a92c4fad94031d1878378f6105878b8e7c015e0dd02e0f664982bd9da929c1837c6b0f5406b85780f01b0f871794c50d1941e180783037c6b0f54060181f005c1fd770631c92745610d3801a7630f604bea746b9a0c94d19b735e4dbe28561bbb98f5e0fcd9631e)).1
private def s37 : State := .power 73359 134400 23 2 4
private def z37 : Certificate := (decode 4096 (inflate 135 0xdac3c3798d9e78304a1bcc49e985c32630bb6aaab00a1ed61eee8c1eeaa63cad8e8cfa3c182bc030c5c7751ba19e01ef0c1594fd6db3c1e3cc207a0f0e78a7a02c3b8801e03c8652ce8bf5d860f6c33c0780f1bf0add3edd401ed86780f01d0c379b35ae30b1ba19e03c07cb640ac33da830c037ff8f01e9b4601ffe3dce906780f4890c03ee81d66d595410d53f83b1a3cbb77331f565)).1
private def s38 : State := .scan 4418632647 8773632000 271 2
private def z38 : Certificate := (decode 4096 (inflate 106 0x6018ccc3e180cfb5210d44b147262006030ea206f84db6acc1fb75011900612430aa420ef1a191c6af8c388062211d03cdb6ab0974c701e5c180e875d99032599e4354b6b270643e0d8501c861f82404660f484348a29f4a25f33110ee31ad13b3049e9083bc68581298257a4906884a698308e8f65504)).1
private def s39 : State := .scan 4418632647 8773632000 199 2
private def z39 : Certificate := (decode 4096 (inflate 128 0xa7cbb43ffc049e316697cc25d13a6df24e601843d8603987dc0d1a854640061a5453165c1bcd40d44b147262006030ea30a924932f0fc518c01e589474079edd45687179de2de27f5d8030603a1d76640c966790d7885f1a9b278c41f4cc69f002381edaf8858ff3b0623a0390c3f04808cc1e911b97687ff8093c62cd2f984ba272137cab16764fbb9870adfb7cab04)).1
private def s40 : State := .scan 4814331093 9547776000 211 2
private def z40 : Certificate := (decode 4096 (inflate 104 0x90c4981389246a1fbda1dd83123bc5400c060ce6f6ab607da8074dc08329ec083c4c0d3ca9b0c071a85476689e84ed5df71da74776c683c3e3930b14be0db8824519d4e92c92420c8930271248d43f7b2d9b6b031d1ddb1a0f0ffed58180300612430aa423e1104300c2f121030debe0c03af65504)).1
private def s41 : State := .scan 4814331093 9547776000 157 2
private def z41 : Certificate := (decode 4096 (inflate 132 0x85e0abd91dde9e7d21c9c320d2ea46ea4fbd90dd98018066469206a0c4258000c185d5368b45a2cb737da98c308ee64c182af64777a79f487270c834ba91ba93ef6437660060199186a36ab168b4596caf7b99d1f5dc2486154841de343238d5f187100c4433ec60043e1ec696aaa2d1658a3dee61435062106c280e430fc12023307a446e5da1ffe01bd2bdaaad10ff3b01e7502)).1
private def s42 : State := .scan 5210029539 10321920000 163 2
private def z42 : Certificate := (decode 4096 (inflate 120 0xa130e2106c280e430fc12023307a446e5da1ffe024f408b459943f6ea7878186047769d1ddb1a0f0f8e4c2c4319341228e6a749725a78c8030921855210778d0b1e57e27acf40111c969e3200c2486154841cc06f368b2b001c98547c0d418841b0a039bf8a0d128ac2a3e06a0c420d0d5ecaa09a38ccf223421bd7e340607c23e860912f65504)).1
private def s43 : State := .scan 65949741 129024000 97 3
private def z43 : Certificate := (decode 4096 (inflate 177 0x336f1ed9e008ec2a3e06a0c420d8501c861f82404660f488db0e75048a159f7ed63a3259adf1d0aa1c6be660306f95450f4bf5d81d781889da7ebcddf4c403558b2bccf6ac0f8387b99a27955e274f01c15a606778b3658002a112f0b030b63e60dd567a8b2c3081e0c0dd00c61e031eaa47f3b5d52b599e5de3c00a3dd14e601bcb08f77330c3ea1e3c0c119d1633c30556a1ed4f74187b2d93c32ae49b38f51a7c3d956e86faab4158c03d2db58c6075e546e1e1586586f03560c736ac0f0c0063d2b3d6db2a)).1
private def s44 : State := .scan 65949741 129024000 73 3
private def z44 : Certificate := (decode 4096 (inflate 143 0xc0e9e1e180610b9c86333500060b751c065ca0d070663ac52f004472116f1244fedd41b78bf5f2dda9bcf3600634cc69f002394401e79073083b02c0601842e7218ccd400182dd47019728341c198eb14bc01387acee298b730fddd9c1847262006030ea30a924932f0fc518c01e589474079edd4541906307d06018bd8623d14c59ccbeee60fa83f2b65701c1ecb63c182bc030c5c6c30f2aaacb37b9983f08)).1
private def s45 : State := .scan 3576177891 6947136000 67 3
private def z45 : Certificate := (decode 4096 (inflate 116 0x37e1e510ff1d0bf117821ad7ebbc4c920dc2966b631b89d958c735adea3450e18a1e41568d546e0c01bcae6506e54ecd13f78a3e0de0e1ee6d13b2b3ce6bdfc741ea9e0ac558033da9e6b2c3140bab5818974577058916afc800bace741b46f4ae0aad63bde3fb6c741ea90d5eeae0f0b99561598655f421c00bcc8b46defd46d8dfa)).1
private def s46 : State := .scan 4699450899 9100224000 67 3
private def z46 : Certificate := (decode 4096 (inflate 91 0xcf15b99a27a56ac01cf72bc3dc8f676d2a743c6018cc70a580c94ced214eb3d3735c5aff40c73a300c695042cb832d9388e4b4ec61ecaa0871ca41a835dcc5c18f01ab16def1fdb494034ae60dd7b043043e1941aec5419c42c97d7789f3aaf20abe831a3dd8)).1
private def s47 : State := .scan 5975897499 11543616000 61 3
private def z47 : Certificate := (decode 4096 (inflate 116 0xfb46401d82f81fdb2788e4b4ec6b7c10e8bf5d802b5a6d7c929ac3b1cecae939aca2c383bd8603d0982bda7a63b65eaa4ab831e96f0182f480d96c9c4725a763712086eca00ec532bd42efbb79d9781eee8e664615ae38f608699fd9c0ddb95d80198e83d521a8daad5936f7cff7e3a1896cdb5c1e9b49d81670c19ebf0d46e6d673a)).1
private def s48 : State := .power 2127411 4032000 59 2 3
private def z48 : Certificate := (decode 4096 (inflate 94 0x234188ce8b930a30a35d503d219def1dc1ece9f79c841589719844b1460ad31b3d9b82adfad07c4cc225578bca8add4c32b2897ad4444073a82179bebb01fdf1d0767c112b35adfed83268146d8dfa4353e1d5191fc556737be7e1cc303c256f095841e1a8daaddd6fda)).1
private def s49 : State := .scan 129772071 249984000 67 3
private def z49 : Certificate := (decode 4096 (inflate 133 0x3000c2b460bac306f0182ab8dedd4c33c02e7479e07ae3e78f0f6deab1aed4cf3cbbc78074f0f5c0f747878f50561701c12cd0c41bd3666031ee9e79b00f39b564e03dce6f635592ca0d762a0c7ac114b3596686c3b88115cceeeffc303ddaac330c0de0f1ed9e79700f1e2ef07ca8f53f784c6214b2b180cebc7ba7aca068b99a9660678023e31a5165029e7baa99f52563c5df08)).1
private def s50 : State := .scan 2127411 4032000 41 4
private def z50 : Certificate := (decode 4096 (inflate 142 0x1ae7478786f5e1e59f0111c969d8d6f8215d1735aa78387321bc820aaf53daa251dd9fd643179d958195985030072d84f2f3d8f58079bd1656a3dba937d7686e861e1ed82fd80198187d7d2b186f30c3e960603047f6d1cf84d97bb090cb34363812266b5b96aaeb0cc306703c7b679e5c19059b02232db28c066d63dec9063c00c9936d52b1e6aaab0043e3e31ae15833556019d55406618338aab9878ab02)).1
private def s51 : State := .power 73359 134400 29 1 4
private def z51 : Certificate := (decode 4096 (inflate 130 0xe8c0c74c1ae3b22adcedd47e140c015e1e6aab061dcc3d0160185d57494c09379c0607b624bf69e1ee83f40622060bb454011d03486a323a258981228145182bf7767078601830ea30a924932f0fc518c01e589474079edd4541906307d06018bd860194f604e001a1939be0914c5968ef3577cea8c439ab783037403187878305e5e0deab1edee663f425747d6c3cdd4ab)).1
private def s52 : State := .scan 6247032363 12283084800 69 2
private def z52 : Certificate := (decode 4096 (inflate 110 0x3d12a871af99888772af0fc250eed5b000606f168b3887edd41e1769d1ddb1a0f0f8e4c031c48a1f97ebb1e647c1106f415b571301bcf0f173a3c3cf03db3ed34fbce36ac919e80f07b37ac10ba0f77335cebc78018f0f741fa0f2e363af5d53658062472119b560466a241cc35c2b18c0ebc3c3cec8ac0f3ce7504)).1
private def s53 : State := .scan 93239289 180633600 73 3
private def z53 : Certificate := (decode 4096 (inflate 152 0xe93c0f6cf3c01bebcddf4c6d1142bb4fdac0cd65b2618a3c10be0f7733018f363af03cf171e707ae07bc6e5b0182aefad7285e6b2c3140e3e0aaf37b7536cf3cb8018f17781d7878eca0233b84c3c506de8f1bf823360476c532bd42f71043bcfd80cf00b9d1e781eb8f9e3c3db7aac6bb543aa323908cdab2a32cfdbc7b67800ce8f3dccd017318bbe54597000e717285cbc3d05d703e045940a0ff6c1fe16578f74f478ac0c18c9937b2)).1
private def s54 : State := .scan 93239289 180633600 53 3
private def z54 : Certificate := (decode 4096 (inflate 124 0xaf06061ebed80df5e6cde0ac9b8e5b271183300ceaaab3a67b0b8856b4daff3c0e0b32c9698c3fcfa0c2de5600af6285b0faec60675e1e2a7af925358717952ea9d6701e0f674fbcc7a76f0a743c3198e103379ac0c4baa949c82b222d59d9c27fe87ea00c0c1a52ba9debe2cd95c177be7e3383d9d3d83269da829d67a6e6a2f4ca98c64c589bc159b22)).1
private def s55 : State := .scan 3822810849 7410278400 73 3
private def z55 : Certificate := (decode 4096 (inflate 127 0x42b41b4e8e1a0ae1b8ecfebcddf4c66f165f27dba830046707b3a7b064d3b5053af5a8b730297043fcff0924b14c9eb460c5898f0958032525603fbaac00c5182b5a6d7f9e4105725c418008ed8a657aef4ea08ad9a980198e83d501947821f67f84920625b015830db6de95ab00d4218568c11c064a608b59af7c3037d57c26d28a85458f2056612a4ab985d2db08)).1
private def s56 : State := .scan 3822810849 7410278400 59 3
private def z56 : Certificate := (decode 4096 (inflate 114 0x1e3d71c7007b4e887a030556addef1f86602657af5c1e8f3b356520d97bace741179df723bb39153060c790415c0fd6df49e106dce65ebc103cd619adf1d0aa18d82bf6e20ca8f0a59adf1e1a0afcb8f932d9388e4983269d95d46fb58c6d814dcd65863268221a8983030de40ab00628cf036043d876f2c4ba80b784e91ef33)).1
private def s57 : State := .scan 4204864521 8141414400 67 3
private def z57 : Certificate := (decode 4096 (inflate 104 0x18f0c73cdce663d042cbbddcc0974b35be3a17e38b3682ab42ef78ec6b2f759ce831b055781def1fdb63a0f74a654e5e1eed03e01044f5caf5ebdfd5c62bd95410fd94830023b62995e8194782171bebbc4c90312d80ac182bd754ad57240043aa323908cdab2a2f17d7789f3aaf20abe831a3dd8)).1
private def s58 : State := .scan 106884063 206438400 71 3
private def z58 : Certificate := (decode 4096 (inflate 117 0x63d468b19e1ab2867b3089628c15a63006b9044ecd6b7fbbc8de57ae07c028c63a2671e07b63a3c78787ba0dbc7b99eac6eee6780e717285e6a2f2a2b85ddccc063dd3cf3601e5c6de079ee7502e3fde4a1e902ccf2ef1ebaa06ac0cb8259a1b0e196603fcaf1e01e3c3d6995001d619ae75e52cac7800439860f8449930187b1bcad4b)).1
private def s59 : State := .scan 106884063 206438400 59 3
private def z59 : Certificate := (decode 4096 (inflate 130 0xcf173c6f7f57e9c02046d5faec07ebdfd5c635c821ff290601d8a657a85da7cd04386531324b14c9eb468383252568f6acde06a6ce74166de55853c0463c5ce8f0f3c0f6cf3c01bebcdc34159971061ed83ea1e3c5c6de079e5de009731a2f3b60539e141aee6224c6b1eac6eee66035cebc78078f0f741fa0f2ef821a67f38b942f351795158dff9400cdac7b6aca8b31e)).1
private def s60 : State := .scan 5023550961 9706905600 67 3
private def z60 : Certificate := (decode 4096 (inflate 128 0x31ed8d7af5efeafd395410d3940018f51a2c67860aad43daab460bace4180396c274807b548c197285e6b8b2b5975a5941aec5418f58218ed80c8b95b0cac1854647a88880e75042f37d7606a0d7731126347a08576bbbab7fbbc8de577f6058720ab9c03e014c8543aa323908de0aae17b750600efc74f55f98803e70387591574231db06f0361ee1060030dadebd8)).1
private def s61 : State := .scan 6388028361 12313190400 59 3
private def z61 : Certificate := (decode 4096 (inflate 132 0x1b7a5830d06d24f1e9d95ce7edcc70a59adf0e918f6a0c48f51a26345e76c0a743ea15191c846f055a75ba81e6f4155ae067d06bb98b831e03562ddaa1941aec5419c42ba5ddcc0efc76c5327ac10c33f0c42a1dc8ecf1e212ded44721608fc32835d6f4ad77b0064b34310635be045753bbab70d43c2665e95bc25560018542c129a303323292c0c2e7525601802bd2dcccc7b2)).1
private def s62 : State := .power 2274129 4300800 59 1 3
private def z62 : Certificate := (decode 4096 (inflate 158 0x3cf00c47e1941aeb051f043f4fc0d31fb8c28f022d27d779ec47224502418021ddd0c4a7f9f4a9eb83d2058062230d43d7c0c0f33c2558006060752675530dad222b3c0c063fdd68c0de82b0b808c3cbbff28079b1d781e79b5654d99a98d86cf3cbbc78074f0f5df2a64fb58111c2ec8b2814f7563dc73d2b3fab018542c11d0c48a045e4faee4934460c00d1ea341e5b645986066c743a7baa780f48158f098d49980c7ad71063c00c9936d52b1e71eab)).1
private def s63 : State := .scan 2274129 4300800 67 4
private def z63 : Certificate := (decode 4096 (inflate 61 0x300643e3f0c0f48157249a570b1431bf3a3c594054d8752566c7c806dc19d1e0f1ebbe10614783ede8f8021d60cfb6a19ed1e2b000de561ec98c0f593261ea8f1ebaae768)).1
private def s64 : State := .scan 2274129 4300800 47 4
private def z64 : Certificate := (decode 4096 (inflate 104 0x61e1ee8f1e4769b810653d86d58215d77351868369d1914ecb42f777ff2f759ce831b5620cf4c76cbd4846f205856e6eb091410b6c97ec00c1cf780dd628f7bc76350ad36be494d61c5e765867bbb5d808ce0f67228267f1460ad37a56b00c4bae856018f4acf59d9bbda078f20c5ed54c1f9e322)).1
private def s65 : State := .scan 2274129 4300800 41 4
private def z65 : Certificate := (decode 4096 (inflate 112 0x1845770bc78439860170a0cf10b0c4bfbdb2401fd76069f5ca85af926de545645cd5819d839be0860006bfcf205800ec23d8415a7de784b0cf516560bdba8f03c78acf06f750783037c6a0d2503798cebf5d81a7d24b4d3ef386583033bc59b2c00150897858185b195a7d375bf89e6f73317f546747879e0fd80158ced5)).1
private def s66 : State := .power 73359 134400 31 1 4
private def z66 : Certificate := (decode 4096 (inflate 89 0x1e1e442f2f530d70ac6f9258ccc0f2ca3cf0336043e3e31ae158335560bae6eb060bb5d4b7902b0f2ef1e1e1ee8f1eb821f0b9ce83692796c59b571ea00ebb98b83006f01ab41b2f7518d2a8c0383c5e95c1a9d9e9a31ae5780737f0ac21d4082b31f4ab)).1
private def s67 : State := .scan 3007719 5644800 47 4
private def z67 : Certificate := (decode 4096 (inflate 79 0x31d30f741d0e1f1f18af699060c6a53d650600cf5ee67c20ac6063a320f488db1bb2919ab023806f3201bcac91182ed40583da3c6143dae446685cbe0de6c121a3c875bf380db72cbaa8aacc53d4b28c7adac7aeb1bea8f73a)).1
private def s68 : State := .scan 123316479 231571200 47 4
private def z68 : Certificate := (decode 4096 (inflate 78 0x3e0ab0f18f1463fdde645022b99ddccf83447f7caa627d77249a23060f5a341cf78d5819d035e960debf2401cb602b399fd0de56f787a12ab01b5530f1418f5c11c0352f466193185db5555e7ad7ef96aaa320f2b3d6db47)).1
private def s69 : State := .scan 73359 134400 37 5
private def z69 : Certificate := (decode 4096 (inflate 78 0xc11c06bbe0056378f01e5631b19ed222b182392db2c866eac63ba9bc7d2c48daa5630bb18e8037f6d6fce6183ccdf955cdd60638cc1eeec3019e9591e2c035de5593158c1918f219ef651e965187a5bc062adb6b3d4b34a)).1
private def s70 : State := .scan 1393821 2560320 31 5
private def z70 : Certificate := (decode 4096 (inflate 85 0x1e1e442303c3db54f13f183d4c6deaf8dd017978bab96f6ac2cc01193d2c19e6784b301aeb1ba0c78606781a631096c81590f8bd71017493165c07ab9e418e83fb0325ab17795798f59316018f67a96e745637c926eb30031e8aac61b652b08)).1
private def s71 : State := .scan 820960569 1556889600 47 4
private def z71 : Certificate := (decode 4096 (inflate 99 0x6225e818187ae3193408c287af07db6f78f8c57b4c83035dcaf6ea1b78b0ba4090603b93d9eeee93c796b35ad8325256a5e8e261830e3d853da9c323d5c4056e5aaba95dd58601841ea16458ec00734ae20c00de561eeb0b001cd2b88303adf9c3da3fd0192d552cdaa6793181ebfc)).1
private def s72 : State := .scan 26482599 48652800 29 5
private def z72 : Certificate := (decode 4096 (inflate 128 0xc55cc6c3c3c55b7338132dddcf7845401e887fe1ea5a2faec186fa30601e5c6faefa1405bc25610786c9a8e59c7c9e19e95c75a0f0d936a4c10f8bd28cf01b0455b7332b3d4b11ea33c5cebc781818c0678b85060f86ff0b41f5d830783030f5c629eafc901f0d46e6d6174a33ceaab170470180301cb5560f94f30f6d594958067a5bc2558608786ee7db552c0c7b2)).1
private def s73 : State := .power 3861 6720 19 1 5
private def z73 : Certificate := (decode 4096 (inflate 217 0x173af51e1e5bd94787ba031d18f36aae5f6b173af21ec030b864c5e4faefecf0bbabd1edd403050e9ee70ce7458060f0606173c2559b7f9c0560c01baaed0836b48a8c277d2ac787be7bc22a0fff728ac03dbbc66a6780b0c07db902ac62f17f2a9607f479e1e6c740a05c0c037c1b060f060f00cf00c4c8183c1ba1802874307a0ffe07878072131c9d82bc0c3c18c07a540b165778d39ee9e79b0030c037ff8f01e89c2b7f159265e1f8a31803cb128e80f3dba8a8320c608ecce77142b181febb1bd2e085c67bbb38bf82b227af063a3c30de6ddc419126f06d80f01e43245022bb4fdae79117c7cec6f07e74657cbe1f565)).1
private def s74 : State := .scan 101857041 196116480 59 3
private def z74 : Certificate := (decode 4096 (inflate 124 0xaf2215ad36be494dc0f1208c4a73c50030ad182eb391ec2208ed9ad6ff7791bcaf5c1e95aafe40300476c5328337aac6b7b999e0674f754f00f1e1ed82ef1eca8dd3f9a23061308937a56b3d818259a10c19e40ab180cdbc7b6780e74569607a02b3c6d210388a8b1e56f49ed4e1837b2d619ae093c7e181e81ab1811196d9460336b1ee7461758c5df02)).1
private def s75 : State := .scan 101857041 196116480 41 3
private def z75 : Certificate := (decode 4096 (inflate 107 0x61e72883c4eb0b827bde3fb68569b5f24a6e04194f61cce28aca70c0c286bd7af7f57e9cab56139a8620f54f05847b3b2b5caf5ebf3410c1759280e67a3b419e2cc8e02f1e0636f6b7c742a879297042bb6fdaded468b930a30af655042ea3ddd1c000331d07aa436950431cfecf4dde471ef0982b30fb00)).1
private def s76 : State := .scan 2752893 5160960 37 4
private def z76 : Certificate := (decode 4096 (inflate 84 0x89d34636ba59653e58378057a5a5f3b186d9479e0670e88fed834a811aa7f21960c182eaafc1b6fd84f492688dcdac2e85607db604667831d30f7418f0190f30d70b12dee8c0f7dbed495bc03019e9587b99a18f75259819e01bb9fbc6f5c)).1
private def s77 : State := .scan 1836179631 3567513600 67 3
private def z77 : Certificate := (decode 4096 (inflate 128 0x37c87878834bf7d31c079707c891451fd4eb3d47852cd6f8f0d055b87dbb5ecbdd673a00c4b641056c5c407e4cb64c3129d5dcaf50b0c07a0b27ad318034a8121a0dca9d9a27ef30c3ce51a6d7c929b810653d810789d622cb82fb77100031c6a0f54f0060df3b2b80e6b5bd444406d582182ed1dbde41595118d710115b195a970447f421c00bcc8b46defd46d8dfa)).1
private def s78 : State := .scan 59231601 111484800 37 4
private def z78 : Certificate := (decode 4096 (inflate 124 0xea9e3d81e552c3606171b0ec666c743f7b43bb062461e81c155e93e07a8f030aee63852c7acece194c4c92c5327ad1a0e0c949583d01d2067d47818032e50bcd4f8f50556abdbb88004626fcb3d41567e819cce98308a83c1ae399963fdca4301bdf58558dd01797baa9863dae19802874347900cf94c98ac601e0de4c581eca4cc3033a30f2ef2adb6535c)).1
private def s79 : State := .scan 2342711943 4518850560 47 3
private def z79 : Certificate := (decode 4096 (inflate 136 0x19e7d587caf0f739987c32878d8b2b92ef78fed8c71a83d53c110633d6765741cd6b7a8b75020b27305d618379b2c019598bc090115b195b8b03d66c03c31ebd499af733018783193159e1c7e1ee7330f86033ed48437c7c435e07a8f030fbe3a0f158bc10ba5f5de264937ba4117819f51e21d5191c8466d5951967e188543aa2c0a3d1a58008e764c70bb449a8c7b94302191e9315ad102)).1
private def s80 : State := .scan 63316539 118917120 41 4
private def z80 : Certificate := (decode 4096 (inflate 142 0x230783781a44669a980c6c33c0ce746300af0335558302e86781ab5c0c61e7ca00595f3b181d306b9e12cc061e0df375637818f14659ec218f84ad5ecf6ea3fa0c68f7613c3170a0c00dea2c068b09564f802bcb1a187bd84c50cf06fb7a300c0d75a8ed5dd18baeb0c0e9835cf0966030f4ac6f031e28f1e062706fa30f067332b1e39eaab22c00c1e6183cad1e2c300dfdb552cc063d2df4862ef2adaf6322)).1
private def s81 : State := .scan 63316539 118917120 35 4
private def z81 : Certificate := (decode 4096 (inflate 98 0x3c788e4b602b36f94dee630f07ba91ae6efa6380f2e0c072d81c5964df6ed7b2bc3dce661f0ca1e37c4259e83007a2e4c2a3e06a0c42df1435e500119d1726151f0350431478a2d29d108c5373bc595d80c111833028f46004c40d4b306de53142b09ddcc33d98dee661f954ced5)).1
private def s82 : State := .scan 75571353 141214080 41 4
private def z82 : Certificate := (decode 4096 (inflate 112 0x18063e50b67d30607c17b750eb0634b602c03798a7f2fb796217caae1bc7803c3b1aa4ac61b1d54cc3037b0f506181e40ad47b753cf173f680c7bba6a4b10f6045d2335634dd5806f4d919830ff0dd5c8f6ec98ac601e9927e06f4d019860679e1e777b9cdd5800fc5bd00c67adb4b1b794c99303d5e98c0cf67a96dad22)).1
private def s83 : State := .power 3861 6720 23 2 5
private def z83 : Certificate := (decode 4096 (inflate 96 0x3d2c5c6063ddd624f531cfe1f139bd9157ad7b48a4d0233a321f64564465aab9bab0f6cffca3c3cf03fc0906ee65bd4b1d21855216c3b7c7deb4c31c1a968f6b00e2e676b03243911bd9418f68f19e02b031ddd6e808c478ac600cbb5d4ac63a6e66561e998f07bf4b1e12ab)).1
private def s84 : State := .scan 3471039 6451200 37 4
private def z84 : Certificate := (decode 4096 (inflate 107 0x432f5db84acc18f171b7a179acb64e230661cce7690a73dd071300476c532c32b15eddaf00e717296c0d590c1bc15747d6caf1e0636f616688c18641b1c071c90075267c20ac606f031ee8383060df4c3183e8e5637c862e595e6c4f3fc30af2426367c213006f4acc3cf033d17b4374303cb28f2a9651f00)).1
private def s85 : State := .scan 3861 6720 29 6
private def z85 : Certificate := (decode 4096 (inflate 85 0x78bfd521aedaad91567a56bafe4ab0f06d9e006f6c4c777599e5c73333ea8c0c15e999eb2941b58f6d54f41a24dea2f3ac0de56b7cec636f035db8f60bac6733378f032eb19cccc63c3cc98cc787aca4b2ef1ebb1567837998ab2631b3cb255)).1
private def s86 : State := .scan 3861 6720 17 6
private def z86 : Certificate := (decode 4096 (inflate 129 0x61bacd82bdaaaccf0cf3cb8d8e8c1e59cf0606f6440e868f1a97ebb00b826eab52cf4c179ff1ee67cc07954b01e914ecac677773d7f035707cec78f43dd0d060c1bc0d2241d0f6390572f5b28f4fccd30fe5f879e0fd2c4364c660db3c0eac63a3031e887c7c6f5f21bdccebcdbd1cb0336307a8145ed0dd3c0c3c4c9eb29932607abd33488b06f00dacc2eceeddd631e)).1
private def s87 : State := .scan 29563677 56217600 41 4
private def z87 : Certificate := (decode 4096 (inflate 89 0x678551e0c33d84ed43755da2049b93b180cf177954d13f183dd54c7fe262141b63ea860f531d91660300af5d4b063ab2a4cd7033c3031460c26112c519e0acae03818167887858711c6ac0ce8300439860784adf9d1e2cb8c0c78184364d47b698dab02)).1
private def s88 : State := .scan 50193 87840 17 6
private def z88 : Certificate := (decode 4096 (inflate 86 0xf6cf033deca33679e3aa7892805781833f3aed742b641562f3b18fd0fa55878195903fbae75866b824a015e96e7498db967f8614786066de3c63a20c3d703e551fbe4306f65c32cdbd3e00a3eda6fa3031ee9e55501563177c864b332caf6db47)).1
private def s89 : State := .scan 359532459 685440000 61 4
private def z89 : Certificate := (decode 4096 (inflate 94 0x2bc3c18182fd0fb77100060c98c28fd5860f15392806945f6faef13e7558f6548094545806fa637d778907d1e059f877297b4c06468311e2bb0e6b28b047431d96acd7bef691533a10ee445e986386a05d5208e0051aea5bc0ec15bfdb3e8d130ce6d583399a0dad22)).1
private def s90 : State := .scan 384327801 731136000 59 4
private def z90 : Certificate := (decode 4096 (inflate 146 0x1806783da0f308931a96679fd9c0d2de59eb58c085b06945b07bba3803fbc940326811967f67031e95922a379235b68e7c240b08730c07338121ab11900302c3178116cbebb01fde4a0193408bc5f5d81a35b68e3d68d2c00473b2630619e40c088feef3228116d3ebb0346b6d6455cc40fdadc16018039c07a1340558180f4584ac1800698fdc6733a303007119bac0c36b9116019919496e6663999800c0fa3af4b73a)).1
private def s91 : State := .scan 384327801 731136000 37 4
private def z91 : Certificate := (decode 4096 (inflate 101 0x1d5c398c03d78600e39fa2ca7d77f678439860170a7a6caf47b7500c143e201f9055f421c0060c98c28f2ac0b101e80c156e9e1e06181e818187af0c01c70067a56a1dee6fd5a1ddcc307c1bd96c8558cb80f77471efa49087c133d31db01917e60dd7b2a2c54ece3dae15a2717951818f3a)).1
private def s92 : State := .scan 12397671 22848000 23 5
private def z92 : Certificate := (decode 4096 (inflate 152 0xea831ef0165b751e78eae1cc03c18d559d3dc207aa4ac57b750f8807d615ecf6ed780738b795a2763a603079673cbaa06ec9e8183dd4ec9ca7f0fea56187178121a480fc4bd68d07c4d4b97d84056f0b3a2c18ea5cbe2163a60d71c703dd4c32dcfad8ea9e06067cdadd1eab0f1ed9f2101de2a0c303c8156a3b543e3fbce5c890d2401d4ae86176d55574237959eb6dd496e4f2e1850160f68f1850f6b8f1806eaba92c0c00fb69bedb02)).1
private def s93 : State := .scan 652509 1142400 23 6
private def z93 : Certificate := (decode 4096 (inflate 111 0x5e47d6c0f652603c5cf6f26301ee2f474786066dec398e3478a9c2e65586c5c7a803aed92380193186abac8cd10197285e6a45022e97d7789924df954ca9c306f65c32cdbc7892c91b6d594af698336f6fcf573a92ae6eac0c749e6c741d8a1f1f8607a40c3b7c7c3cb7902b1ef262db59e2e75e3c0c7332ddd25326)).1
private def s94 : State := .scan 85833 147360 19 6
private def z94 : Certificate := (decode 4096 (inflate 95 0xf5d8c30f0dd78f03055c606170af0629e84b527a30941bf9831b5f10bc3e761e5df06bb302e9292b764b2830c7567d3007969bebbe831a3d1d8bf61015b96f2e2f5caf03edb2a2b0f1e3262b1bc3c0c87d5c62ebac2ac6e8063eaaefdd18b8c0c7bb9f6d59187aaf4cd1e)).1
private def s95 : State := .scan 2985147 5308800 29 5
private def z95 : Certificate := (decode 4096 (inflate 88 0x1fa1ee86834c8190f8fc301e558115c8eee9964162808c440c326d4962ec675551613cf8f1bc3c0cac81a63e678cd5811c98e37a52066b831d7cb22ae87e9a2f68610b97cdd60cfa3958c06176ba95964561e066d54dccd787819dccf2e67adb4acf5)).1
private def s96 : State := .power 297 480 19 1 6
private def z96 : Certificate := (decode 4096 (inflate 60 0xf03cacf67a9857a9b6aa79ec3e561ed8e83834be870fd49821f472cbaa06ac6f00e1582b58f736ac604bede987bc25561e55fc81ae74db54cd1e9323cf6d67bade8aab)).1
private def s97 : State := .scan 297 480 13 7
private def z97 : Certificate := (decode 4096 (inflate 82 0xe9e59b78f2ef98d49656a6f4b0194b40a0c7a58604a53d01581819e5691165c6c0864b5554558062e947406143d01a2add58015e98ed16b91279e7cfeeafd5a3f552c1fcb57d30c32e755379663f333e5c2ed72a54c0de2ca54ca55)).1
private def s98 : State := .scan 12274119 22865360 41 5
private def z98 : Certificate := (decode 4096 (inflate 112 0x3af1e1536183e0decc2cce99061fbdddcc3888f6055e01c5cdf46060c3a10ea92b2183781b0ed058063d6db0237c93900f386520d2c07c00b45f5dc351aea81c9d813961cea3e31ae158338f564420f0d46d56efee61b6f6458184c00734460c31ab9d841e1b26d49821ef69152b8e036b3d4b733307d1ecf594c98b73a)).1
private def s99 : State := .scan 12274119 22865360 31 5
private def z99 : Certificate := (decode 4096 (inflate 190 0x2e36f1e060f08759156637b99d19f2837b25b035603dbabc7818c0c1b63d78790c1bcadaaf7a9cc8307a57abdba81464303d015c75a0f0d931851aea9055c603c0c7b019d84030f03a9a9c323c8619ec8b00143a1a44830043a8145b2d08c7db552de6cab0f61cdf3063d7a14c69bb8a7a63061be545767aefd8c15e44407ae1ec20ed3f87c4c33555831a4546060183d130c18736bdd803224c143e22d102cfc3a814581ac3f00f0307a2619707e900c3d707abe068d0c53d650619e40ab98300199130d5579d60c5dd5969f4ddd60f593518fa55)).1
private def s100 : State := .scan 64106619291 126985420800 157 2
private def z100 : Certificate := (decode 4096 (inflate 98 0x2a1c6be66221dc6f4af48639ed0aa1c6be6622060f4c59d83f6ea1b25c98547c0d418841b0a0390c3cc34a81451f54e1844725a78c803092185521073019cce05143d2fd7600bf6d3a3bb6341c639b8b2b001c98547c0d418841a1abd8a6be492106449839b580618faa183d4df14)).1
private def s101 : State := .scan 69375656493 137281536000 127 2
private def z101 : Certificate := (decode 4096 (inflate 94 0x610f8e4c2c5d380410e29f774700600c2486154841de3432300a36abe2383fcec0301cf3739987c3019f6a421a89908b2d5bedd41fd79bbe98e03cb83e44b6571676dc67d24b4fd79bbe98805d516560c00df5e6efa623d9541101f5e6efab1056061768c7d66319f14)).1
private def s102 : State := .scan 878172867 1716019200 97 3
private def z102 : Certificate := (decode 4096 (inflate 103 0x4c62003b4fd79bbe98e02472d84c59605f6ed7b1d9388e4b4f19004a628d4a75e2a9e0e1ccb89043b65001759ce82cc37906927923f58671f56835c00737580f5d520ab6264800c5182b4c603aaa0b27305d6191ea601a7d5255f9d578d584a0c1c7b79803067b28057a5b9d1601801b5bd4b1c4)).1
private def s103 : State := .scan 878172867 1716019200 67 3
private def z103 : Certificate := (decode 4096 (inflate 148 0x60b85067806b8d86e32fbbaeb2506492350fded0c603781d5930ff3b0629ec083c4c0d3ca9b0ed13b2d11e6b218930271248d43f7a0c914ecacc1a70034f1900612430aa420e61e98b37ee3138541ea7810653d81078981a45abc88329ec083c4c0d228221a8550e30625304dd5f20f4bd1806d72282450d73f78c6d8078304a23218a59692f35887970603a1d77fb56123fcec5f9b2bc5edd418f1ef1b600fe04b9f6b1d0fb2)).1
private def s104 : State := .scan 63936650349 126341913600 121 2
private def z104 : Certificate := (decode 4096 (inflate 94 0x2333cdce661f0c067da9086a2063bcd582450dabf5dc1b41b4e8eed8d07f840e2cba2fb750123f5efeaf12604e00f018b2f53edd4018e359388e4b4f190047c67338a16c9eee6063b2711c969e3207f13267a608c5373bc595d80c111833028f46004c40d4b306de533b)).1
private def s105 : State := .scan 1048141809 2037772800 67 3
private def z105 : Certificate := (decode 4096 (inflate 145 0x1cf1e4b376c683c3e3930b14be0d380180e5b368b2e51ef733af36dc2966b7c742fc066ab165f27dba86a1d6745c9851851aea95c15b97101f932d9388c198067904165d54f04418c1e84eb32d939c58e0886c93180f015830daabd95410b21f5d8187a563781b0e3089da7ebcddf4c40355f116780e3b65eb516e6052f8353cd65862bd951601906303051b9b5818066d5a3eaf0f899258982bda654fd345afe247b2a)).1
private def s106 : State := .scan 28328157 53625600 59 4
private def z106 : Certificate := (decode 4096 (inflate 89 0xf06b8f9456019e1e73330a1d3caa61b6e7498e90c53d50a8c8c0c3d823e66a6f078f30930e9ca9d3ed63a00c60c9495a965878bbcaa661819d1e0fc481a3d46c3cb6c9d2edd940c1f71bdcc740661833931ac2cee856063d64c581e9bcb28c0db6dab47)).1
private def s107 : State := .scan 52660090197 104333967360 157 2
private def z107 : Certificate := (decode 4096 (inflate 109 0x1248d43f7b43bb06247781bc595a139ecb376c683c3e3930b14bc19638a17c8f35aa64b4f1900612430aa420ef1a19183e09146b53860c3856feaf12604e2491a87ef687768bcaa28715faec0131856feaf12604e2491a87ef419fa8a159573501f0f739987c3287528b2c39206987463d4cdf01a97a30c5bcdf14)).1
private def s108 : State := .scan 75068639217 147806453760 83 2
private def z108 : Certificate := (decode 4096 (inflate 97 0x170604194f6041e26069e54d86038d42a3b99307ce13b557a0e7af07818fd7bfabc4981389254a2cac73bdcce8c0c48fd7bfabc4981178a1d7291101e0f674fbce420ac4b88031d07aa5240603d94133f8a305698c3d822037b06feb026506b22ae83682c031ea583d33e1104)).1
private def s109 : State := .scan 1120427451 2173624320 79 3
private def z109 : Certificate := (decode 4096 (inflate 101 0xf3aa78387b91ec50bc4f7731d0e8c0c48f51a2fec1581719844b1460ad318034a8215ceeee873026112c5181828d75415814dcd45e995318c98b07a82e72438e83d52920f844113b35ef86224c69115a0ef537ca8c6c09c5ca172f0f4ad591f00474314b2c01d6f03bfb02445861865cb02)).1
private def s110 : State := .scan 1120427451 2173624320 59 3
private def z110 : Certificate := (decode 4096 (inflate 117 0x3c79b54ac477731878f17018259bb6341e1f1c9858a5f069c00f90f582450b447f6b7a2600c764e2392d3c6401298a3529d0f995ebd70794cecac639a8620f54f05871bac06567450e18d2b8306e10306facaa4198faa19b6dab2a821e0fced7033f0e60f2e0c0743aecc8192ccf21a60339d40a285a13bed62fad5061ea5943aac6322)).1
private def s111 : State := .scan 1241554743 2402426880 67 3
private def z111 : Certificate := (decode 4096 (inflate 102 0x66c698c2b7f578930271248d43f7b431bcae2cbd2fb75070b9ce8369d19bc595ea77b99d1e03b0e0f6722821be7f67a6cbc3d03584a2536de0bc5d4b383e28c15ad36bfcf2082ac43edd4f0f3f75a304701929821d67f67034b5563d9520c787888feeb4606f6b21cc301cce049e0600e2fd8)).1
private def s112 : State := .power 30281823 57200640 47 1 3
private def z112 : Certificate := (decode 4096 (inflate 109 0x19e47835c6c30f4255860f90f0303d4f40d860f019e985c0aab036e594faec7a560f2debf91787a378b33eb65028f06b8eeeac6f031e28c0c48f51a2fec158171065ca179acb0de03a437b753c3c96686c3f15843ae9461e1e5d4ab9786d87f7c741dbd055c75b0f890352cb063ac2b032e3604e5873aa396736ab)).1
private def s113 : State := .scan 30281823 57200640 59 4
private def z113 : Certificate := (decode 4096 (inflate 75 0x300c7b0799e02c303acdaa581ed1cacf033a30f07971fef9502394fc32e361eb83d2059b1d06dbd9185fdb00f5019860ce07a275859dd0ac0c7ad28b7487533cac6758b9d7a5977ca4b0f36b478c2ed75fc8ad00)).1
private def s114 : State := .scan 30281823 57200640 41 4
private def z114 : Certificate := (decode 4096 (inflate 125 0x3d7030d87375eec0181e0db1ebc3c18ff0aeef5d8601ae3678183c78feab060f360a1d1fa92b03c0c0f31b6e7460181ee6eacc82b5c06170c98aca7773301ae361cdd69b0301e0de1e8f159debb1ba5f1eac9f00578783031e12ac183c22ae93f3b71eac9087aeeb7af8c5f0030f06d8e86ac464f00d759cdee67a52181ec97dac5daea5581d58f781b30fb00)).1
private def s115 : State := .power 976833 1787520 31 1 4
private def z115 : Certificate := (decode 4096 (inflate 134 0x3a4f3aa77a381e899eabfbe30f5c635c2b71640ac7ba1b25071bf3b621eee8c5d790e7bc34f193d2c3950233af22179783780e81ebc96492118476de734fbb9810f8e56164cf7b986bdf660ff0bea79a862a3c6be31e56ac18003cb178120e48068f2f609146c3f9dae15e7d1e1159a21e12ad75cf60d8301d0ebb32a18de41055c33dee657d481562bb5185ceaa5793dba983f739f4ab)).1
private def s116 : State := .power 36142821 67925760 41 1 3
private def z116 : Certificate := (decode 4096 (inflate 135 0x1ed8e8fef4703d13b1c08babe760630ec60f7ffd34581ac1e1196aa366a6f3acfc310aa02c0c36b7ad1b230d46ba9560bb57e2c6769fda5ea6781ac18d8030d28ceaa61b5bf4bc78035c7817874abe3078f5cf06784ab2af0b995ebd7639dac29cf741fdf1d0767ca8ae57776700c7861fdc61298147c634a8120c7ae0e7bc21d5191e19d9c071b0272c39d761061ed89bc0d873dd49bd5f)).1
private def s117 : State := .scan 36142821 67925760 53 4
private def z117 : Certificate := (decode 4096 (inflate 97 0x191949867e060358cd53f8937959222c41ac6629fc49bcac3dd49590a8ba7acbde9d165001899478d13f18a1d673a403183d40a2ab0c0de78b9d1e0f1e187f85a0faec0d2d5637818f755d4a2a1e558dd067b9bac0de5993162461e8f1818eaa663d8c7dd0db58ceb39bac5df00)).1
private def s118 : State := .scan 36142821 67925760 43 4
private def z118 : Certificate := (decode 4096 (inflate 95 0x41cc3d786a35d4ae17b76bc033d2debf1a064b244e99ac55b7b28f81bb703660c01ae3c0835d6cb7bfce06cc1e7b01e6784b30c0cf3cb8c197285e6a2f0442fb5bc0c78b85cebcdb37a6d9c00af6db02418799ae0ce078f0c3f319d3d0158185daea563781aedcdab0fa55)).1
private def s119 : State := .power 976833 1787520 41 1 4
private def z119 : Certificate := (decode 4096 (inflate 111 0x49e4ec061c46b0c49e9823b34fe1821f1fde72e445601d4431a92b00cf4b399c75b6d5d4960611a0c51f056b1ed5557e7b9fbc00de7adb68e567806224c08e01a4456019e96f650607ae7586600c01571bc0560c061cdd86db9995806033d2b0f733431eea4b3000618326d1ca53d6500af5d5ee5986062ec6f5156fda)).1
private def s120 : State := .scan 976833 1787520 29 5
private def z120 : Certificate := (decode 4096 (inflate 131 0x1d786747879e03f9d191f6b173af1e2e36618c3c1e3db0e227fa309ddcc57ec20b06ffb7a0606173c255643b57ca0decc6ac186c39bb00de563d57c6e80bcbc5c29e80ac1871c0f76bceabac2ac600c1e7caa4c0378783355e58f3620f2dce8ac647f425587f0f1e2396f2d3f1fa5978181828f2dcccac6018bbcaa56a118c0d1ef9f763c980037a8ab75637a3c580f3d4b35c)).1
private def s121 : State := .scan 651547611 1235623200 59 4
private def z121 : Certificate := (decode 4096 (inflate 111 0xd8678184a1871096c055a2f6ec6d8df1601850d2d559eed5ff8603e111f18c9a0582af00e716fe659156069118031301bc055a6f6ea0c073800d70b05f5d81a350c07c20c18130d555711b4530c153d707a06f49e8c313222c7e363f8ec9824f179315a4458a181a63107ad30610d9318db7b24183cb733d199e4d47)).1
private def s122 : State := .scan 651547611 1235623200 37 4
private def z122 : Certificate := (decode 4096 (inflate 119 0x3ff2839a2071ed29ebc50c3360488ac1777300c2e7460c53c0f811693ebb85b00c3d78603cab024180e1dca41830cfaa8fc7a089e79c54183030f5e181e903627a1b99030796791408d13fbb3050f880f4d9619f875028b3656b80606170af220c3d700db6d5951580678183050f880f4ad8751b94dd7bd6ea47a8c0c87c4ec74a811818f3a)).1
private def s123 : State := .scan 696481929 1317998080 47 4
private def z123 : Certificate := (decode 4096 (inflate 137 0x3018b85791060bc83eddc407a0b193c0c06ead03bdea7f41833e10759fdb378f29ee041e553048a98603072370639f862150e01d6159380f73a3e0f2ac9a0483a118f0b3a2c18c19a92c0c00d173795a45024180e4938b9635853d18062236c1bc8156068d0c64c58fc6c46f5fa181a63107ad30612d67c20b0307ad7118008e4c621fa3a4fc306780b024e61a519eca069bab007685e98dad4b)).1
private def s124 : State := .scan 696481929 1317998080 37 4
private def z124 : Certificate := (decode 4096 (inflate 140 0xea861eac0a75a43c7861865c18d5713dba8c06065c6c367c44780f80408bc1f5dc846061ebc300f3655c1c307971830ce836ac08c03c9cb0736ac003d4e73f8f83cab4a41c2fb6aa875d20859778f2ce79cdac3ac0c033c23a0fc487b0cb8d80c037d2060f1e31b7b80e6a3d952180c78181ec063d2fb7d776eb1983e3289701a3c566bbb987111ec20b0309883e005861866aab030a35d54595b78fa55)).1
private def s125 : State := .scan 831284883 1565122720 47 4
private def z125 : Certificate := (decode 4096 (inflate 90 0xc2e092806945f6faee17ffdb5939729a30023a1896c25ed3d3181a9f0ee458e04669f862150e1ec21070d43f38c28d7548159971854186079056e5aab0f7f561577bd7c0c0087c7f6de155b8def1f0c0325aaa5bc2646069bd155924836e0ac3033c06e76f)).1
private def s126 : State := .scan 22467159 41187440 37 5
private def z126 : Certificate := (decode 4096 (inflate 158 0x1e3d70af25f06f65b0fa077b99e0ac09e8c1e3d7be7d060c1ae174bebbc48f608874343e3a18913766a60a8722965a2faee6200f9c0e1cc003478b01e95aae3418898023b5855b2def53b3f9b8f1096f6a22017551640b0ab81a35e9a2aa962ea902dd3e5533af2434f875458f365733dba8683d42c1f39b2c7600c87bdbb260bb52236c6ec9839486037beb12885c700d4bd19864d292b00c07dbf72c0183db6ca6945893e463c867bd947a587ac98ad1e)).1
private def s127 : State := .scan 1412712873 2717030400 59 3
private def z127 : Certificate := (decode 4096 (inflate 87 0x18f02f17875ab0debd6a344c68bced814e7ba0c32ef065ca179ae2cad564b7b99d1e031ef5c6006e2c0d8711f8b7818f7478783c7b61fdc61478115c4eeece078f6c3884b640c743a78614058186d7d94183ccfaa60bb5d4b30f61de17759b54cf5c)).1
private def s128 : State := .scan 1412712873 2717030400 41 3
private def z128 : Certificate := (decode 4096 (inflate 171 0x720c6cf03078f7b22e07d767977d764778a801a617c8941a0c3781c597a2f7b99d1e03ceefeaf12604e2491a87ef65b20f105780ef1e7d2c532bd7ae3d3b326520d97bace4180f807041906305698d6fa601b2c319340b8e3d9d9580eee637b03d077843bc2af6f9d8c28f3c5438d7ccc443b95787e128776ad8020f3e3d45a2cae31f01df44d1726151f03506216f8a1af283c3c58707b303c26acfb7b99d79b6c70606f5f8301a3d4a821697cec07861e0c61e3c0c0fa2faec3cde9b330fb00)).1
private def s129 : State := .power 38181429 71500800 41 1 3
private def z129 : Certificate := (decode 4096 (inflate 160 0xc30230783787a0f38b7a966ac691408c53530182180f801e67e30a830c1f082ea7d76006030e235255a4def9f6345cacf5a6300c35e960de06d89ec1a232d84c9e3fbc59ccf9921066f24f4793180f67a5bc81bd2131b0f0f286345ce27e76baa40b13eb6500630f065edd6c8ca4c33f87bdbf4660301a2ea59ab00c326334fe0d63314fc673a2b1be42375598dee6618b9d1e0f1ef5c611ea60cd8e874f0c2c8ac79cccac01b587a80cc306703d224f2a98f5f)).1
private def s130 : State := .power 38181429 71500800 47 1 3
private def z130 : Certificate := (decode 4096 (inflate 82 0x194387c7f78ab31bdf055e96765014843488b38f58ee9873761b66aab061dceb0c08947c6f01764f63b34ae2266b07185df974b2b180c11d01d49b13d304740752558057a59c7accf10fa0330c6cf9bb057b262c6dcb07bf7f4fb7da)).1
private def s131 : State := .power 1231659 2234400 31 1 4
private def z131 : Certificate := (decode 4096 (inflate 82 0x30336f65a688c186de04d99ad6e1a8784d9157ad7b48a4d0233a36abcf7869e323d2b7e95ed61fcf24f1d9a7f0c10f30d28ad37560c25b731ec0932f0a241e915ce606252583dd49628061b56d71e2ca0506d6d8bc0cebdb696ec8ab)).1
private def s132 : State := .power 45571383 84907200 41 1 3
private def z132 : Certificate := (decode 4096 (inflate 109 0x14498722447d9fcb060c1c7abd9edd8dc1ea0c307956059f6f51640ab03006bd2c1830dab022b91ddd23bc0c3fab06307aeeac01c1e915c2b44db38f91da2b86f1e79263b8354fef1f8f31d27f12a4528cf09558c2f030b22cb600383d22b85689b6e7498e93c5cf4a4181b626f033daa4b0303064c9bb98f2c8ab)).1
private def s133 : State := .scan 1231659 2234400 37 5
private def z133 : Certificate := (decode 4096 (inflate 80 0x78f4cf150346831478f9ee66560796e7459434920f488db7abe83b54be5baae9d61994f30d28ad911bd96d0661819d7aea58bb280b1aaaac000c18c98b07bf78f64c987bade1328e950157685e6dcb28175336aade3c3d4ca55)).1
private def s134 : State := .power 48714237 90567680 41 1 3
private def z134 : Certificate := (decode 4096 (inflate 128 0x93d42c1d8374fcc10f8fc301e55811f27f12a421a4458064b554b7af81a8907bbb0c335556180f67a5bc25593ea7c387b08374fe2548c41eabf061ed2a8d8241b54be5f5d8c2591e2ea7d7637418f1e2e173af1ee860f48175b0834a4ac6f0361defce7bd7c0030a446ec8ab51bdcc71abe591570d7652ccd440c0deca0ca3af033ea8f18183264dd01567819b7a8bda)).1
private def s135 : State := .scan 1316601 2383360 37 5
private def z135 : Certificate := (decode 4096 (inflate 73 0x37564a53e008c41aa6c388e3579b00c300de56a595a870a9495a6f77660c29e61a516d7cec3074caa5b999980c1ea0378f4b7b280daa9b9996060188f5ac19172b183e0ab0031b6263eecdd8eac678f4ca55)).1
private def s136 : State := .scan 42471 74480 17 6
private def z136 : Certificate := (decode 4096 (inflate 155 0xdbc7973af1e2e08e07ac65613bba641e83bce7456f2078316461dbe04609a9bc0cf06345caee77733cf2e0a4219e0fe6faefa0c69bab0632681182c0f087728ac677747002bd2dce8b106dbd1cb2ea9b30dfa552caf01e1e5587966d52b037d43c31b0cf125065a0b25f5d8180e8c18a7acb30ba1618717951b3da7f2aa3cb0bf5589e3c607f2b0f2df43ba9628f1eb85060619ce8c60755cdee61f2b0f030f67a9606eab1831d36d594af4b73a)).1
private def s137 : State := .power 552123 973560 23 1 5
private def z137 : Certificate := (decode 4096 (inflate 95 0x1d0e8f2aa0dc9eda02c01aeb3d2de02c74606dbd8731c6a18038e3c5d520614f4c72407e243c181baf65458a9d9c7ec39ab057aeaafe243d0182abc3e763db3e9a3096686c3f156b3dbb5e01ce03d09b249d810c8f52a53cc9087aefeeba51818f74f5e83caa5bc0e80ab)).1
private def s138 : State := .scan 552123 973560 17 6
private def z138 : Certificate := (decode 4096 (inflate 81 0x1bce079ea59aaab1bc7c0c749e6c741d8861743f6520c008ed8a6522813366bdf0c44aefcb0dd020ac3b342a1d516051e8dd4fd21b20abfca0e141976ba96f5f031eee7ef3c754f18edbca4ad4b5e534629e555dd58187bc26e76f)).1
private def s139 : State := .scan 7177599 12661600 23 6
private def z139 : Certificate := (decode 4096 (inflate 66 0x781b91b54e935630671ec1719e9e36a8e478c601b5d4a5cc1931618129931819e5691200786741dbcc11c8f18c3d77600cdaa8c1e99ecbefc03d6528cdbdb4ac0c7aca4b0061edadeb47)).1
private def s140 : State := .scan 3267 5320 17 7
private def z140 : Certificate := (decode 4096 (inflate 57 0x3d7003cf4ac0f7b9603d77956d73760bb5d72ffca0c0dbcf7501801ef737962831ebaae67a6f1ea80abf91807aea5bab5c7733d5cc3cf1753796e8f2b3d6d655)).1
private def s141 : State := .scan 275169609 524697600 67 4
private def z141 : Certificate := (decode 4096 (inflate 129 0xccbb0ede5c47bbab5c71ec09c14eb4d06bb15f8adbadfbad18e750232cff09249bb0c3d2b55802c30730c9a04575bbbab7fbbc8de577f60586c746a801d6f3658062150ea8c8fe2ac9cb05d50358182580f8015bd364e58021d519181a5b3655b2def53b3c418d68a34b0011cec98c186781ac0310a87723b31f18d72a61894af4b73a2c508c7859d16e67537ad28cf4a)).1
private def s142 : State := .scan 275169609 524697600 47 4
private def z142 : Certificate := (decode 4096 (inflate 122 0x3c3c3c4b9e10e61805c2833c61973b00c3c18287c403c181b91da2085d0faee480fc48057a7eca418317370cf419298267fbe18895dd57063d2de40acb38796f0182ac5c060f94187c539af7c3112abe36380146d558733821850f5e0062b526cca6264818066a73f405be92435191c846f20573bdbb88005e645a361b557b2a2c54ecf4b5ed186322)).1
private def s143 : State := .scan 8876439 16396800 29 5
private def z143 : Certificate := (decode 4096 (inflate 164 0x786d8f5e1e59cf2ea9b2bc1edd47fe51f5d3c54c311596c057c1f6ee2001799168d86d55ec10c10f18568c1fd56bbdbb88004626fcb0db7a56ac87f52b164e5f928430bc8de40b6eb753c91e4f4d9615b0619e036493b00636b9152a046f0f1ef383c3001d0dfe18af698df5dcb3427830378079055a2ed43cb39e0c0deb7c08b29f5df421c0f0606d8733a618ed80c0dd028b0182add3f0047fe5075d90cb297f3d50796f65060f6db082dc9e3207f75cea4b03018dabd8)).1
private def s144 : State := .power 467181 819840 23 1 5
private def z144 : Certificate := (decode 4096 (inflate 100 0xf030de601baafde03637bc0d173187aeec019b5519b18f161e283fca3c3c300c31ebc3cb3803146784aad433da9e6bcdba99478ac01b58f737a4894a3353ec6af83eddc4002b5c73d57fa0639d18066db6af06a767034b5563d812186fa47ba7b25071bf3b636837d1818f74f2aa80ab)).1
private def s145 : State := .scan 467181 819840 19 6
private def z145 : Certificate := (decode 4096 (inflate 119 0xf1e2e030a36abdd7baf032e39bab97ad9f51ef39be1e0c28e5a6faee34300f062965e2faefa10e078f6058807cab463cb3fb1ab022b99dddff8603e111f8600e75024056ed8f067d1ba9905856fb705593dcc2fa558fa16cf3cb8eb531fbc9402bd9519a7f0f89860c38f5bc0f020c7adb68c7beebd4de1e3de70186784b78f6d52b3d4b733)).1
private def s146 : State := .scan 35937 58560 13 7
private def z146 : Certificate := (decode 4096 (inflate 63 0x1d3cf75533c32e3634b019222b478ce830f2df9cf74f0f07aea583da44667d2c18c7879b6e669e563780150de379603037db4adb1005ccf4cc33d15581e6f2dd6faa3d8f4ca55)).1
private def s147 : State := .scan 5138991 9018800 23 6
private def z147 : Certificate := (decode 4096 (inflate 136 0xf6140d1e2e8f9d90a8a9e71eabc281a965b60b8c781878a0dad4b2c0c22bb84601bde06031e96f0955802380d77c00ac3083bd4cf0158185db8f584740d224601bdf5255800186f2d07d7618e9cb554cdb530db0c175d6159108c0796f09561824b6f4187a9660884a0de567a96e748c90bda3c5818bbe1126400c0303143ac18d4b4180c1f29a39624e6f2dcce4c606795a3c8033dadeb47)).1
private def s148 : State := .scan 5138991 9018800 17 6
private def z148 : Certificate := (decode 4096 (inflate 54 0x3c6f1e3dd1e3c31b6067b24baec0cf170306d6cf5d86019634183fb0bc3c0cd828fdc2300c3ca3a0c3d4b304a2e86063d28c60147cdd60636ac08ced5)).1
private def s149 : State := .scan 1374194133 2640691200 43 3
private def z149 : Certificate := (decode 4096 (inflate 137 0x3c37878f12e8771af99888772af0fc250eed5b0041e2f8b721fd7606866b7c742a871af998881806fb55837dba9e1e77b51a2c65d27672ca7e50c1889628c15a6367b37055bf583000ad182380c37caabc0383986b8580619e070566daa5e0d71c703d133dcea046af6802aff2e850167338119a42337acfc183755bcdeff384acf0e3758ec0067a59b54ac630361faa18b22ac791e3033edb02)).1
private def s150 : State := .scan 44328843 82521600 41 4
private def z150 : Certificate := (decode 4096 (inflate 86 0x22a0696abddedd41832a160ec3e66a1888e17645653bbbfe3193160c78658457912d58bbe0059c7acecd32bc543faac9083378cf8116500608ecd3f8919ae090d1e43ade12ac9755e1fd83f4d7056b9baafa6061e958c67b9bac71eb3603d4cd6f)).1
private def s151 : State := .scan 1019563389 1901435200 31 4
private def z151 : Certificate := (decode 4096 (inflate 192 0xb8d9e1b99030790c78300f06067bc1fced75415a0fd6db1837d2060f218f060779aa78ca46a6eb0379eaac037b99d19c73c0c2b67a5887dbb1b9942f78bbeb06000c1931851e55d59bd7606d4060639b57bbdba83e843b9117a618e0c03a972a8c30c16eb5c1eaf81a3437d552d060f2dcea048f1e19d0606908ce665e47bba65f7c70606f2b754f4615bc2ce8b063063d9eb044341a2061934a4ad22304f8197285e6a2f2a3ccfc311d9a2306006fd18a7e1833c825132064b06f5f61da9860396aae6eac060c3d3ca4f73a420c19b6e67262b030f7b2)).1
private def s152 : State := .scan 55892889 103152000 31 4
private def z152 : Certificate := (decode 4096 (inflate 115 0x5c6c33c182301830e2391d93f4fc192cd0c5e047a9fc3e2763430de0acc33a3c02ea7370178780c4465b016a701186361b3cf2ef065cbe2c49e8cd8e874f754307aaf8f0f01b6dcea0460d2df18711c6ac20e30bbaac7b023346a206193185db8f55ddb056b9baafe54c786fe3e18d4a0c18f6a596dac63f3aa9981e59da0b733)).1
private def s153 : State := .scan 1927341 3438400 23 5
private def z153 : Certificate := (decode 4096 (inflate 157 0x1ba03057879718306061eb8dd0c038e3de0ae8e038290860db609eee9903007f79287abecb7bc7e1e0c186a798075be92219feffce06ac86032d06fa3033e1365587daa63f40c1878760a1e36de0c48a047ef6afcaa5878beaca1e37ac53cb033a0e9ac3f34a5312187c7c63fc2f07d760690cbea4b1a518066d5b698e430f8f8c7f85e0faeeed1f0c6a5b6ee66418c61e80accf38f6019d54b33d2b5c0307b478c01899489307b1bd943d292dccd1f6f)).1
private def s154 : State := .scan 101439 171920 23 6
private def z154 : Certificate := (decode 4096 (inflate 87 0x187b293055de28685c3378ab14f01c1e31ed18f0cfa6b0c7b5c2b478c0cf883057b5555f6d5ae3678623e18a397d7ced759e34b775717cec0c8f4a53d1e47954ac3d71b02af2fa92ccfadb6b18c783d4db54acf5b6ca4c6de060f57a667aca57b29)).1
private def s155 : State := .scan 3527901 6193600 29 5
private def z155 : Certificate := (decode 4096 (inflate 86 0x3ccc31e716f65037b2f1f88bc0942fbf733217811bf686edd41c28c28dc7b96d5ca463dd1e3d71b3e107a9a982ae31a51717cec607a59b5563ab20cc1a522ddcc7479ee66617650166c7b5c78ac3c1eaf4c63d3796e66bc005d17a67f733362f5)).1
private def s156 : State := .power 351 560 19 1 6
private def z156 : Certificate := (decode 4096 (inflate 108 0x3ab5d7db60018f6d52b3d5036bd8f799e1975cdd6f455baac7818e78c18eaa5bd94f5730f3dd54b755800f4b756b94adde678f64c5b6b3d4b0fa58b8c3c1976d55bcb3c3b1863ea3dddd5c5f3b7923c660f336aacd70a3ed09879cdd867b1bc0562e15ebac64aa5ba0c1e6f2caf4b29e2adb4b0f74f2c994ab)).1
private def s157 : State := .power 27 40 13 3 7
private def z157 : Certificate := (decode 4096 (inflate 70 0x6c7599e0011c0647a52567aa3eda59757bb38f53000c3c1819cccc7d2d507a8baa0c1ecf5dd0601e8adef7515581863a3cf4cc33a3ed05b99a3caabc3c3d9ed1e9320cf6d93295506d5478a994ab)).1
private def s158 : State := .power 27 40 13 1 7
private def z158 : Certificate := (decode 4096 (inflate 112 0x1be5de0c3c45ccfaa63a30f2eaa2aaa4e7ab9fbfe0ab18bbcac0f2b1bcac78e98f0ce83030de0345553796e9ef72c7d545567bc78792b3d8aa58378f0f1c5560628e58e41ea80ad7580c3cf5934a4ac0301b59eb6d2c1ee6eb33cb819f29300306f262db580c7b6a95a3c6019b6daa5947865d7375abe98eea66bcd94ab)).1
private def s159 : State := .scan 27 40 9 8
private def z159 : Certificate := (decode 4096 (inflate 66 0x3cf6ea9edaa5607bd51e6679b1d19ec8344986d54f2a9863d93408de580c0de8aabf787a3c8f32954f6fb3cb8cf4ac7ba5f629f6b07dacbf2b1f9bff9403d4de5b6f7b98f6b2b16db255)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s159.Closed := by
  have h0 :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 :=
    checkCertificate_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)
  have h2 :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 :=
    checkCertificate_sound z3 s3 [s2] ⟨h2,True.intro⟩ (by decide +kernel)
  have h4 :=
    checkCertificate_sound z4 s4 [s3] ⟨h3,True.intro⟩ (by decide +kernel)
  have h5 :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 :=
    checkCertificate_sound z6 s6 [s5] ⟨h5,True.intro⟩ (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [] True.intro (by decide +kernel)
  have h8 :=
    checkCertificate_sound z8 s8 [s7] ⟨h7,True.intro⟩ (by decide +kernel)
  have h9 :=
    checkCertificate_sound z9 s9 [] True.intro (by decide +kernel)
  have h10 :=
    checkCertificate_sound z10 s10 [s9] ⟨h9,True.intro⟩ (by decide +kernel)
  have h11 :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 :=
    checkCertificate_sound z12 s12 [s11] ⟨h11,True.intro⟩ (by decide +kernel)
  have h13 :=
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [s14,s13,s12,s10,s8] ⟨h14,⟨h13,⟨h12,⟨h10,⟨h8,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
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
    checkCertificate_sound z22 s22 [s21] ⟨h21,True.intro⟩ (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [s24,s23,s22,s20] ⟨h24,⟨h23,⟨h22,⟨h20,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h26 :=
    checkCertificate_sound z26 s26 [s25,s19,s18,s17] ⟨h25,⟨h19,⟨h18,⟨h17,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h27 :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 :=
    checkCertificate_sound z29 s29 [] True.intro (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 :=
    checkCertificate_sound z34 s34 [] True.intro (by decide +kernel)
  have h35 :=
    checkCertificate_sound z35 s35 [s34,s33,s32,s31,s30] ⟨h34,⟨h33,⟨h32,⟨h31,⟨h30,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h36 :=
    checkCertificate_sound z36 s36 [s35,s28,s27] ⟨h35,⟨h28,⟨h27,True.intro⟩⟩⟩ (by decide +kernel)
  have h37 :=
    checkCertificate_sound z37 s37 [s36] ⟨h36,True.intro⟩ (by decide +kernel)
  have h38 :=
    checkCertificate_sound z38 s38 [] True.intro (by decide +kernel)
  have h39 :=
    checkCertificate_sound z39 s39 [s38] ⟨h38,True.intro⟩ (by decide +kernel)
  have h40 :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 :=
    checkCertificate_sound z41 s41 [s40] ⟨h40,True.intro⟩ (by decide +kernel)
  have h42 :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 :=
    checkCertificate_sound z44 s44 [s43,s42,s41] ⟨h43,⟨h42,⟨h41,True.intro⟩⟩⟩ (by decide +kernel)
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
    checkCertificate_sound z50 s50 [s49,s48,s47,s46,s45] ⟨h49,⟨h48,⟨h47,⟨h46,⟨h45,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h51 :=
    checkCertificate_sound z51 s51 [s50,s44,s39] ⟨h50,⟨h44,⟨h39,True.intro⟩⟩⟩ (by decide +kernel)
  have h52 :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [s53,s52] ⟨h53,⟨h52,True.intro⟩⟩ (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [s55] ⟨h55,True.intro⟩ (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [s58] ⟨h58,True.intro⟩ (by decide +kernel)
  have h60 :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 :=
    checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)
  have h63 :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 :=
    checkCertificate_sound z64 s64 [s63,s62,s61,s59,s60] ⟨h63,⟨h62,⟨h61,⟨h59,⟨h60,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h65 :=
    checkCertificate_sound z65 s65 [s64,s57,s54,s56] ⟨h64,⟨h57,⟨h54,⟨h56,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h66 :=
    checkCertificate_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)
  have h67 :=
    checkCertificate_sound z67 s67 [] True.intro (by decide +kernel)
  have h68 :=
    checkCertificate_sound z68 s68 [] True.intro (by decide +kernel)
  have h69 :=
    checkCertificate_sound z69 s69 [s67,s68] ⟨h67,⟨h68,True.intro⟩⟩ (by decide +kernel)
  have h70 :=
    checkCertificate_sound z70 s70 [] True.intro (by decide +kernel)
  have h71 :=
    checkCertificate_sound z71 s71 [] True.intro (by decide +kernel)
  have h72 :=
    checkCertificate_sound z72 s72 [s71] ⟨h71,True.intro⟩ (by decide +kernel)
  have h73 :=
    checkCertificate_sound z73 s73 [s69,s66,s51,s26,s16,s15,s6,s37,s70,s72] ⟨h69,⟨h66,⟨h51,⟨h26,⟨h16,⟨h15,⟨h6,⟨h37,⟨h70,⟨h72,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h74 :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 :=
    checkCertificate_sound z75 s75 [s74] ⟨h74,True.intro⟩ (by decide +kernel)
  have h76 :=
    checkCertificate_sound z76 s76 [s75] ⟨h75,True.intro⟩ (by decide +kernel)
  have h77 :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z83 s83 [s82,s81,s78,s77] ⟨h82,⟨h81,⟨h78,⟨h77,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h84 :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 :=
    checkCertificate_sound z85 s85 [s84] ⟨h84,True.intro⟩ (by decide +kernel)
  have h86 :=
    checkCertificate_sound z86 s86 [s85,s76,s83,s73,s4,s1] ⟨h85,⟨h76,⟨h83,⟨h73,⟨h4,⟨h1,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h87 :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 :=
    checkCertificate_sound z88 s88 [s87] ⟨h87,True.intro⟩ (by decide +kernel)
  have h89 :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 :=
    checkCertificate_sound z91 s91 [s90] ⟨h90,True.intro⟩ (by decide +kernel)
  have h92 :=
    checkCertificate_sound z92 s92 [s91,s89] ⟨h91,⟨h89,True.intro⟩⟩ (by decide +kernel)
  have h93 :=
    checkCertificate_sound z93 s93 [] True.intro (by decide +kernel)
  have h94 :=
    checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)
  have h95 :=
    checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)
  have h96 :=
    checkCertificate_sound z96 s96 [s95] ⟨h95,True.intro⟩ (by decide +kernel)
  have h97 :=
    checkCertificate_sound z97 s97 [s96,s94,s86,s88,s93,s92] ⟨h96,⟨h94,⟨h86,⟨h88,⟨h93,⟨h92,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h98 :=
    checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)
  have h99 :=
    checkCertificate_sound z99 s99 [s98] ⟨h98,True.intro⟩ (by decide +kernel)
  have h100 :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 :=
    checkCertificate_sound z102 s102 [] True.intro (by decide +kernel)
  have h103 :=
    checkCertificate_sound z103 s103 [s102,s101,s100] ⟨h102,⟨h101,⟨h100,True.intro⟩⟩⟩ (by decide +kernel)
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
    checkCertificate_sound z110 s110 [s109,s108] ⟨h109,⟨h108,True.intro⟩⟩ (by decide +kernel)
  have h111 :=
    checkCertificate_sound z111 s111 [] True.intro (by decide +kernel)
  have h112 :=
    checkCertificate_sound z112 s112 [] True.intro (by decide +kernel)
  have h113 :=
    checkCertificate_sound z113 s113 [] True.intro (by decide +kernel)
  have h114 :=
    checkCertificate_sound z114 s114 [s113,s112,s111] ⟨h113,⟨h112,⟨h111,True.intro⟩⟩⟩ (by decide +kernel)
  have h115 :=
    checkCertificate_sound z115 s115 [s114,s110,s107] ⟨h114,⟨h110,⟨h107,True.intro⟩⟩⟩ (by decide +kernel)
  have h116 :=
    checkCertificate_sound z116 s116 [] True.intro (by decide +kernel)
  have h117 :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 :=
    checkCertificate_sound z118 s118 [s117] ⟨h117,True.intro⟩ (by decide +kernel)
  have h119 :=
    checkCertificate_sound z119 s119 [] True.intro (by decide +kernel)
  have h120 :=
    checkCertificate_sound z120 s120 [s119,s118,s116,s115,s106,s105,s104,s103] ⟨h119,⟨h118,⟨h116,⟨h115,⟨h106,⟨h105,⟨h104,⟨h103,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h121 :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 :=
    checkCertificate_sound z122 s122 [s121] ⟨h121,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 :=
    checkCertificate_sound z130 s130 [] True.intro (by decide +kernel)
  have h131 :=
    checkCertificate_sound z131 s131 [s130,s129,s128] ⟨h130,⟨h129,⟨h128,True.intro⟩⟩⟩ (by decide +kernel)
  have h132 :=
    checkCertificate_sound z132 s132 [] True.intro (by decide +kernel)
  have h133 :=
    checkCertificate_sound z133 s133 [s132] ⟨h132,True.intro⟩ (by decide +kernel)
  have h134 :=
    checkCertificate_sound z134 s134 [] True.intro (by decide +kernel)
  have h135 :=
    checkCertificate_sound z135 s135 [s134] ⟨h134,True.intro⟩ (by decide +kernel)
  have h136 :=
    checkCertificate_sound z136 s136 [s135,s133,s131,s120,s126,s124,s122,s99] ⟨h135,⟨h133,⟨h131,⟨h120,⟨h126,⟨h124,⟨h122,⟨h99,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h137 :=
    checkCertificate_sound z137 s137 [] True.intro (by decide +kernel)
  have h138 :=
    checkCertificate_sound z138 s138 [s137] ⟨h137,True.intro⟩ (by decide +kernel)
  have h139 :=
    checkCertificate_sound z139 s139 [] True.intro (by decide +kernel)
  have h140 :=
    checkCertificate_sound z140 s140 [] True.intro (by decide +kernel)
  have h141 :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 :=
    checkCertificate_sound z142 s142 [s141] ⟨h141,True.intro⟩ (by decide +kernel)
  have h143 :=
    checkCertificate_sound z143 s143 [s142] ⟨h142,True.intro⟩ (by decide +kernel)
  have h144 :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 :=
    checkCertificate_sound z145 s145 [s144,s143] ⟨h144,⟨h143,True.intro⟩⟩ (by decide +kernel)
  have h146 :=
    checkCertificate_sound z146 s146 [s145] ⟨h145,True.intro⟩ (by decide +kernel)
  have h147 :=
    checkCertificate_sound z147 s147 [] True.intro (by decide +kernel)
  have h148 :=
    checkCertificate_sound z148 s148 [s147] ⟨h147,True.intro⟩ (by decide +kernel)
  have h149 :=
    checkCertificate_sound z149 s149 [] True.intro (by decide +kernel)
  have h150 :=
    checkCertificate_sound z150 s150 [] True.intro (by decide +kernel)
  have h151 :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 :=
    checkCertificate_sound z152 s152 [] True.intro (by decide +kernel)
  have h153 :=
    checkCertificate_sound z153 s153 [s152,s150,s149,s151] ⟨h152,⟨h150,⟨h149,⟨h151,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h154 :=
    checkCertificate_sound z154 s154 [] True.intro (by decide +kernel)
  have h155 :=
    checkCertificate_sound z155 s155 [] True.intro (by decide +kernel)
  have h156 :=
    checkCertificate_sound z156 s156 [s155] ⟨h155,True.intro⟩ (by decide +kernel)
  have h157 :=
    checkCertificate_sound z157 s157 [] True.intro (by decide +kernel)
  have h158 :=
    checkCertificate_sound z158 s158 [s156,s154,s153,s157] ⟨h156,⟨h154,⟨h153,⟨h157,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h159 :=
    checkCertificate_sound z159 s159 [s158,s97,s140,s136,s138,s139,s146,s148] ⟨h158,⟨h97,⟨h140,⟨h136,⟨h138,⟨h139,⟨h146,⟨h148,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  exact h159

private theorem close0 : (State.scan 27 40 9 8).Closed := allRoots


end OddWeirdThreeTenSevenCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdThreeTenSevenCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdThreeTenSevenCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdThreeTenSevenCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdThreeTenSevenCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdThreeTenSevenCertificateCoordinates.divisorSum [x] *
          OddWeirdThreeTenSevenCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdThreeTenSevenCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdThreeTenSevenCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdThreeTenSevenCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdThreeTenSevenCertificateArithmetic.State.scan 27 40 9 8).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  change OddWeirdThreeTenSevenCertificateArithmetic.Search 27 40 9 8 at h
  have run := h
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeTenSevenCertificateCoordinates.TailFits 9 (xs ++ [(q,e)]) := by
    generalize hp : (9:ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdThreeTenSevenSplitCoordinates.number_cons (by rfl) xs
  have coordinateSumEq (p a : ℕ) := (OddWeirdThreeTenSevenSplitCoordinates.powerSum_eq_sum p a).trans
    (OddWeirdThreeTenSevenCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdThreeTenSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdThreeTenSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  have threeSum : OddWeirdThreeTenSevenCertificateCoordinates.powerSum 3 3 = 40 := by decide +kernel
  have sevenSum : OddWeirdThreeTenSevenCertificateCoordinates.powerSum 7 1 = 8 := by decide +kernel
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq,threeSum,sevenSum,
    (by decide : (3:ℕ)^3=27),(by decide : (27:ℕ)*7=189),(by decide : (40:ℕ)*8=320)]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  exact transport OddWeirdThreeTenSevenCertificateArithmetic.close0
