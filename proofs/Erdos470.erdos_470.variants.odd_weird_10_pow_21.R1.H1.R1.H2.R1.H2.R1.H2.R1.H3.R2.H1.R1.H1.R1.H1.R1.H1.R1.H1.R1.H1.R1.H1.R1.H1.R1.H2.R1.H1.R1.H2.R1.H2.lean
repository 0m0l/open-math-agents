import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
The kernel checks this finite certificate by evaluating the exact integer
bounds and divisor subset residues at each leaf.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from #15985
and the search criterion of the direct ancestors.
-/

namespace OddWeirdThreeSevenPrimeSevenCertificateCoordinates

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


end OddWeirdThreeSevenPrimeSevenCertificateCoordinates

namespace OddWeirdThreeSevenPrimeSevenCertificateCoordinates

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

end OddWeirdThreeSevenPrimeSevenCertificateCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdThreeSevenPrimeSevenCertificateCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdThreeSevenPrimeSevenCertificateCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdThreeSevenPrimeSevenCertificateCoordinates

namespace OddWeirdThreeSevenPrimeSevenCertificateCoordinates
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

end OddWeirdThreeSevenPrimeSevenCertificateCoordinates

namespace OddWeirdThreeSevenPrimeSevenCertificateCoordinates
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

end OddWeirdThreeSevenPrimeSevenCertificateCoordinates






namespace OddWeirdThreeSevenPrimeSevenCertificateIntervals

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


end OddWeirdThreeSevenPrimeSevenCertificateIntervals

namespace OddWeirdThreeSevenPrimeSevenCertificateResidues

open OddWeirdThreeSevenPrimeSevenCertificateIntervals Finset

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

end OddWeirdThreeSevenPrimeSevenCertificateResidues


namespace OddWeirdThreeSevenPrimeSevenCertificateTerminal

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

end OddWeirdThreeSevenPrimeSevenCertificateTerminal

namespace OddWeirdThreeSevenPrimeSevenCertificateArithmetic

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

end OddWeirdThreeSevenPrimeSevenCertificateArithmetic

namespace OddWeirdThreeSevenPrimeSevenCertificateFloors

open OddWeirdThreeSevenPrimeSevenCertificateCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdThreeSevenPrimeSevenCertificateArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdThreeSevenPrimeSevenCertificateArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdThreeSevenPrimeSevenCertificateFloors

namespace OddWeirdThreeSevenPrimeSevenCertificateFloors

open OddWeirdThreeSevenPrimeSevenCertificateCoordinates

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

end OddWeirdThreeSevenPrimeSevenCertificateFloors

namespace OddWeirdThreeSevenPrimeSevenCertificateFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdThreeSevenPrimeSevenCertificateArithmetic.primeTest p = true := by
  change (if OddWeirdThreeSevenPrimeSevenCertificateArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdThreeSevenPrimeSevenCertificateArithmetic.primeTest p = true
  by_cases test : OddWeirdThreeSevenPrimeSevenCertificateArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdThreeSevenPrimeSevenCertificateArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdThreeSevenPrimeSevenCertificateArithmetic.primeTest_true]
  · exact OddWeirdThreeSevenPrimeSevenCertificateArithmetic.primeTest_true p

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

end OddWeirdThreeSevenPrimeSevenCertificateFloors

namespace OddWeirdThreeSevenPrimeSevenCertificateArithmetic

open OddWeirdThreeSevenPrimeSevenCertificateCoordinates OddWeirdThreeSevenPrimeSevenCertificateFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdThreeSevenPrimeSevenCertificateTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdThreeSevenPrimeSevenCertificateTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdThreeSevenPrimeSevenCertificateTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdThreeSevenPrimeSevenCertificateTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdThreeSevenPrimeSevenCertificateTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdThreeSevenPrimeSevenCertificateResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdThreeSevenPrimeSevenCertificateTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdThreeSevenPrimeSevenCertificateResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdThreeSevenPrimeSevenCertificateResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdThreeSevenPrimeSevenCertificateResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdThreeSevenPrimeSevenCertificateTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdThreeSevenPrimeSevenCertificateTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdThreeSevenPrimeSevenCertificateTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdThreeSevenPrimeSevenCertificateResidues.closed n s || OddWeirdThreeSevenPrimeSevenCertificateTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdThreeSevenPrimeSevenCertificateTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdThreeSevenPrimeSevenCertificateTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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
      OddWeirdThreeSevenPrimeSevenCertificateResidues.closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      OddWeirdThreeSevenPrimeSevenCertificateResidues.closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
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

end OddWeirdThreeSevenPrimeSevenCertificateArithmetic


namespace OddWeirdThreeSevenPrimeSevenCertificateArithmetic

open OddWeirdThreeSevenPrimeSevenCertificateCoordinates OddWeirdThreeSevenPrimeSevenCertificateFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdThreeSevenPrimeSevenCertificateTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdThreeSevenPrimeSevenCertificateTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdThreeSevenPrimeSevenCertificateTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdThreeSevenPrimeSevenCertificateArithmetic

namespace OddWeirdThreeSevenPrimeSevenCertificateArithmetic
open OddWeirdThreeSevenPrimeSevenCertificateCoordinates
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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0x55555555555555555555555555555555,16), (0xc18,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x1830,2), (0xc60,2), (0x555555,3), (0x3060,2), (0x1860,2), (0x618,2), (0xaaaaaa,3)],
  #[(0x6183,2), (0xf79e,2), (0x8630,2), (0x618c,2), (0xc183,2), (0x630,2), (0x3180,2), (0xc618,2), (0xf3de,2), (0x1863,2), (0xe7bc,2), (0x79ef,2), (0xc306,2), (0x5555555555,5), (0x3186,2), (0x5555555555555555555555555555555555555555555555555555555555555555,32)],
  #[(0xcf1e,2), (0x18c,2), (0x1bd5,2), (0x306,2), (0x55555555555555,7), (0xc18c,2), (0xaaaaaaaaaa,5), (0x555555555555,6), (0x3c78,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0xaaaaaaaaaaaa,6), (0x3183,2), (0xc063,2), (0x30c618,3), (0xc060,2), (0x3063,2)],
  #[(0xe78f,2), (0xf1ef,2), (0xfbb3,2), (0xaaaaaaaaaaaaaa,7), (0x30c,2), (0x7bcf,2), (0xc300,2), (0xc78f,2), (0x3de3,2), (0x180c,2), (0xc79e,2), (0x79e3,2), (0x1e78,2), (0xf78f,2), (0x3de0,2), (0x183,2)],
  #[(0x3c3c,2), (0x60c,2), (0xc603,2), (0xf766,2), (0xc186,2), (0xc60c,2), (0x180,2), (0xc31860,3), (0x7eec,2), (0xc181,2), (0xc7bc,2), (0x300618,3), (0x3c7b,2), (0xfdd9,2), (0xf3d,2), (0x3030,2)],
  #[(0xf1e3,2), (0x7aaaaa,3), (0xfdd8,2), (0xf783,2), (0xfeec,2), (0x6180,2), (0x61830,3), (0xeecc,2), (0xf555,2), (0xc180,2), (0x180c60,3), (0x3c07,2), (0x79ea,2), (0x18630c,3), (0xc0c,2), (0xcf78,2)],
  #[(0x8630c0,3), (0xf1e1,2), (0x60c18,3), (0xdea,2), (0x7bd5,2), (0x3180c6,3), (0x63018,3), (0x300,2), (0x555555555555555555555555555555555555555555555555,24), (0x7bc,2), (0xf55555,3), (0xc1bd,2), (0xaaab,2), (0xc0c3,2), (0x186,2), (0xaaaaab,3)],
  #[(0x3f76,2), (0xbeec,2), (0xf3c0,2), (0xc3186,3), (0xf763,2), (0x7f76,2), (0xf55555555555,6), (0xf3d5,2), (0xf79e03,3), (0x600,2), (0x79e0,2), (0xde3c,2), (0xc1ef,2), (0x3de3cf,3), (0xc3cf,2), (0xc030,2)],
  #[(0xf03c,2), (0x30c18,3), (0x1860c0,3), (0x3c3cf79e,4), (0x3180c60c18,5), (0xde0f,2), (0xc1830c18,4), (0xe78f78,3), (0xf3de78,3), (0x6181,2), (0x6300,2), (0x63060,3), (0xf3c7,2), (0x603,2), (0x9fbb,2), (0x7dd9,2)],
  #[(0x1e3c,2), (0xf07b,2), (0x181,2), (0x3c079e,3), (0x618c30,3), (0xc318,2), (0xe7bcf0,3), (0xdd98,2), (0xc7bc1e,3), (0xaaaaaaaaaaaaaaaaab,9), (0x5555555555555555555555,11), (0x180c18,3), (0xf555555555,5), (0xc3060,3), (0x879e,2), (0xdd9e,2)],
  #[(0x61bd5,3), (0x1e7b,2), (0x30c6180,4), (0xc1830,3), (0xc18630,3), (0xf767,2), (0x18630,3), (0x78f0,2), (0x3de7,2), (0x3dea,2), (0x78f3de,3), (0xfbb1,2), (0x78f1,2), (0xf760,2), (0x7aaaaaaa,4), (0x55555555555555555555,10)],
  #[(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0x300618c300,5), (0xdd8f,2), (0xc3180c,3), (0xc3cf79ef,4), (0xdeaa,2), (0x7aaa,2), (0xbdbd,2), (0x18c1830,4), (0xc3063,3), (0xf1ef07bc,4), (0x318630,3), (0xeecd,2), (0x60618,3), (0x1e7bcf,3), (0x6183030,4)],
  #[(0x7aaaaaaaaa,5), (0xf1e1e7bc,4), (0xf79e03cf1e,5), (0xc60180,3), (0xc3006183,4), (0xc61830,3), (0xfbb0,2), (0x79e03c,3), (0xdf76,2), (0x5f76,2), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,64), (0x7aaaaaaaaaaaaaaa,8), (0x555556,3), (0x3de0f78f,4), (0x180c183063,5), (0x30c6183,4)],
  #[(0xc1860c0c,4), (0xc1831830,4), (0x60c60,3), (0xbfbb,2), (0x18c063,3), (0x3180c60c1867,6), (0xc1830630,4), (0x1fbb,2), (0x3c3cf79ef3c0,6), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,64), (0x7aaaaaaaaaaa,6), (0x180c60c186,5), (0x19ea,2), (0xc6031830,4), (0xf1e7,2), (0x3eec,2)],
  #[(0xf3c7bc1e,4), (0x186060,3), (0xaaaaaaaaaaaaaaaaac,9), (0xc3,2), (0x78f,2), (0x619e,2), (0xc0c1830,4), (0xff76,2), (0x3180c1830630,6), (0xdeaaaa,3), (0x60c183183,5), (0x18630c18c,5), (0xf5555555555555,7), (0x306f,2), (0x60,2), (0x5556,2)],
  #[(0xf3c7b,3), (0x58beec,3), (0x67bc,2), (0xc6183,3), (0x18630c0,4), (0x18c306,3), (0x3180c60c,4), (0x618c0600,4), (0xfbb7,2), (0xf07bc78f,4), (0x79e3de0f,4), (0x31bd,2), (0x555555555555555556,9), (0xf783de,3), (0x555555555555555555555555555555,15), (0xf03c0f3d,4)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 600831 1178880 89 2
private def z0 : Certificate := (decode 4096 (inflate 102 0x3184304962ac6c93aa1f057f5353dcd9e6e9ee8170593347fa430e89e3b361bf655823566419700f3747879cdeb99955d0c62bc784f2a77b3cb9e0acaa6a7ae5fad64c0f5e286ee770cf82265314bc21be48594ca780720fc8f64e594041d8f0159d28f56c19e6202ac033d4b28fb21651f27)).1
private def s1 : State := .scan 600831 1178880 73 2
private def z1 : Certificate := (decode 4096 (inflate 123 0x4be14188730e2b09305162cc0aecfea3085639ee8de3db0301119f3c0c1258cd1a5b23b5418b2cfab98223ffc3ca263a160b80791103c0610ae33eb4c11c856ec19cfe7683fcd87f3b5c7209f447ff30e7683fcd8aa4de51fd3db0301119f5418f2a82abc8fad0c61a2d17bfdce143793664c34d43af0f0f39b9e07b1a0780d9f3b6f53a3bfc61cc83f00)).1
private def s2 : State := .scan 600831 1178880 61 2
private def z2 : Certificate := (decode 4096 (inflate 120 0x31ef6b52b83c8bf8f9aa182da0390c5621a2306250c0c018600159e8c24c7418b1823d07bfd2500c09718dab9a8faf8febb18af2c2e39d501e191be4f1e1880f4f276c07ba0251289ef903d50af8781f3b67c9e3e5634d503109305162cc0aecfe430c307406f0f842ad3b4d4ca781e0367fe83d4c9d3c0f14e73a01e2e088d0339062c8bf7958)).1
private def s3 : State := .scan 173640159 340765440 73 2
private def z3 : Certificate := (decode 4096 (inflate 124 0x18603d6c02d353d1803a063531f207a715fc9dc8f17780418ee3f5ddba0f2cd72ade34d464ef311803a063531f207afb5c99c155cc77bf96a0cfe96ec19cf9cdda0888aa494f77c0f6768519005fdbd0382b02ea6170a780720c8e1bf7fc6bd5c60c086b7a1eae57b7536cf00e1e713a1ec90ae577757cc03c98ee1bd2a558c279fdb51580618ac199eb24)).1
private def s4 : State := .power 2079 3840 17 4 2
private def z4 : Certificate := (decode 4096 (inflate 182 0x6ee5a18c5c7bf604b24382a38621b1000318010c86516c514854e6215194ab4e75279c5f2a06f5faa15b1307a610ae73eb68b0ca146400c096fa0c28d754ce0abb0fe7e80f15e52fab3355aaf4a8c184fc316380acdaa558232eae63a2d8ab3d18980e430c635babc06c6c8c194fc4a18012eea42b6394f180f248683e04610c86d083037956c252ae60f9cde18c66783c0f3c4e241be01df81f280f3c3c93fc5c318d07c54b20f168800f248fd7c7cae39aa1e315476348e0fa40c68a191ef35ae4f063174c6ed52a95c5ebb)).1
private def s5 : State := .scan 39501 76800 61 2
private def z5 : Certificate := (decode 4096 (inflate 85 0x1c1e13de66e4a93c2313500cc2c927395218dd89db7bd85613bb9829ed3c626a07932ad47a54f762ec5deb8c6614e8d5de0459ebce241beae40d58c61e705eebd81163199e8c701593ac1e710728ae406401eb2400cc78bb9550c7a66332c90b)).1
private def s6 : State := .scan 14259861 27801600 61 2
private def z6 : Certificate := (decode 4096 (inflate 111 0x18019ed8596cbebbada1a152bab18cf50556abdba9b678070f389d5318eaaccaaf5b138f07adef37b9bc7b9687597d85fc70cd9f1bc9f36485673bbabf1bd4201e74a1ec91d3320180ec6aa5713f654e8d52c6f2a55a4e87d89db7a54ae27b750eb363e79e7171ec74cda78c4d402ea932cd98c7cf462d4660f1e57b1d)).1
private def s7 : State := .scan 14259861 27801600 41 2
private def z7 : Certificate := (decode 4096 (inflate 137 0x3e298c0d46604564b5d01c24013f035e46018e780e157f0c51eff5e91c2460c0e24368b7984b18010e970625c608a00213c36053ece6061c668c60acc2a2bee60306c159a17ba1818d980c31218ce49000c00674c11560300198941c3a2beea2c320e630f40611d9ecaad743fa1c62513d9f3c37c0171df251ac9803e801e18063a03780ec158f7a1ca079ba3c3ce6e781ec687baf2b2df796a)).1
private def s8 : State := .scan 270937359 528234240 53 2
private def z8 : Certificate := (decode 4096 (inflate 92 0xd3feb59300f0c03195b5410d748e276e0ede82abd5edd4db3c03879c4e879352ac10ba5f5dcd2274bb2fb0bf8e19b3e37939f44666b7b806f69939c3564e7aa4302db5db758e54e4a6a3e9d969e7b193c684cb58607932b241bebd76966c1cf462d4660f1e57b27)).1
private def s9 : State := .power 2079 3840 19 4 2
private def z9 : Certificate := (decode 4096 (inflate 112 0xc40c0c286f1d9a2963952ad57ad96f12726f921ba914f96cdbcb2a7254a0f5d883560456ee499698f77ca1e2bca5e10c0c146baa0aae57b75063c88bc1810da148a4e5bc70f18d83183003067952e6e00ce0c781f1d2cb9e54d1a19e25600975d9c61f994eec5a40c68a191ef35250d8dad4734055b4158f7320ffbd1ebb)).1
private def s10 : State := .power 2079 3840 23 4 2
private def z10 : Certificate := (decode 4096 (inflate 136 0x3af5c15d9fc861860e853fa87a842ad91e70643b086092c558c3dd7969bebb9f5acae87ab9e0f631478f5dfef06bb5d5035d50dee81cb6403d8c43a3e78f079b0ef9699ddfaf47886c4000c6004306f2955b23cf0aeec42cd950301e1fe203d0fe17cc85430b1b07e695b326f4d78fba3c3d6485773ef1ce8c9ded07b022ba1eae781ba3efb0b4c4643d016646c3d0161b653cf537c75aebb)).1
private def s11 : State := .power 2079 3840 29 2 2
private def z11 : Certificate := (decode 4096 (inflate 90 0xe8c184b7887a953529a8ce0c440f265598f5ac61844e45004dd5e7b7dd73d74a9ebec03e2de0c5dcb2bd8019b83c27bccdc94d5e706f0de95362a4f75e46c3d5156723e51b0f5721ef5d2a7afb00f8c83bcbd807c58d4cdaabd3e763319d1e1e552cc3d6f)).1
private def s12 : State := .scan 2079 3840 31 3
private def z12 : Certificate := (decode 4096 (inflate 91 0xf032e36358d54ace4bd4b29878471ea5727aec67372a95c9ebb866d566331ebb3d2cc3c7b4aa5fefb30f111b639f2f373c3dede676ea0c19222aa62403d8026241a9b60dd3da9558cc66cc679653d0158b8db2bc7a999e67a5633cf6374f2b1bcf52cbbccd58)).1
private def s13 : State := .scan 2079 3840 17 3
private def z13 : Certificate := (decode 4096 (inflate 164 0x3be5787970cc006de003c5c150bd87a99379f1e07b300f602c2e0783c0f1ac73a1d1f40780781e03c2cee8d2dd143a720c1bec252ab6779cf6fa57724d6fa3f9a2643c7baf03c00a3c1fe723cee2501dda4d829ec08e03e3b682ba86a95fc9dc8f19190642777e07da43cf198539ce8170b9f3c3c07c9ed06a0fef1c60367fe83d4c9d3c031a28647bcd6b93c18c5d3198cdbd50904fa23ffc3d31ab1d82322a9370c46f5080f04cd7b7031beade076eabd98cc1f8ddaa55)).1
private def s14 : State := .scan 72700551 143823360 167 2
private def z14 : Certificate := (decode 4096 (inflate 108 0x304660f2ee8d080194a0c56928f8ec19a5546070e272f9ff4b67f48486187ae842e0bf97a9b18f6c0c04467d50a546c0e808c572670558180310e61c561260a2c5981228ec10cc301e53b0f2898e8582e0e066400c0c454e6e1e78c687a55fe01d0707975ae0459464c7c81ee02cd80c033c059ae01e9987b9a)).1
private def s15 : State := .scan 72700551 143823360 127 2
private def z15 : Certificate := (decode 4096 (inflate 135 0x4a32320c84eefc0fb4879e330a739d02e173e78780f3c00d8e839bc261263a08de07295684ea594a0c569283dfb025921c151c310d880018c00864328a3d8047ce61fab9ed82e33c54e6e1e78c683c0367dea503d9803f216173a1d0785b25a0bc6f773051e3dc3ca263a160b80797863a0dbda7a848278f59241935540cb82374c60b8e6faa078072d900f6310e8f0f76a10be2fb753f1d)).1
private def s16 : State := .scan 72700551 143823360 97 2
private def z16 : Certificate := (decode 4096 (inflate 112 0x3a18073931b560057601ff78e08b45e5d730051edd8dc08c2ac60305fe4b8bfb002270c604500166cdd3f3b4501d1be7098be2c0123af7ba971c87564c1bbac9803018a0c30df1fe53e17eeeaf9823921f74ba4b9b95c3afff58560a5c6018431860387434180690c56840089ec4194f0c436d655b447cdadfab81dab0b)).1
private def s17 : State := .scan 21010459239 41573383680 139 2
private def z17 : Certificate := (decode 4096 (inflate 97 0xc0348e0fa40c68a191ef35250d8dad472b16839f4f032ee8d080194a0c569283dfb02580f2ada18d54e7f3a1d2eb9802b3c5864700ddc9542158d77bc42cd16304660f2ee8d0801947ac190c00604b7d1f7ca99e6705580025be8898181f9a2c558c73fe930e4527884e7d904)).1
private def s18 : State := .scan 4779621 9369600 73 2
private def z18 : Certificate := (decode 4096 (inflate 116 0x3dbc6a510b36540debf5030dffe2fa3eaef198079e1353c0780e9ef04a27ba999c15661f6ea057ae0aa18f71149cc4ecf4763672085741ccb9b3cdd3dd02e08d8f381055681f5ade6f535328f184f2a77b9de62316a8218e91b4c9f343d5c82b33e54bfb48a489977e4f9a1ee5ab1ee8601c81e0f585958c0031e958cebd2cb99eb24)).1
private def s19 : State := .scan 1725443181 3391795200 73 2
private def z19 : Certificate := (decode 4096 (inflate 113 0x1907ba01815d9fc861860e853fa95696ef61acf93da1e07f5d8780e9ef04a27b3ed8982590784c407b27831cba63c83c5a2f7fb9c2a19258ccfdab06348fd76307818f71149cc4ecf476f40f32c1a6a30c785d64c03cf09a9e03c074f3de07e203e95796e854aeac63908c51faf2b2deae014f7367976307564ccc3ddf07baf)).1
private def s20 : State := .power 251559 468480 19 3 2
private def z20 : Certificate := (decode 4096 (inflate 144 0x799ee4b66e847b2486ab42a4723854ba4b09e1f17151cc680f248f8247cbc97995162cc0aecfe430c307429fd4ab4b77b0d67c9ed0f03faec0debf542b62609641e13101ec9e0c72e9ca27766c345a2f7f060de0705705d66a000c7564cac978051aea87c159af737e9e5921c151c310d880018c00864328b628a42a73108ae74c14f0c4271283af0c3d9048f9a8beee61c8c0782c3787ededff15c13546ffbcdebb)).1
private def s21 : State := .power 251559 468480 29 2 2
private def z21 : Certificate := (decode 4096 (inflate 138 0x6de96fa3ef4783fce479dc4af649063774f43c4edf2d56cbd698227fbe629f78e031efdbd03705351f239115536cf81165780cfa427eb62305b407218ac434460f2aab60ab3879cce9ef04a27b3e786f802e3be4a3593007d01eb24831755eee92dba152bab18c028d752aa0aaf57b7532efc9f3678f58239664cfa765a78f75ec9cb58e19bb290cc67ce241a16f40d717031d2a37b65637a1eab)).1
private def s22 : State := .scan 251559 468480 31 3
private def z22 : Certificate := (decode 4096 (inflate 127 0x3c3c1b9d0f2e63781aad874378319e31ab240137573c0dd67ae5987b837867c9d13321e706f0d58e977ae0cf91e0c16de03029a8c9eca2363d811580f5731d7c61e956f20cc6747ea878f787aacaf9778b99eb0b31b0cf13dd4db12edd4db3caa660cb8dbda9552b3926747eaa02ace498c3131f7b3d763319b3fde1b679e95914db33198f33d2b18d644ca6daa55)).1
private def s23 : State := .scan 251559 468480 19 3
private def z23 : Certificate := (decode 4096 (inflate 144 0xfb31e2e0888f2518ccf0781e789c4837c03bf6062b3f9fe2e18c683e2a59da94aac29e73787a8d1397cffa5b3fa427ea06ce418bc2fab9be7c78d0c81e078a85eea6c08dd6d1f697ac2e0c5679cca40f09a9e03c074f782513d9f3c03db68432aea77754058b7467973bede3dc821cc303c055a2f6ea6e4a788dea1003067c9cb18edfb1a450b58cc8318ccf46031da56065c7b4859587a9b6ac74e1321983d9b58)).1
private def s24 : State := .scan 799706061 1582155200 193 2
private def z24 : Certificate := (decode 4096 (inflate 95 0x53dffc3ca2633c975cf97e20c01bd7ea061bf3498b3d1d8d2383d106f01cc80d8188a9cdc3d61465e5bd26f1002e70a8637a54aca761e51318731d55990047a14336ac2ccdb900af616bc98f9320606f4a96060a15455931f207b389e0307955850f6a602ac7b182ef24)).1
private def s25 : State := .scan 799706061 1582155200 157 2
private def z25 : Certificate := (decode 4096 (inflate 119 0xe1ac691c1f4818d1672085775fe13de0944f67db1304b20f09884d2c72a842aceb5218a063531f207a715f067d213f5b1181bd2a842c4bedd403025be8fbe54cf2a82ad8bf970c01bd7ea850c00d76821a3a61b60602233ea852a374696c8c070d6f40e10b82feca2bc389cbe7fd2d987a5505775d4c0374f7ff0f2898cf25d730f4215b9c)).1
private def s26 : State := .scan 799706061 1582155200 127 2
private def z26 : Certificate := (decode 4096 (inflate 117 0x1c586472ec5714d52731091e771280eed26c14f6047243ee97497372b87303391f2b926a80c9fc861860b5c11387f5dfb4f15bb0427eb62305b407218ac434460c4a18181e936c15e43a97de8f07f980f5d05720ff2e0d70542951b03a025b2301e0b0de1b28f6d05f37bb98d3ea852a3607404b64603c161bc3657ada0b26f7731dab0b)).1
private def s27 : State := .power 2767149 5153600 17 2 2
private def z27 : Certificate := (decode 4096 (inflate 189 0x3c1837830cf00b851e189fed9df75a0c88aa5a77bb981250354578df6ea028f421ec09b5541801bd606ed2ad4b528b44ecf47a172d618a604b4628799cd8c11983b7a4cb0004b46f0f5580288f52db7a10ab39d0c78f74044f620ca78621b5918452476e854ae438be781ac4008b3025d494044317390018e0ec1b04ac000084980c003a30c38a30a280e431e0659d817f884d0194b8f429806787ca7b2ab129ff3ef36355a152391c2a5d2584f0f8b8a8e634079241c3a12c09b180610add863452d0062500c08e3d6d11f2b176a8076ac2cbb8e)).1
private def s28 : State := .scan 52575831 103072000 89 2
private def z28 : Certificate := (decode 4096 (inflate 77 0x18d907e651fdb2157f837ab83385f91e1ea0af2a6a0c19551849716c33d415bd3500e1e713a3d4156e9eb97eb58e74f78831c4ad5ae485977e4f9a1ee5ab385f9e5acdbc18f85f380ac60018f4ac78ba959312a965cd76)).1
private def s29 : State := .scan 52575831 103072000 67 2
private def z29 : Certificate := (decode 4096 (inflate 126 0x72e8cc1e5dd1a100329418adae17062c8beaef740b82374c60b8e6faa078072d900f3cd9f0283183a63c31e16360360621ee80eb7ddbd0855aa69abc8859b2a06f5fa818636aff908fe76cc03cf09a9e03c074f63119ea0618dabfe42550c7209f447ff87944c742de99e656352edc1e590a0c43a3837934159175f907aa1209f447ff30b240bf8839931dab00)).1
private def s30 : State := .scan 52575831 103072000 59 2
private def z30 : Certificate := (decode 4096 (inflate 132 0x1fd6c460b680c3d055993ee982c3787ed0cca57a9f59c542612630348e15a406456d7278f9993eee6f00d8e836f69ea1209e1e39b288d8f01e0fa03c5c07b606403d4c63a0d8f0194ab9c6fd6dcdb29418ad2507bf67c9e08610fbba6d94a0c569283dfb025921c151c310d880018c001bccf60ac11d4af7536046eb68fb4d85c73aa03c3237c9e3c3101e9e672d0d03faec3e55)).1
private def s31 : State := .scan 998940789 1963521600 73 2
private def z31 : Certificate := (decode 4096 (inflate 110 0xe9e78c683c0367dea51f391e771280eed26c14f67c0ad05903eadde0367fe83d4c9d3c0f14e73a01e0608f0320e3793421625fcfe768519003025be889f2e0ae2ba985c063dc4527313b3d1dbd2682b42ea633c54ef73bcc4600e8173af5d50fcc8069aef00443b70796030c6d5d7ab66401707564ccc3ddf07baf)).1
private def s32 : State := .scan 998940789 1963521600 61 2
private def z32 : Certificate := (decode 4096 (inflate 126 0xe8060470196e83c277321ad4ac0119d1c3181210301a475ec0cac012e01c368b1e9086000008a59e73a6a4a1a193989c303006034fe0f0daa8c24b2f0359e0f8a01c28610a18432b307c537a550594f65e8dfba30ebd66e847b2486ab42a4723854ba4b09e1f17151cc680f2483d066a3e913faee1507f9c8f3b89407769360a7b023921001be05683b87f7958)).1
private def s33 : State := .scan 18979874991 37312064000 67 2
private def z33 : Certificate := (decode 4096 (inflate 130 0x7d4ab4b77b828b41e0f2b9fe2f2b8d86c9703390601ac4603030e694667ffa3e560ad51ee8c8b302bb3f90c30c1d0a7f52ad2ddec3582ea936c15c43a90c25be8fbd1e0ff391e74c2bd92419d55478b81ec63720fd767b60b8e830ca146400c0968de4d05785d4fa07ba6161310b36540d6e7ae68b80f7757cf6dba180e40300c45019764f63612615ec2cac3006bae45af)).1
private def s34 : State := .scan 63644427 123686400 41 2
private def z34 : Certificate := (decode 4096 (inflate 103 0xf2a14a8d81d00f08bc8c0782c3787ed0c30af601682f3bf78e74607aa1209f447ff30ae40fc487a18f0f2e18d709ef2a5594e87539a6500d763152241bee3bde54af47ec830f0a4c498d9c3c522f7c188e70ae877757f199e8c670b2bc86db75cb39e3c2310f56019ea663c3d4ac19758cdab1d)).1
private def s35 : State := .power 2767149 5153600 23 3 2
private def z35 : Certificate := (decode 4096 (inflate 131 0x5dfa84675214188730e2bdc554155ca7ba31d1913a5e10df042e17d767889c7bc7666f4cdb95284cb66de5952c6e109a4c4a2fda7454a0f19b1c3d9f1d2b83d771bb98c5d4aa5da7f2ef096e0659411bc1568bf3b18c7911b94edbc039149cb78e030c5c31abc33c7b27315221b6dae87a4cb6b818c79c18887a4cbab803382f75ec2cac0301d8ed830033d4ac6f9395c1ebb)).1
private def s36 : State := .scan 80247321 154608000 31 2
private def z36 : Certificate := (decode 4096 (inflate 97 0x741fcf9d0e975cc0159e2c323806ee4aa10ac6bd0ffa7b60602233ea852a3607406207b008318c7ebb0f446e50dee9857b0438d227588f85f03d3355acdef138644e3c0f8e96fae314f762ec6ca4472132d6f40d5e0f6ea6532e3afbcd9f0b5dd5cf13d1e954ccf7598f4df02)).1
private def s37 : State := .scan 2327172309 4488785600 31 2
private def z37 : Certificate := (decode 4096 (inflate 129 0x74180329418ad2507bf604b24382a38621b1000318003799ec156f0f39ee40f03c542f7536046eb68f90c30c1d0180c5d533843f6eb0adcee1bd2a55bae873500e1e713a1ec10f34879ed0796eb1c995653a18c53d8379b05d5035598e87158800ec70f5703f3ef198539d50f5703dbabc9eca2b90f5603f64038737ad9aa3d5b355582c060de552c462b06367954df02)).1
private def s38 : State := .power 2767149 5153600 31 1 2
private def z38 : Certificate := (decode 4096 (inflate 137 0x1a7a2c3227fb8117bae31464ae0e1837c08b1d797c3ad7002cdc67b7d859eb56e176bb5d50fa4c4a2f81601be4859c70c5c31ae14a973703dceb06f781aad874378319e31aae405678f47819eeac6f43d587b63e7b1134f6226653bda56e54d8a918e151cd042cac07abfca777eb2409033201c2987515be3d1f7d1ef31debb1857e31a980af4fad89edf6165ab89ee75de87ab7934c6db7a1eab)).1
private def s39 : State := .scan 2767149 5153600 29 3
private def z39 : Certificate := (decode 4096 (inflate 153 0x3741832aa3092e2d863d8239664de3c30e13495ec2cac0777525076355301bcabd72acf117f47de8f07f9c8f3b8947c920c5837bba75729df77cb057954b13128bcd2451d2b29f78e031efdbd03705351e038737ad831478f4aa9e81aedec7e6f87831250c1be005cb8b02d6553e4c8195c56ba956309781ab05617aec674aae5b02f97305acaa5befb1a98deb619f2e6367954cda959b54aa831e96519deb60cdbcde558cdb29e37958df00)).1
private def s40 : State := .scan 2767149 5153600 19 3
private def z40 : Certificate := (decode 4096 (inflate 134 0x6deef20e721eb7943ce00a3b1a4707a20c5d5055e97dba860641e59418650a3200604b46f2682bc2eb66c345a2f7f060de0705705d431360c7564caca7862296387ac5006f2c37a1fe2e43dd16fa56721f2fd4dbb99e077a9617ced3f7c878f1701ed81900f5318e839beb2340fb4d41bc074f5003c1e0783f20f0ef67806c17075215b1ca78c07924358f6129562eea4fd2c77cfa55)).1
private def s41 : State := .scan 96764433381 191441958080 157 2
private def z41 : Certificate := (decode 4096 (inflate 109 0x11397cffa5b3fa427ea06ac418acebe37afd50ad8982580c911560c5715f1981c389cbe7fd2d9fd2121861eba10b82fb750618875fee70a864963346969ea10b0c53025be8fbe54cf089b182330797746840037c77f8008730e2b0930514628f2aff27f07974503037952b031168a70186039f81ad456180633904)).1
private def s42 : State := .scan 6361675551 12471788800 73 2
private def z42 : Certificate := (decode 4096 (inflate 103 0x442cd95037ae832281411095431c827d11780339fced07f9b1540cbbed27879cdcf03d8d59e8ede93415a1753c00221db83cb0186fd79586f5701c3773b867c10f34860d821bdd30af6086fd4203c150678f608588f78ecd14e5acdbc78f85f03da999d7fc715914093000679553c3d2aa79eb24)).1
private def s43 : State := .power 334825029 623589440 19 1 2
private def z43 : Certificate := (decode 4096 (inflate 162 0xebd71b0f4f494f3c22e3d92158debb3dc969fd4dfb7a0ae85fe7c628c8cd1a5b2301e0b0de1b28f63b06681fd7715b9c2a19258cd1a5b2301e0a280c914760c5615cc98e8143063086092c5786615ec0a0880aa47bc7666f43fc5c8d6202191ef35250d8dad4721d36b6e062b3f9fe2c66d52ac7cbac7fc21801e9610fdba8c8cd1a5b2301e0b0de1fb433295e19b5617683607ddd3ac073f9d0e975cc01596348a17063074fa5bb0673f9da08ec11a9546ff305ebb)).1
private def s44 : State := .scan 7700975667 14966146560 37 2
private def z44 : Certificate := (decode 4096 (inflate 112 0xf53eb38a84c24c60691c2b480c8ac5031bf0c4e746c0a2438074631c862cc0aefd2680cde8dd55b094ac9def730a1a0f2b856c4c12c83c2621b6842f5bedd4db0fb70796428310e8e0de4d05645d4c7448751c19ed9396b1c374f762b92657a3f6478c667a31c05783dba83dfb1a45024c4ea80f585a0c78f52c3d8df27)).1
private def s45 : State := .power 334825029 623589440 29 1 2
private def z45 : Certificate := (decode 4096 (inflate 121 0x36f033f65e2faefe606033d4b6d58596e8ec691c1f4818d14323de6a4a180c3d92418beaf77306c10deef960af2a93d8de030c0dd54ae07b75793d9448a1660a41e03037552dd1fa95537b52b781add7ae088ffe61ce874bae61e80c218d751e4626a01c3ea266ad67b750c33a4c4a2e3d8e9b290de0c4607837b79df2ef037879ea56379ef5cab)).1
private def s46 : State := .scan 334825029 623589440 31 3
private def z46 : Certificate := (decode 4096 (inflate 101 0x14118a051919035a8bd71ee4055818784b66de595392a43030af4aa78a437a15951bdbc6f97783d8df0b2b019ec27de4c29d961ec74b7d7067caf56de03029abc06badaf9f78c6ac9003d6addfa163af616ab774de1658850dd55b559832621eac1585ebb1ba01bcab18bab6ab06f590cd58)).1
private def s47 : State := .scan 3683075319 6859484160 19 3
private def z47 : Certificate := (decode 4096 (inflate 114 0x3871870e272f9ff4b67f48486187ae842b02fa546182390add8339fced07f9b1548cee2293989d9e8ede93415a175d3bcd8c78e25698f335647800336a9bcabfc17aec781b60d821bdd30af648574bbbabe6067c2cb2bc3dc837d7abb2c78d17e80de06ac07b7536c0a2caea2afe498d8f0f561e220181bc05638f5e3d4ad6a)).1
private def s48 : State := .power 189 320 11 6 3
private def z48 : Certificate := (decode 4096 (inflate 142 0x63d573b1e28606b8fd2c5d2a3edcf5365223c3d801607a6f85ab9d8cf0306e8e3cf6c74ae67de1fcb4ee9006d86197051b8b0c8e68208d23faec190ad8982590784c43b5055e83ee800977468400ca5062b4947c18be6f77497d50ad898259070c3d60c5d37bb992fd9215ccf573f8f6350cd245c7b0b375220f5d30a1e06ab09bde2107ae9be0474a4506e6f58599e4cab43b7534fd41bb986f76a954d6bb)).1
private def s49 : State := .scan 9230949 17977920 53 2
private def z49 : Certificate := (decode 4096 (inflate 102 0x20f2ca0c3285190f665034d4ca05194beac15954d5eb9d01e0a84820acaa6af37b47067b64e5ac70cc610c89c7800de932adc743d3c626a0173ca97d7030a1abdbb60baa06ab31d0cce9eec76956a3d6c32263787aae511b1ebbe049971ed07b0240301bd6c18b8634f75ec2ccd40ac26dab02)).1
private def s50 : State := .scan 9230949 17977920 41 2
private def z50 : Certificate := (decode 4096 (inflate 125 0x1e9fcff170c6341f152c83c5a2003c920181140641cc15518062cdb3fa5740030604ba21798e0320f0efdc76d11f3103e6478acf16191c8756a5707ae80e699d0c3028362acf4627c094ac89f43a9b02375b47da6c2e39d501e191be4f1e1880f4f276c0bb5a0bc87e370e272f07c9cd1d318af01e0367fe83d4c9d3c0f14e73a01e2e0888f339063874c6358)).1
private def s51 : State := .power 31941 58560 17 2 2
private def z51 : Certificate := (decode 4096 (inflate 101 0x3c88d32890db6d743d265b5c2470e61c8a166f8e9a2653eaecfe430c307429fd4ab4b77b828b41ec729790fdba860673f9d0e975cc0159e28c5d50384366ea6392d2fab3355aae87615e062bb551bc995613a1c47b1763652277b41ec09016d0c1be1666006d59aea932ac8edd4cbd91ebb)).1
private def s52 : State := .scan 14801171931 29584512000 1873 1
private def z52 : Certificate := (decode 4096 (inflate 108 0xd9c8c1800c545a47418f506cc039f8022f2e0c30215b3067b80110b3c7af263f33022c038ac43dcc384d64c15918564c0609b51819bd958000d21003026cc09ce25070e8e43ab3429a519812b855e6394118649011401d18c19d6300243bd9a032476e06000601860030010ebfd54c16db3c5786f58347f95ca)).1
private def s53 : State := .scan 606879 1171200 43 2
private def z53 : Certificate := (decode 4096 (inflate 86 0x2d2788dea100f7932ac26f73787b7dc7bb1631da78c4d402e75ec9d13ab4f762c91d2df5c1aef9e3c2316481286647b9d60eef022d75e7120df7015c0f6ea0f543cbbc00bb7166305791b0f4056e8f9c7a55ae3afdde006fd0b1d7b002db1f6f0b)).1
private def s54 : State := .scan 606879 1171200 31 2
private def z54 : Certificate := (decode 4096 (inflate 112 0x1d1d8186f0fda1994af53eb38a84c24c60691c2b480c8adae4f1f2f29e640f9db0e6f283cb85c153bdd872d407863102ef0069cf1310f03c3d389d6003cf367c9e3e5714d52a17ba9b02375b47da6c2e39d501e191be4f1e1880f43f60ab3ed49e1e0a833fa5bb1ee69db3219f63f5cb665373d88f85f07b242b19f7958)).1
private def s55 : State := .scan 11530701 22311360 41 2
private def z55 : Certificate := (decode 4096 (inflate 111 0x1806125c5c72151e18baa03056b5350720fcca3fa7b61b575e6ba445f89dbe5aad97a55e3c27953bd9e5cf055e2fcedf2e17e4787acc82dee614343a8e0cf6c9cb58e19ed3263d77c9caca7abc2a390e61f0169703318233a0802eeaf1b9e5a8acef5d8dd00c6b1aaabf772a998f73ab6019ea9b63aa99ae631b557b02)).1
private def s56 : State := .scan 219083319 423974400 41 2
private def z56 : Certificate := (decode 4096 (inflate 92 0x3c7eb59300f3c26a780f43e0af6a6af0c60cb742a5606ee4cd64bf3b70bf23ce5aac57748de4f9a1eae415c54d73e7b11f06f4a95a4fd953b2d3cf632756e3d21857b002ddc6361eae4056e7d6c46078f1754055bc878062d6552ca7bbd0161d719867563d57b02)).1
private def s57 : State := .scan 4162583061 8055572160 31 2
private def z57 : Certificate := (decode 4096 (inflate 147 0x3c195596803128060470196e83c277321ad4ac0119d1c3181210301a475ec0cac012e01c368b1e9086000008a59e73a6a4a1a193989c303006034fe0f0daa8c24b2f0359e0e63ed4a7b2ad2af9c794f92e2e390add8f734ed99035d8af6ea32aa3092e2d863d92158aeee63623e17cc85de08c5e337a7947067b64e7aa41e237a84063254ae27ecbc67a559df657da8adcfad88c0f2ef00377e11f7d80219eeac633d9ed76)).1
private def s58 : State := .power 31941 58560 19 2 2
private def z58 : Certificate := (decode 4096 (inflate 213 0x374183661cc6f3b5c75f8bf13b6f58231665498945e69762b89ddcc74044c306fe63bd775adaab06ebd8e9b5dcce7f379dae0a3dcc01e1a7c50011003507032cc6d69810e8e7980063c920229678e42afe180045e560caa98ef200863018006b3c4e19130c63633070364900608e43a1bb983d658123914763fca2bb29febb0f0fcaa6d77379e1723c0f01e781ec683c0367f1e22003cb85c0f079cdc03300f643e17c0f03cf13860686403c943c002ef03a1d07370780e4138603c0f0036f6b1060caa98ef200863018006b3c4e19130c6376db0ecaadbc7f6ea0e15bb0673f9d0e975cf6d0857a9e86663e9556ebb)).1
private def s59 : State := .scan 734643 1405440 29 2
private def z59 : Certificate := (decode 4096 (inflate 89 0x171f1f7478c641564bf3b198dfd89db7bd86aa4330ce8fa76583d762b31ddcc746b8ebf778019b56bc8d87ac9002cdc6bf181e5de16eb7733e993a80ac71e9ebed45638f5e1e1eebd2a97fbe7888db1cf979b9e2d4b37730c3c7a558c5c7b55631d7b0b)).1
private def s60 : State := .power 31941 58560 23 4 2
private def z60 : Certificate := (decode 4096 (inflate 110 0xf1530644e97657ac91b3c63030e13e956f20f12fd040116ee976d55aea80ab18ebe41cc80720fcca3fb35d795c6eee6f4b7032ca08cdab242b25ddd3ac47c2f83d921771c03854700cf585963ae318d1e5cf0f6ebdfcaf18d592007a9941e8837b7a5dba8c3dce9ef6f4be7efb648018b8d37db2c5c6deac165d56f)).1
private def s61 : State := .power 31941 58560 29 1 2
private def z61 : Certificate := (decode 4096 (inflate 97 0xf15e1ee74f7b7a5f3f7d807c419e5553c687115787cec1b6caf5d4aa5849633515ce3d32e3bdbdede176ea0518336a97bbe6f1e3d4ae8f5d8dd78f7553c6e8d95ebac6fb7f7980c0c6b1db1cf979887aa2bec7a626e78b52cddcc03795be4f52b4d76ccc888f7de795ebac6f6c)).1
private def s62 : State := .scan 31941 58560 31 3
private def z62 : Certificate := (decode 4096 (inflate 41 0xde56ba966015e9653cf755379563033af4b2ef3d2b19f1b2a965d4ac033d4cc7b6f2af50aa59ea154b3daac5de55)).1
private def s63 : State := .scan 31941 58560 19 3
private def z63 : Certificate := (decode 4096 (inflate 157 0x15faf060c60043a5c1897182280084f0d814fb3981865f6a956d0573c9feae789ef903d50af8781f3ba503e5078a007b207970b8d9e0fada0d81fd3db05c03cbc33ef4074f0781e0f943c2796171b03c0f1707f6b6aaecab542ff3b8fd74f730bf0f0c69129664318d709e1359215cceeeb6862b081fc27ac28301eb9580fcbc6078f1754055bc8033d5d7579edf6167a99035ddc918bbe79e957724ce8fd55455617cfd31bd6c19b5798657d2c1fb58)).1
private def s64 : State := .scan 1560030381 3039643840 47 2
private def z64 : Certificate := (decode 4096 (inflate 110 0xc11397cffa5b3fa427eb62305b4f52a842adaafd6db0301119f542951b03a03100fc6c35bd0384346ea3c1f35dddc4edc1dbd9935dd38fba3c6320ab25f9d81aeb65d0f11f0be642ef242b25ddcc743501ef600c19e54b9b818e513b065546f2a7c535c7b4c9ca9f15279ca237a881ac18e818937a1eccb7560cd76)).1
private def s65 : State := .scan 102562551 198022400 43 2
private def z65 : Certificate := (decode 4096 (inflate 83 0x6f587515713f654e70a329637952ad2774da64c7aef92327f08fa76583d648e9631d411baa95e0fcbceb0777811e0fced77cf1e1189ac74d1489a1bcaa5bb8b32951b0f4056e8f9c7a55ae3afdde006fd0ed5593a78ba954ac3db676f0b)).1
private def s66 : State := .scan 102562551 198022400 29 2
private def z66 : Certificate := (decode 4096 (inflate 146 0x250f0604d8c030856ec31a296803128060470196e83c277321ad4ac0119d1c3181210301a475ec0cac012e01c368b1e9086000008a59e73a6a4c48de55b4728cacffc20501dda4d829ec08e487dd2e92e6e570ebffd6158297180610c6180e1dda82ca5622f7b985c03cbc31d06ded3d42413c3c736511b1e03c1f4078b80f6c00f3d649682da1f8d103d2adf7433343b2a61754055acf6ea6635c2784d6485bc70ddaa55)).1
private def s67 : State := .scan 1948688469 3772326720 41 2
private def z67 : Certificate := (decode 4096 (inflate 106 0x7ae141f6e0f2c8548b5ebd991e0c1b900af604566bbb99e0170a0fb7076f664d7a55e3c27953bdcedab242ba5ddcc3a765a1d166f4cd67703c46f5080c62f5d52a6a549e119ab0de06bfc7c6a76c36f40dfb74afbcd9f0b5dbbadb096f5bc631a3cb9e1eb00c5acaa594f77a02c33c3d4b28d763d57b02)).1
private def s68 : State := .power 5398029 9901120 19 3 2
private def z68 : Certificate := (decode 4096 (inflate 124 0x3dce9e28ca5f560acaa6b8e6913a58de54bdb80f0f2e146060df002fdc4c6c384b7adf2191155061e558f57b1d36bbaf63092e2e390addd8d55997dd0de28018497171c061be08576bbb99fc7dd4259f043cd20612de2062c72a558cdee6fa765a78f7952f6e03c87510196387abf911b0f57202fdba686755155818f73ab60187a5698954ceb36b5d96ebb)).1
private def s69 : State := .scan 124154667 237626880 31 2
private def z69 : Certificate := (decode 4096 (inflate 88 0xc5b6bb6e0618dab273d5218dbee3cc41f243d1f9dae3da64eec5613bba4b19d0400edf847df6a2aee41bf543c7bc3d667d6c4bf40552b8bd763747eaad4729948eb0f3774dec85579bba6f642abcddd37ae2a97c7d6c58d661e3d2ac3c3d2a98dab00)).1
private def s70 : State := .power 5398029 9901120 23 3 2
private def z70 : Certificate := (decode 4096 (inflate 117 0xf03030ecd868b45d816a82165bebb3c30ebb6e854ac3d057e54860c384d257b027dbb99e7b63a3233515ce3dc6c75e954b6d580161e3871e18289079642aa3e277b751863065ba152b0377266b25f9d866de9a8070f0a63c157f701e460796173c0d5fc88cc3ad7002babd763741c258c3de62bd76789eea21ee5d6fb7df4c6f5b2a2ab)).1
private def s71 : State := .scan 5398029 9901120 29 3
private def z71 : Certificate := (decode 4096 (inflate 98 0x678305146f6f0bb7507351e955c6ee67954b1258cd45aba547eaad5f13db78f15871bb9867b1bedfde6383dae008babcc43d5162dd295582ff7c36c67ab8ddcdebbb8eaf11ac23ccd774db79bd6c0c0cdbcad752ce78de558cdbc7a558f36ab033af4b2ef3d2b19f6433aa966d5)).1
private def s72 : State := .scan 5398029 9901120 19 3
private def z72 : Certificate := (decode 4096 (inflate 136 0x17b80c06086302ffd1065e63d0aa3862b20083d3e8cc08cc1e3206a345e39463018213494343b031c860c001a4000c28400a148e0e00d20300d9240060070ed9c8c1800c545a47418f506cc039f8022f2e0c30215b3067b80110b3c7af263060f60504e5729421fd5ba5fa555baec3ef57735dcd0adcee22922823d7568079c97171c857ef5ef5990f72d3ca9decf2e755415854d7d2b0fa55)).1
private def s73 : State := .scan 17333071119 33465875200 29 2
private def z73 : Certificate := (decode 4096 (inflate 116 0x3a18194f604e40739fbd1ee600f0d3e28008801a838196636b4c087473cc0031e490114b3b0c7b00b447cae5c7faecf018d14323de6a4a1b1b5a8e43a6d6dc0c540f33d82ace1e71e0c1875db742bf7245ccc8f03096f10f52a5cdc3837867c9d13c6a2c3227fb8117bae7b9d60def266854aa10e63c055ae3afbdede188c6d9599c)).1
private def s74 : State := .scan 912266901 1673293760 23 3
private def z74 : Certificate := (decode 4096 (inflate 145 0x1e43c654de552fe3b4d1001eb956f76ea18312b061be005717aee7fb65bc3d67bee3ee8f0f3679560885d5a301831b04358c3d9395d4eee6f762b92658dc03eb76ea6ef73d1ef30debb06b8ef6f780abb92636ff7cf0f7552bd3e76a66d55e9f3b061eeaa9d2a9bd0f604bf410045bb980c6ee2bc3e76db330ce8f3c3de02b13eb6263b65f1f5b0186f2f31e9ebb960de667bc068af75e95ac856019e9663d379557a55)).1
private def s75 : State := .scan 912266901 1673293760 17 3
private def z75 : Certificate := (decode 4096 (inflate 152 0xc6a4603c161a1a6fcd1fc3eee678600debf542b626096032450b831685eee9bc3773b867c90ae577731a5b81965046f055a2fcec3c7ba1abc31b048a3a7ca4506e63781b7a4cd1a1cf478186183e00e5e3182271e0f43d56d3d6b02261837c00bf71064aec70158062d6552c0c5d4b36db5604566f3b5c75f31832dd0a9581bb933578bf3e18aed54616b939aa91ac8d1e0dfcc77aec31181e0de1ec14f4c7de7b6f37a4cb6d2beb4ad5)).1
private def s76 : State := .power 189 320 13 4 3
private def z76 : Certificate := (decode 4096 (inflate 136 0x8c4f47863ded1ec72662548c0c146baa1eae5eb65c6c606bb5d4b780ab1aeeb19b3ef4c096fa3ef9530baa55056cdd65060dcee22922821b69113a5f560abc5f9d8790cb6d7402bd8e95d8eee975b6ba3d8ea1bb4ad0f9dbe418f0fda1994af53eb38a84c24c60691c2b480c8ac5245008fbf8febb01b1d07c5864721d5a95c1eba039a67430c0a0d8ab314914023e5f63eadf4ad0f9d8deab)).1
private def s77 : State := .scan 1037799 1964800 23 2
private def z77 : Certificate := (decode 4096 (inflate 110 0xe8c18d821b423d4a97f70378f72d3cfed31ab242bb9ddcde9af1f74787bc155ecfcfcd78fbae5adee1a78c4d402e74f4a95e8fd941ed70045d5e621ea8b174a8fd540559c93c4f47aef85a2ddd373c560aecf5d81ac6ae4f9d8ce8f1e954e9329b954ae4f5dca1ef0174dd250f780ac8fad83d8cdbcf52ca653d6a)).1
private def s78 : State := .scan 374645439 711257600 23 2
private def z78 : Certificate := (decode 4096 (inflate 103 0xc31d593302eb2fdc4527313b3b0f5d9900d35c785d64c03cf09a9e03c075ee68aef77733f8fba3c6320aaf17b750618d21bf986f5d86e7531e61bd761b9d77a1ecdba5ee7a3d859ab568c0c512d4cb7737afb5172bdcde1eef2f5d50172dd295582ff7c19e5553c686661ea6dbcb33db6dab00)).1
private def s79 : State := .power 54621 98240 19 4 2
private def z79 : Certificate := (decode 4096 (inflate 104 0x1e3c22f819650466d592178bebbc81832b6a2d2f9dae3b5954f9ab73dbc66c6854aeac6300a35d5335807dba8cea50619428c80180f5cd202a9c2fc8f0f50579549e28c8c81ad466d5af2361ea8ab39138afbde1eb53eb6d8d0a61d45caf73787bbcbd75405cb7463af5d4aa7cdd1867b6b1bea2ab)).1
private def s80 : State := .power 54621 98240 23 2 2
private def z80 : Certificate := (decode 4096 (inflate 76 0x3c3df6e554c3c1bcb4c7bbcf4b43eb6d9f5c5707cecf06f2c31ee75581f64567a95818375687cec675eba9a34306bac0f9f3d2c31e8f2b3d4ac3c33af5d4b8c7a3222aa70d0c66cf2b03d763c7a982641e7a965d4ab)).1
private def s81 : State := .scan 54621 98240 23 3
private def z81 : Certificate := (decode 4096 (inflate 23 0x7c3d5c60d0e367a5581dba997633cb0f5336a56eaa58bbcde55)).1
private def s82 : State := .power 15785469 28397120 19 2 2
private def z82 : Certificate := (decode 4096 (inflate 96 0x1e3c5194beac1595528c032575157f27188c91157e35c80b3ecd868b45efe3dcd302a86fc98f0c12b0377266b25f9d87863875ae0059b8cf6fb0b3d7e11818a20dede97cfdf601f13c1bccd6a2cb8d8cf18d57202b3c7af0c1451bc055dc931d2ab9017cdd1867b6b1bea2ab)).1
private def s83 : State := .scan 15785469 28397120 23 3
private def z83 : Certificate := (decode 4096 (inflate 52 0xa3e365707aecf6db6a96066de7a9a2647b707e154b18d3d4b5df6f1edac0f5d8cdb03e76ba9581977963becfd4ac31e8d763d530f537954c6d5)).1
private def s84 : State := .scan 4562000541 8206773440 19 3
private def z84 : Certificate := (decode 4096 (inflate 91 0x5ce80a28de02f5d6c964455f8f7203203187a7de95f1f5b118b78f2271ef1d99828f821fa9063da64cf52a6254b188c0c1bf982f5d8787aef2a95d9ebb3db1d7a5667aec795c55a9f6500300cdb6d52c030de5647aec63b72aa0c7aeb03b7532ec6f6d59e55)).1
private def s85 : State := .power 189 320 17 4 3
private def z85 : Certificate := (decode 4096 (inflate 92 0x6f1e06ebd2aaf4ac777633d860c89d2fed2292160bebb1ee5a1df691490b05f5d865dfa840782a0de82afee03170c6b85ec2c63a1d2bb1c058ba547eaad5f198e85bd6f0bec83d772a9f3568c911b3f08f1e95566eebdbd4accf5dca2b074e34893299754059eab)).1
private def s86 : State := .power 3591 6400 23 1 2
private def z86 : Certificate := (decode 4096 (inflate 18 0xe987badd54c75eedcac3c6f335d4b1779bcf4ab)).1
private def s87 : State := .scan 1296351 2316800 23 3
private def z87 : Certificate := (decode 4096 (inflate 25 0x363af76e561ebb5de5b6db54c0de66b9d56375e9551e7b3d9e958f5)).1
private def s88 : State := .power 189 320 19 4 3
private def z88 : Certificate := (decode 4096 (inflate 31 0xf1e2ea6f2b07a6176379561e7a96daabd431e98ebddb9587aef2caf4ac3d76ba96eab)).1
private def s89 : State := .power 189 320 19 1 3
private def z89 : Certificate := (decode 4096 (inflate 28 0x17b1dd63c63eddd67b3d2b036d95e3d4ccf7552cc3c6f333d4b0f52b1f0f4ab)).1
private def s90 : State := .scan 189 320 11 4
private def z90 : Certificate := (decode 4096 (inflate 136 0x3bf1bafe36bf96b9f1e446e5f5b1182da0390c5621a2306250c0c018600159e8c24c7418b1823d076f4ce52ed1fe7c1cbf6ac75b33205bf4ed4879bf4d6bb18a4dfa5c3fa607ecf3f958cafc73bc1fcb361d9b0d168bdfc7b9a2fb7d763318bbf55a980b36873dbed455637cbc83bcbd807c663a16f5bc2f979887a02f9d6b79e6cf2a9e2643306bb1bc7a599edb6d580169fa637a999f255)).1
private def s91 : State := .scan 189 320 9 4
private def z91 : Certificate := (decode 4096 (inflate 1 0x7d)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s91.Closed := by
  have h0 :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 :=
    checkCertificate_sound z1 s1 [s0] ⟨h0,True.intro⟩ (by decide +kernel)
  have h2 :=
    checkCertificate_sound z2 s2 [s1] ⟨h1,True.intro⟩ (by decide +kernel)
  have h3 :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 :=
    checkCertificate_sound z4 s4 [s3] ⟨h3,True.intro⟩ (by decide +kernel)
  have h5 :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [s6] ⟨h6,True.intro⟩ (by decide +kernel)
  have h8 :=
    checkCertificate_sound z8 s8 [] True.intro (by decide +kernel)
  have h9 :=
    checkCertificate_sound z9 s9 [s8] ⟨h8,True.intro⟩ (by decide +kernel)
  have h10 :=
    checkCertificate_sound z10 s10 [] True.intro (by decide +kernel)
  have h11 :=
    checkCertificate_sound z11 s11 [] True.intro (by decide +kernel)
  have h12 :=
    checkCertificate_sound z12 s12 [] True.intro (by decide +kernel)
  have h13 :=
    checkCertificate_sound z13 s13 [s12,s11,s10,s5,s7,s9,s2,s4] ⟨h12,⟨h11,⟨h10,⟨h5,⟨h7,⟨h9,⟨h2,⟨h4,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h14 :=
    checkCertificate_sound z14 s14 [] True.intro (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [s14] ⟨h14,True.intro⟩ (by decide +kernel)
  have h16 :=
    checkCertificate_sound z16 s16 [s15] ⟨h15,True.intro⟩ (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [] True.intro (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [] True.intro (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [s19] ⟨h19,True.intro⟩ (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [] True.intro (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [] True.intro (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [s22,s21,s18,s20] ⟨h22,⟨h21,⟨h18,⟨h20,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [] True.intro (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [s24] ⟨h24,True.intro⟩ (by decide +kernel)
  have h26 :=
    checkCertificate_sound z26 s26 [s25] ⟨h25,True.intro⟩ (by decide +kernel)
  have h27 :=
    checkCertificate_sound z27 s27 [s26] ⟨h26,True.intro⟩ (by decide +kernel)
  have h28 :=
    checkCertificate_sound z28 s28 [] True.intro (by decide +kernel)
  have h29 :=
    checkCertificate_sound z29 s29 [s28] ⟨h28,True.intro⟩ (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [s31] ⟨h31,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z39 s39 [s38,s36,s37] ⟨h38,⟨h36,⟨h37,True.intro⟩⟩⟩ (by decide +kernel)
  have h40 :=
    checkCertificate_sound z40 s40 [s39,s34,s35,s30,s32,s33] ⟨h39,⟨h34,⟨h35,⟨h30,⟨h32,⟨h33,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h41 :=
    checkCertificate_sound z41 s41 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z47 s47 [] True.intro (by decide +kernel)
  have h48 :=
    checkCertificate_sound z48 s48 [s46,s45,s44,s43,s41,s47] ⟨h46,⟨h45,⟨h44,⟨h43,⟨h41,⟨h47,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h49 :=
    checkCertificate_sound z49 s49 [] True.intro (by decide +kernel)
  have h50 :=
    checkCertificate_sound z50 s50 [s49] ⟨h49,True.intro⟩ (by decide +kernel)
  have h51 :=
    checkCertificate_sound z51 s51 [s50] ⟨h50,True.intro⟩ (by decide +kernel)
  have h52 :=
    checkCertificate_sound z52 s52 [] True.intro (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [s53] ⟨h53,True.intro⟩ (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [] True.intro (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [] True.intro (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [s55,s56,s57] ⟨h55,⟨h56,⟨h57,True.intro⟩⟩⟩ (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [] True.intro (by decide +kernel)
  have h60 :=
    checkCertificate_sound z60 s60 [] True.intro (by decide +kernel)
  have h61 :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 :=
    checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)
  have h63 :=
    checkCertificate_sound z63 s63 [s62,s61,s59,s60,s54,s52,s58] ⟨h62,⟨h61,⟨h59,⟨h60,⟨h54,⟨h52,⟨h58,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h64 :=
    checkCertificate_sound z64 s64 [] True.intro (by decide +kernel)
  have h65 :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 :=
    checkCertificate_sound z66 s66 [s65] ⟨h65,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z72 s72 [s71,s69,s70,s66,s67,s68] ⟨h71,⟨h69,⟨h70,⟨h66,⟨h67,⟨h68,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h73 :=
    checkCertificate_sound z73 s73 [] True.intro (by decide +kernel)
  have h74 :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 :=
    checkCertificate_sound z75 s75 [s74,s73] ⟨h74,⟨h73,True.intro⟩⟩ (by decide +kernel)
  have h76 :=
    checkCertificate_sound z76 s76 [s72,s64,s75] ⟨h72,⟨h64,⟨h75,True.intro⟩⟩⟩ (by decide +kernel)
  have h77 :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 :=
    checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)
  have h80 :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 :=
    checkCertificate_sound z81 s81 [s80] ⟨h80,True.intro⟩ (by decide +kernel)
  have h82 :=
    checkCertificate_sound z82 s82 [] True.intro (by decide +kernel)
  have h83 :=
    checkCertificate_sound z83 s83 [] True.intro (by decide +kernel)
  have h84 :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 :=
    checkCertificate_sound z85 s85 [s83,s82,s84] ⟨h83,⟨h82,⟨h84,True.intro⟩⟩⟩ (by decide +kernel)
  have h86 :=
    checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)
  have h87 :=
    checkCertificate_sound z87 s87 [] True.intro (by decide +kernel)
  have h88 :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 :=
    checkCertificate_sound z89 s89 [s86,s87,s88] ⟨h86,⟨h87,⟨h88,True.intro⟩⟩⟩ (by decide +kernel)
  have h90 :=
    checkCertificate_sound z90 s90 [s89,s81,s77,s78,s79,s85,s63,s51,s76,s13,s23,s16,s17,s40,s27,s48] ⟨h89,⟨h81,⟨h77,⟨h78,⟨h79,⟨h85,⟨h63,⟨h51,⟨h76,⟨h13,⟨h23,⟨h16,⟨h17,⟨h40,⟨h27,⟨h48,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h91 :=
    checkCertificate_sound z91 s91 [s90] ⟨h90,True.intro⟩ (by decide +kernel)
  exact h91

private theorem close0 : (State.scan 189 320 9 4).Closed := allRoots


end OddWeirdThreeSevenPrimeSevenCertificateArithmetic

private theorem sameNumbers {oldN : List (ℕ×ℕ) → ℕ}
    (step : ∀ x xs, oldN (x::xs) = x.1^x.2*oldN xs) (empty : oldN [] = 1)
    (xs : List (ℕ×ℕ)) : oldN xs = OddWeirdThreeSevenPrimeSevenCertificateCoordinates.number xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => rw [step,OddWeirdThreeSevenPrimeSevenCertificateCoordinates.number_cons,ih]

private theorem sameDivisorSums {oldS : List (ℕ×ℕ) → ℕ}
    (appendEq : ∀ xs ys, oldS (xs++ys) = oldS xs * oldS ys) (empty : oldS [] = 1)
    (one : ∀ x, oldS [x] = OddWeirdThreeSevenPrimeSevenCertificateCoordinates.divisorSum [x])
    (xs : List (ℕ×ℕ)) : oldS xs = OddWeirdThreeSevenPrimeSevenCertificateCoordinates.divisorSum xs := by
  induction xs with
  | nil => exact empty
  | cons x xs ih =>
    calc
      oldS (x::xs) = oldS [x]*oldS xs := appendEq [x] xs
      _ = OddWeirdThreeSevenPrimeSevenCertificateCoordinates.divisorSum [x] *
          OddWeirdThreeSevenPrimeSevenCertificateCoordinates.divisorSum xs := by rw [one,ih]
      _ = _ := (OddWeirdThreeSevenPrimeSevenCertificateCoordinates.divisorSum_append [x] xs).symm

private theorem sameTerminalSums {oldS : ℕ → ℕ → ℕ}
    (step : ∀ p e, oldS p (e+1) = p*oldS p e+1) (empty : ∀ p, oldS p 0 = 1)
    (p e : ℕ) : oldS p e = OddWeirdThreeSevenPrimeSevenCertificateTerminal.powerSum p e := by
  induction e with
  | zero => exact empty p
  | succ e ih => rw [step,OddWeirdThreeSevenPrimeSevenCertificateTerminal.powerSum_succ_mul,ih]

private theorem transport (h : (OddWeirdThreeSevenPrimeSevenCertificateArithmetic.State.scan 189 320 9 4).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  change OddWeirdThreeSevenPrimeSevenCertificateArithmetic.Search 189 320 9 4 at h
  have run := h
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeSevenPrimeSevenCertificateCoordinates.TailFits 9 (xs ++ [(q,e)]) := by
    generalize hp : (9:ℕ) = p at fits ⊢
    generalize ht : xs ++ [(q,e)] = factors at fits ⊢
    clear hp ht
    induction factors generalizing p with
    | nil => trivial
    | cons head rest ih =>
      rcases head with ⟨r,k⟩
      rcases fits with ⟨lower,large,prime,odd,pos,tail⟩
      exact ⟨lower,large,prime,odd,pos,ih _ tail⟩
  have numberEq := sameNumbers OddWeirdThreeSevenPrimeSevenSplitCoordinates.number_cons (by rfl) xs
  have coordinateSumEq (p a : ℕ) := (OddWeirdThreeSevenPrimeSevenSplitCoordinates.powerSum_eq_sum p a).trans
    (OddWeirdThreeSevenPrimeSevenCertificateCoordinates.powerSum_eq_sum p a).symm
  have divisorEq := sameDivisorSums OddWeirdThreeSevenPrimeSevenSplitCoordinates.divisorSum_append (by rfl) (by
    rintro ⟨p,a⟩
    exact congrArg (fun s : ℕ => s*1) (coordinateSumEq p a)) xs
  have terminalEq := sameTerminalSums OddWeirdThreeSevenPrimeSevenSplitTerminal.powerSum_succ_mul (by intro p; rfl) q e
  have threeSum : OddWeirdThreeSevenPrimeSevenCertificateCoordinates.powerSum 3 3 = 40 := by decide +kernel
  have sevenSum : OddWeirdThreeSevenPrimeSevenCertificateCoordinates.powerSum 7 1 = 8 := by decide +kernel
  obtain ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩ := candidate
  simp only [numberEq,divisorEq,terminalEq,coordinateSumEq,threeSum,sevenSum,
    (by decide : (3:ℕ)^3=27),(by decide : (27:ℕ)*7=189),(by decide : (40:ℕ)*8=320)]
    at noSubset lo deficient primeEq size positive small
  exact run xs hlen q e hexp localFits ⟨noSubset,lo,deficient,primeEq,size,positive,small⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact transport OddWeirdThreeSevenPrimeSevenCertificateArithmetic.close0
