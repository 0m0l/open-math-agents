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
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0x55555555555555555555555555555555,16), (0xc18,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x1830,2), (0xc60,2), (0x3060,2), (0xaaaaaa,3), (0x555555,3), (0x1860,2), (0x618,2)],
  #[(0x630,2), (0xc61,2), (0x3180,2), (0x1863,2), (0x8630,2), (0xc183,2), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0x18c,2), (0xc0c,2), (0x618c,2), (0x5555555555,5), (0x60c,2), (0xc618,2), (0x6183,2), (0x3186,2), (0xc18c,2)],
  #[(0xc306,2), (0xc063,2), (0xc060,2), (0x79ef,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0xc603,2), (0x3183,2), (0x1bd5,2), (0x603,2), (0xc186,2), (0xaaaaaaaaaaaaaa,7), (0x61830,3), (0x180,2), (0xaaaaaaaaaa,5), (0x55555555555555,7), (0xdea,2)],
  #[(0xc3,2), (0xc180,2), (0x3030,2), (0x183,2), (0xc181,2), (0xfbb3,2), (0x60c18,3), (0x555555555555,6), (0x7aaaaa,3), (0x63018,3), (0xc60c,2), (0x30c61,3), (0x3063,2), (0xc79e,2), (0xe7bc,2), (0xc318,2)],
  #[(0xf3de,2), (0xc030,2), (0x7bcf,2), (0x3cf7,2), (0x618c3,3), (0x1860c0,3), (0x7eec,2), (0xf55555,3), (0xf3c7,2), (0xfbb0,2), (0x3de3,2), (0x7bd5,2), (0x3c78,2), (0x79e3,2), (0xc03,2), (0x186,2)],
  #[(0xeaaaaa,3), (0xfdd8,2), (0xf555,2), (0x30c618,3), (0x30c18,3), (0xe78f,2), (0x18630,3), (0x180c60,3), (0xfdd9,2), (0x7aaa,2), (0x63060,3), (0x60,2), (0xcf1e,2), (0x6181,2), (0xcf78,2), (0xf766,2)],
  #[(0x3f76,2), (0xf1ef,2), (0x6f55,2), (0xaaaaab,3), (0xc0c3,2), (0xaaaaaaaaaaaaaaaaab,9), (0x60c60,3), (0x180c61,3), (0xc3186,3), (0xf760,2), (0xf79e,2), (0xf3d5,2), (0xaaaaaaaaab,5), (0xc6031830,4), (0x18630c,3), (0x181,2)],
  #[(0xc18630,3), (0xf555555555,5), (0xc1831830,4), (0xc1bd,2), (0x3de7,2), (0x318060,3), (0xeecc,2), (0xf1e3,2), (0x7bc,2), (0x3de0,2), (0x618c30,3), (0xc7bc,2), (0x318630,3), (0x8030,2), (0x55555555555555555555555555,13), (0xaaab,2)],
  #[(0xc31860,4), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,64), (0x183063,3), (0xbf76,2), (0x1e78,2), (0xdd98,2), (0x3c7b,2), (0xbeec,2), (0x600,2), (0x3060c,3), (0xf78f,2), (0xf763,2), (0xfeec,2), (0x6183180,4), (0xf767,2), (0xaaaaaaaaaaaaaaaaaaaaaaaa,12)],
  #[(0x6f5555,3), (0xdeaaaa,3), (0x6183063,4), (0xc0c18,3), (0x7aaaaaaa,4), (0x5bd5,2), (0x3d5555,3), (0x30c6180,4), (0x18c063,3), (0xf5555555,4), (0xc1860c0c,4), (0xfbb1,2), (0x8dea,2), (0x618303,3), (0x79e0,2), (0x555555555555555555555555555555555555555555555555,24)],
  #[(0x83de,2), (0xc603183,4), (0x79e,2), (0xc3cf,2), (0x18630c18,4), (0xbd55,2), (0x7bc79e,3), (0xf1e1,2), (0x7dd8,2), (0x6183,3), (0xc3063,3), (0xc31860,3), (0xc78f,2), (0x879e,2), (0x3def,2), (0xc60c18,3)],
  #[(0xde0f,2), (0x6060,2), (0x1e7bcf,3), (0x1800,2), (0x1fbb,2), (0xbd5555,3), (0xdeaa,2), (0x7aaaaaaaaaaa,6), (0x30c0,2), (0x3cf79e,3), (0x3cf78f,3), (0x306060,3), (0x63018c318,5), (0xc06060,3), (0xdd9e,2), (0x79ea,2)],
  #[(0x78f0,2), (0x79ef3c,3), (0xc19e,2), (0x180c618c,4), (0x5f76,2), (0xc1830c18,4), (0xc6183,3), (0x618186,3), (0x1e3c,2), (0x7dd9,2), (0x30c6183,4), (0xc3060c60,4), (0xeecf,2), (0xc60180,3), (0x180c0c,3), (0x3fbb,2)],
  #[(0xdeaaaaaa,4), (0x6300,2), (0xf1e7,2), (0x7f76,2), (0x6f5,2), (0xc60c3060,4), (0xc18c063,4), (0x180c18,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,64), (0xbd55555555,5), (0xc1ef,2), (0x6f55555555,5), (0x18c318060,5), (0xc18186,3), (0xd555,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,15)],
  #[(0xc01860,3), (0xdd83,2), (0xc3063018,5), (0xc1818630,4), (0x37aaaa,3), (0x3eec,2), (0x19ea,2), (0x37aa,2), (0x3018c,3), (0xc6,2), (0xc18183,3), (0x1f76,2), (0x618c300,4), (0x3180c618,4), (0x3180c0,3), (0xbd555555,4)],
  #[(0x1860c603183,6), (0x18186,3), (0x30603,3), (0xeec3,2), (0xc6030,3), (0x61bd5,3), (0xf783de,3), (0x18,2), (0x30c,2), (0x79ef3de7,4), (0xf55555555555,6), (0x3018,2), (0x33d5,2), (0xf1e7bc,3), (0x60c3060,4), (0x1ef0,2)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 16290206163 31982597400 61 2
private def z0 : Certificate := (decode 4096 (inflate 116 0x1c26a60687d16250783c9a675a9fca21d1faa7380d36d8b0ff12c607b6452f80c2248ab1d3fcec3c78a0501199e4cecd3f0655981090c4800c3d81418ae4ba49823f10e6c667933b34fc181e842bc4f6994d65761fc2d5ee70d4863186c0d5007b2cd9a861814dd81e0611d9ce460afaac3bfee67b18c00c787ba018d472b1e2a504)).1
private def s1 : State := .scan 600471333 1175020800 59 2
private def z1 : Certificate := (decode 4096 (inflate 122 0x225199e4cecd3f0655981090c4826c60c8c0e10b12fb7536c743af0f148479e07b3e0780d9f4dd80f6fc5661d258da1c977031db821839e3037975bebb18d54f14a9ee1bb579a5c0208596faec1eb59ae787961bc1e2908fdfd9556f78cdabc515063d608a59a81bf37d8f8186f2a5bd80c2e15e3dd0d301ec0936cfcf0f1e2ea862b1ee807a958df2e)).1
private def s2 : State := .scan 716691591 1395337200 41 2
private def z2 : Certificate := (decode 4096 (inflate 114 0x2e0bd4626531e8c270528b35c019108a86257fb0c64f71298780e58638bfb8306f86c1a2c833faec6e9e1e06d9f9e1e5de2f096f415a5584306357aa00af66e5f4faec66cfe0e8af36a952dec16f8a473f1fa2b89eec63d1f07443d9b9613ebb0619d1e0f1ecf9e1b76c56178068c47b3266e0500f7d055830f123801651f37)).1
private def s3 : State := .scan 19370043 36719400 41 3
private def z3 : Certificate := (decode 4096 (inflate 88 0x1b7a271784c57860f2ac10b40fbb1e00d4487030606f9b95c4f7631d33f2836ac08acc7773051ae3ae6ca97023451a13ddcc965194dd1c34b033679551e66fd26d861e87e686f035603dba9be174a03153d2ac628f3d2b332661e0627aaa6f2ce9700)).1
private def s4 : State := .scan 2343775203 4443074760 31 3
private def z4 : Certificate := (decode 4096 (inflate 131 0x1ef58781849b25dcd2300df7e2b30e6b3a9e45e1315e183e1b044ed24de0cf8648f56555e391e0f1e5e80de6862c18cf59716fcb23a644cf4ad17e159e3d9f0c31ac67acdcace77747cf1231eb86facf9b9613ebb95f915a8f6ea6f843cdce64cebd8d15836c38d8c3c71c1ec68d94685482887a81ad2c018a2f41806f2b5c4b2bcb349ab2b061b57de661e0057a567aa6dab0d)).1
private def s5 : State := .scan 6931197 13351680 33 2
private def z5 : Certificate := (decode 4096 (inflate 90 0x2890ed545c303782ac30742cf0f2c3783c5ae5c560bddbf280a42f03d6b9736692de84d4d860796ab51edd4dd73659e1ec68acc7bb18cf030f1b7a06ad07b751ae3ae6ca97023451abd48d6dae04c19acf5e355869ba6a06bccfe8e5633185d8de3d2ce970d)).1
private def s6 : State := .scan 223587 417240 37 3
private def z6 : Certificate := (decode 4096 (inflate 122 0x66c618bbc3c7bc8abb88787bc0560defed2e009b77335c61efed1cb987b0c00cc1977878f7738015d5ebb19b7b743da82adaf856f5299f4b8032eed5cfee518af730a3c3d523319878cd752a958315e1e1ef7f33b7500de55f9d9830b12cddcc61e52caab377335c77ba91599ebb079651e3d2aa6daa66183d536d5431e99aea660cdac636f2aff962)).1
private def s7 : State := .scan 223587 417240 23 3
private def z7 : Certificate := (decode 4096 (inflate 171 0x19fde56f3c0c10b9d4da2b0ab3a0e200cfe418b683c63c5c1fc7ecd4f0375e5abc51597ca9568bb4c6463a52b39eec63078f67cf0878c51f2e74d24de1ed91e0c12f96b12a20c97aa9661e96aad8edd4ca61ee8c9ce6a3df195c280606a9419d27f5d87b4392ee44e5f8f7074e20c1752a95e2fc2b1b650ed507a036c69da64144ca2dac063605c320563781a969efd265377b8f78a2b2f952b45edd403027e6f86b266a18a46b460c6b8a469319a2f415603af8f20f622b1be1a56331f98fde)).1
private def s8 : State := .scan 10920212667 21657462360 199 2
private def z8 : Certificate := (decode 4096 (inflate 118 0x35707e3626175d405b7c6c0993024117adb7bbf085688ea20387c8ad00098b1a130b9043eaf2683c4e9df8cce7cb607a4830610b8fc4e5953f95178b0e3044bab90cf969deee904cecd3f0655981090c4826c60b27a00c3782c21610930494300cab30212189046e4f02821850060b400262c6848c6a10556622400098b1ae261407532b06)).1
private def s9 : State := .scan 10920212667 21657462360 149 2
private def z9 : Certificate := (decode 4096 (inflate 115 0x3c07669147e13cd6360801209400ede8387c26c95bfe4df3e7907d261d1df4802170b9d4da2b0ab3a0e200cddcc83109aea0e3030944e2072455a39fe76a7c623df195c2be5669147e13cd6360801209400ede8387c26c80031b5605048b234febb83c4a3e308dc43d52bdc4862f45d58621d1df4802170b9d65a2c730ffccfb37)).1
private def s10 : State := .scan 869082669 1693091520 43 2
private def z10 : Certificate := (decode 4096 (inflate 132 0xb9d3cf360702841ee453586c3f44423b973071e9db398c564f162bb4718f0a0c722515884640d8083f18060697c0e10ab72d611e0619b033d6d8e81bcf055d60cc314f037a06b4c19bf83a2bce283dbf82b8aa21889f19ab0d2f27d7633d1f0745ae9b9594eee9fbc28142001853d0181ac6c06f0cb8f47c107c68acc777489819159d33f3035831f5b408633031232a958df37)).1
private def s11 : State := .scan 1095799887 2116364400 31 2
private def z11 : Certificate := (decode 4096 (inflate 112 0xd100d8fa0e05deb9843c6860f13a700e310b0c302373698b3e01162cb1f36e0b6c777806a7e66085c07dd87961bc1e2908f3c0f67c0fca415ed589f5a8075c781e22a7a952ac175f78a06291cfc49e345e4faec62e19f5a8075c80c0d73603c5235b40b8a466a1e06b8ebd6b8019a1ec780acc3c7b63c0560f633af72b02)).1
private def s12 : State := .power 37786203 70545480 31 1 2
private def z12 : Certificate := (decode 4096 (inflate 121 0x3c1ba7afe3177e787961bc7019f044ad258d44876a83d01b634ebef3ae6cb3dfa3a51861d530f6583350f46c63a52b1bc7b0247dbbe006f34a9564bafd028401aa9e294c75ec10fd46a46b6807807edd5e8f6ea6f351e1bc0d588f6ea3e99f9b608f1678a46b681712d6d019401e5ae00fb774f7a49eb19ddba8f01f50add2552b5c6cfacade18ab)).1
private def s13 : State := .scan 37786203 70545480 37 3
private def z13 : Certificate := (decode 4096 (inflate 70 0x75e93030c6d5801aa92c741d6562ea552cf754a67c34f5353c62ae9632bb7579a6b5c00e535d66fd54aca919d7818f3abd3e7618b8dbd522df97a858b5e54cc0fcaa1d58de560c5d4c75e959eb62)).1
private def s14 : State := .scan 37786203 70545480 23 3
private def z14 : Certificate := (decode 4096 (inflate 123 0x51ae74187b4ebd754315feb1ba7a9929d0e4a2f1237c360867a35bbe006f34a95e2f6ea1a890ed50051b50b62ced21889c46facf9b9ca8d0b33ca95feb33a0e2f0b6353e30069462665c70048b31f4ca41610b163d611eeb23b750e8f06d561abcabca7ad0a0c5122127bf1d39e3c3030edd4f850c57b2e3b51aeec09ff915806f3b3e34673f33d8fde)).1
private def s15 : State := .scan 6385868307 11922218040 31 3
private def z15 : Certificate := (decode 4096 (inflate 111 0x46cc60c00ed4b25f5d8f28ac3b70f63474a342d8d992c5a9e71caa4840c3d823e6930b8c8de18af47e168b3fed9928c6fc23c1e6c693c094349184ebc8af6f9db743da837716c0b9955794bcac35060384b1a5f015ef25028c89ce1aaf73787ba5b539527594b2ad88b109b11599ebb00af4acf52caf07a636aaf72a55)).1
private def s16 : State := .scan 6385868307 11922218040 23 3
private def z16 : Certificate := (decode 4096 (inflate 133 0x14db400262c684c2e410fabc9a0f13a77e1eb2e831f43eeeae0f0df6ef87d65c570bbbb841e0c6ac183037cdcb49f5d8f18c3363a06291c1ec68d9460cb8ec913ca2b5d50356fac7ae14042e3d93187765157907b2c9541e9573e670fbb98e8143687251718a06a105579bdba81460c74a61a331879438a300306780c0d7360aa49e0064a331d02838564558c6a1e94b0375bcb5be55)).1
private def s17 : State := .scan 382347 699960 29 3
private def z17 : Certificate := (decode 4096 (inflate 51 0x1edbd866f5fccfe1d71553d523342f6cbed4586b2bee4af0f16a80b66d2315e95a845533508aa675ea6fbc9be12dd54c75e958c6cd763d4acf5)).1
private def s18 : State := .power 1323 2280 17 2 3
private def z18 : Certificate := (decode 4096 (inflate 107 0x1e578f084d88accf5d80738b7552cc30f5c826e40f01bacf50603795d9ebb9c2cc660f07d88ccf147879ef016ce2d9fbf563defe336db651e7b1badd54debf8dd00de1e791591ff8648f5055f60cdfc0a050802ef8d1584eee63af5c75eb5c00cd4963429873872d7c62e36f548f9499399a8e563318dd4ab)).1
private def s19 : State := .scan 1323 2280 11 4
private def z19 : Certificate := (decode 4096 (inflate 163 0x1d18f030378183747c1c3061beb3e00576bbbb567a82ad792a77d2a9878567819f58763b1df4b5e4a30f0f741d9af80ce50601947821e79e0cfdf17db41b4445d52d82b23a7f0c945c6281a84156783848c23e30c6b7a5aab88a05d56573b7536c740bf954b6d40cdbc78d3a323de28acbe54ab45da4c1198f0024031a840d7b600c48ac913ca2b3f91a2caddea97a3986eccd73af47eaa598f308f7403fa18ad37b7536d7752b2bcfd2aa65e67973ab0f4b30f5892a55)).1
private def s20 : State := .scan 245814723 491520000 7501 1
private def z20 : Certificate := (decode 4096 (inflate 108 0x9401a313c8bd522461bed3c1800dc4a61e038780e61b3fc0020e30a756f5603035bd074e0c62000c085302590b1841d860399e231129034b019399000212c0b74cc00c0004898121006a4310f01e200030c9c45012801803dd13004c613b8904dbfcc06043c00614018e6618a743a6600adb0c1f028345b0381)).1
private def s21 : State := .scan 245814723 491520000 6029 1
private def z21 : Certificate := (decode 4096 (inflate 106 0x36320004562e06b7a024a03004880063c9ec40733ad0c2150bf54ce1260ded6d81170057500c0fb86261d794802640cadd9a139894000c2808b8024a1806002a61899c401800604800000b6c54070f03463f12c300c0010b0c44806030075c070adec8000006055eaf10964b20f2c83b031adfcfc5b0381)).1
private def s22 : State := .scan 245814723 491520000 4563 1
private def z22 : Certificate := (decode 4096 (inflate 109 0xc003022bf78bcf2371b01801811030a023000b442a1c0c004b2626083d3a8b318e626791700302654fa7424c0c00042c19320c0631153fbd9a6c03966e0010930302e10731e220ec3fbb0c013a18002135d40300000c004eaf81801c3fae008cecc07189b427558d6356d8003a756c010998000fb2e8345b0381)).1
private def s23 : State := .scan 1935549 3840000 269 2
private def z23 : Certificate := (decode 4096 (inflate 114 0x373d780632f0b8f64c61dd9406329085637a8683607040e8fbc69dc73d1e0f1e0f03de4610ab0f1ed82e0dc80d8fa0e05deb9843c5661131605ba6717dde686037842cc303cd13cd81c0a107b914dd183c7b064055981090c4826c6067c0a0859403cd8c78078781f4d61b1d7b2e2cb8018781ed547b0d2b0303cf367c032b04)).1
private def s24 : State := .scan 1935549 3840000 211 2
private def z24 : Certificate := (decode 4096 (inflate 144 0xab30213712b34719a3cf5307b5507f234ee743e801e78a46b5e6c0783cd875cbc005c6c171b3cab163a87ddcc07833ef2f00f1ed875b90c1e139d8c4e7351ef8c3ff97e83220febb185c0313b5ec68acc1c637a8683607040e8fbc69dc73d1e0f1e0f03df6b08f0a01e03d84cce7cacc1c6584028f0f52abc3cab3021218904d8c164f44433b5982c2158c14787bfa06c041f8d8985d7501250c3d66f06330f0fb2e)).1
private def s25 : State := .scan 1935549 3840000 173 2
private def z25 : Certificate := (decode 4096 (inflate 131 0x483d964aa4426733ad42f5fd190c1e259db7a018115c9980c37d0c6f0181e80c2248ab6d3fcec63d803377738695cd38c67d3587aca61e5c2e0fb0f34f3e780f078f0a4205de00e01e2c21e0787a953d780f03cf39ec06072455b51fe763c182430793c09247f5d8cd8fa0e05deb9843c5e7154ce083c1e3c1e3c5c07b607203d8663a0f5878e92f5d50c922ad88ff3b01dab02)).1
private def s26 : State := .scan 1935549 3840000 157 2
private def z26 : Certificate := (decode 4096 (inflate 150 0x299610f50d02e0b5619814843a0d86c170b8e7bc8783cd80781e03cf03d9f07806cfcf6e4007970b81e14847806aa1ee403f0dda0f03cf14a606cb903cdfc33b0b423d45e07b607203d8663a0f5878fe83ef1776f688783c0f0781e0fe43c3a5ad01b05c07bed5e5e1b200cf9e0036783c0fada603e98f0b5c373f162fbde92c38c42c30c08dcda63728cfa216c6a7c600d28c4ccb8e0091663e9ecbd4c0076f5ee7e2c5c3bcd43f00)).1
private def s27 : State := .scan 698733189 1390080000 409 2
private def z27 : Certificate := (decode 4096 (inflate 99 0x18e2f45d58621d1df4802170b9d4da2b0ab3a0c0c37efc21572c31caea60687d16250783c9a675a9fca031dbcf96215208b8c2313298f461382945998f0c842b2161887477d20085c2e7536db42161418c42c30c08dcd98287c7ac1810b0c3023736db416412c8d81ae2800f33cab06)).1
private def s28 : State := .scan 698733189 1390080000 331 2
private def z28 : Certificate := (decode 4096 (inflate 125 0x145d58621d1df4802170b9d4da2b0ab3a0e200cddcc83109aea0e3030940024b130f2aa11245aabed32683c4e9c038c42c30c08dcda63728cfa216c6a7c600d28c4ccb8e0091662b308923a97edd4031a12188718225d5bd4626531e8c270528b35c019108a86257fb0c64c6f8f923817fe195c62739a8f7c6570af959a451f84f358d82980f61b1630a1fbd04)).1
private def s29 : State := .scan 698733189 1390080000 277 2
private def z29 : Certificate := (decode 4096 (inflate 127 0x624d0fa08639745de8c216c301c3e1c0c0345e2125005ebd80c990621d31184540606f845eb5ca034d81f1ac0ac87ff301c27051bbac7a0f419a20181bd94c6e64c00c53b8606c05a0010e304ca2ba90346ea9219455d810fc8f61cc1fb48c21e1887477d20085c2e75368ac2ace838803377320c426ba838c0c2500092c4e5953cbfd66f068b26cfebb0601dab37)).1
private def s30 : State := .scan 698733189 1390080000 229 2
private def z30 : Certificate := (decode 4096 (inflate 113 0xc685f280d36007ba453440476b41806000c707b83024c00004276203960c18d09184ebd11ea70018141cec60610f8f42a45338500232068b81a6c3099c2a4f02cfe05881f9adec3d4c1850431cba2ef4610b6180e1f0e0601a2f1092802f5ec064c8310e988c22a03037c22f5ae501a6c00f748a68bd82604ac587faec3f37)).1
private def s31 : State := .scan 13275930591 26411712000 331 2
private def z31 : Certificate := (decode 4096 (inflate 108 0x8ee5cc1c7a76ce631593c195a7f5dc5e8bab0c43a3be90042e16c6a9418ba57a4862400301c62739a8f7c6570a0181b33062e05e9260905bd016df1b0264c09045c02ea5542160c09ce6a3df195c28f5df58062211dcb9838f4e0c3d6fc80ea8618600b27e0335081ac26260e3833f4560c018029e55832e306)).1
private def s32 : State := .scan 85673511 167232000 59 2
private def z32 : Certificate := (decode 4096 (inflate 121 0x171de0f148479e07b3e0780d9f4d635c6085907bb99ae141d5e53d6850603d0c82abddedd4cd54f14a9ee1bb5793cd420aae77b751fb979b029bb03c74a0aac17e16a6c3d4860186f971ba8d3da01e01f86ed0f65c5d4faeedf148e7e24f1a2b29eec78fca0290bc7acdcae27f987b659e1e7e8b283078f67cf01ec08cc1e0db3e96595e33f2b1a)).1
private def s33 : State := .scan 3158001 6144000 59 2
private def z33 : Certificate := (decode 4096 (inflate 90 0x2e74f500f00fc37687b2e375198d44876a802bd9719a8ccc91592dc1e96be2b0e3d1f041f1a2fed06e9e1e6e5e6c0dbab51fbe1e69e7d6ab89676932f1b1ae263ae6cb7f0359e11e140a146901dda3965c7a3a5c00b29e1e50e1922c8261e14080acc3ddb)).1
private def s34 : State := .scan 3158001 6144000 37 2
private def z34 : Certificate := (decode 4096 (inflate 192 0xb8f81a2a423c1fc8001ed82e1705dd86c0a423f803c0f002d54a67e78f6c74000298f07801d06c091d32461e03e82841e03a05c2e03c5235b84078f2841e78b81e0039ebc00140018024a039b002e00c035bd001801c3e7f4e8d803a3120181a371e8dce40733f4bd65d9f8b604b8417faee0f209b182c9e8030c5d50c82ad49f5f0f5210e8fc23c1e6c3ed5e29ba3cf1e0f2e1aa80dbc0078b82eede1e07b0dacbc9e2e8bd9bc58e49fbb6c6e525005ea3710f54af70c796c2172df6ea653355ffd08f01ed1521781ea66287ae17577dc5d331b1dab00)).1
private def s35 : State := .power 101871 192000 37 1 2
private def z35 : Certificate := (decode 4096 (inflate 120 0x7831bf7c5f6d06d00c37df8f1cf1ba787818af3cfbb7140cd4f29ed34e17fa8a00f2a45837f50ac6f1ec08ac614306225af3047e20c600ed608573bdda90bc0f5deb979b53c079478215cef7631833e1923d595575f331e3a49e78d561afbbb0324d2f80ac67c7973c31661ed30f5d50c9081aa4675e6fd54b3a533f2c675e6fd56336ca653d6c)).1
private def s36 : State := .scan 101871 192000 37 3
private def z36 : Certificate := (decode 4096 (inflate 73 0x370af01aeb51d7c780c9396519230f406e7ef333cd9f4cfca0dab1a68cd43d4aaf5ae0066d3a32b2ab18cf8f350601bcac675ee5600563181862ea5a580c6c74648cab952a958cc6747879eeacdb2b18fb5)).1
private def s37 : State := .scan 101871 192000 29 3
private def z37 : Certificate := (decode 4096 (inflate 187 0x786e9ea630fadfe92c4c0191b2aeed2de79f82da614f4a9562bb498e5eac17e159e3d9f0c31ac67acdcace77770b647830030606f9b9693ebb0f330f1233d4a95feb319e5c28141caf71218bd17561887477d20085c2e75368ac2ace83880f65d1638a7eec793f405e35f79b024e55780fddccd70a30c018a244212609d7badd338b8c3b7062e0beec78a9d52431bfe4b8bc5f5d8dd1e1ed967879619c40d5c4f6ea18f1328e30c006f9bbc66a79aa83c7b3e780f6345723bba7a3cdcbde07228c8de18b300588ccf59ba8eecff07aec3e55)).1
private def s38 : State := .scan 101871 192000 19 3
private def z38 : Certificate := (decode 4096 (inflate 234 0x1e0de0db01e00c1ba1a150be13023e181bd8dc87f6ea1a15228f863f46b07d24315487477d20085c2e75d4bf1756f496027fbd066e632d4f00642c070fa08600d8833e3d5a5a7fb7503557540d769f6ea65c37dbd00224777541564307fbdcc2800030251549880fd35b30a00c00c883022bc601c2a43f1004883170018033b0f00302453440507240000497f14f0301e0bd8559ac3f58479e07ae17d4315cefdf500192683c4e9c038c42c30c08dcda63728cfa216c6a7c600d2801ede48ea5fef8783c78a323203c04966d700c65e1631f7c18acf39ab78f0009364bb9a4601befc5661d263e06ff49626036acdcad4feb030df1a2c41e24c693c34ac18b8c10ac07bb330fa55)).1
private def s39 : State := .scan 10366494831 20402304000 73 2
private def z39 : Certificate := (decode 4096 (inflate 108 0x85c4bab7a8c4ca63d184e0a5166b803221150c4aff618c9ee2521e96c1648b917da580c0b74ce2fbbcd4cb312ba981a1f45890f65d9f2da1e6ac743a0c18f52c13eec6fc24f3b9a4915c9bddf5731f1cbcabdce1a90c630032e3d81e34e83de07a0305580618f7f18bbc0e8c84b3e00580379954c03795b3304)).1
private def s40 : State := .scan 382118121 749568000 71 2
private def z40 : Certificate := (decode 4096 (inflate 113 0x1114600f01259b5c03197858c7df062fb3ddccd71ffe84780f68a90bc0f533157978078f50855aa6a3401e536f61ea001d033eb081d1f7e2b08e936d8eef00d5660e731eb20fe1466cf9cf17dac01bc320aeeac21d0d6af145418f597164bebb1ba79e6c0a6ec0f0f1aac10ac7b606358d712ca0066c75eba954c0b126dab2e)).1
private def s41 : State := .power 12326391 23424000 31 1 2
private def z41 : Certificate := (decode 4096 (inflate 119 0x61a62c093c00ec1fe603395d79e43d8eaab2856a3bc0355a3f3693030df7e2b34e93ddd4d5e53d697aaaca1b7bdea6618061be1b1d93c0208ab77335c0c383c4e9c038c42c30c08dcda63728cfa216c6a7c600d28c4ccb8e00916601863ef41a2ccd3faec6e8fd97fcf1776f50d06c0e081d1f78d3b8e7a3c1e3c6a103842ac6b58a915c5ebb)).1
private def s42 : State := .power 12326391 23424000 37 1 2
private def z42 : Certificate := (decode 4096 (inflate 124 0x37d31ee81bec7eb4c38d9be08576bbba7f3b460c21e3147cdcac67774821e37559ea54b2e4a36aa06fb41cc11f88736f46fbf38318de887824a1818d4206b2c199d78f0c27d8794d6acb8ae97f9865df7440521795a6f4157f6037802c96e00af63472a331f5b403c03c793881b92a263d1f040ebd8d165060f1ecf9e1992ca1d0d40558dd7abd9715d1ebb)).1
private def s43 : State := .scan 12326391 23424000 41 3
private def z43 : Certificate := (decode 4096 (inflate 107 0x3ccf060185a0186f8d24b18c740a30618dd799e0acaac2f032e19f5a8075c7acdd534930592dc015ec68b09f5d8c579a79f5a80f2d5598ed35cd96fe18ac0351270ab18750ac6f9b99a9080f1c7007b757a3dba9be13c6aa0fd7408ad0730303a0b30c3cd9e552b031ea9eb8998781be13dd54cfacace9700)).1
private def s44 : State := .scan 3118576923 6184320000 193 2
private def z44 : Certificate := (decode 4096 (inflate 110 0x251114042e3d93187765157907b2c954884ce667a922ac50ff3b06019566042431209b182c9e8884772e60e3d3830036acbb3eb83faefef700c65e171ec98c3bb28abc83d9643d63e10f01fb7501199e4cc0d18f75ba6717dddcefc58fa512b7218386333042c180319785c78192f80c16440c85c1f28ac1807aa506)).1
private def s45 : State := .scan 3118576923 6184320000 151 2
private def z45 : Certificate := (decode 4096 (inflate 109 0x18885c2e75368ac2ace838803377320c426ba838c0c2500092c4e5953cbc3f9d0bf07a800dec7c2248ae40bfced11401838f4ed9cc6e5828ddd63d07a0cd100c0deca63732600629dc303602d1b784491b2bff0e6257530343e8b1283c1e4d33ad4fe510e8fd539c069b6c587f89633e5d048b1582b8cbbec0fb1a)).1
private def s46 : State := .scan 3932118729 7730400000 73 2
private def z46 : Certificate := (decode 4096 (inflate 129 0x7461806144adc860f09cec62739a8f7c6560c31b566f9f3d07ddcc147dd107d79e43e4568004c58d0985c800c19a840e10ac6bda683688542e3f130f4320ad1e998279dcd248ae4c67adf8ac539a83e51098eef00d5660e731eb20fe16f61ebbd72f36a780f277d9821701eeeaf6375e608fc418c07864157b8330032c3783c5225aab8bd69863d81158c7b00cbaf2d04)).1
private def s47 : State := .power 135590301 257680000 29 1 2
private def z47 : Certificate := (decode 4096 (inflate 187 0x5c6c3e06455adf3b50d07579075234b93faee1f9785c7b2630eeca0300c31f7a0c5608e31e2e03072ef80ce575e790f63caaca09a8983977c0672baf3c87b7a556558d44c72884c777806ab307398f5907dba80eb7fa4b1301f7a08560c55e53d697ca98d3303066a0c094ce282cf2a958067a5bc0eca776eaf5c28141e22153284ec61d1f0c4a3eec3885ea14c0004db6722b44624c0090f1800c09941cc16407c373f164507f36e0eadea313298f4613829459ae00c88454312bfd86327b894c3c072c37c1a2c953faec78df2a958debb)).1
private def s48 : State := .scan 4203299331 8245760000 79 2
private def z48 : Certificate := (decode 4096 (inflate 110 0x1aefe45df612301b0280188933efc72e7ca2131dde01aacc1ce63d641fc2eaa2f098af0c073882ab9df85067c3247a82afb06608e552431bfe4b8ca7e76bbc79a2bce2b08f597158aeee8f8c31baf33c15596a01d71e07bd60f0f50559b7800308fc40c6d58d1601f86ed0f634800649cac787be94b12f59879eb2e)).1
private def s49 : State := .power 135590301 257680000 31 1 2
private def z49 : Certificate := (decode 4096 (inflate 188 0x61e18e86d3a0c063d8d16b0e7b9a202a7f2a2f161c60894e861db8316d0f356355a3f36937d2895b90c1e131ddbc215695a8cf3b9a4915ca4a008cf9210dae99e265e0b6c7672c39395608571bbbb56039cf4241e4b295dbabc3c6c625d5bd4626531e8c270528b35c019108a86257fb0c64f7173814122c5662e30c6033d2ac98ff3b18dbd420f0c212609d7badd338beef34301bcaa10ad6bbdcc3140672baf3c87c8ad01e84307a66fe180f01259b5c0313b4f2aa10b94fb751e781ecf81e0367e7a4b36b806277a583159a79ba395c5ebb)).1
private def s50 : State := .scan 5016841137 9791840000 59 2
private def z50 : Certificate := (decode 4096 (inflate 115 0x3c5195ae5df019ca93c0a085e07bbaf61ebbd72f36a780f01e3d754320ab80fb75791dabca7ad0a0c07a19653de2eb8f03deb299f63db01ef0c82acf07b901d71e07bd60f0f50579546331ef1454f52a5582ebe0cbe7824b279b96d3ebb9e68f83a21ecdce546035121d2f96b32ad1cca2b1811ea926060de55c8cf4ab3db6dab1a)).1
private def s51 : State := .scan 135590301 257680000 47 3
private def z51 : Certificate := (decode 4096 (inflate 94 0x2663d43adec61eba20e768c186ddb0fd6df0b4e8301cbe18aba530eb2c36db561a587819d0d18be305d52d745617863ae6cb7f035e583754cdfc315909db2b18c3cb5955063d33f64b1610f1eee7003033cf4b7552dd1f4a67c00ad435e95a96555e06db6d531b3f2b90)).1
private def s52 : State := .scan 135590301 257680000 37 3
private def z52 : Certificate := (decode 4096 (inflate 140 0x18a78187b63a1862e796b26be374f65e171ec98c3bb28abc83d964aa44267333d49156287f9d8783f801e292de3c5f019caebcf21f22b4002e70083158e79b71eaf551784b3e08793f3b5c28c8f78a2a7a952ac176961ced183087f9206ad27efad518be305d56c31da59e06a249e1a614f4b558c63c5dc311388df63f3881abc9fe10cb82c96e0f4b56d603c4f6311e1bdb2660397c0566d581198fa55)).1
private def s53 : State := .scan 16406426421 31179472000 31 3
private def z53 : Certificate := (decode 4096 (inflate 157 0x36ddec31ab9281a5f0356b5def5d464439b199e0053caab29a6a218e2fb68368857f205042e23ddd2003446fb1fad30c7b2e2b15ddd1f186375e6782ab225aa00e7206b099d65861e80c1573a818af2ef1fad72ef94e97c320ab80fb75790eb6c777806a3c10ac777748419f00379a54af17b762918be300306780c0d7360848c0c2bd2b3de0af1c5b657977630c23b3bce40de151854800d992c180c3a530bb5d50c561e0070ac8ac24fa541b6dabdb)).1
private def s54 : State := .scan 452316501 898896000 313 2
private def z54 : Certificate := (decode 4096 (inflate 96 0x3041f8d8985d75016df1b0264c09045eb7228f86019478b1850128a2f161c6089756f518994c7a3090c0de5b05842c0c11e064ce0f0e3044bab7a8c4cb8501844c7bb28abc83d9641ecde091d003024317a2eae4e558215b676df1b0dab2e2c53a13e367cdcc1129a6d4df06)).1
private def s55 : State := .scan 452316501 898896000 229 2
private def z55 : Certificate := (decode 4096 (inflate 134 0x31208bd6e451febc9a1f410c72e8bbd1842d860387c3818068bc424a00bd7b019320c43a2bdecfc58c6df77572651c0343e8b1283c1e4d33ad4fe510e8fd539c069b6c587f896303db22060de1908923057fe1d67fcc1c58718225d5bd4626531e8c270528b35c019108a86256f582458b2679ac826c60b27a2211dcb9838f4ed9cc6e5828ddd63d07603d65d162fa9e9218018368f04)).1
private def s56 : State := .scan 452316501 898896000 193 2
private def z56 : Certificate := (decode 4096 (inflate 154 0x22553cbc3f9d0bf07abc531b6d5a2b89fbef616c0a0dc819888f42b5618988020f32963034913034b23920966c613dd87d52410b1bc0e49d86897f1c8c9971c0122cc7d3d97a9800fe307aa0c2170eb6e63103063427633101f3a6c18c901a58c08847e274e848026606c47ef940397c1611d85c39ea310e6b1b0400904a0076f41c3e1364ad8c2157c0c65ea600aea02c91ba7c1e13aa8bd5e4c00d20c216c08b81a51d497604b863c603c7b71)).1
private def s57 : State := .scan 1992383757 3982080000 1529 1
private def z57 : Certificate := (decode 4096 (inflate 106 0x31fee3cc2211f0c03000308c80019eef745710308c80e59b1c45c24a008afdd810a007aa228141c5f1122605f0311001c264a03006ce8ac088a05001861e24610a0047e8b09eac24c00c8586212c0ad80fe30a604b3a332a0ca21c60b87761712b256c610a9fcb061ea0656cc10b60300df2e8245b0381)).1
private def s58 : State := .scan 29737071 58560000 127 2
private def z58 : Certificate := (decode 4096 (inflate 117 0x16d8eef00d52821701eeebd87aef5cbcda9e14e97c320ab80fb75187bed722efb09180d8140b8c11018c9cf17dac0a9410b1f61e536f61ea05bea165ff9ef594cfb1ed80f01ebaa190560487fd25899ea54acd81e1e355ffd08f01ea94117989fe40137aca67db6ead70062c458a423e97002c5211e79a82ac1e663c3d4ac19758c5df37)).1
private def s59 : State := .scan 29737071 58560000 89 2
private def z59 : Certificate := (decode 4096 (inflate 127 0x186e838ac423206c041f8d8985d7501250c3d73e5b37dd818f740b82474c915ca4a00bd46e21d0842ac0b5841f734922b931ae3042e33dddb09180d81403c44a2b108c81a601830ba955085ca7f7cf0a11e03da2a42f03d4cc55e5e1b20f40610fae98c5df787ba05c1c10c48ae52500467c9086d74ccebc31d72f36a780f01e3daa9e29961d9418edcf1e01dab02)).1
private def s60 : State := .scan 29737071 58560000 73 2
private def z60 : Certificate := (decode 4096 (inflate 133 0x1e83c56156741c4019bb99062135d41c60612800496272ca9e5e1fce85f83d5e298db6ad15c481e5bd85d11ea3c80f6198e83d61e3fa0fbc5ddbda21e0f03c1e0783f90f0e96b406c1701ed82e3fa7b2f53001fc60f541842e1d259c63e11245881ea2f063aa9d63f6ea65df4c3c3c6aa0f1e0f3ffa61e6e40fadc23c2f20f0f03c3d4a60b8ef678a001f4078b5cde2c7a4ff303f00)).1
private def s61 : State := .scan 565004349 1115568000 109 2
private def z61 : Certificate := (decode 4096 (inflate 110 0x36dea1a0d81c103a3ef0f0d8e6a659895d4c0c06f34320b085720eb0e01e44c01418e44a2b108c81b0107061be1b062bbce6bff3db051f4cfb1ed80f0dcde6eecfbf1581977d848c06c0a01e1ee8363c32cb33e180f0125cb410ac60cc42831448849cab04335e5e29e780f01fae81158f0c0780f6a0ac018f4df7e)).1
private def s62 : State := .scan 10735082631 21198720000 127 2
private def z62 : Certificate := (decode 4096 (inflate 114 0x6c0a0c722515884640d8083f18061e81c2156a5ac3851803c04966d700c65e171eccc18b02f774c63941b442a171f89cb2a60f80418b4cf773780782ee6924572630f65d0452630c10e8fc439b199e4ceccc33d77d6182ee692457381410b060cc42831448849cab043031aac0c9daf63460e6987b261bee58ac036db560104)).1
private def s63 : State := .scan 203966569989 402778608000 109 2
private def z63 : Certificate := (decode 4096 (inflate 103 0xc300cab33e346a0ffcc0006ab47e6d26fa652caa5a8dd74922b93187b0d821c17ebb0018e1418a244212609d0c51f7e76630c182ee6924572633d66f0434f3c3192ee69245726f77d593690c28314488427b7042b0637806ab47c0d59b2c40197589cbed910a74be18ab064b0c3ef2c03cdf7e)).1
private def s64 : State := .power 1565109 2928000 19 1 2
private def z64 : Certificate := (decode 4096 (inflate 162 0xf720031e1869f6ac3562fb5ba78783c78a1b2630eeca2af20f6592a91099cceb50bd7f46430718af65d166d1fd774dfa512b72183c273b189ce6a3df195ede0b085690eb0e007baa5ab6b05210e86e3626175d405b7c6c099302400f9bc19547f5d8dd3e7e862b51fbe1831a134e07b5634934fcd6520091663e9ecbd4c007f183d50610b875b731881831a13b19880f9d360c6480d2c604423f13a7424013303623f7ca01c2a82189f9be1b9fc09dd9f353e95ddebb)).1
private def s65 : State := .scan 35997507 70272000 47 2
private def z65 : Certificate := (decode 4096 (inflate 132 0x1e1833532cc4aea60687d16250783c9a675a9fca21d1faa062b3059236c7f8578b831584b0de1ee817048f0cc1754b60ae8e99bc3db8875b63a06f3c15758337e787961bc1e290bd821968cf75e5a8075c781ef583c7ac10e3466f7e501485e079e2ea95372a2f0b25ba9f2f96aaca75f3c7e501485e3d66e5a4faec1878fca029101b60c0c33eb501e06ac61b0e467a558dd7b2e)).1
private def s66 : State := .power 1565109 2928000 23 3 2
private def z66 : Certificate := (decode 4096 (inflate 141 0x14847f0c078092cdae0181ecba08cc7f3b5c11fad72ef80c9df66085c07fcc00308fd6b971ea3c111b49a9d52431bfe4b8ac9777482371e007416286060f4aa6782ab93e76e05f32c6fe78dd07ff3deb20feda0da2e3043873fe006f34b5678331806aa78a54a7ad2f5559437696f50803553c52a527a82b4aa218d5eaa2e181bc15618330032f9e0929ea54b307fb0df0d2caf1e29e0f2a966d59715c9ebb)).1
private def s67 : State := .scan 45388161 87840000 41 2
private def z67 : Certificate := (decode 4096 (inflate 110 0x20e60b69be3467a34f6f38ac2586f0f740bbe1b0433d198d1e984424f022b15ddcc679b00f060b69853d2a558aebe374f3cd814dd81e1e3552ac118b49304663c006f5b1a75f785028401aa9e2716c69d7ffd191bc0d5e0f6ea65310fb9c01777691878f3505bf2579d433af296554cbbc3d4b2a965de3d2caf1ebd9)).1
private def s68 : State := .power 1565109 2928000 29 3 2
private def z68 : Certificate := (decode 4096 (inflate 120 0x998600d568f81a71035685f1cbcf864a2fe482ab0dfbe89c46fb1f030de54b7b00f0192683863b658da55f6cac1879d9f1a2f9ed62e30050639128ac423206c041f8d94842ac8b513018ffd2589801bd0556a1ebef0c27da0e608fc43230558e0e2711bec7eb4de82b0ab08f8bd15879455a0ebef033af37eaa581836ccc31b3caa636ac69eebb)).1
private def s69 : State := .scan 48518379 93696000 41 2
private def z69 : Certificate := (decode 4096 (inflate 101 0x6388a30618d9d1ea54ab79d7c66dea1006aa78a531d7b043f51a391388df6e73735519e140a16a671036a561c33eb500eb8f780db0a78b0f6cb3c3cb0cb913359e8f3736b81245f6b747d33f32d785461f29a39ba6a3301c3ee7002dcf6c3002b7f4f3505ba3e94cf86af07abd4cbbcad99)).1
private def s70 : State := .power 1565109 2928000 31 2 2
private def z70 : Certificate := (decode 4096 (inflate 120 0xc0c5195ae5df29d2f80d95835877ced1830c6b7a54b3b01e23b3b460c36ebab00f20e630351cc6015ee56049878a0f251718af66ea8c6379e07bd6533ec7b603c373aebf1e39e3c378f3443c304980de6952cb066f065f3c12593cdcb69f5d8c2814200d54f1ae97158cff3a67e500f780c0df1584781bfa79a82ccf00cb1265de7a563ccf56c)).1
private def s71 : State := .power 1565109 2928000 37 1 2
private def z71 : Certificate := (decode 4096 (inflate 102 0x2bd7030ed4ae6f5dc5e261eb195fc39630c533b2f862b81f85b81876a5bc398ebcf367c34ed49bdc8c3d472b2bd761ecb1650d13958de06bfe4a7b4c3c1e5c5f77618464306f86b6ddccd71d79e6cf869d9f6b75e48c3d4b801670f1030e72fe576ea6579a678d415dc400af4ac6631b79bd63)).1
private def s72 : State := .scan 1565109 2928000 41 3
private def z72 : Certificate := (decode 4096 (inflate 71 0x41e5237b1a5dba80b99572a668846670ade252abcf7862d4fadbbdc8f2c5717aec18787be94ac3ca1400ceaa59801bcab3d2c24e6367954de560c5acb29e558057a5631b1d54ac3c5491e33acb3c7b62)).1
private def s73 : State := .scan 1565109 2928000 29 3
private def z73 : Certificate := (decode 4096 (inflate 148 0x5fa6d8c7800b9d0280b246e9f0784eaa2f5793003483085b022e069401a3154930024403874ea3d17d98022a03fb832addd85f0e16180301a670787186fb1f9e4a00107e880fe80cb14122d8131abe926018e94d7cfee692457292802f41e80c216a9f6ea66abffa11e03da2a42f03d4cc55d2556578bf5b47f2a961fd0ab6c740de481ab00f8b0f7ef8beda08306f8f5807f0b4dd81e1e355ffd08f13882af706bf2a985f352)).1
private def s74 : State := .scan 5025564999 9901120000 103 2
private def z74 : Certificate := (decode 4096 (inflate 107 0xe2600a0b7ad8b9ac27862e3d848c01418e44a2b108c8181f062ba4e6ac0006bcc11f8837a54e8e98c0f7aca67d8f141b4030df7e4863331fe92c9e6e5e07bbabd4a9ee1bb50a0c510f58f6874c1ae0c5612c378bace20ab740378794dbdc418c07952acf1f52b0f2eede01860df1a305735d002cb8dab04)).1
private def s75 : State := .scan 5025564999 9901120000 73 2
private def z75 : Certificate := (decode 4096 (inflate 145 0x170a0500c08ae4cc061be863780cab302dc00dc48a3a069846e0f8d9d4e6636883c24c0009280e66060353e0f31300c22f3cf64e8001e55423b0ac74bfcec0c1866257530343e8b1283c1e4d33ad4fe510e8fd539c069b6c587f81ecde09162d25e6ac741c423206c041f8d8985d75016df1b006f0c82c2156007f9d8015318fbcd4bf5dcf001416349e04c2c619d7803c04966d700c65e171eccc18aef37daddab0d)).1
private def s76 : State := .scan 95485734981 188616336000 131 2
private def z76 : Certificate := (decode 4096 (inflate 112 0x672baf3c87c8ad00098b1a130b6f4b610be2fb7501cd8ccf267669f832acc0848618794842b02f8b007b683688542e3f13960c18d272ac18dbcfebfb683688542e3f130f77d709f6ea022bc301e024b36948dfbeb0607b683688542fa1055818e601803559839c96aae200ce549e345830033947ab6000072f552b28f04)).1
private def s77 : State := .scan 6083578683 11881344000 59 2
private def z77 : Certificate := (decode 4096 (inflate 126 0x2e3ff4962600a0c722515dbd94a351c5612c3787ba05c14d83b00df7e2f83ddcdebce2b0961bc3dd02e03c18e5f8f7074ef23cb0de0f14847efe0abec1dbbe006f34a95e2fc298e237d8fd69867a82b8ab0efba20290bc0f5dd9f042c17d7710a050803553c4e2d8d3b4982331e00481eb3754cd401198f001bd6c1844738aa6644cf4ab918f4aa606f2b19f37)).1
private def s78 : State := .scan 7670599209 14851680000 31 2
private def z78 : Certificate := (decode 4096 (inflate 110 0x251a4035bd00609043e4f7e5ea7f36e3d848c06c0a01e1e2808ac4233886f4215aa77b9850da1c977329055fe0cde18aa487fcc67ac10fa7e76bbc79a2bce2b08f597158aff39da30618d6f4a96760785028401aa9e2716c69e2e7a7b948325f0c57b7ced230f1e6a0fd7b9bc3da69c2ac3da6bf8187a5633acdadfa)).1
private def s79 : State := .power 264503421 495056000 31 1 2
private def z79 : Certificate := (decode 4096 (inflate 124 0x787a1529eb42831448879a5b057c74cf6c388a30618d633d66e5673bb98eb363a06291c01edd5e8f6ea3c07f52aaf2461ea5c00b7c27baa99f1a47d37607878d57ff423c07a8f0437d18628c8f78a2b2f952ad175f7854d87a90c4be036c19e3b5b403c03f0d9181ab49edd4367ac96e1ec68e946a6e8e463d81167681ea55786f633c50079472dcf56f6c)).1
private def s80 : State := .scan 264503421 495056000 37 3
private def z80 : Certificate := (decode 4096 (inflate 88 0x8c49ab2ab3bb75028c8981a8e5ec3f9afe306369a303781ab01f859ef4b6a5b5f3b5c75e79b3e1a769adee47962d61cf147aea3227386ae2dbd43da9aa933c03548ac2f5d8787aea5531f4a59405897a580649caa8f3d2b5d4c30f3d4b16bcaa79ed52)).1
private def s81 : State := .scan 264503421 495056000 23 3
private def z81 : Certificate := (decode 4096 (inflate 124 0xbbc0d4a618057a575bbb9811c1e954ac577748237e76306dbd2a5599dba9b61c42f50a600026db3915a23126004878c00607931f0857be1ffbe83982c9e8884772e60e3d3b6731b960a37758f41e83344033e01048b3d8febb0f03dd4aa596a34e9f6dda4c60cb1160bebb94427bb992b81fe70a907d61a5603bba43f52a960c1624f4b57d8e3f33d8fde)).1
private def s82 : State := .scan 44701078149 83664688000 29 3
private def z82 : Certificate := (decode 4096 (inflate 113 0x15e063db41b4030df042d93ddd5e8e552431bfe4b8cb4678a06291caa31e54f4a8bc227f52a95ddebb01c29873856442c4560cbb5d52d61b0e965541c3adb1dde01a8f0437d19ee86a2438183037cdcb49f5d8f28ac3899ea06c8a8bc0611993c01183dec96066de18464306f86b6fe7108cce15bc40651d3d485e959eb90)).1
private def s83 : State := .power 9261 16000 13 4 3
private def z83 : Certificate := (decode 4096 (inflate 223 0x1bccc7b6f1ed8e861e03036df67bba381818e94bc4ff9803f71506664b20f77302da614f40d681f6ea0501afeda3313e4561824e636f63d815877d31e063ff49626006f4157c1f6ea05195ae5df25eaa82ae03edd40df63f5a61c6cdf042bb5fe7108e552420697ca9582f6ea0503148e5518f2a7a544c0c094f9d62bd97167ca1fef19b8063bc0dd02e00cbbc187b90b1d0618a007bbef2e99bc18780cb8c1aef8695d8eeeae07a9f280c030df1a2d05f3686b400262c684c2e410f0c4be5b65743fcec180197e03035f581e6c69846e0f8d9d4e6636883c24c0009280e66060353e0f31300c22f3cf64e8015b67c0a0d163d9be6af530519f4ab)).1
private def s84 : State := .scan 50852151 98240000 43 2
private def z84 : Certificate := (decode 4096 (inflate 107 0x3e768c1843c628f9b958ceeed1f069f0a1bca958cf6eeb6807807e1bb47a952cec078fca0290bc7acdcb49f5dd52271143cb55c8f6ea66aa0f1ecf9e1b75d58079a79f5aae259da558c3b53f4d7743ca39fa6a0387dce005b9ed860056fe9e6a0b747d299f3855fe0c7de2c5032c8fa5645633e3cd418fef)).1
private def s85 : State := .scan 50852151 98240000 31 2
private def z85 : Certificate := (decode 4096 (inflate 138 0x1e0609147faf2687d0431cba2ef4610b6180e1f0e0601a2f10635c62c7a07d27e5669147e13cd6360801209400ede8387c26c95b1842af818cbd4c015d40592374f83c24183037dfa0d162b301febb1ed541fc8d3b9d0fa0079e291ad79b01e0f361d72f00171b05c77b3c533141e3db01e1420f4e207245794ea312d799e06c8e999a337ac6b19eb3762cd6859e1e586f07879b3e08570bbb99b52)).1
private def s86 : State := .power 2676429 4912000 19 3 2
private def z86 : Certificate := (decode 4096 (inflate 140 0xc552b535794f5ab36575e390711460c31ade953b2a361a54800d992c6d0f33e3c640bf873cb85d4de96ad9ee6f0f663fd2589802831c18f66085621cd4f1aa8bc262bc39c4156b8378613ec3ca6dec0de482afb061861dbbe01e82bf2a340a1006aa78d74b8ba9f5dc43c71c1ec68d94690cac60de81b81fadbaf5235b036054461d5ed9fa6b5e79b3e005777aec3c0c9396502bd2b0f5d4b36ac696ebb)).1
private def s87 : State := .power 2676429 4912000 19 1 2
private def z87 : Certificate := (decode 4096 (inflate 186 0xeef0f1ef6078184777806ab5ce05042ba0e6a78d545e1315b3e715505569bdba99700f2c3783c5211fbf82ab55fbefca0290bc030de54b7b018e3f8aa648e0458da0c233456f40dfb5fdd0f28e561e0dd1e3d2a9983cac63af4ac3d8d159bcecd98022a03fb832addd85f0e16180301a670787186fb1f9e4a00107e880fe9f485cc60fd191060312c18467dd0b6044007b3ddeacc121960c213114601a2e009d7b98188958c0070e304418115a76ce792b8dc9a0f36aa01a3630006ce451d84d6c30c07acbb3f81c097492ff5d9f5aebb)).1
private def s88 : State := .scan 61557867 117888000 29 2
private def z88 : Certificate := (decode 4096 (inflate 114 0x75490ffa4b1301b5601042f37d7630a42f03d77ae5e6d4f01ed42cadbaf8c1876ea7c2862bd972e66acfe0e8af2f15ecb973351e6e5e6c0a6b7a71035693fc30f94d1cdd9b9f1e5cf0c6ed7ffb4d6ac00ae6f5dc2a7431da9730ec6a533cf3505cf250710c818a6b7bdfdfc2f85b08f4aa5767aec02bd2b18d8eaa5631d33ef)).1
private def s89 : State := .power 2676429 4912000 23 3 2
private def z89 : Certificate := (decode 4096 (inflate 112 0x1b1d075794f5a1418fac360870e79e357aa8bc259f042d17d760619b78190b30f64c146798f51e7879b1b2c5657aec3e176ea3c3d5231b561a8f839823f10e6c667933b337bbeb30fb7536c6a1006aa78a54f4f50569545e29e78d541fae811580ff30ddc3205637aec6e8f3c5007b5056f1032e3634bd54ace218fa0ab)).1
private def s90 : State := .power 2676429 4912000 29 1 2
private def z90 : Certificate := (decode 4096 (inflate 114 0x6ebc3dca46f634bf8436cf1e955c7cca5954de78c55d218e5c5b1a90aa57fac36de599edb7de3787861199c2b7894aaf3de18b53eb6ef723cb15c5ebb0f0cd9e5549dd8de3ca5955c7ccdfb35de6756ba954b15e1e2534765bb9bd4a67d2e00cbbb1e3143da82fb50315e5acbde5378f2b2f1afd087a552c1bccd6b4db79bd7f)).1
private def s91 : State := .scan 2676429 4912000 23 3
private def z91 : Certificate := (decode 4096 (inflate 114 0x4fc3c74907bc0355a3f1b93df8f5cf1bdf63f5ae5c7a8f0446cd783a2bce283dbf952ac978b630c23b3bec96b68314f3c6aa0fd7408ac07e606e7bd286336bef031c3ee70d55ddb4dd2862b7881971b78794745ddb7f0c560fcac3e1819d7aea5baaa7b5247eb8aa99778f5d4ab1e6d960675e965de7a5633e46552cba95952)).1
private def s92 : State := .power 773487981 1419856000 19 1 2
private def z92 : Certificate := (decode 4096 (inflate 165 0x39e802c4561bbbac96e0f4316f608c49a0e18ed963690f948325f0c57b7cec0c1879d9f1a2f9ed6e8f1e18f535794f5ab36575e391e0f60cd4333ecf301bd037ee2d9e187a9be345b3dadd7830cec62739a8f7c6570af959a451f84f358d8200482503d2ac122c5873e6dc28c8f78a2a0c7ac114b353c44e237d8ff525c999ae8f83a2d74dcaca7f983217198f03e345723bba7a3cdcdae0491a499e299dca2adef857ba0e159156b8ebd6b8018233272a95b75389efe9aebb)).1
private def s93 : State := .power 773487981 1419856000 23 1 2
private def z93 : Certificate := (decode 4096 (inflate 113 0x17788a1e02f2a88c3aa61ecb0692c09d0c51f0d55f321a8f3c18c19f00379a54af17f8694cf037d61a5cda46e4d3876d7c62ef0f1ed8f0c6ada4c0c697aa959c431f41561ed545e1315e180e71651dd7de7a3e0e8b5d372b29ddd41db376be319f1e5cf0c5dea0c6dedd43557760db585ebb19def7f7f0bb750c3d752ce70ab)).1
private def s94 : State := .scan 773487981 1419856000 29 3
private def z94 : Certificate := (decode 4096 (inflate 81 0x3881851b5072da4c29e5589dba867bc063f130351cbd8731b7a87b52e61c36cf1e9589ebbea26dbcdebfc1e5237b1a5dba9971b78794745bb980c6f32bfd66fdfbc5ee615ea6dbd7f0f2c0cebc7a95a9656019e967ae2aaf4acf5)).1
private def s95 : State := .power 175959 320000 23 3 2
private def z95 : Certificate := (decode 4096 (inflate 94 0x298609d0c76a5cc3860df3859e10c7f52a95ddebb3c500796b801770ef63ddc0df0d75bb98d4a679e6a0b9d43c1bcf54db7b22ac3c4668ade81bf71c9ee927a02af6f9dbfa7973c31767d6db3e12c697c057bc97787b4d0c7ae2c3dfd9c2ad2edd47dd156375ea796f63)).1
private def s96 : State := .power 175959 320000 23 1 2
private def z96 : Certificate := (decode 4096 (inflate 116 0x1f030613af22bdbe7633a7ba49e80abdbe7631c2a7e37863d71cbc9187a70ab6be16f7230f431cb698e79d589f3b198c0de59c8caa9b6f331eeabcb15b754a67c34f5356f6e87b0d75bbabd40a1c315fc4a5579ef0c5a9f5b75ce940559c43c62b2c629adee47002b0bd761ea5778bfe53db78f4bce4a650cf75637a96667badd6f63)).1
private def s97 : State := .power 175959 320000 29 1 2
private def z97 : Certificate := (decode 4096 (inflate 70 0xf67a631edac0f5d9e9bc336f2bbd7bf60bdcde5b6352d86ee631edbcab43efa96607dadd58631eba9c38bd715586ee63508aa709ab3e9658f2d2cb6ccb5a0f983d752c392e75eba959ebdfb071cab)).1
private def s98 : State := .power 3343221 6096000 23 1 2
private def z98 : Certificate := (decode 4096 (inflate 111 0x5c6de633c23b3bec96b680c1baac078baf0c322ad6f9d8781833aa966063d2b5d8f7862c0c2868c5f182ea96ba2b0bc91878f3505bea1e0c63c3defe374f2cfa0cc89cac60de81b82b08cc5532467a81ac2c0633c5c3205637aef4dd286336bf4aaf5ae005657aec0c78f3aeb9299433dd58dea5998f63d3352d3d63)).1
private def s99 : State := .scan 3343221 6096000 29 3
private def z99 : Certificate := (decode 4096 (inflate 61 0xc1baf392ef3d2d392ea619ed8edd4cbbc7a5647aec7a58379e336bcb597bca6f1e565e38e5e3dd54b4d43d4b0cfa5a8f99bf5a725196aa930ddcc74db54b6de63af4acf5)).1
private def s100 : State := .power 63521199 115840000 23 1 2
private def z100 : Certificate := (decode 4096 (inflate 129 0xc746062c45eda00e15916eda5863dda961e2bd58bed6e8f83c4e5f0c55b0dee61430c5d4ab01e2ebc30c8ab5be761e43b6cace12acf63da82b03120a243bf4b19a835d80fc2d00796b801bb36e146584aa56378f4cfef478f0c120fac34b9b4a55703c7b6f40d7160dd0f270ab3bb75786f0f062e7002ce1cde1ed358c6fbefec8e1a5ec39e532ef1e9657aec7aa796f63)).1
private def s101 : State := .scan 1206902781 2200976000 23 3
private def z101 : Certificate := (decode 4096 (inflate 114 0x29929064be02af07b757913fac0176ee949ee70b031cbdb1584648c3d27802eddcc7418324e554c33cb2ef8698e7fe75703f7cf0cecbe18ae07b751f4a67e58acef5dc2987272a99b36bc9181a8e669ab7b743d86baddcc7433dd58de7b3da8e600c3795beb7ac519e553c4d5bcf5344d5aa8393a8f994b51f3296a3773796fa5)).1
private def s102 : State := .power 9261 16000 19 3 3
private def z102 : Certificate := (decode 4096 (inflate 83 0x521070a61ce16e7d6db0e12c697c057ba81837a8e636f06dac8f5d9eb6cb30fab1f0061baac8edd5ec67f85ef2bdd7a5af2bd633fc2f794de3c7a95d1ebbba2a9a38e558186eab23ef9eeab23efad6689ab78f4adf58f36cde1eba96f7f)).1
private def s103 : State := .power 9261 16000 23 1 3
private def z103 : Certificate := (decode 4096 (inflate 21 0x161b123cf67b6b3d4b0f75e999ea587badd7a6f3d379bcab)).1
private def s104 : State := .scan 9261 16000 17 4
private def z104 : Certificate := (decode 4096 (inflate 95 0x5dfa68c5f3c19181ad6c154b776cb3b40346e4d38580c18d96ecb5d774c61ced183087f9206ad27f86133a1bc31db8e41c4320627dadec61e1847e4e552c61c36de7ab8f98552df09eb62d2958f2fe27bc87ed52b185fcdf6aa69fc9f60bf4aaaf61bdd7a9e5bdfc7c55)).1
private def s105 : State := .scan 9261 16000 11 4
private def z105 : Certificate := (decode 4096 (inflate 231 0x6aa188f9e0de1eca2e750314642d8c3c18a1dc9587540d5feb0c4807b022e1ed66c170a0c300d71b1d0d0767c10d7463db7878374046678014f40d665f6ea1a3030896bcc11f88736323781d95035131832b76d30a7a5ab08f818f79482accfadc1fba95c3d6ca781f8660b81ff036b561beed7f15df4aa570f5b2e063af4b7879e97dd4ad6f9d8f2fe13be87fde2b879d8c60fbbcee7b7ca79e1150c035c2bc07cc0f0606f00e716504d61794dbd8797f035731f1c3f43bcc37b09181d01403c03c7ae14043f9d0bf07abc531b6d5a2b89fbef616c0a0dc819888f42b5618988020f32963034913034b23920966c613dd87d6649d86517dee6b7a9e292fd2a958ced5)).1
private def s106 : State := .scan 13548843 26889600 277 2
private def z106 : Certificate := (decode 4096 (inflate 106 0x32ef03a028078078781f4d61eb2987970b83ec3ce9406070898b02dd338beef3532cc43c6f2d842cc303cd13cd81c0a107b914dd183ef01eb0c360c5600512b72183c273b189ceda10ac60534780747de34ee39e8f078f0b5c3608563c00c3c0fa6b0f594c7acb8b030a107b914d67cbb41c019b5b3304)).1
private def s107 : State := .scan 13548843 26889600 229 2
private def z107 : Certificate := (decode 4096 (inflate 117 0xc19f3c3901ea421d1f84783cd87dabc537479e3c1e5c35501b7800f17074955245628eb0e36f45e272ca9fca8bc58718225d5bd463f90dcf9740f3501c423206c041f8d8985d75016df1b0264dec7c215a03ac23c070f915a0013163426172087d5e4d07b73d73e5631878f6c1706e406c7d0702ef5cc21e2f38aa648cf52a842ac3f37)).1
private def s108 : State := .scan 13548843 26889600 193 2
private def z108 : Certificate := (decode 4096 (inflate 146 0x2e74f0781e78a55736403d183e99ff03a3c0e8f0f3c5c1776f0f24603ed531ee81aa83c0e8741b0f583cccc122c590bcd58c78a46b43c0f3c52ab9b201e8c1f4cff81d1e0747879e2e0bbb78792301f6a98f740d541e07d6c060b24561cea206785083dc8a6e8c1f780f3c6aa0fba205c2e7d68f01e7801b1d07ace01e2c21ea1a05cf2d922f89f693c5ba6717dde6a659895d4c0d0fa2c4a0f0718e962c7d0fbb99b71)).1
private def s109 : State := .scan 13548843 26889600 163 2
private def z109 : Certificate := (decode 4096 (inflate 135 0x6107b55ff8f34ee0783c0f078e921d1e3c1e3c03c0f01b7807139654f2f0fe742fc1eaf14c6db568ae27efbd85b0282cf8041302ce1ffcf051bbac7a0f419a20181bd94c6e64c00c53b8606c05a0010e304ca2ba90346ea9219455d81448dc1c62ea8676156243fe16250783c9a675a9fca21d1faa7380d36d8b0ff12c607b64568c053e5154184af62c01bcb60b08923203f5fbcbddab0d)).1
private def s110 : State := .scan 4891132323 9734035200 457 2
private def z110 : Certificate := (decode 4096 (inflate 106 0x222803071e9db398dcb051bbac7a0f4160a1e5b05842c26260e3d3b6731b960a37758f41e82cf86e7cc280300628b1283c1e4d33ad4fe510e6f40e10aba701a2f5b9147faf2687d0430c39c4216131304ce675a85ebcc6036ac0a0856004a2cd228f863cf055800ecd228f861eb2e2b00ecc06a92f65d04)).1
private def s111 : State := .scan 4891132323 9734035200 367 2
private def z111 : Certificate := (decode 4096 (inflate 115 0x54c0d0fa2c4a0f07934ceb53f9443a3f54e701a6db161fe0028f804122c5606e321331cc4aea60687d16250783c9a675a9fca21d1faa7380d36d8f420b24762fdba860044bab7a8c4ca63d184e0a5166b803221150c4aff618c98c36d05922ae586395d4c0d0fa2c4a0f07934ceb53f9443a3f54e701a372797458c126839f61b04)).1
private def s112 : State := .scan 4891132323 9734035200 271 2
private def z112 : Certificate := (decode 4096 (inflate 124 0xc6f019566049cab042b189febb004a61e039618e2fee0c1be6f044b8fddd2001e2665c70048b31f40351e0c831fbba440c184c6e519f442d8d4f8c01a51899971c0122cc030df162cb0f18308bd6e451febc9a1f410c72e8bbd1842d860387c38180600f662c6807d269db398dcb051bbac7a0f419a20181bd94c6e64c00c032e3162f3de92189007e0504)).1
private def s113 : State := .scan 599714577 1171042080 47 2
private def z113 : Certificate := (decode 4096 (inflate 136 0x3c18225d5bd4626531e8c270528b35c019108a86257fb0c64f712987ce31f245a8bebe3c89ffa4b1300506391267df8b08fbb6600c3d869a39e37479e2953dc376af2780f1edbd8f5807dba8f06cf9e184896bccf05568bf0b7c6049e1a859a865df7440521781ebbb7a0abfb001a8927803a66a78fca0290bc1ecb9d34963eb68078fc3d66e9818502840781acc1e0d73af4ac6fd71557b2e)).1
private def s114 : State := .scan 817922259 1634887680 1973 1
private def z114 : Certificate := (decode 4096 (inflate 109 0x11b8398f27f49401a2fee89062e018d9b000120c418e30008e424c280e8d9a4000b84740115d480181290000c01ce9e6229c18f8cb3f6c3c4c7a31268b81a1e039618e1ec00653f26600180e660694003c11f0000f9c30878623754adc4b660cbab0c01ddc44451803000035e308f80e9c180618dab2e8245b0381)).1
private def s115 : State := .scan 22106007 43023360 47 2
private def z115 : Certificate := (decode 4096 (inflate 107 0x586f0f740b82478660b8f5878a003c02e755421b5d331cf6807807e1bb5c87ac110b359de7154ae67b75329884f9188fd6db1f5af38e00f6eb1b019d1e0f1ecf9e01ea5c68aec7e60f34f3eb503e345723dda5eb1aa83c7861ce40d994dd1c8c7aea81ab29ac09f9be1a5633a3c1f74862b34ee780acc3dfa)).1
private def s116 : State := .power 713097 1344480 31 1 2
private def z116 : Certificate := (decode 4096 (inflate 123 0xebc60d27415c57af8f00de2e28c57b042b35ddccd7037b659e1e5843d01b634ed3e38e7e1eb3744cd4315cd967b6eb6b00334f3eb540e45191bc31660030e94b2bd9b9a26b4e0c64e160387d0430060356e0e63fa41c6117f48003eaa923a95f587783c780c9ce6a3df195c2be5669147e13cd6360801209400ede830366609162e05e6a797a95c1ebb)).1
private def s117 : State := .power 713097 1344480 37 1 2
private def z117 : Certificate := (decode 4096 (inflate 123 0x1d0d0a94f5a15279715d8735a6c8656306349e0470a331a4784785ae1a5777aec0da69c454f4ab1ba3e34660c47eb5cb8f0c5d5055601ebe3177de0f148479e07b3e0780d9f4b86c10ac039a862a921ff319eb0446cd4674cb53c6aa0f1ec09033501c2987385648c3d4b8019b743cca4840d5233af296554cbbc3d4b2a965de1e7a958c2ea66330f56c)).1
private def s118 : State := .scan 713097 1344480 29 3
private def z118 : Certificate := (decode 4096 (inflate 112 0xb55318da1c977031db821839f0faa487fcc67ac10b65f5d832a6c3d4d5d8f055fd800d44876a83d01b634def9d0649d7b2e2cf95bcbf2cf959ec761e7bc7902c4bfa0b33c1be99f941b56045663dd8f03747d299f0d4c44c0d474c5007947300dd56336f1e9563ce82ac629e83862c5952a958cc6747819eeacdb2b18fef)).1
private def s119 : State := .scan 713097 1344480 19 3
private def z119 : Certificate := (decode 4096 (inflate 152 0x781d00615e4f2660606b8d875982ab12f69780306e868542d82df82ab12f5fb0de0f2e743a3c783c780781e03d85365953cbc3f9d0bf07abc531b6d5a2b89fbef616c0a0dc819888f42b5618988020f3296302273881c23b0bf33d44fd0c55806b13e3c182c92c8ccf267669f832acc03d77d745f6ec51810a94f5a1418a2443cd8f5711def1d0c64cc11f8831802bd97163251718a06a1039147e20c61ec690c3d81410ae07bb330fa55)).1
private def s120 : State := .scan 2674826847 5248849920 71 2
private def z120 : Certificate := (decode 4096 (inflate 110 0x213688542e3f139654fe54563c0e10ab32d61783d9f03c06cfa6ec39018b80632f528315d679baad33ec7b603c3737978b823f279bc10ac63a48638beda0da215fcbf3c31922b6c77780603c32cafbaf8780de2e28c57b042b35eec63cf0f2c3783c5220ab2c19ed818d9d49e345630032c20f801601863ef26dab2e)).1
private def s121 : State := .scan 86284737 164026560 37 3
private def z121 : Certificate := (decode 4096 (inflate 156 0x6360806d71bbba7f44acab99edd43461eb372b13d76315e3c5c0c0d79823f10e6c6678015edf8b60f77335c6de3c03f0ddae43c5d52a5d60c311c61ea6af297ac118b353c0cf47c1d16ba6e5653bba45198f4c07b37334c2dc1e81b307818b12619f4b37c11c7f3a6dec30c361dba9e0c31b566e7aa33c53c3c065f181278d1f28c1971d922794565ae349b618783ccd7057a90818a37a5acf0c50154b033af72b0d2ca3c0cf033af5d4b36a958df0d)).1
private def s122 : State := .scan 21830038461 43305700800 199 2
private def z122 : Certificate := (decode 4096 (inflate 103 0x7ca8bc58718225d5bd4626531e8c2705d48b2f0febbadda0013163426172087d5e4d0789d38071885861800697f7e10b847da749228a80fe944adc860f09cec62b308564e72f0b8f64c61dd3d77d58300655981090c4826c60b24e31eacc44800131634246f2a6180019106f58c011ea915aa506)).1
private def s123 : State := .power 949132107 1804404200 29 1 2
private def z123 : Certificate := (decode 4096 (inflate 155 0x5c286d3a0c07668f51cae53a4c56cfef2b24e92c6ad30e37db2c23ddcc0b34980de6b6462b4c31ec091989f22b20f9030062c4583d9eb1efdc59e24de90042e173a9b456156741c4019bb99062135d41c6061478b1adbfcc0c30eb72183c273b189ce6a3df195c2be5666019e032455b61fe760644a2b108c81b0107e3626175d4049430f5cf95cb73563eb7f7c5f6d06d1117540ecaa1ac3bc795bb6c740c379530e72181bdfc7b0d82158debb)).1
private def s124 : State := .scan 29423095317 57740934400 59 2
private def z124 : Certificate := (decode 4096 (inflate 126 0x1e0c0993024117adc8a3fd79343e8218e5d177a3085b0c070f870300d5282458f8df7737a150b8fc4e5953f95178b0e304498c3dcf97cdeeeaf5f019caebcf21f22b4002e70083158e74931e4bb9a4915c9bddf5731f1c8759805d69baf8f9afcc00b9d075794c1dbd6535bdcc2bd6abed6e9e01b3e7315063d65c75a35a806c39cc567103605986f0c6183f2104)).1
private def s125 : State := .scan 35117887959 68567359600 47 2
private def z125 : Certificate := (decode 4096 (inflate 128 0x783221ea95ee24317a2eac310e8efa4010b85cea6d158549e05162d89f36e00c4565f015f07dbabcad72ef80ce549e05043273c0757b9c34ae039adeeb5cbbe0301f0d8215deeee60af1e18478a035e6060e720aae57f86dd4f0618dab022b85eec18d5830606f8d2166a063c7e500f3b9cdcd546035121d712ca02a6c307c093110db2cfea6f1eba9606f2b52d7b2e)).1
private def s126 : State := .scan 949132107 1804404200 47 3
private def z126 : Certificate := (decode 4096 (inflate 90 0x6109a9b0c006f9bbc73680eac646f2d58592b2c03795b32561e01a317c60baa06af47e167a3cdcbde06ac47f86955c0f1edbd035642669ef330c5ce9e552b032eb1ebaa06c7beb1a5f7f00e7166d52b0c67c79a870ad65977954ac015ee54c0cfa599f4b90)).1
private def s127 : State := .scan 949132107 1804404200 31 3
private def z127 : Certificate := (decode 4096 (inflate 122 0x29a1e0db023c31752a958e77be74198dd7981839c953daa2630656eda615ec690d11a84155fc4193f4b9873db1dd6276ea1a90af0be2ec9a9abca60fb682baaa37ac6ebccf05568bdba8140c52395463ca9e9513078e3803dbabd1edd4078d8d992c19e5aab18a7a0e0cbe7824a7a95332a30789c4501e481be2a2608ecef39039159270acb89653f00)).1
private def s128 : State := .power 64827 112040 11 4 3
private def z128 : Certificate := (decode 4096 (inflate 152 0x1e3c0df5971efa94c3e037ac6b76eaf0c6c61e0dd1f070c3d8fcaf6eaf66e72a498c78187ba050c1e552eb0618914646f6329bdf3a3d9724ddd3f83d167fdb3251a219d97c315718f3ab07bd94180233272a958072733aa958033d2dd54de96b8dba9971b3e201b9147faf2687b02a5044a0fddcc0a2c4a0f07934ceb4c33d77d74ef7bc7621090c4826c60b27a2211dcb9838f4ed9cc6e5279767d647f5d839fa558219e8c3f3e9558ebb)).1
private def s129 : State := .scan 3166215507 6294519240 331 2
private def z129 : Certificate := (decode 4096 (inflate 122 0x258c684c2e410fabc9a0f13a700e310b0c302373698dca32033d40e48ab323fcec0c884c4619d8c4e7351ef8cae15f28dd8b3e560601a3132cc4aea60687d16250797cb610ab8381a5157907b2c9548801e030861803312ba981a1f4518a3e5d04403024d0789d3807181819e190556442135303018335081ac26263a700e5f0c55c1c0d522b0632d06)).1
private def s130 : State := .scan 3166215507 6294519240 241 2
private def z130 : Certificate := (decode 4096 (inflate 137 0x10783c9a675a9fca21d1faa7380d36d8b0ff12c607b64568c053e5154184af63418f81bc98f844917a07a8c1e7917884772e60e3d3b6731b960a37758f41e8334403037b298dcc9801897f7e48fc5fb750d28abc83d964aa4426733ad42f5fd190c1e259db7a018115c9985d58f922ad24ff3b00c015d40a0e57b890c5e8bab0c43a3be90042e173a9b456156741c407b2e8b160cf49601f61b04)).1
private def s131 : State := .scan 208159497 410066400 121 2
private def z131 : Certificate := (decode 4096 (inflate 91 0x4a2131dde01aacc1ce63d641f6ea35c18ac2586f0f740b838342bf1781eee605b63bbc03559bd8f5a07dba8f3c52a7b86ed5e4f1b21edf90678a54f70ddabc9e03d478216d806fe45df612307cb8de00e5c7ae2561e5df6123dbf087942801580606f23329737)).1
private def s132 : State := .scan 208159497 410066400 79 2
private def z132 : Certificate := (decode 4096 (inflate 154 0x787970b83ec3cd3cf9e03c1e3c06131e8c270528b35c019108a86257fb0c64c61d082c9156c27f9d8f0308fc4e5953f95178b0e3044bab7a8c0de5b05843807f850c50639128ac423206c041f8c03034be07085615ebe789f81aad1f9b49be944adc865f0c842bdcf8e5e3dd02e091e1982e3d61e2800f00cf9e1c80f43210ae73e2e21cd8ccf267669f832acc00c0de19086774ccebc31dec3d4003a067d6103a3c3d4aaf1ebbed2e99e0fb1a)).1
private def s133 : State := .scan 208159497 410066400 67 2
private def z133 : Certificate := (decode 4096 (inflate 141 0x78ab41cc109dc303b9f78ae34c28031c5fd35b6000c01328e302de80304860f31e6c96b7209b4b0c60c99c600d36004f2583098fd21f22064ca9fc60c43eb6006047a0f3101c2406068b8603d0584493b0e90bbfcec78604a61e039618e2feeb755980038c4e2070879a7ed2c6a7c600d28c4ccb8e0091663e9ecbd4c007f183d50610b875b731881831a13b19880f9d360c6480d2c600f6fd813613f3752)).1
private def s134 : State := .scan 75145578417 148444036800 131 2
private def z134 : Certificate := (decode 4096 (inflate 115 0x4b2333c99d9a7e0cab3021218904d8c19181c21625f6ea051803c04966d700c65e171e97c3210ab42d4581988506289108498275eeb754a0c5f27bb98d3690c28314488424c13a18a3e5d0434f3e67bc0355a3f3693030df2e821850063ee692457386c10c0c6ab03394189c5b2200ce549e345830033947ab6000072f552b28f04)).1
private def s135 : State := .power 10955763 20503320 19 2 2
private def z135 : Certificate := (decode 4096 (inflate 144 0x1e42cce8c1ba181f1a3e51b4ee7434a2af20a203cab042d85f368688a02171ec98c3bb28abc800d47831cc3ff300692457292802f51b887aa57b86f4aa10ae6be39ab1a2fed299c1305ba6717dde6a659895d4c0d0fa2c4a0f2f923c87fbe01b05d665ac23cf1796f1e2c37878a00c1a4915c98c3d97410b04f7770b0dda1e180314488424c13a1bf7d86d631deecc1887c83f4583003277d930005d4ab1ec18bfb4)).1
private def s136 : State := .scan 251982549 492079680 47 2
private def z136 : Certificate := (decode 4096 (inflate 136 0xb824d0789d38071885861811b9b4c6e519f442d8d4f8c01a51899971c00c033f7e48b457d7f0cde1e5358e8c88736333c00a7a5b057274cde03d4d5e53d6acd95d75f3c03f0ddae45ddbc7ab29adef19b500eb8f03deb018f5822966a7867f074579c5078f5055fd82616ea7c286f2a5633f0ba3e0e887ae1a840d5e4f6ea1879b979b029b91b60c0c33eb503e04660f06d9f4b2caf1eb2e)).1
private def s137 : State := .power 10955763 20503320 23 1 2
private def z137 : Certificate := (decode 4096 (inflate 157 0x374187862e140588d746e3778cb46ddb0e4e5861d2e5c6c7dadd1fff3049b25dcd230dab028215c873592f5bfd258987a0305569bfc21861ea6af293d4a958afdf4623c0c0f2a95aea952db92bc01f3a6c18c901a58c08847e274e848026606c47ef94038550431aba0c60072b18593530e9d62212c60043e4418dec540109e6b026403adb0e272c304c61510adb02e0c098c96b70b0c4fe9c188bc4ede800600019bb886da0bd8ec2ad383fc73589ebb)).1
private def s138 : State := .scan 317717127 615099600 37 2
private def z138 : Certificate := (decode 4096 (inflate 107 0x783141b442a171f89cb2a7f20c76e0c82c6571e1423c07b45485e07a998abcbc03d598432ba678ae3c0f7aca67d8f7411ec3608567bbb99ae1bec7eb4c38dd8a08b59add101485e07aef5c82af30678fca0290bc0f3de54ab19d7c78199f53747022fe1dbc030c0defe336f50e02b06f0f5d4ac6f0f72b02)).1
private def s139 : State := .power 10955763 20503320 29 1 2
private def z139 : Certificate := (decode 4096 (inflate 171 0x31d0cf08cf9d5ecff0c5e8bd05703dba8c881876a86ea165d56c779d8194488424c13af75ba6717ddca419fa831595735636375e608fc418c07864157b83e00dd69603781b4d522b1e18ebd2b6ddf78531fb27400adcd1000c034c28ac38483220c684d380600cd4cbc11c934b23712ab06273093030237751846000c084c7245093000c311700424617a85fbbaf1092fa4006387ef40600aa0622f3201c38c1298bfde4d0701c3e534e8dd3e9c0387800180030d420b08ec76178137f9d87cab)).1
private def s140 : State := .scan 339628653 656106240 37 2
private def z140 : Certificate := (decode 4096 (inflate 104 0x1b1bf7c5f6d06d00c37df8f1cf19d71e07bd6533ec7b605ae01042eb7d77aeba20290bc0f5dd9e3d82170bebb1ba06291caa31e036c19bdcc33eb500eb8f07acdcb29f5d8f372f360535bcf59b9aa8cf3ae6cb3dfa3a518c75cd948e3478a31e212c697c05bdbacb15bfb23869bc02bd2ca79ebdb)).1
private def s141 : State := .scan 10955763 20503320 37 3
private def z141 : Certificate := (decode 4096 (inflate 120 0x301874abb773018d2f55b5fc39630379a1585e48feb005dfce955e1bc31eb8b67c00b29ea00f34ee781ac2c06f0f69a70ad6f9dbfb4d6ac00ae6f5d8f0c6dedd434e59b71b7ac6033da5dba806f2acf4ac67aaddd7ba687ac6576ea334d6b801ca93ac3c3dec61ed74011f595981d5aeaae3d72a861e52caa9b6aa7878f52b0f2b2cf2aa79ed52)).1
private def s142 : State := .scan 10955763 20503320 17 3
private def z142 : Certificate := (decode 4096 (inflate 190 0xe8c3c7d8311dabc862e18c07aa718f7db7ed2039618e2feeb755980038c01a56600642d81318ed5e43170c4c030679549156613fb75006143032eb1e83d066880606f6531b99300314ee181b016800438c1328aea40d1baa486515763c060b08922b5a2ff3b0607afd2ac11498c6bbe5fc07f9be4fc3170a0cf4dca88c1bcad47f84070fb9c00b1213d2b2e2594783cf0f1aaffe84780f01e291fea5f8d9cf060c31baf3030739055b60cdfb979b029bb03cd42d8737bc64311388a006f2d5584ebe3c0dcf46061f7a6f856b2c3d8df1a30be96347)).1
private def s143 : State := .scan 35178954993 69332592800 89 2
private def z143 : Certificate := (decode 4096 (inflate 115 0x1d00c0b74ce2fbbcd4cb312ba981a1f45890f65d9f2b987183c781834922b9494017a8dc43d5d48d418d8bf5dd378603c04966d700c4ed0f018439ba678006bcc11f88736333c00a7a5b055887dba809364bb9a4601be6f0468630195ae5df019ca3d63d586084c7779d4971628315e183e6e5601d9a3c37b653a4e580db5b3304)).1
private def s144 : State := .scan 42585050781 83199111360 47 2
private def z144 : Certificate := (decode 4096 (inflate 121 0x3c85483d964aa4426733ad42f5fd190c1e259db7a01811597caa48bc57e2d8e8c84c578603c04940d2f96c155a47c5c5e1315e180f00c60f4b60aba0ff8406cf9cf17db9182ae7060c180183350572bf0b1e0037ac6cb7b9bee8807847eb4c33d4a9564bb4cf6807807c1d806f971da8c1889c450f037a562fac693954ac6093a65dfae2a9bf5d04)).1
private def s145 : State := .power 1851523947 3466629640 31 1 2
private def z145 : Certificate := (decode 4096 (inflate 108 0x8ae4a2f1237cb8bc8f77578c711bec7eb4de82b0ab0e3035121d2f96b12a3328c860df0d31c5eb2c3a5c08ad8690ffa4b1300507a16540d46f58dd799e0abcc19be890ed50051b50b62cf160f1ecf9e18478a3e5ce9a4c76768c186ddb158aa83c7b3e787e9a39b701827e37b19e2803ca396f84f75533cf56c)).1
private def s146 : State := .scan 1851523947 3466629640 29 3
private def z146 : Certificate := (decode 4096 (inflate 157 0x3d7baec6e8f01c4c01418e44a2b108c81b000c93c020c5e67fcf4392dbab40f5f786aa2f0967cdcae37e6006aa78854a60edeb29aed3198f789bd2a6e547f280a4233a92e4ce6dc119a2b0cf503603f5b75ea46b606c0a8cf7a49e8670ba5018a9e956307a98dbcab1ec68acf87830e13ddcc95c0f763030e139156b7cec319f1e5cf0c5dea0c6dedd4e156576ea3c3d01560dd070963658acaf5dccc3037b187954b3005ccab95405ccaa58b5e553d47)).1
private def s147 : State := .power 64827 112040 13 4 3
private def z147 : Certificate := (decode 4096 (inflate 142 0x345401e95583496f1e062ef0f06d8fd92cf9436c7433c25eb3b04624d2f552b01edd40c532058856d958307a9be3456d3a1ba85753bb981200351ce9460c4258d2f80c94f4b36ac08c030b81876a5737aee2f130f58cafe1cb18501625ee561a663db1a30f1433c1801971b181e18781ed935133c320ac4ac3be1f0e8efa4010b85cea6d158559d07101ee7cecdfe60bfbc5703f30fa9f3b1bc3eac4f9d87d7f)).1
private def s148 : State := .scan 10322986653 20637768000 3135 1
private def z148 : Certificate := (decode 4096 (inflate 105 0x18801c2a12c085d7500038980180009346e7930004943117004c40d5b8cc480603004c639268bfa31129c98c006008e00e1e18c98c2b725d4fde440c89780c15461c40183000302586383c98015a8d80e120cf4c261ec0c44a2732199d5f7600064e613b39898030c0ff3027203f600c31528345b0381)).1
private def s149 : State := .scan 355965057 687925600 41 2
private def z149 : Certificate := (decode 4096 (inflate 89 0x19f3c309f61e1e5cf055e60cdf44876a8028da85b1678b67f074579b54a95ccf6eaf372f360535bc1e953d2b0efa67e502ea96b62a348d6d00f03d8d1588eeebde2a99bf862b01f8584b1a5f016f6eb2c56fec8e1a608cc9caa56dd658b140a1c327bdb)).1
private def s150 : State := .scan 355965057 687925600 29 2
private def z150 : Certificate := (decode 4096 (inflate 131 0x48a3b09ad861811818032591c84c661719abcc98018a74258d5b066ed87f7ebcc83188e5fde4461beb01810ba2fa0077182604ae2e1fbed6e838803377320c426ba838c0c2500092c4e5953cbc3f9d0bf07abc531b6d5a2b89fbef616c0a0dc818063d63fb0bc13d45e6c3ed5e29ba3cf1e0f2e1aa80dbc0078182173a9b456156741c4019bb990621261f7c122c5742e30f352)).1
private def s151 : State := .power 18735003 34396280 19 3 2
private def z151 : Certificate := (decode 4096 (inflate 114 0x1e1e3dd063f5a618f66e5c6faec795361ea4300c37cb8dd46abc83eb0d2e6d0192683c9e1a60a343ac49e96afb16cfea37693aa8bc262b67ce2aaca9bb4c71860f80170bebbdcbc3c12593cdcb69f5dcce77ef3e51a432b1bc315683c72f29ba3ca2ad06f730c50c3b540cd6bd4843f65f6ee63a0fa856305891e7a567e9eebb)).1
private def s152 : State := .power 18735003 34396280 23 2 2
private def z152 : Certificate := (decode 4096 (inflate 143 0x18e4b596474de28c18635bd2d5960c192683c4e5f035c580f018948c6a0b5d40624d595585dba8f8695b5d0ed545e12cf82257373ea6e8c306f8d306926061c25bd635be16f7230f58caedd40a0e139156710c7d0558786115e180f01259b4a462eaefb0ba66fa1006aa78a54f47b044ad246061d29e28d5ea46b5ef035703dba86fec8e1adbbb06253e45ef251e78a00f6a0ade2065c6de1eba954ace218fa0ab)).1
private def s153 : State := .power 18735003 34396280 29 1 2
private def z153 : Certificate := (decode 4096 (inflate 112 0x19e23f139c2e7501833aa992f730af5d4aa5ba334cf7b1a5fc34d6a967ca1b6b18cf75956b8519130351cbd87c5529bd636bb7519a6b5c00e549185ccaa649ad35aa59f28dd3cac6f3d9ed522c31a14c393c0196ee635299f4b8032eed610f52e008b773018de657fac6e9e3d2ad8edd4db7a9678cdbb1bcf54db79bd7f)).1
private def s154 : State := .scan 18735003 34396280 23 3
private def z154 : Certificate := (decode 4096 (inflate 121 0x3e927af38ac2586f0f740bbe1b046ecd4306f2c17d7711460c31b3a93cb8b05f5d8c75b403c03f0cc36acdcbc9f5dd3fcebfe4cf8f1902fe1d8dba1e651db8b754d43dfda5c00b587b998a6b7b91c00ac2f5d8cef723801585ebba63df4a5633c31587c01c9ec48f1eba95601ce2cee8aa59b35d4ab00e7166de3d2ac66de3d2ac7aecdb2c5df90)).1
private def s155 : State := .power 5414415867 9942541640 19 1 2
private def z155 : Certificate := (decode 4096 (inflate 121 0x394bd4aede76537e19200e72ca5bc720e1e63958de06c0a8ee1bcab1ec68faee6f3c0c72ba981a1f458941e0f2699d6a7f2893c033e592be6dc28c30df63e7a81acb066061dba9f2fb61cdee619f5aa611093cdcac677766af8c1755b0c78e4f0f372f361b56045723bbac9099a7bcac07bb41cc606a39bc3da6b180e159158cf8f3509efe9aebb)).1
private def s156 : State := .scan 5414415867 9942541640 23 3
private def z156 : Certificate := (decode 4096 (inflate 111 0x379561e8f78a2a0c7acb8eb460c7563237b610f1c8c0c5c0df0d355258f0c55e375e6796aff066f078f67cf0c6b7a54b3b00f2461e3cd416fa8304e8628f86aaeec67479e2d6552b0bd7733acace70abff98e1ec786356d2def32cb92efacab6aa78b5954ac2f5d87ad43d2a9e336ecdb2b5c0cfa5d891fae2aa7aa5a5)).1
private def s157 : State := .power 1231713 2240800 23 2 2
private def z157 : Certificate := (decode 4096 (inflate 136 0x3c3c6299dca2b01edd4648c3d4b801d9f6b78a4664f003d66dde1e3db1e18d5c5dccccf75bd8c3c30eaf6d02fb5ba79e35501e51580f6ea32461e3cd415cdf3b3c275269c2bf89a6b0c35d6eebdc8c3d472b2bd761e0db3cac6f3d9ee70b031c2987595580ebf23c23c2d70d2bbbd773c87dce005757aee955e7bc31eb5fa557ad7002b2bd77333d2ad4edd4ca606eac6f1e9667b6ca796f63)).1
private def s158 : State := .scan 1231713 2240800 29 3
private def z158 : Certificate := (decode 4096 (inflate 78 0xc2bd2e0f9daeb060dd56876eaf1eebd2b83d767a61cbdc38bd715586ee6f1edbcab43b757a61433d4e19b4f3dd54e1c5eb8aac37737a84553866dde55319e5d6876eaf1eac37737a96c3e66b8aa60cdb99ea567bacdacf5)).1
private def s159 : State := .power 23402547 42687240 23 1 2
private def z159 : Certificate := (decode 4096 (inflate 101 0xc74651587133d40d79607846431902b3bd761e0c7f32056e34ed1830dbb62b0bc9187a97005dbb98e81419e956a7c2d7154cf9c2ac6119a2b0f28ab41d7f4c3cdcbde5ab8b018e133a1bc31daf73787b4d472ee1ebd40a1c315fc401f50ae4f5d8cc60614f2a99b552a9653cde663d53d63)).1
private def s160 : State := .power 444648393 811169600 23 1 2
private def z160 : Certificate := (decode 4096 (inflate 104 0x3ab0f030f1b1ae2917dadd070a61ce16fa879f0957962b03217198f001bd2d55b8ebffd91c00acef5d8780d2f5727cec631e1e9563da82b0f1d58c8ded8437b9bcf148d68c1bd035683f7da61e0f2e2fb7737861190c1be1adb7737b743da82ef92ef0f69a18f5c5b0e9ad52b19d66d63d33e70ab)).1
private def s161 : State := .power 64827 112040 19 3 3
private def z161 : Certificate := (decode 4096 (inflate 116 0xbc54906e87dadd5aea558c0f7b663a3227f5802eddd3d063d72b0047863351eb89a28d401e69ddf023f3ed6e8c89fd600769ab7b743d86baddcc741831ea5633acdad38561edbcf757fadeabd779e9e38e5e3d4b5e57ad88b3610c379787d6db59e28cfe1787ced778f4bde57a9bc30de5e1f5b6de3d2f392ef1eba95beb1e959ef7f)).1
private def s162 : State := .power 64827 112040 19 1 3
private def z162 : Certificate := (decode 4096 (inflate 129 0x3f57b0578633d3c5ee6f2c37ad6e3e615830c31e955c6ee6352154aff5da95feb1e958186f2b23d777455346bf423d2ac8edd47f9d6e8f3d2b5d4aa63b8d8dfda5c0136ee637f4f350599f5b6dedd0f6a0ac6f9da955eb5c00acaf5d86ef723801717ced71b7a87b52e2f9dae36f6e6c6976ea3c3cf1752a95e9f3b035de3c7a95d1ebb198c1bccd73aac6ebdda961f4ab)).1
private def s163 : State := .power 64827 112040 23 1 3
private def z163 : Certificate := (decode 4096 (inflate 18 0xe8f3d2b0f6db6a98dbccd752c5de6f3d379bcab)).1
private def s164 : State := .scan 64827 112040 11 4
private def z164 : Certificate := (decode 4096 (inflate 235 0x15df2e3678f363c7a706006d59715d5b8c0c7ca8bc58718225d5bd46265156ae7cde1f7757309cbbe03395d79e43d8fdf5709def7a99d5e53d6850603d0cb2c1f7ac38df6d00614f2a958063d2b5d50cb2bdf0b3f78378790b30a3cf74618af66e5ec3b1a94de781e2ef3af75ba6717dde6a65980f41610ab36d457fde2e61d9f522e1ed661a3faf5bac77ca0dfa660db79e0615e3c6a0bab48dd1e0c7c2f9db50600dd59c48833caa789ab54ac015ee57209e7f17daa9c7f0f06126c977348c037df8acc39a9e01f86ed722efb091ce20ab1c1c4e237d8fd69bd05615611e063de686f035c580dfbaa66fe18ab7bb751e0697ab18c3c7a9587b1a2f9ed62ff2f3b4fcac67b3d2a55)).1
private def s165 : State := .scan 6643924749 12631473600 31 3
private def z165 : Certificate := (decode 4096 (inflate 135 0x3c51e781842e3f139654fe5458a9ea10ae3be39197c0672baf3c87c8ad00060a1e19085739ed329eb428314488424c13a18af65d042da3ddd2087986fb1fad30c7b2e2e97d77114041d806f86a795505577101b550f0c23f5ae5df0180f86c10aef77747c618dd7981839c82ab95fbe784ca38c3d4edd56d37be7419275ecb8b3e587305787837e5156374047c7bb52ca3c3c3033af72bdb)).1
private def s166 : State := .scan 12960667629 24267645120 29 3
private def z166 : Certificate := (decode 4096 (inflate 97 0x36f41e7e06ab47e6d26fa512b791842ac735877d31e28fa530e70ac0cbbc0d5233a1d57b7583c18d8200e7160defd20e73c5f6d06d171821c39f744f426a6c307c68bbb40f52abc37b19e066de56baa0734ce382b0bc18bbc3c7b63c31ab8b67c00b132b118b36ea558dd3d47)).1
private def s167 : State := .power 453789 784320 13 2 3
private def z167 : Certificate := (decode 4096 (inflate 155 0xcdbc787bc056774465dedb1dde01aad1fea5f8ba0f774c63b5794f58199082171bebb1e18e237d8fd69863d821a68d3b460c31ac67acb9b349f1b79eb0449bb98fde331ed867d4f9d8cc6176331bc3c3049beb0d48631bc78fb0f29b7b0f5034501b29ef1c8d9f3c31baf37c10b85f5d8dd0d4dd1c8c183d8d1d28cc7419e2803da8335c037558cdad7131d78c7de331e2bd4843fbcac0777336aa1ea3960de0388640c5350f548ccf366baa18ab)).1
private def s168 : State := .scan 453789 784320 17 4
private def z168 : Certificate := (decode 4096 (inflate 74 0x1e79e856d95bc403799647d6db54b28c0cbbcad4b2b548b2bc0369d1b50663307aeb1ba334d6b801cb36ef1e1e956276ea19eeacdb2b19e6f3350d7a5633af1ea563ce97209b61879ea587baa9987b6caf4ac55)).1
private def s169 : State := .scan 663893307 1317667200 229 2
private def z169 : Certificate := (decode 4096 (inflate 100 0xa7861875b90c1e139d8c4e7351ef8cae15f28dd8a2c5f23cd6f61ea63c06125005ea3710f54af71218bd167e675541611219654fe545e2c38c112ea9be6f062b0600d8083f1b130baea02db7381418ac03d4d6e430784e76307ac7ac181e8dde6bcf056071b123033caa43070795aa506)).1
private def s170 : State := .scan 663893307 1317667200 163 2
private def z170 : Certificate := (decode 4096 (inflate 144 0x9306257fb0c64f71298780e58638bfbadd566000e300695980190b604c63b5790c5c3180f5622153284ec61d1f0c4a002eac7f6156a23fefb0cc171fa2211dcb9838f4ed9cc6e5828ddd63d07a0cd100c0deca636307adfa2c622ff30312087d5e4d0789d38071885861811b9b4c6e519f442d8d4f8c01a519682458ac79c600e21ea95ee24317a2eac310e8efa4010b85cea6d158559d7b378b2a8febb01b3cfb04)).1
private def s171 : State := .scan 1083194343 2108267520 41 2
private def z171 : Certificate := (decode 4096 (inflate 111 0xe39579341e274e01c6216186046e6d31b9467d10b6353e300694626646fbf458e85f77335ce83e180f01259b5c0313b4f40610dae998f85403c552431b1bd94175f7842e3237862c6c0674783c7b3e7807b6eab71bdcc29ee0500f6c303cb556a3afcac6f0c59e11e140a146900de565703c7be830c3c1ea91651f37)).1
private def s172 : State := .scan 34941753 65883360 37 3
private def z172 : Certificate := (decode 4096 (inflate 99 0x1a853631cac6f035fea214c3acaac186796b32c31784c578603986520aae03d7e908391e11e0f781b02b0838530e70fdafee879472b00c3037bf8cdbc3ca9160de1eacb35c6d581165df2ba9b0c0f2d56a3f0af0184664f004c4f7a563031edbcab1ebaa18b33c18d86d9d29651f00)).1
private def s173 : State := .scan 34941753 65883360 19 3
private def z173 : Certificate := (decode 4096 (inflate 180 0x783dd54e9e998ffe7b8f8c2500092c4e5953cbc3f9d0bf07abc531b6d5a2b89fbef616c0a0dc819888f42b5618988020f32963034913034b23920ca41611d85fb9eb07e862ac0358730f0cebcbbb180d44876a83d01b634def1d035121d712bb1ddd22b244f28acfe468d1359b7a401d18dc1cc793fa4a00d17f744831700c6cd800090620c71800472126140746cd20005c23a008aea400c0948000600e74f3114e0c7c659fb61e263d189345c0d0f01cb0c70f600329f933000e710584493b0b26dbfcec3f2e794fb00)).1
private def s174 : State := .scan 4227952113 8037769920 31 3
private def z174 : Certificate := (decode 4096 (inflate 129 0x3c31b7a150b8fc4e5953f95178b0e304498c3dcf97cdfcc0c5f019caebcf21f22b4002e70083158e74931e4bb9a4915c9bddf5731f1c8301da3c515063d65c592faee228083b00df0d4f2aa0aaee20f6abff31833e1923d595578e5e065c1198f00240f59baa66bdd97b7a54ac4f9d8190b630f0606f2fed01e6f8d26e45250c0defe0c97ac5df02330f0183dd2a6dab0d)).1
private def s175 : State := .scan 46507473243 88420959400 31 3
private def z175 : Certificate := (decode 4096 (inflate 120 0xb8c3c3170af0072f56b1def9d01ea4300c37c68db46dc43a4b278115caeee9fcc221278120019272b060f73882ae750374f462b4c31ec34ac43a4982da614f4b5fd51876aa2f096f4a975830c302c96ea7cbe5aaf27b750d93b120cf4b7952ac4fbe7842461e38e6dd656001c27bb71437d4ac1e6f40e6230634befe01ce2cdaa5600af72bdb)).1
private def s176 : State := .scan 10199815353 20094424800 79 2
private def z176 : Certificate := (decode 4096 (inflate 135 0x6181218bd17561887477d20085c2e75368ac2ace838803377320c426ba833d63e48be17e391e0f1e18e1418a244212609d7badd3300e7219085ba7dbabc78a0f7806ab47e6d26fa1ea10bc4fefab7e75621dee6fbc7022bc301e018d71821641eee603187a5550633ed4c3047e21cd8c8df1ead03da761c08eef00c0780d94f00d71ca7ac0c31b566e6f0072e3d712b627205831b561b04)).1
private def s177 : State := .power 536832387 1004721240 31 1 2
private def z177 : Certificate := (decode 4096 (inflate 99 0x4db8beda0da215fcbf3c318f14306357aa00a36a10356b3f7d86e179d9f1a47d37607878d57ff420c01a8f0437d18628c8f78a2b2f952ad175f7854d87a90c4be036c19e3b5b403c03f0d9181ab49edd43515876e1ec68e946a6e8e463d81167681ebccfc6f633c50079472df096f6c)).1
private def s178 : State := .scan 536832387 1004721240 23 3
private def z178 : Certificate := (decode 4096 (inflate 156 0xb8e3663619e3325bf2b7b806384c777806ab47c0d71821711eee66b819e01aa9e2953dc337aca6bb498c19f00379a54af17e159fc1d15e7141e7acb8ac177747f72f360535bc1e953d2a21889c46fb739b9aa8cc089c45003796b3079133d2ac6e9e952ac4edd479f00c7b0f31e02cc18a78619dca2b01f859e8c0c3b52daf9dae3af3cd9f0d3b4d6f723cb16b0e78a398578636f0f063b52e61eefb656ba9661e59b795831779551e3d2aaf72b00)).1
private def s179 : State := .scan 90724673403 169874753480 23 3
private def z179 : Certificate := (decode 4096 (inflate 103 0x6d9e0699cbd54bd0fb7500638d8de18ae43da6a921030f6345c6faec1953aa300df3752d24197cf0496716c59bdf3b0fdb31836de82acb50f741ce62a0cb89c39f4a9da30610f18a3e5ce9a48c3c71cdbba2a3328cc9e008cea19e5bc27846431902b3bd77178987ac657f0e58ce80b12f72b00)).1
private def s180 : State := .power 3176523 5490280 13 2 3
private def z180 : Certificate := (decode 4096 (inflate 135 0x48e94c30f018f0c33c18078f5971c0fced3f2a998f030494f06f01d05bc181ba0fbd042f13ddccd70af4f94685c66651c9c2d91ef730df63f10c17734922b9319eb37821709eee9147e21cd8ccf2676661c9e6f042c1823f660c43e41e481ac18018a21ea06c001b54ac7a842fac1400c7380d36d8b0ff12c607b64568c053e5154184af63418fd6a24c61ec1a2c7927d25fa5530519f4ab)).1
private def s181 : State := .scan 17442287793 33710319200 31 2
private def z181 : Certificate := (decode 4096 (inflate 104 0xb8fd1108ee5cc1c7a76ce6372c146eeb1e83d066880606f6531b183d6fd162f85f36e18a782da614f415e5585e44e237d8f8186f2a5733dba8cdcbcd814d6f07a54f4a898e0f13e3356045663f3299f941b5634d1a498e152003664b1b418b8e1f738016e7bd2863027fe45648c3d3858b9d7b1a)).1
private def s182 : State := .scan 918015147 1685515960 23 3
private def z182 : Certificate := (decode 4096 (inflate 118 0x2ee1b6c97d7717a2f415c0f6ea1a211993c00b58718baa197b31833e006f34a9658306628781889cbe06b8b041cc7595df2519a678d416ba80c79d63c947e51587b636cb3c3cb083e5c7aa31e519230f1e6a0ae6f9d8318a1e18dab00354d47c2f5d8cef7bfbf85dba861e52caa9b6ac00b0f175818f6de558f5d4ab00e7167ae2aa7aa5a5)).1
private def s183 : State := .power 3176523 5490280 17 2 3
private def z183 : Certificate := (decode 4096 (inflate 125 0xf3c37878f089c46facf8d1653ebbaa44f8cd58d34693b19f8dec603856456f035d6391e1889c46fb738d158ceee8ac2987385bf25c11f93954b187a3961ee831eba9bcabacab1bc3c18bb4dfe188e7154fca8fef343781ae2c113958de06c0a8ee1bcab1ec68faee9e8c3551784c56cf9c55595378e47878675e784d3b2fb774f461624f4b57d8b1f9d798ab)).1
private def s184 : State := .power 60353937 109805600 23 1 2
private def z184 : Certificate := (decode 4096 (inflate 82 0xc3c854fe8e5ac3860df3858b8275269c2bf894aaf51cb5873c0dd58de7b51cc71f9395d5ebb18bbc3c7b63fbd56ee63a19eeac6f1bf20561e0dd727d6ddecf1902e2f9dae36f50f6a5cc39e2d57f73b7502bd71dd998f75e999ef63)).1
private def s185 : State := .power 3176523 5490280 19 2 3
private def z185 : Certificate := (decode 4096 (inflate 89 0x3c330e12c697c057ba87833f20567a99d1f099d0dec677f0833ccb7b1879e2838530e70ae6f9db4d6186baddcc741831ea5633acdad385652cac7878a0e14c39c2df5030e12ae70b30f4258d966dddb154a67c34f59b70af2d6594f331ea9eb1879ef7f)).1
private def s186 : State := .scan 4647253149 9223680000 229 2
private def z186 : Certificate := (decode 4096 (inflate 96 0xa256e430784e763139cd47be32b857ca37628b17c8f498fcda6525005ea3710f54af71218bd167e675541611219654fe545e2c38c112ea9be6f062b0600d8083f1b130baea02db7381418ac03d4d6e430784e76307ac7ac181e8dde6bcf056071b123033caa43070795aa506)).1
private def s187 : State := .scan 4647253149 9223680000 163 2
private def z187 : Certificate := (decode 4096 (inflate 127 0xc3112cedbd00c08ae4cc061be863780cab302dc00dc48a3a069846e0f8d9d4e7a108922e84f5871b1d19288bc423b973071e9db398dcb051bbac7a0f419a20181bd94c6c60f5bf458c45ff9832175d405b7c6c0993024117adc8a3fd79343e8218e5d177bfc804122c674fbb98110f54af71218bd17561887477d20085c2e75368ac2acebd9bc59547f5dcc0fb04)).1
private def s188 : State := .scan 244592271 461184000 31 3
private def z188 : Certificate := (decode 4096 (inflate 148 0x1831b041e0c0dd5e8f6ea1d6f2d5a72578f33c46621cd8ccf267669f832accf80419e98c63a0e228c186375e6f821582eee66b8eb9b2cf0f3f45763bb98120a243bf474a331879a79f5aad806e05028e560180eb2ac63c0606aef580e1d150618fbcfb77484f4accc95a3b5794f5a1418fac360870e78dd3c3c0db3e1334f79580eee66b8ebcf367c34c15eb5954c1732aa6d9f1a435211e18a04befe06a5fbcccf09eaa99947)).1
private def s189 : State := .power 22235661 38432000 11 1 3
private def z189 : Certificate := (decode 4096 (inflate 187 0x613147a5737cecf1479e95dc4031e062efcb167cb12b9ba954b030bbf2b0238bbab83147861e0c08e3028e5967bb98129eb030c6d58d1db9f070c1850de28a831eb2e3ad1a3c009e0076a56acc1573a81ba787818b26a6af2983eda0aeaa898edf148e7e24f1a2b29ddd20878dd567a952cb92ef1e062e271bb1bc31f688df431bc06559816e006e2451d034c23707c6cea72c147cde2c7f67d25fb0d2b00e6b7bbbb1a791784c57860398652ca01a8bcd8d5361ea6aec782afec10a8cc78012018d4206bdb04246173cacb926ee66d48f6bb)).1
private def s190 : State := .power 3757826709 7033056000 19 1 2
private def z190 : Certificate := (decode 4096 (inflate 119 0x1e0c0c09f9bc18014f40606f87eb6ebc3140a02dbe3604c981208b9ebbeaf45d61c7a389802831c894562119036020e0c37c360c5779bed6e86b35f019caebcf21f227ac18f3cf0600243fe92c4c01418e0c7b3042b10e9312d79823f10e6c646f8f5681ed2609364bb93882ac5006094f5818636acdfa3cb8f5c4ad89c8160c6d581410b1b4)).1
private def s191 : State := .scan 3757826709 7033056000 31 3
private def z191 : Certificate := (decode 4096 (inflate 132 0x99c40c7de2f83f98188cc7a611093cdcdd4685c964e6796b1d193c8bc262bc301ce20ab7c186238c3d49ea06b8c1982a6c3001853d2d59d80f1231eb86fb739b9aa8c0c85c663c1e96aeac03cd3cf9efd932518f109634be02dedd4e16e831ef6cac3cbe67728ac07e1627f5802eddcdedd0f6a0bbd418dbdb980ab7883c9c2c2790fc8abb88030354ac49b605891e3d2aaf72a55)).1
private def s192 : State := .power 22235661 38432000 13 2 3
private def z192 : Certificate := (decode 4096 (inflate 143 0x500375c55325ee6171b0f3cc75ebaa18ac1e0dd3c0c1efbcb00c97b76d2375595fc39630a02c4bdcac34cc797cbbe98f741833e1923d4155aafdf0cdbc7b61ea6af7382216926307dd11830878c51f2e74cd58e87430de54ab13b751e7878a0f8603c04966d700c00cf5085729dee61434bd5eefc2b79e7e0b69853d2a558aed313e33561a66a331d00c384cd3b2fb77335c15e7bdfc0c3d2b18c7a6f8d159f57f)).1
private def s193 : State := .power 6426106029 11798624000 19 1 2
private def z193 : Certificate := (decode 4096 (inflate 120 0xb81bcaf5eb61e6c6f8018335081b9ab0e08ac2a4006cc95ddebb87c9ccf2d57af5b6de9966257530343e8b1283c1e4d330379e0b085f0bf16c388df59f0d2ba5eec0cbe3024f0d2b99ddcc6d91e0c1aa0f406d8d3b4c821f3f30baa06ad47efb81403db0c1f1a2eed0070a9001b3258da4ca3327802f2461ea398233272a95b75389efe9aebb)).1
private def s194 : State := .scan 6426106029 11798624000 23 3
private def z194 : Certificate := (decode 4096 (inflate 112 0xf2c5c61861ea6af293d4a958aff0c2a41443d40d5c0fdf4f21ec7863571d0c8fcf22f096f4b5bd585e1867d6a00480635081af6c03c31d7a81635bb750d0a9fd1cb587631e31596315243037bf8de18b1778624c0cc815c5ebb033c19e5549f32965537e1a7b0158ea1eebc7a9e336ecdb2b5c0cfa5d891fae2aa7aa5a5)).1
private def s195 : State := .scan 422477559 768640000 23 3
private def z195 : Certificate := (decode 4096 (inflate 116 0x1e98e752697c05767d6dc7e261eb195dba8fd7400ad1146517a0ab01d7ec21e3db1fdeab7731d067a661bf20561e18e1f73801670e6f0f1ed8fb52ce1f4d61869a9f6b746062534765bb9bd4a67ce1cb8b63af5d4aa7ce2d867b6b1be70b177c8cae0f5d9e9bc306f2bbd7407a9707ced759ed867a5c1f5b6cf2e79680ab03b757b62)).1
private def s196 : State := .power 22235661 38432000 19 2 3
private def z196 : Certificate := (decode 4096 (inflate 85 0x17781ab2ab00379687d6db5aa4806f5658e860c4a4192f862bdbe76784ea4d3857f1286bdda962d4f75591dbabdb11601aef2a998192683c4e5f035c580df4aaf5ae005ec39e060cf2a99866d69c2b0f6de7babfd6f55e5a95647df2b5d4ab)).1
private def s197 : State := .scan 1089547389 1883168320 19 4
private def z197 : Certificate := (decode 4096 (inflate 80 0xbac187861c258d2f80af750f067e40ac3c30e71a2f737e54ac7878a0e12c6cb1595ebb0306f22ac3c4ea4d3859ea3154a6ac00d4fb5ba303129a3b2dddacacbe716c759ce18e8693b0ddcde58379c38e4f2b3d6f5d299d7a95)).1
private def s198 : State := .scan 1089547389 1883168320 13 4
private def z198 : Certificate := (decode 4096 (inflate 176 0x919e0de1e93954b1b406b8507393d2acd6f78ec4eb2c2a8862272fbfb4dee614f4b565a81ba3c791e0064558af6ea1bac06a91853cde96ab5c0c6f32df067899471860781ab49edd404828927869588eeef542b22ac30bb5d50394c267437863b6d32606640b587f35fe9c7a56baba0ab1837b143c99471860781af6c12ba9b0c1f1a2eed00d1b934e16030634beff9455abcec7878a30197c6049e047aa3062e061da95cdebb83c9ab2ab0bb776a5878a1a159162da58c3757faeb2de019e96eaa6f5fc6ed5)).1
private def s199 : State := .scan 7626831723 13182178280 13 4
private def z199 : Certificate := (decode 4096 (inflate 86 0x2bc6f49fcd8e867bc0586c3a595506d60cbb5d50c59835de781837aa45d3dac036c74351d0e815eb8f98552c752c5a52b18037c280b006eadf5bd74a601ba7954b1704e8628f86aaddcde0649caecf5d87ab2ab079bc7aeb03b757b622cbbcca55)).1
private def s200 : State := .power 27 40 7 7 4
private def z200 : Certificate := (decode 4096 (inflate 121 0x1e0dbed767831b5aa4675e3df4a5971d358d40c14ce768c18752345fda462171918f64b1070c1be1a9e96abbd60c7ba1a0f13fac00c126acac18d7133a33327b5d83dea6777ba99e1977958cd624bbe5f8c33db7818374f405d6dd403787833713ed6f6303b16d2633d3c71caa5600cf4b75537afe317e9f958cf67ab1e2ea63af4ac3d76ba9657f)).1
private def s201 : State := .power 27 40 7 2 4
private def z201 : Certificate := (decode 4096 (inflate 75 0xcfe9e3cb8507595de0c7cbf6a970f6b363a5df4ab479d8c6cf7baed68ff1a1fd307f5bd84f75959b7994aa563cd82bc1f13d775955a3cec67418306e8f2a95ddebb1abf4aac75d8cc72fc61be9565f561f966eb)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : s201.Closed := by
  have h0 :=
    checkCertificate_sound z0 s0 [] True.intro (by decide +kernel)
  have h1 :=
    checkCertificate_sound z1 s1 [] True.intro (by decide +kernel)
  have h2 :=
    checkCertificate_sound z2 s2 [] True.intro (by decide +kernel)
  have h3 :=
    checkCertificate_sound z3 s3 [] True.intro (by decide +kernel)
  have h4 :=
    checkCertificate_sound z4 s4 [] True.intro (by decide +kernel)
  have h5 :=
    checkCertificate_sound z5 s5 [] True.intro (by decide +kernel)
  have h6 :=
    checkCertificate_sound z6 s6 [] True.intro (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [s6,s5] ⟨h6,⟨h5,True.intro⟩⟩ (by decide +kernel)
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
    checkCertificate_sound z13 s13 [] True.intro (by decide +kernel)
  have h14 :=
    checkCertificate_sound z14 s14 [s13,s12,s11,s10] ⟨h13,⟨h12,⟨h11,⟨h10,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [] True.intro (by decide +kernel)
  have h16 :=
    checkCertificate_sound z16 s16 [s15] ⟨h15,True.intro⟩ (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [] True.intro (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [s17] ⟨h17,True.intro⟩ (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [s18,s7,s14,s9,s16,s3,s2,s1,s0,s4] ⟨h18,⟨h7,⟨h14,⟨h9,⟨h16,⟨h3,⟨h2,⟨h1,⟨h0,⟨h4,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [] True.intro (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [s20] ⟨h20,True.intro⟩ (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [s21] ⟨h21,True.intro⟩ (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [] True.intro (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [s23] ⟨h23,True.intro⟩ (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [s24] ⟨h24,True.intro⟩ (by decide +kernel)
  have h26 :=
    checkCertificate_sound z26 s26 [s25] ⟨h25,True.intro⟩ (by decide +kernel)
  have h27 :=
    checkCertificate_sound z27 s27 [] True.intro (by decide +kernel)
  have h28 :=
    checkCertificate_sound z28 s28 [s27] ⟨h27,True.intro⟩ (by decide +kernel)
  have h29 :=
    checkCertificate_sound z29 s29 [s28] ⟨h28,True.intro⟩ (by decide +kernel)
  have h30 :=
    checkCertificate_sound z30 s30 [s29] ⟨h29,True.intro⟩ (by decide +kernel)
  have h31 :=
    checkCertificate_sound z31 s31 [] True.intro (by decide +kernel)
  have h32 :=
    checkCertificate_sound z32 s32 [] True.intro (by decide +kernel)
  have h33 :=
    checkCertificate_sound z33 s33 [] True.intro (by decide +kernel)
  have h34 :=
    checkCertificate_sound z34 s34 [s33] ⟨h33,True.intro⟩ (by decide +kernel)
  have h35 :=
    checkCertificate_sound z35 s35 [] True.intro (by decide +kernel)
  have h36 :=
    checkCertificate_sound z36 s36 [s35] ⟨h35,True.intro⟩ (by decide +kernel)
  have h37 :=
    checkCertificate_sound z37 s37 [s36,s34,s32] ⟨h36,⟨h34,⟨h32,True.intro⟩⟩⟩ (by decide +kernel)
  have h38 :=
    checkCertificate_sound z38 s38 [s37,s26,s22,s30,s31] ⟨h37,⟨h26,⟨h22,⟨h30,⟨h31,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h39 :=
    checkCertificate_sound z39 s39 [] True.intro (by decide +kernel)
  have h40 :=
    checkCertificate_sound z40 s40 [] True.intro (by decide +kernel)
  have h41 :=
    checkCertificate_sound z41 s41 [s40] ⟨h40,True.intro⟩ (by decide +kernel)
  have h42 :=
    checkCertificate_sound z42 s42 [] True.intro (by decide +kernel)
  have h43 :=
    checkCertificate_sound z43 s43 [] True.intro (by decide +kernel)
  have h44 :=
    checkCertificate_sound z44 s44 [] True.intro (by decide +kernel)
  have h45 :=
    checkCertificate_sound z45 s45 [s44] ⟨h44,True.intro⟩ (by decide +kernel)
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
    checkCertificate_sound z52 s52 [s51,s50] ⟨h51,⟨h50,True.intro⟩⟩ (by decide +kernel)
  have h53 :=
    checkCertificate_sound z53 s53 [] True.intro (by decide +kernel)
  have h54 :=
    checkCertificate_sound z54 s54 [] True.intro (by decide +kernel)
  have h55 :=
    checkCertificate_sound z55 s55 [s54] ⟨h54,True.intro⟩ (by decide +kernel)
  have h56 :=
    checkCertificate_sound z56 s56 [s55] ⟨h55,True.intro⟩ (by decide +kernel)
  have h57 :=
    checkCertificate_sound z57 s57 [] True.intro (by decide +kernel)
  have h58 :=
    checkCertificate_sound z58 s58 [] True.intro (by decide +kernel)
  have h59 :=
    checkCertificate_sound z59 s59 [s58] ⟨h58,True.intro⟩ (by decide +kernel)
  have h60 :=
    checkCertificate_sound z60 s60 [s59] ⟨h59,True.intro⟩ (by decide +kernel)
  have h61 :=
    checkCertificate_sound z61 s61 [] True.intro (by decide +kernel)
  have h62 :=
    checkCertificate_sound z62 s62 [] True.intro (by decide +kernel)
  have h63 :=
    checkCertificate_sound z63 s63 [] True.intro (by decide +kernel)
  have h64 :=
    checkCertificate_sound z64 s64 [s60,s57,s61,s62,s63] ⟨h60,⟨h57,⟨h61,⟨h62,⟨h63,True.intro⟩⟩⟩⟩⟩ (by decide +kernel)
  have h65 :=
    checkCertificate_sound z65 s65 [] True.intro (by decide +kernel)
  have h66 :=
    checkCertificate_sound z66 s66 [] True.intro (by decide +kernel)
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
    checkCertificate_sound z72 s72 [] True.intro (by decide +kernel)
  have h73 :=
    checkCertificate_sound z73 s73 [s72,s71,s69,s70,s67,s68] ⟨h72,⟨h71,⟨h69,⟨h70,⟨h67,⟨h68,True.intro⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h74 :=
    checkCertificate_sound z74 s74 [] True.intro (by decide +kernel)
  have h75 :=
    checkCertificate_sound z75 s75 [s74] ⟨h74,True.intro⟩ (by decide +kernel)
  have h76 :=
    checkCertificate_sound z76 s76 [] True.intro (by decide +kernel)
  have h77 :=
    checkCertificate_sound z77 s77 [] True.intro (by decide +kernel)
  have h78 :=
    checkCertificate_sound z78 s78 [] True.intro (by decide +kernel)
  have h79 :=
    checkCertificate_sound z79 s79 [] True.intro (by decide +kernel)
  have h80 :=
    checkCertificate_sound z80 s80 [] True.intro (by decide +kernel)
  have h81 :=
    checkCertificate_sound z81 s81 [s80,s79,s78,s77] ⟨h80,⟨h79,⟨h78,⟨h77,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h82 :=
    checkCertificate_sound z82 s82 [] True.intro (by decide +kernel)
  have h83 :=
    checkCertificate_sound z83 s83 [s81,s75,s76,s82] ⟨h81,⟨h75,⟨h76,⟨h82,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h84 :=
    checkCertificate_sound z84 s84 [] True.intro (by decide +kernel)
  have h85 :=
    checkCertificate_sound z85 s85 [s84] ⟨h84,True.intro⟩ (by decide +kernel)
  have h86 :=
    checkCertificate_sound z86 s86 [] True.intro (by decide +kernel)
  have h87 :=
    checkCertificate_sound z87 s87 [s85,s86] ⟨h85,⟨h86,True.intro⟩⟩ (by decide +kernel)
  have h88 :=
    checkCertificate_sound z88 s88 [] True.intro (by decide +kernel)
  have h89 :=
    checkCertificate_sound z89 s89 [] True.intro (by decide +kernel)
  have h90 :=
    checkCertificate_sound z90 s90 [] True.intro (by decide +kernel)
  have h91 :=
    checkCertificate_sound z91 s91 [s90,s88,s89] ⟨h90,⟨h88,⟨h89,True.intro⟩⟩⟩ (by decide +kernel)
  have h92 :=
    checkCertificate_sound z92 s92 [] True.intro (by decide +kernel)
  have h93 :=
    checkCertificate_sound z93 s93 [] True.intro (by decide +kernel)
  have h94 :=
    checkCertificate_sound z94 s94 [] True.intro (by decide +kernel)
  have h95 :=
    checkCertificate_sound z95 s95 [] True.intro (by decide +kernel)
  have h96 :=
    checkCertificate_sound z96 s96 [s95] ⟨h95,True.intro⟩ (by decide +kernel)
  have h97 :=
    checkCertificate_sound z97 s97 [] True.intro (by decide +kernel)
  have h98 :=
    checkCertificate_sound z98 s98 [] True.intro (by decide +kernel)
  have h99 :=
    checkCertificate_sound z99 s99 [] True.intro (by decide +kernel)
  have h100 :=
    checkCertificate_sound z100 s100 [] True.intro (by decide +kernel)
  have h101 :=
    checkCertificate_sound z101 s101 [] True.intro (by decide +kernel)
  have h102 :=
    checkCertificate_sound z102 s102 [s100,s101] ⟨h100,⟨h101,True.intro⟩⟩ (by decide +kernel)
  have h103 :=
    checkCertificate_sound z103 s103 [] True.intro (by decide +kernel)
  have h104 :=
    checkCertificate_sound z104 s104 [s103,s97,s96,s99,s98,s102,s91,s87,s94,s93,s92] ⟨h103,⟨h97,⟨h96,⟨h99,⟨h98,⟨h102,⟨h91,⟨h87,⟨h94,⟨h93,⟨h92,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h105 :=
    checkCertificate_sound z105 s105 [s104,s73,s65,s66,s64,s56,s83,s38,s43,s42,s41,s39,s52,s49,s47,s45,s53] ⟨h104,⟨h73,⟨h65,⟨h66,⟨h64,⟨h56,⟨h83,⟨h38,⟨h43,⟨h42,⟨h41,⟨h39,⟨h52,⟨h49,⟨h47,⟨h45,⟨h53,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h106 :=
    checkCertificate_sound z106 s106 [] True.intro (by decide +kernel)
  have h107 :=
    checkCertificate_sound z107 s107 [s106] ⟨h106,True.intro⟩ (by decide +kernel)
  have h108 :=
    checkCertificate_sound z108 s108 [s107] ⟨h107,True.intro⟩ (by decide +kernel)
  have h109 :=
    checkCertificate_sound z109 s109 [s108] ⟨h108,True.intro⟩ (by decide +kernel)
  have h110 :=
    checkCertificate_sound z110 s110 [] True.intro (by decide +kernel)
  have h111 :=
    checkCertificate_sound z111 s111 [s110] ⟨h110,True.intro⟩ (by decide +kernel)
  have h112 :=
    checkCertificate_sound z112 s112 [s111] ⟨h111,True.intro⟩ (by decide +kernel)
  have h113 :=
    checkCertificate_sound z113 s113 [] True.intro (by decide +kernel)
  have h114 :=
    checkCertificate_sound z114 s114 [] True.intro (by decide +kernel)
  have h115 :=
    checkCertificate_sound z115 s115 [] True.intro (by decide +kernel)
  have h116 :=
    checkCertificate_sound z116 s116 [s115,s114] ⟨h115,⟨h114,True.intro⟩⟩ (by decide +kernel)
  have h117 :=
    checkCertificate_sound z117 s117 [] True.intro (by decide +kernel)
  have h118 :=
    checkCertificate_sound z118 s118 [s117,s116,s113] ⟨h117,⟨h116,⟨h113,True.intro⟩⟩⟩ (by decide +kernel)
  have h119 :=
    checkCertificate_sound z119 s119 [s118,s109,s112] ⟨h118,⟨h109,⟨h112,True.intro⟩⟩⟩ (by decide +kernel)
  have h120 :=
    checkCertificate_sound z120 s120 [] True.intro (by decide +kernel)
  have h121 :=
    checkCertificate_sound z121 s121 [] True.intro (by decide +kernel)
  have h122 :=
    checkCertificate_sound z122 s122 [] True.intro (by decide +kernel)
  have h123 :=
    checkCertificate_sound z123 s123 [] True.intro (by decide +kernel)
  have h124 :=
    checkCertificate_sound z124 s124 [] True.intro (by decide +kernel)
  have h125 :=
    checkCertificate_sound z125 s125 [] True.intro (by decide +kernel)
  have h126 :=
    checkCertificate_sound z126 s126 [] True.intro (by decide +kernel)
  have h127 :=
    checkCertificate_sound z127 s127 [s126,s125,s124] ⟨h126,⟨h125,⟨h124,True.intro⟩⟩⟩ (by decide +kernel)
  have h128 :=
    checkCertificate_sound z128 s128 [s127,s123,s122] ⟨h127,⟨h123,⟨h122,True.intro⟩⟩⟩ (by decide +kernel)
  have h129 :=
    checkCertificate_sound z129 s129 [] True.intro (by decide +kernel)
  have h130 :=
    checkCertificate_sound z130 s130 [s129] ⟨h129,True.intro⟩ (by decide +kernel)
  have h131 :=
    checkCertificate_sound z131 s131 [] True.intro (by decide +kernel)
  have h132 :=
    checkCertificate_sound z132 s132 [s131] ⟨h131,True.intro⟩ (by decide +kernel)
  have h133 :=
    checkCertificate_sound z133 s133 [s132] ⟨h132,True.intro⟩ (by decide +kernel)
  have h134 :=
    checkCertificate_sound z134 s134 [] True.intro (by decide +kernel)
  have h135 :=
    checkCertificate_sound z135 s135 [s134] ⟨h134,True.intro⟩ (by decide +kernel)
  have h136 :=
    checkCertificate_sound z136 s136 [] True.intro (by decide +kernel)
  have h137 :=
    checkCertificate_sound z137 s137 [s136] ⟨h136,True.intro⟩ (by decide +kernel)
  have h138 :=
    checkCertificate_sound z138 s138 [] True.intro (by decide +kernel)
  have h139 :=
    checkCertificate_sound z139 s139 [s138] ⟨h138,True.intro⟩ (by decide +kernel)
  have h140 :=
    checkCertificate_sound z140 s140 [] True.intro (by decide +kernel)
  have h141 :=
    checkCertificate_sound z141 s141 [] True.intro (by decide +kernel)
  have h142 :=
    checkCertificate_sound z142 s142 [s141,s140,s139,s137,s133,s135,s130] ⟨h141,⟨h140,⟨h139,⟨h137,⟨h133,⟨h135,⟨h130,True.intro⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h143 :=
    checkCertificate_sound z143 s143 [] True.intro (by decide +kernel)
  have h144 :=
    checkCertificate_sound z144 s144 [] True.intro (by decide +kernel)
  have h145 :=
    checkCertificate_sound z145 s145 [] True.intro (by decide +kernel)
  have h146 :=
    checkCertificate_sound z146 s146 [s145] ⟨h145,True.intro⟩ (by decide +kernel)
  have h147 :=
    checkCertificate_sound z147 s147 [s146,s144,s143] ⟨h146,⟨h144,⟨h143,True.intro⟩⟩⟩ (by decide +kernel)
  have h148 :=
    checkCertificate_sound z148 s148 [] True.intro (by decide +kernel)
  have h149 :=
    checkCertificate_sound z149 s149 [] True.intro (by decide +kernel)
  have h150 :=
    checkCertificate_sound z150 s150 [s149,s148] ⟨h149,⟨h148,True.intro⟩⟩ (by decide +kernel)
  have h151 :=
    checkCertificate_sound z151 s151 [] True.intro (by decide +kernel)
  have h152 :=
    checkCertificate_sound z152 s152 [] True.intro (by decide +kernel)
  have h153 :=
    checkCertificate_sound z153 s153 [] True.intro (by decide +kernel)
  have h154 :=
    checkCertificate_sound z154 s154 [s153,s152] ⟨h153,⟨h152,True.intro⟩⟩ (by decide +kernel)
  have h155 :=
    checkCertificate_sound z155 s155 [] True.intro (by decide +kernel)
  have h156 :=
    checkCertificate_sound z156 s156 [] True.intro (by decide +kernel)
  have h157 :=
    checkCertificate_sound z157 s157 [] True.intro (by decide +kernel)
  have h158 :=
    checkCertificate_sound z158 s158 [] True.intro (by decide +kernel)
  have h159 :=
    checkCertificate_sound z159 s159 [] True.intro (by decide +kernel)
  have h160 :=
    checkCertificate_sound z160 s160 [] True.intro (by decide +kernel)
  have h161 :=
    checkCertificate_sound z161 s161 [s160] ⟨h160,True.intro⟩ (by decide +kernel)
  have h162 :=
    checkCertificate_sound z162 s162 [s158,s157,s159,s161] ⟨h158,⟨h157,⟨h159,⟨h161,True.intro⟩⟩⟩⟩ (by decide +kernel)
  have h163 :=
    checkCertificate_sound z163 s163 [] True.intro (by decide +kernel)
  have h164 :=
    checkCertificate_sound z164 s164 [s163,s162,s154,s150,s151,s156,s155,s142,s147,s119,s121,s120,s128] ⟨h163,⟨h162,⟨h154,⟨h150,⟨h151,⟨h156,⟨h155,⟨h142,⟨h147,⟨h119,⟨h121,⟨h120,⟨h128,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h165 :=
    checkCertificate_sound z165 s165 [] True.intro (by decide +kernel)
  have h166 :=
    checkCertificate_sound z166 s166 [] True.intro (by decide +kernel)
  have h167 :=
    checkCertificate_sound z167 s167 [s166] ⟨h166,True.intro⟩ (by decide +kernel)
  have h168 :=
    checkCertificate_sound z168 s168 [] True.intro (by decide +kernel)
  have h169 :=
    checkCertificate_sound z169 s169 [] True.intro (by decide +kernel)
  have h170 :=
    checkCertificate_sound z170 s170 [s169] ⟨h169,True.intro⟩ (by decide +kernel)
  have h171 :=
    checkCertificate_sound z171 s171 [] True.intro (by decide +kernel)
  have h172 :=
    checkCertificate_sound z172 s172 [] True.intro (by decide +kernel)
  have h173 :=
    checkCertificate_sound z173 s173 [s172,s171,s170] ⟨h172,⟨h171,⟨h170,True.intro⟩⟩⟩ (by decide +kernel)
  have h174 :=
    checkCertificate_sound z174 s174 [] True.intro (by decide +kernel)
  have h175 :=
    checkCertificate_sound z175 s175 [] True.intro (by decide +kernel)
  have h176 :=
    checkCertificate_sound z176 s176 [] True.intro (by decide +kernel)
  have h177 :=
    checkCertificate_sound z177 s177 [] True.intro (by decide +kernel)
  have h178 :=
    checkCertificate_sound z178 s178 [s177] ⟨h177,True.intro⟩ (by decide +kernel)
  have h179 :=
    checkCertificate_sound z179 s179 [] True.intro (by decide +kernel)
  have h180 :=
    checkCertificate_sound z180 s180 [s178,s176,s179] ⟨h178,⟨h176,⟨h179,True.intro⟩⟩⟩ (by decide +kernel)
  have h181 :=
    checkCertificate_sound z181 s181 [] True.intro (by decide +kernel)
  have h182 :=
    checkCertificate_sound z182 s182 [] True.intro (by decide +kernel)
  have h183 :=
    checkCertificate_sound z183 s183 [s182,s181] ⟨h182,⟨h181,True.intro⟩⟩ (by decide +kernel)
  have h184 :=
    checkCertificate_sound z184 s184 [] True.intro (by decide +kernel)
  have h185 :=
    checkCertificate_sound z185 s185 [] True.intro (by decide +kernel)
  have h186 :=
    checkCertificate_sound z186 s186 [] True.intro (by decide +kernel)
  have h187 :=
    checkCertificate_sound z187 s187 [s186] ⟨h186,True.intro⟩ (by decide +kernel)
  have h188 :=
    checkCertificate_sound z188 s188 [] True.intro (by decide +kernel)
  have h189 :=
    checkCertificate_sound z189 s189 [s188,s187] ⟨h188,⟨h187,True.intro⟩⟩ (by decide +kernel)
  have h190 :=
    checkCertificate_sound z190 s190 [] True.intro (by decide +kernel)
  have h191 :=
    checkCertificate_sound z191 s191 [] True.intro (by decide +kernel)
  have h192 :=
    checkCertificate_sound z192 s192 [s191,s190] ⟨h191,⟨h190,True.intro⟩⟩ (by decide +kernel)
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
    checkCertificate_sound z198 s198 [s197] ⟨h197,True.intro⟩ (by decide +kernel)
  have h199 :=
    checkCertificate_sound z199 s199 [] True.intro (by decide +kernel)
  have h200 :=
    checkCertificate_sound z200 s200 [s195,s196,s194,s193,s192,s189,s198,s199] ⟨h195,⟨h196,⟨h194,⟨h193,⟨h192,⟨h189,⟨h198,⟨h199,True.intro⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  have h201 :=
    checkCertificate_sound z201 s201 [s19,s105,s164,s168,s167,s165,s184,s185,s183,s180,s173,s174,s175,s200] ⟨h19,⟨h105,⟨h164,⟨h168,⟨h167,⟨h165,⟨h184,⟨h185,⟨h183,⟨h180,⟨h173,⟨h174,⟨h175,⟨h200,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  exact h201

private theorem close0 : (State.power 27 40 7 2 4).Closed := allRoots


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

private theorem transport (h : (OddWeirdThreeSevenPrimeSevenCertificateArithmetic.State.power 27 40 7 2 4).Closed) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  change OddWeirdThreeSevenPrimeSevenCertificateArithmetic.Power 27 40 7 2 4 at h
  intro a aLower
  have run := h a aLower
  intro xs hlen q e hexp fits candidate
  have localFits : OddWeirdThreeSevenPrimeSevenCertificateCoordinates.TailFits (7 + 2) (xs ++ [(q,e)]) := by
    generalize hp : ((7 + 2):ℕ) = p at fits ⊢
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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  exact transport OddWeirdThreeSevenPrimeSevenCertificateArithmetic.close0
