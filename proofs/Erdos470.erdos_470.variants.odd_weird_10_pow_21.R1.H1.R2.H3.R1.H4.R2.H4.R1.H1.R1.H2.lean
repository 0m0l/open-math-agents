import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H2
-- Credit: @para1lel

/-!
Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H2`:
Every odd primitive abundant number `n < 10^21` with `9` distinct prime factors, `5 ∣ n`, and
`v_3(n) ∈ {7, 11}` is pseudoperfect.

Key idea (`5`-practicality with `3^4 = 81` lifting):
1. Both `σ(3^7) = 3280` and `σ(3^11) = 265720` are divisible by `40` and satisfy `σ(3^b)/3^b > 40/27`,
   so `10 ∣ (σ(n) - 2n)`, every proper divisor `m` with `3^b ‖ m` and `5 ∣ m` has deficiency gap
   `2m - σ(m) ≥ 10`, and `σ(3^(c+4)) = 81 * σ(3^c) + 40` for `c ∈ {3, 7}`.
2. `P5_mul_81` lifts `P5 (3^c * u)` to `P5 (3^(c+4) * u)` whenever `(27 * u).divisors` covers all
   multiples of `5` in `[0, 400]` (automatic once `P5 (27 * u)` holds and `σ(27 * u) - 27 * u ≥ 400`).
3. Thus any `P5 (27 * u)` with `27 * u ≥ 515` immediately lifts to `P5 (3^b * u)` for `b ∈ {7, 11}`.
4. Because `3^b * 5 ≥ 10935`, the size bound `n < 10^21` forces every subsequent prime-power step
   `5 * p_i ≤ σ(m) - m + 5`, and the 13-element divisor set `[1, 3, 5, 9, 15, 27, 45, 81, 135, 243, q, 3q, 5q]`
   of `3^7 * 5 * q` covers all multiples of `5` in `[0, 305]` for every prime `11 ≤ q ≤ 83` (and `[0, 355]`
   for `41 ≤ q ≤ 59`), handling all prime-exponent raisings cleanly before `pseudo_of_P5_last_prime`.
-/

namespace OddWeirdThree7or11

open Finset ArithmeticFunction
open scoped BigOperators

/- ### Section 1: Basic `sigma`, abundancy, and `Covers5` / `P5` infrastructure -/

private def Covers5 (D : Finset ℕ) (H : ℕ) : Prop :=
  ∀ z ≤ H, 5 ∣ z → ∃ T ⊆ D, T.sum id = z

private def P5 (m : ℕ) : Prop :=
  Covers5 m.properDivisors (sigma 1 m - m)

private lemma Covers5.mono {D D' : Finset ℕ} {H H' : ℕ}
    (h : Covers5 D H) (hD : D ⊆ D') (hH : H' ≤ H) : Covers5 D' H' := by
  intro z hz h5
  obtain ⟨T, hT, hsum⟩ := h z (hz.trans hH) h5
  exact ⟨T, hT.trans hD, hsum⟩

private lemma Covers5.extend {D : Finset ℕ} {H a : ℕ}
    (h : Covers5 D H) (hfresh : a ∉ D) (ha5 : 5 ∣ a) (hgap : a ≤ H + 5) :
    Covers5 (insert a D) (H + a) := by
  intro z hz h5
  by_cases hlow : z ≤ H
  · exact h.mono (Finset.subset_insert a D) le_rfl z hlow h5
  · have ha_le : a ≤ z := by
      obtain ⟨k, rfl⟩ := h5
      obtain ⟨j, rfl⟩ := ha5
      omega
    have hsub5 : 5 ∣ z - a := Nat.dvd_sub h5 ha5
    obtain ⟨T, hT, hsum⟩ := h (z - a) (by omega) hsub5
    have haT : a ∉ T := fun hmem => hfresh (hT hmem)
    refine ⟨insert a T, Finset.insert_subset_insert a hT, ?_⟩
    rw [Finset.sum_insert haT, hsum, id_eq]
    omega

private lemma sigma_eq_properDivisors_add (m : ℕ) :
    sigma 1 m = (∑ i ∈ m.properDivisors, i) + m := by
  rw [sigma_one_apply]
  exact Nat.sum_divisors_eq_sum_properDivisors_add_self

private lemma sigma_lt_two_mul_of_deficient {m : ℕ} (hdef : m.Deficient) :
    sigma 1 m < 2 * m := by
  rw [sigma_eq_properDivisors_add]
  change ∑ i ∈ m.properDivisors, i < m at hdef
  omega

private lemma two_mul_lt_sigma_of_abundant {m : ℕ} (hab : m.Abundant) :
    2 * m < sigma 1 m := by
  rw [sigma_eq_properDivisors_add]
  change m < ∑ i ∈ m.properDivisors, i at hab
  omega

private lemma properDivisors_sum_eq (m : ℕ) :
    m.properDivisors.sum id = sigma 1 m - m := by
  have h1 := sigma_eq_properDivisors_add m
  change ∑ x ∈ m.properDivisors, x = sigma 1 m - m
  omega

private lemma properDivisors_compl {m z : ℕ} (hz : z ≤ sigma 1 m - m)
    {T : Finset ℕ} (hT : T ⊆ m.properDivisors) (hsum : T.sum id = sigma 1 m - m - z) :
    ∃ T' ⊆ m.properDivisors, T'.sum id = z := by
  refine ⟨m.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hcomp := Finset.sum_sdiff hT (f := id)
  have hps := properDivisors_sum_eq m
  change (m.properDivisors \ T).sum id + T.sum id = m.properDivisors.sum id at hcomp
  rw [hsum, hps] at hcomp
  omega

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero =>
      simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one,
        Finset.sum_singleton, one_mul]
      have := hp.two_le; omega
    | succ e ih =>
      rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
      have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
        have := congrArg (· * p) ih
        linarith
      have := hp.two_le; omega
  rw [pow_succ] at h
  omega

private lemma sigma_prime_pow_lower_bound {p r : ℕ} (hp : p.Prime) (e : ℕ)
    (hr1 : 1 < r) (hr : r ≤ p) :
    sigma 1 (p ^ e) * (r - 1) < p ^ e * r := by
  have h1 := sigma_prime_pow_mul_pred_lt hp e
  have h2 : (r - 1) * p ≤ (p - 1) * r := by
    have hp1 : p ≤ r * p := Nat.le_mul_of_pos_left p (by omega)
    have hrp : r ≤ p * r := Nat.le_mul_of_pos_left r hp.pos
    have hL : (r - 1) * p = r * p - p := by rw [Nat.sub_mul, one_mul]
    have hR : (p - 1) * r = p * r - r := by rw [Nat.sub_mul, one_mul]
    have heq : r * p = p * r := mul_comm r p
    omega
  have hmul : (sigma 1 (p ^ e) * (r - 1)) * p < (p ^ e * r) * p := by
    calc (sigma 1 (p ^ e) * (r - 1)) * p
        = sigma 1 (p ^ e) * ((r - 1) * p) := by ring
      _ ≤ sigma 1 (p ^ e) * ((p - 1) * r) := Nat.mul_le_mul_left _ h2
      _ = (sigma 1 (p ^ e) * (p - 1)) * r := by ring
      _ < (p ^ e * p) * r := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = (p ^ e * r) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma sigma_ge_self (m : ℕ) (hm : 0 < m) : m ≤ sigma 1 m := by
  rw [sigma_one_apply]
  have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem

private lemma sigma_mul_prime_pow_eq {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u) (e : ℕ) :
    sigma 1 (u * p ^ (e + 1)) = p * sigma 1 (u * p ^ e) + sigma 1 u := by
  have hcop : Nat.Coprime u p := (hp.coprime_iff_not_dvd.mpr hpu).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right (e + 1)),
    isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e),
    sigma_prime_pow_succ hp e]
  ring

private lemma sigma_27 : sigma 1 27 = 40 := by decide +kernel

private lemma sigma_3_pow_3 : sigma 1 (3 ^ 3) = 40 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]; decide +kernel

private lemma sigma_3_pow_7 : sigma 1 (3 ^ 7) = 3280 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]; decide +kernel

private lemma sigma_3_pow_11 : sigma 1 (3 ^ 11) = 265720 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]; decide +kernel

private lemma sigma_five_pow_lower (a : ℕ) (ha : 1 ≤ a) :
    6 * 5 ^ a ≤ 5 * sigma 1 (5 ^ a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega,
      sigma_prime_pow_succ (by norm_num : Nat.Prime 5) (1 + k), pow_succ]
    linarith

private lemma sigma_three_pow_props {b : ℕ} (hb : b = 3 ∨ b = 7 ∨ b = 11) :
    40 ∣ sigma 1 (3 ^ b) ∧ 40 * 3 ^ b ≤ 27 * sigma 1 (3 ^ b) := by
  rcases hb with rfl | rfl | rfl
  · rw [sigma_3_pow_3]; decide
  · rw [sigma_3_pow_7]; decide
  · rw [sigma_3_pow_11]; decide

/-- Core arithmetic properties whenever `m = 3 ^ b * 5 ^ a * k` (`b ∈ {3, 7, 11}`, `a ≥ 1`, `3 ∤ k`, `5 ∤ k`). -/
private lemma core_props_b {m b a k : ℕ} (hm : m = 3 ^ b * 5 ^ a * k)
    (hb : b = 3 ∨ b = 7 ∨ b = 11) (ha : 1 ≤ a) (hk3 : ¬ 3 ∣ k) (hk5 : ¬ 5 ∣ k) (hk0 : 0 < k) :
    40 ∣ sigma 1 m ∧ 5 ∣ m ∧ 5 ∣ sigma 1 m - m ∧ 10 ∣ sigma 1 m ∧
      7 * m ≤ 9 * (sigma 1 m - m) ∧ 16 * m ≤ 9 * sigma 1 m := by
  have hcop3_5 : Nat.Coprime (3 ^ b) (5 ^ a) := ((by norm_num : Nat.Coprime 3 5).pow_left b).pow_right a
  have hcop3k : Nat.Coprime (3 ^ b) k :=
    ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr hk3).pow_left b
  have hcop5k : Nat.Coprime (5 ^ a) k :=
    ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr hk5).pow_left a
  have hcop_all : Nat.Coprime (3 ^ b * 5 ^ a) k := hcop3k.mul_left hcop5k
  have hsig : sigma 1 m = sigma 1 (3 ^ b) * sigma 1 (5 ^ a) * sigma 1 k := by
    rw [hm, isMultiplicative_sigma.map_mul_of_coprime hcop_all,
      isMultiplicative_sigma.map_mul_of_coprime hcop3_5]
  obtain ⟨h40_3, h3low⟩ := sigma_three_pow_props hb
  have h40 : 40 ∣ sigma 1 m := by
    rw [hsig, mul_assoc]; exact h40_3.mul_right _
  have h5m : 5 ∣ m := by
    rw [hm]
    have h5p : 5 ∣ 5 ^ a := dvd_pow_self 5 (by omega)
    exact (h5p.mul_left (3 ^ b)).mul_right k
  have h5s : 5 ∣ sigma 1 m := (by norm_num : 5 ∣ 40).trans h40
  have h10s : 10 ∣ sigma 1 m := (by norm_num : 10 ∣ 40).trans h40
  have h5sub : 5 ∣ sigma 1 m - m := Nat.dvd_sub h5s h5m
  have h5low := sigma_five_pow_lower a ha
  have hklow : k ≤ sigma 1 k := sigma_ge_self k hk0
  have h16 : 16 * m ≤ 9 * sigma 1 m := by
    rw [hsig, hm]
    have hprod1 : (40 * 3 ^ b) * (6 * 5 ^ a) ≤ (27 * sigma 1 (3 ^ b)) * (5 * sigma 1 (5 ^ a)) :=
      Nat.mul_le_mul h3low h5low
    have h1 : 16 * (3 ^ b * 5 ^ a) ≤ 9 * (sigma 1 (3 ^ b) * sigma 1 (5 ^ a)) := by linarith
    calc 16 * (3 ^ b * 5 ^ a * k) = 16 * (3 ^ b * 5 ^ a) * k := by ring
      _ ≤ 9 * (sigma 1 (3 ^ b) * sigma 1 (5 ^ a)) * sigma 1 k := Nat.mul_le_mul h1 hklow
      _ = 9 * (sigma 1 (3 ^ b) * sigma 1 (5 ^ a) * sigma 1 k) := by ring
  have hm_le_s : m ≤ sigma 1 m := sigma_ge_self m (by rw [hm]; positivity)
  have h7 : 7 * m ≤ 9 * (sigma 1 m - m) := by omega
  exact ⟨h40, h5m, h5sub, h10s, h7, h16⟩

private lemma deficient_gap_ge_ten {m : ℕ} (hdef : m.Deficient) (h5m : 5 ∣ m)
    (h10s : 10 ∣ sigma 1 m) : 10 ≤ 2 * m - sigma 1 m := by
  have hlt : sigma 1 m < 2 * m := sigma_lt_two_mul_of_deficient hdef
  have h10m : 10 ∣ 2 * m := by
    obtain ⟨t, rfl⟩ := h5m
    exact ⟨t, by ring⟩
  have hdvd : 10 ∣ 2 * m - sigma 1 m := Nat.dvd_sub h10m h10s
  exact Nat.le_of_dvd (by omega) hdvd

/- ### Section 2: Bitset DP soundness and finite base cases -/

private def bitset (ds : List ℕ) : ℕ :=
  ds.foldl (fun m d => m ||| (m <<< d)) 1

private lemma bitset_foldl_sound (ds : List ℕ) (S : Finset ℕ) (m : ℕ)
    (hdisj : ∀ d ∈ ds, d ∉ S) (hnd : ds.Nodup)
    (hm : ∀ z, m.testBit z = true → ∃ T ⊆ S, T.sum id = z) :
    ∀ z, (ds.foldl (fun acc d => acc ||| (acc <<< d)) m).testBit z = true →
      ∃ T ⊆ S ∪ ds.toFinset, T.sum id = z := by
  induction ds generalizing S m with
  | nil =>
    intro z hz
    obtain ⟨T, hT, hsum⟩ := hm z hz
    exact ⟨T, by simpa using hT, hsum⟩
  | cons d ds ih =>
    intro z hz
    simp only [List.foldl_cons] at hz
    rcases List.nodup_cons.mp hnd with ⟨hd_not, hnd_tail⟩
    have hdS : d ∉ S := hdisj d (by simp)
    have hnext := ih (insert d S) (m ||| (m <<< d))
      (fun x hx hmem => by
        rcases Finset.mem_insert.mp hmem with rfl | hS
        · exact hd_not hx
        · exact hdisj x (List.mem_cons_of_mem _ hx) hS)
      hnd_tail
      (fun w hw => by
        rw [Nat.testBit_lor, Bool.or_eq_true] at hw
        rcases hw with hw1 | hw2
        · obtain ⟨T, hT, hsum⟩ := hm w hw1
          exact ⟨T, hT.trans (Finset.subset_insert d S), hsum⟩
        · rw [Nat.testBit_shiftLeft] at hw2
          simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at hw2
          obtain ⟨T, hT, hsum⟩ := hm (w - d) hw2.2
          have hdT : d ∉ T := fun hmem => hdS (hT hmem)
          refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
          rw [Finset.sum_insert hdT, hsum, id_eq]
          omega)
      z hz
    obtain ⟨T, hT, hsum⟩ := hnext
    refine ⟨T, ?_, hsum⟩
    simpa [List.toFinset_cons, Finset.insert_union, Finset.union_insert] using hT

private lemma bitset_sound {ds : List ℕ} (hnd : ds.Nodup) {z : ℕ}
    (hz : (bitset ds).testBit z = true) :
    ∃ T ⊆ ds.toFinset, T.sum id = z := by
  have h := bitset_foldl_sound ds ∅ 1 (by simp) hnd (fun w hw => by
    have hw0 : w = 0 := by
      by_contra hne
      have hlt : 1 < 2 ^ w := one_lt_pow₀ (by omega) hne
      have hfalse := Nat.testBit_lt_two_pow hlt
      rw [hfalse] at hw
      exact Bool.false_ne_true hw
    subst hw0
    exact ⟨∅, Finset.Subset.rfl, by simp⟩) z hz
  simpa using h

private def checkAll5 (ds : List ℕ) (K : ℕ) : Bool :=
  let m := bitset ds
  (List.range (K + 1)).all (fun k => m.testBit (5 * k))

private def checkAll5Skip (ds : List ℕ) (K skip1 skip2 : ℕ) : Bool :=
  let m := bitset ds
  (List.range (K + 1)).all (fun k => k == skip1 || k == skip2 || m.testBit (5 * k))

private lemma covers5_of_checkAll5 {ds : List ℕ} {D : Finset ℕ} {K : ℕ}
    (hnd : ds.Nodup) (hsub : ∀ x ∈ ds, x ∈ D) (hchk : checkAll5 ds K = true) :
    Covers5 D (5 * K) := by
  intro z hz h5
  obtain ⟨k, rfl⟩ := h5
  have hk : k ∈ List.range (K + 1) := List.mem_range.mpr (by omega)
  have hbit : (bitset ds).testBit (5 * k) = true := by
    simp only [checkAll5, List.all_eq_true] at hchk
    exact hchk k hk
  obtain ⟨T, hT, hsum⟩ := bitset_sound hnd hbit
  refine ⟨T, hT.trans ?_, hsum⟩
  intro x hx
  exact hsub x (List.mem_toFinset.mp hx)

private lemma covers5_skip_of_checkAll5Skip {ds : List ℕ} {D : Finset ℕ} {K s1 s2 : ℕ}
    (hnd : ds.Nodup) (hsub : ∀ x ∈ ds, x ∈ D) (hchk : checkAll5Skip ds K s1 s2 = true) :
    ∀ z ≤ 5 * K, 5 ∣ z → z ≠ 5 * s1 → z ≠ 5 * s2 → ∃ T ⊆ D, T.sum id = z := by
  intro z hz h5 hne1 hne2
  obtain ⟨k, rfl⟩ := h5
  have hk : k ∈ List.range (K + 1) := List.mem_range.mpr (by omega)
  have hbit : (bitset ds).testBit (5 * k) = true := by
    simp only [checkAll5Skip, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
    have h1 := hchk k hk
    rcases h1 with (rfl | rfl) | hbit
    · exact (hne1 rfl).elim
    · exact (hne2 rfl).elim
    · exact hbit
  obtain ⟨T, hT, hsum⟩ := bitset_sound hnd hbit
  refine ⟨T, hT.trans ?_, hsum⟩
  intro x hx
  exact hsub x (List.mem_toFinset.mp hx)

private def propDivs135 (p : ℕ) : List ℕ :=
  [1, 3, 5, 9, 15, 27, 45, 135, p, 3 * p, 5 * p, 9 * p, 15 * p, 27 * p, 45 * p]

private lemma P5_135 : P5 135 := by
  have hsig : sigma 1 135 - 135 = 5 * 21 := by decide +kernel
  unfold P5; rw [hsig]
  exact covers5_of_checkAll5 (ds := [1, 3, 5, 9, 15, 27, 45])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma propDivs135_sub {p : ℕ} (hp : 1 < p) :
    ∀ x ∈ propDivs135 p, x ∈ (135 * p).properDivisors := by
  intro x hx
  simp only [propDivs135, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.mem_properDivisors.mpr ⟨⟨135 * p, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨45 * p, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨27 * p, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨15 * p, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨9 * p, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨5 * p, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨3 * p, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨p, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨135, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨45, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨27, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨15, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨9, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨5, by ring⟩, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨⟨3, by ring⟩, by omega⟩

private lemma sigma_prime_eq {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] at h
  omega

private lemma sigma_135_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp5 : p ≠ 5) :
    sigma 1 (135 * p) = 240 * (p + 1) := by
  have hcop : Nat.Coprime 135 p := by
    have h3 : Nat.Coprime 3 p := (Nat.coprime_primes (by norm_num) hp).mpr hp3.symm
    have h5 : Nat.Coprime 5 p := (Nat.coprime_primes (by norm_num) hp).mpr hp5.symm
    simpa only [show (135 : ℕ) = 3 ^ 3 * 5 by norm_num] using (h3.pow_left 3).mul_left h5
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
    (by decide +kernel : sigma 1 135 = 240), sigma_prime_eq hp]

private lemma P5_135_mul_23 : P5 (135 * 23) := by
  have hsig : sigma 1 (135 * 23) - 135 * 23 = 5 * 531 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  unfold P5; rw [hsig]
  exact covers5_of_checkAll5 (by decide +kernel) (propDivs135_sub (by omega)) (by decide +kernel)

private lemma P5_135_mul_29 : P5 (135 * 29) := by
  have hsig : sigma 1 (135 * 29) - 135 * 29 = 5 * 657 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  unfold P5; rw [hsig]
  exact covers5_of_checkAll5 (by decide +kernel) (propDivs135_sub (by omega)) (by decide +kernel)

private lemma P5_135_mul_31 : P5 (135 * 31) := by
  have hsig : sigma 1 (135 * 31) - 135 * 31 = 5 * 699 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  unfold P5; rw [hsig]
  exact covers5_of_checkAll5 (by decide +kernel) (propDivs135_sub (by omega)) (by decide +kernel)

private lemma P5_135_mul_37 : P5 (135 * 37) := by
  have hsig : sigma 1 (135 * 37) - 135 * 37 = 5 * 825 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  unfold P5; rw [hsig]
  exact covers5_of_checkAll5 (by decide +kernel) (propDivs135_sub (by omega)) (by decide +kernel)

private lemma P5_135_mul_61 : P5 (135 * 61) := by
  have hsig : sigma 1 (135 * 61) - 135 * 61 = 5 * 1329 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  unfold P5; rw [hsig]
  exact covers5_of_checkAll5 (by decide +kernel) (propDivs135_sub (by omega)) (by decide +kernel)

private lemma P5_135_mul_67 : P5 (135 * 67) := by
  have hsig : sigma 1 (135 * 67) - 135 * 67 = 5 * 1455 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  unfold P5; rw [hsig]
  exact covers5_of_checkAll5 (by decide +kernel) (propDivs135_sub (by omega)) (by decide +kernel)

private lemma P5_135_mul_71 : P5 (135 * 71) := by
  have hsig : sigma 1 (135 * 71) - 135 * 71 = 5 * 1539 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  unfold P5; rw [hsig]
  exact covers5_of_checkAll5 (by decide +kernel) (propDivs135_sub (by omega)) (by decide +kernel)

private lemma P5_skip_135_mul_43 :
    ∀ z ≤ sigma 1 (135 * 43) - 135 * 43, 5 ∣ z → z ≠ 110 → z ≠ 4645 →
      ∃ T ⊆ (135 * 43).properDivisors, T.sum id = z := by
  have hsig : sigma 1 (135 * 43) - 135 * 43 = 5 * 951 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  rw [hsig]
  exact covers5_skip_of_checkAll5Skip (s1 := 22) (s2 := 929)
    (by decide +kernel) (propDivs135_sub (by omega)) (by decide +kernel)

private lemma P5_skip_135_mul_47 :
    ∀ z ≤ sigma 1 (135 * 47) - 135 * 47, 5 ∣ z → z ≠ 130 → z ≠ 5045 →
      ∃ T ⊆ (135 * 47).properDivisors, T.sum id = z := by
  have hsig : sigma 1 (135 * 47) - 135 * 47 = 5 * 1035 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  rw [hsig]
  exact covers5_skip_of_checkAll5Skip (s1 := 26) (s2 := 1009)
    (by decide +kernel) (propDivs135_sub (by omega)) (by decide +kernel)

private lemma P5_skip_135_mul_53 :
    ∀ z ≤ sigma 1 (135 * 53) - 135 * 53, 5 ∣ z → z ≠ 120 → z ≠ 5685 →
      ∃ T ⊆ (135 * 53).properDivisors, T.sum id = z := by
  have hsig : sigma 1 (135 * 53) - 135 * 53 = 5 * 1161 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  rw [hsig]
  exact covers5_skip_of_checkAll5Skip (s1 := 24) (s2 := 1137)
    (by decide +kernel) (propDivs135_sub (by omega)) (by decide +kernel)

private lemma P5_skip_135_mul_59 :
    ∀ z ≤ sigma 1 (135 * 59) - 135 * 59, 5 ∣ z → z ≠ 130 → z ≠ 6305 →
      ∃ T ⊆ (135 * 59).properDivisors, T.sum id = z := by
  have hsig : sigma 1 (135 * 59) - 135 * 59 = 5 * 1287 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  rw [hsig]
  exact covers5_skip_of_checkAll5Skip (s1 := 26) (s2 := 1261)
    (by decide +kernel) (propDivs135_sub (by omega)) (by decide +kernel)

/- ### Section 3: Universal `P5` inductive lemmas and `3^4 = 81` lifting -/

/-- `P5 (27 * 5 ^ a)` holds for every `a ≥ 1`. -/
private lemma P5_27_mul_five_pow (a : ℕ) (ha : 1 ≤ a) : P5 (27 * 5 ^ a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction k with
  | zero => simpa using P5_135
  | succ k ih =>
    set P := 5 ^ (1 + k)
    set m := 27 * P
    have hpow : 27 * 5 ^ (1 + (k + 1)) = 5 * m := by
      simp only [m, P, show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ]
      ring
    rw [hpow]
    have hcop : Nat.Coprime 27 P := (by norm_num : Nat.Coprime 27 5).pow_right _
    have hcop' : Nat.Coprime 27 (5 ^ (1 + (k + 1))) := (by norm_num : Nat.Coprime 27 5).pow_right _
    have hsig_m : sigma 1 m = 40 * sigma 1 P := by
      simp only [m, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_27]
    have hsig_5m : sigma 1 (5 * m) = sigma 1 m + 200 * P := by
      rw [← hpow, isMultiplicative_sigma.map_mul_of_coprime hcop', sigma_27,
        show 1 + (k + 1) = (1 + k) + 1 by omega,
        sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5), Finset.sum_range_succ,
        ← sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5), hsig_m, pow_succ]
      change 40 * (sigma 1 P + P * 5) = 40 * sigma 1 P + 200 * P
      ring
    have hm_le : m ≤ sigma 1 m := sigma_ge_self m (by positivity)
    have h5low : 6 * P ≤ 5 * sigma 1 P := sigma_five_pow_lower (1 + k) (by omega)
    have hH0 : 21 * P ≤ sigma 1 m - m := by
      have : 48 * P ≤ 40 * sigma 1 P := by linarith
      simp only [hsig_m, m]; omega
    have hPpos : 0 < P := pow_pos (by omega) _
    have hnot5P : ¬ 5 * P ∣ m := by
      simp only [m, P]
      rw [mul_comm 5 (5 ^ (1 + k)), mul_comm 27 (5 ^ (1 + k)),
        Nat.mul_dvd_mul_iff_left (pow_pos (by omega) _)]
      decide
    have hnot1 : 5 * P ∉ m.properDivisors := fun hm1 =>
      hnot5P (Nat.mem_properDivisors.mp hm1).1
    have hnot2 : 15 * P ∉ insert (5 * P) m.properDivisors := by
      intro hm2
      rcases Finset.mem_insert.mp hm2 with heq | hm2
      · omega
      · exact hnot5P (dvd_trans ⟨3, by ring⟩ (Nat.mem_properDivisors.mp hm2).1)
    have hnot3 : 27 * P ∉ insert (15 * P) (insert (5 * P) m.properDivisors) := by
      intro hm3
      rcases Finset.mem_insert.mp hm3 with heq | hm3
      · omega
      · rcases Finset.mem_insert.mp hm3 with heq | hm3
        · omega
        · exact Nat.self_notMem_properDivisors (by simpa only [m] using hm3)
    have hnot4 : 45 * P ∉ insert (27 * P) (insert (15 * P) (insert (5 * P) m.properDivisors)) := by
      intro hm4
      rcases Finset.mem_insert.mp hm4 with heq | hm4
      · omega
      · rcases Finset.mem_insert.mp hm4 with heq | hm4
        · omega
        · rcases Finset.mem_insert.mp hm4 with heq | hm4
          · omega
          · exact hnot5P (dvd_trans ⟨9, by ring⟩ (Nat.mem_properDivisors.mp hm4).1)
    have h1 := ih.extend hnot1 ⟨P, rfl⟩ (by omega)
    have h2 := h1.extend hnot2 ⟨3 * P, by ring⟩ (by omega)
    have h3 := h2.extend hnot3 ((dvd_pow_self 5 (by omega) : 5 ∣ P).mul_left 27) (by omega)
    have h4 := h3.extend hnot4 ⟨9 * P, by ring⟩ (by omega)
    have hsub : insert (45 * P) (insert (27 * P) (insert (15 * P) (insert (5 * P) m.properDivisors))) ⊆
        (5 * m).properDivisors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [Nat.mem_properDivisors]; exact ⟨⟨3, by simp only [m]; ring⟩, by simp only [m]; omega⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [Nat.mem_properDivisors]; exact ⟨⟨5, by simp only [m]; ring⟩, by simp only [m]; omega⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · rw [Nat.mem_properDivisors]; exact ⟨⟨9, by simp only [m]; ring⟩, by simp only [m]; omega⟩
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · rw [Nat.mem_properDivisors]; exact ⟨⟨27, by simp only [m]; ring⟩, by simp only [m]; omega⟩
            · obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hx
              rw [Nat.mem_properDivisors]
              exact ⟨hd.trans (dvd_mul_left m 5), by omega⟩
    have hsum_eq : sigma 1 (5 * m) - 5 * m ≤
        sigma 1 m - m + 5 * P + 15 * P + 27 * P + 45 * P := by
      rw [hsig_5m]
      have : 5 * m = m + 108 * P := by simp only [m]; ring
      omega
    exact h4.mono hsub hsum_eq

/-- Lifting `P5 (3 ^ c * u)` to `P5 (3 ^ (c + 4) * u)` (`c ∈ {3, 7}`) using `σ(3^(c+4)) = 81 σ(3^c) + 40`. -/
private lemma P5_mul_81 {c u : ℕ} (hc : c = 3 ∨ c = 7) (hu0 : 0 < u)
    (h3u : ¬ 3 ∣ u) (h5u : 5 ∣ u)
    (hP5 : P5 (3 ^ c * u)) (hpref : Covers5 (27 * u).divisors 400) :
    P5 (3 ^ (c + 4) * u) := by
  set M := 3 ^ c * u
  set N := 3 ^ (c + 4) * u
  have hN_eq : N = 81 * M := by
    simp only [N, M]; rcases hc with rfl | rfl <;> ring
  have hM0 : 0 < M := by positivity
  have hcop_c : Nat.Coprime (3 ^ c) u :=
    ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3u).pow_left c
  have hcop_c4 : Nat.Coprime (3 ^ (c + 4)) u :=
    ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3u).pow_left (c + 4)
  have hsig_3 : sigma 1 (3 ^ (c + 4)) = 81 * sigma 1 (3 ^ c) + 40 := by
    rcases hc with rfl | rfl
    · rw [sigma_3_pow_7, sigma_3_pow_3]
    · rw [sigma_3_pow_11, sigma_3_pow_7]
  have h40_c : 40 ∣ sigma 1 (3 ^ c) := by
    rcases hc with rfl | rfl
    · rw [sigma_3_pow_3]
    · rw [sigma_3_pow_7]; decide
  have h13_c : 13 + 3 ^ c ≤ sigma 1 (3 ^ c) := by
    rcases hc with rfl | rfl
    · rw [sigma_3_pow_3]; decide
    · rw [sigma_3_pow_7]; decide
  have h27_le : 27 ≤ 3 ^ c := by
    rcases hc with rfl | rfl <;> decide
  have hsigN : sigma 1 N = 81 * sigma 1 M + 40 * sigma 1 u := by
    simp only [N, M]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_c4,
      isMultiplicative_sigma.map_mul_of_coprime hcop_c, hsig_3]
    ring
  have hM_le : M ≤ sigma 1 M := sigma_ge_self M hM0
  have hSN : sigma 1 N - N = 81 * (sigma 1 M - M) + 40 * sigma 1 u := by
    rw [hsigN, hN_eq, Nat.mul_sub_left_distrib]
    have : 81 * M ≤ 81 * sigma 1 M := Nat.mul_le_mul_left 81 hM_le
    omega
  have hdom : 40 * sigma 1 u ≤ 81 * (sigma 1 M - M) := by
    have hu_le : u ≤ sigma 1 u := sigma_ge_self u hu0
    have hsigM : sigma 1 M = sigma 1 (3 ^ c) * sigma 1 u :=
      isMultiplicative_sigma.map_mul_of_coprime hcop_c
    have h1 : 13 * sigma 1 u + 3 ^ c * sigma 1 u ≤ sigma 1 (3 ^ c) * sigma 1 u := by
      have := Nat.mul_le_mul_right (sigma 1 u) h13_c
      linarith
    have h2 : 3 ^ c * u ≤ 3 ^ c * sigma 1 u := Nat.mul_le_mul_left (3 ^ c) hu_le
    have h3 : 13 * sigma 1 u ≤ sigma 1 M - M := by simp only [hsigM, M]; omega
    omega
  have h5M : 5 ∣ M := h5u.mul_left _
  have h5sM : 5 ∣ sigma 1 M := by
    rw [show M = 3 ^ c * u from rfl, isMultiplicative_sigma.map_mul_of_coprime hcop_c]
    exact ((by norm_num : 5 ∣ 40).trans h40_c).mul_right _
  have h5SN : 5 ∣ sigma 1 N - N := by
    rw [hSN]
    exact dvd_add ((Nat.dvd_sub h5sM h5M).mul_left 81) ((by norm_num : 5 ∣ 40).mul_right _)
  have hcover_low : ∀ z ≤ 81 * (sigma 1 M - M), 5 ∣ z →
      ∃ T ⊆ N.properDivisors, T.sum id = z := by
    intro z hz h5z
    let q := z / 405
    let r := z % 405
    have hqr : 405 * q + r = z := Nat.div_add_mod z 405
    have hr_lt : r < 405 := Nat.mod_lt z (by omega)
    have h5r : 5 ∣ r := by
      have h5q : 5 ∣ 405 * q := ⟨81 * q, by ring⟩
      have hr_eq : r = z - 405 * q := by omega
      rw [hr_eq]; exact Nat.dvd_sub h5z h5q
    have hr_le : r ≤ 400 := by obtain ⟨k, hk⟩ := h5r; omega
    have h5q_le : 5 * q ≤ sigma 1 M - M := by omega
    obtain ⟨T1, hT1, hsum1⟩ := hP5 (5 * q) h5q_le ⟨q, rfl⟩
    obtain ⟨T2, hT2, hsum2⟩ := hpref r hr_le h5r
    let T1' := T1.image (81 * ·)
    have hT1'_sub : T1' ⊆ N.properDivisors := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hdM, hltM⟩ := Nat.mem_properDivisors.mp (hT1 hd)
      rw [Nat.mem_properDivisors, hN_eq]
      exact ⟨Nat.mul_dvd_mul_left 81 hdM, Nat.mul_lt_mul_of_pos_left hltM (by omega)⟩
    have hT2_sub : T2 ⊆ N.properDivisors := by
      intro x hx
      obtain ⟨hxu, _⟩ := Nat.mem_divisors.mp (hT2 hx)
      rw [Nat.mem_properDivisors]
      have h27dvd : 27 * u ∣ N := by
        simp only [N]
        have h3dvd : 27 ∣ 3 ^ (c + 4) := by rcases hc with rfl | rfl <;> decide
        exact Nat.mul_dvd_mul_right h3dvd u
      have hle : x ≤ 27 * u := Nat.le_of_dvd (by positivity) hxu
      have hlt : 27 * u < N := by
        have : 27 * u ≤ M := Nat.mul_le_mul_right u h27_le
        rw [hN_eq]; omega
      exact ⟨hxu.trans h27dvd, by omega⟩
    have hdisj : Disjoint T1' T2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨hxu, _⟩ := Nat.mem_divisors.mp (hT2 hx2)
      have h81 : 81 ∣ 27 * u := (dvd_mul_right 81 d).trans hxu
      have h3 : 3 ∣ u := by
        obtain ⟨t, ht⟩ := h81
        exact ⟨t, by omega⟩
      exact h3u h3
    have hsum1' : T1'.sum id = 405 * q := by
      have hinj : Function.Injective (fun d : ℕ => 81 * d) := fun a b hab =>
        Nat.eq_of_mul_eq_mul_left (by omega) hab
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      change ∑ d ∈ T1, 81 * d = 405 * q
      rw [← Finset.mul_sum]
      change 81 * T1.sum id = 405 * q
      rw [hsum1]; ring
    refine ⟨T1' ∪ T2, Finset.union_subset hT1'_sub hT2_sub, ?_⟩
    rw [Finset.sum_union hdisj, hsum1', hsum2, hqr]
  intro z hz h5z
  by_cases hlow : z ≤ 81 * (sigma 1 M - M)
  · exact hcover_low z hlow h5z
  · have hz' : sigma 1 N - N - z ≤ 81 * (sigma 1 M - M) := by omega
    have h5z' : 5 ∣ sigma 1 N - N - z := Nat.dvd_sub h5SN h5z
    obtain ⟨T, hT, hsum⟩ := hcover_low (sigma 1 N - N - z) hz' h5z'
    exact properDivisors_compl hz hT hsum

/-- Lift `P5 (27 * u)` with `400 ≤ σ(27 * u) - 27 * u` to `P5 (3 ^ b * u)` for `b ∈ {7, 11}`. -/
private lemma P5_lift_to_b {b u : ℕ} (hb : b = 7 ∨ b = 11) (hu0 : 0 < u)
    (h3u : ¬ 3 ∣ u) (h5u : 5 ∣ u) (hP5 : P5 (27 * u)) (h400 : 400 ≤ sigma 1 (27 * u) - 27 * u) :
    P5 (3 ^ b * u) := by
  have hpref : Covers5 (27 * u).divisors 400 :=
    hP5.mono Nat.properDivisors_subset_divisors h400
  have h7 : P5 (3 ^ 7 * u) :=
    P5_mul_81 (c := 3) (Or.inl rfl) hu0 h3u h5u (by simpa using hP5) hpref
  rcases hb with rfl | rfl
  · exact h7
  · exact P5_mul_81 (c := 7) (Or.inr rfl) hu0 h3u h5u h7 hpref

/-- Workhorse prime-power inductive lemma. -/
private lemma P5_mul_prime_by_prefix {u p e : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (hu0 : 0 < u) (h5u : 5 ∣ u) (h5su : 5 ∣ sigma 1 u)
    (hP5 : P5 (u * p ^ e)) (hpref : Covers5 u.divisors (5 * p - 5))
    (hdom : sigma 1 u ≤ p * (sigma 1 (u * p ^ e) - u * p ^ e)) :
    P5 (u * p ^ (e + 1)) := by
  set M := u * p ^ e
  set N := u * p ^ (e + 1)
  have hN_eq : N = p * M := by simp only [N, M, pow_succ]; ring
  have hM0 : 0 < M := Nat.mul_pos hu0 (pow_pos hp.pos e)
  have hsigN : sigma 1 N = p * sigma 1 M + sigma 1 u := sigma_mul_prime_pow_eq hp hpu e
  have hM_le : M ≤ sigma 1 M := sigma_ge_self M hM0
  have hSN : sigma 1 N - N = p * (sigma 1 M - M) + sigma 1 u := by
    rw [hsigN, hN_eq, Nat.mul_sub_left_distrib]
    have : p * M ≤ p * sigma 1 M := Nat.mul_le_mul_left p hM_le
    omega
  have h5M : 5 ∣ M := h5u.mul_right _
  have h5sM : 5 ∣ sigma 1 M := by
    have hcop : Nat.Coprime u (p ^ e) := (hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right e
    rw [show M = u * p ^ e from rfl, isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact h5su.mul_right _
  have h5SN : 5 ∣ sigma 1 N - N := by
    rw [hSN]
    exact dvd_add ((Nat.dvd_sub h5sM h5M).mul_left p) h5su
  have hcover_low : ∀ z ≤ p * (sigma 1 M - M), 5 ∣ z →
      ∃ T ⊆ N.properDivisors, T.sum id = z := by
    intro z hz h5z
    have h5p_pos : 0 < 5 * p := by have := hp.pos; omega
    let q := z / (5 * p)
    let r := z % (5 * p)
    have hqr : 5 * p * q + r = z := Nat.div_add_mod z (5 * p)
    have hr_lt : r < 5 * p := Nat.mod_lt z h5p_pos
    have h5r : 5 ∣ r := by
      have h5q : 5 ∣ 5 * p * q := ⟨p * q, by ring⟩
      have hr_eq : r = z - 5 * p * q := by omega
      rw [hr_eq]; exact Nat.dvd_sub h5z h5q
    have hr_le : r ≤ 5 * p - 5 := by obtain ⟨k, hk⟩ := h5r; omega
    have h5q_le : 5 * q ≤ sigma 1 M - M := by
      have : 5 * q * p ≤ (sigma 1 M - M) * p := by
        calc 5 * q * p = 5 * p * q := by ring
          _ ≤ z := by omega
          _ ≤ p * (sigma 1 M - M) := hz
          _ = (sigma 1 M - M) * p := by ring
      exact Nat.le_of_mul_le_mul_right this hp.pos
    obtain ⟨T1, hT1, hsum1⟩ := hP5 (5 * q) h5q_le ⟨q, rfl⟩
    obtain ⟨T2, hT2, hsum2⟩ := hpref r hr_le h5r
    let T1' := T1.image (p * ·)
    have hT1'_sub : T1' ⊆ N.properDivisors := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hdM, hltM⟩ := Nat.mem_properDivisors.mp (hT1 hd)
      rw [Nat.mem_properDivisors, hN_eq]
      exact ⟨Nat.mul_dvd_mul_left p hdM, Nat.mul_lt_mul_of_pos_left hltM hp.pos⟩
    have hT2_sub : T2 ⊆ N.properDivisors := by
      intro x hx
      obtain ⟨hxu, _⟩ := Nat.mem_divisors.mp (hT2 hx)
      rw [Nat.mem_properDivisors]
      refine ⟨hxu.trans (dvd_mul_right u _), ?_⟩
      have hle : x ≤ u := Nat.le_of_dvd hu0 hxu
      have hult : u < N := by
        have h1 : 1 < p ^ (e + 1) := one_lt_pow₀ hp.one_lt (by omega)
        simpa using Nat.mul_lt_mul_of_pos_left h1 hu0
      omega
    have hdisj : Disjoint T1' T2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨hxu, _⟩ := Nat.mem_divisors.mp (hT2 hx2)
      exact hpu ((dvd_mul_right p d).trans hxu)
    have hsum1' : T1'.sum id = 5 * p * q := by
      have hinj : Function.Injective (fun d : ℕ => p * d) := fun a b hab =>
        Nat.eq_of_mul_eq_mul_left hp.pos hab
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      change ∑ d ∈ T1, p * d = 5 * p * q
      rw [← Finset.mul_sum]
      change p * T1.sum id = 5 * p * q
      rw [hsum1]; ring
    refine ⟨T1' ∪ T2, Finset.union_subset hT1'_sub hT2_sub, ?_⟩
    rw [Finset.sum_union hdisj, hsum1', hsum2, hqr]
  intro z hz h5z
  by_cases hlow : z ≤ p * (sigma 1 M - M)
  · exact hcover_low z hlow h5z
  · have hz' : sigma 1 N - N - z ≤ p * (sigma 1 M - M) := by omega
    have h5z' : 5 ∣ sigma 1 N - N - z := Nat.dvd_sub h5SN h5z
    obtain ⟨T, hT, hsum⟩ := hcover_low (sigma 1 N - N - z) hz' h5z'
    exact properDivisors_compl hz hT hsum

private lemma sigma_sub_mono_prime_pow {u p e : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u) :
    sigma 1 u - u ≤ sigma 1 (u * p ^ e) - u * p ^ e := by
  have hcop : Nat.Coprime u (p ^ e) := (hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
  have h1 : p ^ e ≤ sigma 1 (p ^ e) := sigma_ge_self _ (pow_pos hp.pos _)
  have h3 : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
  have h4 : (sigma 1 u - u) * 1 ≤ (sigma 1 u - u) * p ^ e := Nat.mul_le_mul_left _ h3
  have h5 : (sigma 1 u - u) * p ^ e = sigma 1 u * p ^ e - u * p ^ e := Nat.sub_mul _ _ _
  have h6 : sigma 1 u * p ^ e ≤ sigma 1 u * sigma 1 (p ^ e) := Nat.mul_le_mul_left _ h1
  omega

private lemma P5_mul_prime_pow {u p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpu : ¬ p ∣ u)
    (hu0 : 0 < u) (hdef : u.Deficient) (h5u : 5 ∣ u) (h5su : 5 ∣ sigma 1 u)
    (h7u : 7 * u ≤ 9 * (sigma 1 u - u))
    (hP5 : P5 u) (hgap : 5 * p ≤ sigma 1 u - u + 5) :
    ∀ e ≥ 1, P5 (u * p ^ e) := by
  have hsu_lt : sigma 1 u < 2 * u := sigma_lt_two_mul_of_deficient hdef
  have hpref : Covers5 u.divisors (5 * p - 5) :=
    hP5.mono Nat.properDivisors_subset_divisors (by omega)
  intro e he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  clear he
  induction k with
  | zero =>
    have hdom : sigma 1 u ≤ p * (sigma 1 (u * p ^ 0) - u * p ^ 0) := by
      simp only [pow_zero, mul_one]
      have h3 : 3 * (sigma 1 u - u) ≤ p * (sigma 1 u - u) := Nat.mul_le_mul_right _ hp3
      omega
    simpa only [add_zero] using P5_mul_prime_by_prefix (e := 0) hp hpu hu0 h5u h5su
      (by simpa using hP5) hpref hdom
  | succ k ih =>
    have hdom : sigma 1 u ≤ p * (sigma 1 (u * p ^ (1 + k)) - u * p ^ (1 + k)) := by
      have hM_le := sigma_sub_mono_prime_pow (e := 1 + k) hp hpu
      have h3 : 3 * (sigma 1 u - u) ≤ p * (sigma 1 u - u) := Nat.mul_le_mul_right _ hp3
      have h4 : p * (sigma 1 u - u) ≤ p * (sigma 1 (u * p ^ (1 + k)) - u * p ^ (1 + k)) :=
        Nat.mul_le_mul_left p hM_le
      omega
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
    exact P5_mul_prime_by_prefix hp hpu hu0 h5u h5su ih hpref hdom

private lemma P5_raise_prime_pow {u p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpu : ¬ p ∣ u)
    (hu0 : 0 < u) (hdef : u.Deficient) (h5u : 5 ∣ u) (h5su : 5 ∣ sigma 1 u)
    (h7u : 7 * u ≤ 9 * (sigma 1 u - u))
    (hP5 : P5 (u * p)) (hpref : Covers5 u.divisors (5 * p - 5)) :
    ∀ e ≥ 1, P5 (u * p ^ e) := by
  have hsu_lt : sigma 1 u < 2 * u := sigma_lt_two_mul_of_deficient hdef
  intro e he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  clear he
  induction k with
  | zero => simpa using hP5
  | succ k ih =>
    have hdom : sigma 1 u ≤ p * (sigma 1 (u * p ^ (1 + k)) - u * p ^ (1 + k)) := by
      have hM_le := sigma_sub_mono_prime_pow (e := 1 + k) hp hpu
      have h3 : 3 * (sigma 1 u - u) ≤ p * (sigma 1 u - u) := Nat.mul_le_mul_right _ hp3
      have h4 : p * (sigma 1 u - u) ≤ p * (sigma 1 (u * p ^ (1 + k)) - u * p ^ (1 + k)) :=
        Nat.mul_le_mul_left p hM_le
      omega
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
    exact P5_mul_prime_by_prefix hp hpu hu0 h5u h5su ih hpref hdom

private lemma P5_of_one_hole {M p h : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M)
    (hM0 : 0 < M) (h5M : 5 ∣ M) (h5sM : 5 ∣ sigma 1 M) (h5h : 5 ∣ h)
    (hh_pos : 0 < h) (hh_lt : h < 5 * p)
    (hroom : 15 * p + h ≤ sigma 1 M - M)
    (hdom : sigma 1 M ≤ p * (sigma 1 M - M))
    (hskip : ∀ z ≤ sigma 1 M - M, 5 ∣ z → z ≠ h → z ≠ sigma 1 M - M - h →
      ∃ T ⊆ M.properDivisors, T.sum id = z)
    (hh_wit : ∃ T ⊆ (M * p).properDivisors, T.sum id = h) :
    P5 (M * p) := by
  set S := sigma 1 M - M
  set N := M * p
  have hN_eq : N = p * M := mul_comm M p
  have hsigN : sigma 1 N = p * sigma 1 M + sigma 1 M := by
    have := sigma_mul_prime_pow_eq (e := 0) hp hpM
    simpa only [N, zero_add, pow_one, pow_zero, mul_one] using this
  have hM_le : M ≤ sigma 1 M := sigma_ge_self M hM0
  have hSN : sigma 1 N - N = p * S + sigma 1 M := by
    rw [hsigN, hN_eq, Nat.mul_sub_left_distrib]
    have : p * M ≤ p * sigma 1 M := Nat.mul_le_mul_left p hM_le
    omega
  have h5S : 5 ∣ S := Nat.dvd_sub h5sM h5M
  have h5SN : 5 ∣ sigma 1 N - N := by
    rw [hSN]; exact dvd_add (h5S.mul_left p) h5sM
  have hcover_low : ∀ z ≤ p * S, 5 ∣ z → ∃ T ⊆ N.properDivisors, T.sum id = z := by
    intro z hz h5z
    by_cases hzh : z = h
    · exact hzh ▸ hh_wit
    have h5p_pos : 0 < 5 * p := by have := hp.pos; omega
    let q := z / (5 * p)
    let r := z % (5 * p)
    have hqr : 5 * p * q + r = z := Nat.div_add_mod z (5 * p)
    have hr_lt : r < 5 * p := Nat.mod_lt z h5p_pos
    have h5r : 5 ∣ r := by
      have h5q : 5 ∣ 5 * p * q := ⟨p * q, by ring⟩
      have hr_eq : r = z - 5 * p * q := by omega
      rw [hr_eq]; exact Nat.dvd_sub h5z h5q
    have h5q_le : 5 * q ≤ S := by
      have : 5 * q * p ≤ S * p := by
        calc 5 * q * p = 5 * p * q := by ring
          _ ≤ z := by omega
          _ ≤ p * S := hz
          _ = S * p := by ring
      exact Nat.le_of_mul_le_mul_right this hp.pos
    have hsplit_ok : ∃ q' r', 5 * p * q' + r' = z ∧ 5 * q' ≤ S ∧ 5 * q' ≠ h ∧
        5 * q' ≠ S - h ∧ r' ≤ S ∧ 5 ∣ r' ∧ r' ≠ h ∧ r' ≠ S - h := by
      by_cases h0 : r ≠ h ∧ 5 * q ≠ h ∧ 5 * q ≠ S - h
      · exact ⟨q, r, hqr, h5q_le, h0.2.1, h0.2.2, by omega, h5r, h0.1, by omega⟩
      · have hq1 : 1 ≤ q := by
          by_contra! hq0
          have hqeq : q = 0 := by omega
          have hreq : r = z := by rw [hqeq, mul_zero, zero_add] at hqr; exact hqr
          apply h0
          refine ⟨by omega, by omega, by omega⟩
        by_cases h1 : 5 * (q - 1) ≠ h ∧ 5 * (q - 1) ≠ S - h
        · refine ⟨q - 1, r + 5 * p, ?_, by omega, h1.1, h1.2, by omega,
            dvd_add h5r ⟨p, rfl⟩, by omega, by omega⟩
          have : 5 * p * (q - 1) + 5 * p = 5 * p * q := by
            have : q = (q - 1) + 1 := by omega
            calc 5 * p * (q - 1) + 5 * p = 5 * p * ((q - 1) + 1) := by ring
              _ = 5 * p * q := by rw [← this]
          omega
        · have hq2 : 2 ≤ q := by obtain ⟨kh, rfl⟩ := h5h; omega
          refine ⟨q - 2, r + 10 * p, ?_, by omega, ?_, ?_, by omega,
            dvd_add h5r ⟨2 * p, by ring⟩, by omega, by omega⟩
          · have : q = (q - 2) + 2 := by omega
            have : 5 * p * (q - 2) + 10 * p = 5 * p * q := by
              calc 5 * p * (q - 2) + 10 * p = 5 * p * ((q - 2) + 2) := by ring
                _ = 5 * p * q := by rw [← this]
            omega
          · omega
          · omega
    obtain ⟨q', r', heq, hq'le, hq'1, hq'2, hr'le, h5r', hr'1, hr'2⟩ := hsplit_ok
    obtain ⟨T1, hT1, hsum1⟩ := hskip (5 * q') hq'le ⟨q', rfl⟩ hq'1 hq'2
    obtain ⟨T2, hT2, hsum2⟩ := hskip r' hr'le h5r' hr'1 hr'2
    let T1' := T1.image (p * ·)
    have hT1'_sub : T1' ⊆ N.properDivisors := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hdM, hltM⟩ := Nat.mem_properDivisors.mp (hT1 hd)
      rw [Nat.mem_properDivisors, hN_eq]
      exact ⟨Nat.mul_dvd_mul_left p hdM, Nat.mul_lt_mul_of_pos_left hltM hp.pos⟩
    have hT2_sub : T2 ⊆ N.properDivisors := by
      intro x hx
      obtain ⟨hdM, hltM⟩ := Nat.mem_properDivisors.mp (hT2 hx)
      rw [Nat.mem_properDivisors]
      refine ⟨hdM.trans (dvd_mul_right M p), ?_⟩
      have : M < M * p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hM0
      omega
    have hdisj : Disjoint T1' T2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨hdM, _⟩ := Nat.mem_properDivisors.mp (hT2 hx2)
      exact hpM ((dvd_mul_right p d).trans hdM)
    have hsum1' : T1'.sum id = 5 * p * q' := by
      have hinj : Function.Injective (fun d : ℕ => p * d) := fun a b hab =>
        Nat.eq_of_mul_eq_mul_left hp.pos hab
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      change ∑ d ∈ T1, p * d = 5 * p * q'
      rw [← Finset.mul_sum]
      change p * T1.sum id = 5 * p * q'
      rw [hsum1]; ring
    refine ⟨T1' ∪ T2, Finset.union_subset hT1'_sub hT2_sub, ?_⟩
    rw [Finset.sum_union hdisj, hsum1', hsum2, heq]
  intro z hz h5z
  by_cases hlow : z ≤ p * S
  · exact hcover_low z hlow h5z
  · have hz' : sigma 1 N - N - z ≤ p * S := by omega
    have h5z' : 5 ∣ sigma 1 N - N - z := Nat.dvd_sub h5SN h5z
    obtain ⟨T, hT, hsum⟩ := hcover_low (sigma 1 N - N - z) hz' h5z'
    exact properDivisors_compl hz hT hsum

private lemma P5_135_43_41 : P5 (135 * 43 * 41) := by
  have hsig : sigma 1 (135 * 43) = 10560 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  apply P5_of_one_hole (h := 110) (by decide +kernel) (by decide) (by omega)
    (by decide) (by rw [hsig]; decide) (by decide) (by omega) (by omega)
    (by rw [hsig]; omega) (by rw [hsig]; omega)
    (by intro z hz h5 h1 h2; rw [hsig] at h2; exact P5_skip_135_mul_43 z hz h5 h1 h2)
    ⟨{1, 3, 5, 15, 41, 45}, by decide +kernel, by decide +kernel⟩

private lemma P5_135_47_41 : P5 (135 * 47 * 41) := by
  have hsig : sigma 1 (135 * 47) = 11520 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  apply P5_of_one_hole (h := 130) (by decide +kernel) (by decide) (by omega)
    (by decide) (by rw [hsig]; decide) (by decide) (by omega) (by omega)
    (by rw [hsig]; omega) (by rw [hsig]; omega)
    (by intro z hz h5 h1 h2; rw [hsig] at h2; exact P5_skip_135_mul_47 z hz h5 h1 h2)
    ⟨{3, 5, 9, 27, 41, 45}, by decide +kernel, by decide +kernel⟩

private lemma P5_135_47_43 : P5 (135 * 47 * 43) := by
  have hsig : sigma 1 (135 * 47) = 11520 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  apply P5_of_one_hole (h := 130) (by decide +kernel) (by decide) (by omega)
    (by decide) (by rw [hsig]; decide) (by decide) (by omega) (by omega)
    (by rw [hsig]; omega) (by rw [hsig]; omega)
    (by intro z hz h5 h1 h2; rw [hsig] at h2; exact P5_skip_135_mul_47 z hz h5 h1 h2)
    ⟨{1, 5, 9, 27, 43, 45}, by decide +kernel, by decide +kernel⟩

private lemma P5_135_53_43 : P5 (135 * 53 * 43) := by
  have hsig : sigma 1 (135 * 53) = 12960 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  apply P5_of_one_hole (h := 120) (by decide +kernel) (by decide) (by omega)
    (by decide) (by rw [hsig]; decide) (by decide) (by omega) (by omega)
    (by rw [hsig]; omega) (by rw [hsig]; omega)
    (by intro z hz h5 h1 h2; rw [hsig] at h2; exact P5_skip_135_mul_53 z hz h5 h1 h2)
    ⟨{3, 5, 9, 15, 43, 45}, by decide +kernel, by decide +kernel⟩

private lemma P5_135_53_47 : P5 (135 * 53 * 47) := by
  have hsig : sigma 1 (135 * 53) = 12960 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  apply P5_of_one_hole (h := 120) (by decide +kernel) (by decide) (by omega)
    (by decide) (by rw [hsig]; decide) (by decide) (by omega) (by omega)
    (by rw [hsig]; omega) (by rw [hsig]; omega)
    (by intro z hz h5 h1 h2; rw [hsig] at h2; exact P5_skip_135_mul_53 z hz h5 h1 h2)
    ⟨{1, 3, 9, 15, 45, 47}, by decide +kernel, by decide +kernel⟩

private lemma P5_135_59_41 : P5 (135 * 59 * 41) := by
  have hsig : sigma 1 (135 * 59) = 14400 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  apply P5_of_one_hole (h := 130) (by decide +kernel) (by decide) (by omega)
    (by decide) (by rw [hsig]; decide) (by decide) (by omega) (by omega)
    (by rw [hsig]; omega) (by rw [hsig]; omega)
    (by intro z hz h5 h1 h2; rw [hsig] at h2; exact P5_skip_135_mul_59 z hz h5 h1 h2)
    ⟨{3, 5, 9, 27, 41, 45}, by decide +kernel, by decide +kernel⟩

private lemma P5_135_59_43 : P5 (135 * 59 * 43) := by
  have hsig : sigma 1 (135 * 59) = 14400 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  apply P5_of_one_hole (h := 130) (by decide +kernel) (by decide) (by omega)
    (by decide) (by rw [hsig]; decide) (by decide) (by omega) (by omega)
    (by rw [hsig]; omega) (by rw [hsig]; omega)
    (by intro z hz h5 h1 h2; rw [hsig] at h2; exact P5_skip_135_mul_59 z hz h5 h1 h2)
    ⟨{1, 5, 9, 27, 43, 45}, by decide +kernel, by decide +kernel⟩

private lemma P5_135_59_53 : P5 (135 * 59 * 53) := by
  have hsig : sigma 1 (135 * 59) = 14400 := by
    rw [sigma_135_mul_prime (by decide +kernel) (by decide) (by decide)]
  apply P5_of_one_hole (h := 130) (by decide +kernel) (by decide) (by omega)
    (by decide) (by rw [hsig]; decide) (by decide) (by omega) (by omega)
    (by rw [hsig]; omega) (by rw [hsig]; omega)
    (by intro z hz h5 h1 h2; rw [hsig] at h2; exact P5_skip_135_mul_59 z hz h5 h1 h2)
    ⟨{3, 5, 9, 15, 45, 53}, by decide +kernel, by decide +kernel⟩

/- ### Section 4: Pseudoperfectness from `P5` on the 8-prime core -/

private lemma pseudo_of_excess_subset {n : ℕ} (hn : 0 < n) (hab : n.Abundant)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors) (hsum : T.sum id = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  have hgt : 2 * n < sigma 1 n := two_mul_lt_sigma_of_abundant hab
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hcomp := Finset.sum_sdiff hT (f := id)
  have hps := properDivisors_sum_eq n
  change (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id at hcomp
  rw [hsum, hps] at hcomp
  change (n.properDivisors \ T).sum id = n
  omega

private lemma pseudo_of_P5 {n : ℕ} (hn : 0 < n) (hab : n.Abundant)
    (h5n : 5 ∣ n) (h5sn : 5 ∣ sigma 1 n) (hP5 : P5 n) : n.Pseudoperfect := by
  have hgt : 2 * n < sigma 1 n := two_mul_lt_sigma_of_abundant hab
  have h5E : 5 ∣ sigma 1 n - 2 * n := Nat.dvd_sub h5sn (h5n.mul_left 2)
  obtain ⟨T, hT, hsum⟩ := hP5 (sigma 1 n - 2 * n) (by omega) h5E
  exact pseudo_of_excess_subset hn hab hT hsum

private lemma pseudo_of_P5_last_prime {n m p e b a k : ℕ}
    (hn_eq : n = m * p ^ e) (hp : p.Prime) (hp3 : 3 ≤ p) (hpm : ¬ p ∣ m) (he : 1 ≤ e)
    (hab : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hm_eq : m = 3 ^ b * 5 ^ a * k) (hb : b = 7 ∨ b = 11) (ha : 1 ≤ a)
    (hk3 : ¬ 3 ∣ k) (hk5 : ¬ 5 ∣ k) (hk0 : 0 < k) (hP5 : P5 m) :
    n.Pseudoperfect := by
  have hm0 : 0 < m := by rw [hm_eq]; positivity
  have hn0 : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hm0 (pow_pos hp.pos e)
  have hm_prop : m ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hn_eq]
    exact ⟨dvd_mul_right m _, by
      have h1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      simpa using Nat.mul_lt_mul_of_pos_left h1 hm0⟩
  have hm_def : m.Deficient := hprim m hm_prop
  obtain ⟨h40m, h5m, _, _, h7m, _⟩ := core_props_b hm_eq (Or.inr hb) ha hk3 hk5 hk0
  have h5sm : 5 ∣ sigma 1 m := (by norm_num : 5 ∣ 40).trans h40m
  have h5n : 5 ∣ n := by rw [hn_eq]; exact h5m.mul_right _
  have h5sn : 5 ∣ sigma 1 n := by
    have hcop : Nat.Coprime m (p ^ e) := (hp.coprime_iff_not_dvd.mpr hpm).symm.pow_right e
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact h5sm.mul_right _
  by_cases hbig : m ≤ 10 * p
  · set M := m * p ^ (e - 1)
    have hM_prop : M ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_eq]
      have hpe : p ^ (e - 1) * p = p ^ e := by rw [← pow_succ, Nat.sub_add_cancel he]
      refine ⟨⟨p, by simp only [M]; rw [mul_assoc, hpe]⟩, ?_⟩
      have hlt : p ^ (e - 1) < p ^ e := by
        rw [← hpe]; simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos _)
      exact Nat.mul_lt_mul_of_pos_left hlt hm0
    have hM_def : M.Deficient := hprim M hM_prop
    have hM_eq : M = 3 ^ b * 5 ^ a * (k * p ^ (e - 1)) := by simp only [M, hm_eq]; ring
    have hkp3 : ¬ 3 ∣ k * p ^ (e - 1) := by
      intro hd
      rcases (by norm_num : Nat.Prime 3).dvd_mul.mp hd with h3k | h3p
      · exact hk3 h3k
      · have h3eq : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
          ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h3p)
        have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 (by rcases hb with rfl | rfl <;> omega)
        exact hpm (h3eq ▸ (by rw [hm_eq]; exact (h3b.mul_right _).mul_right _))
    have hkp5 : ¬ 5 ∣ k * p ^ (e - 1) := by
      intro hd
      rcases (by norm_num : Nat.Prime 5).dvd_mul.mp hd with h5k | h5p
      · exact hk5 h5k
      · have h5eq : 5 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
          ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5p)
        exact hpm (h5eq ▸ h5m)
    obtain ⟨_, h5M, _, h10sM, _, _⟩ := core_props_b hM_eq (Or.inr hb) ha hkp3 hkp5
      (Nat.mul_pos hk0 (pow_pos hp.pos _))
    have hgap : 10 ≤ 2 * M - sigma 1 M := deficient_gap_ge_ten hM_def h5M h10sM
    have hsig_n : sigma 1 n = p * sigma 1 M + sigma 1 m := by
      have h1 : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
      rw [hn_eq, h1]; exact sigma_mul_prime_pow_eq hp hpm (e - 1)
    have hn_pM : n = p * M := by
      have h1 : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
      rw [hn_eq, h1, pow_succ]; simp only [M]; ring
    have hM_lt : sigma 1 M < 2 * M := sigma_lt_two_mul_of_deficient hM_def
    have hE_le : sigma 1 n - 2 * n ≤ sigma 1 m - m := by
      rw [hsig_n, hn_pM]
      have h10p : 10 * p ≤ p * (2 * M - sigma 1 M) := by
        calc 10 * p = p * 10 := mul_comm 10 p
          _ ≤ p * (2 * M - sigma 1 M) := Nat.mul_le_mul_left p hgap
      have hsub : p * (2 * M - sigma 1 M) = 2 * (p * M) - p * sigma 1 M := by
        rw [Nat.mul_sub_left_distrib]; ring_nf
      have : p * sigma 1 M ≤ 2 * (p * M) := by
        have := Nat.mul_le_mul_left p (le_of_lt hM_lt); linarith
      omega
    have h5E : 5 ∣ sigma 1 n - 2 * n := Nat.dvd_sub h5sn (h5n.mul_left 2)
    obtain ⟨T, hT, hsum⟩ := hP5 (sigma 1 n - 2 * n) hE_le h5E
    have hsub : m.properDivisors ⊆ n.properDivisors := by
      intro x hx
      obtain ⟨hxm, hltm⟩ := Nat.mem_properDivisors.mp hx
      obtain ⟨hmn, hltn⟩ := Nat.mem_properDivisors.mp hm_prop
      exact Nat.mem_properDivisors.mpr ⟨hxm.trans hmn, hltm.trans hltn⟩
    exact pseudo_of_excess_subset hn0 hab (hT.trans hsub) hsum
  · have h5p : 5 * p ≤ sigma 1 m - m + 5 := by omega
    have hP5n : P5 n := by
      rw [hn_eq]
      exact P5_mul_prime_pow hp hp3 hpm hm0 hm_def h5m h5sm h7m hP5 h5p e he
    exact pseudo_of_P5 hn0 hab h5n h5sn hP5n

/- ### Section 5: Prefix coverage of `[0, 305]` and `[0, 355]` by `3^7 * 5 * q` -/

private def smallDivs375 (q : ℕ) : List ℕ :=
  [1, 3, 5, 9, 15, 27, 45, 81, 135, 243, q, 3 * q, 5 * q]

private lemma smallDivs375_sub {q : ℕ} (hq : 0 < q) :
    ∀ x ∈ smallDivs375 q, x ∈ (3 ^ 7 * 5 * q).divisors := by
  intro x hx
  simp only [smallDivs375, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.mem_divisors.mpr ⟨⟨10935 * q, by ring⟩, by positivity⟩
  · exact Nat.mem_divisors.mpr ⟨⟨3645 * q, by ring⟩, by positivity⟩
  · exact Nat.mem_divisors.mpr ⟨⟨2187 * q, by ring⟩, by positivity⟩
  · exact Nat.mem_divisors.mpr ⟨⟨1215 * q, by ring⟩, by positivity⟩
  · exact Nat.mem_divisors.mpr ⟨⟨729 * q, by ring⟩, by positivity⟩
  · exact Nat.mem_divisors.mpr ⟨⟨405 * q, by ring⟩, by positivity⟩
  · exact Nat.mem_divisors.mpr ⟨⟨243 * q, by ring⟩, by positivity⟩
  · exact Nat.mem_divisors.mpr ⟨⟨135 * q, by ring⟩, by positivity⟩
  · exact Nat.mem_divisors.mpr ⟨⟨81 * q, by ring⟩, by positivity⟩
  · exact Nat.mem_divisors.mpr ⟨⟨45 * q, by ring⟩, by positivity⟩
  · exact Nat.mem_divisors.mpr ⟨⟨10935, by ring⟩, by positivity⟩
  · exact Nat.mem_divisors.mpr ⟨⟨3645, by ring⟩, by positivity⟩
  · exact Nat.mem_divisors.mpr ⟨⟨2187, by ring⟩, by positivity⟩

private def primes11to83 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

private def primes41to59 : List ℕ :=
  [41, 43, 47, 53, 59]

private lemma check_primes11to83_305 :
    primes11to83.all (fun q => (smallDivs375 q).Nodup && checkAll5 (smallDivs375 q) 61) = true := by
  decide +kernel

private lemma check_primes41to59_355 :
    primes41to59.all (fun q => (smallDivs375 q).Nodup && checkAll5 (smallDivs375 q) 71) = true := by
  decide +kernel

private lemma covers5_305_of_11to83 {u q : ℕ} (hu : 0 < u) (hdvd : 3 ^ 7 * 5 * q ∣ u)
    (hq : q.Prime) (hlo : 11 ≤ q) (hhi : q ≤ 83) :
    Covers5 u.divisors 305 := by
  have hmem : q ∈ primes11to83 := by
    have hchk : (List.range 84).all (fun x =>
        !decide (Nat.Prime x ∧ 11 ≤ x ∧ x ≤ 83) || decide (x ∈ primes11to83)) = true := by
      decide +kernel
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hchk
    exact (hchk q (List.mem_range.mpr (by omega))).resolve_left (fun h => h ⟨hq, hlo, hhi⟩)
  have h := check_primes11to83_305
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hnd, hchk⟩ := h q hmem
  have hc := covers5_of_checkAll5 (D := (3 ^ 7 * 5 * q).divisors) hnd (smallDivs375_sub (by omega)) hchk
  exact hc.mono (Nat.divisors_subset_of_dvd hu.ne' hdvd) (by omega)

private lemma covers5_355_of_41to59 {u q : ℕ} (hu : 0 < u) (hdvd : 3 ^ 7 * 5 * q ∣ u)
    (hq : q.Prime) (hlo : 41 ≤ q) (hhi : q ≤ 59) :
    Covers5 u.divisors 355 := by
  have hmem : q ∈ primes41to59 := by
    have hchk : (List.range 60).all (fun x =>
        !decide (Nat.Prime x ∧ 41 ≤ x ∧ x ≤ 59) || decide (x ∈ primes41to59)) = true := by
      decide +kernel
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hchk
    exact (hchk q (List.mem_range.mpr (by omega))).resolve_left (fun h => h ⟨hq, hlo, hhi⟩)
  have h := check_primes41to59_355
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hnd, hchk⟩ := h q hmem
  have hc := covers5_of_checkAll5 (D := (3 ^ 7 * 5 * q).divisors) hnd (smallDivs375_sub (by omega)) hchk
  exact hc.mono (Nat.divisors_subset_of_dvd hu.ne' hdvd) (by omega)

/- ### Section 6: Prime gap, coprimality, size-bound, and abundancy helpers -/

private lemma next_prime_ge {p b : ℕ} (a : ℕ) (hp : p.Prime) (hlo : a ≤ p)
    (hnone : (List.range (b - a)).all (fun i => !decide (Nat.Prime (a + i))) = true) :
    b ≤ p := by
  by_contra! hlt
  have hi : p - a ∈ List.range (b - a) := List.mem_range.mpr (by omega)
  simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hnone
  have := hnone (p - a) hi
  have heq : a + (p - a) = p := by omega
  rw [heq] at this
  exact this hp

private lemma step_of_size_bound {m p k : ℕ} (hsize : m * p ^ k < 10 ^ 21)
    (h7m : 7 * m ≤ 9 * (sigma 1 m - m))
    (hcut : 10 ^ 21 ≤ m * ((7 * m) / 45) ^ k) :
    5 * p ≤ sigma 1 m - m + 5 := by
  by_contra! hbig
  have hp_ge : (7 * m) / 45 ≤ p := by omega
  have hpow : ((7 * m) / 45) ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_ge k
  have hmul : m * ((7 * m) / 45) ^ k ≤ m * p ^ k := Nat.mul_le_mul_left m hpow
  omega

private lemma coprime_list_prod_right {a : ℕ} {l : List ℕ} (h : ∀ x ∈ l, Nat.Coprime a x) :
    Nat.Coprime a l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons]
    exact (h x (by simp)).mul_right (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma pairwise_ne_of_lt {l : List ℕ} (h : l.Pairwise (· < ·)) : l.Pairwise (· ≠ ·) :=
  h.imp fun hlt => ne_of_lt hlt

private lemma coprime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    Nat.Coprime p q :=
  (Nat.coprime_primes hp hq).mpr (ne_of_lt hlt)

private lemma not_dvd_five_pow {r q1 q2 q3 q4 q5 a1 a2 a3 a4 a5 : ℕ}
    (hr : r.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime) (hq5 : q5.Prime)
    (h1 : r < q1) (h2 : r < q2) (h3 : r < q3) (h4 : r < q4) (h5 : r < q5) :
    ¬ r ∣ q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by
  have c := fun q (hq : q.Prime) (hlt : r < q) (a : ℕ) =>
    ((Nat.coprime_primes hr hq).mpr (ne_of_lt hlt)).pow_right a
  exact hr.coprime_iff_not_dvd.mp
    (((((c q1 hq1 h1 a1).mul_right (c q2 hq2 h2 a2)).mul_right
      (c q3 hq3 h3 a3)).mul_right (c q4 hq4 h4 a4)).mul_right (c q5 hq5 h5 a5))

private lemma not_dvd_3b5_five_pow {b p q1 q2 q3 q4 q5 a1 a2 a3 a4 a5 : ℕ}
    (hp : p.Prime) (hp11 : 11 ≤ p)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime) (hq5 : q5.Prime)
    (h1 : p ≠ q1) (h2 : p ≠ q2) (h3 : p ≠ q3) (h4 : p ≠ q4) (h5 : p ≠ q5) :
    ¬ p ∣ 3 ^ b * 5 * (q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) := by
  have hc3 : Nat.Coprime p 3 := (Nat.coprime_primes hp (by norm_num)).mpr (by omega)
  have hc5 : Nat.Coprime p 5 := (Nat.coprime_primes hp (by norm_num)).mpr (by omega)
  have hc3b5 : Nat.Coprime p (3 ^ b * 5) := (hc3.pow_right b).mul_right hc5
  have c := fun q (hq : q.Prime) (hne : p ≠ q) (a : ℕ) =>
    ((Nat.coprime_primes hp hq).mpr hne).pow_right a
  exact hp.coprime_iff_not_dvd.mp
    (hc3b5.mul_right (((((c q1 hq1 h1 a1).mul_right (c q2 hq2 h2 a2)).mul_right
      (c q3 hq3 h3 a3)).mul_right (c q4 hq4 h4 a4)).mul_right (c q5 hq5 h5 a5)))

private lemma P5_raise_3b5_cofactor {n b k p e : ℕ}
    (hb : b = 7 ∨ b = 11) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpu : ¬ p ∣ 3 ^ b * 5 * k)
    (hk3 : ¬ 3 ∣ k) (hk5 : ¬ 5 ∣ k) (hk0 : 0 < k)
    (hdvd_n : 3 ^ b * 5 * k * p ^ e ∣ n) (hlt_n : 3 ^ b * 5 * k < n)
    (hP5 : P5 (3 ^ b * 5 * k * p)) (hpref : Covers5 (3 ^ b * 5 * k).divisors (5 * p - 5))
    (he : 1 ≤ e) :
    P5 (3 ^ b * 5 * k * p ^ e) := by
  have hu_eq : 3 ^ b * 5 * k = 3 ^ b * 5 ^ 1 * k := by ring
  obtain ⟨h40, h5, _, _, h7, _⟩ := core_props_b hu_eq (Or.inr hb) (by omega) hk3 hk5 hk0
  have hu_def : (3 ^ b * 5 * k).Deficient :=
    hprim (3 ^ b * 5 * k) (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right (3 ^ b * 5 * k) _).trans hdvd_n, hlt_n⟩)
  exact P5_raise_prime_pow hp hp3 hpu (by positivity) hu_def h5
    ((by norm_num : 5 ∣ 40).trans h40) h7 hP5 hpref e he

private lemma abundancy_contra_list {n m : ℕ} {qs rs : List ℕ}
    (hab : n.Abundant)
    (hprod : n = m * (qs.map fun q => q ^ n.factorization q).prod)
    (hprime : ∀ q ∈ qs, q.Prime)
    (hpair : qs.Pairwise (· ≠ ·))
    (hcopm : ∀ q ∈ qs, Nat.Coprime m q)
    (hfor : List.Forall₂ (fun q r => 1 < r ∧ r ≤ q) qs rs)
    (hnum : ℕ) (hden : ℕ) (hden0 : 0 < hden)
    (hm_ub : sigma 1 m * hden ≤ m * hnum)
    (hineq : hnum * rs.prod ≤ 2 * hden * (rs.map (· - 1)).prod) :
    False := by
  have hsig_gt : 2 * n < sigma 1 n := two_mul_lt_sigma_of_abundant hab
  have htail : ∀ (qs' rs' : List ℕ),
      (∀ q ∈ qs', q.Prime) → qs'.Pairwise (· ≠ ·) →
      List.Forall₂ (fun q r => 1 < r ∧ r ≤ q) qs' rs' →
      sigma 1 (qs'.map fun q => q ^ n.factorization q).prod * (rs'.map (· - 1)).prod ≤
        (qs'.map fun q => q ^ n.factorization q).prod * rs'.prod := by
    intro qs' rs'
    induction qs' generalizing rs' with
    | nil =>
      intro _ _ hfor'
      cases hfor'
      simp [isMultiplicative_sigma.map_one]
    | cons q qt ih =>
      intro hp' hpw' hfor'
      cases hfor' with
      | cons hqr hft =>
        rename_i r rt
        have hqp : q.Prime := hp' q (by simp)
        have hpw_cons := List.pairwise_cons.mp hpw'
        have hcop_tail : Nat.Coprime (q ^ n.factorization q) (qt.map fun x => x ^ n.factorization x).prod := by
          apply coprime_list_prod_right
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have hne : q ≠ x := hpw_cons.1 x hx
          have hxp : x.Prime := hp' x (List.mem_cons_of_mem _ hx)
          exact ((Nat.coprime_primes hqp hxp).mpr hne).pow _ _
        simp only [List.map_cons, List.prod_cons]
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop_tail]
        have h1 : sigma 1 (q ^ n.factorization q) * (r - 1) ≤ q ^ n.factorization q * r :=
          le_of_lt (sigma_prime_pow_lower_bound hqp _ hqr.1 hqr.2)
        have h2 := ih rt (fun x hx => hp' x (List.mem_cons_of_mem _ hx)) hpw_cons.2 hft
        calc (sigma 1 (q ^ n.factorization q) * sigma 1 (qt.map fun x => x ^ n.factorization x).prod) *
              ((r - 1) * (rt.map (· - 1)).prod)
            = (sigma 1 (q ^ n.factorization q) * (r - 1)) *
              (sigma 1 (qt.map fun x => x ^ n.factorization x).prod * (rt.map (· - 1)).prod) := by ring
          _ ≤ (q ^ n.factorization q * r) *
              ((qt.map fun x => x ^ n.factorization x).prod * rt.prod) := Nat.mul_le_mul h1 h2
          _ = (q ^ n.factorization q * (qt.map fun x => x ^ n.factorization x).prod) *
              (r * rt.prod) := by ring
  have hcop_all : Nat.Coprime m (qs.map fun q => q ^ n.factorization q).prod := by
    apply coprime_list_prod_right
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact (hcopm q hq).pow_right _
  have hsig_n : sigma 1 n = sigma 1 m * sigma 1 (qs.map fun q => q ^ n.factorization q).prod := by
    conv_lhs => rw [hprod]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_all]
  have htail_le := htail qs rs hprime hpair hfor
  have hr_pos : 0 < (rs.map (· - 1)).prod := by
    apply List.prod_pos
    intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    have h1 : 1 < r := by
      have : ∀ (qs' rs' : List ℕ), List.Forall₂ (fun q r => 1 < r ∧ r ≤ q) qs' rs' →
          ∀ r ∈ rs', 1 < r := by
        intro qs' rs' hf
        induction hf with
        | nil => intro _ hm; simp at hm
        | cons hab _ ih =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hab.1
          · exact ih x hx
      exact this qs rs hfor r hr
    omega
  have hmul_pos : 0 < hden * (rs.map (· - 1)).prod := Nat.mul_pos hden0 hr_pos
  have hcomb : sigma 1 n * (hden * (rs.map (· - 1)).prod) ≤
      2 * n * (hden * (rs.map (· - 1)).prod) := by
    calc sigma 1 n * (hden * (rs.map (· - 1)).prod)
        = (sigma 1 m * hden) *
          (sigma 1 (qs.map fun q => q ^ n.factorization q).prod * (rs.map (· - 1)).prod) := by
            rw [hsig_n]; ring
      _ ≤ (m * hnum) *
          ((qs.map fun q => q ^ n.factorization q).prod * rs.prod) := Nat.mul_le_mul hm_ub htail_le
      _ = (m * (qs.map fun q => q ^ n.factorization q).prod) * (hnum * rs.prod) := by ring
      _ = n * (hnum * rs.prod) := by rw [← hprod]
      _ ≤ n * (2 * hden * (rs.map (· - 1)).prod) := Nat.mul_le_mul_left n hineq
      _ = 2 * n * (hden * (rs.map (· - 1)).prod) := by ring
  have hle : sigma 1 n ≤ 2 * n := Nat.le_of_mul_le_mul_right hcomb hmul_pos
  omega

private lemma proper_abundant_forbidden {n d : ℕ} (ha : n.Abundant)
    (hprim : ∀ q ∈ n.properDivisors, q.Deficient) (hc : n.primeFactors.card = 9)
    (hd : d ∣ n) (hcard : d.primeFactors.card ≠ 9) (hab : d.Abundant) : False := by
  have hne : d ≠ n := fun h => hcard (h.symm ▸ hc)
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd ha.pos hd) hne
  exact (Nat.deficient_iff_not_abundant_and_not_perfect hab.pos.ne').mp
    (hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)) |>.1 hab

private lemma prime_pos_exp {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p := by
  have hne : n.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  omega

/-- Extend `P5` through a chain of 4 primes `p₃, p₄, p₅, p₆` when `m2 = 3^b * 5^a * k2 ≥ 19305`. -/
private lemma extend_four_primes_b {n m2 p3 p4 p5 p6 p7 b a k2 : ℕ}
    (hn : n < 10 ^ 21) (hn0 : 0 < n) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hm2_eq : m2 = 3 ^ b * 5 ^ a * k2) (hb : b = 7 ∨ b = 11) (ha : 1 ≤ a)
    (hk3 : ¬ 3 ∣ k2) (hk5 : ¬ 5 ∣ k2) (hk0 : 0 < k2) (hm2_ge : 19305 ≤ m2)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h17 : 17 ≤ p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hcop3 : Nat.Coprime m2 p3) (hcop4 : Nat.Coprime m2 p4)
    (hcop5 : Nat.Coprime m2 p5) (hcop6 : Nat.Coprime m2 p6)
    (e3 e4 e5 e6 e7 : ℕ) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hdvd_n : m2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 ∣ n)
    (hP5_2 : P5 m2) :
    P5 (m2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
  have hm2_0 : 0 < m2 := by omega
  have hle_n : m2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 ≤ n :=
    Nat.le_of_dvd hn0 hdvd_n
  have hp3_le : p3 ≤ p3 ^ e3 := Nat.le_self_pow (by omega) p3
  have hp4_le : p4 ≤ p4 ^ e4 := Nat.le_self_pow (by omega) p4
  have hp5_le : p5 ≤ p5 ^ e5 := Nat.le_self_pow (by omega) p5
  have hp6_le : p6 ≤ p6 ^ e6 := Nat.le_self_pow (by omega) p6
  have hp7_le : p7 ≤ p7 ^ e7 := Nat.le_self_pow (by omega) p7
  have h_not3 : ∀ p : ℕ, 17 ≤ p → p.Prime → ¬ 3 ∣ p := fun p h17p hpp h3p => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hpp).mp h3p; omega
  have h_not5 : ∀ p : ℕ, 17 ≤ p → p.Prime → ¬ 5 ∣ p := fun p h17p hpp h5p => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hpp).mp h5p; omega
  have hdef_of_prop : ∀ d, d ∣ m2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 → d.Deficient := by
    intro d hd
    have hdn : d ∣ n := hd.trans ((dvd_mul_right _ _).trans hdvd_n)
    have hlt : d < n := by
      have hpos6 : 0 < m2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
        have := hp3.pos; have := hp4.pos; have := hp5.pos; have := hp6.pos; positivity
      have h1 : d ≤ m2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := Nat.le_of_dvd hpos6 hd
      have h2 : 1 < p7 ^ e7 := one_lt_pow₀ hp7.one_lt (by omega)
      have h3 : m2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 <
          m2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
        simpa using Nat.mul_lt_mul_of_pos_left h2 hpos6
      omega
    exact hprim d (Nat.mem_properDivisors.mpr ⟨hdn, hlt⟩)
  -- Step 3
  obtain ⟨h40_2, h5_2, _, _, h7_2, _⟩ := core_props_b hm2_eq (Or.inr hb) ha hk3 hk5 hk0
  have h5s_2 : 5 ∣ sigma 1 m2 := (by norm_num : 5 ∣ 40).trans h40_2
  have hsize3 : m2 * p3 ^ 5 < 10 ^ 21 := by
    have hpow : p3 ^ 5 ≤ p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
      have h1 : p3 ≤ p4 ^ e4 := (le_of_lt h34).trans hp4_le
      have h2 : p3 ≤ p5 ^ e5 := (le_of_lt (h34.trans h45)).trans hp5_le
      have h3 : p3 ≤ p6 ^ e6 := (le_of_lt ((h34.trans h45).trans h56)).trans hp6_le
      have h4 : p3 ≤ p7 ^ e7 := (le_of_lt (((h34.trans h45).trans h56).trans h67)).trans hp7_le
      calc p3 ^ 5 = p3 * p3 * p3 * p3 * p3 := by ring
        _ ≤ p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by gcongr
    calc m2 * p3 ^ 5
        ≤ m2 * (p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := Nat.mul_le_mul_left m2 hpow
      _ = m2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by ring
      _ ≤ n := hle_n
      _ < 10 ^ 21 := hn
  have hcut3 : 10 ^ 21 ≤ m2 * ((7 * m2) / 45) ^ 5 := by
    have h1 : 3003 ≤ (7 * m2) / 45 := by omega
    calc (10 ^ 21 : ℕ) ≤ 19305 * 3003 ^ 5 := by norm_num
      _ ≤ m2 * ((7 * m2) / 45) ^ 5 := Nat.mul_le_mul hm2_ge (Nat.pow_le_pow_left h1 5)
  have hgap3 : 5 * p3 ≤ sigma 1 m2 - m2 + 5 := step_of_size_bound hsize3 h7_2 hcut3
  have hnotp3 : ¬ p3 ∣ m2 := hp3.coprime_iff_not_dvd.mp hcop3.symm
  have hdef2 : m2.Deficient := hdef_of_prop m2
    ((dvd_mul_right m2 _).trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))))
  have hP5_3 : P5 (m2 * p3 ^ e3) :=
    P5_mul_prime_pow hp3 (by omega) hnotp3 hm2_0 hdef2 h5_2 h5s_2 h7_2 hP5_2 hgap3 e3 he3
  -- Step 4
  set m3 := m2 * p3 ^ e3
  have hm3_eq : m3 = 3 ^ b * 5 ^ a * (k2 * p3 ^ e3) := by simp only [m3, hm2_eq]; ring
  have hk3_3 : ¬ 3 ∣ k2 * p3 ^ e3 := fun hd =>
    ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim hk3
      (fun h => h_not3 p3 h17 hp3 ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h))
  have hk5_3 : ¬ 5 ∣ k2 * p3 ^ e3 := fun hd =>
    ((by norm_num : Nat.Prime 5).dvd_mul.mp hd).elim hk5
      (fun h => h_not5 p3 h17 hp3 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h))
  have hk0_3 : 0 < k2 * p3 ^ e3 := Nat.mul_pos hk0 (pow_pos hp3.pos _)
  obtain ⟨h40_3, h5_3, _, _, h7_3, _⟩ := core_props_b hm3_eq (Or.inr hb) ha hk3_3 hk5_3 hk0_3
  have h5s_3 : 5 ∣ sigma 1 m3 := (by norm_num : 5 ∣ 40).trans h40_3
  have hm3_ge : 328185 ≤ m3 := by
    calc (328185 : ℕ) = 19305 * 17 := by norm_num
      _ ≤ m2 * p3 ^ e3 := Nat.mul_le_mul hm2_ge (h17.trans hp3_le)
  have hsize4 : m3 * p4 ^ 4 < 10 ^ 21 := by
    have hpow : p4 ^ 4 ≤ p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
      have h2 : p4 ≤ p5 ^ e5 := (le_of_lt h45).trans hp5_le
      have h3 : p4 ≤ p6 ^ e6 := (le_of_lt (h45.trans h56)).trans hp6_le
      have h4 : p4 ≤ p7 ^ e7 := (le_of_lt ((h45.trans h56).trans h67)).trans hp7_le
      calc p4 ^ 4 = p4 * p4 * p4 * p4 := by ring
        _ ≤ p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by gcongr
    calc m3 * p4 ^ 4
        ≤ m3 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := Nat.mul_le_mul_left m3 hpow
      _ = m2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by simp only [m3]; ring
      _ ≤ n := hle_n
      _ < 10 ^ 21 := hn
  have hcut4 : 10 ^ 21 ≤ m3 * ((7 * m3) / 45) ^ 4 := by
    have h1 : 51051 ≤ (7 * m3) / 45 := by omega
    calc (10 ^ 21 : ℕ) ≤ 328185 * 51051 ^ 4 := by norm_num
      _ ≤ m3 * ((7 * m3) / 45) ^ 4 := Nat.mul_le_mul hm3_ge (Nat.pow_le_pow_left h1 4)
  have hgap4 : 5 * p4 ≤ sigma 1 m3 - m3 + 5 := step_of_size_bound hsize4 h7_3 hcut4
  have hnotp4 : ¬ p4 ∣ m3 :=
    hp4.coprime_iff_not_dvd.mp (hcop4.mul_left ((coprime_of_lt hp3 hp4 h34).pow_left e3)).symm
  have hdef3 : m3.Deficient := hdef_of_prop m3
    ((dvd_mul_right m3 _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have hP5_4 : P5 (m3 * p4 ^ e4) :=
    P5_mul_prime_pow hp4 (by omega) hnotp4 (by omega) hdef3 h5_3 h5s_3 h7_3 hP5_3 hgap4 e4 he4
  -- Step 5
  set m4 := m3 * p4 ^ e4
  have hm4_eq : m4 = 3 ^ b * 5 ^ a * (k2 * p3 ^ e3 * p4 ^ e4) := by simp only [m4, hm3_eq]; ring
  have hk3_4 : ¬ 3 ∣ k2 * p3 ^ e3 * p4 ^ e4 := fun hd =>
    ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim hk3_3
      (fun h => h_not3 p4 (by omega) hp4 ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h))
  have hk5_4 : ¬ 5 ∣ k2 * p3 ^ e3 * p4 ^ e4 := fun hd =>
    ((by norm_num : Nat.Prime 5).dvd_mul.mp hd).elim hk5_3
      (fun h => h_not5 p4 (by omega) hp4 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h))
  have hk0_4 : 0 < k2 * p3 ^ e3 * p4 ^ e4 := Nat.mul_pos hk0_3 (pow_pos hp4.pos _)
  obtain ⟨h40_4, h5_4, _, _, h7_4, _⟩ := core_props_b hm4_eq (Or.inr hb) ha hk3_4 hk5_4 hk0_4
  have h5s_4 : 5 ∣ sigma 1 m4 := (by norm_num : 5 ∣ 40).trans h40_4
  have h19 : 19 ≤ p4 := next_prime_ge 18 hp4 (by omega) (by decide +kernel)
  have hm4_ge : 6235515 ≤ m4 := by
    calc (6235515 : ℕ) = 328185 * 19 := by norm_num
      _ ≤ m3 * p4 ^ e4 := Nat.mul_le_mul hm3_ge (h19.trans hp4_le)
  have hsize5 : m4 * p5 ^ 3 < 10 ^ 21 := by
    have hpow : p5 ^ 3 ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
      have h3 : p5 ≤ p6 ^ e6 := (le_of_lt h56).trans hp6_le
      have h4 : p5 ≤ p7 ^ e7 := (le_of_lt (h56.trans h67)).trans hp7_le
      calc p5 ^ 3 = p5 * p5 * p5 := by ring
        _ ≤ p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by gcongr
    calc m4 * p5 ^ 3
        ≤ m4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := Nat.mul_le_mul_left m4 hpow
      _ = m2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by simp only [m4, m3]; ring
      _ ≤ n := hle_n
      _ < 10 ^ 21 := hn
  have hcut5 : 10 ^ 21 ≤ m4 * ((7 * m4) / 45) ^ 3 := by
    have h1 : 969969 ≤ (7 * m4) / 45 := by omega
    calc (10 ^ 21 : ℕ) ≤ 6235515 * 969969 ^ 3 := by norm_num
      _ ≤ m4 * ((7 * m4) / 45) ^ 3 := Nat.mul_le_mul hm4_ge (Nat.pow_le_pow_left h1 3)
  have hgap5 : 5 * p5 ≤ sigma 1 m4 - m4 + 5 := step_of_size_bound hsize5 h7_4 hcut5
  have hnotp5 : ¬ p5 ∣ m4 :=
    hp5.coprime_iff_not_dvd.mp
      ((hcop5.mul_left ((coprime_of_lt hp3 hp5 (h34.trans h45)).pow_left e3)).mul_left
        ((coprime_of_lt hp4 hp5 h45).pow_left e4)).symm
  have hdef4 : m4.Deficient := hdef_of_prop m4 ((dvd_mul_right m4 _).trans (dvd_mul_right _ _))
  have hP5_5 : P5 (m4 * p5 ^ e5) :=
    P5_mul_prime_pow hp5 (by omega) hnotp5 (by omega) hdef4 h5_4 h5s_4 h7_4 hP5_4 hgap5 e5 he5
  -- Step 6
  set m5 := m4 * p5 ^ e5
  have hm5_eq : m5 = 3 ^ b * 5 ^ a * (k2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by simp only [m5, hm4_eq]; ring
  have hk3_5 : ¬ 3 ∣ k2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := fun hd =>
    ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim hk3_4
      (fun h => h_not3 p5 (by omega) hp5 ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h))
  have hk5_5 : ¬ 5 ∣ k2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := fun hd =>
    ((by norm_num : Nat.Prime 5).dvd_mul.mp hd).elim hk5_4
      (fun h => h_not5 p5 (by omega) hp5 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h))
  have hk0_5 : 0 < k2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := Nat.mul_pos hk0_4 (pow_pos hp5.pos _)
  obtain ⟨h40_5, h5_5, _, _, h7_5, _⟩ := core_props_b hm5_eq (Or.inr hb) ha hk3_5 hk5_5 hk0_5
  have h5s_5 : 5 ∣ sigma 1 m5 := (by norm_num : 5 ∣ 40).trans h40_5
  have h23 : 23 ≤ p5 := next_prime_ge 20 hp5 (by omega) (by decide +kernel)
  have hm5_ge : 143416845 ≤ m5 := by
    calc (143416845 : ℕ) = 6235515 * 23 := by norm_num
      _ ≤ m4 * p5 ^ e5 := Nat.mul_le_mul hm4_ge (h23.trans hp5_le)
  have hsize6 : m5 * p6 ^ 2 < 10 ^ 21 := by
    have hpow : p6 ^ 2 ≤ p6 ^ e6 * p7 ^ e7 := by
      have h4 : p6 ≤ p7 ^ e7 := (le_of_lt h67).trans hp7_le
      calc p6 ^ 2 = p6 * p6 := by ring
        _ ≤ p6 ^ e6 * p7 ^ e7 := by gcongr
    calc m5 * p6 ^ 2
        ≤ m5 * (p6 ^ e6 * p7 ^ e7) := Nat.mul_le_mul_left m5 hpow
      _ = m2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by simp only [m5, m4, m3]; ring
      _ ≤ n := hle_n
      _ < 10 ^ 21 := hn
  have hcut6 : 10 ^ 21 ≤ m5 * ((7 * m5) / 45) ^ 2 := by
    have h1 : 22309287 ≤ (7 * m5) / 45 := by omega
    calc (10 ^ 21 : ℕ) ≤ 143416845 * 22309287 ^ 2 := by norm_num
      _ ≤ m5 * ((7 * m5) / 45) ^ 2 := Nat.mul_le_mul hm5_ge (Nat.pow_le_pow_left h1 2)
  have hgap6 : 5 * p6 ≤ sigma 1 m5 - m5 + 5 := step_of_size_bound hsize6 h7_5 hcut6
  have hnotp6 : ¬ p6 ∣ m5 :=
    hp6.coprime_iff_not_dvd.mp
      (((hcop6.mul_left ((coprime_of_lt hp3 hp6 ((h34.trans h45).trans h56)).pow_left e3)).mul_left
        ((coprime_of_lt hp4 hp6 (h45.trans h56)).pow_left e4)).mul_left
        ((coprime_of_lt hp5 hp6 h56).pow_left e5)).symm
  have hdef5 : m5.Deficient := hdef_of_prop m5 (dvd_mul_right m5 _)
  exact P5_mul_prime_pow hp6 (by omega) hnotp6 (by omega) hdef5 h5_5 h5s_5 h7_5 hP5_5 hgap6 e6 he6

/- ### Section 7: Modular case split on `a = v_5(n)` and `p1` -/

private structure Ctx where
  n : ℕ
  hn : n < 10 ^ 21
  hab : n.Abundant
  hprim : ∀ d ∈ n.properDivisors, d.Deficient
  b : ℕ
  hb : b = 7 ∨ b = 11
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  p4 : ℕ
  p5 : ℕ
  p6 : ℕ
  p7 : ℕ
  a : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  e5 : ℕ
  e6 : ℕ
  e7 : ℕ
  he1_def : e1 = n.factorization p1
  he2_def : e2 = n.factorization p2
  he3_def : e3 = n.factorization p3
  he4_def : e4 = n.factorization p4
  he5_def : e5 = n.factorization p5
  he6_def : e6 = n.factorization p6
  he7_def : e7 = n.factorization p7
  hp1 : p1.Prime
  hp2 : p2.Prime
  hp3 : p3.Prime
  hp4 : p4.Prime
  hp5 : p5.Prime
  hp6 : p6.Prime
  hp7 : p7.Prime
  hp1_11 : 11 ≤ p1
  h12 : p1 < p2
  h23 : p2 < p3
  h34 : p3 < p4
  h45 : p4 < p5
  h56 : p5 < p6
  h67 : p6 < p7
  hs1 : ([p1, p2, p3, p4, p5, p6, p7] : List ℕ).Pairwise (· < ·)
  ha1 : 1 ≤ a
  he1 : 1 ≤ e1
  he2 : 1 ≤ e2
  he3 : 1 ≤ e3
  he4 : 1 ≤ e4
  he5 : 1 ≤ e5
  he6 : 1 ≤ e6
  he7 : 1 ≤ e7
  hn_prod : n = 3 ^ b * 5 ^ a * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7

private lemma Ctx.cop35 (C : Ctx) {q : ℕ} (h11 : 11 ≤ q) (hq : q.Prime) :
    Nat.Coprime (3 ^ C.b * 5 ^ C.a) q := by
  have hc3 : Nat.Coprime 3 q := (Nat.coprime_primes (by norm_num) hq).mpr (by omega)
  have hc5 : Nat.Coprime 5 q := (Nat.coprime_primes (by norm_num) hq).mpr (by omega)
  exact (hc3.pow_left C.b).mul_left (hc5.pow_left C.a)

private lemma Ctx.not3_q {q : ℕ} (h11 : 11 ≤ q) (hq : q.Prime) : ¬ 3 ∣ q := fun h => by
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h; omega

private lemma Ctx.not5_q {q : ℕ} (h11 : 11 ≤ q) (hq : q.Prime) : ¬ 5 ∣ q := fun h => by
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h; omega

private lemma Ctx.three7_dvd_3b (C : Ctx) : 3 ^ 7 ∣ 3 ^ C.b := by
  rcases C.hb with h | h
  · rw [h]
  · rw [h]; decide

private lemma Ctx.three_b_ge (C : Ctx) : 2187 ≤ 3 ^ C.b := by
  rcases C.hb with h | h <;> (rw [h]; norm_num)

private lemma Ctx.abundancy_3b5 (C : Ctx) (ha_eq : C.a = 1) (r1 r2 r3 r4 r5 r6 r7 : ℕ)
    (h1 : 1 < r1 ∧ r1 ≤ C.p1) (h2 : 1 < r2 ∧ r2 ≤ C.p2) (h3 : 1 < r3 ∧ r3 ≤ C.p3)
    (h4 : 1 < r4 ∧ r4 ≤ C.p4) (h5 : 1 < r5 ∧ r5 ≤ C.p5) (h6 : 1 < r6 ∧ r6 ≤ C.p6)
    (h7 : 1 < r7 ∧ r7 ≤ C.p7)
    (hineq : 9 * ([r1, r2, r3, r4, r5, r6, r7] : List ℕ).prod ≤
      2 * 5 * (([r1, r2, r3, r4, r5, r6, r7] : List ℕ).map (· - 1)).prod) :
    False := by
  have h3b5 : 3 ^ C.b * 5 ^ C.a = 3 ^ C.b * 5 := by rw [ha_eq, pow_one]
  have hm_ub : sigma 1 (3 ^ C.b * 5) * 5 ≤ (3 ^ C.b * 5) * 9 := by
    have hcop : Nat.Coprime (3 ^ C.b) 5 := (by norm_num : Nat.Coprime 3 5).pow_left C.b
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, (by decide +kernel : sigma 1 5 = 6)]
    have h3lt := le_of_lt (sigma_prime_pow_mul_pred_lt (by norm_num : Nat.Prime 3) C.b)
    linarith
  exact abundancy_contra_list (n := C.n) (m := 3 ^ C.b * 5)
    (qs := [C.p1, C.p2, C.p3, C.p4, C.p5, C.p6, C.p7])
    (rs := [r1, r2, r3, r4, r5, r6, r7]) C.hab
    (by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [← C.he1_def, ← C.he2_def, ← C.he3_def, ← C.he4_def, ← C.he5_def, ← C.he6_def, ← C.he7_def,
        C.hn_prod, h3b5]
      ring)
    (by simp [C.hp1, C.hp2, C.hp3, C.hp4, C.hp5, C.hp6, C.hp7])
    (pairwise_ne_of_lt C.hs1)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3b5 ▸ C.cop35 C.hp1_11 C.hp1
      · exact h3b5 ▸ C.cop35 (by have := C.hp1_11; have := C.h12; omega) C.hp2
      · exact h3b5 ▸ C.cop35 (by have := C.hp1_11; have := C.h12; have := C.h23; omega) C.hp3
      · exact h3b5 ▸ C.cop35 (by have := C.hp1_11; have := C.h12; have := C.h23; have := C.h34; omega) C.hp4
      · exact h3b5 ▸ C.cop35 (by have := C.hp1_11; have := C.h12; have := C.h23; have := C.h34; have := C.h45; omega) C.hp5
      · exact h3b5 ▸ C.cop35 (by have := C.hp1_11; have := C.h12; have := C.h23; have := C.h34; have := C.h45; have := C.h56; omega) C.hp6
      · exact h3b5 ▸ C.cop35 (by have := C.hp1_11; have := C.h12; have := C.h23; have := C.h34; have := C.h45; have := C.h56; have := C.h67; omega) C.hp7)
    (List.Forall₂.cons h1 (List.Forall₂.cons h2 (List.Forall₂.cons h3 (List.Forall₂.cons h4
      (List.Forall₂.cons h5 (List.Forall₂.cons h6 (List.Forall₂.cons h7 List.Forall₂.nil)))))))
    9 5 (by omega) hm_ub hineq

private lemma Ctx.finish_from_m6 (C : Ctx)
    (hP5_6 : P5 (3 ^ C.b * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 *
      C.p5 ^ C.e5 * C.p6 ^ C.e6)) :
    C.n.Pseudoperfect := by
  set m6 := 3 ^ C.b * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6
  set k6 := C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6
  have hm6_eq : m6 = 3 ^ C.b * 5 ^ C.a * k6 := by simp only [m6, k6]; ring
  have hcop7 : ¬ C.p7 ∣ m6 := by
    have hlt1 : C.p1 < C.p7 := ((((C.h12.trans C.h23).trans C.h34).trans C.h45).trans C.h56).trans C.h67
    have hlt2 : C.p2 < C.p7 := (((C.h23.trans C.h34).trans C.h45).trans C.h56).trans C.h67
    have hlt3 : C.p3 < C.p7 := ((C.h34.trans C.h45).trans C.h56).trans C.h67
    have hlt4 : C.p4 < C.p7 := (C.h45.trans C.h56).trans C.h67
    have hlt5 : C.p5 < C.p7 := C.h56.trans C.h67
    have hc : Nat.Coprime m6 C.p7 :=
      ((((((C.cop35 (by have := C.hp1_11; omega) C.hp7).mul_left
        ((coprime_of_lt C.hp1 C.hp7 hlt1).pow_left C.e1)).mul_left
        ((coprime_of_lt C.hp2 C.hp7 hlt2).pow_left C.e2)).mul_left
        ((coprime_of_lt C.hp3 C.hp7 hlt3).pow_left C.e3)).mul_left
        ((coprime_of_lt C.hp4 C.hp7 hlt4).pow_left C.e4)).mul_left
        ((coprime_of_lt C.hp5 C.hp7 hlt5).pow_left C.e5)).mul_left
        ((coprime_of_lt C.hp6 C.hp7 C.h67).pow_left C.e6)
    exact C.hp7.coprime_iff_not_dvd.mp hc.symm
  have hk3_6 : ¬ 3 ∣ k6 := by
    have h3 : Nat.Prime 3 := by norm_num
    have h1 : ¬ 3 ∣ C.p1 ^ C.e1 := h3.coprime_iff_not_dvd.mp
      (((Nat.coprime_primes h3 C.hp1).mpr (by have := C.hp1_11; omega)).pow_right C.e1)
    have h2 : ¬ 3 ∣ C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 :=
      not_dvd_five_pow h3 C.hp2 C.hp3 C.hp4 C.hp5 C.hp6
        (by have := C.hp1_11; have := C.h12; omega)
        (by have := C.hp1_11; have := C.h12; have := C.h23; omega)
        (by have := C.hp1_11; have := C.h12; have := C.h23; have := C.h34; omega)
        (by have := C.hp1_11; have := C.h12; have := C.h23; have := C.h34; have := C.h45; omega)
        (by have := C.hp1_11; have := C.h12; have := C.h23; have := C.h34; have := C.h45; have := C.h56; omega)
    intro hd
    rw [show k6 = C.p1 ^ C.e1 * (C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6) by simp only [k6]; ring] at hd
    exact (h3.dvd_mul.mp hd).elim h1 h2
  have hk5_6 : ¬ 5 ∣ k6 := by
    have h5 : Nat.Prime 5 := by norm_num
    have h1 : ¬ 5 ∣ C.p1 ^ C.e1 := h5.coprime_iff_not_dvd.mp
      (((Nat.coprime_primes h5 C.hp1).mpr (by have := C.hp1_11; omega)).pow_right C.e1)
    have h2 : ¬ 5 ∣ C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 :=
      not_dvd_five_pow h5 C.hp2 C.hp3 C.hp4 C.hp5 C.hp6
        (by have := C.hp1_11; have := C.h12; omega)
        (by have := C.hp1_11; have := C.h12; have := C.h23; omega)
        (by have := C.hp1_11; have := C.h12; have := C.h23; have := C.h34; omega)
        (by have := C.hp1_11; have := C.h12; have := C.h23; have := C.h34; have := C.h45; omega)
        (by have := C.hp1_11; have := C.h12; have := C.h23; have := C.h34; have := C.h45; have := C.h56; omega)
    intro hd
    rw [show k6 = C.p1 ^ C.e1 * (C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6) by simp only [k6]; ring] at hd
    exact (h5.dvd_mul.mp hd).elim h1 h2
  have hk0_6 : 0 < k6 := by
    have := C.hp1.pos; have := C.hp2.pos; have := C.hp3.pos
    have := C.hp4.pos; have := C.hp5.pos; have := C.hp6.pos; positivity
  exact pseudo_of_P5_last_prime C.hn_prod C.hp7 (by have := C.hp6.two_le; have := C.h67; omega)
    hcop7 C.he7 C.hab C.hprim hm6_eq C.hb C.ha1 hk3_6 hk5_6 hk0_6 hP5_6

private lemma Ctx.finish_from_m2 (C : Ctx)
    (hP5_2 : P5 (3 ^ C.b * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2)) :
    C.n.Pseudoperfect := by
  apply C.finish_from_m6
  set m2 := 3 ^ C.b * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2
  have h13 : 13 ≤ C.p2 := next_prime_ge 12 C.hp2 (by have := C.hp1_11; have := C.h12; omega) (by decide +kernel)
  have h17 : 17 ≤ C.p3 := next_prime_ge 14 C.hp3 (by have := C.h23; omega) (by decide +kernel)
  have hge : 19305 ≤ m2 := by
    have h3b := C.three_b_ge
    have h5a : 5 ≤ 5 ^ C.a := Nat.le_self_pow (by have := C.ha1; omega) 5
    have h11 : 11 ≤ C.p1 ^ C.e1 := C.hp1_11.trans (Nat.le_self_pow (by have := C.he1; omega) C.p1)
    have h13e : 13 ≤ C.p2 ^ C.e2 := h13.trans (Nat.le_self_pow (by have := C.he2; omega) C.p2)
    calc (19305 : ℕ) ≤ 2187 * 5 * 11 * 13 := by norm_num
      _ ≤ 3 ^ C.b * 5 ^ C.a * C.p1 ^ C.e1 * C.p2 ^ C.e2 := by gcongr
  have hcop_m2 : ∀ q : ℕ, C.p2 < q → q.Prime → Nat.Coprime m2 q := fun q hlt hq =>
    ((C.cop35 (by omega) hq).mul_left ((coprime_of_lt C.hp1 hq (C.h12.trans hlt)).pow_left C.e1)).mul_left
      ((coprime_of_lt C.hp2 hq hlt).pow_left C.e2)
  have hk3 : ¬ 3 ∣ C.p1 ^ C.e1 * C.p2 ^ C.e2 := fun hd =>
    ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim
      (fun h => Ctx.not3_q C.hp1_11 C.hp1 ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h))
      (fun h => Ctx.not3_q (by omega) C.hp2 ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h))
  have hk5 : ¬ 5 ∣ C.p1 ^ C.e1 * C.p2 ^ C.e2 := fun hd =>
    ((by norm_num : Nat.Prime 5).dvd_mul.mp hd).elim
      (fun h => Ctx.not5_q C.hp1_11 C.hp1 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h))
      (fun h => Ctx.not5_q (by omega) C.hp2 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h))
  exact extend_four_primes_b C.hn C.hab.pos C.hprim
    (show m2 = 3 ^ C.b * 5 ^ C.a * (C.p1 ^ C.e1 * C.p2 ^ C.e2) by simp only [m2]; ring)
    C.hb C.ha1 hk3 hk5 (Nat.mul_pos (pow_pos C.hp1.pos _) (pow_pos C.hp2.pos _)) hge
    C.hp3 C.hp4 C.hp5 C.hp6 C.hp7 h17 C.h34 C.h45 C.h56 C.h67
    (hcop_m2 C.p3 C.h23 C.hp3)
    (hcop_m2 C.p4 (C.h23.trans C.h34) C.hp4)
    (hcop_m2 C.p5 ((C.h23.trans C.h34).trans C.h45) C.hp5)
    (hcop_m2 C.p6 (((C.h23.trans C.h34).trans C.h45).trans C.h56) C.hp6)
    C.e3 C.e4 C.e5 C.e6 C.e7 C.he3 C.he4 C.he5 C.he6 C.he7 (by rw [C.hn_prod]) hP5_2

private lemma Ctx.finish_from_m1 (C : Ctx)
    (hP5_1 : P5 (3 ^ C.b * 5 ^ C.a * C.p1 ^ C.e1)) :
    C.n.Pseudoperfect := by
  set m1 := 3 ^ C.b * 5 ^ C.a * C.p1 ^ C.e1
  have hk3 : ¬ 3 ∣ C.p1 ^ C.e1 := fun h =>
    Ctx.not3_q C.hp1_11 C.hp1 ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h)
  have hk5 : ¬ 5 ∣ C.p1 ^ C.e1 := fun h =>
    Ctx.not5_q C.hp1_11 C.hp1 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h)
  have hk0 : 0 < C.p1 ^ C.e1 := pow_pos C.hp1.pos _
  obtain ⟨h40_1, h5_1, _, _, h7_1, _⟩ := core_props_b (rfl : m1 = 3 ^ C.b * 5 ^ C.a * C.p1 ^ C.e1)
    (Or.inr C.hb) C.ha1 hk3 hk5 hk0
  have h5s_1 : 5 ∣ sigma 1 m1 := (by norm_num : 5 ∣ 40).trans h40_1
  have hm1_0 : 0 < m1 := by positivity
  have hm1_def : m1.Deficient := by
    have htail_gt : 1 < C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 := by
      have h1 : 1 < C.p2 ^ C.e2 := one_lt_pow₀ C.hp2.one_lt (by have := C.he2; omega)
      have hpos : 0 < C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 := by
        have := C.hp3.pos; have := C.hp4.pos; have := C.hp5.pos; have := C.hp6.pos; have := C.hp7.pos
        positivity
      calc 1 < C.p2 ^ C.e2 := h1
        _ ≤ C.p2 ^ C.e2 * (C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7) :=
            Nat.le_mul_of_pos_right _ hpos
        _ = _ := by ring
    have heq : C.n = m1 * (C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7) := by
      rw [C.hn_prod]; simp only [m1]; ring
    have hlt : m1 < C.n := by rw [heq]; simpa using Nat.mul_lt_mul_of_pos_left htail_gt hm1_0
    exact C.hprim m1 (Nat.mem_properDivisors.mpr ⟨⟨_, heq⟩, hlt⟩)
  have hm1_big : 5100 ≤ m1 := by
    have h3b := C.three_b_ge
    have h5a : 5 ≤ 5 ^ C.a := Nat.le_self_pow (by have := C.ha1; omega) 5
    have h11 : 11 ≤ C.p1 ^ C.e1 := C.hp1_11.trans (Nat.le_self_pow (by have := C.he1; omega) C.p1)
    calc (5100 : ℕ) ≤ 2187 * 5 * 11 := by norm_num
      _ ≤ 3 ^ C.b * 5 ^ C.a * C.p1 ^ C.e1 := by gcongr
  have hsize2 : m1 * C.p2 ^ 6 < 10 ^ 21 := by
    have hpow : C.p2 ^ 6 ≤ C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 := by
      have h1 : C.p2 ≤ C.p2 ^ C.e2 := Nat.le_self_pow (by have := C.he2; omega) C.p2
      have h2 : C.p2 ≤ C.p3 ^ C.e3 := (le_of_lt C.h23).trans (Nat.le_self_pow (by have := C.he3; omega) C.p3)
      have h3 : C.p2 ≤ C.p4 ^ C.e4 := (le_of_lt (C.h23.trans C.h34)).trans (Nat.le_self_pow (by have := C.he4; omega) C.p4)
      have h4 : C.p2 ≤ C.p5 ^ C.e5 := (le_of_lt ((C.h23.trans C.h34).trans C.h45)).trans (Nat.le_self_pow (by have := C.he5; omega) C.p5)
      have h5 : C.p2 ≤ C.p6 ^ C.e6 := (le_of_lt (((C.h23.trans C.h34).trans C.h45).trans C.h56)).trans (Nat.le_self_pow (by have := C.he6; omega) C.p6)
      have h6 : C.p2 ≤ C.p7 ^ C.e7 := (le_of_lt ((((C.h23.trans C.h34).trans C.h45).trans C.h56).trans C.h67)).trans (Nat.le_self_pow (by have := C.he7; omega) C.p7)
      calc C.p2 ^ 6 = C.p2 * C.p2 * C.p2 * C.p2 * C.p2 * C.p2 := by ring
        _ ≤ C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 := by gcongr
    calc m1 * C.p2 ^ 6
        ≤ m1 * (C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7) :=
          Nat.mul_le_mul_left m1 hpow
      _ = C.n := by rw [C.hn_prod]; simp only [m1]; ring
      _ < 10 ^ 21 := C.hn
  have hcut2 : 10 ^ 21 ≤ m1 * ((7 * m1) / 45) ^ 6 := by
    have h1 : 793 ≤ (7 * m1) / 45 := by omega
    calc (10 ^ 21 : ℕ) ≤ 5100 * 793 ^ 6 := by norm_num
      _ ≤ m1 * ((7 * m1) / 45) ^ 6 := Nat.mul_le_mul hm1_big (Nat.pow_le_pow_left h1 6)
  have hgap2 : 5 * C.p2 ≤ sigma 1 m1 - m1 + 5 := step_of_size_bound hsize2 h7_1 hcut2
  have hnotp2 : ¬ C.p2 ∣ m1 :=
    C.hp2.coprime_iff_not_dvd.mp
      ((C.cop35 (by have := C.hp1_11; have := C.h12; omega) C.hp2).mul_left
        ((coprime_of_lt C.hp1 C.hp2 C.h12).pow_left C.e1)).symm
  have hP5_2 : P5 (m1 * C.p2 ^ C.e2) :=
    P5_mul_prime_pow C.hp2 (by have := C.hp1_11; have := C.h12; omega) hnotp2 hm1_0 hm1_def
      h5_1 h5s_1 h7_1 hP5_1 hgap2 C.e2 C.he2
  exact C.finish_from_m2 hP5_2

/-- Case 1: `a = v_5(n) ≥ 2`. Zero abundancy bounds needed! -/
private lemma Ctx.case_a_ge_2 (C : Ctx) (ha2 : 2 ≤ C.a) :
    C.n.Pseudoperfect := by
  have h25 : 25 ≤ 5 ^ C.a := by
    calc (25 : ℕ) = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ C.a := Nat.pow_le_pow_right (by omega) ha2
  have hP5_27 : P5 (27 * 5 ^ C.a) := P5_27_mul_five_pow C.a C.ha1
  have h400 : 400 ≤ sigma 1 (27 * 5 ^ C.a) - 27 * 5 ^ C.a := by
    obtain ⟨_, _, _, _, h7, _⟩ := core_props_b (show 27 * 5 ^ C.a = 3 ^ 3 * 5 ^ C.a * 1 by ring)
      (Or.inl rfl) C.ha1 (by decide) (by decide) (by omega)
    omega
  have hnot3 : ¬ 3 ∣ 5 ^ C.a := (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mp
    ((by norm_num : Nat.Coprime 3 5).pow_right C.a)
  have hP5_0 : P5 (3 ^ C.b * 5 ^ C.a) :=
    P5_lift_to_b C.hb (by positivity) hnot3 (dvd_pow_self 5 (by have := C.ha1; omega)) hP5_27 h400
  set m0 := 3 ^ C.b * 5 ^ C.a
  obtain ⟨h40_0, h5_0, _, _, h7_0, _⟩ := core_props_b (show m0 = 3 ^ C.b * 5 ^ C.a * 1 by simp only [m0, mul_one])
    (Or.inr C.hb) C.ha1 (by decide) (by decide) (by omega)
  have h5s_0 : 5 ∣ sigma 1 m0 := (by norm_num : 5 ∣ 40).trans h40_0
  have hm0_ge : 10935 ≤ m0 := by
    have h3b := C.three_b_ge
    calc (10935 : ℕ) ≤ 2187 * 25 := by norm_num
      _ ≤ 3 ^ C.b * 5 ^ C.a := by gcongr
  have hsize1 : m0 * C.p1 ^ 7 < 10 ^ 21 := by
    have hpow : C.p1 ^ 7 ≤ C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 := by
      have h1 : C.p1 ≤ C.p1 ^ C.e1 := Nat.le_self_pow (by have := C.he1; omega) C.p1
      have h2 : C.p1 ≤ C.p2 ^ C.e2 := (le_of_lt C.h12).trans (Nat.le_self_pow (by have := C.he2; omega) C.p2)
      have h3 : C.p1 ≤ C.p3 ^ C.e3 := (le_of_lt (C.h12.trans C.h23)).trans (Nat.le_self_pow (by have := C.he3; omega) C.p3)
      have h4 : C.p1 ≤ C.p4 ^ C.e4 := (le_of_lt ((C.h12.trans C.h23).trans C.h34)).trans (Nat.le_self_pow (by have := C.he4; omega) C.p4)
      have h5 : C.p1 ≤ C.p5 ^ C.e5 := (le_of_lt (((C.h12.trans C.h23).trans C.h34).trans C.h45)).trans (Nat.le_self_pow (by have := C.he5; omega) C.p5)
      have h6 : C.p1 ≤ C.p6 ^ C.e6 := (le_of_lt ((((C.h12.trans C.h23).trans C.h34).trans C.h45).trans C.h56)).trans (Nat.le_self_pow (by have := C.he6; omega) C.p6)
      have h7 : C.p1 ≤ C.p7 ^ C.e7 := (le_of_lt (((((C.h12.trans C.h23).trans C.h34).trans C.h45).trans C.h56).trans C.h67)).trans (Nat.le_self_pow (by have := C.he7; omega) C.p7)
      calc C.p1 ^ 7 = C.p1 * C.p1 * C.p1 * C.p1 * C.p1 * C.p1 * C.p1 := by ring
        _ ≤ C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 := by gcongr
    calc m0 * C.p1 ^ 7
        ≤ m0 * (C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7) :=
          Nat.mul_le_mul_left m0 hpow
      _ = C.n := by rw [C.hn_prod]; simp only [m0]; ring
      _ < 10 ^ 21 := C.hn
  have hcut1 : 10 ^ 21 ≤ m0 * ((7 * m0) / 45) ^ 7 := by
    have h1 : 1701 ≤ (7 * m0) / 45 := by omega
    calc (10 ^ 21 : ℕ) ≤ 10935 * 1701 ^ 7 := by norm_num
      _ ≤ m0 * ((7 * m0) / 45) ^ 7 := Nat.mul_le_mul hm0_ge (Nat.pow_le_pow_left h1 7)
  have hgap1 : 5 * C.p1 ≤ sigma 1 m0 - m0 + 5 := step_of_size_bound hsize1 h7_0 hcut1
  have hm0_def : m0.Deficient := by
    have htail_gt : 1 < C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 *
        C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 := by
      have h1 : 1 < C.p1 ^ C.e1 := one_lt_pow₀ C.hp1.one_lt (by have := C.he1; omega)
      have hpos : 0 < C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 := by
        have := C.hp2.pos; have := C.hp3.pos; have := C.hp4.pos
        have := C.hp5.pos; have := C.hp6.pos; have := C.hp7.pos; positivity
      calc 1 < C.p1 ^ C.e1 := h1
        _ ≤ C.p1 ^ C.e1 * (C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7) :=
            Nat.le_mul_of_pos_right _ hpos
        _ = _ := by ring
    have heq : C.n = m0 * (C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 *
        C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7) := by rw [C.hn_prod]; simp only [m0]; ring
    have hlt : m0 < C.n := by rw [heq]; simpa using Nat.mul_lt_mul_of_pos_left htail_gt (by positivity)
    exact C.hprim m0 (Nat.mem_properDivisors.mpr ⟨⟨_, heq⟩, hlt⟩)
  have hnotp1 : ¬ C.p1 ∣ m0 := C.hp1.coprime_iff_not_dvd.mp (C.cop35 C.hp1_11 C.hp1).symm
  have hP5_1 : P5 (m0 * C.p1 ^ C.e1) :=
    P5_mul_prime_pow C.hp1 (by have := C.hp1_11; omega) hnotp1 (by positivity) hm0_def
      h5_0 h5s_0 h7_0 hP5_0 hgap1 C.e1 C.he1
  exact C.finish_from_m1 hP5_1

/-- Case 3: `a = 1`, `p1 ∈ {23, 29, 31, 37}`. -/
private lemma Ctx.case_c (C : Ctx) (ha_eq : C.a = 1)
    (hp1_23 : 23 ≤ C.p1) (hp1_37 : C.p1 ≤ 37) :
    C.n.Pseudoperfect := by
  have h3b5 : 3 ^ C.b * 5 ^ C.a = 3 ^ C.b * 5 := by rw [ha_eq, pow_one]
  have h12 := C.h12; have h23 := C.h23; have h34 := C.h34
  have h45 := C.h45; have h56 := C.h56; have h67 := C.h67
  have hp1_cases : C.p1 = 23 ∨ C.p1 = 29 ∨ C.p1 = 31 ∨ C.p1 = 37 := by
    have hchk : (List.range 38).all (fun x =>
        !decide (Nat.Prime x ∧ 23 ≤ x ∧ x ≤ 37) || decide (x = 23 ∨ x = 29 ∨ x = 31 ∨ x = 37)) = true := by
      decide +kernel
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hchk
    exact (hchk C.p1 (List.mem_range.mpr (by omega))).resolve_left (fun h => h ⟨C.hp1, hp1_23, hp1_37⟩)
  have hP5_135p1 : P5 (135 * C.p1) := by
    rcases hp1_cases with h | h | h | h
    · rw [h]; exact P5_135_mul_23
    · rw [h]; exact P5_135_mul_29
    · rw [h]; exact P5_135_mul_31
    · rw [h]; exact P5_135_mul_37
  -- Lift `P5 (135 * p1)` to `P5 (3^b * 5 * p1)`.
  have hP5_m1 : P5 (3 ^ C.b * 5 * C.p1) := by
    have h400 : 400 ≤ sigma 1 (27 * (5 * C.p1)) - 27 * (5 * C.p1) := by
      obtain ⟨_, _, _, _, h7, _⟩ := core_props_b (show 27 * (5 * C.p1) = 3 ^ 3 * 5 ^ 1 * C.p1 by ring)
        (Or.inl rfl) (by omega) (Ctx.not3_q C.hp1_11 C.hp1) (Ctx.not5_q C.hp1_11 C.hp1) C.hp1.pos
      omega
    have hnot3 : ¬ 3 ∣ 5 * C.p1 := fun hd =>
      ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim (by decide) (Ctx.not3_q C.hp1_11 C.hp1)
    have h := P5_lift_to_b C.hb (by have := C.hp1.pos; positivity) hnot3 (dvd_mul_right 5 _)
      (by convert hP5_135p1 using 1; ring) h400
    convert h using 1; ring
  have hp2_le_83 : C.p2 ≤ 83 := by
    by_contra! hgt
    have h89 : 89 ≤ C.p2 := next_prime_ge 84 C.hp2 (by omega) (by decide +kernel)
    have h97 : 97 ≤ C.p3 := next_prime_ge 90 C.hp3 (by omega) (by decide +kernel)
    have h101 : 101 ≤ C.p4 := next_prime_ge 98 C.hp4 (by omega) (by decide +kernel)
    have h103 : 103 ≤ C.p5 := next_prime_ge 102 C.hp5 (by omega) (by decide +kernel)
    have h107 : 107 ≤ C.p6 := next_prime_ge 104 C.hp6 (by omega) (by decide +kernel)
    have h109 : 109 ≤ C.p7 := next_prime_ge 108 C.hp7 (by omega) (by decide +kernel)
    exact C.abundancy_3b5 ha_eq 23 89 97 101 103 107 109
      ⟨by omega, hp1_23⟩ ⟨by omega, h89⟩ ⟨by omega, h97⟩
      ⟨by omega, h101⟩ ⟨by omega, h103⟩ ⟨by omega, h107⟩ ⟨by omega, h109⟩ (by decide +kernel)
  -- Adjoin `p2 ^ e2`
  obtain ⟨h40_1, h5_1, _, _, h7_1, _⟩ := core_props_b (show 3 ^ C.b * 5 * C.p1 = 3 ^ C.b * 5 ^ 1 * C.p1 by ring)
    (Or.inr C.hb) (by omega) (Ctx.not3_q C.hp1_11 C.hp1) (Ctx.not5_q C.hp1_11 C.hp1) C.hp1.pos
  have hM1_def : (3 ^ C.b * 5 * C.p1).Deficient := by
    obtain ⟨t1, ht1⟩ := dvd_pow_self C.p1 (by have := C.he1; omega : C.e1 ≠ 0)
    have hd : 3 ^ C.b * 5 * C.p1 ∣ C.n := by
      rw [C.hn_prod, h3b5]
      exact ⟨t1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7, by rw [ht1]; ring⟩
    have hlt : 3 ^ C.b * 5 * C.p1 < C.n := by
      obtain ⟨t2, ht2⟩ := dvd_pow_self C.p2 (by have := C.he2; omega : C.e2 ≠ 0)
      have hd2 : 3 ^ C.b * 5 * C.p1 * C.p2 ∣ C.n := by
        rw [C.hn_prod, h3b5]
        exact ⟨t1 * t2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7, by rw [ht1, ht2]; ring⟩
      have hle : 3 ^ C.b * 5 * C.p1 * C.p2 ≤ C.n := Nat.le_of_dvd C.hab.pos hd2
      have h1 : 3 ^ C.b * 5 * C.p1 < 3 ^ C.b * 5 * C.p1 * C.p2 := by
        simpa using Nat.mul_lt_mul_of_pos_left C.hp2.one_lt (by have := C.hp1.pos; positivity)
      omega
    exact C.hprim (3 ^ C.b * 5 * C.p1) (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  have hgap_c2 : 5 * C.p2 ≤ sigma 1 (3 ^ C.b * 5 * C.p1) - 3 ^ C.b * 5 * C.p1 + 5 := by
    have h3b := C.three_b_ge
    have : 251505 ≤ 3 ^ C.b * 5 * C.p1 := by
      calc (251505 : ℕ) = 2187 * 5 * 23 := by norm_num
        _ ≤ 3 ^ C.b * 5 * C.p1 := by gcongr
    omega
  have hnotp2 : ¬ C.p2 ∣ 3 ^ C.b * 5 * C.p1 :=
    C.hp2.coprime_iff_not_dvd.mp
      ((h3b5 ▸ C.cop35 (by omega) C.hp2).mul_left (coprime_of_lt C.hp1 C.hp2 h12)).symm
  have hP5_c2 : P5 (3 ^ C.b * 5 * C.p1 * C.p2 ^ C.e2) :=
    P5_mul_prime_pow C.hp2 (by omega) hnotp2 (by have := C.hp1.pos; positivity)
      hM1_def h5_1 ((by norm_num : 5 ∣ 40).trans h40_1) h7_1 hP5_m1 hgap_c2 C.e2 C.he2
  -- Adjoin `p3..p6`
  have hP5_c6 : P5 (3 ^ C.b * 5 * C.p1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6) := by
    have h3b := C.three_b_ge
    have hge : 19305 ≤ 3 ^ C.b * 5 * C.p1 * C.p2 ^ C.e2 := by
      have h29 : 23 ≤ C.p2 ^ C.e2 := (by omega : 23 ≤ C.p2).trans (Nat.le_self_pow (by have := C.he2; omega) C.p2)
      calc (19305 : ℕ) ≤ 2187 * 5 * 23 * 23 := by norm_num
        _ ≤ 3 ^ C.b * 5 * C.p1 * C.p2 ^ C.e2 := by gcongr
    have hcop_m2 : ∀ q : ℕ, C.p2 < q → q.Prime → Nat.Coprime (3 ^ C.b * 5 * C.p1 * C.p2 ^ C.e2) q := fun q hlt hq =>
      ((h3b5 ▸ C.cop35 (by omega) hq).mul_left (coprime_of_lt C.hp1 hq (h12.trans hlt))).mul_left
        ((coprime_of_lt C.hp2 hq hlt).pow_left C.e2)
    have hk3 : ¬ 3 ∣ C.p1 * C.p2 ^ C.e2 := fun hd =>
      ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim (Ctx.not3_q C.hp1_11 C.hp1)
        (fun h => Ctx.not3_q (by omega) C.hp2 ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h))
    have hk5 : ¬ 5 ∣ C.p1 * C.p2 ^ C.e2 := fun hd =>
      ((by norm_num : Nat.Prime 5).dvd_mul.mp hd).elim (Ctx.not5_q C.hp1_11 C.hp1)
        (fun h => Ctx.not5_q (by omega) C.hp2 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h))
    have hdvd_n : 3 ^ C.b * 5 * C.p1 * C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 ∣ C.n := by
      rw [C.hn_prod, h3b5]
      obtain ⟨t, ht⟩ := dvd_pow_self C.p1 (by have := C.he1; omega : C.e1 ≠ 0)
      exact ⟨t, by rw [ht]; ring⟩
    exact extend_four_primes_b C.hn C.hab.pos C.hprim
      (show 3 ^ C.b * 5 * C.p1 * C.p2 ^ C.e2 = 3 ^ C.b * 5 ^ 1 * (C.p1 * C.p2 ^ C.e2) by ring)
      C.hb (by omega) hk3 hk5 (Nat.mul_pos C.hp1.pos (pow_pos C.hp2.pos _)) hge
      C.hp3 C.hp4 C.hp5 C.hp6 C.hp7 (by omega) h34 h45 h56 h67
      (hcop_m2 C.p3 h23 C.hp3)
      (hcop_m2 C.p4 (h23.trans h34) C.hp4)
      (hcop_m2 C.p5 ((h23.trans h34).trans h45) C.hp5)
      (hcop_m2 C.p6 (((h23.trans h34).trans h45).trans h56) C.hp6)
      C.e3 C.e4 C.e5 C.e6 C.e7 C.he3 C.he4 C.he5 C.he6 C.he7 hdvd_n hP5_c2
  -- Raise `p1` from `1` to `e1` using `3^7 * 5 * p2 ∣ u` (`p2 ≤ 83`).
  set ku := C.p2 ^ C.e2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6
  have hku0 : 0 < ku := by
    have := C.hp2.pos; have := C.hp3.pos; have := C.hp4.pos; have := C.hp5.pos; have := C.hp6.pos; positivity
  have h375p2_dvd : 3 ^ 7 * 5 * C.p2 ∣ 3 ^ C.b * 5 * ku := by
    obtain ⟨t3, ht3⟩ := C.three7_dvd_3b
    obtain ⟨t2, ht2⟩ := dvd_pow_self C.p2 (by have := C.he2; omega : C.e2 ≠ 0)
    exact ⟨t3 * t2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6,
      by simp only [ku]; rw [ht3, ht2]; ring⟩
  have hP5_final : P5 (3 ^ C.b * 5 * ku * C.p1 ^ C.e1) :=
    P5_raise_3b5_cofactor C.hb C.hprim C.hp1 (by omega)
      (not_dvd_3b5_five_pow C.hp1 C.hp1_11 C.hp2 C.hp3 C.hp4 C.hp5 C.hp6
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (not_dvd_five_pow (by norm_num) C.hp2 C.hp3 C.hp4 C.hp5 C.hp6
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (not_dvd_five_pow (by norm_num) C.hp2 C.hp3 C.hp4 C.hp5 C.hp6
        (by omega) (by omega) (by omega) (by omega) (by omega))
      hku0
      (by rw [C.hn_prod, h3b5]; exact ⟨C.p7 ^ C.e7, by simp only [ku]; ring⟩)
      (by
        have hgt : 1 < C.p1 ^ C.e1 * C.p7 ^ C.e7 := by
          have h1 : 1 < C.p1 ^ C.e1 := one_lt_pow₀ C.hp1.one_lt (by have := C.he1; omega)
          calc 1 < C.p1 ^ C.e1 := h1
            _ ≤ C.p1 ^ C.e1 * C.p7 ^ C.e7 := Nat.le_mul_of_pos_right _ (pow_pos C.hp7.pos _)
        have heq : C.n = 3 ^ C.b * 5 * ku * (C.p1 ^ C.e1 * C.p7 ^ C.e7) := by
          rw [C.hn_prod, h3b5]; simp only [ku]; ring
        rw [heq]; simpa using Nat.mul_lt_mul_of_pos_left hgt (by positivity))
      (by convert hP5_c6 using 1; simp only [ku]; ring)
      ((covers5_305_of_11to83 (by positivity) h375p2_dvd C.hp2 (by omega) hp2_le_83).mono
        Finset.Subset.rfl (by omega))
      C.he1
  apply C.finish_from_m6
  convert hP5_final using 1; rw [h3b5]; simp only [ku]; ring

/-- Case 4: `a = 1`, `p1 ∈ {41, 43, 47, 53}`. -/
private lemma Ctx.case_d (C : Ctx) (ha_eq : C.a = 1)
    (hp1_41 : 41 ≤ C.p1) (hp1_53 : C.p1 ≤ 53) :
    C.n.Pseudoperfect := by
  have h3b5 : 3 ^ C.b * 5 ^ C.a = 3 ^ C.b * 5 := by rw [ha_eq, pow_one]
  have h12 := C.h12; have h23 := C.h23; have h34 := C.h34
  have h45 := C.h45; have h56 := C.h56; have h67 := C.h67
  have hp1_cases : C.p1 = 41 ∨ C.p1 = 43 ∨ C.p1 = 47 ∨ C.p1 = 53 := by
    have hchk : (List.range 54).all (fun x =>
        !decide (Nat.Prime x ∧ 41 ≤ x ∧ x ≤ 53) || decide (x = 41 ∨ x = 43 ∨ x = 47 ∨ x = 53)) = true := by
      decide +kernel
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hchk
    exact (hchk C.p1 (List.mem_range.mpr (by omega))).resolve_left (fun h => h ⟨C.hp1, hp1_41, hp1_53⟩)
  have hp2_le_61 : C.p2 ≤ 61 := by
    by_contra! hgt
    have h67' : 67 ≤ C.p2 := next_prime_ge 62 C.hp2 (by omega) (by decide +kernel)
    have h71 : 71 ≤ C.p3 := next_prime_ge 68 C.hp3 (by omega) (by decide +kernel)
    have h73 : 73 ≤ C.p4 := next_prime_ge 72 C.hp4 (by omega) (by decide +kernel)
    have h79 : 79 ≤ C.p5 := next_prime_ge 74 C.hp5 (by omega) (by decide +kernel)
    have h83 : 83 ≤ C.p6 := next_prime_ge 80 C.hp6 (by omega) (by decide +kernel)
    have h89 : 89 ≤ C.p7 := next_prime_ge 84 C.hp7 (by omega) (by decide +kernel)
    exact C.abundancy_3b5 ha_eq 41 67 71 73 79 83 89
      ⟨by omega, hp1_41⟩ ⟨by omega, h67'⟩ ⟨by omega, h71⟩
      ⟨by omega, h73⟩ ⟨by omega, h79⟩ ⟨by omega, h83⟩ ⟨by omega, h89⟩ (by decide +kernel)
  have hp2_cases : C.p2 = 61 ∨ (C.p2 = 43 ∨ C.p2 = 47 ∨ C.p2 = 53 ∨ C.p2 = 59) := by
    have hchk : (List.range 62).all (fun x =>
        !decide (Nat.Prime x ∧ 42 ≤ x ∧ x ≤ 61) ||
          decide (x = 61 ∨ (x = 43 ∨ x = 47 ∨ x = 53 ∨ x = 59))) = true := by
      decide +kernel
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hchk
    exact (hchk C.p2 (List.mem_range.mpr (by omega))).resolve_left (fun h => h ⟨C.hp2, by omega, hp2_le_61⟩)
  rcases hp2_cases with hp2_61 | hp2_le59
  · -- Subcase 4a: `p2 = 61`. `P5 (135 * 61)` holds directly!
    have hP5_m1 : P5 (3 ^ C.b * 5 * C.p2) := by
      have h400 : 400 ≤ sigma 1 (27 * (5 * 61)) - 27 * (5 * 61) := by
        obtain ⟨_, _, _, _, h7, _⟩ := core_props_b (show 27 * (5 * 61) = 3 ^ 3 * 5 ^ 1 * 61 by ring)
          (Or.inl rfl) (by omega) (by decide) (by decide) (by omega)
        omega
      have h := P5_lift_to_b C.hb (by omega) (by decide) (by decide)
        (by convert P5_135_mul_61 using 1) h400
      rw [hp2_61]; convert h using 1; ring
    obtain ⟨h40_2, h5_2, _, _, h7_2, _⟩ := core_props_b (show 3 ^ C.b * 5 * C.p2 = 3 ^ C.b * 5 ^ 1 * C.p2 by ring)
      (Or.inr C.hb) (by omega) (Ctx.not3_q (by omega) C.hp2) (Ctx.not5_q (by omega) C.hp2) C.hp2.pos
    have hM2_def : (3 ^ C.b * 5 * C.p2).Deficient := by
      obtain ⟨t2, ht2⟩ := dvd_pow_self C.p2 (by have := C.he2; omega : C.e2 ≠ 0)
      have hd : 3 ^ C.b * 5 * C.p2 ∣ C.n := by
        rw [C.hn_prod, h3b5]
        exact ⟨C.p1 ^ C.e1 * t2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7, by rw [ht2]; ring⟩
      have hlt : 3 ^ C.b * 5 * C.p2 < C.n := by
        obtain ⟨t1, ht1⟩ := dvd_pow_self C.p1 (by have := C.he1; omega : C.e1 ≠ 0)
        have hd2 : 3 ^ C.b * 5 * C.p2 * C.p1 ∣ C.n := by
          rw [C.hn_prod, h3b5]
          exact ⟨t1 * t2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7, by rw [ht1, ht2]; ring⟩
        have hle : 3 ^ C.b * 5 * C.p2 * C.p1 ≤ C.n := Nat.le_of_dvd C.hab.pos hd2
        have h1 : 3 ^ C.b * 5 * C.p2 < 3 ^ C.b * 5 * C.p2 * C.p1 := by
          simpa using Nat.mul_lt_mul_of_pos_left C.hp1.one_lt (by have := C.hp2.pos; positivity)
        omega
      exact C.hprim (3 ^ C.b * 5 * C.p2) (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
    have hgap1 : 5 * C.p1 ≤ sigma 1 (3 ^ C.b * 5 * C.p2) - 3 ^ C.b * 5 * C.p2 + 5 := by
      have h3b := C.three_b_ge
      have : 667035 ≤ 3 ^ C.b * 5 * C.p2 := by
        rw [hp2_61]; calc (667035 : ℕ) = 2187 * 5 * 61 := by norm_num
          _ ≤ 3 ^ C.b * 5 * 61 := by gcongr
      omega
    have hnotp1 : ¬ C.p1 ∣ 3 ^ C.b * 5 * C.p2 :=
      C.hp1.coprime_iff_not_dvd.mp
        ((h3b5 ▸ C.cop35 C.hp1_11 C.hp1).mul_left (coprime_of_lt C.hp1 C.hp2 h12).symm).symm
    have hP5_21 : P5 (3 ^ C.b * 5 * C.p2 * C.p1 ^ C.e1) :=
      P5_mul_prime_pow C.hp1 (by omega) hnotp1 (by have := C.hp2.pos; positivity)
        hM2_def h5_2 ((by norm_num : 5 ∣ 40).trans h40_2) h7_2 hP5_m1 hgap1 C.e1 C.he1
    have hP5_6 : P5 (3 ^ C.b * 5 * C.p2 * C.p1 ^ C.e1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6) := by
      have h3b := C.three_b_ge
      have hge : 19305 ≤ 3 ^ C.b * 5 * C.p2 * C.p1 ^ C.e1 := by
        have h41e : 41 ≤ C.p1 ^ C.e1 := hp1_41.trans (Nat.le_self_pow (by have := C.he1; omega) C.p1)
        calc (19305 : ℕ) ≤ 2187 * 5 * 61 * 41 := by norm_num
          _ ≤ 3 ^ C.b * 5 * C.p2 * C.p1 ^ C.e1 := by rw [hp2_61]; gcongr
      have hcop_m : ∀ q : ℕ, C.p2 < q → q.Prime → Nat.Coprime (3 ^ C.b * 5 * C.p2 * C.p1 ^ C.e1) q := fun q hlt hq =>
        ((h3b5 ▸ C.cop35 (by omega) hq).mul_left (coprime_of_lt C.hp2 hq hlt)).mul_left
          ((coprime_of_lt C.hp1 hq (h12.trans hlt)).pow_left C.e1)
      have hk3 : ¬ 3 ∣ C.p2 * C.p1 ^ C.e1 := fun hd =>
        ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim (Ctx.not3_q (by omega) C.hp2)
          (fun h => Ctx.not3_q C.hp1_11 C.hp1 ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h))
      have hk5 : ¬ 5 ∣ C.p2 * C.p1 ^ C.e1 := fun hd =>
        ((by norm_num : Nat.Prime 5).dvd_mul.mp hd).elim (Ctx.not5_q (by omega) C.hp2)
          (fun h => Ctx.not5_q C.hp1_11 C.hp1 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h))
      have hdvd_n : 3 ^ C.b * 5 * C.p2 * C.p1 ^ C.e1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 ∣ C.n := by
        rw [C.hn_prod, h3b5]
        obtain ⟨t2, ht2⟩ := dvd_pow_self C.p2 (by have := C.he2; omega : C.e2 ≠ 0)
        exact ⟨t2, by rw [ht2]; ring⟩
      exact extend_four_primes_b C.hn C.hab.pos C.hprim
        (show 3 ^ C.b * 5 * C.p2 * C.p1 ^ C.e1 = 3 ^ C.b * 5 ^ 1 * (C.p2 * C.p1 ^ C.e1) by ring)
        C.hb (by omega) hk3 hk5 (Nat.mul_pos C.hp2.pos (pow_pos C.hp1.pos _)) hge
        C.hp3 C.hp4 C.hp5 C.hp6 C.hp7 (by omega) h34 h45 h56 h67
        (hcop_m C.p3 h23 C.hp3) (hcop_m C.p4 (h23.trans h34) C.hp4)
        (hcop_m C.p5 ((h23.trans h34).trans h45) C.hp5)
        (hcop_m C.p6 (((h23.trans h34).trans h45).trans h56) C.hp6)
        C.e3 C.e4 C.e5 C.e6 C.e7 C.he3 C.he4 C.he5 C.he6 C.he7 hdvd_n hP5_21
    -- Raise `p2 = 61` using `3^7 * 5 * p1 ∣ u` (`p1 ≤ 53 ≤ 83`, `5 * 61 - 5 = 300 ≤ 305`).
    set k2 := C.p1 ^ C.e1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6
    have hk2_0 : 0 < k2 := by
      have := C.hp1.pos; have := C.hp3.pos; have := C.hp4.pos; have := C.hp5.pos; have := C.hp6.pos; positivity
    have h375p1_dvd : 3 ^ 7 * 5 * C.p1 ∣ 3 ^ C.b * 5 * k2 := by
      obtain ⟨t3, ht3⟩ := C.three7_dvd_3b
      obtain ⟨t1, ht1⟩ := dvd_pow_self C.p1 (by have := C.he1; omega : C.e1 ≠ 0)
      exact ⟨t3 * t1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6,
        by simp only [k2]; rw [ht3, ht1]; ring⟩
    have hP5_final : P5 (3 ^ C.b * 5 * k2 * C.p2 ^ C.e2) :=
      P5_raise_3b5_cofactor C.hb C.hprim C.hp2 (by omega)
        (not_dvd_3b5_five_pow C.hp2 (by omega) C.hp1 C.hp3 C.hp4 C.hp5 C.hp6
          (by omega) (by omega) (by omega) (by omega) (by omega))
        (not_dvd_five_pow (by norm_num) C.hp1 C.hp3 C.hp4 C.hp5 C.hp6
          (by omega) (by omega) (by omega) (by omega) (by omega))
        (not_dvd_five_pow (by norm_num) C.hp1 C.hp3 C.hp4 C.hp5 C.hp6
          (by omega) (by omega) (by omega) (by omega) (by omega))
        hk2_0
        (by rw [C.hn_prod, h3b5]; exact ⟨C.p7 ^ C.e7, by simp only [k2]; ring⟩)
        (by
          have hgt : 1 < C.p2 ^ C.e2 * C.p7 ^ C.e7 := by
            have h1 : 1 < C.p2 ^ C.e2 := one_lt_pow₀ C.hp2.one_lt (by have := C.he2; omega)
            calc 1 < C.p2 ^ C.e2 := h1
              _ ≤ C.p2 ^ C.e2 * C.p7 ^ C.e7 := Nat.le_mul_of_pos_right _ (pow_pos C.hp7.pos _)
          have heq : C.n = 3 ^ C.b * 5 * k2 * (C.p2 ^ C.e2 * C.p7 ^ C.e7) := by
            rw [C.hn_prod, h3b5]; simp only [k2]; ring
          rw [heq]; simpa using Nat.mul_lt_mul_of_pos_left hgt (by positivity))
        (by convert hP5_6 using 1; simp only [k2]; ring)
        ((covers5_305_of_11to83 (by positivity) h375p1_dvd C.hp1 (by omega) (by omega)).mono
          Finset.Subset.rfl (by omega))
        C.he2
    apply C.finish_from_m6
    convert hP5_final using 1; rw [h3b5]; simp only [k2]; ring
  · -- `p2 ∈ {43, 47, 53, 59}`. Split into the 2 special pairs `{(41, 53), (47, 59)}` vs the 8 bridged pairs!
    by_cases hspec : (C.p1 = 41 ∧ C.p2 = 53) ∨ (C.p1 = 47 ∧ C.p2 = 59)
    · -- Subcase 4c: `(p1, p2) ∈ {(41, 53), (47, 59)}`, where `p3 ≤ 71`.
      have hp3_le_71 : C.p3 ≤ 71 := by
        by_contra! hgt
        have h73 : 73 ≤ C.p3 := next_prime_ge 72 C.hp3 (by omega) (by decide +kernel)
        have h79 : 79 ≤ C.p4 := next_prime_ge 74 C.hp4 (by omega) (by decide +kernel)
        have h83 : 83 ≤ C.p5 := next_prime_ge 80 C.hp5 (by omega) (by decide +kernel)
        have h89 : 89 ≤ C.p6 := next_prime_ge 84 C.hp6 (by omega) (by decide +kernel)
        have h97 : 97 ≤ C.p7 := next_prime_ge 90 C.hp7 (by omega) (by decide +kernel)
        exact C.abundancy_3b5 ha_eq 41 53 73 79 83 89 97
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, h73⟩
          ⟨by omega, h79⟩ ⟨by omega, h83⟩ ⟨by omega, h89⟩ ⟨by omega, h97⟩ (by decide +kernel)
      have hp3_cases : C.p3 = 59 ∨ (C.p3 = 61 ∨ C.p3 = 67 ∨ C.p3 = 71) := by
        have hchk : (List.range 72).all (fun x =>
            !decide (Nat.Prime x ∧ 54 ≤ x ∧ x ≤ 71) ||
              decide (x = 59 ∨ (x = 61 ∨ x = 67 ∨ x = 71))) = true := by
          decide +kernel
        simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at hchk
        exact (hchk C.p3 (List.mem_range.mpr (by omega))).resolve_left (fun h => h ⟨C.hp3, by omega, hp3_le_71⟩)
      rcases hp3_cases with hp3_59 | hp3_61to71
      · -- `(p1, p2, p3) = (41, 53, 59)`: lift `P5 (135 * 59 * 41)`!
        have hp1_41' : C.p1 = 41 := by omega
        have hp2_53' : C.p2 = 53 := by omega
        have hP5_13 : P5 (3 ^ C.b * 5 * C.p1 * C.p3) := by
          have h400 : 400 ≤ sigma 1 (27 * (5 * 41 * 59)) - 27 * (5 * 41 * 59) := by
            obtain ⟨_, _, _, _, h7, _⟩ := core_props_b (show 27 * (5 * 41 * 59) = 3 ^ 3 * 5 ^ 1 * (41 * 59) by ring)
              (Or.inl rfl) (by omega) (by decide) (by decide) (by omega)
            omega
          have h := P5_lift_to_b C.hb (by omega) (by decide) (by decide)
            (by convert P5_135_59_41 using 1) h400
          rw [hp1_41', hp3_59]; convert h using 1; ring
        have hP5_6 : P5 (3 ^ C.b * 5 * C.p1 * C.p3 * C.p2 ^ C.e2 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6) := by
          have h3b := C.three_b_ge
          have hge : 19305 ≤ 3 ^ C.b * 5 * C.p1 * C.p3 := by
            rw [hp1_41', hp3_59]
            calc (19305 : ℕ) ≤ 2187 * 5 * 41 * 59 := by norm_num
              _ ≤ 3 ^ C.b * 5 * 41 * 59 := by gcongr
          have hcop_13 : ∀ q : ℕ, 11 ≤ q → q.Prime → q ≠ C.p1 → q ≠ C.p3 →
              Nat.Coprime (3 ^ C.b * 5 * C.p1 * C.p3) q := fun q h11 hq h1q h3q =>
            ((h3b5 ▸ C.cop35 h11 hq).mul_left ((Nat.coprime_primes C.hp1 hq).mpr h1q.symm)).mul_left
              ((Nat.coprime_primes C.hp3 hq).mpr h3q.symm)
          have hdvd_n : 3 ^ C.b * 5 * C.p1 * C.p3 * C.p2 ^ C.e2 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 ∣ C.n := by
            rw [C.hn_prod, h3b5]
            obtain ⟨t1, ht1⟩ := dvd_pow_self C.p1 (by have := C.he1; omega : C.e1 ≠ 0)
            obtain ⟨t3, ht3⟩ := dvd_pow_self C.p3 (by have := C.he3; omega : C.e3 ≠ 0)
            exact ⟨t1 * t3, by rw [ht1, ht3]; ring⟩
          exact extend_four_primes_b C.hn C.hab.pos C.hprim
            (show 3 ^ C.b * 5 * C.p1 * C.p3 = 3 ^ C.b * 5 ^ 1 * (C.p1 * C.p3) by ring)
            C.hb (by omega) (by rw [hp1_41', hp3_59]; decide) (by rw [hp1_41', hp3_59]; decide)
            (Nat.mul_pos C.hp1.pos C.hp3.pos) hge C.hp2 C.hp4 C.hp5 C.hp6 C.hp7 (by omega) (by omega) h45 h56 h67
            (hcop_13 C.p2 (by omega) C.hp2 (by omega) (by omega))
            (hcop_13 C.p4 (by omega) C.hp4 (by omega) (by omega))
            (hcop_13 C.p5 (by omega) C.hp5 (by omega) (by omega))
            (hcop_13 C.p6 (by omega) C.hp6 (by omega) (by omega))
            C.e2 C.e4 C.e5 C.e6 C.e7 C.he2 C.he4 C.he5 C.he6 C.he7 hdvd_n hP5_13
        -- Raise `p1 = 41` using `3^7 * 5 * p2` (`p2 = 53 ≤ 83`)
        set k1 := C.p3 ^ 1 * C.p2 ^ C.e2 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6
        have hk1_0 : 0 < k1 := by
          have := C.hp2.pos; have := C.hp3.pos; have := C.hp4.pos; have := C.hp5.pos; have := C.hp6.pos; positivity
        have h375p2_k1 : 3 ^ 7 * 5 * C.p2 ∣ 3 ^ C.b * 5 * k1 := by
          obtain ⟨t3, ht3⟩ := C.three7_dvd_3b
          obtain ⟨t2, ht2⟩ := dvd_pow_self C.p2 (by have := C.he2; omega : C.e2 ≠ 0)
          exact ⟨t3 * C.p3 * t2 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6,
            by simp only [k1, pow_one]; rw [ht3, ht2]; ring⟩
        have hP5_r1 : P5 (3 ^ C.b * 5 * k1 * C.p1 ^ C.e1) :=
          P5_raise_3b5_cofactor C.hb C.hprim C.hp1 (by omega)
            (not_dvd_3b5_five_pow C.hp1 C.hp1_11 C.hp3 C.hp2 C.hp4 C.hp5 C.hp6
              (by omega) (by omega) (by omega) (by omega) (by omega))
            (not_dvd_five_pow (by norm_num) C.hp3 C.hp2 C.hp4 C.hp5 C.hp6
              (by omega) (by omega) (by omega) (by omega) (by omega))
            (not_dvd_five_pow (by norm_num) C.hp3 C.hp2 C.hp4 C.hp5 C.hp6
              (by omega) (by omega) (by omega) (by omega) (by omega))
            hk1_0
            (by
              rw [C.hn_prod, h3b5]
              obtain ⟨t3, ht3⟩ := dvd_pow_self C.p3 (by have := C.he3; omega : C.e3 ≠ 0)
              exact ⟨t3 * C.p7 ^ C.e7, by simp only [k1, pow_one]; rw [ht3]; ring⟩)
            (by
              have hd : 3 ^ C.b * 5 * k1 * C.p1 ∣ C.n := by
                rw [C.hn_prod, h3b5]
                obtain ⟨t1, ht1⟩ := dvd_pow_self C.p1 (by have := C.he1; omega : C.e1 ≠ 0)
                obtain ⟨t3, ht3⟩ := dvd_pow_self C.p3 (by have := C.he3; omega : C.e3 ≠ 0)
                exact ⟨t1 * t3 * C.p7 ^ C.e7, by simp only [k1, pow_one]; rw [ht1, ht3]; ring⟩
              have hle : 3 ^ C.b * 5 * k1 * C.p1 ≤ C.n := Nat.le_of_dvd C.hab.pos hd
              have hlt : 3 ^ C.b * 5 * k1 < 3 ^ C.b * 5 * k1 * C.p1 := by
                simpa using Nat.mul_lt_mul_of_pos_left C.hp1.one_lt (by positivity)
              omega)
            (by convert hP5_6 using 1; simp only [k1, pow_one]; ring)
            ((covers5_305_of_11to83 (by positivity) h375p2_k1 C.hp2 (by omega) (by omega)).mono
              Finset.Subset.rfl (by omega))
            C.he1
        -- Raise `p3 = 59` using `3^7 * 5 * p2` (`p2 = 53 ≤ 83`, `5 * 59 - 5 = 290 ≤ 305`)
        set k3 := C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6
        have hk3_0 : 0 < k3 := by
          have := C.hp1.pos; have := C.hp2.pos; have := C.hp4.pos; have := C.hp5.pos; have := C.hp6.pos; positivity
        have h375p2_k3 : 3 ^ 7 * 5 * C.p2 ∣ 3 ^ C.b * 5 * k3 := by
          obtain ⟨t3, ht3⟩ := C.three7_dvd_3b
          obtain ⟨t2, ht2⟩ := dvd_pow_self C.p2 (by have := C.he2; omega : C.e2 ≠ 0)
          exact ⟨t3 * C.p1 ^ C.e1 * t2 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6,
            by simp only [k3]; rw [ht3, ht2]; ring⟩
        have hP5_final : P5 (3 ^ C.b * 5 * k3 * C.p3 ^ C.e3) :=
          P5_raise_3b5_cofactor C.hb C.hprim C.hp3 (by omega)
            (not_dvd_3b5_five_pow C.hp3 (by omega) C.hp1 C.hp2 C.hp4 C.hp5 C.hp6
              (by omega) (by omega) (by omega) (by omega) (by omega))
            (not_dvd_five_pow (by norm_num) C.hp1 C.hp2 C.hp4 C.hp5 C.hp6
              (by omega) (by omega) (by omega) (by omega) (by omega))
            (not_dvd_five_pow (by norm_num) C.hp1 C.hp2 C.hp4 C.hp5 C.hp6
              (by omega) (by omega) (by omega) (by omega) (by omega))
            hk3_0
            (by rw [C.hn_prod, h3b5]; exact ⟨C.p7 ^ C.e7, by simp only [k3]; ring⟩)
            (by
              have hgt : 1 < C.p3 ^ C.e3 * C.p7 ^ C.e7 := by
                have h1 : 1 < C.p3 ^ C.e3 := one_lt_pow₀ C.hp3.one_lt (by have := C.he3; omega)
                calc 1 < C.p3 ^ C.e3 := h1
                  _ ≤ C.p3 ^ C.e3 * C.p7 ^ C.e7 := Nat.le_mul_of_pos_right _ (pow_pos C.hp7.pos _)
              have heq : C.n = 3 ^ C.b * 5 * k3 * (C.p3 ^ C.e3 * C.p7 ^ C.e7) := by
                rw [C.hn_prod, h3b5]; simp only [k3]; ring
              rw [heq]; simpa using Nat.mul_lt_mul_of_pos_left hgt (by positivity))
            (by convert hP5_r1 using 1; simp only [k1, k3, pow_one]; ring)
            ((covers5_305_of_11to83 (by positivity) h375p2_k3 C.hp2 (by omega) (by omega)).mono
              Finset.Subset.rfl (by omega))
            C.he3
        apply C.finish_from_m6
        convert hP5_final using 1; rw [h3b5]; simp only [k3]; ring
      · -- `p3 ∈ {61, 67, 71}`: `P5 (135 * p3)` holds directly with ZERO holes!
        have hP5_135p3 : P5 (135 * C.p3) := by
          rcases hp3_61to71 with h | h | h
          · rw [h]; exact P5_135_mul_61
          · rw [h]; exact P5_135_mul_67
          · rw [h]; exact P5_135_mul_71
        have hP5_m3 : P5 (3 ^ C.b * 5 * C.p3) := by
          have h400 : 400 ≤ sigma 1 (27 * (5 * C.p3)) - 27 * (5 * C.p3) := by
            obtain ⟨_, _, _, _, h7, _⟩ := core_props_b (show 27 * (5 * C.p3) = 3 ^ 3 * 5 ^ 1 * C.p3 by ring)
              (Or.inl rfl) (by omega) (Ctx.not3_q (by omega) C.hp3) (Ctx.not5_q (by omega) C.hp3) C.hp3.pos
            omega
          have hnot3 : ¬ 3 ∣ 5 * C.p3 := fun hd =>
            ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim (by decide) (Ctx.not3_q (by omega) C.hp3)
          have h := P5_lift_to_b C.hb (by have := C.hp3.pos; positivity) hnot3 (dvd_mul_right 5 _)
            (by convert hP5_135p3 using 1; ring) h400
          convert h using 1; ring
        -- Adjoin `p1 ^ e1`, then `(p2, p4, p5, p6)` via `extend_four_primes_b`, then raise `p3` using `covers5_355_of_41to59`!
        obtain ⟨h40_3, h5_3, _, _, h7_3, _⟩ := core_props_b (show 3 ^ C.b * 5 * C.p3 = 3 ^ C.b * 5 ^ 1 * C.p3 by ring)
          (Or.inr C.hb) (by omega) (Ctx.not3_q (by omega) C.hp3) (Ctx.not5_q (by omega) C.hp3) C.hp3.pos
        have hM3_def : (3 ^ C.b * 5 * C.p3).Deficient := by
          obtain ⟨t3, ht3⟩ := dvd_pow_self C.p3 (by have := C.he3; omega : C.e3 ≠ 0)
          have hd : 3 ^ C.b * 5 * C.p3 ∣ C.n := by
            rw [C.hn_prod, h3b5]
            exact ⟨C.p1 ^ C.e1 * C.p2 ^ C.e2 * t3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7, by rw [ht3]; ring⟩
          have hlt : 3 ^ C.b * 5 * C.p3 < C.n := by
            obtain ⟨t1, ht1⟩ := dvd_pow_self C.p1 (by have := C.he1; omega : C.e1 ≠ 0)
            have hd2 : 3 ^ C.b * 5 * C.p3 * C.p1 ∣ C.n := by
              rw [C.hn_prod, h3b5]
              exact ⟨t1 * C.p2 ^ C.e2 * t3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7, by rw [ht1, ht3]; ring⟩
            have hle : 3 ^ C.b * 5 * C.p3 * C.p1 ≤ C.n := Nat.le_of_dvd C.hab.pos hd2
            have h1 : 3 ^ C.b * 5 * C.p3 < 3 ^ C.b * 5 * C.p3 * C.p1 := by
              simpa using Nat.mul_lt_mul_of_pos_left C.hp1.one_lt (by have := C.hp3.pos; positivity)
            omega
          exact C.hprim (3 ^ C.b * 5 * C.p3) (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
        have hgap1 : 5 * C.p1 ≤ sigma 1 (3 ^ C.b * 5 * C.p3) - 3 ^ C.b * 5 * C.p3 + 5 := by
          have h3b := C.three_b_ge
          have : 667035 ≤ 3 ^ C.b * 5 * C.p3 := by
            calc (667035 : ℕ) = 2187 * 5 * 61 := by norm_num
              _ ≤ 3 ^ C.b * 5 * C.p3 := by gcongr; omega
          omega
        have hnotp1 : ¬ C.p1 ∣ 3 ^ C.b * 5 * C.p3 :=
          C.hp1.coprime_iff_not_dvd.mp
            ((h3b5 ▸ C.cop35 C.hp1_11 C.hp1).mul_left (coprime_of_lt C.hp1 C.hp3 (h12.trans h23)).symm).symm
        have hP5_31 : P5 (3 ^ C.b * 5 * C.p3 * C.p1 ^ C.e1) :=
          P5_mul_prime_pow C.hp1 (by omega) hnotp1 (by have := C.hp3.pos; positivity)
            hM3_def h5_3 ((by norm_num : 5 ∣ 40).trans h40_3) h7_3 hP5_m3 hgap1 C.e1 C.he1
        have hP5_6 : P5 (3 ^ C.b * 5 * C.p3 * C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6) := by
          have h3b := C.three_b_ge
          have hge : 19305 ≤ 3 ^ C.b * 5 * C.p3 * C.p1 ^ C.e1 := by
            have h41e : 41 ≤ C.p1 ^ C.e1 := hp1_41.trans (Nat.le_self_pow (by have := C.he1; omega) C.p1)
            calc (19305 : ℕ) ≤ 2187 * 5 * 61 * 41 := by norm_num
              _ ≤ 3 ^ C.b * 5 * C.p3 * C.p1 ^ C.e1 := by gcongr; omega
          have hcop_m : ∀ q : ℕ, 11 ≤ q → q.Prime → q ≠ C.p1 → q ≠ C.p3 →
              Nat.Coprime (3 ^ C.b * 5 * C.p3 * C.p1 ^ C.e1) q := fun q h11 hq h1q h3q =>
            ((h3b5 ▸ C.cop35 h11 hq).mul_left ((Nat.coprime_primes C.hp3 hq).mpr h3q.symm)).mul_left
              (((Nat.coprime_primes C.hp1 hq).mpr h1q.symm).pow_left C.e1)
          have hk3 : ¬ 3 ∣ C.p3 * C.p1 ^ C.e1 := fun hd =>
            ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim (Ctx.not3_q (by omega) C.hp3)
              (fun h => Ctx.not3_q C.hp1_11 C.hp1 ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h))
          have hk5 : ¬ 5 ∣ C.p3 * C.p1 ^ C.e1 := fun hd =>
            ((by norm_num : Nat.Prime 5).dvd_mul.mp hd).elim (Ctx.not5_q (by omega) C.hp3)
              (fun h => Ctx.not5_q C.hp1_11 C.hp1 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h))
          have hdvd_n : 3 ^ C.b * 5 * C.p3 * C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 ∣ C.n := by
            rw [C.hn_prod, h3b5]
            obtain ⟨t3, ht3⟩ := dvd_pow_self C.p3 (by have := C.he3; omega : C.e3 ≠ 0)
            exact ⟨t3, by rw [ht3]; ring⟩
          exact extend_four_primes_b C.hn C.hab.pos C.hprim
            (show 3 ^ C.b * 5 * C.p3 * C.p1 ^ C.e1 = 3 ^ C.b * 5 ^ 1 * (C.p3 * C.p1 ^ C.e1) by ring)
            C.hb (by omega) hk3 hk5 (Nat.mul_pos C.hp3.pos (pow_pos C.hp1.pos _)) hge
            C.hp2 C.hp4 C.hp5 C.hp6 C.hp7 (by omega) (by omega) h45 h56 h67
            (hcop_m C.p2 (by omega) C.hp2 (by omega) (by omega))
            (hcop_m C.p4 (by omega) C.hp4 (by omega) (by omega))
            (hcop_m C.p5 (by omega) C.hp5 (by omega) (by omega))
            (hcop_m C.p6 (by omega) C.hp6 (by omega) (by omega))
            C.e2 C.e4 C.e5 C.e6 C.e7 C.he2 C.he4 C.he5 C.he6 C.he7 hdvd_n hP5_31
        set k3 := C.p1 ^ C.e1 * C.p2 ^ C.e2 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6
        have hk3_0 : 0 < k3 := by
          have := C.hp1.pos; have := C.hp2.pos; have := C.hp4.pos; have := C.hp5.pos; have := C.hp6.pos; positivity
        have h375p1_k3 : 3 ^ 7 * 5 * C.p1 ∣ 3 ^ C.b * 5 * k3 := by
          obtain ⟨t3, ht3⟩ := C.three7_dvd_3b
          obtain ⟨t1, ht1⟩ := dvd_pow_self C.p1 (by have := C.he1; omega : C.e1 ≠ 0)
          exact ⟨t3 * t1 * C.p2 ^ C.e2 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6,
            by simp only [k3]; rw [ht3, ht1]; ring⟩
        have hP5_final : P5 (3 ^ C.b * 5 * k3 * C.p3 ^ C.e3) :=
          P5_raise_3b5_cofactor C.hb C.hprim C.hp3 (by omega)
            (not_dvd_3b5_five_pow C.hp3 (by omega) C.hp1 C.hp2 C.hp4 C.hp5 C.hp6
              (by omega) (by omega) (by omega) (by omega) (by omega))
            (not_dvd_five_pow (by norm_num) C.hp1 C.hp2 C.hp4 C.hp5 C.hp6
              (by omega) (by omega) (by omega) (by omega) (by omega))
            (not_dvd_five_pow (by norm_num) C.hp1 C.hp2 C.hp4 C.hp5 C.hp6
              (by omega) (by omega) (by omega) (by omega) (by omega))
            hk3_0
            (by rw [C.hn_prod, h3b5]; exact ⟨C.p7 ^ C.e7, by simp only [k3]; ring⟩)
            (by
              have hgt : 1 < C.p3 ^ C.e3 * C.p7 ^ C.e7 := by
                have h1 : 1 < C.p3 ^ C.e3 := one_lt_pow₀ C.hp3.one_lt (by have := C.he3; omega)
                calc 1 < C.p3 ^ C.e3 := h1
                  _ ≤ C.p3 ^ C.e3 * C.p7 ^ C.e7 := Nat.le_mul_of_pos_right _ (pow_pos C.hp7.pos _)
              have heq : C.n = 3 ^ C.b * 5 * k3 * (C.p3 ^ C.e3 * C.p7 ^ C.e7) := by
                rw [C.hn_prod, h3b5]; simp only [k3]; ring
              rw [heq]; simpa using Nat.mul_lt_mul_of_pos_left hgt (by positivity))
            (by convert hP5_6 using 1; simp only [k3]; ring)
            ((covers5_355_of_41to59 (by positivity) h375p1_k3 C.hp1 hp1_41 (by omega)).mono
              Finset.Subset.rfl (by omega))
            C.he3
        apply C.finish_from_m6
        convert hP5_final using 1; rw [h3b5]; simp only [k3]; ring
    · -- Subcase 4b: the 8 bridged pairs `(p1, p2)` where `P5 (135 * p1 * p2)` holds!
      have hP5_135_12 : P5 (135 * C.p1 * C.p2) := by
        rcases hp2_le59 with h2 | h2 | h2 | h2
        · have h1 : C.p1 = 41 := by omega
          rw [h1, h2, show 135 * 41 * 43 = 135 * 43 * 41 by ring]; exact P5_135_43_41
        · rcases hp1_cases with h1 | h1 | h1 | h1
          · rw [h1, h2, show 135 * 41 * 47 = 135 * 47 * 41 by ring]; exact P5_135_47_41
          · rw [h1, h2, show 135 * 43 * 47 = 135 * 47 * 43 by ring]; exact P5_135_47_43
          · omega
          · omega
        · rcases hp1_cases with h1 | h1 | h1 | h1
          · exact (hspec (Or.inl ⟨h1, h2⟩)).elim
          · rw [h1, h2, show 135 * 43 * 53 = 135 * 53 * 43 by ring]; exact P5_135_53_43
          · rw [h1, h2, show 135 * 47 * 53 = 135 * 53 * 47 by ring]; exact P5_135_53_47
          · omega
        · rcases hp1_cases with h1 | h1 | h1 | h1
          · rw [h1, h2, show 135 * 41 * 59 = 135 * 59 * 41 by ring]; exact P5_135_59_41
          · rw [h1, h2, show 135 * 43 * 59 = 135 * 59 * 43 by ring]; exact P5_135_59_43
          · exact (hspec (Or.inr ⟨h1, h2⟩)).elim
          · rw [h1, h2, show 135 * 53 * 59 = 135 * 59 * 53 by ring]; exact P5_135_59_53
      have hP5_d2 : P5 (3 ^ C.b * 5 * C.p1 * C.p2) := by
        have hk3 : ¬ 3 ∣ C.p1 * C.p2 := fun hd =>
          ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim
            (Ctx.not3_q C.hp1_11 C.hp1) (Ctx.not3_q (by omega) C.hp2)
        have hk5 : ¬ 5 ∣ C.p1 * C.p2 := fun hd =>
          ((by norm_num : Nat.Prime 5).dvd_mul.mp hd).elim
            (Ctx.not5_q C.hp1_11 C.hp1) (Ctx.not5_q (by omega) C.hp2)
        have h400 : 400 ≤ sigma 1 (27 * (5 * C.p1 * C.p2)) - 27 * (5 * C.p1 * C.p2) := by
          obtain ⟨_, _, _, _, h7, _⟩ := core_props_b
            (show 27 * (5 * C.p1 * C.p2) = 3 ^ 3 * 5 ^ 1 * (C.p1 * C.p2) by ring)
            (Or.inl rfl) (by omega) hk3 hk5 (by omega)
          have : 1000 ≤ 27 * (5 * C.p1 * C.p2) := by nlinarith
          omega
        have hnot3 : ¬ 3 ∣ 5 * C.p1 * C.p2 := fun hd => by
          rw [mul_assoc] at hd
          exact ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim (by decide) hk3
        have h := P5_lift_to_b C.hb (by have := C.hp1.pos; have := C.hp2.pos; positivity) hnot3
          (by rw [mul_assoc]; exact dvd_mul_right 5 _)
          (by convert hP5_135_12 using 1; ring) h400
        convert h using 1; ring
      have hP5_d6 : P5 (3 ^ C.b * 5 * C.p1 * C.p2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6) := by
        have h3b := C.three_b_ge
        have hge : 19305 ≤ 3 ^ C.b * 5 * C.p1 * C.p2 := by
          calc (19305 : ℕ) ≤ 2187 * 5 * 41 * 43 := by norm_num
            _ ≤ 3 ^ C.b * 5 * C.p1 * C.p2 := by gcongr; omega
        have hcop_m2 : ∀ q : ℕ, C.p2 < q → q.Prime → Nat.Coprime (3 ^ C.b * 5 * C.p1 * C.p2) q := fun q hlt hq =>
          ((h3b5 ▸ C.cop35 (by omega) hq).mul_left (coprime_of_lt C.hp1 hq (h12.trans hlt))).mul_left
            (coprime_of_lt C.hp2 hq hlt)
        have hdvd_n : 3 ^ C.b * 5 * C.p1 * C.p2 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6 * C.p7 ^ C.e7 ∣ C.n := by
          rw [C.hn_prod, h3b5]
          obtain ⟨t1, ht1⟩ := dvd_pow_self C.p1 (by have := C.he1; omega : C.e1 ≠ 0)
          obtain ⟨t2, ht2⟩ := dvd_pow_self C.p2 (by have := C.he2; omega : C.e2 ≠ 0)
          exact ⟨t1 * t2, by rw [ht1, ht2]; ring⟩
        have hk3 : ¬ 3 ∣ C.p1 * C.p2 := fun hd =>
          ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim
            (Ctx.not3_q C.hp1_11 C.hp1) (Ctx.not3_q (by omega) C.hp2)
        have hk5 : ¬ 5 ∣ C.p1 * C.p2 := fun hd =>
          ((by norm_num : Nat.Prime 5).dvd_mul.mp hd).elim
            (Ctx.not5_q C.hp1_11 C.hp1) (Ctx.not5_q (by omega) C.hp2)
        exact extend_four_primes_b C.hn C.hab.pos C.hprim
          (show 3 ^ C.b * 5 * C.p1 * C.p2 = 3 ^ C.b * 5 ^ 1 * (C.p1 * C.p2) by ring)
          C.hb (by omega) hk3 hk5 (by omega) hge C.hp3 C.hp4 C.hp5 C.hp6 C.hp7 (by omega) h34 h45 h56 h67
          (hcop_m2 C.p3 h23 C.hp3) (hcop_m2 C.p4 (h23.trans h34) C.hp4)
          (hcop_m2 C.p5 ((h23.trans h34).trans h45) C.hp5)
          (hcop_m2 C.p6 (((h23.trans h34).trans h45).trans h56) C.hp6)
          C.e3 C.e4 C.e5 C.e6 C.e7 C.he3 C.he4 C.he5 C.he6 C.he7 hdvd_n hP5_d2
      -- Raise `p1` from `1` to `e1` using `3^7 * 5 * p2` (`p2 ≤ 59 ≤ 83`)
      set k1 := C.p2 ^ 1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6
      have hk1_0 : 0 < k1 := by
        have := C.hp2.pos; have := C.hp3.pos; have := C.hp4.pos; have := C.hp5.pos; have := C.hp6.pos; positivity
      have h375p2_k1 : 3 ^ 7 * 5 * C.p2 ∣ 3 ^ C.b * 5 * k1 := by
        obtain ⟨t3, ht3⟩ := C.three7_dvd_3b
        exact ⟨t3 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6,
          by simp only [k1, pow_one]; rw [ht3]; ring⟩
      have hP5_r1 : P5 (3 ^ C.b * 5 * k1 * C.p1 ^ C.e1) :=
        P5_raise_3b5_cofactor C.hb C.hprim C.hp1 (by omega)
          (not_dvd_3b5_five_pow C.hp1 C.hp1_11 C.hp2 C.hp3 C.hp4 C.hp5 C.hp6
            (by omega) (by omega) (by omega) (by omega) (by omega))
          (not_dvd_five_pow (by norm_num) C.hp2 C.hp3 C.hp4 C.hp5 C.hp6
            (by omega) (by omega) (by omega) (by omega) (by omega))
          (not_dvd_five_pow (by norm_num) C.hp2 C.hp3 C.hp4 C.hp5 C.hp6
            (by omega) (by omega) (by omega) (by omega) (by omega))
          hk1_0
          (by
            rw [C.hn_prod, h3b5]
            obtain ⟨t2, ht2⟩ := dvd_pow_self C.p2 (by have := C.he2; omega : C.e2 ≠ 0)
            exact ⟨t2 * C.p7 ^ C.e7, by simp only [k1, pow_one]; rw [ht2]; ring⟩)
          (by
            have hd : 3 ^ C.b * 5 * k1 * C.p1 ∣ C.n := by
              rw [C.hn_prod, h3b5]
              obtain ⟨t1, ht1⟩ := dvd_pow_self C.p1 (by have := C.he1; omega : C.e1 ≠ 0)
              obtain ⟨t2, ht2⟩ := dvd_pow_self C.p2 (by have := C.he2; omega : C.e2 ≠ 0)
              exact ⟨t1 * t2 * C.p7 ^ C.e7, by simp only [k1, pow_one]; rw [ht1, ht2]; ring⟩
            have hle : 3 ^ C.b * 5 * k1 * C.p1 ≤ C.n := Nat.le_of_dvd C.hab.pos hd
            have hlt : 3 ^ C.b * 5 * k1 < 3 ^ C.b * 5 * k1 * C.p1 := by
              simpa using Nat.mul_lt_mul_of_pos_left C.hp1.one_lt (by positivity)
            omega)
          (by convert hP5_d6 using 1; simp only [k1, pow_one]; ring)
          ((covers5_305_of_11to83 (by positivity) h375p2_k1 C.hp2 (by omega) (by omega)).mono
            Finset.Subset.rfl (by omega))
          C.he1
      -- Raise `p2` from `1` to `e2` using `3^7 * 5 * p1` (`p1 ≤ 53 ≤ 83`, `5 * 59 - 5 = 290 ≤ 305`)
      set k2 := C.p1 ^ C.e1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6
      have hk2_0 : 0 < k2 := by
        have := C.hp1.pos; have := C.hp3.pos; have := C.hp4.pos; have := C.hp5.pos; have := C.hp6.pos; positivity
      have h375p1_k2 : 3 ^ 7 * 5 * C.p1 ∣ 3 ^ C.b * 5 * k2 := by
        obtain ⟨t3, ht3⟩ := C.three7_dvd_3b
        obtain ⟨t1, ht1⟩ := dvd_pow_self C.p1 (by have := C.he1; omega : C.e1 ≠ 0)
        exact ⟨t3 * t1 * C.p3 ^ C.e3 * C.p4 ^ C.e4 * C.p5 ^ C.e5 * C.p6 ^ C.e6,
          by simp only [k2]; rw [ht3, ht1]; ring⟩
      have hP5_final : P5 (3 ^ C.b * 5 * k2 * C.p2 ^ C.e2) :=
        P5_raise_3b5_cofactor C.hb C.hprim C.hp2 (by omega)
          (not_dvd_3b5_five_pow C.hp2 (by omega) C.hp1 C.hp3 C.hp4 C.hp5 C.hp6
            (by omega) (by omega) (by omega) (by omega) (by omega))
          (not_dvd_five_pow (by norm_num) C.hp1 C.hp3 C.hp4 C.hp5 C.hp6
            (by omega) (by omega) (by omega) (by omega) (by omega))
          (not_dvd_five_pow (by norm_num) C.hp1 C.hp3 C.hp4 C.hp5 C.hp6
            (by omega) (by omega) (by omega) (by omega) (by omega))
          hk2_0
          (by rw [C.hn_prod, h3b5]; exact ⟨C.p7 ^ C.e7, by simp only [k2]; ring⟩)
          (by
            have hgt : 1 < C.p2 ^ C.e2 * C.p7 ^ C.e7 := by
              have h1 : 1 < C.p2 ^ C.e2 := one_lt_pow₀ C.hp2.one_lt (by have := C.he2; omega)
              calc 1 < C.p2 ^ C.e2 := h1
                _ ≤ C.p2 ^ C.e2 * C.p7 ^ C.e7 := Nat.le_mul_of_pos_right _ (pow_pos C.hp7.pos _)
            have heq : C.n = 3 ^ C.b * 5 * k2 * (C.p2 ^ C.e2 * C.p7 ^ C.e7) := by
              rw [C.hn_prod, h3b5]; simp only [k2]; ring
            rw [heq]; simpa using Nat.mul_lt_mul_of_pos_left hgt (by positivity))
          (by convert hP5_r1 using 1; simp only [k1, k2, pow_one]; ring)
          ((covers5_305_of_11to83 (by positivity) h375p1_k2 C.hp1 (by omega) (by omega)).mono
            Finset.Subset.rfl (by omega))
          C.he2
      apply C.finish_from_m6
      convert hP5_final using 1; rw [h3b5]; simp only [k2]; ring

/-- Main theorem for `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H2`. -/
private theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1.H2 := by
  intro n hn ho ha hprim h3 hcard h5 hv3
  have hn0 : n ≠ 0 := ha.pos.ne'
  set b := n.factorization 3
  -- Step 1: Rule out `7 ∣ n` via `945 = 3^3 * 5 * 7`.
  have h7not : ¬ 7 ∣ n := by
    intro h7
    have h27 : 27 ∣ n := by
      have hb3 : 3 ≤ n.factorization 3 := by rcases hv3 with h | h <;> omega
      have := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 3) (k := 3) hn0).mpr hb3
      simpa using this
    have h135 : 135 ∣ n := (by norm_num : Nat.Coprime 27 5).mul_dvd_of_dvd_of_dvd h27 h5
    have h945 : 945 ∣ n := (by norm_num : Nat.Coprime 135 7).mul_dvd_of_dvd_of_dvd h135 h7
    exact proper_abundant_forbidden ha hprim hcard h945 (by decide +kernel) (by decide +kernel)
  -- Step 2: Extract sorted prime factors `[3, 5, p1, p2, p3, p4, p5, p6, p7]`.
  let ps := n.primeFactors.sort
  have hps_len : ps.length = 9 := by simp [ps, Finset.length_sort, hcard]
  have hps_sort : ps.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  have hps_mem : ∀ p, p ∈ ps ↔ p ∈ n.primeFactors := fun p => Finset.mem_sort (· ≤ ·)
  obtain ⟨q0, t0, hq0, ht0⟩ := List.length_eq_succ_iff.mp hps_len
  obtain ⟨q1, t1, hq1, ht1⟩ := List.length_eq_succ_iff.mp ht0
  obtain ⟨p1, t2, hp1_l, ht2⟩ := List.length_eq_succ_iff.mp ht1
  obtain ⟨p2, t3, hp2_l, ht3⟩ := List.length_eq_succ_iff.mp ht2
  obtain ⟨p3, t4, hp3_l, ht4⟩ := List.length_eq_succ_iff.mp ht3
  obtain ⟨p4, t5, hp4_l, ht5⟩ := List.length_eq_succ_iff.mp ht4
  obtain ⟨p5, t6, hp5_l, ht6⟩ := List.length_eq_succ_iff.mp ht5
  obtain ⟨p6, t7, hp6_l, ht7⟩ := List.length_eq_succ_iff.mp ht6
  obtain ⟨p7, t8, hp7_l, ht8⟩ := List.length_eq_succ_iff.mp ht7
  obtain rfl := List.length_eq_zero_iff.mp ht8
  have hps_eq : ps = [q0, q1, p1, p2, p3, p4, p5, p6, p7] := by
    rw [← hq0, ← hq1, ← hp1_l, ← hp2_l, ← hp3_l, ← hp4_l, ← hp5_l, ← hp6_l, ← hp7_l]
  have hps_odd : ∀ p ∈ ps, 3 ≤ p ∧ p.Prime ∧ Odd p := by
    intro p hp
    have hpf := (hps_mem p).mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpf)
    have hge3 : 3 ≤ p := by
      have := hpr.two_le; obtain ⟨k, hk⟩ := hodd; omega
    exact ⟨hge3, hpr, hodd⟩
  have h3mem : 3 ∈ ps := (hps_mem 3).mpr (Nat.mem_primeFactors.mpr ⟨by norm_num, h3, hn0⟩)
  have h5mem : 5 ∈ ps := (hps_mem 5).mpr (Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩)
  rw [hps_eq] at hps_sort h3mem h5mem hps_odd
  have hlt01 : q0 < q1 := (List.pairwise_cons.mp hps_sort).1 q1 (by simp)
  have hq0_eq : q0 = 3 := by
    have hge3 := (hps_odd q0 (by simp)).1
    rcases List.mem_cons.mp h3mem with rfl | htail
    · rfl
    · have := (List.pairwise_cons.mp hps_sort).1 3 htail; omega
  subst hq0_eq
  have hq1_eq : q1 = 5 := by
    have hge5 : 5 ≤ q1 := by
      obtain ⟨_, _, hodd⟩ := hps_odd q1 (by simp)
      obtain ⟨k, hk⟩ := hodd; omega
    rcases List.mem_cons.mp h5mem with h | h5t
    · omega
    · rcases List.mem_cons.mp h5t with rfl | htail
      · rfl
      · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hps_sort).2).1 5 htail; omega
  subst hq1_eq
  have hs1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hps_sort).2).2
  have h5_lt_p1 : 5 < p1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hps_sort).2).1 p1 (by simp)
  have h12 : p1 < p2 := (List.pairwise_cons.mp hs1).1 p2 (by simp)
  have h23 : p2 < p3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hs1).2).1 p3 (by simp)
  have h34 : p3 < p4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs1).2).2).1 p4 (by simp)
  have h45 : p4 < p5 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs1).2).2).2).1 p5 (by simp)
  have h56 : p5 < p6 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs1).2).2).2).2).1 p6 (by simp)
  have h67 : p6 < p7 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs1).2).2).2).2).2).1 p7 (by simp)
  have hp1 : p1.Prime := (hps_odd p1 (by simp)).2.1
  have hp2 : p2.Prime := (hps_odd p2 (by simp)).2.1
  have hp3 : p3.Prime := (hps_odd p3 (by simp)).2.1
  have hp4 : p4.Prime := (hps_odd p4 (by simp)).2.1
  have hp5 : p5.Prime := (hps_odd p5 (by simp)).2.1
  have hp6 : p6.Prime := (hps_odd p6 (by simp)).2.1
  have hp7 : p7.Prime := (hps_odd p7 (by simp)).2.1
  have hp1_11 : 11 ≤ p1 := by
    have hne7 : p1 ≠ 7 := fun h => h7not (h ▸ Nat.dvd_of_mem_primeFactors ((hps_mem p1).mp (by rw [hps_eq]; simp)))
    have hne6 : p1 ≠ 6 := fun h => by subst h; norm_num at hp1
    exact next_prime_ge 8 hp1 (by omega) (by decide +kernel)
  have ha1 : 1 ≤ n.factorization 5 := prime_pos_exp (Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩)
  have he1 : 1 ≤ n.factorization p1 := prime_pos_exp ((hps_mem p1).mp (by rw [hps_eq]; simp))
  have he2 : 1 ≤ n.factorization p2 := prime_pos_exp ((hps_mem p2).mp (by rw [hps_eq]; simp))
  have he3 : 1 ≤ n.factorization p3 := prime_pos_exp ((hps_mem p3).mp (by rw [hps_eq]; simp))
  have he4 : 1 ≤ n.factorization p4 := prime_pos_exp ((hps_mem p4).mp (by rw [hps_eq]; simp))
  have he5 : 1 ≤ n.factorization p5 := prime_pos_exp ((hps_mem p5).mp (by rw [hps_eq]; simp))
  have he6 : 1 ≤ n.factorization p6 := prime_pos_exp ((hps_mem p6).mp (by rw [hps_eq]; simp))
  have he7 : 1 ≤ n.factorization p7 := prime_pos_exp ((hps_mem p7).mp (by rw [hps_eq]; simp))
  have hn_prod : n = 3 ^ b * 5 ^ n.factorization 5 * p1 ^ n.factorization p1 * p2 ^ n.factorization p2 *
      p3 ^ n.factorization p3 * p4 ^ n.factorization p4 * p5 ^ n.factorization p5 *
      p6 ^ n.factorization p6 * p7 ^ n.factorization p7 := by
    have h1 := Nat.prod_primeFactors_pow_factorization hn0
    have h2 : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
        (ps.map fun p => p ^ n.factorization p).prod := by
      rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    rw [h2, hps_eq] at h1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    conv_lhs => rw [h1]
    simp only [b]; ring
  let C : Ctx :=
    { n := n, hn := hn, hab := ha, hprim := hprim, b := b, hb := hv3,
      p1 := p1, p2 := p2, p3 := p3, p4 := p4, p5 := p5, p6 := p6, p7 := p7,
      a := n.factorization 5, e1 := n.factorization p1, e2 := n.factorization p2,
      e3 := n.factorization p3, e4 := n.factorization p4, e5 := n.factorization p5,
      e6 := n.factorization p6, e7 := n.factorization p7,
      he1_def := rfl, he2_def := rfl, he3_def := rfl, he4_def := rfl,
      he5_def := rfl, he6_def := rfl, he7_def := rfl,
      hp1 := hp1, hp2 := hp2, hp3 := hp3, hp4 := hp4, hp5 := hp5, hp6 := hp6, hp7 := hp7,
      hp1_11 := hp1_11, h12 := h12, h23 := h23, h34 := h34, h45 := h45, h56 := h56, h67 := h67,
      hs1 := hs1, ha1 := ha1, he1 := he1, he2 := he2, he3 := he3, he4 := he4,
      he5 := he5, he6 := he6, he7 := he7, hn_prod := hn_prod }
  -- Step 3: Dispatch on `a = v_5(n)` and `p1`.
  by_cases ha2 : 2 ≤ n.factorization 5
  · exact C.case_a_ge_2 ha2
  · have ha_eq : C.a = 1 := by change n.factorization 5 = 1; omega
    have hp1_le_53 : p1 ≤ 53 := by
      by_contra! hgt
      have h59 : 59 ≤ p1 := next_prime_ge 54 hp1 (by omega) (by decide +kernel)
      have h61 : 61 ≤ p2 := next_prime_ge 60 hp2 (by omega) (by decide +kernel)
      have h67' : 67 ≤ p3 := next_prime_ge 62 hp3 (by omega) (by decide +kernel)
      have h71 : 71 ≤ p4 := next_prime_ge 68 hp4 (by omega) (by decide +kernel)
      have h73 : 73 ≤ p5 := next_prime_ge 72 hp5 (by omega) (by decide +kernel)
      have h79 : 79 ≤ p6 := next_prime_ge 74 hp6 (by omega) (by decide +kernel)
      have h83 : 83 ≤ p7 := next_prime_ge 80 hp7 (by omega) (by decide +kernel)
      exact C.abundancy_3b5 ha_eq 59 61 67 71 73 79 83
        ⟨by omega, h59⟩ ⟨by omega, h61⟩ ⟨by omega, h67'⟩
        ⟨by omega, h71⟩ ⟨by omega, h73⟩ ⟨by omega, h79⟩ ⟨by omega, h83⟩ (by decide +kernel)
    by_cases hp1_19 : p1 ≤ 19
    · -- Case 2: `a = 1`, `p1 ∈ {11, 13, 17, 19}`. Lift `P5 (135 * p1^e1)` directly to `3^b * 5 * p1^e1`!
      have hgap1 : 5 * p1 ≤ sigma 1 135 - 135 + 5 := by
        have : sigma 1 135 - 135 = 105 := by decide +kernel
        omega
      have hnotp1 : ¬ p1 ∣ 135 := by
        have hc3 : Nat.Coprime 3 p1 := (Nat.coprime_primes (by norm_num) hp1).mpr (by omega)
        have hc5 : Nat.Coprime 5 p1 := (Nat.coprime_primes (by norm_num) hp1).mpr (by omega)
        have hc135 : Nat.Coprime 135 p1 := by
          simpa only [show (135 : ℕ) = 3 ^ 3 * 5 by norm_num] using (hc3.pow_left 3).mul_left hc5
        exact hp1.coprime_iff_not_dvd.mp hc135.symm
      have hP5_135e1 : P5 (135 * p1 ^ C.e1) :=
        P5_mul_prime_pow hp1 (by omega) hnotp1 (by omega) (by decide +kernel) (by decide)
          (by decide +kernel) (by decide +kernel) P5_135 hgap1 C.e1 he1
      have h400 : 400 ≤ sigma 1 (27 * (5 * p1 ^ C.e1)) - 27 * (5 * p1 ^ C.e1) := by
        have hk3 : ¬ 3 ∣ p1 ^ C.e1 := fun h =>
          Ctx.not3_q hp1_11 hp1 ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h)
        have hk5 : ¬ 5 ∣ p1 ^ C.e1 := fun h =>
          Ctx.not5_q hp1_11 hp1 ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h)
        obtain ⟨_, _, _, _, h7, _⟩ := core_props_b
          (show 27 * (5 * p1 ^ C.e1) = 3 ^ 3 * 5 ^ 1 * p1 ^ C.e1 by ring)
          (Or.inl rfl) (by omega) hk3 hk5 (pow_pos hp1.pos _)
        have h11 : 11 ≤ p1 ^ C.e1 := hp1_11.trans (Nat.le_self_pow (by have := C.he1; omega) p1)
        have : 1485 ≤ 27 * (5 * p1 ^ C.e1) := by
          calc (1485 : ℕ) = 27 * (5 * 11) := by norm_num
            _ ≤ 27 * (5 * p1 ^ C.e1) := by gcongr
        omega
      have hnot3 : ¬ 3 ∣ 5 * p1 ^ C.e1 := fun hd =>
        ((by norm_num : Nat.Prime 3).dvd_mul.mp hd).elim (by decide)
          (fun h => Ctx.not3_q hp1_11 hp1 ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h))
      have hP5_b : P5 (3 ^ C.b * (5 * p1 ^ C.e1)) :=
        P5_lift_to_b C.hb (by have := hp1.pos; positivity) hnot3 (dvd_mul_right 5 _)
          (by convert hP5_135e1 using 1; ring) h400
      exact C.finish_from_m1 (by rw [ha_eq, pow_one]; convert hP5_b using 1; ring)
    · have hp1_23 : 23 ≤ p1 := next_prime_ge 20 hp1 (by omega) (by decide +kernel)
      by_cases hp1_37 : p1 ≤ 37
      · exact C.case_c ha_eq hp1_23 hp1_37
      · have hp1_41 : 41 ≤ p1 := next_prime_ge 38 hp1 (by omega) (by decide +kernel)
        exact C.case_d ha_eq hp1_41 hp1_le_53

end OddWeirdThree7or11

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1.H2 :=
  OddWeirdThree7or11.main_proof
