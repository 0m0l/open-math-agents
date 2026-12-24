import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3

lemma cyclotomic_eval_two_dvd_pow_sub_one (m : ℕ) :
    ((Polynomial.cyclotomic m ℤ).eval 2).natAbs ∣ 2 ^ m - 1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ
  have heval := congrArg (Polynomial.eval (2 : ℤ)) hQ
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at heval
  have habs := congrArg Int.natAbs heval
  rw [Int.natAbs_mul] at habs
  have h1le : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hrhs : ((2 : ℤ) ^ m - 1).natAbs = 2 ^ m - 1 := by
    simpa using Int.natAbs_natCast_sub_natCast_of_ge h1le
  rw [hrhs] at habs
  exact ⟨(Q.eval 2).natAbs, habs⟩

lemma odd_fiber_card_bound (T : Finset ℕ) (j : ℕ)
    (hgt : ∀ q ∈ T, 262144 < q)
    (hprime : ∀ q ∈ T, q.Prime)
    (hcyc : ∀ q ∈ T, q ^ 2 ∣ ((Polynomial.cyclotomic (2 * j + 1) ℤ).eval 2).natAbs) :
    36 * T.card ≤ 2 * j := by
  set d := 2 * j + 1
  have hd_pos : 0 < d := by omega
  have hpair : (T : Set ℕ).Pairwise (Function.onFun IsRelPrime fun q : ℕ => q ^ 2) := by
    intro q₁ hq₁ q₂ hq₂ hne
    have hp₁ : q₁.Prime := hprime q₁ (Finset.mem_coe.mp hq₁)
    have hp₂ : q₂.Prime := hprime q₂ (Finset.mem_coe.mp hq₂)
    have hcop : Nat.Coprime q₁ q₂ :=
      hp₁.coprime_iff_not_dvd.mpr fun hdiv =>
        hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdiv)
    exact Nat.coprime_iff_isRelPrime.mp (hcop.pow 2 2)
  have hdvd_each : ∀ q ∈ T, q ^ 2 ∣ 2 ^ d - 1 := fun q hq =>
    dvd_trans (hcyc q hq) (cyclotomic_eval_two_dvd_pow_sub_one d)
  have hprod_dvd : (∏ q ∈ T, q ^ 2) ∣ 2 ^ d - 1 :=
    Finset.prod_dvd_of_isRelPrime hpair hdvd_each
  have hpos_sub : 0 < 2 ^ d - 1 := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd_pos
    omega
  have hprod_le : ∏ q ∈ T, q ^ 2 ≤ 2 ^ d - 1 := Nat.le_of_dvd hpos_sub hprod_dvd
  have hlow_each : ∀ q ∈ T, 2 ^ 36 ≤ q ^ 2 := by
    intro q hq
    have h1 : 2 ^ 18 < q := by
      have := hgt q hq
      omega
    have h2 : (2 ^ 18) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt h1) 2
    simpa [← pow_mul] using h2
  have hpow_le : 2 ^ (36 * T.card) ≤ ∏ q ∈ T, q ^ 2 := by
    calc
      2 ^ (36 * T.card) = (2 ^ 36) ^ T.card := pow_mul 2 36 T.card
      _ = ∏ _q ∈ T, (2 ^ 36 : ℕ) := (Finset.prod_const (2 ^ 36)).symm
      _ ≤ ∏ q ∈ T, q ^ 2 :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hlow_each
  have hpow_lt : 2 ^ (36 * T.card) < 2 ^ d := by omega
  have hlt_exp : 36 * T.card < d :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
  omega

lemma sum_two_mul_range : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 * i = m * (m - 1)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_two_mul_range k]
    cases k with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      ring

lemma four_mul_half_pred_le_sq (M : ℕ) :
    4 * (((M + 1) / 2) * ((M + 1) / 2 - 1)) ≤ M ^ 2 := by
  set u := M / 2
  rcases Nat.mod_two_eq_zero_or_one M with hr0 | hr1
  · have hM : M = 2 * u := by omega
    have hK : (M + 1) / 2 = u := by omega
    rw [hK, hM]
    cases u with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  · have hM : M = 2 * u + 1 := by omega
    have hK : (M + 1) / 2 = u + 1 := by omega
    rw [hK, hM]
    simp only [Nat.add_sub_cancel]
    nlinarith

end OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3

open OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  classical
  intro Y
  set L := Nat.log 2 (Nat.log 2 Y) + 1
  set B := 576 * L
  set M := Nat.sqrt B
  set K := (M + 1) / 2
  let P : ℕ → Prop := fun q =>
    262144 < q ∧ q ≤ Y ∧ q.Prime ∧
      Odd (orderOf (2 : ZMod q)) ∧
      (orderOf (2 : ZMod q)) ^ 2 ≤ B ∧
      q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs
  let A : Finset ℕ := (Finset.range (Y + 1)).filter P
  have hset : {q : ℕ | P q} = (A : Set ℕ) := by
    ext q
    simp only [Set.mem_setOf, A, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hP
      exact ⟨by omega, hP⟩
    · exact And.right
  change {q : ℕ | P q}.ncard ≤ 4 * L
  rw [hset, Set.ncard_coe_finset]
  let F : ℕ → Finset ℕ := fun j => A.filter (fun q => orderOf (2 : ZMod q) = 2 * j + 1)
  have hsub : A ⊆ (Finset.range K).biUnion F := by
    intro q hq
    obtain ⟨_, ⟨_, _, _, hd_odd, hd_sq, _⟩⟩ := Finset.mem_filter.mp hq
    obtain ⟨j, hj⟩ := hd_odd
    have hleM : 2 * j + 1 ≤ M := Nat.le_sqrt'.mpr (hj ▸ hd_sq)
    have hj_lt : j < K := by omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨hq, hj⟩⟩
  have hcard_le : A.card ≤ ∑ j ∈ Finset.range K, (F j).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hfiber : ∀ j : ℕ, 36 * (F j).card ≤ 2 * j := by
    intro j
    refine odd_fiber_card_bound (F j) j ?_ ?_ ?_
    · intro q hq
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
    · intro q hq
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2.2.1
    · intro q hq
      obtain ⟨hqA, hdj⟩ := Finset.mem_filter.mp hq
      have hcyc := (Finset.mem_filter.mp hqA).2.2.2.2.2.2
      rwa [hdj] at hcyc
  have h36 : 36 * A.card ≤ K * (K - 1) := by
    calc
      36 * A.card ≤ 36 * ∑ j ∈ Finset.range K, (F j).card := Nat.mul_le_mul_left 36 hcard_le
      _ = ∑ j ∈ Finset.range K, 36 * (F j).card := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range K, 2 * j := Finset.sum_le_sum fun j _ => hfiber j
      _ = K * (K - 1) := sum_two_mul_range K
  have hM2_le : M ^ 2 ≤ B := Nat.le_sqrt'.mp (le_refl M)
  have h144 : 144 * A.card ≤ B := by
    calc
      144 * A.card = 4 * (36 * A.card) := by ring
      _ ≤ 4 * (K * (K - 1)) := Nat.mul_le_mul_left 4 h36
      _ ≤ M ^ 2 := four_mul_half_pred_le_sq M
      _ ≤ B := hM2_le
  have h144' : 144 * A.card ≤ 576 * L := h144
  omega
