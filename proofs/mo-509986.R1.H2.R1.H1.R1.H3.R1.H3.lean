import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H3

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

lemma fiber_card_bound (T : Finset ℕ) (i : ℕ)
    (hgt : ∀ q ∈ T, 65536 < q)
    (hprime : ∀ q ∈ T, q.Prime)
    (hcyc : ∀ q ∈ T, q ^ 2 ∣ ((Polynomial.cyclotomic (i + 1) ℤ).eval 2).natAbs) :
    64 * T.card ≤ 2 * i := by
  set d := i + 1
  have hd_pos : 0 < d := Nat.succ_pos i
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
  have hlow_each : ∀ q ∈ T, 2 ^ 32 ≤ q ^ 2 := by
    intro q hq
    have h1 : 2 ^ 16 < q := by
      have := hgt q hq
      omega
    have h2 : (2 ^ 16) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt h1) 2
    simpa [← pow_mul] using h2
  have hpow_le : 2 ^ (32 * T.card) ≤ ∏ q ∈ T, q ^ 2 := by
    calc
      2 ^ (32 * T.card) = (2 ^ 32) ^ T.card := pow_mul 2 32 T.card
      _ = ∏ _q ∈ T, (2 ^ 32 : ℕ) := (Finset.prod_const (2 ^ 32)).symm
      _ ≤ ∏ q ∈ T, q ^ 2 :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hlow_each
  have hpow_lt : 2 ^ (32 * T.card) < 2 ^ d := by omega
  have hlt_exp : 32 * T.card < d :=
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

end OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H3

open OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1.H3 := by
  classical
  intro Y
  set L := Nat.log 2 (Nat.log 2 Y) + 1
  set B := 64 * L
  set M := Nat.sqrt B
  let P : ℕ → Prop := fun q =>
    65536 < q ∧ q ≤ Y ∧ q.Prime ∧
      0 < orderOf (2 : ZMod q) ∧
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
  change {q : ℕ | P q}.ncard ≤ L
  rw [hset, Set.ncard_coe_finset]
  let F : ℕ → Finset ℕ := fun i => A.filter (fun q => orderOf (2 : ZMod q) = i + 1)
  have hsub : A ⊆ (Finset.range M).biUnion F := by
    intro q hq
    obtain ⟨_, ⟨_, _, _, hd_pos, hd_sq, _⟩⟩ := Finset.mem_filter.mp hq
    set i := orderOf (2 : ZMod q) - 1
    have hdi : orderOf (2 : ZMod q) = i + 1 := by omega
    have hi_le : i + 1 ≤ M := Nat.le_sqrt'.mpr (hdi ▸ hd_sq)
    have hi_mem : i ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    exact Finset.mem_biUnion.mpr ⟨i, hi_mem, Finset.mem_filter.mpr ⟨hq, hdi⟩⟩
  have hcard_le : A.card ≤ ∑ i ∈ Finset.range M, (F i).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hfiber : ∀ i : ℕ, 64 * (F i).card ≤ 2 * i := by
    intro i
    refine fiber_card_bound (F i) i ?_ ?_ ?_
    · intro q hq
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
    · intro q hq
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2.2.1
    · intro q hq
      obtain ⟨hqA, hdi⟩ := Finset.mem_filter.mp hq
      have hcyc := (Finset.mem_filter.mp hqA).2.2.2.2.2.2
      rwa [hdi] at hcyc
  have hM2_le : M ^ 2 ≤ B := Nat.le_sqrt'.mp (le_refl M)
  have h64 : 64 * A.card ≤ B := by
    calc
      64 * A.card ≤ 64 * ∑ i ∈ Finset.range M, (F i).card := Nat.mul_le_mul_left 64 hcard_le
      _ = ∑ i ∈ Finset.range M, 64 * (F i).card := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range M, 2 * i := Finset.sum_le_sum fun i _ => hfiber i
      _ = M * (M - 1) := sum_two_mul_range M
      _ ≤ M ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left M (Nat.sub_le M 1)
      _ ≤ B := hM2_le
  have h64' : 64 * A.card ≤ 64 * L := h64
  omega
